module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00544.Spherical.ConstCurvature
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weighted Curvature and Maximum Principle for Stationary Curves in $\mathbb{S}^2$

Weighted curvature $\kappa^\phi = \kappa - \alpha \langle \mathbf{n}, \xi \rangle / d$ for the
radial density $\phi(p) = \alpha \log d(p, N)$ on `Sphere2`, its geometric maximum principle
(comparison inequality and local uniqueness via ODE uniqueness), local contact bounds with
centered parallel circles, hemisphere sign theorems for closed $\alpha$-stationary curves, and the
lower bound $\alpha > -1$ for curves bounded away from $N$ intersecting `upperHemisphere`.

## Main declarations

* `sphWeightedCurvature`, `sphWeightedCurvature_def`, `hasDerivAt_dist_sphNorthPole`,
  `hasDerivAt_alpha_log_dist`: weighted curvature and radial gradient identity.
* `sphSpeed_rev`, `sphNormal_rev`, `sphCurvature_rev`, `sphWeightedCurvature_rev`,
  `isSphericalStationaryOn_rev_iff`, `isSphericalStationary_rev_iff`: affine time-reversal
  symmetries.
* `sphWeightedCurvature_eq_zero_of_stationary_of_mem_interior`,
  `sphWeightedCurvature_eq_zero_iff_stationary`: equivalence between $\alpha$-stationarity and
  vanishing weighted curvature.
* `sphWeightedCurvature_circle_outward`, `sphWeightedCurvature_circle_inward`: weighted curvature
  of outward- and inward-oriented parallel circles centered at `sphNorthPole`.
* `SphLiesAbove`, `sphLiesAbove_def`, `sph_maximumPrinciple_le`,
  `sph_maximumPrinciple_eq_of_const_weightedCurvature`: geometric comparison and local coincidence
  forms of the spherical maximum principle.
* `sph_alpha_le_of_localMax_dist`, `sph_alpha_ge_of_localMin_dist`: parameter inequalities at
  local extrema of `dist (γ s) sphNorthPole`.
* `spherical_closed_stationary_upperHemisphere_alpha_neg`,
  `spherical_closed_stationary_lowerHemisphere_alpha_pos`: closed $\alpha$-stationary curves in
  `upperHemisphere` have $\alpha < 0$, and in `lowerHemisphere` have $\alpha > 0$.
* `neg_mul_cot_gt_neg_one`, `spherical_stationary_alpha_gt_neg_one_of_isClosed_image`,
  `spherical_stationary_alpha_gt_neg_one_of_isClosed_in_punctured`,
  `spherical_stationary_alpha_gt_neg_one_of_periodic`: lower bound $\alpha > -1$ for
  $\alpha$-stationary curves meeting `upperHemisphere` and bounded away from `sphNorthPole`.

## Source correspondence

* `stationary-curves-s2h2-submission.tex` (`arXiv:2510.00544v1`):
  Section 3.3 (weighted curvature analog of `\label{kk}`, unlabelled hemisphere theorem for closed
  curves in $\mathbb{S}^2_+$ and $\mathbb{S}^2_-$, and Theorem `\label{t12}` on $\alpha > -1$).
-/

public section

namespace Papers.arxiv_2510_00544

open Filter Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Ambient Euclidean and Calculus Helpers -/

private lemma inner_euc3 (x y : Euc3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]

private lemma norm_sq_euc3 (x : Euc3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc3]; ring

private lemma euc3_eq_basis_sum (a b c : ℝ) :
    (!₂[a, b, c] : Euc3) = a • !₂[1, 0, 0] + b • !₂[0, 1, 0] + c • !₂[0, 0, 1] := by
  ext i; fin_cases i <;> simp

private lemma cross_euc3 (a b : Euc3) :
    a.cross b = !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by
  ext i; rw [EuclideanSpace.ofLp_cross]; fin_cases i <;> simp [crossProduct]

private noncomputable def euc3CoordCLM (i : Fin 3) : Euc3 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i

private lemma hasDerivAt_and_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ⟨(hf.differentiableAt (by norm_num)).hasDerivAt,
    ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt⟩

private lemma euc3_orthonormal_expansion {e₀ e₁ e₂ : Euc3}
    (hn₀ : ‖e₀‖ = 1) (hn₁ : ‖e₁‖ = 1) (hn₂ : ‖e₂‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) (h₀₂ : ⟪e₀, e₂⟫ = 0) (h₁₂ : ⟪e₁, e₂⟫ = 0) (w : Euc3) :
    w = ⟪w, e₀⟫ • e₀ + ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := by
  have h₁₀ : ⟪e₁, e₀⟫ = 0 := (real_inner_comm _ _).trans h₀₁
  have h₂₀ : ⟪e₂, e₀⟫ = 0 := (real_inner_comm _ _).trans h₀₂
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := (real_inner_comm _ _).trans h₁₂
  have horth : Orthonormal ℝ ![e₀, e₁, e₂] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [hn₀, hn₁, hn₂, h₀₁, h₀₂, h₁₂, h₁₀, h₂₀, h₂₁]
  let b := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp)
  have hw : w = b.repr w 0 • e₀ + b.repr w 1 • e₁ + b.repr w 2 • e₂ := by
    conv_lhs => rw [← b.sum_repr w, Fin.sum_univ_three, show b 0 = e₀ by simp [b],
      show b 1 = e₁ by simp [b], show b 2 = e₂ by simp [b]]
  have hi : ∀ i : Fin 3, ⟪w, ![e₀, e₁, e₂] i⟫ = b.repr w i := fun i ↦ by
    conv_lhs => rw [hw]
    fin_cases i <;>
      simp [inner_add_left, real_inner_smul_left, hn₀, hn₁, hn₂, h₀₁, h₀₂, h₁₂, h₁₀, h₂₀, h₂₁]
  rw [show ⟪w, e₀⟫ = b.repr w 0 from hi 0, show ⟪w, e₁⟫ = b.repr w 1 from hi 1,
    show ⟪w, e₂⟫ = b.repr w 2 from hi 2]; exact hw

private lemma norm_sq_euc3_orthonormal {e₀ e₁ e₂ : Euc3}
    (hn₀ : ‖e₀‖ = 1) (hn₁ : ‖e₁‖ = 1) (hn₂ : ‖e₂‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) (h₀₂ : ⟪e₀, e₂⟫ = 0) (h₁₂ : ⟪e₁, e₂⟫ = 0) (w : Euc3) :
    ⟪w, e₀⟫ ^ 2 + ⟪w, e₁⟫ ^ 2 + ⟪w, e₂⟫ ^ 2 = ‖w‖ ^ 2 := by
  have h₁₀ : ⟪e₁, e₀⟫ = 0 := (real_inner_comm _ _).trans h₀₁
  have h₂₀ : ⟪e₂, e₀⟫ = 0 := (real_inner_comm _ _).trans h₀₂
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := (real_inner_comm _ _).trans h₁₂
  have hw := euc3_orthonormal_expansion hn₀ hn₁ hn₂ h₀₁ h₀₂ h₁₂ w
  conv_rhs => rw [← real_inner_self_eq_norm_sq, hw]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h₀₁, h₀₂, h₁₂, h₁₀, h₂₀, h₂₁]
  rw [real_inner_self_eq_norm_sq e₀, real_inner_self_eq_norm_sq e₁,
    real_inner_self_eq_norm_sq e₂, hn₀, hn₁, hn₂]
  ring

private lemma coord_two_mem_Ioo_of_ne_poles {p : Sphere2}
    (hN : p ≠ sphNorthPole) (hS : p ≠ -sphNorthPole) :
    (p.val : Euc3) 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hsq : (p.val : Euc3) 0 ^ 2 + (p.val : Euc3) 1 ^ 2 + (p.val : Euc3) 2 ^ 2 = 1 := by
    rw [← norm_sq_euc3, p.norm_val, one_pow]
  have h0 : 0 ≤ (p.val : Euc3) 0 ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (p.val : Euc3) 1 ^ 2 := sq_nonneg _
  have hle : |(p.val : Euc3) 2| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith
  rcases abs_le.mp hle with ⟨hlb, hub⟩
  refine ⟨lt_of_le_of_ne hlb fun h ↦ hS ?_, lt_of_le_of_ne hub fun h ↦ hN ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [SpaceForm.SphereSpace.coe_val_neg, coe_sphNorthPole] <;> nlinarith)

private lemma arccos_mem_Ioo_of_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.arccos z ∈ Set.Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr hz.2, Real.arccos_lt_pi.mpr hz.1⟩

private lemma dist_sphNorthPole_mem_Ioo {p : Sphere2}
    (hN : p ≠ sphNorthPole) (hS : p ≠ -sphNorthPole) :
    dist p sphNorthPole ∈ Set.Ioo 0 Real.pi := by
  rw [dist_sphNorthPole]
  exact arccos_mem_Ioo_of_mem_Ioo (coord_two_mem_Ioo_of_ne_poles hN hS)

private lemma inner_deriv_val_eq_zero {γ : ℝ → Sphere2} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s ↦ (γ s).val.1) t) :
    ⟪deriv (fun s ↦ (γ s).val.1) t, (γ t).val.1⟫ = 0 := by
  have h1 : (fun s ↦ ⟪(γ s).val.1, (γ s).val.1⟫) = fun _ ↦ (1 : ℝ) := funext fun s ↦ by
    rw [real_inner_self_eq_norm_sq, (γ s).norm_val, one_pow]
  have hi := (hdiff.hasDerivAt.inner ℝ hdiff.hasDerivAt).deriv
  have hcomm : ⟪(γ t).val.1, deriv (fun s ↦ (γ s).val.1) t⟫ =
      ⟪deriv (fun s ↦ (γ s).val.1) t, (γ t).val.1⟫ := real_inner_comm _ _
  rw [h1, deriv_const, hcomm] at hi; linarith

private lemma inner_secondDeriv_val_eq {γ : ℝ → Sphere2} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) :
    ⟪deriv (deriv (fun s ↦ (γ s).val.1)) t, (γ t).val.1⟫ = -sphSpeed γ t ^ 2 := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_and_deriv hγ
  have h0 : ∀ s : ℝ, ⟪deriv (fun τ ↦ (γ τ).val.1) s, (γ s).val.1⟫ = 0 := fun s ↦ by
    by_cases hs : DifferentiableAt ℝ (fun τ ↦ (γ τ).val.1) s
    · exact inner_deriv_val_eq_zero hs
    · rw [deriv_zero_of_not_differentiableAt hs, inner_zero_left]
  have hi := (hd1.inner ℝ hd0).deriv
  simp only [funext h0, deriv_const] at hi
  rw [real_inner_self_eq_norm_sq, ← sphSpeed_def] at hi; linarith

private lemma unitTangent_eq_neg_cross_normal {γ : ℝ → Sphere2} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s ↦ (γ s).val.1) t) :
    (sphSpeed γ t)⁻¹ • deriv (fun s ↦ (γ s).val.1) t =
      -(sphNormal γ t).cross (γ t).val.1 := by
  rw [sphNormal_def, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_cross_left,
    real_inner_self_eq_norm_sq, (γ t).norm_val, one_pow, one_smul,
    inner_deriv_val_eq_zero hdiff, zero_smul, zero_sub, smul_neg, neg_neg]

private lemma tendsto_two_mul_div_sq_of_contDiffAt_two {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ 2 f a) (hf0 : f a = 0) (hf1 : deriv f a = 0) :
    Tendsto (fun s ↦ 2 * f s / (s - a) ^ 2) (𝓝[≠] a) (𝓝 (deriv (deriv f) a)) := by
  set c : ℝ := deriv (deriv f) a
  let g : ℝ → ℝ := fun s ↦ f s - (c / 2) * (s - a) ^ 2
  let g' : ℝ → ℝ := fun s ↦ deriv f s - c * (s - a)
  have hg0 : g a = 0 := by simp [g, hf0]
  have hg'0 : g' a = 0 := by simp [g', hf1]
  have hg'_deriv : HasDerivAt g' 0 a := by
    have h1 : HasDerivAt (deriv f) c a :=
      ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ c * (s - a)) c a := by
      simpa using ((hasDerivAt_id a).sub_const a).const_mul c
    exact (h1.fun_sub h2).congr_deriv (sub_self c)
  have hg_deriv_ev : ∀ᶠ u in 𝓝 a, HasDerivAt g (g' u) u :=
    (hf.eventually (by simp)).mono fun u hu ↦ by
      have h1 := (hu.differentiableAt (by norm_num)).hasDerivAt
      have h2 : HasDerivAt (fun s ↦ (c / 2) * (s - a) ^ 2) (c * (u - a)) u := by
        have hp : HasDerivAt (fun s ↦ (s - a) ^ 2) (2 * (u - a)) u := by
          simpa [pow_one, mul_one] using ((hasDerivAt_id u).sub_const a).fun_pow 2
        exact (hp.const_mul (c / 2)).congr_deriv (by ring)
      exact h1.fun_sub h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbound : ∀ᶠ u in 𝓝 a, ‖g' u‖ ≤ (ε / 4) * ‖u - a‖ := by
    have ho := hg'_deriv.hasFDerivAt.isLittleO.bound (show 0 < ε / 4 by linarith)
    filter_upwards [ho] with u hu
    simpa [hg'0] using hu
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hg_deriv_ev.and hbound)
  filter_upwards [inter_mem_nhdsWithin ({a}ᶜ) (Metric.ball_mem_nhds a hδ)] with s ⟨hs_ne, hs_ball⟩
  have hgs_bound : |g s| ≤ (ε / 4) * |s - a| ^ 2 := by
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hs_ne) with hlt | hgt
    · have hsub : Set.Icc s a ⊆ Metric.ball a δ := fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hs_ball ⊢
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
        rw [abs_of_neg (sub_neg.mpr hlt)] at hs_ball; linarith [hu.1]
      have hcont : ContinuousOn g (Set.Icc s a) :=
        fun u hu ↦ (hball (hsub hu)).1.continuousAt.continuousWithinAt
      obtain ⟨u, hu_Ioo, hu_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont
        fun u hu ↦ (hball (hsub (Ioo_subset_Icc_self hu))).1
      have hgu := (hball (hsub (Ioo_subset_Icc_self hu_Ioo))).2
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hgu
      have hgs_eq : g s = -(g' u * (a - s)) := by
        rw [hu_eq, hg0, zero_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne'), neg_neg]
      have hua : |u - a| ≤ |s - a| := by
        rw [abs_of_neg (sub_neg.mpr hu_Ioo.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hu_Ioo.1]
      calc |g s| = |g' u| * |a - s| := by rw [hgs_eq, abs_neg, abs_mul]
        _ = |g' u| * |s - a| := by rw [abs_sub_comm a s]
        _ ≤ (ε / 4) * |u - a| * |s - a| := mul_le_mul_of_nonneg_right hgu (abs_nonneg _)
        _ ≤ (ε / 4) * |s - a| * |s - a| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hua (by positivity)) (abs_nonneg _)
        _ = (ε / 4) * |s - a| ^ 2 := by ring
    · have hsub : Set.Icc a s ⊆ Metric.ball a δ := fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hs_ball ⊢
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hs_ball; linarith [hu.2]
      have hcont : ContinuousOn g (Set.Icc a s) :=
        fun u hu ↦ (hball (hsub hu)).1.continuousAt.continuousWithinAt
      obtain ⟨u, hu_Ioo, hu_eq⟩ := exists_hasDerivAt_eq_slope g g' hgt hcont
        fun u hu ↦ (hball (hsub (Ioo_subset_Icc_self hu))).1
      have hgu := (hball (hsub (Ioo_subset_Icc_self hu_Ioo))).2
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hgu
      have hgs_eq : g s = g' u * (s - a) := by
        rw [hu_eq, hg0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      have hua : |u - a| ≤ |s - a| := by
        rw [abs_of_pos (sub_pos.mpr hu_Ioo.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hu_Ioo.2]
      calc |g s| = |g' u| * |s - a| := by rw [hgs_eq, abs_mul]
        _ ≤ (ε / 4) * |u - a| * |s - a| := mul_le_mul_of_nonneg_right hgu (abs_nonneg _)
        _ ≤ (ε / 4) * |s - a| * |s - a| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hua (by positivity)) (abs_nonneg _)
        _ = (ε / 4) * |s - a| ^ 2 := by ring
  have hsa : s - a ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs_ne)
  rw [Real.dist_eq]
  have hdiff : 2 * f s / (s - a) ^ 2 - c = 2 * g s / (s - a) ^ 2 := by
    dsimp only [g]; field_simp [hsa]
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
  have hsq_pos : 0 < |s - a| ^ 2 := sq_pos_of_pos (abs_pos.mpr hsa)
  calc 2 * |g s| / |s - a| ^ 2
      ≤ 2 * ((ε / 4) * |s - a| ^ 2) / |s - a| ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgs_bound (by norm_num)) hsq_pos.le
    _ = ε / 2 := by field_simp [hsq_pos.ne']; ring
    _ < ε := by linarith

/-! ### 1. Weighted Curvature, Gradient Identity, Reversal, and Centered Circles -/

/-- Weighted curvature
$\kappa^\phi(t) = \kappa(t) - \alpha \langle \mathbf{n}(t), \xi(\gamma(t)) \rangle /
d(\gamma(t), N)$ for the spherical density $\phi(p) = \alpha \log d(p, N)$. -/
@[expose] noncomputable def sphWeightedCurvature (α : ℝ) (γ : ℝ → Sphere2) (t : ℝ) : ℝ :=
  sphCurvature γ t - α * ⟪sphNormal γ t, sphRayTangent (γ t)⟫ / dist (γ t) sphNorthPole

/-- Definitional unfolding of `sphWeightedCurvature`. -/
theorem sphWeightedCurvature_def (α : ℝ) (γ : ℝ → Sphere2) (t : ℝ) :
    sphWeightedCurvature α γ t =
      sphCurvature γ t - α * ⟪sphNormal γ t, sphRayTangent (γ t)⟫ / dist (γ t) sphNorthPole :=
  rfl

/-- Derivative of geodesic distance to `sphNorthPole` along a differentiable spherical curve
avoiding $\{N, -N\}$: $\frac{d}{dt} d(\gamma(t), N) = \langle \gamma'(t), \xi(\gamma(t)) \rangle$.
-/
theorem hasDerivAt_dist_sphNorthPole {γ : ℝ → Sphere2} {t : ℝ}
    (hN : γ t ≠ sphNorthPole) (hS : γ t ≠ -sphNorthPole)
    (hdiff : DifferentiableAt ℝ (fun s ↦ (γ s).val.1) t) :
    HasDerivAt (fun s ↦ dist (γ s) sphNorthPole)
      ⟪deriv (fun s ↦ (γ s).val.1) t, sphRayTangent (γ t)⟫ t := by
  have hz := coord_two_mem_Ioo_of_ne_poles hN hS
  have hd_mem := dist_sphNorthPole_mem_Ioo hN hS
  have hsin_pos : 0 < Real.sin (dist (γ t) sphNorthPole) := Real.sin_pos_of_mem_Ioo hd_mem
  have hz_d : HasDerivAt (fun s ↦ (γ s).val.1 2) (deriv (fun s ↦ (γ s).val.1) t 2) t :=
    (euc3CoordCLM 2).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  have hdist_eq :
      (fun s ↦ dist (γ s) sphNorthPole) = Real.arccos ∘ fun s ↦ (γ s).val.1 2 :=
    funext fun s ↦ dist_sphNorthPole (γ s)
  have hsqrt : Real.sqrt (1 - ((γ t).val.1 2) ^ 2) = Real.sin (dist (γ t) sphNorthPole) := by
    have hcos : Real.cos (dist (γ t) sphNorthPole) = (γ t).val.1 2 := by
      rw [dist_sphNorthPole, Real.cos_arccos hz.1.le hz.2.le]
    have h1 : 1 - Real.cos (dist (γ t) sphNorthPole) ^ 2 =
        Real.sin (dist (γ t) sphNorthPole) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (dist (γ t) sphNorthPole)]
    rw [← hcos, h1, Real.sqrt_sq hsin_pos.le]
  have hcomp := (Real.hasDerivAt_arccos hz.1.ne' hz.2.ne).comp t hz_d
  rw [← hdist_eq] at hcomp
  refine hcomp.congr_deriv ?_
  rw [sphRayTangent_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    inner_deriv_val_eq_zero hdiff, mul_zero, zero_sub, coe_sphNorthPole, inner_euc3]
  simp only [Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one, add_zero, Matrix.cons_val,
    mul_one, zero_add, hsqrt, one_div]
  ring

/-- Gradient identity for the density $\phi(p) = \alpha \log d(p, N)$ along a differentiable
spherical curve avoiding $\{N, -N\}$. -/
theorem hasDerivAt_alpha_log_dist (α : ℝ) {γ : ℝ → Sphere2} {t : ℝ}
    (hN : γ t ≠ sphNorthPole) (hS : γ t ≠ -sphNorthPole)
    (hdiff : DifferentiableAt ℝ (fun s ↦ (γ s).val.1) t) :
    HasDerivAt (fun s ↦ α * Real.log (dist (γ s) sphNorthPole))
      (α * ⟪deriv (fun s ↦ (γ s).val.1) t, sphRayTangent (γ t)⟫ / dist (γ t) sphNorthPole) t := by
  have hd_pos : 0 < dist (γ t) sphNorthPole := (dist_sphNorthPole_mem_Ioo hN hS).1
  have h1 := ((Real.hasDerivAt_log hd_pos.ne').comp t
    (hasDerivAt_dist_sphNorthPole hN hS hdiff)).const_mul α
  refine h1.congr_deriv ?_; ring

private lemma deriv_rev_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c t : ℝ) :
    deriv (fun s ↦ f (c - s)) t = -deriv f (c - t) := by
  by_cases hf : DifferentiableAt ℝ f (c - t)
  · have hlin : HasDerivAt (fun s : ℝ ↦ c - s) (-1) t := by
      simpa using (hasDerivAt_const t c).fun_sub (hasDerivAt_id t)
    have h := (hf.hasDerivAt.scomp t hlin).deriv
    simpa [Function.comp_def] using h
  · have hnf : ¬ DifferentiableAt ℝ (fun s ↦ f (c - s)) t := fun h ↦ hf <| by
      have h1 : f = (fun u ↦ f (c - u)) ∘ (fun s ↦ c - s) := funext fun s ↦ by simp
      rw [h1]
      have hsub : DifferentiableAt ℝ (fun s : ℝ ↦ c - s) (c - t) :=
        (differentiableAt_const c).fun_sub differentiableAt_id
      exact (show DifferentiableAt ℝ (fun u ↦ f (c - u)) (c - (c - t)) by simpa using h).comp
        (c - t) hsub
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf, neg_zero]

private lemma contDiffAt_rev_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c t : ℝ) :
    ContDiffAt ℝ 2 (fun s ↦ f (c - s)) t ↔ ContDiffAt ℝ 2 f (c - t) := by
  constructor
  · intro h
    have h1 : f = fun s ↦ (fun u ↦ f (c - u)) (c - s) := funext fun s ↦ by simp
    rw [h1]
    exact (show ContDiffAt ℝ 2 (fun u ↦ f (c - u)) (c - (c - t)) by simpa using h).comp (c - t)
      (contDiffAt_const.sub contDiffAt_id)
  · intro h; exact h.comp t (contDiffAt_const.sub contDiffAt_id)

/-- Affine time reversal `s ↦ γ (c - s)` preserves `sphSpeed`. -/
theorem sphSpeed_rev (γ : ℝ → Sphere2) (c t : ℝ) :
    sphSpeed (fun s ↦ γ (c - s)) t = sphSpeed γ (c - t) := by
  simp only [sphSpeed_def, deriv_rev_eq (fun s ↦ (γ s).val.1) c t, norm_neg]

/-- Affine time reversal `s ↦ γ (c - s)` negates `sphNormal`. -/
theorem sphNormal_rev (γ : ℝ → Sphere2) (c t : ℝ) :
    sphNormal (fun s ↦ γ (c - s)) t = -sphNormal γ (c - t) := by
  have hneg : ∀ u v : Euc3, (-u).cross v = -(u.cross v) := fun u v ↦ by
    ext i; fin_cases i <;> simp [cross_euc3] <;> ring
  rw [sphNormal_def, sphNormal_def, sphSpeed_rev, deriv_rev_eq (fun s ↦ (γ s).val.1) c t,
    hneg, smul_neg]

/-- Affine time reversal `s ↦ γ (c - s)` negates `sphCurvature`. -/
theorem sphCurvature_rev (γ : ℝ → Sphere2) (c t : ℝ) :
    sphCurvature (fun s ↦ γ (c - s)) t = -sphCurvature γ (c - t) := by
  have hd2 : deriv (deriv (fun s ↦ (γ (c - s)).val.1)) t =
      deriv (deriv (fun s ↦ (γ s).val.1)) (c - t) := by
    have h1 : deriv (fun s ↦ (γ (c - s)).val.1) =
        -(fun s ↦ deriv (fun u ↦ (γ u).val.1) (c - s)) :=
      funext fun s ↦ deriv_rev_eq (fun u ↦ (γ u).val.1) c s
    rw [h1, deriv.neg, deriv_rev_eq (deriv fun u ↦ (γ u).val.1) c t, neg_neg]
  simp only [sphCurvature_def, hd2, sphNormal_rev, sphSpeed_rev, inner_neg_right, neg_div]

/-- Affine time reversal `s ↦ γ (c - s)` negates `sphWeightedCurvature`. -/
theorem sphWeightedCurvature_rev (α : ℝ) (γ : ℝ → Sphere2) (c t : ℝ) :
    sphWeightedCurvature α (fun s ↦ γ (c - s)) t = -sphWeightedCurvature α γ (c - t) := by
  simp only [sphWeightedCurvature_def, sphCurvature_rev, sphNormal_rev, inner_neg_left]
  ring

/-- Affine time reversal preserves `IsSphericalStationaryOn` with reversed endpoints. -/
theorem isSphericalStationaryOn_rev_iff (α : ℝ) (γ : ℝ → Sphere2) (c a b : ℝ) :
    IsSphericalStationaryOn α (fun s ↦ γ (c - s)) a b ↔
      IsSphericalStationaryOn α γ (c - b) (c - a) := by
  rw [isSphericalStationaryOn_iff_curvature, isSphericalStationaryOn_iff_curvature]
  have hmem : ∀ t : ℝ, t ∈ Set.Icc a b ↔ c - t ∈ Set.Icc (c - b) (c - a) := fun t ↦ by
    simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hfor : ∀ {P : ℝ → Prop},
      (∀ t ∈ Set.Icc a b, P (c - t)) ↔ ∀ s ∈ Set.Icc (c - b) (c - a), P s :=
    fun {P} ↦ ⟨fun h s hs ↦ by simpa using h (c - s) ((hmem (c - s)).mpr (by simpa using hs)),
      fun h t ht ↦ h (c - t) ((hmem t).mp ht)⟩
  refine and_congr (by constructor <;> intro h <;> linarith)
    (and_congr (hfor (P := fun s ↦ γ s ≠ sphNorthPole ∧ γ s ≠ -sphNorthPole))
      (and_congr ?_ (and_congr ?_ ?_)))
  · simp_rw [contDiffAt_rev_iff (fun u ↦ (γ u).val.1) c]
    exact hfor (P := fun s ↦ ContDiffAt ℝ 2 (fun u ↦ (γ u).val.1) s)
  · simp_rw [sphSpeed_rev]
    exact hfor (P := fun s ↦ 0 < sphSpeed γ s)
  · simp_rw [sphCurvature_rev, sphNormal_rev, inner_neg_left, mul_neg, neg_div, neg_inj]
    exact hfor (P := fun s ↦
      sphCurvature γ s = α * ⟪sphNormal γ s, sphRayTangent (γ s)⟫ / dist (γ s) sphNorthPole)

/-- Affine time reversal preserves `IsSphericalStationary` on the preimage domain. -/
theorem isSphericalStationary_rev_iff (α : ℝ) (γ : ℝ → Sphere2) (c : ℝ) (I : Set ℝ) :
    IsSphericalStationary α (fun s ↦ γ (c - s)) ((fun s ↦ c - s) ⁻¹' I) ↔
      IsSphericalStationary α γ I := by
  rw [isSphericalStationary_def, isSphericalStationary_def]
  have hfor : ∀ {P : ℝ → Prop},
      (∀ t ∈ (fun s ↦ c - s) ⁻¹' I, P (c - t)) ↔ ∀ s ∈ I, P s :=
    fun {P} ↦ ⟨fun h s hs ↦ by simpa using h (c - s) (by simpa using hs),
      fun h t ht ↦ h (c - t) ht⟩
  refine and_congr (hfor (P := fun s ↦ γ s ≠ sphNorthPole ∧ γ s ≠ -sphNorthPole))
    (and_congr ?_ (and_congr ?_ ?_))
  · simp_rw [contDiffAt_rev_iff (fun u ↦ (γ u).val.1) c]
    exact hfor (P := fun s ↦ ContDiffAt ℝ 2 (fun u ↦ (γ u).val.1) s)
  · simp_rw [sphSpeed_rev]
    exact hfor (P := fun s ↦ 0 < sphSpeed γ s)
  · constructor
    · intro h a b hab hsub
      rw [← show c - (c - b) = b by ring, ← show c - (c - a) = a by ring,
        ← isSphericalStationaryOn_rev_iff]
      refine h (c - b) (c - a) (by linarith) fun t ht ↦ hsub ?_
      simp only [Set.mem_Icc] at ht ⊢; exact ⟨by linarith, by linarith⟩
    · intro h a b hab hsub
      rw [isSphericalStationaryOn_rev_iff]
      refine h (c - b) (c - a) (by linarith) fun s hs ↦ ?_
      have h1 : c - s ∈ Set.Icc a b := by
        simp only [Set.mem_Icc] at hs ⊢; exact ⟨by linarith, by linarith⟩
      simpa using hsub h1

/-- At any interior point of the domain of an $\alpha$-stationary curve in $\mathbb{S}^2$, its
weighted curvature vanishes. -/
theorem sphWeightedCurvature_eq_zero_of_stationary_of_mem_interior
    {α : ℝ} {γ : ℝ → Sphere2} {I : Set ℝ}
    (hstat : IsSphericalStationary α γ I) {t : ℝ} (ht : t ∈ interior I) :
    sphWeightedCurvature α γ t = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  have hsub : Set.Icc (t - δ / 2) (t + δ / 2) ⊆ I := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hstat' := (isSphericalStationary_def α γ I).mp hstat
  have hon := (isSphericalStationaryOn_iff_curvature α γ (t - δ / 2) (t + δ / 2)).mp
    (hstat'.2.2.2 (t - δ / 2) (t + δ / 2) (by linarith) hsub)
  have ht_mem : t ∈ Set.Icc (t - δ / 2) (t + δ / 2) := ⟨by linarith, by linarith⟩
  rw [sphWeightedCurvature_def, sub_eq_zero]
  exact hon.2.2.2.2 t ht_mem

/-- On a nondegenerate convex interval $I$, a regular $C^2$ spherical curve avoiding $\{N, -N\}$
is $\alpha$-stationary if and only if its weighted curvature vanishes identically on $I$. -/
theorem sphWeightedCurvature_eq_zero_iff_stationary
    (α : ℝ) {γ : ℝ → Sphere2} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_ne : I.Nontrivial)
    (hpoles : ∀ t ∈ I, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ I, 0 < sphSpeed γ t) :
    IsSphericalStationary α γ I ↔ ∀ t ∈ I, sphWeightedCurvature α γ t = 0 := by
  rw [isSphericalStationary_iff_curvature α γ hI hI_ne]
  exact ⟨fun h t ht ↦ by rw [sphWeightedCurvature_def, h.2.2.2 t ht, sub_self],
    fun h ↦ ⟨hpoles, hγ, hreg, fun t ht ↦ sub_eq_zero.mp (h t ht)⟩⟩

/-- Weighted curvature of the outward-oriented parallel circle $\Psi(r, t)$ ($r \in (0, \pi)$)
centered at `sphNorthPole` equals $-(\alpha + r \cot r) / r$. -/
theorem sphWeightedCurvature_circle_outward (α : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    sphWeightedCurvature α (fun s ↦ sphPsi r s) t = -(α + r * Real.cot r) / r := by
  rw [sphWeightedCurvature_def, sphCurvature_circle_northPole hr t,
    inner_sphNormal_sphRayTangent_circle_northPole hr t,
    dist_sphPsi_northPole hr.1.le hr.2.le t]
  field_simp [hr.1.ne']; ring

/-- Weighted curvature of the inward-oriented parallel circle $\Psi(r, -t)$ ($r \in (0, \pi)$)
centered at `sphNorthPole` equals $(\alpha + r \cot r) / r$. -/
theorem sphWeightedCurvature_circle_inward (α : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    sphWeightedCurvature α (fun s ↦ sphPsi r (-s)) t = (α + r * Real.cot r) / r := by
  have h := sphWeightedCurvature_rev α (fun s ↦ sphPsi r s) 0 t
  simp only [zero_sub] at h
  rw [h, sphWeightedCurvature_circle_outward α hr (-t)]
  ring

/-! ### 2. Spherical Maximum Principle and Local Contact with Centered Circles -/

/-- Geometric local comparison $\gamma_1 \ge \gamma_2$ near $(s_0, t_0)$ with respect to the
orthonormal tangent–normal frame $(T_0, \mathbf{n}_0)$ of $\gamma_1$ at $s_0$: whenever
$\gamma_1(s)$ and $\gamma_2(t)$ share the same $T_0$-coordinate in sufficiently small
neighborhoods of $s_0$ and $t_0$, $\langle \gamma_2(t), \mathbf{n}_0 \rangle \le
\langle \gamma_1(s), \mathbf{n}_0 \rangle$. -/
@[expose] noncomputable def SphLiesAbove (γ₁ : ℝ → Sphere2) (s₀ : ℝ)
    (γ₂ : ℝ → Sphere2) (t₀ : ℝ) : Prop :=
  let T₀ : Euc3 := (sphSpeed γ₁ s₀)⁻¹ • deriv (fun s ↦ (γ₁ s).val.1) s₀
  let n₀ : Euc3 := sphNormal γ₁ s₀
  ∃ U ∈ 𝓝 s₀, ∃ V ∈ 𝓝 t₀, ∀ s ∈ U, ∀ t ∈ V,
    ⟪(γ₁ s).val.1, T₀⟫ = ⟪(γ₂ t).val.1, T₀⟫ →
      ⟪(γ₂ t).val.1, n₀⟫ ≤ ⟪(γ₁ s).val.1, n₀⟫

/-- Definitional unfolding of `SphLiesAbove`. -/
theorem sphLiesAbove_def (γ₁ : ℝ → Sphere2) (s₀ : ℝ) (γ₂ : ℝ → Sphere2) (t₀ : ℝ) :
    SphLiesAbove γ₁ s₀ γ₂ t₀ ↔
      ∃ U ∈ 𝓝 s₀, ∃ V ∈ 𝓝 t₀, ∀ s ∈ U, ∀ t ∈ V,
        ⟪(γ₁ s).val.1, (sphSpeed γ₁ s₀)⁻¹ • deriv (fun s ↦ (γ₁ s).val.1) s₀⟫ =
          ⟪(γ₂ t).val.1, (sphSpeed γ₁ s₀)⁻¹ • deriv (fun s ↦ (γ₁ s).val.1) s₀⟫ →
          ⟪(γ₂ t).val.1, sphNormal γ₁ s₀⟫ ≤ ⟪(γ₁ s).val.1, sphNormal γ₁ s₀⟫ :=
  Iff.rfl

private lemma tendsto_two_mul_normal_div_tangent_sq {γ : ℝ → Sphere2} {a : ℝ}
    {T₀ n₀ : Euc3}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) a)
    (hsp : 0 < sphSpeed γ a)
    (hT₀ : T₀ = (sphSpeed γ a)⁻¹ • deriv (fun s ↦ (γ s).val.1) a)
    (hn₀ : n₀ = sphNormal γ a) :
    Tendsto (fun s ↦ 2 * ⟪(γ s).val.1, n₀⟫ / ⟪(γ s).val.1, T₀⟫ ^ 2)
      (𝓝[≠] a) (𝓝 (sphCurvature γ a)) := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_and_deriv hγ
  let x : ℝ → ℝ := fun s ↦ ⟪(γ s).val.1, T₀⟫
  let y : ℝ → ℝ := fun s ↦ ⟪(γ s).val.1, n₀⟫
  have hx0 : x a = 0 := by
    dsimp only [x]; rw [hT₀, real_inner_smul_right, real_inner_comm,
      inner_deriv_val_eq_zero hd0.differentiableAt, mul_zero]
  have hx_d : HasDerivAt x (sphSpeed γ a) a := by
    have h := hd0.inner ℝ (hasDerivAt_const a T₀)
    refine h.congr_deriv ?_
    rw [inner_zero_right, zero_add, hT₀, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← sphSpeed_def, inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hsp.ne']
  have hy_cd : ContDiffAt ℝ 2 y a := hγ.inner ℝ contDiffAt_const
  have hy0 : y a = 0 := by dsimp only [y]; rw [hn₀, real_inner_comm, inner_sphNormal_val]
  have hy_d1 : deriv y =ᶠ[𝓝 a] fun s ↦ ⟪deriv (fun u ↦ (γ u).val.1) s, n₀⟫ :=
    (hγ.eventually (by simp)).mono fun s hs ↦ by
      have h := ((hs.differentiableAt (by norm_num)).hasDerivAt.inner ℝ
        (hasDerivAt_const s n₀)).deriv
      simpa [y] using h
  have hy1 : deriv y a = 0 := by
    rw [hy_d1.self_of_nhds]; dsimp only
    rw [hn₀, real_inner_comm, inner_sphNormal_deriv]
  have hy2 : deriv (deriv y) a = sphCurvature γ a * sphSpeed γ a ^ 2 := by
    rw [hy_d1.deriv_eq]
    have h := (hd1.inner ℝ (hasDerivAt_const a n₀)).deriv
    simp only [inner_zero_right, zero_add] at h
    rw [h, hn₀, sphCurvature_def, div_mul_cancel₀ _ (pow_ne_zero 2 hsp.ne')]
  have hnum := tendsto_two_mul_div_sq_of_contDiffAt_two hy_cd hy0 hy1
  rw [hy2] at hnum
  have hden : Tendsto (fun s ↦ (x s / (s - a)) ^ 2) (𝓝[≠] a) (𝓝 (sphSpeed γ a ^ 2)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hx_d).pow 2
    refine hs.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    simp [slope, hx0, div_eq_inv_mul]
  have hq := hnum.div hden (pow_ne_zero 2 hsp.ne')
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hsp.ne')] at hq
  refine hq.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  have hsa : s - a ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs)
  simp only [Pi.div_apply]
  dsimp only [x, y]; field_simp [hsa]

/-- Comparison part of the spherical maximum principle: if $\gamma_1$ and $\gamma_2$ are regular
$C^2$ curves meeting tangentially at $\gamma_1(s_0) = \gamma_2(t_0)$ with the same unit normal
$\mathbf{n}_1(s_0) = \mathbf{n}_2(t_0)$ and $\gamma_1 \ge \gamma_2$ locally near $(s_0, t_0)$,
then $\kappa_2(t_0) \le \kappa_1(s_0)$ and $\kappa^\phi_2(t_0) \le \kappa^\phi_1(s_0)$. -/
theorem sph_maximumPrinciple_le (α : ℝ) {γ₁ γ₂ : ℝ → Sphere2} {s₀ t₀ : ℝ}
    (hγ₁ : ContDiffAt ℝ 2 (fun s ↦ (γ₁ s).val.1) s₀)
    (hγ₂ : ContDiffAt ℝ 2 (fun t ↦ (γ₂ t).val.1) t₀)
    (hsp₁ : 0 < sphSpeed γ₁ s₀) (hsp₂ : 0 < sphSpeed γ₂ t₀)
    (hpt : γ₁ s₀ = γ₂ t₀) (hn : sphNormal γ₁ s₀ = sphNormal γ₂ t₀)
    (habove : SphLiesAbove γ₁ s₀ γ₂ t₀) :
    sphCurvature γ₂ t₀ ≤ sphCurvature γ₁ s₀ ∧
      sphWeightedCurvature α γ₂ t₀ ≤ sphWeightedCurvature α γ₁ s₀ := by
  set T₀ : Euc3 := (sphSpeed γ₁ s₀)⁻¹ • deriv (fun s ↦ (γ₁ s).val.1) s₀
  set n₀ : Euc3 := sphNormal γ₁ s₀
  have hT₀_eq₂ : T₀ = (sphSpeed γ₂ t₀)⁻¹ • deriv (fun t ↦ (γ₂ t).val.1) t₀ := by
    rw [show T₀ = (sphSpeed γ₁ s₀)⁻¹ • deriv (fun s ↦ (γ₁ s).val.1) s₀ from rfl,
      unitTangent_eq_neg_cross_normal (hγ₁.differentiableAt (by norm_num)),
      unitTangent_eq_neg_cross_normal (hγ₂.differentiableAt (by norm_num)), hpt,
      show sphNormal γ₁ s₀ = sphNormal γ₂ t₀ from hn]
  let x₁ : ℝ → ℝ := fun s ↦ ⟪(γ₁ s).val.1, T₀⟫
  let y₁ : ℝ → ℝ := fun s ↦ ⟪(γ₁ s).val.1, n₀⟫
  let x₂ : ℝ → ℝ := fun t ↦ ⟪(γ₂ t).val.1, T₀⟫
  let y₂ : ℝ → ℝ := fun t ↦ ⟪(γ₂ t).val.1, n₀⟫
  obtain ⟨U, hU, V, hV, hle⟩ := (sphLiesAbove_def γ₁ s₀ γ₂ t₀).mp habove
  have hx₁_cd : ContDiffAt ℝ 2 x₁ s₀ := hγ₁.inner ℝ contDiffAt_const
  have hx₂_cd : ContDiffAt ℝ 2 x₂ t₀ := hγ₂.inner ℝ contDiffAt_const
  have hx₁0 : x₁ s₀ = 0 := by
    dsimp only [x₁]; rw [show T₀ = _ from rfl, real_inner_smul_right, real_inner_comm,
      inner_deriv_val_eq_zero (hγ₁.differentiableAt (by norm_num)), mul_zero]
  have hx₂0 : x₂ t₀ = 0 := by
    dsimp only [x₂]; rw [hT₀_eq₂, real_inner_smul_right, real_inner_comm,
      inner_deriv_val_eq_zero (hγ₂.differentiableAt (by norm_num)), mul_zero]
  have hx₁_d : HasDerivAt x₁ (sphSpeed γ₁ s₀) s₀ := by
    have h := (hγ₁.differentiableAt (by norm_num)).hasDerivAt.inner ℝ (hasDerivAt_const s₀ T₀)
    refine h.congr_deriv ?_
    rw [inner_zero_right, zero_add, show T₀ = _ from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← sphSpeed_def, inv_mul_eq_div, sq,
      mul_div_cancel_left₀ _ hsp₁.ne']
  have hx₂_d : HasDerivAt x₂ (sphSpeed γ₂ t₀) t₀ := by
    have h := (hγ₂.differentiableAt (by norm_num)).hasDerivAt.inner ℝ (hasDerivAt_const t₀ T₀)
    refine h.congr_deriv ?_
    rw [inner_zero_right, zero_add, hT₀_eq₂, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← sphSpeed_def, inv_mul_eq_div, sq,
      mul_div_cancel_left₀ _ hsp₂.ne']
  have hx₂_deriv_c : ContinuousAt (deriv x₂) t₀ :=
    ((hx₂_cd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).continuousAt
  have hV' : ∀ᶠ t in 𝓝 t₀, t ∈ V := hV
  have hx₂_ev : ∀ᶠ t in 𝓝 t₀,
      t ∈ V ∧ DifferentiableAt ℝ x₂ t ∧ sphSpeed γ₂ t₀ / 2 < deriv x₂ t :=
    hV'.and (((hx₂_cd.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num)).and
      (hx₂_deriv_c.eventually (Ioi_mem_nhds (by rw [hx₂_d.deriv]; linarith))))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hx₂_ev
  have hIcc_ball : Set.Icc t₀ (t₀ + δ / 2) ⊆ Metric.ball t₀ δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hx₂_cont : ContinuousOn x₂ (Set.Icc t₀ (t₀ + δ / 2)) :=
    fun t ht ↦ (hδ_prop (hIcc_ball ht)).2.1.continuousAt.continuousWithinAt
  have hx₂_lb : ∀ t ∈ Set.Ioc t₀ (t₀ + δ / 2), sphSpeed γ₂ t₀ / 2 * (t - t₀) ≤ x₂ t :=
    fun t ht ↦ by
      have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ (t₀ + δ / 2) := Set.Icc_subset_Icc_right ht.2
      obtain ⟨u, hu, hu_eq⟩ := exists_hasDerivAt_eq_slope x₂ (deriv x₂) ht.1
        (hx₂_cont.mono hsub) fun u hu ↦
          (hδ_prop (hIcc_ball (hsub (Ioo_subset_Icc_self hu)))).2.1.hasDerivAt
      have hdu := (hδ_prop (hIcc_ball (hsub (Ioo_subset_Icc_self hu)))).2.2
      rw [hu_eq, hx₂0, sub_zero, lt_div_iff₀ (sub_pos.mpr ht.1)] at hdu
      exact hdu.le
  have hM_pos : 0 < x₂ (t₀ + δ / 2) := by
    have h := hx₂_lb (t₀ + δ / 2) ⟨by linarith, le_rfl⟩
    have hp : 0 < sphSpeed γ₂ t₀ / 2 * (t₀ + δ / 2 - t₀) := by
      rw [add_sub_cancel_left]; positivity
    linarith
  have hIoi_sub : Set.Ioi s₀ ⊆ ({s₀}ᶜ : Set ℝ) := fun _ hs ↦ Set.mem_compl_singleton_iff.mpr hs.ne'
  have hx₁_pos_ev : ∀ᶠ s in 𝓝[>] s₀, 0 < x₁ s := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hx₁_d).mono_left (nhdsWithin_mono s₀ hIoi_sub)
    have hpos := hslope.eventually (Ioi_mem_nhds hsp₁)
    filter_upwards [hpos, self_mem_nhdsWithin] with s hs hgt
    have hgt' : 0 < s - s₀ := sub_pos.mpr hgt
    rw [slope_def_field, hx₁0, sub_zero, lt_div_iff₀ hgt'] at hs
    linarith
  have hx₁_tendsto : Tendsto x₁ (𝓝[>] s₀) (𝓝 0) :=
    hx₁0 ▸ hx₁_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hx₁_lt_ev : ∀ᶠ s in 𝓝[>] s₀, x₁ s < x₂ (t₀ + δ / 2) :=
    hx₁_tendsto.eventually (Iio_mem_nhds hM_pos)
  have hex : ∀ s : ℝ, 0 < x₁ s → x₁ s < x₂ (t₀ + δ / 2) →
      ∃ t ∈ Set.Icc t₀ (t₀ + δ / 2), x₂ t = x₁ s := fun s h1 h2 ↦
    intermediate_value_Icc (by linarith : t₀ ≤ t₀ + δ / 2) hx₂_cont ⟨by linarith [hx₂0], h2.le⟩
  classical
  let τ : ℝ → ℝ := fun s ↦
    if h : 0 < x₁ s ∧ x₁ s < x₂ (t₀ + δ / 2) then (hex s h.1 h.2).choose else t₀
  have hτ_ev : ∀ᶠ s in 𝓝[>] s₀,
      τ s ∈ Set.Ioc t₀ (t₀ + δ / 2) ∧ τ s ∈ V ∧ x₂ (τ s) = x₁ s := by
    filter_upwards [hx₁_pos_ev, hx₁_lt_ev] with s h1 h2
    have hτ_eq : τ s = (hex s h1 h2).choose := by simp [τ, h1, h2]
    have hmem : τ s ∈ Set.Icc t₀ (t₀ + δ / 2) := hτ_eq ▸ (hex s h1 h2).choose_spec.1
    have heq : x₂ (τ s) = x₁ s := hτ_eq ▸ (hex s h1 h2).choose_spec.2
    have hgt : t₀ < τ s := lt_of_le_of_ne hmem.1 fun h ↦ by
      rw [← h, hx₂0] at heq; linarith
    exact ⟨⟨hgt, hmem.2⟩, (hδ_prop (hIcc_ball hmem)).1, heq⟩
  have hτ_tendsto : Tendsto τ (𝓝[>] s₀) (𝓝[≠] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hτ_ev.mono fun s hs ↦ hs.1.1.ne'⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hmul : 0 < sphSpeed γ₂ t₀ / 2 * ε := by positivity
    filter_upwards [hτ_ev, hx₁_tendsto.eventually (Iio_mem_nhds hmul)] with s hs hx_lt
    have hlb := hx₂_lb (τ s) hs.1
    rw [hs.2.2] at hlb
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1.1)]
    nlinarith
  have hcurv₁ : Tendsto (fun s ↦ 2 * y₁ s / x₁ s ^ 2) (𝓝[>] s₀) (𝓝 (sphCurvature γ₁ s₀)) :=
    (tendsto_two_mul_normal_div_tangent_sq hγ₁ hsp₁ rfl rfl).mono_left
      (nhdsWithin_mono s₀ hIoi_sub)
  have hcurv₂ : Tendsto (fun s ↦ 2 * y₂ (τ s) / x₂ (τ s) ^ 2) (𝓝[>] s₀)
      (𝓝 (sphCurvature γ₂ t₀)) :=
    (tendsto_two_mul_normal_div_tangent_sq hγ₂ hsp₂ hT₀_eq₂ hn).comp hτ_tendsto
  have hle_ev : ∀ᶠ s in 𝓝[>] s₀, 2 * y₂ (τ s) / x₂ (τ s) ^ 2 ≤ 2 * y₁ s / x₁ s ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hU, hτ_ev, hx₁_pos_ev] with s hsU hτs hx1p
    have hy_le : y₂ (τ s) ≤ y₁ s := hle s hsU (τ s) hτs.2.1 hτs.2.2.symm
    rw [hτs.2.2]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hk_le : sphCurvature γ₂ t₀ ≤ sphCurvature γ₁ s₀ :=
    le_of_tendsto_of_tendsto hcurv₂ hcurv₁ hle_ev
  refine ⟨hk_le, ?_⟩
  rw [sphWeightedCurvature_def, sphWeightedCurvature_def, hpt,
    show sphNormal γ₁ s₀ = sphNormal γ₂ t₀ from hn]
  exact sub_le_sub_right hk_le _

/-- Local uniqueness part of the spherical maximum principle: two unit-speed $C^2$ curves in
$\mathbb{S}^2$ agreeing at $s_0$ (away from $\{N, -N\}$) with the same unit normal and the same
constant weighted curvature $C$ near $s_0$ coincide on a neighborhood of $s_0$. -/
theorem sph_maximumPrinciple_eq_of_const_weightedCurvature (α C : ℝ)
    {γ₁ γ₂ : ℝ → Sphere2} {s₀ : ℝ}
    (hγ₁ : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 (fun t ↦ (γ₁ t).val.1) s)
    (hγ₂ : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 (fun t ↦ (γ₂ t).val.1) s)
    (hsp₁ : ∀ᶠ s in 𝓝 s₀, sphSpeed γ₁ s = 1)
    (hsp₂ : ∀ᶠ s in 𝓝 s₀, sphSpeed γ₂ s = 1)
    (hpt : γ₁ s₀ = γ₂ s₀)
    (hN : γ₁ s₀ ≠ sphNorthPole) (hS : γ₁ s₀ ≠ -sphNorthPole)
    (hn : sphNormal γ₁ s₀ = sphNormal γ₂ s₀)
    (hw₁ : ∀ᶠ s in 𝓝 s₀, sphWeightedCurvature α γ₁ s = C)
    (hw₂ : ∀ᶠ s in 𝓝 s₀, sphWeightedCurvature α γ₂ s = C) :
    ∀ᶠ s in 𝓝 s₀, γ₁ s = γ₂ s := by
  let crossMap : Euc3 × Euc3 → Euc3 := fun q ↦ q.2.cross q.1
  let dMap : Euc3 → ℝ := fun p ↦ Real.arccos (p 2)
  let xiMap : Euc3 → Euc3 := fun p ↦
    (Real.sin (dMap p))⁻¹ • (p 2 • p - !₂[0, 0, 1])
  let V : Euc3 × Euc3 → Euc3 × Euc3 := fun q ↦
    (q.2, -q.1 + (C + α * ⟪crossMap q, xiMap q.1⟫ / dMap q.1) • crossMap q)
  let X₁ : ℝ → Euc3 × Euc3 := fun s ↦ ((γ₁ s).val.1, deriv (fun t ↦ (γ₁ t).val.1) s)
  let X₂ : ℝ → Euc3 × Euc3 := fun s ↦ ((γ₂ s).val.1, deriv (fun t ↦ (γ₂ t).val.1) s)
  have hV_cd : ContDiffAt ℝ 1 V (X₁ s₀) := by
    have hz := coord_two_mem_Ioo_of_ne_poles hN hS
    have hd_mem := dist_sphNorthPole_mem_Ioo hN hS
    have hd_eq : dMap (X₁ s₀).1 = dist (γ₁ s₀) sphNorthPole := (dist_sphNorthPole (γ₁ s₀)).symm
    have hfst : ContDiffAt ℝ 1 (fun q : Euc3 × Euc3 ↦ q.1) (X₁ s₀) := contDiffAt_fst
    have hsnd : ContDiffAt ℝ 1 (fun q : Euc3 × Euc3 ↦ q.2) (X₁ s₀) := contDiffAt_snd
    have hc1 : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun q : Euc3 × Euc3 ↦ q.1 i) (X₁ s₀) :=
      fun i ↦ (euc3CoordCLM i).contDiff.contDiffAt.comp (X₁ s₀) hfst
    have hc2 : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun q : Euc3 × Euc3 ↦ q.2 i) (X₁ s₀) :=
      fun i ↦ (euc3CoordCLM i).contDiff.contDiffAt.comp (X₁ s₀) hsnd
    have hcross_cd : ContDiffAt ℝ 1 crossMap (X₁ s₀) := by
      rw [show crossMap = fun q : Euc3 × Euc3 ↦
          (q.2 1 * q.1 2 - q.2 2 * q.1 1) • (!₂[1, 0, 0] : Euc3) +
          (q.2 2 * q.1 0 - q.2 0 * q.1 2) • (!₂[0, 1, 0] : Euc3) +
          (q.2 0 * q.1 1 - q.2 1 * q.1 0) • (!₂[0, 0, 1] : Euc3) from
        funext fun q ↦ by dsimp only [crossMap]; rw [cross_euc3, euc3_eq_basis_sum]]
      exact (((((hc2 1).mul (hc1 2)).sub ((hc2 2).mul (hc1 1))).smul contDiffAt_const).add
        ((((hc2 2).mul (hc1 0)).sub ((hc2 0).mul (hc1 2))).smul contDiffAt_const)).add
        ((((hc2 0).mul (hc1 1)).sub ((hc2 1).mul (hc1 0))).smul contDiffAt_const)
    have hd_cd : ContDiffAt ℝ 1 (fun q : Euc3 × Euc3 ↦ dMap q.1) (X₁ s₀) := by
      change ContDiffAt ℝ 1 (Real.arccos ∘ fun q : Euc3 × Euc3 ↦ q.1 2) (X₁ s₀)
      exact (Real.contDiffAt_arccos hz.1.ne' hz.2.ne).comp (X₁ s₀) (hc1 2)
    have hxi_cd : ContDiffAt ℝ 1 (fun q : Euc3 × Euc3 ↦ xiMap q.1) (X₁ s₀) :=
      (hd_cd.sin.inv (hd_eq ▸ (Real.sin_pos_of_mem_Ioo hd_mem).ne')).smul
        (((hc1 2).smul hfst).sub contDiffAt_const)
    have hκ_cd : ContDiffAt ℝ 1
        (fun q : Euc3 × Euc3 ↦ C + α * ⟪crossMap q, xiMap q.1⟫ / dMap q.1) (X₁ s₀) :=
      contDiffAt_const.add
        ((contDiffAt_const.mul (hcross_cd.inner ℝ hxi_cd)).div hd_cd (hd_eq ▸ hd_mem.1.ne'))
    exact hsnd.prodMk (hfst.neg.add (hκ_cd.smul hcross_cd))
  obtain ⟨K, S, hS_nhds, hV_lip⟩ := hV_cd.exists_lipschitzOnWith
  have hX_eq : X₁ s₀ = X₂ s₀ := by
    have hd1 := unitTangent_eq_neg_cross_normal (hγ₁.self_of_nhds.differentiableAt (by norm_num))
    have hd2 := unitTangent_eq_neg_cross_normal (hγ₂.self_of_nhds.differentiableAt (by norm_num))
    rw [hsp₁.self_of_nhds, inv_one, one_smul] at hd1
    rw [hsp₂.self_of_nhds, inv_one, one_smul] at hd2
    ext1
    · exact congrArg (fun p : Sphere2 ↦ p.val.1) hpt
    · dsimp only [X₁, X₂]; rw [hd1, hd2, hpt, hn]
  have hode : ∀ {γ : ℝ → Sphere2},
      (∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 (fun t ↦ (γ t).val.1) s) →
      (∀ᶠ s in 𝓝 s₀, sphSpeed γ s = 1) →
      (∀ᶠ s in 𝓝 s₀, sphWeightedCurvature α γ s = C) →
      ((γ s₀).val.1, deriv (fun t ↦ (γ t).val.1) s₀) = X₁ s₀ →
      ∀ᶠ s in 𝓝 s₀,
        HasDerivAt (fun t ↦ ((γ t).val.1, deriv (fun u ↦ (γ u).val.1) t))
          (V ((γ s).val.1, deriv (fun u ↦ (γ u).val.1) s)) s ∧
        ((γ s).val.1, deriv (fun u ↦ (γ u).val.1) s) ∈ S := by
    intro γ hγ hsp hw hX0
    have hcont : ContinuousAt (fun t ↦ ((γ t).val.1, deriv (fun u ↦ (γ u).val.1) t)) s₀ := by
      obtain ⟨hd0, hd1⟩ := hasDerivAt_and_deriv hγ.self_of_nhds
      exact hd0.continuousAt.prodMk hd1.continuousAt
    have hS_ev : ∀ᶠ s in 𝓝 s₀, ((γ s).val.1, deriv (fun u ↦ (γ u).val.1) s) ∈ S :=
      hcont.preimage_mem_nhds (hX0.symm ▸ hS_nhds)
    have hsp_ev2 : ∀ᶠ s in 𝓝 s₀, ∀ᶠ u in 𝓝 s, sphSpeed γ u = 1 := hsp.eventually_nhds
    filter_upwards [hγ, hsp, hsp_ev2, hw, hS_ev] with s hγs hsps hspu hws hSs
    refine ⟨?_, hSs⟩
    obtain ⟨hd0, hd1⟩ := hasDerivAt_and_deriv hγs
    refine HasDerivAt.prodMk hd0 ?_
    refine hd1.congr_deriv ?_
    let p : ℝ → Euc3 := fun t ↦ (γ t).val.1
    have hp_norm : ‖p s‖ = 1 := (γ s).norm_val
    have hd1_norm : ‖deriv p s‖ = 1 := by simpa [sphSpeed_def, p] using hsps
    have hn_norm : ‖sphNormal γ s‖ = 1 :=
      norm_sphNormal (by rw [hsps]; norm_num) hd0.differentiableAt
    have hdp0 : ⟪deriv p s, p s⟫ = 0 := inner_deriv_val_eq_zero hd0.differentiableAt
    have hpd1 : ⟪p s, deriv p s⟫ = 0 := (real_inner_comm _ _).trans hdp0
    have hpn : ⟪p s, sphNormal γ s⟫ = 0 := (real_inner_comm _ _).trans (inner_sphNormal_val γ s)
    have hd1n : ⟪deriv p s, sphNormal γ s⟫ = 0 :=
      (real_inner_comm _ _).trans (inner_sphNormal_deriv γ s)
    have h_p : ⟪deriv (deriv p) s, p s⟫ = -1 := by
      have h := inner_secondDeriv_val_eq hγs; rw [hsps, one_pow] at h; exact h
    have h_d1 : ⟪deriv (deriv p) s, deriv p s⟫ = 0 := by
      have hev1 : (fun u ↦ ⟪deriv p u, deriv p u⟫) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
        hspu.mono fun u hu ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq, ← sphSpeed_def, hu, one_pow]
      have hi := (hd1.inner ℝ hd1).deriv
      rw [hev1.deriv_eq, deriv_const] at hi
      have hcomm : ⟪deriv p s, deriv (deriv p) s⟫ = ⟪deriv (deriv p) s, deriv p s⟫ :=
        real_inner_comm _ _
      rw [hcomm] at hi; linarith
    have h_n : ⟪deriv (deriv p) s, sphNormal γ s⟫ = sphCurvature γ s := by
      rw [sphCurvature_def, hsps, one_pow, div_one]
    have hd2_exp : deriv (deriv p) s = -p s + sphCurvature γ s • sphNormal γ s := by
      have hexp := euc3_orthonormal_expansion hp_norm hd1_norm hn_norm hpd1 hpn hd1n
        (deriv (deriv p) s)
      rw [h_p, h_d1, h_n, zero_smul, add_zero, neg_one_smul] at hexp; exact hexp
    have hn_eq : crossMap (p s, deriv p s) = sphNormal γ s := by
      simp [crossMap, sphNormal_def, hsps, p]
    have hd_eq : dMap (p s) = dist (γ s) sphNorthPole := (dist_sphNorthPole (γ s)).symm
    have hxi_eq : xiMap (p s) = sphRayTangent (γ s) := by
      rw [sphRayTangent_def, inner_sphNorthPole, coe_sphNorthPole]
      simp [xiMap, hd_eq, p]
    have hk_eq : C + α * ⟪crossMap (p s, deriv p s), xiMap (p s)⟫ / dMap (p s) =
        sphCurvature γ s := by
      rw [hn_eq, hxi_eq, hd_eq, ← hws, sphWeightedCurvature_def]; ring
    dsimp only [V, p] at hk_eq hd2_exp hn_eq ⊢
    rw [hk_eq, hn_eq, hd2_exp]
  have hX_ev : X₁ =ᶠ[𝓝 s₀] X₂ := ODE_solution_unique_of_eventually
    (Eventually.of_forall fun _ ↦ hV_lip)
    (hode hγ₁ hsp₁ hw₁ rfl)
    (hode hγ₂ hsp₂ hw₂ hX_eq.symm)
    hX_eq
  filter_upwards [hX_ev] with s hs
  ext i
  exact congrArg (fun q : Euc3 × Euc3 ↦ q.1 i) hs

private lemma sphNormal_circle_eq_sphRayTangent {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) (v₀ : ℝ) :
    sphNormal (fun t ↦ sphPsi r t) v₀ = sphRayTangent (sphPsi r v₀) := by
  have hsin := Real.sin_pos_of_mem_Ioo hr
  have hspd : sphSpeed (fun t ↦ sphPsi r t) v₀ = Real.sin r := by
    rw [sphSpeed_sphPsi (u := fun _ ↦ r) (v := fun s ↦ s) (fun _ ↦ rfl) (differentiableAt_const r)
      differentiableAt_id]
    simp [Real.sqrt_sq hsin.le]
  have hn1 : ‖sphNormal (fun t ↦ sphPsi r t) v₀‖ = 1 :=
    norm_sphNormal (hspd ▸ hsin.ne')
      ((contDiffAt_sphPsi contDiffAt_const contDiffAt_id).differentiableAt (by norm_num))
  have hxi1 : ‖sphRayTangent (sphPsi r v₀)‖ = 1 :=
    norm_sphRayTangent (sphPsi_ne_poles_of_mem_Ioo hr v₀).1 (sphPsi_ne_poles_of_mem_Ioo hr v₀).2
  have hin : ⟪sphNormal (fun t ↦ sphPsi r t) v₀, sphRayTangent (sphPsi r v₀)⟫ = 1 :=
    inner_sphNormal_sphRayTangent_circle_northPole hr v₀
  have hin' : ⟪sphRayTangent (sphPsi r v₀), sphNormal (fun t ↦ sphPsi r t) v₀⟫ = 1 :=
    (real_inner_comm _ _).trans hin
  have hsq : ‖sphNormal (fun t ↦ sphPsi r t) v₀ - sphRayTangent (sphPsi r v₀)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn1, hxi1, hin, hin']; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma sphLiesAbove_circle_of_localExtremum {γ C : ℝ → Sphere2} {s₀ t₀ r ε : ℝ}
    (hr : r ∈ Set.Ioo 0 Real.pi) (hε : ε = 1 ∨ ε = -1)
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) s₀)
    (hC : ContDiffAt ℝ 2 (fun t ↦ (C t).val.1) t₀)
    (hsp : 0 < sphSpeed γ s₀)
    (hpt : γ s₀ = C t₀)
    (hr_eq : dist (γ s₀) sphNorthPole = r)
    (hn_eq : sphNormal γ s₀ = ε • sphRayTangent (γ s₀))
    (hC_rad : ∀ t, (C t).val.1 2 = Real.cos r)
    (hside : ∀ᶠ s in 𝓝 s₀, 0 ≤ ε * (Real.cos r - (γ s).val.1 2)) :
    SphLiesAbove γ s₀ C t₀ := by
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_mem_Ioo hr
  set p₀ : Euc3 := (γ s₀).val.1
  set T₀ : Euc3 := (sphSpeed γ s₀)⁻¹ • deriv (fun s ↦ (γ s).val.1) s₀
  set n₀ : Euc3 := sphNormal γ s₀
  have hp_norm : ‖p₀‖ = 1 := (γ s₀).norm_val
  have hT_norm : ‖T₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsp.le), ← sphSpeed_def,
      inv_mul_cancel₀ hsp.ne']
  have hn_norm : ‖n₀‖ = 1 := norm_sphNormal hsp.ne' (hγ.differentiableAt (by norm_num))
  have hpT : ⟪p₀, T₀⟫ = 0 := by
    dsimp only [p₀, T₀]
    rw [real_inner_smul_right, real_inner_comm,
      inner_deriv_val_eq_zero (hγ.differentiableAt (by norm_num)), mul_zero]
  have hpn : ⟪p₀, n₀⟫ = 0 := (real_inner_comm _ _).trans (inner_sphNormal_val γ s₀)
  have hTn : ⟪T₀, n₀⟫ = 0 := by
    dsimp only [T₀, n₀]
    rw [real_inner_smul_left, real_inner_comm, inner_sphNormal_deriv, mul_zero]
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hN_formula : (sphNorthPole.val : Euc3) =
      Real.cos r • p₀ - (ε * Real.sin r) • n₀ := by
    have hxi := sphRayTangent_def (γ s₀)
    rw [hr_eq, inner_sphNorthPole] at hxi
    have hp02 : p₀ 2 = Real.cos r := by
      have h := dist_sphNorthPole (γ s₀); rw [hr_eq] at h
      have hle : |(γ s₀).val.1 2| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        have hsq := (norm_sq_euc3 p₀).symm.trans (by rw [hp_norm, one_pow])
        nlinarith [sq_nonneg (p₀ 0), sq_nonneg (p₀ 1)]
      rw [h, Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2]
    have hsm : Real.sin r • sphRayTangent (γ s₀) = Real.cos r • p₀ - (sphNorthPole.val : Euc3) := by
      rw [hxi, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, ← hp02]
    have hεn : ε • n₀ = sphRayTangent (γ s₀) := by
      rw [show n₀ = ε • sphRayTangent (γ s₀) from hn_eq, smul_smul,
        show ε * ε = 1 by nlinarith [hε_sq], one_smul]
    rw [← hεn, smul_smul, mul_comm] at hsm
    exact eq_sub_of_add_eq' (add_eq_of_eq_sub hsm)
  have hcoord2 : ∀ q : Sphere2,
      (q.val : Euc3) 2 = Real.cos r * ⟪(q.val : Euc3), p₀⟫ -
        ε * Real.sin r * ⟪(q.val : Euc3), n₀⟫ := fun q ↦ by
    rw [← inner_sphNorthPole, hN_formula, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right]
  have hU_ev : ∀ᶠ s in 𝓝 s₀,
      0 ≤ ε * (Real.cos r - (γ s).val.1 2) ∧
      (1 : ℝ) / 2 < ⟪(γ s).val.1, p₀⟫ ∧ |⟪(γ s).val.1, n₀⟫| < Real.sin r / 2 := by
    have hz1 : ContinuousAt (fun s ↦ ⟪(γ s).val.1, p₀⟫) s₀ :=
      hγ.continuousAt.inner continuousAt_const
    have hy1 : ContinuousAt (fun s ↦ |⟪(γ s).val.1, n₀⟫|) s₀ :=
      (hγ.continuousAt.inner continuousAt_const).abs
    have hz10 : ⟪(γ s₀).val.1, p₀⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hp_norm, one_pow]
    have hy10 : |⟪(γ s₀).val.1, n₀⟫| = 0 := by rw [hpn, abs_zero]
    exact hside.and ((hz1.eventually (Ioi_mem_nhds (by linarith))).and
      (hy1.eventually (Iio_mem_nhds (by linarith))))
  have hV_ev : ∀ᶠ t in 𝓝 t₀,
      (1 : ℝ) / 2 < ⟪(C t).val.1, p₀⟫ ∧ |⟪(C t).val.1, n₀⟫| < Real.sin r / 2 := by
    have hz2 : ContinuousAt (fun t ↦ ⟪(C t).val.1, p₀⟫) t₀ :=
      hC.continuousAt.inner continuousAt_const
    have hy2 : ContinuousAt (fun t ↦ |⟪(C t).val.1, n₀⟫|) t₀ :=
      (hC.continuousAt.inner continuousAt_const).abs
    have hz20 : ⟪(C t₀).val.1, p₀⟫ = 1 := by
      rw [← hpt, real_inner_self_eq_norm_sq, hp_norm, one_pow]
    have hy20 : |⟪(C t₀).val.1, n₀⟫| = 0 := by rw [← hpt, hpn, abs_zero]
    exact (hz2.eventually (Ioi_mem_nhds (by linarith))).and
      (hy2.eventually (Iio_mem_nhds (by linarith)))
  rw [sphLiesAbove_def]
  refine ⟨_, hU_ev, _, hV_ev, fun s hs t ht hx_eq ↦ ?_⟩
  set z₁ := ⟪(γ s).val.1, p₀⟫; set y₁ := ⟪(γ s).val.1, n₀⟫
  set z₂ := ⟪(C t).val.1, p₀⟫; set y₂ := ⟪(C t).val.1, n₀⟫
  have hsq1 : z₁ ^ 2 + ⟪(γ s).val.1, T₀⟫ ^ 2 + y₁ ^ 2 = 1 := by
    rw [norm_sq_euc3_orthonormal hp_norm hT_norm hn_norm hpT hpn hTn, (γ s).norm_val, one_pow]
  have hsq2 : z₂ ^ 2 + ⟪(C t).val.1, T₀⟫ ^ 2 + y₂ ^ 2 = 1 := by
    rw [norm_sq_euc3_orthonormal hp_norm hT_norm hn_norm hpT hpn hTn, (C t).norm_val, one_pow]
  have hdiff_sq : (z₁ - z₂) * (z₁ + z₂) = -(y₁ - y₂) * (y₁ + y₂) := by
    rw [hx_eq] at hsq1; linear_combination hsq1 - hsq2
  have hineq : 0 ≤ ε * (Real.cos r * (z₂ - z₁) + ε * Real.sin r * (y₁ - y₂)) := by
    have h1 := hs.1
    rw [← hC_rad t, hcoord2 (C t), hcoord2 (γ s)] at h1
    convert h1 using 1; ring
  have hineq' : 0 ≤ (y₁ - y₂) * ((z₁ + z₂) * Real.sin r + ε * (y₁ + y₂) * Real.cos r) := by
    have hmul := mul_nonneg hineq (show 0 ≤ z₁ + z₂ by linarith [hs.2.1, ht.1])
    have hlin : (y₁ - y₂) * ((z₁ + z₂) * Real.sin r + ε * (y₁ + y₂) * Real.cos r) =
        ε * (Real.cos r * (z₂ - z₁) + ε * Real.sin r * (y₁ - y₂)) * (z₁ + z₂) +
        ε * Real.cos r * ((z₁ - z₂) * (z₁ + z₂) + (y₁ - y₂) * (y₁ + y₂)) -
        (y₁ - y₂) * (z₁ + z₂) * Real.sin r * (ε ^ 2 - 1) := by ring
    rw [hlin, hdiff_sq, hε_sq]; linarith
  have hfac_pos : 0 < (z₁ + z₂) * Real.sin r + ε * (y₁ + y₂) * Real.cos r := by
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hcos_le : |Real.cos r| ≤ 1 := Real.abs_cos_le_one r
    have hterm_le : |ε * (y₁ + y₂) * Real.cos r| ≤ |y₁| + |y₂| := by
      rw [abs_mul, abs_mul, hε_abs, one_mul]
      calc |y₁ + y₂| * |Real.cos r| ≤ |y₁ + y₂| * 1 :=
            mul_le_mul_of_nonneg_left hcos_le (abs_nonneg _)
        _ = |y₁ + y₂| := mul_one _
        _ ≤ |y₁| + |y₂| := abs_add_le y₁ y₂
    have hlt1 : |y₁| + |y₂| < Real.sin r := by linarith [hs.2.2, ht.2]
    have hgt1 : Real.sin r < (z₁ + z₂) * Real.sin r := by nlinarith [hs.2.1, ht.1]
    linarith [(abs_le.mp hterm_le).1]
  have hy_sub : 0 ≤ y₁ - y₂ := nonneg_of_mul_nonneg_left hineq' hfac_pos
  linarith

private lemma sphNormal_eq_pos_or_neg_rayTangent_of_localExtr {γ : ℝ → Sphere2} {s₀ : ℝ}
    (hN : γ s₀ ≠ sphNorthPole) (hS : γ s₀ ≠ -sphNorthPole)
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) s₀)
    (hsp : 0 < sphSpeed γ s₀)
    (hextr : IsLocalExtr (fun s ↦ dist (γ s) sphNorthPole) s₀) :
    sphNormal γ s₀ = sphRayTangent (γ s₀) ∨ sphNormal γ s₀ = -sphRayTangent (γ s₀) := by
  have hdiff := hγ.differentiableAt (by norm_num)
  have horth_d : ⟪deriv (fun s ↦ (γ s).val.1) s₀, sphRayTangent (γ s₀)⟫ = 0 :=
    hextr.hasDerivAt_eq_zero (hasDerivAt_dist_sphNorthPole hN hS hdiff)
  set p₀ : Euc3 := (γ s₀).val.1
  set T₀ : Euc3 := (sphSpeed γ s₀)⁻¹ • deriv (fun s ↦ (γ s).val.1) s₀
  set n₀ : Euc3 := sphNormal γ s₀
  set ξ₀ : Euc3 := sphRayTangent (γ s₀)
  have hp_norm : ‖p₀‖ = 1 := (γ s₀).norm_val
  have hT_norm : ‖T₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsp.le), ← sphSpeed_def,
      inv_mul_cancel₀ hsp.ne']
  have hn_norm : ‖n₀‖ = 1 := norm_sphNormal hsp.ne' hdiff
  have hpT : ⟪p₀, T₀⟫ = 0 := by
    dsimp only [p₀, T₀]
    rw [real_inner_smul_right, real_inner_comm, inner_deriv_val_eq_zero hdiff, mul_zero]
  have hpn : ⟪p₀, n₀⟫ = 0 := (real_inner_comm _ _).trans (inner_sphNormal_val γ s₀)
  have hTn : ⟪T₀, n₀⟫ = 0 := by
    dsimp only [T₀, n₀]; rw [real_inner_smul_left, real_inner_comm, inner_sphNormal_deriv, mul_zero]
  have hξp : ⟪ξ₀, p₀⟫ = 0 := inner_sphRayTangent_val (γ s₀)
  have hξT : ⟪ξ₀, T₀⟫ = 0 := by
    dsimp only [ξ₀, T₀]; rw [real_inner_smul_right, real_inner_comm, horth_d, mul_zero]
  have hexp := euc3_orthonormal_expansion hp_norm hT_norm hn_norm hpT hpn hTn ξ₀
  rw [hξp, hξT, zero_smul, zero_smul, zero_add, zero_add] at hexp
  have hsq : ⟪ξ₀, n₀⟫ ^ 2 = 1 := by
    have h1 := norm_sphRayTangent hN hS
    have h2 : ‖⟪ξ₀, n₀⟫ • n₀‖ ^ 2 = ⟪ξ₀, n₀⟫ ^ 2 := by
      rw [norm_smul, hn_norm, mul_one, Real.norm_eq_abs, sq_abs]
    rw [← hexp, h1, one_pow] at h2; exact h2.symm
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left; rw [h1, one_smul] at hexp; exact hexp.symm
  · right; rw [h1, neg_one_smul] at hexp; exact neg_eq_iff_eq_neg.mp hexp.symm

/-- At a local maximum $s_0$ of $s \mapsto d(\gamma(s), N)$ along an $\alpha$-stationary spherical
curve (with $\gamma(s_0) \notin \{N, -N\}$), we have $\alpha \le -r \cot r$ where
$r = d(\gamma(s_0), N)$. -/
theorem sph_alpha_le_of_localMax_dist {α : ℝ} {γ : ℝ → Sphere2} {s₀ : ℝ}
    (hN : γ s₀ ≠ sphNorthPole) (hS : γ s₀ ≠ -sphNorthPole)
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) s₀)
    (hsp : 0 < sphSpeed γ s₀)
    (hw : sphWeightedCurvature α γ s₀ = 0)
    (hmax : IsLocalMax (fun s ↦ dist (γ s) sphNorthPole) s₀) :
    α ≤ -dist (γ s₀) sphNorthPole * Real.cot (dist (γ s₀) sphNorthPole) := by
  set r : ℝ := dist (γ s₀) sphNorthPole
  have hr : r ∈ Set.Ioo 0 Real.pi := dist_sphNorthPole_mem_Ioo hN hS
  obtain ⟨u₀, hu₀, v₀, hv₀⟩ := exists_sphPsi_eq_of_ne_poles hN hS
  have hu₀_eq : u₀ = r := by
    have h := dist_sphPsi_northPole hu₀.1.le hu₀.2.le v₀
    rw [hv₀] at h; exact h.symm
  rw [hu₀_eq] at hv₀
  have hmain : ∀ {γ' : ℝ → Sphere2},
      γ' s₀ = γ s₀ →
      ContDiffAt ℝ 2 (fun s ↦ (γ' s).val.1) s₀ →
      0 < sphSpeed γ' s₀ →
      sphWeightedCurvature α γ' s₀ = 0 →
      IsLocalMax (fun s ↦ dist (γ' s) sphNorthPole) s₀ →
      sphNormal γ' s₀ = -sphRayTangent (γ' s₀) →
      α ≤ -r * Real.cot r := by
    intro γ' hpt' hγ' hsp' hw' hmax' hn'
    let C : ℝ → Sphere2 := fun t ↦ sphPsi r (-t)
    have hC_pt : γ' s₀ = C (-v₀) := by simp [C, hpt', hv₀]
    have hC_cd : ContDiffAt ℝ 2 (fun t ↦ (C t).val.1) (-v₀) :=
      contDiffAt_sphPsi contDiffAt_const contDiffAt_id.neg
    have hC_sp : 0 < sphSpeed C (-v₀) := by
      have h := sphSpeed_rev (fun t ↦ sphPsi r t) 0 (-v₀)
      simp only [zero_sub, neg_neg] at h
      rw [show C = fun t ↦ sphPsi r (-t) from rfl, h,
        sphSpeed_sphPsi (u := fun _ ↦ r) (v := fun s ↦ s) (fun _ ↦ rfl) (differentiableAt_const r)
          differentiableAt_id]
      simp [Real.sqrt_sq (Real.sin_pos_of_mem_Ioo hr).le, Real.sin_pos_of_mem_Ioo hr]
    have hC_n : sphNormal γ' s₀ = sphNormal C (-v₀) := by
      have h := sphNormal_rev (fun t ↦ sphPsi r t) 0 (-v₀)
      simp only [zero_sub, neg_neg] at h
      rw [show C = fun t ↦ sphPsi r (-t) from rfl, h,
        sphNormal_circle_eq_sphRayTangent hr v₀, hn', hpt', hv₀]
    have hside : ∀ᶠ s in 𝓝 s₀, 0 ≤ (-1 : ℝ) * (Real.cos r - (γ' s).val.1 2) :=
      hmax'.mono fun s hs ↦ by
        have hd_le : dist (γ' s) sphNorthPole ≤ r := by simpa [r, hpt'] using hs
        have hcos_le : Real.cos r ≤ Real.cos (dist (γ' s) sphNorthPole) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨dist_nonneg, by rw [dist_sphNorthPole]; exact Real.arccos_le_pi _⟩
            ⟨hr.1.le, hr.2.le⟩ hd_le
        rw [cos_dist_sphNorthPole (γ' s)] at hcos_le; linarith
    have habove : SphLiesAbove γ' s₀ C (-v₀) :=
      sphLiesAbove_circle_of_localExtremum hr (Or.inr rfl) hγ' hC_cd hsp' hC_pt
        (by rw [hpt']) (by simpa using hn')
        (fun t ↦ by simp [C, coe_sphPsi, sphPsiVec_apply_two]) hside
    have hle := (sph_maximumPrinciple_le α hγ' hC_cd hsp' hC_sp hC_pt hC_n habove).2
    rw [hw', sphWeightedCurvature_circle_inward α hr (-v₀)] at hle
    have hmul := (div_le_iff₀ hr.1).mp hle
    linarith
  rcases sphNormal_eq_pos_or_neg_rayTangent_of_localExtr hN hS hγ hsp (Or.inr hmax) with hn | hn
  · let γ' : ℝ → Sphere2 := fun s ↦ γ (2 * s₀ - s)
    have hpt' : γ' s₀ = γ s₀ := by simp [γ', two_mul]
    have hγ' : ContDiffAt ℝ 2 (fun s ↦ (γ' s).val.1) s₀ :=
      (contDiffAt_rev_iff (fun s ↦ (γ s).val.1) (2 * s₀) s₀).mpr (by simpa [two_mul] using hγ)
    have hsp' : 0 < sphSpeed γ' s₀ := by
      simpa [γ', sphSpeed_rev, two_mul] using hsp
    have hw' : sphWeightedCurvature α γ' s₀ = 0 := by
      simp [γ', sphWeightedCurvature_rev, two_mul, hw]
    have hmax' : IsLocalMax (fun s ↦ dist (γ' s) sphNorthPole) s₀ := by
      have hcont : Tendsto (fun s : ℝ ↦ 2 * s₀ - s) (𝓝 s₀) (𝓝 s₀) := by
        have hc : ContinuousAt (fun s : ℝ ↦ 2 * s₀ - s) s₀ :=
          continuousAt_const.sub continuousAt_id
        simpa [two_mul] using hc.tendsto
      exact (hcont.eventually hmax).mono fun s hs ↦ by simpa [γ', two_mul] using hs
    have hn' : sphNormal γ' s₀ = -sphRayTangent (γ' s₀) := by
      simp [γ', sphNormal_rev, two_mul, hn]
    exact hmain hpt' hγ' hsp' hw' hmax' hn'
  · exact hmain rfl hγ hsp hw hmax hn

/-- At a local minimum $s_0$ of $s \mapsto d(\gamma(s), N)$ along an $\alpha$-stationary spherical
curve (with $\gamma(s_0) \notin \{N, -N\}$), we have $-r \cot r \le \alpha$ where
$r = d(\gamma(s_0), N)$. -/
theorem sph_alpha_ge_of_localMin_dist {α : ℝ} {γ : ℝ → Sphere2} {s₀ : ℝ}
    (hN : γ s₀ ≠ sphNorthPole) (hS : γ s₀ ≠ -sphNorthPole)
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) s₀)
    (hsp : 0 < sphSpeed γ s₀)
    (hw : sphWeightedCurvature α γ s₀ = 0)
    (hmin : IsLocalMin (fun s ↦ dist (γ s) sphNorthPole) s₀) :
    -dist (γ s₀) sphNorthPole * Real.cot (dist (γ s₀) sphNorthPole) ≤ α := by
  set r : ℝ := dist (γ s₀) sphNorthPole
  have hr : r ∈ Set.Ioo 0 Real.pi := dist_sphNorthPole_mem_Ioo hN hS
  obtain ⟨u₀, hu₀, v₀, hv₀⟩ := exists_sphPsi_eq_of_ne_poles hN hS
  have hu₀_eq : u₀ = r := by
    have h := dist_sphPsi_northPole hu₀.1.le hu₀.2.le v₀
    rw [hv₀] at h; exact h.symm
  rw [hu₀_eq] at hv₀
  have hmain : ∀ {γ' : ℝ → Sphere2},
      γ' s₀ = γ s₀ →
      ContDiffAt ℝ 2 (fun s ↦ (γ' s).val.1) s₀ →
      0 < sphSpeed γ' s₀ →
      sphWeightedCurvature α γ' s₀ = 0 →
      IsLocalMin (fun s ↦ dist (γ' s) sphNorthPole) s₀ →
      sphNormal γ' s₀ = sphRayTangent (γ' s₀) →
      -r * Real.cot r ≤ α := by
    intro γ' hpt' hγ' hsp' hw' hmin' hn'
    let C : ℝ → Sphere2 := fun t ↦ sphPsi r t
    have hC_pt : γ' s₀ = C v₀ := by simp [C, hpt', hv₀]
    have hC_cd : ContDiffAt ℝ 2 (fun t ↦ (C t).val.1) v₀ :=
      contDiffAt_sphPsi contDiffAt_const contDiffAt_id
    have hC_sp : 0 < sphSpeed C v₀ := by
      rw [show C = fun t ↦ sphPsi r t from rfl,
        sphSpeed_sphPsi (u := fun _ ↦ r) (v := fun s ↦ s) (fun _ ↦ rfl) (differentiableAt_const r)
          differentiableAt_id]
      simp [Real.sqrt_sq (Real.sin_pos_of_mem_Ioo hr).le, Real.sin_pos_of_mem_Ioo hr]
    have hC_n : sphNormal γ' s₀ = sphNormal C v₀ := by
      rw [show C = fun t ↦ sphPsi r t from rfl,
        sphNormal_circle_eq_sphRayTangent hr v₀, hn', hpt', hv₀]
    have hside : ∀ᶠ s in 𝓝 s₀, 0 ≤ (1 : ℝ) * (Real.cos r - (γ' s).val.1 2) :=
      hmin'.mono fun s hs ↦ by
        have hd_ge : r ≤ dist (γ' s) sphNorthPole := by simpa [r, hpt'] using hs
        have hcos_le : Real.cos (dist (γ' s) sphNorthPole) ≤ Real.cos r :=
          Real.strictAntiOn_cos.antitoneOn ⟨hr.1.le, hr.2.le⟩
            ⟨dist_nonneg, by rw [dist_sphNorthPole]; exact Real.arccos_le_pi _⟩ hd_ge
        rw [cos_dist_sphNorthPole (γ' s)] at hcos_le; linarith
    have habove : SphLiesAbove γ' s₀ C v₀ :=
      sphLiesAbove_circle_of_localExtremum hr (Or.inl rfl) hγ' hC_cd hsp' hC_pt
        (by rw [hpt']) (by simpa using hn')
        (fun t ↦ by simp [C, coe_sphPsi, sphPsiVec_apply_two]) hside
    have hle := (sph_maximumPrinciple_le α hγ' hC_cd hsp' hC_sp hC_pt hC_n habove).2
    rw [hw', sphWeightedCurvature_circle_outward α hr v₀] at hle
    have hmul := (div_le_iff₀ hr.1).mp hle
    linarith
  rcases sphNormal_eq_pos_or_neg_rayTangent_of_localExtr hN hS hγ hsp (Or.inl hmin) with hn | hn
  · exact hmain rfl hγ hsp hw hmin hn
  · let γ' : ℝ → Sphere2 := fun s ↦ γ (2 * s₀ - s)
    have hpt' : γ' s₀ = γ s₀ := by simp [γ', two_mul]
    have hγ' : ContDiffAt ℝ 2 (fun s ↦ (γ' s).val.1) s₀ :=
      (contDiffAt_rev_iff (fun s ↦ (γ s).val.1) (2 * s₀) s₀).mpr (by simpa [two_mul] using hγ)
    have hsp' : 0 < sphSpeed γ' s₀ := by
      simpa [γ', sphSpeed_rev, two_mul] using hsp
    have hw' : sphWeightedCurvature α γ' s₀ = 0 := by
      simp [γ', sphWeightedCurvature_rev, two_mul, hw]
    have hmin' : IsLocalMin (fun s ↦ dist (γ' s) sphNorthPole) s₀ := by
      have hcont : Tendsto (fun s : ℝ ↦ 2 * s₀ - s) (𝓝 s₀) (𝓝 s₀) := by
        have hc : ContinuousAt (fun s : ℝ ↦ 2 * s₀ - s) s₀ :=
          continuousAt_const.sub continuousAt_id
        simpa [two_mul] using hc.tendsto
      exact (hcont.eventually hmin).mono fun s hs ↦ by simpa [γ', two_mul] using hs
    have hn' : sphNormal γ' s₀ = sphRayTangent (γ' s₀) := by
      simp [γ', sphNormal_rev, two_mul, hn]
    exact hmain hpt' hγ' hsp' hw' hmin' hn'

/-! ### 3. Closed Stationary Curves in Open Hemispheres -/

private lemma continuous_dist_sphNorthPole_of_contDiff {γ : ℝ → Sphere2} {I : Set ℝ}
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) :
    ContinuousOn (fun s ↦ dist (γ s) sphNorthPole) I := by
  intro t ht
  have hdist_eq : (fun s ↦ dist (γ s) sphNorthPole) = fun s ↦ Real.arccos ((γ s).val.1 2) :=
    funext fun s ↦ dist_sphNorthPole (γ s)
  rw [hdist_eq]
  exact (Real.continuous_arccos.continuousAt.comp
    ((euc3CoordCLM 2).continuous.continuousAt.comp (hγ t ht).continuousAt)).continuousWithinAt

/-- Every closed (periodic) $\alpha$-stationary curve contained in the open upper hemisphere
`upperHemisphere` satisfies $\alpha < 0$. -/
theorem spherical_closed_stationary_upperHemisphere_alpha_neg
    {α L : ℝ} (hL : 0 < L) {γ : ℝ → Sphere2}
    (hper : Function.Periodic γ L)
    (hstat : IsSphericalStationary α γ Set.univ)
    (hupper : ∀ t : ℝ, γ t ∈ upperHemisphere) :
    α < 0 := by
  have hstat' := (isSphericalStationary_def α γ Set.univ).mp hstat
  have hcont : ContinuousOn (fun s ↦ dist (γ s) sphNorthPole) (Set.Icc 0 L) :=
    (continuous_dist_sphNorthPole_of_contDiff hstat'.2.1).mono (Set.subset_univ _)
  obtain ⟨s₀, -, hmax_Icc⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hL.le⟩ hcont
  have hmax_all : ∀ s : ℝ, dist (γ s) sphNorthPole ≤ dist (γ s₀) sphNorthPole := fun s ↦ by
    obtain ⟨y, hy, hγy⟩ := hper.exists_mem_Ico₀ hL s
    rw [hγy]; exact hmax_Icc (Ico_subset_Icc_self hy)
  have hmax : IsLocalMax (fun s ↦ dist (γ s) sphNorthPole) s₀ :=
    Eventually.of_forall hmax_all
  have hw := sphWeightedCurvature_eq_zero_of_stationary_of_mem_interior hstat
    (by simp : s₀ ∈ interior Set.univ)
  have hle := sph_alpha_le_of_localMax_dist (hstat'.1 s₀ (mem_univ _)).1
    (hstat'.1 s₀ (mem_univ _)).2 (hstat'.2.1 s₀ (mem_univ _)) (hstat'.2.2.1 s₀ (mem_univ _)) hw hmax
  set r : ℝ := dist (γ s₀) sphNorthPole
  have hr_pos : 0 < r := dist_pos.mpr (hstat'.1 s₀ (mem_univ _)).1
  have hr_lt : r < Real.pi / 2 := (mem_upperHemisphere_iff_dist (γ s₀)).mp (hupper s₀)
  have hcot_pos : 0 < Real.cot r := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hr_lt⟩)
      (Real.sin_pos_of_mem_Ioo ⟨hr_pos, by linarith⟩)
  nlinarith

/-- Every closed (periodic) $\alpha$-stationary curve contained in the open lower hemisphere
`lowerHemisphere` satisfies $\alpha > 0$. Stationarity is assumed only on pole-avoiding
subintervals $[a, b]$, allowing curves passing through `-sphNorthPole`. -/
theorem spherical_closed_stationary_lowerHemisphere_alpha_pos
    {α L : ℝ} (hL : 0 < L) {γ : ℝ → Sphere2}
    (hper : Function.Periodic γ L)
    (hγ : ∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t : ℝ, 0 < sphSpeed γ t)
    (hstat : ∀ a b : ℝ, a < b →
      (∀ t ∈ Set.Icc a b, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole) →
      IsSphericalStationaryOn α γ a b)
    (hlower : ∀ t : ℝ, γ t ∈ lowerHemisphere) :
    0 < α := by
  have hN : ∀ t : ℝ, γ t ≠ sphNorthPole := fun t h ↦ by
    have hl := mem_lowerHemisphere.mp (hlower t)
    rw [h, coe_sphNorthPole] at hl; simp at hl; linarith
  have hcont : ContinuousOn (fun s ↦ dist (γ s) sphNorthPole) (Set.Icc 0 L) :=
    continuous_dist_sphNorthPole_of_contDiff fun t _ ↦ hγ t
  obtain ⟨s₀, -, hmin_Icc⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hL.le⟩ hcont
  have hmin_all : ∀ s : ℝ, dist (γ s₀) sphNorthPole ≤ dist (γ s) sphNorthPole := fun s ↦ by
    obtain ⟨y, hy, hγy⟩ := hper.exists_mem_Ico₀ hL s
    rw [hγy]; exact hmin_Icc (Ico_subset_Icc_self hy)
  have hS₀ : γ s₀ ≠ -sphNorthPole := fun hS ↦ by
    have hpi_le : ∀ s : ℝ, Real.pi ≤ dist (γ s) sphNorthPole := fun s ↦ by
      have hd := hmin_all s
      rw [dist_sphNorthPole, hS, coe_neg_sphNorthPole] at hd
      simpa only [Matrix.cons_val, Real.arccos_neg_one] using hd
    have hs_z : ∀ s : ℝ, (γ s).val.1 2 = -1 := fun s ↦ by
      have hd : dist (γ s) sphNorthPole = Real.pi :=
        le_antisymm (by rw [dist_sphNorthPole]; exact Real.arccos_le_pi _) (hpi_le s)
      rw [← cos_dist_sphNorthPole (γ s), hd, Real.cos_pi]
    have hconst : (fun s ↦ (γ s).val.1) = fun _ ↦ ((-sphNorthPole).val : Euc3) :=
      funext fun s ↦ by
        have hsq : (γ s).val.1 0 ^ 2 + (γ s).val.1 1 ^ 2 + (γ s).val.1 2 ^ 2 = 1 := by
          rw [← norm_sq_euc3, (γ s).norm_val, one_pow]
        rw [hs_z s] at hsq
        ext i; fin_cases i
        · simp; nlinarith [sq_nonneg ((γ s).val.1 1)]
        · simp; nlinarith [sq_nonneg ((γ s).val.1 0)]
        · simp [hs_z s]
    have hsp0 : sphSpeed γ s₀ = 0 := by rw [sphSpeed_def, hconst, deriv_const, norm_zero]
    linarith [hreg s₀]
  have hz_ev : ∀ᶠ t in 𝓝 s₀, (γ t).val.1 2 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ((euc3CoordCLM 2).continuous.continuousAt.comp (hγ s₀).continuousAt).preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (coord_two_mem_Ioo_of_ne_poles (hN s₀) hS₀))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hz_ev
  have hpoles_Icc :
      ∀ t ∈ Set.Icc (s₀ - ε / 2) (s₀ + ε / 2), γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole :=
    fun t ht ↦ by
      have hmem : (γ t).val.1 2 ∈ Set.Ioo (-1 : ℝ) 1 := hball <| by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      refine ⟨fun h ↦ hmem.2.ne ?_, fun h ↦ hmem.1.ne ?_⟩ <;> simp [h]
  have hstat_Ioo : IsSphericalStationary α γ (Set.Ioo (s₀ - ε / 2) (s₀ + ε / 2)) :=
    (isSphericalStationary_def α γ (Set.Ioo (s₀ - ε / 2) (s₀ + ε / 2))).mpr
      ⟨fun t ht ↦ hpoles_Icc t (Ioo_subset_Icc_self ht), fun t _ ↦ hγ t, fun t _ ↦ hreg t,
        fun a b hab hsub ↦ hstat a b hab fun t ht ↦ hpoles_Icc t (Ioo_subset_Icc_self (hsub ht))⟩
  have hs₀_int : s₀ ∈ interior (Set.Ioo (s₀ - ε / 2) (s₀ + ε / 2)) := by
    rw [isOpen_Ioo.interior_eq]; exact ⟨by linarith, by linarith⟩
  have hw := sphWeightedCurvature_eq_zero_of_stationary_of_mem_interior hstat_Ioo hs₀_int
  have hmin : IsLocalMin (fun s ↦ dist (γ s) sphNorthPole) s₀ := Eventually.of_forall hmin_all
  have hge := sph_alpha_ge_of_localMin_dist (hN s₀) hS₀ (hγ s₀) (hreg s₀) hw hmin
  set r : ℝ := dist (γ s₀) sphNorthPole
  have hr_gt : Real.pi / 2 < r := (mem_lowerHemisphere_iff_dist (γ s₀)).mp (hlower s₀)
  have hr_lt : r < Real.pi := (dist_sphNorthPole_mem_Ioo (hN s₀) hS₀).2
  have hcot_neg : Real.cot r < 0 := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_neg_of_neg_of_pos
      (Real.cos_neg_of_pi_div_two_lt_of_lt hr_gt (by linarith))
      (Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt⟩)
  nlinarith [Real.pi_pos]

/-! ### 4. Lower Bound $\alpha > -1$ for Curves Bounded Away from $N$ -/

/-- For every $r \in (0, \pi)$, $-1 < -r \cot r$. -/
theorem neg_mul_cot_gt_neg_one {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) :
    -1 < -r * Real.cot r := by
  have h : -r * Real.cot r ∈ {α : ℝ | ∃ s ∈ Set.Ioo 0 Real.pi, α = -s * Real.cot s} :=
    ⟨r, hr, rfl⟩
  rwa [range_neg_mul_cot_Ioo] at h

private lemma alpha_gt_neg_one_of_min_dist {α : ℝ} {γ : ℝ → Sphere2} {I : Set ℝ}
    (hI_open : IsOpen I) (hstat : IsSphericalStationary α γ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hr_lt : dist (γ s₀) sphNorthPole < Real.pi / 2)
    (hmin : ∀ t ∈ I, dist (γ s₀) sphNorthPole ≤ dist (γ t) sphNorthPole) :
    -1 < α := by
  have hstat' := (isSphericalStationary_def α γ I).mp hstat
  have hloc : IsLocalMin (fun s ↦ dist (γ s) sphNorthPole) s₀ :=
    eventually_of_mem (hI_open.mem_nhds hs₀) hmin
  have hw := sphWeightedCurvature_eq_zero_of_stationary_of_mem_interior hstat
    (hI_open.interior_eq ▸ hs₀)
  have hge := sph_alpha_ge_of_localMin_dist (hstat'.1 s₀ hs₀).1 (hstat'.1 s₀ hs₀).2
    (hstat'.2.1 s₀ hs₀) (hstat'.2.2.1 s₀ hs₀) hw hloc
  have hr : dist (γ s₀) sphNorthPole ∈ Set.Ioo 0 Real.pi :=
    ⟨dist_pos.mpr (hstat'.1 s₀ hs₀).1, hr_lt.trans (by linarith [Real.pi_pos])⟩
  exact (neg_mul_cot_gt_neg_one hr).trans_le hge

/-- If an $\alpha$-stationary curve on an open domain $I$ has closed image in $\mathbb{S}^2$ and
meets `upperHemisphere`, then $\alpha > -1$. -/
theorem spherical_stationary_alpha_gt_neg_one_of_isClosed_image
    {α : ℝ} {γ : ℝ → Sphere2} {I : Set ℝ}
    (hI_open : IsOpen I)
    (hstat : IsSphericalStationary α γ I)
    (hclosed : IsClosed (γ '' I))
    (hinter : (γ '' I ∩ upperHemisphere).Nonempty) :
    -1 < α := by
  obtain ⟨p₁, hp₁_img, hp₁_up⟩ := hinter
  have hcomp : IsCompact (γ '' I) := hclosed.isCompact
  obtain ⟨p₀, ⟨s₀, hs₀, rfl⟩, hmin⟩ := hcomp.exists_isMinOn ⟨p₁, hp₁_img⟩
    (continuous_id.dist continuous_const).continuousOn
  have hr_lt : dist (γ s₀) sphNorthPole < Real.pi / 2 :=
    (hmin hp₁_img).trans_lt ((mem_upperHemisphere_iff_dist p₁).mp hp₁_up)
  exact alpha_gt_neg_one_of_min_dist hI_open hstat hs₀ hr_lt fun t ht ↦ hmin ⟨t, ht, rfl⟩

/-- If an $\alpha$-stationary curve on an open domain $I$ has image closed in the punctured sphere
$\mathbb{S}^2 \setminus \{N, -N\}$, stays bounded away from $N$ (`sphNorthPole ∉ closure (γ '' I)`),
and meets `upperHemisphere`, then $\alpha > -1$. -/
theorem spherical_stationary_alpha_gt_neg_one_of_isClosed_in_punctured
    {α : ℝ} {γ : ℝ → Sphere2} {I : Set ℝ}
    (hI_open : IsOpen I)
    (hstat : IsSphericalStationary α γ I)
    (hclosed : IsClosed
      ((Subtype.val : {p : Sphere2 // p ≠ sphNorthPole ∧ p ≠ -sphNorthPole} → Sphere2) ⁻¹'
        (γ '' I)))
    (hN_not : sphNorthPole ∉ closure (γ '' I))
    (hinter : (γ '' I ∩ upperHemisphere).Nonempty) :
    -1 < α := by
  obtain ⟨p₁, ⟨t₁, ht₁, rfl⟩, hp₁_up⟩ := hinter
  set r₀ : ℝ := dist (γ t₁) sphNorthPole
  have hr₀_lt : r₀ < Real.pi / 2 := (mem_upperHemisphere_iff_dist (γ t₁)).mp hp₁_up
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds hN_not)
  have hdist_lb : ∀ t ∈ I, ε ≤ dist (γ t) sphNorthPole := fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    exact hball (Metric.mem_ball.mpr hlt) (subset_closure ⟨t, ht, rfl⟩)
  let A : Set Sphere2 := {p | ε ≤ dist p sphNorthPole ∧ dist p sphNorthPole ≤ r₀}
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hA_comp : IsCompact A := hA_closed.isCompact
  have hA_poles : ∀ p ∈ A, p ≠ sphNorthPole ∧ p ≠ -sphNorthPole := fun p hp ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := hp.1; rw [h, dist_self] at h1; linarith
    · have h1 := hp.2
      rw [h, dist_sphNorthPole, coe_neg_sphNorthPole] at h1
      simp only [Matrix.cons_val, Real.arccos_neg_one] at h1
      linarith [Real.pi_pos]
  obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hclosed
  have hK_eq : γ '' I ∩ A = F ∩ A := by
    ext p
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hp_img, hp_A⟩
      have hp_pre : (⟨p, hA_poles p hp_A⟩ :
          {q : Sphere2 // q ≠ sphNorthPole ∧ q ≠ -sphNorthPole}) ∈
          Subtype.val ⁻¹' (γ '' I) := hp_img
      rw [← hF_eq] at hp_pre
      exact ⟨hp_pre, hp_A⟩
    · rintro ⟨hp_F, hp_A⟩
      have hp_pre : (⟨p, hA_poles p hp_A⟩ :
          {q : Sphere2 // q ≠ sphNorthPole ∧ q ≠ -sphNorthPole}) ∈
          Subtype.val ⁻¹' F := hp_F
      rw [hF_eq] at hp_pre
      exact ⟨hp_pre, hp_A⟩
  have hK_comp : IsCompact (γ '' I ∩ A) := by
    rw [hK_eq]
    exact hA_comp.of_isClosed_subset (hF_closed.inter hA_closed) Set.inter_subset_right
  have hp₁_K : γ t₁ ∈ γ '' I ∩ A := ⟨⟨t₁, ht₁, rfl⟩, ⟨hdist_lb t₁ ht₁, le_rfl⟩⟩
  obtain ⟨p₀, ⟨⟨s₀, hs₀, rfl⟩, hs₀_A⟩, hmin_K⟩ := hK_comp.exists_isMinOn ⟨γ t₁, hp₁_K⟩
    (continuous_id.dist continuous_const).continuousOn
  have hmin_all : ∀ t ∈ I, dist (γ s₀) sphNorthPole ≤ dist (γ t) sphNorthPole := fun t ht ↦ by
    by_cases hle : dist (γ t) sphNorthPole ≤ r₀
    · exact hmin_K ⟨⟨t, ht, rfl⟩, ⟨hdist_lb t ht, hle⟩⟩
    · exact hs₀_A.2.trans (le_of_not_ge hle)
  exact alpha_gt_neg_one_of_min_dist hI_open hstat hs₀ (hs₀_A.2.trans_lt hr₀_lt) hmin_all

/-- Every closed (periodic) $\alpha$-stationary curve on $\mathbb{R}$ intersecting `upperHemisphere`
satisfies $\alpha > -1$ (Theorem `\label{t12}` for compact properly immersed curves). -/
theorem spherical_stationary_alpha_gt_neg_one_of_periodic
    {α L : ℝ} (hL : 0 < L) {γ : ℝ → Sphere2}
    (hper : Function.Periodic γ L)
    (hstat : IsSphericalStationary α γ Set.univ)
    (hinter : ∃ t : ℝ, γ t ∈ upperHemisphere) :
    -1 < α := by
  obtain ⟨t₁, ht₁⟩ := hinter
  have hstat' := (isSphericalStationary_def α γ Set.univ).mp hstat
  have hcont : ContinuousOn (fun s ↦ dist (γ s) sphNorthPole) (Set.Icc 0 L) :=
    (continuous_dist_sphNorthPole_of_contDiff hstat'.2.1).mono (Set.subset_univ _)
  obtain ⟨s₀, -, hmin_Icc⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr hL.le⟩ hcont
  have hmin_all : ∀ s ∈ Set.univ, dist (γ s₀) sphNorthPole ≤ dist (γ s) sphNorthPole :=
    fun s _ ↦ by
      obtain ⟨y, hy, hγy⟩ := hper.exists_mem_Ico₀ hL s
      rw [hγy]; exact hmin_Icc (Ico_subset_Icc_self hy)
  have hr_lt : dist (γ s₀) sphNorthPole < Real.pi / 2 :=
    (hmin_all t₁ (mem_univ _)).trans_lt ((mem_upperHemisphere_iff_dist (γ t₁)).mp ht₁)
  exact alpha_gt_neg_one_of_min_dist isOpen_univ hstat (mem_univ s₀) hr_lt hmin_all

end Papers.arxiv_2510_00544
