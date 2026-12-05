module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingrong Huang, Stephen Lester, Igor
   Wigman, Nadav Yesha, "On the supremum of random cusp forms", arXiv:2508.16813v1,
   https://arxiv.org/abs/2508.16813v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16813.BergmanCusp
public import Papers.arxiv_2508_16813.LpConcentration

import PaperLib.NumberTheory.Modular.TruncatedDomain
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Cusp Form Perturbation Bound, Cap Volume, Sup-to-$L^p$ Reduction, and Sphere Positivity

Local Lipschitz perturbation estimates for Petersson-normalized weight-$k$ cusp forms on
$\mathbb{H}$, hyperbolic cap area lower bounds in the truncated fundamental domain
$\mathcal{D}'_Y$, deterministic and expected supremum-to-$L^p$ bounds on $\mathcal{D}'_Y$, and
uniform positivity of compact suprema on `SphereSample (dimCuspForm k)`.

## Main declarations

* `Papers.arxiv_2508_16813.norm_circleIntegral_cuspForm_le`: Cauchy circle-integral bound on
  $|s - z| = \mathrm{Im}\, z / (4k)$ (`k ≥ 4`).
* `Papers.arxiv_2508_16813.prop_cusp_form_perturbation_bound_homog`,
  `Papers.arxiv_2508_16813.prop_cusp_form_perturbation_bound`: homogeneous and unit-norm
  perturbation bounds for `normalizedCuspForm`.
* `Papers.arxiv_2508_16813.volume_fdTrunc_inter_closedBall_ge`: hyperbolic area lower bound for
  Euclidean caps in `fdTrunc Y`.
* `Papers.arxiv_2508_16813.supNormOn_fdTrunc_le_lpNormOn_add`,
  `Papers.arxiv_2508_16813.expectation_supNormOn_fdTrunc_le`: deterministic and expected
  supremum-to-$L^p$ bounds on `fdTrunc Y`.
* `Papers.arxiv_2508_16813.supNormOn_pos_of_ne_zero`,
  `Papers.arxiv_2508_16813.exists_pos_lower_bound_supNormOn_sphere`: strict positivity of compact
  suprema for nonzero cusp forms and uniform positive lower bound on the sphere.

## Source correspondence

Formalizes `\label{prop:cusp form perturbation bound}`, and `\label{eq:expsupbd1}` from
`random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16813

open Complex Filter MeasureTheory Metric ProbabilityTheory Set
open UpperHalfPlane hiding I
open scoped ENNReal MatrixGroups ModularForm Real Topology

/-! ### 1. Cauchy Circle-Integral Bound and Cusp Form Perturbation Estimate -/

section PerturbationBound

private lemma cuspForm_eq_zero_of_odd {k : ℕ} (hk : Odd k) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    f = 0 := by
  ext z
  have hslash : (⇑f ∣[(k : ℤ)] (-1 : SL(2, ℤ))) z = f z :=
    congrFun (SlashInvariantFormClass.slash_action_eq f _ ⟨-1, rfl⟩) z
  rw [ModularForm.slash_action_eq'_iff, ModularGroup.SL_neg_smul] at hslash
  simp only [one_smul, Fin.isValue, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, ne_eq, one_ne_zero, not_false_eq_true,
    Matrix.one_apply_ne, neg_zero, Int.cast_zero, zero_mul, Matrix.one_apply_eq, Int.reduceNeg,
    Int.cast_neg, Int.cast_one, zero_add, zpow_natCast, hk.neg_one_pow, neg_mul, one_mul] at hslash
  exact (mul_eq_zero.mp (by linear_combination hslash : (2 : ℂ) * f z = 0)).resolve_left two_ne_zero

private lemma cuspForm_eq_zero_of_lt_four {k : ℕ} (hk : k < 4) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    f = 0 := by
  rcases Nat.even_or_odd k with heven | hodd
  · have hdim : dimCuspForm k = 0 := by
      rw [dimCuspForm_eq heven]; obtain ⟨m, rfl⟩ := heven
      split_ifs with h <;> rw [Nat.ModEq] at h <;> omega
    rw [(peterssonBasis_isPeterssonONB k).cuspForm_eq_sum f]
    have : IsEmpty (Fin (dimCuspForm k)) := by rw [hdim]; infer_instance
    simp [Finset.univ_eq_empty]
  · exact cuspForm_eq_zero_of_odd hodd f

private lemma differentiableOn_cuspForm_ofComplex {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) :
    DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {s : ℂ | 0 < s.im} := fun s hs ↦
  (UpperHalfPlane.mdifferentiableAt_iff.mp (f.holo' ⟨s, hs⟩)).differentiableWithinAt

private lemma im_pos_and_rpow_ratio_le_of_mem_closedBall {k : ℕ} (hk : 4 ≤ k) (z : ℍ) {s : ℂ}
    (hs : s ∈ closedBall (z : ℂ) (z.im / (4 * (k : ℝ)))) :
    0 < s.im ∧ (z.im / s.im) ^ ((k : ℝ) / 2) ≤ Real.exp (1 / 6 : ℝ) := by
  have hk_r : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hdist : |s.im - z.im| ≤ z.im / (4 * (k : ℝ)) :=
    (show |s.im - z.im| = |(s - (z : ℂ)).im| by simp).trans_le
      ((Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using mem_closedBall.mp hs))
  have hmul_lo : z.im * (4 * (k : ℝ) - 1) ≤ s.im * (4 * (k : ℝ)) := by
    have h1 : z.im - z.im / (4 * (k : ℝ)) ≤ s.im := by linarith [(abs_le.mp hdist).1]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * k)
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)] at h2; linarith
  have hs_pos : 0 < s.im := by
    by_contra! hs_np
    have : s.im * (4 * (k : ℝ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs_np (by positivity)
    nlinarith [z.im_pos]
  have hrat_le : z.im / s.im ≤ Real.exp (1 / (3 * (k : ℝ))) := by
    have h1 : z.im / s.im ≤ 1 + 1 / (3 * (k : ℝ)) := by
      rw [div_le_iff₀ hs_pos, show (1 + 1 / (3 * (k : ℝ))) * s.im =
        s.im * (3 * (k : ℝ) + 1) / (3 * (k : ℝ)) by field_simp [hk_pos.ne'],
        le_div_iff₀ (by positivity)]
      nlinarith [z.im_pos]
    linarith [Real.add_one_le_exp (1 / (3 * (k : ℝ)))]
  exact ⟨hs_pos, (Real.rpow_le_rpow (by positivity) hrat_le (by positivity)).trans_eq
    (by rw [← Real.exp_mul]; congr 1; field_simp [hk_pos.ne']; ring)⟩

private lemma norm_cuspForm_ofComplex_le_on_closedBall {C₀ : ℝ}
    (hC₀ : ∀ {k : ℕ}, 4 ≤ k → ∀ (f : CuspForm 𝒮ℒ (k : ℤ)) (w : ℍ),
      w.im ^ ((k : ℝ) / 2) * ‖f w‖ ≤ C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f)
    {k : ℕ} (hk : 4 ≤ k) (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) {s : ℂ}
    (hs : s ∈ closedBall (z : ℂ) (z.im / (4 * (k : ℝ)))) :
    ‖f (UpperHalfPlane.ofComplex s)‖ ≤
      Real.exp (1 / 6 : ℝ) * C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f /
        z.im ^ ((k : ℝ) / 2) := by
  obtain ⟨hs_pos, hrat⟩ := im_pos_and_rpow_ratio_le_of_mem_closedBall hk z hs
  let w : ℍ := ⟨s, hs_pos⟩
  have hbd : s.im ^ ((k : ℝ) / 2) * ‖f w‖ ≤ C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f :=
    hC₀ hk f w
  have hsim_rpow : 0 < s.im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hs_pos _
  have hzim_rpow : 0 < z.im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos z.im_pos _
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hs_pos]
  calc
    ‖f w‖ ≤ C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f / s.im ^ ((k : ℝ) / 2) :=
        (le_div_iff₀ hsim_rpow).mpr (by linarith)
    _ = (z.im / s.im) ^ ((k : ℝ) / 2) *
          (C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f / z.im ^ ((k : ℝ) / 2)) := by
        rw [Real.div_rpow z.im_pos.le hs_pos.le]; field_simp [hsim_rpow.ne', hzim_rpow.ne']
    _ ≤ Real.exp (1 / 6 : ℝ) * C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f /
          z.im ^ ((k : ℝ) / 2) := by
        have hnum : 0 ≤ C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f :=
          (by positivity : 0 ≤ s.im ^ ((k : ℝ) / 2) * ‖f w‖).trans hbd
        simpa [mul_div_assoc', mul_assoc] using
          mul_le_mul_of_nonneg_right hrat (div_nonneg hnum hzim_rpow.le)

/-- Uniform Cauchy circle-integral bound for level-one weight-$k$ cusp forms (`k ≥ 4`) on the
circle $|s - z| = \mathrm{Im}\, z / (4k)$ inside the upper half-plane. -/
theorem norm_circleIntegral_cuspForm_le :
    ∃ C > 0, ∀ {k : ℕ}, 4 ≤ k → ∀ (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) (j : ℕ),
      let r := z.im / (4 * (k : ℝ))
      ‖(2 * Real.pi * Complex.I)⁻¹ *
          (∮ s in C((z : ℂ), r),
            (f ∘ UpperHalfPlane.ofComplex) s / (s - (z : ℂ)) ^ (j + 1))‖ ≤
        C * peterssonNorm f * (k : ℝ) ^ (3 / 4 : ℝ) / (z.im ^ ((k : ℝ) / 2) * r ^ j) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_weighted_le_mul_rpow_peterssonNorm
  refine ⟨Real.exp (1 / 6 : ℝ) * C₀, by positivity, fun {k} hk f z j ↦ ?_⟩
  intro r
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hr_pos : 0 < r := div_pos z.im_pos (by positivity)
  set M : ℝ := Real.exp (1 / 6 : ℝ) * C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f /
    z.im ^ ((k : ℝ) / 2)
  have hsphere : ∀ s ∈ sphere (z : ℂ) r,
      ‖(f ∘ UpperHalfPlane.ofComplex) s / (s - (z : ℂ)) ^ (j + 1)‖ ≤ M / r ^ (j + 1) := by
    intro s hs
    rw [Function.comp_apply, norm_div, norm_pow,
      show ‖s - (z : ℂ)‖ = r by simpa [dist_eq_norm] using mem_sphere.mp hs]
    exact div_le_div_of_nonneg_right
      (norm_cuspForm_ofComplex_le_on_closedBall hC₀ hk f z (sphere_subset_closedBall hs))
      (by positivity)
  have hcirc := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hsphere
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc
    (2 * Real.pi)⁻¹ *
        ‖∮ s in C((z : ℂ), r), (f ∘ UpperHalfPlane.ofComplex) s / (s - (z : ℂ)) ^ (j + 1)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / r ^ (j + 1))) :=
          mul_le_mul_of_nonneg_left hcirc (by positivity)
    _ = M / r ^ j := by rw [pow_succ]; field_simp [Real.pi_pos.ne', hr_pos.ne']
    _ = Real.exp (1 / 6 : ℝ) * C₀ * peterssonNorm f * (k : ℝ) ^ (3 / 4 : ℝ) /
          (z.im ^ ((k : ℝ) / 2) * r ^ j) := by dsimp only [M]; rw [div_div]; ring

private lemma mul_rpow_three_quarters {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) = (k : ℝ) ^ (7 / 4 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc (k : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ)
      = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
    _ = (k : ℝ) ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num

private lemma abs_rpow_ratio_sub_one_le {k : ℕ} (hk : 4 ≤ k) {y v : ℝ} (hy : 0 < y) (hv : 0 < v)
    (hdist : |y - v| ≤ min y v / (8 * (k : ℝ))) :
    |(y / v) ^ ((k : ℝ) / 2) - 1| ≤ 2 * (k : ℝ) * (|y - v| / min y v) := by
  have hk_r : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hmin_pos : 0 < min y v := lt_min hy hv
  set t : ℝ := (y - v) / v
  have ht_abs_le : |t| ≤ |y - v| / min y v := by
    rw [abs_div, abs_of_pos hv]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hmin_pos (min_le_right y v)
  have ht_le_k : |t| ≤ 1 / (8 * (k : ℝ)) :=
    ht_abs_le.trans ((div_le_div_of_nonneg_right hdist hmin_pos.le).trans_eq
      (by field_simp [hmin_pos.ne']))
  have ht_half : |t| ≤ 1 / 2 :=
    ht_le_k.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have h1t_ge : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht_half).1]
  have h1t_pos : 0 < 1 + t := by linarith
  have hlog_le : |Real.log (1 + t)| ≤ 2 * |t| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
      have hsub : (1 + t)⁻¹ - 1 = -t / (1 + t) := by field_simp [h1t_pos.ne']; ring
      rw [Real.log_inv, hsub] at hinv
      have hbd : -t / (1 + t) ≤ 2 * |t| :=
        (div_le_div_of_nonneg_right (neg_le_abs t) h1t_pos.le).trans
          ((div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num) h1t_ge).trans_eq (by ring))
      linarith
    · linarith [Real.log_le_sub_one_of_pos h1t_pos, le_abs_self t, abs_nonneg t]
  have hx_le : |((k : ℝ) / 2) * Real.log (1 + t)| ≤ (k : ℝ) * |t| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) / 2)]
    linarith [mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)]
  have hx_le1 : |((k : ℝ) / 2) * Real.log (1 + t)| ≤ 1 := by
    have hkt := mul_le_mul_of_nonneg_left ht_le_k hk_pos.le
    have hk8 : (k : ℝ) * (1 / (8 * (k : ℝ))) = 1 / 8 := by field_simp [hk_pos.ne']
    linarith
  have hy_div : y / v = 1 + t := by dsimp only [t]; field_simp [hv.ne']; ring
  rw [hy_div, Real.rpow_def_of_pos h1t_pos, mul_comm (Real.log (1 + t))]
  exact (Real.abs_exp_sub_one_le hx_le1).trans
    ((mul_le_mul_of_nonneg_left hx_le zero_le_two).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left ht_abs_le (by positivity)))

private lemma weighted_norm_sub_cuspForm_le_near {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ {k : ℕ}, 4 ≤ k → ∀ (f : CuspForm 𝒮ℒ (k : ℤ)) (w : ℍ),
      w.im ^ ((k : ℝ) / 2) * ‖f w‖ ≤ C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f)
    {k : ℕ} (hk4 : 4 ≤ k) (f : CuspForm 𝒮ℒ (k : ℤ)) {z w : ℍ}
    (hnear : dist (z : ℂ) (w : ℂ) ≤ min z.im w.im / (8 * (k : ℝ))) :
    z.im ^ ((k : ℝ) / 2) * ‖f z - f w‖ ≤
      8 * Real.exp (1 / 6 : ℝ) * C₀ * (k : ℝ) ^ (7 / 4 : ℝ) *
        (dist (z : ℂ) (w : ℂ) / min z.im w.im) * peterssonNorm f := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hmin_pos : 0 < min z.im w.im := lt_min z.im_pos w.im_pos
  set r : ℝ := z.im / (4 * (k : ℝ))
  have hr_pos : 0 < r := div_pos z.im_pos (by positivity)
  let F : ℂ → ℂ := f ∘ UpperHalfPlane.ofComplex
  set M : ℝ := Real.exp (1 / 6 : ℝ) * C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f /
    z.im ^ ((k : ℝ) / 2)
  have hdiff_U := differentiableOn_cuspForm_ofComplex f
  have hsub_U : closedBall (z : ℂ) r ⊆ {s : ℂ | 0 < s.im} := fun s hs ↦
    (im_pos_and_rpow_ratio_le_of_mem_closedBall hk4 z hs).1
  have hderiv_bd : ∀ ζ ∈ closedBall (z : ℂ) (r / 2), ‖deriv F ζ‖ ≤ 2 * M / r := by
    intro ζ hζ
    have hball_sub : closedBall ζ (r / 2) ⊆ closedBall (z : ℂ) r := fun s hs ↦
      mem_closedBall.mpr ((dist_triangle _ ζ _).trans
        ((add_le_add (mem_closedBall.mp hs) (mem_closedBall.mp hζ)).trans_eq (add_halves r)))
    have hd_cl : DiffContOnCl ℂ F (ball ζ (r / 2)) :=
      (hdiff_U.mono (closure_ball_subset_closedBall.trans
        (hball_sub.trans hsub_U))).diffContOnCl
    have hsphere_M : ∀ s ∈ sphere ζ (r / 2), ‖F s‖ ≤ M := fun s hs ↦
      norm_cuspForm_ofComplex_le_on_closedBall hC₀ hk4 f z (hball_sub (sphere_subset_closedBall hs))
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr_pos) hd_cl
      hsphere_M).trans_eq (by field_simp [hr_pos.ne'])
  have hdiff_pt : ∀ ζ ∈ closedBall (z : ℂ) (r / 2), DifferentiableAt ℂ F ζ := fun ζ hζ ↦
    have hζ_U := hsub_U (closedBall_subset_closedBall (by linarith) hζ)
    (hdiff_U ζ hζ_U).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hζ_U)
  have hw_mem : (w : ℂ) ∈ closedBall (z : ℂ) (r / 2) := by
    rw [mem_closedBall, dist_comm]
    exact hnear.trans ((div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
      (by dsimp only [r]; ring))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_pt hderiv_bd
    (convex_closedBall (z : ℂ) (r / 2)) hw_mem (mem_closedBall_self (half_pos hr_pos).le)
  dsimp only [F, Function.comp_apply] at hmvt
  rw [UpperHalfPlane.ofComplex_apply, UpperHalfPlane.ofComplex_apply,
    ← dist_eq_norm (z : ℂ) (w : ℂ)] at hmvt
  have hzim_rpow : 0 < z.im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos z.im_pos _
  calc
    z.im ^ ((k : ℝ) / 2) * ‖f z - f w‖
        ≤ z.im ^ ((k : ℝ) / 2) * ((2 * M / r) * dist (z : ℂ) (w : ℂ)) :=
          mul_le_mul_of_nonneg_left hmvt hzim_rpow.le
    _ = 8 * Real.exp (1 / 6 : ℝ) * C₀ * (k : ℝ) ^ (7 / 4 : ℝ) *
          (dist (z : ℂ) (w : ℂ) / z.im) * peterssonNorm f := by
          dsimp only [M, r]; rw [← mul_rpow_three_quarters (by omega)]
          field_simp [hzim_rpow.ne', z.im_pos.ne', hk_pos.ne']; ring
    _ ≤ 8 * Real.exp (1 / 6 : ℝ) * C₀ * (k : ℝ) ^ (7 / 4 : ℝ) *
          (dist (z : ℂ) (w : ℂ) / min z.im w.im) * peterssonNorm f :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left dist_nonneg hmin_pos (min_le_left _ _)) (by positivity))
            (peterssonNorm_nonneg f)

/-- Homogeneous global perturbation bound for `normalizedCuspForm`: uniformly for all weights
`k ≥ 1`, all cusp forms `f`, and all `z, w ∈ ℍ`,
`‖normalizedCuspForm k f z - normalizedCuspForm k f w‖ ≤
  C * k ^ (7 / 4) * (dist z w / min z.im w.im) * peterssonNorm f`. -/
theorem prop_cusp_form_perturbation_bound_homog :
    ∃ C > 0, ∀ {k : ℕ}, 1 ≤ k → ∀ (f : CuspForm 𝒮ℒ (k : ℤ)) (z w : ℍ),
      ‖normalizedCuspForm k f z - normalizedCuspForm k f w‖ ≤
        C * (k : ℝ) ^ (7 / 4 : ℝ) * (dist (z : ℂ) (w : ℂ) / min z.im w.im) * peterssonNorm f := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_weighted_le_mul_rpow_peterssonNorm
  let C : ℝ := (8 * Real.exp (1 / 6 : ℝ) + 16) * C₀
  refine ⟨C, by positivity, fun {k} hk1 f z w ↦ ?_⟩
  have hmin_pos : 0 < min z.im w.im := lt_min z.im_pos w.im_pos
  rcases lt_or_ge k 4 with hk4 | hk4
  · rw [cuspForm_eq_zero_of_lt_four hk4 f]; simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_pow := mul_rpow_three_quarters hk1
    rcases lt_or_ge (min z.im w.im / (8 * (k : ℝ))) (dist (z : ℂ) (w : ℂ)) with hfar | hnear
    · have h1 : 1 ≤ 8 * (k : ℝ) * (dist (z : ℂ) (w : ℂ) / min z.im w.im) := by
        have hlt := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * k)).mp hfar
        rw [show 8 * (k : ℝ) * (dist (z : ℂ) (w : ℂ) / min z.im w.im) =
          (dist (z : ℂ) (w : ℂ) * (8 * (k : ℝ))) / min z.im w.im by ring]
        exact (one_le_div hmin_pos).mpr hlt.le
      have htri : ‖normalizedCuspForm k f z - normalizedCuspForm k f w‖ ≤
          2 * C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f :=
        (norm_sub_le _ _).trans (by
          rw [norm_normalizedCuspForm, norm_normalizedCuspForm]
          linarith [hC₀ hk4 f z, hC₀ hk4 f w])
      calc
        ‖normalizedCuspForm k f z - normalizedCuspForm k f w‖
            ≤ (2 * C₀ * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f) *
                (8 * (k : ℝ) * (dist (z : ℂ) (w : ℂ) / min z.im w.im)) :=
              htri.trans (le_mul_of_one_le_right (by positivity [peterssonNorm_nonneg f]) h1)
        _ = 16 * C₀ * (k : ℝ) ^ (7 / 4 : ℝ) *
              (dist (z : ℂ) (w : ℂ) / min z.im w.im) * peterssonNorm f := by rw [← hk_pow]; ring
        _ ≤ C * (k : ℝ) ^ (7 / 4 : ℝ) * (dist (z : ℂ) (w : ℂ) / min z.im w.im) *
              peterssonNorm f :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [Real.exp_pos (1 / 6 : ℝ)])
                  (by positivity)) (by positivity)) (peterssonNorm_nonneg f)
    · have hterm1 := weighted_norm_sub_cuspForm_le_near hC₀_pos hC₀ hk4 f hnear
      have him_le_dist : |z.im - w.im| ≤ dist (z : ℂ) (w : ℂ) := by
        simpa [dist_eq_norm] using Complex.abs_im_le_norm ((z : ℂ) - (w : ℂ))
      have hrpow_diff : |(z.im / w.im) ^ ((k : ℝ) / 2) - 1| ≤
          2 * (k : ℝ) * (dist (z : ℂ) (w : ℂ) / min z.im w.im) :=
        (abs_rpow_ratio_sub_one_le hk4 z.im_pos w.im_pos (him_le_dist.trans hnear)).trans
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right him_le_dist hmin_pos.le)
            (by positivity))
      have hw_rpow : 0 < w.im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos w.im_pos _
      have hterm2 : |z.im ^ ((k : ℝ) / 2) - w.im ^ ((k : ℝ) / 2)| * ‖f w‖ ≤
          2 * C₀ * (k : ℝ) ^ (7 / 4 : ℝ) *
            (dist (z : ℂ) (w : ℂ) / min z.im w.im) * peterssonNorm f := by
        have hfac : z.im ^ ((k : ℝ) / 2) - w.im ^ ((k : ℝ) / 2) =
            w.im ^ ((k : ℝ) / 2) * ((z.im / w.im) ^ ((k : ℝ) / 2) - 1) := by
          rw [Real.div_rpow z.im_pos.le w.im_pos.le]; field_simp [hw_rpow.ne']
        rw [hfac, abs_mul, abs_of_pos hw_rpow,
          show w.im ^ ((k : ℝ) / 2) * |(z.im / w.im) ^ ((k : ℝ) / 2) - 1| * ‖f w‖ =
            |(z.im / w.im) ^ ((k : ℝ) / 2) - 1| * (w.im ^ ((k : ℝ) / 2) * ‖f w‖) by ring]
        exact (mul_le_mul hrpow_diff (hC₀ hk4 f w) (by positivity) (by positivity)).trans_eq
          (by rw [← hk_pow]; ring)
      have hsplit : normalizedCuspForm k f z - normalizedCuspForm k f w =
          ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (f z - f w) +
            (((z.im ^ ((k : ℝ) / 2) - w.im ^ ((k : ℝ) / 2) : ℝ)) : ℂ) * f w := by
        rw [normalizedCuspForm_apply, normalizedCuspForm_apply]; push_cast; ring
      have hnorm_split : ‖normalizedCuspForm k f z - normalizedCuspForm k f w‖ ≤
          z.im ^ ((k : ℝ) / 2) * ‖f z - f w‖ +
            |z.im ^ ((k : ℝ) / 2) - w.im ^ ((k : ℝ) / 2)| * ‖f w‖ := by
        rw [hsplit]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg z.im_pos.le _), Real.norm_eq_abs]
      have hfac_nn : 0 ≤ (k : ℝ) ^ (7 / 4 : ℝ) *
          (dist (z : ℂ) (w : ℂ) / min z.im w.im) * peterssonNorm f :=
        by positivity [peterssonNorm_nonneg f]
      dsimp only [C]
      nlinarith [hnorm_split, hterm1, hterm2]

/-- Unit-norm cusp form perturbation bound: uniformly for all even weights `k ≥ 1`, all cusp forms
`f` with `peterssonNorm f = 1`, and all `z, w ∈ ℍ`,
`‖normalizedCuspForm k f z - normalizedCuspForm k f w‖ ≤
  C * k ^ (7 / 4) * (dist z w / min z.im w.im)`. -/
theorem prop_cusp_form_perturbation_bound :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 1 ≤ k → ∀ {f : CuspForm 𝒮ℒ (k : ℤ)},
      peterssonNorm f = 1 → ∀ z w : ℍ,
      ‖normalizedCuspForm k f z - normalizedCuspForm k f w‖ ≤
        C * (k : ℝ) ^ (7 / 4 : ℝ) * (dist (z : ℂ) (w : ℂ) / min z.im w.im) := by
  obtain ⟨C, hC_pos, hhom⟩ := prop_cusp_form_perturbation_bound_homog
  refine ⟨C, hC_pos, fun {_} _ hk1 {f} hf z w ↦ ?_⟩
  simpa only [hf, mul_one] using hhom hk1 f z w

end PerturbationBound

/-! ### 2. Hyperbolic Cap Volume Lower Bound on `fdTrunc Y` -/

section CapVolume

private lemma volume_box {a b c d : ℝ} (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    (volume : Measure ℍ) {τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b ∧ c < τ.im ∧ τ.im ≤ d} =
      ENNReal.ofReal ((b - a) * (d - c) / (c * d)) := by
  let B : Set ℍ := {τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b ∧ c < τ.im ∧ τ.im ≤ d}
  let Sd : Set ℍ := {τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b ∧ d < τ.im}
  let Sc : Set ℍ := {τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b ∧ c < τ.im}
  have hd : 0 < d := hc.trans_le hcd
  have hdisj : Disjoint B Sd := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2.2.2 h2.2.2
  have hunion : B ∪ Sd = Sc := by
    ext τ; simp only [B, Sd, Sc, mem_union, mem_ofPred_eq]
    refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ (le_or_gt τ.im d).imp (⟨h1, h2, h3, ·⟩) (⟨h1, h2, ·⟩)⟩
    rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, hcd.trans_lt h3⟩
  have hmeas_Sd : MeasurableSet Sd := by
    simp only [Sd, Set.ofPred_and]
    exact (isClosed_le continuous_const UpperHalfPlane.continuous_re).measurableSet.inter
      ((isClosed_le UpperHalfPlane.continuous_re continuous_const).measurableSet.inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im).measurableSet)
  have hsum : (volume : Measure ℍ) B + (volume : Measure ℍ) Sd = (volume : Measure ℍ) Sc := by
    rw [← measure_union hdisj hmeas_Sd, hunion]
  rw [ModularGroup.volume_verticalStrip hab hd, ModularGroup.volume_verticalStrip hab hc] at hsum
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum,
    ← ENNReal.ofReal_sub _ (div_nonneg (sub_nonneg.mpr hab) hd.le)]
  congr 1; field_simp [hc.ne', hd.ne']

/-- Uniform hyperbolic area lower bound for Euclidean caps inside `fdTrunc Y`: whenever `2 ≤ Y`,
`z₀ ∈ fdTrunc Y`, and `0 < r ≤ 1 / 10`, the cap `fdTrunc Y ∩ {z : ℍ | dist z z₀ ≤ r}` has
hyperbolic measure at least `ENNReal.ofReal (r ^ 2 / (16 * Y ^ 2))`. -/
theorem volume_fdTrunc_inter_closedBall_ge {Y : ℝ} (hY : 2 ≤ Y) {z₀ : ℍ} (hz₀ : z₀ ∈ fdTrunc Y)
    {r : ℝ} (hr : 0 < r) (hr_le : r ≤ 1 / 10) :
    ENNReal.ofReal (r ^ 2 / (16 * Y ^ 2)) ≤
      (volume : Measure ℍ) (fdTrunc Y ∩ {z : ℍ | dist (z : ℂ) (z₀ : ℂ) ≤ r}) := by
  obtain ⟨hz₀_fd, hy₀_le_Y⟩ := mem_fdTrunc_iff Y z₀ |>.mp hz₀
  set x₀ : ℝ := z₀.re
  set y₀ : ℝ := z₀.im
  have hx₀_abs : |x₀| ≤ 1 / 2 := hz₀_fd.2
  have hnorm_z₀ : 1 ≤ x₀ ^ 2 + y₀ ^ 2 := by
    have h := hz₀_fd.1; rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
    nlinarith
  have hy₀_ge : Real.sqrt 3 / 2 ≤ y₀ := ModularGroup.sqrt_three_div_two_le_im_of_mem_fd hz₀_fd
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  let a : ℝ := if x₀ ≤ 0 then x₀ else x₀ - r / 4
  let b : ℝ := if x₀ ≤ 0 then x₀ + r / 4 else x₀
  let c : ℝ := if y₀ ≤ 3 / 2 then y₀ + r / 2 else y₀ - 3 * r / 4
  let d : ℝ := if y₀ ≤ 3 / 2 then y₀ + 3 * r / 4 else y₀ - r / 2
  have hba : b - a = r / 4 := by dsimp only [a, b]; split_ifs <;> ring
  have hdc : d - c = r / 4 := by dsimp only [c, d]; split_ifs <;> ring
  have hab : a ≤ b := by linarith
  have hcd : c ≤ d := by linarith
  have hc_pos : 0 < c := by dsimp only [c]; split_ifs <;> linarith
  have hd_le_Y : d ≤ Y := by dsimp only [d]; split_ifs <;> linarith
  let B : Set ℍ := {τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b ∧ c < τ.im ∧ τ.im ≤ d}
  have hB_sub : B ⊆ fdTrunc Y ∩ {z : ℍ | dist (z : ℂ) (z₀ : ℂ) ≤ r} := by
    intro τ ⟨hxa, hxb, hyc, hyd⟩
    obtain ⟨hx₀_lo, hx₀_hi⟩ := abs_le.mp hx₀_abs
    have hx_abs : |τ.re| ≤ 1 / 2 := by
      dsimp only [a, b] at hxa hxb
      split_ifs at hxa hxb <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_diff : |τ.re - x₀| ≤ r / 4 := by
      dsimp only [a, b] at hxa hxb
      split_ifs at hxa hxb <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hy_diff : |τ.im - y₀| ≤ 3 * r / 4 := by
      dsimp only [c, d] at hyc hyd
      split_ifs at hyc hyd <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_sq_diff : x₀ ^ 2 - r / 4 ≤ τ.re ^ 2 := by
      have hsum_abs : |τ.re + x₀| ≤ 1 := (abs_add_le _ _).trans (by linarith)
      have hprod : |τ.re ^ 2 - x₀ ^ 2| ≤ r / 4 := by
        rw [show τ.re ^ 2 - x₀ ^ 2 = (τ.re - x₀) * (τ.re + x₀) by ring, abs_mul]
        simpa using mul_le_mul hx_diff hsum_abs (abs_nonneg _) (by positivity)
      linarith [(abs_le.mp hprod).1]
    have hunit : 1 ≤ Complex.normSq (τ : ℂ) := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      dsimp only [c, d] at hyc hyd; split_ifs at hyc hyd
      · have hy_sq_diff : r / 2 ≤ τ.im ^ 2 - y₀ ^ 2 := by
          rw [show τ.im ^ 2 - y₀ ^ 2 = (τ.im - y₀) * (τ.im + y₀) by ring]; nlinarith
        nlinarith
      · nlinarith [sq_nonneg τ.re]
    have hdist_le : dist (τ : ℂ) (z₀ : ℂ) ≤ r := by
      refine nonneg_le_nonneg_of_sq_le_sq hr.le ?_
      rw [← sq, ← sq, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      have hdx : (τ.re - x₀) ^ 2 ≤ (r / 4) ^ 2 :=
        (sq_abs (τ.re - x₀)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hx_diff 2)
      have hdy : (τ.im - y₀) ^ 2 ≤ (3 * r / 4) ^ 2 :=
        (sq_abs (τ.im - y₀)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hy_diff 2)
      nlinarith
    exact ⟨⟨⟨hunit, hx_abs⟩, hyd.trans hd_le_Y⟩, hdist_le⟩
  have hd_pos : 0 < d := hc_pos.trans_le hcd
  have hcd_le : c * d ≤ Y ^ 2 :=
    (mul_le_mul_of_nonneg_right hcd hd_pos.le).trans
      ((mul_le_mul hd_le_Y hd_le_Y hd_pos.le (by linarith)).trans_eq (sq Y).symm)
  refine (ENNReal.ofReal_le_ofReal ?_).trans ((volume_box hab hc_pos hcd).symm.trans_le
    (measure_mono hB_sub))
  rw [hba, hdc, show (r / 4) * (r / 4) / (c * d) = r ^ 2 / (16 * (c * d)) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hcd_le (by norm_num))

end CapVolume

/-! ### 3. Deterministic and Expected Supremum-to-$L^p$ Bounds on `fdTrunc Y` -/

section SupToLp

/-- Deterministic supremum-to-$L^p$ bound on `fdTrunc Y`: uniformly for `k ≥ 1`, `Y ≥ 2`, `p ≥ 1`,
`0 < r ≤ 1 / 10`, and any unit-Petersson-norm cusp form `f`,
`supNormOn (fdTrunc Y) (normalizedCuspForm k f) ≤
  (16 * Y ^ 2 / r ^ 2) ^ (1 / p) * lpNormOn p (fdTrunc Y) (normalizedCuspForm k f) +
    C * k ^ (7 / 4) * r`. -/
theorem supNormOn_fdTrunc_le_lpNormOn_add :
    ∃ C > 0, ∀ {k : ℕ}, 1 ≤ k → ∀ {Y : ℝ}, 2 ≤ Y → ∀ {p r : ℝ}, 1 ≤ p → 0 < r →
      r ≤ 1 / 10 → ∀ {f : CuspForm 𝒮ℒ (k : ℤ)}, peterssonNorm f = 1 →
      supNormOn (fdTrunc Y) (normalizedCuspForm k f) ≤
        (16 * Y ^ 2 / r ^ 2) ^ (1 / p) * lpNormOn p (fdTrunc Y) (normalizedCuspForm k f) +
          C * (k : ℝ) ^ (7 / 4 : ℝ) * r := by
  obtain ⟨C₀, hC₀_pos, hpert⟩ := prop_cusp_form_perturbation_bound_homog
  refine ⟨2 * C₀, by positivity, fun {k} hk1 {Y} hY {p r} hp hr hr_le {f} hf ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  obtain ⟨z₀, hz₀, hz₀_max⟩ := (isCompact_fdTrunc Y).exists_isMaxOn
    (nonempty_of_measure_ne_zero (volume_fdTrunc_pos hY).ne')
    (continuous_normalizedCuspForm k f).norm.continuousOn
  have hsup_eq : supNormOn (fdTrunc Y) (normalizedCuspForm k f) = ‖normalizedCuspForm k f z₀‖ :=
    le_antisymm (supNormOn_normalizedCuspForm_le (norm_nonneg _) fun z hz ↦ hz₀_max hz)
      (norm_normalizedCuspForm_le_supNormOn hz₀)
  rw [hsup_eq]
  set A : ℝ := ‖normalizedCuspForm k f z₀‖ - 2 * C₀ * (k : ℝ) ^ (7 / 4 : ℝ) * r
  rcases le_or_gt A 0 with hA_np | hA_pos
  · have hnn := mul_nonneg (by positivity : 0 ≤ (16 * Y ^ 2 / r ^ 2) ^ (1 / p))
      (lpNormOn_nonneg p (fdTrunc Y) (normalizedCuspForm k f))
    dsimp only [A] at hA_np; linarith
  · let R_cap : Set ℍ := fdTrunc Y ∩ {z : ℍ | dist (z : ℂ) (z₀ : ℂ) ≤ r}
    have hR_meas : MeasurableSet R_cap :=
      (measurableSet_fdTrunc Y).inter
        (isClosed_le (UpperHalfPlane.continuous_coe.dist continuous_const)
          continuous_const).measurableSet
    have hR_lt_top : (volume : Measure ℍ) R_cap < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_left) (volume_fdTrunc_lt_top Y)
    have hvol_cap : r ^ 2 / (16 * Y ^ 2) ≤ (volume : Measure ℍ).real R_cap := by
      rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ 2 / (16 * Y ^ 2))]
      exact ENNReal.toReal_mono hR_lt_top.ne (volume_fdTrunc_inter_closedBall_ge hY hz₀ hr hr_le)
    have hpt_cap : ∀ z ∈ R_cap, A ^ p ≤ ‖normalizedCuspForm k f z‖ ^ p := by
      intro z ⟨hz_fd, hz_dist⟩
      have hsqrt3 : 1 < Real.sqrt 3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
      have hmin_ge : 1 / 2 ≤ min z₀.im z.im := le_min
        (by linarith [ModularGroup.sqrt_three_div_two_le_im_of_mem_fd hz₀.1])
        (by linarith [ModularGroup.sqrt_three_div_two_le_im_of_mem_fd hz_fd.1])
      have hquot : dist (z₀ : ℂ) (z : ℂ) / min z₀.im z.im ≤ 2 * r := by
        rw [dist_comm]
        exact (div_le_div₀ hr.le hz_dist (by norm_num) hmin_ge).trans_eq (by ring)
      have hdiff : ‖normalizedCuspForm k f z₀‖ - ‖normalizedCuspForm k f z‖ ≤
          2 * C₀ * (k : ℝ) ^ (7 / 4 : ℝ) * r :=
        (norm_sub_norm_le _ _).trans ((hpert hk1 f z₀ z).trans (by
          rw [hf, mul_one]
          linarith [mul_le_mul_of_nonneg_left hquot
            (by positivity : 0 ≤ C₀ * (k : ℝ) ^ (7 / 4 : ℝ))]))
      exact Real.rpow_le_rpow hA_pos.le (by dsimp only [A]; linarith) hp_pos.le
    obtain ⟨B_sup, _, hB_sup⟩ := exists_bound_normalizedCuspForm k f
    have hint_fd : IntegrableOn (fun z ↦ ‖normalizedCuspForm k f z‖ ^ p) (fdTrunc Y)
        (volume : Measure ℍ) :=
      IntegrableOn.of_bound (volume_fdTrunc_lt_top Y)
        (((continuous_normalizedCuspForm k f).norm).rpow_const
          fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
        (B_sup ^ p) (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hB_sup z) hp_pos.le)
    have hint_le : A ^ p * (r ^ 2 / (16 * Y ^ 2)) ≤
        ∫ z in fdTrunc Y, ‖normalizedCuspForm k f z‖ ^ p ∂(volume : Measure ℍ) := by
      calc A ^ p * (r ^ 2 / (16 * Y ^ 2))
          ≤ (volume : Measure ℍ).real R_cap * A ^ p := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hvol_cap (by positivity)
        _ = ∫ _ in R_cap, A ^ p ∂(volume : Measure ℍ) := (setIntegral_const _).symm
        _ ≤ ∫ z in R_cap, ‖normalizedCuspForm k f z‖ ^ p ∂(volume : Measure ℍ) :=
            setIntegral_mono_on (integrableOn_const hR_lt_top.ne)
              (hint_fd.mono_set inter_subset_left) hR_meas hpt_cap
        _ ≤ ∫ z in fdTrunc Y, ‖normalizedCuspForm k f z‖ ^ p ∂(volume : Measure ℍ) :=
            setIntegral_mono_set hint_fd
              (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Filter.Eventually.of_forall inter_subset_left)
    have hA_pow_le : A ^ p ≤ (16 * Y ^ 2 / r ^ 2) *
        ∫ z in fdTrunc Y, ‖normalizedCuspForm k f z‖ ^ p ∂(volume : Measure ℍ) := by
      have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 16 * Y ^ 2 / r ^ 2)
      have hcancel : (16 * Y ^ 2 / r ^ 2) * (A ^ p * (r ^ 2 / (16 * Y ^ 2))) = A ^ p := by
        field_simp [hr.ne', (by linarith : (0 : ℝ) < Y).ne']
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hA_pow_le (one_div_nonneg.mpr hp_pos.le)
    have hint_nn : 0 ≤ ∫ z in fdTrunc Y, ‖normalizedCuspForm k f z‖ ^ p ∂(volume : Measure ℍ) :=
      setIntegral_nonneg_of_ae_restrict
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    rw [← Real.rpow_mul hA_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hint_nn, ← lpNormOn_def] at hrpow
    dsimp only [A] at hrpow; linarith

/-- Expected supremum-to-$L^p$ bound on `fdTrunc Y`: uniformly for even `k ≥ 12` (`k ≠ 14`), any
Petersson-orthonormal basis `B`, `Y ≥ 2`, `p ≥ 1`, and `0 < r ≤ 1 / 10`,
`E[supNormOn (fdTrunc Y) h_k] ≤
  (16 * Y ^ 2 / r ^ 2) ^ (1 / p) * E[lpNormOn p (fdTrunc Y) h_k] + C * k ^ (7 / 4) * r`. -/
theorem expectation_supNormOn_fdTrunc_le :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {Y : ℝ}, 2 ≤ Y → ∀ {p r : ℝ}, 1 ≤ p → 0 < r → r ≤ 1 / 10 →
      ∫ u, supNormOn (fdTrunc Y) (normalizedRandomCuspForm k B u)
          ∂sphereProb (dimCuspForm k) ≤
        (16 * Y ^ 2 / r ^ 2) ^ (1 / p) *
          (∫ u, lpNormOn p (fdTrunc Y) (normalizedRandomCuspForm k B u)
            ∂sphereProb (dimCuspForm k)) +
          C * (k : ℝ) ^ (7 / 4 : ℝ) * r := by
  obtain ⟨C, hC_pos, hdet⟩ := supNormOn_fdTrunc_le_lpNormOn_add
  refine ⟨C, hC_pos, fun {k} hk hk12 hk14 {B} hB {Y} hY {p r} hp hr hr_le ↦ ?_⟩
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) := isProbabilityMeasure_sphereProb hN
  have hint_sup : Integrable (fun u ↦ supNormOn (fdTrunc Y) (normalizedRandomCuspForm k B u))
      (sphereProb (dimCuspForm k)) :=
    (continuous_supNormOn_normalizedRandomCuspForm k B (fdTrunc Y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_lp : Integrable (fun u ↦ lpNormOn p (fdTrunc Y) (normalizedRandomCuspForm k B u))
      (sphereProb (dimCuspForm k)) :=
    (continuous_lpNormOn_normalizedRandomCuspForm k B (by linarith)
      (volume_fdTrunc_lt_top Y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpw : ∀ u : SphereSample (dimCuspForm k),
      supNormOn (fdTrunc Y) (normalizedRandomCuspForm k B u) ≤
        (16 * Y ^ 2 / r ^ 2) ^ (1 / p) *
          lpNormOn p (fdTrunc Y) (normalizedRandomCuspForm k B u) +
          C * (k : ℝ) ^ (7 / 4 : ℝ) * r := fun u ↦ by
    rw [normalizedRandomCuspForm_def]
    exact hdet (by omega) hY hp hr hr_le (peterssonNorm_randomCuspForm_eq_one hB u)
  calc
    ∫ u, supNormOn (fdTrunc Y) (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)
        ≤ ∫ u, ((16 * Y ^ 2 / r ^ 2) ^ (1 / p) *
            lpNormOn p (fdTrunc Y) (normalizedRandomCuspForm k B u) +
            C * (k : ℝ) ^ (7 / 4 : ℝ) * r) ∂sphereProb (dimCuspForm k) :=
          integral_mono hint_sup ((hint_lp.const_mul _).add (integrable_const _)) hpw
    _ = (16 * Y ^ 2 / r ^ 2) ^ (1 / p) *
          (∫ u, lpNormOn p (fdTrunc Y) (normalizedRandomCuspForm k B u)
            ∂sphereProb (dimCuspForm k)) +
          C * (k : ℝ) ^ (7 / 4 : ℝ) * r := by
          rw [integral_add (hint_lp.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]

end SupToLp

/-! ### 4. Strict Positivity of Compact Supremum on the Sphere -/

section SpherePositivity

/-- Strict positivity of the supremum norm on any compact subset `K ⊆ ℍ` of positive hyperbolic
measure for any nonzero cusp form `f`. -/
theorem supNormOn_pos_of_ne_zero {K : Set ℍ} (hK : IsCompact K)
    (hvol : 0 < (volume : Measure ℍ) K) {k : ℕ} {f : CuspForm 𝒮ℒ (k : ℤ)} (hf : f ≠ 0) :
    0 < supNormOn K (normalizedCuspForm k f) := by
  by_contra hnot
  have hsup0 : supNormOn K (normalizedCuspForm k f) = 0 :=
    le_antisymm (not_lt.mp hnot) (supNormOn_nonneg K (normalizedCuspForm k f))
  have hfK : ∀ z ∈ K, f z = 0 := fun z hz ↦ by
    have hle : z.im ^ ((k : ℝ) / 2) * ‖f z‖ ≤ 0 :=
      (norm_normalizedCuspForm k f z).symm.trans_le
        (hsup0 ▸ norm_normalizedCuspForm_le_supNormOn hz)
    have h0 := le_antisymm hle (by positivity [z.im_pos])
    exact norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Real.rpow_pos_of_pos z.im_pos _).ne')
  have hK_inf : K.Infinite := fun hfin ↦ hvol.ne' (hfin.measure_zero (volume : Measure ℍ))
  obtain ⟨z₀, -, hacc⟩ := hK_inf.exists_accPt_of_subset_isCompact hK Subset.rfl
  have hfreq_K : ∃ᶠ z in 𝓝[≠] z₀, z ∈ K := accPt_iff_frequently_nhdsNE.mp hacc
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  let F : ℂ → ℂ := f ∘ UpperHalfPlane.ofComplex
  have hF_ana : AnalyticOnNhd ℂ F U :=
    (differentiableOn_cuspForm_ofComplex f).analyticOnNhd (isOpen_lt continuous_const
      Complex.continuous_im)
  have htend : Tendsto ((↑) : ℍ → ℂ) (𝓝[≠] z₀) (𝓝[≠] (z₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨UpperHalfPlane.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun _ hz ↦ mt UpperHalfPlane.ext hz⟩
  have hfreq_F_z₀ : ∃ᶠ z : ℍ in 𝓝[≠] z₀, F (z : ℂ) = 0 :=
    hfreq_K.mono fun z hz ↦ by
      change f (UpperHalfPlane.ofComplex (z : ℂ)) = 0
      rw [UpperHalfPlane.ofComplex_apply]; exact hfK z hz
  have heq0 : EqOn F 0 U :=
    hF_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected z₀.im_pos fun h ↦ hfreq_F_z₀ (htend.eventually h)
  exact hf (DFunLike.ext _ _ fun z ↦ by
    simpa [F, UpperHalfPlane.ofComplex_apply] using heq0 z.im_pos)

/-- Uniform strictly positive lower bound for `supNormOn K (normalizedRandomCuspForm k B u)` across
all `u : SphereSample (dimCuspForm k)` whenever `K ⊆ ℍ` is compact with positive hyperbolic
measure and `B` is a Petersson-orthonormal basis (`Even k`, `12 ≤ k`, `k ≠ 14`). -/
theorem exists_pos_lower_bound_supNormOn_sphere {K : Set ℍ} (hK : IsCompact K)
    (hvol : 0 < (volume : Measure ℍ) K) {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k) (hk14 : k ≠ 14)
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) :
    ∃ m > 0, ∀ u : SphereSample (dimCuspForm k),
      m ≤ supNormOn K (normalizedRandomCuspForm k B u) := by
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : Nonempty (SphereSample (dimCuspForm k)) :=
    ⟨⟨EuclideanSpace.single (Sum.inl ⟨0, hN⟩) 1, by simp⟩⟩
  obtain ⟨u_min, -, hu_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_supNormOn_normalizedRandomCuspForm k B K).continuousOn
  have hne0 : randomCuspForm k B u_min ≠ 0 := fun h0 ↦ by
    have hp1 := peterssonNorm_randomCuspForm_eq_one hB u_min
    rw [h0, peterssonNorm_zero] at hp1; exact zero_ne_one hp1
  refine ⟨supNormOn K (normalizedRandomCuspForm k B u_min), ?_, fun u ↦ hu_min (mem_univ u)⟩
  rw [normalizedRandomCuspForm_def]
  exact supNormOn_pos_of_ne_zero hK hvol hne0

end SpherePositivity

end Papers.arxiv_2508_16813
