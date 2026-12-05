/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Jakimiuk, Colin Tang, Tomasz Tkocz,
   "Khinchin inequalities for uniforms on spheres with a deficit", arXiv:2506.22040,
   https://arxiv.org/abs/2506.22040, DOI: https://doi.org/10.1007/s00209-026-04016-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_22040.DeficitDefs

import PaperLib.Probability.Moments.SphericalKhinchin.KonigKwapien
import PaperLib.Probability.Moments.SphericalKhinchin.LowerKhinchin
import PaperLib.Probability.Moments.SphericalKhinchin.SchurMonotonicity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2506_22040.PointwiseDeficit

/-!
# Sharp Khinchin Inequalities for Uniforms on Spheres with a Gaussian Deficit

This module formalizes Wendel's Gamma inequalities, the universal
spherical--Gaussian lower Khinchin inequalities (Lemma 5), Schur-concavity and homogeneous
$L_p$-$L_2$ comparison for spherical sums, the main Gaussian-comparison
Khinchin inequality with an explicit $\ell_4$ deficit (Theorem 1, including covariance-characterized
Gaussian, ambient-measure, and $p = 2$ equality forms), the $n = 1$ optimality remark bounding
$c_{p,d} \le \mathbb{E}\|Z\|^p - 1$, and concrete non-vacuity witnesses in both the subquartic
($2 \le p \le 4$) and superquartic ($p > 4$) regimes on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `Papers.arxiv_2506_22040.wendel_gamma_ineq`,
  `Papers.arxiv_2506_22040.wendel_gamma_ratio_le`: Wendel's Gamma inequalities
  $\Gamma(x + 1) \le (x + s)^{1 - s} \Gamma(x + s)$ and
  $\left(\frac{x}{x + s}\right)^{1 - s} \le \frac{\Gamma(x + s)}{x^s \Gamma(x)}$ for $x > 0$
  and $0 < s < 1$.
* `Papers.arxiv_2506_22040.lower_khinchin_sphere_bound`,
  `Papers.arxiv_2506_22040.lower_khinchin_hybrid_bound`: universal lower Khinchin inequalities
  with constant $0.77$ for independent uniform spherical vectors and hybrid spherical--Gaussian
  sums in dimension $d \ge 2$ for every $q > 0$.
* `Papers.arxiv_2506_22040.khinchin_sphere_schur_concave`,
  `Papers.arxiv_2506_22040.khinchin_sphere_homogeneous`: Schur-concavity of $p$-th moments
  on $\mathbb{R}_+^n$ and the homogeneous $L_p$-$L_2$ comparison inequality for $p \ge 2$.
* `Papers.arxiv_2506_22040.khinchin_sphere_gaussian_deficit`,
  `Papers.arxiv_2506_22040.khinchin_sphere_gaussian_deficit_of_isGaussian`,
  `Papers.arxiv_2506_22040.khinchin_sphere_gaussian_deficit_ambient`,
  `Papers.arxiv_2506_22040.khinchin_sphere_gaussian_deficit_eq_of_two`: Theorem 1,
  $\mathbb{E}\|\sum_{j=1}^n a_j \xi_j\|^p \le \mathbb{E}\|Z\|^p - c_{p,d} \sum_{j=1}^n a_j^4$
  for $d \ge 2$, $p \ge 2$, and $\sum_{j=1}^n a_j^2 = 1$, together with its covariance-characterized
  Gaussian form, ambient spherical law form, and $p = 2$ equality case.
* `Papers.arxiv_2506_22040.sphericalMainDeficitConst_le_gaussian_moment_sub_one`: the $n = 1$
  optimality bound $c_{p,d} \le \mathbb{E}\|Z\|^p - 1$ for $d \ge 2$ and $p \ge 2$.
* `Papers.arxiv_2506_22040.theorem1_intended_domain_witness_subquartic`,
  `Papers.arxiv_2506_22040.theorem1_intended_domain_witness_superquartic`: intended-domain
  non-vacuity witnesses for Theorem 1 on $\mathbb{R}^3$ at $p = 3$ and $p = 5$ with strictly
  positive deficit term.

## Source correspondence

Corresponds to `khinchin-spheres-stab.tex` (`arXiv:2506.22040`):
* `\label{eq:Wen}` — `Papers.arxiv_2506_22040.wendel_gamma_ineq`,
  `Papers.arxiv_2506_22040.wendel_gamma_ratio_le`.
* `\label{lm:Khin}` — `Papers.arxiv_2506_22040.lower_khinchin_sphere_bound`,
  `Papers.arxiv_2506_22040.lower_khinchin_hybrid_bound`.
* Section 1.2 (Schur-concavity on $\mathbb{R}_+^n$) and `\label{eq:LpL2}` —
  `Papers.arxiv_2506_22040.khinchin_sphere_schur_concave`,
  `Papers.arxiv_2506_22040.khinchin_sphere_homogeneous`.
* `\label{thm:main}`, `\label{eq:LpL2-deficit}` —
  `Papers.arxiv_2506_22040.khinchin_sphere_gaussian_deficit`,
  `Papers.arxiv_2506_22040.khinchin_sphere_gaussian_deficit_of_isGaussian`,
  `Papers.arxiv_2506_22040.khinchin_sphere_gaussian_deficit_ambient`,
  `Papers.arxiv_2506_22040.khinchin_sphere_gaussian_deficit_eq_of_two`.
* Remark after `\label{thm:main}` ($n = 1$ bound) —
  `Papers.arxiv_2506_22040.sphericalMainDeficitConst_le_gaussian_moment_sub_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_22040

/-! ### 1. Wendel's Gamma Inequalities, Lemma 5, Schur-Concavity, and $L_p$-$L_2$ Comparison -/

section WendelAndLowerKhinchin

/-- **Wendel's Gamma inequality**: for $x > 0$ and $0 < s < 1$,
$\Gamma(x + 1) \le (x + s)^{1 - s} \Gamma(x + s)$. -/
theorem wendel_gamma_ineq {x s : ℝ} (hx : 0 < x) (hs0 : 0 < s) (hs1 : s < 1) :
    Real.Gamma (x + 1) ≤ (x + s) ^ (1 - s) * Real.Gamma (x + s) :=
  Real.Gamma_add_one_le_rpow_mul_Gamma_add hx hs0.le hs1.le

/-- **Wendel's Gamma ratio inequality** (`\label{eq:Wen}` second inequality): for $x > 0$ and
$0 < s < 1$,
$\left(\frac{x}{x + s}\right)^{1 - s} \le \frac{\Gamma(x + s)}{x^s \Gamma(x)}$. -/
theorem wendel_gamma_ratio_le {x s : ℝ} (hx : 0 < x) (hs0 : 0 < s) (hs1 : s < 1) :
    (x / (x + s)) ^ (1 - s) ≤ Real.Gamma (x + s) / (x ^ s * Real.Gamma x) :=
  Real.rpow_div_le_Gamma_add_div_rpow_mul_Gamma hx hs0.le hs1.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 5** (`\label{lm:Khin}`, spherical case): for $d = \mathrm{finrank}_{\mathbb{R}} E \ge 2$
and independent uniform unit-sphere vectors $\xi_1, \dots, \xi_n$ on $S(E)$, real weights
$a_1, \dots, a_n$, and $q > 0$,
$\frac{77}{100} (\sum_i a_i^2)^{q/2} \le \mathbb{E}\|\sum_i a_i \xi_i\|^q$. -/
theorem lower_khinchin_sphere_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) {ξ : Fin n → Ω → sphere (0 : E) 1}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    (a : Fin n → ℝ) {q : ℝ} (hq : 0 < q) :
    (77 / 100 : ℝ) * (∑ i, a i ^ 2) ^ (q / 2) ≤ ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ q ∂P :=
  lower_khinchin_sphere hd hind hξ a hq

/-- **Lemma 5** (`\label{lm:Khin}`, hybrid spherical--Gaussian case): the same universal lower
Khinchin inequality with constant $77 / 100$ holds when each independent summand $X_i$ has either
the ambient uniform spherical law `uniformSphereAmbientMeasure E` or the isotropic spherical
Gaussian law `isotropicSphereGaussian E`. -/
theorem lower_khinchin_hybrid_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) {X : Fin n → Ω → E}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : Fin n → ℝ) {q : ℝ} (hq : 0 < q) :
    (77 / 100 : ℝ) * (∑ i, a i ^ 2) ^ (q / 2) ≤ ∫ ω, ‖∑ i, a i • X i ω‖ ^ q ∂P :=
  lower_khinchin_sphere_hybrid hd hind hX a hq

/-- **Schur-concavity of spherical $p$-th moments** (Section 1.2, Baernstein--Culverhouse): for
$d = \mathrm{finrank}_{\mathbb{R}} E \ge 2$, $p \ge 2$, and nonnegative vectors
$x, y \in \mathbb{R}_+^n$ with $x \prec y$,
$\mathbb{E}\|\sum_i \sqrt{y_i}\,\xi_i\|^p \le \mathbb{E}\|\sum_i \sqrt{x_i}\,\xi_i\|^p$. -/
theorem khinchin_sphere_schur_concave {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 2 ≤ finrank ℝ E) {ξ : Fin n → Ω → sphere (0 : E) 1}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hmaj : TauCeti.MajorizedBy x y) {p : ℝ} (hp : 2 ≤ p) :
    ∫ ω, ‖∑ i, Real.sqrt (y i) • (ξ i ω : E)‖ ^ p ∂P ≤
      ∫ ω, ‖∑ i, Real.sqrt (x i) • (ξ i ω : E)‖ ^ p ∂P := by
  have hmaj' : TauCeti.MajorizedBy
      (fun i ↦ Real.sqrt (x i) ^ 2) (fun i ↦ Real.sqrt (y i) ^ 2) := by
    have hx_eq : (fun i ↦ Real.sqrt (x i) ^ 2) = x := funext fun i ↦ Real.sq_sqrt (hx i)
    have hy_eq : (fun i ↦ Real.sqrt (y i) ^ 2) = y := funext fun i ↦ Real.sq_sqrt (hy i)
    rw [hx_eq, hy_eq]
    exact hmaj
  exact integral_rpow_norm_sum_smul_le_of_majorizedBy hd hind hξ hmaj' hp

/-- **Homogeneous $L_p$-$L_2$ Khinchin comparison inequality** (`\label{eq:LpL2}`,
König--Kwapień): for $d = \mathrm{finrank}_{\mathbb{R}} E \ge 2$, $p \ge 2$, and arbitrary real
scalars $a_1, \dots, a_n$,
$\mathbb{E}\|\sum_i a_i \xi_i\|^p \le
(\mathbb{E}\|Z\|^p)(\mathbb{E}\|\sum_i a_i \xi_i\|^2)^{p/2}$. -/
theorem khinchin_sphere_homogeneous {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 2 ≤ finrank ℝ E) {ξ : Fin n → Ω → sphere (0 : E) 1}
    {Z : Ω → E} (hind : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    (hZ : HasLaw Z (isotropicSphereGaussian E) P)
    {p : ℝ} (hp : 2 ≤ p) (a : Fin n → ℝ) :
    ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P ≤
      (∫ ω, ‖Z ω‖ ^ p ∂P) * (∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ 2 ∂P) ^ (p / 2) := by
  have hZ_eq : ∫ ω, ‖Z ω‖ ^ p ∂P = ∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E :=
    hZ.integral_comp (continuous_norm.measurable.pow_const p).aestronglyMeasurable
  have hsq_eq : ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ 2 ∂P = ∑ i, a i ^ 2 :=
    integral_norm_sq_sum_smul_sphere (by omega) hind hξ a
  rw [hZ_eq, hsq_eq, mul_comm]
  exact integral_rpow_norm_sum_smul_sphere_le_isotropicSphereGaussian hd hind hξ a hp

end WendelAndLowerKhinchin

/-! ### 2. Cutoff, Elementary Inequalities, and Majorization Construction -/

section CutoffAndMajorization

/-- The $\ell_\infty$ cutoff $m_p = 1$ for $p \le 4$ and $m_p = \sqrt{1 - 2^{-1/(p - 4)}}$ for
$p > 4$. -/
private def cutoff (p : ℝ) : ℝ :=
  if p ≤ 4 then 1 else Real.sqrt (1 - (2 : ℝ) ^ (-(1 / (p - 4))))

private lemma cutoff_of_le_four {p : ℝ} (hp : p ≤ 4) : cutoff p = 1 := by
  simp only [cutoff, hp, ↓reduceIte]

private lemma cutoff_sq_of_four_lt {p : ℝ} (hp : 4 < p) :
    cutoff p ^ 2 = 1 - (2 : ℝ) ^ (-(1 / (p - 4))) := by
  have hneg : -(1 / (p - 4)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hp))
  have hlt : (2 : ℝ) ^ (-(1 / (p - 4))) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hneg
  simp only [cutoff, not_le.mpr hp, ↓reduceIte]
  exact Real.sq_sqrt (by linarith)

private lemma cutoff_bounds_of_four_lt {p : ℝ} (hp : 4 < p) : 0 < cutoff p ∧ cutoff p < 1 := by
  have hneg : -(1 / (p - 4)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hp))
  have hlt : (2 : ℝ) ^ (-(1 / (p - 4))) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hneg
  have hpos : 0 < (2 : ℝ) ^ (-(1 / (p - 4))) := Real.rpow_pos_of_pos zero_lt_two _
  simp only [cutoff, not_le.mpr hp, ↓reduceIte]
  exact ⟨Real.sqrt_pos.mpr (by linarith), (Real.sqrt_lt' one_pos).mpr (by linarith)⟩

/-- Elementary analytic bound for Case 2: $m_p^4 = (1 - 2^{-1/(p-4)})^2 > \frac{1}{3 p (p - 2)}$
for every $p > 4$. -/
private lemma inv_three_mul_lt_cutoff_pow_four {p : ℝ} (hp : 4 < p) :
    1 / (3 * p * (p - 2)) < cutoff p ^ 4 := by
  set u : ℝ := p - 4
  have hu : 0 < u := sub_pos.mpr hp
  set L : ℝ := Real.log 2
  have hL_gt : (69 / 100 : ℝ) < L := by linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  set t : ℝ := L / u
  have hexp_eq : (2 : ℝ) ^ (-(1 / (p - 4))) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; dsimp only [t, L, u]; ring
  have hexp_le : Real.exp (-t) ≤ (t + 1)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (Real.add_one_le_exp t)
  have hfrac_le : L / (u + L) ≤ cutoff p ^ 2 := by
    rw [cutoff_sq_of_four_lt hp, hexp_eq]
    have h1 : 1 - (t + 1)⁻¹ = L / (u + L) := by
      dsimp only [t]; field_simp [hu.ne', (add_pos hu hL_pos).ne']; ring
    linarith
  have hsq_le : (L / (u + L)) ^ 2 ≤ cutoff p ^ 4 := by
    rw [show cutoff p ^ 4 = (cutoff p ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hfrac_le 2
  have hstrict : 1 / (3 * p * (p - 2)) < (L / (u + L)) ^ 2 := by
    rw [div_pow, div_lt_div_iff₀ (by nlinarith) (by positivity)]
    have hpoly : 3 * p * (p - 2) * L ^ 2 - (u + L) ^ 2 =
        (3 * L ^ 2 - 1) * u ^ 2 + 2 * L * (9 * L - 1) * u + 23 * L ^ 2 := by
      dsimp only [u]; ring
    have h1 : 0 < 3 * L ^ 2 - 1 := by nlinarith
    have h2 : 0 < 9 * L - 1 := by linarith
    have hpos_sum : 0 < (3 * L ^ 2 - 1) * u ^ 2 + 2 * L * (9 * L - 1) * u + 23 * L ^ 2 := by
      positivity
    linarith
  exact hstrict.trans_le hsq_le

/-- Convexity of `y ↦ y ^ q` on `[δ, ∞)` for `q ≤ 0` and `δ > 0`. -/
private lemma convexOn_rpow_Ici_of_nonpos {q δ : ℝ} (hq : q ≤ 0) (hδ : 0 < δ) :
    ConvexOn ℝ (Ici δ) (fun y : ℝ ↦ y ^ q) := by
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ ↦ y ^ q) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ))
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne')
      (f' := fun y ↦ q * y ^ (q - 1)) (f'' := fun y ↦ q * (q - 1) * y ^ (q - 2))
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact (((hasDerivAt_id y).rpow_const (p := q) (Or.inl hy.ne')).congr_deriv
          (by simp)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact ((((hasDerivAt_id y).rpow_const (p := q - 1) (Or.inl hy.ne')).const_mul q).congr_deriv
          (by
            have hsub : q - 1 - 1 = q - 2 := by ring
            simp only [id, one_mul, hsub]
            ring)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hq (by linarith))
          (Real.rpow_nonneg hy.le _))
  exact hconv.subset (Ici_subset_Ioi.mpr hδ) (convex_Ici δ)

/-- Numerical constant comparison $1/2 \le 0.77 \cdot 2^{-1/2}$. -/
private lemma half_le_lower_khinchin_const_mul_inv_sqrt_two :
    (1 / 2 : ℝ) ≤ (77 / 100 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
  linarith [(Real.sqrt_le_left (by norm_num)).mpr (by norm_num : (2 : ℝ) ≤ (77 / 50) ^ 2)]

/-- Majorization comparison for Case 2: if $N \ge 2$, $0 \le m < 1$ with $N m^2 \ge 1$, and
$\sum_{i=1}^N u_i^2 = 1$ with some $u_{i_0}^2 > m^2$, then the two-level vector
$(m^2, \frac{1 - m^2}{N - 1}, \dots, \frac{1 - m^2}{N - 1})$ is majorized by
$(u_1^2, \dots, u_N^2)$. -/
private lemma majorizedBy_two_level {N : ℕ} (h2N : 2 ≤ N) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hNm : 1 ≤ (N : ℝ) * m ^ 2) {u : Fin N → ℝ} (hu_sum : ∑ i, u i ^ 2 = 1)
    {i₀ : Fin N} (hi₀ : m ^ 2 < u i₀ ^ 2) :
    TauCeti.MajorizedBy
      (fun i : Fin N ↦ (if i.val = 0 then m else Real.sqrt ((1 - m ^ 2) / ((N : ℝ) - 1))) ^ 2)
      (fun i : Fin N ↦ u i ^ 2) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2N
    linarith
  have h1m_pos : 0 < 1 - m ^ 2 := by nlinarith
  have hq_nn : 0 ≤ (1 - m ^ 2) / ((N : ℝ) - 1) := div_nonneg h1m_pos.le hN1_pos.le
  have hq_le : (1 - m ^ 2) / ((N : ℝ) - 1) ≤ m ^ 2 := (div_le_iff₀ hN1_pos).mpr (by linarith)
  let x : Fin N → ℝ :=
    fun i ↦ (if i.val = 0 then m else Real.sqrt ((1 - m ^ 2) / ((N : ℝ) - 1))) ^ 2
  have hx_eq : ∀ i : Fin N, x i = if i.val = 0 then m ^ 2 else (1 - m ^ 2) / ((N : ℝ) - 1) :=
    fun i ↦ by dsimp only [x]; split_ifs <;> [rfl; exact Real.sq_sqrt hq_nn]
  have hx_anti : Antitone x := fun i j hij ↦ by
    rw [hx_eq i, hx_eq j]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp only [hi, hj, ↓reduceIte, le_rfl]
    · simp only [hi, hj, ↓reduceIte]; exact hq_le
    · exfalso; have := Fin.le_def.mp hij; omega
    · simp only [hi, hj, ↓reduceIte, le_rfl]
  let z0 : Fin N := ⟨0, by omega⟩
  have hx_sum : ∑ i : Fin N, x i = 1 := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ z0)]
    have hz0 : x z0 = m ^ 2 := by rw [hx_eq z0]; simp [z0]
    have hcongr : ∀ i ∈ Finset.univ.erase z0, x i = (1 - m ^ 2) / ((N : ℝ) - 1) := fun i hi ↦ by
      have hne : i.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      rw [hx_eq i]; simp only [hne, ↓reduceIte]
    rw [hz0, Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp [hN1_pos.ne']; ring
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hx_sum.trans hu_sum.symm⟩
  rw [TauCeti.decSort_eq_self_of_antitone hx_anti]
  set y : Fin N → ℝ := TauCeti.decSort (fun i ↦ u i ^ 2)
  have hy_sum : ∑ i : Fin N, y i = 1 := by dsimp only [y]; rw [TauCeti.sum_decSort, hu_sum]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  rcases le_or_gt N k with hNk | hkN
  · rw [TauCeti.prefixSum_of_le hNk, TauCeti.prefixSum_of_le hNk, hx_sum, hy_sum]
  set M : ℝ := y z0
  have hmM : m ^ 2 ≤ M :=
    hi₀.le.trans (TauCeti.le_decSort_zero (fun i ↦ u i ^ 2) (by omega) i₀)
  let A : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.val < k)
  let A' : Finset (Fin N) := A.erase z0
  let B : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ ¬ i.val < k)
  have hz0A : z0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_pos⟩
  have hA_card : A.card = k := by
    have hbij : A = Finset.univ.map (Fin.castLEEmb hkN.le) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hA'_card : A'.card = k - 1 := by rw [Finset.card_erase_of_mem hz0A, hA_card]
  have hB_card : B.card = N - k := by
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : A ∪ B = Finset.univ := by
      ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact em _
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at htot; omega
  have hpx : TauCeti.prefixSum k x =
      m ^ 2 + ((k - 1 : ℕ) : ℝ) * ((1 - m ^ 2) / ((N : ℝ) - 1)) := by
    rw [TauCeti.prefixSum_def]
    change ∑ i ∈ A, x i = _
    rw [← Finset.add_sum_erase A x hz0A]
    have hz0 : x z0 = m ^ 2 := by rw [hx_eq z0]; simp [z0]
    have hcongr : ∀ i ∈ A', x i = (1 - m ^ 2) / ((N : ℝ) - 1) := fun i hi ↦ by
      have hne : i.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      rw [hx_eq i]; simp only [hne, ↓reduceIte]
    rw [hz0, Finset.sum_congr rfl hcongr, Finset.sum_const, hA'_card, nsmul_eq_mul]
  have hpy : TauCeti.prefixSum k y = M + ∑ i ∈ A', y i := by
    rw [TauCeti.prefixSum_def]; change ∑ i ∈ A, y i = M + ∑ i ∈ A', y i
    rw [← Finset.add_sum_erase A y hz0A]
  have hsum_split : (∑ i ∈ A', y i) + (∑ j ∈ B, y j) = 1 - M := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun i : Fin N ↦ i.val < k) y
    change (∑ i ∈ A, y i) + (∑ j ∈ B, y j) = ∑ i, y i at hpart
    rw [← Finset.add_sum_erase A y hz0A, hy_sum] at hpart; linarith
  have hdouble : ((k - 1 : ℕ) : ℝ) * ∑ j ∈ B, y j ≤ ((N - k : ℕ) : ℝ) * ∑ i ∈ A', y i := by
    calc ((k - 1 : ℕ) : ℝ) * ∑ j ∈ B, y j
        = ∑ _i ∈ A', ∑ j ∈ B, y j := by rw [Finset.sum_const, hA'_card, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A', ∑ _j ∈ B, y i := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
            have hi_lt : i.val < k := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
            have hj_ge : ¬ j.val < k := (Finset.mem_filter.mp hj).2
            exact TauCeti.decSort_antitone _ (Fin.le_def.mpr (by omega))
      _ = ((N - k : ℕ) : ℝ) * ∑ i ∈ A', y i := by
            simp_rw [Finset.sum_const, hB_card, nsmul_eq_mul]; rw [← Finset.mul_sum]
  have hcard_add : ((N - k : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hkN.le, Nat.cast_sub hk_pos, Nat.cast_one]; ring
  have hA'_lb : ((k - 1 : ℕ) : ℝ) * (1 - M) ≤ ((N : ℝ) - 1) * ∑ i ∈ A', y i := by
    have h1 : ((k - 1 : ℕ) : ℝ) * (∑ j ∈ B, y j + ∑ i ∈ A', y i) ≤
        (((N - k : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ)) * ∑ i ∈ A', y i := by linarith
    rwa [hcard_add, add_comm (∑ j ∈ B, y j), hsum_split] at h1
  rw [hpx, hpy]
  refine le_of_mul_le_mul_left ?_ hN1_pos
  have hlhs : ((N : ℝ) - 1) * (m ^ 2 + ((k - 1 : ℕ) : ℝ) * ((1 - m ^ 2) / ((N : ℝ) - 1))) =
      ((N : ℝ) - 1) * m ^ 2 + ((k - 1 : ℕ) : ℝ) * (1 - m ^ 2) := by field_simp [hN1_pos.ne']
  rw [hlhs, mul_add]
  have hdiff_nn : 0 ≤ ((N - k : ℕ) : ℝ) * (M - m ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hmM)
  have hsub : ((N : ℝ) - 1) - ((k - 1 : ℕ) : ℝ) = ((N - k : ℕ) : ℝ) := by linarith
  have hid : ((N : ℝ) - 1) * M + ((k - 1 : ℕ) : ℝ) * (1 - M) -
      (((N : ℝ) - 1) * m ^ 2 + ((k - 1 : ℕ) : ℝ) * (1 - m ^ 2)) =
      ((N - k : ℕ) : ℝ) * (M - m ^ 2) := by rw [← hsub]; ring
  linarith

end CutoffAndMajorization

/-! ### 3. Lindeberg Telescoping (Case 1) and Zero-Padding Helpers -/

section LindebergCaseOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product-space coordinate independence helper for `(Fin n → S(E)) × E`. -/
private lemma iIndepFun_fst_eval [Nontrivial E] (n : ℕ) :
    iIndepFun
      (fun (i : Fin n) (ω : (Fin n → sphere (0 : E) 1) × E) ↦ ω.1 i)
      ((Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E).prod (isotropicSphereGaussian E)) := by
  let μ := uniformSphereMeasure E
  let P : Measure ((Fin n → sphere (0 : E) 1) × E) :=
    (Measure.pi fun _ : Fin n ↦ μ).prod (isotropicSphereGaussian E)
  have hmeas : ∀ i : Fin n,
      AEMeasurable (fun ω : (Fin n → sphere (0 : E) 1) × E ↦ ω.1 i) P := fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).aemeasurable
  change iIndepFun (fun (i : Fin n) (ω : (Fin n → sphere (0 : E) 1) × E) ↦ ω.1 i) P
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
  have hfst : P.map Prod.fst = Measure.pi fun _ : Fin n ↦ μ := measurePreserving_fst.map_eq
  have heval : ∀ i : Fin n, P.map (fun ω ↦ ω.1 i) = μ := fun i ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).comp measurePreserving_fst).map_eq
  simpa only [heval] using hfst

/-- Zero-padding a coefficient vector from `Fin n` to `Fin N` (`n ≤ N`) preserves the $p$-th
moment of independent uniform spherical sums. -/
private lemma integral_rpow_norm_sum_smul_zero_pad [Nontrivial E] {n N : ℕ} (hnN : n ≤ N)
    (a : Fin n → ℝ) (p : ℝ) :
    let a_pad : Fin N → ℝ := fun i ↦ if h : i.val < n then a ⟨i.val, h⟩ else 0
    ∫ u : Fin n → sphere (0 : E) 1, ‖∑ i, a i • (u i : E)‖ ^ p
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) =
      ∫ u : Fin N → sphere (0 : E) 1, ‖∑ i, a_pad i • (u i : E)‖ ^ p
        ∂Measure.pi (fun _ : Fin N ↦ uniformSphereMeasure E) := by
  intro a_pad
  let μ := uniformSphereMeasure E
  let P_N : Measure (Fin N → sphere (0 : E) 1) := Measure.pi fun _ : Fin N ↦ μ
  let ξ_sub : Fin n → (Fin N → sphere (0 : E) 1) → sphere (0 : E) 1 :=
    fun j u ↦ u (Fin.castLE hnN j)
  have hind_sub : iIndepFun ξ_sub P_N :=
    (iIndepFun_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).precomp (Fin.castLE_injective hnN)
  have hpi := hind_sub.hasLaw_pi fun j ↦
    (measurePreserving_eval (fun _ : Fin N ↦ μ) (Fin.castLE hnN j)).hasLaw
  have hsum_eq : ∀ u : Fin N → sphere (0 : E) 1,
      ∑ i : Fin N, a_pad i • (u i : E) = ∑ j : Fin n, a j • (ξ_sub j u : E) := fun u ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hnN))) ?_]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [a_pad, Fin.castLEEmb_apply, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta, ξ_sub]
    · intro i _ hi
      have hnot : ¬ i.val < n := fun hlt ↦
        hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp only [a_pad, hnot, ↓reduceDIte, zero_smul]
  let F : (Fin n → sphere (0 : E) 1) → ℝ := fun u ↦ ‖∑ j : Fin n, a j • (u j : E)‖ ^ p
  have hF_meas : Measurable F :=
    (continuous_norm.measurable.pow_const p).comp (Finset.measurable_sum _ fun j _ ↦
      measurable_const.smul (continuous_subtype_val.comp (continuous_apply j)).measurable)
  calc ∫ u : Fin n → sphere (0 : E) 1, ‖∑ i, a i • (u i : E)‖ ^ p ∂Measure.pi (fun _ ↦ μ)
      = ∫ u : Fin N → sphere (0 : E) 1, F (fun j ↦ ξ_sub j u) ∂P_N :=
          (hpi.integral_comp hF_meas.aestronglyMeasurable).symm
    _ = ∫ u : Fin N → sphere (0 : E) 1, ‖∑ i, a_pad i • (u i : E)‖ ^ p ∂P_N :=
          integral_congr_ae (ae_of_all _ fun u ↦ by simp only [F, hsum_eq u])

/-- Zero-padding preserves the sum of squares $\sum a_i^2$. -/
private lemma sum_sq_zero_pad {n N : ℕ} (hnN : n ≤ N) (a : Fin n → ℝ) :
    ∑ i : Fin N, (if h : i.val < n then a ⟨i.val, h⟩ else 0) ^ 2 = ∑ j : Fin n, a j ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hnN))) ?_]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Fin.castLEEmb_apply, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
  · intro i _ hi
    have hnot : ¬ i.val < n := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [hnot, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-- **Case 1 of Theorem 1** (`∀ i, |a i| ≤ cutoff p`): Lindeberg telescoping on the coupled
product space `Fin n → S(E) × E` yields the sharper deficit bound
$\frac{1}{2} \kappa_{p,d} \sum_i a_i^4$. -/
private lemma khinchin_sphere_gaussian_deficit_case1 {n : ℕ} (hd : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp : 2 ≤ p) {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    (hmax : ∀ i, |a i| ≤ cutoff p) :
    ∫ u : Fin n → sphere (0 : E) 1, ‖∑ i, a i • (u i : E)‖ ^ p
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) ≤
      (∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E) -
        (1 / 2) * sphericalKappaConst p (finrank ℝ E) * ∑ i, a i ^ 4 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hp0 : 0 ≤ p := by linarith
  let μS := uniformSphereMeasure E
  let μG := isotropicSphereGaussian E
  let Ω₀ := Fin n → sphere (0 : E) 1 × E
  let μ₀ : Measure Ω₀ := Measure.pi fun _ : Fin n ↦ μS.prod μG
  let X : ℕ → Fin n → Ω₀ → E := fun m j ω ↦ if (j : ℕ) < m then (ω j).2 else ((ω j).1 : E)
  have hind_coord : iIndepFun (fun i (ω : Ω₀) ↦ ω i) μ₀ :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ μS.prod μG) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hX_ind : ∀ m : ℕ, iIndepFun (X m) μ₀ := fun m ↦
    hind_coord.comp (fun j (q : sphere (0 : E) 1 × E) ↦ if (j : ℕ) < m then q.2 else (q.1 : E))
      (fun j ↦ by split_ifs <;> fun_prop)
  have hX_law : ∀ m : ℕ, ∀ j : Fin n,
      HasLaw (X m j) (uniformSphereAmbientMeasure E) μ₀ ∨
        HasLaw (X m j) (isotropicSphereGaussian E) μ₀ := fun m j ↦ by
    have heval := (measurePreserving_eval (fun _ : Fin n ↦ μS.prod μG) j).hasLaw
    by_cases hjm : (j : ℕ) < m
    · right
      have hEq : X m j = Prod.snd ∘ (fun ω : Ω₀ ↦ ω j) := by
        ext ω; simp only [X, hjm, ↓reduceIte, Function.comp_apply]
      rw [hEq]; exact measurePreserving_snd.hasLaw.fun_comp heval
    · left
      have hEq : X m j = Subtype.val ∘ (Prod.fst ∘ (fun ω : Ω₀ ↦ ω j)) := by
        ext ω; simp only [X, hjm, ↓reduceIte, Function.comp_apply]
      rw [hEq]
      exact (HasLaw.mk measurable_subtype_coe.aemeasurable
        (uniformSphereAmbientMeasure_def E).symm).fun_comp
        (measurePreserving_fst.hasLaw.fun_comp heval)
  let I : ℕ → ℝ := fun m ↦ ∫ ω : Ω₀, ‖∑ j : Fin n, a j • X m j ω‖ ^ p ∂μ₀
  have hI0 : I 0 = ∫ u : Fin n → sphere (0 : E) 1, ‖∑ i, a i • (u i : E)‖ ^ p
      ∂Measure.pi (fun _ : Fin n ↦ μS) := by
    let π₁ : Ω₀ → (Fin n → sphere (0 : E) 1) := fun ω i ↦ (ω i).1
    have hmp : MeasurePreserving π₁ μ₀ (Measure.pi fun _ : Fin n ↦ μS) :=
      measurePreserving_pi (fun _ : Fin n ↦ μS.prod μG) (fun _ : Fin n ↦ μS)
        (fun _ ↦ measurePreserving_fst)
    let F : (Fin n → sphere (0 : E) 1) → ℝ := fun u ↦ ‖∑ i : Fin n, a i • (u i : E)‖ ^ p
    have hF_meas : Measurable F := (continuous_norm.measurable.pow_const p).comp
      (Finset.measurable_sum _ fun i _ ↦
        measurable_const.smul (continuous_subtype_val.comp (continuous_apply i)).measurable)
    have hX0 : (fun ω : Ω₀ ↦ ‖∑ j : Fin n, a j • X 0 j ω‖ ^ p) = F ∘ π₁ := by
      ext ω; simp [X, F, π₁]
    change ∫ ω : Ω₀, ‖∑ j : Fin n, a j • X 0 j ω‖ ^ p ∂μ₀ = _
    rw [hX0]; exact hmp.hasLaw.integral_comp hF_meas.aestronglyMeasurable
  have hIn : I n = ∫ z : E, ‖z‖ ^ p ∂μG := by
    have hXn : ∀ ω : Ω₀, ∑ j : Fin n, a j • X n j ω = ∑ j : Fin n, a j • (ω j).2 := fun ω ↦
      Finset.sum_congr rfl fun j _ ↦ by simp [X, j.isLt]
    have hZ_ind : iIndepFun (fun j (ω : Ω₀) ↦ (ω j).2) μ₀ :=
      hind_coord.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
    have hZ_law : ∀ j : Fin n, HasLaw (fun ω : Ω₀ ↦ (ω j).2) μG μ₀ := fun j ↦
      measurePreserving_snd.hasLaw.fun_comp
        (measurePreserving_eval (fun _ : Fin n ↦ μS.prod μG) j).hasLaw
    change ∫ ω : Ω₀, ‖∑ j : Fin n, a j • X n j ω‖ ^ p ∂μ₀ = _
    simp_rw [hXn]
    rw [integral_rpow_norm_sum_smul_isotropicSphereGaussian hZ_ind hZ_law a p, ha,
      Real.one_rpow, one_mul]
  have htele : I n - I 0 = ∑ k : Fin n, (I (k.val + 1) - I k.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ I (k + 1) - I k), Finset.sum_range_sub]
  have hstep : ∀ k : Fin n,
      (1 / 2) * sphericalKappaConst p (finrank ℝ E) * a k ^ 4 ≤ I (k.val + 1) - I k.val := by
    intro k
    let a' : Fin n → ℝ := Function.update a k 0
    let v : Ω₀ → E := fun ω ↦ ∑ j : Fin n, a' j • X k.val j ω
    have hv_meas : Measurable v := Finset.measurable_sum _ fun j _ ↦ measurable_const.smul (by
      dsimp only [X]; split_ifs
      · exact measurable_snd.comp (measurable_pi_apply j)
      · exact measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply j)))
    have hsum_a' : ∑ j : Fin n, a' j ^ 2 = 1 - a k ^ 2 := by
      have hrest : ∑ j ∈ Finset.univ.erase k, a' j ^ 2 = ∑ j ∈ Finset.univ.erase k, a j ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [a', Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a' j ^ 2) (Finset.mem_univ k),
        show a' k ^ 2 = 0 by simp [a'], zero_add, hrest,
        Finset.sum_erase_eq_sub (Finset.mem_univ k), ha]
    have hSk_eq : ∀ ω : Ω₀, ∑ j : Fin n, a j • X k.val j ω = a k • ((ω k).1 : E) + v ω := fun ω ↦ by
      dsimp only [v]
      have h3 : ∑ j ∈ Finset.univ.erase k, a j • X k.val j ω =
          ∑ j ∈ Finset.univ.erase k, a' j • X k.val j ω :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [a', Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a j • X k.val j ω) (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ a' j • X k.val j ω) (Finset.mem_univ k),
        show a k • X k.val k ω = a k • ((ω k).1 : E) by simp [X],
        show a' k • X k.val k ω = 0 by simp [a'], zero_add, h3]
    have hSk1_eq : ∀ ω : Ω₀, ∑ j : Fin n, a j • X (k.val + 1) j ω = a k • (ω k).2 + v ω :=
      fun ω ↦ by
        dsimp only [v]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a j • X (k.val + 1) j ω)
              (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ a' j • X k.val j ω) (Finset.mem_univ k),
          show a k • X (k.val + 1) k ω = a k • (ω k).2 by simp [X],
          show a' k • X k.val k ω = 0 by simp [a'], zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hjk_val : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        have hlt_iff : (j : ℕ) < k.val + 1 ↔ (j : ℕ) < k.val := by omega
        simp only [a', Function.update_of_ne hjk, X, hlt_iff]
    let S : Finset (Fin n) := Finset.univ.erase k
    have hfin := hind_coord.indepFun_finset₀ {k} S
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k _))
      (fun i ↦ (measurable_pi_apply i).aemeasurable)
    let gv : (S → sphere (0 : E) 1 × E) → E :=
      fun y ↦ ∑ j : S, a j.1 • if (j.1 : ℕ) < k.val then (y j).2 else ((y j).1 : E)
    have hgv_meas : Measurable gv := Finset.measurable_sum _ fun j _ ↦ measurable_const.smul (by
      split_ifs
      · exact measurable_snd.comp (measurable_pi_apply j)
      · exact measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply j)))
    have hgv_eq : (fun ω : Ω₀ ↦ gv (fun j : S ↦ ω j.1)) = v := by
      ext ω; dsimp only [gv, v]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a' j • X k.val j ω) (Finset.mem_univ k),
        show a' k • X k.val k ω = 0 by simp [a'], zero_add, Finset.sum_coe_sort S
          (fun j ↦ a j • if (j : ℕ) < k.val then (ω j).2 else ((ω j).1 : E))]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp [a', Function.update_of_ne (Finset.mem_erase.mp hj).1, X]
    let k0 : ({k} : Finset (Fin n)) := ⟨k, Finset.mem_singleton_self k⟩
    have hind_Zv : IndepFun (fun ω : Ω₀ ↦ (ω k).2) v μ₀ := by
      simpa only [Function.comp_def, hgv_eq] using hfin.comp
        (φ := fun y : ({k} : Finset (Fin n)) → sphere (0 : E) 1 × E ↦ (y k0).2) (ψ := gv)
        (measurable_snd.comp (measurable_pi_apply k0)) hgv_meas
    have hind_ξv : IndepFun (fun ω : Ω₀ ↦ (ω k).1) v μ₀ := by
      simpa only [Function.comp_def, hgv_eq] using hfin.comp
        (φ := fun y : ({k} : Finset (Fin n)) → sphere (0 : E) 1 × E ↦ (y k0).1) (ψ := gv)
        (measurable_fst.comp (measurable_pi_apply k0)) hgv_meas
    have hZk_law : HasLaw (fun ω : Ω₀ ↦ (ω k).2) μG μ₀ := measurePreserving_snd.hasLaw.fun_comp
      (measurePreserving_eval (fun _ : Fin n ↦ μS.prod μG) k).hasLaw
    have hξk_law : HasLaw (fun ω : Ω₀ ↦ (ω k).1) μS μ₀ := measurePreserving_fst.hasLaw.fun_comp
      (measurePreserving_eval (fun _ : Fin n ↦ μS.prod μG) k).hasLaw
    have hmap_Zv : μ₀.map (fun ω : Ω₀ ↦ ((ω k).2, v ω)) = μG.prod (μ₀.map v) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hZk_law.aemeasurable hv_meas.aemeasurable).mp
        hind_Zv, hZk_law.map_eq]
    have hmap_ξv : μ₀.map (fun ω : Ω₀ ↦ ((ω k).1, v ω)) = μS.prod (μ₀.map v) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hξk_law.aemeasurable hv_meas.aemeasurable).mp
        hind_ξv, hξk_law.map_eq]
    have : IsProbabilityMeasure (μ₀.map v) :=
      (Measure.isProbabilityMeasure_map_iff hv_meas.aemeasurable).mpr inferInstance
    let FZ : E × E → ℝ := fun q ↦ ‖a k • q.1 + q.2‖ ^ p
    let Fξ : sphere (0 : E) 1 × E → ℝ := fun q ↦ ‖a k • (q.1 : E) + q.2‖ ^ p
    have hFZ_cont : Continuous FZ :=
      (continuous_norm.comp ((continuous_const.smul continuous_fst).add continuous_snd)).rpow_const
        fun _ ↦ Or.inr hp0
    have hFξ_cont : Continuous Fξ :=
      (continuous_norm.comp ((continuous_const.smul
        (continuous_subtype_val.comp continuous_fst)).add continuous_snd)).rpow_const
        fun _ ↦ Or.inr hp0
    have hFZ_int : Integrable FZ (μG.prod (μ₀.map v)) := by
      rw [← hmap_Zv, integrable_map_measure hFZ_cont.aestronglyMeasurable
        (hZk_law.aemeasurable.prodMk hv_meas.aemeasurable)]
      simpa only [Function.comp_def, FZ, ← hSk1_eq] using
        integrable_rpow_norm_sum_smul_hybrid (hX_law (k.val + 1)) a hp0
    have hFξ_int : Integrable Fξ (μS.prod (μ₀.map v)) := by
      rw [← hmap_ξv, integrable_map_measure hFξ_cont.aestronglyMeasurable
        (hξk_law.aemeasurable.prodMk hv_meas.aemeasurable)]
      simpa only [Function.comp_def, Fξ, ← hSk_eq] using
        integrable_rpow_norm_sum_smul_hybrid (hX_law k.val) a hp0
    have hIk1_eq : I (k.val + 1) = ∫ w : E, (∫ z : E, ‖a k • z + w‖ ^ p ∂μG) ∂(μ₀.map v) := by
      dsimp only [I]; simp_rw [hSk1_eq]
      rw [← integral_prod_symm FZ hFZ_int, ← hmap_Zv,
        integral_map (hZk_law.aemeasurable.prodMk hv_meas.aemeasurable)
          hFZ_cont.aestronglyMeasurable]
    have hIk_eq : I k.val =
        ∫ w : E, (∫ u : sphere (0 : E) 1, ‖a k • (u : E) + w‖ ^ p ∂μS) ∂(μ₀.map v) := by
      dsimp only [I]; simp_rw [hSk_eq]
      rw [← integral_prod_symm Fξ hFξ_int, ← hmap_ξv,
        integral_map (hξk_law.aemeasurable.prodMk hv_meas.aemeasurable)
          hFξ_cont.aestronglyMeasurable]
    have hdef_int : Integrable (fun w : E ↦ sphericalGaussianDeficit p (a k) w) (μ₀.map v) := by
      rw [show (fun w : E ↦ sphericalGaussianDeficit p (a k) w) =
          (fun w : E ↦ ∫ z : E, FZ (z, w) ∂μG) -
            fun w : E ↦ ∫ u : sphere (0 : E) 1, Fξ (u, w) ∂μS from
          funext fun w ↦ sphericalGaussianDeficit_def p (a k) w]
      exact hFZ_int.integral_prod_right.sub hFξ_int.integral_prod_right
    have hdiff_eq : I (k.val + 1) - I k.val =
        ∫ w : E, sphericalGaussianDeficit p (a k) w ∂(μ₀.map v) := by
      rw [hIk1_eq, hIk_eq, ← integral_sub hFZ_int.integral_prod_right hFξ_int.integral_prod_right]
      exact integral_congr_ae (ae_of_all _ fun w ↦ (sphericalGaussianDeficit_def p (a k) w).symm)
    rw [hdiff_eq]
    rcases le_or_gt p 4 with hp4 | hp4
    · rcases eq_or_ne (a k) 0 with hak | hak
      · simp [hak, sphericalGaussianDeficit_zero_left]
      · set δ : ℝ := 2 * a k ^ 2
        have hδ : 0 < δ := by positivity
        set q : ℝ := (p - 4) / 2
        have hq : q ≤ 0 := by dsimp only [q]; linarith
        have hnorm_sq_cont : Continuous (fun w : E ↦ ‖w‖ ^ 2) := by fun_prop
        have hv_sq_int : Integrable (fun w : E ↦ ‖w‖ ^ 2) (μ₀.map v) := by
          rw [integrable_map_measure hnorm_sq_cont.aestronglyMeasurable hv_meas.aemeasurable]
          simpa only [Function.comp_def, Real.rpow_two] using
            integrable_rpow_norm_sum_smul_hybrid (hX_law k.val) a' zero_le_two
        have hY_int : Integrable (fun w : E ↦ ‖w‖ ^ 2 + δ) (μ₀.map v) :=
          hv_sq_int.add (integrable_const δ)
        have hYq_cont : Continuous fun w : E ↦ (‖w‖ ^ 2 + δ) ^ q :=
          Continuous.rpow_const (f := fun w : E ↦ ‖w‖ ^ 2 + δ) (by fun_prop) fun w ↦
            Or.inl (by linarith [hδ, sq_nonneg ‖w‖])
        have hYq_int : Integrable (fun w : E ↦ (‖w‖ ^ 2 + δ) ^ q) (μ₀.map v) :=
          Integrable.of_bound hYq_cont.aestronglyMeasurable (δ ^ q) (ae_of_all _ fun w ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hδ, sq_nonneg ‖w‖]) _)]
            exact Real.rpow_le_rpow_of_nonpos hδ (by linarith [sq_nonneg ‖w‖]) hq)
        have hjensen := (convexOn_rpow_Ici_of_nonpos hq hδ).map_integral_le
          (continuousOn_id.rpow_const fun y hy ↦ Or.inl (hδ.trans_le (mem_Ici.mp hy)).ne')
          isClosed_Ici (ae_of_all _ fun w ↦ Set.mem_Ici.mpr (by linarith [sq_nonneg ‖w‖]))
          hY_int hYq_int
        have hmean : ∫ w : E, (‖w‖ ^ 2 + δ) ∂(μ₀.map v) = 1 + a k ^ 2 := by
          rw [integral_add hv_sq_int (integrable_const δ), integral_const, probReal_univ,
            smul_eq_mul, one_mul,
            integral_map hv_meas.aemeasurable hnorm_sq_cont.aestronglyMeasurable,
            integral_norm_sq_sum_smul_hybrid (by omega) (hX_ind k.val) (hX_law k.val) a', hsum_a']
          dsimp only [δ]; ring
        have hak_sq_le : a k ^ 2 ≤ 1 := ha ▸
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (a i)) (Finset.mem_univ k)
        have hint_ge : (1 / 2 : ℝ) ≤ ∫ w : E, (‖w‖ ^ 2 + δ) ^ q ∂(μ₀.map v) := by
          rw [hmean] at hjensen
          refine le_trans ?_ hjensen
          calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ q :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp only [q]; linarith)
            _ ≤ (1 + a k ^ 2) ^ q :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hq
        calc (1 / 2) * sphericalKappaConst p (finrank ℝ E) * a k ^ 4
            = (sphericalKappaConst p (finrank ℝ E) * a k ^ 4) * (1 / 2) := by ring
          _ ≤ (sphericalKappaConst p (finrank ℝ E) * a k ^ 4) *
                ∫ w : E, (‖w‖ ^ 2 + δ) ^ q ∂(μ₀.map v) :=
              mul_le_mul_of_nonneg_left hint_ge
                (mul_nonneg (sphericalKappaConst_nonneg hd hp) (by positivity))
          _ = ∫ w : E, sphericalKappaConst p (finrank ℝ E) * a k ^ 4 * (‖w‖ ^ 2 + δ) ^ q
                ∂(μ₀.map v) := (integral_const_mul _ _).symm
          _ ≤ ∫ w : E, sphericalGaussianDeficit p (a k) w ∂(μ₀.map v) :=
              integral_mono (hYq_int.const_mul _) hdef_int fun w ↦
                sphericalGaussianDeficit_ge_of_le_four hd hp hp4 (a k) w
    · have hp4_pos : 0 < p - 4 := sub_pos.mpr hp4
      have hnorm_cont : Continuous fun w : E ↦ ‖w‖ ^ (p - 4) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr hp4_pos.le
      have hnorm_int : Integrable (fun w : E ↦ ‖w‖ ^ (p - 4)) (μ₀.map v) := by
        rw [integrable_map_measure hnorm_cont.aestronglyMeasurable hv_meas.aemeasurable]
        exact integrable_rpow_norm_sum_smul_hybrid (hX_law k.val) a' hp4_pos.le
      have hkhin := lower_khinchin_sphere_hybrid hd (hX_ind k.val) (hX_law k.val) a' hp4_pos
      rw [hsum_a'] at hkhin
      have h1a_ge : (2 : ℝ) ^ (-(1 / (p - 4))) ≤ 1 - a k ^ 2 := by
        have hsq_le : a k ^ 2 ≤ cutoff p ^ 2 := by
          rw [← sq_abs (a k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmax k) 2
        rw [cutoff_sq_of_four_lt hp4] at hsq_le; linarith
      have hpow_ge : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 - a k ^ 2) ^ ((p - 4) / 2) := by
        have hrpow : ((2 : ℝ) ^ (-(1 / (p - 4)))) ^ ((p - 4) / 2) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp [hp4_pos.ne']
        rw [← hrpow]
        exact Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h1a_ge (by positivity)
      have hint_ge : (1 / 2 : ℝ) ≤ ∫ w : E, ‖w‖ ^ (p - 4) ∂(μ₀.map v) := by
        rw [integral_map hv_meas.aemeasurable hnorm_cont.aestronglyMeasurable]
        calc (1 / 2 : ℝ) ≤ (77 / 100 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
              half_le_lower_khinchin_const_mul_inv_sqrt_two
          _ ≤ (77 / 100 : ℝ) * (1 - a k ^ 2) ^ ((p - 4) / 2) := by gcongr
          _ ≤ ∫ ω : Ω₀, ‖v ω‖ ^ (p - 4) ∂μ₀ := hkhin
      calc (1 / 2) * sphericalKappaConst p (finrank ℝ E) * a k ^ 4
          = (sphericalKappaConst p (finrank ℝ E) * a k ^ 4) * (1 / 2) := by ring
        _ ≤ (sphericalKappaConst p (finrank ℝ E) * a k ^ 4) *
              ∫ w : E, ‖w‖ ^ (p - 4) ∂(μ₀.map v) :=
            mul_le_mul_of_nonneg_left hint_ge
              (mul_nonneg (sphericalKappaConst_nonneg hd hp) (by positivity))
        _ = ∫ w : E, sphericalKappaConst p (finrank ℝ E) * a k ^ 4 * ‖w‖ ^ (p - 4)
              ∂(μ₀.map v) := (integral_const_mul _ _).symm
        _ ≤ ∫ w : E, sphericalGaussianDeficit p (a k) w ∂(μ₀.map v) :=
            integral_mono (hnorm_int.const_mul _) hdef_int fun w ↦
              sphericalGaussianDeficit_ge_of_four_lt hd hp4 (a k) w
  have hsum_step : (1 / 2) * sphericalKappaConst p (finrank ℝ E) * ∑ k : Fin n, a k ^ 4 ≤
      I n - I 0 := by
    rw [htele, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hstep k
  rw [hI0, hIn] at hsum_step; linarith

end LindebergCaseOne

/-! ### 4. Theorem 1 and the $n = 1$ Optimality Remark -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 1**: let
$d = \mathrm{finrank}_{\mathbb{R}} E \ge 2$, let $\xi_1, \dots, \xi_n$ be independent random
vectors uniformly distributed on the unit sphere $S(E)$, and let $Z$ be an isotropic spherical
Gaussian random vector with law $\mathcal{N}(0, d^{-1} I_E)$. Then for every $p \ge 2$ and all
real scalars $a_1, \dots, a_n$ satisfying $\sum_{j=1}^n a_j^2 = 1$,
$$
  \mathbb{E}\left\|\sum_{j=1}^n a_j \xi_j\right\|^p
  \le \mathbb{E}\|Z\|^p - c_{p,d} \sum_{j=1}^n a_j^4.
$$ -/
theorem khinchin_sphere_gaussian_deficit {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) {ξ : Fin n → Ω → sphere (0 : E) 1} {Z : Ω → E}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    (hZ : HasLaw Z (isotropicSphereGaussian E) P)
    {p : ℝ} (hp : 2 ≤ p) {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P ≤
      (∫ ω, ‖Z ω‖ ^ p ∂P) - sphericalMainDeficitConst p (finrank ℝ E) * ∑ i, a i ^ 4 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hF_meas : Measurable (fun u : Fin n → sphere (0 : E) 1 ↦ ‖∑ i, a i • (u i : E)‖ ^ p) :=
    (continuous_norm.measurable.pow_const p).comp (Finset.measurable_sum _ fun i _ ↦
      measurable_const.smul (continuous_subtype_val.comp (continuous_apply i)).measurable)
  have h1 := (hind.hasLaw_pi hξ).integral_comp hF_meas.aestronglyMeasurable
  have h2 := hZ.integral_comp (continuous_norm.measurable.pow_const p).aestronglyMeasurable
  simp only [Function.comp_def] at h1 h2
  rw [h1, h2]
  set d := finrank ℝ E
  by_cases hcase : ∀ i : Fin n, |a i| ≤ cutoff p
  · have hcase1 := khinchin_sphere_gaussian_deficit_case1 hd hp ha hcase
    have hconst_le : sphericalMainDeficitConst p d ≤ (1 / 2) * sphericalKappaConst p d := by
      rcases le_or_gt p 4 with hp4 | hp4
      · rw [sphericalMainDeficitConst_of_le_four hp4]; linarith
      · rw [sphericalMainDeficitConst_of_four_lt hp4, sphericalKappaConst_def]
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
        have hfac : (1 / 2 : ℝ) *
            (p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) /
              (4 * (d : ℝ) ^ 2 * ((d : ℝ) + 2))) =
            (3 * p * (p - 2)) *
              ((p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (24 * (d : ℝ) ^ 2 * ((d : ℝ) + 2))) := by
          field_simp; ring
        rw [hfac]
        have hbase_nn : 0 ≤ (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) /
            (24 * (d : ℝ) ^ 2 * ((d : ℝ) + 2)) :=
          sphericalMainDeficitConst_of_four_lt hp4 d ▸ sphericalMainDeficitConst_nonneg hd hp
        exact le_mul_of_one_le_left hbase_nn (by nlinarith)
    have hmul_le : sphericalMainDeficitConst p d * ∑ i : Fin n, a i ^ 4 ≤
        (1 / 2) * sphericalKappaConst p d * ∑ i : Fin n, a i ^ 4 :=
      mul_le_mul_of_nonneg_right hconst_le (Finset.sum_nonneg fun i _ ↦ by positivity)
    linarith
  · push Not at hcase
    obtain ⟨i₀, hi₀⟩ := hcase
    have hp4 : 4 < p := by
      by_contra hle; push Not at hle; rw [cutoff_of_le_four hle] at hi₀
      have hsq1 : 1 < a i₀ ^ 2 := by rw [← sq_abs (a i₀)]; nlinarith [abs_nonneg (a i₀)]
      have hle1 : a i₀ ^ 2 ≤ 1 := ha ▸
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (a i)) (Finset.mem_univ i₀)
      linarith
    set m : ℝ := cutoff p
    obtain ⟨hm_pos, hm_lt1⟩ := cutoff_bounds_of_four_lt hp4
    set N : ℕ := max n (max 2 (Nat.ceil (m ^ 2)⁻¹))
    have hnN : n ≤ N := le_max_left _ _
    have h2N : 2 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hNm : 1 ≤ (N : ℝ) * m ^ 2 := by
      have hceil : (m ^ 2)⁻¹ ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
      have hmul := mul_le_mul_of_nonneg_right hceil (sq_nonneg m)
      rwa [inv_mul_cancel₀ (pow_ne_zero 2 hm_pos.ne')] at hmul
    let a_pad : Fin N → ℝ := fun i ↦ if h : i.val < n then a ⟨i.val, h⟩ else 0
    have hapad_sum : ∑ i : Fin N, a_pad i ^ 2 = 1 := by rw [sum_sq_zero_pad hnN a, ha]
    have hi₀_pad : m ^ 2 < a_pad (Fin.castLE hnN i₀) ^ 2 := by
      have heq : a_pad (Fin.castLE hnN i₀) = a i₀ := by
        simp only [a_pad, Fin.val_castLE, i₀.isLt, ↓reduceDIte, Fin.eta]
      rw [heq, ← sq_abs (a i₀)]; exact pow_lt_pow_left₀ hi₀ hm_pos.le two_ne_zero
    let b : Fin N → ℝ := fun i ↦ if i.val = 0 then m else Real.sqrt ((1 - m ^ 2) / ((N : ℝ) - 1))
    have hmaj : TauCeti.MajorizedBy (fun i : Fin N ↦ b i ^ 2) (fun i : Fin N ↦ a_pad i ^ 2) :=
      majorizedBy_two_level h2N hm_pos.le hm_lt1 hNm hapad_sum hi₀_pad
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2N
      linarith
    have hq_le : (1 - m ^ 2) / ((N : ℝ) - 1) ≤ m ^ 2 := (div_le_iff₀ hN1_pos).mpr (by linarith)
    have hb_sum : ∑ i : Fin N, b i ^ 2 = 1 := hmaj.sum_eq.trans hapad_sum
    have hb_max : ∀ i : Fin N, |b i| ≤ cutoff p := fun i ↦ by
      dsimp only [b]; split_ifs
      · rw [abs_of_pos hm_pos]
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_sqrt hq_le).trans_eq (Real.sqrt_sq hm_pos.le)
    have hpad_eq := integral_rpow_norm_sum_smul_zero_pad (E := E) hnN a p
    let μN : Measure (Fin N → sphere (0 : E) 1) := Measure.pi fun _ : Fin N ↦ uniformSphereMeasure E
    have hschur : ∫ u : Fin N → sphere (0 : E) 1, ‖∑ i, a_pad i • (u i : E)‖ ^ p ∂μN ≤
        ∫ u : Fin N → sphere (0 : E) 1, ‖∑ i, b i • (u i : E)‖ ^ p ∂μN :=
      integral_rpow_norm_sum_smul_le_of_majorizedBy hd
        (iIndepFun_pi (μ := fun _ : Fin N ↦ uniformSphereMeasure E) (X := fun _ ↦ id)
          (fun _ ↦ aemeasurable_id))
        (fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ uniformSphereMeasure E) i).hasLaw)
        hmaj hp
    have hb_case1 := khinchin_sphere_gaussian_deficit_case1 (E := E) hd hp hb_sum hb_max
    have hb4_ge : m ^ 4 ≤ ∑ i : Fin N, b i ^ 4 := by
      have hz0 : b ⟨0, by omega⟩ = m := by simp [b]
      rw [← hz0]
      exact Finset.single_le_sum (f := fun i : Fin N ↦ b i ^ 4)
        (fun i _ ↦ by positivity) (Finset.mem_univ _)
    have hconst_eq : sphericalMainDeficitConst p d =
        (1 / 2) * sphericalKappaConst p d * (1 / (3 * p * (p - 2))) := by
      rw [sphericalMainDeficitConst_of_four_lt hp4, sphericalKappaConst_def]
      have hp0 : p ≠ 0 := by linarith
      have hp2 : p - 2 ≠ 0 := by linarith
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    have ha4_le : ∑ i : Fin n, a i ^ 4 ≤ 1 := by
      calc ∑ i : Fin n, a i ^ 4
          ≤ ∑ i : Fin n, a i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hle1 : a i ^ 2 ≤ 1 := ha ▸
              Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)
            nlinarith [sq_nonneg (a i), show a i ^ 4 = a i ^ 2 * a i ^ 2 by ring]
        _ = 1 := ha
    have hdef_le : sphericalMainDeficitConst p d * ∑ i : Fin n, a i ^ 4 ≤
        (1 / 2) * sphericalKappaConst p d * ∑ i : Fin N, b i ^ 4 :=
      calc sphericalMainDeficitConst p d * ∑ i : Fin n, a i ^ 4
          ≤ sphericalMainDeficitConst p d * 1 :=
            mul_le_mul_of_nonneg_left ha4_le (sphericalMainDeficitConst_nonneg hd hp)
        _ = (1 / 2) * sphericalKappaConst p d * (1 / (3 * p * (p - 2))) := by
            rw [mul_one, hconst_eq]
        _ ≤ (1 / 2) * sphericalKappaConst p d * m ^ 4 :=
            mul_le_mul_of_nonneg_left (inv_three_mul_lt_cutoff_pow_four hp4).le
              (mul_nonneg (by positivity) (sphericalKappaConst_nonneg hd hp))
        _ ≤ (1 / 2) * sphericalKappaConst p d * ∑ i : Fin N, b i ^ 4 :=
            mul_le_mul_of_nonneg_left hb4_ge
              (mul_nonneg (by positivity) (sphericalKappaConst_nonneg hd hp))
    linarith

/-- **Theorem 1** (`\label{thm:main}`, covariance-characterized Gaussian form): let
$d = \mathrm{finrank}_{\mathbb{R}} E \ge 2$, let $\xi_1, \dots, \xi_n$ be independent random
vectors uniformly distributed on $S(E)$, and let $Z : \Omega \to E$ be an a.e.-measurable
Gaussian random vector with $\mathbb{E}[Z] = 0$ and $\mathrm{Cov}(P.\mathrm{map}\,Z) =
d^{-1} \langle \cdot, \cdot \rangle$. Then for every $p \ge 2$ and all real scalars
$a_1, \dots, a_n$ satisfying $\sum_{j=1}^n a_j^2 = 1$,
$$
  \mathbb{E}\left\|\sum_{j=1}^n a_j \xi_j\right\|^p
  \le \mathbb{E}\|Z\|^p - c_{p,d} \sum_{j=1}^n a_j^4.
$$ -/
theorem khinchin_sphere_gaussian_deficit_of_isGaussian
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) {ξ : Fin n → Ω → sphere (0 : E) 1} {Z : Ω → E}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    (hZ_meas : AEMeasurable Z P) (hZ_gauss : IsGaussian (P.map Z))
    (hZ_mean : ∫ ω, Z ω ∂P = 0)
    (hZ_cov : covarianceBilin (P.map Z) = (finrank ℝ E : ℝ)⁻¹ • innerSL ℝ)
    {p : ℝ} (hp : 2 ≤ p) {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P ≤
      (∫ ω, ‖Z ω‖ ^ p ∂P) - sphericalMainDeficitConst p (finrank ℝ E) * ∑ i, a i ^ 4 := by
  have hZ : HasLaw Z (isotropicSphereGaussian E) P :=
    (hasLaw_isotropicSphereGaussian_iff hZ_meas).mpr ⟨hZ_gauss, hZ_mean, hZ_cov⟩
  exact khinchin_sphere_gaussian_deficit hd hind hξ hZ hp ha

/-- **Theorem 1** (`\label{thm:main}`, ambient spherical law form): for $d \ge 2$, independent
random vectors $\xi_1, \dots, \xi_n : \Omega \to E$ distributed according to
`uniformSphereAmbientMeasure E`, an isotropic spherical Gaussian vector $Z$, $p \ge 2$, and
$\sum_{j=1}^n a_j^2 = 1$,
$$
  \mathbb{E}\left\|\sum_{j=1}^n a_j \xi_j\right\|^p
  \le \mathbb{E}\|Z\|^p - c_{p,d} \sum_{j=1}^n a_j^4.
$$ -/
theorem khinchin_sphere_gaussian_deficit_ambient
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) {ξ : Fin n → Ω → E} {Z : Ω → E}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereAmbientMeasure E) P)
    (hZ : HasLaw Z (isotropicSphereGaussian E) P)
    {p : ℝ} (hp : 2 ≤ p) {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    ∫ ω, ‖∑ i, a i • ξ i ω‖ ^ p ∂P ≤
      (∫ ω, ‖Z ω‖ ^ p ∂P) - sphericalMainDeficitConst p (finrank ℝ E) * ∑ i, a i ^ 4 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
  have hf_meas : Measurable (fun x : E ↦ if ‖x‖ = 1 then x else u₀) :=
    Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const)
      measurable_id measurable_const
  let proj : E → sphere (0 : E) 1 := fun x ↦ ⟨if ‖x‖ = 1 then x else u₀, by
    split_ifs with hx
    · exact mem_sphere_zero_iff_norm.mpr hx
    · exact hu₀⟩
  have hproj_meas : Measurable proj := hf_meas.subtype_mk
  let ξ' : Fin n → Ω → sphere (0 : E) 1 := fun i ω ↦ proj (ξ i ω)
  have hind' : iIndepFun ξ' P := hind.comp (fun _ ↦ proj) (fun _ ↦ hproj_meas)
  have hξ' : ∀ i, HasLaw (ξ' i) (uniformSphereMeasure E) P := fun i ↦ by
    refine ⟨hproj_meas.comp_aemeasurable (hξ i).aemeasurable, ?_⟩
    change P.map (proj ∘ ξ i) = uniformSphereMeasure E
    rw [← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable (hξ i).aemeasurable,
      (hξ i).map_eq, uniformSphereAmbientMeasure_def,
      Measure.map_map hproj_meas measurable_subtype_coe]
    have hid : proj ∘ (Subtype.val : sphere (0 : E) 1 → E) = id := by
      funext u
      exact Subtype.ext (by simp only [Function.comp_def, id_eq, proj, norm_eq_of_mem_sphere,
        ↓reduceIte])
    rw [hid, Measure.map_id]
  have hae : ∀ᵐ ω ∂P, ∀ i, (ξ' i ω : E) = ξ i ω := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ x ∂P.map (ξ i), ‖x‖ = 1 :=
      (hξ i).map_eq.symm ▸ ae_norm_eq_one_uniformSphereAmbientMeasure
    filter_upwards [ae_of_ae_map (hξ i).aemeasurable h1] with ω hω
    simp only [ξ', proj, hω, ↓reduceIte]
  have hint_eq : ∫ ω, ‖∑ i, a i • (ξ' i ω : E)‖ ^ p ∂P = ∫ ω, ‖∑ i, a i • ξ i ω‖ ^ p ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    simp only [hω]
  rw [← hint_eq]
  exact khinchin_sphere_gaussian_deficit hd hind' hξ' hZ hp ha

/-- **Theorem 1 ($p = 2$ equality case):** when $p = 2$, $c_{2,d} = 0$ and both sides equal
$\sum_{j=1}^n a_j^2 = 1$, so equality holds in Theorem 1. -/
theorem khinchin_sphere_gaussian_deficit_eq_of_two
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) {ξ : Fin n → Ω → sphere (0 : E) 1} {Z : Ω → E}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    (hZ : HasLaw Z (isotropicSphereGaussian E) P)
    {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ (2 : ℝ) ∂P =
      (∫ ω, ‖Z ω‖ ^ (2 : ℝ) ∂P) - sphericalMainDeficitConst 2 (finrank ℝ E) * ∑ i, a i ^ 4 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  simp_rw [Real.rpow_two]
  have h1 : ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ 2 ∂P = 1 := by
    rw [integral_norm_sq_sum_smul_sphere (by omega) hind hξ a, ha]
  have h2 : ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1 := by
    have hcomp := hZ.integral_comp
      (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : E ↦ ‖x‖ ^ 2))
    simp only [Function.comp_def] at hcomp
    rw [hcomp, integral_norm_sq_isotropicSphereGaussian]
  rw [h1, h2, sphericalMainDeficitConst_two, zero_mul, sub_zero]

/-- **Remark after Theorem 1 ($n = 1$ optimality bound):** instantiating Theorem 1 at $n = 1$
with $a_1 = 1$ yields $c_{p,d} \le \mathbb{E}\|Z\|^p - 1$ for every $d \ge 2$ and $p \ge 2$. -/
theorem sphericalMainDeficitConst_le_gaussian_moment_sub_one
    (hd : 2 ≤ finrank ℝ E) {p : ℝ} (hp : 2 ≤ p) :
    sphericalMainDeficitConst p (finrank ℝ E) ≤
      (∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E) - 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let Ω := (Fin 1 → sphere (0 : E) 1) × E
  let P : Measure Ω :=
    (Measure.pi fun _ : Fin 1 ↦ uniformSphereMeasure E).prod (isotropicSphereGaussian E)
  let ξ : Fin 1 → Ω → sphere (0 : E) 1 := fun i ω ↦ ω.1 i
  let Z : Ω → E := fun ω ↦ ω.2
  have hZ : HasLaw Z (isotropicSphereGaussian E) P := measurePreserving_snd.hasLaw
  have hmain := khinchin_sphere_gaussian_deficit hd (iIndepFun_fst_eval (E := E) 1)
    (fun i ↦ ((measurePreserving_eval (fun _ : Fin 1 ↦ uniformSphereMeasure E) i).comp
      measurePreserving_fst).hasLaw) hZ hp (a := fun _ : Fin 1 ↦ (1 : ℝ)) (by simp)
  have hlhs : ∫ ω : Ω, ‖∑ i : Fin 1, (1 : ℝ) • (ξ i ω : E)‖ ^ p ∂P = 1 := by
    have hpt : (fun ω : Ω ↦ ‖∑ i : Fin 1, (1 : ℝ) • (ξ i ω : E)‖ ^ p) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp [norm_eq_of_mem_sphere]
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hrhs_Z : ∫ ω : Ω, ‖Z ω‖ ^ p ∂P = ∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E :=
    hZ.integral_comp (continuous_norm.measurable.pow_const p).aestronglyMeasurable
  rw [hlhs, hrhs_Z] at hmain
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_pow, nsmul_eq_mul,
    Nat.cast_one, mul_one] at hmain
  linarith

end MainTheorem

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

private lemma theorem1_witness_fin3_aux {p : ℝ} (hp : 2 < p) :
    2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      iIndepFun (fun (i : Fin 3)
          (ω : (Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × EuclideanSpace ℝ (Fin 3)) ↦
          ω.1 i)
        ((Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
          (isotropicSphereGaussian (EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ i : Fin 3, HasLaw
        (fun ω : (Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × EuclideanSpace ℝ (Fin 3) ↦
          ω.1 i)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
        ((Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
          (isotropicSphereGaussian (EuclideanSpace ℝ (Fin 3))))) ∧
      HasLaw
        (fun ω : (Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × EuclideanSpace ℝ (Fin 3) ↦
          ω.2)
        (isotropicSphereGaussian (EuclideanSpace ℝ (Fin 3)))
        ((Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
          (isotropicSphereGaussian (EuclideanSpace ℝ (Fin 3)))) ∧
      (2 : ℝ) ≤ p ∧
      (∑ i : Fin 3, (![1 / Real.sqrt 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i ^ 2 = 1) ∧
      0 < sphericalMainDeficitConst p (finrank ℝ (EuclideanSpace ℝ (Fin 3))) *
        ∑ i : Fin 3, (![1 / Real.sqrt 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i ^ 4 ∧
      ∫ ω, ‖∑ i : Fin 3, (![1 / Real.sqrt 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i • (ω.1 i :
          EuclideanSpace ℝ (Fin 3))‖ ^ p
          ∂((Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
            (isotropicSphereGaussian (EuclideanSpace ℝ (Fin 3)))) ≤
        (∫ ω, ‖ω.2‖ ^ p
          ∂((Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
            (isotropicSphereGaussian (EuclideanSpace ℝ (Fin 3))))) -
          sphericalMainDeficitConst p (finrank ℝ (EuclideanSpace ℝ (Fin 3))) *
            ∑ i : Fin 3, (![1 / Real.sqrt 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i ^ 4 := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hd : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hind := iIndepFun_fst_eval (E := EuclideanSpace ℝ (Fin 3)) 3
  have hξ : ∀ i : Fin 3, HasLaw
      (fun ω : (Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × EuclideanSpace ℝ (Fin 3) ↦
        ω.1 i)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
      ((Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (isotropicSphereGaussian (EuclideanSpace ℝ (Fin 3)))) := fun i ↦
    ((measurePreserving_eval (fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
      i).comp measurePreserving_fst).hasLaw
  have hZ : HasLaw
      (fun ω : (Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × EuclideanSpace ℝ (Fin 3) ↦
        ω.2)
      (isotropicSphereGaussian (EuclideanSpace ℝ (Fin 3)))
      ((Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (isotropicSphereGaussian (EuclideanSpace ℝ (Fin 3)))) := measurePreserving_snd.hasLaw
  have ha : ∑ i : Fin 3, (![1 / Real.sqrt 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i ^ 2 = 1 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have ha4 : ∑ i : Fin 3, (![1 / Real.sqrt 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i ^ 4 = 3 / 8 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      div_pow, one_pow, show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt zero_le_two]
    norm_num
  have hdef_pos : 0 < sphericalMainDeficitConst p (finrank ℝ (EuclideanSpace ℝ (Fin 3))) *
      ∑ i : Fin 3, (![1 / Real.sqrt 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i ^ 4 := by
    rw [ha4]; exact mul_pos (sphericalMainDeficitConst_pos hd hp) (by norm_num)
  exact ⟨hd, hind, hξ, hZ, hp.le, ha, hdef_pos,
    khinchin_sphere_gaussian_deficit hd hind hξ hZ hp.le ha⟩

/-- **Intended-domain non-vacuity witness for Theorem 1 (subquartic regime $p = 3$):**
on $E = \mathbb{R}^3$ ($d = 3$), with $n = 3$ independent uniform unit-sphere vectors,
an isotropic spherical Gaussian vector $Z$, and weights $a = (1/\sqrt{2}, 1/2, 1/2)$, all
hypotheses of `khinchin_sphere_gaussian_deficit` hold jointly, the deficit term
$c_{3, 3} \sum_i a_i^4$ is strictly positive, and Theorem 1 yields a strict moment gap. -/
theorem theorem1_intended_domain_witness_subquartic :
    let E := EuclideanSpace ℝ (Fin 3)
    let Ω := (Fin 3 → sphere (0 : E) 1) × E
    let P : Measure Ω :=
      (Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure E).prod (isotropicSphereGaussian E)
    let ξ : Fin 3 → Ω → sphere (0 : E) 1 := fun i ω ↦ ω.1 i
    let Z : Ω → E := fun ω ↦ ω.2
    let a : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / 2, 1 / 2]
    2 ≤ finrank ℝ E ∧ iIndepFun ξ P ∧
      (∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P) ∧
      HasLaw Z (isotropicSphereGaussian E) P ∧ (2 : ℝ) ≤ 3 ∧ (∑ i, a i ^ 2 = 1) ∧
      0 < sphericalMainDeficitConst 3 (finrank ℝ E) * ∑ i, a i ^ 4 ∧
      ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ (3 : ℝ) ∂P ≤
        (∫ ω, ‖Z ω‖ ^ (3 : ℝ) ∂P) -
          sphericalMainDeficitConst 3 (finrank ℝ E) * ∑ i, a i ^ 4 :=
  theorem1_witness_fin3_aux (by norm_num)

/-- **Intended-domain non-vacuity witness for Theorem 1 (superquartic regime $p = 5$):**
on $E = \mathbb{R}^3$ ($d = 3$), with $n = 3$ independent uniform unit-sphere vectors,
an isotropic spherical Gaussian vector $Z$, and weights $a = (1/\sqrt{2}, 1/2, 1/2)$, all
hypotheses of `khinchin_sphere_gaussian_deficit` hold jointly, the deficit term
$c_{5, 3} \sum_i a_i^4$ is strictly positive, and Theorem 1 yields a strict moment gap. -/
theorem theorem1_intended_domain_witness_superquartic :
    let E := EuclideanSpace ℝ (Fin 3)
    let Ω := (Fin 3 → sphere (0 : E) 1) × E
    let P : Measure Ω :=
      (Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure E).prod (isotropicSphereGaussian E)
    let ξ : Fin 3 → Ω → sphere (0 : E) 1 := fun i ω ↦ ω.1 i
    let Z : Ω → E := fun ω ↦ ω.2
    let a : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / 2, 1 / 2]
    2 ≤ finrank ℝ E ∧ iIndepFun ξ P ∧
      (∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P) ∧
      HasLaw Z (isotropicSphereGaussian E) P ∧ (2 : ℝ) ≤ 5 ∧ (∑ i, a i ^ 2 = 1) ∧
      0 < sphericalMainDeficitConst 5 (finrank ℝ E) * ∑ i, a i ^ 4 ∧
      ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ (5 : ℝ) ∂P ≤
        (∫ ω, ‖Z ω‖ ^ (5 : ℝ) ∂P) -
          sphericalMainDeficitConst 5 (finrank ℝ E) * ∑ i, a i ^ 4 :=
  theorem1_witness_fin3_aux (by norm_num)

end IntendedDomainWitnesses

end Papers.arxiv_2506_22040

end

end
