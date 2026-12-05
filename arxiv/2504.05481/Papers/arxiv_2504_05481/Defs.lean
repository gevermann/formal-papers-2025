module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan O'Loughlin, "Describing the Numerical
   Range and $C$-Numerical Range of Matrices via Their Unitary Orbits and the Joukowsky
   Transform", arXiv:2504.05481, https://arxiv.org/abs/2504.05481. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CNumericalRange

import PaperLib.Analysis.Matrix.SibirskiiThree
import PaperLib.Analysis.Matrix.UnitarySimilarity

/-!
# Planar Ellipses, Joukowsky Transforms, Support Functions, and Specht's Theorem

Shared complex-geometric and matrix-theoretic foundations for studying numerical ranges and
$C$-numerical ranges via unitary orbits and the two-parameter Joukowsky transform:

1. **Two-parameter Joukowsky transform** (`Complex.weightedJoukowsky`): $J_{a,b}(z) = a z + b / z$,
   its unit-circle trigonometric evaluation, and range identities over $[0, 2\pi]$ and
   $\mathrm{sphere}(0, 1) \subset \mathbb{C}$.
2. **Planar ellipses** (`Complex.ellipseCurve`, `Complex.ellipseBoundary`, `Complex.ellipseSet`):
   parametrized ellipse boundaries, solid ellipses as convex hulls, affine covariance, radial and
   Cartesian characterizations, universal topological frontier (`Complex.frontier_ellipseSet`), and
   star-from-point frontier coverage (`Complex.subset_radial_frontier_of_isCompact`,
   `Complex.eq_radial_frontier_of_isCompact_of_convex`).
3. **Planar support functions** (`Complex.planarSupportFun`): $h_K(\varphi) =
   \sup_{z \in K} \mathrm{Re}(z e^{-i\varphi})$, convexity, rotation and Minkowski-sum covariance,
   Hahn--Banach uniqueness on $[0, 2\pi]$ (`Complex.subset_of_planarSupportFun_le`,
   `Complex.eq_of_planarSupportFun_eq`), and closed-form ellipse support functions.
4. **Specht's $2 \times 2$ and $3 \times 3$ unitary-orbit criteria**
   (`Matrix.mem_unitaryOrbit_fin_two_iff`, `Matrix.mem_unitaryOrbit_fin_three_iff`).
5. **Anti-diagonal $2 \times 2$ normal forms and phase normalization** (`Matrix.offDiagTwo`,
   `Matrix.two_mul_norm_det_le_frobenius_norm_sq_of_trace_eq_zero`, `Matrix.tracelessPhaseAngle`,
   `Matrix.phaseNormalizedTwo`, `Matrix.phase_normalized_fin_two_spec`).

## Main declarations

- `Complex.weightedJoukowsky`, `Complex.weightedJoukowsky_def`,
  `Complex.weightedJoukowsky_exp_mul_I`, `Complex.weightedJoukowsky_ofReal_exp_mul_I`,
  `Complex.image_weightedJoukowsky_ofReal_exp_Icc`,
  `Complex.image_weightedJoukowsky_sphere_one_eq_image_Icc`,
  `Complex.image_weightedJoukowsky_sphere_one`: two-parameter Joukowsky transform and unit-circle
  range formulas.
- `Complex.ellipseCurve`, `Complex.ellipseBoundary`, `Complex.ellipseSet`,
  `Complex.ellipseBoundary_eq_range`, `Complex.isCompact_ellipseBoundary`,
  `Complex.ellipseBoundary_nonempty`, `Complex.subset_ellipseSet`, `Complex.convex_ellipseSet`,
  `Complex.isCompact_ellipseSet`, `Complex.ellipseSet_nonempty`,
  `Complex.image_add_mul_ellipseBoundary`, `Complex.image_add_mul_ellipseSet`,
  `Complex.ellipseBoundary_eq_image_zero_one`, `Complex.ellipseSet_eq_image_zero_one`,
  `Complex.mem_ellipseSet_iff_exists_radial`, `Complex.mem_ellipseBoundary_zero_one_iff`,
  `Complex.mem_ellipseSet_zero_one_iff`, `Complex.frontier_ellipseSet`,
  `Complex.subset_radial_frontier_of_isCompact`,
  `Complex.eq_radial_frontier_of_isCompact_of_convex`: planar ellipse boundary, solid ellipse,
  topological frontier, and star-from-point frontier coverage.
- `Complex.planarSupportFun`, `Complex.isGreatest_planarSupportFun`,
  `Complex.planarSupportFun_convexHull`, `Complex.planarSupportFun_image_exp_mul_I`,
  `Complex.planarSupportFun_smul_of_nonneg`, `Complex.planarSupportFun_add_set`,
  `Complex.subset_of_planarSupportFun_le`, `Complex.eq_of_planarSupportFun_eq`,
  `Complex.planarSupportFun_ellipseSet_pos`, `Complex.planarSupportFun_ellipseBoundary`,
  `Complex.planarSupportFun_ellipseSet`, `Complex.planarSupportFun_ellipseBoundary_exp_I`,
  `Complex.planarSupportFun_ellipseSet_exp_I`: planar support function theory and ellipse formulas.
- `Matrix.mem_unitaryOrbit_fin_two_iff`, `Matrix.mem_unitaryOrbit_fin_three_iff`: $2 \times 2$ and
  $3 \times 3$ trace-word characterizations of `Matrix.unitaryOrbit`.
- `Matrix.offDiagTwo`, `Matrix.offDiagTwo_neg_mem_unitaryOrbit`,
  `Matrix.two_mul_norm_det_le_frobenius_norm_sq_of_trace_eq_zero`, `Matrix.tracelessPhaseAngle`,
  `Matrix.phaseNormalizedTwo`, `Matrix.eq_exp_neg_smul_phaseNormalizedTwo_add`,
  `Matrix.trace_phaseNormalizedTwo`, `Matrix.det_phaseNormalizedTwo`,
  `Matrix.det_phaseNormalizedTwo_im`, `Matrix.det_phaseNormalizedTwo_re`,
  `Matrix.det_phaseNormalizedTwo_re_nonpos`, `Matrix.frobenius_norm_phaseNormalizedTwo`,
  `Matrix.phase_normalized_fin_two_spec`: $2 \times 2$ anti-diagonal matrices and traceless phase
  normalization.

## Source correspondence

- `main.tex`:
  - Section 1.1 (`\label{1.1}`, `\label{Jtransform}`, lines 234--245):
    `Complex.weightedJoukowsky`, `Complex.weightedJoukowsky_ofReal_exp_mul_I`,
    `Complex.image_weightedJoukowsky_ofReal_exp_Icc`,
    `Complex.image_weightedJoukowsky_sphere_one`, `Complex.ellipseCurve`,
    `Complex.ellipseBoundary`, `Complex.ellipseSet`, `Complex.frontier_ellipseSet`.
  - Specht's criterion (`\label{Specht}`, `\label{all}`, lines 261--269):
    `Matrix.mem_unitaryOrbit_fin_two_iff`, `Matrix.mem_unitaryOrbit_fin_three_iff`.
  - Traceless $2 \times 2$ phase normalization (`\label{useforC}`, lines 284--298, 318--319,
    998--1000, 1060--1065): `Matrix.offDiagTwo`, `Matrix.tracelessPhaseAngle`,
    `Matrix.phaseNormalizedTwo`, `Matrix.phase_normalized_fin_two_spec`.
  - Planar support function and ellipse support lemma (`\label{ellipsesupport}`, lines 398--430):
    `Complex.planarSupportFun`, `Complex.subset_of_planarSupportFun_le`,
    `Complex.eq_of_planarSupportFun_eq`, `Complex.planarSupportFun_ellipseSet_pos`,
    `Complex.planarSupportFun_ellipseBoundary`, `Complex.planarSupportFun_ellipseSet`,
    `Complex.planarSupportFun_ellipseBoundary_exp_I`, `Complex.planarSupportFun_ellipseSet_exp_I`.
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius InnerProductSpace Pointwise ComplexConjugate

section ComplexDecls
open Complex

namespace Papers.arxiv_2504_05481

namespace Complex

/-! ### Two-Parameter Joukowsky Transform -/

section Joukowsky

private lemma exp_I_mul_ofReal (t : ℝ) :
    Complex.exp (Complex.I * t) = Real.cos t + Complex.I * Real.sin t := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    mul_comm _ Complex.I]

private lemma exp_neg_I_mul_ofReal (t : ℝ) :
    Complex.exp (-Complex.I * t) = Real.cos t - Complex.I * Real.sin t := by
  have h := exp_I_mul_ofReal (-t)
  rw [Complex.ofReal_neg, mul_neg, ← neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    mul_neg] at h
  exact h.trans (sub_eq_add_neg _ _).symm

private lemma mem_sphere_zero_one_of_sq_add_sq {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    (x : ℂ) + Complex.I * (y : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
      Complex.I_im, one_mul, zero_add]
    nlinarith
  nlinarith [norm_nonneg ((x : ℂ) + Complex.I * (y : ℂ))]

private lemma sphere_zero_one_eq_image_exp_Icc :
    Metric.sphere (0 : ℂ) 1 =
      (fun t : ℝ ↦ Complex.exp (Complex.I * t)) '' Set.Icc 0 (2 * Real.pi) := by
  ext z
  simp only [Metric.mem_sphere, dist_zero_right, mem_image, mem_Icc]
  refine ⟨fun hz ↦ ?_, fun ⟨t, _, ht⟩ ↦ ht ▸ Complex.norm_exp_I_mul_ofReal t⟩
  have hpolar : Complex.exp (Complex.I * z.arg) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at h
  have harg := Complex.arg_mem_Ioc z
  by_cases hnonneg : 0 ≤ z.arg
  · exact ⟨z.arg, ⟨hnonneg, by linarith [harg.2, Real.pi_pos]⟩, hpolar⟩
  · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith [harg.1, Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = (2 * Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one, hpolar]

private lemma exists_mem_Icc_cos_sin_of_sq_add_sq {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ t ∈ Set.Icc 0 (2 * Real.pi), Real.cos t = x ∧ Real.sin t = y := by
  have hmem := mem_sphere_zero_one_of_sq_add_sq hxy
  rw [sphere_zero_one_eq_image_exp_Icc] at hmem
  obtain ⟨t, ht, htz⟩ := hmem
  dsimp only at htz
  rw [exp_I_mul_ofReal] at htz
  have hre := congrArg Complex.re htz
  have him := congrArg Complex.im htz
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.add_im, Complex.mul_im, Complex.I_im, one_mul,
    zero_add] at hre him
  exact ⟨t, ht, by linarith, by linarith⟩

private lemma image_mul_sphere_zero_one (t : ℝ) :
    (fun z : ℂ ↦ Complex.exp (Complex.I * t) * z) '' Metric.sphere (0 : ℂ) 1 =
      Metric.sphere (0 : ℂ) 1 := by
  ext w
  simp only [mem_image, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rw [← hw, norm_mul, Complex.norm_exp_I_mul_ofReal, hz, one_mul]
  · refine ⟨Complex.exp (-Complex.I * t) * w, ?_, ?_⟩
    · rw [norm_mul, show -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, hw, one_mul]
    · rw [← mul_assoc, ← Complex.exp_add,
        show Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 by ring, Complex.exp_zero, one_mul]

/-- The two-parameter Joukowsky transform `J_{a,b}(z) = a * z + b / z` on `ℂ`. -/
@[pp_nodot]
def weightedJoukowsky (a b z : ℂ) : ℂ :=
  a * z + b / z

/-- Definitional expansion of `Complex.weightedJoukowsky`. -/
theorem weightedJoukowsky_def (a b z : ℂ) :
    weightedJoukowsky a b z = a * z + b / z := by rfl

/-- At `z = 0`, `Complex.weightedJoukowsky` evaluates to `0`. -/
@[simp, grind =]
theorem weightedJoukowsky_zero (a b : ℂ) :
    weightedJoukowsky a b 0 = 0 := by simp [weightedJoukowsky]

/-- `Complex.weightedJoukowsky a b` is odd in `z`. -/
@[simp, grind =]
theorem weightedJoukowsky_neg (a b z : ℂ) :
    weightedJoukowsky a b (-z) = -weightedJoukowsky a b z := by
  simp only [weightedJoukowsky, mul_neg, div_neg]; ring

/-- Negating both parameters negates `Complex.weightedJoukowsky`. -/
@[simp, grind =]
theorem weightedJoukowsky_neg_left_neg_right (a b z : ℂ) :
    weightedJoukowsky (-a) (-b) z = -weightedJoukowsky a b z := by
  simp only [weightedJoukowsky, neg_mul, neg_div]; ring

/-- Common scalar multiplication in both parameters factors out of `Complex.weightedJoukowsky`. -/
theorem weightedJoukowsky_mul_left_mul_right (c a b z : ℂ) :
    weightedJoukowsky (c * a) (c * b) z = c * weightedJoukowsky a b z := by
  simp only [weightedJoukowsky, mul_div_assoc]
  ring

/-- Evaluating `Complex.weightedJoukowsky` at `exp (I * z)` replaces division by `exp (-I * z)`. -/
theorem weightedJoukowsky_exp_mul_I (a b z : ℂ) :
    weightedJoukowsky a b (Complex.exp (Complex.I * z)) =
      a * Complex.exp (Complex.I * z) + b * Complex.exp (-Complex.I * z) := by
  rw [weightedJoukowsky_def, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]

/-- Pointwise evaluation of `Complex.weightedJoukowsky` with real parameters `a, b : ℝ` on the unit
circle `exp (I * t)`: `J_{a,b}(e^{it}) = (a + b) cos t + i (a - b) sin t`. -/
theorem weightedJoukowsky_ofReal_exp_mul_I (a b t : ℝ) :
    weightedJoukowsky a b (Complex.exp (Complex.I * t)) =
      ((a + b) * Real.cos t : ℝ) + Complex.I * ((a - b) * Real.sin t : ℝ) := by
  rw [weightedJoukowsky_exp_mul_I, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
  push_cast
  ring

/-- Over the full period `[0, 2π]`, the image of `t ↦ J_{a,b}(e^{it})` for `a, b : ℝ` coincides with
the image of `t ↦ (a + b) cos t + i |a - b| sin t`. -/
theorem image_weightedJoukowsky_ofReal_exp_Icc (a b : ℝ) :
    (fun t : ℝ ↦ Complex.weightedJoukowsky a b (Complex.exp (Complex.I * t))) ''
        Set.Icc 0 (2 * Real.pi) =
      (fun t : ℝ ↦ ((a + b) * Real.cos t : ℝ) + Complex.I * (|a - b| * Real.sin t : ℝ)) ''
        Set.Icc 0 (2 * Real.pi) := by
  by_cases hab : 0 ≤ a - b
  · refine image_congr fun t _ ↦ ?_
    rw [weightedJoukowsky_ofReal_exp_mul_I, abs_of_nonneg hab]
  · push Not at hab
    have habs : |a - b| = -(a - b) := abs_of_neg hab
    ext w
    simp only [mem_image, mem_Icc, weightedJoukowsky_ofReal_exp_mul_I, habs]
    have hswap : ∀ t : ℝ,
        ((a + b) * Real.cos (2 * Real.pi - t) : ℝ) +
          Complex.I * (-(a - b) * Real.sin (2 * Real.pi - t) : ℝ) =
        ((a + b) * Real.cos t : ℝ) + Complex.I * ((a - b) * Real.sin t : ℝ) := fun t ↦ by
      rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      push_cast; ring
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, hw⟩ ↦ ⟨2 * Real.pi - t, ⟨by linarith, by linarith⟩,
        (hswap t).trans hw⟩,
      fun ⟨t, ⟨ht0, ht1⟩, hw⟩ ↦ ⟨2 * Real.pi - t, ⟨by linarith, by linarith⟩, ?_⟩⟩
    have h := hswap (2 * Real.pi - t)
    rw [sub_sub_cancel] at h
    exact h.symm.trans hw

/-- The image of the unit circle `Metric.sphere (0 : ℂ) 1` under `Complex.weightedJoukowsky b c`
coincides with the image of `[0, 2π]` under `t ↦ J_{b,c}(e^{it})`. -/
theorem image_weightedJoukowsky_sphere_one_eq_image_Icc (b c : ℂ) :
    (Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1 =
      (fun t : ℝ ↦ Complex.weightedJoukowsky b c (Complex.exp (Complex.I * t))) ''
        Set.Icc 0 (2 * Real.pi) := by
  rw [sphere_zero_one_eq_image_exp_Icc, Set.image_image]

/-- For arbitrary complex parameters `b, c : ℂ`, the image of the unit circle under
`Complex.weightedJoukowsky b c` is the rotated ellipse boundary with semi-axes `‖b‖ + ‖c‖` and
`|‖b‖ - ‖c‖|` oriented along `exp (I * ((b.arg + c.arg) / 2))`. -/
theorem image_weightedJoukowsky_sphere_one (b c : ℂ) :
    (Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1 =
      (fun s : ℝ ↦ Complex.exp (Complex.I * ((b.arg + c.arg) / 2)) *
        (((‖b‖ + ‖c‖) * Real.cos s : ℝ) + Complex.I * (|‖b‖ - ‖c‖| * Real.sin s : ℝ))) ''
        Set.Icc 0 (2 * Real.pi) := by
  let μ : ℝ := (b.arg + c.arg) / 2
  let ν : ℝ := (b.arg - c.arg) / 2
  have hfactor : ∀ z : ℂ, weightedJoukowsky b c z =
      Complex.exp (Complex.I * μ) *
        weightedJoukowsky (‖b‖ : ℂ) (‖c‖ : ℂ) (Complex.exp (Complex.I * ν) * z) := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · have hb : b = (‖b‖ : ℂ) * Complex.exp (Complex.I * μ) * Complex.exp (Complex.I * ν) := by
        calc b = (‖b‖ : ℂ) * Complex.exp (b.arg * Complex.I) :=
              (Complex.norm_mul_exp_arg_mul_I b).symm
          _ = (‖b‖ : ℂ) * Complex.exp (Complex.I * μ + Complex.I * ν) := by
              congr 2; have harg : b.arg = μ + ν := by ring
              rw [harg]; push_cast; ring
          _ = (‖b‖ : ℂ) * Complex.exp (Complex.I * μ) * Complex.exp (Complex.I * ν) := by
              rw [Complex.exp_add, mul_assoc]
      have hc : c = (‖c‖ : ℂ) * Complex.exp (Complex.I * μ) / Complex.exp (Complex.I * ν) := by
        calc c = (‖c‖ : ℂ) * Complex.exp (c.arg * Complex.I) :=
              (Complex.norm_mul_exp_arg_mul_I c).symm
          _ = (‖c‖ : ℂ) * Complex.exp (Complex.I * μ - Complex.I * ν) := by
              congr 2; have harg : c.arg = μ - ν := by ring
              rw [harg]; push_cast; ring
          _ = (‖c‖ : ℂ) * Complex.exp (Complex.I * μ) / Complex.exp (Complex.I * ν) := by
              rw [Complex.exp_sub, mul_div_assoc]
      have hν : Complex.exp (Complex.I * ν) ≠ 0 := Complex.exp_ne_zero _
      rw [weightedJoukowsky_def, weightedJoukowsky_def]
      conv_lhs => rw [hb, hc]
      field_simp [hz, hν]
  have hfun : weightedJoukowsky b c =
      (fun w : ℂ ↦ Complex.exp (Complex.I * μ) * w) ∘
        weightedJoukowsky (‖b‖ : ℂ) (‖c‖ : ℂ) ∘
        (fun z : ℂ ↦ Complex.exp (Complex.I * ν) * z) := funext hfactor
  rw [hfun, Set.image_comp, Set.image_comp, image_mul_sphere_zero_one ν,
    image_weightedJoukowsky_sphere_one_eq_image_Icc, image_weightedJoukowsky_ofReal_exp_Icc,
    Set.image_image]
  refine image_congr fun s _ ↦ ?_
  simp only [μ]; push_cast; rfl

end Joukowsky

/-! ### Planar Ellipse Curve, Boundary, Solid Ellipse, and Topological Frontier -/

section Ellipse

private def ellipseLinearMap (u : ℂ) (a b : ℝ) : ℝ × ℝ →ₗ[ℝ] ℂ where
  toFun p := u * ((a * p.1 : ℝ) + Complex.I * (b * p.2 : ℝ))
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
    push_cast; ring

private lemma image_add_linearMap_convexHull {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (c : F) (L : E →ₗ[ℝ] F) (s : Set E) :
    (fun x ↦ c + L x) '' convexHull ℝ s = convexHull ℝ ((fun x ↦ c + L x) '' s) := by
  have hcomp : (fun x ↦ c + L x) = (c + ·) ∘ L := rfl
  rw [hcomp, Set.image_comp, LinearMap.image_convexHull, Set.image_comp]
  exact (AffineEquiv.constVAdd ℝ F c).toAffineMap.image_convexHull (L '' s)

private lemma unitCircleProd_eq_image_Icc :
    (fun t : ℝ ↦ (Real.cos t, Real.sin t)) '' Set.Icc 0 (2 * Real.pi) =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_Icc, Prod.mk.injEq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨t, _, hx, hy⟩ ↦ by rw [← hx, ← hy]; exact Real.cos_sq_add_sin_sq t,
    fun hxy ↦ exists_mem_Icc_cos_sin_of_sq_add_sq hxy⟩

private lemma convexHull_unitCircleProd :
    convexHull ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  have hconv : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
    rintro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ u v hu hv huv
    simp only [Set.mem_ofPred_eq] at hx₁ hx₂
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Set.mem_ofPred_eq]
    have hdiff : 0 ≤ (u + v) ^ 2 - ((u * x₁ + v * x₂) ^ 2 + (u * y₁ + v * y₂) ^ 2) := by
      have h1 : (u + v) ^ 2 - ((u * x₁ + v * x₂) ^ 2 + (u * y₁ + v * y₂) ^ 2) =
          u ^ 2 * (1 - x₁ ^ 2 - y₁ ^ 2) + v ^ 2 * (1 - x₂ ^ 2 - y₂ ^ 2) +
          u * v * ((1 - x₁ ^ 2 - y₁ ^ 2) + (1 - x₂ ^ 2 - y₂ ^ 2) +
            (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by ring
      rw [h1]
      have ha : 0 ≤ 1 - x₁ ^ 2 - y₁ ^ 2 := by linarith
      have hb : 0 ≤ 1 - x₂ ^ 2 - y₂ ^ 2 := by linarith
      positivity
    nlinarith
  refine Subset.antisymm (convexHull_min (fun _ hp ↦ hp.le) hconv) ?_
  rintro ⟨x, y⟩ hxy
  simp only [Set.mem_ofPred_eq] at hxy
  let r : ℝ := √(x ^ 2 + y ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hxy
  by_cases hr : r = 0
  · have hsq0 : x ^ 2 + y ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr
    have hx0 : x = 0 := by nlinarith
    have hy0 : y = 0 := by nlinarith
    subst hx0 hy0
    have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} :=
      subset_convexHull ℝ _ (by norm_num)
    have hp2 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} :=
      subset_convexHull ℝ _ (by norm_num)
    have hmid := convex_convexHull ℝ _ hp1 hp2
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simpa using hmid
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hp_pos : (x / r, y / r) ∈ convexHull ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
      refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_ofPred_eq]
      rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
    have hp_neg : (-x / r, -y / r) ∈ convexHull ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
      refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_ofPred_eq]
      rw [div_pow, div_pow, neg_sq, neg_sq, ← add_div, ← hr_sq,
        div_self (pow_ne_zero 2 hr_pos.ne')]
    have hcomb := convex_convexHull ℝ _ hp_pos hp_neg
      (a := (1 + r) / 2) (b := (1 - r) / 2) (by linarith) (by linarith) (by ring)
    have hsimp : ((1 + r) / 2) • (x / r, y / r) + ((1 - r) / 2) • (-x / r, -y / r) = (x, y) := by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
        field_simp [hr_pos.ne'] <;> ring
    rwa [hsimp] at hcomb

private lemma unitDiskProd_eq_radial :
    {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} =
      {p : ℝ × ℝ | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc 0 (2 * Real.pi),
        (r * Real.cos t, r * Real.sin t) = p} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  refine ⟨fun hxy ↦ ?_, fun ⟨r, ⟨hr0, hr1⟩, t, _, hx, hy⟩ ↦ ?_⟩
  · let r : ℝ := √(x ^ 2 + y ^ 2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hxy
    by_cases hr : r = 0
    · have hsq0 : x ^ 2 + y ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, by positivity⟩,
        by simp [show x = 0 by nlinarith], by simp [show y = 0 by nlinarith]⟩
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      have hsq1 : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
      obtain ⟨t, ht, hcos, hsin⟩ := exists_mem_Icc_cos_sin_of_sq_add_sq hsq1
      exact ⟨r, ⟨hr0, hr1⟩, t, ht, by rw [hcos, mul_div_cancel₀ _ hr_pos.ne'],
        by rw [hsin, mul_div_cancel₀ _ hr_pos.ne']⟩
  · rw [← hx, ← hy]
    calc (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2
        = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ 1 := by nlinarith

/-- Parametric ellipse curve `t ↦ c + u * (a cos t + i b sin t)` in `ℂ`. -/
@[pp_nodot]
def ellipseCurve (c u : ℂ) (a b t : ℝ) : ℂ :=
  c + u * ((a * Real.cos t : ℝ) + Complex.I * (b * Real.sin t : ℝ))

/-- Definitional expansion of `Complex.ellipseCurve`. -/
theorem ellipseCurve_def (c u : ℂ) (a b t : ℝ) :
    ellipseCurve c u a b t =
      c + u * ((a * Real.cos t : ℝ) + Complex.I * (b * Real.sin t : ℝ)) := by rfl

/-- The parametrized ellipse boundary `ellipseCurve c u a b '' [0, 2π]` in `ℂ`. -/
@[pp_nodot]
def ellipseBoundary (c u : ℂ) (a b : ℝ) : Set ℂ :=
  Complex.ellipseCurve c u a b '' Set.Icc 0 (2 * Real.pi)

/-- Definitional expansion of `Complex.ellipseBoundary`. -/
theorem ellipseBoundary_def (c u : ℂ) (a b : ℝ) :
    ellipseBoundary c u a b = ellipseCurve c u a b '' Set.Icc 0 (2 * Real.pi) := by rfl

/-- The solid planar ellipse `convexHull ℝ (ellipseBoundary c u a b)` in `ℂ`. -/
@[pp_nodot]
def ellipseSet (c u : ℂ) (a b : ℝ) : Set ℂ :=
  convexHull ℝ (Complex.ellipseBoundary c u a b)

/-- Definitional expansion of `Complex.ellipseSet`. -/
theorem ellipseSet_def (c u : ℂ) (a b : ℝ) :
    ellipseSet c u a b = convexHull ℝ (ellipseBoundary c u a b) := by rfl

/-- Evaluating `Complex.ellipseCurve c u a b` at `t = 0` yields `c + u * a`. -/
@[simp, grind =]
theorem ellipseCurve_zero (c u : ℂ) (a b : ℝ) :
    ellipseCurve c u a b 0 = c + u * a := by simp [ellipseCurve]

/-- With zero semi-axes, `Complex.ellipseCurve c u 0 0` is the constant `c`. -/
@[simp, grind =]
theorem ellipseCurve_zero_zero (c u : ℂ) (t : ℝ) :
    ellipseCurve c u 0 0 t = c := by simp [ellipseCurve]

/-- Because `Complex.ellipseCurve c u a b` has period `2π`, its image on `[0, 2π]` equals its full
range over `ℝ`. -/
theorem ellipseBoundary_eq_range (c u : ℂ) (a b : ℝ) :
    ellipseBoundary c u a b = Set.range (ellipseCurve c u a b) := by
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨t, rfl⟩
  have htwo_pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  let s : ℝ := t - k * (2 * Real.pi)
  have hk_le : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ htwo_pi).mp (Int.floor_le _)
  have hk_lt : t < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ htwo_pi).mp (Int.lt_floor_add_one _)
  refine ⟨s, ⟨by linarith, by linarith⟩, ?_⟩
  have hp_cos : Function.Periodic Real.cos (2 * Real.pi) := Real.cos_periodic
  have hp_sin : Function.Periodic Real.sin (2 * Real.pi) := Real.sin_periodic
  simp only [ellipseCurve, s, hp_cos.sub_int_mul_eq k, hp_sin.sub_int_mul_eq k]

/-- Every `Complex.ellipseBoundary` is compact. -/
theorem isCompact_ellipseBoundary (c u : ℂ) (a b : ℝ) :
    IsCompact (ellipseBoundary c u a b) := by
  refine isCompact_Icc.image ?_
  unfold ellipseCurve
  fun_prop

/-- Every `Complex.ellipseBoundary` is nonempty. -/
theorem ellipseBoundary_nonempty (c u : ℂ) (a b : ℝ) :
    (ellipseBoundary c u a b).Nonempty :=
  ⟨ellipseCurve c u a b 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩

/-- The boundary `Complex.ellipseBoundary` is contained in the solid ellipse `Complex.ellipseSet`.
-/
theorem subset_ellipseSet (c u : ℂ) (a b : ℝ) :
    ellipseBoundary c u a b ⊆ ellipseSet c u a b :=
  subset_convexHull ℝ _

/-- Every `Complex.ellipseSet` is convex over `ℝ`. -/
theorem convex_ellipseSet (c u : ℂ) (a b : ℝ) :
    Convex ℝ (ellipseSet c u a b) :=
  convex_convexHull ℝ _

private lemma ellipseBoundary_eq_image_unitCircleProd (c u : ℂ) (a b : ℝ) :
    ellipseBoundary c u a b =
      (fun p : ℝ × ℝ ↦ c + ellipseLinearMap u a b p) ''
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  rw [← unitCircleProd_eq_image_Icc, Set.image_image]
  rfl

private lemma ellipseSet_eq_image_unitDiskProd (c u : ℂ) (a b : ℝ) :
    ellipseSet c u a b =
      (fun p : ℝ × ℝ ↦ c + ellipseLinearMap u a b p) ''
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  rw [ellipseSet_def, ellipseBoundary_eq_image_unitCircleProd, ← image_add_linearMap_convexHull,
    convexHull_unitCircleProd]

/-- Radial disk characterization of `Complex.ellipseSet`: `z` belongs to `ellipseSet c u a b` if
and only if `z = c + r * u * (a cos t + i b sin t)` for some `r ∈ [0, 1]` and `t ∈ [0, 2π]`. -/
theorem mem_ellipseSet_iff_exists_radial {c u : ℂ} {a b : ℝ} {z : ℂ} :
    z ∈ ellipseSet c u a b ↔
      ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc 0 (2 * Real.pi),
        c + (r : ℂ) * (u * ((a * Real.cos t : ℝ) + Complex.I * (b * Real.sin t : ℝ))) = z := by
  rw [ellipseSet_eq_image_unitDiskProd, unitDiskProd_eq_radial]
  simp only [mem_image, Set.mem_ofPred_eq, ellipseLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨fun ⟨_, ⟨r, hr, t, ht, rfl⟩, hz⟩ ↦ ⟨r, hr, t, ht, ?_⟩,
    fun ⟨r, hr, t, ht, hz⟩ ↦ ⟨(r * Real.cos t, r * Real.sin t), ⟨r, hr, t, ht, rfl⟩, ?_⟩⟩
  · rw [← hz]; push_cast; ring
  · rw [← hz]; push_cast; ring

/-- Every `Complex.ellipseSet` is compact. -/
theorem isCompact_ellipseSet (c u : ℂ) (a b : ℝ) :
    IsCompact (ellipseSet c u a b) := by
  have himg : ellipseSet c u a b =
      (fun q : ℝ × ℝ ↦ c + (q.1 : ℂ) *
        (u * ((a * Real.cos q.2 : ℝ) + Complex.I * (b * Real.sin q.2 : ℝ)))) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    ext z
    simp only [mem_ellipseSet_iff_exists_radial, mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨r, hr, t, ht, hz⟩ ↦ ⟨r, t, ⟨hr, ht⟩, hz⟩,
      fun ⟨r, t, ⟨hr, ht⟩, hz⟩ ↦ ⟨r, hr, t, ht, hz⟩⟩
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- Every `Complex.ellipseSet` is nonempty. -/
theorem ellipseSet_nonempty (c u : ℂ) (a b : ℝ) :
    (ellipseSet c u a b).Nonempty :=
  (ellipseBoundary_nonempty c u a b).mono (subset_ellipseSet c u a b)

/-- Complex affine covariance of `Complex.ellipseBoundary` under `z ↦ z₀ + w * z`. -/
theorem image_add_mul_ellipseBoundary (z₀ w c u : ℂ) (a b : ℝ) :
    (fun z : ℂ ↦ z₀ + w * z) '' ellipseBoundary c u a b =
      ellipseBoundary (z₀ + w * c) (w * u) a b := by
  rw [ellipseBoundary_def, ellipseBoundary_def, Set.image_image]
  refine image_congr fun t _ ↦ ?_
  simp only [ellipseCurve]
  ring

/-- Complex affine covariance of `Complex.ellipseSet` under `z ↦ z₀ + w * z`. -/
theorem image_add_mul_ellipseSet (z₀ w c u : ℂ) (a b : ℝ) :
    (fun z : ℂ ↦ z₀ + w * z) '' ellipseSet c u a b =
      ellipseSet (z₀ + w * c) (w * u) a b := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ w * z
      map_add' := mul_add w
      map_smul' := fun r z ↦ by simp [Complex.real_smul, mul_left_comm] }
  rw [ellipseSet_def, ellipseSet_def, ← image_add_mul_ellipseBoundary]
  exact image_add_linearMap_convexHull z₀ L (ellipseBoundary c u a b)

/-- Reduction of `Complex.ellipseBoundary c u a b` to the axis-aligned centered boundary
`ellipseBoundary 0 1 a b`. -/
theorem ellipseBoundary_eq_image_zero_one (c u : ℂ) (a b : ℝ) :
    ellipseBoundary c u a b = (fun z : ℂ ↦ c + u * z) '' ellipseBoundary 0 1 a b := by
  simpa using (image_add_mul_ellipseBoundary c u 0 1 a b).symm

/-- Reduction of `Complex.ellipseSet c u a b` to the axis-aligned centered solid ellipse
`ellipseSet 0 1 a b`. -/
theorem ellipseSet_eq_image_zero_one (c u : ℂ) (a b : ℝ) :
    ellipseSet c u a b = (fun z : ℂ ↦ c + u * z) '' ellipseSet 0 1 a b := by
  simpa using (image_add_mul_ellipseSet c u 0 1 a b).symm

/-- Cartesian equation of the axis-aligned centered ellipse boundary for positive semi-axes
`0 < a` and `0 < b`: `z ∈ ellipseBoundary 0 1 a b ↔ (z.re / a) ^ 2 + (z.im / b) ^ 2 = 1`. -/
theorem mem_ellipseBoundary_zero_one_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℂ} :
    z ∈ ellipseBoundary 0 1 a b ↔ (z.re / a) ^ 2 + (z.im / b) ^ 2 = 1 := by
  rw [ellipseBoundary_eq_image_unitCircleProd]
  simp only [mem_image, Set.mem_ofPred_eq, ellipseLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    zero_add, one_mul]
  refine ⟨fun ⟨⟨x, y⟩, hxy, hz⟩ ↦ ?_, fun h ↦ ⟨(z.re / a, z.im / b), h, ?_⟩⟩
  · have hre : z.re = a * x := by simpa using (congrArg Complex.re hz).symm
    have him : z.im = b * y := by simpa using (congrArg Complex.im hz).symm
    rw [hre, him, mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne']
    exact hxy
  · apply Complex.ext <;> simp [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne']

/-- Cartesian inequality of the axis-aligned centered solid ellipse for positive semi-axes
`0 < a` and `0 < b`: `z ∈ ellipseSet 0 1 a b ↔ (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1`. -/
theorem mem_ellipseSet_zero_one_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℂ} :
    z ∈ ellipseSet 0 1 a b ↔ (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1 := by
  rw [ellipseSet_eq_image_unitDiskProd]
  simp only [mem_image, Set.mem_ofPred_eq, ellipseLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    zero_add, one_mul]
  refine ⟨fun ⟨⟨x, y⟩, hxy, hz⟩ ↦ ?_, fun h ↦ ⟨(z.re / a, z.im / b), h, ?_⟩⟩
  · have hre : z.re = a * x := by simpa using (congrArg Complex.re hz).symm
    have him : z.im = b * y := by simpa using (congrArg Complex.im hz).symm
    rw [hre, him, mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne']
    exact hxy
  · apply Complex.ext <;> simp [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne']

private lemma interior_eq_empty_of_forall_add_notMem {S : Set ℂ} {v : ℂ} (hv : ‖v‖ = 1)
    (hnot : ∀ z ∈ S, ∀ r : ℝ, 0 < r → z + r • v ∉ S) :
    interior S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hmem : z + (ε / 2) • v ∈ S := by
    refine hball ?_
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (half_pos hε).le]
    linarith
  exact hnot z (interior_subset hz) (ε / 2) (half_pos hε) hmem

private lemma frontier_ellipseSet_zero_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    frontier (ellipseSet 0 1 a b) = ellipseBoundary 0 1 a b := by
  have hclosed : IsClosed (ellipseSet 0 1 a b) := (isCompact_ellipseSet 0 1 a b).isClosed
  rcases ha.eq_or_lt with rfl | ha_pos
  · have heq : ellipseBoundary 0 1 0 b = (fun y : ℝ ↦ Complex.I * y) '' Set.Icc (-b) b := by
      ext z
      simp only [ellipseBoundary_eq_image_unitCircleProd, mem_image, Set.mem_ofPred_eq, mem_Icc,
        ellipseLinearMap, LinearMap.coe_mk, AddHom.coe_mk, zero_add, one_mul, zero_mul,
        Complex.ofReal_zero]
      refine ⟨fun ⟨⟨x, y⟩, hxy, hz⟩ ↦ ⟨b * y, ?_, by simpa using hz⟩,
        fun ⟨y, ⟨hy1, hy2⟩, hz⟩ ↦ ?_⟩
      · have habs : |y| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
        rw [abs_le] at habs; exact ⟨by nlinarith, by nlinarith⟩
      · rcases hb.eq_or_lt with rfl | hb_pos
        · exact ⟨(1, 0), by norm_num, by simp [← hz, show y = 0 by linarith]⟩
        · have hqb : (y / b) ^ 2 ≤ 1 := by
            have hdiv : |y / b| ≤ 1 := by
              rw [abs_div, abs_of_pos hb_pos, div_le_one hb_pos]; exact abs_le.mpr ⟨hy1, hy2⟩
            nlinarith [sq_abs (y / b), abs_nonneg (y / b)]
          exact ⟨(√(1 - (y / b) ^ 2), y / b), by rw [Real.sq_sqrt (by linarith)]; ring,
            by simp [← hz, mul_div_cancel₀ _ hb_pos.ne']⟩
    have hconv_bd : Convex ℝ (ellipseBoundary 0 1 0 b) := by
      let L : ℝ →ₗ[ℝ] ℂ :=
        { toFun := fun y ↦ Complex.I * y
          map_add' := fun x y ↦ by push_cast; ring
          map_smul' := fun r y ↦ by simp [Complex.real_smul]; ring }
      rw [heq]; exact (convex_Icc (-b) b).linear_image L
    have hset_eq : ellipseSet 0 1 0 b = ellipseBoundary 0 1 0 b := hconv_bd.convexHull_eq
    have hint : interior (ellipseSet 0 1 0 b) = ∅ := by
      refine interior_eq_empty_of_forall_add_notMem (v := 1) norm_one fun z hz r hr hmem ↦ ?_
      rw [hset_eq, heq] at hz hmem
      obtain ⟨y₀, _, hy₀⟩ := hz; obtain ⟨y₁, _, hy₁⟩ := hmem
      have hre₀ : z.re = 0 := by rw [← hy₀]; simp
      have hre₁ : (z + r • (1 : ℂ)).re = 0 := by rw [← hy₁]; simp
      simp only [Complex.add_re, Complex.real_smul, mul_one, Complex.ofReal_re, hre₀,
        zero_add] at hre₁
      linarith
    rw [frontier, hclosed.closure_eq, hint, sdiff_empty, hset_eq]
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have heq : ellipseBoundary 0 1 a 0 = Complex.ofReal '' Set.Icc (-a) a := by
        ext z
        simp only [ellipseBoundary_eq_image_unitCircleProd, mem_image, Set.mem_ofPred_eq, mem_Icc,
          ellipseLinearMap, LinearMap.coe_mk, AddHom.coe_mk, zero_add, one_mul, zero_mul,
          Complex.ofReal_zero, mul_zero, add_zero]
        refine ⟨fun ⟨⟨x, y⟩, hxy, hz⟩ ↦ ⟨a * x, ?_, hz⟩, fun ⟨x, ⟨hx1, hx2⟩, hz⟩ ↦ ?_⟩
        · have habs : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
          rw [abs_le] at habs; exact ⟨by nlinarith, by nlinarith⟩
        · have hqa : (x / a) ^ 2 ≤ 1 := by
            have hdiv : |x / a| ≤ 1 := by
              rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]; exact abs_le.mpr ⟨hx1, hx2⟩
            nlinarith [sq_abs (x / a), abs_nonneg (x / a)]
          exact ⟨(x / a, √(1 - (x / a) ^ 2)), by rw [Real.sq_sqrt (by linarith)]; ring,
            by simp [← hz, mul_div_cancel₀ _ ha_pos.ne']⟩
      have hconv_bd : Convex ℝ (ellipseBoundary 0 1 a 0) := by
        rw [heq]; exact (convex_Icc (-a) a).linear_image Complex.ofRealLI.toLinearMap
      have hset_eq : ellipseSet 0 1 a 0 = ellipseBoundary 0 1 a 0 := hconv_bd.convexHull_eq
      have hint : interior (ellipseSet 0 1 a 0) = ∅ := by
        refine interior_eq_empty_of_forall_add_notMem (v := Complex.I) Complex.norm_I
          fun z hz r hr hmem ↦ ?_
        rw [hset_eq, heq] at hz hmem
        obtain ⟨x₀, _, hx₀⟩ := hz; obtain ⟨x₁, _, hx₁⟩ := hmem
        have him₀ : z.im = 0 := by rw [← hx₀]; simp
        have him₁ : (z + r • Complex.I).im = 0 := by rw [← hx₁]; simp
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
          him₀] at him₁
        linarith
      rw [frontier, hclosed.closure_eq, hint, sdiff_empty, hset_eq]
    · let g : ℂ → ℝ := fun z ↦ (z.re / a) ^ 2 + (z.im / b) ^ 2
      have hg_cont : Continuous g := by unfold g; fun_prop
      have hopen : IsOpen {z : ℂ | g z < 1} := isOpen_lt hg_cont continuous_const
      have hsub_int : {z : ℂ | g z < 1} ⊆ interior (ellipseSet 0 1 a b) :=
        hopen.subset_interior_iff.mpr fun z hz ↦
          (mem_ellipseSet_zero_one_iff ha_pos hb_pos).mpr hz.le
      have hint_eq : interior (ellipseSet 0 1 a b) = {z : ℂ | g z < 1} := by
        refine Subset.antisymm (fun z hz ↦ ?_) hsub_int
        have hz_le : g z ≤ 1 := (mem_ellipseSet_zero_one_iff ha_pos hb_pos).mp (interior_subset hz)
        refine lt_of_le_of_ne hz_le fun hg1 ↦ ?_
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
        have hz_ne : z ≠ 0 := fun hz0 ↦ by simp [g, hz0] at hg1
        let δ : ℝ := ε / (2 * ‖z‖)
        have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two (norm_pos_iff.mpr hz_ne))
        have hw_mem : (1 + δ) • z ∈ ellipseSet 0 1 a b := by
          refine hball ?_
          rw [Metric.mem_ball, dist_eq_norm,
            show (1 + δ) • z - z = δ • z by rw [add_smul, one_smul, add_sub_cancel_left],
            norm_smul, Real.norm_of_nonneg hδ.le]
          have hcalc : δ * ‖z‖ = ε / 2 := by
            simp only [δ]; field_simp [(norm_pos_iff.mpr hz_ne).ne']
          linarith
        have hw_le : g ((1 + δ) • z) ≤ 1 :=
          (mem_ellipseSet_zero_one_iff ha_pos hb_pos).mp hw_mem
        have hw_eq : g ((1 + δ) • z) = (1 + δ) ^ 2 * g z := by
          simp only [g, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.mul_im, add_zero]; ring
        rw [hw_eq, hg1, mul_one] at hw_le; nlinarith
      ext z
      rw [frontier, hclosed.closure_eq, hint_eq, mem_sdiff,
        mem_ellipseSet_zero_one_iff ha_pos hb_pos, mem_ellipseBoundary_zero_one_iff ha_pos hb_pos,
        Set.mem_ofPred_eq]
      change g z ≤ 1 ∧ ¬ g z < 1 ↔ g z = 1
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2), fun h ↦ ⟨h.le, not_lt.mpr h.ge⟩⟩

/-- Universal topological frontier of `Complex.ellipseSet`: for any center `c`, unit direction
`‖u‖ = 1`, and nonnegative semi-axes `0 ≤ a`, `0 ≤ b` (including degenerate segments and singletons
in `ℂ`), `frontier (ellipseSet c u a b) = ellipseBoundary c u a b`. -/
theorem frontier_ellipseSet {c u : ℂ} {a b : ℝ} (hu : ‖u‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    frontier (Complex.ellipseSet c u a b) = Complex.ellipseBoundary c u a b := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  let h : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ c + u * z
      invFun := fun w ↦ u⁻¹ * (w - c)
      left_inv := fun z ↦ by simp [hu_ne]
      right_inv := fun w ↦ by field_simp [hu_ne]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [ellipseSet_eq_image_zero_one, ellipseBoundary_eq_image_zero_one]
  change frontier (h '' ellipseSet 0 1 a b) = h '' ellipseBoundary 0 1 a b
  rw [← h.image_frontier, frontier_ellipseSet_zero_one ha hb]

/-- Star-from-point frontier coverage: every compact set `E : Set ℂ` containing a basepoint `p₀` is
covered by radial segments `(1 - r) • p₀ + r • w` from `p₀` to points `w ∈ frontier E` for
`r ∈ [0, 1]`. -/
theorem subset_radial_frontier_of_isCompact {E : Set ℂ} {p₀ : ℂ} (hE : IsCompact E)
    (hp₀ : p₀ ∈ E) :
    E ⊆ {z : ℂ | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ frontier E, (1 - r) • p₀ + r • w = z} := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hE.isBounded
  have hfr_ne : (frontier E).Nonempty := by
    by_contra hfr_empty
    rw [not_nonempty_iff_eq_empty] at hfr_empty
    have hclopen : IsClopen E := by
      refine ⟨hE.isClosed, ?_⟩
      have hsub : E ⊆ interior E := fun x hx ↦ by
        by_contra hx_int
        have hx_fr : x ∈ frontier E := ⟨subset_closure hx, hx_int⟩
        rw [hfr_empty] at hx_fr; exact hx_fr
      exact interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset hsub)
    rcases isClopen_iff.mp hclopen with rfl | rfl
    · exact hp₀
    · have hball := hR (mem_univ ((max R 0 + 1 : ℝ) : ℂ))
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)] at hball
      linarith [le_max_left R 0]
  intro z hz
  by_cases hzp : z = p₀
  · subst hzp
    obtain ⟨w₀, hw₀⟩ := hfr_ne
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, w₀, hw₀, by simp⟩
  · have hnorm_pos : 0 < ‖z - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
    let g : ℝ → ℂ := fun t ↦ p₀ + t • (z - p₀)
    have hg_cont : Continuous g := by unfold g; fun_prop
    let S : Set ℝ := {t : ℝ | 1 ≤ t ∧ g t ∈ E}
    have h1_mem : (1 : ℝ) ∈ S := ⟨le_rfl, by simpa [g] using hz⟩
    let M : ℝ := (max R 0 + ‖p₀‖) / ‖z - p₀‖
    have hS_sub : S ⊆ Set.Icc 1 (max 1 M) := by
      rintro t ⟨ht1, hgt⟩
      refine ⟨ht1, le_trans ?_ (le_max_right 1 M)⟩
      have hgt_norm : ‖g t‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hgt
      have ht_nonneg : 0 ≤ t := by linarith
      have hmul : t * ‖z - p₀‖ ≤ max R 0 + ‖p₀‖ := by
        calc t * ‖z - p₀‖ = ‖t • (z - p₀)‖ := by rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
          _ = ‖g t - p₀‖ := by simp [g]
          _ ≤ ‖g t‖ + ‖p₀‖ := norm_sub_le _ _
          _ ≤ max R 0 + ‖p₀‖ := by linarith [le_max_left R 0]
      exact (le_div_iff₀ hnorm_pos).mpr hmul
    have hS_closed : IsClosed S := isClosed_Ici.inter (hE.isClosed.preimage hg_cont)
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hS_sub
    obtain ⟨⟨ht₀_ge, hgt₀_E⟩, ht₀_max⟩ := hS_comp.isGreatest_sSup ⟨1, h1_mem⟩
    set t₀ : ℝ := sSup S
    have ht₀_pos : 0 < t₀ := by linarith
    have hw_fr : g t₀ ∈ frontier E := by
      refine ⟨subset_closure hgt₀_E, fun hint ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      let δ : ℝ := ε / (2 * ‖z - p₀‖)
      have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hnorm_pos)
      have hmem_S : t₀ + δ ∈ S := by
        refine ⟨by linarith, hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm,
          show g (t₀ + δ) - g t₀ = δ • (z - p₀) by dsimp only [g]; module,
          norm_smul, Real.norm_of_nonneg hδ.le]
        have hcalc : δ * ‖z - p₀‖ = ε / 2 := by simp only [δ]; field_simp [hnorm_pos.ne']
        linarith
      linarith [ht₀_max hmem_S]
    refine ⟨t₀⁻¹, ⟨inv_nonneg.mpr ht₀_pos.le, inv_le_one_of_one_le₀ ht₀_ge⟩, g t₀, hw_fr, ?_⟩
    simp only [g, smul_add, smul_smul, inv_mul_cancel₀ ht₀_pos.ne', one_smul]
    module

/-- For any compact convex set `E : Set ℂ` and basepoint `p₀ ∈ E`, `E` equals the set of radial
convex combinations `(1 - r) • p₀ + r • w` for `r ∈ [0, 1]` and `w ∈ frontier E`. -/
theorem eq_radial_frontier_of_isCompact_of_convex {E : Set ℂ} {p₀ : ℂ} (hE : IsCompact E)
    (hconv : Convex ℝ E) (hp₀ : p₀ ∈ E) :
    E = {z : ℂ | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ frontier E, (1 - r) • p₀ + r • w = z} := by
  refine Subset.antisymm (subset_radial_frontier_of_isCompact hE hp₀) ?_
  rintro _ ⟨r, ⟨hr0, hr1⟩, w, hw, rfl⟩
  have hw_E : w ∈ E := hE.isClosed.closure_eq ▸ hw.1
  exact hconv hp₀ hw_E (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)

end Ellipse

/-! ### Planar Support Function and Ellipse Support Formula -/

section PlanarSupportFun

private def supportDirLM (φ : ℝ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (z * Complex.exp (-Complex.I * φ)).re
  map_add' z w := by rw [add_mul, Complex.add_re]
  map_smul' r z := by
    simp only [Complex.real_smul, RingHom.id_apply]
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      smul_eq_mul]

private lemma supportDir_re_eq (φ : ℝ) (z : ℂ) :
    (z * Complex.exp (-Complex.I * φ)).re = z.re * Real.cos φ + z.im * Real.sin φ := by
  rw [exp_neg_I_mul_ofReal]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    mul_zero, Complex.I_im, one_mul, sub_zero, Complex.sub_im, Complex.mul_im]
  ring

private lemma ellipseCurve_support_le (a b φ t : ℝ) :
    (ellipseCurve 0 1 a b t * Complex.exp (-Complex.I * φ)).re ≤
      √(a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2) := by
  let R : ℝ := √(a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [supportDir_re_eq]
  simp only [ellipseCurve, zero_add, one_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im,
    Complex.mul_im, Complex.I_im, one_mul, zero_add]
  have hcs : (a * Real.cos t * Real.cos φ + b * Real.sin t * Real.sin φ) ^ 2 ≤ R ^ 2 := by
    rw [hR_sq]
    have hid : (a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2) *
        (Real.cos t ^ 2 + Real.sin t ^ 2) -
        (a * Real.cos t * Real.cos φ + b * Real.sin t * Real.sin φ) ^ 2 =
        (a * Real.cos φ * Real.sin t - b * Real.sin φ * Real.cos t) ^ 2 := by ring
    have hcs1 := Real.cos_sq_add_sin_sq t
    nlinarith [sq_nonneg (a * Real.cos φ * Real.sin t - b * Real.sin φ * Real.cos t)]
  by_cases hneg : (a * Real.cos t + 0 * (b * Real.sin t)) * Real.cos φ +
      b * Real.sin t * Real.sin φ ≤ 0
  · linarith
  · nlinarith

private lemma exists_mem_Icc_ellipseCurve_support_eq_of_pos {a b φ R : ℝ} (hR_pos : 0 < R)
    (hR_sq : R ^ 2 = a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2) :
    ∃ t₀ ∈ Set.Icc 0 (2 * Real.pi),
      (ellipseCurve 0 1 a b t₀ * Complex.exp (-Complex.I * φ)).re = R := by
  have hsq1 : (a * Real.cos φ / R) ^ 2 + (b * Real.sin φ / R) ^ 2 = 1 := by
    rw [div_pow, div_pow, mul_pow, mul_pow, ← add_div, ← hR_sq,
      div_self (pow_ne_zero 2 hR_pos.ne')]
  obtain ⟨t₀, ht₀, hcos_t₀, hsin_t₀⟩ := exists_mem_Icc_cos_sin_of_sq_add_sq hsq1
  refine ⟨t₀, ht₀, ?_⟩
  rw [supportDir_re_eq]
  simp only [ellipseCurve, zero_add, one_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, Complex.I_im, one_mul, zero_add, hcos_t₀, hsin_t₀]
  calc a * (a * Real.cos φ / R) * Real.cos φ + b * (b * Real.sin φ / R) * Real.sin φ
      = (a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2) / R := by ring
    _ = R ^ 2 / R := by rw [hR_sq]
    _ = R := by rw [sq, mul_div_cancel_left₀ _ hR_pos.ne']

/-- The planar support function `h_K(φ) = sSup { Re(z * exp (-I * φ)) | z ∈ K }` of `K : Set ℂ`
in direction `exp (I * φ)`. -/
def planarSupportFun (K : Set ℂ) (φ : ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ (z * Complex.exp (-Complex.I * φ)).re) '' K)

/-- Definitional expansion of `Complex.planarSupportFun`. -/
theorem planarSupportFun_def (K : Set ℂ) (φ : ℝ) :
    planarSupportFun K φ =
      sSup ((fun z : ℂ ↦ (z * Complex.exp (-Complex.I * φ)).re) '' K) := by rfl

/-- The planar support function of the empty set is `0`. -/
@[simp, grind =]
theorem planarSupportFun_empty (φ : ℝ) :
    planarSupportFun ∅ φ = 0 := by simp [planarSupportFun]

/-- The planar support function of `{z}` is `(z * exp (-I * φ)).re`. -/
@[simp, grind =]
theorem planarSupportFun_singleton (z : ℂ) (φ : ℝ) :
    planarSupportFun {z} φ = (z * Complex.exp (-Complex.I * φ)).re := by simp [planarSupportFun]

/-- On any nonempty compact subset `K : Set ℂ`, the supremum defining `Complex.planarSupportFun K φ`
is attained on `K`. -/
theorem isGreatest_planarSupportFun {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (φ : ℝ) :
    IsGreatest ((fun z : ℂ ↦ (z * Complex.exp (-Complex.I * φ)).re) '' K)
      (planarSupportFun K φ) := by
  have hcont : Continuous (fun z : ℂ ↦ (z * Complex.exp (-Complex.I * φ)).re) := by fun_prop
  exact (hK.image hcont).isGreatest_sSup (hne.image _)

/-- Pointwise upper bound by `Complex.planarSupportFun` on any bounded set `K : Set ℂ`. -/
theorem le_planarSupportFun {K : Set ℂ} (hK : Bornology.IsBounded K) {z : ℂ} (hz : z ∈ K)
    (φ : ℝ) :
    (z * Complex.exp (-Complex.I * φ)).re ≤ planarSupportFun K φ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK
  have hbdd : BddAbove ((fun w : ℂ ↦ (w * Complex.exp (-Complex.I * φ)).re) '' K) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw_norm : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
    have hexp_norm : ‖Complex.exp (-Complex.I * φ)‖ = 1 := by
      rw [show -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal]
    calc (w * Complex.exp (-Complex.I * φ)).re
        ≤ |(w * Complex.exp (-Complex.I * φ)).re| := le_abs_self _
      _ ≤ ‖w * Complex.exp (-Complex.I * φ)‖ := Complex.abs_re_le_norm _
      _ = ‖w‖ := by rw [norm_mul, hexp_norm, mul_one]
      _ ≤ R := hw_norm
  exact le_csSup hbdd (mem_image_of_mem _ hz)

/-- Passing to `convexHull ℝ K` leaves `Complex.planarSupportFun` unchanged. -/
theorem planarSupportFun_convexHull (K : Set ℂ) (φ : ℝ) :
    planarSupportFun (convexHull ℝ K) φ = planarSupportFun K φ := by
  let L : ℂ →ₗ[ℝ] ℝ := supportDirLM φ
  rw [planarSupportFun_def, planarSupportFun_def]
  change sSup (L '' convexHull ℝ K) = sSup (L '' K)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · by_cases hbdd : BddAbove (L '' K)
    · have hsub : convexHull ℝ K ⊆ {w : ℂ | L w ≤ sSup (L '' K)} := by
        refine convexHull_min (fun z hz ↦ le_csSup hbdd (mem_image_of_mem L hz)) ?_
        intro x hx y hy u v hu hv huv
        simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
        calc u * L x + v * L y
            ≤ u * sSup (L '' K) + v * sSup (L '' K) :=
              add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
          _ = sSup (L '' K) := by rw [← add_mul, huv, one_mul]
      have hbdd_conv : BddAbove (L '' convexHull ℝ K) :=
        ⟨sSup (L '' K), by rintro _ ⟨w, hw, rfl⟩; exact hsub hw⟩
      refine le_antisymm ?_
        (csSup_le_csSup hbdd_conv (hne.image L) (image_mono (subset_convexHull ℝ K)))
      exact csSup_le ((hne.mono (subset_convexHull ℝ K)).image L)
        (by rintro _ ⟨w, hw, rfl⟩; exact hsub hw)
    · have hnot_conv : ¬ BddAbove (L '' convexHull ℝ K) := fun hc ↦
        hbdd (hc.mono (image_mono (subset_convexHull ℝ K)))
      rw [Real.sSup_of_not_bddAbove hnot_conv, Real.sSup_of_not_bddAbove hbdd]

/-- Rotating `K : Set ℂ` by `exp (I * α)` shifts `Complex.planarSupportFun` by `-α`. -/
theorem planarSupportFun_image_exp_mul_I (K : Set ℂ) (α φ : ℝ) :
    planarSupportFun ((fun z : ℂ ↦ Complex.exp (Complex.I * α) * z) '' K) φ =
      planarSupportFun K (φ - α) := by
  rw [planarSupportFun_def, planarSupportFun_def, Set.image_image]
  congr 1
  ext y
  simp only [mem_image]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  have hexp : (Complex.exp (Complex.I * α) * z) * Complex.exp (-Complex.I * φ) =
      z * Complex.exp (-Complex.I * ((φ - α : ℝ) : ℂ)) := by
    rw [mul_comm (Complex.exp (Complex.I * α)) z, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hexp]

/-- Nonnegative real scaling covariance of `Complex.planarSupportFun`:
`planarSupportFun (r • K) φ = r * planarSupportFun K φ` for `0 ≤ r`. -/
theorem planarSupportFun_smul_of_nonneg (K : Set ℂ) {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    planarSupportFun (r • K) φ = r * planarSupportFun K φ := by
  let L : ℂ →ₗ[ℝ] ℝ := supportDirLM φ
  rw [planarSupportFun_def, planarSupportFun_def]
  change sSup (L '' (r • K)) = r * sSup (L '' K)
  have himg : L '' (r • K) = r • (L '' K) := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
      rw [L.map_smul, smul_eq_mul] at hy
      exact ⟨L z, ⟨z, hz, rfl⟩, hy⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
      refine ⟨r • z, ⟨z, hz, rfl⟩, ?_⟩
      rw [L.map_smul]
      exact hy
  rw [himg, Real.sSup_smul_of_nonneg hr, smul_eq_mul]

/-- Minkowski-sum additivity of `Complex.planarSupportFun` for nonempty compact subsets of `ℂ`. -/
theorem planarSupportFun_add_set {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hne₁ : K₁.Nonempty)
    (hK₂ : IsCompact K₂) (hne₂ : K₂.Nonempty) (φ : ℝ) :
    planarSupportFun (K₁ + K₂) φ = planarSupportFun K₁ φ + planarSupportFun K₂ φ := by
  obtain ⟨⟨z₁, hz₁, hz₁_eq⟩, hle₁⟩ := isGreatest_planarSupportFun hK₁ hne₁ φ
  obtain ⟨⟨z₂, hz₂, hz₂_eq⟩, hle₂⟩ := isGreatest_planarSupportFun hK₂ hne₂ φ
  have hgreat : IsGreatest ((fun z : ℂ ↦ (z * Complex.exp (-Complex.I * φ)).re) '' (K₁ + K₂))
      (planarSupportFun K₁ φ + planarSupportFun K₂ φ) := by
    refine ⟨⟨z₁ + z₂, Set.add_mem_add hz₁ hz₂, ?_⟩, ?_⟩
    · dsimp only at hz₁_eq hz₂_eq ⊢
      rw [add_mul, Complex.add_re, hz₁_eq, hz₂_eq]
    · rintro _ ⟨w, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩
      dsimp only
      rw [add_mul, Complex.add_re]
      exact add_le_add (hle₁ (mem_image_of_mem _ hx₁)) (hle₂ (mem_image_of_mem _ hx₂))
  exact hgreat.csSup_eq

/-- Hahn--Banach inclusion criterion via `Complex.planarSupportFun`: if `K₁` is compact, `K₂` is
nonempty, compact, and convex, and `planarSupportFun K₁ φ ≤ planarSupportFun K₂ φ` for all
`φ ∈ [0, 2π]`, then `K₁ ⊆ K₂`. -/
theorem subset_of_planarSupportFun_le {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hconv₂ : Convex ℝ K₂) (hne₂ : K₂.Nonempty)
    (hle : ∀ φ ∈ Set.Icc 0 (2 * Real.pi), planarSupportFun K₁ φ ≤ planarSupportFun K₂ φ) :
    K₁ ⊆ K₂ := by
  intro x hx₁
  by_contra hx₂
  obtain ⟨f, u, hfK₂, hux⟩ := geometric_hahn_banach_closed_point hconv₂ hK₂.isClosed hx₂
  let w : ℂ := (f 1 : ℂ) + Complex.I * (f Complex.I : ℂ)
  have hf_eval : ∀ z : ℂ, f z = z.re * f 1 + z.im * f Complex.I := fun z ↦ by
    conv_lhs => rw [← Complex.re_add_im z]
    have h1 : ((z.re : ℝ) : ℂ) = z.re • (1 : ℂ) := by simp [Complex.real_smul]
    have h2 : (z.im : ℂ) * Complex.I = z.im • Complex.I := by simp [Complex.real_smul]
    rw [h1, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hf1 : f 1 = 0 := by simpa [w] using congrArg Complex.re hw0
    have hfI : f Complex.I = 0 := by simpa [w] using congrArg Complex.im hw0
    obtain ⟨y₀, hy₀⟩ := hne₂
    have hy₀_lt := hfK₂ y₀ hy₀
    rw [hf_eval y₀, hf1, hfI] at hy₀_lt
    rw [hf_eval x, hf1, hfI] at hux
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hsq1 : (f 1 / ‖w‖) ^ 2 + (f Complex.I / ‖w‖) ^ 2 = 1 := by
    have hnorm_sq : ‖w‖ ^ 2 = f 1 ^ 2 + f Complex.I ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
        Complex.I_im, one_mul, zero_add]
      ring
    rw [div_pow, div_pow, ← add_div, ← hnorm_sq, div_self (pow_ne_zero 2 hw_pos.ne')]
  obtain ⟨φ, hφ, hcos, hsin⟩ := exists_mem_Icc_cos_sin_of_sq_add_sq hsq1
  have hw_re : f 1 = ‖w‖ * Real.cos φ := by rw [hcos, mul_div_cancel₀ _ hw_pos.ne']
  have hw_im : f Complex.I = ‖w‖ * Real.sin φ := by rw [hsin, mul_div_cancel₀ _ hw_pos.ne']
  have hf_dir : ∀ z : ℂ, f z = ‖w‖ * (z * Complex.exp (-Complex.I * φ)).re := fun z ↦ by
    rw [hf_eval z, hw_re, hw_im, supportDir_re_eq]; ring
  obtain ⟨⟨y_max, hy_max, hy_max_eq⟩, _⟩ := isGreatest_planarSupportFun hK₂ hne₂ φ
  have hK₂_lt : ‖w‖ * planarSupportFun K₂ φ < u := by
    rw [← hy_max_eq, ← hf_dir y_max]; exact hfK₂ y_max hy_max
  have hx_le : (x * Complex.exp (-Complex.I * φ)).re ≤ planarSupportFun K₁ φ :=
    le_planarSupportFun hK₁.isBounded hx₁ φ
  have hchain : ‖w‖ * (x * Complex.exp (-Complex.I * φ)).re ≤ ‖w‖ * planarSupportFun K₂ φ :=
    mul_le_mul_of_nonneg_left (hx_le.trans (hle φ hφ)) hw_pos.le
  rw [← hf_dir x] at hchain
  linarith

/-- Hahn--Banach uniqueness for `Complex.planarSupportFun`: two nonempty compact convex sets in `ℂ`
with equal support functions on `[0, 2π]` are equal. -/
theorem eq_of_planarSupportFun_eq {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hconv₁ : Convex ℝ K₁)
    (hne₁ : K₁.Nonempty) (hK₂ : IsCompact K₂) (hconv₂ : Convex ℝ K₂) (hne₂ : K₂.Nonempty)
    (heq : ∀ φ ∈ Set.Icc 0 (2 * Real.pi), planarSupportFun K₁ φ = planarSupportFun K₂ φ) :
    K₁ = K₂ :=
  Subset.antisymm
    (subset_of_planarSupportFun_le hK₁ hK₂ hconv₂ hne₂ fun φ hφ ↦ (heq φ hφ).le)
    (subset_of_planarSupportFun_le hK₂ hK₁ hconv₁ hne₁ fun φ hφ ↦ (heq φ hφ).ge)

/-- Support function of the axis-aligned centered ellipse `ellipseSet 0 1 a b` with strictly
positive semi-axes `0 < a` and `0 < b`:
`planarSupportFun (ellipseSet 0 1 a b) φ = √(a ^ 2 * cos² φ + b ^ 2 * sin² φ)`. -/
theorem planarSupportFun_ellipseSet_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    planarSupportFun (ellipseSet 0 1 a b) φ =
      √(a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2) := by
  rw [ellipseSet_def, planarSupportFun_convexHull]
  let R : ℝ := √(a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2)
  have hR_sq_pos : 0 < a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2 := by
    by_cases hcos : Real.cos φ = 0
    · have hsin_sq : Real.sin φ ^ 2 = 1 := by
        have h := Real.cos_sq_add_sin_sq φ; rw [hcos] at h; linarith
      rw [hcos, hsin_sq]; positivity
    · have h1 : 0 < a ^ 2 * Real.cos φ ^ 2 := mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hcos)
      have h2 : 0 ≤ b ^ 2 * Real.sin φ ^ 2 := by positivity
      linarith
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := exists_mem_Icc_ellipseCurve_support_eq_of_pos
    (Real.sqrt_pos.mpr hR_sq_pos) (Real.sq_sqrt hR_sq_pos.le)
  have hgreat : IsGreatest
      ((fun z : ℂ ↦ (z * Complex.exp (-Complex.I * φ)).re) '' ellipseBoundary 0 1 a b) R :=
    ⟨⟨ellipseCurve 0 1 a b t₀, ⟨t₀, ht₀, rfl⟩, ht₀_eq⟩,
      by rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩; exact ellipseCurve_support_le a b φ t⟩
  exact hgreat.csSup_eq

/-- Support function of `Complex.ellipseBoundary 0 1 a b` for arbitrary semi-axis parameters
`a, b : ℝ` (including `0 ≤ a`, `0 ≤ b` with possibly zero semi-axes):
`planarSupportFun (ellipseBoundary 0 1 a b) φ = √(a ^ 2 * cos² φ + b ^ 2 * sin² φ)`. -/
theorem planarSupportFun_ellipseBoundary (a b φ : ℝ) :
    planarSupportFun (ellipseBoundary 0 1 a b) φ =
      √(a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2) := by
  let R : ℝ := √(a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hatt : ∃ t₀ ∈ Set.Icc 0 (2 * Real.pi),
      (ellipseCurve 0 1 a b t₀ * Complex.exp (-Complex.I * φ)).re = R := by
    by_cases hR0 : R = 0
    · have hsum0 : a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2 = 0 := by
        rw [← hR_sq, hR0]; norm_num
      have hac : a * Real.cos φ = 0 := by
        nlinarith [sq_nonneg (a * Real.cos φ), sq_nonneg (b * Real.sin φ)]
      refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      rw [hR0, supportDir_re_eq]
      simp only [ellipseCurve_zero, zero_add, one_mul, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact hac
    · exact exists_mem_Icc_ellipseCurve_support_eq_of_pos
        (lt_of_le_of_ne hR_nonneg (Ne.symm hR0)) hR_sq
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := hatt
  have hgreat : IsGreatest
      ((fun z : ℂ ↦ (z * Complex.exp (-Complex.I * φ)).re) '' ellipseBoundary 0 1 a b) R :=
    ⟨⟨ellipseCurve 0 1 a b t₀, ⟨t₀, ht₀, rfl⟩, ht₀_eq⟩,
      by rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩; exact ellipseCurve_support_le a b φ t⟩
  exact hgreat.csSup_eq

/-- Support function of `Complex.ellipseSet 0 1 a b` for arbitrary `a, b : ℝ` (including `0 ≤ a`,
`0 ≤ b`): `planarSupportFun (ellipseSet 0 1 a b) φ = √(a ^ 2 * cos² φ + b ^ 2 * sin² φ)`. -/
theorem planarSupportFun_ellipseSet (a b φ : ℝ) :
    planarSupportFun (ellipseSet 0 1 a b) φ =
      √(a ^ 2 * Real.cos φ ^ 2 + b ^ 2 * Real.sin φ ^ 2) := by
  rw [ellipseSet_def, planarSupportFun_convexHull, planarSupportFun_ellipseBoundary]

/-- Support function of a rotated centered ellipse boundary
`ellipseBoundary 0 (exp (I * α)) a b`:
`planarSupportFun (ellipseBoundary 0 (exp (I * α)) a b) φ =
√(a ^ 2 * cos² (φ - α) + b ^ 2 * sin² (φ - α))`. -/
theorem planarSupportFun_ellipseBoundary_exp_I (α a b φ : ℝ) :
    planarSupportFun (ellipseBoundary 0 (Complex.exp (Complex.I * α)) a b) φ =
      √(a ^ 2 * Real.cos (φ - α) ^ 2 + b ^ 2 * Real.sin (φ - α) ^ 2) := by
  rw [ellipseBoundary_eq_image_zero_one]
  simp only [zero_add]
  rw [planarSupportFun_image_exp_mul_I, planarSupportFun_ellipseBoundary]

/-- Support function of a rotated centered solid ellipse `ellipseSet 0 (exp (I * α)) a b`:
`planarSupportFun (ellipseSet 0 (exp (I * α)) a b) φ =
√(a ^ 2 * cos² (φ - α) + b ^ 2 * sin² (φ - α))`. -/
theorem planarSupportFun_ellipseSet_exp_I (α a b φ : ℝ) :
    planarSupportFun (ellipseSet 0 (Complex.exp (Complex.I * α)) a b) φ =
      √(a ^ 2 * Real.cos (φ - α) ^ 2 + b ^ 2 * Real.sin (φ - α) ^ 2) := by
  rw [ellipseSet_def, planarSupportFun_convexHull, planarSupportFun_ellipseBoundary_exp_I]

end PlanarSupportFun

end Complex

end Papers.arxiv_2504_05481

end ComplexDecls

section MatrixDecls
open Matrix

namespace Papers.arxiv_2504_05481

namespace Matrix

/-! ### Specht's $2 \times 2$ and $3 \times 3$ Unitary-Orbit Criteria -/

section SpechtCriteria

/-- **Specht's $2 \times 2$ unitary-orbit criterion**: two $2 \times 2$ complex matrices `A` and
`B` are unitarily equivalent (`A ∈ B.unitaryOrbit`) if and only if they share the three traces
`tr(A) = tr(B)`, `tr(A^2) = tr(B^2)`, and `tr(A Aᴴ) = tr(B Bᴴ)`. -/
theorem mem_unitaryOrbit_fin_two_iff (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    A ∈ B.unitaryOrbit ↔
      A.trace = B.trace ∧ (A ^ 2).trace = (B ^ 2).trace ∧ (A * Aᴴ).trace = (B * Bᴴ).trace := by
  have hsymm : A ∈ B.unitaryOrbit ↔ B ∈ A.unitaryOrbit :=
    ⟨mem_unitaryOrbit_symm, mem_unitaryOrbit_symm⟩
  rw [hsymm, mem_unitaryOrbit_iff_conj, exists_mem_unitaryGroup_conj_eq_fin_two_iff,
    Matrix.trace_mul_comm Aᴴ A, Matrix.trace_mul_comm Bᴴ B]

/-- **Specht's $3 \times 3$ unitary-orbit criterion (Sibirskii's seven-trace theorem)**: two
$3 \times 3$ complex matrices `A` and `B` are unitarily equivalent (`A ∈ B.unitaryOrbit`) if and
only if they share the seven traces `tr(A)`, `tr(A^2)`, `tr(A Aᴴ)`, `tr(A^3)`, `tr(A^2 Aᴴ)`,
`tr(A^2 (Aᴴ)^2)`, and `tr(A^2 (Aᴴ)^2 A Aᴴ)`. -/
theorem mem_unitaryOrbit_fin_three_iff (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ B.unitaryOrbit ↔
      A.trace = B.trace ∧
      (A ^ 2).trace = (B ^ 2).trace ∧
      (A * Aᴴ).trace = (B * Bᴴ).trace ∧
      (A ^ 3).trace = (B ^ 3).trace ∧
      (A ^ 2 * Aᴴ).trace = (B ^ 2 * Bᴴ).trace ∧
      (A ^ 2 * (Aᴴ) ^ 2).trace = (B ^ 2 * (Bᴴ) ^ 2).trace ∧
      (A ^ 2 * (Aᴴ) ^ 2 * A * Aᴴ).trace = (B ^ 2 * (Bᴴ) ^ 2 * B * Bᴴ).trace := by
  rw [mem_unitaryOrbit_iff, exists_mem_unitaryGroup_conjTranspose_mul_mul_eq_fin_three_iff]

end SpechtCriteria

/-! ### Anti-Diagonal $2 \times 2$ Normal Forms and Traceless Phase Normalization -/

section PhaseNormalization

/-- The $2 \times 2$ anti-diagonal complex matrix with `(0, 1)`-entry `b`, `(1, 0)`-entry `c`, and
zeros on the main diagonal. -/
def offDiagTwo (b c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then b else if i = 1 ∧ j = 0 then c else 0

/-- Definitional expansion of `Matrix.offDiagTwo`. -/
theorem offDiagTwo_def (b c : ℂ) :
    offDiagTwo b c =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then b else if i = 1 ∧ j = 0 then c else 0 := by rfl

/-- `(0, 0)`-entry of `Matrix.offDiagTwo`. -/
@[simp, grind =]
theorem offDiagTwo_zero_zero (b c : ℂ) : offDiagTwo b c 0 0 = 0 := by rfl

/-- `(0, 1)`-entry of `Matrix.offDiagTwo`. -/
@[simp, grind =]
theorem offDiagTwo_zero_one (b c : ℂ) : offDiagTwo b c 0 1 = b := by rfl

/-- `(1, 0)`-entry of `Matrix.offDiagTwo`. -/
@[simp, grind =]
theorem offDiagTwo_one_zero (b c : ℂ) : offDiagTwo b c 1 0 = c := by rfl

/-- `(1, 1)`-entry of `Matrix.offDiagTwo`. -/
@[simp, grind =]
theorem offDiagTwo_one_one (b c : ℂ) : offDiagTwo b c 1 1 = 0 := by rfl

/-- `Matrix.offDiagTwo 0 0` is the zero matrix. -/
@[simp, grind =]
theorem offDiagTwo_zero : offDiagTwo 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Scalar multiplication on `Matrix.offDiagTwo`. -/
@[simp, grind =]
theorem smul_offDiagTwo (s b c : ℂ) :
    s • offDiagTwo b c = offDiagTwo (s * b) (s * c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [offDiagTwo]

/-- Negation of `Matrix.offDiagTwo`. -/
@[simp, grind =]
theorem neg_offDiagTwo (b c : ℂ) :
    -offDiagTwo b c = offDiagTwo (-b) (-c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [offDiagTwo]

/-- Conjugate transpose of `Matrix.offDiagTwo`. -/
@[simp, grind =]
theorem conjTranspose_offDiagTwo (b c : ℂ) :
    (offDiagTwo b c)ᴴ = offDiagTwo (conj c) (conj b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [offDiagTwo]

/-- Every `Matrix.offDiagTwo` has trace `0`. -/
@[simp, grind =]
theorem trace_offDiagTwo (b c : ℂ) :
    (offDiagTwo b c).trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `Matrix.offDiagTwo b c`: `-(b * c)`. -/
@[simp, grind =]
theorem det_offDiagTwo (b c : ℂ) :
    (offDiagTwo b c).det = -(b * c) := by simp [Matrix.det_fin_two]

/-- Trace of the square of `Matrix.offDiagTwo b c`: `2 * b * c`. -/
@[simp, grind =]
theorem trace_offDiagTwo_sq (b c : ℂ) :
    (offDiagTwo b c ^ 2).trace = 2 * b * c := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, sq, Matrix.mul_apply, Fin.isValue,
    offDiagTwo_zero_zero, offDiagTwo_zero_one, offDiagTwo_one_zero, offDiagTwo_one_one]
  ring

/-- Trace of `(offDiagTwo b c)ᴴ * offDiagTwo b c`: `‖b‖ ^ 2 + ‖c‖ ^ 2` in `ℂ`. -/
@[grind =]
theorem trace_conjTranspose_mul_offDiagTwo (b c : ℂ) :
    ((offDiagTwo b c)ᴴ * offDiagTwo b c).trace = ((‖b‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    conjTranspose_offDiagTwo, Fin.isValue, offDiagTwo_zero_zero, offDiagTwo_zero_one,
    offDiagTwo_one_zero, offDiagTwo_one_one, Complex.conj_mul']
  push_cast; ring

/-- Trace of `offDiagTwo b c * (offDiagTwo b c)ᴴ`: `‖b‖ ^ 2 + ‖c‖ ^ 2` in `ℂ`. -/
@[grind =]
theorem trace_offDiagTwo_mul_conjTranspose (b c : ℂ) :
    (offDiagTwo b c * (offDiagTwo b c)ᴴ).trace = ((‖b‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, trace_conjTranspose_mul_offDiagTwo]

/-- Squared Frobenius norm of `Matrix.offDiagTwo b c`: `‖b‖ ^ 2 + ‖c‖ ^ 2`. -/
@[simp, grind =]
theorem frobenius_norm_sq_offDiagTwo (b c : ℂ) :
    ‖offDiagTwo b c‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, offDiagTwo_zero_zero, offDiagTwo_zero_one, offDiagTwo_one_zero,
    offDiagTwo_one_one, map_zero, Complex.normSq_eq_norm_sq]
  ring

/-- Negating `Matrix.offDiagTwo b c` preserves its unitary orbit via conjugation by
`diag(1, -1)`. -/
theorem offDiagTwo_neg_mem_unitaryOrbit (b c : ℂ) :
    -offDiagTwo b c ∈ (offDiagTwo b c).unitaryOrbit := by
  rw [mem_unitaryOrbit_fin_two_iff]
  simp only [neg_offDiagTwo, trace_offDiagTwo, trace_offDiagTwo_sq,
    trace_offDiagTwo_mul_conjTranspose, norm_neg, and_true, true_and]
  ring

/-- For any traceless $2 \times 2$ complex matrix `X`, twice the modulus of its determinant is at
most its squared Frobenius norm: `2 * ‖X.det‖ ≤ ‖X‖ ^ 2`. -/
theorem two_mul_norm_det_le_frobenius_norm_sq_of_trace_eq_zero {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.trace = 0) :
    2 * ‖X.det‖ ≤ ‖X‖ ^ 2 := by
  have h11 : X 1 1 = -X 0 0 := by
    rw [Matrix.trace, Fin.sum_univ_two] at hX
    exact eq_neg_of_add_eq_zero_right hX
  have hdet : X.det = -(X 0 0 ^ 2 + X 0 1 * X 1 0) := by
    rw [Matrix.det_fin_two, h11]; ring
  have hfrob : ‖X‖ ^ 2 = 2 * ‖X 0 0‖ ^ 2 + ‖X 0 1‖ ^ 2 + ‖X 1 0‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, h11, Complex.normSq_eq_norm_sq, norm_neg]
    ring
  calc 2 * ‖X.det‖ = 2 * ‖X 0 0 ^ 2 + X 0 1 * X 1 0‖ := by rw [hdet, norm_neg]
    _ ≤ 2 * (‖X 0 0 ^ 2‖ + ‖X 0 1 * X 1 0‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two
    _ = 2 * ‖X 0 0‖ ^ 2 + 2 * ‖X 0 1‖ * ‖X 1 0‖ := by rw [norm_pow, norm_mul]; ring
    _ ≤ 2 * ‖X 0 0‖ ^ 2 + ‖X 0 1‖ ^ 2 + ‖X 1 0‖ ^ 2 := by
          nlinarith [sq_nonneg (‖X 0 1‖ - ‖X 1 0‖)]
    _ = ‖X‖ ^ 2 := hfrob.symm

/-- Phase-normalization angle `(π - arg(det(A - (tr(A) / 2) • I_2))) / 2` rotating the determinant
of the traceless part of a $2 \times 2$ complex matrix `A` onto the nonpositive real axis. -/
def tracelessPhaseAngle (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (Real.pi - (A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.arg) / 2

/-- Definitional expansion of `Matrix.tracelessPhaseAngle`. -/
theorem tracelessPhaseAngle_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tracelessPhaseAngle A =
      (Real.pi - (A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.arg) / 2 := by rfl

/-- Phase-normalized traceless $2 \times 2$ matrix
`exp (I * tracelessPhaseAngle A) • (A - (A.trace / 2) • 1)`. -/
def phaseNormalizedTwo (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Complex.I * tracelessPhaseAngle A) •
    (A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional expansion of `Matrix.phaseNormalizedTwo`. -/
theorem phaseNormalizedTwo_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseNormalizedTwo A =
      Complex.exp (Complex.I * tracelessPhaseAngle A) •
        (A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Reconstruction of `A` from `phaseNormalizedTwo A` and `A.trace / 2`. -/
theorem eq_exp_neg_smul_phaseNormalizedTwo_add (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = Complex.exp (-Complex.I * tracelessPhaseAngle A) • phaseNormalizedTwo A +
      (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [phaseNormalizedTwo_def, smul_smul, ← Complex.exp_add,
    show -Complex.I * (tracelessPhaseAngle A : ℂ) + Complex.I * (tracelessPhaseAngle A : ℂ) = 0 by
      ring,
    Complex.exp_zero, one_smul, sub_add_cancel]

/-- The phase-normalized matrix `phaseNormalizedTwo A` is traceless. -/
@[simp, grind =]
theorem trace_phaseNormalizedTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (phaseNormalizedTwo A).trace = 0 := by
  rw [phaseNormalizedTwo_def, trace_smul, trace_sub, trace_smul, trace_one, Fintype.card_fin]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  ring

/-- The determinant of `phaseNormalizedTwo A` equals `-‖det(A - (tr(A) / 2) • 1)‖` in `ℂ`. -/
theorem det_phaseNormalizedTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (phaseNormalizedTwo A).det =
      -((‖(A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ : ℝ) : ℂ) := by
  set B : Matrix (Fin 2) (Fin 2) ℂ := A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [phaseNormalizedTwo_def, det_smul, Fintype.card_fin]
  have hexp_sq : Complex.exp (Complex.I * tracelessPhaseAngle A) ^ 2 =
      -Complex.exp (-Complex.I * B.det.arg) := by
    rw [sq, ← Complex.exp_add, tracelessPhaseAngle_def]
    have hexp_arg : Complex.I * (((Real.pi - B.det.arg) / 2 : ℝ) : ℂ) +
        Complex.I * (((Real.pi - B.det.arg) / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + (-Complex.I * (B.det.arg : ℂ)) := by push_cast; ring
    rw [hexp_arg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have hpolar : B.det = (‖B.det‖ : ℂ) * Complex.exp (Complex.I * B.det.arg) := by
    have h := (Complex.norm_mul_exp_arg_mul_I B.det).symm
    rwa [mul_comm _ Complex.I] at h
  calc Complex.exp (Complex.I * tracelessPhaseAngle A) ^ 2 * B.det
      = -Complex.exp (-Complex.I * B.det.arg) *
          ((‖B.det‖ : ℂ) * Complex.exp (Complex.I * B.det.arg)) := by
        rw [hexp_sq]; exact congrArg _ hpolar
    _ = -(‖B.det‖ : ℂ) *
          (Complex.exp (-Complex.I * B.det.arg) * Complex.exp (Complex.I * B.det.arg)) := by ring
    _ = -((‖B.det‖ : ℝ) : ℂ) := by
        rw [← Complex.exp_add,
          show -Complex.I * (B.det.arg : ℂ) + Complex.I * (B.det.arg : ℂ) = 0 by ring,
          Complex.exp_zero, mul_one]

/-- The determinant of `phaseNormalizedTwo A` has zero imaginary part. -/
@[simp, grind =]
theorem det_phaseNormalizedTwo_im (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (phaseNormalizedTwo A).det.im = 0 := by
  rw [det_phaseNormalizedTwo]; simp

/-- Real part of `(phaseNormalizedTwo A).det`: `-‖det(A - (tr(A) / 2) • 1)‖`. -/
theorem det_phaseNormalizedTwo_re (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (phaseNormalizedTwo A).det.re =
      -‖(A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ := by
  rw [det_phaseNormalizedTwo]; simp

/-- The real part of `(phaseNormalizedTwo A).det` is nonpositive. -/
theorem det_phaseNormalizedTwo_re_nonpos (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (phaseNormalizedTwo A).det.re ≤ 0 := by
  rw [det_phaseNormalizedTwo_re]
  exact neg_nonpos.mpr (norm_nonneg _)

/-- Phase normalization preserves the Frobenius norm of `A - (tr(A) / 2) • 1`. -/
theorem frobenius_norm_phaseNormalizedTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖phaseNormalizedTwo A‖ = ‖A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
  rw [phaseNormalizedTwo_def, norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Canonical anti-diagonal unitary reduction of `phaseNormalizedTwo A`: there exist real entries
`0 ≤ c ≤ b` such that `offDiagTwo b c ∈ (phaseNormalizedTwo A).unitaryOrbit`, with semi-axis
combinations `(b + c) / 2 = √(‖A₀‖² / 4 - Re(det A₀) / 2)` and
`(b - c) / 2 = √(‖A₀‖² / 4 + Re(det A₀) / 2)`. -/
theorem phase_normalized_fin_two_spec (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ b c : ℝ,
      0 ≤ c ∧
      c ≤ b ∧
      offDiagTwo (b : ℂ) (c : ℂ) ∈ (phaseNormalizedTwo A).unitaryOrbit ∧
      (b + c) / 2 = √(‖phaseNormalizedTwo A‖ ^ 2 / 4 - (phaseNormalizedTwo A).det.re / 2) ∧
      (b - c) / 2 = √(‖phaseNormalizedTwo A‖ ^ 2 / 4 + (phaseNormalizedTwo A).det.re / 2) := by
  set A₀ := phaseNormalizedTwo A
  have htr : A₀.trace = 0 := trace_phaseNormalizedTwo A
  have him : A₀.det.im = 0 := det_phaseNormalizedTwo_im A
  have hdet_eq : A₀.det = (A₀.det.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hdet_le : A₀.det.re ≤ 0 := det_phaseNormalizedTwo_re_nonpos A
  have hdet_norm : ‖A₀.det‖ = -A₀.det.re := by
    have hnorm : ‖A₀.det‖ = ‖(A₀.det.re : ℂ)‖ := congrArg norm hdet_eq
    rw [hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hdet_le]
  have hbound : 2 * (-A₀.det.re) ≤ ‖A₀‖ ^ 2 := by
    rw [← hdet_norm]
    exact two_mul_norm_det_le_frobenius_norm_sq_of_trace_eq_zero htr
  have hplus_nonneg : 0 ≤ ‖A₀‖ ^ 2 / 4 + A₀.det.re / 2 := by linarith
  have hminus_ge : ‖A₀‖ ^ 2 / 4 + A₀.det.re / 2 ≤ ‖A₀‖ ^ 2 / 4 - A₀.det.re / 2 := by linarith
  have hminus_nonneg : 0 ≤ ‖A₀‖ ^ 2 / 4 - A₀.det.re / 2 := hplus_nonneg.trans hminus_ge
  let s : ℝ := √(‖A₀‖ ^ 2 / 4 - A₀.det.re / 2)
  let t : ℝ := √(‖A₀‖ ^ 2 / 4 + A₀.det.re / 2)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have hts_le : t ≤ s := Real.sqrt_le_sqrt hminus_ge
  have hs_sq : s ^ 2 = ‖A₀‖ ^ 2 / 4 - A₀.det.re / 2 := Real.sq_sqrt hminus_nonneg
  have ht_sq : t ^ 2 = ‖A₀‖ ^ 2 / 4 + A₀.det.re / 2 := Real.sq_sqrt hplus_nonneg
  refine ⟨s + t, s - t, sub_nonneg.mpr hts_le, by linarith, ?_, by ring, by ring⟩
  rw [mem_unitaryOrbit_fin_two_iff]
  refine ⟨(trace_offDiagTwo _ _).trans htr.symm, ?_, ?_⟩
  · rw [trace_offDiagTwo_sq]
    have hch : (A₀ ^ 2).trace = -2 * A₀.det := by
      have h11 : A₀ 1 1 = -A₀ 0 0 := by
        rw [Matrix.trace, Fin.sum_univ_two] at htr
        exact eq_neg_of_add_eq_zero_right htr
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, sq, Matrix.mul_apply,
        Matrix.det_fin_two, Fin.isValue, h11]
      ring
    have hprod : (s + t) * (s - t) = -A₀.det.re := by linear_combination hs_sq - ht_sq
    rw [hch, hdet_eq]
    have hcast : 2 * ((s + t : ℝ) : ℂ) * ((s - t : ℝ) : ℂ) =
        ((2 * ((s + t) * (s - t)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, hprod]
    push_cast; ring
  · rw [trace_offDiagTwo_mul_conjTranspose, Matrix.trace_mul_comm A₀ A₀ᴴ,
      ← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsum_sq : (s + t) ^ 2 + (s - t) ^ 2 = ‖A₀‖ ^ 2 := by
      linear_combination 2 * hs_sq + 2 * ht_sq
    rw [hsum_sq, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]

end PhaseNormalization

end Matrix

end Papers.arxiv_2504_05481

end MatrixDecls
