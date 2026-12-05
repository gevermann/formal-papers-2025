module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import PaperLib.Topology.Surface.KleinBottle.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Distance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Carlsson's High-Contrast Image Patches, Klein Bottle Descent, Bottleneck Metrics, and Yao Flow

This module formalizes §5.3.1 (`sec:carlsson_example`, `sec:high_contrast`), Appendix D.2
(`app:bottleneck_heatmap`), and Appendix E.1 (`sec:params_and_mods`, `eqn:modified_yao`) of
Robinett, Orecchia, and Riesenfeld (`arXiv:2501.12678v1`).

## Main declarations

* `Papers.«arxiv-2501.12678».carlssonPoly`, `Papers.«arxiv-2501.12678».carlssonPatch3x3`,
  `Papers.«arxiv-2501.12678».carlssonPatchVec9`,
  `Papers.«arxiv-2501.12678».carlssonPoly_klein_periodicity`: Carlsson's polynomial family
  $k_{\theta,\phi}$, discrete $3 \times 3$ image patches on $\{-1,0,1\}^2$ reshaped into
  $\mathbb{R}^9$, and Klein bottle periodicity $k_{\theta+\pi, -\phi} = k_{\theta,\phi}$.
* `Papers.«arxiv-2501.12678».carlssonPolyKlein`,
  `Papers.«arxiv-2501.12678».continuous_carlssonPolyKlein`: Canonical continuous descent of
  Carlsson's patch evaluation to `TauCeti.KleinBottle` via `TauCeti.MappingTorus.lift`.
* `Papers.«arxiv-2501.12678».carlssonPoly_zero_theta_not_monotoneOn_iff`,
  `Papers.«arxiv-2501.12678».IsConvexPatch`, `Papers.«arxiv-2501.12678».IsConcavePatch`,
  `Papers.«arxiv-2501.12678».strictConvexOn_carlssonPoly_zero_theta`,
  `Papers.«arxiv-2501.12678».strictConcaveOn_carlssonPoly_zero_theta`: Monotonicity and strict
  convexity/concavity classification of $k_{0,\phi}$.
* `Papers.«arxiv-2501.12678».aggregateBottleneckDist`,
  `Papers.«arxiv-2501.12678».aggregatePlanarBottleneckDist`,
  `Papers.«arxiv-2501.12678».aggregateBottleneckDist_triangle_of_metric`,
  `Papers.«arxiv-2501.12678».aggregateBijectionBottleneckDist`: Aggregate $H_0/H_1/H_2$ bottleneck
  distance (App. D.2), metric properties including triangle inequality, and bridges to
  `AlgebraicTopology.PlanarDiagramSpace` and `AlgebraicTopology.bijectionBottleneckDist`.
* `Papers.«arxiv-2501.12678».kernelWeightedMeanLog`,
  `Papers.«arxiv-2501.12678».modifiedYaoVelocity`,
  `Papers.«arxiv-2501.12678».dotProduct_modifiedYaoVelocity`: Kernel-weighted mean Riemannian
  logarithm and modified Yao principal flow ODE (`eqn:modified_yao`).

## Source correspondence

* §5.3.1 (`sec:carlsson_example`, `sec:high_contrast`, `ex_article.tex` lines 765–780):
  `carlssonPoly`, `carlssonPatch3x3`, `carlssonPatchVec9`, `carlssonPoly_klein_periodicity`,
  `carlssonPolyKlein`, `continuous_carlssonPolyKlein`, `carlssonPoly_zero_theta`,
  `carlssonPoly_zero_theta_not_monotoneOn_iff`, `IsConvexPatch`, `IsConcavePatch`,
  `strictConvexOn_carlssonPoly_zero_theta`, `strictConcaveOn_carlssonPoly_zero_theta`.
* Appendix D.2 (`app:bottleneck_heatmap`, `ex_supplement.tex` lines 354–356):
  `aggregateBottleneckDist`, `aggregateBottleneckDist_triangle_of_metric`,
  `aggregatePlanarBottleneckDist`, `aggregateBijectionBottleneckDist`.
* Appendix E.1 (`sec:params_and_mods`, `eqn:modified_yao`, `ex_supplement.tex` lines 400–404):
  `kernelWeightedMeanLog`, `modifiedYaoVelocity`, `modifiedYaoVelocity_eq_matrix`,
  `dotProduct_orthProj_modifiedYao`, `dotProduct_modifiedYaoVelocity`,
  `norm_sq_modifiedYaoVelocity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_12678

open Matrix

/-! ### 1. Carlsson's High-Contrast Image Patches and Descent to `TauCeti.KleinBottle` -/

/-- Carlsson's Klein-bottle polynomial parameterization of $3 \times 3$ high-contrast natural
image patches:
$k_{\theta,\phi}(x, y) = \cos\phi\,(x\cos\theta + y\sin\theta)^2 +
\sin\phi\,(x\cos\theta + y\sin\theta)$ (§5.3.1, `ex_article.tex` line 770). -/
noncomputable def carlssonPoly (θ φ x y : ℝ) : ℝ :=
  Real.cos φ * (x * Real.cos θ + y * Real.sin θ) ^ 2 +
    Real.sin φ * (x * Real.cos θ + y * Real.sin θ)

/-- Discrete $3 \times 3$ image patch obtained by restricting $k_{\theta,\phi}$ to
$\{-1, 0, 1\}^2$ (`ex_article.tex` lines 772–773; `ex_supplement.tex` line 346). -/
noncomputable def carlssonPatch3x3 (θ φ : ℝ) : Fin 3 × Fin 3 → ℝ :=
  fun p ↦ carlssonPoly θ φ ((p.1 : ℝ) - 1) ((p.2 : ℝ) - 1)

/-- Vectorized $3 \times 3$ image patch in $\mathbb{R}^9$ (`ex_supplement.tex` lines 346, 361). -/
noncomputable def carlssonPatchVec9 (θ φ : ℝ) : Fin 9 → ℝ :=
  carlssonPatch3x3 θ φ ∘ (finProdFinEquiv (m := 3) (n := 3)).symm

/-- Klein-bottle periodicity of Carlsson's parameterization:
$k_{\theta+\pi, -\phi}(x, y) = k_{\theta,\phi}(x, y)$ and
$k_{\theta, \phi+2\pi}(x, y) = k_{\theta,\phi}(x, y)$. -/
theorem carlssonPoly_klein_periodicity (θ φ x y : ℝ) :
    carlssonPoly (θ + Real.pi) (-φ) x y = carlssonPoly θ φ x y ∧
      carlssonPoly θ (φ + 2 * Real.pi) x y = carlssonPoly θ φ x y := by
  constructor
  · simp only [carlssonPoly, Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi]
    ring
  · simp only [carlssonPoly, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Cylinder representative of Carlsson's polynomial evaluation on `Circle × ℝ`, used to descend
to `TauCeti.KleinBottle`. -/
noncomputable def carlssonCylinderFun (x y : ℝ) : Circle × ℝ → ℝ :=
  fun p ↦
    let s := x * Real.cos (Real.pi * p.2) + y * Real.sin (Real.pi * p.2)
    (p.1 : ℂ).re * s ^ 2 + (p.1 : ℂ).im * s

private lemma carlssonCylinderFun_step (x y : ℝ) (z : Circle) (t : ℝ) :
    carlssonCylinderFun x y (TauCeti.circleInvHomeomorph z, t + 1) =
      carlssonCylinderFun x y (z, t) := by
  have hz : (TauCeti.circleInvHomeomorph z : ℂ) = starRingEnd ℂ (z : ℂ) := by
    rw [TauCeti.circleInvHomeomorph_apply, Circle.coe_inv_eq_conj]
  have hre : ((TauCeti.circleInvHomeomorph z : ℂ)).re = (z : ℂ).re := by rw [hz]; rfl
  have him : ((TauCeti.circleInvHomeomorph z : ℂ)).im = -(z : ℂ).im := by
    rw [hz, Complex.conj_im]
  have hs : x * Real.cos (Real.pi * (t + 1)) + y * Real.sin (Real.pi * (t + 1)) =
      -(x * Real.cos (Real.pi * t) + y * Real.sin (Real.pi * t)) := by
    rw [mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi]
    ring
  simp only [carlssonCylinderFun, hre, him, hs]
  ring

lemma carlssonCylinderFun_zpow (x y : ℝ) (n : ℤ) (z : Circle) (t : ℝ) :
    carlssonCylinderFun x y ((TauCeti.circleInvHomeomorph ^ n) z, t + n) =
      carlssonCylinderFun x y (z, t) := by
  induction n using Int.induction_on generalizing z t with
  | zero => simp
  | succ k ih =>
    have hpow : (TauCeti.circleInvHomeomorph ^ ((k : ℤ) + 1)) z =
        TauCeti.circleInvHomeomorph ((TauCeti.circleInvHomeomorph ^ (k : ℤ)) z) := by
      rw [add_comm (k : ℤ) 1, _root_.zpow_add, zpow_one]
      rfl
    have htime : t + (((k : ℤ) + 1 : ℤ) : ℝ) = (t + ((k : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [hpow, htime, carlssonCylinderFun_step, ih]
  | pred k ih =>
    have hpow : TauCeti.circleInvHomeomorph ((TauCeti.circleInvHomeomorph ^ (-(k : ℤ) - 1)) z) =
        (TauCeti.circleInvHomeomorph ^ (-(k : ℤ))) z := by
      have heq : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      calc
        TauCeti.circleInvHomeomorph ((TauCeti.circleInvHomeomorph ^ (-(k : ℤ) - 1)) z)
          = ((TauCeti.circleInvHomeomorph ^ (1 : ℤ)) *
              (TauCeti.circleInvHomeomorph ^ (-(k : ℤ) - 1))) z := rfl
        _ = (TauCeti.circleInvHomeomorph ^ (-(k : ℤ))) z := by
          rw [← _root_.zpow_add, add_comm (1 : ℤ), heq]
    have hstep := carlssonCylinderFun_step x y
      ((TauCeti.circleInvHomeomorph ^ (-(k : ℤ) - 1)) z) (t + ↑(-(k : ℤ) - 1))
    rw [hpow] at hstep
    have htime : t + ↑(-(k : ℤ) - 1) + 1 = t + ↑(-(k : ℤ)) := by push_cast; ring
    rw [htime] at hstep
    rw [← hstep, ih]

/-- Canonical descent of Carlsson's polynomial evaluation $k_{\theta,\phi}(x, y)$ to the topological
Klein bottle `TauCeti.KleinBottle` (`MappingTorus TauCeti.circleInvHomeomorph`). -/
noncomputable def carlssonPolyKlein (p : TauCeti.KleinBottle) (x y : ℝ) : ℝ :=
  TauCeti.MappingTorus.lift TauCeti.circleInvHomeomorph (carlssonCylinderFun x y)
    (carlssonCylinderFun_zpow x y) p

/-- For every $(x, y) \in \mathbb{R}^2$, `carlssonPolyKlein · x y` is continuous on
`TauCeti.KleinBottle`. -/
@[fun_prop]
theorem continuous_carlssonPolyKlein (x y : ℝ) :
    Continuous (fun p : TauCeti.KleinBottle ↦ carlssonPolyKlein p x y) := by
  change Continuous (TauCeti.MappingTorus.lift TauCeti.circleInvHomeomorph
    (carlssonCylinderFun x y) (carlssonCylinderFun_zpow x y))
  refine TauCeti.MappingTorus.continuous_lift TauCeti.circleInvHomeomorph
    (carlssonCylinderFun_zpow x y) ?_
  unfold carlssonCylinderFun
  have hc_re : Continuous (fun p : Circle × ℝ ↦ (p.1 : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  have hc_im : Continuous (fun p : Circle × ℝ ↦ (p.1 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  fun_prop

/-- Evaluating `carlssonPolyKlein` on `[Circle.exp φ, θ / π]_ι` recovers `carlssonPoly θ φ x y`. -/
theorem carlssonPolyKlein_mk_exp (θ φ x y : ℝ) :
    carlssonPolyKlein
      (TauCeti.MappingTorus.mk TauCeti.circleInvHomeomorph (Circle.exp φ) (θ / Real.pi)) x y =
      carlssonPoly θ φ x y := by
  rw [carlssonPolyKlein, TauCeti.MappingTorus.lift_mk]
  have hexp : (Circle.exp φ : ℂ) = Complex.cos φ + Complex.sin φ * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
  have hre : ((Circle.exp φ : ℂ)).re = Real.cos φ := by
    rw [hexp]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : ((Circle.exp φ : ℂ)).im = Real.sin φ := by
    rw [hexp]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hpi : Real.pi * (θ / Real.pi) = θ := mul_div_cancel₀ θ Real.pi_ne_zero
  simp only [carlssonCylinderFun, hre, him, hpi, carlssonPoly]

/-- Fixing $\theta = 0$ reduces `carlssonPoly 0 φ x y` to $x^2 \cos\phi + x \sin\phi$
(§5.3.1, `ex_article.tex` line 777). -/
@[simp, grind =]
lemma carlssonPoly_zero_theta (φ x y : ℝ) :
    carlssonPoly 0 φ x y = x ^ 2 * Real.cos φ + x * Real.sin φ := by
  simp [carlssonPoly, mul_comm]

/-- Difference factorization for $k_{0,\phi}(x, y)$ when $\cos\phi \neq 0$. -/
lemma carlssonPoly_zero_theta_sub (φ x₁ x₂ y : ℝ) (hcos : Real.cos φ ≠ 0) :
    carlssonPoly 0 φ x₂ y - carlssonPoly 0 φ x₁ y =
      Real.cos φ * (x₂ - x₁) * (x₁ + x₂ + Real.tan φ) := by
  simp only [carlssonPoly_zero_theta, Real.tan_eq_sin_div_cos]
  field_simp; ring

/-- **Monotonicity characterization of $k_{0,\phi}$ on $[-1, 1]$ (`\label{sec:high_contrast}`,
`ex_article.tex` lines 778–780)**:
for $\cos\phi \neq 0$, $x \mapsto k_{0,\phi}(x, y)$ is neither `MonotoneOn` nor `AntitoneOn` on
$[-1, 1]$ iff $-2 < \tan\phi < 2$. -/
theorem carlssonPoly_zero_theta_not_monotoneOn_iff (φ y : ℝ) (hcos : Real.cos φ ≠ 0) :
    (¬ MonotoneOn (fun x ↦ carlssonPoly 0 φ x y) (Set.Icc (-1 : ℝ) 1) ∧
      ¬ AntitoneOn (fun x ↦ carlssonPoly 0 φ x y) (Set.Icc (-1 : ℝ) 1)) ↔
      (-2 < Real.tan φ ∧ Real.tan φ < 2) := by
  constructor
  · rintro ⟨hnot_mono, hnot_anti⟩
    by_contra h_out
    rw [not_and_or, not_lt, not_lt] at h_out
    rcases h_out with hle | hge
    · rcases lt_or_gt_of_ne hcos with hcos_neg | hcos_pos
      · apply hnot_mono
        intro x₁ hx₁ x₂ hx₂ hx
        rw [← sub_nonneg, carlssonPoly_zero_theta_sub φ x₁ x₂ y hcos]
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hcos_neg) (sub_nonneg.mpr hx))
          (by linarith [hx₁.2, hx₂.2])
      · apply hnot_anti
        intro x₁ hx₁ x₂ hx₂ hx
        rw [← sub_nonpos, carlssonPoly_zero_theta_sub φ x₁ x₂ y hcos]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (le_of_lt hcos_pos) (sub_nonneg.mpr hx))
          (by linarith [hx₁.2, hx₂.2])
    · rcases lt_or_gt_of_ne hcos with hcos_neg | hcos_pos
      · apply hnot_anti
        intro x₁ hx₁ x₂ hx₂ hx
        rw [← sub_nonpos, carlssonPoly_zero_theta_sub φ x₁ x₂ y hcos]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hcos_neg) (sub_nonneg.mpr hx))
          (by linarith [hx₁.1, hx₂.1])
      · apply hnot_mono
        intro x₁ hx₁ x₂ hx₂ hx
        rw [← sub_nonneg, carlssonPoly_zero_theta_sub φ x₁ x₂ y hcos]
        exact mul_nonneg (mul_nonneg (le_of_lt hcos_pos) (sub_nonneg.mpr hx))
          (by linarith [hx₁.1, hx₂.1])
  · rintro ⟨hgt, hlt⟩
    let x₀ : ℝ := -Real.tan φ / 2
    have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    have hm1_mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by simp
    have hp1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by simp
    have hdiff1 : carlssonPoly 0 φ x₀ y - carlssonPoly 0 φ (-1) y =
        -Real.cos φ * (1 - Real.tan φ / 2) ^ 2 := by
      rw [carlssonPoly_zero_theta_sub φ (-1) x₀ y hcos]; dsimp [x₀]; ring
    have hdiff2 : carlssonPoly 0 φ 1 y - carlssonPoly 0 φ x₀ y =
        Real.cos φ * (1 + Real.tan φ / 2) ^ 2 := by
      rw [carlssonPoly_zero_theta_sub φ x₀ 1 y hcos]; dsimp [x₀]; ring
    have hsq1 : 0 < (1 - Real.tan φ / 2) ^ 2 := sq_pos_of_pos (by linarith)
    have hsq2 : 0 < (1 + Real.tan φ / 2) ^ 2 := sq_pos_of_pos (by linarith)
    constructor
    · intro hmono
      have hle1 : 0 ≤ carlssonPoly 0 φ x₀ y - carlssonPoly 0 φ (-1) y :=
        sub_nonneg.mpr (hmono hm1_mem hx₀_mem hx₀_mem.1)
      have hle2 : 0 ≤ carlssonPoly 0 φ 1 y - carlssonPoly 0 φ x₀ y :=
        sub_nonneg.mpr (hmono hx₀_mem hp1_mem hx₀_mem.2)
      rw [hdiff1] at hle1; rw [hdiff2] at hle2
      rcases lt_or_gt_of_ne hcos with hcos_neg | hcos_pos
      · linarith [mul_neg_of_neg_of_pos hcos_neg hsq2]
      · linarith [mul_pos hcos_pos hsq1]
    · intro hanti
      have hle1 : carlssonPoly 0 φ x₀ y - carlssonPoly 0 φ (-1) y ≤ 0 :=
        sub_nonpos.mpr (hanti hm1_mem hx₀_mem hx₀_mem.1)
      have hle2 : carlssonPoly 0 φ 1 y - carlssonPoly 0 φ x₀ y ≤ 0 :=
        sub_nonpos.mpr (hanti hx₀_mem hp1_mem hx₀_mem.2)
      rw [hdiff1] at hle1; rw [hdiff2] at hle2
      rcases lt_or_gt_of_ne hcos with hcos_neg | hcos_pos
      · linarith [mul_neg_of_neg_of_pos hcos_neg hsq1]
      · linarith [mul_pos hcos_pos hsq2]

/-- Convex image-patch class predicate: $-2 < \tan\phi < 2$ and $\cos\phi > 0$ (§5.3.1). -/
def IsConvexPatch (φ : ℝ) : Prop := -2 < Real.tan φ ∧ Real.tan φ < 2 ∧ 0 < Real.cos φ

/-- Concave image-patch class predicate: $-2 < \tan\phi < 2$ and $\cos\phi < 0$ (§5.3.1). -/
def IsConcavePatch (φ : ℝ) : Prop := -2 < Real.tan φ ∧ Real.tan φ < 2 ∧ Real.cos φ < 0

lemma isConvexPatch_iff (φ : ℝ) :
    IsConvexPatch φ ↔ -2 < Real.tan φ ∧ Real.tan φ < 2 ∧ 0 < Real.cos φ := by rfl

lemma isConcavePatch_iff (φ : ℝ) :
    IsConcavePatch φ ↔ -2 < Real.tan φ ∧ Real.tan φ < 2 ∧ Real.cos φ < 0 := by rfl

/-- Convex and concave patch classes are disjoint (`ex_article.tex` Fig. 4 caption). -/
theorem not_isConvexPatch_and_isConcavePatch (φ : ℝ) :
    ¬ (IsConvexPatch φ ∧ IsConcavePatch φ) := by
  rintro ⟨⟨_, _, hpos⟩, ⟨_, _, hneg⟩⟩
  exact not_lt_of_gt hpos hneg

/-- First derivative $\frac{\partial}{\partial x} k_{0,\phi}(x, y) = 2x\cos\phi + \sin\phi$. -/
lemma deriv_carlssonPoly_zero_theta (φ x y : ℝ) :
    deriv (fun t : ℝ ↦ carlssonPoly 0 φ t y) x = 2 * x * Real.cos φ + Real.sin φ := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.cos φ + t * Real.sin φ)
      (2 * x * Real.cos φ + Real.sin φ) x := by
    convert (((hasDerivAt_pow 2 x).mul_const (Real.cos φ)).add
      ((hasDerivAt_id x).mul_const (Real.sin φ))) using 1
    · ext t; simp
    · simp
  simpa only [carlssonPoly_zero_theta] using hd.deriv

/-- Second derivative $\frac{\partial^2}{\partial x^2} k_{0,\phi}(x, y) = 2\cos\phi$. -/
lemma deriv2_carlssonPoly_zero_theta (φ x y : ℝ) :
    deriv (deriv (fun t : ℝ ↦ carlssonPoly 0 φ t y)) x = 2 * Real.cos φ := by
  have hfun : deriv (fun t : ℝ ↦ carlssonPoly 0 φ t y) =
      fun t : ℝ ↦ t * (2 * Real.cos φ) + Real.sin φ := by
    ext t; rw [deriv_carlssonPoly_zero_theta]; ring
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ t * (2 * Real.cos φ) + Real.sin φ) (2 * Real.cos φ) x := by
    simpa using ((hasDerivAt_id x).mul_const (2 * Real.cos φ)).add_const (Real.sin φ)
  exact hd.deriv

/-- When $\cos\phi > 0$, $x \mapsto k_{0,\phi}(x, y)$ is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_carlssonPoly_zero_theta {φ : ℝ} (hcos : 0 < Real.cos φ) (y : ℝ) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ carlssonPoly 0 φ x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [carlssonPoly_zero_theta, smul_eq_mul]
  have hdiff : (a * (x₁ ^ 2 * Real.cos φ + x₁ * Real.sin φ) +
      b * (x₂ ^ 2 * Real.cos φ + x₂ * Real.sin φ)) -
      ((a * x₁ + b * x₂) ^ 2 * Real.cos φ + (a * x₁ + b * x₂) * Real.sin φ) =
      a * b * (x₁ - x₂) ^ 2 * Real.cos φ := by rw [show b = 1 - a by linarith]; ring
  have hpos : 0 < a * b * (x₁ - x₂) ^ 2 * Real.cos φ :=
    mul_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hcos
  linarith

/-- When $\cos\phi < 0$, $x \mapsto k_{0,\phi}(x, y)$ is strictly concave on $\mathbb{R}$. -/
theorem strictConcaveOn_carlssonPoly_zero_theta {φ : ℝ} (hcos : Real.cos φ < 0) (y : ℝ) :
    StrictConcaveOn ℝ Set.univ (fun x : ℝ ↦ carlssonPoly 0 φ x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [carlssonPoly_zero_theta, smul_eq_mul]
  have hdiff : ((a * x₁ + b * x₂) ^ 2 * Real.cos φ + (a * x₁ + b * x₂) * Real.sin φ) -
      (a * (x₁ ^ 2 * Real.cos φ + x₁ * Real.sin φ) +
        b * (x₂ ^ 2 * Real.cos φ + x₂ * Real.sin φ)) =
      a * b * (x₁ - x₂) ^ 2 * (-Real.cos φ) := by rw [show b = 1 - a by linarith]; ring
  have hpos : 0 < a * b * (x₁ - x₂) ^ 2 * (-Real.cos φ) :=
    mul_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (neg_pos.mpr hcos)
  linarith

/-! ### 2. Aggregate Bottleneck Distance and `PlanarDiagramSpace` Bridges (App. D.2) -/

/-- The aggregate bottleneck distance $\sqrt{\sum_{i=0}^2 d_{\mathrm{B}}^2(P_i, Q_i)}$ between two
persistence diagram triplets $P = (P_0, P_1, P_2)$ and $Q = (Q_0, Q_1, Q_2)$ corresponding to
$H_0, H_1, H_2$ features (Appendix D.2 `\label{app:bottleneck_heatmap}`). -/
noncomputable def aggregateBottleneckDist {D : Type*} (dB : D → D → ℝ) (P Q : D × D × D) : ℝ :=
  Real.sqrt (dB P.1 Q.1 ^ 2 + dB P.2.1 Q.2.1 ^ 2 + dB P.2.2 Q.2.2 ^ 2)

@[simp]
lemma aggregateBottleneckDist_nonneg {D : Type*} (dB : D → D → ℝ) (P Q : D × D × D) :
    0 ≤ aggregateBottleneckDist dB P Q := Real.sqrt_nonneg _

lemma aggregateBottleneckDist_self {D : Type*} {dB : D → D → ℝ}
    (hdB : ∀ x : D, dB x x = 0) (P : D × D × D) :
    aggregateBottleneckDist dB P P = 0 := by simp [aggregateBottleneckDist, hdB]

lemma aggregateBottleneckDist_symm {D : Type*} {dB : D → D → ℝ}
    (hdB : ∀ x y : D, dB x y = dB y x) (P Q : D × D × D) :
    aggregateBottleneckDist dB P Q = aggregateBottleneckDist dB Q P := by
  simp only [aggregateBottleneckDist, hdB]

lemma abs_fst_le_aggregateBottleneckDist {D : Type*} (dB : D → D → ℝ) (P Q : D × D × D) :
    |dB P.1 Q.1| ≤ aggregateBottleneckDist dB P Q := by
  rw [← Real.sqrt_sq_eq_abs, aggregateBottleneckDist]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (dB P.2.1 Q.2.1), sq_nonneg (dB P.2.2 Q.2.2)])

lemma abs_snd_fst_le_aggregateBottleneckDist {D : Type*} (dB : D → D → ℝ) (P Q : D × D × D) :
    |dB P.2.1 Q.2.1| ≤ aggregateBottleneckDist dB P Q := by
  rw [← Real.sqrt_sq_eq_abs, aggregateBottleneckDist]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (dB P.1 Q.1), sq_nonneg (dB P.2.2 Q.2.2)])

lemma abs_snd_snd_le_aggregateBottleneckDist {D : Type*} (dB : D → D → ℝ) (P Q : D × D × D) :
    |dB P.2.2 Q.2.2| ≤ aggregateBottleneckDist dB P Q := by
  rw [← Real.sqrt_sq_eq_abs, aggregateBottleneckDist]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (dB P.1 Q.1), sq_nonneg (dB P.2.1 Q.2.1)])

/-- Triangle inequality for `aggregateBottleneckDist` over any `PseudoMetricSpace` (and hence over
`AlgebraicTopology.PlanarDiagramSpace`). -/
theorem aggregateBottleneckDist_triangle_of_metric {D : Type*} [PseudoMetricSpace D]
    (P Q R : D × D × D) :
    aggregateBottleneckDist dist P R ≤
      aggregateBottleneckDist dist P Q + aggregateBottleneckDist dist Q R := by
  simp only [aggregateBottleneckDist]
  let a₁ := dist P.1 R.1
  let a₂ := dist P.2.1 R.2.1
  let a₃ := dist P.2.2 R.2.2
  let b₁ := dist P.1 Q.1
  let b₂ := dist P.2.1 Q.2.1
  let b₃ := dist P.2.2 Q.2.2
  let c₁ := dist Q.1 R.1
  let c₂ := dist Q.2.1 R.2.1
  let c₃ := dist Q.2.2 R.2.2
  have ha₁ : 0 ≤ a₁ := dist_nonneg
  have ha₂ : 0 ≤ a₂ := dist_nonneg
  have ha₃ : 0 ≤ a₃ := dist_nonneg
  have ht₁ : a₁ ≤ b₁ + c₁ := dist_triangle _ _ _
  have ht₂ : a₂ ≤ b₂ + c₂ := dist_triangle _ _ _
  have ht₃ : a₃ ≤ b₃ + c₃ := dist_triangle _ _ _
  set B := Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2)
  set C := Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2)
  have hB : B ^ 2 = b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 :=
    Real.sq_sqrt (by linarith [sq_nonneg b₁, sq_nonneg b₂, sq_nonneg b₃])
  have hC : C ^ 2 = c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 :=
    Real.sq_sqrt (by linarith [sq_nonneg c₁, sq_nonneg c₂, sq_nonneg c₃])
  have hCS : b₁ * c₁ + b₂ * c₂ + b₃ * c₃ ≤ B * C := by
    have hsq : (b₁ * c₁ + b₂ * c₂ + b₃ * c₃) ^ 2 ≤ (B * C) ^ 2 := by
      rw [mul_pow, hB, hC]
      nlinarith [sq_nonneg (b₁ * c₂ - b₂ * c₁), sq_nonneg (b₁ * c₃ - b₃ * c₁),
        sq_nonneg (b₂ * c₃ - b₃ * c₂)]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ha_sq : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ (b₁ + c₁) ^ 2 + (b₂ + c₂) ^ 2 + (b₃ + c₃) ^ 2 := by
    nlinarith
  have hRHS : (b₁ + c₁) ^ 2 + (b₂ + c₂) ^ 2 + (b₃ + c₃) ^ 2 ≤ (B + C) ^ 2 := by
    nlinarith [hB, hC, hCS]
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact ha_sq.trans hRHS

/-- Canonical bridge specializing `aggregateBottleneckDist` to the quotient persistence diagram
metric space `AlgebraicTopology.PlanarDiagramSpace`. -/
noncomputable def aggregatePlanarBottleneckDist
    (P Q : AlgebraicTopology.PlanarDiagramSpace × AlgebraicTopology.PlanarDiagramSpace ×
      AlgebraicTopology.PlanarDiagramSpace) : ℝ :=
  aggregateBottleneckDist dist P Q

lemma aggregatePlanarBottleneckDist_eq_zero_iff
    (P Q : AlgebraicTopology.PlanarDiagramSpace × AlgebraicTopology.PlanarDiagramSpace ×
      AlgebraicTopology.PlanarDiagramSpace) :
    aggregatePlanarBottleneckDist P Q = 0 ↔ P = Q := by
  rw [aggregatePlanarBottleneckDist, aggregateBottleneckDist]
  have hnn : 0 ≤ dist P.1 Q.1 ^ 2 + dist P.2.1 Q.2.1 ^ 2 + dist P.2.2 Q.2.2 ^ 2 := by positivity
  rw [Real.sqrt_eq_zero hnn]
  constructor
  · intro h
    have h1 : dist P.1 Q.1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (dist P.2.1 Q.2.1), sq_nonneg (dist P.2.2 Q.2.2)]
    have h2 : dist P.2.1 Q.2.1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (dist P.1 Q.1), sq_nonneg (dist P.2.2 Q.2.2)]
    have h3 : dist P.2.2 Q.2.2 ^ 2 = 0 := by
      nlinarith [sq_nonneg (dist P.1 Q.1), sq_nonneg (dist P.2.1 Q.2.1)]
    ext1
    · exact dist_eq_zero.mp (sq_eq_zero_iff.mp h1)
    · ext1
      · exact dist_eq_zero.mp (sq_eq_zero_iff.mp h2)
      · exact dist_eq_zero.mp (sq_eq_zero_iff.mp h3)
  · rintro rfl; simp

/-- Aggregate bijection bottleneck distance over equal-size diagram families using PaperLib's
`AlgebraicTopology.bijectionBottleneckDist`. -/
noncomputable def aggregateBijectionBottleneckDist {ι₀ ι₁ ι₂ α : Type*}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [PseudoMetricSpace α]
    (P Q : (ι₀ → α) × (ι₁ → α) × (ι₂ → α)) : ℝ :=
  Real.sqrt
    (AlgebraicTopology.bijectionBottleneckDist dist P.1 Q.1 ^ 2 +
      AlgebraicTopology.bijectionBottleneckDist dist P.2.1 Q.2.1 ^ 2 +
      AlgebraicTopology.bijectionBottleneckDist dist P.2.2 Q.2.2 ^ 2)

lemma aggregateBijectionBottleneckDist_self {ι₀ ι₁ ι₂ α : Type*}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [PseudoMetricSpace α]
    (P : (ι₀ → α) × (ι₁ → α) × (ι₂ → α)) :
    aggregateBijectionBottleneckDist P P = 0 := by
  simp [aggregateBijectionBottleneckDist,
    AlgebraicTopology.bijectionBottleneckDist_dist_self]

/-! ### 3. Kernel-Weighted Mean Logarithm and Modified Yao Principal Flow (App. E.1) -/

/-- Kernel-weighted mean Riemannian logarithm
$\frac{1}{\sum_i \kappa_h(x_i, \gamma)} \sum_i \kappa_h(x_i, \gamma) \log_\gamma(x_i)$ appearing in
the modified Yao principal flow (`\label{eqn:modified_yao}`, `ex_supplement.tex` line 402). -/
noncomputable def kernelWeightedMeanLog {N d : ℕ} (w : Fin N → ℝ)
    (logs : Fin N → Fin d → ℝ) : Fin d → ℝ :=
  (1 / ∑ i : Fin N, w i) • ∑ i : Fin N, w i • logs i

/-- When `w` is the $\{0, 1\}$-indicator of a neighborhood subset $S \subseteq \mathrm{Fin}\,N$,
`kernelWeightedMeanLog` equals $\frac{1}{|S|} \sum_{i \in S} \log_\gamma(x_i)$. -/
lemma kernelWeightedMeanLog_indicator {N d : ℕ} (S : Finset (Fin N))
    (logs : Fin N → Fin d → ℝ) :
    kernelWeightedMeanLog (fun i ↦ if i ∈ S then (1 : ℝ) else 0) logs =
      (1 / (S.card : ℝ)) • ∑ i ∈ S, logs i := by
  rw [kernelWeightedMeanLog]
  have hden : (∑ i : Fin N, if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by simp
  have hnum : (∑ i : Fin N, (if i ∈ S then (1 : ℝ) else 0) • logs i) = ∑ i ∈ S, logs i := by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hden, hnum]

/-- The modified Yao principal flow velocity
$\dot{\gamma} = W(\gamma) + \alpha(I - W(\gamma)W(\gamma)^\top)\vec{m}(\gamma)$
(Appendix E.1, Equation `\label{eqn:modified_yao}`, `ex_supplement.tex` line 402). -/
def modifiedYaoVelocity {d : ℕ} (W : Fin d → ℝ) (α : ℝ) (meanLog : Fin d → ℝ) : Fin d → ℝ :=
  W + α • (meanLog - (W ⬝ᵥ meanLog) • W)

/-- Matrix-projection equivalence: $(I - W W^\top)\vec{m} = \vec{m} - (W^\top \vec{m}) W$. -/
theorem modifiedYaoVelocity_eq_matrix {d : ℕ} (W : Fin d → ℝ) (α : ℝ) (meanLog : Fin d → ℝ) :
    modifiedYaoVelocity W α meanLog =
      W + α • (1 - Matrix.vecMulVec W W).mulVec meanLog := by
  ext i
  simp only [modifiedYaoVelocity, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- When $W^\top W = 1$, $(I - W W^\top)\vec{m}$ is orthogonal to $W$. -/
lemma dotProduct_orthProj_modifiedYao {d : ℕ} {W : Fin d → ℝ} (hW : W ⬝ᵥ W = 1)
    (meanLog : Fin d → ℝ) :
    W ⬝ᵥ (meanLog - (W ⬝ᵥ meanLog) • W) = 0 := by
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hW, mul_one, sub_self]

/-- When $W^\top W = 1$, $W^\top \dot{\gamma} = 1$. -/
@[simp]
theorem dotProduct_modifiedYaoVelocity {d : ℕ} {W : Fin d → ℝ} (hW : W ⬝ᵥ W = 1)
    (α : ℝ) (meanLog : Fin d → ℝ) :
    W ⬝ᵥ modifiedYaoVelocity W α meanLog = 1 := by
  rw [modifiedYaoVelocity, dotProduct_add, dotProduct_smul,
    dotProduct_orthProj_modifiedYao hW, smul_zero, add_zero, hW]

/-- Orthogonal Pythagorean decomposition of the squared norm of `modifiedYaoVelocity` when
$W^\top W = 1$. -/
theorem norm_sq_modifiedYaoVelocity {d : ℕ} {W : Fin d → ℝ} (hW : W ⬝ᵥ W = 1)
    (α : ℝ) (meanLog : Fin d → ℝ) :
    modifiedYaoVelocity W α meanLog ⬝ᵥ modifiedYaoVelocity W α meanLog =
      1 + α ^ 2 * ((meanLog - (W ⬝ᵥ meanLog) • W) ⬝ᵥ (meanLog - (W ⬝ᵥ meanLog) • W)) := by
  have horth1 : W ⬝ᵥ (meanLog - (W ⬝ᵥ meanLog) • W) = 0 :=
    dotProduct_orthProj_modifiedYao hW meanLog
  have horth2 : (meanLog - (W ⬝ᵥ meanLog) • W) ⬝ᵥ W = 0 := by rw [dotProduct_comm, horth1]
  simp only [modifiedYaoVelocity, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hW, horth1, horth2]
  ring

end Papers.arxiv_2501_12678
