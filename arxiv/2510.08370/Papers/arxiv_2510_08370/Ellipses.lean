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

public import Papers.arxiv_2510_08370.TangentGeometry
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.Convex.SmoothBody

import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Integrability of Outer Length Billiards on Ellipses and Polar Dual Radial Functions

This module formalizes Section 3 and Section 5 convex-geometric and ellipse results from
`arXiv:2510.08370`:

- `Papers.arxiv_2510_08370.confocalEllipseSet` and
  `Papers.arxiv_2510_08370.polarDualConfocalEllipseSet`: confocal ellipses
  $x^2 / (a^2 + \lambda) + y^2 / (b^2 + \lambda) = 1$ ($\lambda > 0$) and the polar dual
  ellipse $a^2 X^2 / (a^2 + \lambda)^2 + b^2 Y^2 / (b^2 + \lambda)^2 = 1$ of the base ellipse
  $x^2 / a^2 + y^2 / b^2 = 1$ with respect to the confocal ellipse.
- `Papers.arxiv_2510_08370.SupportOval.not_mem_ellipse_body_of_mem_confocalEllipseSet` and
  `Papers.arxiv_2510_08370.SupportOval.ellipse_auxCircle_formulas`: invariance of confocal
  ellipses under the outer length billiard reflection $F$ (`thm:int`) together with the exact
  formulas for the auxiliary circle radius $R_C = \lambda / p(\alpha')$ and center $C$ lying on
  the polar dual ellipse (`ex:ellipses`).
- `Papers.arxiv_2510_08370.confocalInvariantDensity` and
  `Papers.arxiv_2510_08370.tendsto_confocalInvariantDensity_atTop`: the Bertrand–Avksentiev
  invariant measure density $ds / G(x, y)$ on confocal ellipses and its rescaled
  $\lambda \to \infty$ limit
  $d\alpha / \sqrt{b^2 \cos^2\alpha + a^2 \sin^2\alpha} = 2\,d\alpha / w_{E_1}(\alpha)$
  (Section 3 Remark (4)).
- `Papers.arxiv_2510_08370.SupportOval.radialFun_polarBody_planarUnitVec` and
  `Papers.arxiv_2510_08370.SupportOval.radialFun_polarBody_minkowskiSymmetral`: radial functions
  $r_{\gamma^*}(\alpha) = 1 / p(\alpha)$ (`lm:par`) and
  $r_{(\gamma \ominus \gamma)^*}(\alpha) = 1 / w(\alpha)$ (`cor:dsymm`) of polar duals via
  `ConvexBody.polarBody` and `Convex.radialFun`.

## Main declarations

- `Papers.arxiv_2510_08370.confocalEllipseSet`: confocal ellipse curve in $\mathbb{R}^2$.
- `Papers.arxiv_2510_08370.polarDualConfocalEllipseSet`: polar dual ellipse locus of auxiliary
  circle centers.
- `Papers.arxiv_2510_08370.SupportOval.ellipse_auxCircle_formulas`: invariance of confocal
  ellipses under $F$ and exact auxiliary circle radius/center formulas.
- `Papers.arxiv_2510_08370.tendsto_confocalInvariantDensity_atTop`: $\lambda \to \infty$ limit of
  the rescaled invariant measure density on confocal ellipses.
- `Papers.arxiv_2510_08370.SupportOval.radialFun_polarBody_planarUnitVec`: radial function of the
  polar dual body.
- `Papers.arxiv_2510_08370.SupportOval.radialFun_polarBody_minkowskiSymmetral`: radial function
  of the polar dual of the Minkowski symmetral.

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 3 lines 322–394,
  Section 5 lines 1057–1182).

## Formalization Notes

- Section 3 line 384 writes $w_{E_1}(\alpha)$ for the strip width between support lines parallel to
  $(\cos\alpha, \sin\alpha)$ (`SupportOval.stripWidth`), whereas Section 5 line 1090 writes
  $w(\alpha) = p(\alpha) + p(\alpha + \pi)$ (`SupportOval.normalWidth`).
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

/-! ### Confocal Ellipses and Polar Dual Center Locus -/

/-- Confocal ellipse $x^2 / (a^2 + \lambda) + y^2 / (b^2 + \lambda) = 1$ ($\lambda > 0$) confocal
with the base ellipse $x^2 / a^2 + y^2 / b^2 = 1$. -/
def confocalEllipseSet (a b lam : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ^ 2 / (a ^ 2 + lam) + x 1 ^ 2 / (b ^ 2 + lam) = 1}

/-- Definitional unfolding of `confocalEllipseSet`. -/
theorem confocalEllipseSet_def (a b lam : ℝ) :
    confocalEllipseSet a b lam =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 / (a ^ 2 + lam) + x 1 ^ 2 / (b ^ 2 + lam) = 1} :=
  (rfl)

/-- Membership criterion for `confocalEllipseSet`. -/
@[simp]
theorem mem_confocalEllipseSet {a b lam : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ confocalEllipseSet a b lam ↔
      x 0 ^ 2 / (a ^ 2 + lam) + x 1 ^ 2 / (b ^ 2 + lam) = 1 :=
  Iff.rfl

/-- Polar dual of the base ellipse $x^2 / a^2 + y^2 / b^2 = 1$ with respect to the confocal
ellipse $x^2 / (a^2 + \lambda) + y^2 / (b^2 + \lambda) = 1$, given by
$a^2 X^2 / (a^2 + \lambda)^2 + b^2 Y^2 / (b^2 + \lambda)^2 = 1$. -/
def polarDualConfocalEllipseSet (a b lam : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | a ^ 2 * y 0 ^ 2 / (a ^ 2 + lam) ^ 2 + b ^ 2 * y 1 ^ 2 / (b ^ 2 + lam) ^ 2 = 1}

/-- Definitional unfolding of `polarDualConfocalEllipseSet`. -/
theorem polarDualConfocalEllipseSet_def (a b lam : ℝ) :
    polarDualConfocalEllipseSet a b lam =
      {y : EuclideanSpace ℝ (Fin 2) |
        a ^ 2 * y 0 ^ 2 / (a ^ 2 + lam) ^ 2 + b ^ 2 * y 1 ^ 2 / (b ^ 2 + lam) ^ 2 = 1} :=
  (rfl)

/-- Membership criterion for `polarDualConfocalEllipseSet`. -/
@[simp]
theorem mem_polarDualConfocalEllipseSet {a b lam : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ polarDualConfocalEllipseSet a b lam ↔
      a ^ 2 * y 0 ^ 2 / (a ^ 2 + lam) ^ 2 + b ^ 2 * y 1 ^ 2 / (b ^ 2 + lam) ^ 2 = 1 :=
  Iff.rfl

namespace SupportOval

/-! ### Private Algebraic Identities for Confocal Ellipses -/

private lemma exists_cos_sin_of_sq_add_sq_eq_one {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = u ∧ Real.sin θ = v := by
  have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v, sq_nonneg (u + 1)]
  have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v, sq_nonneg (u - 1)]
  have hsq : Real.sqrt (1 - u ^ 2) = |v| := by
    have h1 : 1 - u ^ 2 = v ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 v with hv | hv
  · refine ⟨Real.arccos u, Real.cos_arccos hu1 hu2, ?_⟩
    rw [Real.sin_arccos, hsq, abs_of_nonneg hv]
  · refine ⟨-Real.arccos u, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hu1 hu2]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg hv, neg_neg]

private lemma deriv_ellipse_support {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    deriv (SupportOval.ellipse a b ha hb).support θ =
      (b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ /
        (SupportOval.ellipse a b ha hb).support θ := by
  set q : ℝ → ℝ := fun t ↦ a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2
  have hq_pos : 0 < q θ := by
    have hp := (ellipse a b ha hb).support_pos θ
    rw [ellipse_support] at hp
    exact Real.sqrt_pos.mp hp
  have hq_deriv : HasDerivAt q (2 * (b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ) θ := by
    have hc := ((Real.hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)
    have hs := ((Real.hasDerivAt_sin θ).pow 2).const_mul (b ^ 2)
    convert hc.add hs using 1
    ring
  have hp_deriv :
      HasDerivAt (fun t ↦ Real.sqrt (q t))
        ((2 * (b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ) / (2 * Real.sqrt (q θ))) θ :=
    hq_deriv.sqrt hq_pos.ne'
  have hfun : (ellipse a b ha hb).support = fun t ↦ Real.sqrt (q t) :=
    funext fun t ↦ ellipse_support a b ha hb t
  rw [hfun, hp_deriv.deriv]
  dsimp only [q]
  have hp_ne : Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hq_pos).ne'
  field_simp [hp_ne]

private lemma ellipse_support_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    (SupportOval.ellipse a b ha hb).support θ ^ 2 =
      a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
  rw [ellipse_support]
  exact Real.sq_sqrt (by positivity)

private lemma ellipse_supportCurve_coords {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α' : ℝ) :
    let γ := SupportOval.ellipse a b ha hb
    let p := γ.support α'
    planarSupportCurve γ.support α' 0 = a ^ 2 * Real.cos α' / p ∧
    planarSupportCurve γ.support α' 1 = b ^ 2 * Real.sin α' / p := by
  intro γ p
  have hp_pos : 0 < p := γ.support_pos α'
  have hp_sq : p ^ 2 = a ^ 2 * Real.cos α' ^ 2 + b ^ 2 * Real.sin α' ^ 2 :=
    ellipse_support_sq ha hb α'
  have hd : deriv γ.support α' = (b ^ 2 - a ^ 2) * Real.sin α' * Real.cos α' / p :=
    deriv_ellipse_support ha hb α'
  have htrig := Real.cos_sq_add_sin_sq α'
  refine ⟨?_, ?_⟩
  · rw [planarSupportCurve_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_zero_coord,
      planarTangentVec_zero_coord, hd]
    field_simp [hp_pos.ne']
    linear_combination (a ^ 2 * Real.cos α') * htrig + Real.cos α' * hp_sq
  · rw [planarSupportCurve_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_one_coord,
      planarTangentVec_one_coord, hd]
    field_simp [hp_pos.ne']
    linear_combination (b ^ 2 * Real.sin α') * htrig + Real.sin α' * hp_sq

private lemma ellipse_ray_mem_confocal_iff {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam)
    (α' t : ℝ) :
    let γ := SupportOval.ellipse a b ha hb
    let p := γ.support α'
    let q := (b ^ 2 - a ^ 2) * Real.sin α' * Real.cos α' / p
    let Z := planarSupportCurve γ.support α' + t • planarTangentVec α'
    Z ∈ confocalEllipseSet a b lam ↔
      (p ^ 2 + lam) * t ^ 2 + 2 * lam * q * t - lam * (a ^ 2 * b ^ 2 / p ^ 2 + lam) = 0 := by
  intro γ p q Z
  have hp_pos : 0 < p := γ.support_pos α'
  have hp_sq : p ^ 2 = a ^ 2 * Real.cos α' ^ 2 + b ^ 2 * Real.sin α' ^ 2 :=
    ellipse_support_sq ha hb α'
  have hsin2 : Real.sin α' ^ 2 = 1 - Real.cos α' ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq α']
  obtain ⟨hx0, hx1⟩ := ellipse_supportCurve_coords ha hb α'
  have hZ0 : Z 0 = (a ^ 2 * Real.cos α' - p * t * Real.sin α') / p := by
    dsimp only [Z]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarTangentVec_zero_coord]
    dsimp only [p, γ] at hx0 ⊢
    rw [hx0, sub_div, mul_assoc ((ellipse a b ha hb).support α'),
      mul_div_cancel_left₀ _ ((ellipse a b ha hb).support_pos α').ne']
    ring
  have hZ1 : Z 1 = (b ^ 2 * Real.sin α' + p * t * Real.cos α') / p := by
    dsimp only [Z]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarTangentVec_one_coord]
    dsimp only [p, γ] at hx1 ⊢
    rw [hx1, add_div, mul_assoc ((ellipse a b ha hb).support α'),
      mul_div_cancel_left₀ _ ((ellipse a b ha hb).support_pos α').ne']
  have ha2 : 0 < a ^ 2 + lam := by positivity
  have hb2 : 0 < b ^ 2 + lam := by positivity
  have hpoly :
      p ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam) *
        (Z 0 ^ 2 / (a ^ 2 + lam) + Z 1 ^ 2 / (b ^ 2 + lam) - 1) =
      p ^ 2 * ((p ^ 2 + lam) * t ^ 2 + 2 * lam * q * t -
        lam * (a ^ 2 * b ^ 2 / p ^ 2 + lam)) := by
    rw [hZ0, hZ1]
    dsimp only [q]
    field_simp [hp_pos.ne', ha2.ne', hb2.ne']
    ring_nf
    have hp4 : p ^ 4 = (p ^ 2) ^ 2 := by ring
    rw [hp4, hp_sq, hsin2]
    ring
  rw [mem_confocalEllipseSet]
  have hfac_ne : p ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam) ≠ 0 := by positivity
  have hp2_ne : p ^ 2 ≠ 0 := by positivity
  constructor
  · intro hZ
    have h0 : Z 0 ^ 2 / (a ^ 2 + lam) + Z 1 ^ 2 / (b ^ 2 + lam) - 1 = 0 := sub_eq_zero.mpr hZ
    rw [h0, mul_zero] at hpoly
    exact mul_left_cancel₀ hp2_ne (hpoly.symm.trans (mul_zero (p ^ 2)).symm)
  · intro hq_eq
    rw [hq_eq, mul_zero] at hpoly
    have h0 : Z 0 ^ 2 / (a ^ 2 + lam) + Z 1 ^ 2 / (b ^ 2 + lam) - 1 = 0 :=
      mul_left_cancel₀ hfac_ne
        (hpoly.trans (mul_zero (p ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam))).symm)
    exact sub_eq_zero.mp h0

private lemma ellipse_support_sq_sub_proj_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α' θ : ℝ) :
    let γ := SupportOval.ellipse a b ha hb
    let p := γ.support α'
    let q := (b ^ 2 - a ^ 2) * Real.sin α' * Real.cos α' / p
    let D := θ - α'
    γ.support θ ^ 2 - (p * Real.cos D + q * Real.sin D) ^ 2 =
      (a ^ 2 * b ^ 2 / p ^ 2) * Real.sin D ^ 2 := by
  intro γ p q D
  have hp_pos : 0 < p := γ.support_pos α'
  have hp_sq : p ^ 2 = a ^ 2 * Real.cos α' ^ 2 + b ^ 2 * Real.sin α' ^ 2 :=
    ellipse_support_sq ha hb α'
  have hsin2 : Real.sin α' ^ 2 = 1 - Real.cos α' ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq α']
  have hθ_sq : γ.support θ ^ 2 = a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 :=
    ellipse_support_sq ha hb θ
  have hθ_eq : θ = α' + D := by dsimp only [D]; ring
  have hcos_θ : Real.cos θ = Real.cos α' * Real.cos D - Real.sin α' * Real.sin D := by
    rw [hθ_eq, Real.cos_add]
  have hsin_θ : Real.sin θ = Real.sin α' * Real.cos D + Real.cos α' * Real.sin D := by
    rw [hθ_eq, Real.sin_add]
  have hp2_ne : p ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hp2_ne
  rw [hθ_sq, hcos_θ, hsin_θ]
  dsimp only [q]
  field_simp [hp_pos.ne']
  ring_nf
  have hp4 : p ^ 4 = (p ^ 2) ^ 2 := by ring
  rw [hp4, hp_sq, hsin2]
  ring

private lemma ellipse_chord_factor_identity {a b lam p q t D : ℝ} (hp : 0 < p) :
    let R := lam / p
    lam * ((a ^ 2 * b ^ 2 / p ^ 2) * Real.sin D -
      (2 * p * Real.cos D + 2 * q * Real.sin D + t * Real.sin D) * t) +
    Real.sin D * ((p ^ 2 + lam) * t ^ 2 + 2 * lam * q * t -
      lam * (a ^ 2 * b ^ 2 / p ^ 2 + lam)) =
    -p ^ 2 * (2 * (R * Real.cos (D / 2) - t * Real.sin (D / 2)) *
      (R * Real.sin (D / 2) + t * Real.cos (D / 2))) := by
  intro R
  have hsinD : Real.sin D = 2 * Real.sin (D / 2) * Real.cos (D / 2) := by
    have : D = 2 * (D / 2) := by ring
    conv_lhs => rw [this]
    exact Real.sin_two_mul (D / 2)
  have hcosD : Real.cos D = Real.cos (D / 2) ^ 2 - Real.sin (D / 2) ^ 2 := by
    have : D = 2 * (D / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.cos_two_mul]
    have hpyth := Real.sin_sq_add_cos_sq (D / 2)
    linarith
  dsimp only [R]
  rw [hsinD, hcosD]
  field_simp [hp.ne']
  ring

/-! ### Confocal Ellipse Exteriority, Auxiliary Circle Formulas, and Invariance -/

/-- Every point $A$ on a confocal ellipse $x^2 / (a^2 + \lambda) + y^2 / (b^2 + \lambda) = 1$
($\lambda > 0$) lies strictly outside the base ellipse body
`planarSupportBody (SupportOval.ellipse a b ha hb).support _`. -/
theorem not_mem_ellipse_body_of_mem_confocalEllipseSet {a b lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ confocalEllipseSet a b lam) :
    A ∉ planarSupportBody (SupportOval.ellipse a b ha hb).support
      (SupportOval.ellipse a b ha hb).isPlanarSupportFun := by
  rw [mem_confocalEllipseSet] at hA
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have halam : 0 < a ^ 2 + lam := by positivity
  have hblam : 0 < b ^ 2 + lam := by positivity
  have hQ_gt_one : 1 < A 0 ^ 2 / a ^ 2 + A 1 ^ 2 / b ^ 2 := by
    have hdiff :
        (A 0 ^ 2 / a ^ 2 + A 1 ^ 2 / b ^ 2) -
          (A 0 ^ 2 / (a ^ 2 + lam) + A 1 ^ 2 / (b ^ 2 + lam)) =
        lam * (A 0 ^ 2 / (a ^ 2 * (a ^ 2 + lam)) + A 1 ^ 2 / (b ^ 2 * (b ^ 2 + lam))) := by
      field_simp [ha2.ne', hb2.ne', halam.ne', hblam.ne']
      ring
    have hne0 : A 0 ^ 2 ≠ 0 ∨ A 1 ^ 2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rw [hboth.1, hboth.2] at hA
      norm_num at hA
    have hsum_pos :
        0 < A 0 ^ 2 / (a ^ 2 * (a ^ 2 + lam)) + A 1 ^ 2 / (b ^ 2 * (b ^ 2 + lam)) := by
      rcases hne0 with h0 | h1
      · have h0_pos : 0 < A 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
        exact add_pos_of_pos_of_nonneg (div_pos h0_pos (mul_pos ha2 halam))
          (div_nonneg (sq_nonneg _) (mul_pos hb2 hblam).le)
      · have h1_pos : 0 < A 1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h1)
        exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (mul_pos ha2 halam).le)
          (div_pos h1_pos (mul_pos hb2 hblam))
    have hpos_diff : 0 < lam * (A 0 ^ 2 / (a ^ 2 * (a ^ 2 + lam)) +
        A 1 ^ 2 / (b ^ 2 * (b ^ 2 + lam))) := mul_pos hlam hsum_pos
    linarith
  set Q := A 0 ^ 2 / a ^ 2 + A 1 ^ 2 / b ^ 2
  set s := Real.sqrt ((A 0 / a ^ 2) ^ 2 + (A 1 / b ^ 2) ^ 2)
  have hs_sq : s ^ 2 = (A 0 / a ^ 2) ^ 2 + (A 1 / b ^ 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := by
    refine Real.sqrt_pos.mpr ?_
    have hpos_term : 0 < (A 0 ^ 2 / a ^ 2) / a ^ 2 + (A 1 ^ 2 / b ^ 2) / b ^ 2 := by
      rcases le_or_gt (A 0 ^ 2 / a ^ 2) (A 1 ^ 2 / b ^ 2) with hle | hgt
      · have h1 : 0 < A 1 ^ 2 / b ^ 2 := by dsimp only [Q] at hQ_gt_one; linarith
        have h00 : 0 ≤ (A 0 ^ 2 / a ^ 2) / a ^ 2 :=
          div_nonneg (div_nonneg (sq_nonneg _) ha2.le) ha2.le
        have h11 : 0 < (A 1 ^ 2 / b ^ 2) / b ^ 2 := div_pos h1 hb2
        linarith
      · have h0 : 0 < A 0 ^ 2 / a ^ 2 := by dsimp only [Q] at hQ_gt_one; linarith
        have h00 : 0 < (A 0 ^ 2 / a ^ 2) / a ^ 2 := div_pos h0 ha2
        have h11 : 0 ≤ (A 1 ^ 2 / b ^ 2) / b ^ 2 :=
          div_nonneg (div_nonneg (sq_nonneg _) hb2.le) hb2.le
        linarith
    calc 0 < (A 0 ^ 2 / a ^ 2) / a ^ 2 + (A 1 ^ 2 / b ^ 2) / b ^ 2 := hpos_term
      _ = (A 0 / a ^ 2) ^ 2 + (A 1 / b ^ 2) ^ 2 := by ring
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one (u := (A 0 / a ^ 2) / s)
    (v := (A 1 / b ^ 2) / s) (by
      rw [div_pow ((A 0 / a ^ 2)) s, div_pow ((A 1 / b ^ 2)) s, ← add_div, ← hs_sq,
        div_self (sq_pos_of_pos hs_pos).ne'])
  intro hmem
  rw [mem_planarSupportBody] at hmem
  have hle := hmem θ
  rw [ellipse_support] at hle
  have hinner_eq : inner ℝ A (planarUnitVec θ) = Q / s := by
    have hdot : inner ℝ A (planarUnitVec θ) =
        A 0 * planarUnitVec θ 0 + A 1 * planarUnitVec θ 1 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, mul_comm]
    rw [hdot, planarUnitVec_zero_coord, planarUnitVec_one_coord, hcos, hsin]
    dsimp only [Q]
    field_simp [hs_pos.ne', ha2.ne', hb2.ne']
  have hsupp_sq :
      a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 = Q / s ^ 2 := by
    rw [hcos, hsin]
    dsimp only [Q]
    field_simp [hs_pos.ne', ha2.ne', hb2.ne']
  have hsupp_pos : 0 < Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
    have h1 := (ellipse a b ha hb).support_pos θ
    rwa [ellipse_support] at h1
  have hle_sq : inner ℝ A (planarUnitVec θ) ^ 2 ≤
      Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) ^ 2 :=
    sq_le_sq.mpr
      (by rw [abs_of_pos (by rw [hinner_eq]; positivity), abs_of_pos hsupp_pos]; exact hle)
  rw [Real.sq_sqrt (by positivity), hinner_eq, hsupp_sq] at hle_sq
  have hdiv_gt : Q / s ^ 2 < (Q / s) ^ 2 := by
    have hdiff : (Q / s) ^ 2 - Q / s ^ 2 = Q * (Q - 1) / s ^ 2 := by
      field_simp [hs_pos.ne']
    have hnum : 0 < Q * (Q - 1) := mul_pos (by linarith) (by linarith)
    have hpos : 0 < Q * (Q - 1) / s ^ 2 := div_pos hnum (sq_pos_of_pos hs_pos)
    linarith
  linarith

/-- Exact auxiliary circle radius, center, polar-dual center locus (`ex:ellipses`), and confocal
ellipse invariance (`thm:int`) for the outer length billiard reflection $F$ on an ellipse. -/
theorem ellipse_auxCircle_formulas {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam)
    {A : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ confocalEllipseSet a b lam) :
    let γ := SupportOval.ellipse a b ha hb
    let α' := γ.posTangentAngle A
    γ.auxCircleRadius A = lam / γ.support α' ∧
    γ.auxCircleCenter A =
      (γ.support α')⁻¹ •
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![(a ^ 2 + lam) * Real.cos α', (b ^ 2 + lam) * Real.sin α']) ∧
    γ.auxCircleCenter A ∈ polarDualConfocalEllipseSet a b lam ∧
    γ.outerLengthBilliard A ∈ confocalEllipseSet a b lam := by
  intro γ α'
  have hA_out : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun :=
    not_mem_ellipse_body_of_mem_confocalEllipseSet ha hb hlam hA
  set α := γ.negTangentAngle A
  set α'' := γ.outTangentAngle A
  set x' := γ.posTangentPt A
  set p := γ.support α'
  set q := (b ^ 2 - a ^ 2) * Real.sin α' * Real.cos α' / p
  set R_star := lam / p
  have hp_pos : 0 < p := γ.support_pos α'
  have hR_star_pos : 0 < R_star := div_pos hlam hp_pos
  have hp_sq : p ^ 2 = a ^ 2 * Real.cos α' ^ 2 + b ^ 2 * Real.sin α' ^ 2 := by
    dsimp only [p, γ]
    rw [ellipse_support]
    exact Real.sq_sqrt (by positivity)
  have hinner_Z : ∀ (t θ : ℝ),
      inner ℝ (planarSupportCurve γ.support α' + t • planarTangentVec α') (planarUnitVec θ) =
        p * Real.cos (θ - α') + q * Real.sin (θ - α') + t * Real.sin (θ - α') := by
    intro t θ
    rw [inner_add_left, real_inner_smul_left, planarSupportCurve_def, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
      inner_planarTangentVec_planarUnitVec, deriv_ellipse_support ha hb α']
    have hcos_neg : Real.cos (α' - θ) = Real.cos (θ - α') := by
      rw [show α' - θ = -(θ - α') by ring, Real.cos_neg]
    rw [hcos_neg]
  -- Step 1: Auxiliary circle radius at A
  set t₁ := -dist A x'
  have ht₁_neg : t₁ < 0 := neg_lt_zero.mpr (γ.posTangentPt_sub_eq hA_out).2
  have hA_eq : A = planarSupportCurve γ.support α' + t₁ • planarTangentVec α' := by
    have hsub := (γ.posTangentPt_sub_eq hA_out).1
    calc A = γ.posTangentPt A - (γ.posTangentPt A - A) := by abel
      _ = γ.posTangentPt A - dist A (γ.posTangentPt A) •
            planarTangentVec (γ.posTangentAngle A) := by rw [hsub]
      _ = planarSupportCurve γ.support α' + t₁ • planarTangentVec α' := by
            dsimp only [t₁, x', α']
            rw [← posTangentPt_def]
            module
  have hquad_t₁ :
      (p ^ 2 + lam) * t₁ ^ 2 + 2 * lam * q * t₁ - lam * (a ^ 2 * b ^ 2 / p ^ 2 + lam) = 0 :=
    (ellipse_ray_mem_confocal_iff ha hb hlam α' t₁).mp (hA_eq ▸ hA)
  set D₁ := α - α'
  obtain ⟨⟨hα'_gt, hα'_lt⟩, _, _⟩ := γ.posTangentAngle_spec hA_out
  have hD₁_neg : D₁ < 0 := by dsimp only [D₁]; linarith
  have hD₁_gt : -Real.pi < D₁ := by dsimp only [D₁]; linarith
  have hsin_D₁_ne : Real.sin D₁ ≠ 0 := by
    have hpos : 0 < Real.sin (-D₁) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  have hsupp_α : inner ℝ A (planarUnitVec α) = γ.support α := (γ.negTangentAngle_spec hA_out).2.1
  have hproj_t₁ : p * Real.cos D₁ + q * Real.sin D₁ + t₁ * Real.sin D₁ = γ.support α := by
    have h1 := hinner_Z t₁ α
    rw [← hA_eq, hsupp_α] at h1
    exact h1.symm
  have hsq_t₁ :
      (a ^ 2 * b ^ 2 / p ^ 2) * Real.sin D₁ -
        (2 * p * Real.cos D₁ + 2 * q * Real.sin D₁ + t₁ * Real.sin D₁) * t₁ = 0 := by
    have hid2 := ellipse_support_sq_sub_proj_sq ha hb α' α
    have hsq : (p * Real.cos D₁ + q * Real.sin D₁ + t₁ * Real.sin D₁) ^ 2 = γ.support α ^ 2 := by
      rw [hproj_t₁]
    have hmul :
        ((a ^ 2 * b ^ 2 / p ^ 2) * Real.sin D₁ -
          (2 * p * Real.cos D₁ + 2 * q * Real.sin D₁ + t₁ * Real.sin D₁) * t₁) *
          Real.sin D₁ = 0 := by
      dsimp only [D₁, p, q, γ] at hid2 hsq ⊢
      linarith
    exact mul_right_cancel₀ hsin_D₁_ne (hmul.trans (zero_mul _).symm)
  have hfac_t₁ :
      2 * (R_star * Real.cos (D₁ / 2) - t₁ * Real.sin (D₁ / 2)) *
        (R_star * Real.sin (D₁ / 2) + t₁ * Real.cos (D₁ / 2)) = 0 := by
    have hid := ellipse_chord_factor_identity (a := a) (b := b) (lam := lam)
      (p := p) (q := q) (t := t₁) (D := D₁) hp_pos
    dsimp only [R_star] at hid ⊢
    rw [hsq_t₁, hquad_t₁] at hid
    have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp_pos
    nlinarith
  have hsin_half_D₁ : Real.sin (D₁ / 2) < 0 := by
    have hpos : 0 < Real.sin (-D₁ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have harg : -(D₁ / 2) = -D₁ / 2 := by ring
    rw [← harg, Real.sin_neg] at hpos
    linarith
  have hcos_half_D₁ : 0 < Real.cos (D₁ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsecond_ne : R_star * Real.sin (D₁ / 2) + t₁ * Real.cos (D₁ / 2) ≠ 0 := by
    have h1 : R_star * Real.sin (D₁ / 2) < 0 := mul_neg_of_pos_of_neg hR_star_pos hsin_half_D₁
    have h2 : t₁ * Real.cos (D₁ / 2) < 0 := mul_neg_of_neg_of_pos ht₁_neg hcos_half_D₁
    linarith
  have hfirst_zero : R_star * Real.cos (D₁ / 2) - t₁ * Real.sin (D₁ / 2) = 0 := by
    rcases mul_eq_zero.mp hfac_t₁ with h1 | h2
    · linarith
    · exact absurd h2 hsecond_ne
  have hφ_half : γ.tangentAngle A / 2 = D₁ / 2 + Real.pi / 2 := by
    rw [tangentAngle_def]
    dsimp only [D₁, α, α']
    ring
  have hR_eq : γ.auxCircleRadius A = R_star := by
    rw [auxCircleRadius_def, hφ_half, Real.tan_eq_sin_div_cos,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    have hsin_ne : Real.sin (D₁ / 2) ≠ 0 := hsin_half_D₁.ne
    have hcos_ne : Real.cos (D₁ / 2) ≠ 0 := hcos_half_D₁.ne'
    dsimp only [t₁] at hfirst_zero
    field_simp [hsin_ne, hcos_ne]
    linarith
  -- Step 2: Auxiliary circle center formula and polar dual membership
  obtain ⟨hx0, hx1⟩ := ellipse_supportCurve_coords ha hb α'
  have hC_eq :
      γ.auxCircleCenter A =
        p⁻¹ • ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![(a ^ 2 + lam) * Real.cos α', (b ^ 2 + lam) * Real.sin α']) := by
    rw [auxCircleCenter_def, hR_eq, posTangentPt_def]
    ext i
    fin_cases i
    · change (planarSupportCurve (ellipse a b ha hb).support α') 0 +
          R_star * (planarUnitVec α') 0 =
        p⁻¹ * ((a ^ 2 + lam) * Real.cos α')
      rw [hx0, planarUnitVec_zero_coord]
      dsimp only [R_star, p, γ]
      field_simp [hp_pos.ne']
    · change (planarSupportCurve (ellipse a b ha hb).support α') 1 +
          R_star * (planarUnitVec α') 1 =
        p⁻¹ * ((b ^ 2 + lam) * Real.sin α')
      rw [hx1, planarUnitVec_one_coord]
      dsimp only [R_star, p, γ]
      field_simp [hp_pos.ne']
  have hC0 : γ.auxCircleCenter A 0 = p⁻¹ * ((a ^ 2 + lam) * Real.cos α') := by
    rw [hC_eq]; rfl
  have hC1 : γ.auxCircleCenter A 1 = p⁻¹ * ((b ^ 2 + lam) * Real.sin α') := by
    rw [hC_eq]; rfl
  have hC_dual : γ.auxCircleCenter A ∈ polarDualConfocalEllipseSet a b lam := by
    rw [mem_polarDualConfocalEllipseSet, hC0, hC1]
    have halam : a ^ 2 + lam ≠ 0 := by positivity
    have hblam : b ^ 2 + lam ≠ 0 := by positivity
    field_simp [hp_pos.ne', halam, hblam]
    have hp_zero : a ^ 2 * Real.cos α' ^ 2 + b ^ 2 * Real.sin α' ^ 2 - p ^ 2 = 0 := by
      linarith
    linear_combination hp_zero
  -- Step 3: Outgoing point F(A) lies on the same confocal ellipse
  obtain ⟨t₂, ht₂_pos, hF_eq, _, _, hsupp_α'', _, _⟩ := γ.outerLengthBilliard_ray_param hA_out
  obtain ⟨⟨hα''_gt, hα''_lt⟩, hout_eq⟩ := γ.outTangentAngle_spec hA_out
  set D₂ := α'' - α'
  have hD₂_pos : 0 < D₂ := by dsimp only [D₂]; linarith
  have hD₂_lt : D₂ < Real.pi := by dsimp only [D₂]; linarith
  have hsin_D₂_pos : 0 < Real.sin D₂ := Real.sin_pos_of_pos_of_lt_pi hD₂_pos hD₂_lt
  have ht₂_rel : t₂ * Real.sin D₂ = R_star * (1 + Real.cos D₂) := by
    have h1 : inner ℝ (γ.outerLengthBilliard A) (planarUnitVec α'') =
        inner ℝ x' (planarUnitVec α'') + t₂ * Real.sin D₂ := by
      rw [hF_eq, inner_add_left, real_inner_smul_left, inner_planarTangentVec_planarUnitVec]
    have h2 : inner ℝ x' (planarUnitVec α'') + R_star * Real.cos D₂ - γ.support α'' = -R_star := by
      rw [auxCircleCenter_def, hR_eq, inner_add_left, real_inner_smul_left,
        inner_planarUnitVec_planarUnitVec, show α' - α'' = -D₂ by dsimp only [D₂]; ring,
        Real.cos_neg] at hout_eq
      exact hout_eq
    linarith
  have hcos_half_D₂ : 0 < Real.cos (D₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hfirst_D₂ : R_star * Real.cos (D₂ / 2) - t₂ * Real.sin (D₂ / 2) = 0 := by
    have hsinD₂ : Real.sin D₂ = 2 * Real.sin (D₂ / 2) * Real.cos (D₂ / 2) := by
      have : D₂ = 2 * (D₂ / 2) := by ring
      conv_lhs => rw [this]
      exact Real.sin_two_mul (D₂ / 2)
    have hcosD₂ : 1 + Real.cos D₂ = 2 * Real.cos (D₂ / 2) ^ 2 := by
      have : D₂ = 2 * (D₂ / 2) := by ring
      conv_lhs => arg 2; rw [this]
      rw [Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq (D₂ / 2)
      linarith
    rw [hsinD₂, hcosD₂] at ht₂_rel
    have hcancel : (t₂ * Real.sin (D₂ / 2)) * (2 * Real.cos (D₂ / 2)) =
        (R_star * Real.cos (D₂ / 2)) * (2 * Real.cos (D₂ / 2)) := by linarith
    have h2cos_ne : 2 * Real.cos (D₂ / 2) ≠ 0 := by positivity
    have heq := mul_right_cancel₀ h2cos_ne hcancel
    linarith
  have hfac_t₂ :
      2 * (R_star * Real.cos (D₂ / 2) - t₂ * Real.sin (D₂ / 2)) *
        (R_star * Real.sin (D₂ / 2) + t₂ * Real.cos (D₂ / 2)) = 0 := by
    rw [hfirst_D₂]
    ring
  have hproj_t₂ : p * Real.cos D₂ + q * Real.sin D₂ + t₂ * Real.sin D₂ = γ.support α'' := by
    have h1 := hinner_Z t₂ α''
    rw [← posTangentPt_def, ← hF_eq, hsupp_α''] at h1
    exact h1.symm
  have hsq_t₂ :
      (a ^ 2 * b ^ 2 / p ^ 2) * Real.sin D₂ -
        (2 * p * Real.cos D₂ + 2 * q * Real.sin D₂ + t₂ * Real.sin D₂) * t₂ = 0 := by
    have hid2 := ellipse_support_sq_sub_proj_sq ha hb α' α''
    have hsq : (p * Real.cos D₂ + q * Real.sin D₂ + t₂ * Real.sin D₂) ^ 2 = γ.support α'' ^ 2 := by
      rw [hproj_t₂]
    have hmul :
        ((a ^ 2 * b ^ 2 / p ^ 2) * Real.sin D₂ -
          (2 * p * Real.cos D₂ + 2 * q * Real.sin D₂ + t₂ * Real.sin D₂) * t₂) *
          Real.sin D₂ = 0 := by
      dsimp only [D₂, p, q, γ] at hid2 hsq ⊢
      linarith
    exact mul_right_cancel₀ hsin_D₂_pos.ne' (hmul.trans (zero_mul _).symm)
  have hquad_t₂ :
      (p ^ 2 + lam) * t₂ ^ 2 + 2 * lam * q * t₂ - lam * (a ^ 2 * b ^ 2 / p ^ 2 + lam) = 0 := by
    have hid := ellipse_chord_factor_identity (a := a) (b := b) (lam := lam)
      (p := p) (q := q) (t := t₂) (D := D₂) hp_pos
    dsimp only [R_star] at hid hfac_t₂
    rw [hsq_t₂, hfac_t₂] at hid
    have hmul : Real.sin D₂ *
        ((p ^ 2 + lam) * t₂ ^ 2 + 2 * lam * q * t₂ -
          lam * (a ^ 2 * b ^ 2 / p ^ 2 + lam)) = 0 := by
      linarith
    exact mul_left_cancel₀ hsin_D₂_pos.ne' (hmul.trans (mul_zero (Real.sin D₂)).symm)
  have hF_mem : γ.outerLengthBilliard A ∈ confocalEllipseSet a b lam := by
    rw [hF_eq, posTangentPt_def]
    exact (ellipse_ray_mem_confocal_iff ha hb hlam α' t₂).mpr hquad_t₂
  exact ⟨hR_eq, hC_eq, hC_dual, hF_mem⟩

/-- Polarity characterization of `polarDualConfocalEllipseSet` (`ex:ellipses`): a point
$y \in \mathbb{R}^2$ belongs to `polarDualConfocalEllipseSet a b lam` if and only if its polar
line $\{x \mid x_0 y_0 / (a^2 + \lambda) + x_1 y_1 / (b^2 + \lambda) = 1\}$ with respect to
`confocalEllipseSet a b lam` is a supporting tangent line
$\{x \mid \langle x, e(\alpha) \rangle = p(\alpha)\}$ to the base ellipse
`SupportOval.ellipse a b ha hb`. -/
theorem mem_polarDualConfocalEllipseSet_iff_polarLine_tangent {a b lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ polarDualConfocalEllipseSet a b lam ↔
      ∃ α : ℝ,
        {x : EuclideanSpace ℝ (Fin 2) |
          x 0 * y 0 / (a ^ 2 + lam) + x 1 * y 1 / (b ^ 2 + lam) = 1} =
        {x : EuclideanSpace ℝ (Fin 2) |
          inner ℝ x (planarUnitVec α) = (ellipse a b ha hb).support α} := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have halam : 0 < a ^ 2 + lam := by positivity
  have hblam : 0 < b ^ 2 + lam := by positivity
  set v₀ : ℝ := y 0 / (a ^ 2 + lam)
  set v₁ : ℝ := y 1 / (b ^ 2 + lam)
  constructor
  · intro hy
    rw [mem_polarDualConfocalEllipseSet] at hy
    have hunit : (a * v₀) ^ 2 + (b * v₁) ^ 2 = 1 := by
      dsimp only [v₀, v₁]
      field_simp [halam.ne', hblam.ne'] at hy ⊢
      exact hy
    set r : ℝ := Real.sqrt (v₀ ^ 2 + v₁ ^ 2)
    have hr_sq : r ^ 2 = v₀ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hr_pos : 0 < r := by
      refine Real.sqrt_pos.mpr ?_
      by_contra hle
      push Not at hle
      have hv0 : v₀ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
      have hv1 : v₁ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
      rw [hv0, hv1] at hunit
      norm_num at hunit
    have hdiv_sq : (v₀ / r) ^ 2 + (v₁ / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']
      exact hr_sq.symm
    obtain ⟨α, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hdiv_sq
    set p : ℝ := (ellipse a b ha hb).support α
    have hp_pos : 0 < p := (ellipse a b ha hb).support_pos α
    have hp_sq : p ^ 2 = a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 :=
      ellipse_support_sq ha hb α
    have hrp_sq : (r * p) ^ 2 = 1 := by
      have hv0_eq : v₀ = r * Real.cos α := by rw [hcos, mul_div_cancel₀ _ hr_pos.ne']
      have hv1_eq : v₁ = r * Real.sin α := by rw [hsin, mul_div_cancel₀ _ hr_pos.ne']
      calc (r * p) ^ 2 = r ^ 2 * (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) := by
            rw [mul_pow, hp_sq]
        _ = (a * v₀) ^ 2 + (b * v₁) ^ 2 := by rw [hv0_eq, hv1_eq]; ring
        _ = 1 := hunit
    have hrp_pos : 0 < r * p := mul_pos hr_pos hp_pos
    have hrp_eq : r * p = 1 := by nlinarith
    refine ⟨α, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hdot : x 0 * y 0 / (a ^ 2 + lam) + x 1 * y 1 / (b ^ 2 + lam) =
        r * inner ℝ x (planarUnitVec α) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, planarUnitVec_zero_coord,
        planarUnitVec_one_coord, hcos, hsin]
      dsimp only [v₀, v₁]
      field_simp [hr_pos.ne', halam.ne', hblam.ne']
    rw [hdot]
    constructor
    · intro h1
      have : r * inner ℝ x (planarUnitVec α) = r * p := h1.trans hrp_eq.symm
      exact mul_left_cancel₀ hr_pos.ne' this
    · intro h2
      rw [h2, hrp_eq]
  · rintro ⟨α, heq⟩
    set p : ℝ := (ellipse a b ha hb).support α
    have hp_pos : 0 < p := (ellipse a b ha hb).support_pos α
    have hp_sq : p ^ 2 = a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 :=
      ellipse_support_sq ha hb α
    have hx₁ : p • planarUnitVec α ∈
        {x : EuclideanSpace ℝ (Fin 2) |
          x 0 * y 0 / (a ^ 2 + lam) + x 1 * y 1 / (b ^ 2 + lam) = 1} := by
      rw [heq, Set.mem_ofPred_eq, real_inner_smul_left, inner_planarUnitVec_self, mul_one]
    have hx₂ : (p • planarUnitVec α + planarTangentVec α) ∈
        {x : EuclideanSpace ℝ (Fin 2) |
          x 0 * y 0 / (a ^ 2 + lam) + x 1 * y 1 / (b ^ 2 + lam) = 1} := by
      rw [heq, Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left, inner_planarUnitVec_self,
        inner_planarTangentVec_planarUnitVec_self, mul_one, add_zero]
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarUnitVec_zero_coord, planarUnitVec_one_coord,
      planarTangentVec_zero_coord, planarTangentVec_one_coord] at hx₁ hx₂
    have hpar : p * (Real.cos α * v₀ + Real.sin α * v₁) = 1 := by
      dsimp only [v₀, v₁]; rw [← hx₁]; ring
    have horth : -Real.sin α * v₀ + Real.cos α * v₁ = 0 := by
      dsimp only [v₀, v₁]
      calc -Real.sin α * (y 0 / (a ^ 2 + lam)) + Real.cos α * (y 1 / (b ^ 2 + lam))
          = ((p * Real.cos α + -Real.sin α) * y 0 / (a ^ 2 + lam) +
              (p * Real.sin α + Real.cos α) * y 1 / (b ^ 2 + lam)) -
            (p * Real.cos α * y 0 / (a ^ 2 + lam) +
              p * Real.sin α * y 1 / (b ^ 2 + lam)) := by ring
        _ = 1 - 1 := by rw [hx₂, hx₁]
        _ = 0 := sub_self 1
    have hcos_sin : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hv0_eq : v₀ = Real.cos α / p := by
      rw [eq_div_iff hp_pos.ne']
      linear_combination Real.cos α * hpar - p * Real.sin α * horth - p * v₀ * hcos_sin
    have hv1_eq : v₁ = Real.sin α / p := by
      rw [eq_div_iff hp_pos.ne']
      linear_combination Real.sin α * hpar + p * Real.cos α * horth - p * v₁ * hcos_sin
    have hy0 : y 0 ^ 2 / (a ^ 2 + lam) ^ 2 = v₀ ^ 2 := by dsimp only [v₀]; rw [div_pow]
    have hy1 : y 1 ^ 2 / (b ^ 2 + lam) ^ 2 = v₁ ^ 2 := by dsimp only [v₁]; rw [div_pow]
    rw [mem_polarDualConfocalEllipseSet]
    calc a ^ 2 * y 0 ^ 2 / (a ^ 2 + lam) ^ 2 + b ^ 2 * y 1 ^ 2 / (b ^ 2 + lam) ^ 2
        = a ^ 2 * v₀ ^ 2 + b ^ 2 * v₁ ^ 2 := by rw [← hy0, ← hy1]; ring
      _ = (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) / p ^ 2 := by
          rw [hv0_eq, hv1_eq]; ring
      _ = 1 := by rw [← hp_sq, div_self (sq_pos_of_pos hp_pos).ne']

/-- For $A \in \mathrm{confocalEllipseSet}\ a\ b\ \lambda$, the polar line of
`γ.auxCircleCenter A` with respect to `confocalEllipseSet a b lam` is the tangent line to the
inner ellipse `γ = SupportOval.ellipse a b ha hb` at `γ.posTangentPt A`. -/
theorem polarLine_auxCircleCenter_eq_tangentLine {a b lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ confocalEllipseSet a b lam) :
    let γ := SupportOval.ellipse a b ha hb
    {x : EuclideanSpace ℝ (Fin 2) |
      x 0 * (γ.auxCircleCenter A) 0 / (a ^ 2 + lam) +
      x 1 * (γ.auxCircleCenter A) 1 / (b ^ 2 + lam) = 1} =
    {x : EuclideanSpace ℝ (Fin 2) |
      inner ℝ x (planarUnitVec (γ.posTangentAngle A)) =
        γ.support (γ.posTangentAngle A)} := by
  intro γ
  obtain ⟨_, hC_eq, _, _⟩ := ellipse_auxCircle_formulas ha hb hlam hA
  set α' := γ.posTangentAngle A
  set p := γ.support α'
  have hp_pos : 0 < p := γ.support_pos α'
  have hC0 : (γ.auxCircleCenter A) 0 = p⁻¹ * ((a ^ 2 + lam) * Real.cos α') := by
    rw [hC_eq]; rfl
  have hC1 : (γ.auxCircleCenter A) 1 = p⁻¹ * ((b ^ 2 + lam) * Real.sin α') := by
    rw [hC_eq]; rfl
  have halam : a ^ 2 + lam ≠ 0 := by positivity
  have hblam : b ^ 2 + lam ≠ 0 := by positivity
  ext x
  simp only [Set.mem_ofPred_eq, hC0, hC1]
  have hdot : inner ℝ x (planarUnitVec α') = x 0 * Real.cos α' + x 1 * Real.sin α' := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, planarUnitVec_zero_coord,
      planarUnitVec_one_coord]
    ring
  rw [hdot]
  have hmul : x 0 * (p⁻¹ * ((a ^ 2 + lam) * Real.cos α')) / (a ^ 2 + lam) +
      x 1 * (p⁻¹ * ((b ^ 2 + lam) * Real.sin α')) / (b ^ 2 + lam) =
      p⁻¹ * (x 0 * Real.cos α' + x 1 * Real.sin α') := by
    field_simp [halam, hblam, hp_pos.ne']
  rw [hmul]
  constructor
  · intro h1
    have := congrArg (p * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_one] at this
    exact this
  · intro h2
    rw [h2, inv_mul_cancel₀ hp_pos.ne']

end SupportOval

/-! ### Invariant Measure Density on Confocal Ellipses and $\lambda \to \infty$ Limit -/

/-- Invariant measure density $1 / G(x, y)$ along the confocal ellipse
$x^2 / (a^2 + \lambda) + y^2 / (b^2 + \lambda) = 1$ ($\lambda > 0$) with respect to arc length
$ds$ (Section 3 Remark (4)). -/
noncomputable def confocalInvariantDensity (a b lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.sqrt ((x 0 ^ 2 / (a ^ 2 + lam) ^ 2 + x 1 ^ 2 / (b ^ 2 + lam) ^ 2) *
    (x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 - 1)))⁻¹

/-- Definitional unfolding of `confocalInvariantDensity`. -/
theorem confocalInvariantDensity_def (a b lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    confocalInvariantDensity a b lam x =
      (Real.sqrt ((x 0 ^ 2 / (a ^ 2 + lam) ^ 2 + x 1 ^ 2 / (b ^ 2 + lam) ^ 2) *
        (x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 - 1)))⁻¹ := (rfl)

/-- Rescaled $\lambda \to \infty$ limit of the invariant measure density along the confocal
ellipse parameterization $x_\lambda(\alpha) = (\sqrt{a^2 + \lambda}\cos\alpha,
\sqrt{b^2 + \lambda}\sin\alpha)$:
$$(a b \sqrt{\lambda})^{-1} \frac{ds}{d\alpha} \frac{1}{G(x_\lambda(\alpha))}
  \longrightarrow \frac{1}{\sqrt{b^2 \cos^2\alpha + a^2 \sin^2\alpha}}
  = \frac{2}{w_{E_1}(\alpha)} \quad (\lambda \to \infty).$$ -/
theorem tendsto_confocalInvariantDensity_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    Tendsto
      (fun lam : ℝ ↦
        (a * b * Real.sqrt lam)⁻¹ *
          (Real.sqrt ((a ^ 2 + lam) * Real.sin α ^ 2 + (b ^ 2 + lam) * Real.cos α ^ 2) *
            confocalInvariantDensity a b lam
              ((EuclideanSpace.equiv (Fin 2) ℝ).symm
                ![Real.sqrt (a ^ 2 + lam) * Real.cos α,
                  Real.sqrt (b ^ 2 + lam) * Real.sin α])))
      atTop
      (𝓝 ((Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))⁻¹)) ∧
    (Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))⁻¹ =
      2 / (SupportOval.ellipse a b ha hb).stripWidth α := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hden_pos : 0 < b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2 := by
    have h1 := (SupportOval.ellipse a b ha hb).support_pos (α + Real.pi / 2)
    rw [SupportOval.ellipse_support, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h1
    have h2 := Real.sqrt_pos.mp h1
    linarith
  have hev : ∀ᶠ lam : ℝ in atTop,
      (a * b * Real.sqrt lam)⁻¹ *
        (Real.sqrt ((a ^ 2 + lam) * Real.sin α ^ 2 + (b ^ 2 + lam) * Real.cos α ^ 2) *
          confocalInvariantDensity a b lam
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm
              ![Real.sqrt (a ^ 2 + lam) * Real.cos α,
                Real.sqrt (b ^ 2 + lam) * Real.sin α])) =
      Real.sqrt ((1 + a ^ 2 / lam) * (1 + b ^ 2 / lam)) *
        (Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have halam : 0 < a ^ 2 + lam := by positivity
    have hblam : 0 < b ^ 2 + lam := by positivity
    have hspd_pos :
        0 < (a ^ 2 + lam) * Real.sin α ^ 2 + (b ^ 2 + lam) * Real.cos α ^ 2 := by
      have hm : 0 < min (a ^ 2 + lam) (b ^ 2 + lam) := lt_min halam hblam
      calc 0 < min (a ^ 2 + lam) (b ^ 2 + lam) * (Real.sin α ^ 2 + Real.cos α ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]; exact hm
        _ ≤ (a ^ 2 + lam) * Real.sin α ^ 2 + (b ^ 2 + lam) * Real.cos α ^ 2 := by
            nlinarith [min_le_left (a ^ 2 + lam) (b ^ 2 + lam),
              min_le_right (a ^ 2 + lam) (b ^ 2 + lam),
              sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]
    rw [confocalInvariantDensity_def]
    change (a * b * Real.sqrt lam)⁻¹ *
        (Real.sqrt ((a ^ 2 + lam) * Real.sin α ^ 2 + (b ^ 2 + lam) * Real.cos α ^ 2) *
          (Real.sqrt (((Real.sqrt (a ^ 2 + lam) * Real.cos α) ^ 2 / (a ^ 2 + lam) ^ 2 +
            (Real.sqrt (b ^ 2 + lam) * Real.sin α) ^ 2 / (b ^ 2 + lam) ^ 2) *
            ((Real.sqrt (a ^ 2 + lam) * Real.cos α) ^ 2 / a ^ 2 +
              (Real.sqrt (b ^ 2 + lam) * Real.sin α) ^ 2 / b ^ 2 - 1)))⁻¹) =
      Real.sqrt ((1 + a ^ 2 / lam) * (1 + b ^ 2 / lam)) *
        (Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))⁻¹
    have hx0 : (Real.sqrt (a ^ 2 + lam) * Real.cos α) ^ 2 = (a ^ 2 + lam) * Real.cos α ^ 2 := by
      rw [mul_pow, Real.sq_sqrt halam.le]
    have hx1 : (Real.sqrt (b ^ 2 + lam) * Real.sin α) ^ 2 = (b ^ 2 + lam) * Real.sin α ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hblam.le]
    rw [hx0, hx1]
    set S := (a ^ 2 + lam) * Real.sin α ^ 2 + (b ^ 2 + lam) * Real.cos α ^ 2
    set Q := b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2
    have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 - 1 = 0 := by
      linarith [Real.cos_sq_add_sin_sq α]
    have hG_arg :
        ((a ^ 2 + lam) * Real.cos α ^ 2 / (a ^ 2 + lam) ^ 2 +
          (b ^ 2 + lam) * Real.sin α ^ 2 / (b ^ 2 + lam) ^ 2) *
        ((a ^ 2 + lam) * Real.cos α ^ 2 / a ^ 2 +
          (b ^ 2 + lam) * Real.sin α ^ 2 / b ^ 2 - 1) =
        S * (lam * Q / (a ^ 2 * b ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam))) := by
      dsimp only [S, Q]
      field_simp [ha2.ne', hb2.ne', halam.ne', hblam.ne']
      linear_combination
        ((a ^ 2 + lam) * Real.sin α ^ 2 + (b ^ 2 + lam) * Real.cos α ^ 2) *
          a ^ 2 * b ^ 2 * htrig
    rw [hG_arg, Real.sqrt_mul hspd_pos.le, mul_inv (Real.sqrt S)]
    have hcancel_S :
        (a * b * Real.sqrt lam)⁻¹ *
          (Real.sqrt S * ((Real.sqrt S)⁻¹ *
            (Real.sqrt (lam * Q / (a ^ 2 * b ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam))))⁻¹)) =
        (a * b * Real.sqrt lam)⁻¹ *
          (Real.sqrt (lam * Q / (a ^ 2 * b ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam))))⁻¹ := by
      have hS_ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hspd_pos).ne'
      calc (a * b * Real.sqrt lam)⁻¹ *
            (Real.sqrt S * ((Real.sqrt S)⁻¹ *
              (Real.sqrt (lam * Q / (a ^ 2 * b ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam))))⁻¹))
          = (a * b * Real.sqrt lam)⁻¹ *
              ((Real.sqrt S * (Real.sqrt S)⁻¹) *
                (Real.sqrt (lam * Q / (a ^ 2 * b ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam))))⁻¹) := by
            ring
        _ = (a * b * Real.sqrt lam)⁻¹ *
              (Real.sqrt (lam * Q / (a ^ 2 * b ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam))))⁻¹ := by
            rw [mul_inv_cancel₀ hS_ne, one_mul]
    rw [hcancel_S]
    have hfac_eq :
        lam * Q / (a ^ 2 * b ^ 2 * (a ^ 2 + lam) * (b ^ 2 + lam)) =
        Q / ((a * b * Real.sqrt lam) ^ 2 * ((1 + a ^ 2 / lam) * (1 + b ^ 2 / lam))) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlam.le]
      field_simp [ha.ne', hb.ne', hlam.ne', halam.ne', hblam.ne']
      ring
    rw [hfac_eq,
      Real.sqrt_div hden_pos.le ((a * b * Real.sqrt lam) ^ 2 *
        ((1 + a ^ 2 / lam) * (1 + b ^ 2 / lam))),
      Real.sqrt_mul (sq_nonneg _) ((1 + a ^ 2 / lam) * (1 + b ^ 2 / lam)),
      Real.sqrt_sq (by positivity), inv_div, div_eq_mul_inv]
    have hab_ne : a * b * Real.sqrt lam ≠ 0 := by positivity
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hab_ne, one_mul]
  have hlim1 : Tendsto (fun lam : ℝ ↦ 1 + a ^ 2 / lam) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := a ^ 2)).div_atTop tendsto_id)
    simpa only [add_zero, id_eq] using h
  have hlim2 : Tendsto (fun lam : ℝ ↦ 1 + b ^ 2 / lam) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := b ^ 2)).div_atTop tendsto_id)
    simpa only [add_zero, id_eq] using h
  have hlim_prod :
      Tendsto (fun lam : ℝ ↦ Real.sqrt ((1 + a ^ 2 / lam) * (1 + b ^ 2 / lam)) *
        (Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))⁻¹)
        atTop (𝓝 ((Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))⁻¹)) := by
    have h1 := ((Real.continuous_sqrt.tendsto 1).comp
      (by simpa using hlim1.mul hlim2)).mul_const
        (Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))⁻¹
    simpa using h1
  refine ⟨hlim_prod.congr' (hev.mono fun _ h ↦ h.symm), ?_⟩
  rw [SupportOval.ellipse_stripWidth]
  have harg : b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2 =
      a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 := by ring
  rw [harg]
  have hsq_ne : Real.sqrt (a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hsq_ne]

/-! ### Section 5: Polar Duals and Minkowski Central Symmetrization (`lm:par`, `cor:dsymm`) -/

namespace SupportOval

private lemma radialFun_polarBody_of_innerSupportFun_pos
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (h0L : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin 2))))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hpos : 0 < L.innerSupportFun u) :
    Convex.radialFun
        ((L.polarBody h0L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) u =
      (L.innerSupportFun u)⁻¹ := by
  set Lstar := L.polarBody h0L
  have h0_star : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (Lstar : Set (EuclideanSpace ℝ (Fin 2))) :=
    L.zero_mem_polarBody h0L
  have hstar_conv : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2))
      (Lstar : Set (EuclideanSpace ℝ (Fin 2))) :=
    Lstar.convex.starConvex h0_star
  refine le_antisymm ?_ ?_
  · set r := Convex.radialFun (Lstar : Set (EuclideanSpace ℝ (Fin 2))) u
    have hr_mem : r • u ∈ Lstar :=
      Convex.radialFun_smul_mem Lstar.isCompact h0_star hu
    rw [mem_polarBody] at hr_mem
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := L.exists_mem_inner_eq_innerSupportFun u
    have hle1 : r * L.innerSupportFun u ≤ 1 := by
      have h1 := hr_mem x₀ hx₀_mem
      rw [real_inner_smul_right, hx₀_eq] at h1
      exact h1
    have hinv : 0 < (L.innerSupportFun u)⁻¹ := inv_pos.mpr hpos
    have hmul := mul_le_mul_of_nonneg_right hle1 hinv.le
    rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one, one_mul] at hmul
    exact hmul
  · have hc_nonneg : 0 ≤ (L.innerSupportFun u)⁻¹ := inv_nonneg.mpr hpos.le
    rw [← Convex.smul_mem_iff_le_radialFun Lstar.isCompact hstar_conv h0_star hu hc_nonneg]
    change (L.innerSupportFun u)⁻¹ • u ∈ L.polarBody h0L
    rw [mem_polarBody]
    intro x hx
    rw [real_inner_smul_right]
    have hle := L.inner_le_innerSupportFun u hx
    have hmul := mul_le_mul_of_nonneg_left hle hc_nonneg
    rwa [inv_mul_cancel₀ hpos.ne'] at hmul

/-- Section 5 Lemma (`lm:par`): if $\gamma$ is parameterized by its support function $p(\alpha)$
and $\gamma^*$ is the polar dual convex body, then the radial function of $\gamma^*$ in direction
$(\cos\alpha, \sin\alpha)$ is $r_{\gamma^*}(\alpha) = 1 / p(\alpha)$. -/
theorem radialFun_polarBody_planarUnitVec (γ : SupportOval) (α : ℝ) :
    Convex.radialFun
        ((planarSupportBody γ.support γ.isPlanarSupportFun).polarBody
          (zero_mem_interior_planarSupportBody γ.support γ.isPlanarSupportFun) :
          Set (EuclideanSpace ℝ (Fin 2)))
        (planarUnitVec α) = (γ.support α)⁻¹ := by
  have hu : planarUnitVec α ≠ 0 := by
    intro h0
    have hn := norm_planarUnitVec α
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hsupp : (planarSupportBody γ.support γ.isPlanarSupportFun).innerSupportFun
      (planarUnitVec α) = γ.support α :=
    innerSupportFun_planarSupportBody γ.support γ.isPlanarSupportFun α
  rw [radialFun_polarBody_of_innerSupportFun_pos _ _ hu (by rw [hsupp]; exact γ.support_pos α),
    hsupp]

/-- Section 5 Corollary (`cor:dsymm`): for the Minkowski central symmetral
$\gamma \ominus \gamma = K + (-1) \cdot K$ with width $w(\alpha) = p(\alpha) + p(\alpha + \pi)$,
the radial function of the polar dual $(\gamma \ominus \gamma)^*$ in direction
$(\cos\alpha, \sin\alpha)$ is $r_{(\gamma \ominus \gamma)^*}(\alpha) = 1 / w(\alpha)$. -/
theorem radialFun_polarBody_minkowskiSymmetral (γ : SupportOval) (α : ℝ) :
    let K := planarSupportBody γ.support γ.isPlanarSupportFun
    let Ksym := K + (-1 : ℝ) • K
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        interior (Ksym : Set (EuclideanSpace ℝ (Fin 2))) := by
      have h0K := zero_mem_interior_planarSupportBody γ.support γ.isPlanarSupportFun
      obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_interior.mp h0K
      have h0_in_K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) :=
        hU_sub h0U
      refine mem_interior.mpr ⟨U, ?_, hU_open, h0U⟩
      intro u huU
      change u ∈ (K + (-1 : ℝ) • K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      have hu_eq : u = u + (-1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) := by simp
      rw [hu_eq]
      exact Set.add_mem_add (hU_sub huU) (Set.smul_mem_smul_set h0_in_K)
    Convex.radialFun ((Ksym.polarBody h0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) (planarUnitVec α) = (γ.normalWidth α)⁻¹ := by
  intro K Ksym h0
  have hu : planarUnitVec α ≠ 0 := by
    intro hzero
    have hn := norm_planarUnitVec α
    rw [hzero, norm_zero] at hn
    norm_num at hn
  have hinner_sym : Ksym.innerSupportFun (planarUnitVec α) = γ.normalWidth α := by
    dsimp only [Ksym]
    rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add,
      ConvexBody.supportFun_smul, ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
    have hdual_neg :
        (-1 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec α) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec (α + Real.pi)) := by
      rw [planarUnitVec_add_pi, map_neg, neg_one_smul]
    rw [hdual_neg, ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
    dsimp only [K]
    rw [innerSupportFun_planarSupportBody, innerSupportFun_planarSupportBody, γ.normalWidth_eq]
  rw [radialFun_polarBody_of_innerSupportFun_pos _ h0 hu
      (by rw [hinner_sym]; exact γ.normalWidth_pos α),
    hinner_sym]

end SupportOval

end Papers.arxiv_2510_08370
