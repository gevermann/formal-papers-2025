module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Svetlik, "A Strengthening of the
   Harnack Inequality", arXiv:2501.09880 (v1), https://arxiv.org/abs/2501.09880. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2501_09880.HyperbolicMetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Extremal Positive Harmonic Functions on the Unit Disc

This module formalizes the one-parameter family of extremal positive harmonic functions on the open
unit disc $\mathbb{U} = \{z \in \mathbb{C} : |z| < 1\}$ from Section 1 of Marek Svetlik,
"A Strengthening of the Harnack Inequality", `arXiv:2501.09880v1`, under standard Lean axioms.

For each parameter $c \in [0, 1]$, composing the inverse Cayley transform
$\kappa(w) = (1 + w)/(1 - w)$ with $z \mapsto \pm z \varphi_c(z)$, where
$\varphi_c(z) = (z + c)/(1 + \bar{c} z)$ is the unit-disc Möbius map (`discAut`), produces
holomorphic maps from $\mathbb{U}$ into the open right half-plane $\mathbb{K}$. Their real parts
$$
  u_1(z) = \mathrm{Re}\,\frac{1 + z \varphi_c(z)}{1 - z \varphi_c(z)}, \qquad
  u_2(z) = \mathrm{Re}\,\frac{1 - z \varphi_c(z)}{1 + z \varphi_c(z)}
$$
are positive harmonic functions on $\mathbb{U}$ satisfying $u_1(0) = u_2(0) = 1$ and
$|\nabla u_1(0)| = |\nabla u_2(0)| = 2c$. Along the nonnegative real radius $x \in [0, 1)$, $u_1$
and $u_2$ attain the upper and lower bounds of the strengthened Harnack inequality; at the boundary
parameter $c = 1$ (where $\varphi_1 \equiv 1$ on $\mathbb{U}$), they reduce to the classical
Poisson-kernel extremals attaining equality in the classical Harnack inequality.

## Main declarations

* `Papers.arxiv_2501_09880.extremalHolomorphicUpper`,
  `Papers.arxiv_2501_09880.extremalHolomorphicLower`: holomorphic lifts
  $(1 \pm z \varphi_c(z)) / (1 \mp z \varphi_c(z))$ mapping $\mathbb{U}$ into $\mathbb{K}$ for
  $c \in [0, 1]$ (`differentiableOn_extremalHolomorphicUpper`,
  `differentiableOn_extremalHolomorphicLower`, `mapsTo_extremalHolomorphicUpper`,
  `mapsTo_extremalHolomorphicLower`).
* `Papers.arxiv_2501_09880.extremalUpper`, `Papers.arxiv_2501_09880.extremalLower`: the
  positive harmonic functions $u_1, u_2 : \mathbb{U} \to (0, +\infty)$, with harmonicity
  (`harmonicOnNhd_extremalUpper`, `harmonicOnNhd_extremalLower`) and strict positivity on
  $\mathbb{U}$ (`extremalUpper_pos`, `extremalLower_pos`).
* `Papers.arxiv_2501_09880.extremalUpper_zero`, `Papers.arxiv_2501_09880.extremalLower_zero`,
  `Papers.arxiv_2501_09880.gradient_extremalUpper_zero`,
  `Papers.arxiv_2501_09880.gradient_extremalLower_zero`,
  `Papers.arxiv_2501_09880.norm_gradient_extremalUpper_zero`,
  `Papers.arxiv_2501_09880.norm_gradient_extremalLower_zero`: origin values $u_1(0) = u_2(0) = 1$,
  gradients $\nabla u_1(0) = 2c$ and $\nabla u_2(0) = -2c$, and gradient norms
  $|\nabla u_1(0)| = |\nabla u_2(0)| = 2c$.
* `Papers.arxiv_2501_09880.extremalUpper_ofReal`,
  `Papers.arxiv_2501_09880.extremalLower_ofReal`,
  `Papers.arxiv_2501_09880.extremalUpper_div_zero_eq`,
  `Papers.arxiv_2501_09880.extremalLower_div_zero_eq`,
  `Papers.arxiv_2501_09880.extremalUpper_div_zero_eq_norm`,
  `Papers.arxiv_2501_09880.extremalLower_div_zero_eq_norm`: closed radial formulas on $[0, 1)$
  showing attainment of the upper and lower bounds in `\label{HarnackIneqTheoremSvIneq}`.
* `Papers.arxiv_2501_09880.extremalUpper_one_div_zero_eq`,
  `Papers.arxiv_2501_09880.extremalLower_one_div_zero_eq`,
  `Papers.arxiv_2501_09880.exists_harmonicOnNhd_pos_harnack_upper_eq`,
  `Papers.arxiv_2501_09880.exists_harmonicOnNhd_pos_harnack_lower_eq`: attainment of equality in
  the classical Harnack inequality `\label{HarnackIneqTheoremIneq}` at $c = 1$.

## Source correspondence

* `main.tex` lines 95–97: degeneration $\varphi_1(z) = 1$ on $\mathbb{U}$ and attainment of
  equality in `\label{HarnackIneqTheoremIneq}` (`extremalHolomorphicUpper_one_of_mem_ball`,
  `extremalHolomorphicLower_one_of_mem_ball`, `extremalUpper_one_div_zero_eq`,
  `extremalLower_one_div_zero_eq`, `exists_harmonicOnNhd_pos_harnack_upper_eq`,
  `exists_harmonicOnNhd_pos_harnack_lower_eq`).
* `main.tex` lines 99–108 (Example 1, definitions): $u_1$ and $u_2$ as positive harmonic functions
  on $\mathbb{U}$ (`extremalHolomorphicUpper`, `extremalHolomorphicLower`, `extremalUpper`,
  `extremalLower`, `harmonicOnNhd_extremalUpper`, `harmonicOnNhd_extremalLower`,
  `extremalUpper_pos`, `extremalLower_pos`).
* `main.tex` line 109: $u_1(0) = u_2(0) = 1$ and $|\nabla u_1(0)| = |\nabla u_2(0)| = 2c$
  (`extremalUpper_zero`, `extremalLower_zero`, `gradient_extremalUpper_zero`,
  `gradient_extremalLower_zero`, `norm_gradient_extremalUpper_zero`,
  `norm_gradient_extremalLower_zero`).
* `main.tex` lines 110–118: radial extremal identities on $[0, 1)$ (`extremalUpper_ofReal`,
  `extremalLower_ofReal`, `extremalUpper_div_zero_eq`, `extremalLower_div_zero_eq`,
  `extremalUpper_div_zero_eq_norm`, `extremalLower_div_zero_eq_norm`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09880

/-! ### Holomorphic Lifts and Extremal Positive Harmonic Functions -/

/-- The upper holomorphic lift $F_1(z) = (1 + z \varphi_c(z)) / (1 - z \varphi_c(z))$ parameterized
by $c \in \mathbb{R}$, where $\varphi_c = \mathrm{discAut}\,c$. For $c \in [0, 1]$, $F_1$ maps the
open unit disc holomorphically into the open right half-plane. -/
noncomputable def extremalHolomorphicUpper (c : ℝ) (z : ℂ) : ℂ :=
  (1 + z * discAut (c : ℂ) z) / (1 - z * discAut (c : ℂ) z)

/-- Unfolding lemma for `extremalHolomorphicUpper`. -/
theorem extremalHolomorphicUpper_def (c : ℝ) (z : ℂ) :
    extremalHolomorphicUpper c z =
      (1 + z * discAut (c : ℂ) z) / (1 - z * discAut (c : ℂ) z) := by rfl

/-- Pointwise evaluation of `extremalHolomorphicUpper`. -/
@[simp, grind =]
theorem extremalHolomorphicUpper_apply (c : ℝ) (z : ℂ) :
    extremalHolomorphicUpper c z =
      (1 + z * discAut (c : ℂ) z) / (1 - z * discAut (c : ℂ) z) := by rfl

/-- The lower holomorphic lift $F_2(z) = (1 - z \varphi_c(z)) / (1 + z \varphi_c(z))$ parameterized
by $c \in \mathbb{R}$, where $\varphi_c = \mathrm{discAut}\,c$. For $c \in [0, 1]$, $F_2$ maps the
open unit disc holomorphically into the open right half-plane. -/
noncomputable def extremalHolomorphicLower (c : ℝ) (z : ℂ) : ℂ :=
  (1 - z * discAut (c : ℂ) z) / (1 + z * discAut (c : ℂ) z)

/-- Unfolding lemma for `extremalHolomorphicLower`. -/
theorem extremalHolomorphicLower_def (c : ℝ) (z : ℂ) :
    extremalHolomorphicLower c z =
      (1 - z * discAut (c : ℂ) z) / (1 + z * discAut (c : ℂ) z) := by rfl

/-- Pointwise evaluation of `extremalHolomorphicLower`. -/
@[simp, grind =]
theorem extremalHolomorphicLower_apply (c : ℝ) (z : ℂ) :
    extremalHolomorphicLower c z =
      (1 - z * discAut (c : ℂ) z) / (1 + z * discAut (c : ℂ) z) := by rfl

/-- The upper extremal harmonic function
$u_1(z) = \mathrm{Re}((1 + z \varphi_c(z)) / (1 - z \varphi_c(z)))$ parameterized by
$c \in \mathbb{R}$. -/
noncomputable def extremalUpper (c : ℝ) (z : ℂ) : ℝ :=
  (extremalHolomorphicUpper c z).re

/-- Unfolding lemma for `extremalUpper`. -/
theorem extremalUpper_def (c : ℝ) (z : ℂ) :
    extremalUpper c z = (extremalHolomorphicUpper c z).re := by rfl

/-- Pointwise evaluation of `extremalUpper`. -/
@[simp, grind =]
theorem extremalUpper_apply (c : ℝ) (z : ℂ) :
    extremalUpper c z = (extremalHolomorphicUpper c z).re := by rfl

/-- The lower extremal harmonic function
$u_2(z) = \mathrm{Re}((1 - z \varphi_c(z)) / (1 + z \varphi_c(z)))$ parameterized by
$c \in \mathbb{R}$. -/
noncomputable def extremalLower (c : ℝ) (z : ℂ) : ℝ :=
  (extremalHolomorphicLower c z).re

/-- Unfolding lemma for `extremalLower`. -/
theorem extremalLower_def (c : ℝ) (z : ℂ) :
    extremalLower c z = (extremalHolomorphicLower c z).re := by rfl

/-- Pointwise evaluation of `extremalLower`. -/
@[simp, grind =]
theorem extremalLower_apply (c : ℝ) (z : ℂ) :
    extremalLower c z = (extremalHolomorphicLower c z).re := by rfl

/-- `extremalHolomorphicUpper c z` is the inverse Cayley transform evaluated at
`z * discAut (c : ℂ) z`. -/
theorem extremalHolomorphicUpper_eq_cayleyToRightHalfPlane (c : ℝ) (z : ℂ) :
    extremalHolomorphicUpper c z = cayleyToRightHalfPlane (z * discAut (c : ℂ) z) := by
  rw [extremalHolomorphicUpper_apply, cayleyToRightHalfPlane_apply]

/-- `extremalHolomorphicLower c z` is the inverse Cayley transform evaluated at
`-(z * discAut (c : ℂ) z)`. -/
theorem extremalHolomorphicLower_eq_cayleyToRightHalfPlane_neg (c : ℝ) (z : ℂ) :
    extremalHolomorphicLower c z = cayleyToRightHalfPlane (-(z * discAut (c : ℂ) z)) := by
  simp only [extremalHolomorphicLower_apply, cayleyToRightHalfPlane_apply]
  ring

private lemma norm_ofReal_le_one_of_mem_Icc {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ‖(c : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact hc.2

private lemma mul_discAut_mem_ball {c : ℝ} {z : ℂ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * discAut (c : ℂ) z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_mul]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hd_le : ‖discAut (c : ℂ) z‖ ≤ 1 :=
    norm_discAut_le_one (norm_ofReal_le_one_of_mem_Icc hc) hz
  calc
    ‖z‖ * ‖discAut (c : ℂ) z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hd_le (norm_nonneg z)
    _ = ‖z‖ := mul_one ‖z‖
    _ < 1 := hz_lt

private lemma neg_mul_discAut_mem_ball {c : ℝ} {z : ℂ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -(z * discAut (c : ℂ) z) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_neg, ← dist_zero_right, ← Metric.mem_ball]
  exact mul_discAut_mem_ball hc hz

/-- For $c \in [0, 1]$, `extremalHolomorphicUpper c` is complex differentiable on the open unit
disc. -/
theorem differentiableOn_extremalHolomorphicUpper {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (extremalHolomorphicUpper c) (Metric.ball (0 : ℂ) 1) := by
  have hinner : DifferentiableOn ℂ (fun z : ℂ ↦ z * discAut (c : ℂ) z) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_id.mul (differentiableOn_discAut (norm_ofReal_le_one_of_mem_Icc hc))
  have hcomp :
      DifferentiableOn ℂ (fun z : ℂ ↦ cayleyToRightHalfPlane (z * discAut (c : ℂ) z))
        (Metric.ball (0 : ℂ) 1) :=
    isConformalIso_cayleyToRightHalfPlane.differentiableOn.comp hinner fun _ hz ↦
      mul_discAut_mem_ball hc hz
  exact hcomp.congr fun z _ ↦ extremalHolomorphicUpper_eq_cayleyToRightHalfPlane c z

/-- For $c \in [0, 1]$, `extremalHolomorphicLower c` is complex differentiable on the open unit
disc. -/
theorem differentiableOn_extremalHolomorphicLower {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (extremalHolomorphicLower c) (Metric.ball (0 : ℂ) 1) := by
  have hinner :
      DifferentiableOn ℂ (fun z : ℂ ↦ -(z * discAut (c : ℂ) z)) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_id.mul (differentiableOn_discAut (norm_ofReal_le_one_of_mem_Icc hc))).neg
  have hcomp :
      DifferentiableOn ℂ (fun z : ℂ ↦ cayleyToRightHalfPlane (-(z * discAut (c : ℂ) z)))
        (Metric.ball (0 : ℂ) 1) :=
    isConformalIso_cayleyToRightHalfPlane.differentiableOn.comp hinner fun _ hz ↦
      neg_mul_discAut_mem_ball hc hz
  exact hcomp.congr fun z _ ↦ extremalHolomorphicLower_eq_cayleyToRightHalfPlane_neg c z

/-- For $c \in [0, 1]$, `extremalHolomorphicUpper c` maps the open unit disc into
`rightHalfPlane`. -/
theorem mapsTo_extremalHolomorphicUpper {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Set.MapsTo (extremalHolomorphicUpper c) (Metric.ball (0 : ℂ) 1) rightHalfPlane := fun z hz ↦ by
  rw [extremalHolomorphicUpper_eq_cayleyToRightHalfPlane]
  exact isConformalIso_cayleyToRightHalfPlane.mapsTo (mul_discAut_mem_ball hc hz)

/-- For $c \in [0, 1]$, `extremalHolomorphicLower c` maps the open unit disc into
`rightHalfPlane`. -/
theorem mapsTo_extremalHolomorphicLower {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Set.MapsTo (extremalHolomorphicLower c) (Metric.ball (0 : ℂ) 1) rightHalfPlane := fun z hz ↦ by
  rw [extremalHolomorphicLower_eq_cayleyToRightHalfPlane_neg]
  exact isConformalIso_cayleyToRightHalfPlane.mapsTo (neg_mul_discAut_mem_ball hc hz)

/-! ### Harmonicity and Strict Positivity on the Unit Disc -/

/-- For $c \in [0, 1]$, `extremalUpper c` is harmonic on the open unit disc. -/
theorem harmonicOnNhd_extremalUpper {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    InnerProductSpace.HarmonicOnNhd (extremalUpper c) (Metric.ball (0 : ℂ) 1) := by
  have han : AnalyticOnNhd ℂ (extremalHolomorphicUpper c) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_extremalHolomorphicUpper hc).analyticOnNhd Metric.isOpen_ball
  exact fun z hz ↦ (han z hz).harmonicAt_re

/-- For $c \in [0, 1]$, `extremalLower c` is harmonic on the open unit disc. -/
theorem harmonicOnNhd_extremalLower {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    InnerProductSpace.HarmonicOnNhd (extremalLower c) (Metric.ball (0 : ℂ) 1) := by
  have han : AnalyticOnNhd ℂ (extremalHolomorphicLower c) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_extremalHolomorphicLower hc).analyticOnNhd Metric.isOpen_ball
  exact fun z hz ↦ (han z hz).harmonicAt_re

/-- For $c \in [0, 1]$ and $z$ in the open unit disc, `0 < extremalUpper c z`. -/
theorem extremalUpper_pos {c : ℝ} {z : ℂ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < extremalUpper c z := by
  rw [extremalUpper_def, ← mem_rightHalfPlane_iff]
  exact mapsTo_extremalHolomorphicUpper hc hz

/-- For $c \in [0, 1]$ and $z$ in the open unit disc, `0 < extremalLower c z`. -/
theorem extremalLower_pos {c : ℝ} {z : ℂ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < extremalLower c z := by
  rw [extremalLower_def, ← mem_rightHalfPlane_iff]
  exact mapsTo_extremalHolomorphicLower hc hz

/-! ### Values and Gradients at the Origin -/

/-- At the origin, `extremalUpper c 0 = 1` for every real parameter `c`. -/
theorem extremalUpper_zero (c : ℝ) : extremalUpper c 0 = 1 := by simp

/-- At the origin, `extremalLower c 0 = 1` for every real parameter `c`. -/
theorem extremalLower_zero (c : ℝ) : extremalLower c 0 = 1 := by simp

/-- Bridge from a complex derivative `HasDerivAt g d z` to the real Euclidean gradient
`HasGradientAt (fun w ↦ (g w).re) (starRingEnd ℂ d) z` on `ℂ`. -/
private lemma hasGradientAt_re_of_hasDerivAt {g : ℂ → ℂ} {d z : ℂ} (hg : HasDerivAt g d z) :
    HasGradientAt (fun w ↦ (g w).re) (starRingEnd ℂ d) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfderiv :
      HasFDerivAt (fun w ↦ (g w).re)
        (Complex.reCLM.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ)) z :=
    Complex.reCLM.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  refine hfderiv.congr_fderiv ?_
  ext v
  simp [Complex.inner]

private lemma hasDerivAt_mul_discAut_zero (c : ℝ) :
    HasDerivAt (fun z : ℂ ↦ z * discAut (c : ℂ) z) (c : ℂ) 0 := by
  have hden : 1 + starRingEnd ℂ (c : ℂ) * 0 ≠ 0 := by simp
  have hd := hasDerivAt_discAut hden
  have hmul := (hasDerivAt_id (0 : ℂ)).fun_mul hd
  refine hmul.congr_deriv ?_
  simp

private lemma hasDerivAt_extremalHolomorphicUpper_zero (c : ℝ) :
    HasDerivAt (extremalHolomorphicUpper c) (2 * c : ℂ) 0 := by
  have h0 : (0 : ℂ) * discAut (c : ℂ) 0 = 0 := by simp
  have hcay : HasDerivAt cayleyToRightHalfPlane 2 ((0 : ℂ) * discAut (c : ℂ) 0) := by
    rw [h0]
    simpa using hasDerivAt_cayleyToRightHalfPlane (w := 0) (by norm_num)
  have hcomp :
      HasDerivAt (cayleyToRightHalfPlane ∘ fun z : ℂ ↦ z * discAut (c : ℂ) z) (2 * c : ℂ) 0 :=
    hcay.comp (0 : ℂ) (hasDerivAt_mul_discAut_zero c)
  have heq : (cayleyToRightHalfPlane ∘ fun z : ℂ ↦ z * discAut (c : ℂ) z) =
      extremalHolomorphicUpper c := by
    funext z
    exact (extremalHolomorphicUpper_eq_cayleyToRightHalfPlane c z).symm
  rwa [heq] at hcomp

private lemma hasDerivAt_extremalHolomorphicLower_zero (c : ℝ) :
    HasDerivAt (extremalHolomorphicLower c) (-(2 * c : ℂ)) 0 := by
  have h0 : -((0 : ℂ) * discAut (c : ℂ) 0) = 0 := by simp
  have hcay : HasDerivAt cayleyToRightHalfPlane 2 (-((0 : ℂ) * discAut (c : ℂ) 0)) := by
    rw [h0]
    simpa using hasDerivAt_cayleyToRightHalfPlane (w := 0) (by norm_num)
  have hneg : HasDerivAt (fun z : ℂ ↦ -(z * discAut (c : ℂ) z)) (-(c : ℂ)) 0 :=
    (hasDerivAt_mul_discAut_zero c).fun_neg
  have hcomp :
      HasDerivAt (cayleyToRightHalfPlane ∘ fun z : ℂ ↦ -(z * discAut (c : ℂ) z))
        (-(2 * c : ℂ)) 0 :=
    (hcay.comp (0 : ℂ) hneg).congr_deriv (mul_neg 2 (c : ℂ))
  have heq : (cayleyToRightHalfPlane ∘ fun z : ℂ ↦ -(z * discAut (c : ℂ) z)) =
      extremalHolomorphicLower c := by
    funext z
    exact (extremalHolomorphicLower_eq_cayleyToRightHalfPlane_neg c z).symm
  rwa [heq] at hcomp

/-- At the origin, the real gradient of `extremalUpper c` is `(2 * c : ℂ)`. -/
theorem gradient_extremalUpper_zero (c : ℝ) :
    gradient (extremalUpper c) 0 = (2 * c : ℂ) := by
  have hg : HasGradientAt (extremalUpper c) (starRingEnd ℂ (2 * c : ℂ)) 0 :=
    hasGradientAt_re_of_hasDerivAt (hasDerivAt_extremalHolomorphicUpper_zero c)
  rw [hg.gradient, map_mul, map_ofNat, Complex.conj_ofReal]

/-- At the origin, the real gradient of `extremalLower c` is `-(2 * c : ℂ)`. -/
theorem gradient_extremalLower_zero (c : ℝ) :
    gradient (extremalLower c) 0 = -(2 * c : ℂ) := by
  have hg : HasGradientAt (extremalLower c) (starRingEnd ℂ (-(2 * c : ℂ))) 0 :=
    hasGradientAt_re_of_hasDerivAt (hasDerivAt_extremalHolomorphicLower_zero c)
  rw [hg.gradient, map_neg, map_mul, map_ofNat, Complex.conj_ofReal]

/-- For $c \in [0, 1]$, the norm of the gradient of `extremalUpper c` at the origin equals
`2 * c`. -/
theorem norm_gradient_extremalUpper_zero {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ‖gradient (extremalUpper c) 0‖ = 2 * c := by
  rw [gradient_extremalUpper_zero, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc.1]

/-- For $c \in [0, 1]$, the norm of the gradient of `extremalLower c` at the origin equals
`2 * c`. -/
theorem norm_gradient_extremalLower_zero {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ‖gradient (extremalLower c) 0‖ = 2 * c := by
  rw [gradient_extremalLower_zero, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc.1]

/-! ### Closed Radial Formulas and Extremal Attainment on `[0, 1)` -/

/-- Closed formula for `extremalUpper c (x : ℂ)` along the radial segment $x \in [0, 1)$ when
$c \in [0, 1]$: $u_1(x) = (1 + x^2 + 2 c x) / (1 - x^2)$. -/
theorem extremalUpper_ofReal {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extremalUpper c (x : ℂ) = (1 + x ^ 2 + 2 * c * x) / (1 - x ^ 2) := by
  have hcx : 1 + c * x ≠ 0 := by
    have hnonneg : 0 ≤ c * x := mul_nonneg hc.1 hx.1
    linarith
  have hhol : extremalHolomorphicUpper c (x : ℂ) =
      (((1 + x * ((x + c) / (1 + c * x))) / (1 - x * ((x + c) / (1 + c * x))) : ℝ) : ℂ) := by
    simp only [extremalHolomorphicUpper_apply, discAut_apply, Complex.conj_ofReal]
    push_cast
    rfl
  have hnum : 1 + x * ((x + c) / (1 + c * x)) = (1 + x ^ 2 + 2 * c * x) / (1 + c * x) := by
    rw [mul_div_assoc', one_add_div hcx]
    ring
  have hden : 1 - x * ((x + c) / (1 + c * x)) = (1 - x ^ 2) / (1 + c * x) := by
    rw [mul_div_assoc', one_sub_div hcx]
    ring
  rw [extremalUpper_def, hhol, Complex.ofReal_re, hnum, hden, div_div_div_cancel_right₀ hcx]

/-- Closed formula for `extremalLower c (x : ℂ)` along the radial segment $x \in [0, 1)$ when
$c \in [0, 1]$: $u_2(x) = ((1 + x^2 + 2 c x) / (1 - x^2))^{-1}$. -/
theorem extremalLower_ofReal {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extremalLower c (x : ℂ) = ((1 + x ^ 2 + 2 * c * x) / (1 - x ^ 2))⁻¹ := by
  have hcx : 1 + c * x ≠ 0 := by
    have hnonneg : 0 ≤ c * x := mul_nonneg hc.1 hx.1
    linarith
  have hhol : extremalHolomorphicLower c (x : ℂ) =
      (((1 - x * ((x + c) / (1 + c * x))) / (1 + x * ((x + c) / (1 + c * x))) : ℝ) : ℂ) := by
    simp only [extremalHolomorphicLower_apply, discAut_apply, Complex.conj_ofReal]
    push_cast
    rfl
  have hnum : 1 - x * ((x + c) / (1 + c * x)) = (1 - x ^ 2) / (1 + c * x) := by
    rw [mul_div_assoc', one_sub_div hcx]
    ring
  have hden : 1 + x * ((x + c) / (1 + c * x)) = (1 + x ^ 2 + 2 * c * x) / (1 + c * x) := by
    rw [mul_div_assoc', one_add_div hcx]
    ring
  rw [extremalLower_def, hhol, Complex.ofReal_re, inv_div, hnum, hden,
    div_div_div_cancel_right₀ hcx]

/-- Along the radial segment $x \in [0, 1)$, `extremalUpper c` attains equality in the upper
strengthened Harnack bound:
$$
  \frac{u_1(x)}{u_1(0)} = \frac{1 + x^2}{1 - x^2} + \frac{|\nabla u_1(0)|}{u_1(0)} \frac{x}{1 - x^2}
$$
for every $c \in [0, 1]$. -/
theorem extremalUpper_div_zero_eq {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extremalUpper c (x : ℂ) / extremalUpper c 0 =
      (1 + x ^ 2) / (1 - x ^ 2) +
        ‖gradient (extremalUpper c) 0‖ / extremalUpper c 0 * (x / (1 - x ^ 2)) := by
  rw [extremalUpper_ofReal hc hx, extremalUpper_zero, norm_gradient_extremalUpper_zero hc]
  ring

/-- Along the radial segment $x \in [0, 1)$, `extremalLower c` attains equality in the lower
strengthened Harnack bound:
$$
  \frac{u_2(x)}{u_2(0)} =
    \left(\frac{1 + x^2}{1 - x^2} + \frac{|\nabla u_2(0)|}{u_2(0)} \frac{x}{1 - x^2}\right)^{-1}
$$
for every $c \in [0, 1]$. -/
theorem extremalLower_div_zero_eq {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extremalLower c (x : ℂ) / extremalLower c 0 =
      ((1 + x ^ 2) / (1 - x ^ 2) +
        ‖gradient (extremalLower c) 0‖ / extremalLower c 0 * (x / (1 - x ^ 2)))⁻¹ := by
  rw [extremalLower_ofReal hc hx, extremalLower_zero, norm_gradient_extremalLower_zero hc, div_one]
  congr 1
  ring

/-- Along the radial segment $x \in [0, 1)$, `extremalUpper c` attains equality in the upper
strengthened Harnack bound written in terms of the complex Euclidean norm `‖(x : ℂ)‖`. -/
theorem extremalUpper_div_zero_eq_norm {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extremalUpper c (x : ℂ) / extremalUpper c 0 =
      (1 + ‖(x : ℂ)‖ ^ 2) / (1 - ‖(x : ℂ)‖ ^ 2) +
        ‖gradient (extremalUpper c) 0‖ / extremalUpper c 0 *
          (‖(x : ℂ)‖ / (1 - ‖(x : ℂ)‖ ^ 2)) := by
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  rw [hnorm, extremalUpper_div_zero_eq hc hx]

/-- Along the radial segment $x \in [0, 1)$, `extremalLower c` attains equality in the lower
strengthened Harnack bound written in terms of the complex Euclidean norm `‖(x : ℂ)‖`. -/
theorem extremalLower_div_zero_eq_norm {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extremalLower c (x : ℂ) / extremalLower c 0 =
      ((1 + ‖(x : ℂ)‖ ^ 2) / (1 - ‖(x : ℂ)‖ ^ 2) +
        ‖gradient (extremalLower c) 0‖ / extremalLower c 0 *
          (‖(x : ℂ)‖ / (1 - ‖(x : ℂ)‖ ^ 2)))⁻¹ := by
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  rw [hnorm, extremalLower_div_zero_eq hc hx]

/-! ### Classical Harnack Attainment at `c = 1` -/

/-- At the boundary parameter $c = 1$, `extremalHolomorphicUpper 1` agrees on the open unit disc
with the inverse Cayley transform $z \mapsto (1 + z) / (1 - z)$. -/
theorem extremalHolomorphicUpper_one_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    extremalHolomorphicUpper 1 z = cayleyToRightHalfPlane z := by
  rw [extremalHolomorphicUpper_eq_cayleyToRightHalfPlane, Complex.ofReal_one,
    discAut_one_of_mem_ball hz, mul_one]

/-- At the boundary parameter $c = 1$, `extremalHolomorphicLower 1` agrees on the open unit disc
with $z \mapsto (1 - z) / (1 + z)$. -/
theorem extremalHolomorphicLower_one_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    extremalHolomorphicLower 1 z = cayleyToRightHalfPlane (-z) := by
  rw [extremalHolomorphicLower_eq_cayleyToRightHalfPlane_neg, Complex.ofReal_one,
    discAut_one_of_mem_ball hz, mul_one]

/-- At $c = 1$, `extremalUpper 1` attains the classical upper Harnack ratio
$(1 + |x|) / (1 - |x|)$ at every $x \in [0, 1)$. -/
theorem extremalUpper_one_div_zero_eq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extremalUpper 1 (x : ℂ) / extremalUpper 1 0 =
      (1 + ‖(x : ℂ)‖) / (1 - ‖(x : ℂ)‖) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  have hx_add : 1 + x ≠ 0 := by linarith [hx.1]
  have hfac₁ : 1 + x ^ 2 + 2 * 1 * x = (1 + x) * (1 + x) := by ring
  have hfac₂ : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [extremalUpper_ofReal h1 hx, extremalUpper_zero, div_one, hnorm, hfac₁, hfac₂,
    mul_div_mul_right _ _ hx_add]

/-- At $c = 1$, `extremalLower 1` attains the classical lower Harnack ratio
$(1 - |x|) / (1 + |x|)$ at every $x \in [0, 1)$. -/
theorem extremalLower_one_div_zero_eq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extremalLower 1 (x : ℂ) / extremalLower 1 0 =
      (1 - ‖(x : ℂ)‖) / (1 + ‖(x : ℂ)‖) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  have hx_add : 1 + x ≠ 0 := by linarith [hx.1]
  have hfac₁ : 1 + x ^ 2 + 2 * 1 * x = (1 + x) * (1 + x) := by ring
  have hfac₂ : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [extremalLower_ofReal h1 hx, extremalLower_zero, div_one, inv_div, hnorm, hfac₁, hfac₂,
    mul_div_mul_right _ _ hx_add]

/-- Non-trivial sharpness of the classical upper Harnack bound: there exist a positive harmonic
function $u$ on the open unit disc and a nonzero point $z$ in the open unit disc such that
$u(z) / u(0) = (1 + |z|) / (1 - |z|)$. -/
theorem exists_harmonicOnNhd_pos_harnack_upper_eq :
    ∃ (u : ℂ → ℝ) (z : ℂ),
      InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < u w) ∧
        z ∈ Metric.ball (0 : ℂ) 1 ∧ z ≠ 0 ∧
        u z / u 0 = (1 + ‖z‖) / (1 - ‖z‖) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hz : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine ⟨extremalUpper 1, ((1 / 2 : ℝ) : ℂ), harmonicOnNhd_extremalUpper h1,
    fun _ hw ↦ extremalUpper_pos h1 hw, hz, by norm_num, extremalUpper_one_div_zero_eq hx⟩

/-- Non-trivial sharpness of the classical lower Harnack bound: there exist a positive harmonic
function $u$ on the open unit disc and a nonzero point $z$ in the open unit disc such that
$u(z) / u(0) = (1 - |z|) / (1 + |z|)$. -/
theorem exists_harmonicOnNhd_pos_harnack_lower_eq :
    ∃ (u : ℂ → ℝ) (z : ℂ),
      InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < u w) ∧
        z ∈ Metric.ball (0 : ℂ) 1 ∧ z ≠ 0 ∧
        u z / u 0 = (1 - ‖z‖) / (1 + ‖z‖) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hz : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine ⟨extremalLower 1, ((1 / 2 : ℝ) : ℂ), harmonicOnNhd_extremalLower h1,
    fun _ hw ↦ extremalLower_pos h1 hw, hz, by norm_num, extremalLower_one_div_zero_eq hx⟩

end Papers.arxiv_2501_09880
