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
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Confocal Ellipse Approximation, Circle Poncelet Map, and Asymptotic ODE Flow

This module formalizes the confocal ellipse approximation, the circle Poncelet map, and the
homogeneous degree-zero asymptotic vector field flow from Section 4 of Albers, Edwards-Costa, and
Tabachnikov (`arXiv:2510.08370`, lines 710–843):

- `Papers.arxiv_2510_08370.stdConfocalEllipse`, `Papers.arxiv_2510_08370.originCircle`, and
  `Papers.arxiv_2510_08370.hausdorffDist_stdConfocalEllipse_originCircle_le` (Lemma `lm:Hau`):
  Hausdorff distance bound $\mathrm{dist}_H(E_t, C_t) \le e^{-t} / 2$ for $t \ge 2$ between the
  confocal ellipse $x^2 / \cosh^2 t + y^2 / \sinh^2 t = 1$ and the circle of radius $e^t / 2$.
- `Papers.arxiv_2510_08370.circlePonceletStep`,
  `Papers.arxiv_2510_08370.circlePonceletTwoStep`, `Papers.arxiv_2510_08370.ponceletField`,
  `Papers.arxiv_2510_08370.angle_circlePonceletTwoStep_est` (Lemma `lm:Ponc`), and
  `Papers.arxiv_2510_08370.norm_circlePonceletTwoStep_sub_sub_ponceletField_le` (Corollary
  `cor:tan`): two-step circle Poncelet reflection $P^2$ and its $O(1/r)$ comparison with the
  $0$-homogeneous vector field $Y(x) = -\frac{4\sin\alpha}{r}\frac{\partial}{\partial\alpha}$.
- `Papers.arxiv_2510_08370.sphereFlow`, `Papers.arxiv_2510_08370.ponceletFlow`,
  `Papers.arxiv_2510_08370.norm_ponceletFlow_one_sub_sub_ponceletField_le` (Lemma `lm:lastest`),
  and `Papers.arxiv_2510_08370.norm_circlePonceletTwoStep_sub_ponceletFlow_one_le` (Corollary
  `cor:est`): forward circle-invariant ODE flow $\varphi_t$, time-$1$ displacement
  $\varphi_1(x) - x = Y(x) + O(1/\|x\|)$, and $P^2(x) = \varphi_1(x) + O(1/\|x\|)$.

## Main declarations

- `Papers.arxiv_2510_08370.hausdorffDist_stdConfocalEllipse_originCircle_le`: Lemma `lm:Hau`.
- `Papers.arxiv_2510_08370.angle_circlePonceletTwoStep_est`: Lemma `lm:Ponc`.
- `Papers.arxiv_2510_08370.norm_circlePonceletTwoStep_sub_sub_ponceletField_le`: Corollary
  `cor:tan`.
- `Papers.arxiv_2510_08370.norm_ponceletFlow_one_sub_sub_ponceletField_le`: Lemma `lm:lastest`.
- `Papers.arxiv_2510_08370.norm_circlePonceletTwoStep_sub_ponceletFlow_one_le`: Corollary
  `cor:est`.

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 4 lines 710–843).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

/-! ### Planar Coordinate Helpers and Angle Bounds -/

/-- Point `(q, 0)` on the horizontal coordinate axis in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def axisPt (q : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q, (0 : ℝ)]

/-- Definitional unfolding of `axisPt`. -/
theorem axisPt_def (q : ℝ) :
    axisPt q = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q, (0 : ℝ)] := (rfl)

/-- First coordinate of `axisPt q`. -/
@[simp]
theorem axisPt_zero_coord (q : ℝ) : axisPt q 0 = q := by
  rw [axisPt_def]; rfl

/-- Second coordinate of `axisPt q`. -/
@[simp]
theorem axisPt_one_coord (q : ℝ) : axisPt q 1 = 0 := by
  rw [axisPt_def]; rfl

/-- Euclidean norm of `axisPt q`. -/
@[simp]
theorem norm_axisPt (q : ℝ) : ‖axisPt q‖ = |q| := by
  have hsq : ‖axisPt q‖ ^ 2 = |q| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, axisPt_zero_coord, axisPt_one_coord, sq_abs]
    ring
  nlinarith [norm_nonneg (axisPt q), abs_nonneg q]

/-- Counterclockwise quarter-turn rotation `(-v 1, v 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-v 1, v 0]

/-- Definitional unfolding of `rot90`. -/
theorem rot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 v = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-v 1, v 0] := (rfl)

/-- First coordinate of `rot90 v`. -/
@[simp]
theorem rot90_zero_coord (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := by
  rw [rot90_def]; rfl

/-- Second coordinate of `rot90 v`. -/
@[simp]
theorem rot90_one_coord (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := by
  rw [rot90_def]; rfl

/-- Norm preservation of `rot90`. -/
@[simp]
theorem norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, rot90_zero_coord, rot90_one_coord]
    ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

/-- Additivity of `rot90` under subtraction. -/
theorem rot90_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (u - v) = rot90 u - rot90 v := by
  ext i
  fin_cases i
  · simp [rot90_zero_coord]; ring
  · simp [rot90_one_coord]

/-- Quarter-turn rotation of `planarUnitVec θ` equals `planarTangentVec θ`. -/
@[simp]
theorem rot90_planarUnitVec (θ : ℝ) : rot90 (planarUnitVec θ) = planarTangentVec θ := by
  ext i
  fin_cases i <;> simp [rot90_zero_coord, rot90_one_coord]

/-- Orthogonality of `v` and `rot90 v`. -/
@[simp]
theorem inner_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (rot90 v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rot90_zero_coord, rot90_one_coord]
  ring

/-- Polar-angle representation of any unit vector `u` via `Complex.arg ⟨u 0, u 1⟩`. -/
theorem planarUnitVec_complex_arg {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    planarUnitVec (Complex.arg ⟨u 0, u 1⟩) = u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq u
    rw [hu, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at this
    simp only [RCLike.inner_apply, conj_trivial] at this
    linarith
  set z : ℂ := ⟨u 0, u 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change √(u 0 ^ 2 + u 1 ^ 2) = 1
    rw [hsq, Real.sqrt_one]
  have hzne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; norm_num at hznorm
  ext i
  fin_cases i
  · change planarUnitVec z.arg 0 = u 0
    rw [planarUnitVec_zero_coord, Complex.cos_arg hzne, hznorm, div_one]
  · change planarUnitVec z.arg 1 = u 1
    rw [planarUnitVec_one_coord, Complex.sin_arg, hznorm, div_one]

private lemma abs_le_two_mul_abs_sin {x : ℝ} (hlo : -(Real.pi / 2) ≤ x) (hhi : x ≤ Real.pi / 2) :
    |x| ≤ 2 * |Real.sin x| := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi / 2 → y ≤ 2 * Real.sin y := by
    intro y hy0 hypi
    rcases le_total y (Real.pi / 3) with h1 | h2
    · rcases lt_or_eq_of_le hy0 with hy_pos | hy_zero
      · have hpi_lt4 : Real.pi / 3 ≤ 11 / 10 := by
          have := Real.pi_lt_d2
          linarith
        have hgt := Real.sin_gt_sub_cube hy_pos
        have hy_sq : y ^ 2 ≤ 2 := by nlinarith
        have hcube : y ^ 3 / 4 ≤ y / 2 := by nlinarith
        linarith
      · rw [← hy_zero]; simp
    · have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin y := by
        rw [← Real.sin_pi_div_three]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hypi h2
      have hsqrt3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hpi_lt : Real.pi / 2 < 17 / 10 := by
        have := Real.pi_lt_d2
        linarith
      linarith
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith [Real.pi_pos]))]
    exact hnonneg x hp hhi
  · rw [abs_of_nonpos hn, ← abs_neg, ← Real.sin_neg]
    have hp' : 0 ≤ -x := by linarith
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp' (by linarith [Real.pi_pos]))]
    exact hnonneg (-x) hp' (by linarith)

/-- Chord-to-angle bound `|α - β| ≤ 2 * ‖planarUnitVec α - planarUnitVec β‖` for
`α - β ∈ [-π, π]`. -/
theorem abs_sub_le_two_mul_norm_planarUnitVec_sub {α β : ℝ}
    (hlo : -Real.pi ≤ α - β) (hhi : α - β ≤ Real.pi) :
    |α - β| ≤ 2 * ‖planarUnitVec α - planarUnitVec β‖ := by
  set δ := α - β
  have hnorm_sq : ‖planarUnitVec α - planarUnitVec β‖ ^ 2 = (2 * Real.sin (δ / 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_planarUnitVec_self, inner_planarUnitVec_planarUnitVec,
      inner_planarUnitVec_planarUnitVec, inner_planarUnitVec_self,
      show β - α = -δ by dsimp [δ]; ring, Real.cos_neg]
    have h1 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have hc := Real.cos_two_mul (δ / 2)
      have hs := Real.sin_sq_add_cos_sq (δ / 2)
      have : 2 * (δ / 2) = δ := by ring
      rw [this] at hc
      linarith
    linarith
  have hnorm_eq : ‖planarUnitVec α - planarUnitVec β‖ = 2 * |Real.sin (δ / 2)| := by
    have h1 : 0 ≤ 2 * |Real.sin (δ / 2)| := by positivity
    nlinarith [norm_nonneg (planarUnitVec α - planarUnitVec β), sq_abs (Real.sin (δ / 2))]
  have hsin_bound : |δ / 2| ≤ 2 * |Real.sin (δ / 2)| :=
    abs_le_two_mul_abs_sin (by linarith) (by linarith)
  have habs : |δ| = 2 * |δ / 2| := by
    calc |δ| = |2 * (δ / 2)| := by ring_nf
      _ = |2| * |δ / 2| := abs_mul 2 (δ / 2)
      _ = 2 * |δ / 2| := by norm_num
  rw [hnorm_eq, habs]
  linarith

/-- Positivity of `Real.sinh t` for `t > 0`. -/
theorem sinh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-! ### Confocal Ellipse vs Origin-Centered Circle (Lemma `lm:Hau`) -/

/-- Confocal ellipse $E_t = \{(x, y) \mid x^2 / \cosh^2 t + y^2 / \sinh^2 t = 1\}$ with foci at
$(\pm 1, 0)$ for $t > 0$. -/
def stdConfocalEllipse (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ^ 2 / Real.cosh t ^ 2 + x 1 ^ 2 / Real.sinh t ^ 2 = 1}

/-- Definitional unfolding of `stdConfocalEllipse`. -/
theorem stdConfocalEllipse_def (t : ℝ) :
    stdConfocalEllipse t = {x | x 0 ^ 2 / Real.cosh t ^ 2 + x 1 ^ 2 / Real.sinh t ^ 2 = 1} :=
  (rfl)

/-- Origin-centered circle $C_r = \{x \in \mathbb{R}^2 \mid \|x\| = r\}$ of radius $r$. -/
noncomputable def originCircle (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 r

/-- Definitional unfolding of `originCircle`. -/
theorem originCircle_def (r : ℝ) : originCircle r = Metric.sphere 0 r := (rfl)

/-- Radial deviation bound `|‖x‖ - e^t / 2| ≤ e^(-t) / 2` for `x ∈ stdConfocalEllipse t`
(`t > 0`). -/
theorem abs_norm_sub_half_exp_le_of_mem_stdConfocalEllipse {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ stdConfocalEllipse t) :
    |‖x‖ - Real.exp t / 2| ≤ Real.exp (-t) / 2 := by
  rw [stdConfocalEllipse_def, Set.mem_ofPred_eq] at hx
  have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hsinh_pos : 0 < Real.sinh t := sinh_pos_of_pos ht
  have hpyth : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hdiff : ‖x‖ ^ 2 - Real.sinh t ^ 2 = x 0 ^ 2 / Real.cosh t ^ 2 := by
    have hmul : (x 0 ^ 2 / Real.cosh t ^ 2 + x 1 ^ 2 / Real.sinh t ^ 2) * Real.sinh t ^ 2 =
        Real.sinh t ^ 2 := by rw [hx, one_mul]
    have h1 : (x 0 ^ 2 / Real.cosh t ^ 2 + x 1 ^ 2 / Real.sinh t ^ 2) * Real.sinh t ^ 2 =
        x 0 ^ 2 * (Real.sinh t ^ 2 / Real.cosh t ^ 2) + x 1 ^ 2 := by
      field_simp [hcosh_pos.ne', hsinh_pos.ne']
    have h2 : 1 - Real.sinh t ^ 2 / Real.cosh t ^ 2 = 1 / Real.cosh t ^ 2 := by
      field_simp [hcosh_pos.ne']
      linarith
    calc ‖x‖ ^ 2 - Real.sinh t ^ 2
        = x 0 ^ 2 + x 1 ^ 2 - (x 0 ^ 2 * (Real.sinh t ^ 2 / Real.cosh t ^ 2) + x 1 ^ 2) := by
            rw [hnorm_sq, ← h1, hmul]
      _ = x 0 ^ 2 * (1 - Real.sinh t ^ 2 / Real.cosh t ^ 2) := by ring
      _ = x 0 ^ 2 / Real.cosh t ^ 2 := by rw [h2]; ring
  have hnonneg_x0 : 0 ≤ x 0 ^ 2 / Real.cosh t ^ 2 := by positivity
  have hle_one_x0 : x 0 ^ 2 / Real.cosh t ^ 2 ≤ 1 := by
    have : 0 ≤ x 1 ^ 2 / Real.sinh t ^ 2 := by positivity
    linarith
  have hsinh_le : Real.sinh t ≤ ‖x‖ := by
    nlinarith [norm_nonneg x]
  have hle_cosh : ‖x‖ ≤ Real.cosh t := by
    nlinarith [norm_nonneg x]
  have hsinh_eq : Real.sinh t = Real.exp t / 2 - Real.exp (-t) / 2 := by
    rw [Real.sinh_eq]; ring
  have hcosh_eq : Real.cosh t = Real.exp t / 2 + Real.exp (-t) / 2 := by
    rw [Real.cosh_eq]; ring
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Lemma `lm:Hau`: for $t \ge 2$, the Hausdorff distance between the confocal ellipse $E_t$ and
the origin-centered circle $C_t$ of radius $e^t / 2$ is at most $e^{-t} / 2$. -/
theorem hausdorffDist_stdConfocalEllipse_originCircle_le {t : ℝ} (ht : 2 ≤ t) :
    Metric.hausdorffDist (stdConfocalEllipse t) (originCircle (Real.exp t / 2)) ≤
      Real.exp (-t) / 2 := by
  have ht_pos : 0 < t := by linarith
  have hrad_pos : 0 < Real.exp t / 2 := by positivity
  have herr_pos : 0 < Real.exp (-t) / 2 := by positivity
  refine Metric.hausdorffDist_le_of_mem_dist herr_pos.le ?_ ?_
  · intro x hx
    have hnorm_bound := abs_norm_sub_half_exp_le_of_mem_stdConfocalEllipse ht_pos hx
    have hsinh_pos : 0 < Real.sinh t := sinh_pos_of_pos ht_pos
    have hx_pos : 0 < ‖x‖ := by
      have hsinh_eq : Real.sinh t = Real.exp t / 2 - Real.exp (-t) / 2 := by
        rw [Real.sinh_eq]; ring
      linarith [(abs_le.mp hnorm_bound).1]
    set r₀ := Real.exp t / 2
    refine ⟨(r₀ / ‖x‖) • x, ?_, ?_⟩
    · rw [originCircle_def, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hrad_pos hx_pos), div_mul_cancel₀ _ hx_pos.ne']
    · rw [dist_eq_norm, show x - (r₀ / ‖x‖) • x = (1 - r₀ / ‖x‖) • x by module,
        norm_smul, Real.norm_eq_abs,
        show 1 - r₀ / ‖x‖ = (‖x‖ - r₀) / ‖x‖ by field_simp [hx_pos.ne'],
        abs_div, abs_of_pos hx_pos, div_mul_cancel₀ _ hx_pos.ne']
      exact hnorm_bound
  · intro y hy
    rw [originCircle_def, mem_sphere_zero_iff_norm] at hy
    set r₀ := Real.exp t / 2
    set u : EuclideanSpace ℝ (Fin 2) := r₀⁻¹ • y
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrad_pos), hy,
          inv_mul_cancel₀ hrad_pos.ne']
      have h := real_inner_self_eq_norm_sq u
      rw [hu_norm, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
      simp only [RCLike.inner_apply, conj_trivial] at h
      linarith
    set x : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cosh t * u 0, Real.sinh t * u 1]
    have hx0 : x 0 = Real.cosh t * u 0 := rfl
    have hx1 : x 1 = Real.sinh t * u 1 := rfl
    have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hsinh_pos : 0 < Real.sinh t := sinh_pos_of_pos ht_pos
    refine ⟨x, ?_, ?_⟩
    · rw [stdConfocalEllipse_def, Set.mem_ofPred_eq, hx0, hx1]
      have h1 : (Real.cosh t * u 0) ^ 2 / Real.cosh t ^ 2 = u 0 ^ 2 := by
        field_simp [hcosh_pos.ne']
      have h2 : (Real.sinh t * u 1) ^ 2 / Real.sinh t ^ 2 = u 1 ^ 2 := by
        field_simp [hsinh_pos.ne']
      rw [h1, h2, hu_sq]
    · have hy0 : y 0 = r₀ * u 0 := by
        dsimp only [u]
        rw [PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hrad_pos.ne']
      have hy1 : y 1 = r₀ * u 1 := by
        dsimp only [u]
        rw [PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hrad_pos.ne']
      have hcosh_sub : r₀ - Real.cosh t = -(Real.exp (-t) / 2) := by
        dsimp only [r₀]; rw [Real.cosh_eq]; ring
      have hsinh_sub : r₀ - Real.sinh t = Real.exp (-t) / 2 := by
        dsimp only [r₀]; rw [Real.sinh_eq]; ring
      have hdist_sq : dist y x ^ 2 = (Real.exp (-t) / 2) ^ 2 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
        rw [hy0, hy1, hx0, hx1]
        have hsq : (r₀ * u 0 - Real.cosh t * u 0) * (r₀ * u 0 - Real.cosh t * u 0) +
            (r₀ * u 1 - Real.sinh t * u 1) * (r₀ * u 1 - Real.sinh t * u 1) =
            (r₀ - Real.cosh t) ^ 2 * u 0 ^ 2 + (r₀ - Real.sinh t) ^ 2 * u 1 ^ 2 := by ring
        rw [hsq, hcosh_sub, hsinh_sub]
        linear_combination (Real.exp (-t) / 2) ^ 2 * hu_sq
      nlinarith [dist_nonneg (x := y) (y := x)]

/-! ### Circle Poncelet Map and Asymptotic Vector Field (Lemma `lm:Ponc` and Corollary `cor:tan`) -/

/-- One step of the circle Poncelet map through focus $Q$: the second intersection of the line
through $x$ and $Q$ with the origin-centered circle of radius $\|x\|$. -/
noncomputable def circlePonceletStep (Q x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x + ((-2 * inner ℝ x (x - Q)) / ‖x - Q‖ ^ 2) • (x - Q)

/-- Definitional unfolding of `circlePonceletStep`. -/
theorem circlePonceletStep_def (Q x : EuclideanSpace ℝ (Fin 2)) :
    circlePonceletStep Q x = x + ((-2 * inner ℝ x (x - Q)) / ‖x - Q‖ ^ 2) • (x - Q) := (rfl)

/-- Norm preservation `‖circlePonceletStep Q x‖ = ‖x‖` of the circle Poncelet step. -/
theorem norm_circlePonceletStep (Q x : EuclideanSpace ℝ (Fin 2)) :
    ‖circlePonceletStep Q x‖ = ‖x‖ := by
  by_cases h : x - Q = 0
  · rw [circlePonceletStep_def, h, smul_zero, add_zero]
  · have hpos : 0 < ‖x - Q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h)
    have hsq : ‖circlePonceletStep Q x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [circlePonceletStep_def, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      field_simp [hpos.ne']
      ring
    nlinarith [norm_nonneg (circlePonceletStep Q x), norm_nonneg x]

/-- Two-step circle Poncelet composition `circlePonceletStep P (circlePonceletStep Q x)`. -/
noncomputable def circlePonceletTwoStep (P Q x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  circlePonceletStep P (circlePonceletStep Q x)

/-- Definitional unfolding of `circlePonceletTwoStep`. -/
theorem circlePonceletTwoStep_def (P Q x : EuclideanSpace ℝ (Fin 2)) :
    circlePonceletTwoStep P Q x = circlePonceletStep P (circlePonceletStep Q x) := (rfl)

/-- Homogeneous degree-zero asymptotic vector field
$Y(x) = -\frac{4 \sin \alpha}{r} \frac{\partial}{\partial \alpha} = -4 \sin \alpha \, e'(\alpha)$
for $x = r e(\alpha) \neq 0$. -/
noncomputable def ponceletField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0
  else
    let u := ‖x‖⁻¹ • x
    (-4 * u 1) • ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0])

/-- Definitional unfolding of `ponceletField`. -/
theorem ponceletField_def (x : EuclideanSpace ℝ (Fin 2)) :
    ponceletField x =
      if x = 0 then 0
      else
        let u := ‖x‖⁻¹ • x
        (-4 * u 1) • ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0]) := (rfl)

/-- Value of `ponceletField` at the origin. -/
@[simp]
theorem ponceletField_zero : ponceletField 0 = 0 := by
  rw [ponceletField_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Polar-coordinate evaluation `ponceletField (r • planarUnitVec α) = (-4 * sin α) • e'(α)` for
$r > 0$. -/
theorem ponceletField_smul_planarUnitVec {r : ℝ} (hr : 0 < r) (α : ℝ) :
    ponceletField (r • planarUnitVec α) = (-4 * Real.sin α) • planarTangentVec α := by
  have hnorm : ‖r • planarUnitVec α‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_planarUnitVec, mul_one]
  have hne : r • planarUnitVec α ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  have hu : ‖r • planarUnitVec α‖⁻¹ • (r • planarUnitVec α) = planarUnitVec α := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [ponceletField_def, ite_eq_right_iff.mpr (fun hp ↦ (hne hp).elim)]
  dsimp only
  rw [hu]
  have hvec : (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![-(planarUnitVec α) 1, (planarUnitVec α) 0] = planarTangentVec α := by
    ext i; fin_cases i <;> simp [planarUnitVec_zero_coord, planarUnitVec_one_coord,
      planarTangentVec_zero_coord, planarTangentVec_one_coord]
  rw [hvec, planarUnitVec_one_coord]

/-- Zero-homogeneity of `ponceletField` under positive radial rescaling. -/
theorem ponceletField_homog_zero {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 2)) :
    ponceletField (c • x) = ponceletField x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    have hnorm : ‖c • x‖ = c * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hu : ‖c • x‖⁻¹ • (c • x) = ‖x‖⁻¹ • x := by
      rw [hnorm, mul_inv_rev, smul_smul]
      have : ‖x‖⁻¹ * c⁻¹ * c = ‖x‖⁻¹ := by field_simp [hc.ne', (norm_pos_iff.mpr hx).ne']
      rw [this]
    rw [ponceletField_def, ponceletField_def,
      ite_eq_right_iff.mpr (fun hp ↦ (hcx hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (hx hp).elim)]
    dsimp only
    rw [hu]

private lemma circlePonceletStep_axis_exact {q r : ℝ} (hq : |q| ≤ 1) (hr : 4 ≤ r) (α : ℝ) :
    ‖circlePonceletStep (axisPt q) (r • planarUnitVec α) -
      (-r • planarUnitVec α - (2 * q * Real.sin α) • planarTangentVec α)‖ ≤ 20 / r := by
  set x := r • planarUnitVec α
  set Q := axisPt q
  have hr_pos : 0 < r := by linarith
  have hx0 : x 0 = r * Real.cos α := by
    dsimp only [x]; rw [PiLp.smul_apply, smul_eq_mul, planarUnitVec_zero_coord]
  have hx1 : x 1 = r * Real.sin α := by
    dsimp only [x]; rw [PiLp.smul_apply, smul_eq_mul, planarUnitVec_one_coord]
  set D := r ^ 2 - 2 * q * r * Real.cos α + q ^ 2
  have hcos_abs : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
  have hsin_abs : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
  have hq_cos_le : |q| * |Real.cos α| ≤ 1 :=
    (mul_le_mul hq hcos_abs (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hqr_cos : |2 * q * r * Real.cos α| ≤ 2 * r := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr_pos]
    calc 2 * |q| * r * |Real.cos α| = 2 * r * (|q| * |Real.cos α|) := by ring
      _ ≤ 2 * r * 1 := mul_le_mul_of_nonneg_left hq_cos_le (by positivity)
      _ = 2 * r := mul_one _
  have hD_ge : r ^ 2 / 2 ≤ D := by
    dsimp only [D]
    have h1 := (abs_le.mp hqr_cos).1
    have h2 := (abs_le.mp hqr_cos).2
    nlinarith [sq_nonneg q]
  have hD_pos : 0 < D := by
    have : 0 < r ^ 2 / 2 := by positivity
    linarith
  have hnorm_sq : ‖x - Q‖ ^ 2 = D := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rw [hx0, hx1, axisPt_zero_coord, axisPt_one_coord]
    dsimp only [D]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq α
  have hinner_eq : inner ℝ x (x - Q) = r ^ 2 - q * r * Real.cos α := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rw [hx0, hx1, axisPt_zero_coord, axisPt_one_coord]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq α
  set err := circlePonceletStep Q x -
    (-r • planarUnitVec α - (2 * q * Real.sin α) • planarTangentVec α)
  have hsin2 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  have herr0 : err 0 = (2 * q * Real.sin α ^ 2 * (2 * q * r * Real.cos α - q ^ 2)) / D := by
    dsimp only [err]
    rw [circlePonceletStep_def, hnorm_sq, hinner_eq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hx0, axisPt_zero_coord, planarUnitVec_zero_coord, planarTangentVec_zero_coord]
    field_simp [hD_pos.ne']
    dsimp only [D]
    rw [hsin2]
    ring
  have herr1 : err 1 =
      (2 * q * Real.sin α *
        (q * r + Real.cos α * (q ^ 2 - 2 * q * r * Real.cos α))) / D := by
    dsimp only [err]
    rw [circlePonceletStep_def, hnorm_sq, hinner_eq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hx1, axisPt_one_coord, planarUnitVec_one_coord, planarTangentVec_one_coord]
    field_simp [hD_pos.ne']
    dsimp only [D]
    ring
  have hq_sq : q ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hq 2).trans_eq (one_pow 2)
  have hdiff_D : |2 * q * r * Real.cos α - q ^ 2| ≤ 3 * r := by
    calc |2 * q * r * Real.cos α - q ^ 2|
        ≤ |2 * q * r * Real.cos α| + |q ^ 2| := abs_sub _ _
      _ ≤ 2 * r + 1 := by rw [abs_of_nonneg (sq_nonneg q)]; linarith
      _ ≤ 3 * r := by linarith
  have hsin_sq : Real.sin α ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.cos α)]
  have herr0_abs : |err 0| ≤ 6 * r / D := by
    rw [herr0, abs_div, abs_of_pos hD_pos]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (Real.sin α))]
    have h1 : |q| * Real.sin α ^ 2 ≤ 1 :=
      (mul_le_mul hq hsin_sq (sq_nonneg _) zero_le_one).trans_eq (mul_one 1)
    calc 2 * |q| * Real.sin α ^ 2 * |2 * q * r * Real.cos α - q ^ 2|
        = 2 * (|q| * Real.sin α ^ 2) * |2 * q * r * Real.cos α - q ^ 2| := by ring
      _ ≤ 2 * 1 * (3 * r) := by gcongr
      _ = 6 * r := by ring
  have herr1_abs : |err 1| ≤ 8 * r / D := by
    rw [herr1, abs_div, abs_of_pos hD_pos]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hdiff_D' : |q ^ 2 - 2 * q * r * Real.cos α| ≤ 3 * r := by
      rw [abs_sub_comm]; exact hdiff_D
    have hinner_num : |q * r + Real.cos α * (q ^ 2 - 2 * q * r * Real.cos α)| ≤ 4 * r := by
      calc |q * r + Real.cos α * (q ^ 2 - 2 * q * r * Real.cos α)|
          ≤ |q * r| + |Real.cos α * (q ^ 2 - 2 * q * r * Real.cos α)| := abs_add_le _ _
        _ ≤ 1 * r + 1 * (3 * r) := by
            rw [abs_mul, abs_of_pos hr_pos, abs_mul]
            gcongr
        _ = 4 * r := by ring
    have hq_sin : |q| * |Real.sin α| ≤ 1 :=
      (mul_le_mul hq hsin_abs (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    calc 2 * |q| * |Real.sin α| * |q * r + Real.cos α * (q ^ 2 - 2 * q * r * Real.cos α)|
        = 2 * (|q| * |Real.sin α|) * |q * r + Real.cos α * (q ^ 2 - 2 * q * r * Real.cos α)| := by
            ring
      _ ≤ 2 * 1 * (4 * r) := by gcongr
      _ = 8 * r := by ring
  have herr_norm : ‖err‖ ≤ 10 * r / D := by
    have hsq : ‖err‖ ^ 2 ≤ (10 * r / D) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      have h0 : err 0 ^ 2 ≤ (6 * r / D) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) herr0_abs 2
      have h1 : err 1 ^ 2 ≤ (8 * r / D) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) herr1_abs 2
      calc err 0 * err 0 + err 1 * err 1 = err 0 ^ 2 + err 1 ^ 2 := by ring
        _ ≤ (6 * r / D) ^ 2 + (8 * r / D) ^ 2 := add_le_add h0 h1
        _ = (10 * r / D) ^ 2 := by ring
    nlinarith [norm_nonneg err, show 0 ≤ 10 * r / D by positivity]
  calc ‖err‖ ≤ 10 * r / D := herr_norm
    _ ≤ 10 * r / (r ^ 2 / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge
    _ = 20 / r := by field_simp [hr_pos.ne']; ring

private lemma circlePonceletTwoStep_axis_exact {q₁ q₂ r : ℝ} (hq₁ : |q₁| ≤ 1) (hq₂ : |q₂| ≤ 1)
    (hr : 4 ≤ r) (α : ℝ) :
    ‖circlePonceletTwoStep (axisPt q₂) (axisPt q₁) (r • planarUnitVec α) -
      (r • planarUnitVec α + (2 * (q₁ - q₂) * Real.sin α) • planarTangentVec α)‖ ≤
      68 / r := by
  have hr_pos : 0 < r := by linarith
  set x := r • planarUnitVec α
  set y := circlePonceletStep (axisPt q₁) x
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_planarUnitVec, mul_one]
  have hy_norm : ‖y‖ = r := (norm_circlePonceletStep (axisPt q₁) x).trans hx_norm
  set u := r⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hy_norm,
      inv_mul_cancel₀ hr_pos.ne']
  set β := Complex.arg ⟨u 0, u 1⟩
  have hy_eq : y = r • planarUnitVec β := by
    rw [planarUnitVec_complex_arg hu_norm]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hstep1 : ‖y - (-x - (2 * q₁ * Real.sin α) • planarTangentVec α)‖ ≤ 20 / r := by
    have h1 : -r • planarUnitVec α = -x := by dsimp only [x]; module
    have hraw := circlePonceletStep_axis_exact hq₁ hr α
    rw [h1] at hraw
    exact hraw
  have hstep2_raw := circlePonceletStep_axis_exact hq₂ hr β
  have hstep2 : ‖circlePonceletStep (axisPt q₂) y -
      (-y - (2 * q₂ * Real.sin β) • planarTangentVec β)‖ ≤ 20 / r := by
    have h1 : -r • planarUnitVec β = -y := by rw [hy_eq]; module
    rw [← hy_eq, h1] at hstep2_raw
    exact hstep2_raw
  have hu_diff : ‖planarUnitVec β + planarUnitVec α‖ ≤ 7 / r := by
    have h1 : y + x = (-2 * q₁ * Real.sin α) • planarTangentVec α +
        (y - (-x - (2 * q₁ * Real.sin α) • planarTangentVec α)) := by module
    have h2 : ‖y + x‖ ≤ 2 + 20 / r := by
      calc ‖y + x‖ ≤ ‖(-2 * q₁ * Real.sin α) • planarTangentVec α‖ +
            ‖y - (-x - (2 * q₁ * Real.sin α) • planarTangentVec α)‖ := by
              rw [h1]; exact norm_add_le _ _
        _ ≤ 2 + 20 / r := by
            rw [norm_smul, norm_planarTangentVec, mul_one, Real.norm_eq_abs,
              abs_mul, abs_mul, show |-2| = (2 : ℝ) by norm_num]
            have hq1_sin : 2 * |q₁| * |Real.sin α| ≤ 2 := by
              have : |q₁| * |Real.sin α| ≤ 1 :=
                (mul_le_mul hq₁ (Real.abs_sin_le_one α) (abs_nonneg _) zero_le_one).trans_eq
                  (mul_one 1)
              nlinarith
            linarith
    have hscale : r • (planarUnitVec β + planarUnitVec α) = y + x := by
      rw [smul_add, ← hy_eq]
    have hnorm_sc : r * ‖planarUnitVec β + planarUnitVec α‖ = ‖y + x‖ := by
      rw [← hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    have h20 : 20 / r ≤ 5 := by rw [div_le_iff₀ hr_pos]; linarith
    rw [le_div_iff₀ hr_pos]
    nlinarith
  have hsin_diff : |Real.sin β + Real.sin α| ≤ 7 / r := by
    have h1 : Real.sin β + Real.sin α = (planarUnitVec β + planarUnitVec α) 1 := by
      simp [planarUnitVec_one_coord]
    rw [h1]
    exact (PiLp.norm_apply_le (planarUnitVec β + planarUnitVec α) 1).trans hu_diff
  have htan_diff : ‖planarTangentVec β + planarTangentVec α‖ ≤ 7 / r := by
    have h1 : planarTangentVec β + planarTangentVec α =
        rot90 (planarUnitVec β + planarUnitVec α) := by
      ext i
      fin_cases i
      · simp [rot90_zero_coord]; ring
      · simp [rot90_one_coord]
    rw [h1, norm_rot90]
    exact hu_diff
  have hterm_diff :
      ‖(2 * q₂ * Real.sin β) • planarTangentVec β -
        (2 * q₂ * Real.sin α) • planarTangentVec α‖ ≤ 28 / r := by
    have hsplit : (2 * q₂ * Real.sin β) • planarTangentVec β -
        (2 * q₂ * Real.sin α) • planarTangentVec α =
        (2 * q₂ * (Real.sin β + Real.sin α)) • planarTangentVec β +
        (-2 * q₂ * Real.sin α) • (planarTangentVec β + planarTangentVec α) := by
      module
    have ht1 : ‖(2 * q₂ * (Real.sin β + Real.sin α)) • planarTangentVec β‖ ≤ 14 / r := by
      rw [norm_smul, norm_planarTangentVec, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hq2_abs : |q₂| * |Real.sin β + Real.sin α| ≤ 7 / r :=
        (mul_le_mul hq₂ hsin_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc 2 * |q₂| * |Real.sin β + Real.sin α| = 2 * (|q₂| * |Real.sin β + Real.sin α|) := by
            ring
        _ ≤ 2 * (7 / r) := by linarith
        _ = 14 / r := by ring
    have ht2 : ‖(-2 * q₂ * Real.sin α) • (planarTangentVec β + planarTangentVec α)‖ ≤ 14 / r := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, show |-2| = (2 : ℝ) by norm_num]
      have hq2_sin : |q₂| * |Real.sin α| ≤ 1 :=
        (mul_le_mul hq₂ (Real.abs_sin_le_one α) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have h1 : 2 * |q₂| * |Real.sin α| ≤ 2 := by
        calc 2 * |q₂| * |Real.sin α| = 2 * (|q₂| * |Real.sin α|) := by ring
          _ ≤ 2 * 1 := by linarith
          _ = 2 := mul_one 2
      calc 2 * |q₂| * |Real.sin α| * ‖planarTangentVec β + planarTangentVec α‖
          ≤ 2 * (7 / r) := mul_le_mul h1 htan_diff (norm_nonneg _) (by norm_num)
        _ = 14 / r := by ring
    calc ‖(2 * q₂ * Real.sin β) • planarTangentVec β -
            (2 * q₂ * Real.sin α) • planarTangentVec α‖
        ≤ ‖(2 * q₂ * (Real.sin β + Real.sin α)) • planarTangentVec β‖ +
          ‖(-2 * q₂ * Real.sin α) • (planarTangentVec β + planarTangentVec α)‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ ≤ 14 / r + 14 / r := add_le_add ht1 ht2
      _ = 28 / r := by ring
  set z := circlePonceletTwoStep (axisPt q₂) (axisPt q₁) x
  have hdecomp : z - (x + (2 * (q₁ - q₂) * Real.sin α) • planarTangentVec α) =
      ((z - (-y - (2 * q₂ * Real.sin β) • planarTangentVec β)) -
        (y - (-x - (2 * q₁ * Real.sin α) • planarTangentVec α))) -
      ((2 * q₂ * Real.sin β) • planarTangentVec β -
        (2 * q₂ * Real.sin α) • planarTangentVec α) := by
    dsimp only [z]
    rw [circlePonceletTwoStep_def]
    module
  calc ‖z - (x + (2 * (q₁ - q₂) * Real.sin α) • planarTangentVec α)‖
      ≤ ‖(z - (-y - (2 * q₂ * Real.sin β) • planarTangentVec β)) -
          (y - (-x - (2 * q₁ * Real.sin α) • planarTangentVec α))‖ +
        ‖(2 * q₂ * Real.sin β) • planarTangentVec β -
          (2 * q₂ * Real.sin α) • planarTangentVec α‖ := by
          rw [hdecomp]; exact norm_sub_le _ _
    _ ≤ (‖z - (-y - (2 * q₂ * Real.sin β) • planarTangentVec β)‖ +
          ‖y - (-x - (2 * q₁ * Real.sin α) • planarTangentVec α)‖) +
        ‖(2 * q₂ * Real.sin β) • planarTangentVec β -
          (2 * q₂ * Real.sin α) • planarTangentVec α‖ :=
          add_le_add_left (norm_sub_le _ _) _
    _ ≤ (20 / r + 20 / r) + 28 / r := add_le_add (add_le_add hstep2 hstep1) hterm_diff
    _ = 68 / r := by ring

/-- Lemma `lm:Ponc`: for $x = r e(\alpha)$ with $r \ge 4$ and normalized foci $A = (-1, 0)$ then
$B = (1, 0)$, the central angle $\angle x O P^2(x)$ equals $4 |\sin \alpha| / r + O(1/r^2)$. -/
theorem angle_circlePonceletTwoStep_est :
    ∃ C > 0, ∀ {r : ℝ}, 4 ≤ r → ∀ α : ℝ,
      |InnerProductGeometry.angle (r • planarUnitVec α)
          (circlePonceletTwoStep
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 : ℝ), (0 : ℝ)])
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-1 : ℝ), (0 : ℝ)])
            (r • planarUnitVec α)) -
        4 * |Real.sin α| / r| ≤ C / r ^ 2 := by
  refine ⟨1268, by norm_num, fun {r} hr α ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  set x := r • planarUnitVec α
  set z := circlePonceletTwoStep (axisPt 1) (axisPt (-1)) x
  change |InnerProductGeometry.angle x z - 4 * |Real.sin α| / r| ≤ 1268 / r ^ 2
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_planarUnitVec, mul_one]
  have hz_norm : ‖z‖ = r := by
    dsimp only [z]
    rw [circlePonceletTwoStep_def, norm_circlePonceletStep, norm_circlePonceletStep, hx_norm]
  have hvec := circlePonceletTwoStep_axis_exact (q₁ := -1) (q₂ := 1)
    (by norm_num) (by norm_num) hr α
  have hdisp_eq : (2 * (-1 - (1 : ℝ)) * Real.sin α) • planarTangentVec α =
      (-4 * Real.sin α) • planarTangentVec α := by
    congr 1; ring
  rw [hdisp_eq] at hvec
  have hnorm_disp : ‖(-4 * Real.sin α) • planarTangentVec α‖ = 4 * |Real.sin α| := by
    rw [norm_smul, norm_planarTangentVec, mul_one, Real.norm_eq_abs, abs_mul,
      show |(-4 : ℝ)| = 4 by norm_num]
  have hchord_diff : abs (‖z - x‖ - 4 * |Real.sin α|) ≤ 68 / r := by
    have h1 : abs (‖z - x‖ - ‖(-4 * Real.sin α) • planarTangentVec α‖) ≤
        ‖(z - x) - (-4 * Real.sin α) • planarTangentVec α‖ := abs_norm_sub_norm_le _ _
    have h2 : (z - x) - (-4 * Real.sin α) • planarTangentVec α =
        z - (x + (-4 * Real.sin α) • planarTangentVec α) := by abel
    rw [hnorm_disp, h2] at h1
    exact h1.trans hvec
  set θ := InnerProductGeometry.angle x z
  have hθ_nonneg : 0 ≤ θ := InnerProductGeometry.angle_nonneg x z
  have hθ_le_pi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi x z
  have hsin_half_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hchord_eq : ‖z - x‖ = 2 * r * Real.sin (θ / 2) := by
    have hcos_θ : inner ℝ x z = r ^ 2 * Real.cos θ := by
      have hc := InnerProductGeometry.cos_angle x z
      rw [hx_norm, hz_norm] at hc
      have hr2 : r * r = r ^ 2 := by ring
      rw [hr2] at hc
      rw [hc, mul_div_cancel₀ _ (sq_pos_of_pos hr_pos).ne']
    have hcos_half : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      have h2t : 2 * (θ / 2) = θ := by ring
      rw [h2t] at hc
      linarith
    have hsq : ‖z - x‖ ^ 2 = (2 * r * Real.sin (θ / 2)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx_norm, hz_norm,
        real_inner_comm x z, hcos_θ, hcos_half]
      ring
    nlinarith [norm_nonneg (z - x), show 0 ≤ 2 * r * Real.sin (θ / 2) by positivity]
  have hsin_est : |2 * Real.sin (θ / 2) - 4 * |Real.sin α| / r| ≤ 68 / r ^ 2 := by
    have h1 : (2 * r * Real.sin (θ / 2) - 4 * |Real.sin α|) / r =
        2 * Real.sin (θ / 2) - 4 * |Real.sin α| / r := by
      field_simp [hr_pos.ne']
    rw [← h1, abs_div, abs_of_pos hr_pos, ← hchord_eq]
    calc abs (‖z - x‖ - 4 * |Real.sin α|) / r ≤ (68 / r) / r :=
          div_le_div_of_nonneg_right hchord_diff hr_pos.le
      _ = 68 / r ^ 2 := by ring
  have hsin_le : 2 * Real.sin (θ / 2) ≤ 21 / r := by
    have h1 := (abs_le.mp hsin_est).2
    have h2 : 4 * |Real.sin α| / r ≤ 4 / r :=
      div_le_div_of_nonneg_right (by linarith [Real.abs_sin_le_one α]) hr_pos.le
    have h3 : 68 / r ^ 2 ≤ 17 / r := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hr_pos) hr_pos]
      nlinarith
    have hsum : 17 / r + 4 / r = 21 / r := by ring
    linarith [h1, h2, h3, hsum]
  have hθ_le_sin : θ ≤ 4 * Real.sin (θ / 2) := by
    have h1 := abs_le_two_mul_abs_sin (x := θ / 2) (by linarith [Real.pi_pos]) (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hsin_half_nonneg] at h1
    linarith
  have hsin_ge_sub : θ / 2 - (θ / 2) ^ 3 / 4 ≤ Real.sin (θ / 2) := by
    rcases lt_or_eq_of_le (show 0 ≤ θ / 2 by linarith) with hpos | h0
    · have hgt := Real.sin_gt_sub_cube hpos
      have hnonneg : 0 ≤ (θ / 2) ^ 3 := by positivity
      linarith
    · rw [← h0]; simp
  have hang_sin_diff : |θ - 2 * Real.sin (θ / 2)| ≤ 1200 / r ^ 2 := by
    have hnonneg_diff : 0 ≤ θ - 2 * Real.sin (θ / 2) := by
      have := Real.sin_le (by linarith : 0 ≤ θ / 2)
      linarith
    rw [abs_of_nonneg hnonneg_diff]
    have hcube : (θ / 2) ^ 3 / 2 ≤ 1200 / r ^ 2 := by
      have h1 : (θ / 2) ^ 3 ≤ (21 / r) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      calc (θ / 2) ^ 3 / 2 ≤ (21 / r) ^ 3 / 2 := by linarith
        _ = (9261 / 2) / r ^ 3 := by ring
        _ ≤ 1200 / r ^ 2 := by
            rw [div_le_div_iff₀ (pow_pos hr_pos 3) (sq_pos_of_pos hr_pos)]
            have hr3 : r ^ 3 = r * r ^ 2 := by ring
            have hr4 : 4800 * r ^ 2 ≤ 1200 * (r * r ^ 2) := by nlinarith [sq_pos_of_pos hr_pos]
            have hpoly : (9261 / 2) * r ^ 2 ≤ 1200 * r ^ 3 := by
              rw [hr3]; linarith [sq_nonneg r]
            linarith
    linarith
  have htri : |θ - 4 * |Real.sin α| / r| ≤
      |θ - 2 * Real.sin (θ / 2)| + |2 * Real.sin (θ / 2) - 4 * |Real.sin α| / r| := by
    have heq : θ - 4 * |Real.sin α| / r =
        (θ - 2 * Real.sin (θ / 2)) + (2 * Real.sin (θ / 2) - 4 * |Real.sin α| / r) := by ring
    rw [heq]
    exact abs_add_le _ _
  calc |θ - 4 * |Real.sin α| / r| ≤ 1200 / r ^ 2 + 68 / r ^ 2 := by linarith
    _ = 1268 / r ^ 2 := by ring

/-- Signed oriented-angle counterpart of Lemma `lm:Ponc`: for $x = r e(\alpha)$ with $r \ge 4$
and foci $A = (-1, 0)$ then $B = (1, 0)$, the normalized area determinant
$\omega_0(x / r, P^2(x) / r) = -4 \sin \alpha / r + O(1/r^2)$, matching the clockwise rotation
of $Y(x) = -4 \sin \alpha \, e'(\alpha)$. -/
theorem planarDet_circlePonceletTwoStep_est :
    ∃ C > 0, ∀ {r : ℝ}, 4 ≤ r → ∀ α : ℝ,
      |planarDet (planarUnitVec α)
          (r⁻¹ • circlePonceletTwoStep
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 : ℝ), (0 : ℝ)])
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-1 : ℝ), (0 : ℝ)])
            (r • planarUnitVec α)) -
        (-4 * Real.sin α / r)| ≤ C / r ^ 2 := by
  refine ⟨68, by norm_num, fun {r} hr α ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  set x := r • planarUnitVec α
  set z := circlePonceletTwoStep (axisPt 1) (axisPt (-1)) x
  set err := z - (x + (-4 * Real.sin α) • planarTangentVec α)
  have hvec := circlePonceletTwoStep_axis_exact (q₁ := -1) (q₂ := 1)
    (by norm_num) (by norm_num) hr α
  have hdisp_eq : (2 * (-1 - (1 : ℝ)) * Real.sin α) • planarTangentVec α =
      (-4 * Real.sin α) • planarTangentVec α := by
    congr 1; ring
  rw [hdisp_eq] at hvec
  have herr_le : ‖err‖ ≤ 68 / r := hvec
  have hz_eq : z = x + (-4 * Real.sin α) • planarTangentVec α + err := by
    dsimp only [err]; abel
  have hdet_z : planarDet (planarUnitVec α) (r⁻¹ • z) - (-4 * Real.sin α / r) =
      r⁻¹ * planarDet (planarUnitVec α) err := by
    rw [hz_eq]
    dsimp only [x]
    simp only [planarDet_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      planarUnitVec_zero_coord, planarUnitVec_one_coord,
      planarTangentVec_zero_coord, planarTangentVec_one_coord]
    have hpyth := Real.cos_sq_add_sin_sq α
    field_simp [hr_pos.ne']
    linear_combination -4 * Real.sin α * hpyth
  change |planarDet (planarUnitVec α) (r⁻¹ • z) - (-4 * Real.sin α / r)| ≤ 68 / r ^ 2
  rw [hdet_z, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
  have hdet_abs : |planarDet (planarUnitVec α) err| ≤ ‖err‖ := by
    have hcs : |Real.cos α * err 1 - Real.sin α * err 0| ≤
        ‖planarUnitVec α‖ * ‖err‖ := by
      have hid : Real.cos α * err 1 - Real.sin α * err 0 =
          -inner ℝ (planarUnitVec α) (rot90 err) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, planarUnitVec_zero_coord,
          planarUnitVec_one_coord, rot90_zero_coord, rot90_one_coord]
        ring
      rw [hid, abs_neg, ← norm_rot90 err]
      exact abs_real_inner_le_norm (planarUnitVec α) (rot90 err)
    rw [norm_planarUnitVec, one_mul] at hcs
    rw [planarDet_def, planarUnitVec_zero_coord, planarUnitVec_one_coord]
    exact hcs
  calc r⁻¹ * |planarDet (planarUnitVec α) err| ≤ r⁻¹ * ‖err‖ :=
        mul_le_mul_of_nonneg_left hdet_abs (inv_nonneg.mpr hr_pos.le)
    _ ≤ r⁻¹ * (68 / r) := mul_le_mul_of_nonneg_left herr_le (inv_nonneg.mpr hr_pos.le)
    _ = 68 / r ^ 2 := by ring

/-- Corollary `cor:tan`: for $x = r e(\alpha)$ with $r \ge 4$, the two-step circle Poncelet map
through $(-1, 0)$ and $(1, 0)$ satisfies
$\|P^2(x) - x - Y(x)\| \le C' / r$. -/
theorem norm_circlePonceletTwoStep_sub_sub_ponceletField_le :
    ∃ C' > 0, ∀ {r : ℝ}, 4 ≤ r → ∀ α : ℝ,
      ‖circlePonceletTwoStep
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 : ℝ), (0 : ℝ)])
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-1 : ℝ), (0 : ℝ)])
          (r • planarUnitVec α) -
        r • planarUnitVec α -
        ponceletField (r • planarUnitVec α)‖ ≤ C' / r := by
  refine ⟨68, by norm_num, fun {r} hr α ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  have hvec := circlePonceletTwoStep_axis_exact (q₁ := -1) (q₂ := 1)
    (by norm_num) (by norm_num) hr α
  rw [ponceletField_smul_planarUnitVec hr_pos α]
  have hdisp : (2 * (-1 - (1 : ℝ)) * Real.sin α) • planarTangentVec α =
      (-4 * Real.sin α) • planarTangentVec α := by
    congr 1; ring
  rw [hdisp] at hvec
  change ‖circlePonceletTwoStep (axisPt 1) (axisPt (-1)) (r • planarUnitVec α) -
      r • planarUnitVec α - (-4 * Real.sin α) • planarTangentVec α‖ ≤ 68 / r
  have heq : circlePonceletTwoStep (axisPt 1) (axisPt (-1)) (r • planarUnitVec α) -
      r • planarUnitVec α - (-4 * Real.sin α) • planarTangentVec α =
      circlePonceletTwoStep (axisPt 1) (axisPt (-1)) (r • planarUnitVec α) -
      (r • planarUnitVec α + (-4 * Real.sin α) • planarTangentVec α) := by abel
  rw [heq]
  exact hvec

/-! ### Forward Circle-Invariant ODE Flow (`lm:lastest` and `cor:est`) -/

private theorem existsUnique_sphereFlow {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hV_cd : ContDiffOn ℝ 1 V {0}ᶜ) (hV_orth : ∀ x, x ≠ 0 → inner ℝ x (V x) = 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), γ t ≠ 0 ∧ ‖γ t‖ = ‖x₀‖ ∧ HasDerivAt γ (V (γ t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 2), δ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), δ t ≠ 0 ∧ HasDerivWithinAt δ (V (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hKU : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ‖x₀‖ ⊆ {0}ᶜ := by
    intro y hy h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hy
    linarith
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → γ 0 = x₀ →
      (∀ s ∈ Ico 0 T, γ s ∈ ({0}ᶜ : Set _) ∧ HasDerivWithinAt γ (V (γ s)) (Ici 0) s) →
      ∀ t ∈ Ico 0 T, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ‖x₀‖ := by
    intro T γ _ hγ0 hγ t ht
    rw [mem_sphere_zero_iff_norm]
    rcases eq_or_lt_of_le ht.1 with h0t | h0t
    · rw [← h0t, hγ0]
    · have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun s ↦ inner ℝ (γ s) (γ s))
        (fun s hs ↦ ((HasDerivWithinAt.inner ℝ (hγ s (hsub hs)).2 (hγ s (hsub hs)).2).mono
          (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)).differentiableWithinAt)
        (fun s hs ↦ by
          have hd0 : HasDerivWithinAt (fun r ↦ inner ℝ (γ r) (γ r)) 0 (Icc 0 t) s := by
            have h1 := (HasDerivWithinAt.inner ℝ (hγ s (hsub hs)).2 (hγ s (hsub hs)).2).mono
              (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
            have hzero : inner ℝ (γ s) (V (γ s)) + inner ℝ (V (γ s)) (γ s) = 0 := by
              rw [real_inner_comm (γ s) (V (γ s)), hV_orth (γ s) (hγ s (hsub hs)).1, add_zero]
            rwa [hzero] at h1
          have hf := hd0.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs)
          simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
        ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩
      rw [hγ0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hconst
      nlinarith [norm_nonneg (γ t)]
  obtain ⟨γ, hγ0, hγ_sol, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_compl_singleton hV_cd
      (mem_compl_singleton_iff.mpr hx₀) (isCompact_sphere 0 ‖x₀‖) hKU htrap
  exact ⟨γ, hγ0,
    fun t ht ↦ ⟨(hγ_sol t ht).1, mem_sphere_zero_iff_norm.mp (hγ_sol t ht).2.1,
      (hγ_sol t ht).2.2⟩,
    fun δ hδ0 hδ ↦ huniq δ hδ0 fun t ht ↦ ⟨(hδ t ht).1, (hδ t ht).2⟩⟩

/-- Global forward flow (`t ≥ 0`) of any $C^1$ planar vector field `V` on `{0}ᶜ` orthogonal to
the radial vector (`inner ℝ x (V x) = 0`), extended by `0` at the origin. -/
noncomputable def sphereFlow (V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  @dite _ (ContDiffOn ℝ 1 V {0}ᶜ ∧ (∀ y, y ≠ 0 → inner ℝ y (V y) = 0) ∧ x ≠ 0)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_sphereFlow h.1 h.2.1 h.2.2) t)
    (fun _ ↦ 0)

/-- Value of `sphereFlow` at the origin. -/
@[simp]
theorem sphereFlow_zero_pt (V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sphereFlow V t 0 = 0 := by
  dsimp only [sphereFlow]
  exact dite_eq_right (fun h ↦ h.2.2 rfl)

/-- Initial condition `sphereFlow V 0 x = x` for a circle-tangent $C^1$ vector field `V`. -/
theorem sphereFlow_zero_time {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hV_cd : ContDiffOn ℝ 1 V {0}ᶜ) (hV_orth : ∀ x, x ≠ 0 → inner ℝ x (V x) = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sphereFlow V 0 x = x := by
  by_cases hx : x = 0
  · rw [hx, sphereFlow_zero_pt]
  · dsimp only [sphereFlow]
    have hcond : ContDiffOn ℝ 1 V {0}ᶜ ∧ (∀ y, y ≠ 0 → inner ℝ y (V y) = 0) ∧ x ≠ 0 :=
      ⟨hV_cd, hV_orth, hx⟩
    rw [dite_eq_left hcond]
    exact (Classical.choose_spec (existsUnique_sphereFlow hcond.1 hcond.2.1 hcond.2.2)).1

/-- Norm preservation `‖sphereFlow V t x‖ = ‖x‖` for `t ≥ 0`. -/
theorem norm_sphereFlow {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hV_cd : ContDiffOn ℝ 1 V {0}ᶜ) (hV_orth : ∀ x, x ≠ 0 → inner ℝ x (V x) = 0)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖sphereFlow V t x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, sphereFlow_zero_pt]
  · dsimp only [sphereFlow]
    have hcond : ContDiffOn ℝ 1 V {0}ᶜ ∧ (∀ y, y ≠ 0 → inner ℝ y (V y) = 0) ∧ x ≠ 0 :=
      ⟨hV_cd, hV_orth, hx⟩
    rw [dite_eq_left hcond]
    exact ((Classical.choose_spec (existsUnique_sphereFlow hcond.1 hcond.2.1 hcond.2.2)).2.1 t
      ht).2.1

/-- Forward ODE derivative along `sphereFlow`. -/
theorem hasDerivAt_sphereFlow {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hV_cd : ContDiffOn ℝ 1 V {0}ᶜ) (hV_orth : ∀ x, x ≠ 0 → inner ℝ x (V x) = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasDerivAt (fun s ↦ sphereFlow V s x) (V (sphereFlow V t x)) t := by
  have hcond : ContDiffOn ℝ 1 V {0}ᶜ ∧ (∀ y, y ≠ 0 → inner ℝ y (V y) = 0) ∧ x ≠ 0 :=
    ⟨hV_cd, hV_orth, hx⟩
  have heq : (fun s ↦ sphereFlow V s x) =
      Classical.choose (existsUnique_sphereFlow hcond.1 hcond.2.1 hcond.2.2) := by
    ext s; dsimp only [sphereFlow]; rw [dite_eq_left hcond]
  have heq_t : Classical.choose (existsUnique_sphereFlow hcond.1 hcond.2.1 hcond.2.2) t =
      sphereFlow V t x := (congrFun heq t).symm
  rw [heq, ← heq_t]
  exact ((Classical.choose_spec (existsUnique_sphereFlow hcond.1 hcond.2.1 hcond.2.2)).2.1 t
    ht).2.2

/-- Homothety scaling `sphereFlow V t (c • x) = c • sphereFlow V (t / c) x` when `V` is
0-homogeneous. -/
theorem sphereFlow_homog {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hV_cd : ContDiffOn ℝ 1 V {0}ᶜ) (hV_orth : ∀ x, x ≠ 0 → inner ℝ x (V x) = 0)
    (hV_homog : ∀ {c : ℝ}, 0 < c → ∀ y, V (c • y) = V y)
    {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    sphereFlow V t (c • x) = c • sphereFlow V (t / c) x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero, sphereFlow_zero_pt, sphereFlow_zero_pt, smul_zero]
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    have hcond : ContDiffOn ℝ 1 V {0}ᶜ ∧ (∀ y, y ≠ 0 → inner ℝ y (V y) = 0) ∧ c • x ≠ 0 :=
      ⟨hV_cd, hV_orth, hcx⟩
    have hspec := Classical.choose_spec (existsUnique_sphereFlow hcond.1 hcond.2.1 hcond.2.2)
    let δ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ c • sphereFlow V (s / c) x
    have hδ0 : δ 0 = c • x := by
      dsimp only [δ]; rw [zero_div, sphereFlow_zero_time hV_cd hV_orth]
    have hδ_sol : ∀ s ∈ Ici (0 : ℝ), δ s ≠ 0 ∧ HasDerivWithinAt δ (V (δ s)) (Ici 0) s := by
      intro s hs
      have hsc : 0 ≤ s / c := div_nonneg hs hc.le
      refine ⟨?_, ?_⟩
      · intro h0
        have hn : ‖δ s‖ = c * ‖x‖ := by
          dsimp only [δ]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_sphereFlow hV_cd hV_orth hsc]
        rw [h0, norm_zero] at hn
        have : 0 < c * ‖x‖ := mul_pos hc (norm_pos_iff.mpr hx)
        linarith
      · have hdiv : HasDerivAt (fun r : ℝ ↦ r / c) c⁻¹ s := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id' s).div_const c
        have hcomp := (hasDerivAt_sphereFlow hV_cd hV_orth hsc hx).scomp s hdiv
        have hsmul := hcomp.const_smul c
        have hval : c • (c⁻¹ • V (sphereFlow V (s / c) x)) = V (δ s) := by
          dsimp only [δ]
          rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, hV_homog hc]
        rw [hval] at hsmul
        exact hsmul.hasDerivWithinAt
    have heq := hspec.2.2 δ hδ0 hδ_sol ht
    dsimp only [sphereFlow]
    rw [dite_eq_left hcond]
    exact heq.symm

/-- Grönwall time-$1$ Euler comparison `‖sphereFlow V 1 x - x - V x‖ ≤ (L * M) / ‖x‖` for a
0-homogeneous circle-tangent $C^1$ vector field `V`. -/
theorem norm_sphereFlow_one_sub_sub_field_le
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hV_cd : ContDiffOn ℝ 1 V {0}ᶜ) (hV_orth : ∀ x, x ≠ 0 → inner ℝ x (V x) = 0)
    (hV_homog : ∀ {c : ℝ}, 0 < c → ∀ y, V (c • y) = V y)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hV_bound : ∀ u, ‖u‖ = 1 → ‖V u‖ ≤ M)
    (hV_lip : ∀ u₁ u₂, ‖u₁‖ = 1 → ‖u₂‖ = 1 → ‖V u₁ - V u₂‖ ≤ L * ‖u₁ - u₂‖)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖sphereFlow V 1 x - x - V x‖ ≤ (L * M) / ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ sphereFlow V s x
  have hφ_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt φ (V (φ s)) s := fun s hs ↦
    hasDerivAt_sphereFlow hV_cd hV_orth hs hx
  have hφ_norm : ∀ s ∈ Ici (0 : ℝ), ‖φ s‖ = ‖x‖ := fun s hs ↦
    norm_sphereFlow hV_cd hV_orth hs x
  have hV_φ_bound : ∀ s ∈ Ici (0 : ℝ), ‖V (φ s)‖ ≤ M := by
    intro s hs
    have hun : ‖‖x‖⁻¹ • φ s‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), hφ_norm s hs,
        inv_mul_cancel₀ hx_pos.ne']
    rw [← hV_homog (inv_pos.mpr hx_pos)]
    exact hV_bound _ hun
  have hφ_disp : ∀ s ∈ Icc (0 : ℝ) 1, ‖φ s - x‖ ≤ M := by
    intro s hs
    have hd : ∀ t ∈ Icc (0 : ℝ) s, HasDerivWithinAt φ (V (φ t)) (Icc 0 s) t := fun t ht ↦
      (hφ_deriv t ht.1).hasDerivWithinAt
    have hb : ∀ t ∈ Icc (0 : ℝ) s, ‖V (φ t)‖ ≤ M := fun t ht ↦ hV_φ_bound t ht.1
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 s)
      ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    have hφ0 : φ 0 = x := sphereFlow_zero_time hV_cd hV_orth x
    rw [hφ0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmvt
    calc ‖φ s - x‖ ≤ M * s := hmvt
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hs.2 hM
      _ = M := mul_one M
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ φ s - x - s • V x
  let f' : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ V (φ s) - V x
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    intro s hs
    have hcφ : ContinuousAt φ s := (hφ_deriv s hs.1).continuousAt
    exact ((hcφ.sub continuousAt_const).sub
      (continuousAt_id.smul continuousAt_const)).continuousWithinAt
  have hf_deriv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Ici s) s := by
    intro s hs
    have hd1 : HasDerivAt (fun r : ℝ ↦ φ r - x) (V (φ s)) s := (hφ_deriv s hs.1).sub_const x
    have hd2 : HasDerivAt (fun r : ℝ ↦ r • V x) (V x) s := by
      simpa using (hasDerivAt_id' s).smul_const (V x)
    exact (hd1.sub hd2).hasDerivWithinAt
  have hf0 : ‖f 0‖ ≤ 0 := by
    dsimp only [f, φ]
    rw [sphereFlow_zero_time hV_cd hV_orth, sub_self, zero_smul, sub_zero, norm_zero]
  have hf'_bound : ∀ s ∈ Ico (0 : ℝ) 1, ‖f' s‖ ≤ 0 * ‖f s‖ + (L * M) / ‖x‖ := by
    intro s hs
    rw [zero_mul, zero_add]
    have hs_ici : s ∈ Ici (0 : ℝ) := hs.1
    have hu1 : ‖‖x‖⁻¹ • φ s‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), hφ_norm s hs_ici,
        inv_mul_cancel₀ hx_pos.ne']
    have hu2 : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_pos.ne']
    have hV_eq : f' s = V (‖x‖⁻¹ • φ s) - V (‖x‖⁻¹ • x) := by
      dsimp only [f']
      rw [hV_homog (inv_pos.mpr hx_pos), hV_homog (inv_pos.mpr hx_pos)]
    rw [hV_eq]
    calc ‖V (‖x‖⁻¹ • φ s) - V (‖x‖⁻¹ • x)‖
        ≤ L * ‖‖x‖⁻¹ • φ s - ‖x‖⁻¹ • x‖ := hV_lip _ _ hu1 hu2
      _ = L * (‖x‖⁻¹ * ‖φ s - x‖) := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)]
      _ ≤ L * (‖x‖⁻¹ * M) := by
          have := hφ_disp s ⟨hs.1, hs.2.le⟩
          gcongr
      _ = (L * M) / ‖x‖ := by ring
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_deriv hf0 hf'_bound
    (1 : ℝ) ⟨zero_le_one, le_rfl⟩
  rw [gronwallBound_K0] at hgr
  dsimp only [f, φ] at hgr
  simpa only [one_smul, sub_zero, zero_add, mul_one] using hgr

private theorem contDiffOn_ponceletField : ContDiffOn ℝ 1 ponceletField {0}ᶜ := by
  let toPi : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).comp toPi
  let coord1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).comp toPi
  let rotMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![-coord1, coord0])
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (-4 * coord1 (‖x‖⁻¹ • x)) • rotMap (‖x‖⁻¹ • x)
  have heq : EqOn ponceletField g {0}ᶜ := by
    intro x hx
    rw [mem_compl_singleton_iff] at hx
    rw [ponceletField_def, ite_eq_right_iff.mpr (fun hp ↦ (hx hp).elim)]
    dsimp only [g, coord1, coord0, rotMap, toPi]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have hnorm_cd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) {0}ᶜ :=
    fun x hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
  have hu_cd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹ • x) {0}ᶜ :=
    (hnorm_cd.inv fun x hx ↦ (norm_pos_iff.mpr hx).ne').smul contDiffOn_id
  have hg_cd : ContDiffOn ℝ 1 g {0}ᶜ :=
    (contDiffOn_const.mul (coord1.contDiff.comp_contDiffOn hu_cd)).smul
      (rotMap.contDiff.comp_contDiffOn hu_cd)
  exact hg_cd.congr heq

private theorem inner_self_ponceletField (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x (ponceletField x) = 0 := by
  by_cases hx : x = 0
  · rw [hx, inner_zero_left]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    rw [ponceletField_def, ite_eq_right_iff.mpr (fun hp ↦ (hx hp).elim)]
    dsimp only
    conv_lhs => arg 2; rw [hx_eq]
    rw [real_inner_smul_left, real_inner_smul_right]
    have h0 : inner ℝ (‖x‖⁻¹ • x)
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(‖x‖⁻¹ • x) 1, (‖x‖⁻¹ • x) 0]) = 0 :=
      inner_self_rot90 (‖x‖⁻¹ • x)
    rw [h0, mul_zero, mul_zero]

/-- Time-$t$ flow $\varphi_t$ ($t \ge 0$) of the homogeneous degree-zero vector field
$Y(x) = -\frac{4 \sin \alpha}{r} \frac{\partial}{\partial \alpha}$. -/
noncomputable def ponceletFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  sphereFlow ponceletField t x

/-- Definitional unfolding of `ponceletFlow`. -/
theorem ponceletFlow_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ponceletFlow t x = sphereFlow ponceletField t x := (rfl)

/-- Value of `ponceletFlow` at the origin. -/
@[simp]
theorem ponceletFlow_zero (t : ℝ) : ponceletFlow t 0 = 0 :=
  sphereFlow_zero_pt ponceletField t

/-- Initial condition `ponceletFlow 0 x = x`. -/
@[simp]
theorem ponceletFlow_zero_time (x : EuclideanSpace ℝ (Fin 2)) : ponceletFlow 0 x = x :=
  sphereFlow_zero_time contDiffOn_ponceletField (fun x _ ↦ inner_self_ponceletField x) x

/-- Norm preservation `‖ponceletFlow t x‖ = ‖x‖` for $t \ge 0$. -/
theorem norm_ponceletFlow {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ponceletFlow t x‖ = ‖x‖ :=
  norm_sphereFlow contDiffOn_ponceletField (fun x _ ↦ inner_self_ponceletField x) ht x

/-- ODE derivative $\frac{d}{dt}\varphi_t(x) = Y(\varphi_t(x))$ for $t \ge 0$ and $x \neq 0$. -/
theorem hasDerivAt_ponceletFlow {t : ℝ} (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasDerivAt (fun s ↦ ponceletFlow s x) (ponceletField (ponceletFlow t x)) t :=
  hasDerivAt_sphereFlow contDiffOn_ponceletField (fun x _ ↦ inner_self_ponceletField x) ht hx

/-- Homothety scaling $\varphi_t(c x) = c \, \varphi_{t/c}(x)$ for $c > 0$ and $t \ge 0$. -/
theorem ponceletFlow_homog {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    ponceletFlow t (c • x) = c • ponceletFlow (t / c) x :=
  sphereFlow_homog contDiffOn_ponceletField (fun x _ ↦ inner_self_ponceletField x)
    (fun hc' y ↦ ponceletField_homog_zero hc' y) hc ht x

/-- Lemma `lm:lastest`: there exist $C_4 > 0$ and $R_0 > 0$ such that
$\|\varphi_1(x) - x - Y(x)\| \le C_4 / \|x\|$ for all $\|x\| \ge R_0$. -/
theorem norm_ponceletFlow_one_sub_sub_ponceletField_le :
    ∃ C₄ > 0, ∃ R₀ > 0, ∀ {x : EuclideanSpace ℝ (Fin 2)}, R₀ ≤ ‖x‖ →
      ‖ponceletFlow 1 x - x - ponceletField x‖ ≤ C₄ / ‖x‖ := by
  refine ⟨32, by norm_num, 1, by norm_num, fun {x} hx ↦ ?_⟩
  have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
  have hbound : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ‖ponceletField u‖ ≤ 4 := by
    intro u hu
    have hune : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
    rw [ponceletField_def, ite_eq_right_iff.mpr (fun hp ↦ (hune hp).elim)]
    dsimp only
    rw [hu, inv_one, one_smul]
    change ‖(-4 * u 1) • rot90 u‖ ≤ 4
    rw [norm_smul, norm_rot90, hu, mul_one, Real.norm_eq_abs, abs_mul,
      show |-4| = (4 : ℝ) by norm_num]
    have hu1 : |u 1| ≤ 1 := (PiLp.norm_apply_le u 1).trans_eq hu
    linarith
  have hlip : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2), ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      ‖ponceletField u₁ - ponceletField u₂‖ ≤ 8 * ‖u₁ - u₂‖ := by
    intro u₁ u₂ hu₁ hu₂
    have hu1_ne : u₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₁; linarith
    have hu2_ne : u₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₂; linarith
    rw [ponceletField_def, ponceletField_def,
      ite_eq_right_iff.mpr (fun hp ↦ (hu1_ne hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (hu2_ne hp).elim)]
    dsimp only
    rw [hu₁, hu₂, inv_one, one_smul, one_smul]
    change ‖(-4 * u₁ 1) • rot90 u₁ - (-4 * u₂ 1) • rot90 u₂‖ ≤ 8 * ‖u₁ - u₂‖
    have hsplit : (-4 * u₁ 1) • rot90 u₁ - (-4 * u₂ 1) • rot90 u₂ =
        (-4 * (u₁ 1 - u₂ 1)) • rot90 u₁ + (-4 * u₂ 1) • rot90 (u₁ - u₂) := by
      rw [rot90_sub]; module
    have ht1 : ‖(-4 * (u₁ 1 - u₂ 1)) • rot90 u₁‖ ≤ 4 * ‖u₁ - u₂‖ := by
      rw [norm_smul, norm_rot90, hu₁, mul_one, Real.norm_eq_abs, abs_mul,
        show |-4| = (4 : ℝ) by norm_num]
      have h1 : |u₁ 1 - u₂ 1| ≤ ‖u₁ - u₂‖ := PiLp.norm_apply_le (u₁ - u₂) 1
      linarith
    have ht2 : ‖(-4 * u₂ 1) • rot90 (u₁ - u₂)‖ ≤ 4 * ‖u₁ - u₂‖ := by
      rw [norm_smul, norm_rot90, Real.norm_eq_abs, abs_mul, show |-4| = (4 : ℝ) by norm_num]
      have h2 : |u₂ 1| ≤ 1 := (PiLp.norm_apply_le u₂ 1).trans_eq hu₂
      calc 4 * |u₂ 1| * ‖u₁ - u₂‖ ≤ 4 * 1 * ‖u₁ - u₂‖ := by gcongr
        _ = 4 * ‖u₁ - u₂‖ := by ring
    calc ‖(-4 * u₁ 1) • rot90 u₁ - (-4 * u₂ 1) • rot90 u₂‖
        ≤ ‖(-4 * (u₁ 1 - u₂ 1)) • rot90 u₁‖ + ‖(-4 * u₂ 1) • rot90 (u₁ - u₂)‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ ≤ 4 * ‖u₁ - u₂‖ + 4 * ‖u₁ - u₂‖ := add_le_add ht1 ht2
      _ = 8 * ‖u₁ - u₂‖ := by ring
  have hmain := norm_sphereFlow_one_sub_sub_field_le contDiffOn_ponceletField
    (fun x _ ↦ inner_self_ponceletField x)
    (fun hc y ↦ ponceletField_homog_zero hc y) (by norm_num) (by norm_num) hbound hlip hx_ne
  rw [ponceletFlow_def]
  norm_num at hmain ⊢
  exact hmain

/-- Corollary `cor:est`: there exist $R > 0$ and $C_5 > 0$ such that
$\|P^2(x) - \varphi_1(x)\| \le C_5 / \|x\|$ for all $\|x\| \ge R$. -/
theorem norm_circlePonceletTwoStep_sub_ponceletFlow_one_le :
    ∃ R > 0, ∃ C₅ > 0, ∀ {x : EuclideanSpace ℝ (Fin 2)}, R ≤ ‖x‖ →
      ‖circlePonceletTwoStep
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 : ℝ), (0 : ℝ)])
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-1 : ℝ), (0 : ℝ)]) x -
        ponceletFlow 1 x‖ ≤ C₅ / ‖x‖ := by
  obtain ⟨C', hC', htan⟩ := norm_circlePonceletTwoStep_sub_sub_ponceletField_le
  obtain ⟨C₄, hC₄, R₀, hR₀, hflow⟩ := norm_ponceletFlow_one_sub_sub_ponceletField_le
  refine ⟨max 4 R₀, lt_of_lt_of_le (by norm_num) (le_max_left 4 R₀), C' + C₄, by linarith, ?_⟩
  intro x hx
  have hr4 : 4 ≤ ‖x‖ := le_trans (le_max_left 4 R₀) hx
  have hrR₀ : R₀ ≤ ‖x‖ := le_trans (le_max_right 4 R₀) hx
  have hxn : 0 < ‖x‖ := by linarith
  set u := ‖x‖⁻¹ • x
  have hun : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
  set α := Complex.arg ⟨u 0, u 1⟩
  have hx_polar : ‖x‖ • planarUnitVec α = x := by
    rw [planarUnitVec_complex_arg hun]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  have h1 := htan hr4 α
  rw [hx_polar] at h1
  have h2 := hflow hrR₀
  set P2 := circlePonceletTwoStep
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 : ℝ), (0 : ℝ)])
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-1 : ℝ), (0 : ℝ)]) x
  have hsplit : P2 - ponceletFlow 1 x =
      (P2 - x - ponceletField x) - (ponceletFlow 1 x - x - ponceletField x) := by abel
  calc ‖P2 - ponceletFlow 1 x‖
      ≤ ‖P2 - x - ponceletField x‖ + ‖ponceletFlow 1 x - x - ponceletField x‖ := by
          rw [hsplit]; exact norm_sub_le _ _
    _ ≤ C' / ‖x‖ + C₄ / ‖x‖ := add_le_add h1 h2
    _ = (C' + C₄) / ‖x‖ := by ring

end Papers.arxiv_2510_08370
