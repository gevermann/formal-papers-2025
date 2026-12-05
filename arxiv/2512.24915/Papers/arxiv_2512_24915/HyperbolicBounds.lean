module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Constants, Monotonicity, and Pointwise Bounds for the Melan Equation

This module develops under standard Lean axioms the exact hyperbolic auxiliary functions,
monotonicity properties, Green-kernel integral inequalities, maximum-principle coefficient bounds,
and concrete rational/transcendental estimates underlying the analysis of the simplified linear
model and the nonlinear Melan suspension-bridge boundary value problem.

## Main declarations

* `Papers.arxiv_2512_24915.melanSigmaDenom` and `Papers.arxiv_2512_24915.melanSigma`:
  the hyperbolic threshold function $\sigma(z) = \frac{3 z^3}{6 z \cosh z + 6 z - 12 \sinh z - z^3}$
  governing the uniform maximum principle for the nonlocal fourth-order operator.
* `Papers.arxiv_2512_24915.melanZeta`, `Papers.arxiv_2512_24915.melanTheta`,
  `Papers.arxiv_2512_24915.melanXi`, `Papers.arxiv_2512_24915.melanPhi`:
  auxiliary hyperbolic quantities arising in the explicit double-integral and pointwise kernel
  comparison for the Green function.
* `Papers.arxiv_2512_24915.melanSigmaDenom_gt_three_twentieths_pow_five`,
  `Papers.arxiv_2512_24915.sq_mul_melanSigma_lt_twenty`,
  `Papers.arxiv_2512_24915.strictAntiOn_sq_mul_melanSigma`,
  `Papers.arxiv_2512_24915.strictAntiOn_melanSigma`,
  `Papers.arxiv_2512_24915.melanSigmaDenom_le_poly_of_le_one`,
  `Papers.arxiv_2512_24915.four_mul_div_cube_melanSigma_ge_of_mul_sq_le_one`:
  positivity, strict antitonicity of $z \mapsto z^2 \sigma(z)$ and $z \mapsto \sigma(z)$ on
  $(0, \infty)$, the universal upper bound $z^2 \sigma(z) < 20$, and sharp Taylor-type polynomial
  bounds on $(0, 1]$.
* `Papers.arxiv_2512_24915.tanh_lt_self_of_pos`,
  `Papers.arxiv_2512_24915.tanh_nonneg_of_nonneg`,
  `Papers.arxiv_2512_24915.max_greenK_integral_bounds`,
  `Papers.arxiv_2512_24915.inv_eight_bound_lt_inv_max_greenK`:
  pointwise hyperbolic bounds used in the contraction-mapping estimates.
* `Papers.arxiv_2512_24915.melanXi_mul_sinh_ge`,
  `Papers.arxiv_2512_24915.melanXi_mul_sinh_sub_ge`,
  `Papers.arxiv_2512_24915.melan_phi_identity`,
  `Papers.arxiv_2512_24915.melan_coeff_ineq_left`,
  `Papers.arxiv_2512_24915.melan_coeff_ineq_right`:
  pointwise hyperbolic kernel inequalities establishing the sign of $y''$ and $y$ under
  $0 \le N \le \frac{4M}{L^3} \sigma(\sqrt{M} L)$.
* `Papers.arxiv_2512_24915.sag_span_uniqueness_threshold`,
  `Papers.arxiv_2512_24915.example51_sigma_threshold`,
  `Papers.arxiv_2512_24915.example61_waal_threshold_violated`,
  `Papers.arxiv_2512_24915.example62_sigma_threshold`, and
  `Papers.arxiv_2512_24915.example63_wollmann_threshold_violated`:
  transcendental bounds comparing $\pi$ and $\sigma$ against rational suspension-bridge design
  thresholds.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 2 (contraction bound), Section 3
  (definitions of $\sigma, \zeta, \theta, \xi, \varphi$ and maximum-principle kernel estimates),
  Section 4 (uniqueness contraction factor), Section 5 (sinusoidal benchmark verification), and
  Section 6 (sag-span ratio threshold $n \ge 1 / 15.32$ and bridge parameter bounds).

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2512_24915

/-! ### Private Mean-Value and Hyperbolic Helpers -/

section PrivateHelpers

/-- Mean-value positivity principle on $(0, \infty)$: if $f(0) = 0$ and $f'(x) > 0$ for all
$x > 0$, then $f(x) > 0$ for all $x > 0$. -/
private lemma pos_of_hasDerivAt_pos_Ici (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x > 0, 0 < f' x) {x : ℝ} (hx : 0 < x) :
    0 < f x := by
  have hmono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).hasDerivWithinAt)
      (fun y hy ↦ hpos y (by simpa [interior_Ici] using hy))
  have hlt := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx
  rwa [hf0] at hlt

/-- Mean-value nonnegativity principle on $[0, b]$: if $f(0) = 0$ and $f'(x) \ge 0$ on $[0, b]$,
then $f(x) \ge 0$ for all $x \in [0, b]$. -/
private lemma nonneg_of_hasDerivAt_nonneg_Icc (f f' : ℝ → ℝ) {b : ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Icc 0 b, 0 ≤ f' x) {x : ℝ}
    (hx0 : 0 ≤ x) (hxb : x ≤ b) : 0 ≤ f x := by
  have hb : 0 ≤ b := hx0.trans hxb
  have hmono : MonotoneOn f (Icc 0 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).hasDerivWithinAt)
      (fun y hy ↦ hnn y (interior_subset hy))
  have hle := hmono ⟨le_rfl, hb⟩ ⟨hx0, hxb⟩ hx0
  rwa [hf0] at hle

private lemma hasDerivAt_id_mul_cosh (x : ℝ) :
    HasDerivAt (fun t ↦ t * Real.cosh t) (Real.cosh x + x * Real.sinh x) x :=
  ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).congr_deriv (by ring)

private lemma hasDerivAt_id_mul_sinh (x : ℝ) :
    HasDerivAt (fun t ↦ t * Real.sinh t) (Real.sinh x + x * Real.cosh x) x :=
  ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_sinh x)).congr_deriv (by ring)

/-- For every $u > 0$, $u \cosh u - \sinh u > 0$. -/
private lemma mul_cosh_sub_sinh_pos {u : ℝ} (hu : 0 < u) :
    0 < u * Real.cosh u - Real.sinh u := by
  refine pos_of_hasDerivAt_pos_Ici (fun t ↦ t * Real.cosh t - Real.sinh t)
    (fun t ↦ t * Real.sinh t) (by simp)
    (fun t ↦ ?_) (fun t ht ↦ mul_pos ht (Real.sinh_pos_iff.mpr ht)) hu
  exact ((hasDerivAt_id_mul_cosh t).fun_sub (Real.hasDerivAt_sinh t)).congr_deriv (by ring)

/-- Half-angle factorization $\frac{z}{2} \sinh z - \cosh z + 1 =
2 \sinh(z/2) \bigl(\frac{z}{2} \cosh(z/2) - \sinh(z/2)\bigr)$. -/
private lemma half_mul_sinh_sub_cosh_add_one_eq (z : ℝ) :
    z / 2 * Real.sinh z - Real.cosh z + 1 =
      2 * Real.sinh (z / 2) * (z / 2 * Real.cosh (z / 2) - Real.sinh (z / 2)) := by
  have hz : z = 2 * (z / 2) := by ring
  have hs : Real.sinh z = 2 * Real.sinh (z / 2) * Real.cosh (z / 2) := by
    conv_lhs => rw [hz]
    exact Real.sinh_two_mul (z / 2)
  have hc : Real.cosh z = Real.cosh (z / 2) ^ 2 + Real.sinh (z / 2) ^ 2 := by
    conv_lhs => rw [hz]
    exact Real.cosh_two_mul (z / 2)
  rw [hs, hc]
  linear_combination -(Real.cosh_sq_sub_sinh_sq (z / 2))

private lemma half_mul_sinh_sub_cosh_add_one_pos {z : ℝ} (hz : z ≠ 0) :
    0 < z / 2 * Real.sinh z - Real.cosh z + 1 := by
  rw [half_mul_sinh_sub_cosh_add_one_eq]
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hu : 0 < -(z / 2) := by linarith
    have hp1 : 0 < Real.sinh (-(z / 2)) := Real.sinh_pos_iff.mpr hu
    have hp2 : 0 < -(z / 2) * Real.cosh (-(z / 2)) - Real.sinh (-(z / 2)) :=
      mul_cosh_sub_sinh_pos hu
    rw [Real.cosh_neg, Real.sinh_neg] at hp2
    rw [Real.sinh_neg] at hp1
    nlinarith
  · have hu : 0 < z / 2 := half_pos hgt
    exact mul_pos (mul_pos zero_lt_two (Real.sinh_pos_iff.mpr hu)) (mul_cosh_sub_sinh_pos hu)

private lemma half_mul_sinh_sub_cosh_add_one_nonneg (z : ℝ) :
    0 ≤ z / 2 * Real.sinh z - Real.cosh z + 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · exact (half_mul_sinh_sub_cosh_add_one_pos hz).le

/-- Addition-law decomposition $\sinh(a + b) - \sinh a - \sinh b =
\sinh a (\cosh b - 1) + \sinh b (\cosh a - 1)$. -/
private lemma sinh_add_sub_sinh_sub_sinh (a b : ℝ) :
    Real.sinh (a + b) - Real.sinh a - Real.sinh b =
      Real.sinh a * (Real.cosh b - 1) + Real.sinh b * (Real.cosh a - 1) := by
  rw [Real.sinh_add]
  ring

end PrivateHelpers

/-! ### Core Hyperbolic Constants and Auxiliary Functions -/

section Definitions

/-- Denominator $6 z \cosh z + 6 z - 12 \sinh z - z^3$ of the Melan maximum-principle threshold
function $\sigma(z)$. -/
noncomputable def melanSigmaDenom (z : ℝ) : ℝ :=
  6 * z * Real.cosh z + 6 * z - 12 * Real.sinh z - z ^ 3

/-- Definitional unfolding of `melanSigmaDenom`. -/
lemma melanSigmaDenom_def (z : ℝ) :
    melanSigmaDenom z = 6 * z * Real.cosh z + 6 * z - 12 * Real.sinh z - z ^ 3 :=
  rfl

/-- Hyperbolic threshold function
$\sigma(z) = \frac{3 z^3}{6 z \cosh z + 6 z - 12 \sinh z - z^3}$ governing the uniform maximum
principle of the nonlocal fourth-order Melan operator. -/
noncomputable def melanSigma (z : ℝ) : ℝ :=
  3 * z ^ 3 / melanSigmaDenom z

/-- Definitional unfolding of `melanSigma`. -/
lemma melanSigma_def (z : ℝ) : melanSigma z = 3 * z ^ 3 / melanSigmaDenom z :=
  rfl

/-- Explicit double integral $\zeta_{M, L} = \int_0^L \int_0^L G(x, s)\,ds\,dx$ of the fourth-order
Green function on $[0, L]^2$. -/
noncomputable def melanZeta (M L : ℝ) : ℝ :=
  ((√M * L) ^ 3 * Real.sinh (√M * L) + 24 * (Real.cosh (√M * L) - 1) -
      12 * (√M * L) * Real.sinh (√M * L)) /
    (12 * M ^ 2 * √M * Real.sinh (√M * L))

/-- Definitional unfolding of `melanZeta`. -/
lemma melanZeta_def (M L : ℝ) :
    melanZeta M L =
      ((√M * L) ^ 3 * Real.sinh (√M * L) + 24 * (Real.cosh (√M * L) - 1) -
          12 * (√M * L) * Real.sinh (√M * L)) /
        (12 * M ^ 2 * √M * Real.sinh (√M * L)) :=
  rfl

/-- Auxiliary hyperbolic profile $\theta(s) = \sinh(\sqrt{M} L) - \sinh(\sqrt{M}(L - s)) -
\sinh(\sqrt{M} s)$ representing $M \sinh(\sqrt{M} L) \int_0^L G_M(s, t)\,dt$. -/
noncomputable def melanTheta (M L s : ℝ) : ℝ :=
  Real.sinh (√M * L) - Real.sinh (√M * (L - s)) - Real.sinh (√M * s)

/-- Definitional unfolding of `melanTheta`. -/
lemma melanTheta_def (M L s : ℝ) :
    melanTheta M L s = Real.sinh (√M * L) - Real.sinh (√M * (L - s)) - Real.sinh (√M * s) :=
  rfl

/-- Auxiliary hyperbolic constant $\xi_{M, L} = \frac{\sqrt{M} L}{2} \sinh(\sqrt{M} L) -
\cosh(\sqrt{M} L) + 1$. -/
noncomputable def melanXi (M L : ℝ) : ℝ :=
  √M * L / 2 * Real.sinh (√M * L) - Real.cosh (√M * L) + 1

/-- Definitional unfolding of `melanXi`. -/
lemma melanXi_def (M L : ℝ) :
    melanXi M L = √M * L / 2 * Real.sinh (√M * L) - Real.cosh (√M * L) + 1 :=
  rfl

/-- Auxiliary numerator function $\varphi(x) = 12 \xi [\sinh(\sqrt{M} L) + \sinh(\sqrt{M}(L - x))
- \sinh(\sqrt{M} x)] - (\sqrt{M} L)^3 \sinh(\sqrt{M} L) \sinh(\sqrt{M}(L - x))$ comparing the
nonlocal and local Green-kernel weights. -/
noncomputable def melanPhi (M L x : ℝ) : ℝ :=
  12 * melanXi M L * (Real.sinh (√M * L) + Real.sinh (√M * (L - x)) - Real.sinh (√M * x)) -
    (√M * L) ^ 3 * Real.sinh (√M * L) * Real.sinh (√M * (L - x))

/-- Definitional unfolding of `melanPhi`. -/
lemma melanPhi_def (M L x : ℝ) :
    melanPhi M L x =
      12 * melanXi M L * (Real.sinh (√M * L) + Real.sinh (√M * (L - x)) - Real.sinh (√M * x)) -
        (√M * L) ^ 3 * Real.sinh (√M * L) * Real.sinh (√M * (L - x)) :=
  rfl

@[simp, grind =]
lemma melanSigmaDenom_zero : melanSigmaDenom 0 = 0 := by simp [melanSigmaDenom]

@[simp, grind =]
lemma melanSigma_zero : melanSigma 0 = 0 := by simp [melanSigma]

@[simp, grind =]
lemma melanTheta_zero_right (M L : ℝ) : melanTheta M L 0 = 0 := by simp [melanTheta]

@[simp, grind =]
lemma melanTheta_self_right (M L : ℝ) : melanTheta M L L = 0 := by simp [melanTheta]

@[simp, grind =]
lemma melanXi_zero_left (L : ℝ) : melanXi 0 L = 0 := by simp [melanXi]

@[simp, grind =]
lemma melanXi_zero_right (M : ℝ) : melanXi M 0 = 0 := by simp [melanXi]

@[simp, grind =]
lemma melanPhi_self_right (M L : ℝ) : melanPhi M L L = 0 := by simp [melanPhi]

end Definitions

/-! ### Positivity, Strict Monotonicity, and Bounds on `melanSigma` -/

section MelanSigmaBounds

private lemma hasDerivAt_six_mul_cosh (x : ℝ) :
    HasDerivAt (fun t ↦ 6 * t * Real.cosh t) (6 * Real.cosh x + 6 * x * Real.sinh x) x :=
  (((hasDerivAt_id' x).const_mul 6).fun_mul (Real.hasDerivAt_cosh x)).congr_deriv (by ring)

private lemma hasDerivAt_six_mul_sinh (x : ℝ) :
    HasDerivAt (fun t ↦ 6 * t * Real.sinh t) (6 * Real.sinh x + 6 * x * Real.cosh x) x :=
  (((hasDerivAt_id' x).const_mul 6).fun_mul (Real.hasDerivAt_sinh x)).congr_deriv (by ring)

private lemma hasDerivAt_melanSigmaDenom (z : ℝ) :
    HasDerivAt melanSigmaDenom
      (6 * z * Real.sinh z - 6 * Real.cosh z + 6 - 3 * z ^ 2) z := by
  change HasDerivAt (fun s ↦ 6 * s * Real.cosh s + 6 * s - 12 * Real.sinh s - s ^ 3) _ z
  refine (((((hasDerivAt_six_mul_cosh z).fun_add
    ((hasDerivAt_id' z).const_mul 6)).fun_sub
    ((Real.hasDerivAt_sinh z).const_mul 12)).fun_sub (hasDerivAt_pow 3 z))).congr_deriv ?_
  push_cast; ring

/-- Strict fifth-order lower bound $\frac{3}{20} z^5 < 6 z \cosh z + 6 z - 12 \sinh z - z^3$
for every $z > 0$. -/
theorem melanSigmaDenom_gt_three_twentieths_pow_five {z : ℝ} (hz : 0 < z) :
    3 / 20 * z ^ 5 < melanSigmaDenom z := by
  have hq : ∀ t > 0, 0 < 2 * Real.cosh t - 2 - t ^ 2 := by
    intro t ht
    refine pos_of_hasDerivAt_pos_Ici (fun s ↦ 2 * Real.cosh s - 2 - s ^ 2)
      (fun s ↦ 2 * (Real.sinh s - s))
      (by norm_num [Real.cosh_zero]) (fun s ↦ ?_) (fun s hs ↦ ?_) ht
    · refine ((((Real.hasDerivAt_cosh s).const_mul 2).sub_const 2).fun_sub
        (hasDerivAt_pow 2 s)).congr_deriv ?_
      push_cast; ring
    · linarith [Real.self_lt_sinh_iff.mpr hs]
  have hr1 : ∀ t > 0,
      0 < 6 * t * Real.sinh t - 6 * Real.cosh t + 6 - 3 * t ^ 2 - 3 / 4 * t ^ 4 := by
    intro t ht
    refine pos_of_hasDerivAt_pos_Ici
      (fun s ↦ 6 * s * Real.sinh s - 6 * Real.cosh s + 6 - 3 * s ^ 2 - 3 / 4 * s ^ 4)
      (fun s ↦ 3 * s * (2 * Real.cosh s - 2 - s ^ 2))
      (by norm_num [Real.cosh_zero, Real.sinh_zero]) (fun s ↦ ?_) (fun s hs ↦ ?_) ht
    · refine (((((hasDerivAt_six_mul_sinh s).fun_sub
          ((Real.hasDerivAt_cosh s).const_mul 6)).add_const 6).fun_sub
          ((hasDerivAt_pow 2 s).const_mul 3)).fun_sub
          ((hasDerivAt_pow 4 s).const_mul (3 / 4 : ℝ))).congr_deriv ?_
      push_cast; ring
    · exact mul_pos (mul_pos (by norm_num) hs) (hq s hs)
  have hr0 : 0 < melanSigmaDenom z - 3 / 20 * z ^ 5 := by
    refine pos_of_hasDerivAt_pos_Ici (fun s ↦ melanSigmaDenom s - 3 / 20 * s ^ 5)
      (fun s ↦ 6 * s * Real.sinh s - 6 * Real.cosh s + 6 - 3 * s ^ 2 - 3 / 4 * s ^ 4)
      (by simp) (fun s ↦ ?_) hr1 hz
    refine ((hasDerivAt_melanSigmaDenom s).fun_sub
      ((hasDerivAt_pow 5 s).const_mul (3 / 20 : ℝ))).congr_deriv ?_
    push_cast; ring
  linarith

/-- The denominator `melanSigmaDenom z` is strictly positive for all $z > 0$. -/
theorem melanSigmaDenom_pos {z : ℝ} (hz : 0 < z) : 0 < melanSigmaDenom z :=
  lt_trans (by positivity) (melanSigmaDenom_gt_three_twentieths_pow_five hz)

/-- The denominator `melanSigmaDenom z` is nonzero for all $z > 0$. -/
lemma melanSigmaDenom_ne_zero {z : ℝ} (hz : 0 < z) : melanSigmaDenom z ≠ 0 :=
  (melanSigmaDenom_pos hz).ne'

/-- The threshold function `melanSigma z` is strictly positive for all $z > 0$. -/
theorem melanSigma_pos {z : ℝ} (hz : 0 < z) : 0 < melanSigma z :=
  div_pos (by positivity) (melanSigmaDenom_pos hz)

/-- The threshold function `melanSigma z` is nonzero for all $z > 0$. -/
lemma melanSigma_ne_zero {z : ℝ} (hz : 0 < z) : melanSigma z ≠ 0 :=
  (melanSigma_pos hz).ne'

/-- Universal strict upper bound $z^2 \sigma(z) < 20$ for every $z > 0$. -/
theorem sq_mul_melanSigma_lt_twenty {z : ℝ} (hz : 0 < z) : z ^ 2 * melanSigma z < 20 := by
  have hd : 0 < melanSigmaDenom z := melanSigmaDenom_pos hz
  have h5 := melanSigmaDenom_gt_three_twentieths_pow_five hz
  rw [melanSigma_def, ← mul_div_assoc, div_lt_iff₀ hd]
  linarith

/-- Universal upper bound $z^2 \sigma(z) \le 20$ for every $z > 0$. -/
theorem sq_mul_melanSigma_le_twenty {z : ℝ} (hz : 0 < z) : z ^ 2 * melanSigma z ≤ 20 :=
  (sq_mul_melanSigma_lt_twenty hz).le

/-- The function $z \mapsto \mathrm{melanSigmaDenom}(z) / z^5$ is strictly increasing on
$(0, \infty)$. -/
private lemma strictMonoOn_melanSigmaDenom_div_pow_five :
    StrictMonoOn (fun z ↦ melanSigmaDenom z / z ^ 5) (Ioi 0) := by
  have hH_pos : ∀ z > 0,
      0 < 6 * (z ^ 2 * Real.sinh z) - 36 * (z * Real.cosh z) + 60 * Real.sinh z +
        2 * z ^ 3 - 24 * z := by
    intro z hz
    refine pos_of_hasDerivAt_pos_Ici
      (fun t ↦ 6 * (t ^ 2 * Real.sinh t) - 36 * (t * Real.cosh t) + 60 * Real.sinh t +
        2 * t ^ 3 - 24 * t)
      (fun t ↦ 6 * t ^ 2 * Real.cosh t - 24 * t * Real.sinh t + 24 * Real.cosh t +
        6 * t ^ 2 - 24)
      (by simp) (fun t ↦ ?_) (fun t ht ↦ ?_) hz
    · refine (((((((hasDerivAt_pow 2 t).fun_mul (Real.hasDerivAt_sinh t)).const_mul 6).fun_sub
          ((hasDerivAt_id_mul_cosh t).const_mul 36)).fun_add
          ((Real.hasDerivAt_sinh t).const_mul 60)).fun_add
          ((hasDerivAt_pow 3 t).const_mul 2)).fun_sub
          ((hasDerivAt_id' t).const_mul 24)).congr_deriv ?_
      push_cast; ring
    · have ht2 : t = 2 * (t / 2) := by ring
      have hs : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
        conv_lhs => rw [ht2]
        exact Real.sinh_two_mul (t / 2)
      have hc : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
        conv_lhs => rw [ht2]
        exact Real.cosh_two_mul (t / 2)
      have hsq_id :
          6 * t ^ 2 * Real.cosh t - 24 * t * Real.sinh t + 24 * Real.cosh t + 6 * t ^ 2 - 24 =
            48 * (t / 2 * Real.cosh (t / 2) - Real.sinh (t / 2)) ^ 2 := by
        rw [hs, hc]
        linear_combination -24 * ((t / 2) ^ 2 - 1) * Real.cosh_sq_sub_sinh_sq (t / 2)
      rw [hsq_id]
      have hbase : 0 < t / 2 * Real.cosh (t / 2) - Real.sinh (t / 2) :=
        mul_cosh_sub_sinh_pos (half_pos ht)
      positivity
  have hderiv : ∀ z > 0,
      HasDerivAt (fun t ↦ melanSigmaDenom t / t ^ 5)
        ((6 * (z ^ 2 * Real.sinh z) - 36 * (z * Real.cosh z) + 60 * Real.sinh z +
            2 * z ^ 3 - 24 * z) / z ^ 6) z := by
    intro z hz
    have hz5 : z ^ 5 ≠ 0 := pow_ne_zero 5 hz.ne'
    refine ((hasDerivAt_melanSigmaDenom z).fun_div (hasDerivAt_pow 5 z) hz5).congr_deriv ?_
    rw [melanSigmaDenom_def]
    push_cast
    field_simp [hz.ne']
    ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (f := fun t ↦ melanSigmaDenom t / t ^ 5)
    (f' := fun z ↦ (6 * (z ^ 2 * Real.sinh z) - 36 * (z * Real.cosh z) + 60 * Real.sinh z +
      2 * z ^ 3 - 24 * z) / z ^ 6)
    (fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)
  · rw [interior_Ioi] at hz
    exact (hderiv z hz).hasDerivWithinAt
  · rw [interior_Ioi] at hz
    exact div_pos (hH_pos z hz) (pow_pos hz 6)

/-- The scaled threshold function $z \mapsto z^2 \sigma(z)$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_sq_mul_melanSigma :
    StrictAntiOn (fun z ↦ z ^ 2 * melanSigma z) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hgx_pos : 0 < melanSigmaDenom x / x ^ 5 :=
    div_pos (melanSigmaDenom_pos hx0) (pow_pos hx0 5)
  have hlt : melanSigmaDenom x / x ^ 5 < melanSigmaDenom y / y ^ 5 :=
    strictMonoOn_melanSigmaDenom_div_pow_five hx hy hxy
  have hrew : ∀ {t : ℝ}, 0 < t → t ^ 2 * melanSigma t = 3 / (melanSigmaDenom t / t ^ 5) := by
    intro t ht
    rw [melanSigma_def]
    field_simp [melanSigmaDenom_ne_zero ht, ht.ne']
  rw [hrew hy0, hrew hx0]
  exact div_lt_div_of_pos_left zero_lt_three hgx_pos hlt

/-- The scaled threshold function $z \mapsto z^2 \sigma(z)$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_sq_mul_melanSigma :
    AntitoneOn (fun z ↦ z ^ 2 * melanSigma z) (Ioi 0) :=
  strictAntiOn_sq_mul_melanSigma.antitoneOn

/-- The threshold function $\sigma$ itself is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_melanSigma : StrictAntiOn melanSigma (Ioi 0) := by
  intro x hx y hy hxy
  have hy0 : 0 < y := hy
  have hsq : y ^ 2 * melanSigma y < x ^ 2 * melanSigma x :=
    strictAntiOn_sq_mul_melanSigma hx hy hxy
  have hxy2 : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [show 0 < x from hx]) hxy
  have hmul : x ^ 2 * melanSigma y < y ^ 2 * melanSigma y :=
    mul_lt_mul_of_pos_right hxy2 (melanSigma_pos hy0)
  exact lt_of_mul_lt_mul_left (lt_trans hmul hsq) (sq_nonneg x)

/-- The threshold function $\sigma$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_melanSigma : AntitoneOn melanSigma (Ioi 0) :=
  strictAntiOn_melanSigma.antitoneOn

/-- Dimensionless rescaling $\frac{4 M}{L^3} \sigma(\sqrt{M} L) =
\frac{4}{L^5} (\sqrt{M} L)^2 \sigma(\sqrt{M} L)$ for $M \ge 0$ and $L \ne 0$. -/
theorem four_mul_div_cube_melanSigma {M L : ℝ} (hM : 0 ≤ M) (hL : L ≠ 0) :
    4 * M / L ^ 3 * melanSigma (√M * L) =
      4 / L ^ 5 * ((√M * L) ^ 2 * melanSigma (√M * L)) := by
  rw [mul_pow, Real.sq_sqrt hM]
  field_simp [hL]

/-- Strict universal upper bound $\frac{4 M}{L^3} \sigma(\sqrt{M} L) < \frac{80}{L^5}$ for all
$M > 0$ and $L > 0$. -/
theorem four_mul_div_cube_melanSigma_lt {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    4 * M / L ^ 3 * melanSigma (√M * L) < 80 / L ^ 5 := by
  have hz : 0 < √M * L := mul_pos (Real.sqrt_pos.mpr hM) hL
  rw [four_mul_div_cube_melanSigma hM.le hL.ne']
  have hlt := sq_mul_melanSigma_lt_twenty hz
  have hfac : 0 < 4 / L ^ 5 := by positivity
  calc
    4 / L ^ 5 * ((√M * L) ^ 2 * melanSigma (√M * L)) < 4 / L ^ 5 * 20 :=
      mul_lt_mul_of_pos_left hlt hfac
    _ = 80 / L ^ 5 := by ring

/-- Universal upper bound $\frac{4 M}{L^3} \sigma(\sqrt{M} L) \le \frac{80}{L^5}$ for all
$M > 0$ and $L > 0$. -/
theorem four_mul_div_cube_melanSigma_le {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    4 * M / L ^ 3 * melanSigma (√M * L) ≤ 80 / L ^ 5 :=
  (four_mul_div_cube_melanSigma_lt hM hL).le

/-- Sharp polynomial upper bound on `melanSigmaDenom z` over $[0, 1]$:
$\mathrm{melanSigmaDenom}(z) \le \frac{3}{20} z^5 + \frac{1}{168} z^7 + \frac{1}{8640} z^9 +
\frac{1}{30000} z^{10}$. -/
theorem melanSigmaDenom_le_poly_of_le_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    melanSigmaDenom z ≤
      3 / 20 * z ^ 5 + 1 / 168 * z ^ 7 + 1 / 8640 * z ^ 9 + 1 / 30000 * z ^ 10 := by
  have hsinh_le : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 63 / 25 - Real.sinh t := fun t ht ↦ by
    have hle1 : Real.sinh t ≤ Real.sinh 1 := Real.sinh_le_sinh.mpr ht.2
    have hexp : Real.sinh 1 < 3 / 2 := by
      rw [Real.sinh_eq]; linarith [Real.exp_one_lt_three, Real.exp_pos (-1)]
    linarith
  have hr6 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + 63 / 25 * t - Real.cosh t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg_Icc (fun s ↦ 1 + 63 / 25 * s - Real.cosh s)
      (fun s ↦ 63 / 25 - Real.sinh s) (by norm_num [Real.cosh_zero])
      (fun s ↦ ((((hasDerivAt_id' s).const_mul (63 / 25 : ℝ)).const_add 1).fun_sub
        (Real.hasDerivAt_cosh s)).congr_deriv (by ring)) hsinh_le ht.1 ht.2
  have hr5 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t + 63 / 50 * t ^ 2 - Real.sinh t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg_Icc (fun s ↦ s + 63 / 50 * s ^ 2 - Real.sinh s)
      (fun s ↦ 1 + 63 / 25 * s - Real.cosh s) (by norm_num [Real.sinh_zero])
      (fun s ↦ (((hasDerivAt_id' s).fun_add ((hasDerivAt_pow 2 s).const_mul (63 / 50 : ℝ))).fun_sub
        (Real.hasDerivAt_sinh s)).congr_deriv (by push_cast; ring)) hr6 ht.1 ht.2
  have hr4 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + 1 / 2 * t ^ 2 + 21 / 50 * t ^ 3 - Real.cosh t :=
    fun t ht ↦ nonneg_of_hasDerivAt_nonneg_Icc
      (fun s ↦ 1 + 1 / 2 * s ^ 2 + 21 / 50 * s ^ 3 - Real.cosh s)
      (fun s ↦ s + 63 / 50 * s ^ 2 - Real.sinh s) (by norm_num [Real.cosh_zero])
      (fun s ↦ (((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).const_add 1).fun_add
        ((hasDerivAt_pow 3 s).const_mul (21 / 50 : ℝ))).fun_sub
        (Real.hasDerivAt_cosh s)).congr_deriv (by push_cast; ring)) hr5 ht.1 ht.2
  have hr3 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t + 1 / 6 * t ^ 3 + 21 / 200 * t ^ 4 - Real.sinh t :=
    fun t ht ↦ nonneg_of_hasDerivAt_nonneg_Icc
      (fun s ↦ s + 1 / 6 * s ^ 3 + 21 / 200 * s ^ 4 - Real.sinh s)
      (fun s ↦ 1 + 1 / 2 * s ^ 2 + 21 / 50 * s ^ 3 - Real.cosh s) (by norm_num [Real.sinh_zero])
      (fun s ↦ ((((hasDerivAt_id' s).fun_add ((hasDerivAt_pow 3 s).const_mul (1 / 6 : ℝ))).fun_add
        ((hasDerivAt_pow 4 s).const_mul (21 / 200 : ℝ))).fun_sub
        (Real.hasDerivAt_sinh s)).congr_deriv (by push_cast; ring)) hr4 ht.1 ht.2
  have hr2 : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ 1 + 1 / 2 * t ^ 2 + 1 / 24 * t ^ 4 + 21 / 1000 * t ^ 5 - Real.cosh t :=
    fun t ht ↦ nonneg_of_hasDerivAt_nonneg_Icc
      (fun s ↦ 1 + 1 / 2 * s ^ 2 + 1 / 24 * s ^ 4 + 21 / 1000 * s ^ 5 - Real.cosh s)
      (fun s ↦ s + 1 / 6 * s ^ 3 + 21 / 200 * s ^ 4 - Real.sinh s) (by norm_num [Real.cosh_zero])
      (fun s ↦ ((((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).const_add 1).fun_add
        ((hasDerivAt_pow 4 s).const_mul (1 / 24 : ℝ))).fun_add
        ((hasDerivAt_pow 5 s).const_mul (21 / 1000 : ℝ))).fun_sub
        (Real.hasDerivAt_cosh s)).congr_deriv (by push_cast; ring)) hr3 ht.1 ht.2
  have hr1 : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ t + 1 / 6 * t ^ 3 + 1 / 120 * t ^ 5 + 7 / 2000 * t ^ 6 - Real.sinh t :=
    fun t ht ↦ nonneg_of_hasDerivAt_nonneg_Icc
      (fun s ↦ s + 1 / 6 * s ^ 3 + 1 / 120 * s ^ 5 + 7 / 2000 * s ^ 6 - Real.sinh s)
      (fun s ↦ 1 + 1 / 2 * s ^ 2 + 1 / 24 * s ^ 4 + 21 / 1000 * s ^ 5 - Real.cosh s)
      (by norm_num [Real.sinh_zero])
      (fun s ↦ (((((hasDerivAt_id' s).fun_add ((hasDerivAt_pow 3 s).const_mul (1 / 6 : ℝ))).fun_add
        ((hasDerivAt_pow 5 s).const_mul (1 / 120 : ℝ))).fun_add
        ((hasDerivAt_pow 6 s).const_mul (7 / 2000 : ℝ))).fun_sub
        (Real.hasDerivAt_sinh s)).congr_deriv (by push_cast; ring)) hr2 ht.1 ht.2
  have hr0 : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ 1 + 1 / 2 * t ^ 2 + 1 / 24 * t ^ 4 + 1 / 720 * t ^ 6 + 1 / 2000 * t ^ 7 -
        Real.cosh t :=
    fun t ht ↦ nonneg_of_hasDerivAt_nonneg_Icc
      (fun s ↦ 1 + 1 / 2 * s ^ 2 + 1 / 24 * s ^ 4 + 1 / 720 * s ^ 6 + 1 / 2000 * s ^ 7 -
        Real.cosh s)
      (fun s ↦ s + 1 / 6 * s ^ 3 + 1 / 120 * s ^ 5 + 7 / 2000 * s ^ 6 - Real.sinh s)
      (by norm_num [Real.cosh_zero])
      (fun s ↦ (((((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).const_add 1).fun_add
        ((hasDerivAt_pow 4 s).const_mul (1 / 24 : ℝ))).fun_add
        ((hasDerivAt_pow 6 s).const_mul (1 / 720 : ℝ))).fun_add
        ((hasDerivAt_pow 7 s).const_mul (1 / 2000 : ℝ))).fun_sub
        (Real.hasDerivAt_cosh s)).congr_deriv (by push_cast; ring)) hr1 ht.1 ht.2
  have hP1 : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ 3 / 4 * t ^ 4 + 1 / 24 * t ^ 6 + 1 / 960 * t ^ 8 + 1 / 3000 * t ^ 9 -
        (6 * t * Real.sinh t - 6 * Real.cosh t + 6 - 3 * t ^ 2) := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg_Icc
      (fun s ↦ 3 / 4 * s ^ 4 + 1 / 24 * s ^ 6 + 1 / 960 * s ^ 8 + 1 / 3000 * s ^ 9 -
        (6 * s * Real.sinh s - 6 * Real.cosh s + 6 - 3 * s ^ 2))
      (fun s ↦ 6 * s *
        (1 + 1 / 2 * s ^ 2 + 1 / 24 * s ^ 4 + 1 / 720 * s ^ 6 + 1 / 2000 * s ^ 7 - Real.cosh s))
      (by norm_num [Real.cosh_zero, Real.sinh_zero])
      (fun s ↦ (((((((hasDerivAt_pow 4 s).const_mul (3 / 4 : ℝ)).fun_add
          ((hasDerivAt_pow 6 s).const_mul (1 / 24 : ℝ))).fun_add
          ((hasDerivAt_pow 8 s).const_mul (1 / 960 : ℝ))).fun_add
          ((hasDerivAt_pow 9 s).const_mul (1 / 3000 : ℝ))).fun_sub
          (((((hasDerivAt_six_mul_sinh s).fun_sub
            ((Real.hasDerivAt_cosh s).const_mul 6)).add_const 6).fun_sub
            ((hasDerivAt_pow 2 s).const_mul 3))))).congr_deriv (by push_cast; ring))
      (fun s hs ↦ mul_nonneg (by linarith [hs.1]) (hr0 s hs)) ht.1 ht.2
  have hP0 : 0 ≤ 3 / 20 * z ^ 5 + 1 / 168 * z ^ 7 + 1 / 8640 * z ^ 9 + 1 / 30000 * z ^ 10 -
      melanSigmaDenom z :=
    nonneg_of_hasDerivAt_nonneg_Icc
      (fun s ↦ 3 / 20 * s ^ 5 + 1 / 168 * s ^ 7 + 1 / 8640 * s ^ 9 + 1 / 30000 * s ^ 10 -
        melanSigmaDenom s)
      (fun s ↦ 3 / 4 * s ^ 4 + 1 / 24 * s ^ 6 + 1 / 960 * s ^ 8 + 1 / 3000 * s ^ 9 -
        (6 * s * Real.sinh s - 6 * Real.cosh s + 6 - 3 * s ^ 2))
      (by simp)
      (fun s ↦ (((((((hasDerivAt_pow 5 s).const_mul (3 / 20 : ℝ)).fun_add
          ((hasDerivAt_pow 7 s).const_mul (1 / 168 : ℝ))).fun_add
          ((hasDerivAt_pow 9 s).const_mul (1 / 8640 : ℝ))).fun_add
          ((hasDerivAt_pow 10 s).const_mul (1 / 30000 : ℝ))).fun_sub
          (hasDerivAt_melanSigmaDenom s))).congr_deriv (by push_cast; ring))
      hP1 hz0 hz1
  linarith

/-- Rational lower bound on `melanSigma z` for $z \in (0, 1]$. -/
theorem melanSigma_ge_of_le_one {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    3 / (3 / 20 * z ^ 2 + 1 / 168 * z ^ 4 + 1 / 8640 * z ^ 6 + 1 / 30000 * z ^ 7) ≤
      melanSigma z := by
  have hd : 0 < melanSigmaDenom z := melanSigmaDenom_pos hz0
  have hpoly : melanSigmaDenom z ≤
      z ^ 3 * (3 / 20 * z ^ 2 + 1 / 168 * z ^ 4 + 1 / 8640 * z ^ 6 + 1 / 30000 * z ^ 7) := by
    linarith [melanSigmaDenom_le_poly_of_le_one hz0.le hz1]
  rw [melanSigma_def, div_le_div_iff₀ (by positivity) hd]
  nlinarith [pow_pos hz0 3]

/-- Rational lower bound on $z^2 \sigma(z)$ for $z \in (0, 1]$. -/
theorem sq_mul_melanSigma_ge_of_le_one {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    3 / (3 / 20 + 1 / 168 * z ^ 2 + 1 / 8640 * z ^ 4 + 1 / 30000 * z ^ 5) ≤
      z ^ 2 * melanSigma z := by
  have hd : 0 < melanSigmaDenom z := melanSigmaDenom_pos hz0
  have hpoly : melanSigmaDenom z ≤
      z ^ 5 * (3 / 20 + 1 / 168 * z ^ 2 + 1 / 8640 * z ^ 4 + 1 / 30000 * z ^ 5) := by
    linarith [melanSigmaDenom_le_poly_of_le_one hz0.le hz1]
  rw [melanSigma_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hd]
  nlinarith [pow_pos hz0 5]

/-- Square-root-free rational lower bound on $\frac{4 M}{L^3} \sigma(\sqrt{M} L)$ whenever
$M > 0$, $L > 0$, and $M L^2 \le 1$. -/
theorem four_mul_div_cube_melanSigma_ge_of_mul_sq_le_one {M L : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hML : M * L ^ 2 ≤ 1) :
    12 / (L ^ 5 * (3 / 20 + 1 / 168 * (M * L ^ 2) + 161 / 1080000 * (M * L ^ 2) ^ 2)) ≤
      4 * M / L ^ 3 * melanSigma (√M * L) := by
  set z := √M * L
  have hz0 : 0 < z := mul_pos (Real.sqrt_pos.mpr hM) hL
  have hz2 : z ^ 2 = M * L ^ 2 := by rw [mul_pow, Real.sq_sqrt hM.le]
  have hz1 : z ≤ 1 := by nlinarith [hz0, hz2, hML]
  have hz5 : z ^ 5 ≤ z ^ 4 := by
    have h4 : 0 ≤ z ^ 4 := by positivity
    nlinarith [hz1, show z ^ 5 = z ^ 4 * z by ring]
  have hp2_le :
      3 / 20 + 1 / 168 * z ^ 2 + 1 / 8640 * z ^ 4 + 1 / 30000 * z ^ 5 ≤
        3 / 20 + 1 / 168 * (M * L ^ 2) + 161 / 1080000 * (M * L ^ 2) ^ 2 := by nlinarith
  have hge2 :
      3 / (3 / 20 + 1 / 168 * (M * L ^ 2) + 161 / 1080000 * (M * L ^ 2) ^ 2) ≤
        z ^ 2 * melanSigma z :=
    le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hp2_le)
      (sq_mul_melanSigma_ge_of_le_one hz0 hz1)
  rw [four_mul_div_cube_melanSigma hM.le hL.ne',
    show 12 / (L ^ 5 * (3 / 20 + 1 / 168 * (M * L ^ 2) + 161 / 1080000 * (M * L ^ 2) ^ 2)) =
      4 / L ^ 5 * (3 / (3 / 20 + 1 / 168 * (M * L ^ 2) + 161 / 1080000 * (M * L ^ 2) ^ 2)) by
      rw [← div_div]; ring]
  exact mul_le_mul_of_nonneg_left hge2 (by positivity)

end MelanSigmaBounds

/-! ### Contraction and Green-Kernel Integral Inequalities -/

section ContractionBounds

/-- Strict inequality $\tanh u < u$ for every $u > 0$. -/
theorem tanh_lt_self_of_pos {u : ℝ} (hu : 0 < u) : Real.tanh u < u := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos u)]
  linarith [mul_cosh_sub_sinh_pos hu]

/-- Nonnegativity $\tanh u \ge 0$ for every $u \ge 0$. -/
theorem tanh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hu) (Real.cosh_pos u).le

/-- Strict two-sided bounds
$0 < \frac{L^2}{8 M} + \frac{2 \sinh(\sqrt{M} L / 2)}{M^2 \sinh(\sqrt{M} L)} - \frac{1}{M^2} <
\frac{L^2}{8 M}$ on the maximum of $\int_0^L G(x, s)\,ds$ for $M > 0$ and $L > 0$. -/
theorem max_greenK_integral_bounds {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    0 < L ^ 2 / (8 * M) + 2 * Real.sinh (√M * L / 2) / (M ^ 2 * Real.sinh (√M * L)) - 1 / M ^ 2 ∧
      L ^ 2 / (8 * M) + 2 * Real.sinh (√M * L / 2) / (M ^ 2 * Real.sinh (√M * L)) - 1 / M ^ 2 <
        L ^ 2 / (8 * M) := by
  set u := √M * L / 2
  have hu : 0 < u := half_pos (mul_pos (Real.sqrt_pos.mpr hM) hL)
  have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hcu : 0 < Real.cosh u := Real.cosh_pos u
  have hcu1 : 1 < Real.cosh u := Real.one_lt_cosh.mpr hu.ne'
  have hs2 : Real.sinh (√M * L) = 2 * Real.sinh u * Real.cosh u := by
    rw [show √M * L = 2 * u by ring, Real.sinh_two_mul]
  have hid :
      L ^ 2 / (8 * M) + 2 * Real.sinh (√M * L / 2) / (M ^ 2 * Real.sinh (√M * L)) - 1 / M ^ 2 =
        (u ^ 2 * Real.cosh u - 2 * Real.cosh u + 2) / (2 * M ^ 2 * Real.cosh u) := by
    change L ^ 2 / (8 * M) + 2 * Real.sinh u / (M ^ 2 * Real.sinh (√M * L)) - 1 / M ^ 2 =
      ((√M * L / 2) ^ 2 * Real.cosh u - 2 * Real.cosh u + 2) / (2 * M ^ 2 * Real.cosh u)
    rw [hs2]; field_simp [hM.ne', hsu.ne', hcu.ne']; rw [Real.sq_sqrt hM.le]; ring
  constructor
  · rw [hid]
    have hw : 0 < u ^ 2 * Real.cosh u - 2 * Real.cosh u + 2 :=
      pos_of_hasDerivAt_pos_Ici (fun t ↦ t ^ 2 * Real.cosh t - 2 * Real.cosh t + 2)
        (fun t ↦ t ^ 2 * Real.sinh t + 2 * (t * Real.cosh t - Real.sinh t))
        (by norm_num [Real.cosh_zero])
        (fun t ↦ ((((hasDerivAt_pow 2 t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
          ((Real.hasDerivAt_cosh t).const_mul 2)).add_const 2).congr_deriv (by push_cast; ring))
        (fun t ht ↦ by
          have h1 := mul_cosh_sub_sinh_pos ht
          have h2 := mul_pos (sq_pos_of_pos ht) (Real.sinh_pos_iff.mpr ht)
          linarith) hu
    exact div_pos hw (by positivity)
  · have hdiff :
        2 * Real.sinh (√M * L / 2) / (M ^ 2 * Real.sinh (√M * L)) - 1 / M ^ 2 =
          (1 - Real.cosh u) / (M ^ 2 * Real.cosh u) := by
      change 2 * Real.sinh u / (M ^ 2 * Real.sinh (√M * L)) - 1 / M ^ 2 = _
      rw [hs2]; field_simp [hM.ne', hsu.ne', hcu.ne']
    have hneg : 2 * Real.sinh (√M * L / 2) / (M ^ 2 * Real.sinh (√M * L)) - 1 / M ^ 2 < 0 := by
      rw [hdiff]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith

/-- Reciprocal form of the Green-kernel integral upper bound:
$\frac{1}{L (L^2 / (8 M))} <
\frac{1}{L \bigl(L^2 / (8 M) + \frac{2 \sinh(\sqrt{M} L / 2)}{M^2 \sinh(\sqrt{M} L)} -
1 / M^2\bigr)}$ for $M > 0$ and $L > 0$. -/
theorem inv_eight_bound_lt_inv_max_greenK {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    1 / (L * (L ^ 2 / (8 * M))) <
      1 / (L * (L ^ 2 / (8 * M) + 2 * Real.sinh (√M * L / 2) / (M ^ 2 * Real.sinh (√M * L)) -
        1 / M ^ 2)) := by
  obtain ⟨hpos, hlt⟩ := max_greenK_integral_bounds hM hL
  exact one_div_lt_one_div_of_lt (mul_pos hL hpos) (mul_lt_mul_of_pos_left hlt hL)

end ContractionBounds

/-! ### Maximum-Principle Auxiliary Positivity and Kernel Comparison Inequalities -/

section MaximumPrincipleBounds

/-- Strict positivity of `melanZeta M L` for $M > 0$ and $L > 0$. -/
theorem melanZeta_pos {M L : ℝ} (hM : 0 < M) (hL : 0 < L) : 0 < melanZeta M L := by
  set z := √M * L
  have hz : 0 < z := mul_pos (Real.sqrt_pos.mpr hM) hL
  have hZ1 : ∀ t > 0,
      0 < t ^ 3 * Real.cosh t + 3 * (t ^ 2 * Real.sinh t) - 12 * (t * Real.cosh t) +
        12 * Real.sinh t := fun t ht ↦
    pos_of_hasDerivAt_pos_Ici
      (fun s ↦ s ^ 3 * Real.cosh s + 3 * (s ^ 2 * Real.sinh s) - 12 * (s * Real.cosh s) +
        12 * Real.sinh s)
      (fun s ↦ s * (s ^ 2 * Real.sinh s + 6 * (s * Real.cosh s - Real.sinh s)))
      (by simp)
      (fun s ↦ (((((((hasDerivAt_pow 3 s).fun_mul (Real.hasDerivAt_cosh s)).fun_add
          (((hasDerivAt_pow 2 s).fun_mul (Real.hasDerivAt_sinh s)).const_mul 3)).fun_sub
          ((hasDerivAt_id_mul_cosh s).const_mul 12)).fun_add
          ((Real.hasDerivAt_sinh s).const_mul 12)))).congr_deriv (by push_cast; ring))
      (fun s hs ↦ by
        have h1 := mul_cosh_sub_sinh_pos hs
        have h2 := mul_pos (sq_pos_of_pos hs) (Real.sinh_pos_iff.mpr hs)
        exact mul_pos hs (by linarith)) ht
  have hZ0 : 0 < z ^ 3 * Real.sinh z + 24 * (Real.cosh z - 1) - 12 * (z * Real.sinh z) :=
    pos_of_hasDerivAt_pos_Ici
      (fun s ↦ s ^ 3 * Real.sinh s + 24 * (Real.cosh s - 1) - 12 * (s * Real.sinh s))
      (fun s ↦ s ^ 3 * Real.cosh s + 3 * (s ^ 2 * Real.sinh s) - 12 * (s * Real.cosh s) +
        12 * Real.sinh s)
      (by simp)
      (fun s ↦ ((((((hasDerivAt_pow 3 s).fun_mul (Real.hasDerivAt_sinh s)).fun_add
          (((Real.hasDerivAt_cosh s).sub_const 1).const_mul 24)).fun_sub
          ((hasDerivAt_id_mul_sinh s).const_mul 12)))).congr_deriv (by push_cast; ring))
      hZ1 hz
  have hden : 0 < 12 * M ^ 2 * √M * Real.sinh z := by
    have hsqrt : 0 < √M := Real.sqrt_pos.mpr hM
    have hsz : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
    positivity
  rw [melanZeta_def]
  exact div_pos (by linarith) hden

/-- Reflection symmetry $\theta(L - s) = \theta(s)$ across the midpoint of $[0, L]$. -/
theorem melanTheta_symm (M L s : ℝ) : melanTheta M L (L - s) = melanTheta M L s := by
  simp only [melanTheta_def, sub_sub_cancel]; ring

private lemma melanTheta_decomp (M L s : ℝ) :
    melanTheta M L s =
      Real.sinh (√M * (L - s)) * (Real.cosh (√M * s) - 1) +
        Real.sinh (√M * s) * (Real.cosh (√M * (L - s)) - 1) := by
  rw [melanTheta_def, show √M * L = √M * (L - s) + √M * s by ring, sinh_add_sub_sinh_sub_sinh]

/-- Nonnegativity of `melanTheta M L s` for $s \in [0, L]$. -/
theorem melanTheta_nonneg {M L s : ℝ} (hs : s ∈ Icc 0 L) :
    0 ≤ melanTheta M L s := by
  have hsqrt : 0 ≤ √M := Real.sqrt_nonneg M
  rw [melanTheta_decomp]
  have hc1 : 0 ≤ Real.cosh (√M * s) - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
  have hc2 : 0 ≤ Real.cosh (√M * (L - s)) - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
  have hs1 : 0 ≤ Real.sinh (√M * (L - s)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hsqrt (sub_nonneg.mpr hs.2))
  have hs2 : 0 ≤ Real.sinh (√M * s) := Real.sinh_nonneg_iff.mpr (mul_nonneg hsqrt hs.1)
  positivity

/-- Strict interior positivity of `melanTheta M L s` for $M > 0$ and $s \in (0, L)$. -/
theorem melanTheta_pos {M L s : ℝ} (hM : 0 < M) (hs : s ∈ Ioo 0 L) :
    0 < melanTheta M L s := by
  have hsqrt : 0 < √M := Real.sqrt_pos.mpr hM
  have ha : 0 < √M * (L - s) := mul_pos hsqrt (sub_pos.mpr hs.2)
  have hb : 0 < √M * s := mul_pos hsqrt hs.1
  rw [melanTheta_decomp]
  have hc1 : 0 < Real.cosh (√M * s) - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hb.ne')
  have hc2 : 0 < Real.cosh (√M * (L - s)) - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr ha.ne')
  have hs1 : 0 < Real.sinh (√M * (L - s)) := Real.sinh_pos_iff.mpr ha
  have hs2 : 0 < Real.sinh (√M * s) := Real.sinh_pos_iff.mpr hb
  positivity

/-- Upper bound $\theta(s) \le \sinh(\sqrt{M} L)$ on $[0, L]$. -/
theorem melanTheta_le_sinh {M L s : ℝ} (hs : s ∈ Icc 0 L) :
    melanTheta M L s ≤ Real.sinh (√M * L) := by
  rw [melanTheta_def]
  have h1 : 0 ≤ Real.sinh (√M * (L - s)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg M) (sub_nonneg.mpr hs.2))
  have h2 : 0 ≤ Real.sinh (√M * s) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg M) hs.1)
  linarith

/-- Nonnegativity of `melanXi M L` for arbitrary real parameters $M, L$. -/
theorem melanXi_nonneg (M L : ℝ) : 0 ≤ melanXi M L :=
  half_mul_sinh_sub_cosh_add_one_nonneg (√M * L)

/-- Strict positivity of `melanXi M L` for $M > 0$ and $L > 0$. -/
theorem melanXi_pos {M L : ℝ} (hM : 0 < M) (hL : 0 < L) : 0 < melanXi M L :=
  half_mul_sinh_sub_cosh_add_one_pos (mul_pos (Real.sqrt_pos.mpr hM) hL).ne'

/-- Pointwise kernel inequality
$\frac{1}{2} s (L - s) M \sinh(\sqrt{M} L) - \theta(s) \le \xi_{M, L} \sinh(\sqrt{M} s)$
for $M > 0$, $L > 0$, and $s \in [0, L]$. -/
theorem melanXi_mul_sinh_ge {M L s : ℝ} (hM : 0 < M) (hL : 0 < L) (hs : s ∈ Icc 0 L) :
    1 / 2 * s * (L - s) * M * Real.sinh (√M * L) - melanTheta M L s ≤
      melanXi M L * Real.sinh (√M * s) := by
  set z := √M * L
  set v := √M * s
  have hsqrt_pos : 0 < √M := Real.sqrt_pos.mpr hM
  have hz : 0 < z := mul_pos hsqrt_pos hL
  have hv0 : 0 ≤ v := mul_nonneg hsqrt_pos.le hs.1
  have hvz : v ≤ z := mul_le_mul_of_nonneg_left hs.2 hsqrt_pos.le
  have hzv : √M * (L - s) = z - v := by change √M * (L - s) = √M * L - √M * s; ring
  have hdiff_id :
      melanXi M L * Real.sinh v + melanTheta M L s - 1 / 2 * s * (L - s) * M * Real.sinh z =
        Real.sinh z * (z / 2 * Real.sinh v - Real.cosh v + 1 - 1 / 2 * v * (z - v)) := by
    rw [melanXi_def, melanTheta_def, hzv, Real.sinh_sub]
    change (z / 2 * Real.sinh z - Real.cosh z + 1) * Real.sinh v +
        (Real.sinh z - (Real.sinh z * Real.cosh v - Real.cosh z * Real.sinh v) - Real.sinh v) -
        1 / 2 * s * (L - s) * M * Real.sinh z =
      Real.sinh z * (z / 2 * Real.sinh v - Real.cosh v + 1 -
        1 / 2 * (√M * s) * (√M * L - √M * s))
    linear_combination 1 / 2 * s * (L - s) * Real.sinh z * Real.sq_sqrt hM.le
  have hh1 : ∀ t ∈ Icc 0 z, 0 ≤ z / 2 * (Real.cosh t - 1) - (Real.sinh t - t) := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg_Icc
      (fun r ↦ z / 2 * (Real.cosh r - 1) - (Real.sinh r - r))
      (fun r ↦ z / 2 * Real.sinh r - Real.cosh r + 1) (by simp)
      (fun r ↦ ((((Real.hasDerivAt_cosh r).sub_const 1).const_mul (z / 2)).fun_sub
        ((Real.hasDerivAt_sinh r).fun_sub (hasDerivAt_id' r))).congr_deriv (by ring))
      (fun r hr ↦ by
        have hle := mul_le_mul_of_nonneg_right (show r / 2 ≤ z / 2 by linarith [hr.2])
          (Real.sinh_nonneg_iff.mpr hr.1)
        linarith [half_mul_sinh_sub_cosh_add_one_nonneg r]) ht.1 ht.2
  have hh0 : 0 ≤ z / 2 * Real.sinh v - Real.cosh v + 1 - 1 / 2 * (v * (z - v)) := by
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun r ↦ z / 2 * Real.sinh r - Real.cosh r + 1 - 1 / 2 * (r * (z - r)))
      (fun r ↦ z / 2 * (Real.cosh r - 1) - (Real.sinh r - r)) (by simp) (fun r ↦ ?_) hh1 hv0 hvz
    have d3 : HasDerivAt (fun u ↦ 1 / 2 * (u * (z - u))) (z / 2 - r) r :=
      (((hasDerivAt_id' r).fun_mul ((hasDerivAt_id' r).const_sub z)).const_mul
        (1 / 2 : ℝ)).congr_deriv (by ring)
    exact (((((Real.hasDerivAt_sinh r).const_mul (z / 2)).fun_sub
      (Real.hasDerivAt_cosh r)).add_const 1).fun_sub d3).congr_deriv (by ring)
  have hprod : 0 ≤ melanXi M L * Real.sinh v + melanTheta M L s -
      1 / 2 * s * (L - s) * M * Real.sinh z := by
    rw [hdiff_id]; exact mul_nonneg (Real.sinh_pos_iff.mpr hz).le (by linarith)
  linarith

/-- Symmetric pointwise kernel inequality
$\frac{1}{2} s (L - s) M \sinh(\sqrt{M} L) - \theta(s) \le \xi_{M, L} \sinh(\sqrt{M}(L - s))$
for $M > 0$, $L > 0$, and $s \in [0, L]$. -/
theorem melanXi_mul_sinh_sub_ge {M L s : ℝ} (hM : 0 < M) (hL : 0 < L) (hs : s ∈ Icc 0 L) :
    1 / 2 * s * (L - s) * M * Real.sinh (√M * L) - melanTheta M L s ≤
      melanXi M L * Real.sinh (√M * (L - s)) := by
  have h := melanXi_mul_sinh_ge hM hL ⟨sub_nonneg.mpr hs.2, sub_le_self L hs.1⟩
  rw [melanTheta_symm] at h
  linarith [show 1 / 2 * (L - s) * (L - (L - s)) * M * Real.sinh (√M * L) =
    1 / 2 * s * (L - s) * M * Real.sinh (√M * L) by ring]

/-- Algebraic reduction of the kernel-weight difference to $\varphi(x)$:
$\frac{\theta(x) \xi_{M, L}}{M^2 \sqrt{M} \sinh(\sqrt{M} L)} - \zeta_{M, L} \sinh(\sqrt{M}(L - x))
= \frac{\varphi(x)}{12 M^2 \sqrt{M} \sinh(\sqrt{M} L)}$ for $M > 0$ and $L > 0$. -/
theorem melan_phi_identity {M L x : ℝ} (hM : 0 < M) (hL : 0 < L) :
    melanTheta M L x * melanXi M L / (M ^ 2 * √M * Real.sinh (√M * L)) -
      melanZeta M L * Real.sinh (√M * (L - x)) =
      melanPhi M L x / (12 * M ^ 2 * √M * Real.sinh (√M * L)) := by
  have hsqrt : √M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hsz : Real.sinh (√M * L) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)).ne'
  rw [melanZeta_def, melanPhi_def, melanTheta_def, melanXi_def]
  field_simp [hM.ne', hsqrt, hsz]; ring

/-- Exact algebraic decomposition
$\varphi(x) = \sinh(\sqrt{M} L) \, \mathrm{melanSigmaDenom}(\sqrt{M} L) \sinh(\sqrt{M}(L - x)) -
12 \xi_{M, L} \sinh(\sqrt{M} L) \bigl(\cosh(\sqrt{M}(L - x)) - 1\bigr)$. -/
theorem melanPhi_decomp (M L x : ℝ) :
    melanPhi M L x =
      Real.sinh (√M * L) * melanSigmaDenom (√M * L) * Real.sinh (√M * (L - x)) -
        12 * melanXi M L * Real.sinh (√M * L) * (Real.cosh (√M * (L - x)) - 1) := by
  set z := √M * L
  set u := √M * (L - x)
  rw [melanPhi_def, melanXi_def, melanSigmaDenom_def,
    show √M * x = z - u by change √M * x = √M * L - √M * (L - x); ring, Real.sinh_sub]
  change 12 * (z / 2 * Real.sinh z - Real.cosh z + 1) *
        (Real.sinh z + Real.sinh u - (Real.sinh z * Real.cosh u - Real.cosh z * Real.sinh u)) -
      z ^ 3 * Real.sinh z * Real.sinh u =
    Real.sinh z * (6 * z * Real.cosh z + 6 * z - 12 * Real.sinh z - z ^ 3) * Real.sinh u -
      12 * (z / 2 * Real.sinh z - Real.cosh z + 1) * Real.sinh z * (Real.cosh u - 1)
  linear_combination -12 * Real.sinh u * Real.cosh_sq_sub_sinh_sq z

/-- Global upper bound
$\varphi(x) \le \sinh(\sqrt{M} L) \, \mathrm{melanSigmaDenom}(\sqrt{M} L) \sinh(\sqrt{M}(L - x))$
for $M > 0$, $L > 0$, and all $x \in \mathbb{R}$. -/
theorem melanPhi_le_sinh_mul_denom_mul_sinh {M L x : ℝ} (hM : 0 < M) (hL : 0 < L) :
    melanPhi M L x ≤
      Real.sinh (√M * L) * melanSigmaDenom (√M * L) * Real.sinh (√M * (L - x)) := by
  rw [melanPhi_decomp]
  have hxi : 0 < melanXi M L := melanXi_pos hM hL
  have hsz : 0 < Real.sinh (√M * L) := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)
  have hcu : 0 ≤ Real.cosh (√M * (L - x)) - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
  linarith [show 0 ≤ 12 * melanXi M L * Real.sinh (√M * L) * (Real.cosh (√M * (L - x)) - 1) by
    positivity]

/-- Left kernel-coefficient inequality: whenever $M > 0$, $L > 0$,
$0 \le N \le \frac{4 M}{L^3} \sigma(\sqrt{M} L)$, and $x \in [0, L]$,
$\frac{N \theta(x)}{M^3 \sinh(\sqrt{M} L)} \le
\frac{(N \zeta_{M, L} + 1) \sinh(\sqrt{M}(L - x))}{\xi_{M, L} \sqrt{M}}$. -/
theorem melan_coeff_ineq_left {M N L x : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) (hx : x ∈ Icc 0 L) :
    N * melanTheta M L x / (M ^ 3 * Real.sinh (√M * L)) ≤
      (N * melanZeta M L + 1) * Real.sinh (√M * (L - x)) / (melanXi M L * √M) := by
  set z := √M * L
  set u := √M * (L - x)
  have hsqrt : 0 < √M := Real.sqrt_pos.mpr hM
  have hz : 0 < z := mul_pos hsqrt hL
  have hsz : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have hxi : 0 < melanXi M L := melanXi_pos hM hL
  have hsu : 0 ≤ Real.sinh u :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hsqrt.le (sub_nonneg.mpr hx.2))
  have hden_sigma : 0 < melanSigmaDenom z := melanSigmaDenom_pos hz
  have hN_denom : N * melanSigmaDenom z ≤ 12 * M ^ 2 * √M := by
    have hsigma_eq : 4 * M / L ^ 3 * melanSigma z = 12 * M ^ 2 * √M / melanSigmaDenom z := by
      rw [melanSigma_def]
      change 4 * M / L ^ 3 * (3 * (√M * L) ^ 3 / melanSigmaDenom z) = _
      rw [show (√M * L) ^ 3 = √M ^ 2 * √M * L ^ 3 by ring, Real.sq_sqrt hM.le]
      field_simp [hL.ne', hden_sigma.ne']; ring
    rwa [hsigma_eq, le_div_iff₀ hden_sigma] at hN
  have hphi_bound : N * (melanPhi M L x / (12 * M ^ 2 * √M * Real.sinh z)) ≤ Real.sinh u := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      N * melanPhi M L x ≤ N * (Real.sinh z * melanSigmaDenom z * Real.sinh u) :=
        mul_le_mul_of_nonneg_left (melanPhi_le_sinh_mul_denom_mul_sinh hM hL) hN0
      _ = (N * melanSigmaDenom z) * (Real.sinh z * Real.sinh u) := by ring
      _ ≤ (12 * M ^ 2 * √M) * (Real.sinh z * Real.sinh u) :=
        mul_le_mul_of_nonneg_right hN_denom (mul_nonneg hsz.le hsu)
      _ = Real.sinh u * (12 * M ^ 2 * √M * Real.sinh z) := by ring
  have hmain : N * (melanTheta M L x * melanXi M L / (M ^ 2 * √M * Real.sinh z)) ≤
      (N * melanZeta M L + 1) * Real.sinh u := by
    have hrew := congrArg (N * ·) (melan_phi_identity hM hL (x := x))
    linarith
  have hd1 : 0 < M ^ 3 * Real.sinh z := by positivity
  rw [div_le_div_iff₀ hd1 (mul_pos hxi hsqrt)]
  have hscale : N * melanTheta M L x * (melanXi M L * √M) =
      N * (melanTheta M L x * melanXi M L / (M ^ 2 * √M * Real.sinh z)) *
        (M ^ 3 * Real.sinh z) := by
    rw [show M ^ 3 = M ^ 2 * √M ^ 2 by rw [Real.sq_sqrt hM.le]; ring]
    field_simp [hM.ne', hsqrt.ne', hsz.ne']
  rw [hscale]
  exact mul_le_mul_of_nonneg_right hmain hd1.le

/-- Right kernel-coefficient inequality: whenever $M > 0$, $L > 0$,
$0 \le N \le \frac{4 M}{L^3} \sigma(\sqrt{M} L)$, and $x \in [0, L]$,
$\frac{N \theta(x)}{M^3 \sinh(\sqrt{M} L)} \le
\frac{(N \zeta_{M, L} + 1) \sinh(\sqrt{M} x)}{\xi_{M, L} \sqrt{M}}$. -/
theorem melan_coeff_ineq_right {M N L x : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) (hx : x ∈ Icc 0 L) :
    N * melanTheta M L x / (M ^ 3 * Real.sinh (√M * L)) ≤
      (N * melanZeta M L + 1) * Real.sinh (√M * x) / (melanXi M L * √M) := by
  have h := melan_coeff_ineq_left hM hL hN0 hN ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩
  simpa only [melanTheta_symm, sub_sub_cancel] using h

end MaximumPrincipleBounds

/-! ### Bridge Sag-Span Uniqueness Threshold and Benchmark Parameter Estimates -/

section BridgeThresholds

/-- Sag-span uniqueness threshold: whenever the bridge sag-span ratio satisfies
$n \ge \frac{1}{15.32}$, one has $\frac{40}{\pi} + 5 \pi^2 \le 800 n + \pi^2$, so the
monotone-iteration applicability condition implies the contraction-uniqueness condition. -/
theorem sag_span_uniqueness_threshold {n : ℝ} (hn : 1 / 15.32 ≤ n) :
    40 / Real.pi + 5 * Real.pi ^ 2 ≤ 800 * n + Real.pi ^ 2 := by
  have hpi_gt : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hdiv : 40 / Real.pi < 40 / 3.141592 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
  have hsq : Real.pi ^ 2 < 3.141593 ^ 2 := by nlinarith
  linarith

/-- Concrete verification of the nonlinear Melan threshold inequality
$\frac{16 + \pi^3}{160} \le \frac{4 (1/5)}{2^3} \sigma(\sqrt{1/5} \cdot 2)$ for the sinusoidal
upper-solution benchmark with $a = b = c = 1/10$, $L = 2$, and $\lambda = \pi / 4$. -/
theorem example51_sigma_threshold :
    (16 + Real.pi ^ 3) / 160 ≤ 4 * (1 / 5 : ℝ) / 2 ^ 3 * melanSigma (√(1 / 5 : ℝ) * 2) := by
  have hge :=
    four_mul_div_cube_melanSigma_ge_of_mul_sq_le_one (M := (1 / 5 : ℝ)) (L := 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hpi_gt : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi3 : Real.pi ^ 3 < 3.15 ^ 3 := by nlinarith [sq_nonneg Real.pi]
  linarith

/-- For the Waal River reference bridge parameters ($L = 150$ m, $c = 5.5 \times 10^{-9}$), the
global threshold $\frac{4 M}{L^3} \sigma(\sqrt{M} L) < c$ fails for every $M > 0$. -/
theorem example61_waal_threshold_violated {M : ℝ} (hM : 0 < M) :
    4 * M / 150 ^ 3 * melanSigma (√M * 150) < 5.5e-9 := by
  have hlt := four_mul_div_cube_melanSigma_lt hM (L := 150) (by norm_num)
  linarith

/-- Concrete verification of the modified Waal River bridge threshold inequality
$c + b \lambda \frac{\pi^2}{L^2} \le \frac{4 M}{L^3} \sigma(\sqrt{M} L)$ for the $L = 100$ m,
$n = 1/9$ suspension-bridge design parameters. -/
theorem example62_sigma_threshold :
    6.9236e-9 + 7.7898e-7 * 1 * (Real.pi ^ 2 / 100 ^ 2) ≤
      4 * (4.356e-5 + 2 * 7.7898e-7 * 1 * (100 / Real.pi)) / 100 ^ 3 *
        melanSigma (√(4.356e-5 + 2 * 7.7898e-7 * 1 * (100 / Real.pi)) * 100) := by
  set M : ℝ := 4.356e-5 + 2 * 7.7898e-7 * 1 * (100 / Real.pi)
  have hpi_gt : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have h100 : 100 / Real.pi < 100 / 3.141592 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
  have hM_pos : 0 < M := by
    have : 0 < 100 / Real.pi := div_pos (by norm_num) Real.pi_pos
    dsimp [M]; positivity
  have hML_lt : M * 100 ^ 2 < 0.93152 := by dsimp [M]; linarith
  have hML_le : M * 100 ^ 2 ≤ 1 := by linarith
  have hge := four_mul_div_cube_melanSigma_ge_of_mul_sq_le_one hM_pos (by norm_num) hML_le
  have hpoly_lt :
      100 ^ 5 * (3 / 20 + 1 / 168 * (M * 100 ^ 2) + 161 / 1080000 * (M * 100 ^ 2) ^ 2) <
        100 ^ 5 * (3 / 20 + 1 / 168 * 0.93152 + 161 / 1080000 * 0.93152 ^ 2) := by
    nlinarith [hM_pos, hML_lt]
  have hden_pos :
      0 < 100 ^ 5 * (3 / 20 + 1 / 168 * (M * 100 ^ 2) + 161 / 1080000 * (M * 100 ^ 2) ^ 2) := by
    positivity
  have hfrac_gt :
      12 / (100 ^ 5 * (3 / 20 + 1 / 168 * 0.93152 + 161 / 1080000 * 0.93152 ^ 2)) <
        12 / (100 ^ 5 * (3 / 20 + 1 / 168 * (M * 100 ^ 2) +
          161 / 1080000 * (M * 100 ^ 2) ^ 2)) :=
    div_lt_div_of_pos_left (by norm_num) hden_pos hpoly_lt
  have hpi2 : Real.pi ^ 2 < 3.141593 ^ 2 := by nlinarith
  linarith

/-- For the longer-span Wollmann suspension bridge ($L = 460$ m, $c = 4.045 \times 10^{-9}$), the
global threshold $\frac{4 M}{L^3} \sigma(\sqrt{M} L) < c$ fails for every $M > 0$. -/
theorem example63_wollmann_threshold_violated {M : ℝ} (hM : 0 < M) :
    4 * M / 460 ^ 3 * melanSigma (√M * 460) < 4.045e-9 := by
  have hlt := four_mul_div_cube_melanSigma_lt hM (L := 460) (by norm_num)
  linarith

end BridgeThresholds

end Papers.arxiv_2512_24915
