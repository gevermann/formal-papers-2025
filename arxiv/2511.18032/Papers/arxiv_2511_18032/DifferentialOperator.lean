module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat,
"Powers of the arcsine and infinite classes of series involving central binomial coefficients",
arXiv:2511.18032 (v1), https://arxiv.org/abs/2511.18032. Original paper copyright (c) 2025
Karl Dilcher, Christophe Vignat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Power Arcsine Moments and the Differential Operator `D`

This module formalizes the closed-form evaluation of the first-power arcsine moment integrals
$$I_\nu^{(1)}(x) = \int_0^x t^\nu \arcsin t\,dt$$
together with the first-order linear differential operator
$$(\mathcal{D}F)(x) = x F(x) + (x^2 - 1) F'(x)$$
from Sections 3 and 4 of Dilcher and Vignat (`arXiv:2511.18032v1`).

For every integer $\nu \ge 0$, the auxiliary polynomials $f_\nu^{(1)}$ and $g_\nu^{(1)}$ satisfy
$(f_\nu^{(1)})'(x) = (\nu + 1) x^\nu$ and $(\mathcal{D} g_\nu^{(1)})(x) = f_\nu^{(1)}(x)$ on all of
$\mathbb{R}$. Combined with the fundamental theorem of calculus on $[-1, 1]$, this yields the exact
evaluation of $I_\nu^{(1)}(x)$ for $|x| \le 1$, while the integrating factor $\sqrt{x^2 - 1}$ on
$(1, \infty)$ characterizes solutions to $\mathcal{D}F = h$ up to $c / \sqrt{x^2 - 1}$.

## Main declarations

* `Papers.arxiv_2511_18032.arcsinMoment1`: first-power moment integral
  $I_\nu^{(1)}(x) = \int_0^x t^\nu \arcsin t\,dt$.
* `Papers.arxiv_2511_18032.arcsinMomentF1`, `Papers.arxiv_2511_18032.arcsinMomentG1`,
  `Papers.arxiv_2511_18032.arcsinMomentH1`: coefficient polynomials $f_\nu^{(1)}(x)$,
  $g_\nu^{(1)}(x)$, and constant term $h_\nu^{(1)} = -g_\nu^{(1)}(0)$.
* `Papers.arxiv_2511_18032.hasDerivAt_arcsinMomentF1`,
  `Papers.arxiv_2511_18032.deriv_arcsinMomentF1`: derivative identity
  $(f_\nu^{(1)})'(x) = (\nu + 1) x^\nu$.
* `Papers.arxiv_2511_18032.diffOpD`: differential operator
  $(\mathcal{D}F)(x) = x F(x) + (x^2 - 1) F'(x)$.
* `Papers.arxiv_2511_18032.diffOpD_arcsinMomentG1`: polynomial differential equation
  $(\mathcal{D} g_\nu^{(1)})(x) = f_\nu^{(1)}(x)$ on $\mathbb{R}$.
* `Papers.arxiv_2511_18032.diffOpD_const`,
  `Papers.arxiv_2511_18032.diffOpD_const_div_sqrt_sq_sub_one`,
  `Papers.arxiv_2511_18032.diffOpD_log_add_sqrt_div_sqrt`: action of $\mathcal{D}$ on constants,
  $c / \sqrt{x^2 - 1}$, and $\log(x + \sqrt{x^2 - 1}) / \sqrt{x^2 - 1}$.
* `Papers.arxiv_2511_18032.diffOpD_eq_on_Ioi_iff`,
  `Papers.arxiv_2511_18032.diffOpD_eq_pow_odd_on_Ioi_iff`,
  `Papers.arxiv_2511_18032.diffOpD_eq_pow_even_on_Ioi_iff`,
  `Papers.arxiv_2511_18032.diffOpD_eq_pow_even_log_on_Ioi_iff`: uniqueness of solutions to
  $\mathcal{D}F = h$ on $(1, \infty)$ up to $c / \sqrt{x^2 - 1}$ and inverse formulas for odd and
  even powers.
* `Papers.arxiv_2511_18032.arcsinMoment1_eq`: closed-form evaluation of $I_\nu^{(1)}(x)$ for
  $|x| \le 1$.

## Source correspondence

* Section 3, eq. `(3.1)` — `Papers.arxiv_2511_18032.arcsinMoment1`.
* Lemma 3.1, eqs. `(3.2)`–`(3.6)` —
  `Papers.arxiv_2511_18032.arcsinMoment1_eq`,
  `Papers.arxiv_2511_18032.arcsinMomentF1_two_mul`,
  `Papers.arxiv_2511_18032.arcsinMomentF1_two_mul_add_one`,
  `Papers.arxiv_2511_18032.arcsinMomentG1_two_mul`,
  `Papers.arxiv_2511_18032.arcsinMomentG1_two_mul_add_one`,
  `Papers.arxiv_2511_18032.arcsinMomentH1_two_mul`,
  `Papers.arxiv_2511_18032.arcsinMomentH1_two_mul_add_one`.
* Section 4, eqs. `(4a.2)`–`(4a.7)` —
  `Papers.arxiv_2511_18032.deriv_arcsinMomentF1`,
  `Papers.arxiv_2511_18032.diffOpD_arcsinMomentG1`, `Papers.arxiv_2511_18032.diffOpD`,
  `Papers.arxiv_2511_18032.diffOpD_const`,
  `Papers.arxiv_2511_18032.diffOpD_const_div_sqrt_sq_sub_one`,
  `Papers.arxiv_2511_18032.diffOpD_log_add_sqrt_div_sqrt`.
* Lemma 4.1, eqs. `(4a.8)`–`(4a.9)` —
  `Papers.arxiv_2511_18032.diffOpD_eq_pow_odd_on_Ioi_iff`,
  `Papers.arxiv_2511_18032.diffOpD_eq_pow_even_on_Ioi_iff`, and
  `Papers.arxiv_2511_18032.diffOpD_eq_pow_even_log_on_Ioi_iff` (proved for all $\ell \ge 0$,
  including $\ell = 0$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18032

open Real
open scoped Topology

/-! ### First-power moment integral and auxiliary polynomials -/

/-- The first-power arcsine moment integral $I_\nu^{(1)}(x) = \int_0^x t^\nu \arcsin t\,dt$. -/
noncomputable def arcsinMoment1 (ν : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ ν * Real.arcsin t

/-- Explicit integral unfolding of `Papers.arxiv_2511_18032.arcsinMoment1`. -/
theorem arcsinMoment1_def (ν : ℕ) (x : ℝ) :
    arcsinMoment1 ν x = ∫ t in (0 : ℝ)..x, t ^ ν * Real.arcsin t := by
  rfl

@[simp, grind =]
theorem arcsinMoment1_zero_right (ν : ℕ) : arcsinMoment1 ν 0 = 0 := by
  simp [arcsinMoment1]

/-- The polynomial factor $f_\nu^{(1)}(x)$ multiplying $\arcsin x$ in the closed form of
$I_\nu^{(1)}(x)$: equal to $x^{\nu + 1}$ for even $\nu = 2\ell$, and to
$x^{\nu + 1} - 4^{-(\ell + 1)} \binom{2\ell + 2}{\ell + 1}$ for odd $\nu = 2\ell + 1$. -/
noncomputable def arcsinMomentF1 (ν : ℕ) (x : ℝ) : ℝ :=
  if ν % 2 = 0 then x ^ (ν + 1)
  else x ^ (ν + 1) - ((2 * (ν / 2) + 2).choose (ν / 2 + 1) : ℝ) / 4 ^ (ν / 2 + 1)

/-- Explicit conditional unfolding of `Papers.arxiv_2511_18032.arcsinMomentF1`. -/
theorem arcsinMomentF1_def (ν : ℕ) (x : ℝ) :
    arcsinMomentF1 ν x =
      if ν % 2 = 0 then x ^ (ν + 1)
      else x ^ (ν + 1) - ((2 * (ν / 2) + 2).choose (ν / 2 + 1) : ℝ) / 4 ^ (ν / 2 + 1) := by
  rfl

/-- Evaluation of $f_{2\ell}^{(1)}(x) = x^{2\ell + 1}$ at even indices. -/
@[simp, grind =]
theorem arcsinMomentF1_two_mul (ℓ : ℕ) (x : ℝ) :
    arcsinMomentF1 (2 * ℓ) x = x ^ (2 * ℓ + 1) := by
  simp [arcsinMomentF1]

/-- Evaluation of $f_{2\ell + 1}^{(1)}(x) = x^{2\ell + 2} - 4^{-(\ell + 1)}
\binom{2\ell + 2}{\ell + 1}$ at odd indices. -/
@[simp, grind =]
theorem arcsinMomentF1_two_mul_add_one (ℓ : ℕ) (x : ℝ) :
    arcsinMomentF1 (2 * ℓ + 1) x =
      x ^ (2 * ℓ + 2) - ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 1) := by
  have hmod : (2 * ℓ + 1) % 2 = 1 := by omega
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [arcsinMomentF1, hmod, hdiv]

/-- For every $\nu \in \mathbb{N}$ and $x \in \mathbb{R}$, $f_\nu^{(1)}$ has derivative
$(\nu + 1) x^\nu$ at $x$. -/
theorem hasDerivAt_arcsinMomentF1 (ν : ℕ) (x : ℝ) :
    HasDerivAt (arcsinMomentF1 ν) (((ν : ℝ) + 1) * x ^ ν) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (ν + 1)) (((ν : ℝ) + 1) * x ^ ν) x := by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (ν + 1) x
  by_cases h : ν % 2 = 0
  · have heq : arcsinMomentF1 ν = fun y : ℝ ↦ y ^ (ν + 1) := by
      ext y; simp [arcsinMomentF1, h]
    rwa [heq]
  · have heq : arcsinMomentF1 ν = fun y : ℝ ↦
        y ^ (ν + 1) - ((2 * (ν / 2) + 2).choose (ν / 2 + 1) : ℝ) / 4 ^ (ν / 2 + 1) := by
      ext y; simp [arcsinMomentF1, h]
    rw [heq]
    exact hpow.sub_const _

/-- The polynomial $f_\nu^{(1)}$ is differentiable on all of $\mathbb{R}$. -/
theorem differentiable_arcsinMomentF1 (ν : ℕ) : Differentiable ℝ (arcsinMomentF1 ν) :=
  fun x ↦ (hasDerivAt_arcsinMomentF1 ν x).differentiableAt

/-- Derivative formula $(f_\nu^{(1)})'(x) = (\nu + 1) x^\nu$ for all $\nu \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem deriv_arcsinMomentF1 (ν : ℕ) (x : ℝ) :
    deriv (arcsinMomentF1 ν) x = ((ν : ℝ) + 1) * x ^ ν :=
  (hasDerivAt_arcsinMomentF1 ν x).deriv

/-- The polynomial factor $g_\nu^{(1)}(x)$ multiplying $\sqrt{1 - x^2}$ in the closed form of
$I_\nu^{(1)}(x)$, given by finite central-binomial sums according to the parity of $\nu$. -/
noncomputable def arcsinMomentG1 (ν : ℕ) (x : ℝ) : ℝ :=
  if ν % 2 = 0 then
    let ℓ := ν / 2
    4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
      ∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)
  else
    let ℓ := ν / 2
    ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
      ∑ j ∈ Finset.range (ℓ + 1),
        (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))

/-- Explicit conditional unfolding of `Papers.arxiv_2511_18032.arcsinMomentG1`. -/
theorem arcsinMomentG1_def (ν : ℕ) (x : ℝ) :
    arcsinMomentG1 ν x =
      if ν % 2 = 0 then
        let ℓ := ν / 2
        4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
          ∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)
      else
        let ℓ := ν / 2
        ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
          ∑ j ∈ Finset.range (ℓ + 1),
            (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)) := by
  rfl

/-- Even-index evaluation of $g_{2\ell}^{(1)}(x)$. -/
@[simp, grind =]
theorem arcsinMomentG1_two_mul (ℓ : ℕ) (x : ℝ) :
    arcsinMomentG1 (2 * ℓ) x =
      4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
        ∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j) := by
  simp [arcsinMomentG1]

/-- Odd-index evaluation of $g_{2\ell + 1}^{(1)}(x)$. -/
@[simp, grind =]
theorem arcsinMomentG1_two_mul_add_one (ℓ : ℕ) (x : ℝ) :
    arcsinMomentG1 (2 * ℓ + 1) x =
      ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
        ∑ j ∈ Finset.range (ℓ + 1),
          (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)) := by
  have hmod : (2 * ℓ + 1) % 2 = 1 := by omega
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [arcsinMomentG1, hmod, hdiv]

/-- The polynomial $g_\nu^{(1)}$ is differentiable on all of $\mathbb{R}$. -/
theorem differentiable_arcsinMomentG1 (ν : ℕ) : Differentiable ℝ (arcsinMomentG1 ν) := by
  rcases ν.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · have heq : arcsinMomentG1 (2 * ℓ) = fun x : ℝ ↦
        4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
          ∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j) := by
      ext x; exact arcsinMomentG1_two_mul ℓ x
    rw [heq]; fun_prop
  · have heq : arcsinMomentG1 (2 * ℓ + 1) = fun x : ℝ ↦
        ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
          ∑ j ∈ Finset.range (ℓ + 1),
            (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)) := by
      ext x; exact arcsinMomentG1_two_mul_add_one ℓ x
    rw [heq]; fun_prop

/-- The polynomial $g_\nu^{(1)}$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_arcsinMomentG1 (ν : ℕ) : Continuous (arcsinMomentG1 ν) :=
  (differentiable_arcsinMomentG1 ν).continuous

/-- The constant term $h_\nu^{(1)} = -g_\nu^{(1)}(0)$ in the closed form of $I_\nu^{(1)}(x)$. -/
noncomputable def arcsinMomentH1 (ν : ℕ) : ℝ :=
  -arcsinMomentG1 ν 0

/-- Explicit unfolding of `Papers.arxiv_2511_18032.arcsinMomentH1`. -/
theorem arcsinMomentH1_def (ν : ℕ) : arcsinMomentH1 ν = -arcsinMomentG1 ν 0 := by
  rfl

/-- Even-index evaluation $h_{2\ell}^{(1)} = -4^\ell / ((2\ell + 1)\binom{2\ell}{\ell})$. -/
@[simp, grind =]
theorem arcsinMomentH1_two_mul (ℓ : ℕ) :
    arcsinMomentH1 (2 * ℓ) = -4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) := by
  rw [arcsinMomentH1, arcsinMomentG1_two_mul]
  have hsum :
      (∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * ((0 : ℝ) / 2) ^ (2 * j)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have h2j : 2 * j ≠ 0 := by omega
      simp [zero_pow h2j]
    · simp
  rw [hsum, mul_one, neg_div]

/-- Odd-index evaluation $h_{2\ell + 1}^{(1)} = 0$. -/
@[simp, grind =]
theorem arcsinMomentH1_two_mul_add_one (ℓ : ℕ) : arcsinMomentH1 (2 * ℓ + 1) = 0 := by
  rw [arcsinMomentH1, arcsinMomentG1_two_mul_add_one]
  simp

/-! ### The first-order differential operator `D` -/

/-- The first-order linear differential operator $(\mathcal{D}F)(x) = x F(x) + (x^2 - 1) F'(x)$. -/
noncomputable def diffOpD (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * F x + (x ^ 2 - 1) * deriv F x

/-- Explicit unfolding of `Papers.arxiv_2511_18032.diffOpD`. -/
theorem diffOpD_def (F : ℝ → ℝ) (x : ℝ) :
    diffOpD F x = x * F x + (x ^ 2 - 1) * deriv F x := by
  rfl

@[simp, grind =]
theorem diffOpD_apply (F : ℝ → ℝ) (x : ℝ) :
    diffOpD F x = x * F x + (x ^ 2 - 1) * deriv F x := by
  rfl

/-- Evaluation of `Papers.arxiv_2511_18032.diffOpD` from a `HasDerivAt` witness. -/
theorem diffOpD_of_hasDerivAt {F : ℝ → ℝ} {d x : ℝ} (hF : HasDerivAt F d x) :
    diffOpD F x = x * F x + (x ^ 2 - 1) * d := by
  rw [diffOpD_def, hF.deriv]

/-- Additivity of `Papers.arxiv_2511_18032.diffOpD` for functions differentiable at `x`. -/
theorem diffOpD_add {F G : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    diffOpD (fun y ↦ F y + G y) x = diffOpD F x + diffOpD G x := by
  simp only [diffOpD_def, deriv_fun_add hF hG]
  ring

/-- Linearity of `Papers.arxiv_2511_18032.diffOpD` under subtraction for functions
differentiable at `x`. -/
theorem diffOpD_sub {F G : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    diffOpD (fun y ↦ F y - G y) x = diffOpD F x - diffOpD G x := by
  simp only [diffOpD_def, deriv_fun_sub hF hG]
  ring

/-- Scalar homogeneity of `Papers.arxiv_2511_18032.diffOpD`. -/
theorem diffOpD_const_mul (c : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    diffOpD (fun y ↦ c * F y) x = c * diffOpD F x := by
  have hd : deriv (fun y ↦ c * F y) x = c * deriv F x :=
    deriv_fun_const_smul_field c F
  simp only [diffOpD_def, hd]
  ring

private lemma centralBinom_cast_pos (n : ℕ) : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
  exact_mod_cast Nat.centralBinom_pos n

private lemma centralBinom_cast_succ_relation (j : ℕ) :
    ((j : ℝ) + 1) * ((2 * j + 2).choose (j + 1) : ℝ) =
      2 * (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (j + 1) = 2 * j + 2 by omega] at h
  exact_mod_cast h

private lemma diffOpD_even_inner_sum (ℓ : ℕ) (x : ℝ) :
    diffOpD (fun y ↦ ∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (y / 2) ^ (2 * j)) x =
      (2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ) / 4 ^ ℓ * x ^ (2 * ℓ + 1) := by
  induction ℓ with
  | zero =>
    have heq : (fun y : ℝ ↦
        ∑ j ∈ Finset.range 1, ((2 * j).choose j : ℝ) * (y / 2) ^ (2 * j)) = fun _ ↦ 1 := by
      ext y; simp
    rw [heq, diffOpD_of_hasDerivAt (hasDerivAt_const x 1)]
    simp
  | succ ℓ ih =>
    let S : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (y / 2) ^ (2 * j)
    let T : ℝ → ℝ := fun y ↦ ((2 * (ℓ + 1)).choose (ℓ + 1) : ℝ) * (y / 2) ^ (2 * (ℓ + 1))
    have hsplit : (fun y : ℝ ↦
        ∑ j ∈ Finset.range (ℓ + 2), ((2 * j).choose j : ℝ) * (y / 2) ^ (2 * j)) =
          fun y ↦ S y + T y := by
      ext y; exact Finset.sum_range_succ _ (ℓ + 1)
    have hS_diff : DifferentiableAt ℝ S x := by unfold S; fun_prop
    have hT_deriv : HasDerivAt T
        (((2 * ℓ + 2).choose (ℓ + 1) : ℝ) * (((ℓ : ℝ) + 1) * (x / 2) ^ (2 * ℓ + 1))) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ (y / 2) ^ (2 * ℓ + 2))
          (((2 * ℓ + 2 : ℕ) : ℝ) * (x / 2) ^ (2 * ℓ + 1) * (1 / 2)) x := by
        simpa using ((hasDerivAt_id' x).div_const (2 : ℝ)).fun_pow (2 * ℓ + 2)
      have hT_eq : T = fun y : ℝ ↦ ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) * (y / 2) ^ (2 * ℓ + 2) := by
        ext y; simp [T, Nat.mul_add]
      rw [hT_eq]
      refine (hp.const_mul (((2 * ℓ + 2).choose (ℓ + 1) : ℝ))).congr_deriv ?_
      push_cast; ring
    rw [hsplit, diffOpD_add hS_diff hT_deriv.differentiableAt, ih, diffOpD_of_hasDerivAt hT_deriv]
    have hT_val : T x = ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) * (x / 2) ^ (2 * ℓ + 2) := by
      simp [T, Nat.mul_add]
    rw [hT_val, div_pow, div_pow]
    have hpow1 : (2 : ℝ) ^ (2 * ℓ + 1) = 2 * 4 ^ ℓ := by
      rw [pow_add, pow_one, pow_mul]; norm_num; ring
    have hpow2 : (2 : ℝ) ^ (2 * ℓ + 2) = 4 * 4 ^ ℓ := by
      rw [pow_add, pow_mul]; norm_num; ring
    rw [hpow1, hpow2, show 2 * (ℓ + 1) = 2 * ℓ + 2 by omega]
    have hrel := centralBinom_cast_succ_relation ℓ
    have h4 : (4 : ℝ) ^ ℓ ≠ 0 := by positivity
    push_cast
    field_simp
    linear_combination -(16 * 4 ^ ℓ * x ^ (2 * ℓ + 1)) * hrel

private lemma diffOpD_odd_inner_sum (ℓ : ℕ) (x : ℝ) :
    diffOpD (fun y ↦ ∑ j ∈ Finset.range (ℓ + 1),
        (2 * y) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) x =
      2 * 4 ^ (ℓ + 1) / ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) * x ^ (2 * ℓ + 2) - 2 := by
  induction ℓ with
  | zero =>
    have heq : (fun y : ℝ ↦ ∑ j ∈ Finset.range 1,
        (2 * y) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) =
          fun y ↦ 2 * y := by
      ext y; simp
    rw [heq, diffOpD_of_hasDerivAt ((hasDerivAt_id' x).const_mul 2)]
    norm_num
    ring
  | succ ℓ ih =>
    let S : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.range (ℓ + 1),
      (2 * y) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))
    let T : ℝ → ℝ := fun y ↦
      (2 * y) ^ (2 * (ℓ + 1) + 1) /
        ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * ((2 * (ℓ + 1)).choose (ℓ + 1) : ℝ))
    have hsplit : (fun y : ℝ ↦ ∑ j ∈ Finset.range (ℓ + 2),
        (2 * y) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) =
          fun y ↦ S y + T y := by
      ext y; exact Finset.sum_range_succ _ (ℓ + 1)
    have hS_diff : DifferentiableAt ℝ S x := by unfold S; fun_prop
    have hT_deriv : HasDerivAt T
        ((2 : ℝ) * (2 * ℓ + 3 : ℕ) * (2 * x) ^ (2 * ℓ + 2) /
          ((2 * (ℓ : ℝ) + 3) * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ))) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ (2 * y) ^ (2 * ℓ + 3))
          (((2 * ℓ + 3 : ℕ) : ℝ) * (2 * x) ^ (2 * ℓ + 2) * 2) x := by
        simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).fun_pow (2 * ℓ + 3)
      have hT_eq : T = fun y : ℝ ↦
          (2 * y) ^ (2 * ℓ + 3) / ((2 * (ℓ : ℝ) + 3) * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ)) := by
        ext y
        simp only [T, show 2 * (ℓ + 1) = 2 * ℓ + 2 by omega]
        push_cast; ring_nf
      rw [hT_eq]
      refine (hp.div_const _).congr_deriv ?_
      ring
    rw [hsplit, diffOpD_add hS_diff hT_deriv.differentiableAt, ih, diffOpD_of_hasDerivAt hT_deriv]
    have hT_val : T x =
        (2 * x) ^ (2 * ℓ + 3) / ((2 * (ℓ : ℝ) + 3) * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ)) := by
      simp only [T, show 2 * (ℓ + 1) = 2 * ℓ + 2 by omega]
      push_cast; ring_nf
    rw [hT_val, mul_pow, mul_pow]
    have hpow2 : (2 : ℝ) ^ (2 * ℓ + 2) = 4 ^ (ℓ + 1) := by
      rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, pow_mul]; norm_num
    have hpow3 : (2 : ℝ) ^ (2 * ℓ + 3) = 2 * 4 ^ (ℓ + 1) := by
      rw [show 2 * ℓ + 3 = 2 * (ℓ + 1) + 1 by omega, pow_add, pow_one, pow_mul]; norm_num; ring
    rw [hpow2, hpow3, show 2 * (ℓ + 1) + 2 = 2 * ℓ + 4 by omega,
      show ℓ + 1 + 1 = ℓ + 2 by omega]
    have hrel := centralBinom_cast_succ_relation (ℓ + 1)
    rw [show 2 * (ℓ + 1) + 2 = 2 * ℓ + 4 by omega,
      show 2 * (ℓ + 1) = 2 * ℓ + 2 by omega,
      show ℓ + 1 + 1 = ℓ + 2 by omega] at hrel
    have hc1 : (((2 * ℓ + 2).choose (ℓ + 1) : ℝ)) ≠ 0 :=
      (centralBinom_cast_pos (ℓ + 1)).ne'
    have hc2 : (((2 * ℓ + 4).choose (ℓ + 2) : ℝ)) ≠ 0 :=
      (centralBinom_cast_pos (ℓ + 2)).ne'
    have h2l3 : (2 * (ℓ : ℝ) + 3) ≠ 0 := by positivity
    push_cast at hrel ⊢
    field_simp
    linear_combination (8 * 4 ^ ℓ * x ^ (2 * ℓ + 4)) * hrel

/-- The auxiliary polynomial $g_\nu^{(1)}$ satisfies the first-order linear differential equation
$(\mathcal{D} g_\nu^{(1)})(x) = f_\nu^{(1)}(x)$ for every $\nu \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem diffOpD_arcsinMomentG1 (ν : ℕ) (x : ℝ) :
    diffOpD (arcsinMomentG1 ν) x = arcsinMomentF1 ν x := by
  rcases ν.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · have heq : arcsinMomentG1 (2 * ℓ) = fun y : ℝ ↦
        4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
          ∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (y / 2) ^ (2 * j) := by
      ext y; exact arcsinMomentG1_two_mul ℓ y
    rw [heq, diffOpD_const_mul, diffOpD_even_inner_sum, arcsinMomentF1_two_mul]
    have hc : ((2 * ℓ).choose ℓ : ℝ) ≠ 0 := (centralBinom_cast_pos ℓ).ne'
    have h2l1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp
  · have heq : arcsinMomentG1 (2 * ℓ + 1) = fun y : ℝ ↦
        ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
          ∑ j ∈ Finset.range (ℓ + 1),
            (2 * y) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)) := by
      ext y; exact arcsinMomentG1_two_mul_add_one ℓ y
    rw [heq, diffOpD_const_mul, diffOpD_odd_inner_sum, arcsinMomentF1_two_mul_add_one]
    have hc : ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos (ℓ + 1)).ne'
    have h4 : (4 : ℝ) ^ (ℓ + 1) ≠ 0 := by positivity
    field_simp

/-! ### Elementary evaluations and inverse characterizations for `D` -/

/-- Action of $\mathcal{D}$ on a constant function: $(\mathcal{D}c)(x) = c x$. -/
theorem diffOpD_const (c x : ℝ) : diffOpD (fun _ ↦ c) x = c * x := by
  rw [diffOpD_of_hasDerivAt (hasDerivAt_const x c)]
  ring

private lemma hasDerivAt_sqrt_sq_sub_one {x : ℝ} (hx : 0 < x ^ 2 - 1) :
    HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - 1)) (x / √(x ^ 2 - 1)) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const 1
  have hs : √(x ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr hx).ne'
  refine (_root_.HasDerivAt.sqrt hp hx.ne').congr_deriv ?_
  field_simp

private lemma hasDerivAt_const_div_sqrt_sq_sub_one (c : ℝ) {x : ℝ} (hx : 0 < x ^ 2 - 1) :
    HasDerivAt (fun y : ℝ ↦ c / √(y ^ 2 - 1)) (-c * x / (√(x ^ 2 - 1) * (x ^ 2 - 1))) x := by
  have hs : √(x ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr hx).ne'
  refine ((hasDerivAt_const x c).div (hasDerivAt_sqrt_sq_sub_one hx) hs).congr_deriv ?_
  rw [sq_sqrt hx.le]
  have hne : x ^ 2 - 1 ≠ 0 := hx.ne'
  field_simp
  ring

/-- The homogeneous kernel functions $y \mapsto c / \sqrt{y^2 - 1}$ satisfy
$\mathcal{D}(c / \sqrt{y^2 - 1})(x) = 0$ for $|x| > 1$. -/
theorem diffOpD_const_div_sqrt_sq_sub_one (c : ℝ) {x : ℝ} (hx : 1 < |x|) :
    diffOpD (fun y ↦ c / √(y ^ 2 - 1)) x = 0 := by
  have hpos : 0 < x ^ 2 - 1 := by
    have habs := sq_abs x
    nlinarith [abs_nonneg x]
  have hs : √(x ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have hne : x ^ 2 - 1 ≠ 0 := hpos.ne'
  rw [diffOpD_of_hasDerivAt (hasDerivAt_const_div_sqrt_sq_sub_one c hpos)]
  field_simp
  ring

private lemma hasDerivAt_log_add_sqrt_div_sqrt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (y + √(y ^ 2 - 1)) / √(y ^ 2 - 1))
      ((1 - x * Real.log (x + √(x ^ 2 - 1)) / √(x ^ 2 - 1)) / (x ^ 2 - 1)) x := by
  have hpos : 0 < x ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < √(x ^ 2 - 1) := sqrt_pos.mpr hpos
  have hs : √(x ^ 2 - 1) ≠ 0 := hs_pos.ne'
  have hsum_pos : 0 < x + √(x ^ 2 - 1) := by linarith
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y + √(y ^ 2 - 1))) (1 / √(x ^ 2 - 1)) x := by
    refine (HasDerivAt.log ((hasDerivAt_id' x).fun_add (hasDerivAt_sqrt_sq_sub_one hpos))
      hsum_pos.ne').congr_deriv ?_
    have hsum_ne : x + √(x ^ 2 - 1) ≠ 0 := hsum_pos.ne'
    field_simp
    ring
  refine (hlog.div (hasDerivAt_sqrt_sq_sub_one hpos) hs).congr_deriv ?_
  rw [sq_sqrt hpos.le]
  have hne : x ^ 2 - 1 ≠ 0 := hpos.ne'
  field_simp

/-- The function $y \mapsto \log(y + \sqrt{y^2 - 1}) / \sqrt{y^2 - 1}$ satisfies
$\mathcal{D}(\log(y + \sqrt{y^2 - 1}) / \sqrt{y^2 - 1})(x) = 1$ for $x > 1$. -/
theorem diffOpD_log_add_sqrt_div_sqrt {x : ℝ} (hx : 1 < x) :
    diffOpD (fun y ↦ Real.log (y + √(y ^ 2 - 1)) / √(y ^ 2 - 1)) x = 1 := by
  have hpos : 0 < x ^ 2 - 1 := by nlinarith
  have hs : √(x ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have hne : x ^ 2 - 1 ≠ 0 := hpos.ne'
  rw [diffOpD_of_hasDerivAt (hasDerivAt_log_add_sqrt_div_sqrt hx)]
  field_simp
  ring

/-- Two differentiable functions on $(1, \infty)$ have the same image under $\mathcal{D}$ on
$(1, \infty)$ if and only if they differ on $(1, \infty)$ by $c / \sqrt{x^2 - 1}$ for some
constant $c \in \mathbb{R}$. -/
theorem diffOpD_eq_on_Ioi_iff {F G h : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Set.Ioi 1)) (hG : DifferentiableOn ℝ G (Set.Ioi 1))
    (hGh : ∀ x > 1, diffOpD G x = h x) :
    (∀ x > 1, diffOpD F x = h x) ↔ ∃ c : ℝ, ∀ x > 1, F x = G x + c / √(x ^ 2 - 1) := by
  constructor
  · intro hFh
    let Φ : ℝ → ℝ := fun y ↦ √(y ^ 2 - 1) * (F y - G y)
    have hΦ_deriv : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt Φ 0 x := by
      intro x hx
      have hx1 : 1 < x := hx
      have hpos : 0 < x ^ 2 - 1 := by nlinarith
      have hs : √(x ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr hpos).ne'
      have hdF : HasDerivAt F (deriv F x) x :=
        (hF.differentiableAt (Ioi_mem_nhds hx1)).hasDerivAt
      have hdG : HasDerivAt G (deriv G x) x :=
        (hG.differentiableAt (Ioi_mem_nhds hx1)).hasDerivAt
      refine ((hasDerivAt_sqrt_sq_sub_one hpos).mul (hdF.sub hdG)).congr_deriv ?_
      have hDFG : x * (F x - G x) + (x ^ 2 - 1) * (deriv F x - deriv G x) = 0 := by
        have h1 := hFh x hx1
        have h2 := hGh x hx1
        simp only [diffOpD_def] at h1 h2
        linarith
      apply mul_left_cancel₀ hs
      calc √(x ^ 2 - 1) * (x / √(x ^ 2 - 1) * (F x - G x) +
            √(x ^ 2 - 1) * (deriv F x - deriv G x))
          = (√(x ^ 2 - 1) * (x / √(x ^ 2 - 1))) * (F x - G x) +
              √(x ^ 2 - 1) ^ 2 * (deriv F x - deriv G x) := by ring
        _ = x * (F x - G x) + (x ^ 2 - 1) * (deriv F x - deriv G x) := by
            rw [mul_div_cancel₀ _ hs, sq_sqrt hpos.le]
        _ = 0 := hDFG
        _ = √(x ^ 2 - 1) * 0 := by ring
    have hΦ_diff : DifferentiableOn ℝ Φ (Set.Ioi 1) :=
      fun x hx ↦ (hΦ_deriv x hx).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
      (convex_Ioi (1 : ℝ)).isPreconnected hΦ_diff (fun x hx ↦ (hΦ_deriv x hx).deriv)
    refine ⟨c, fun x hx ↦ ?_⟩
    have hpos : 0 < x ^ 2 - 1 := by nlinarith
    have hs : √(x ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr hpos).ne'
    have hcx : √(x ^ 2 - 1) * (F x - G x) = c := hc x hx
    have hdiv : F x - G x = c / √(x ^ 2 - 1) := by
      rw [eq_div_iff hs, mul_comm]
      exact hcx
    linarith
  · rintro ⟨c, hc⟩ x hx
    have hpos : 0 < x ^ 2 - 1 := by nlinarith
    have hev : F =ᶠ[𝓝 x] fun y ↦ G y + c / √(y ^ 2 - 1) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hc y hy
    have hdG : DifferentiableAt ℝ G x := hG.differentiableAt (Ioi_mem_nhds hx)
    have hdK : DifferentiableAt ℝ (fun y ↦ c / √(y ^ 2 - 1)) x :=
      (hasDerivAt_const_div_sqrt_sq_sub_one c hpos).differentiableAt
    have habs : 1 < |x| := lt_of_lt_of_le hx (le_abs_self x)
    rw [diffOpD_def, hc x hx, hev.deriv_eq]
    change diffOpD (fun y ↦ G y + c / √(y ^ 2 - 1)) x = h x
    rw [diffOpD_add hdG hdK, hGh x hx, diffOpD_const_div_sqrt_sq_sub_one c habs, add_zero]

/-- Characterization of differentiable solutions to $(\mathcal{D}F)(x) = x^{2\ell + 1}$ on
$(1, \infty)$: they are precisely $g_{2\ell}^{(1)}(x) + c / \sqrt{x^2 - 1}$ for
$c \in \mathbb{R}$. -/
theorem diffOpD_eq_pow_odd_on_Ioi_iff {F : ℝ → ℝ} (ℓ : ℕ)
    (hF : DifferentiableOn ℝ F (Set.Ioi 1)) :
    (∀ x > 1, diffOpD F x = x ^ (2 * ℓ + 1)) ↔
      ∃ c : ℝ, ∀ x > 1, F x = arcsinMomentG1 (2 * ℓ) x + c / √(x ^ 2 - 1) := by
  refine diffOpD_eq_on_Ioi_iff hF (differentiable_arcsinMomentG1 (2 * ℓ)).differentiableOn ?_
  intro x _
  rw [diffOpD_arcsinMomentG1, arcsinMomentF1_two_mul]

/-- Characterization of differentiable solutions to $(\mathcal{D}F)(x) = x^{2\ell + 2}$ on
$(1, \infty)$ in terms of $g_{2\ell + 1}^{(1)}$ and any differentiable solution $F_1$ to
$\mathcal{D}F_1 = 1$ on $(1, \infty)$. -/
theorem diffOpD_eq_pow_even_on_Ioi_iff {F F₁ : ℝ → ℝ} (ℓ : ℕ)
    (hF : DifferentiableOn ℝ F (Set.Ioi 1))
    (hF₁ : DifferentiableOn ℝ F₁ (Set.Ioi 1))
    (hD₁ : ∀ x > 1, diffOpD F₁ x = 1) :
    (∀ x > 1, diffOpD F x = x ^ (2 * ℓ + 2)) ↔
      ∃ c : ℝ, ∀ x > 1, F x = arcsinMomentG1 (2 * ℓ + 1) x +
        ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 1) * F₁ x + c / √(x ^ 2 - 1) := by
  let a : ℝ := ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 1)
  have hG_diff : DifferentiableOn ℝ (fun y ↦ arcsinMomentG1 (2 * ℓ + 1) y + a * F₁ y)
      (Set.Ioi 1) :=
    (differentiable_arcsinMomentG1 (2 * ℓ + 1)).differentiableOn.add (hF₁.const_mul a)
  refine diffOpD_eq_on_Ioi_iff hF hG_diff ?_
  intro x hx
  have hdG : DifferentiableAt ℝ (arcsinMomentG1 (2 * ℓ + 1)) x :=
    differentiable_arcsinMomentG1 (2 * ℓ + 1) x
  have hdF₁ : DifferentiableAt ℝ (fun y ↦ a * F₁ y) x :=
    (hF₁.differentiableAt (Ioi_mem_nhds hx)).const_mul a
  rw [diffOpD_add hdG hdF₁, diffOpD_arcsinMomentG1, arcsinMomentF1_two_mul_add_one,
    diffOpD_const_mul, hD₁ x hx]
  simp [a]

/-- Explicit characterization of differentiable solutions to $(\mathcal{D}F)(x) = x^{2\ell + 2}$ on
$(1, \infty)$ using the particular solution $\log(x + \sqrt{x^2 - 1}) / \sqrt{x^2 - 1}$ of
$\mathcal{D}F_1 = 1$. -/
theorem diffOpD_eq_pow_even_log_on_Ioi_iff {F : ℝ → ℝ} (ℓ : ℕ)
    (hF : DifferentiableOn ℝ F (Set.Ioi 1)) :
    (∀ x > 1, diffOpD F x = x ^ (2 * ℓ + 2)) ↔
      ∃ c : ℝ, ∀ x > 1, F x = arcsinMomentG1 (2 * ℓ + 1) x +
        ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 1) *
          (Real.log (x + √(x ^ 2 - 1)) / √(x ^ 2 - 1)) + c / √(x ^ 2 - 1) := by
  have hlog_diff : DifferentiableOn ℝ
      (fun y : ℝ ↦ Real.log (y + √(y ^ 2 - 1)) / √(y ^ 2 - 1)) (Set.Ioi 1) :=
    fun x hx ↦ (hasDerivAt_log_add_sqrt_div_sqrt hx).differentiableAt.differentiableWithinAt
  exact diffOpD_eq_pow_even_on_Ioi_iff ℓ hF hlog_diff fun _ hx ↦ diffOpD_log_add_sqrt_div_sqrt hx

/-! ### Closed-form evaluation of the first-power arcsine moment -/

/-- Closed-form evaluation of the first-power arcsine moment integral
$I_\nu^{(1)}(x) = \int_0^x t^\nu \arcsin t\,dt$ for all $\nu \in \mathbb{N}$ and $|x| \le 1$. -/
theorem arcsinMoment1_eq (ν : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    arcsinMoment1 ν x =
      1 / ((ν : ℝ) + 1) *
        (arcsinMomentF1 ν x * Real.arcsin x + arcsinMomentG1 ν x * √(1 - x ^ 2) +
          arcsinMomentH1 ν) := by
  let R : ℝ → ℝ := fun t ↦
    1 / ((ν : ℝ) + 1) *
      (arcsinMomentF1 ν t * Real.arcsin t + arcsinMomentG1 ν t * √(1 - t ^ 2) +
        arcsinMomentH1 ν)
  have hF_cont : Continuous (arcsinMomentF1 ν) := (differentiable_arcsinMomentF1 ν).continuous
  have hG_cont : Continuous (arcsinMomentG1 ν) := continuous_arcsinMomentG1 ν
  have hR_cont : Continuous R := by unfold R; fun_prop
  have hR_zero : R 0 = 0 := by
    simp [R, arcsinMomentH1_def]
  have hx' := abs_le.mp hx
  have hR_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) x) (max (0 : ℝ) x),
      HasDerivAt R (t ^ ν * Real.arcsin t) t := by
    intro t ht
    have ht1 : -1 < t := lt_of_le_of_lt (le_min (by norm_num) hx'.1) ht.1
    have ht2 : t < 1 := lt_of_lt_of_le ht.2 (max_le (by norm_num) hx'.2)
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have hs : √(1 - t ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
    have hsqrt_deriv : HasDerivAt (fun y : ℝ ↦ √(1 - y ^ 2)) (-t / √(1 - t ^ 2)) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * t) t := by
        convert ((hasDerivAt_pow 2 t).const_sub 1) using 1
        ring
      refine (_root_.HasDerivAt.sqrt hp hpos.ne').congr_deriv ?_
      field_simp
    have hd1 : HasDerivAt (fun y : ℝ ↦ arcsinMomentF1 ν y * Real.arcsin y)
        (((ν : ℝ) + 1) * t ^ ν * Real.arcsin t + arcsinMomentF1 ν t * (1 / √(1 - t ^ 2))) t :=
      (hasDerivAt_arcsinMomentF1 ν t).mul (hasDerivAt_arcsin ht1.ne' ht2.ne)
    have hd2 : HasDerivAt (fun y : ℝ ↦ arcsinMomentG1 ν y * √(1 - y ^ 2))
        (deriv (arcsinMomentG1 ν) t * √(1 - t ^ 2) +
          arcsinMomentG1 ν t * (-t / √(1 - t ^ 2))) t :=
      ((differentiable_arcsinMomentG1 ν t).hasDerivAt).mul hsqrt_deriv
    have hd_inner := (hd1.add hd2).add_const (arcsinMomentH1 ν)
    refine (hd_inner.const_mul (1 / ((ν : ℝ) + 1))).congr_deriv ?_
    have hDG : t * arcsinMomentG1 ν t + (t ^ 2 - 1) * deriv (arcsinMomentG1 ν) t =
        arcsinMomentF1 ν t := by
      simpa [diffOpD_def] using diffOpD_arcsinMomentG1 ν t
    have hnu : ((ν : ℝ) + 1) ≠ 0 := by positivity
    rw [← hDG]
    field_simp
    rw [sq_sqrt hpos.le]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ ν * Real.arcsin t) MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ ν * Real.arcsin t).intervalIntegrable 0 x
  rw [arcsinMoment1_def,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hR_cont.continuousOn
      (fun t ht ↦ (hR_deriv t ht).hasDerivWithinAt) hint,
    hR_zero, sub_zero]

end Papers.arxiv_2511_18032
