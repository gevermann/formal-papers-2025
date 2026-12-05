module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Sidorov, Alexander Sinitsyn, David
   Leguizamon, Liguo Wang, "Boundary value problem of magnetically insulated diode: existence of
   solutions and complex bifurcation", arXiv:2505.02155, https://arxiv.org/abs/2505.02155.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Cubic Reduction and Root Classification for the Insulated Diode

This module formalizes the algebraic and complex-analytic reduction of the steady-state effective
potential equation for the magnetically insulated diode in `arXiv:2505.02155`:

1. **The $\theta = u^2$ bridge (`prop:rel`)**: For any $u \in \mathbb{C}$ with
   $\mathrm{Re}(u) > 0$, substituting $\theta = u^2$ yields $\theta^{1/2} = u$ and
   $\theta^{3/2} = u^3$ under the principal complex power branch, turning any cubic root
   $u^3 + \hat{k} u^2 + u + c = 0$ into a solution of
   $\theta^{3/2} + \hat{k} \theta + \theta^{1/2} + c = 0$.
2. **Repaired Cardano / Viète root classification (`prop:u_sol`)**: For real parameters
   $(\hat{k}, \hat{\beta}) \in \mathbb{R}^2$, we define the cubic polynomial
   $P_{\hat{k},\hat{\beta}}(X) = X^3 + \hat{k} X^2 + X + \hat{\beta}$ and its discriminant
   $\Delta_u(\hat{k}, \hat{\beta}) = 18\hat{k}\hat{\beta} + \hat{k}^2 - 4 - 4\hat{k}^3\hat{\beta}
   - 27\hat{\beta}^2$, construct the explicit complex root triple $(u_1, u_2, u_3)$ in all four
   regimes ($\Delta_u < 0$, $\Delta_u = 0$ with $\hat{k}^2 = 3$, $\Delta_u = 0$ with
   $\hat{k}^2 \neq 3$, and $\Delta_u > 0$), and prove both root membership and complete linear
   factorization $P_{\hat{k},\hat{\beta}}(X) = (X - u_1)(X - u_2)(X - u_3)$ in Lean with standard
   axioms.

## Main declarations

* `sq_cpow_one_half_of_re_pos`, `sq_cpow_three_halves_of_re_pos`, `theta_sol_of_cubic_sol`,
  `theta_sol_of_cubic_sol_sq`, `theta_sol_of_cubic_sol_linear`
* `cubicPoly`, `cubicDiscrim`, `cubicDisc_eq_cubicDiscrim`
* `case1A1`, `case1Rad`, `case1A2`, `case1Roots`, `case1Roots_eq_prod`, `case1Roots_isRoot`
* `case2_cond_iff`, `case2Roots`, `case2Roots_eq_prod`, `case2Roots_isRoot`
* `case3Roots`, `case3Roots_eq_prod`, `case3Roots_isRoot`
* `case4A3`, `case4A4`, `three_lt_sq_of_cubicDiscrim_pos`, `abs_case4A4_lt_one`, `case4Roots`,
  `case4Roots_eq_prod`, `case4Roots_isRoot`
* `cubicRoots`, `cubic_roots_classification`

## Source correspondence

* `sidsin1251arxivNEW.tex`, Section 3 (*Insulated case*):
  - Proposition `prop:rel` ($\theta$ and $u$ solutions relationship)
  - Proposition `prop:u_sol` (solutions of the cubic equation in $\mathbb{C}$)

## Formalization notes

* In `prop:rel`, the constant term is written $\hat{\beta}^2$, whereas `prop:u_sol` writes
  $\hat{\beta}$ in $\Delta_u$, $A_1$, and the root formulas despite still displaying $\hat{\beta}^2$
  in the polynomial; we prove `theta_sol_of_cubic_sol` parametrically for any $c \in \mathbb{C}$
  and specialize to both $\hat{\beta}^2$ and $\hat{\beta}$.
* In `prop:u_sol`, Case $\Delta_u < 0$ omits a factor of $1/2$ in the real-part radical term of
  $u_2, u_3$ (`18` instead of `36`).
* In `prop:u_sol`, the triple-root conditions swap $\hat{k}$ and $\hat{\beta}$: $\Delta_u = 0$ with
  triple root occurs at $\hat{k} = \pm \sqrt{3}, \hat{\beta} = \pm \sqrt{3}/9$ (equivalently
  $\hat{k}^2 = 3$), not $\hat{k} = \pm \sqrt{3}/9, \hat{\beta} = \pm \sqrt{3}$.
* In `prop:u_sol`, Case $\Delta_u > 0$ writes $4\hat{k}^3$ instead of $2\hat{k}^3$ in the
  numerator of $A_4$.
-/

@[expose] public section

namespace Papers.arxiv_2505_02155

open Polynomial

/-! ### Principal complex-power bridge (`prop:rel`) -/

section ThetaBridge

/-- For any complex number `u` with positive real part, the principal square root of `u ^ 2`
equals `u`. -/
theorem sq_cpow_one_half_of_re_pos {u : ℂ} (hre : 0 < u.re) :
    (u ^ 2) ^ (1 / 2 : ℂ) = u := by
  simpa [one_div] using Complex.sq_cpow_two_inv hre

/-- For any complex number `u` with positive real part, `(u ^ 2) ^ (3 / 2 : ℂ) = u ^ 3`. -/
theorem sq_cpow_three_halves_of_re_pos {u : ℂ} (hre : 0 < u.re) :
    (u ^ 2) ^ (3 / 2 : ℂ) = u ^ 3 := by
  have hmul : (3 / 2 : ℂ) = (3 : ℕ) * (1 / 2 : ℂ) := by norm_num
  rw [hmul, Complex.cpow_nat_mul, sq_cpow_one_half_of_re_pos hre]

/-- Parametric `θ = u ^ 2` reduction: for any `kHat c u : ℂ`, if `u ^ 3 + kHat * u ^ 2 + u + c = 0`
and `0 < u.re`, then `θ := u ^ 2` satisfies `θ ^ (3 / 2 : ℂ) + kHat * θ + θ ^ (1 / 2 : ℂ) + c = 0`.
-/
theorem theta_sol_of_cubic_sol {kHat c u : ℂ}
    (hu : u ^ 3 + kHat * u ^ 2 + u + c = 0) (hre : 0 < u.re) :
    (u ^ 2) ^ (3 / 2 : ℂ) + kHat * u ^ 2 + (u ^ 2) ^ (1 / 2 : ℂ) + c = 0 := by
  rw [sq_cpow_three_halves_of_re_pos hre, sq_cpow_one_half_of_re_pos hre]
  exact hu

/-- Specialization of `theta_sol_of_cubic_sol` to constant term `(βHat : ℂ) ^ 2`. -/
theorem theta_sol_of_cubic_sol_sq {kHat βHat : ℝ} {u : ℂ}
    (hu : u ^ 3 + (kHat : ℂ) * u ^ 2 + u + (βHat : ℂ) ^ 2 = 0) (hre : 0 < u.re) :
    (u ^ 2) ^ (3 / 2 : ℂ) + (kHat : ℂ) * u ^ 2 + (u ^ 2) ^ (1 / 2 : ℂ) + (βHat : ℂ) ^ 2 = 0 :=
  theta_sol_of_cubic_sol hu hre

/-- Specialization of `theta_sol_of_cubic_sol` to constant term `(βHat : ℂ)`. -/
theorem theta_sol_of_cubic_sol_linear {kHat βHat : ℝ} {u : ℂ}
    (hu : u ^ 3 + (kHat : ℂ) * u ^ 2 + u + (βHat : ℂ) = 0) (hre : 0 < u.re) :
    (u ^ 2) ^ (3 / 2 : ℂ) + (kHat : ℂ) * u ^ 2 + (u ^ 2) ^ (1 / 2 : ℂ) + (βHat : ℂ) = 0 :=
  theta_sol_of_cubic_sol hu hre

end ThetaBridge

/-! ### Signed real cube root helper -/

section RealCbrt

/-- Odd real cube root on `ℝ`, avoiding `Real.rpow` principal-branch values on negative bases. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

/-- Definitional expansion of `realCbrt`. -/
theorem realCbrt_def (x : ℝ) :
    realCbrt x = if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3)) := rfl

private lemma rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hx]
  norm_num

/-- Cubing `realCbrt x` recovers `x` for every `x : ℝ`. -/
@[simp, grind =] theorem realCbrt_pow_three (x : ℝ) : realCbrt x ^ 3 = x := by
  rw [realCbrt_def]
  split_ifs with hx
  · exact rpow_one_third_pow_three hx
  · rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num,
      rpow_one_third_pow_three (by linarith)]
    ring

/-- Taking `realCbrt` of `x ^ 3` recovers `x` for every `x : ℝ`. -/
@[simp, grind =] theorem realCbrt_cube (x : ℝ) : realCbrt (x ^ 3) = x := by
  rw [realCbrt_def]
  split_ifs with hx
  · have hx0 : 0 ≤ x := by
      by_contra hlt
      push Not at hlt
      exact absurd hx (not_le_of_gt (Odd.pow_neg (by decide : Odd 3) hlt))
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx0]
    norm_num
  · have hx0 : 0 ≤ -x := by
      have hlt : x < 0 := by
        by_contra hle
        push Not at hle
        exact hx (pow_nonneg hle 3)
      linarith
    have hneg : -(x ^ 3) = (-x) ^ 3 := by ring
    rw [hneg, ← Real.rpow_natCast (-x) 3, ← Real.rpow_mul hx0]
    norm_num

/-- `realCbrt` is multiplicative on all of `ℝ`. -/
theorem realCbrt_mul (x y : ℝ) : realCbrt (x * y) = realCbrt x * realCbrt y := by
  have hpow : (realCbrt x * realCbrt y) ^ 3 = x * y := by
    rw [mul_pow, realCbrt_pow_three, realCbrt_pow_three]
  rw [← hpow, realCbrt_cube]

end RealCbrt

/-! ### Cubic polynomial, discriminant, and Viète factorization -/

section CubicSetup

/-- The monic cubic polynomial `X ^ 3 + kHat * X ^ 2 + X + βHat` over `ℂ`. -/
noncomputable def cubicPoly (kHat βHat : ℂ) : Polynomial ℂ :=
  X ^ 3 + C kHat * X ^ 2 + X + C βHat

/-- Definitional expansion of `cubicPoly`. -/
theorem cubicPoly_def (kHat βHat : ℂ) :
    cubicPoly kHat βHat = X ^ 3 + C kHat * X ^ 2 + X + C βHat := rfl

/-- `cubicPoly kHat βHat` equals `(⟨1, kHat, 1, βHat⟩ : Cubic ℂ).toPoly`. -/
theorem cubicPoly_eq_toPoly (kHat βHat : ℂ) :
    cubicPoly kHat βHat = (⟨1, kHat, 1, βHat⟩ : Cubic ℂ).toPoly := by
  simp [cubicPoly_def, Cubic.toPoly]

/-- Evaluation of `cubicPoly kHat βHat` at `z : ℂ`. -/
@[simp, grind =] theorem eval_cubicPoly (kHat βHat z : ℂ) :
    (cubicPoly kHat βHat).eval z = z ^ 3 + kHat * z ^ 2 + z + βHat := by
  simp [cubicPoly_def]

/-- Discriminant `Δ_u = 18 * kHat * βHat + kHat ^ 2 - 4 - 4 * kHat ^ 3 * βHat - 27 * βHat ^ 2`
of `u ^ 3 + kHat * u ^ 2 + u + βHat`. -/
def cubicDiscrim (kHat βHat : ℝ) : ℝ :=
  18 * kHat * βHat + kHat ^ 2 - 4 - 4 * kHat ^ 3 * βHat - 27 * βHat ^ 2

/-- Definitional expansion of `cubicDiscrim`. -/
theorem cubicDiscrim_def (kHat βHat : ℝ) :
    cubicDiscrim kHat βHat =
      18 * kHat * βHat + kHat ^ 2 - 4 - 4 * kHat ^ 3 * βHat - 27 * βHat ^ 2 := rfl

/-- `cubicDiscrim kHat βHat` agrees with Mathlib's `Cubic.discr` for `⟨1, kHat, 1, βHat⟩`. -/
theorem cubicDisc_eq_cubicDiscrim (kHat βHat : ℝ) :
    (⟨1, kHat, 1, βHat⟩ : Cubic ℝ).discr = cubicDiscrim kHat βHat := by
  simp [Cubic.discr, cubicDiscrim_def]
  ring

private lemma cubicPoly_eq_prod_of_vieta {kHat βHat u₁ u₂ u₃ : ℂ}
    (h1 : u₁ + u₂ + u₃ = -kHat)
    (h2 : u₁ * u₂ + u₁ * u₃ + u₂ * u₃ = 1)
    (h3 : u₁ * u₂ * u₃ = -βHat) :
    (X - C u₁) * (X - C u₂) * (X - C u₃) = cubicPoly kHat βHat := by
  rw [Cubic.prod_X_sub_C_eq, h1, h2, h3, neg_neg, neg_neg, cubicPoly_eq_toPoly]

private lemma isRoots_of_eq_prod {kHat βHat u₁ u₂ u₃ : ℂ}
    (hprod : (X - C u₁) * (X - C u₂) * (X - C u₃) = cubicPoly kHat βHat) :
    (cubicPoly kHat βHat).eval u₁ = 0 ∧
      (cubicPoly kHat βHat).eval u₂ = 0 ∧
      (cubicPoly kHat βHat).eval u₃ = 0 := by
  rw [← hprod]
  simp

private lemma mem_roots_iff_of_eq_prod {kHat βHat u₁ u₂ u₃ : ℂ}
    (hprod : (X - C u₁) * (X - C u₂) * (X - C u₃) = cubicPoly kHat βHat) (z : ℂ) :
    (cubicPoly kHat βHat).eval z = 0 ↔ z = u₁ ∨ z = u₂ ∨ z = u₃ := by
  rw [← hprod]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

end CubicSetup

/-! ### Case 1: `Δ_u < 0` (Cardano formula, one real root and one conjugate pair) -/

section Case1

/-- Auxiliary coefficient `A₁ = -54 * kHat ^ 3 + 243 * kHat - 729 * βHat` in Case 1. -/
def case1A1 (kHat βHat : ℝ) : ℝ :=
  -54 * kHat ^ 3 + 243 * kHat - 729 * βHat

/-- Definitional expansion of `case1A1`. -/
theorem case1A1_def (kHat βHat : ℝ) :
    case1A1 kHat βHat = -54 * kHat ^ 3 + 243 * kHat - 729 * βHat := rfl

/-- Radicand `A₁ ^ 2 + 2916 * (3 - kHat ^ 2) ^ 3` under the square root `A₂` in Case 1. -/
def case1Rad (kHat βHat : ℝ) : ℝ :=
  case1A1 kHat βHat ^ 2 + 2916 * (3 - kHat ^ 2) ^ 3

/-- Definitional expansion of `case1Rad`. -/
theorem case1Rad_def (kHat βHat : ℝ) :
    case1Rad kHat βHat = case1A1 kHat βHat ^ 2 + 2916 * (3 - kHat ^ 2) ^ 3 := rfl

/-- Exact identity relating the Case 1 radicand to `cubicDiscrim`. -/
theorem case1Rad_eq (kHat βHat : ℝ) :
    case1Rad kHat βHat = -19683 * cubicDiscrim kHat βHat := by
  rw [case1Rad_def, case1A1_def, cubicDiscrim_def]
  ring

/-- When `cubicDiscrim kHat βHat < 0`, the Case 1 radicand is strictly positive. -/
theorem case1Rad_pos {kHat βHat : ℝ} (hΔ : cubicDiscrim kHat βHat < 0) :
    0 < case1Rad kHat βHat := by
  rw [case1Rad_eq]
  linarith

/-- Square root `A₂ = √(A₁ ^ 2 + 2916 * (3 - kHat ^ 2) ^ 3)` in Case 1. -/
noncomputable def case1A2 (kHat βHat : ℝ) : ℝ :=
  Real.sqrt (case1Rad kHat βHat)

/-- Definitional expansion of `case1A2`. -/
theorem case1A2_def (kHat βHat : ℝ) :
    case1A2 kHat βHat = Real.sqrt (case1Rad kHat βHat) := rfl

/-- Repaired Case 1 (`Δ_u < 0`) root triple `(u₁, u₂, u₃)` in `ℂ × ℂ × ℂ`. -/
noncomputable def case1Roots (kHat βHat : ℝ) : ℂ × ℂ × ℂ :=
  let A₁ := case1A1 kHat βHat
  let A₂ := case1A2 kHat βHat
  let s₁ := realCbrt (A₁ + A₂)
  let s₂ := realCbrt (A₁ - A₂)
  let c₄ := realCbrt 4
  let u₁ : ℂ := ((-kHat / 3 + c₄ / 18 * (s₁ + s₂) : ℝ) : ℂ)
  let u₂ : ℂ := ⟨-kHat / 3 - c₄ / 36 * (s₁ + s₂), Real.sqrt 3 * c₄ / 36 * (s₁ - s₂)⟩
  let u₃ : ℂ := ⟨-kHat / 3 - c₄ / 36 * (s₁ + s₂), -(Real.sqrt 3 * c₄ / 36 * (s₁ - s₂))⟩
  (u₁, u₂, u₃)

/-- Definitional expansion of `case1Roots`. -/
theorem case1Roots_def (kHat βHat : ℝ) :
    case1Roots kHat βHat =
      let A₁ := case1A1 kHat βHat
      let A₂ := case1A2 kHat βHat
      let s₁ := realCbrt (A₁ + A₂)
      let s₂ := realCbrt (A₁ - A₂)
      let c₄ := realCbrt 4
      ( ((-kHat / 3 + c₄ / 18 * (s₁ + s₂) : ℝ) : ℂ),
        ⟨-kHat / 3 - c₄ / 36 * (s₁ + s₂), Real.sqrt 3 * c₄ / 36 * (s₁ - s₂)⟩,
        ⟨-kHat / 3 - c₄ / 36 * (s₁ + s₂), -(Real.sqrt 3 * c₄ / 36 * (s₁ - s₂))⟩ ) := rfl

/-- For `cubicDiscrim kHat βHat < 0`, `cubicPoly (kHat : ℂ) (βHat : ℂ)` factors completely over
`case1Roots kHat βHat`. -/
theorem case1Roots_eq_prod {kHat βHat : ℝ} (hΔ : cubicDiscrim kHat βHat < 0) :
    let r := case1Roots kHat βHat
    (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = cubicPoly (kHat : ℂ) (βHat : ℂ) := by
  have hrad : 0 ≤ case1Rad kHat βHat := (case1Rad_pos hΔ).le
  set A₁ := case1A1 kHat βHat
  set A₂ := case1A2 kHat βHat
  set s₁ := realCbrt (A₁ + A₂)
  set s₂ := realCbrt (A₁ - A₂)
  set c₄ := realCbrt 4
  have hc4 : c₄ ^ 3 = 4 := realCbrt_pow_three 4
  have hs1_cub : s₁ ^ 3 = A₁ + A₂ := realCbrt_pow_three _
  have hs2_cub : s₂ ^ 3 = A₁ - A₂ := realCbrt_pow_three _
  have hA2_sq : A₂ ^ 2 = case1Rad kHat βHat := by
    dsimp only [A₂]
    rw [case1A2_def, Real.sq_sqrt hrad]
  have hs1s2_prod : (A₁ + A₂) * (A₁ - A₂) = 4 * (9 * (kHat ^ 2 - 3)) ^ 3 := by
    have hrad_eq : case1Rad kHat βHat = A₁ ^ 2 + 2916 * (3 - kHat ^ 2) ^ 3 := rfl
    calc
      (A₁ + A₂) * (A₁ - A₂) = A₁ ^ 2 - A₂ ^ 2 := by ring
      _ = A₁ ^ 2 - (A₁ ^ 2 + 2916 * (3 - kHat ^ 2) ^ 3) := by rw [hA2_sq, hrad_eq]
      _ = 4 * (9 * (kHat ^ 2 - 3)) ^ 3 := by ring
  have hs1s2 : s₁ * s₂ = 9 * c₄ * (kHat ^ 2 - 3) := by
    have h := realCbrt_mul (A₁ + A₂) (A₁ - A₂)
    change realCbrt ((A₁ + A₂) * (A₁ - A₂)) = s₁ * s₂ at h
    rw [hs1s2_prod, realCbrt_mul, realCbrt_cube] at h
    change c₄ * (9 * (kHat ^ 2 - 3)) = s₁ * s₂ at h
    linarith
  have hs3_sum : s₁ ^ 3 + s₂ ^ 3 = 2 * A₁ := by
    rw [hs1_cub, hs2_cub]
    ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv1R : (-kHat / 3 + c₄ / 18 * (s₁ + s₂)) +
      (-kHat / 3 - c₄ / 36 * (s₁ + s₂)) + (-kHat / 3 - c₄ / 36 * (s₁ + s₂)) = -kHat := by
    ring
  have hv2R : (-kHat / 3 + c₄ / 18 * (s₁ + s₂)) * (-kHat / 3 - c₄ / 36 * (s₁ + s₂)) +
      (-kHat / 3 + c₄ / 18 * (s₁ + s₂)) * (-kHat / 3 - c₄ / 36 * (s₁ + s₂)) +
      ((-kHat / 3 - c₄ / 36 * (s₁ + s₂)) ^ 2 + (Real.sqrt 3 * c₄ / 36 * (s₁ - s₂)) ^ 2) = 1 := by
    calc
      (-kHat / 3 + c₄ / 18 * (s₁ + s₂)) * (-kHat / 3 - c₄ / 36 * (s₁ + s₂)) +
          (-kHat / 3 + c₄ / 18 * (s₁ + s₂)) * (-kHat / 3 - c₄ / 36 * (s₁ + s₂)) +
          ((-kHat / 3 - c₄ / 36 * (s₁ + s₂)) ^ 2 + (Real.sqrt 3 * c₄ / 36 * (s₁ - s₂)) ^ 2)
          = kHat ^ 2 / 3 - c₄ ^ 2 * (s₁ + s₂) ^ 2 / 432 +
              (Real.sqrt 3) ^ 2 * c₄ ^ 2 * (s₁ - s₂) ^ 2 / 1296 := by ring
      _ = kHat ^ 2 / 3 - c₄ ^ 2 * (s₁ + s₂) ^ 2 / 432 +
            3 * c₄ ^ 2 * (s₁ - s₂) ^ 2 / 1296 := by rw [hsq3]
      _ = kHat ^ 2 / 3 - c₄ ^ 2 * (s₁ * s₂) / 108 := by ring
      _ = kHat ^ 2 / 3 - c₄ ^ 3 * (kHat ^ 2 - 3) / 12 := by
            rw [hs1s2]
            ring
      _ = kHat ^ 2 / 3 - 4 * (kHat ^ 2 - 3) / 12 := by rw [hc4]
      _ = 1 := by ring
  have hv3R : (-kHat / 3 + c₄ / 18 * (s₁ + s₂)) *
      ((-kHat / 3 - c₄ / 36 * (s₁ + s₂)) ^ 2 + (Real.sqrt 3 * c₄ / 36 * (s₁ - s₂)) ^ 2) =
      -βHat := by
    have hA1_def : A₁ = -54 * kHat ^ 3 + 243 * kHat - 729 * βHat := rfl
    calc
      (-kHat / 3 + c₄ / 18 * (s₁ + s₂)) *
          ((-kHat / 3 - c₄ / 36 * (s₁ + s₂)) ^ 2 + (Real.sqrt 3 * c₄ / 36 * (s₁ - s₂)) ^ 2)
          = (-kHat / 3 + c₄ / 18 * (s₁ + s₂)) *
              ((-kHat / 3 - c₄ / 36 * (s₁ + s₂)) ^ 2 +
                (Real.sqrt 3) ^ 2 * c₄ ^ 2 * (s₁ - s₂) ^ 2 / 1296) := by ring
      _ = (-kHat / 3 + c₄ / 18 * (s₁ + s₂)) *
            ((-kHat / 3 - c₄ / 36 * (s₁ + s₂)) ^ 2 + 3 * c₄ ^ 2 * (s₁ - s₂) ^ 2 / 1296) := by
            rw [hsq3]
      _ = -kHat ^ 3 / 27 + c₄ ^ 3 * (s₁ ^ 3 + s₂ ^ 3) / 5832 +
            kHat * c₄ ^ 2 * (s₁ * s₂) / 324 := by ring
      _ = -kHat ^ 3 / 27 + c₄ ^ 3 * (2 * A₁) / 5832 +
            kHat * c₄ ^ 3 * (kHat ^ 2 - 3) / 36 := by
            rw [hs3_sum, hs1s2]
            ring
      _ = -kHat ^ 3 / 27 + 4 * (2 * A₁) / 5832 +
            kHat * 4 * (kHat ^ 2 - 3) / 36 := by rw [hc4]
      _ = -βHat := by
            rw [hA1_def]
            ring
  apply cubicPoly_eq_prod_of_vieta
  · apply Complex.ext
    · simpa [case1Roots_def] using hv1R
    · simp [case1Roots_def]
  · apply Complex.ext
    · simp [case1Roots_def]
      linarith [hv2R]
    · simp [case1Roots_def]
      ring
  · apply Complex.ext
    · simp [case1Roots_def]
      linarith [hv3R]
    · simp [case1Roots_def]
      ring

/-- Every component of `case1Roots kHat βHat` is a root of `cubicPoly (kHat : ℂ) (βHat : ℂ)`
when `cubicDiscrim kHat βHat < 0`. -/
theorem case1Roots_isRoot {kHat βHat : ℝ} (hΔ : cubicDiscrim kHat βHat < 0) :
    let r := case1Roots kHat βHat
    (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.1 = 0 ∧
      (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.1 = 0 ∧
      (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.2 = 0 :=
  isRoots_of_eq_prod (case1Roots_eq_prod hΔ)

end Case1

/-! ### Case 2: `Δ_u = 0` and `kHat ^ 2 = 3` (Triple root) -/

section Case2

/-- Characterization of the triple-root regime `cubicDiscrim kHat βHat = 0 ∧ kHat ^ 2 = 3` in
terms of `(± √3, ± √3 / 9)`. -/
theorem case2_cond_iff (kHat βHat : ℝ) :
    (cubicDiscrim kHat βHat = 0 ∧ kHat ^ 2 = 3) ↔
      (kHat = Real.sqrt 3 ∧ βHat = Real.sqrt 3 / 9) ∨
        (kHat = -Real.sqrt 3 ∧ βHat = -Real.sqrt 3 / 9) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hΔ, hk⟩
    have hsq_zero : (9 * βHat - kHat) ^ 2 = 0 := by
      have hrel : (9 * βHat - kHat) ^ 2 =
          -3 * cubicDiscrim kHat βHat + (4 - 12 * kHat * βHat) * (kHat ^ 2 - 3) := by
        rw [cubicDiscrim_def]
        ring
      rw [hΔ, hk] at hrel
      linarith
    have hβ : βHat = kHat / 9 := by
      have h9 := sq_eq_zero_iff.mp hsq_zero
      linarith
    have hk_pm : kHat = Real.sqrt 3 ∨ kHat = -Real.sqrt 3 := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, hk, hsq3]
    rcases hk_pm with rfl | rfl
    · left
      exact ⟨rfl, hβ⟩
    · right
      exact ⟨rfl, hβ⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨?_, hsq3⟩
      rw [cubicDiscrim_def]
      nlinarith [hsq3]
    · refine ⟨?_, by linarith [hsq3]⟩
      rw [cubicDiscrim_def]
      nlinarith [hsq3]

/-- Triple root `(-kHat / 3, -kHat / 3, -kHat / 3)` in Case 2 (`Δ_u = 0` and `kHat ^ 2 = 3`). -/
noncomputable def case2Roots (kHat : ℝ) : ℂ × ℂ × ℂ :=
  let r : ℂ := ((-kHat / 3 : ℝ) : ℂ)
  (r, r, r)

/-- Definitional expansion of `case2Roots`. -/
theorem case2Roots_def (kHat : ℝ) :
    case2Roots kHat = (((-kHat / 3 : ℝ) : ℂ), ((-kHat / 3 : ℝ) : ℂ), ((-kHat / 3 : ℝ) : ℂ)) :=
  rfl

/-- Explicit `± √3 / 3` values of the triple root in Case 2. -/
theorem case2Roots_eq_sqrt_three {kHat : ℝ} :
    (kHat = Real.sqrt 3 → case2Roots kHat =
      (((-Real.sqrt 3 / 3 : ℝ) : ℂ), ((-Real.sqrt 3 / 3 : ℝ) : ℂ),
        ((-Real.sqrt 3 / 3 : ℝ) : ℂ))) ∧
    (kHat = -Real.sqrt 3 → case2Roots kHat =
      (((Real.sqrt 3 / 3 : ℝ) : ℂ), ((Real.sqrt 3 / 3 : ℝ) : ℂ),
        ((Real.sqrt 3 / 3 : ℝ) : ℂ))) := by
  constructor
  · rintro rfl
    rfl
  · rintro rfl
    simp [case2Roots_def]

/-- In Case 2 (`cubicDiscrim kHat βHat = 0` and `kHat ^ 2 = 3`), `cubicPoly (kHat : ℂ) (βHat : ℂ)`
factors as `(X - C (-kHat / 3)) ^ 3`. -/
theorem case2Roots_eq_prod {kHat βHat : ℝ}
    (hΔ : cubicDiscrim kHat βHat = 0) (hk : kHat ^ 2 = 3) :
    let r := case2Roots kHat
    (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = cubicPoly (kHat : ℂ) (βHat : ℂ) := by
  have hrel : (9 * βHat - kHat) ^ 2 =
      -3 * cubicDiscrim kHat βHat + (4 - 12 * kHat * βHat) * (kHat ^ 2 - 3) := by
    rw [cubicDiscrim_def]
    ring
  rw [hΔ, hk] at hrel
  have hβ : βHat = kHat / 9 := by
    have h9 : (9 * βHat - kHat) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp h9]
  apply cubicPoly_eq_prod_of_vieta
  · push_cast [case2Roots_def]
    ring
  · push_cast [case2Roots_def]
    have hkC : (kHat : ℂ) ^ 2 = 3 := by exact_mod_cast hk
    linear_combination (1 / 3 : ℂ) * hkC
  · push_cast [case2Roots_def]
    have hkC : (kHat : ℂ) ^ 2 = 3 := by exact_mod_cast hk
    have hβC : (βHat : ℂ) = (kHat : ℂ) / 9 := by exact_mod_cast hβ
    rw [hβC]
    linear_combination -(kHat : ℂ) / 27 * hkC

/-- Every component of `case2Roots kHat` is a root of `cubicPoly (kHat : ℂ) (βHat : ℂ)` when
`cubicDiscrim kHat βHat = 0` and `kHat ^ 2 = 3`. -/
theorem case2Roots_isRoot {kHat βHat : ℝ}
    (hΔ : cubicDiscrim kHat βHat = 0) (hk : kHat ^ 2 = 3) :
    let r := case2Roots kHat
    (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.1 = 0 ∧
      (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.1 = 0 ∧
      (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.2 = 0 :=
  isRoots_of_eq_prod (case2Roots_eq_prod hΔ hk)

end Case2

/-! ### Case 3: `Δ_u = 0` and `kHat ^ 2 ≠ 3` (Simple root and double root) -/

section Case3

/-- Case 3 (`Δ_u = 0` and `kHat ^ 2 ≠ 3`) root triple `(u₁, u₂, u₂)` in `ℂ × ℂ × ℂ`. -/
noncomputable def case3Roots (kHat βHat : ℝ) : ℂ × ℂ × ℂ :=
  let u₁ : ℂ := (((kHat ^ 3 - 4 * kHat + 9 * βHat) / (3 - kHat ^ 2) : ℝ) : ℂ)
  let u₂ : ℂ := (((-kHat + 9 * βHat) / (2 * kHat ^ 2 - 6) : ℝ) : ℂ)
  (u₁, u₂, u₂)

/-- Definitional expansion of `case3Roots`. -/
theorem case3Roots_def (kHat βHat : ℝ) :
    case3Roots kHat βHat =
      ( (((kHat ^ 3 - 4 * kHat + 9 * βHat) / (3 - kHat ^ 2) : ℝ) : ℂ),
        (((-kHat + 9 * βHat) / (2 * kHat ^ 2 - 6) : ℝ) : ℂ),
        (((-kHat + 9 * βHat) / (2 * kHat ^ 2 - 6) : ℝ) : ℂ) ) := rfl

/-- For `cubicDiscrim kHat βHat = 0` and `kHat ^ 2 ≠ 3`, `cubicPoly (kHat : ℂ) (βHat : ℂ)` factors
completely over `case3Roots kHat βHat`. -/
theorem case3Roots_eq_prod {kHat βHat : ℝ}
    (hΔ : cubicDiscrim kHat βHat = 0) (hk : kHat ^ 2 ≠ 3) :
    let r := case3Roots kHat βHat
    (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = cubicPoly (kHat : ℂ) (βHat : ℂ) := by
  have hd1 : (3 - (kHat : ℂ) ^ 2) ≠ 0 := by
    intro h
    apply hk
    have hC : (kHat : ℂ) ^ 2 = 3 := by linear_combination -h
    exact_mod_cast hC
  have hden_eq : 2 * (kHat : ℂ) ^ 2 - 6 = -2 * (3 - (kHat : ℂ) ^ 2) := by ring
  have hΔC : 18 * (kHat : ℂ) * (βHat : ℂ) + (kHat : ℂ) ^ 2 - 4 -
      4 * (kHat : ℂ) ^ 3 * (βHat : ℂ) - 27 * (βHat : ℂ) ^ 2 = 0 := by
    exact_mod_cast hΔ
  apply cubicPoly_eq_prod_of_vieta
  · push_cast [case3Roots_def]
    rw [hden_eq]
    field_simp [hd1]
    ring
  · push_cast [case3Roots_def]
    rw [hden_eq]
    field_simp [hd1]
    linear_combination 9 * hΔC
  · push_cast [case3Roots_def]
    rw [hden_eq]
    field_simp [hd1]
    linear_combination ((kHat : ℂ) ^ 3 - 27 * (βHat : ℂ)) * hΔC

/-- Every component of `case3Roots kHat βHat` is a root of `cubicPoly (kHat : ℂ) (βHat : ℂ)` when
`cubicDiscrim kHat βHat = 0` and `kHat ^ 2 ≠ 3`. -/
theorem case3Roots_isRoot {kHat βHat : ℝ}
    (hΔ : cubicDiscrim kHat βHat = 0) (hk : kHat ^ 2 ≠ 3) :
    let r := case3Roots kHat βHat
    (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.1 = 0 ∧
      (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.1 = 0 ∧
      (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.2 = 0 :=
  isRoots_of_eq_prod (case3Roots_eq_prod hΔ hk)

end Case3

/-! ### Case 4: `Δ_u > 0` (Viète trigonometric formula, three real roots) -/

section Case4

/-- Amplitude `A₃ = (2 / 3) * √(kHat ^ 2 - 3)` in Case 4. -/
noncomputable def case4A3 (kHat : ℝ) : ℝ :=
  2 / 3 * Real.sqrt (kHat ^ 2 - 3)

/-- Definitional expansion of `case4A3`. -/
theorem case4A3_def (kHat : ℝ) :
    case4A3 kHat = 2 / 3 * Real.sqrt (kHat ^ 2 - 3) := rfl

/-- Repaired cosine argument `A₄ = (2 * kHat ^ 3 - 9 * kHat + 27 * βHat) /
((6 - 2 * kHat ^ 2) * √(kHat ^ 2 - 3))` in Case 4. -/
noncomputable def case4A4 (kHat βHat : ℝ) : ℝ :=
  (2 * kHat ^ 3 - 9 * kHat + 27 * βHat) / ((6 - 2 * kHat ^ 2) * Real.sqrt (kHat ^ 2 - 3))

/-- Definitional expansion of `case4A4`. -/
theorem case4A4_def (kHat βHat : ℝ) :
    case4A4 kHat βHat =
      (2 * kHat ^ 3 - 9 * kHat + 27 * βHat) / ((6 - 2 * kHat ^ 2) * Real.sqrt (kHat ^ 2 - 3)) :=
  rfl

/-- Strict positivity `3 < kHat ^ 2` forced by `0 < cubicDiscrim kHat βHat`. -/
theorem three_lt_sq_of_cubicDiscrim_pos {kHat βHat : ℝ} (hΔ : 0 < cubicDiscrim kHat βHat) :
    3 < kHat ^ 2 := by
  have hid : 4 * (kHat ^ 2 - 3) ^ 3 - (2 * kHat ^ 3 - 9 * kHat + 27 * βHat) ^ 2 =
      27 * cubicDiscrim kHat βHat := by
    rw [cubicDiscrim_def]
    ring
  have hpos : 0 < (kHat ^ 2 - 3) ^ 3 := by
    nlinarith [sq_nonneg (2 * kHat ^ 3 - 9 * kHat + 27 * βHat)]
  by_contra hle
  push Not at hle
  have hnonpos : (kHat ^ 2 - 3) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) (by linarith)
  linarith

/-- The repaired Case 4 cosine argument satisfies `|A₄| < 1` whenever
`0 < cubicDiscrim kHat βHat`. -/
theorem abs_case4A4_lt_one {kHat βHat : ℝ} (hΔ : 0 < cubicDiscrim kHat βHat) :
    |case4A4 kHat βHat| < 1 := by
  have hk3 : 0 < kHat ^ 2 - 3 := sub_pos.mpr (three_lt_sq_of_cubicDiscrim_pos hΔ)
  have hr_pos : 0 < Real.sqrt (kHat ^ 2 - 3) := Real.sqrt_pos.mpr hk3
  have hden_ne : (6 - 2 * kHat ^ 2) * Real.sqrt (kHat ^ 2 - 3) ≠ 0 := by
    have h6 : 6 - 2 * kHat ^ 2 ≠ 0 := by linarith
    exact mul_ne_zero h6 hr_pos.ne'
  have hden_sq : ((6 - 2 * kHat ^ 2) * Real.sqrt (kHat ^ 2 - 3)) ^ 2 =
      4 * (kHat ^ 2 - 3) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hk3.le]
    ring
  have hid : 4 * (kHat ^ 2 - 3) ^ 3 - (2 * kHat ^ 3 - 9 * kHat + 27 * βHat) ^ 2 =
      27 * cubicDiscrim kHat βHat := by
    rw [cubicDiscrim_def]
    ring
  have hnum_lt : (2 * kHat ^ 3 - 9 * kHat + 27 * βHat) ^ 2 <
      ((6 - 2 * kHat ^ 2) * Real.sqrt (kHat ^ 2 - 3)) ^ 2 := by
    linarith
  have hsq_lt : case4A4 kHat βHat ^ 2 < 1 := by
    rw [case4A4_def, div_pow, div_lt_one (sq_pos_of_ne_zero hden_ne)]
    exact hnum_lt
  exact (sq_lt_one_iff_abs_lt_one _).mp hsq_lt

/-- Repaired Case 4 (`Δ_u > 0`) root triple `(u₁, u₂, u₃)` in `ℂ × ℂ × ℂ`. -/
noncomputable def case4Roots (kHat βHat : ℝ) : ℂ × ℂ × ℂ :=
  let A₃ := case4A3 kHat
  let θ := Real.arccos (case4A4 kHat βHat) / 3
  let u₁ : ℂ := ((A₃ * Real.cos θ - kHat / 3 : ℝ) : ℂ)
  let u₂ : ℂ := ((A₃ * Real.cos (θ + 2 * Real.pi / 3) - kHat / 3 : ℝ) : ℂ)
  let u₃ : ℂ := ((A₃ * Real.cos (θ + 4 * Real.pi / 3) - kHat / 3 : ℝ) : ℂ)
  (u₁, u₂, u₃)

/-- Definitional expansion of `case4Roots`. -/
theorem case4Roots_def (kHat βHat : ℝ) :
    case4Roots kHat βHat =
      let A₃ := case4A3 kHat
      let θ := Real.arccos (case4A4 kHat βHat) / 3
      ( ((A₃ * Real.cos θ - kHat / 3 : ℝ) : ℂ),
        ((A₃ * Real.cos (θ + 2 * Real.pi / 3) - kHat / 3 : ℝ) : ℂ),
        ((A₃ * Real.cos (θ + 4 * Real.pi / 3) - kHat / 3 : ℝ) : ℂ) ) := rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.sin_pi,
    Real.cos_pi, Real.sin_pi_div_three]
  ring

/-- For `0 < cubicDiscrim kHat βHat`, `cubicPoly (kHat : ℂ) (βHat : ℂ)` factors completely over
`case4Roots kHat βHat`. -/
theorem case4Roots_eq_prod {kHat βHat : ℝ} (hΔ : 0 < cubicDiscrim kHat βHat) :
    let r := case4Roots kHat βHat
    (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = cubicPoly (kHat : ℂ) (βHat : ℂ) := by
  have hk3 : 0 < kHat ^ 2 - 3 := sub_pos.mpr (three_lt_sq_of_cubicDiscrim_pos hΔ)
  set r := Real.sqrt (kHat ^ 2 - 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hk3
  have hr_sq : r ^ 2 = kHat ^ 2 - 3 := Real.sq_sqrt hk3.le
  have hA4_lt : |case4A4 kHat βHat| < 1 := abs_case4A4_lt_one hΔ
  have hA4_bounds := abs_lt.mp hA4_lt
  set θ := Real.arccos (case4A4 kHat βHat) / 3
  set c := Real.cos θ
  set s := Real.sin θ
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc3 : 4 * c ^ 3 - 3 * c = case4A4 kHat βHat := by
    have hcos3 : Real.cos (3 * θ) = case4A4 kHat βHat := by
      have hmul : 3 * θ = Real.arccos (case4A4 kHat βHat) := by
        simp only [θ]
        ring
      rw [hmul, Real.cos_arccos hA4_bounds.1.le hA4_bounds.2.le]
    linarith [Real.cos_three_mul θ]
  set c₁ := Real.cos (θ + 2 * Real.pi / 3)
  set c₂ := Real.cos (θ + 4 * Real.pi / 3)
  have hc₁ : c₁ = -1 / 2 * c - Real.sqrt 3 / 2 * s := by
    simp only [c₁, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
    ring
  have hc₂ : c₂ = -1 / 2 * c + Real.sqrt 3 / 2 * s := by
    simp only [c₂, Real.cos_add, cos_four_pi_div_three, sin_four_pi_div_three]
    ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum : c + c₁ + c₂ = 0 := by
    rw [hc₁, hc₂]
    ring
  have hpair : c * c₁ + c * c₂ + c₁ * c₂ = -3 / 4 := by
    rw [hc₁, hc₂]
    nlinarith [hsq3, hcs]
  have hprod_c : c * c₁ * c₂ = case4A4 kHat βHat / 4 := by
    rw [hc₁, hc₂]
    have hstep : c * (-1 / 2 * c - Real.sqrt 3 / 2 * s) *
        (-1 / 2 * c + Real.sqrt 3 / 2 * s) =
        c * (1 / 4 * c ^ 2 - 1 / 4 * (Real.sqrt 3) ^ 2 * s ^ 2) := by ring
    rw [hstep, hsq3]
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    rw [hs2]
    linarith [hc3]
  set A₃ := case4A3 kHat
  have hA3_sq : A₃ ^ 2 = 4 / 9 * (kHat ^ 2 - 3) := by
    dsimp only [A₃]
    rw [case4A3_def, mul_pow, show r ^ 2 = kHat ^ 2 - 3 from hr_sq]
    ring
  have hA3_cub_A4 :
      A₃ ^ 3 * case4A4 kHat βHat = -4 / 27 * (2 * kHat ^ 3 - 9 * kHat + 27 * βHat) := by
    dsimp only [A₃]
    rw [case4A3_def, case4A4_def]
    have hnum : (2 / 3 * r) ^ 3 = 8 / 27 * r * r ^ 2 := by ring
    have hden : 6 - 2 * kHat ^ 2 = -2 * r ^ 2 := by linarith [hr_sq]
    rw [hnum, hden]
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    field_simp [hr_pos.ne', hr2_ne]
    ring
  have hv1R : (A₃ * c - kHat / 3) + (A₃ * c₁ - kHat / 3) + (A₃ * c₂ - kHat / 3) = -kHat := by
    calc
      (A₃ * c - kHat / 3) + (A₃ * c₁ - kHat / 3) + (A₃ * c₂ - kHat / 3)
          = A₃ * (c + c₁ + c₂) - kHat := by ring
      _ = -kHat := by rw [hsum]; ring
  have hv2R : (A₃ * c - kHat / 3) * (A₃ * c₁ - kHat / 3) +
      (A₃ * c - kHat / 3) * (A₃ * c₂ - kHat / 3) +
      (A₃ * c₁ - kHat / 3) * (A₃ * c₂ - kHat / 3) = 1 := by
    calc
      (A₃ * c - kHat / 3) * (A₃ * c₁ - kHat / 3) +
          (A₃ * c - kHat / 3) * (A₃ * c₂ - kHat / 3) +
          (A₃ * c₁ - kHat / 3) * (A₃ * c₂ - kHat / 3)
          = A₃ ^ 2 * (c * c₁ + c * c₂ + c₁ * c₂) -
              2 / 3 * kHat * A₃ * (c + c₁ + c₂) + kHat ^ 2 / 3 := by ring
      _ = 4 / 9 * (kHat ^ 2 - 3) * (-3 / 4) - 2 / 3 * kHat * A₃ * 0 + kHat ^ 2 / 3 := by
            rw [hpair, hsum, hA3_sq]
      _ = 1 := by ring
  have hv3R : (A₃ * c - kHat / 3) * (A₃ * c₁ - kHat / 3) * (A₃ * c₂ - kHat / 3) = -βHat := by
    calc
      (A₃ * c - kHat / 3) * (A₃ * c₁ - kHat / 3) * (A₃ * c₂ - kHat / 3)
          = A₃ ^ 3 * (c * c₁ * c₂) - kHat / 3 * A₃ ^ 2 * (c * c₁ + c * c₂ + c₁ * c₂) +
              kHat ^ 2 / 9 * A₃ * (c + c₁ + c₂) - kHat ^ 3 / 27 := by ring
      _ = A₃ ^ 3 * (case4A4 kHat βHat / 4) -
            kHat / 3 * (4 / 9 * (kHat ^ 2 - 3)) * (-3 / 4) +
            kHat ^ 2 / 9 * A₃ * 0 - kHat ^ 3 / 27 := by
            rw [hprod_c, hpair, hsum, hA3_sq]
      _ = (A₃ ^ 3 * case4A4 kHat βHat) / 4 + kHat * (kHat ^ 2 - 3) / 9 - kHat ^ 3 / 27 := by ring
      _ = (-4 / 27 * (2 * kHat ^ 3 - 9 * kHat + 27 * βHat)) / 4 +
            kHat * (kHat ^ 2 - 3) / 9 - kHat ^ 3 / 27 := by rw [hA3_cub_A4]
      _ = -βHat := by ring
  apply cubicPoly_eq_prod_of_vieta
  · simp only [case4Roots_def]
    exact_mod_cast hv1R
  · simp only [case4Roots_def]
    exact_mod_cast hv2R
  · simp only [case4Roots_def]
    exact_mod_cast hv3R

/-- Every component of `case4Roots kHat βHat` is a root of `cubicPoly (kHat : ℂ) (βHat : ℂ)` when
`0 < cubicDiscrim kHat βHat`. -/
theorem case4Roots_isRoot {kHat βHat : ℝ} (hΔ : 0 < cubicDiscrim kHat βHat) :
    let r := case4Roots kHat βHat
    (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.1 = 0 ∧
      (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.1 = 0 ∧
      (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.2 = 0 :=
  isRoots_of_eq_prod (case4Roots_eq_prod hΔ)

end Case4

/-! ### Unified root classification (`prop:u_sol`) -/

section Classification

/-- Unified complex root triple `(u₁, u₂, u₃)` of `u ^ 3 + kHat * u ^ 2 + u + βHat = 0` across
all four discriminant and parameter regimes. -/
noncomputable def cubicRoots (kHat βHat : ℝ) : ℂ × ℂ × ℂ :=
  if cubicDiscrim kHat βHat < 0 then case1Roots kHat βHat
  else if cubicDiscrim kHat βHat = 0 then
    if kHat ^ 2 = 3 then case2Roots kHat else case3Roots kHat βHat
  else case4Roots kHat βHat

/-- Definitional expansion of `cubicRoots`. -/
theorem cubicRoots_def (kHat βHat : ℝ) :
    cubicRoots kHat βHat =
      if cubicDiscrim kHat βHat < 0 then case1Roots kHat βHat
      else if cubicDiscrim kHat βHat = 0 then
        if kHat ^ 2 = 3 then case2Roots kHat else case3Roots kHat βHat
      else case4Roots kHat βHat := rfl

/-- Complete root classification for `cubicPoly (kHat : ℂ) (βHat : ℂ)` across all `(kHat, βHat)`
in `ℝ × ℝ`: in every regime, `cubicRoots kHat βHat` gives the exact three roots (with
multiplicities), splits `cubicPoly`, and accounts for every complex root of the cubic. -/
theorem cubic_roots_classification (kHat βHat : ℝ) :
    let r := cubicRoots kHat βHat
    ( (cubicDiscrim kHat βHat < 0 ∧ r = case1Roots kHat βHat) ∨
      (cubicDiscrim kHat βHat = 0 ∧ kHat ^ 2 = 3 ∧ r = case2Roots kHat) ∨
      (cubicDiscrim kHat βHat = 0 ∧ kHat ^ 2 ≠ 3 ∧ r = case3Roots kHat βHat) ∨
      (0 < cubicDiscrim kHat βHat ∧ r = case4Roots kHat βHat) ) ∧
    (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = cubicPoly (kHat : ℂ) (βHat : ℂ) ∧
    (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.1 = 0 ∧
    (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.1 = 0 ∧
    (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval r.2.2 = 0 ∧
    (∀ z : ℂ, (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval z = 0 ↔
      z = r.1 ∨ z = r.2.1 ∨ z = r.2.2) := by
  have hprod :
      (X - C (cubicRoots kHat βHat).1) *
        (X - C (cubicRoots kHat βHat).2.1) *
        (X - C (cubicRoots kHat βHat).2.2) = cubicPoly (kHat : ℂ) (βHat : ℂ) := by
    rw [cubicRoots_def]
    split_ifs with h1 h2 h3
    · exact case1Roots_eq_prod h1
    · exact case2Roots_eq_prod h2 h3
    · exact case3Roots_eq_prod h2 h3
    · exact case4Roots_eq_prod (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
  have hbranch :
      (cubicDiscrim kHat βHat < 0 ∧ cubicRoots kHat βHat = case1Roots kHat βHat) ∨
      (cubicDiscrim kHat βHat = 0 ∧ kHat ^ 2 = 3 ∧ cubicRoots kHat βHat = case2Roots kHat) ∨
      (cubicDiscrim kHat βHat = 0 ∧ kHat ^ 2 ≠ 3 ∧ cubicRoots kHat βHat = case3Roots kHat βHat) ∨
      (0 < cubicDiscrim kHat βHat ∧ cubicRoots kHat βHat = case4Roots kHat βHat) := by
    rw [cubicRoots_def]
    split_ifs with h1 h2 h3
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr (Or.inl ⟨h2, h3, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), rfl⟩))
  exact ⟨hbranch, hprod, (isRoots_of_eq_prod hprod).1, (isRoots_of_eq_prod hprod).2.1,
    (isRoots_of_eq_prod hprod).2.2, mem_roots_iff_of_eq_prod hprod⟩

end Classification

end Papers.arxiv_2505_02155
