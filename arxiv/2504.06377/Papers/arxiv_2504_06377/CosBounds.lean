module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashee Sinha, Priya B. Jain, Antonio Mihara,
   Rene O. Medrano-T, Ján Mináč, Lyle E. Muller, Roberto C. Budzinski, "Geometric perspective of
   linear stability in finite networks of nonlinear oscillators", arXiv:2504.06377,
   https://arxiv.org/abs/2504.06377. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Alternating Taylor Bounds and Scaled Rational-Angle Cosine Approximations

This module establishes rigorous alternating Taylor polynomial bounds on `[0, ∞)` for `Real.cos`
and `Real.sin`, builds a computable pure-integer octant-reduced rational-`π` cosine and sine
approximation scaled by `10 ^ 6`, proves uniform `5 / 10 ^ 6` and `1 / 10 ^ 5` error bounds across
all rational multiples of `π` and `2π`, and provides linear-combination and product error-transfer
lemmas for certifying finite Kuramoto stability eigenvalue signs by integer arithmetic.

## Main declarations

* `Papers.«arxiv-2504.06377».cos_le_taylor4`, `Papers.«arxiv-2504.06377».cos_ge_taylor6`,
  `Papers.«arxiv-2504.06377».cos_le_taylor8`: alternating degree-4, degree-6, and degree-8
  Taylor bounds for `Real.cos x` on `0 ≤ x`.
* `Papers.«arxiv-2504.06377».sin_le_taylor5`, `Papers.«arxiv-2504.06377».sin_ge_taylor7`,
  `Papers.«arxiv-2504.06377».sin_le_taylor9`: alternating degree-5, degree-7, and degree-9
  Taylor bounds for `Real.sin x` on `0 ≤ x`.
* `Papers.«arxiv-2504.06377».cosPiRatApprox`, `Papers.«arxiv-2504.06377».cosPiApprox`,
  `Papers.«arxiv-2504.06377».cosTwoPiApprox`, `Papers.«arxiv-2504.06377».cosTwoPiIntApprox`,
  `Papers.«arxiv-2504.06377».sinPiRatApprox`, `Papers.«arxiv-2504.06377».sinTwoPiApprox`:
  computable `10 ^ 6`-scaled integer approximations to `cos(π · num / den)`, `cos(π r / k)`,
  `cos(2π a / N)`, `cos(2π z / N)`, `sin(π · num / den)`, and `sin(2π a / N)` via periodicity
  and octant reduction to `[0, π / 4]`.
* `Papers.«arxiv-2504.06377».abs_cos_pi_mul_int_div_sub_approx_le_five`,
  `Papers.«arxiv-2504.06377».abs_cos_pi_mul_int_div_sub_approx_le`,
  `Papers.«arxiv-2504.06377».abs_cos_two_pi_div_sub_approx_le`,
  `Papers.«arxiv-2504.06377».abs_cos_two_pi_int_div_sub_approx_le`,
  `Papers.«arxiv-2504.06377».abs_cos_two_pi_mul_rat_sub_approx_le`,
  `Papers.«arxiv-2504.06377».abs_cos_pi_div_sub_approx_le`: uniform `5 / 10 ^ 6` and `1 / 10 ^ 5`
  error bounds for all positive denominators and all integer/natural numerators, together with
  concrete specializations for `N = 21`, `N = 101`, `k = 10`, phase-lag shifted angles, and
  cosine products (`Papers.«arxiv-2504.06377».abs_cos_two_pi_div_21_sub_approx_le`,
  `Papers.«arxiv-2504.06377».abs_cos_two_pi_div_101_sub_approx_le`,
  `Papers.«arxiv-2504.06377».abs_cos_pi_div_10_sub_approx_le`,
  `Papers.«arxiv-2504.06377».abs_cos_two_pi_add_pi_div_sub_approx_le`,
  `Papers.«arxiv-2504.06377».abs_cos_two_pi_mul_cos_pi_sub_approx_le`).
* `Papers.«arxiv-2504.06377».abs_sum_mul_sub_div_le`,
  `Papers.«arxiv-2504.06377».sum_int_mul_neg_of_approx`,
  `Papers.«arxiv-2504.06377».sum_int_mul_pos_of_approx`: `Finset.sum` error-transfer and integer
  sign certification lemmas for linear combinations of approximated quantities.
* `Papers.«arxiv-2504.06377».cos_two_pi_div_ten_gt_four_fifths`,
  `Papers.«arxiv-2504.06377».cos_two_pi_div_101_gt`,
  `Papers.«arxiv-2504.06377».kring_21_2_mode_3_1_instability_sum_pos`,
  `Papers.«arxiv-2504.06377».kring_101_10_mode_3_stability_sum_neg`: concrete trigonometric,
  `N = 21`, `k = 2`, `q = 3` instability, and `N = 101`, `k = 10`, `q = 3` all-mode stability
  witnesses.

## Source correspondence

* Numerical/analytical certification infrastructure supporting finite `k`-ring and
  Sakaguchi–Kuramoto linear stability predictions in `arXiv:2504.06377v1` (Eqs.
  `eq:eigenvalues_stability`, `eq:eigenvalues_cdt_stability`, Figs.
  `fig:stability_finite_continuum`, `fig:stability_eigenvalues_cdt`, Sec. `sec:phase_lag`,
  Fig. `fig:stability_phase_lag`).
-/

@[expose] public section

namespace Papers.arxiv_2504_06377

/-! ### Alternating Taylor polynomial bounds on `[0, ∞)` -/

private lemma nonneg_of_deriv_nonneg_of_zero (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (hnonneg : ∀ t, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hdiff : Differentiable ℝ f := fun t ↦ (hderiv t).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    exact hnonneg t ht.le
  simpa [hf0] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx

/-- Degree-4 alternating Taylor upper bound for `Real.cos x` on `0 ≤ x`. -/
theorem cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x by linarith
  refine nonneg_of_deriv_nonneg_of_zero (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (by norm_num) (fun t ↦ ?_)
    (fun t ht ↦ sub_nonneg.mpr (Real.sin_ge_sub_cube ht)) hx
  exact ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
    ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)

/-- Degree-5 alternating Taylor upper bound for `Real.sin x` on `0 ≤ x`. -/
theorem sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  suffices 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x by linarith
  refine nonneg_of_deriv_nonneg_of_zero (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (by norm_num) (fun t ↦ ?_)
    (fun t ht ↦ sub_nonneg.mpr (cos_le_taylor4 ht)) hx
  exact ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
    ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)

/-- Degree-6 alternating Taylor lower bound for `Real.cos x` on `0 ≤ x`. -/
theorem cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) by linarith
  refine nonneg_of_deriv_nonneg_of_zero
    (fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) (by norm_num) (fun t ↦ ?_)
    (fun t ht ↦ sub_nonneg.mpr (sin_le_taylor5 ht)) hx
  exact ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
    ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
    ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring)

/-- Degree-7 alternating Taylor lower bound for `Real.sin x` on `0 ≤ x`. -/
theorem sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  suffices 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) by linarith
  refine nonneg_of_deriv_nonneg_of_zero
    (fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by norm_num) (fun t ↦ ?_)
    (fun t ht ↦ sub_nonneg.mpr (cos_ge_taylor6 ht)) hx
  exact ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
    ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
    ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring)

/-- Degree-8 alternating Taylor upper bound for `Real.cos x` on `0 ≤ x`. -/
theorem cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  suffices 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x by linarith
  refine nonneg_of_deriv_nonneg_of_zero
    (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by norm_num)
    (fun t ↦ ?_) (fun t ht ↦ sub_nonneg.mpr (sin_ge_taylor7 ht)) hx
  exact ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
    ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
    ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)

/-- Degree-9 alternating Taylor upper bound for `Real.sin x` on `0 ≤ x`. -/
theorem sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  suffices 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - Real.sin x by
    linarith
  refine nonneg_of_deriv_nonneg_of_zero
    (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - Real.sin t)
    (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (by norm_num) (fun t ↦ ?_) (fun t ht ↦ sub_nonneg.mpr (cos_le_taylor8 ht)) hx
  exact ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
    ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
    ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)

/-! ### Scaled (`10 ^ 6`) octant and rational-`π` trigonometric approximations -/

/-- Pure-integer `10 ^ 6`-scaled degree-6 Taylor approximation to `cos(π p / q)` on the first
octant `4 * p ≤ q`. -/
def cosOctantApprox (p q : ℕ) : ℤ :=
  let t : ℕ := p * 31415927 / q
  1000000 - Int.ofNat (t ^ 2 / 200000000) + Int.ofNat (t ^ 4 / (24 * 10 ^ 22)) -
    Int.ofNat (t ^ 6 / (720 * 10 ^ 36))

/-- Pure-integer `10 ^ 6`-scaled degree-7 Taylor approximation to `sin(π p / q)` on the first
octant `4 * p ≤ q`. -/
def sinOctantApprox (p q : ℕ) : ℤ :=
  let t : ℕ := p * 31415927 / q
  Int.ofNat (t / 10) - Int.ofNat (t ^ 3 / (6 * 10 ^ 15)) +
    Int.ofNat (t ^ 5 / (120 * 10 ^ 29)) - Int.ofNat (t ^ 7 / (5040 * 10 ^ 43))

/-- Pure-integer `10 ^ 6`-scaled approximation to `cos(π m / q)` on the first quadrant
`2 * m ≤ q`, reducing `(π / 4, π / 2]` to `[0, π / 4]` via `cos θ = sin(π / 2 - θ)`. -/
def cosFirstQuadApprox (m q : ℕ) : ℤ :=
  if 4 * m ≤ q then cosOctantApprox m q else sinOctantApprox (q - 2 * m) (2 * q)

/-- Computable `10 ^ 6`-scaled integer approximation to `Real.cos (Real.pi * num / den)` for any
`num : ℤ` and `den : ℕ`, using `2π`-periodicity and quadrant/octant reflections into `[0, π / 4]`.
Returns `10 ^ 6` when `den = 0`. -/
def cosPiRatApprox (num : ℤ) (den : ℕ) : ℤ :=
  if den = 0 then 1000000
  else
    let m : ℕ := num.natAbs % (2 * den)
    let m₁ : ℕ := if m ≤ den then m else 2 * den - m
    if 2 * m₁ ≤ den then cosFirstQuadApprox m₁ den else -cosFirstQuadApprox (den - m₁) den

/-- Definitional unfolding of `cosPiRatApprox`. -/
theorem cosPiRatApprox_def (num : ℤ) (den : ℕ) :
    cosPiRatApprox num den =
      if den = 0 then 1000000
      else
        let m : ℕ := num.natAbs % (2 * den)
        let m₁ : ℕ := if m ≤ den then m else 2 * den - m
        if 2 * m₁ ≤ den then cosFirstQuadApprox m₁ den
        else -cosFirstQuadApprox (den - m₁) den := rfl

@[simp]
theorem cosPiRatApprox_zero_left (den : ℕ) : cosPiRatApprox 0 den = 1000000 := by
  by_cases h : den = 0 <;> simp [cosPiRatApprox, h, cosFirstQuadApprox, cosOctantApprox]

@[simp]
theorem cosPiRatApprox_neg (num : ℤ) (den : ℕ) :
    cosPiRatApprox (-num) den = cosPiRatApprox num den := by
  simp [cosPiRatApprox]

/-- Computable `10 ^ 6`-scaled integer approximation to `Real.cos (Real.pi * r / k)`. -/
def cosPiApprox (k r : ℕ) : ℤ :=
  cosPiRatApprox (r : ℤ) k

/-- Definitional unfolding of `cosPiApprox`. -/
theorem cosPiApprox_def (k r : ℕ) : cosPiApprox k r = cosPiRatApprox (r : ℤ) k := rfl

@[simp]
theorem cosPiApprox_zero_right (k : ℕ) : cosPiApprox k 0 = 1000000 := by
  simp [cosPiApprox]

/-- Computable `10 ^ 6`-scaled integer approximation to `Real.cos (2 * Real.pi * a / N)`. -/
def cosTwoPiApprox (N a : ℕ) : ℤ :=
  cosPiRatApprox (2 * (a : ℤ)) N

/-- Definitional unfolding of `cosTwoPiApprox`. -/
theorem cosTwoPiApprox_def (N a : ℕ) : cosTwoPiApprox N a = cosPiRatApprox (2 * (a : ℤ)) N := rfl

@[simp]
theorem cosTwoPiApprox_zero_right (N : ℕ) : cosTwoPiApprox N 0 = 1000000 := by
  simp [cosTwoPiApprox]

/-- Computable `10 ^ 6`-scaled integer approximation to `Real.cos (2 * Real.pi * z / N)` for
signed integer numerators `z : ℤ`. -/
def cosTwoPiIntApprox (N : ℕ) (z : ℤ) : ℤ :=
  cosPiRatApprox (2 * z) N

/-- Definitional unfolding of `cosTwoPiIntApprox`. -/
theorem cosTwoPiIntApprox_def (N : ℕ) (z : ℤ) :
    cosTwoPiIntApprox N z = cosPiRatApprox (2 * z) N := rfl

@[simp]
theorem cosTwoPiIntApprox_natCast (N a : ℕ) :
    cosTwoPiIntApprox N (a : ℤ) = cosTwoPiApprox N a := rfl

@[simp]
theorem cosTwoPiIntApprox_neg (N : ℕ) (z : ℤ) :
    cosTwoPiIntApprox N (-z) = cosTwoPiIntApprox N z := by
  rw [cosTwoPiIntApprox, mul_neg, cosPiRatApprox_neg, cosTwoPiIntApprox]

/-- Computable `10 ^ 6`-scaled integer approximation to `Real.sin (Real.pi * num / den)` via
`sin θ = cos(π / 2 - θ)`. -/
def sinPiRatApprox (num : ℤ) (den : ℕ) : ℤ :=
  if den = 0 then 0 else cosPiRatApprox ((den : ℤ) - 2 * num) (2 * den)

/-- Definitional unfolding of `sinPiRatApprox`. -/
theorem sinPiRatApprox_def (num : ℤ) (den : ℕ) :
    sinPiRatApprox num den =
      if den = 0 then 0 else cosPiRatApprox ((den : ℤ) - 2 * num) (2 * den) := rfl

/-- Computable `10 ^ 6`-scaled integer approximation to `Real.sin (2 * Real.pi * a / N)`. -/
def sinTwoPiApprox (N a : ℕ) : ℤ :=
  sinPiRatApprox (2 * (a : ℤ)) N

/-- Definitional unfolding of `sinTwoPiApprox`. -/
theorem sinTwoPiApprox_def (N a : ℕ) :
    sinTwoPiApprox N a = sinPiRatApprox (2 * (a : ℤ)) N := rfl

/-! ### Octant error analysis and range bounds -/

private lemma nat_div_cast_bounds (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) - 1 < ((a / d : ℕ) : ℝ) ∧ ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmod : (d : ℝ) * ((a / d : ℕ) : ℝ) + ((a % d : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Nat.div_add_mod a d
  have hlt : ((a % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt a hd
  have hnn : (0 : ℝ) ≤ ((a % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdiv : (a : ℝ) / (d : ℝ) = ((a / d : ℕ) : ℝ) + ((a % d : ℕ) : ℝ) / (d : ℝ) := by
    field_simp [hdR.ne']
    linarith
  have hr_nn : 0 ≤ ((a % d : ℕ) : ℝ) / (d : ℝ) := div_nonneg hnn hdR.le
  have hr_lt : ((a % d : ℕ) : ℝ) / (d : ℝ) < 1 := (div_lt_one hdR).mpr hlt
  constructor <;> linarith

private lemma pi_scaled_bounds :
    (31415926 : ℝ) / 10 ^ 7 < Real.pi ∧ Real.pi < (31415927 : ℝ) / 10 ^ 7 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> linarith

private lemma octant_arg_bounds {p q : ℕ} (hq : 0 < q) (hpq : 4 * p ≤ q) :
    p * 31415927 / q ≤ 7853982 ∧
      |Real.pi * (p : ℝ) / (q : ℝ) - ((p * 31415927 / q : ℕ) : ℝ) / 10 ^ 7| ≤ 2 / 10 ^ 7 := by
  have ht_le : p * 31415927 / q ≤ 7853982 := by
    refine Nat.div_le_of_le_mul ?_
    omega
  refine ⟨ht_le, ?_⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqR : (p : ℝ) / (q : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hqR (by norm_num)]
    have hpq' : (4 : ℝ) * (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    linarith
  have hpnn : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hqR.le
  obtain ⟨ht_gt, ht_le'⟩ := nat_div_cast_bounds (p * 31415927) q hq
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_scaled_bounds
  rw [abs_le]
  have hcast : ((p * 31415927 : ℕ) : ℝ) / (q : ℝ) = 31415927 * ((p : ℝ) / (q : ℝ)) := by
    push_cast
    ring
  have hrew : Real.pi * (p : ℝ) / (q : ℝ) = Real.pi * ((p : ℝ) / (q : ℝ)) := by ring
  rw [hcast] at ht_gt ht_le'
  rw [hrew]
  constructor <;> nlinarith

private lemma cosOctantApprox_bounds {p q : ℕ} (hq : 0 < q) (hpq : 4 * p ≤ q) :
    (0 ≤ cosOctantApprox p q ∧ cosOctantApprox p q ≤ 1000000) ∧
      |Real.cos (Real.pi * (p : ℝ) / (q : ℝ)) - (cosOctantApprox p q : ℝ) / 10 ^ 6| ≤
        5 / 10 ^ 6 := by
  obtain ⟨ht_le, harg⟩ := octant_arg_bounds hq hpq
  let t : ℕ := p * 31415927 / q
  have happ_int : cosOctantApprox p q = 1000000 - Int.ofNat (t ^ 2 / 200000000) +
      Int.ofNat (t ^ 4 / (24 * 10 ^ 22)) - Int.ofNat (t ^ 6 / (720 * 10 ^ 36)) := rfl
  let u : ℝ := (t : ℝ) / 10 ^ 7
  have hu_nn : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hu_le : u ≤ 79 / 100 := by
    have htR : (t : ℝ) ≤ 7853982 := by exact_mod_cast ht_le
    dsimp [u]
    linarith
  have hu8 : u ^ 8 / 40320 ≤ (38 : ℝ) / 10 ^ 7 := by
    have hpow : u ^ 8 ≤ (79 / 100 : ℝ) ^ 8 := pow_le_pow_left₀ hu_nn hu_le 8
    linarith
  obtain ⟨hA1, hA2⟩ := nat_div_cast_bounds (t ^ 2) 200000000 (by norm_num)
  obtain ⟨hB1, hB2⟩ := nat_div_cast_bounds (t ^ 4) (24 * 10 ^ 22) (by norm_num)
  obtain ⟨hC1, hC2⟩ := nat_div_cast_bounds (t ^ 6) (720 * 10 ^ 36) (by norm_num)
  have heqA : ((t ^ 2 : ℕ) : ℝ) / (200000000 : ℕ) = 10 ^ 6 * (u ^ 2 / 2) := by
    dsimp [u]; push_cast; ring
  have heqB : ((t ^ 4 : ℕ) : ℝ) / ((24 * 10 ^ 22 : ℕ) : ℝ) = 10 ^ 6 * (u ^ 4 / 24) := by
    dsimp [u]; push_cast; ring
  have heqC : ((t ^ 6 : ℕ) : ℝ) / ((720 * 10 ^ 36 : ℕ) : ℝ) = 10 ^ 6 * (u ^ 6 / 720) := by
    dsimp [u]; push_cast; ring
  rw [heqA] at hA1 hA2
  rw [heqB] at hB1 hB2
  rw [heqC] at hC1 hC2
  have hcos_lo := cos_ge_taylor6 hu_nn
  have hcos_hi := cos_le_taylor8 hu_nn
  have happ_cast : (cosOctantApprox p q : ℝ) = 1000000 - ((t ^ 2 / 200000000 : ℕ) : ℝ) +
      ((t ^ 4 / (24 * 10 ^ 22) : ℕ) : ℝ) - ((t ^ 6 / (720 * 10 ^ 36) : ℕ) : ℝ) := by
    rw [happ_int]
    push_cast
    rfl
  have herr_u : |Real.cos u - (cosOctantApprox p q : ℝ) / 10 ^ 6| ≤ (48 : ℝ) / 10 ^ 7 := by
    rw [abs_le, happ_cast]
    constructor <;> linarith
  have hlip : |Real.cos (Real.pi * (p : ℝ) / (q : ℝ)) - Real.cos u| ≤ 2 / 10 ^ 7 :=
    (Real.abs_cos_sub_cos_le _ _).trans harg
  have herr_tot :
      |Real.cos (Real.pi * (p : ℝ) / (q : ℝ)) - (cosOctantApprox p q : ℝ) / 10 ^ 6| ≤
        5 / 10 ^ 6 := by
    calc |Real.cos (Real.pi * (p : ℝ) / (q : ℝ)) - (cosOctantApprox p q : ℝ) / 10 ^ 6|
        = |(Real.cos (Real.pi * (p : ℝ) / (q : ℝ)) - Real.cos u) +
            (Real.cos u - (cosOctantApprox p q : ℝ) / 10 ^ 6)| := by ring_nf
      _ ≤ |Real.cos (Real.pi * (p : ℝ) / (q : ℝ)) - Real.cos u| +
            |Real.cos u - (cosOctantApprox p q : ℝ) / 10 ^ 6| := abs_add_le _ _
      _ ≤ 2 / 10 ^ 7 + 48 / 10 ^ 7 := add_le_add hlip herr_u
      _ = 5 / 10 ^ 6 := by norm_num
  refine ⟨⟨?_, ?_⟩, herr_tot⟩
  · have hcos_pos : (1 : ℝ) / 2 ≤ Real.cos u := by
      have hu2 : u ^ 2 ≤ (79 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
      have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
      linarith
    have hposR : (0 : ℝ) ≤ (cosOctantApprox p q : ℝ) := by
      rw [abs_le] at herr_u
      linarith
    exact_mod_cast hposR
  · have ht_le' : t ≤ 7853982 := ht_le
    have hB_le_A : t ^ 4 / (24 * 10 ^ 22) ≤ t ^ 2 / 200000000 := by
      have ht2 : t ^ 2 ≤ 12 * 10 ^ 14 := by nlinarith
      calc t ^ 4 / (24 * 10 ^ 22)
          = (t ^ 2 * t ^ 2) / (200000000 * (12 * 10 ^ 14)) := by ring_nf
        _ ≤ (t ^ 2 * (12 * 10 ^ 14)) / (200000000 * (12 * 10 ^ 14)) :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ ht2)
        _ = t ^ 2 / 200000000 := Nat.mul_div_mul_right _ _ (by positivity)
    rw [happ_int]
    simp only [Int.ofNat_eq_natCast]
    omega

private lemma sinOctantApprox_bounds {p q : ℕ} (hq : 0 < q) (hpq : 4 * p ≤ q) :
    (0 ≤ sinOctantApprox p q ∧ sinOctantApprox p q ≤ 1000000) ∧
      |Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) - (sinOctantApprox p q : ℝ) / 10 ^ 6| ≤
        5 / 10 ^ 6 := by
  obtain ⟨ht_le, harg⟩ := octant_arg_bounds hq hpq
  let t : ℕ := p * 31415927 / q
  have ht_le' : t ≤ 7853982 := ht_le
  have happ_int : sinOctantApprox p q = Int.ofNat (t / 10) - Int.ofNat (t ^ 3 / (6 * 10 ^ 15)) +
      Int.ofNat (t ^ 5 / (120 * 10 ^ 29)) - Int.ofNat (t ^ 7 / (5040 * 10 ^ 43)) := rfl
  let u : ℝ := (t : ℝ) / 10 ^ 7
  have hu_nn : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hu_le : u ≤ 79 / 100 := by
    have htR : (t : ℝ) ≤ 7853982 := by exact_mod_cast ht_le'
    dsimp [u]
    linarith
  have hu9 : u ^ 9 / 362880 ≤ (4 : ℝ) / 10 ^ 7 := by
    have hpow : u ^ 9 ≤ (79 / 100 : ℝ) ^ 9 := pow_le_pow_left₀ hu_nn hu_le 9
    linarith
  obtain ⟨hA1, hA2⟩ := nat_div_cast_bounds t 10 (by norm_num)
  obtain ⟨hB1, hB2⟩ := nat_div_cast_bounds (t ^ 3) (6 * 10 ^ 15) (by norm_num)
  obtain ⟨hC1, hC2⟩ := nat_div_cast_bounds (t ^ 5) (120 * 10 ^ 29) (by norm_num)
  obtain ⟨hD1, hD2⟩ := nat_div_cast_bounds (t ^ 7) (5040 * 10 ^ 43) (by norm_num)
  have heqA : (t : ℝ) / (10 : ℕ) = 10 ^ 6 * u := by dsimp [u]; ring
  have heqB : ((t ^ 3 : ℕ) : ℝ) / ((6 * 10 ^ 15 : ℕ) : ℝ) = 10 ^ 6 * (u ^ 3 / 6) := by
    dsimp [u]; push_cast; ring
  have heqC : ((t ^ 5 : ℕ) : ℝ) / ((120 * 10 ^ 29 : ℕ) : ℝ) = 10 ^ 6 * (u ^ 5 / 120) := by
    dsimp [u]; push_cast; ring
  have heqD : ((t ^ 7 : ℕ) : ℝ) / ((5040 * 10 ^ 43 : ℕ) : ℝ) = 10 ^ 6 * (u ^ 7 / 5040) := by
    dsimp [u]; push_cast; ring
  rw [heqA] at hA1 hA2
  rw [heqB] at hB1 hB2
  rw [heqC] at hC1 hC2
  rw [heqD] at hD1 hD2
  have hsin_lo := sin_ge_taylor7 hu_nn
  have hsin_hi := sin_le_taylor9 hu_nn
  have happ_cast : (sinOctantApprox p q : ℝ) = ((t / 10 : ℕ) : ℝ) -
      ((t ^ 3 / (6 * 10 ^ 15) : ℕ) : ℝ) + ((t ^ 5 / (120 * 10 ^ 29) : ℕ) : ℝ) -
      ((t ^ 7 / (5040 * 10 ^ 43) : ℕ) : ℝ) := by
    rw [happ_int]
    push_cast
    rfl
  have herr_u : |Real.sin u - (sinOctantApprox p q : ℝ) / 10 ^ 6| ≤ (24 : ℝ) / 10 ^ 7 := by
    rw [abs_le, happ_cast]
    constructor <;> linarith
  have hlip : |Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) - Real.sin u| ≤ 2 / 10 ^ 7 :=
    (Real.abs_sin_sub_sin_le _ _).trans harg
  have herr_tot :
      |Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) - (sinOctantApprox p q : ℝ) / 10 ^ 6| ≤
        5 / 10 ^ 6 := by
    calc |Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) - (sinOctantApprox p q : ℝ) / 10 ^ 6|
        = |(Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) - Real.sin u) +
            (Real.sin u - (sinOctantApprox p q : ℝ) / 10 ^ 6)| := by ring_nf
      _ ≤ |Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) - Real.sin u| +
            |Real.sin u - (sinOctantApprox p q : ℝ) / 10 ^ 6| := abs_add_le _ _
      _ ≤ 2 / 10 ^ 7 + 24 / 10 ^ 7 := add_le_add hlip herr_u
      _ ≤ 5 / 10 ^ 6 := by norm_num
  have ht2 : t ^ 2 ≤ 6 * 10 ^ 14 := by nlinarith
  have hA_le : t / 10 ≤ 785398 := by omega
  have hB_le_A : t ^ 3 / (6 * 10 ^ 15) ≤ t / 10 := by
    calc t ^ 3 / (6 * 10 ^ 15)
        = (t * t ^ 2) / (10 * (6 * 10 ^ 14)) := by ring_nf
      _ ≤ (t * (6 * 10 ^ 14)) / (10 * (6 * 10 ^ 14)) :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ ht2)
      _ = t / 10 := Nat.mul_div_mul_right _ _ (by positivity)
  have hC_le_B : t ^ 5 / (120 * 10 ^ 29) ≤ t ^ 3 / (6 * 10 ^ 15) := by
    have ht2' : t ^ 2 ≤ 20 * 10 ^ 14 := by omega
    calc t ^ 5 / (120 * 10 ^ 29)
        = (t ^ 3 * t ^ 2) / ((6 * 10 ^ 15) * (20 * 10 ^ 14)) := by ring_nf
      _ ≤ (t ^ 3 * (20 * 10 ^ 14)) / ((6 * 10 ^ 15) * (20 * 10 ^ 14)) :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ ht2')
      _ = t ^ 3 / (6 * 10 ^ 15) := Nat.mul_div_mul_right _ _ (by positivity)
  have hD_le_C : t ^ 7 / (5040 * 10 ^ 43) ≤ t ^ 5 / (120 * 10 ^ 29) := by
    have ht2'' : t ^ 2 ≤ 42 * 10 ^ 14 := by omega
    calc t ^ 7 / (5040 * 10 ^ 43)
        = (t ^ 5 * t ^ 2) / ((120 * 10 ^ 29) * (42 * 10 ^ 14)) := by ring_nf
      _ ≤ (t ^ 5 * (42 * 10 ^ 14)) / ((120 * 10 ^ 29) * (42 * 10 ^ 14)) :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ ht2'')
      _ = t ^ 5 / (120 * 10 ^ 29) := Nat.mul_div_mul_right _ _ (by positivity)
  refine ⟨⟨?_, ?_⟩, herr_tot⟩ <;>
  · rw [happ_int]
    simp only [Int.ofNat_eq_natCast]
    omega

private lemma cosFirstQuadApprox_bounds {m q : ℕ} (hq : 0 < q) (hmq : 2 * m ≤ q) :
    (0 ≤ cosFirstQuadApprox m q ∧ cosFirstQuadApprox m q ≤ 1000000) ∧
      |Real.cos (Real.pi * (m : ℝ) / (q : ℝ)) - (cosFirstQuadApprox m q : ℝ) / 10 ^ 6| ≤
        5 / 10 ^ 6 := by
  unfold cosFirstQuadApprox
  split_ifs with h4
  · exact cosOctantApprox_bounds hq h4
  · obtain ⟨hrange, herr⟩ := sinOctantApprox_bounds (q := 2 * q) (by omega) (p := q - 2 * m)
      (by omega)
    refine ⟨hrange, ?_⟩
    have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    have hang : Real.pi * ((q - 2 * m : ℕ) : ℝ) / ((2 * q : ℕ) : ℝ) =
        Real.pi / 2 - Real.pi * (m : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub hmq]
      push_cast
      field_simp [hqR]
    rw [hang, Real.sin_pi_div_two_sub] at herr
    exact herr

/-- `cosPiRatApprox num den` always lies in `[-10 ^ 6, 10 ^ 6]`. -/
theorem abs_cosPiRatApprox_le (num : ℤ) (den : ℕ) :
    |cosPiRatApprox num den| ≤ 10 ^ 6 := by
  by_cases h0 : den = 0
  · simp [cosPiRatApprox, h0]
  · have hden : 0 < den := Nat.pos_of_ne_zero h0
    simp only [cosPiRatApprox, h0, ↓reduceIte]
    set m : ℕ := num.natAbs % (2 * den)
    have hm_lt : m < 2 * den := Nat.mod_lt _ (by omega)
    set m₁ : ℕ := if m ≤ den then m else 2 * den - m
    have hm₁_le : m₁ ≤ den := by dsimp [m₁]; split_ifs <;> omega
    split_ifs with h2
    · obtain ⟨⟨hlo, hhi⟩, -⟩ := cosFirstQuadApprox_bounds hden h2
      rw [abs_le]; omega
    · obtain ⟨⟨hlo, hhi⟩, -⟩ := cosFirstQuadApprox_bounds (m := den - m₁) hden (by omega)
      rw [abs_neg, abs_le]; omega

/-- Sharp `5 / 10 ^ 6` uniform error bound for `cosPiRatApprox num den` across all positive
denominators `den` and all integer numerators `num`. -/
theorem abs_cos_pi_mul_int_div_sub_approx_le_five {den : ℕ} (hden : 0 < den) (num : ℤ) :
    |Real.cos (Real.pi * (num : ℝ) / (den : ℝ)) - (cosPiRatApprox num den : ℝ) / 10 ^ 6| ≤
      5 / 10 ^ 6 := by
  have hdenR : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden).ne'
  have hcos_abs : Real.cos (Real.pi * (num : ℝ) / (den : ℝ)) =
      Real.cos (Real.pi * (num.natAbs : ℝ) / (den : ℝ)) := by
    rcases Int.natAbs_eq num with h | h
    · rw [congrArg (Int.cast (R := ℝ)) h, Int.cast_natCast]
    · rw [congrArg (Int.cast (R := ℝ)) h, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div,
        Real.cos_neg]
  rw [hcos_abs]
  simp only [cosPiRatApprox, hden.ne', ↓reduceIte]
  set p : ℕ := num.natAbs
  set m : ℕ := p % (2 * den)
  have hm_lt : m < 2 * den := Nat.mod_lt _ (by omega)
  have hcos_mod : Real.cos (Real.pi * (p : ℝ) / (den : ℝ)) =
      Real.cos (Real.pi * (m : ℝ) / (den : ℝ)) := by
    have hdiv : ((2 * den) * (p / (2 * den)) + m : ℕ) = p := Nat.div_add_mod p (2 * den)
    have hpR : (p : ℝ) = 2 * (den : ℝ) * ((p / (2 * den) : ℕ) : ℝ) + (m : ℝ) := by
      exact_mod_cast hdiv.symm
    have hang : Real.pi * (p : ℝ) / (den : ℝ) =
        Real.pi * (m : ℝ) / (den : ℝ) + ((p / (2 * den) : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hpR]; field_simp [hdenR]; ring
    rw [hang, Real.cos_add_nat_mul_two_pi]
  rw [hcos_mod]
  set m₁ : ℕ := if m ≤ den then m else 2 * den - m
  have hm₁_le : m₁ ≤ den := by dsimp [m₁]; split_ifs <;> omega
  have hcos_m₁ : Real.cos (Real.pi * (m : ℝ) / (den : ℝ)) =
      Real.cos (Real.pi * (m₁ : ℝ) / (den : ℝ)) := by
    dsimp [m₁]
    split_ifs with hle
    · rfl
    · have hang : Real.pi * ((2 * den - m : ℕ) : ℝ) / (den : ℝ) =
          -(Real.pi * (m : ℝ) / (den : ℝ)) + (1 : ℕ) * (2 * Real.pi) := by
        rw [Nat.cast_sub hm_lt.le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp [hdenR]
        ring
      rw [hang, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  rw [hcos_m₁]
  split_ifs with h2
  · exact (cosFirstQuadApprox_bounds hden h2).2
  · obtain ⟨-, herr⟩ := cosFirstQuadApprox_bounds (m := den - m₁) hden (by omega)
    have hang : Real.pi * (m₁ : ℝ) / (den : ℝ) =
        Real.pi - Real.pi * ((den - m₁ : ℕ) : ℝ) / (den : ℝ) := by
      rw [Nat.cast_sub hm₁_le]
      field_simp [hdenR]
      ring
    rw [hang, Real.cos_pi_sub, Int.cast_neg]
    calc |-Real.cos (Real.pi * ((den - m₁ : ℕ) : ℝ) / (den : ℝ)) -
            -(cosFirstQuadApprox (den - m₁) den : ℝ) / 10 ^ 6|
        = |-(Real.cos (Real.pi * ((den - m₁ : ℕ) : ℝ) / (den : ℝ)) -
            (cosFirstQuadApprox (den - m₁) den : ℝ) / 10 ^ 6)| := by ring_nf
      _ = |Real.cos (Real.pi * ((den - m₁ : ℕ) : ℝ) / (den : ℝ)) -
            (cosFirstQuadApprox (den - m₁) den : ℝ) / 10 ^ 6| := abs_neg _
      _ ≤ 5 / 10 ^ 6 := herr

/-- Uniform `1 / 10 ^ 5` error bound for `cosPiRatApprox num den` across all `0 < den` and
`num : ℤ`. -/
theorem abs_cos_pi_mul_int_div_sub_approx_le {den : ℕ} (hden : 0 < den) (num : ℤ) :
    |Real.cos (Real.pi * (num : ℝ) / (den : ℝ)) - (cosPiRatApprox num den : ℝ) / 10 ^ 6| ≤
      1 / 10 ^ 5 :=
  (abs_cos_pi_mul_int_div_sub_approx_le_five hden num).trans (by norm_num)

/-! ### Uniform and concrete `2π a / N`, `π r / k`, phase-lag, and product bounds -/

/-- `cosTwoPiIntApprox N z` always lies in `[-10 ^ 6, 10 ^ 6]`. -/
theorem abs_cosTwoPiIntApprox_le (N : ℕ) (z : ℤ) :
    |cosTwoPiIntApprox N z| ≤ 10 ^ 6 :=
  abs_cosPiRatApprox_le (2 * z) N

/-- `cosTwoPiApprox N a` always lies in `[-10 ^ 6, 10 ^ 6]`. -/
theorem abs_cosTwoPiApprox_le (N a : ℕ) :
    |cosTwoPiApprox N a| ≤ 10 ^ 6 :=
  abs_cosPiRatApprox_le (2 * (a : ℤ)) N

/-- `cosPiApprox k r` always lies in `[-10 ^ 6, 10 ^ 6]`. -/
theorem abs_cosPiApprox_le (k r : ℕ) :
    |cosPiApprox k r| ≤ 10 ^ 6 :=
  abs_cosPiRatApprox_le (r : ℤ) k

/-- Sharp `5 / 10 ^ 6` uniform error bound for `Real.cos (2 * Real.pi * z / N)` for any `0 < N`
and `z : ℤ`. -/
theorem abs_cos_two_pi_int_div_sub_approx_le_five {N : ℕ} (hN : 0 < N) (z : ℤ) :
    |Real.cos (2 * Real.pi * (z : ℝ) / (N : ℝ)) - (cosTwoPiIntApprox N z : ℝ) / 10 ^ 6| ≤
      5 / 10 ^ 6 := by
  have heq : 2 * Real.pi * (z : ℝ) / (N : ℝ) = Real.pi * (((2 * z : ℤ) : ℝ)) / (N : ℝ) := by
    push_cast; ring
  rw [heq]
  exact abs_cos_pi_mul_int_div_sub_approx_le_five hN (2 * z)

/-- Uniform `1 / 10 ^ 5` error bound for `Real.cos (2 * Real.pi * z / N)` for any `0 < N` and
`z : ℤ`. -/
theorem abs_cos_two_pi_int_div_sub_approx_le {N : ℕ} (hN : 0 < N) (z : ℤ) :
    |Real.cos (2 * Real.pi * (z : ℝ) / (N : ℝ)) - (cosTwoPiIntApprox N z : ℝ) / 10 ^ 6| ≤
      1 / 10 ^ 5 :=
  (abs_cos_two_pi_int_div_sub_approx_le_five hN z).trans (by norm_num)

/-- Sharp `5 / 10 ^ 6` uniform error bound for `Real.cos (2 * Real.pi * a / N)` for any `0 < N`
and `a : ℕ`. -/
theorem abs_cos_two_pi_div_sub_approx_le_five {N : ℕ} (hN : 0 < N) (a : ℕ) :
    |Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)) - (cosTwoPiApprox N a : ℝ) / 10 ^ 6| ≤
      5 / 10 ^ 6 := by
  simpa using abs_cos_two_pi_int_div_sub_approx_le_five hN (a : ℤ)

/-- Uniform `1 / 10 ^ 5` error bound for `Real.cos (2 * Real.pi * a / N)` for any `0 < N` and
`a : ℕ`. -/
theorem abs_cos_two_pi_div_sub_approx_le {N : ℕ} (hN : 0 < N) (a : ℕ) :
    |Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)) - (cosTwoPiApprox N a : ℝ) / 10 ^ 6| ≤
      1 / 10 ^ 5 :=
  (abs_cos_two_pi_div_sub_approx_le_five hN a).trans (by norm_num)

/-- Uniform `1 / 10 ^ 5` error bound for `Real.cos (2 * Real.pi * a / N)` indexed by
`a : Fin N`. -/
theorem abs_cos_two_pi_mul_rat_sub_approx_le (N : ℕ) (a : Fin N) :
    |Real.cos (2 * Real.pi * (a.1 : ℝ) / (N : ℝ)) - (cosTwoPiApprox N a.1 : ℝ) / 10 ^ 6| ≤
      1 / 10 ^ 5 :=
  abs_cos_two_pi_div_sub_approx_le a.pos a.1

/-- Sharp `5 / 10 ^ 6` uniform error bound for `Real.cos (Real.pi * r / k)` for any `0 < k` and
`r : ℕ`. -/
theorem abs_cos_pi_div_sub_approx_le_five {k : ℕ} (hk : 0 < k) (r : ℕ) :
    |Real.cos (Real.pi * (r : ℝ) / (k : ℝ)) - (cosPiApprox k r : ℝ) / 10 ^ 6| ≤ 5 / 10 ^ 6 := by
  simpa [cosPiApprox] using abs_cos_pi_mul_int_div_sub_approx_le_five hk (r : ℤ)

/-- Uniform `1 / 10 ^ 5` error bound for `Real.cos (Real.pi * r / k)` for any `0 < k` and
`r : ℕ`. -/
theorem abs_cos_pi_div_sub_approx_le {k : ℕ} (hk : 0 < k) (r : ℕ) :
    |Real.cos (Real.pi * (r : ℝ) / (k : ℝ)) - (cosPiApprox k r : ℝ) / 10 ^ 6| ≤ 1 / 10 ^ 5 :=
  (abs_cos_pi_div_sub_approx_le_five hk r).trans (by norm_num)

/-- Uniform `1 / 10 ^ 5` error bound for `Real.sin (Real.pi * num / den)` for any `0 < den` and
`num : ℤ`. -/
theorem abs_sin_pi_mul_int_div_sub_approx_le {den : ℕ} (hden : 0 < den) (num : ℤ) :
    |Real.sin (Real.pi * (num : ℝ) / (den : ℝ)) - (sinPiRatApprox num den : ℝ) / 10 ^ 6| ≤
      1 / 10 ^ 5 := by
  have hdenR : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden).ne'
  simp only [sinPiRatApprox, hden.ne', ↓reduceIte]
  have hang : Real.pi * (num : ℝ) / (den : ℝ) =
      Real.pi / 2 - Real.pi * ((((den : ℤ) - 2 * num : ℤ) : ℝ)) / ((2 * den : ℕ) : ℝ) := by
    push_cast
    field_simp [hdenR]
    ring
  rw [hang, Real.sin_pi_div_two_sub]
  exact abs_cos_pi_mul_int_div_sub_approx_le (by omega) ((den : ℤ) - 2 * num)

/-- Uniform `1 / 10 ^ 5` error bound for `Real.sin (2 * Real.pi * a / N)` for any `0 < N` and
`a : ℕ`. -/
theorem abs_sin_two_pi_div_sub_approx_le {N : ℕ} (hN : 0 < N) (a : ℕ) :
    |Real.sin (2 * Real.pi * (a : ℝ) / (N : ℝ)) - (sinTwoPiApprox N a : ℝ) / 10 ^ 6| ≤
      1 / 10 ^ 5 := by
  have heq : 2 * Real.pi * (a : ℝ) / (N : ℝ) =
      Real.pi * (((2 * (a : ℤ) : ℤ) : ℝ)) / (N : ℝ) := by
    push_cast; ring
  rw [heq]
  exact abs_sin_pi_mul_int_div_sub_approx_le hN (2 * (a : ℤ))

/-- Verified `10 ^ 6`-scaled cosine bound for `N = 21`:
`|cos(2π a / 21) - approx / 10^6| ≤ 10^-5`. -/
theorem abs_cos_two_pi_div_21_sub_approx_le (a : ℕ) :
    |Real.cos (2 * Real.pi * (a : ℝ) / 21) - (cosTwoPiApprox 21 a : ℝ) / 10 ^ 6| ≤
      1 / 10 ^ 5 := by
  simpa using abs_cos_two_pi_div_sub_approx_le (N := 21) (by decide) a

/-- Verified `10 ^ 6`-scaled cosine bound for `N = 101`:
`|cos(2π a / 101) - approx / 10^6| ≤ 10^-5`. -/
theorem abs_cos_two_pi_div_101_sub_approx_le (a : ℕ) :
    |Real.cos (2 * Real.pi * (a : ℝ) / 101) - (cosTwoPiApprox 101 a : ℝ) / 10 ^ 6| ≤
      1 / 10 ^ 5 := by
  simpa using abs_cos_two_pi_div_sub_approx_le (N := 101) (by decide) a

/-- Verified `10 ^ 6`-scaled cosine bound for phase-lag denominator `k = 10`:
`|cos(π r / 10) - approx / 10^6| ≤ 10^-5`. -/
theorem abs_cos_pi_div_10_sub_approx_le (r : ℕ) :
    |Real.cos (Real.pi * (r : ℝ) / 10) - (cosPiApprox 10 r : ℝ) / 10 ^ 6| ≤ 1 / 10 ^ 5 := by
  simpa using abs_cos_pi_div_sub_approx_le (k := 10) (by decide) r

/-- Uniform `5 / 10 ^ 6` error bound for Sakaguchi–Kuramoto phase-lag shifted angles
`2π z / N + π r / k = π (2 k z + N r) / (N k)`. -/
theorem abs_cos_two_pi_add_pi_div_sub_approx_le {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (z r : ℤ) :
    |Real.cos (2 * Real.pi * (z : ℝ) / (N : ℝ) + Real.pi * (r : ℝ) / (k : ℝ)) -
        (cosPiRatApprox (2 * (k : ℤ) * z + (N : ℤ) * r) (N * k) : ℝ) / 10 ^ 6| ≤
      5 / 10 ^ 6 := by
  have hNR : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hkR : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hang : 2 * Real.pi * (z : ℝ) / (N : ℝ) + Real.pi * (r : ℝ) / (k : ℝ) =
      Real.pi * (((2 * (k : ℤ) * z + (N : ℤ) * r : ℤ) : ℝ)) / ((N * k : ℕ) : ℝ) := by
    push_cast
    field_simp [hNR, hkR]
  rw [hang]
  exact abs_cos_pi_mul_int_div_sub_approx_le_five (Nat.mul_pos hN hk) _

/-- Uniform `1 / 10 ^ 5` error bound for the product `cos(2π z / N) * cos(π r / k)` scaled by
`10 ^ 12`, combining the two `5 / 10 ^ 6` single-cosine bounds. -/
theorem abs_cos_two_pi_mul_cos_pi_sub_approx_le {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (z : ℤ) (r : ℕ) :
    |Real.cos (2 * Real.pi * (z : ℝ) / (N : ℝ)) * Real.cos (Real.pi * (r : ℝ) / (k : ℝ)) -
        ((cosTwoPiIntApprox N z * cosPiApprox k r : ℤ) : ℝ) / 10 ^ 12| ≤
      1 / 10 ^ 5 := by
  set c₁ : ℝ := Real.cos (2 * Real.pi * (z : ℝ) / (N : ℝ))
  set c₂ : ℝ := Real.cos (Real.pi * (r : ℝ) / (k : ℝ))
  set a₁ : ℝ := (cosTwoPiIntApprox N z : ℝ) / 10 ^ 6
  set a₂ : ℝ := (cosPiApprox k r : ℝ) / 10 ^ 6
  have h1 : |c₁ - a₁| ≤ 5 / 10 ^ 6 := abs_cos_two_pi_int_div_sub_approx_le_five hN z
  have h2 : |c₂ - a₂| ≤ 5 / 10 ^ 6 := abs_cos_pi_div_sub_approx_le_five hk r
  have hc₁ : |c₁| ≤ 1 := Real.abs_cos_le_one _
  have ha₂ : |a₂| ≤ 1 := by
    dsimp [a₂]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 6), div_le_one (by positivity)]
    exact_mod_cast abs_cosPiApprox_le k r
  have hprod : ((cosTwoPiIntApprox N z * cosPiApprox k r : ℤ) : ℝ) / 10 ^ 12 = a₁ * a₂ := by
    dsimp [a₁, a₂]; push_cast; ring
  rw [hprod]
  calc |c₁ * c₂ - a₁ * a₂|
      = |c₁ * (c₂ - a₂) + (c₁ - a₁) * a₂| := by ring_nf
    _ ≤ |c₁ * (c₂ - a₂)| + |(c₁ - a₁) * a₂| := abs_add_le _ _
    _ = |c₁| * |c₂ - a₂| + |c₁ - a₁| * |a₂| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (5 / 10 ^ 6) + (5 / 10 ^ 6) * 1 := by gcongr
    _ = 1 / 10 ^ 5 := by norm_num

/-! ### Linear-combination error transfer and integer sign certification -/

/-- General `Finset.sum` error-transfer bound: if each `f i` is approximated by `(a i : ℝ) / S`
within `ε`, then `∑ i ∈ s, w i * f i` is approximated by `(∑ i ∈ s, w i * a i) / S` within
`(∑ i ∈ s, |w i|) * ε`. -/
theorem abs_sum_mul_sub_div_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (a : ι → ℤ)
    {S ε : ℝ} (happrox : ∀ i ∈ s, |f i - (a i : ℝ) / S| ≤ ε) :
    |∑ i ∈ s, w i * f i - (∑ i ∈ s, w i * (a i : ℝ)) / S| ≤ (∑ i ∈ s, |w i|) * ε := by
  have hrew : ∑ i ∈ s, w i * f i - (∑ i ∈ s, w i * (a i : ℝ)) / S =
      ∑ i ∈ s, w i * (f i - (a i : ℝ) / S) := by
    simp only [mul_sub, div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_mul, ← mul_assoc]
  rw [hrew, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (happrox i hi) (abs_nonneg _)

/-- Pure-integer negativity certificate for a weighted sum `∑ i ∈ s, (c i : ℝ) * f i` from
scaled integer approximations `(a i : ℝ) / S` with error `≤ E / S`. -/
theorem sum_int_mul_neg_of_approx {ι : Type*} (s : Finset ι) (c a : ι → ℤ) (f : ι → ℝ)
    {S : ℝ} (hS : 0 < S) {E : ℤ}
    (happrox : ∀ i ∈ s, |f i - (a i : ℝ) / S| ≤ (E : ℝ) / S)
    (hcert : ∑ i ∈ s, c i * a i + E * ∑ i ∈ s, |c i| < 0) :
    ∑ i ∈ s, (c i : ℝ) * f i < 0 := by
  have hbd := abs_sum_mul_sub_div_le s (fun i ↦ (c i : ℝ)) f a happrox
  have hsum_cast : ∑ i ∈ s, (c i : ℝ) * (a i : ℝ) = ((∑ i ∈ s, c i * a i : ℤ) : ℝ) := by
    push_cast; rfl
  have habs_cast : ∑ i ∈ s, |(c i : ℝ)| = ((∑ i ∈ s, |c i| : ℤ) : ℝ) := by
    simp only [Int.cast_sum, Int.cast_abs]
  rw [hsum_cast, habs_cast, abs_le] at hbd
  have hupper : ∑ i ∈ s, (c i : ℝ) * f i ≤
      (((∑ i ∈ s, c i * a i + E * ∑ i ∈ s, |c i| : ℤ) : ℝ)) / S := by
    have hbd2 := hbd.2
    have hcomb : ((∑ i ∈ s, c i * a i : ℤ) : ℝ) / S +
        ((∑ i ∈ s, |c i| : ℤ) : ℝ) * ((E : ℝ) / S) =
        (((∑ i ∈ s, c i * a i + E * ∑ i ∈ s, |c i| : ℤ) : ℝ)) / S := by
      push_cast; ring
    linarith
  have hcertR : (((∑ i ∈ s, c i * a i + E * ∑ i ∈ s, |c i| : ℤ) : ℝ)) < 0 := by
    exact_mod_cast hcert
  exact hupper.trans_lt (div_neg_of_neg_of_pos hcertR hS)

/-- Pure-integer positivity certificate for a weighted sum `∑ i ∈ s, (c i : ℝ) * f i` from
scaled integer approximations `(a i : ℝ) / S` with error `≤ E / S`. -/
theorem sum_int_mul_pos_of_approx {ι : Type*} (s : Finset ι) (c a : ι → ℤ) (f : ι → ℝ)
    {S : ℝ} (hS : 0 < S) {E : ℤ}
    (happrox : ∀ i ∈ s, |f i - (a i : ℝ) / S| ≤ (E : ℝ) / S)
    (hcert : E * ∑ i ∈ s, |c i| < ∑ i ∈ s, c i * a i) :
    0 < ∑ i ∈ s, (c i : ℝ) * f i := by
  have hneg : ∑ i ∈ s, ((-c i : ℤ) : ℝ) * f i < 0 := by
    refine sum_int_mul_neg_of_approx s (fun i ↦ -c i) a f hS happrox ?_
    have h1 : (∑ i ∈ s, -c i * a i) = -(∑ i ∈ s, c i * a i) := by
      simp [neg_mul, Finset.sum_neg_distrib]
    have h2 : (∑ i ∈ s, |-c i|) = ∑ i ∈ s, |c i| := by simp [abs_neg]
    rw [h1, h2]
    omega
  have hrew : (∑ i ∈ s, ((-c i : ℤ) : ℝ) * f i) = -(∑ i ∈ s, (c i : ℝ) * f i) := by
    simp [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  linarith

/-! ### Concrete verification and sanity checks -/

/-- Concrete trigonometric sanity check: `4 / 5 < cos(2π / 10)` (where `cos(π / 5) ≈ 0.809017`). -/
theorem cos_two_pi_div_ten_gt_four_fifths :
    (4 : ℝ) / 5 < Real.cos (2 * Real.pi / 10) := by
  have hbd := abs_cos_two_pi_div_sub_approx_le (N := 10) (by decide) 1
  have hval : cosTwoPiApprox 10 1 = 809016 := by decide
  rw [Nat.cast_one, mul_one, Nat.cast_ofNat, hval, abs_le] at hbd
  linarith

/-- Concrete finite `k`-ring instability witness (`N = 21`, `k = 2`, `q = 3`, mode `m = 1`):
the discrete stability combination
`(cos(2π · 4 / 21) + cos(2π · 2 / 21) - 2 cos(2π · 3 / 21)) +
 (cos(2π · 8 / 21) + cos(2π · 4 / 21) - 2 cos(2π · 6 / 21))` is strictly positive (`≈ +0.07457`),
certified directly by integer arithmetic via `cosTwoPiApprox 21`. -/
theorem kring_21_2_mode_3_1_instability_sum_pos :
    0 < (Real.cos (2 * Real.pi * 4 / 21) + Real.cos (2 * Real.pi * 2 / 21) -
          2 * Real.cos (2 * Real.pi * 3 / 21)) +
        (Real.cos (2 * Real.pi * 8 / 21) + Real.cos (2 * Real.pi * 4 / 21) -
          2 * Real.cos (2 * Real.pi * 6 / 21)) := by
  have h2 := abs_cos_two_pi_div_21_sub_approx_le 2
  have h3 := abs_cos_two_pi_div_21_sub_approx_le 3
  have h4 := abs_cos_two_pi_div_21_sub_approx_le 4
  have h6 := abs_cos_two_pi_div_21_sub_approx_le 6
  have h8 := abs_cos_two_pi_div_21_sub_approx_le 8
  have hv2 : cosTwoPiApprox 21 2 = 826239 := by decide
  have hv3 : cosTwoPiApprox 21 3 = 623490 := by decide
  have hv4 : cosTwoPiApprox 21 4 = 365341 := by decide
  have hv6 : cosTwoPiApprox 21 6 = -222520 := by decide
  have hv8 : cosTwoPiApprox 21 8 = -733050 := by decide
  rw [Nat.cast_ofNat, hv2, abs_le] at h2
  rw [Nat.cast_ofNat, hv3, abs_le] at h3
  rw [Nat.cast_ofNat, hv4, abs_le] at h4
  rw [Nat.cast_ofNat, hv6, abs_le] at h6
  rw [Nat.cast_ofNat, hv8, abs_le] at h8
  linarith

/-- Concrete trigonometric sanity check on `N = 101`: `998 / 1000 < cos(2π / 101)`. -/
theorem cos_two_pi_div_101_gt :
    (998 : ℝ) / 1000 < Real.cos (2 * Real.pi / 101) := by
  have hbd := abs_cos_two_pi_div_101_sub_approx_le 1
  have hval : cosTwoPiApprox 101 1 = 998065 := by decide
  rw [Nat.cast_one, mul_one, hval, abs_le] at hbd
  linarith

/-- Concrete all-mode `k`-ring stability witness (`N = 101`, `k = 10`, `q = 3`): for every nonzero
mode `m : Fin 101`, the discrete stability sum over neighbor distances `1..10` (`j : Fin 10`) is
strictly negative, certified across all `100` nonzero modes in a single integer `decide` check. -/
theorem kring_101_10_mode_3_stability_sum_neg (m : Fin 101) (hm : m.1 ≠ 0) :
    ∑ j : Fin 10,
      (Real.cos (2 * Real.pi * ((3 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
        Real.cos (2 * Real.pi * ((3 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
        2 * Real.cos (2 * Real.pi * ((3 : ℤ) * ((j.1 : ℤ) + 1) : ℤ) / 101)) < 0 := by
  have hcert : ∀ m : Fin 101, m.1 ≠ 0 →
      ∑ j : Fin 10,
        (cosTwoPiIntApprox 101 ((3 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 101 ((3 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 101 (3 * ((j.1 : ℤ) + 1))) + 200 < 0 := by decide
  have hterm : ∀ j : Fin 10,
      Real.cos (2 * Real.pi * ((3 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
        Real.cos (2 * Real.pi * ((3 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
        2 * Real.cos (2 * Real.pi * ((3 : ℤ) * ((j.1 : ℤ) + 1) : ℤ) / 101) ≤
      ((cosTwoPiIntApprox 101 ((3 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 101 ((3 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 101 (3 * ((j.1 : ℤ) + 1)) + 20 : ℤ) : ℝ) / 10 ^ 6 := by
    intro j
    have h1 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 101) (by decide)
      ((3 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
    have h2 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 101) (by decide)
      ((3 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
    have h3 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 101) (by decide)
      (3 * ((j.1 : ℤ) + 1))
    rw [Nat.cast_ofNat, abs_le] at h1 h2 h3
    push_cast at h1 h2 h3 ⊢
    linarith
  have hsum := Fintype.sum_mono hterm
  have hsum_rhs : ∑ j : Fin 10,
      ((cosTwoPiIntApprox 101 ((3 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 101 ((3 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 101 (3 * ((j.1 : ℤ) + 1)) + 20 : ℤ) : ℝ) / 10 ^ 6 =
      (((∑ j : Fin 10,
          (cosTwoPiIntApprox 101 ((3 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
            cosTwoPiIntApprox 101 ((3 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
            2 * cosTwoPiIntApprox 101 (3 * ((j.1 : ℤ) + 1))) + 200 : ℤ) : ℝ)) / 10 ^ 6 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Int.cast_add, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_sum]
    norm_num
  have hneg : (((∑ j : Fin 10,
      (cosTwoPiIntApprox 101 ((3 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
        cosTwoPiIntApprox 101 ((3 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
        2 * cosTwoPiIntApprox 101 (3 * ((j.1 : ℤ) + 1))) + 200 : ℤ) : ℝ)) < 0 := by
    exact_mod_cast hcert m hm
  exact (hsum.trans_eq hsum_rhs).trans_lt (div_neg_of_neg_of_pos hneg (by positivity))

end Papers.arxiv_2504_06377
