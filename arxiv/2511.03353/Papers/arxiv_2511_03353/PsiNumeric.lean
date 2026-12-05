module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Appendix C Numerical Constants, Rational Brackets, and Scalar Bounds

Explicit numerical constants (`alphaBar = 0.552`, `muStar = 2.73`, `muHat = 1.5`, `K0`, `rho0`),
the auxiliary functions `kappaC4`, `MTildeC4`, and `ImC4`, sharp rational brackets on `√2`, `√3`,
`rStar`, `rStarSecond`, `K0`, `rho0`, and `Real.exp`, and all scalar numerical inequalities from
Appendix C of `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`),
verified under standard Lean axioms.

## Main declarations

- **Constants and auxiliary functions**: `alphaBar`, `muStar`, `muHat`, `K0`, `rho0`, `kappaC4`,
  `MTildeC4`, `ImC4`.
- **Rational brackets**: `sqrt_three_gt`, `sqrt_three_lt`, `sqrt_two_gt`, `sqrt_two_lt`,
  `rStar_sq_gt`, `rStar_sq_lt`, `rStar_gt`, `rStar_lt`, `rStarSecond_sq_gt`,
  `rStarSecond_sq_lt`, `K0_gt`, `K0_lt`, `rho0_gt`, `rho0_lt`.
- **Appendix C numerical inequalities**: `two_div_pi_rStar_sq_lt_alphaBar`,
  `K0_mul_rStar_sq_gt_two_add_sqrt_two`, `one_div_rStar_le_muStar`, `sqrt_K0_le_muStar`,
  `rho0_le_rStar_div_two`, `lemmaC3_endpoint_nonneg`, `kappaC4_vertex_le`,
  `lemmaC4_endpoint_ratio_9_20`, `lemmaC4_endpoint_ratio_max`, `lemmaC4_quad_deriv_nonpos`,
  `lemmaC4_mid_deriv_nonneg`, `lemmaC4_Im_at_vertex_ge`, `lemmaC4_Im_at_rho0_ge`,
  `lemmaC5_K0_ge`, `lemmaC5_poly_nonneg`, `lemmaC5_exp_nonneg`, `lemmaC6_endpoint_high`,
  `lemmaC6_endpoint_low`.

## Source correspondence

Corresponds to Appendix C of `localopt_with_CM_all.tex`
(`arXiv:2511.03353v1`): `NUM_ALPHACALPHA`, `lem:pialphauverysmall`, `lem:uvsmallularge`,
`claim:studykappa`, `claim:positivityMM`, `lem:HigherShellsusmall`, `lem:HigherShellsularge`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_03353

/-! ### Numerical constants and auxiliary functions -/

section Constants

/-- Threshold parameter `ᾱ = 0.552` separating the large-`α` and small-`α` regimes. -/
noncomputable def alphaBar : ℝ := 552 / 1000

theorem alphaBar_def : alphaBar = 552 / 1000 := rfl

/-- Positivity of `alphaBar`. -/
@[simp]
theorem alphaBar_pos : 0 < alphaBar := by
  rw [alphaBar_def]; norm_num

/-- Cutoff parameter `μ_* = 2.73` for the first-shell small-`|u|` vs. large-`|u|` split. -/
noncomputable def muStar : ℝ := 273 / 100

theorem muStar_def : muStar = 273 / 100 := rfl

/-- Positivity of `muStar`. -/
@[simp]
theorem muStar_pos : 0 < muStar := by
  rw [muStar_def]; norm_num

/-- Cutoff parameter `μ̂ = 1.5` for the higher-shell small-`|u|` vs. large-`|u|` split. -/
noncomputable def muHat : ℝ := 3 / 2

theorem muHat_def : muHat = 3 / 2 := rfl

/-- Positivity of `muHat`. -/
@[simp]
theorem muHat_pos : 0 < muHat := by
  rw [muHat_def]; norm_num

/-- Lower threshold `K₀ = π / ᾱ` for the reciprocal Gaussian parameter `K = π / α`. -/
noncomputable def K0 : ℝ := Real.pi / alphaBar

theorem K0_def : K0 = Real.pi / alphaBar := rfl

/-- Positivity of `K0`. -/
@[simp]
theorem K0_pos : 0 < K0 := by
  rw [K0_def]
  exact div_pos Real.pi_pos alphaBar_pos

/-- Switching radius `ρ₀ = μ_* ᾱ / π` in the analysis of `κ(ρ)`. -/
noncomputable def rho0 : ℝ := muStar * alphaBar / Real.pi

theorem rho0_def : rho0 = muStar * alphaBar / Real.pi := rfl

/-- Positivity of `rho0`. -/
@[simp]
theorem rho0_pos : 0 < rho0 := by
  rw [rho0_def]
  exact div_pos (mul_pos muStar_pos alphaBar_pos) Real.pi_pos

/-- Worst-case unit-vector orthogonality parameter `κ(ρ)` from `lem:uvsmallularge`. -/
noncomputable def kappaC4 (ρ : ℝ) : ℝ :=
  Real.sqrt (301 / 100) * (rStar / ρ) *
    Real.exp (Real.pi / (2 * min alphaBar (Real.pi * ρ / muStar)) * (ρ ^ 2 - rStar ^ 2))

theorem kappaC4_def (ρ : ℝ) :
    kappaC4 ρ = Real.sqrt (301 / 100) * (rStar / ρ) *
      Real.exp (Real.pi / (2 * min alphaBar (Real.pi * ρ / muStar)) * (ρ ^ 2 - rStar ^ 2)) := rfl

/-- Positivity of `kappaC4 ρ` when `0 < ρ`. -/
theorem kappaC4_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < kappaC4 ρ := by
  rw [kappaC4_def]
  have hr : 0 < rStar := rStar_pos
  positivity

/-- Nonnegativity of `kappaC4 ρ` when `0 ≤ ρ`. -/
theorem kappaC4_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ kappaC4 ρ := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp [kappaC4_def]
  · exact (kappaC4_pos hρ).le

/-- Prefactor lower bound `M̃(ρ) = M(ρ, π / 3)` at the worst-case angle `φ = π / 3`. -/
noncomputable def MTildeC4 (ρ : ℝ) : ℝ :=
  (Real.sqrt 3 / 2) * rStar * Real.sqrt (1 - kappaC4 ρ ^ 2) - |ρ - rStar / 2| * kappaC4 ρ

theorem MTildeC4_def (ρ : ℝ) :
    MTildeC4 ρ = (Real.sqrt 3 / 2) * rStar * Real.sqrt (1 - kappaC4 ρ ^ 2) -
      |ρ - rStar / 2| * kappaC4 ρ := rfl

/-- Worst-case angular minimum `I(ρ) = H(ρ, π / 3)` in `lem:uvsmallularge`. -/
noncomputable def ImC4 (ρ : ℝ) : ℝ :=
  MTildeC4 ρ ^ 2 *
    Real.exp (Real.pi / min alphaBar (Real.pi * ρ / muStar) * (rStar * ρ - ρ ^ 2))

theorem ImC4_def (ρ : ℝ) :
    ImC4 ρ = MTildeC4 ρ ^ 2 *
      Real.exp (Real.pi / min alphaBar (Real.pi * ρ / muStar) * (rStar * ρ - ρ ^ 2)) := rfl

end Constants

/-! ### High-precision rational brackets and exponential Taylor bounds -/

section RationalBrackets

/-- Tight rational lower bound on `√3`. -/
theorem sqrt_three_gt : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
  refine Real.lt_sqrt_of_sq_lt ?_
  norm_num

/-- Tight rational upper bound on `√3`. -/
theorem sqrt_three_lt : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := by
  refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
  norm_num

/-- Tight rational lower bound on `√2`. -/
theorem sqrt_two_gt : (1414213 / 1000000 : ℝ) < Real.sqrt 2 := by
  refine Real.lt_sqrt_of_sq_lt ?_
  norm_num

/-- Tight rational upper bound on `√2`. -/
theorem sqrt_two_lt : Real.sqrt 2 < (1414214 / 1000000 : ℝ) := by
  refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
  norm_num

private lemma sqrt_301_lt : Real.sqrt (301 / 100) < (1735 / 1000 : ℝ) := by
  refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
  norm_num

/-- Rational lower bound on `rStar ^ 2 = 2 / √3`. -/
theorem rStar_sq_gt : (11547004 / 10000000 : ℝ) < rStar ^ 2 := by
  rw [rStar_sq, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  nlinarith [sqrt_three_lt]

/-- Rational upper bound on `rStar ^ 2 = 2 / √3`. -/
theorem rStar_sq_lt : rStar ^ 2 < (11547006 / 10000000 : ℝ) := by
  rw [rStar_sq, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  nlinarith [sqrt_three_gt]

/-- Rational lower bound on `rStar`. -/
theorem rStar_gt : (1074569 / 1000000 : ℝ) < rStar := by
  have hsq : ((1074569 / 1000000 : ℝ)) ^ 2 < rStar ^ 2 := by
    have h1 := rStar_sq_gt
    norm_num at h1 ⊢
    linarith
  nlinarith [rStar_pos]

/-- Rational upper bound on `rStar`. -/
theorem rStar_lt : rStar < (1074570 / 1000000 : ℝ) := by
  have hsq : rStar ^ 2 < ((1074570 / 1000000 : ℝ)) ^ 2 := by
    have h1 := rStar_sq_lt
    norm_num at h1 ⊢
    linarith
  nlinarith [rStar_pos]

/-- Rational lower bound on `rStarSecond ^ 2 = 3 * rStar ^ 2`. -/
theorem rStarSecond_sq_gt : (34641012 / 10000000 : ℝ) < rStarSecond ^ 2 := by
  rw [rStarSecond_sq]
  linarith [rStar_sq_gt]

/-- Rational upper bound on `rStarSecond ^ 2 = 3 * rStar ^ 2`. -/
theorem rStarSecond_sq_lt : rStarSecond ^ 2 < (34641018 / 10000000 : ℝ) := by
  rw [rStarSecond_sq]
  linarith [rStar_sq_lt]

/-- Rational lower bound on `K0 = π / alphaBar`. -/
theorem K0_gt : (5691289 / 1000000 : ℝ) < K0 := by
  rw [K0_def, lt_div_iff₀ alphaBar_pos, alphaBar_def]
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d6]
  linarith

/-- Rational upper bound on `K0 = π / alphaBar`. -/
theorem K0_lt : K0 < (5691292 / 1000000 : ℝ) := by
  rw [K0_def, div_lt_iff₀ alphaBar_pos, alphaBar_def]
  have hpi : Real.pi < (3141593 / 1000000 : ℝ) := by
    linarith [Real.pi_lt_d6]
  linarith

/-- Rational lower bound on `rho0 = muStar * alphaBar / π`. -/
theorem rho0_gt : (479680 / 1000000 : ℝ) < rho0 := by
  rw [rho0_def, lt_div_iff₀ Real.pi_pos, muStar_def, alphaBar_def]
  have hpi : Real.pi < (3141593 / 1000000 : ℝ) := by
    linarith [Real.pi_lt_d6]
  nlinarith

/-- Rational upper bound on `rho0 = muStar * alphaBar / π`. -/
theorem rho0_lt : rho0 < (479681 / 1000000 : ℝ) := by
  rw [rho0_def, div_lt_iff₀ Real.pi_pos, muStar_def, alphaBar_def]
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d6]
  nlinarith

private noncomputable def expPoly8 (r : ℝ) : ℝ :=
  1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 +
    r ^ 6 / 720 + r ^ 7 / 5040

private lemma expPoly8_eq_sum (r : ℝ) :
    expPoly8 r = ∑ m ∈ Finset.range 8, r ^ m / m.factorial := by
  simp only [expPoly8, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.factorial]
  norm_num

private lemma expPoly8_pos {r : ℝ} (hr : 0 ≤ r) : 0 < expPoly8 r := by
  rw [expPoly8]
  positivity

private lemma expPoly8_le_exp {r : ℝ} (hr : 0 ≤ r) : expPoly8 r ≤ Real.exp r := by
  rw [expPoly8_eq_sum]
  exact Real.sum_le_exp_of_nonneg hr 8

private lemma exp_le_expPoly8_add {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ expPoly8 r + r ^ 8 / 35840 := by
  have hb := Real.exp_bound' hr0 hr1 (by norm_num : (0 : ℕ) < 8)
  rw [← expPoly8_eq_sum] at hb
  have htail : r ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) = r ^ 8 / 35840 := by
    norm_num [Nat.factorial]
    ring
  linarith

private lemma exp_ge_of_nat_add {x r : ℝ} (k : ℕ) (hr : 0 ≤ r) (hx : (k : ℝ) + r ≤ x) :
    (2718281828 / 1000000000 : ℝ) ^ k * expPoly8 r ≤ Real.exp x := by
  have he1 : (2718281828 / 1000000000 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow : (2718281828 / 1000000000 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc (2718281828 / 1000000000 : ℝ) ^ k ≤ (Real.exp 1) ^ k := by gcongr
      _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
      _ = Real.exp (k : ℝ) := by rw [mul_one]
  calc (2718281828 / 1000000000 : ℝ) ^ k * expPoly8 r
      ≤ Real.exp (k : ℝ) * Real.exp r :=
        mul_le_mul hpow (expPoly8_le_exp hr) (expPoly8_pos hr).le (Real.exp_pos _).le
    _ = Real.exp ((k : ℝ) + r) := (Real.exp_add (k : ℝ) r).symm
    _ ≤ Real.exp x := Real.exp_le_exp.mpr hx

private lemma exp_le_of_nat_add {x r : ℝ} (k : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : x ≤ (k : ℝ) + r) :
    Real.exp x ≤ (2718281829 / 1000000000 : ℝ) ^ k * (expPoly8 r + r ^ 8 / 35840) := by
  have he1 : Real.exp 1 ≤ (2718281829 / 1000000000 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (k : ℝ) ≤ (2718281829 / 1000000000 : ℝ) ^ k := by
    calc Real.exp (k : ℝ) = Real.exp ((k : ℝ) * 1) := by rw [mul_one]
      _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
      _ ≤ (2718281829 / 1000000000 : ℝ) ^ k := by gcongr
  calc Real.exp x ≤ Real.exp ((k : ℝ) + r) := Real.exp_le_exp.mpr hx
    _ = Real.exp (k : ℝ) * Real.exp r := Real.exp_add (k : ℝ) r
    _ ≤ (2718281829 / 1000000000 : ℝ) ^ k * (expPoly8 r + r ^ 8 / 35840) :=
      mul_le_mul hpow (exp_le_expPoly8_add hr0 hr1) (Real.exp_pos _).le (by positivity)

private lemma exp_neg_le_of_nat_add {x r : ℝ} (k : ℕ) (hr : 0 ≤ r) (hx : (k : ℝ) + r ≤ -x) :
    Real.exp x ≤ ((2718281828 / 1000000000 : ℝ) ^ k * expPoly8 r)⁻¹ := by
  have hpos : 0 < (2718281828 / 1000000000 : ℝ) ^ k * expPoly8 r :=
    mul_pos (by positivity) (expPoly8_pos hr)
  rw [show x = -(-x) by ring, Real.exp_neg]
  exact inv_anti₀ hpos (exp_ge_of_nat_add k hr hx)

end RationalBrackets

/-! ### Key numerical inequalities of Appendix C -/

section NumericalInequalities

/-- Large-`α` threshold inequality `2 / (π r_*²) < ᾱ` (`NUM_ALPHACALPHA`). -/
theorem two_div_pi_rStar_sq_lt_alphaBar : 2 / (Real.pi * rStar ^ 2) < alphaBar := by
  rw [div_lt_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos rStar_pos)), alphaBar_def]
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hrs : (11547004 / 10000000 : ℝ) < rStar ^ 2 := rStar_sq_gt
  nlinarith

/-- Lower bound `2 + √2 < K₀ r_*²` ensuring `Γ(K, 0) > 0` in `lem:pialphauverysmall`. -/
theorem K0_mul_rStar_sq_gt_two_add_sqrt_two : 2 + Real.sqrt 2 < K0 * rStar ^ 2 := by
  nlinarith [K0_gt, rStar_sq_gt, sqrt_two_lt]

/-- Lower bound `1 / r_* ≤ μ_*` used in the derivative of `κ` on `(0, ρ₀]` (`claim:studykappa`). -/
theorem one_div_rStar_le_muStar : 1 / rStar ≤ muStar := by
  rw [div_le_iff₀ rStar_pos, muStar_def]
  nlinarith [rStar_gt]

/-- Bound `√K₀ ≤ μ_*` used in the derivative of `κ` on `[ρ₀, ∞)` (`claim:studykappa`). -/
theorem sqrt_K0_le_muStar : Real.sqrt K0 ≤ muStar := by
  refine Real.sqrt_le_iff.mpr ⟨muStar_pos.le, ?_⟩
  rw [muStar_def]
  linarith [K0_lt]

/-- Switching radius comparison `ρ₀ ≤ r_* / 2` (`claim:studykappa`). -/
theorem rho0_le_rStar_div_two : rho0 ≤ rStar / 2 := by
  linarith [rho0_lt, rStar_gt]

/-- Worst-case endpoint inequality for Lemma C.3 (`lem:pialphauverysmall`). -/
theorem lemmaC3_endpoint_nonneg :
    0 ≤ 3 * rStar ^ 2 + (3 / 2) * rStar ^ 4 * muStar ^ 2 -
      (301 / 100) * rStar ^ 2 * Real.exp (muStar ^ 2 / K0 - K0 * rStar ^ 2) *
        3 * (2 + 2 * rStar ^ 2 * muStar ^ 2 + rStar ^ 4 * muStar ^ 4) -
      3 * rStar ^ 2 * Real.exp (muStar ^ 2 / K0) -
      (1 / 100) * (muStar ^ 2 / K0 ^ 2) * Real.exp (muStar ^ 2 / K0) := by
  have hk0 : (5691289 / 1000000 : ℝ) < K0 := K0_gt
  have hrs2_lo : (11547004 / 10000000 : ℝ) < rStar ^ 2 := rStar_sq_gt
  have hrs2_hi : rStar ^ 2 < (11547006 / 10000000 : ℝ) := rStar_sq_lt
  have hrs4_lo : (11547004 / 10000000 : ℝ) ^ 2 < rStar ^ 4 := by
    rw [show rStar ^ 4 = (rStar ^ 2) ^ 2 by ring]
    nlinarith
  have hrs4_hi : rStar ^ 4 < (11547006 / 10000000 : ℝ) ^ 2 := by
    rw [show rStar ^ 4 = (rStar ^ 2) ^ 2 by ring]
    nlinarith
  have harg2_ub : muStar ^ 2 / K0 ≤ (1 : ℕ) + (31 / 100 : ℝ) := by
    rw [div_le_iff₀ K0_pos, muStar_def]
    nlinarith
  have hexp2 : Real.exp (muStar ^ 2 / K0) ≤
      (2718281829 / 1000000000 : ℝ) ^ 1 *
        (expPoly8 (31 / 100) + (31 / 100) ^ 8 / 35840) :=
    exp_le_of_nat_add 1 (by norm_num) (by norm_num) harg2_ub
  have harg1_lb : (5 : ℕ) + (13 / 50 : ℝ) ≤ -(muStar ^ 2 / K0 - K0 * rStar ^ 2) := by
    have hm_ub : muStar ^ 2 / K0 < 131 / 100 := by
      rw [div_lt_iff₀ K0_pos, muStar_def]; nlinarith
    have hkrs_lb : 657 / 100 < K0 * rStar ^ 2 := by nlinarith
    linarith
  have hexp1 : Real.exp (muStar ^ 2 / K0 - K0 * rStar ^ 2) ≤
      ((2718281828 / 1000000000 : ℝ) ^ 5 * expPoly8 (13 / 50))⁻¹ :=
    exp_neg_le_of_nat_add 5 (by norm_num) harg1_lb
  have hk_inv2 : muStar ^ 2 / K0 ^ 2 ≤ (273 / 100 : ℝ) ^ 2 / (5691289 / 1000000) ^ 2 := by
    rw [muStar_def]
    gcongr
  have hpoly_hi :
      3 * (2 + 2 * rStar ^ 2 * muStar ^ 2 + rStar ^ 4 * muStar ^ 4) ≤
        3 * (2 + 2 * (11547006 / 10000000 : ℝ) * (273 / 100) ^ 2 +
          (11547006 / 10000000 : ℝ) ^ 2 * (273 / 100) ^ 4) := by
    rw [muStar_def]
    gcongr
  have hexp1_nonneg : 0 ≤ Real.exp (muStar ^ 2 / K0 - K0 * rStar ^ 2) := (Real.exp_pos _).le
  have hexp2_nonneg : 0 ≤ Real.exp (muStar ^ 2 / K0) := (Real.exp_pos _).le
  have hterm1 : (301 / 100) * rStar ^ 2 * Real.exp (muStar ^ 2 / K0 - K0 * rStar ^ 2) *
      (3 * (2 + 2 * rStar ^ 2 * muStar ^ 2 + rStar ^ 4 * muStar ^ 4)) ≤
      (301 / 100) * (11547006 / 10000000 : ℝ) *
        ((2718281828 / 1000000000 : ℝ) ^ 5 * expPoly8 (13 / 50))⁻¹ *
        (3 * (2 + 2 * (11547006 / 10000000 : ℝ) * (273 / 100) ^ 2 +
          (11547006 / 10000000 : ℝ) ^ 2 * (273 / 100) ^ 4)) := by
    have hcoeff1 : (301 / 100) * rStar ^ 2 * Real.exp (muStar ^ 2 / K0 - K0 * rStar ^ 2) ≤
        (301 / 100) * (11547006 / 10000000 : ℝ) *
          ((2718281828 / 1000000000 : ℝ) ^ 5 * expPoly8 (13 / 50))⁻¹ := by
      gcongr
    have hnn1 : 0 ≤ (301 / 100 : ℝ) * (11547006 / 10000000) *
        ((2718281828 / 1000000000 : ℝ) ^ 5 * expPoly8 (13 / 50))⁻¹ := by
      norm_num [expPoly8]
    exact mul_le_mul hcoeff1 hpoly_hi (by positivity) hnn1
  have hterm2 : 3 * rStar ^ 2 * Real.exp (muStar ^ 2 / K0) ≤
      3 * (11547006 / 10000000 : ℝ) *
        ((2718281829 / 1000000000 : ℝ) ^ 1 *
          (expPoly8 (31 / 100) + (31 / 100) ^ 8 / 35840)) := by
    gcongr
  have hterm3 : (1 / 100) * (muStar ^ 2 / K0 ^ 2) * Real.exp (muStar ^ 2 / K0) ≤
      (1 / 100) * ((273 / 100 : ℝ) ^ 2 / (5691289 / 1000000) ^ 2) *
        ((2718281829 / 1000000000 : ℝ) ^ 1 *
          (expPoly8 (31 / 100) + (31 / 100) ^ 8 / 35840)) := by
    gcongr
  have hmain_lo : (3 * (11547004 / 10000000 : ℝ) +
      (3 / 2) * (11547004 / 10000000 : ℝ) ^ 2 * (273 / 100) ^ 2) ≤
      3 * rStar ^ 2 + (3 / 2) * rStar ^ 4 * muStar ^ 2 := by
    rw [muStar_def]
    linarith
  have hnum : 0 ≤ (3 * (11547004 / 10000000 : ℝ) +
      (3 / 2) * (11547004 / 10000000 : ℝ) ^ 2 * (273 / 100) ^ 2) -
      (301 / 100) * (11547006 / 10000000 : ℝ) *
        ((2718281828 / 1000000000 : ℝ) ^ 5 * expPoly8 (13 / 50))⁻¹ *
        (3 * (2 + 2 * (11547006 / 10000000 : ℝ) * (273 / 100) ^ 2 +
          (11547006 / 10000000 : ℝ) ^ 2 * (273 / 100) ^ 4)) -
      3 * (11547006 / 10000000 : ℝ) *
        ((2718281829 / 1000000000 : ℝ) ^ 1 *
          (expPoly8 (31 / 100) + (31 / 100) ^ 8 / 35840)) -
      (1 / 100) * ((273 / 100 : ℝ) ^ 2 / (5691289 / 1000000) ^ 2) *
        ((2718281829 / 1000000000 : ℝ) ^ 1 *
          (expPoly8 (31 / 100) + (31 / 100) ^ 8 / 35840)) := by
    norm_num [expPoly8]
  linarith

private lemma min_alphaBar_at_rho {ρ : ℝ} (hρ : rho0 ≤ ρ) :
    min alphaBar (Real.pi * ρ / muStar) = alphaBar := by
  refine min_eq_left ?_
  rw [rho0_def, div_le_iff₀ Real.pi_pos] at hρ
  rw [le_div_iff₀ muStar_pos]
  linarith

private lemma kappaC4_at_vertex_eq :
    kappaC4 (rStar / Real.sqrt 3) =
      Real.sqrt (301 / 100) * Real.sqrt 3 *
        Real.exp (-(Real.pi * rStar ^ 2 / (3 * alphaBar))) := by
  have hv_ge : rho0 ≤ rStar / Real.sqrt 3 := by
    have h1 := rho0_lt
    have h2 : (479681 / 1000000 : ℝ) ≤ rStar / Real.sqrt 3 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [rStar_gt, sqrt_three_lt]
    linarith
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [kappaC4_def, min_alphaBar_at_rho hv_ge]
  have hdiv : rStar / (rStar / Real.sqrt 3) = Real.sqrt 3 := by
    field_simp [rStar_ne_zero, h3_ne]
  rw [hdiv, div_pow, Real.sq_sqrt (by norm_num)]
  congr 2
  field_simp [alphaBar_pos.ne']
  ring

/-- Upper bound `κ(r_* / √3) ≤ 0.337` at the Voronoi vertex (`claim:studykappa`). -/
theorem kappaC4_vertex_le : kappaC4 (rStar / Real.sqrt 3) ≤ 337 / 1000 := by
  rw [kappaC4_at_vertex_eq]
  have harg : (2 : ℕ) + (19 / 100 : ℝ) ≤ -(-(Real.pi * rStar ^ 2 / (3 * alphaBar))) := by
    rw [neg_neg, le_div_iff₀ (mul_pos (by norm_num) alphaBar_pos), alphaBar_def]
    have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    nlinarith [rStar_sq_gt]
  have hexp := exp_neg_le_of_nat_add 2 (by norm_num) harg
  have hprod : Real.sqrt (301 / 100) * Real.sqrt 3 *
      Real.exp (-(Real.pi * rStar ^ 2 / (3 * alphaBar))) ≤
      (1735 / 1000 : ℝ) * (17320509 / 10000000 : ℝ) *
        ((2718281828 / 1000000000 : ℝ) ^ 2 * expPoly8 (19 / 100))⁻¹ := by
    gcongr
    · exact sqrt_301_lt.le
    · exact sqrt_three_lt.le
  refine hprod.trans ?_
  norm_num [expPoly8]

/-- Strict bound `κ(r_* / √3) < 1 / 2` (`claim:studykappa`). -/
theorem kappaC4_vertex_lt_half : kappaC4 (rStar / Real.sqrt 3) < 1 / 2 :=
  lt_of_le_of_lt kappaC4_vertex_le (by norm_num)

private lemma kappaC4_9_20_le : kappaC4 (9 * rStar / 20) ≤ 2807 / 10000 := by
  have hge : rho0 ≤ 9 * rStar / 20 := by
    have h1 := rho0_lt
    have h2 := rStar_gt
    linarith
  have heq : kappaC4 (9 * rStar / 20) =
      Real.sqrt (301 / 100) * (20 / 9) *
        Real.exp (-((319 / 800 : ℝ) * (Real.pi * rStar ^ 2 / alphaBar))) := by
    rw [kappaC4_def, min_alphaBar_at_rho hge]
    have hrs_ne : rStar ≠ 0 := rStar_ne_zero
    have hdiv : rStar / (9 * rStar / 20) = 20 / 9 := by field_simp
    rw [hdiv]
    congr 2
    ring
  rw [heq]
  have harg : (2 : ℕ) + (62 / 100 : ℝ) ≤
      -(-((319 / 800 : ℝ) * (Real.pi * rStar ^ 2 / alphaBar))) := by
    rw [neg_neg, ← mul_div_assoc, le_div_iff₀ alphaBar_pos, alphaBar_def]
    have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    nlinarith [rStar_sq_gt]
  have hexp := exp_neg_le_of_nat_add 2 (by norm_num) harg
  have hprod : Real.sqrt (301 / 100) * (20 / 9) *
      Real.exp (-((319 / 800 : ℝ) * (Real.pi * rStar ^ 2 / alphaBar))) ≤
      (1735 / 1000 : ℝ) * (20 / 9) *
        ((2718281828 / 1000000000 : ℝ) ^ 2 * expPoly8 (62 / 100))⁻¹ := by
    gcongr
    exact sqrt_301_lt.le
  refine hprod.trans ?_
  norm_num [expPoly8]

/-- Endpoint ratio inequality at `ρ = 9 r_* / 20` comparing `H(ρ, π/6)` to `H(ρ, π/3)`
(`lem:uvsmallularge`). -/
theorem lemmaC4_endpoint_ratio_9_20 :
    1 ≤ ((Real.sqrt (1 - kappaC4 (9 * rStar / 20) ^ 2) -
        Real.sqrt 3 * kappaC4 (9 * rStar / 20)) /
      (Real.sqrt 3 * Real.sqrt (1 - kappaC4 (9 * rStar / 20) ^ 2) -
        kappaC4 (9 * rStar / 20))) ^ 2 *
      Real.exp (muStar * rStar * (Real.sqrt 3 - 1)) := by
  set κ := kappaC4 (9 * rStar / 20)
  have hκ0 : 0 ≤ κ := kappaC4_nonneg (by positivity [rStar_pos])
  have hκ1 : κ ≤ 2807 / 10000 := kappaC4_9_20_le
  set u := Real.sqrt (1 - κ ^ 2)
  have hu_lo : (9597 / 10000 : ℝ) ≤ u := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_lo
  set t := κ / u
  have ht0 : 0 ≤ t := div_nonneg hκ0 hu_pos.le
  have ht_ub : t ≤ (2807 / 10000 : ℝ) / (9597 / 10000) := by
    exact div_le_div₀ (by norm_num) hκ1 (by norm_num) hu_lo
  have hs3_gt : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt_three_gt
  have hs3_lt : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt_three_lt
  set s3hi : ℝ := 17320509 / 10000000
  set tub : ℝ := (2807 / 10000) / (9597 / 10000)
  have hrat_eq : (u - Real.sqrt 3 * κ) / (Real.sqrt 3 * u - κ) =
      (1 - Real.sqrt 3 * t) / (Real.sqrt 3 - t) := by
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hd1 : Real.sqrt 3 * u - κ ≠ 0 := by nlinarith
    have hd2 : Real.sqrt 3 - t ≠ 0 := by
      have : t < 1 := by norm_num [tub] at ht_ub; linarith
      nlinarith
    rw [div_eq_div_iff hd1 hd2]
    dsimp [t]
    field_simp [hu_ne]
  have hstep1 : (1 - Real.sqrt 3 * tub) / (Real.sqrt 3 - tub) ≤
      (1 - Real.sqrt 3 * t) / (Real.sqrt 3 - t) := by
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hden1 : 0 < Real.sqrt 3 - tub := by norm_num [tub]; linarith
    have hden2 : 0 < Real.sqrt 3 - t := by norm_num [tub] at ht_ub; linarith
    rw [div_le_div_iff₀ hden1 hden2, ← sub_nonneg]
    have hid : (1 - Real.sqrt 3 * t) * (Real.sqrt 3 - tub) -
        (1 - Real.sqrt 3 * tub) * (Real.sqrt 3 - t) =
        (Real.sqrt 3 ^ 2 - 1) * (tub - t) := by ring
    rw [hid, h3sq]
    nlinarith
  have hstep2 : (1 - s3hi * tub) / (s3hi - tub) ≤
      (1 - Real.sqrt 3 * tub) / (Real.sqrt 3 - tub) := by
    have hden1 : 0 < s3hi - tub := by norm_num [s3hi, tub]
    have hden2 : 0 < Real.sqrt 3 - tub := by norm_num [tub]; linarith
    rw [div_le_div_iff₀ hden1 hden2, ← sub_nonneg]
    have hid : (1 - Real.sqrt 3 * tub) * (s3hi - tub) -
        (1 - s3hi * tub) * (Real.sqrt 3 - tub) =
        (s3hi - Real.sqrt 3) * (1 - tub ^ 2) := by ring
    rw [hid]
    have htub1 : 1 - tub ^ 2 ≥ 0 := by norm_num [tub]
    exact mul_nonneg (by linarith) htub1
  have hrat_lb : (1 - s3hi * tub) / (s3hi - tub) ≤ (u - Real.sqrt 3 * κ) / (Real.sqrt 3 * u - κ) :=
    hrat_eq ▸ hstep2.trans hstep1
  have hrat_pos : 0 ≤ (1 - s3hi * tub) / (s3hi - tub) := by norm_num [s3hi, tub]
  have hsq : ((1 - s3hi * tub) / (s3hi - tub)) ^ 2 ≤
      ((u - Real.sqrt 3 * κ) / (Real.sqrt 3 * u - κ)) ^ 2 := by
    nlinarith
  have hexp_arg : (2 : ℕ) + (147 / 1000 : ℝ) ≤ muStar * rStar * (Real.sqrt 3 - 1) := by
    rw [muStar_def]
    nlinarith [rStar_gt, hs3_gt]
  have hexp_lb := exp_ge_of_nat_add 2 (by norm_num) hexp_arg
  have hprod : ((1 - s3hi * tub) / (s3hi - tub)) ^ 2 *
      ((2718281828 / 1000000000 : ℝ) ^ 2 * expPoly8 (147 / 1000)) ≤
      ((u - Real.sqrt 3 * κ) / (Real.sqrt 3 * u - κ)) ^ 2 *
        Real.exp (muStar * rStar * (Real.sqrt 3 - 1)) := by
    gcongr
    norm_num [expPoly8]
  refine le_trans ?_ hprod
  norm_num [s3hi, tub, expPoly8]

/-- Endpoint ratio inequality at the Voronoi vertex `ρ = r_* / √3` (`lem:uvsmallularge`). -/
theorem lemmaC4_endpoint_ratio_max :
    1 ≤ ((Real.sqrt (1 - kappaC4 (rStar / Real.sqrt 3) ^ 2) -
        (Real.sqrt 3 - 9 / 10) * kappaC4 (rStar / Real.sqrt 3)) /
      (Real.sqrt 3 * Real.sqrt (1 - kappaC4 (rStar / Real.sqrt 3) ^ 2))) ^ 2 *
      Real.exp (muStar * rStar * (Real.sqrt 3 - 1)) := by
  set κ := kappaC4 (rStar / Real.sqrt 3)
  have hκ0 : 0 ≤ κ := kappaC4_nonneg (by positivity [rStar_pos])
  have hκ1 : κ ≤ 337 / 1000 := kappaC4_vertex_le
  set u := Real.sqrt (1 - κ ^ 2)
  have hu_lo : (9415 / 10000 : ℝ) ≤ u := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_lo
  have hs3_gt : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt_three_gt
  have hs3_lt : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt_three_lt
  set s3hi : ℝ := 17320509 / 10000000
  have hrat_eq : (u - (Real.sqrt 3 - 9 / 10) * κ) / (Real.sqrt 3 * u) =
      (1 - (Real.sqrt 3 - 9 / 10) * (κ / u)) / Real.sqrt 3 := by
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  have htub : κ / u ≤ (337 / 1000 : ℝ) / (9415 / 10000) :=
    div_le_div₀ (by norm_num) hκ1 (by norm_num) hu_lo
  have hnum_lb : 1 - (s3hi - 9 / 10) * ((337 / 1000 : ℝ) / (9415 / 10000)) ≤
      1 - (Real.sqrt 3 - 9 / 10) * (κ / u) := by
    have hmul : (Real.sqrt 3 - 9 / 10) * (κ / u) ≤
        (s3hi - 9 / 10) * ((337 / 1000 : ℝ) / (9415 / 10000)) :=
      mul_le_mul (sub_le_sub_right hs3_lt.le _) htub (div_nonneg hκ0 hu_pos.le) (by norm_num [s3hi])
    linarith
  have hrat_lb : (1 - (s3hi - 9 / 10) * ((337 / 1000 : ℝ) / (9415 / 10000))) / s3hi ≤
      (u - (Real.sqrt 3 - 9 / 10) * κ) / (Real.sqrt 3 * u) := by
    rw [hrat_eq]
    have hnum_pos : 0 ≤ 1 - (s3hi - 9 / 10) * ((337 / 1000 : ℝ) / (9415 / 10000)) := by
      norm_num [s3hi]
    exact div_le_div₀ (by linarith) hnum_lb (Real.sqrt_pos.mpr (by norm_num)) hs3_lt.le
  have hrat_pos : 0 ≤ (1 - (s3hi - 9 / 10) * ((337 / 1000 : ℝ) / (9415 / 10000))) / s3hi := by
    norm_num [s3hi]
  have hsq : ((1 - (s3hi - 9 / 10) * ((337 / 1000 : ℝ) / (9415 / 10000))) / s3hi) ^ 2 ≤
      ((u - (Real.sqrt 3 - 9 / 10) * κ) / (Real.sqrt 3 * u)) ^ 2 := by
    nlinarith
  have hexp_arg : (2 : ℕ) + (147 / 1000 : ℝ) ≤ muStar * rStar * (Real.sqrt 3 - 1) := by
    rw [muStar_def]
    nlinarith [rStar_gt, hs3_gt]
  have hexp_lb := exp_ge_of_nat_add 2 (by norm_num) hexp_arg
  have hprod : ((1 - (s3hi - 9 / 10) * ((337 / 1000 : ℝ) / (9415 / 10000))) / s3hi) ^ 2 *
      ((2718281828 / 1000000000 : ℝ) ^ 2 * expPoly8 (147 / 1000)) ≤
      ((u - (Real.sqrt 3 - 9 / 10) * κ) / (Real.sqrt 3 * u)) ^ 2 *
        Real.exp (muStar * rStar * (Real.sqrt 3 - 1)) := by
    gcongr
    norm_num [expPoly8]
  refine le_trans ?_ hprod
  norm_num [s3hi, expPoly8]

/-- Quadratic sign inequality for the derivative of `I(ρ)` on `(0, ρ₀]` (`lem:uvsmallularge`). -/
theorem lemmaC4_quad_deriv_nonpos {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 337 / 1000) :
    2 * κ - muStar * ((Real.sqrt 3 / 2) * rStar * Real.sqrt (1 - κ ^ 2) - (1 / 2) * rStar * κ) ≤
      0 := by
  have hu : (9415 / 10000 : ℝ) ≤ Real.sqrt (1 - κ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsr : (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) ≤ Real.sqrt 3 / 2 * rStar := by
    nlinarith [sqrt_three_gt, rStar_gt]
  rw [muStar_def]
  nlinarith [hsr, hu, rStar_lt]

private lemma kappaC4_half_le : kappaC4 (rStar / 2) ≤ 2965 / 10000 := by
  have hge : rho0 ≤ rStar / 2 := rho0_le_rStar_div_two
  have heq : kappaC4 (rStar / 2) =
      Real.sqrt (301 / 100) * 2 *
        Real.exp (-((3 / 8 : ℝ) * (Real.pi * rStar ^ 2 / alphaBar))) := by
    rw [kappaC4_def, min_alphaBar_at_rho hge]
    have hrs_ne : rStar ≠ 0 := rStar_ne_zero
    have hdiv : rStar / (rStar / 2) = 2 := by field_simp
    rw [hdiv]
    congr 2
    ring
  rw [heq]
  have harg : (2 : ℕ) + (46 / 100 : ℝ) ≤ -(-((3 / 8 : ℝ) * (Real.pi * rStar ^ 2 / alphaBar))) := by
    rw [neg_neg, ← mul_div_assoc, le_div_iff₀ alphaBar_pos, alphaBar_def]
    have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    nlinarith [rStar_sq_gt]
  have hexp := exp_neg_le_of_nat_add 2 (by norm_num) harg
  have hprod : Real.sqrt (301 / 100) * 2 *
      Real.exp (-((3 / 8 : ℝ) * (Real.pi * rStar ^ 2 / alphaBar))) ≤
      (1735 / 1000 : ℝ) * 2 *
        ((2718281828 / 1000000000 : ℝ) ^ 2 * expPoly8 (46 / 100))⁻¹ := by
    gcongr
    exact sqrt_301_lt.le
  refine hprod.trans ?_
  norm_num [expPoly8]

/-- Positivity of `M̃'(ρ)` on `[ρ₀, r_* / 2]` via the endpoint bound (`lem:uvsmallularge`). -/
theorem lemmaC4_mid_deriv_nonneg :
    0 ≤ 1 - (1 / rho0) * (K0 * (rStar / 2) ^ 2 - 1) *
      (rStar / 2 - rho0 + (Real.sqrt 3 * rStar / 2) *
        (kappaC4 (rStar / 2) / Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2))) := by
  have hk_ub : kappaC4 (rStar / 2) ≤ 2965 / 10000 := kappaC4_half_le
  have hk_nn : 0 ≤ kappaC4 (rStar / 2) := kappaC4_nonneg (by positivity [rStar_pos])
  have hu_lo : (955 / 1000 : ℝ) ≤ Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hfrac_ub : kappaC4 (rStar / 2) / Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2) ≤
      (2965 / 10000 : ℝ) / (955 / 1000) :=
    div_le_div₀ (by norm_num) hk_ub (by norm_num) hu_lo
  have hr0_lo : (479680 / 1000000 : ℝ) < rho0 := rho0_gt
  have hinv_ub : 1 / rho0 ≤ (1 : ℝ) / (479680 / 1000000) :=
    one_div_le_one_div_of_le (by norm_num) hr0_lo.le
  have hK_ub : K0 * (rStar / 2) ^ 2 - 1 ≤
      (5691292 / 1000000 : ℝ) * ((1074570 / 1000000) / 2) ^ 2 - 1 := by
    have := K0_lt
    have := rStar_lt
    nlinarith [K0_pos, rStar_pos]
  have hK_nn : 0 ≤ K0 * (rStar / 2) ^ 2 - 1 := by
    have := K0_gt
    have := rStar_gt
    nlinarith
  have htail_ub : rStar / 2 - rho0 + (Real.sqrt 3 * rStar / 2) *
      (kappaC4 (rStar / 2) / Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2)) ≤
      (1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000) +
        ((17320509 / 10000000) * (1074570 / 1000000) / 2) * ((2965 / 10000) / (955 / 1000)) := by
    have h1 : rStar / 2 - rho0 ≤ (1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000) := by
      linarith [rStar_lt, rho0_gt]
    have h2 : Real.sqrt 3 * rStar / 2 ≤ (17320509 / 10000000 : ℝ) * (1074570 / 1000000) / 2 := by
      nlinarith [sqrt_three_lt, rStar_lt, rStar_pos]
    have h3 : 0 ≤ Real.sqrt 3 * rStar / 2 := by positivity [rStar_pos]
    have h4 : 0 ≤ kappaC4 (rStar / 2) / Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2) :=
      div_nonneg hk_nn (Real.sqrt_nonneg _)
    nlinarith
  have htail_nn : 0 ≤ rStar / 2 - rho0 + (Real.sqrt 3 * rStar / 2) *
      (kappaC4 (rStar / 2) / Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2)) := by
    have h1 : 0 ≤ rStar / 2 - rho0 := sub_nonneg.mpr rho0_le_rStar_div_two
    have h2 : 0 ≤ (Real.sqrt 3 * rStar / 2) *
        (kappaC4 (rStar / 2) / Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2)) := by
      positivity [rStar_pos]
    linarith
  have hprod : (1 / rho0) * (K0 * (rStar / 2) ^ 2 - 1) *
      (rStar / 2 - rho0 + (Real.sqrt 3 * rStar / 2) *
        (kappaC4 (rStar / 2) / Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2))) ≤
      ((1 : ℝ) / (479680 / 1000000)) *
        ((5691292 / 1000000 : ℝ) * ((1074570 / 1000000) / 2) ^ 2 - 1) *
        ((1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000) +
          ((17320509 / 10000000) * (1074570 / 1000000) / 2) *
            ((2965 / 10000) / (955 / 1000))) := by
    gcongr
  have hnum : ((1 : ℝ) / (479680 / 1000000)) *
      ((5691292 / 1000000 : ℝ) * ((1074570 / 1000000) / 2) ^ 2 - 1) *
      ((1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000) +
        ((17320509 / 10000000) * (1074570 / 1000000) / 2) *
          ((2965 / 10000) / (955 / 1000))) ≤ 1 := by
    norm_num
  linarith

/-- Vertex lower bound `3 r_*² + 0.1 ≤ I(r_* / √3)` (`lem:uvsmallularge`). -/
theorem lemmaC4_Im_at_vertex_ge : 3 * rStar ^ 2 + 1 / 10 ≤ ImC4 (rStar / Real.sqrt 3) := by
  have hv_ge : rho0 ≤ rStar / Real.sqrt 3 := by
    have h1 := rho0_lt
    have h2 : (479681 / 1000000 : ℝ) ≤ rStar / Real.sqrt 3 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [rStar_gt, sqrt_three_lt]
    linarith
  have hk_ub : kappaC4 (rStar / Real.sqrt 3) ≤ 337 / 1000 := kappaC4_vertex_le
  have hk_nn : 0 ≤ kappaC4 (rStar / Real.sqrt 3) := kappaC4_nonneg (by positivity [rStar_pos])
  have hu_lo : (9415 / 10000 : ℝ) ≤ Real.sqrt (1 - kappaC4 (rStar / Real.sqrt 3) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have habs : |rStar / Real.sqrt 3 - rStar / 2| = (1 / Real.sqrt 3 - 1 / 2) * rStar := by
    rw [abs_of_nonneg]
    · ring
    · have hhalf : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 3 := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith [sqrt_three_lt]
      rw [show rStar / Real.sqrt 3 - rStar / 2 = (1 / Real.sqrt 3 - 1 / 2) * rStar by ring]
      exact mul_nonneg (by linarith) rStar_pos.le
  have h1s3_ub : 1 / Real.sqrt 3 ≤ 1 / (17320508 / 10000000 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) sqrt_three_gt.le
  have hMT_lb : (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (9415 / 10000) -
      (1 / (17320508 / 10000000 : ℝ) - 1 / 2) * (1074570 / 1000000) * (337 / 1000) ≤
      MTildeC4 (rStar / Real.sqrt 3) := by
    rw [MTildeC4_def, habs]
    have ht1 : (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (9415 / 10000) ≤
        (Real.sqrt 3 / 2) * rStar * Real.sqrt (1 - kappaC4 (rStar / Real.sqrt 3) ^ 2) := by
      have h1 : (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) ≤
          (Real.sqrt 3 / 2) * rStar := by
        nlinarith [sqrt_three_gt, rStar_gt]
      have h2 : 0 ≤ (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) := by norm_num
      exact mul_le_mul h1 hu_lo (by norm_num) (by positivity [rStar_pos])
    have ht2 : (1 / Real.sqrt 3 - 1 / 2) * rStar * kappaC4 (rStar / Real.sqrt 3) ≤
        (1 / (17320508 / 10000000 : ℝ) - 1 / 2) * (1074570 / 1000000) * (337 / 1000) := by
      have hsub_nn : 0 ≤ 1 / Real.sqrt 3 - 1 / 2 := by
        have : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 3 := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          nlinarith [sqrt_three_lt]
        linarith
      have h1 : (1 / Real.sqrt 3 - 1 / 2) * rStar ≤
          (1 / (17320508 / 10000000 : ℝ) - 1 / 2) * (1074570 / 1000000) := by
        nlinarith [rStar_lt, rStar_pos]
      exact mul_le_mul h1 hk_ub hk_nn (by norm_num)
    linarith
  have hMT_pos : 0 ≤ (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (9415 / 10000) -
      (1 / (17320508 / 10000000 : ℝ) - 1 / 2) * (1074570 / 1000000) * (337 / 1000) := by
    norm_num
  have hMT_sq : ((17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (9415 / 10000) -
      (1 / (17320508 / 10000000 : ℝ) - 1 / 2) * (1074570 / 1000000) * (337 / 1000)) ^ 2 ≤
      MTildeC4 (rStar / Real.sqrt 3) ^ 2 := by
    nlinarith
  have hexp_eq : Real.pi / min alphaBar (Real.pi * (rStar / Real.sqrt 3) / muStar) *
      (rStar * (rStar / Real.sqrt 3) - (rStar / Real.sqrt 3) ^ 2) =
      K0 * rStar ^ 2 * (1 / Real.sqrt 3 - 1 / 3) := by
    rw [min_alphaBar_at_rho hv_ge, ← K0_def, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hexp_arg : (1 : ℕ) + (603 / 1000 : ℝ) ≤ K0 * rStar ^ 2 * (1 / Real.sqrt 3 - 1 / 3) := by
    have h1 : 1 / (17320509 / 10000000 : ℝ) ≤ 1 / Real.sqrt 3 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) sqrt_three_lt.le
    have h2 : (5691289 / 1000000 : ℝ) * (11547004 / 10000000) ≤ K0 * rStar ^ 2 := by
      nlinarith [K0_gt, rStar_sq_gt]
    nlinarith
  have hexp_lb := exp_ge_of_nat_add 1 (by norm_num) hexp_arg
  have hIm_lb : ((17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (9415 / 10000) -
      (1 / (17320508 / 10000000 : ℝ) - 1 / 2) * (1074570 / 1000000) * (337 / 1000)) ^ 2 *
      ((2718281828 / 1000000000 : ℝ) ^ 1 * expPoly8 (603 / 1000)) ≤
      ImC4 (rStar / Real.sqrt 3) := by
    rw [ImC4_def, hexp_eq]
    gcongr
    norm_num [expPoly8]
  have hrhs : 3 * rStar ^ 2 + 1 / 10 ≤ 3 * (11547006 / 10000000 : ℝ) + 1 / 10 := by
    linarith [rStar_sq_lt]
  have hnum : 3 * (11547006 / 10000000 : ℝ) + 1 / 10 ≤
      ((17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (9415 / 10000) -
        (1 / (17320508 / 10000000 : ℝ) - 1 / 2) * (1074570 / 1000000) * (337 / 1000)) ^ 2 *
        ((2718281828 / 1000000000 : ℝ) ^ 1 * expPoly8 (603 / 1000)) := by
    norm_num [expPoly8]
  linarith

private lemma kappaC4_rho0_le : kappaC4 rho0 ≤ 2802 / 10000 := by
  have heq : kappaC4 rho0 =
      Real.sqrt (301 / 100) * (rStar / rho0) *
        Real.exp (-((K0 / 2) * (rStar ^ 2 - rho0 ^ 2))) := by
    rw [kappaC4_def, min_alphaBar_at_rho le_rfl, K0_def]
    congr 2
    ring
  rw [heq]
  have harg : (2 : ℕ) + (63 / 100 : ℝ) ≤ -(-((K0 / 2) * (rStar ^ 2 - rho0 ^ 2))) := by
    rw [neg_neg]
    have h1 := K0_gt
    have h2 := rStar_sq_gt
    have h3 : rho0 ^ 2 ≤ (479681 / 1000000 : ℝ) ^ 2 := by nlinarith [rho0_lt, rho0_pos]
    nlinarith
  have hexp := exp_neg_le_of_nat_add 2 (by norm_num) harg
  have hratio : rStar / rho0 ≤ (1074570 / 1000000 : ℝ) / (479680 / 1000000) :=
    div_le_div₀ (by norm_num) rStar_lt.le (by norm_num) rho0_gt.le
  have hratio_nn : 0 ≤ rStar / rho0 := div_nonneg rStar_pos.le rho0_pos.le
  have hprod : Real.sqrt (301 / 100) * (rStar / rho0) *
      Real.exp (-((K0 / 2) * (rStar ^ 2 - rho0 ^ 2))) ≤
      (1735 / 1000 : ℝ) * ((1074570 / 1000000 : ℝ) / (479680 / 1000000)) *
        ((2718281828 / 1000000000 : ℝ) ^ 2 * expPoly8 (63 / 100))⁻¹ := by
    gcongr
    exact sqrt_301_lt.le
  refine hprod.trans ?_
  norm_num [expPoly8]

/-- Switching-point lower bound `3 r_*² + 0.1 ≤ I(ρ₀)` (`lem:uvsmallularge`). -/
theorem lemmaC4_Im_at_rho0_ge : 3 * rStar ^ 2 + 1 / 10 ≤ ImC4 rho0 := by
  have hk_ub : kappaC4 rho0 ≤ 2802 / 10000 := kappaC4_rho0_le
  have hk_nn : 0 ≤ kappaC4 rho0 := kappaC4_nonneg rho0_pos.le
  have hu_lo : (959 / 1000 : ℝ) ≤ Real.sqrt (1 - kappaC4 rho0 ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have habs : |rho0 - rStar / 2| = rStar / 2 - rho0 := by
    rw [abs_of_nonpos]
    · ring
    · linarith [rho0_le_rStar_div_two]
  have hMT_lb : (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (959 / 1000) -
      ((1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000)) * (2802 / 10000) ≤
      MTildeC4 rho0 := by
    rw [MTildeC4_def, habs]
    have ht1 : (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (959 / 1000) ≤
        (Real.sqrt 3 / 2) * rStar * Real.sqrt (1 - kappaC4 rho0 ^ 2) := by
      have h1 : (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) ≤
          (Real.sqrt 3 / 2) * rStar := by
        nlinarith [sqrt_three_gt, rStar_gt]
      exact mul_le_mul h1 hu_lo (by norm_num) (by positivity [rStar_pos])
    have ht2 : (rStar / 2 - rho0) * kappaC4 rho0 ≤
        ((1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000)) * (2802 / 10000) := by
      have hsub : rStar / 2 - rho0 ≤ (1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000) := by
        linarith [rStar_lt, rho0_gt]
      exact mul_le_mul hsub hk_ub hk_nn (by norm_num)
    linarith
  have hMT_pos : 0 ≤ (17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (959 / 1000) -
      ((1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000)) * (2802 / 10000) := by
    norm_num
  have hMT_sq : ((17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (959 / 1000) -
      ((1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000)) * (2802 / 10000)) ^ 2 ≤
      MTildeC4 rho0 ^ 2 := by
    nlinarith
  have hexp_eq : Real.pi / min alphaBar (Real.pi * rho0 / muStar) * (rStar * rho0 - rho0 ^ 2) =
      muStar * (rStar - rho0) := by
    rw [min_alphaBar_at_rho le_rfl, rho0_def]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hab : alphaBar ≠ 0 := alphaBar_pos.ne'
    field_simp
  have hexp_arg : (1 : ℕ) + (62 / 100 : ℝ) ≤ muStar * (rStar - rho0) := by
    rw [muStar_def]
    nlinarith [rStar_gt, rho0_lt]
  have hexp_lb := exp_ge_of_nat_add 1 (by norm_num) hexp_arg
  have hIm_lb : ((17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (959 / 1000) -
      ((1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000)) * (2802 / 10000)) ^ 2 *
      ((2718281828 / 1000000000 : ℝ) ^ 1 * expPoly8 (62 / 100)) ≤
      ImC4 rho0 := by
    rw [ImC4_def, hexp_eq]
    gcongr
    norm_num [expPoly8]
  have hrhs : 3 * rStar ^ 2 + 1 / 10 ≤ 3 * (11547006 / 10000000 : ℝ) + 1 / 10 := by
    linarith [rStar_sq_lt]
  have hnum : 3 * (11547006 / 10000000 : ℝ) + 1 / 10 ≤
      ((17320508 / 10000000 : ℝ) / 2 * (1074569 / 1000000) * (959 / 1000) -
        ((1074570 / 1000000 : ℝ) / 2 - (479680 / 1000000)) * (2802 / 10000)) ^ 2 *
        ((2718281828 / 1000000000 : ℝ) ^ 1 * expPoly8 (62 / 100)) := by
    norm_num [expPoly8]
  linarith

/-- Higher-shell critical-point bound `μ̂² + 2 / r_{**}² ≤ K₀` (`lem:HigherShellsusmall`). -/
theorem lemmaC5_K0_ge : muHat ^ 2 + 2 / rStarSecond ^ 2 ≤ K0 := by
  have h1 : 2 / rStarSecond ^ 2 ≤ 2 / (34641012 / 10000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) rStarSecond_sq_gt.le
  rw [muHat_def]
  linarith [K0_gt]

/-- Higher-shell polynomial positivity at `(K₀, r_{**}, μ̂)` (`lem:HigherShellsusmall`). -/
theorem lemmaC5_poly_nonneg :
    0 ≤ 6 + 3 * K0 ^ 2 * rStarSecond ^ 4 - 6 * K0 * rStarSecond ^ 4 * muHat ^ 2 +
      6 * muHat ^ 2 * rStarSecond ^ 2 - 12 * K0 * rStarSecond ^ 2 := by
  have hk_lo := K0_gt
  have hk_hi := K0_lt
  have hr_lo := rStarSecond_sq_gt
  have hr_hi := rStarSecond_sq_lt
  have hk2_lo : (5691289 / 1000000 : ℝ) ^ 2 ≤ K0 ^ 2 := by nlinarith
  have hr4_lo : (34641012 / 10000000 : ℝ) ^ 2 ≤ rStarSecond ^ 4 := by
    rw [show rStarSecond ^ 4 = (rStarSecond ^ 2) ^ 2 by ring]
    nlinarith
  have hr4_hi : rStarSecond ^ 4 ≤ (34641018 / 10000000 : ℝ) ^ 2 := by
    rw [show rStarSecond ^ 4 = (rStarSecond ^ 2) ^ 2 by ring]
    nlinarith
  have hk2r4 : (5691289 / 1000000 : ℝ) ^ 2 * (34641012 / 10000000) ^ 2 ≤
      K0 ^ 2 * rStarSecond ^ 4 := by
    nlinarith
  have hkr4 : K0 * rStarSecond ^ 4 ≤ (5691292 / 1000000 : ℝ) * (34641018 / 10000000) ^ 2 := by
    nlinarith [K0_pos, rStarSecond_sq_gt]
  have hkr2 : K0 * rStarSecond ^ 2 ≤ (5691292 / 1000000 : ℝ) * (34641018 / 10000000) := by
    nlinarith [K0_pos, rStarSecond_sq_gt]
  rw [muHat_def]
  nlinarith

/-- Higher-shell exponential bound `exp(μ̂² / K₀) ≤ 1 + (1 / 2) μ̂² r_{**}²`
(`lem:HigherShellsusmall`). -/
theorem lemmaC5_exp_nonneg :
    0 ≤ 1 + (1 / 2) * muHat ^ 2 * rStarSecond ^ 2 - Real.exp (muHat ^ 2 / K0) := by
  have harg : muHat ^ 2 / K0 ≤ (0 : ℕ) + (2 / 5 : ℝ) := by
    rw [Nat.cast_zero, zero_add, div_le_iff₀ K0_pos, muHat_def]
    linarith [K0_gt]
  have hexp := exp_le_of_nat_add 0 (by norm_num) (by norm_num) harg
  have hr_lo := rStarSecond_sq_gt
  rw [muHat_def] at ⊢ hexp
  have hnum : (2718281829 / 1000000000 : ℝ) ^ 0 *
      (expPoly8 (2 / 5) + (2 / 5) ^ 8 / 35840) ≤
      1 + (1 / 2) * (3 / 2 : ℝ) ^ 2 * (34641012 / 10000000) := by
    norm_num [expPoly8]
  nlinarith

/-- Higher-shell large-`|u|` high-endpoint inequality (`lem:HigherShellsularge`). -/
theorem lemmaC6_endpoint_high :
    3 < (1 / 6 : ℝ) * Real.exp (K0 * (4 / (3 * Real.sqrt 3))) := by
  have harg : (4 : ℕ) + (0 : ℝ) ≤ K0 * (4 / (3 * Real.sqrt 3)) := by
    rw [add_zero, show (4 : ℕ) = (4 : ℝ) by rfl, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [K0_gt, sqrt_three_lt]
  have hexp := exp_ge_of_nat_add 4 le_rfl harg
  have hnum : 3 < (1 / 6 : ℝ) * ((2718281828 / 1000000000 : ℝ) ^ 4 * expPoly8 0) := by
    norm_num [expPoly8]
  nlinarith

/-- Higher-shell large-`|u|` low-endpoint inequality (`lem:HigherShellsularge`). -/
theorem lemmaC6_endpoint_low :
    3 < (1 / 2 - (muHat ^ 2 * alphaBar ^ 2) / (Real.pi ^ 2 * rStar ^ 2)) *
      Real.exp (Real.sqrt 3 * rStar * muHat - (muHat ^ 2 * alphaBar) / Real.pi) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_sq : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  have hcoef : (1 / 2 : ℝ) - (3 / 2) ^ 2 * (552 / 1000) ^ 2 /
      ((3141592 / 1000000) ^ 2 * (11547004 / 10000000)) ≤
      1 / 2 - (muHat ^ 2 * alphaBar ^ 2) / (Real.pi ^ 2 * rStar ^ 2) := by
    rw [muHat_def, alphaBar_def]
    have hden : (3141592 / 1000000 : ℝ) ^ 2 * (11547004 / 10000000) ≤ Real.pi ^ 2 * rStar ^ 2 :=
      mul_le_mul hpi_sq rStar_sq_gt.le (by norm_num) (by positivity)
    have hdiv : ((3 / 2 : ℝ) ^ 2 * (552 / 1000) ^ 2) / (Real.pi ^ 2 * rStar ^ 2) ≤
        ((3 / 2 : ℝ) ^ 2 * (552 / 1000) ^ 2) /
          ((3141592 / 1000000) ^ 2 * (11547004 / 10000000)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    linarith
  have hcoef_pos : 0 ≤ (1 / 2 : ℝ) - (3 / 2) ^ 2 * (552 / 1000) ^ 2 /
      ((3141592 / 1000000) ^ 2 * (11547004 / 10000000)) := by
    norm_num
  have harg_inv : (muHat ^ 2 * alphaBar) / Real.pi ≤
      ((3 / 2 : ℝ) ^ 2 * (552 / 1000)) / (3141592 / 1000000) := by
    rw [muHat_def, alphaBar_def]
    gcongr
  have harg : (2 : ℕ) + (39 / 100 : ℝ) ≤
      Real.sqrt 3 * rStar * muHat - (muHat ^ 2 * alphaBar) / Real.pi := by
    rw [muHat_def] at ⊢ harg_inv
    nlinarith [sqrt_three_gt, rStar_gt]
  have hexp := exp_ge_of_nat_add 2 (by norm_num) harg
  have hexp_nn : 0 ≤ (2718281828 / 1000000000 : ℝ) ^ 2 * expPoly8 (39 / 100) := by
    norm_num [expPoly8]
  have hprod : ((1 / 2 : ℝ) - (3 / 2) ^ 2 * (552 / 1000) ^ 2 /
        ((3141592 / 1000000) ^ 2 * (11547004 / 10000000))) *
      ((2718281828 / 1000000000 : ℝ) ^ 2 * expPoly8 (39 / 100)) ≤
      (1 / 2 - (muHat ^ 2 * alphaBar ^ 2) / (Real.pi ^ 2 * rStar ^ 2)) *
        Real.exp (Real.sqrt 3 * rStar * muHat - (muHat ^ 2 * alphaBar) / Real.pi) :=
    mul_le_mul hcoef hexp hexp_nn (by linarith)
  have hnum : 3 < ((1 / 2 : ℝ) - (3 / 2) ^ 2 * (552 / 1000) ^ 2 /
        ((3141592 / 1000000) ^ 2 * (11547004 / 10000000))) *
      ((2718281828 / 1000000000 : ℝ) ^ 2 * expPoly8 (39 / 100)) := by
    norm_num [expPoly8]
  linarith

end NumericalInequalities

end Papers.arxiv_2511_03353
