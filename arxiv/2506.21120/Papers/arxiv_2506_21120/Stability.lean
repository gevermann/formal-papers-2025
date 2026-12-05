module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.StabilityAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variation-of-Parameters Eigenvalue Asymptotics and Inner-Pole Correction

This module formalizes the far-field tail cancellation determining `λ²` and `|λ|`, the on-site
vs. inter-site stability dichotomy, the `O(ε)` inner-pole shift cancellation, the first-order
corrected eigenvalue magnitude `\eqref{eq:result}`, and the exact vanishing of the correction at
`μ = -1 / 16` from Section 5 (and Section 6) of Lustri, Aniceto, and Kevrekidis
(`arXiv:2506.21120v1`), while re-exporting `StabilityIntegrals`, `StabilityVariation`, and
`StabilityAsymptotics`.

## Main declarations

- `leadingEigenvalueSq`, `leadingEigenvalueAbs`, `leadingEigenvalueSq_neg_of_onSite`,
  `leadingEigenvalueSq_pos_of_interSite`, `v0_plus_lambdaSq_v2_cancellation_iff`,
  `sqrt_abs_leadingEigenvalueSq_eq`: leading-order eigenvalue asymptotics, on-site stability
  (`λ² < 0`), and inter-site instability (`λ² > 0`) (`\eqref{original}`, lines 641–648).
- `innerPoleShift`, `correctedEigenvalueAbs`, `inner_pole_shift_cancels_order_eps`,
  `correctedEigenvalueAbs_at_fourth_order`, `correctedEigenvalueAbs_taylor_exp_isBigO`,
  `correctedEigenvalueAbs_eq_leading_iff`: inner-pole shift cancellation, first-order corrected
  eigenvalue `\eqref{eq:result}`, and characterization of vanishing correction at `μ = -1 / 16`
  (lines 666–683, 727–729).

## Source correspondence

- `Main_ArXiv.tex`, Section 5 (`\eqref{e:v1c}`–`\eqref{eq:result}`,
  lines 630–684) and Section 6 (lines 727–729).

## Formalization notes

- In `Main_ArXiv.tex` `\eqref{e:v1c}` (lines 633, 634, 638), `v₂` is printed with prefactor
  `1 / (2 √2 β)` instead of `1 / (2 √2 β³)` (see `StabilityVariation`).
- In `Main_ArXiv.tex` line 663, the two-term inner Laurent expansion omits `(1 + 16 μ)` on the
  `η⁻³` term and prints `η` instead of `η²` in the denominator of the `O(ε)` term.
- In `Main_ArXiv.tex` `\eqref{e:remainder1st}` (line 676), `e^{z̃}` is printed in place of
  `e^{z̃ / β}` (whereas `\eqref{eq:result}` at line 681 uses the `e^{z̃ / β}` matching).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

/-- Leading-order eigenvalue squared `λ²` for site `n` and shift `n₀` (`\eqref{original}`). -/
@[expose] noncomputable def leadingEigenvalueSq (μ ε absΛ n0 : ℝ) (n : ℤ) : ℝ :=
  -(20 * Real.sqrt 2 * absΛ * (beta μ) ^ 4 * Real.pi ^ 2 / ε ^ 5) *
    Real.exp (-(beta μ * Real.pi ^ 2 / ε)) * Real.cos (2 * Real.pi * ((n : ℝ) - n0))

/-- Leading-order eigenvalue magnitude `|λ|` (`\eqref{original}`, line 646). -/
@[expose] noncomputable def leadingEigenvalueAbs (μ ε absΛ : ℝ) : ℝ :=
  (2 : ℝ) ^ ((5 : ℝ) / 4) * (5 : ℝ) ^ ((1 : ℝ) / 2) * (beta μ) ^ 2 * Real.pi *
    absΛ ^ ((1 : ℝ) / 2) * Real.exp (-(beta μ * Real.pi ^ 2 / (2 * ε))) / ε ^ ((5 : ℝ) / 2)

/-- Inner-pole shift coefficient `(π i / (48 β³)) (1 + 16 μ)` (line 667). -/
@[expose] noncomputable def innerPoleShift (μ : ℝ) : ℂ :=
  ((Real.pi : ℂ) * Complex.I / (48 * (beta μ : ℂ) ^ 3)) * (1 + 16 * (μ : ℂ))

/-- First-order corrected eigenvalue magnitude `|λ|` (`\eqref{eq:result}`, line 681). -/
@[expose] noncomputable def correctedEigenvalueAbs (μ ε absΛ : ℝ) : ℝ :=
  leadingEigenvalueAbs μ ε absΛ * (1 - ε * Real.pi ^ 2 * (1 + 16 * μ) / (48 * (beta μ) ^ 3))

theorem leadingEigenvalueSq_def (μ ε absΛ n0 : ℝ) (n : ℤ) : leadingEigenvalueSq μ ε absΛ n0 n =
    -(20 * Real.sqrt 2 * absΛ * (beta μ) ^ 4 * Real.pi ^ 2 / ε ^ 5) *
      Real.exp (-(beta μ * Real.pi ^ 2 / ε)) * Real.cos (2 * Real.pi * ((n : ℝ) - n0)) := rfl

theorem leadingEigenvalueAbs_def (μ ε absΛ : ℝ) : leadingEigenvalueAbs μ ε absΛ =
    (2 : ℝ) ^ ((5 : ℝ) / 4) * (5 : ℝ) ^ ((1 : ℝ) / 2) * (beta μ) ^ 2 * Real.pi *
      absΛ ^ ((1 : ℝ) / 2) * Real.exp (-(beta μ * Real.pi ^ 2 / (2 * ε))) /
      ε ^ ((5 : ℝ) / 2) := rfl

theorem innerPoleShift_def (μ : ℝ) : innerPoleShift μ =
    ((Real.pi : ℂ) * Complex.I / (48 * (beta μ : ℂ) ^ 3)) * (1 + 16 * (μ : ℂ)) := rfl

theorem correctedEigenvalueAbs_def (μ ε absΛ : ℝ) : correctedEigenvalueAbs μ ε absΛ =
    leadingEigenvalueAbs μ ε absΛ *
      (1 - ε * Real.pi ^ 2 * (1 + 16 * μ) / (48 * (beta μ) ^ 3)) := rfl

/-- On-site standing waves (`n₀ ∈ ℤ`) satisfy `λ² < 0` (`\eqref{original}`, line 645). -/
theorem leadingEigenvalueSq_neg_of_onSite {μ ε absΛ : ℝ} (hμ : -1 / 4 < μ) (hε : 0 < ε)
    (hΛ : 0 < absΛ) (n0 n : ℤ) : leadingEigenvalueSq μ ε absΛ (n0 : ℝ) n < 0 := by
  rw [leadingEigenvalueSq_def, show 2 * Real.pi * ((n : ℝ) - (n0 : ℝ)) =
      ((n - n0 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_int_mul_two_pi, mul_one]
  have hb := beta_pos hμ; have hexp := Real.exp_pos (-(beta μ * Real.pi ^ 2 / ε))
  nlinarith [show 0 < 20 * Real.sqrt 2 * absΛ * (beta μ) ^ 4 * Real.pi ^ 2 / ε ^ 5 by positivity]

/-- Inter-site standing waves (`n₀ = m + 1/2`, `m ∈ ℤ`) satisfy `λ² > 0` (`\eqref{original}`). -/
theorem leadingEigenvalueSq_pos_of_interSite {μ ε absΛ : ℝ} (hμ : -1 / 4 < μ) (hε : 0 < ε)
    (hΛ : 0 < absΛ) (m n : ℤ) : 0 < leadingEigenvalueSq μ ε absΛ ((m : ℝ) + 1 / 2) n := by
  rw [leadingEigenvalueSq_def, show 2 * Real.pi * ((n : ℝ) - ((m : ℝ) + 1 / 2)) =
      ((n - m : ℤ) : ℝ) * (2 * Real.pi) - Real.pi by push_cast; ring,
    Real.cos_sub_pi, Real.cos_int_mul_two_pi]
  have hb := beta_pos hμ; have hexp := Real.exp_pos (-(beta μ * Real.pi ^ 2 / ε))
  nlinarith [show 0 < 20 * Real.sqrt 2 * absΛ * (beta μ) ^ 4 * Real.pi ^ 2 / ε ^ 5 by positivity]

/-- Far-field cancellation between `v₀` and `λ² v₂` determines `leadingEigenvalueSq` (line 643). -/
theorem v0_plus_lambdaSq_v2_cancellation_iff {μ ε : ℝ} (hμ : -1 / 4 < μ) (hε : ε ≠ 0)
    (absΛ n0 : ℝ) (n : ℤ) (lamSq : ℝ) :
    -(5 * absΛ * (beta μ) ^ 3 * Real.pi ^ 2 / ε ^ 5) * Real.exp (-(beta μ * Real.pi ^ 2 / ε)) *
        Real.cos (2 * Real.pi * ((n : ℝ) - n0)) - lamSq / (4 * Real.sqrt 2 * beta μ) = 0 ↔
      lamSq = leadingEigenvalueSq μ ε absΛ n0 n := by
  have hb : beta μ ≠ 0 := beta_ne_zero hμ; have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr
    (by norm_num); rw [leadingEigenvalueSq_def]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- Eigenvalue magnitude `|λ| = √(|λ²|)` for `n₀ = 0` or `n₀ = 1 / 2` (`\eqref{original}`). -/
theorem sqrt_abs_leadingEigenvalueSq_eq {μ ε absΛ n0 : ℝ} (hμ : -1 / 4 < μ)
    (hε : 0 < ε) (hΛ : 0 ≤ absΛ) (hn0 : n0 = 0 ∨ n0 = 1 / 2) (n : ℤ) :
    Real.sqrt |leadingEigenvalueSq μ ε absΛ n0 n| = leadingEigenvalueAbs μ ε absΛ := by
  have hb := beta_pos hμ
  have hL_nn : 0 ≤ leadingEigenvalueAbs μ ε absΛ := by rw [leadingEigenvalueAbs_def]; positivity
  have hcos : |Real.cos (2 * Real.pi * ((n : ℝ) - n0))| = 1 := by
    rcases hn0 with rfl | rfl
    · rw [sub_zero, mul_comm (2 * Real.pi), Real.cos_int_mul_two_pi, abs_one]
    · rw [show 2 * Real.pi * ((n : ℝ) - 1 / 2) = (n : ℝ) * (2 * Real.pi) - Real.pi by ring,
        Real.cos_sub_pi, Real.cos_int_mul_two_pi]; norm_num
  have hsq : |leadingEigenvalueSq μ ε absΛ n0 n| = (leadingEigenvalueAbs μ ε absΛ) ^ 2 := by
    rw [leadingEigenvalueSq_def, abs_mul, abs_mul, abs_neg, hcos, mul_one,
      abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _), leadingEigenvalueAbs_def,
      div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      show ((2 : ℝ) ^ ((5 : ℝ) / 4)) ^ 2 = 4 * Real.sqrt 2 by
        rw [sq, ← Real.rpow_add (by norm_num), show (5 : ℝ) / 4 + 5 / 4 = (2 : ℕ) + 1 / 2 by
          norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]; norm_num,
      show ((5 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 5 by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt
        (by norm_num)],
      show (absΛ ^ ((1 : ℝ) / 2)) ^ 2 = absΛ by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hΛ],
      show (ε ^ ((5 : ℝ) / 2)) ^ 2 = ε ^ 5 by
        rw [sq, ← Real.rpow_add hε, show (5 : ℝ) / 2 + 5 / 2 = ((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast],
      show (Real.exp (-(beta μ * Real.pi ^ 2 / (2 * ε)))) ^ 2 = Real.exp (-(beta μ * Real.pi ^ 2 /
        ε)) by rw [sq, ← Real.exp_add]; congr 1; field_simp; ring, ← pow_mul]; ring
  rw [hsq, Real.sqrt_sq hL_nn]

/-- Exact `O(ε)` inner-pole shift cancellation (lines 667–671). -/
theorem inner_pole_shift_cancels_order_eps {μ : ℝ} (hμ : -1 / 4 < μ) (ε ηhat : ℂ) :
    Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ) * (innerPoleShift μ * ε) / ηhat ^ 2 +
      (ε * (Real.pi : ℂ) * (1 + 16 * (μ : ℂ))) /
        (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * ηhat ^ 2) = 0 := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
    (by norm_num))
  have hrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  rw [innerPoleShift_def]; by_cases hη : ηhat = 0
  · simp [hη]
  · field_simp; rw [hrt2_sq, Complex.I_sq]; ring

/-- At `μ = -1 / 16`, the first-order eigenvalue correction vanishes identically (lines 727–729). -/
theorem correctedEigenvalueAbs_at_fourth_order (ε absΛ : ℝ) :
    correctedEigenvalueAbs (-1 / 16) ε absΛ = leadingEigenvalueAbs (-1 / 16) ε absΛ := by
  simp [correctedEigenvalueAbs_def]; norm_num

/-- Taylor expansion deriving `\eqref{eq:result}` from `\eqref{e:remainder1st}` as `ε → 0⁺`. -/
theorem correctedEigenvalueAbs_taylor_exp_isBigO {μ absΛ : ℝ} (hμ : -1 / 4 < μ)
    (hΛ : 0 < absΛ) :
    (fun ε : ℝ ↦ (2 : ℝ) ^ ((5 : ℝ) / 4) * (5 : ℝ) ^ ((1 : ℝ) / 2) * (beta μ) ^ 2 * Real.pi *
      absΛ ^ ((1 : ℝ) / 2) * Real.exp (-((beta μ * Real.pi ^ 2 / ε +
        ε * Real.pi ^ 2 * (1 + 16 * μ) / (24 * (beta μ) ^ 3)) / 2)) /
      ε ^ ((5 : ℝ) / 2) - correctedEigenvalueAbs μ ε absΛ) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ leadingEigenvalueAbs μ ε absΛ * ε ^ 2 := by
  have hb := beta_pos hμ; let c : ℝ := Real.pi ^ 2 * (1 + 16 * μ) / (48 * (beta μ) ^ 3)
  refine Asymptotics.IsBigO.of_bound (c ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (|c| + 1))] with ε hε
  have hcε : |-c * ε| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos hε.1]
    exact (mul_lt_mul' (by linarith) hε.2 hε.1.le (by positivity)).le.trans_eq
      (mul_one_div_cancel (by positivity))
  have hbd := Real.exp_bound hcε (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hbd
  norm_num [Nat.factorial] at hbd; rw [← neg_mul] at hbd
  have hbd' : |Real.exp (-c * ε) - (1 - c * ε)| ≤ c ^ 2 * ε ^ 2 := by
    rw [show 1 - c * ε = 1 + -c * ε by ring]
    exact hbd.trans (by rw [mul_pow, sq_abs, sq_abs]; nlinarith [sq_nonneg (c * ε)])
  have hL_nn : 0 ≤ leadingEigenvalueAbs μ ε absΛ := by
    rw [leadingEigenvalueAbs_def]; have hε0 := hε.1; positivity
  have hdiff : (2 : ℝ) ^ ((5 : ℝ) / 4) * (5 : ℝ) ^ ((1 : ℝ) / 2) * (beta μ) ^ 2 * Real.pi *
      absΛ ^ ((1 : ℝ) / 2) * Real.exp (-((beta μ * Real.pi ^ 2 / ε +
        ε * Real.pi ^ 2 * (1 + 16 * μ) / (24 * (beta μ) ^ 3)) / 2)) /
      ε ^ ((5 : ℝ) / 2) - correctedEigenvalueAbs μ ε absΛ =
      leadingEigenvalueAbs μ ε absΛ * (Real.exp (-c * ε) - (1 - c * ε)) := by
    rw [show Real.exp (-((beta μ * Real.pi ^ 2 / ε +
        ε * Real.pi ^ 2 * (1 + 16 * μ) / (24 * (beta μ) ^ 3)) / 2)) =
        Real.exp (-(beta μ * Real.pi ^ 2 / (2 * ε))) * Real.exp (-c * ε) by
      rw [← Real.exp_add]; congr 1; dsimp [c]; ring,
      correctedEigenvalueAbs_def, leadingEigenvalueAbs_def]; dsimp [c]; ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL_nn,
    abs_of_nonneg (mul_nonneg hL_nn (sq_nonneg ε))]
  exact (mul_le_mul_of_nonneg_left hbd' hL_nn).trans_eq (by ring)

/-- `correctedEigenvalueAbs = leadingEigenvalueAbs` iff `μ = -1 / 16` (`-1/4 < μ`, `0 < ε, |Λ|`). -/
theorem correctedEigenvalueAbs_eq_leading_iff {μ ε absΛ : ℝ} (hμ : -1 / 4 < μ)
    (hε : 0 < ε) (hΛ : 0 < absΛ) :
    correctedEigenvalueAbs μ ε absΛ = leadingEigenvalueAbs μ ε absΛ ↔ μ = -1 / 16 := by
  have hb := beta_pos hμ
  have hL : leadingEigenvalueAbs μ ε absΛ ≠ 0 := by rw [leadingEigenvalueAbs_def]; positivity
  rw [correctedEigenvalueAbs_def]; constructor
  · intro h
    have hmul : leadingEigenvalueAbs μ ε absΛ *
        (ε * Real.pi ^ 2 * (1 + 16 * μ) / (48 * (beta μ) ^ 3)) = 0 := by linarith
    have hnum := (div_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hL)).resolve_right
      (by positivity)
    linarith [(mul_eq_zero.mp hnum).resolve_left (by positivity [Real.pi_pos])]
  · rintro rfl; exact correctedEigenvalueAbs_at_fourth_order ε absΛ

end

end Papers.arxiv_2506_21120
