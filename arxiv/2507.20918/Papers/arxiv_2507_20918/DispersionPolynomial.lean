module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Topology.Algebra.Polynomial

/-!
# Cubic Dispersion Polynomial, Discriminant, Sylvester Resultant, and Root Localization

Formalizes the algebraic dispersion analysis in Section 3 (`\label{firstExistenceTheorem}`) and
the numerical root localizations in Section 4 (`\label{computationSection}`) of Sultan Aitzhan,
Benjamin F. Akers, and David M. Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Dispersion and transversality polynomials**:
  - `flameCubicPoly`, `flameCubicEval`, `flameCubicPoly_eval`, `derivative_flameCubicPoly`,
    `flameTransversalPoly`, `flameTransversalPoly_eq_neg_derivative`.
- **Cubic discriminant**:
  - `cubicDiscriminant`, `cubicDiscriminant_flameCubicPoly`,
    `cubicDiscriminant_flameCubicPoly_neg`, `cubicDiscriminant_paper_typo_ne`.
- **Unique real root and multiplicity one**:
  - `flameCubicEval_neg_of_neg_three_le`, `strictAntiOn_flameCubicEval_Iic`,
    `existsUnique_root_flameCubicEval`, `flameAlpha0`, `flameCubicEval_flameAlpha0`,
    `flameAlpha0_unique`, `flameAlpha0_lt_neg_three`, `neg_four_lt_flameAlpha0`,
    `derivative_flameCubicPoly_eval_flameAlpha0_neg`,
    `rootMultiplicity_flameAlpha0_flameCubicPoly`.
- **Wavenumber separation and lower bound**:
  - `flameCubicEval_ne_zero_of_ne`, `exists_pos_cubic_lower_bound_flameAlpha0`.
- **Sylvester resultant matrix and transversality**:
  - `flameSylvesterMatrix`, `flameSylvesterMatrix_eq_sylvester`, `det_flameSylvesterMatrix`,
    `det_flameSylvesterMatrix_eq_resultant`, `det_flameSylvesterMatrix_pos`,
    `det_flameSylvesterMatrix_paper_typo_ne`, `flameTransversalPoly_eval_flameAlpha0_ne_zero`.
- **Root localizations for `k₀ = 1, 2, 3`**:
  - `flameAlpha0_one_mem_Ioo`, `flameAlpha0_two_mem_Ioo`, `flameAlpha0_three_mem_Ioo`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - `\eqref{3rdDegPol}` and proof of `\label{firstExistenceTheorem}` (lines 288–429):
    - Dispersion polynomial `q(\alpha) = (\alpha - 1) - \alpha^2 (\alpha + 3) k_0^2`:
      `flameCubicPoly`, `flameCubicEval`.
    - Cubic discriminant `\Delta`: `cubicDiscriminant`, `cubicDiscriminant_flameCubicPoly`,
      `cubicDiscriminant_flameCubicPoly_neg`.
    - Unique real root `\alpha_0` of multiplicity one:
      `existsUnique_root_flameCubicEval`, `flameAlpha0`,
      `rootMultiplicity_flameAlpha0_flameCubicPoly`.
    - Nonvanishing for `k_1 \neq k_0`: `flameCubicEval_ne_zero_of_ne`,
      `exists_pos_cubic_lower_bound_flameAlpha0`.
    - Transversality quadratic `p(\alpha)` and Sylvester resultant `\mathrm{res}(p, q)`:
      `flameTransversalPoly`, `flameSylvesterMatrix`, `det_flameSylvesterMatrix`,
      `det_flameSylvesterMatrix_pos`, `flameTransversalPoly_eval_flameAlpha0_ne_zero`.
  - Section 4, Nonlinear Velocity Model (lines 584–609):
    - Root localizations for `k_0 = 1, 2, 3`: `flameAlpha0_one_mem_Ioo`,
      `flameAlpha0_two_mem_Ioo`, `flameAlpha0_three_mem_Ioo`.
-/

public section

namespace Papers.arxiv_2507_20918

open Polynomial

/-! ### 1. Cubic dispersion polynomial and transversal quadratic -/

/-- The cubic dispersion polynomial `(\alpha - 1) - \alpha^2 (\alpha + 3) k_0^2` at integer
wavenumber `k₀`. -/
@[expose]
noncomputable def flameCubicPoly (k₀ : ℕ) : ℝ[X] :=
  (X - 1) - X ^ 2 * (X + 3) * C ((k₀ : ℝ) ^ 2)

/-- Defining formula for `flameCubicPoly`. -/
theorem flameCubicPoly_def (k₀ : ℕ) :
    flameCubicPoly k₀ = (X - 1) - X ^ 2 * (X + 3) * C ((k₀ : ℝ) ^ 2) :=
  rfl

/-- Real evaluation formula `(\alpha - 1) - \alpha^2 (\alpha + 3) k_0^2` for the cubic
dispersion polynomial at wavenumber `k₀` and parameter `α`. -/
@[expose]
def flameCubicEval (k₀ : ℕ) (α : ℝ) : ℝ :=
  (α - 1) - α ^ 2 * (α + 3) * (k₀ : ℝ) ^ 2

/-- Defining formula for `flameCubicEval`. -/
theorem flameCubicEval_def (k₀ : ℕ) (α : ℝ) :
    flameCubicEval k₀ α = (α - 1) - α ^ 2 * (α + 3) * (k₀ : ℝ) ^ 2 :=
  rfl

/-- Evaluating `flameCubicPoly k₀` at `α` agrees with `flameCubicEval k₀ α`. -/
@[simp, grind =]
theorem flameCubicPoly_eval (k₀ : ℕ) (α : ℝ) :
    (flameCubicPoly k₀).eval α = flameCubicEval k₀ α := by
  simp only [flameCubicPoly, flameCubicEval, eval_sub, eval_X, eval_one, eval_mul, eval_pow,
    eval_add, eval_ofNat, eval_C]

/-- Expanded standard form of `flameCubicPoly k₀` as
`-k_0^2 X^3 - 3 k_0^2 X^2 + X - 1`. -/
theorem flameCubicPoly_eq_expanded (k₀ : ℕ) :
    flameCubicPoly k₀ =
      C (-(k₀ : ℝ) ^ 2) * X ^ 3 + C (-3 * (k₀ : ℝ) ^ 2) * X ^ 2 + X - 1 := by
  rw [flameCubicPoly_def]
  simp only [C_neg, C_mul, C_ofNat]
  ring

/-- Explicit formal derivative of `flameCubicPoly k₀`:
`-3 k_0^2 X^2 - 6 k_0^2 X + 1`. -/
theorem derivative_flameCubicPoly (k₀ : ℕ) :
    Polynomial.derivative (flameCubicPoly k₀) =
      C (-3 * (k₀ : ℝ) ^ 2) * X ^ 2 + C (-6 * (k₀ : ℝ) ^ 2) * X + 1 := by
  rw [flameCubicPoly_eq_expanded]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X_pow,
    derivative_X, derivative_one]
  simp only [zero_mul, zero_add, sub_zero, Nat.cast_ofNat, C_neg, C_mul, C_ofNat]
  ring

/-- Evaluation of the formal derivative of `flameCubicPoly k₀` at `α`. -/
@[simp]
theorem derivative_flameCubicPoly_eval (k₀ : ℕ) (α : ℝ) :
    (Polynomial.derivative (flameCubicPoly k₀)).eval α =
      1 - 3 * (k₀ : ℝ) ^ 2 * α * (α + 2) := by
  rw [derivative_flameCubicPoly]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  ring

/-- The transversality quadratic `p(\alpha) = 3 k_0^2 \alpha^2 + 6 k_0^2 \alpha - 1`. -/
@[expose]
noncomputable def flameTransversalPoly (k₀ : ℕ) : ℝ[X] :=
  C (3 * (k₀ : ℝ) ^ 2) * X ^ 2 + C (6 * (k₀ : ℝ) ^ 2) * X - 1

/-- Defining formula for `flameTransversalPoly`. -/
theorem flameTransversalPoly_def (k₀ : ℕ) :
    flameTransversalPoly k₀ = C (3 * (k₀ : ℝ) ^ 2) * X ^ 2 + C (6 * (k₀ : ℝ) ^ 2) * X - 1 :=
  rfl

/-- Evaluation formula for `flameTransversalPoly`. -/
@[simp, grind =]
theorem flameTransversalPoly_eval (k₀ : ℕ) (α : ℝ) :
    (flameTransversalPoly k₀).eval α =
      3 * (k₀ : ℝ) ^ 2 * α ^ 2 + 6 * (k₀ : ℝ) ^ 2 * α - 1 := by
  simp only [flameTransversalPoly, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    eval_one]

/-- The transversality quadratic equals the negated formal derivative of `flameCubicPoly k₀`. -/
theorem flameTransversalPoly_eq_neg_derivative (k₀ : ℕ) :
    flameTransversalPoly k₀ = -Polynomial.derivative (flameCubicPoly k₀) := by
  rw [flameTransversalPoly_def, derivative_flameCubicPoly]
  simp only [C_neg, C_mul, C_ofNat]
  ring

/-- `flameCubicPoly k₀` is nonzero for every `k₀ : ℕ`. -/
theorem flameCubicPoly_ne_zero (k₀ : ℕ) : flameCubicPoly k₀ ≠ 0 := by
  intro h
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval (-3)) h
  simp only [flameCubicPoly_eval, flameCubicEval_def, eval_zero] at hev
  norm_num at hev

/-! ### 2. Cubic discriminant and source discrepancy witness -/

/-- Discriminant `18abcd - 4b^3 d + b^2 c^2 - 4ac^3 - 27a^2 d^2` of a cubic
`a x^3 + b x^2 + c x + d`. -/
@[expose]
def cubicDiscriminant (a b c d : ℝ) : ℝ :=
  18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2

/-- Defining formula for `cubicDiscriminant`. -/
theorem cubicDiscriminant_def (a b c d : ℝ) :
    cubicDiscriminant a b c d =
      18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 :=
  rfl

/-- Exact cubic discriminant of `flameCubicPoly k₀`:
`4 k_0^2 (-27 k_0^4 - 18 k_0^2 + 1)`. -/
theorem cubicDiscriminant_flameCubicPoly (k₀ : ℕ) :
    cubicDiscriminant (-(k₀ : ℝ) ^ 2) (-3 * (k₀ : ℝ) ^ 2) 1 (-1) =
      4 * (k₀ : ℝ) ^ 2 * (-27 * (k₀ : ℝ) ^ 4 - 18 * (k₀ : ℝ) ^ 2 + 1) := by
  rw [cubicDiscriminant_def]
  ring

/-- For every integer `k₀ ≥ 1`, the cubic discriminant of `flameCubicPoly k₀` is strictly
negative. -/
theorem cubicDiscriminant_flameCubicPoly_neg {k₀ : ℕ} (hk : 1 ≤ k₀) :
    cubicDiscriminant (-(k₀ : ℝ) ^ 2) (-3 * (k₀ : ℝ) ^ 2) 1 (-1) < 0 := by
  rw [cubicDiscriminant_flameCubicPoly]
  have hkR : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk
  have hsq : (1 : ℝ) ≤ (k₀ : ℝ) ^ 2 := by nlinarith
  have hq : (1 : ℝ) ≤ (k₀ : ℝ) ^ 4 := by nlinarith
  have hpos : 0 < 4 * (k₀ : ℝ) ^ 2 := by positivity
  have hneg : -27 * (k₀ : ℝ) ^ 4 - 18 * (k₀ : ℝ) ^ 2 + 1 < 0 := by linarith
  exact mul_neg_of_pos_of_neg hpos hneg

/-- Witness at `k₀ = 2` distinguishing the source's simplified discriminant expression
`4 k_0^2 (-18 k_0^2 - 27 k_0 + 1) = -2000` from the exact discriminant value `-8048`. -/
theorem cubicDiscriminant_paper_typo_ne :
    4 * (2 : ℝ) ^ 2 * (-18 * (2 : ℝ) ^ 2 - 27 * 2 + 1) = -2000 ∧
      cubicDiscriminant (-(2 : ℝ) ^ 2) (-3 * (2 : ℝ) ^ 2) 1 (-1) = -8048 ∧
      4 * (2 : ℝ) ^ 2 * (-18 * (2 : ℝ) ^ 2 - 27 * 2 + 1) ≠
        cubicDiscriminant (-(2 : ℝ) ^ 2) (-3 * (2 : ℝ) ^ 2) 1 (-1) := by
  rw [cubicDiscriminant_def]
  norm_num

/-! ### 3. Unique real root and simple-root multiplicity -/

/-- For `k₀ ≥ 1` and `α ≥ -3`, `flameCubicEval k₀ α < 0`. -/
theorem flameCubicEval_neg_of_neg_three_le {k₀ : ℕ} (hk : 1 ≤ k₀) {α : ℝ} (hα : -3 ≤ α) :
    flameCubicEval k₀ α < 0 := by
  rw [flameCubicEval_def]
  have hkR : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk
  have hksq : (1 : ℝ) ≤ (k₀ : ℝ) ^ 2 := by nlinarith
  rcases lt_or_ge α 1 with hlt | hge
  · have hnonneg : 0 ≤ α ^ 2 * (α + 3) * (k₀ : ℝ) ^ 2 := by
      have ha3 : 0 ≤ α + 3 := by linarith
      positivity
    linarith
  · have hsq : (1 : ℝ) ≤ α ^ 2 := by nlinarith
    have ha3 : 0 ≤ α + 3 := by linarith
    have hmul1 : α + 3 ≤ α ^ 2 * (α + 3) := by nlinarith
    have hmul2 : α + 3 ≤ α ^ 2 * (α + 3) * (k₀ : ℝ) ^ 2 := by nlinarith
    linarith

/-- For `k₀ ≥ 1`, `flameCubicEval k₀` is strictly decreasing on `Set.Iic (-3)`. -/
theorem strictAntiOn_flameCubicEval_Iic {k₀ : ℕ} (hk : 1 ≤ k₀) :
    StrictAntiOn (flameCubicEval k₀) (Set.Iic (-3)) := by
  intro α _ β hβ hαβ
  have hkR : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk
  have hksq : (1 : ℝ) ≤ (k₀ : ℝ) ^ 2 := by nlinarith
  have hα_lt : α < -3 := lt_of_lt_of_le hαβ hβ
  have hβ_le : β ≤ -3 := hβ
  have hprod1 : 0 < α * (α + 3) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hprod2 : 0 ≤ β * (β + 3) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hprod3 : 9 < α * β := by nlinarith
  have hsum : 9 < α * (α + 3) + β * (β + 3) + α * β := by linarith
  have hfac : 0 < (α * (α + 3) + β * (β + 3) + α * β) * (k₀ : ℝ) ^ 2 - 1 := by nlinarith
  have hid :
      flameCubicEval k₀ α - flameCubicEval k₀ β =
        (β - α) * ((α * (α + 3) + β * (β + 3) + α * β) * (k₀ : ℝ) ^ 2 - 1) := by
    rw [flameCubicEval_def, flameCubicEval_def]
    ring
  have hdiff : 0 < flameCubicEval k₀ α - flameCubicEval k₀ β := by
    rw [hid]
    exact mul_pos (sub_pos.mpr hαβ) hfac
  linarith

/-- Value of `flameCubicEval k₀` at `-4`. -/
theorem flameCubicEval_neg_four (k₀ : ℕ) :
    flameCubicEval k₀ (-4) = -5 + 16 * (k₀ : ℝ) ^ 2 := by
  rw [flameCubicEval_def]
  ring

/-- Value of `flameCubicEval k₀` at `-3`. -/
theorem flameCubicEval_neg_three (k₀ : ℕ) : flameCubicEval k₀ (-3) = -4 := by
  rw [flameCubicEval_def]
  ring

/-- For each integer `k₀ ≥ 1`, `flameCubicEval k₀` has a unique real root. -/
theorem existsUnique_root_flameCubicEval {k₀ : ℕ} (hk : 1 ≤ k₀) :
    ∃! α : ℝ, flameCubicEval k₀ α = 0 := by
  have hkR : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk
  have hneg4 : 0 < flameCubicEval k₀ (-4) := by
    rw [flameCubicEval_neg_four]
    nlinarith
  have hneg3 : flameCubicEval k₀ (-3) < 0 := by
    rw [flameCubicEval_neg_three]
    norm_num
  have hcont : Continuous (flameCubicEval k₀) := by
    have hfun : flameCubicEval k₀ = fun α ↦ (flameCubicPoly k₀).eval α :=
      funext fun α ↦ (flameCubicPoly_eval k₀ α).symm
    rw [hfun]
    exact (flameCubicPoly k₀).continuous
  have h0 : (0 : ℝ) ∈ Set.Icc (flameCubicEval k₀ (-3)) (flameCubicEval k₀ (-4)) :=
    ⟨hneg3.le, hneg4.le⟩
  obtain ⟨α₀, _, hα₀⟩ :=
    intermediate_value_Icc' (by norm_num : (-4 : ℝ) ≤ -3) hcont.continuousOn h0
  refine ⟨α₀, hα₀, fun β hβ ↦ ?_⟩
  have hα₀_lt : α₀ < -3 := by
    by_contra hge
    push Not at hge
    exact (flameCubicEval_neg_of_neg_three_le hk hge).ne hα₀
  have hβ_lt : β < -3 := by
    by_contra hge
    push Not at hge
    exact (flameCubicEval_neg_of_neg_three_le hk hge).ne hβ
  exact (strictAntiOn_flameCubicEval_Iic hk).injOn hβ_lt.le hα₀_lt.le (hβ.trans hα₀.symm)

/-- The unique real root `\alpha_0` of `flameCubicEval k₀` for `k₀ ≥ 1` (and `0` for `k₀ = 0`). -/
noncomputable def flameAlpha0 (k₀ : ℕ) : ℝ :=
  if hk : 1 ≤ k₀ then (existsUnique_root_flameCubicEval hk).choose else 0

/-- Defining formula for `flameAlpha0`. -/
theorem flameAlpha0_def (k₀ : ℕ) :
    flameAlpha0 k₀ = if hk : 1 ≤ k₀ then (existsUnique_root_flameCubicEval hk).choose else 0 := by
  rfl

/-- At the degenerate index `k₀ = 0`, `flameAlpha0 0 = 0`. -/
@[simp]
theorem flameAlpha0_of_zero : flameAlpha0 0 = 0 := by
  rw [flameAlpha0_def]
  simp

/-- `flameAlpha0 k₀` is a root of `flameCubicEval k₀` whenever `k₀ ≥ 1`. -/
@[simp]
theorem flameCubicEval_flameAlpha0 {k₀ : ℕ} (hk : 1 ≤ k₀) :
    flameCubicEval k₀ (flameAlpha0 k₀) = 0 := by
  rw [flameAlpha0_def]
  split_ifs
  exact (existsUnique_root_flameCubicEval hk).choose_spec.1

/-- Any real root `α` of `flameCubicEval k₀` for `k₀ ≥ 1` equals `flameAlpha0 k₀`. -/
theorem flameAlpha0_unique {k₀ : ℕ} (hk : 1 ≤ k₀) {α : ℝ} (hα : flameCubicEval k₀ α = 0) :
    α = flameAlpha0 k₀ := by
  rw [flameAlpha0_def]
  split_ifs
  exact (existsUnique_root_flameCubicEval hk).choose_spec.2 α hα

/-- For `k₀ ≥ 1`, `flameAlpha0 k₀ < -3`. -/
theorem flameAlpha0_lt_neg_three {k₀ : ℕ} (hk : 1 ≤ k₀) : flameAlpha0 k₀ < -3 := by
  by_contra hge
  push Not at hge
  exact (flameCubicEval_neg_of_neg_three_le hk hge).ne (flameCubicEval_flameAlpha0 hk)

/-- General root-bracketing criterion: if `b ≤ -3`, `flameCubicEval k₀ a > 0`, and
`flameCubicEval k₀ b < 0`, then `flameAlpha0 k₀ ∈ Set.Ioo a b`. -/
theorem flameAlpha0_mem_Ioo_of_pos_of_neg {k₀ : ℕ} (hk : 1 ≤ k₀) {a b : ℝ} (hb : b ≤ -3)
    (ha : 0 < flameCubicEval k₀ a) (hb_neg : flameCubicEval k₀ b < 0) :
    flameAlpha0 k₀ ∈ Set.Ioo a b := by
  have ha_lt : a < -3 := by
    by_contra hge
    push Not at hge
    exact (flameCubicEval_neg_of_neg_three_le hk hge).not_gt ha
  have hα₀_lt : flameAlpha0 k₀ < -3 := flameAlpha0_lt_neg_three hk
  have hanti := strictAntiOn_flameCubicEval_Iic hk
  have hleft : a < flameAlpha0 k₀ := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, flameCubicEval_flameAlpha0 hk] at ha
      exact lt_irrefl 0 ha
    · have := hanti hα₀_lt.le ha_lt.le hlt
      rw [flameCubicEval_flameAlpha0 hk] at this
      linarith
  have hright : flameAlpha0 k₀ < b := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, flameCubicEval_flameAlpha0 hk] at hb_neg
      exact lt_irrefl 0 hb_neg
    · have := hanti hb hα₀_lt.le hlt
      rw [flameCubicEval_flameAlpha0 hk] at this
      linarith
  exact ⟨hleft, hright⟩

/-- For `k₀ ≥ 1`, `-4 < flameAlpha0 k₀`. -/
theorem neg_four_lt_flameAlpha0 {k₀ : ℕ} (hk : 1 ≤ k₀) : -4 < flameAlpha0 k₀ := by
  have hkR : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk
  have hneg4 : 0 < flameCubicEval k₀ (-4) := by
    rw [flameCubicEval_neg_four]
    nlinarith
  have hneg3 : flameCubicEval k₀ (-3) < 0 := by
    rw [flameCubicEval_neg_three]
    norm_num
  exact (flameAlpha0_mem_Ioo_of_pos_of_neg hk le_rfl hneg4 hneg3).1

/-- For `k₀ ≥ 1`, the derivative of `flameCubicPoly k₀` is strictly negative at
`flameAlpha0 k₀`. -/
theorem derivative_flameCubicPoly_eval_flameAlpha0_neg {k₀ : ℕ} (hk : 1 ≤ k₀) :
    (Polynomial.derivative (flameCubicPoly k₀)).eval (flameAlpha0 k₀) < 0 := by
  rw [derivative_flameCubicPoly_eval]
  have hlt : flameAlpha0 k₀ < -3 := flameAlpha0_lt_neg_three hk
  have hkR : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk
  have hksq : (1 : ℝ) ≤ (k₀ : ℝ) ^ 2 := by nlinarith
  have hquad : 3 < flameAlpha0 k₀ * (flameAlpha0 k₀ + 2) := by nlinarith
  nlinarith

/-- For `k₀ ≥ 1`, `flameAlpha0 k₀` is a root of `flameCubicPoly k₀` of multiplicity `1`. -/
theorem rootMultiplicity_flameAlpha0_flameCubicPoly {k₀ : ℕ} (hk : 1 ≤ k₀) :
    (flameCubicPoly k₀).rootMultiplicity (flameAlpha0 k₀) = 1 := by
  have hp0 : flameCubicPoly k₀ ≠ 0 := flameCubicPoly_ne_zero k₀
  have hroot : (flameCubicPoly k₀).IsRoot (flameAlpha0 k₀) := by
    rw [IsRoot.def, flameCubicPoly_eval, flameCubicEval_flameAlpha0 hk]
  have hge : 1 ≤ (flameCubicPoly k₀).rootMultiplicity (flameAlpha0 k₀) :=
    Nat.succ_le_of_lt ((rootMultiplicity_pos hp0).2 hroot)
  have hle : (flameCubicPoly k₀).rootMultiplicity (flameAlpha0 k₀) ≤ 1 := by
    rw [rootMultiplicity_le_iff hp0]
    intro hdvd
    have hdvd1 :
        (X - C (flameAlpha0 k₀)) ^ (2 - 1) ∣ Polynomial.derivative (flameCubicPoly k₀) :=
      pow_sub_one_dvd_derivative_of_pow_dvd hdvd
    norm_num at hdvd1
    have hderiv_root : (Polynomial.derivative (flameCubicPoly k₀)).IsRoot (flameAlpha0 k₀) :=
      dvd_iff_isRoot.mp hdvd1
    exact (derivative_flameCubicPoly_eval_flameAlpha0_neg hk).ne hderiv_root
  exact le_antisymm hle hge

/-! ### 4. Wavenumber monotonicity and inverse lower bound -/

/-- For `k₀ ≥ 1`, `k₁ ≥ 1`, and `k₁ ≠ k₀`, `flameAlpha0 k₀` is not a root of
`flameCubicEval k₁`. -/
theorem flameCubicEval_ne_zero_of_ne {k₀ k₁ : ℕ} (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hne : k₁ ≠ k₀) :
    flameCubicEval k₁ (flameAlpha0 k₀) ≠ 0 := by
  have hα₀ : flameCubicEval k₀ (flameAlpha0 k₀) = 0 := flameCubicEval_flameAlpha0 hk₀
  have hlt : flameAlpha0 k₀ < -3 := flameAlpha0_lt_neg_three hk₀
  have hlead : flameAlpha0 k₀ ^ 2 * (flameAlpha0 k₀ + 3) < 0 := by
    have hsq : 0 < flameAlpha0 k₀ ^ 2 := by nlinarith
    have ha3 : flameAlpha0 k₀ + 3 < 0 := by linarith
    exact mul_neg_of_pos_of_neg hsq ha3
  have hid :
      flameCubicEval k₁ (flameAlpha0 k₀) =
        flameAlpha0 k₀ ^ 2 * (flameAlpha0 k₀ + 3) *
          (((k₀ : ℝ) - k₁) * ((k₀ : ℝ) + k₁)) := by
    have heq :
        flameCubicEval k₁ (flameAlpha0 k₀) =
          flameCubicEval k₁ (flameAlpha0 k₀) - flameCubicEval k₀ (flameAlpha0 k₀) := by
      rw [hα₀, sub_zero]
    rw [heq, flameCubicEval_def, flameCubicEval_def]
    ring
  rw [hid]
  have hsub : (k₀ : ℝ) - k₁ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne.symm)
  have hsum_nat : 0 < k₀ + k₁ := lt_of_lt_of_le (by norm_num) (Nat.add_le_add hk₀ hk₁)
  have hsum : (k₀ : ℝ) + k₁ ≠ 0 := ne_of_gt (by exact_mod_cast hsum_nat)
  exact mul_ne_zero hlead.ne (mul_ne_zero hsub hsum)

/-- Uniform cubic lower bound on `|k * flameCubicEval k.natAbs (flameAlpha0 k₀)|` over nonzero
integer wavenumbers `k` with `k.natAbs ≠ k₀`. -/
theorem exists_pos_cubic_lower_bound_flameAlpha0 {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ c > 0, ∀ k : ℤ, k.natAbs ≠ k₀ → 1 ≤ k.natAbs →
      c * (1 + |(k : ℝ)|) ^ 3 ≤ |(k : ℝ) * flameCubicEval k.natAbs (flameAlpha0 k₀)| := by
  set α₀ := flameAlpha0 k₀
  have hα₀_root : flameCubicEval k₀ α₀ = 0 := flameCubicEval_flameAlpha0 hk₀
  have hlt : α₀ < -3 := flameAlpha0_lt_neg_three hk₀
  set A : ℝ := -(α₀ ^ 2 * (α₀ + 3))
  have hA : 0 < A := by
    have hsq : 0 < α₀ ^ 2 := by nlinarith
    have ha3 : α₀ + 3 < 0 := by linarith
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hsq ha3)
  set c₁ : ℝ := 3 / 32
  set c₂ : ℝ := 1 / (1 + 2 * (k₀ : ℝ)) ^ 3
  have hc₂ : 0 < c₂ := by positivity
  set c : ℝ := A * min c₁ c₂
  have hc : 0 < c := mul_pos hA (lt_min (by norm_num) hc₂)
  refine ⟨c, hc, fun k hk_ne hk_pos ↦ ?_⟩
  set n : ℕ := k.natAbs
  have hn_abs : |(k : ℝ)| = (n : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rfl
  have heval :
      flameCubicEval n α₀ = A * ((n : ℝ) ^ 2 - (k₀ : ℝ) ^ 2) := by
    have heq : flameCubicEval n α₀ = flameCubicEval n α₀ - flameCubicEval k₀ α₀ := by
      rw [hα₀_root, sub_zero]
    rw [heq, flameCubicEval_def, flameCubicEval_def]
    simp only [A]
    ring
  have habs :
      |(k : ℝ) * flameCubicEval n α₀| =
        A * (n : ℝ) * |(n : ℝ) ^ 2 - (k₀ : ℝ) ^ 2| := by
    rw [abs_mul, hn_abs, heval, abs_mul, abs_of_pos hA]
    ring
  rw [habs, hn_abs]
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_pos
  rcases le_or_gt (2 * k₀) n with hlarge | hsmall
  · have h2k : 2 * (k₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlarge
    have hsq_diff : (3 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 - (k₀ : ℝ) ^ 2 := by nlinarith
    have hsq_nonneg : 0 ≤ (n : ℝ) ^ 2 - (k₀ : ℝ) ^ 2 := by nlinarith
    have h1n : (1 + (n : ℝ)) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
      have hle : 1 + (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
      calc
        (1 + (n : ℝ)) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 := by gcongr
        _ = 8 * (n : ℝ) ^ 3 := by ring
    have hc_le : c ≤ A * c₁ := mul_le_mul_of_nonneg_left (min_le_left c₁ c₂) hA.le
    calc
      c * (1 + (n : ℝ)) ^ 3 ≤ A * c₁ * (1 + (n : ℝ)) ^ 3 := by gcongr
      _ ≤ A * c₁ * (8 * (n : ℝ) ^ 3) := by gcongr
      _ = A * (n : ℝ) * ((3 / 4 : ℝ) * (n : ℝ) ^ 2) := by simp only [c₁]; ring
      _ ≤ A * (n : ℝ) * ((n : ℝ) ^ 2 - (k₀ : ℝ) ^ 2) := by gcongr
      _ = A * (n : ℝ) * |(n : ℝ) ^ 2 - (k₀ : ℝ) ^ 2| := by rw [abs_of_nonneg hsq_nonneg]
  · have hnsq_ne : n ^ 2 ≠ k₀ ^ 2 := by
      intro hsq
      exact hk_ne (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq)
    have hdiff_int_ne : (n : ℤ) ^ 2 - (k₀ : ℤ) ^ 2 ≠ 0 := by
      intro h0
      apply hnsq_ne
      exact_mod_cast sub_eq_zero.mp h0
    have hdiff_int_ge : (1 : ℤ) ≤ |(n : ℤ) ^ 2 - (k₀ : ℤ) ^ 2| :=
      Int.one_le_abs hdiff_int_ne
    have hdiff_real_ge : (1 : ℝ) ≤ |(n : ℝ) ^ 2 - (k₀ : ℝ) ^ 2| := by
      exact_mod_cast hdiff_int_ge
    have hn_le_2k : (n : ℝ) ≤ 2 * (k₀ : ℝ) := by exact_mod_cast hsmall.le
    have hcub : (1 + (n : ℝ)) ^ 3 ≤ (1 + 2 * (k₀ : ℝ)) ^ 3 := by gcongr
    have hc2_bound : c₂ * (1 + (n : ℝ)) ^ 3 ≤ 1 := by
      rw [show c₂ * (1 + (n : ℝ)) ^ 3 = (1 + (n : ℝ)) ^ 3 / (1 + 2 * (k₀ : ℝ)) ^ 3 by
        simp only [c₂]; ring]
      exact (div_le_one (by positivity)).mpr hcub
    have hc_le : c ≤ A * c₂ := mul_le_mul_of_nonneg_left (min_le_right c₁ c₂) hA.le
    calc
      c * (1 + (n : ℝ)) ^ 3 ≤ A * c₂ * (1 + (n : ℝ)) ^ 3 := by gcongr
      _ = A * (c₂ * (1 + (n : ℝ)) ^ 3) := by ring
      _ ≤ A * 1 := by gcongr
      _ = A * 1 * 1 := by ring
      _ ≤ A * (n : ℝ) * |(n : ℝ) ^ 2 - (k₀ : ℝ) ^ 2| := by
        gcongr

/-! ### 5. Sylvester resultant matrix and transversality -/

/-- The `5 × 5` Sylvester matrix of `flameCubicPoly k₀` and `flameTransversalPoly k₀`
(with rows ordered by decreasing powers of `α`). -/
noncomputable def flameSylvesterMatrix (k₀ : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let s : ℝ := (k₀ : ℝ) ^ 2
  Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => -s     | ⟨0, _⟩, ⟨1, _⟩ => -3 * s | ⟨0, _⟩, ⟨2, _⟩ => 1
    | ⟨0, _⟩, ⟨3, _⟩ => -1     | ⟨0, _⟩, ⟨4, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 0      | ⟨1, _⟩, ⟨1, _⟩ => -s     | ⟨1, _⟩, ⟨2, _⟩ => -3 * s
    | ⟨1, _⟩, ⟨3, _⟩ => 1      | ⟨1, _⟩, ⟨4, _⟩ => -1
    | ⟨2, _⟩, ⟨0, _⟩ => 3 * s  | ⟨2, _⟩, ⟨1, _⟩ => 6 * s  | ⟨2, _⟩, ⟨2, _⟩ => -1
    | ⟨2, _⟩, ⟨3, _⟩ => 0      | ⟨2, _⟩, ⟨4, _⟩ => 0
    | ⟨3, _⟩, ⟨0, _⟩ => 0      | ⟨3, _⟩, ⟨1, _⟩ => 3 * s  | ⟨3, _⟩, ⟨2, _⟩ => 6 * s
    | ⟨3, _⟩, ⟨3, _⟩ => -1     | ⟨3, _⟩, ⟨4, _⟩ => 0
    | ⟨4, _⟩, ⟨0, _⟩ => 0      | ⟨4, _⟩, ⟨1, _⟩ => 0      | ⟨4, _⟩, ⟨2, _⟩ => 3 * s
    | ⟨4, _⟩, ⟨3, _⟩ => 6 * s  | ⟨4, _⟩, ⟨4, _⟩ => -1

/-- Defining formula for `flameSylvesterMatrix`. -/
theorem flameSylvesterMatrix_def (k₀ : ℕ) :
    flameSylvesterMatrix k₀ =
      let s : ℝ := (k₀ : ℝ) ^ 2
      Matrix.of fun
        | ⟨0, _⟩, ⟨0, _⟩ => -s     | ⟨0, _⟩, ⟨1, _⟩ => -3 * s | ⟨0, _⟩, ⟨2, _⟩ => 1
        | ⟨0, _⟩, ⟨3, _⟩ => -1     | ⟨0, _⟩, ⟨4, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => 0      | ⟨1, _⟩, ⟨1, _⟩ => -s     | ⟨1, _⟩, ⟨2, _⟩ => -3 * s
        | ⟨1, _⟩, ⟨3, _⟩ => 1      | ⟨1, _⟩, ⟨4, _⟩ => -1
        | ⟨2, _⟩, ⟨0, _⟩ => 3 * s  | ⟨2, _⟩, ⟨1, _⟩ => 6 * s  | ⟨2, _⟩, ⟨2, _⟩ => -1
        | ⟨2, _⟩, ⟨3, _⟩ => 0      | ⟨2, _⟩, ⟨4, _⟩ => 0
        | ⟨3, _⟩, ⟨0, _⟩ => 0      | ⟨3, _⟩, ⟨1, _⟩ => 3 * s  | ⟨3, _⟩, ⟨2, _⟩ => 6 * s
        | ⟨3, _⟩, ⟨3, _⟩ => -1     | ⟨3, _⟩, ⟨4, _⟩ => 0
        | ⟨4, _⟩, ⟨0, _⟩ => 0      | ⟨4, _⟩, ⟨1, _⟩ => 0      | ⟨4, _⟩, ⟨2, _⟩ => 3 * s
        | ⟨4, _⟩, ⟨3, _⟩ => 6 * s  | ⟨4, _⟩, ⟨4, _⟩ => -1 := by
  rfl

private lemma coeff_flameCubicPoly (k₀ : ℕ) :
    (flameCubicPoly k₀).coeff 0 = -1 ∧
      (flameCubicPoly k₀).coeff 1 = 1 ∧
      (flameCubicPoly k₀).coeff 2 = -3 * (k₀ : ℝ) ^ 2 ∧
      (flameCubicPoly k₀).coeff 3 = -(k₀ : ℝ) ^ 2 := by
  rw [flameCubicPoly_eq_expanded]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
      norm_num

private lemma coeff_flameTransversalPoly (k₀ : ℕ) :
    (flameTransversalPoly k₀).coeff 0 = -1 ∧
      (flameTransversalPoly k₀).coeff 1 = 6 * (k₀ : ℝ) ^ 2 ∧
      (flameTransversalPoly k₀).coeff 2 = 3 * (k₀ : ℝ) ^ 2 := by
  rw [flameTransversalPoly_def]
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
      norm_num

/-- Identification of `flameSylvesterMatrix k₀` with the reversed-index transpose of
Mathlib's `Polynomial.sylvester (flameCubicPoly k₀) (flameTransversalPoly k₀) 3 2`. -/
theorem flameSylvesterMatrix_eq_sylvester (k₀ : ℕ) :
    flameSylvesterMatrix k₀ =
      ((flameCubicPoly k₀).sylvester (flameTransversalPoly k₀) 3 2).transpose.submatrix
        Fin.revPerm Fin.revPerm := by
  obtain ⟨hq0, hq1, hq2, hq3⟩ := coeff_flameCubicPoly k₀
  obtain ⟨hp0, hp1, hp2⟩ := coeff_flameTransversalPoly k₀
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flameSylvesterMatrix_def, Polynomial.sylvester, Fin.addCases, Function.swap,
      hq0, hq1, hq2, hq3, hp0, hp1, hp2]

private lemma det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 *
          (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
            A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
            A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
        A 0 1 *
          (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
            A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
            A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
        A 0 2 *
          (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
            A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
            A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
        A 0 3 *
          (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
            A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
            A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num
  ring

private lemma det_fin_five_of_col_zero (A : Matrix (Fin 5) (Fin 5) ℝ)
    (h1 : A 1 0 = 0) (h3 : A 3 0 = 0) (h4 : A 4 0 = 0) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ Fin.succ).det +
        A 2 0 * (A.submatrix (Fin.succAbove 2) Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  simp [h1, h3, h4]

private lemma fin4_succAbove_two :
    Fin.succAbove (2 : Fin 5) 0 = 0 ∧
      Fin.succAbove (2 : Fin 5) 1 = 1 ∧
      Fin.succAbove (2 : Fin 5) 2 = 3 ∧
      Fin.succAbove (2 : Fin 5) 3 = 4 := by
  decide

private lemma fin4_succ :
    Fin.succ (0 : Fin 4) = 1 ∧
      Fin.succ (1 : Fin 4) = 2 ∧
      Fin.succ (2 : Fin 4) = 3 ∧
      Fin.succ (3 : Fin 4) = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit determinant of the `5 × 5` Sylvester matrix `flameSylvesterMatrix k₀`:
`4 k_0^4 (27 k_0^4 + 18 k_0^2 - 1)`. -/
theorem det_flameSylvesterMatrix (k₀ : ℕ) :
    (flameSylvesterMatrix k₀).det =
      4 * (k₀ : ℝ) ^ 4 * (27 * (k₀ : ℝ) ^ 4 + 18 * (k₀ : ℝ) ^ 2 - 1) := by
  rw [det_fin_five_of_col_zero (flameSylvesterMatrix k₀) rfl rfl rfl, det_fin_four, det_fin_four]
  simp only [Matrix.submatrix_apply, fin4_succAbove_two.1, fin4_succAbove_two.2.1,
    fin4_succAbove_two.2.2.1, fin4_succAbove_two.2.2.2, fin4_succ.1, fin4_succ.2.1,
    fin4_succ.2.2.1, fin4_succ.2.2.2]
  dsimp [flameSylvesterMatrix]
  ring

/-- The determinant of `flameSylvesterMatrix k₀` equals the polynomial resultant
`Polynomial.resultant (flameCubicPoly k₀) (flameTransversalPoly k₀) 3 2`. -/
theorem det_flameSylvesterMatrix_eq_resultant (k₀ : ℕ) :
    (flameSylvesterMatrix k₀).det =
      (flameCubicPoly k₀).resultant (flameTransversalPoly k₀) 3 2 := by
  rw [flameSylvesterMatrix_eq_sylvester, Matrix.det_submatrix_equiv_self, Matrix.det_transpose,
    Polynomial.resultant]

/-- For every integer `k₀ ≥ 1`, both `(flameSylvesterMatrix k₀).det` and the polynomial resultant
`Polynomial.resultant (flameCubicPoly k₀) (flameTransversalPoly k₀) 3 2` are strictly positive. -/
theorem det_flameSylvesterMatrix_pos {k₀ : ℕ} (hk : 1 ≤ k₀) :
    0 < (flameSylvesterMatrix k₀).det ∧
      0 < (flameCubicPoly k₀).resultant (flameTransversalPoly k₀) 3 2 := by
  have hdet : 0 < (flameSylvesterMatrix k₀).det := by
    rw [det_flameSylvesterMatrix]
    have hkR : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk
    have hsq : (1 : ℝ) ≤ (k₀ : ℝ) ^ 2 := by nlinarith
    have hq : (1 : ℝ) ≤ (k₀ : ℝ) ^ 4 := by nlinarith
    have h1 : 0 < 4 * (k₀ : ℝ) ^ 4 := by positivity
    have h2 : 0 < 27 * (k₀ : ℝ) ^ 4 + 18 * (k₀ : ℝ) ^ 2 - 1 := by linarith
    exact mul_pos h1 h2
  exact ⟨hdet, det_flameSylvesterMatrix_eq_resultant k₀ ▸ hdet⟩

/-- Witness at `k₀ = 2` distinguishing the source's simplified resultant expression
`4 k_0^2 (27 k_0^4 + 18 k_0^2 - 1) = 8048` from the exact determinant `32192`. -/
theorem det_flameSylvesterMatrix_paper_typo_ne :
    4 * (2 : ℝ) ^ 2 * (27 * (2 : ℝ) ^ 4 + 18 * (2 : ℝ) ^ 2 - 1) = 8048 ∧
      (flameSylvesterMatrix 2).det = 32192 ∧
      4 * (2 : ℝ) ^ 2 * (27 * (2 : ℝ) ^ 4 + 18 * (2 : ℝ) ^ 2 - 1) ≠
        (flameSylvesterMatrix 2).det := by
  rw [det_flameSylvesterMatrix]
  norm_num

private lemma flameSylvesterMatrix_mulVec_pow (k₀ : ℕ) (α : ℝ) :
    (flameSylvesterMatrix k₀).mulVec
        (fun
          | ⟨0, _⟩ => α ^ 4 | ⟨1, _⟩ => α ^ 3 | ⟨2, _⟩ => α ^ 2
          | ⟨3, _⟩ => α     | ⟨4, _⟩ => 1) =
      fun
        | ⟨0, _⟩ => α * flameCubicEval k₀ α
        | ⟨1, _⟩ => flameCubicEval k₀ α
        | ⟨2, _⟩ => α ^ 2 * (flameTransversalPoly k₀).eval α
        | ⟨3, _⟩ => α * (flameTransversalPoly k₀).eval α
        | ⟨4, _⟩ => (flameTransversalPoly k₀).eval α := by
  ext i
  fin_cases i <;>
    simp only [flameSylvesterMatrix_def, flameCubicEval_def, flameTransversalPoly_eval,
      Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply] <;>
    ring

/-- Transversality nonvanishing: for every `k₀ ≥ 1`,
`(flameTransversalPoly k₀).eval (flameAlpha0 k₀) ≠ 0`. -/
theorem flameTransversalPoly_eval_flameAlpha0_ne_zero {k₀ : ℕ} (hk : 1 ≤ k₀) :
    (flameTransversalPoly k₀).eval (flameAlpha0 k₀) ≠ 0 := by
  intro hp
  let v : Fin 5 → ℝ := fun
    | ⟨0, _⟩ => flameAlpha0 k₀ ^ 4
    | ⟨1, _⟩ => flameAlpha0 k₀ ^ 3
    | ⟨2, _⟩ => flameAlpha0 k₀ ^ 2
    | ⟨3, _⟩ => flameAlpha0 k₀
    | ⟨4, _⟩ => 1
  have hv_ne : v ≠ 0 := by
    intro h0
    have h4 : v 4 = 0 := congrFun h0 4
    simp only [v] at h4
    norm_num at h4
  have hmul : (flameSylvesterMatrix k₀).mulVec v = 0 := by
    rw [flameSylvesterMatrix_mulVec_pow]
    ext i
    fin_cases i <;> simp [flameCubicEval_flameAlpha0 hk, hp]
  have hdet0 : (flameSylvesterMatrix k₀).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩
  exact (det_flameSylvesterMatrix_pos hk).1.ne' hdet0

/-! ### 6. Root localizations for `k₀ = 1, 2, 3` -/

/-- Localization of `\alpha_0` for `k₀ = 1`: `flameAlpha0 1 ∈ (-3.384, -3.382)`. -/
theorem flameAlpha0_one_mem_Ioo : flameAlpha0 1 ∈ Set.Ioo (-3.384 : ℝ) (-3.382) := by
  refine flameAlpha0_mem_Ioo_of_pos_of_neg (by norm_num) (by norm_num) ?_ ?_
  · rw [flameCubicEval_def]; norm_num
  · rw [flameCubicEval_def]; norm_num

/-- Localization of `\alpha_0` for `k₀ = 2`: `flameAlpha0 2 ∈ (-3.107, -3.106)`. -/
theorem flameAlpha0_two_mem_Ioo : flameAlpha0 2 ∈ Set.Ioo (-3.107 : ℝ) (-3.106) := by
  refine flameAlpha0_mem_Ioo_of_pos_of_neg (by norm_num) (by norm_num) ?_ ?_
  · rw [flameCubicEval_def]; norm_num
  · rw [flameCubicEval_def]; norm_num

/-- Localization of `\alpha_0` for `k₀ = 3`: `flameAlpha0 3 ∈ (-3.049, -3.048)`. -/
theorem flameAlpha0_three_mem_Ioo : flameAlpha0 3 ∈ Set.Ioo (-3.049 : ℝ) (-3.048) := by
  refine flameAlpha0_mem_Ioo_of_pos_of_neg (by norm_num) (by norm_num) ?_ ?_
  · rw [flameCubicEval_def]; norm_num
  · rw [flameCubicEval_def]; norm_num

end Papers.arxiv_2507_20918
