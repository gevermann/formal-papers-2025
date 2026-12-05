module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Chico-Vázquez and I. M. Griffiths,
   "A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
   risk", arXiv:2507.02992 (v1), https://arxiv.org/abs/2507.02992v1. Original paper copyright (c)
   2025 J. Chico-Vázquez, I. M. Griffiths, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section
   5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02992.SimpleBreakaway
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crash-Adjusted Simple Breakaway Objective, Depressed Cubic, and Global Optimality

This module formalizes under standard Lean axioms the crash-adjusted objective, depressed cubic
stationary condition, critical risk threshold `β*`, and unique global minimizer existence
(§4.1–§4.2, Appendix B) of J. Chico-Vázquez and I. M. Griffiths, *A mathematical model for optimal
breakaways in cycling: balancing energy expenditure and crash risk* (`arXiv:2507.02992v1`):

1. **Simple-breakaway objective, `η`-maps, and derivative discrepancy**: `simpleAttackObjective`,
   `posOfEta`, `powerOfEta`, round-trip `η`-identities, and the Appendix B derivative formula
   discrepancy (`paperAppendixDeltaTDeriv`, `appendix_deltaT_deriv_discrepancy`).
2. **Depressed cubic and strict convexity**: `depressedCubicLHS`, exact derivative identity
   `hasDerivAt_simpleAttackObjective`, strict antitonicity in `η` on `[0, C_{d,i}^{-1/2}]`, and
   strict convexity of `simpleAttackObjective` on `[x_a^{min}, 1]`.
3. **Critical risk `β*` and global optimality**: `criticalRisk ∈ (0, 1)`, exact boundary sign
   transition at `η = C_{d,1}^{-1/2}`, existence and uniqueness of `optimalEta`, `optimalAttackPos`,
   and global minimizer existence and uniqueness (`isMinOn_optimalAttackPos`,
   `eq_optimalAttackPos_of_isMinOn`).

## Main declarations

* `Papers.arxiv_2507_02992.simpleAttackObjective`, `Papers.arxiv_2507_02992.posOfEta`,
  `Papers.arxiv_2507_02992.powerOfEta`, `Papers.arxiv_2507_02992.paperAppendixDeltaTDeriv`,
  `Papers.arxiv_2507_02992.appendix_deltaT_deriv_discrepancy` — crash-adjusted objective, inverse
  `η`-parametrization, and derivative formula discrepancy.
* `Papers.arxiv_2507_02992.depressedCubicLHS`, `Papers.arxiv_2507_02992.criticalRisk`,
  `Papers.arxiv_2507_02992.optimalEta`, `Papers.arxiv_2507_02992.optimalAttackPos`,
  `Papers.arxiv_2507_02992.isMinOn_optimalAttackPos`,
  `Papers.arxiv_2507_02992.eq_optimalAttackPos_of_isMinOn` — depressed cubic, critical risk, and
  unique global optimality.

## Source correspondence

* `cycling_project.tex`, §4.1–§4.2 (lines 389–458, 506–509): `simpleAttackObjective` (eq. (24)),
  `depressedCubicLHS` (eq. (25)), `etaOfPos` (eq. (26)), `posOfEta` (eq. (27)), `powerOfEta`
  (eq. (28)), `optimalAttackPos` and `isMinOn_optimalAttackPos` (eq. (29)), and `criticalRisk`
  (eq. (31)).
* `cycling_project.tex`, Appendix B (lines 783–825): `depressedCubicLHS_boundary_iff`
  (eqs. (42)–(43), (47)–(48)), `paperAppendixDeltaTDeriv` (eq. (44)), and
  `appendix_deltaT_deriv_discrepancy` (eqs. (44)–(45), lines 807, 811).

## Formalization Notes

4. **Derivative of `Δt(x_a)` in Appendix B (`cycling_project.tex`, Appendix B, eqs. (44)–(45),
   lines 807 & 811)**: eq. (44) omits `x_a` multiplying `C_{d,i}` in `E* - C_{d,i} x_a` and prints
   `+1` for `-1` (`paperAppendixDeltaTDeriv`), while eq. (45) writes `∂P/∂x_a` for `∂Δt/∂x_a` at
   `x_a^{min}`. Theorems `hasDerivAt_deltaTByPos`, `hasDerivAt_deltaTByPos_minAttackPos`, and
   `appendix_deltaT_deriv_discrepancy` verify the exact derivative of eq. (23) and the discrepancy.
-/

public section

namespace Papers.arxiv_2507_02992

/-! ### Crash-Adjusted Objective, `η`-Parametrization, and Derivative Discrepancy -/

/-- Simple-breakaway risk-weighted objective function `M(x_a) = -β Δt(x_a) + (1 - β) P(x_a)`. -/
noncomputable def simpleAttackObjective (β cSolo cLurk eBudget pCrash : ℝ)
    (N : ℕ) (ω : ℝ) (i : ℕ) (x_a : ℝ) : ℝ :=
  -β * deltaTByPos cSolo cLurk eBudget x_a + (1 - β) * simpleAttackCrashProb pCrash N ω i x_a

/-- Definitional unfolding of `simpleAttackObjective`. -/
theorem simpleAttackObjective_def (β cSolo cLurk eBudget pCrash : ℝ)
    (N : ℕ) (ω : ℝ) (i : ℕ) (x_a : ℝ) :
    simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i x_a =
      -β * deltaTByPos cSolo cLurk eBudget x_a +
        (1 - β) * simpleAttackCrashProb pCrash N ω i x_a := by rfl

/-- `simpleAttackObjective` specializes `breakawayObjective`. -/
theorem simpleAttackObjective_eq_breakawayObjective (β cSolo cLurk eBudget pCrash : ℝ)
    (N : ℕ) (ω : ℝ) (i : ℕ) (x_a : ℝ) :
    simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i x_a =
      breakawayObjective β (deltaTByPos cSolo cLurk eBudget x_a)
        (simpleAttackCrashProb pCrash N ω i x_a) := by
  rw [simpleAttackObjective, breakawayObjective_def]

/-- Inverse position map `x_a(η) = (1 - E* η^2) / (1 - C_{d,i} η^2)`. -/
noncomputable def posOfEta (cLurk eBudget η : ℝ) : ℝ :=
  (1 - eBudget * η ^ 2) / (1 - cLurk * η ^ 2)

/-- Definitional unfolding of `posOfEta`. -/
theorem posOfEta_def (cLurk eBudget η : ℝ) :
    posOfEta cLurk eBudget η = (1 - eBudget * η ^ 2) / (1 - cLurk * η ^ 2) := by rfl

/-- Optimal attack power `P_a^†(η) = 1 / (C_{d,1}^{1/2} η^3)` (independent of `E*`). -/
noncomputable def powerOfEta (cSolo η : ℝ) : ℝ := 1 / (cSolo ^ ((1 : ℝ) / 2) * η ^ 3)

/-- Definitional unfolding of `powerOfEta`. -/
theorem powerOfEta_def (cSolo η : ℝ) :
    powerOfEta cSolo η = 1 / (cSolo ^ ((1 : ℝ) / 2) * η ^ 3) := by rfl

/-- `posOfEta` at `etaOfPos` recovers `x_a` when `C_{d,i} < E*`, `x_a ≤ 1`, and
`C_{d,i} x_a < E*`. -/
theorem posOfEta_etaOfPos {cLurk eBudget x_a : ℝ} (he : cLurk < eBudget)
    (hE : cLurk * x_a < eBudget) (hx : x_a ≤ 1) :
    posOfEta cLurk eBudget (etaOfPos cLurk eBudget x_a) = x_a := by
  have hEm : 0 < eBudget - cLurk * x_a := sub_pos.mpr hE
  rw [posOfEta, etaOfPos_sq hE hx,
    show 1 - eBudget * ((1 - x_a) / (eBudget - cLurk * x_a)) =
      x_a * (eBudget - cLurk) / (eBudget - cLurk * x_a) by
      rw [eq_div_iff hEm.ne', sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hEm.ne']; ring,
    show 1 - cLurk * ((1 - x_a) / (eBudget - cLurk * x_a)) =
      (eBudget - cLurk) / (eBudget - cLurk * x_a) by
      rw [eq_div_iff hEm.ne', sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hEm.ne']; ring,
    div_div_div_cancel_right₀ hEm.ne', mul_div_cancel_right₀ x_a (sub_pos.mpr he).ne']

/-- `etaOfPos` at `posOfEta` recovers `η` when `0 ≤ η`, `C_{d,i} < E*`, and `C_{d,i} η^2 < 1`. -/
theorem etaOfPos_posOfEta {cLurk eBudget η : ℝ} (hη : 0 ≤ η) (he : cLurk < eBudget)
    (hdom : cLurk * η ^ 2 < 1) :
    etaOfPos cLurk eBudget (posOfEta cLurk eBudget η) = η := by
  have hden : 0 < 1 - cLurk * η ^ 2 := sub_pos.mpr hdom
  rw [etaOfPos_def, show (1 - posOfEta cLurk eBudget η) /
      (eBudget - cLurk * posOfEta cLurk eBudget η) = η ^ 2 by
    rw [show 1 - posOfEta cLurk eBudget η = (eBudget - cLurk) * η ^ 2 / (1 - cLurk * η ^ 2) by
        rw [posOfEta, eq_div_iff hden.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']; ring,
      show eBudget - cLurk * posOfEta cLurk eBudget η = (eBudget - cLurk) / (1 - cLurk * η ^ 2) by
        rw [posOfEta, eq_div_iff hden.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hden.ne']; ring,
      div_div_div_cancel_right₀ hden.ne', mul_div_cancel_left₀ _ (sub_pos.mpr he).ne'],
    ← Real.rpow_natCast, ← Real.rpow_mul hη]; norm_num

/-- `requiredAttackPower` agrees with `powerOfEta` via `etaOfPos`. -/
theorem requiredAttackPower_eq_powerOfEta {cSolo : ℝ} (cLurk eBudget : ℝ) {x_a : ℝ}
    (hc0 : 0 < cSolo) (hE : cLurk * x_a < eBudget) (hx : x_a < 1) :
    requiredAttackPower cSolo cLurk eBudget x_a =
      powerOfEta cSolo (etaOfPos cLurk eBudget x_a) := by
  have h1x : 0 < 1 - x_a := sub_pos.mpr hx
  have hEm : 0 < eBudget - cLurk * x_a := sub_pos.mpr hE
  rw [requiredAttackPower_def, powerOfEta,
    show etaOfPos cLurk eBudget x_a ^ 3 =
      (((eBudget - cLurk * x_a) / (1 - x_a)) ^ ((3 : ℝ) / 2))⁻¹ by
      rw [etaOfPos_def, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos h1x hEm).le,
        ← inv_div (eBudget - cLurk * x_a) (1 - x_a), Real.inv_rpow (div_pos hEm h1x).le]; norm_num,
    show (eBudget - cLurk * x_a) / (cSolo ^ ((1 : ℝ) / 3) * (1 - x_a)) =
      ((eBudget - cLurk * x_a) / (1 - x_a)) / cSolo ^ ((1 : ℝ) / 3) by
      rw [div_div, mul_comm (1 - x_a)],
    Real.div_rpow (div_pos hEm h1x).le (Real.rpow_pos_of_pos hc0 _).le,
    show (cSolo ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = cSolo ^ ((1 : ℝ) / 2) by
      rw [← Real.rpow_mul hc0.le]; norm_num]
  field_simp [(Real.rpow_pos_of_pos hc0 _).ne', (Real.rpow_pos_of_pos (div_pos hEm h1x) _).ne']

/-- Printed formula for `∂Δt / ∂x_a` featuring `+1` instead of `-1` and omitting `x_a` in the
denominator `E* - C_{d,i}`. -/
noncomputable def paperAppendixDeltaTDeriv (cSolo cLurk eBudget x_a : ℝ) : ℝ :=
  1 + (3 / 2) * ((1 - x_a) / (eBudget - cLurk)) ^ ((1 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) -
    (cLurk * cSolo ^ ((1 : ℝ) / 2) / 2) * ((1 - x_a) / (eBudget - cLurk)) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `paperAppendixDeltaTDeriv`. -/
theorem paperAppendixDeltaTDeriv_def (cSolo cLurk eBudget x_a : ℝ) :
    paperAppendixDeltaTDeriv cSolo cLurk eBudget x_a =
      1 + (3 / 2) * ((1 - x_a) / (eBudget - cLurk)) ^ ((1 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) -
        (cLurk * cSolo ^ ((1 : ℝ) / 2) / 2) *
          ((1 - x_a) / (eBudget - cLurk)) ^ ((3 : ℝ) / 2) := by rfl

private lemma rpow_three_halves_opt {u : ℝ} (hu : 0 < u) :
    u ^ ((3 : ℝ) / 2) = u * u ^ ((1 : ℝ) / 2) := by
  conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
  rw [Real.rpow_add hu, Real.rpow_one]

/-- Concrete discrepancy witness on `C_{d,1} = 1.43`, `C_{d,i} = 0.46`, `E* = 1.2` at
`x_a = x_a^{min}`: `paperAppendixDeltaTDeriv` differs from `(1 / 2) (1 - C_{d,i} / C_{d,1})`. -/
theorem appendix_deltaT_deriv_discrepancy :
    paperAppendixDeltaTDeriv (143 / 100) (46 / 100) (6 / 5)
        (minAttackPos (143 / 100) (46 / 100) (6 / 5)) ≠
      (1 / 2) * (1 - (46 / 100 : ℝ) / (143 / 100)) := by
  have hx : minAttackPos (143 / 100) (46 / 100) (6 / 5) = 23 / 97 := by
    rw [minAttackPos_eq_of_le (by norm_num) (by norm_num)]; norm_num
  have hgt : 1 < paperAppendixDeltaTDeriv (143 / 100) (46 / 100) (6 / 5)
      (minAttackPos (143 / 100) (46 / 100) (6 / 5)) := by
    rw [paperAppendixDeltaTDeriv, hx,
      show (1 - (23 / 97 : ℝ)) / (6 / 5 - 46 / 100) = 100 / 97 by norm_num,
      rpow_three_halves_opt (by norm_num : (0 : ℝ) < 100 / 97),
      show 1 + (3 / 2) * (100 / 97 : ℝ) ^ ((1 : ℝ) / 2) * (143 / 100 : ℝ) ^ ((1 : ℝ) / 2) -
        ((46 / 100 : ℝ) * (143 / 100 : ℝ) ^ ((1 : ℝ) / 2) / 2) *
          ((100 / 97 : ℝ) * (100 / 97 : ℝ) ^ ((1 : ℝ) / 2)) =
        1 + (245 / 194 : ℝ) *
          ((100 / 97 : ℝ) ^ ((1 : ℝ) / 2) * (143 / 100 : ℝ) ^ ((1 : ℝ) / 2)) by ring]
    linarith [mul_pos (by norm_num : (0 : ℝ) < 245 / 194)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 100 / 97) ((1 : ℝ) / 2))
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 143 / 100) ((1 : ℝ) / 2)))]
  linarith [show (1 / 2 : ℝ) * (1 - (46 / 100 : ℝ) / (143 / 100)) < 1 by norm_num]

/-! ### Depressed Cubic, Strict Convexity, Critical Risk `β*`, and Global Optimality -/

/-- Left-hand side of the depressed cubic stationary condition
`(1 - β) (N H(i; ω) - 1) (P(C) / N) + β + β C_{d,1}^{1/2} ((C_{d,i} / 2) η^3 - (3 / 2) η)`. -/
noncomputable def depressedCubicLHS (β cSolo cLurk pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ)
    (η : ℝ) : ℝ :=
  (1 - β) * ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ)) + β +
    β * cSolo ^ ((1 : ℝ) / 2) * (cLurk / 2 * η ^ 3 - 3 / 2 * η)

/-- Definitional unfolding of `depressedCubicLHS`. -/
theorem depressedCubicLHS_def (β cSolo cLurk pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) (η : ℝ) :
    depressedCubicLHS β cSolo cLurk pCrash N ω i η =
      (1 - β) * ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ)) + β +
        β * cSolo ^ ((1 : ℝ) / 2) * (cLurk / 2 * η ^ 3 - 3 / 2 * η) := by rfl

/-- Exact derivative of `simpleAttackObjective` for `1 ≤ N`, `x_a < 1`, and
`C_{d,i} x_a < E*`. -/
theorem hasDerivAt_simpleAttackObjective (β : ℝ) {cSolo cLurk eBudget pCrash : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (ω : ℝ) (i : ℕ) {x_a : ℝ}
    (hE : cLurk * x_a < eBudget) (hx : x_a < 1) :
    HasDerivAt (simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i)
      (depressedCubicLHS β cSolo cLurk pCrash N ω i (etaOfPos cLurk eBudget x_a)) x_a := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i =
      fun x ↦ breakawayObjective β (deltaTByPos cSolo cLurk eBudget x)
        (simpleAttackCrashProb pCrash N ω i x) from
    funext fun x ↦ simpleAttackObjective_eq_breakawayObjective _ _ _ _ _ _ _ _ x]
  convert hasDerivAt_breakawayObjective β (hasDerivAt_deltaTByPos cSolo hE hx)
    (hasDerivAt_simpleAttackCrashProb pCrash N ω i x_a) using 1
  rw [depressedCubicLHS, show (N : ℝ) * condCrashProb N ω i - 1 =
    (1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1 by
    rw [condCrashProb_def, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]]; ring

private lemma continuousOn_simpleAttackObjective (β cSolo cLurk eBudget pCrash : ℝ)
    (N : ℕ) (ω : ℝ) (i : ℕ) {a b : ℝ} (hcL : 0 < cLurk) (he : cLurk < eBudget) (hb : b ≤ 1) :
    ContinuousOn (simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i) (Set.Icc a b) :=
  (continuousOn_const.fun_mul (continuousOn_deltaTByPos hcL he hb)).fun_add
    (continuousOn_const.fun_mul <| Continuous.continuousOn <| continuous_iff_continuousAt.mpr
      fun x ↦ (hasDerivAt_simpleAttackCrashProb pCrash N ω i x).continuousAt)

private lemma cInvSqrt_sq {c : ℝ} (hc : 0 < c) : (c ^ (-(1 : ℝ) / 2)) ^ 2 = c⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num [Real.rpow_neg_one]

/-- When `0 < C_{d,i} < C_{d,1}` and `0 ≤ η < C_{d,1}^{-1/2}`, `C_{d,i} η^2 < 1`. -/
theorem cLurk_mul_sq_lt_one {cSolo cLurk η : ℝ} (hcL : 0 < cLurk) (hc : cLurk < cSolo)
    (hη0 : 0 ≤ η) (hη1 : η < cSolo ^ (-(1 : ℝ) / 2)) : cLurk * η ^ 2 < 1 := by
  have h2 : η ^ 2 < (cLurk ^ (-(1 : ℝ) / 2)) ^ 2 := by
    nlinarith [Real.rpow_lt_rpow_of_neg hcL hc (by norm_num : (-(1 : ℝ) / 2) < 0)]
  rw [cInvSqrt_sq hcL] at h2
  have h3 := mul_lt_mul_of_pos_left h2 hcL; rwa [mul_inv_cancel₀ hcL.ne'] at h3

/-- Auxiliary `β`-free cubic polynomial `1 + C_{d,1}^{1/2} ((C_{d,i}/2) η^3 - (3/2) η)` appearing
in `depressedCubicLHS`. -/
noncomputable def etaDerivPoly (cSolo cLurk η : ℝ) : ℝ :=
  1 + cSolo ^ ((1 : ℝ) / 2) * (cLurk / 2 * η ^ 3 - 3 / 2 * η)

/-- Definitional unfolding of `etaDerivPoly`. -/
theorem etaDerivPoly_def (cSolo cLurk η : ℝ) :
    etaDerivPoly cSolo cLurk η =
      1 + cSolo ^ ((1 : ℝ) / 2) * (cLurk / 2 * η ^ 3 - 3 / 2 * η) := by rfl

/-- Decomposition of `depressedCubicLHS` into crash-slope and `etaDerivPoly` terms. -/
theorem depressedCubicLHS_eq_etaDerivPoly (β cSolo cLurk pCrash : ℝ) (N : ℕ) (ω : ℝ)
    (i : ℕ) (η : ℝ) :
    depressedCubicLHS β cSolo cLurk pCrash N ω i η =
      (1 - β) * ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ)) +
        β * etaDerivPoly cSolo cLurk η := by rw [depressedCubicLHS, etaDerivPoly]; ring

/-- Strict decrease of `etaDerivPoly` on `[0, C_{d,i}^{-1/2}]` for `0 < C_{d,1}` and
`0 < C_{d,i}`. -/
theorem etaDerivPoly_strictAntiOn {cSolo cLurk : ℝ} (hc0 : 0 < cSolo) (hcL : 0 < cLurk) :
    StrictAntiOn (etaDerivPoly cSolo cLurk) (Set.Icc 0 (cLurk ^ (-(1 : ℝ) / 2))) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have hbound : η₁ ^ 2 + η₁ * η₂ + η₂ ^ 2 < 3 / cLurk := by
    have hsum : η₁ ^ 2 + η₁ * η₂ + η₂ ^ 2 < 3 * (cLurk ^ (-(1 : ℝ) / 2)) ^ 2 := by
      nlinarith [hη₁.1, hη₂.1, hη₂.2, hlt]
    rwa [cInvSqrt_sq hcL, ← div_eq_mul_inv] at hsum
  have hneg : cLurk * (η₁ ^ 2 + η₁ * η₂ + η₂ ^ 2) - 3 < 0 := by
    have h1 := mul_lt_mul_of_pos_left hbound hcL; rw [mul_div_cancel₀ _ hcL.ne'] at h1; linarith
  have hdiff_neg : (cLurk / 2 * η₂ ^ 3 - 3 / 2 * η₂) - (cLurk / 2 * η₁ ^ 3 - 3 / 2 * η₁) < 0 := by
    rw [show (cLurk / 2 * η₂ ^ 3 - 3 / 2 * η₂) - (cLurk / 2 * η₁ ^ 3 - 3 / 2 * η₁) =
        (η₂ - η₁) * (cLurk * (η₁ ^ 2 + η₁ * η₂ + η₂ ^ 2) - 3) / 2 by ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hneg) (by norm_num)
  dsimp only [etaDerivPoly]; nlinarith [Real.rpow_pos_of_pos hc0 ((1 : ℝ) / 2)]

/-- For `0 < β`, `depressedCubicLHS` is strictly decreasing in `η` on `[0, C_{d,i}^{-1/2}]`. -/
theorem depressedCubicLHS_strictAntiOn {β cSolo cLurk : ℝ} (pCrash : ℝ) (hβ : 0 < β)
    (hc0 : 0 < cSolo) (hcL : 0 < cLurk) (N : ℕ) (ω : ℝ) (i : ℕ) :
    StrictAntiOn (depressedCubicLHS β cSolo cLurk pCrash N ω i)
      (Set.Icc 0 (cLurk ^ (-(1 : ℝ) / 2))) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  rw [depressedCubicLHS_eq_etaDerivPoly, depressedCubicLHS_eq_etaDerivPoly]
  nlinarith [etaDerivPoly_strictAntiOn hc0 hcL hη₁ hη₂ hlt]

private lemma etaOfPos_mem_Icc_of_ge_min {cSolo cLurk eBudget x : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (he : cLurk < eBudget)
    (hx : x ∈ Set.Icc (minAttackPos cSolo cLurk eBudget) 1) :
    etaOfPos cLurk eBudget x ∈ Set.Icc 0 (cSolo ^ (-(1 : ℝ) / 2)) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have hEm : 0 < eBudget - cLurk * x := by nlinarith [hx.2]
  have hx_lb : (cSolo - eBudget) / (cSolo - cLurk) ≤ x :=
    (by rw [minAttackPos_def]; exact le_max_left _ _ :
      (cSolo - eBudget) / (cSolo - cLurk) ≤ minAttackPos cSolo cLurk eBudget).trans hx.1
  have hratio : (1 - x) / (eBudget - cLurk * x) ≤ 1 / cSolo := by
    rw [div_le_div_iff₀ hEm hc0, one_mul]; rw [div_le_iff₀ (sub_pos.mpr hc)] at hx_lb; linarith
  refine ⟨by rw [etaOfPos_def]; exact Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hEm.le) _,
    ?_⟩
  rw [etaOfPos_def, show cSolo ^ (-(1 : ℝ) / 2) = (1 / cSolo) ^ ((1 : ℝ) / 2) by
    rw [one_div, Real.inv_rpow hc0.le, ← Real.rpow_neg hc0.le]; ring_nf]
  exact Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hx.2) hEm.le) hratio (by norm_num)

/-- On `[x_a^{min}, 1)`, the derivative `x_a ↦ depressedCubicLHS ... (etaOfPos ... x_a)` is
strictly increasing, and `simpleAttackObjective` is strictly convex on `[x_a^{min}, 1]`. -/
theorem simpleAttackObjective_deriv_strictMono_and_strictConvexOn {β cSolo cLurk eBudget : ℝ}
    (pCrash : ℝ) (hβ : 0 < β) (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget)
    {N : ℕ} (hN : 1 ≤ N) (ω : ℝ) (i : ℕ) :
    StrictMonoOn (fun x_a ↦ depressedCubicLHS β cSolo cLurk pCrash N ω i
        (etaOfPos cLurk eBudget x_a)) (Set.Ico (minAttackPos cSolo cLurk eBudget) 1) ∧
      StrictConvexOn ℝ (Set.Icc (minAttackPos cSolo cLurk eBudget) 1)
        (simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  set x_min := minAttackPos cSolo cLurk eBudget
  have hcs_le_cL := Real.rpow_le_rpow_of_nonpos hcL hc.le (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  have hmono : StrictMonoOn (fun x_a ↦ depressedCubicLHS β cSolo cLurk pCrash N ω i
      (etaOfPos cLurk eBudget x_a)) (Set.Ico x_min 1) := fun x hx y hy hxy ↦
    depressedCubicLHS_strictAntiOn pCrash hβ hc0 hcL N ω i
      ⟨(etaOfPos_mem_Icc_of_ge_min hcL hc he ⟨hy.1, hy.2.le⟩).1,
        (etaOfPos_mem_Icc_of_ge_min hcL hc he ⟨hy.1, hy.2.le⟩).2.trans hcs_le_cL⟩
      ⟨(etaOfPos_mem_Icc_of_ge_min hcL hc he ⟨hx.1, hx.2.le⟩).1,
        (etaOfPos_mem_Icc_of_ge_min hcL hc he ⟨hx.1, hx.2.le⟩).2.trans hcs_le_cL⟩
      (etaOfPos_strictAntiOn_Iic hcL he hx.2.le hy.2.le hxy)
  have hderiv_mono : StrictMonoOn
      (deriv (simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i))
      (interior (Set.Icc x_min 1)) := by
    rw [interior_Icc]; intro x hx y hy hxy
    rw [(hasDerivAt_simpleAttackObjective β hN ω i (by nlinarith [hx.2]) hx.2).deriv,
      (hasDerivAt_simpleAttackObjective β hN ω i (by nlinarith [hy.2]) hy.2).deriv]
    exact hmono ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  exact ⟨hmono, hderiv_mono.strictConvexOn_of_deriv (convex_Icc x_min 1)
    (continuousOn_simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i hcL he le_rfl)⟩

/-- Critical risk index `β*` separating boundary optimality (`β ≤ β*`) from interior breakaways
(`β > β*`). -/
noncomputable def criticalRisk (cSolo cLurk pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) : ℝ :=
  ((pCrash / (N : ℝ)) * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1)) /
    (((pCrash / (N : ℝ)) * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1)) +
      (1 / 2) * (1 - cLurk / cSolo))

/-- Definitional unfolding of `criticalRisk`. -/
theorem criticalRisk_def (cSolo cLurk pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) :
    criticalRisk cSolo cLurk pCrash N ω i =
      ((pCrash / (N : ℝ)) * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1)) /
        (((pCrash / (N : ℝ)) * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1)) +
          (1 / 2) * (1 - cLurk / cSolo)) := by rfl

/-- Crash-probability slope identity rewriting `(N * H(i; ω) - 1) * (P(C) / N)` in explicit
exponential form when `1 ≤ N`. -/
theorem crashSlope_eq (pCrash : ℝ) {N : ℕ} (hN : 1 ≤ N) (ω : ℝ) (i : ℕ) :
    ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ)) =
      (pCrash / (N : ℝ)) * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [condCrashProb_def, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul, mul_comm]

/-- Under standing assumptions, the critical risk index satisfies `0 < β* < 1`. -/
theorem criticalRisk_mem_Ioo {cSolo cLurk pCrash : ℝ} (hcL : 0 < cLurk) (hc : cLurk < cSolo)
    (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    criticalRisk cSolo cLurk pCrash N ω i ∈ Set.Ioo 0 1 := by
  have hA := simpleAttackCrashProb_deriv_pos hp hN hω hi
  have hB : 0 < (1 / 2) * (1 - cLurk / cSolo) :=
    mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one (hcL.trans hc)).mpr hc))
  rw [Set.mem_Ioo, criticalRisk]
  exact ⟨div_pos hA (add_pos hA hB), (div_lt_one (add_pos hA hB)).mpr (lt_add_of_pos_right _ hB)⟩

private lemma depressedCubicLHS_at_boundary {β cSolo cLurk pCrash : ℝ} (hc0 : 0 < cSolo)
    {N : ℕ} (hN : 1 ≤ N) (ω : ℝ) (i : ℕ) :
    depressedCubicLHS β cSolo cLurk pCrash N ω i (cSolo ^ (-(1 : ℝ) / 2)) =
      (1 - β) * ((pCrash / (N : ℝ)) * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1)) -
        β * ((1 / 2) * (1 - cLurk / cSolo)) := by
  have hcs1 : cSolo ^ ((1 : ℝ) / 2) * cSolo ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have hcs3 : cSolo ^ ((1 : ℝ) / 2) * (cSolo ^ (-(1 : ℝ) / 2)) ^ 3 = cSolo⁻¹ := by
    rw [show (cSolo ^ (-(1 : ℝ) / 2)) ^ 3 = cSolo ^ (-(3 : ℝ) / 2) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num, ← Real.rpow_add hc0]
    norm_num [Real.rpow_neg_one]
  rw [depressedCubicLHS, ← crashSlope_eq pCrash hN ω i,
    show β * cSolo ^ ((1 : ℝ) / 2) *
        (cLurk / 2 * (cSolo ^ (-(1 : ℝ) / 2)) ^ 3 - 3 / 2 * cSolo ^ (-(1 : ℝ) / 2)) =
      β * (cLurk / 2 * (cSolo ^ ((1 : ℝ) / 2) * (cSolo ^ (-(1 : ℝ) / 2)) ^ 3) -
        3 / 2 * (cSolo ^ ((1 : ℝ) / 2) * cSolo ^ (-(1 : ℝ) / 2))) by ring,
    hcs3, hcs1, div_eq_mul_inv]; ring

/-- Exact transition characterization at `η = C_{d,1}^{-1/2}`:
`depressedCubicLHS = 0 ↔ β = β*`, `> 0 ↔ β < β*`, and `< 0 ↔ β* < β`. -/
theorem depressedCubicLHS_boundary_iff {β cSolo cLurk pCrash : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω)
    {i : ℕ} (hi : 2 ≤ i) :
    (depressedCubicLHS β cSolo cLurk pCrash N ω i (cSolo ^ (-(1 : ℝ) / 2)) = 0 ↔
        β = criticalRisk cSolo cLurk pCrash N ω i) ∧
      (0 < depressedCubicLHS β cSolo cLurk pCrash N ω i (cSolo ^ (-(1 : ℝ) / 2)) ↔
        β < criticalRisk cSolo cLurk pCrash N ω i) ∧
      (depressedCubicLHS β cSolo cLurk pCrash N ω i (cSolo ^ (-(1 : ℝ) / 2)) < 0 ↔
        criticalRisk cSolo cLurk pCrash N ω i < β) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  set A := (pCrash / (N : ℝ)) * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω)) - 1)
  set B := (1 / 2) * (1 - cLurk / cSolo)
  have hAB : 0 < A + B := add_pos (simpleAttackCrashProb_deriv_pos hp hN hω hi)
    (mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one hc0).mpr hc)))
  rw [show depressedCubicLHS β cSolo cLurk pCrash N ω i (cSolo ^ (-(1 : ℝ) / 2)) = A - β * (A + B)
      by rw [depressedCubicLHS_at_boundary hc0 hN ω i]; dsimp only [A, B]; ring, criticalRisk]
  change (A - β * (A + B) = 0 ↔ β = A / (A + B)) ∧
    (0 < A - β * (A + B) ↔ β < A / (A + B)) ∧ (A - β * (A + B) < 0 ↔ A / (A + B) < β)
  exact ⟨⟨fun h ↦ by field_simp [hAB.ne']; linarith,
      fun h ↦ by rw [h, div_mul_cancel₀ _ hAB.ne', sub_self]⟩,
    by rw [sub_pos, lt_div_iff₀ hAB], by rw [sub_neg, div_lt_iff₀ hAB]⟩

/-- Existence and uniqueness of the depressed-cubic root `η^† ∈ (0, C_{d,1}^{-1/2})` whenever
`β* < β ≤ 1`. -/
theorem existsUnique_eta_root {β cSolo cLurk pCrash : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω)
    {i : ℕ} (hi : 2 ≤ i)
    (hβ1 : criticalRisk cSolo cLurk pCrash N ω i < β) (hβ2 : β ≤ 1) :
    ∃! η ∈ Set.Ioo 0 (cSolo ^ (-(1 : ℝ) / 2)),
      depressedCubicLHS β cSolo cLurk pCrash N ω i η = 0 := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have hβ_pos : 0 < β := (criticalRisk_mem_Ioo hcL hc hp hN hω hi).1.trans hβ1
  have h0_val : 0 < depressedCubicLHS β cSolo cLurk pCrash N ω i 0 := by
    have hA : 0 < ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ)) := by
      rw [crashSlope_eq pCrash hN ω i]; exact simpleAttackCrashProb_deriv_pos hp hN hω hi
    rw [depressedCubicLHS, show (0 : ℝ) ^ 3 = 0 by norm_num]
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ2) hA.le]
  have hbnd := (depressedCubicLHS_boundary_iff hcL hc hp hN hω hi).2.2.mpr hβ1
  have hcont : ContinuousOn (depressedCubicLHS β cSolo cLurk pCrash N ω i)
      (Set.Icc 0 (cSolo ^ (-(1 : ℝ) / 2))) := Continuous.continuousOn <| by
    rw [show depressedCubicLHS β cSolo cLurk pCrash N ω i = fun η ↦
        (1 - β) * ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ)) + β +
          β * cSolo ^ ((1 : ℝ) / 2) * (cLurk / 2 * η ^ 3 - 3 / 2 * η) from
      funext fun η ↦ depressedCubicLHS_def _ _ _ _ _ _ _ η]
    exact continuous_const.add (continuous_const.mul
      ((continuous_const.mul (continuous_pow 3)).sub (continuous_const.mul continuous_id)))
  rcases intermediate_value_Icc' (Real.rpow_pos_of_pos hc0 _).le hcont ⟨hbnd.le, h0_val.le⟩ with
    ⟨η, hη_Icc, hη_root⟩
  refine ⟨η, ⟨⟨lt_of_le_of_ne hη_Icc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hη_Icc.2 (fun heq ↦ by rw [heq] at hη_root; linarith)⟩, hη_root⟩,
    fun η' ⟨hη'_Ioo, hη'_root⟩ ↦ ?_⟩
  have hcs_le_cL := Real.rpow_le_rpow_of_nonpos hcL hc.le (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  have hanti := depressedCubicLHS_strictAntiOn pCrash hβ_pos hc0 hcL N ω i
  rcases lt_trichotomy η' η with hlt | rfl | hgt
  · have := hanti ⟨hη'_Ioo.1.le, hη'_Ioo.2.le.trans hcs_le_cL⟩
      ⟨hη_Icc.1, hη_Icc.2.trans hcs_le_cL⟩ hlt; linarith
  · rfl
  · have := hanti ⟨hη_Icc.1, hη_Icc.2.trans hcs_le_cL⟩
      ⟨hη'_Ioo.1.le, hη'_Ioo.2.le.trans hcs_le_cL⟩ hgt; linarith

/-- Optimal `η^†` solving `depressedCubicLHS = 0` in `(0, C_{d,1}^{-1/2})` when `β* < β ≤ 1`
(defaulting to `C_{d,1}^{-1/2}` otherwise). -/
noncomputable def optimalEta (β cSolo cLurk pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) : ℝ :=
  if h : 0 < cLurk ∧ cLurk < cSolo ∧ 0 < pCrash ∧ 1 ≤ N ∧ 0 < ω ∧ 2 ≤ i ∧
      criticalRisk cSolo cLurk pCrash N ω i < β ∧ β ≤ 1 then
    Classical.choose (existsUnique_eta_root h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).exists
  else
    cSolo ^ (-(1 : ℝ) / 2)

/-- Definitional unfolding of `optimalEta`. -/
theorem optimalEta_def (β cSolo cLurk pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) :
    optimalEta β cSolo cLurk pCrash N ω i =
      if h : 0 < cLurk ∧ cLurk < cSolo ∧ 0 < pCrash ∧ 1 ≤ N ∧ 0 < ω ∧ 2 ≤ i ∧
          criticalRisk cSolo cLurk pCrash N ω i < β ∧ β ≤ 1 then
        Classical.choose (existsUnique_eta_root h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
          h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).exists
      else
        cSolo ^ (-(1 : ℝ) / 2) := by rfl

/-- Specification of `optimalEta`: for `β* < β ≤ 1`, `optimalEta ∈ (0, C_{d,1}^{-1/2})` and
solves `depressedCubicLHS = 0`. -/
theorem optimalEta_spec {β cSolo cLurk pCrash : ℝ} (hcL : 0 < cLurk) (hc : cLurk < cSolo)
    (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i)
    (hβ1 : criticalRisk cSolo cLurk pCrash N ω i < β) (hβ2 : β ≤ 1) :
    optimalEta β cSolo cLurk pCrash N ω i ∈ Set.Ioo 0 (cSolo ^ (-(1 : ℝ) / 2)) ∧
      depressedCubicLHS β cSolo cLurk pCrash N ω i (optimalEta β cSolo cLurk pCrash N ω i) = 0 := by
  have h : 0 < cLurk ∧ cLurk < cSolo ∧ 0 < pCrash ∧ 1 ≤ N ∧ 0 < ω ∧ 2 ≤ i ∧
      criticalRisk cSolo cLurk pCrash N ω i < β ∧ β ≤ 1 := ⟨hcL, hc, hp, hN, hω, hi, hβ1, hβ2⟩
  rw [optimalEta, dite_eq_left h]
  exact Classical.choose_spec (existsUnique_eta_root h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).exists

/-- Uniqueness characterization of `optimalEta` on `[0, C_{d,i}^{-1/2}]`. -/
theorem eq_optimalEta_of_root {β cSolo cLurk pCrash : ℝ} (hcL : 0 < cLurk) (hc : cLurk < cSolo)
    (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i)
    (hβ1 : criticalRisk cSolo cLurk pCrash N ω i < β) (hβ2 : β ≤ 1)
    {η : ℝ} (hη : η ∈ Set.Icc 0 (cLurk ^ (-(1 : ℝ) / 2)))
    (hroot : depressedCubicLHS β cSolo cLurk pCrash N ω i η = 0) :
    η = optimalEta β cSolo cLurk pCrash N ω i := by
  have hβ_pos : 0 < β := (criticalRisk_mem_Ioo hcL hc hp hN hω hi).1.trans hβ1
  obtain ⟨hmem, hopt_root⟩ := optimalEta_spec hcL hc hp hN hω hi hβ1 hβ2
  have hcs_le_cL := Real.rpow_le_rpow_of_nonpos hcL hc.le (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  have hanti := depressedCubicLHS_strictAntiOn pCrash hβ_pos (hcL.trans hc) hcL N ω i
  rcases lt_trichotomy η (optimalEta β cSolo cLurk pCrash N ω i) with hlt | rfl | hgt
  · have := hanti hη ⟨hmem.1.le, hmem.2.le.trans hcs_le_cL⟩ hlt; linarith
  · rfl
  · have := hanti ⟨hmem.1.le, hmem.2.le.trans hcs_le_cL⟩ hη hgt; linarith

/-- Optimal attack position `x_a^*` globally minimizing `simpleAttackObjective` on `[x_a^{min}, 1]`:
`max(posOfEta(η^†), 0)` when `β > β*`, and `x_a^{min}` when `β ≤ β*`. -/
noncomputable def optimalAttackPos (β cSolo cLurk eBudget pCrash : ℝ)
    (N : ℕ) (ω : ℝ) (i : ℕ) : ℝ :=
  if criticalRisk cSolo cLurk pCrash N ω i < β then
    max (posOfEta cLurk eBudget (optimalEta β cSolo cLurk pCrash N ω i)) 0
  else
    minAttackPos cSolo cLurk eBudget

/-- Definitional unfolding of `optimalAttackPos`. -/
theorem optimalAttackPos_def (β cSolo cLurk eBudget pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) :
    optimalAttackPos β cSolo cLurk eBudget pCrash N ω i =
      if criticalRisk cSolo cLurk pCrash N ω i < β then
        max (posOfEta cLurk eBudget (optimalEta β cSolo cLurk pCrash N ω i)) 0
      else
        minAttackPos cSolo cLurk eBudget := by rfl

/-- Strict decrease of `posOfEta cLurk eBudget` on `[0, C_{d,i}^{-1/2})` when
`0 < C_{d,i} < E*`. -/
theorem posOfEta_strictAntiOn {cLurk eBudget : ℝ} (hcL : 0 < cLurk) (he : cLurk < eBudget) :
    StrictAntiOn (posOfEta cLurk eBudget) (Set.Ico 0 (cLurk ^ (-(1 : ℝ) / 2))) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have h2_sq : η₂ ^ 2 < (cLurk ^ (-(1 : ℝ) / 2)) ^ 2 := by nlinarith [hη₂.1, hη₂.2]
  have hden2 : 0 < 1 - cLurk * η₂ ^ 2 := by
    rw [cInvSqrt_sq hcL] at h2_sq
    have h1 := mul_lt_mul_of_pos_left h2_sq hcL; rwa [mul_inv_cancel₀ hcL.ne', ← sub_pos] at h1
  have hden1 : 0 < 1 - cLurk * η₁ ^ 2 := by nlinarith [hη₁.1, hlt]
  rw [posOfEta, posOfEta, div_lt_div_iff₀ hden2 hden1]
  nlinarith [mul_lt_mul_of_pos_left (by nlinarith [hη₁.1, hlt] :
    η₁ ^ 2 < η₂ ^ 2) (sub_pos.mpr he)]

/-- Evaluation of `posOfEta` at `C_{d,1}^{-1/2}` gives `(C_{d,1} - E*) / (C_{d,1} - C_{d,i})`. -/
theorem posOfEta_cSolo_inv_sqrt {cSolo cLurk eBudget : ℝ} (hc0 : 0 < cSolo)
    (hc : cLurk < cSolo) :
    posOfEta cLurk eBudget (cSolo ^ (-(1 : ℝ) / 2)) = (cSolo - eBudget) / (cSolo - cLurk) := by
  rw [posOfEta, cInvSqrt_sq hc0]; field_simp [hc0.ne', (sub_pos.mpr hc).ne']

/-- For `β ≤ 1` and `C_{d,i} < E*`, `optimalAttackPos` lies in `[x_a^{min}, 1)`. -/
theorem optimalAttackPos_mem_Ico {β cSolo cLurk eBudget pCrash : ℝ} (hβ1 : β ≤ 1)
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget) (hp : 0 < pCrash)
    {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    optimalAttackPos β cSolo cLurk eBudget pCrash N ω i ∈
      Set.Ico (minAttackPos cSolo cLurk eBudget) 1 := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have hmin_mem := minAttackPos_mem_Ico hc he
  rw [optimalAttackPos]; split_ifs with hgt
  · obtain ⟨hspec_mem, _⟩ := optimalEta_spec hcL hc hp hN hω hi hgt hβ1
    have hcs_lt_cL := Real.rpow_lt_rpow_of_neg hcL hc (by norm_num : (-(1 : ℝ) / 2) < 0)
    have hanti := posOfEta_strictAntiOn hcL he
    have hx_lt1 : posOfEta cLurk eBudget (optimalEta β cSolo cLurk pCrash N ω i) < 1 := by
      rw [← show posOfEta cLurk eBudget 0 = 1 by simp [posOfEta]]
      exact hanti ⟨le_rfl, Real.rpow_pos_of_pos hcL _⟩
        ⟨hspec_mem.1.le, hspec_mem.2.trans hcs_lt_cL⟩ hspec_mem.1
    have hge_min : (cSolo - eBudget) / (cSolo - cLurk) <
        posOfEta cLurk eBudget (optimalEta β cSolo cLurk pCrash N ω i) := by
      rw [← posOfEta_cSolo_inv_sqrt hc0 hc]
      exact hanti ⟨hspec_mem.1.le, hspec_mem.2.trans hcs_lt_cL⟩
        ⟨(Real.rpow_pos_of_pos hc0 _).le, hcs_lt_cL⟩ hspec_mem.2
    exact ⟨by rw [minAttackPos_def]; exact max_le_max hge_min.le le_rfl, max_lt hx_lt1 zero_lt_one⟩
  · exact ⟨le_rfl, hmin_mem.2⟩

private lemma simpleAttackObjective_strictMonoOn_of_pos {β cSolo cLurk eBudget pCrash : ℝ}
    {N : ℕ} {ω : ℝ} {i : ℕ} (a b : ℝ) (hcL : 0 < cLurk)
    (he : cLurk < eBudget) (hN : 1 ≤ N) (hb : b ≤ 1)
    (hpos : ∀ x ∈ Set.Ioo a b,
      0 < depressedCubicLHS β cSolo cLurk pCrash N ω i (etaOfPos cLurk eBudget x)) :
    StrictMonoOn (simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i) (Set.Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (continuousOn_simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i hcL he hb)
    (fun x hx ↦ (hasDerivAt_simpleAttackObjective β hN ω i
      (by rw [interior_Icc] at hx; nlinarith [hx.2, hb])
      (by rw [interior_Icc] at hx; exact hx.2.trans_le hb)).hasDerivWithinAt)
    (fun x hx ↦ hpos x (by rwa [interior_Icc] at hx))

private lemma isMinOn_and_unique_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : StrictMonoOn f (Set.Icc a b)) :
    IsMinOn f (Set.Icc a b) a ∧ ∀ x ∈ Set.Icc a b, IsMinOn f (Set.Icc a b) x → x = a :=
  ⟨fun _ hx ↦ (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ le_rfl)
      (fun hlt ↦ (hmono ⟨le_rfl, hab⟩ hx hlt).le),
   fun _ hx hmx ↦ (eq_or_lt_of_le hx.1).elim Eq.symm fun hlt ↦
      absurd (hmono ⟨le_rfl, hab⟩ hx hlt) (not_lt.mpr (hmx ⟨le_rfl, hab⟩))⟩

private lemma isMinOn_and_unique_of_anti_mono {f : ℝ → ℝ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hdec : StrictAntiOn f (Set.Icc a m)) (hinc : StrictMonoOn f (Set.Icc m b)) :
    IsMinOn f (Set.Icc a b) m ∧ ∀ x ∈ Set.Icc a b, IsMinOn f (Set.Icc a b) x → x = m :=
  ⟨fun x hx ↦ (le_total x m).elim
    (fun hle ↦ (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ le_rfl)
      (fun hlt ↦ (hdec ⟨hx.1, hle⟩ ⟨ham, le_rfl⟩ hlt).le))
    (fun hge ↦ (eq_or_lt_of_le hge).elim (fun h ↦ h ▸ le_rfl)
      (fun hlt ↦ (hinc ⟨le_rfl, hmb⟩ ⟨hge, hx.2⟩ hlt).le)),
   fun x hx hmx ↦ by
    rcases lt_trichotomy x m with hlt | rfl | hgt
    · exact absurd (hdec ⟨hx.1, hlt.le⟩ ⟨ham, le_rfl⟩ hlt) (not_lt.mpr (hmx ⟨ham, hmb⟩))
    · rfl
    · exact absurd (hinc ⟨le_rfl, hmb⟩ ⟨hgt.le, hx.2⟩ hgt) (not_lt.mpr (hmx ⟨ham, hmb⟩))⟩

private lemma optimalAttackPos_min_and_unique {β cSolo cLurk eBudget pCrash : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget)
    (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    let f := simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i
    let D := Set.Icc (minAttackPos cSolo cLurk eBudget) 1
    let x_opt := optimalAttackPos β cSolo cLurk eBudget pCrash N ω i
    IsMinOn f D x_opt ∧ ∀ x ∈ D, IsMinOn f D x → x = x_opt := by
  intro f D x_opt
  have hc0 : 0 < cSolo := hcL.trans hc
  set x_min := minAttackPos cSolo cLurk eBudget
  have hx_min_lt : x_min < 1 := (minAttackPos_lt_one_iff hc eBudget).mpr he
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · have hopt_eq : x_opt = x_min := by
      dsimp only [x_opt]; rw [optimalAttackPos,
        ite_eq_right (not_lt.mpr (criticalRisk_mem_Ioo hcL hc hp hN hω hi).1.le)]
    rw [hopt_eq]; exact isMinOn_and_unique_of_strictMonoOn hx_min_lt.le
      (simpleAttackObjective_strictMonoOn_of_pos x_min 1 hcL he hN le_rfl
        fun _ _ ↦ by rw [depressedCubicLHS, zero_mul, zero_mul, add_zero, add_zero, sub_zero,
          one_mul, crashSlope_eq pCrash hN ω i]; exact simpleAttackCrashProb_deriv_pos hp hN hω hi)
  · have hmono_g := (simpleAttackObjective_deriv_strictMono_and_strictConvexOn pCrash hβ_pos hcL
      hc he hN ω i).1
    have hcs_lt_cL := Real.rpow_lt_rpow_of_neg hcL hc (by norm_num : (-(1 : ℝ) / 2) < 0)
    by_cases hgt : criticalRisk cSolo cLurk pCrash N ω i < β
    · obtain ⟨hspec_mem, hspec_root⟩ := optimalEta_spec hcL hc hp hN hω hi hgt hβ1
      set η_dag := optimalEta β cSolo cLurk pCrash N ω i
      set x_dag := posOfEta cLurk eBudget η_dag
      have hopt_eq : x_opt = max x_dag 0 := by
        dsimp only [x_opt]; rw [optimalAttackPos, ite_eq_left hgt]
      have hge_lb : (cSolo - eBudget) / (cSolo - cLurk) < x_dag := by
        rw [← posOfEta_cSolo_inv_sqrt hc0 hc]
        exact posOfEta_strictAntiOn hcL he ⟨hspec_mem.1.le, hspec_mem.2.trans hcs_lt_cL⟩
          ⟨(Real.rpow_pos_of_pos hc0 _).le, hcs_lt_cL⟩ hspec_mem.2
      have hdom := cLurk_mul_sq_lt_one hcL hc hspec_mem.1.le hspec_mem.2
      by_cases hclamped : x_dag ≤ 0
      · have hx_min_zero : x_min = 0 := by
          dsimp only [x_min]; rw [minAttackPos_def, max_eq_right (hge_lb.trans_le hclamped).le]
        have hg_min : 0 ≤ depressedCubicLHS β cSolo cLurk pCrash N ω i
            (etaOfPos cLurk eBudget x_min) := by
          have h1e : 1 ≤ eBudget * η_dag ^ 2 := by
            by_contra hlt; exact absurd (div_pos (sub_pos.mpr (not_le.mp hlt))
              (sub_pos.mpr hdom)) (not_lt.mpr hclamped)
          have hnn0 : 0 ≤ etaOfPos cLurk eBudget 0 := by
            rw [etaOfPos_def]; exact Real.rpow_nonneg (div_nonneg (by norm_num) (by linarith)) _
          have heta0_le : etaOfPos cLurk eBudget 0 ≤ η_dag := by
            rw [← pow_le_pow_iff_left₀ hnn0 hspec_mem.1.le (by norm_num : 2 ≠ 0),
              etaOfPos_sq (by linarith) zero_le_one, sub_zero, mul_zero, sub_zero,
              div_le_iff₀ (hcL.trans he)]; linarith
          change 0 ≤ depressedCubicLHS β cSolo cLurk pCrash N ω i (etaOfPos cLurk eBudget x_min)
          rw [hx_min_zero]
          rcases eq_or_lt_of_le heta0_le with heq | hlt
          · rw [heq, hspec_root]
          · calc (0 : ℝ) = depressedCubicLHS β cSolo cLurk pCrash N ω i η_dag := hspec_root.symm
              _ ≤ _ := (depressedCubicLHS_strictAntiOn pCrash hβ_pos hc0 hcL N ω i
                ⟨hnn0, ((etaOfPos_mem_Icc_of_ge_min hcL hc he ⟨le_rfl, hx_min_lt.le⟩).2.trans
                  hcs_lt_cL.le).trans' (by
                    change etaOfPos cLurk eBudget 0 ≤ etaOfPos cLurk eBudget x_min
                    rw [hx_min_zero])⟩
                ⟨hspec_mem.1.le, hspec_mem.2.le.trans hcs_lt_cL.le⟩ hlt).le
        rw [show x_opt = x_min by rw [hopt_eq, max_eq_right hclamped, hx_min_zero]]
        exact isMinOn_and_unique_of_strictMonoOn hx_min_lt.le
          (simpleAttackObjective_strictMonoOn_of_pos x_min 1 hcL he hN le_rfl
            fun x hx ↦ hg_min.trans_lt (hmono_g ⟨le_rfl, hx_min_lt⟩ ⟨hx.1.le, hx.2⟩ hx.1))
      · have hx_dag_pos : 0 < x_dag := lt_of_not_ge hclamped
        have hx_dag_gt_min : x_min < x_dag := by
          dsimp only [x_min]; rw [minAttackPos_def, max_lt_iff]; exact ⟨hge_lb, hx_dag_pos⟩
        have hx_dag_lt1 : x_dag < 1 := by
          have hm := (optimalAttackPos_mem_Ico hβ1 hcL hc he hp hN hω hi).2
          rw [optimalAttackPos, ite_eq_left hgt, max_eq_left hx_dag_pos.le] at hm; exact hm
        have hgdag : depressedCubicLHS β cSolo cLurk pCrash N ω i
            (etaOfPos cLurk eBudget x_dag) = 0 := by
          rw [etaOfPos_posOfEta hspec_mem.1.le he hdom, hspec_root]
        rw [show x_opt = x_dag by rw [hopt_eq, max_eq_left hx_dag_pos.le]]
        exact isMinOn_and_unique_of_anti_mono hx_dag_gt_min.le hx_dag_lt1.le
          (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x_min x_dag)
            (continuousOn_simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i hcL he
              hx_dag_lt1.le)
            (fun x hx ↦ (hasDerivAt_simpleAttackObjective β hN ω i
              (by rw [interior_Icc] at hx; nlinarith [hx.2.trans hx_dag_lt1])
              (by rw [interior_Icc] at hx; exact hx.2.trans hx_dag_lt1)).hasDerivWithinAt)
            fun x hx ↦ by
              rw [interior_Icc] at hx; rw [← hgdag]
              exact hmono_g ⟨hx.1.le, hx.2.trans hx_dag_lt1⟩
                ⟨hx_dag_gt_min.le, hx_dag_lt1⟩ hx.2)
          (simpleAttackObjective_strictMonoOn_of_pos x_dag 1 hcL he hN le_rfl
            fun x hx ↦ by
              rw [← hgdag]; exact hmono_g ⟨hx_dag_gt_min.le, hx_dag_lt1⟩
                ⟨hx_dag_gt_min.le.trans hx.1.le, hx.2⟩ hx.1)
    · have hbnd_nn : 0 ≤ depressedCubicLHS β cSolo cLurk pCrash N ω i (cSolo ^ (-(1 : ℝ) / 2)) :=
        (eq_or_lt_of_le (not_lt.mp hgt)).elim
          (fun heq ↦ ((depressedCubicLHS_boundary_iff hcL hc hp hN hω hi).1.mpr heq).symm.le)
          (fun hlt ↦ ((depressedCubicLHS_boundary_iff hcL hc hp hN hω hi).2.1.mpr hlt).le)
      have hg_min : 0 ≤ depressedCubicLHS β cSolo cLurk pCrash N ω i
          (etaOfPos cLurk eBudget x_min) := by
        rcases le_or_gt eBudget cSolo with hEs | hEs
        · rw [etaOfPos_minAttackPos hc0 hc he hEs]; exact hbnd_nn
        · have hnn0 : 0 ≤ etaOfPos cLurk eBudget 0 := by
            rw [etaOfPos_def]; exact Real.rpow_nonneg (div_nonneg (by norm_num) (by linarith)) _
          have heta_lt : etaOfPos cLurk eBudget 0 < cSolo ^ (-(1 : ℝ) / 2) := by
            rw [← pow_lt_pow_iff_left₀ hnn0 (Real.rpow_pos_of_pos hc0 _).le
                (by norm_num : 2 ≠ 0),
              etaOfPos_sq (by linarith) zero_le_one, cInvSqrt_sq hc0, sub_zero, mul_zero,
              sub_zero, one_div]
            exact inv_strictAnti₀ hc0 hEs
          change 0 ≤ depressedCubicLHS β cSolo cLurk pCrash N ω i (etaOfPos cLurk eBudget x_min)
          rw [show x_min = 0 from (minAttackPos_eq_zero_iff hc eBudget).mpr hEs.le]
          exact hbnd_nn.trans (depressedCubicLHS_strictAntiOn pCrash hβ_pos hc0 hcL N ω i
            ⟨hnn0, heta_lt.le.trans hcs_lt_cL.le⟩
            ⟨(Real.rpow_pos_of_pos hc0 _).le, hcs_lt_cL.le⟩ heta_lt).le
      rw [show x_opt = x_min by dsimp only [x_opt]; rw [optimalAttackPos, ite_eq_right hgt]]
      exact isMinOn_and_unique_of_strictMonoOn hx_min_lt.le
        (simpleAttackObjective_strictMonoOn_of_pos x_min 1 hcL he hN le_rfl
          fun x hx ↦ hg_min.trans_lt (hmono_g ⟨le_rfl, hx_min_lt⟩ ⟨hx.1.le, hx.2⟩ hx.1))

/-- **Global Optimality Theorem**: for every `β ∈ [0, 1]` and `E* > C_{d,i}` under standing
parameters, `optimalAttackPos` minimizes `simpleAttackObjective` globally over `[x_a^{min}, 1]`. -/
theorem isMinOn_optimalAttackPos {β cSolo cLurk eBudget pCrash : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget)
    (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    IsMinOn (simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i)
      (Set.Icc (minAttackPos cSolo cLurk eBudget) 1)
      (optimalAttackPos β cSolo cLurk eBudget pCrash N ω i) :=
  (optimalAttackPos_min_and_unique hβ0 hβ1 hcL hc he hp hN hω hi).1

/-- Uniqueness of the global minimizer on `[x_a^{min}, 1]`. -/
theorem eq_optimalAttackPos_of_isMinOn {β cSolo cLurk eBudget pCrash : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget)
    (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i)
    {x : ℝ} (hx : x ∈ Set.Icc (minAttackPos cSolo cLurk eBudget) 1)
    (hmin : IsMinOn (simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i)
      (Set.Icc (minAttackPos cSolo cLurk eBudget) 1) x) :
    x = optimalAttackPos β cSolo cLurk eBudget pCrash N ω i :=
  (optimalAttackPos_min_and_unique hβ0 hβ1 hcL hc he hp hN hω hi).2 x hx hmin

/-- Whenever `posOfEta(η^†) ∈ (x_a^{min}, 1)`, the interior solution strictly outperforms
`x_a^{min}`. -/
theorem simpleAttackObjective_interior_lt_minAttackPos {β cSolo cLurk eBudget pCrash : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget)
    (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i)
    (hgt : criticalRisk cSolo cLurk pCrash N ω i < β)
    (hint : posOfEta cLurk eBudget (optimalEta β cSolo cLurk pCrash N ω i) ∈
      Set.Ioo (minAttackPos cSolo cLurk eBudget) 1) :
    simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i
        (posOfEta cLurk eBudget (optimalEta β cSolo cLurk pCrash N ω i)) <
      simpleAttackObjective β cSolo cLurk eBudget pCrash N ω i
        (minAttackPos cSolo cLurk eBudget) := by
  set x_dag := posOfEta cLurk eBudget (optimalEta β cSolo cLurk pCrash N ω i)
  have hopt_eq : optimalAttackPos β cSolo cLurk eBudget pCrash N ω i = x_dag := by
    rw [optimalAttackPos, ite_eq_left hgt,
      max_eq_left ((minAttackPos_nonneg _ _ _).trans hint.1.le)]
  have hmin_isMin := isMinOn_optimalAttackPos hβ0 hβ1 hcL hc he hp hN hω hi
  rw [hopt_eq] at hmin_isMin
  have hmin_mem : minAttackPos cSolo cLurk eBudget ∈ Set.Icc (minAttackPos cSolo cLurk eBudget) 1 :=
    ⟨le_rfl, (minAttackPos_lt_one_iff hc eBudget).mpr he |>.le⟩
  refine lt_of_le_of_ne (hmin_isMin hmin_mem) fun heq ↦ ?_
  have hcontra := eq_optimalAttackPos_of_isMinOn hβ0 hβ1 hcL hc he hp hN hω hi hmin_mem
    fun y hy ↦ by rw [← heq]; exact hmin_isMin hy
  rw [hopt_eq] at hcontra; exact hint.1.ne hcontra

end Papers.arxiv_2507_02992
