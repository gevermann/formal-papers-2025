module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Zixuan Xu, "Improved lower
   bound for hypercube edge slicing", arXiv:2510.16592, https://arxiv.org/abs/2510.16592.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_16592.ContinuousLittlewoodOfford

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Stage Random Vector Construction and Initial Analysis

This module formalizes Section 5.1 ("Construction") and the first half of Section 5.2
("Analysis") of Sauermann and Xu ("Improved lower bound for hypercube edge slicing",
`arXiv:2510.16592`) under standard Lean axioms, up through the five-way classification of
hyperplane indices (`claim:close-categories`).

## Main declarations

* `rho0`, `rho1`, `deltaParam`, `m₀ConstructX`, `m₀ConstructX_def`, `one_lt_log_of_m0_le`:
  step-size parameters, explicit dimension threshold `10 ^ 8`, and log lower bound.
* `pairProdUnif`, `SVal`, `IsHeavy`, `IsLight`, `X0`, `IsBad`, `IsNearBad`, `X1`, `XVec`,
  `IsClose`, `eventE1`, `eventE2`, `IsTActivated`, `IsActivated`: the two-stage random vector
  `X = X₀ + X₁` on `pairProdUnif ℓ` and the associated bad/near-bad/heavy/activated events.
* `prob_XVec_linf_le_half`: high-probability `ℓ_∞`-bound `‖X‖_∞ ≤ 1 / 2`.
* `prob_isBad_le`, `prob_eventE1_le`: continuous Littlewood–Offord anti-concentration bounds for
  `IsBad` and `eventE1`.
* `prob_isClose_slice_of_not_bad_not_activated_le`, `prob_not_bad_not_activated_isClose_le`:
  Hoeffding tail bound for indices that are neither bad nor activated.
* `prob_activated_and_close_le`: union bound over dyadic scales `t = 2^h` for activated close
  indices.
* `close_categories`: five-way case partition of indices `j : Fin ℓ` for any outcome `α`.

## Source correspondence

* Two-stage construction (`main.tex`): `rho0`, `rho1`, `X0`, `IsBad`, `X1`, `XVec`.
* Infinity-norm bound (`lem:X-bounded-infty-norm` in `main.tex`): `prob_XVec_linf_le_half`.
* Closeness, `S_i`, near-bad, heavy/light, and `t`-activation (`main.tex`): `IsClose`, `SVal`,
  `IsNearBad`, `deltaParam`, `IsHeavy`, `IsLight`, `eventE1`, `eventE2`, `IsTActivated`,
  `IsActivated`.
* Bad/E₁ bounds (`claim:prob-i-bad`, `claim:prob-E1jt`): `prob_isBad_le`, `prob_eventE1_le`.
* Non-activated & activated close bounds (`lem:not-bad-not-activated`, `lem:prob-activated-in-F`):
  `prob_isClose_slice_of_not_bad_not_activated_le`, `prob_not_bad_not_activated_isClose_le`,
  `prob_activated_and_close_le`.
* Five-way case coverage (`claim:close-categories`): `close_categories`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16592

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### Parameters and Threshold Bounds -/

section Parameters

/-- Primary step-size parameter `ρ₀(m) = m^(3/19) * (log m)^(-3/19)` used in `X₀`. -/
noncomputable def rho0 (m : ℕ) : ℝ :=
  (m : ℝ) ^ (3 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-3 / 19 : ℝ)

/-- Definitional unfolding of `rho0`. -/
theorem rho0_def (m : ℕ) :
    rho0 m = (m : ℝ) ^ (3 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-3 / 19 : ℝ) := rfl

/-- Secondary step-size parameter `ρ₁(m) = m^(1/19) * (log m)^(-1/19)` used in `X₁`. -/
noncomputable def rho1 (m : ℕ) : ℝ :=
  (m : ℝ) ^ (1 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-1 / 19 : ℝ)

/-- Definitional unfolding of `rho1`. -/
theorem rho1_def (m : ℕ) :
    rho1 m = (m : ℝ) ^ (1 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-1 / 19 : ℝ) := rfl

/-- Heavy-index threshold parameter `δ(m) = m^(1/38) * (log m)^(9/19)`. -/
noncomputable def deltaParam (m : ℕ) : ℝ :=
  (m : ℝ) ^ (1 / 38 : ℝ) * (Real.log (m : ℝ)) ^ (9 / 19 : ℝ)

/-- Definitional unfolding of `deltaParam`. -/
theorem deltaParam_def (m : ℕ) :
    deltaParam m = (m : ℝ) ^ (1 / 38 : ℝ) * (Real.log (m : ℝ)) ^ (9 / 19 : ℝ) := rfl

/-- Concrete dimension threshold `10 ^ 8` for the construction and analysis bounds. -/
def m₀ConstructX : ℕ := 10 ^ 8

/-- Definitional unfolding of `m₀ConstructX`. -/
theorem m₀ConstructX_def : m₀ConstructX = 10 ^ 8 := rfl

private lemma log_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log (m : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < m))

/-- Positivity of `rho0 m` for `2 ≤ m`. -/
theorem rho0_pos {m : ℕ} (hm : 2 ≤ m) : 0 < rho0 m := by
  have hlog := log_pos_of_two_le hm; rw [rho0_def]; positivity

/-- Positivity of `rho1 m` for `2 ≤ m`. -/
theorem rho1_pos {m : ℕ} (hm : 2 ≤ m) : 0 < rho1 m := by
  have hlog := log_pos_of_two_le hm; rw [rho1_def]; positivity

/-- Positivity of `deltaParam m` for `2 ≤ m`. -/
theorem deltaParam_pos {m : ℕ} (hm : 2 ≤ m) : 0 < deltaParam m := by
  have hlog := log_pos_of_two_le hm; rw [deltaParam_def]; positivity

/-- For `m₀ConstructX ≤ m`, `18 < Real.log m`. -/
theorem eighteen_lt_log_of_m0_le {m : ℕ} (hm : m₀ConstructX ≤ m) :
    (18 : ℝ) < Real.log (m : ℝ) := by
  have hm_ge : (2 : ℝ) ^ (26 : ℕ) ≤ (m : ℝ) := by
    exact_mod_cast (by norm_num : (2 : ℕ) ^ 26 ≤ 10 ^ 8).trans (m₀ConstructX_def ▸ hm)
  have hlog_ge : ((26 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hm_ge
  push_cast at hlog_ge; linarith [Real.log_two_gt_d9]

/-- For `m₀ConstructX ≤ m`, `1 < Real.log m`. -/
theorem one_lt_log_of_m0_le {m : ℕ} (hm : m₀ConstructX ≤ m) :
    (1 : ℝ) < Real.log (m : ℝ) := by
  linarith [eighteen_lt_log_of_m0_le hm]

/-- For `m₀ConstructX ≤ m`, `(⌈Real.logb 2 m⌉₊ : ℝ) + 1 ≤ 2 * Real.log m`. -/
theorem ceil_logb_two_add_one_le {m : ℕ} (hm : m₀ConstructX ≤ m) :
    (⌈Real.logb 2 (m : ℝ)⌉₊ : ℝ) + 1 ≤ 2 * Real.log (m : ℝ) := by
  have hlog18 := eighteen_lt_log_of_m0_le hm
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb]
  have hceil : (⌈Real.log (m : ℝ) / Real.log 2⌉₊ : ℝ) < Real.log (m : ℝ) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hlog2_pos.le)
  have hinv : (Real.log 2)⁻¹ ≤ (0.693 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [Real.log_two_gt_d9])
  have hmul : Real.log (m : ℝ) / Real.log 2 ≤ Real.log (m : ℝ) * (0.693 : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (by linarith)
  rw [show (0.693 : ℝ)⁻¹ = 1000 / 693 by norm_num] at hmul
  linarith

/-- For `m₀ConstructX ≤ m`, `2 / (m : ℝ) ≤ (10 : ℝ)⁻¹ ^ 8 * Real.sqrt m`. -/
theorem two_div_le_ten_neg_eight_mul_sqrt {m : ℕ} (hm : m₀ConstructX ≤ m) :
    2 / (m : ℝ) ≤ (10 : ℝ)⁻¹ ^ 8 * Real.sqrt (m : ℝ) := by
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt : (10 : ℝ) ^ 4 ≤ Real.sqrt (m : ℝ) := by
    rw [show (10 : ℝ) ^ 4 = Real.sqrt (((10 : ℝ) ^ 4) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith [show ((10 : ℝ) ^ 4) ^ 2 = (10 : ℝ) ^ 8 by norm_num])
  have hprod : (10 : ℝ) ^ 12 ≤ (m : ℝ) * Real.sqrt (m : ℝ) := by
    have h1 := mul_le_mul hm_ge hsqrt (by positivity) hm_pos.le
    linarith [show (10 : ℝ) ^ 12 = (10 : ℝ) ^ 8 * (10 : ℝ) ^ 4 by norm_num]
  have hmul : (2 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 8 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    nlinarith [show (10 : ℝ)⁻¹ ^ 8 * (10 : ℝ) ^ 12 = (10 : ℝ) ^ 4 by norm_num]
  rw [div_le_iff₀ hm_pos]; linarith

/-- For `m₀ConstructX ≤ m`, the `X₁` Hoeffding exponent beats `5 * Real.log m + Real.log 2`. -/
theorem hoeffding_X1_exponent_le {m : ℕ} (hm : m₀ConstructX ≤ m) :
    5 * Real.log (m : ℝ) + Real.log 2 ≤
      (25 / 18 : ℝ) * (m : ℝ) ^ (4 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (15 / 19 : ℝ) := by
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog18 := eighteen_lt_log_of_m0_le hm
  let u : ℝ := (m : ℝ) ^ (1 / 19 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hm_pos _
  have hu19 : u ^ 19 = (m : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hu_ge : (26 / 10 : ℝ) ≤ u := by
    by_contra hlt; push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num : 19 ≠ 0)
    have hnum : (26 / 10 : ℝ) ^ 19 < (10 : ℝ) ^ 8 := by norm_num
    linarith
  have hlog_u : Real.log (m : ℝ) ≤ 19 * u := by
    have hlu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    calc Real.log (m : ℝ) = Real.log (u ^ 19) := by rw [hu19]
      _ = 19 * Real.log u := by rw [Real.log_pow]; norm_num
      _ ≤ 19 * u := by linarith
  have hm_rpow4 : (17 : ℝ) * (Real.log (m : ℝ) / 19) ≤ (m : ℝ) ^ (4 / 19 : ℝ) := by
    have hu4 : (m : ℝ) ^ (4 / 19 : ℝ) = u ^ 4 := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have hu3 : (17 : ℝ) ≤ u ^ 3 := by
      have h1 := pow_le_pow_left₀ (by norm_num) hu_ge 3
      linarith [show (17 : ℝ) ≤ (26 / 10 : ℝ) ^ 3 by norm_num]
    have hmul := mul_le_mul hu3 (by linarith : Real.log (m : ℝ) / 19 ≤ u)
      (by positivity) (by positivity)
    rw [hu4]; linarith [show u ^ 3 * u = u ^ 4 by ring]
  have hlog_pow : (8 : ℝ) ≤ (Real.log (m : ℝ)) ^ (15 / 19 : ℝ) := by
    have h16 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) (by linarith : 16 ≤ Real.log m)
      (by norm_num : (0 : ℝ) ≤ 15 / 19)
    have h2 : (8 : ℝ) ≤ (16 : ℝ) ^ (15 / 19 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h2.trans h16
  have hprod : (25 / 18 : ℝ) * (17 * (Real.log (m : ℝ) / 19)) * 8 ≤
      (25 / 18 : ℝ) * (m : ℝ) ^ (4 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (15 / 19 : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm_rpow4 (by norm_num)) hlog_pow (by norm_num)
      (by positivity)
  linarith [Real.log_two_lt_d9]

end Parameters

/-! ### Two-Stage Construction Definitions and API -/

section Construction

/-- Product probability measure `prodUnifMeasure (Fin ℓ) × prodUnifMeasure (Fin ℓ)` for the
independent `U[-1, 1]^ℓ` samples `(α, β)`. -/
noncomputable def pairProdUnif (ℓ : ℕ) : Measure ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) :=
  (prodUnifMeasure (Fin ℓ)).prod (prodUnifMeasure (Fin ℓ))

/-- Definitional unfolding of `pairProdUnif`. -/
theorem pairProdUnif_def (ℓ : ℕ) :
    pairProdUnif ℓ = (prodUnifMeasure (Fin ℓ)).prod (prodUnifMeasure (Fin ℓ)) := rfl

/-- `pairProdUnif ℓ` is a probability measure. -/
instance instIsProbabilityMeasurePairProdUnif (ℓ : ℕ) :
    IsProbabilityMeasure (pairProdUnif ℓ) := by rw [pairProdUnif_def]; infer_instance

/-- Sum of squared inner products `S_i = ∑ j, ⟨v_i, v_j⟩^2`. -/
def SVal {ℓ m : ℕ} (V : Fin ℓ → Fin m → ℝ) (i : Fin ℓ) : ℝ :=
  ∑ j : Fin ℓ, (∑ r : Fin m, V i r * V j r) ^ 2

/-- Definitional unfolding of `SVal`. -/
theorem SVal_def {ℓ m : ℕ} (V : Fin ℓ → Fin m → ℝ) (i : Fin ℓ) :
    SVal V i = ∑ j : Fin ℓ, (∑ r : Fin m, V i r * V j r) ^ 2 := rfl

/-- Nonnegativity of `SVal V i`. -/
theorem SVal_nonneg {ℓ m : ℕ} (V : Fin ℓ → Fin m → ℝ) (i : Fin ℓ) : 0 ≤ SVal V i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Index `j` is heavy if `δ(m)^2 ≤ SVal V j`. -/
def IsHeavy (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (j : Fin ℓ) : Prop :=
  deltaParam m ^ 2 ≤ SVal V j

/-- Definitional unfolding of `IsHeavy`. -/
theorem isHeavy_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (j : Fin ℓ) :
    IsHeavy m V j = (deltaParam m ^ 2 ≤ SVal V j) := rfl

/-- Characterization of `IsHeavy`. -/
@[simp, grind =] theorem isHeavy_iff (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (j : Fin ℓ) :
    IsHeavy m V j ↔ deltaParam m ^ 2 ≤ SVal V j := Iff.rfl

/-- Index `j` is light if it is not heavy. -/
def IsLight (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (j : Fin ℓ) : Prop := ¬ IsHeavy m V j

/-- Definitional unfolding of `IsLight`. -/
theorem isLight_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (j : Fin ℓ) :
    IsLight m V j = ¬ IsHeavy m V j := rfl

/-- Characterization of `IsLight` as `SVal V j < deltaParam m ^ 2`. -/
@[simp, grind =] theorem isLight_iff (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (j : Fin ℓ) :
    IsLight m V j ↔ SVal V j < deltaParam m ^ 2 := not_le

/-- First-stage random vector `X₀(α) = ρ₀(m) * ∑ i, α_i v_i`. -/
noncomputable def X0 (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (α : Fin ℓ → ℝ) : Fin m → ℝ :=
  fun r ↦ rho0 m * ∑ i : Fin ℓ, α i * V i r

/-- Definitional unfolding of `X0`. -/
theorem X0_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (α : Fin ℓ → ℝ) :
    X0 m V α = fun r ↦ rho0 m * ∑ i : Fin ℓ, α i * V i r := rfl

/-- Pointwise evaluation of `X0`. -/
@[simp, grind =] theorem X0_apply (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (α : Fin ℓ → ℝ)
    (r : Fin m) : X0 m V α r = rho0 m * ∑ i : Fin ℓ, α i * V i r := rfl

/-- Index `i` is bad for `α` if `|⟨X₀(α), v_i⟩ - λ_i| ≤ 10 * √(log m)`. -/
def IsBad (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α : Fin ℓ → ℝ) (i : Fin ℓ) : Prop :=
  |∑ r : Fin m, X0 m V α r * V i r - lam i| ≤ 10 * Real.sqrt (Real.log m)

/-- Classical `Decidable` instance for `IsBad` used in indicator sums. -/
noncomputable instance instDecidableIsBad (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ)
    (lam : Fin ℓ → ℝ) (α : Fin ℓ → ℝ) (i : Fin ℓ) : Decidable (IsBad m V lam α i) :=
  Classical.propDecidable _

/-- Definitional unfolding of `IsBad`. -/
theorem isBad_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ) (α : Fin ℓ → ℝ)
    (i : Fin ℓ) : IsBad m V lam α i =
      (|∑ r : Fin m, X0 m V α r * V i r - lam i| ≤ 10 * Real.sqrt (Real.log m)) := rfl

/-- Characterization of `IsBad`. -/
@[simp, grind =] theorem isBad_iff (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α : Fin ℓ → ℝ) (i : Fin ℓ) : IsBad m V lam α i ↔
      |∑ r : Fin m, X0 m V α r * V i r - lam i| ≤ 10 * Real.sqrt (Real.log m) := Iff.rfl

/-- Index `j` is near bad for `α` if some bad index `i` satisfies `9 / 10 < |⟨v_i, v_j⟩|`. -/
def IsNearBad (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α : Fin ℓ → ℝ) (j : Fin ℓ) : Prop :=
  ∃ i : Fin ℓ, IsBad m V lam α i ∧ (9 / 10 : ℝ) < |∑ r : Fin m, V i r * V j r|

/-- Definitional unfolding of `IsNearBad`. -/
theorem isNearBad_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ) (α : Fin ℓ → ℝ)
    (j : Fin ℓ) : IsNearBad m V lam α j =
      (∃ i : Fin ℓ, IsBad m V lam α i ∧ (9 / 10 : ℝ) < |∑ r : Fin m, V i r * V j r|) := rfl

/-- Characterization of `IsNearBad`. -/
@[simp, grind =] theorem isNearBad_iff (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α : Fin ℓ → ℝ) (j : Fin ℓ) : IsNearBad m V lam α j ↔
      ∃ i : Fin ℓ, IsBad m V lam α i ∧ (9 / 10 : ℝ) < |∑ r : Fin m, V i r * V j r| := Iff.rfl

/-- Second-stage random vector `X₁(α, β) = ρ₁(m) * ∑_{i bad} β_i v_i`. -/
noncomputable def X1 (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α β : Fin ℓ → ℝ) : Fin m → ℝ :=
  fun r ↦ rho1 m * ∑ i : Fin ℓ, (if IsBad m V lam α i then β i else 0) * V i r

/-- Definitional unfolding of `X1`. -/
theorem X1_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ) (α β : Fin ℓ → ℝ) :
    X1 m V lam α β =
      fun r ↦ rho1 m * ∑ i : Fin ℓ, (if IsBad m V lam α i then β i else 0) * V i r := rfl

/-- Pointwise evaluation of `X1`. -/
@[simp, grind =] theorem X1_apply (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α β : Fin ℓ → ℝ) (r : Fin m) : X1 m V lam α β r =
      rho1 m * ∑ i : Fin ℓ, (if IsBad m V lam α i then β i else 0) * V i r := rfl

/-- Combined two-stage vector `X(ω) = X₀(ω.1) + X₁(ω.1, ω.2)`. -/
noncomputable def XVec (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ)) : Fin m → ℝ :=
  fun r ↦ X0 m V ω.1 r + X1 m V lam ω.1 ω.2 r

/-- Definitional unfolding of `XVec`. -/
theorem XVec_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ)) :
    XVec m V lam ω = fun r ↦ X0 m V ω.1 r + X1 m V lam ω.1 ω.2 r := rfl

/-- Pointwise evaluation of `XVec`. -/
@[simp, grind =] theorem XVec_apply (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ)) (r : Fin m) :
    XVec m V lam ω r = X0 m V ω.1 r + X1 m V lam ω.1 ω.2 r := rfl

/-- Index `j` is close for `ω` if `|⟨X(ω), v_j⟩ - λ_j| ≤ 5 * √(log m)`. -/
def IsClose (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ)) (j : Fin ℓ) : Prop :=
  |∑ r : Fin m, XVec m V lam ω r * V j r - lam j| ≤ 5 * Real.sqrt (Real.log m)

/-- Definitional unfolding of `IsClose`. -/
theorem isClose_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ)) (j : Fin ℓ) : IsClose m V lam ω j =
      (|∑ r : Fin m, XVec m V lam ω r * V j r - lam j| ≤ 5 * Real.sqrt (Real.log m)) := rfl

/-- Characterization of `IsClose`. -/
@[simp, grind =] theorem isClose_iff (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ)) (j : Fin ℓ) : IsClose m V lam ω j ↔
      |∑ r : Fin m, XVec m V lam ω r * V j r - lam j| ≤ 5 * Real.sqrt (Real.log m) := Iff.rfl

/-- First activation event `ℰ₁(j, t) = {α | |⟨X₀(α), v_j⟩ - λ_j| ≤ 10 * t * √(log m)}`. -/
def eventE1 (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) (t : ℝ) : Set (Fin ℓ → ℝ) :=
  {α | |∑ r : Fin m, X0 m V α r * V j r - lam j| ≤ 10 * t * Real.sqrt (Real.log m)}

/-- Definitional unfolding of `eventE1`. -/
theorem eventE1_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ) (j : Fin ℓ)
    (t : ℝ) : eventE1 m V lam j t =
      {α | |∑ r : Fin m, X0 m V α r * V j r - lam j| ≤ 10 * t * Real.sqrt (Real.log m)} := rfl

/-- Membership characterization for `eventE1`. -/
@[simp, grind =] theorem mem_eventE1_iff (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ)
    (lam : Fin ℓ → ℝ) (α : Fin ℓ → ℝ) (j : Fin ℓ) (t : ℝ) : α ∈ eventE1 m V lam j t ↔
      |∑ r : Fin m, X0 m V α r * V j r - lam j| ≤ 10 * t * Real.sqrt (Real.log m) := Iff.rfl

/-- Second activation event `ℰ₂(j, t)` where conditional variance exceeds `t^2 / 4`. -/
def eventE2 (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) (t : ℝ) : Set (Fin ℓ → ℝ) :=
  {α | t ^ 2 / 4 < (1 / 3 : ℝ) * rho1 m ^ 2 *
    ∑ i : Fin ℓ, if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0}

/-- Definitional unfolding of `eventE2`. -/
theorem eventE2_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ) (j : Fin ℓ)
    (t : ℝ) : eventE2 m V lam j t = {α | t ^ 2 / 4 < (1 / 3 : ℝ) * rho1 m ^ 2 *
      ∑ i : Fin ℓ, if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0} := rfl

/-- Membership characterization for `eventE2`. -/
@[simp, grind =] theorem mem_eventE2_iff (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ)
    (lam : Fin ℓ → ℝ) (α : Fin ℓ → ℝ) (j : Fin ℓ) (t : ℝ) : α ∈ eventE2 m V lam j t ↔
      t ^ 2 / 4 < (1 / 3 : ℝ) * rho1 m ^ 2 *
        ∑ i : Fin ℓ, if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0 := Iff.rfl

/-- Index `j` is `t`-activated for `α` if `α ∈ eventE1 m V lam j t ∧ α ∈ eventE2 m V lam j t`. -/
def IsTActivated (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α : Fin ℓ → ℝ) (j : Fin ℓ) (t : ℝ) : Prop :=
  α ∈ eventE1 m V lam j t ∧ α ∈ eventE2 m V lam j t

/-- Definitional unfolding of `IsTActivated`. -/
theorem isTActivated_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α : Fin ℓ → ℝ) (j : Fin ℓ) (t : ℝ) :
    IsTActivated m V lam α j t = (α ∈ eventE1 m V lam j t ∧ α ∈ eventE2 m V lam j t) := rfl

/-- Characterization of `IsTActivated`. -/
@[simp, grind =] theorem isTActivated_iff (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ)
    (lam : Fin ℓ → ℝ) (α : Fin ℓ → ℝ) (j : Fin ℓ) (t : ℝ) :
    IsTActivated m V lam α j t ↔ α ∈ eventE1 m V lam j t ∧ α ∈ eventE2 m V lam j t := Iff.rfl

/-- Index `j` is activated for `α` if it is `2^h`-activated for some `h ≤ ⌈log₂ m⌉`. -/
def IsActivated (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α : Fin ℓ → ℝ) (j : Fin ℓ) : Prop :=
  ∃ h : ℕ, h ≤ ⌈Real.logb 2 m⌉₊ ∧ IsTActivated m V lam α j ((2 : ℝ) ^ h)

/-- Definitional unfolding of `IsActivated`. -/
theorem isActivated_def (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α : Fin ℓ → ℝ) (j : Fin ℓ) : IsActivated m V lam α j =
      (∃ h : ℕ, h ≤ ⌈Real.logb 2 m⌉₊ ∧ IsTActivated m V lam α j ((2 : ℝ) ^ h)) := rfl

/-- Characterization of `IsActivated`. -/
@[simp, grind =] theorem isActivated_iff (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ)
    (lam : Fin ℓ → ℝ) (α : Fin ℓ → ℝ) (j : Fin ℓ) : IsActivated m V lam α j ↔
      ∃ h : ℕ, h ≤ ⌈Real.logb 2 m⌉₊ ∧ IsTActivated m V lam α j ((2 : ℝ) ^ h) := Iff.rfl

end Construction

/-! ### Structural and Measurability Lemmas -/

section StructuralAndMeasurability

/-- Expansion of `⟨X₀(α), v_j⟩` as a linear combination of the `α_i`. -/
theorem X0_dot_eq (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (α : Fin ℓ → ℝ) (j : Fin ℓ) :
    ∑ r : Fin m, X0 m V α r * V j r =
      rho0 m * ∑ i : Fin ℓ, α i * (∑ r : Fin m, V i r * V j r) := by
  conv_lhs => arg 2; ext r; rw [X0_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Expansion of `⟨X₁(α, β), v_j⟩` as a linear combination of the `β_i`. -/
theorem X1_dot_eq (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α β : Fin ℓ → ℝ) (j : Fin ℓ) :
    ∑ r : Fin m, X1 m V lam α β r * V j r =
      rho1 m * ∑ i : Fin ℓ,
        (if IsBad m V lam α i then β i else 0) * (∑ r : Fin m, V i r * V j r) := by
  conv_lhs => arg 2; ext r; rw [X1_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Expansion of `⟨X(ω), v_j⟩` into `⟨X₀(ω.1), v_j⟩ + ⟨X₁(ω.1, ω.2), v_j⟩`. -/
theorem XVec_dot_eq (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ)) (j : Fin ℓ) :
    ∑ r : Fin m, XVec m V lam ω r * V j r =
      ∑ r : Fin m, X0 m V ω.1 r * V j r + ∑ r : Fin m, X1 m V lam ω.1 ω.2 r * V j r := by
  simp_rw [XVec_apply, add_mul, Finset.sum_add_distrib]

/-- For a unit row vector `v_j`, `1 ≤ S_j`. -/
theorem one_le_SVal {ℓ m : ℕ} {V : Fin ℓ → Fin m → ℝ} {j : Fin ℓ}
    (hj : ∑ r : Fin m, V j r ^ 2 = 1) : 1 ≤ SVal V j := by
  rw [SVal_def]
  have hterm : (∑ r : Fin m, V j r * V j r) ^ 2 = 1 := by simp_rw [← sq, hj, one_pow]
  have hsingle := Finset.single_le_sum
    (f := fun i : Fin ℓ ↦ (∑ r : Fin m, V j r * V i r) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  linarith

/-- Cauchy–Schwarz bound `|⟨v_i, v_j⟩| ≤ 1` for unit vectors `v_i, v_j`. -/
theorem abs_sum_mul_le_one {ℓ m : ℕ} {V : Fin ℓ → Fin m → ℝ} {i j : Fin ℓ}
    (hi : ∑ r : Fin m, V i r ^ 2 = 1) (hj : ∑ r : Fin m, V j r ^ 2 = 1) :
    |∑ r : Fin m, V i r * V j r| ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (V i) (V j)
  rw [hi, hj, mul_one] at hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hcs.trans_eq (one_pow 2).symm) zero_le_one)

/-- For unit rows, `SVal V j ≤ ℓ`. -/
theorem SVal_le_card {ℓ m : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hrow : ∀ i : Fin ℓ, ∑ r : Fin m, V i r ^ 2 = 1) (j : Fin ℓ) : SVal V j ≤ (ℓ : ℝ) := by
  rw [SVal_def]
  calc ∑ i : Fin ℓ, (∑ r : Fin m, V j r * V i r) ^ 2
      ≤ ∑ _i : Fin ℓ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_mul_le_one (hrow j) (hrow i)) 2).trans_eq
          (one_pow 2)
    _ = (ℓ : ℝ) := by simp

/-- Every bad index with unit row vector is near bad. -/
theorem IsBad.isNearBad {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} {lam : Fin ℓ → ℝ}
    {α : Fin ℓ → ℝ} {j : Fin ℓ} (h : IsBad m V lam α j)
    (hj : ∑ r : Fin m, V j r ^ 2 = 1) : IsNearBad m V lam α j := by
  refine ⟨j, h, ?_⟩; simp_rw [← sq, hj]; norm_num

/-- Measurability of `α ↦ X0 m V α r`. -/
theorem measurable_X0_apply (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (r : Fin m) :
    Measurable fun α : Fin ℓ → ℝ ↦ X0 m V α r := by
  simp_rw [X0_apply]
  exact measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).mul measurable_const)

/-- Measurability of `{α | IsBad m V lam α i}`. -/
theorem measurableSet_isBad (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (i : Fin ℓ) : MeasurableSet {α : Fin ℓ → ℝ | IsBad m V lam α i} := by
  simp_rw [isBad_iff]
  have hsum : Measurable fun α : Fin ℓ → ℝ ↦ ∑ r : Fin m, X0 m V α r * V i r :=
    Finset.measurable_sum Finset.univ fun r _ ↦ (measurable_X0_apply m V r).mul measurable_const
  exact measurableSet_le (continuous_abs.measurable.comp (hsum.sub measurable_const))
    measurable_const

/-- Measurability of `{α | IsNearBad m V lam α j}`. -/
theorem measurableSet_isNearBad (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) : MeasurableSet {α : Fin ℓ → ℝ | IsNearBad m V lam α j} := by
  have hset : {α : Fin ℓ → ℝ | IsNearBad m V lam α j} =
      ⋃ i : Fin ℓ, ⋃ (_ : (9 / 10 : ℝ) < |∑ r : Fin m, V i r * V j r|),
        {α : Fin ℓ → ℝ | IsBad m V lam α i} := by ext α; simp [isNearBad_iff, and_comm]
  rw [hset]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_isBad m V lam i

/-- Measurability of `eventE1 m V lam j t`. -/
theorem measurableSet_eventE1 (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) (t : ℝ) : MeasurableSet (eventE1 m V lam j t) := by
  simp_rw [eventE1_def]
  have hsum : Measurable fun α : Fin ℓ → ℝ ↦ ∑ r : Fin m, X0 m V α r * V j r :=
    Finset.measurable_sum Finset.univ fun r _ ↦ (measurable_X0_apply m V r).mul measurable_const
  exact measurableSet_le (continuous_abs.measurable.comp (hsum.sub measurable_const))
    measurable_const

/-- Measurability of `eventE2 m V lam j t`. -/
theorem measurableSet_eventE2 (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) (t : ℝ) : MeasurableSet (eventE2 m V lam j t) := by
  simp_rw [eventE2_def]
  have hsum : Measurable fun α : Fin ℓ → ℝ ↦
      ∑ i : Fin ℓ, if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0 :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (measurableSet_isBad m V lam i) measurable_const measurable_const
  exact measurableSet_lt measurable_const (measurable_const.mul hsum)

/-- Measurability of `{α | IsTActivated m V lam α j t}`. -/
theorem measurableSet_isTActivated (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) (t : ℝ) : MeasurableSet {α : Fin ℓ → ℝ | IsTActivated m V lam α j t} :=
  (measurableSet_eventE1 m V lam j t).inter (measurableSet_eventE2 m V lam j t)

/-- Measurability of `{α | IsActivated m V lam α j}`. -/
theorem measurableSet_isActivated (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) : MeasurableSet {α : Fin ℓ → ℝ | IsActivated m V lam α j} := by
  have hset : {α : Fin ℓ → ℝ | IsActivated m V lam α j} =
      ⋃ h : ℕ, ⋃ (_ : h ≤ ⌈Real.logb 2 m⌉₊),
        {α : Fin ℓ → ℝ | IsTActivated m V lam α j ((2 : ℝ) ^ h)} := by
    ext α; simp only [isActivated_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [hset]
  exact MeasurableSet.iUnion fun h ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_isTActivated m V lam j ((2 : ℝ) ^ h)

/-- Joint measurability of `ω ↦ X1 m V lam ω.1 ω.2 r`. -/
theorem measurable_X1_apply (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (r : Fin m) : Measurable fun ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦ X1 m V lam ω.1 ω.2 r := by
  simp_rw [X1_apply]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hite : Measurable fun ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
      if IsBad m V lam ω.1 i then ω.2 i else 0 :=
    Measurable.ite ((measurableSet_isBad m V lam i).preimage measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd) measurable_const
  exact hite.mul measurable_const

/-- Joint measurability of `ω ↦ XVec m V lam ω r`. -/
theorem measurable_XVec_apply (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (r : Fin m) : Measurable fun ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦ XVec m V lam ω r := by
  simp_rw [XVec_apply]
  exact ((measurable_X0_apply m V r).comp measurable_fst).add (measurable_X1_apply m V lam r)

/-- Measurability of `{ω | IsClose m V lam ω j}`. -/
theorem measurableSet_isClose (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) : MeasurableSet {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | IsClose m V lam ω j} := by
  simp_rw [isClose_iff]
  have hsum : Measurable fun ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
      ∑ r : Fin m, XVec m V lam ω r * V j r :=
    Finset.measurable_sum Finset.univ fun r _ ↦
      (measurable_XVec_apply m V lam r).mul measurable_const
  exact measurableSet_le (continuous_abs.measurable.comp (hsum.sub measurable_const))
    measurable_const

end StructuralAndMeasurability

/-! ### Probability Bounds and Case Partition -/

section ProbabilityBounds

private lemma integrable_slice_measureReal {ℓ : ℕ} {S : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ))}
    (hS : MeasurableSet S) :
    Integrable
      (fun α : Fin ℓ → ℝ ↦ (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S})
      (prodUnifMeasure (Fin ℓ)) ∧
    (pairProdUnif ℓ).real S =
      ∫ α : Fin ℓ → ℝ, (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S}
        ∂prodUnifMeasure (Fin ℓ) := by
  have hS_int : Integrable (S.indicator (1 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ))
      (pairProdUnif ℓ) := (integrable_const (1 : ℝ)).indicator hS
  have hslice_eq : ∀ α : Fin ℓ → ℝ,
      ∫ β : Fin ℓ → ℝ, S.indicator (1 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ) (α, β)
        ∂prodUnifMeasure (Fin ℓ) =
      (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S} := fun α ↦ by
    have hmeas : MeasurableSet {β : Fin ℓ → ℝ | (α, β) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hind : ∀ β : Fin ℓ → ℝ,
        S.indicator (1 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ) (α, β) =
          {β : Fin ℓ → ℝ | (α, β) ∈ S}.indicator (1 : (Fin ℓ → ℝ) → ℝ) β := fun β ↦ by
      by_cases hmem : (α, β) ∈ S <;> simp [hmem]
    rw [integral_congr_ae (ae_of_all _ hind), integral_indicator_one hmeas]
  refine ⟨hS_int.integral_prod_left.congr (ae_of_all _ hslice_eq), ?_⟩
  rw [← integral_indicator_one hS, pairProdUnif_def, integral_prod _ hS_int]
  exact integral_congr_ae (ae_of_all _ hslice_eq)

private lemma pairProdUnif_real_le_integral {ℓ : ℕ}
    {S : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ))} (hS : MeasurableSet S)
    {g : (Fin ℓ → ℝ) → ℝ} (hg : Integrable g (prodUnifMeasure (Fin ℓ)))
    (hslice : ∀ α : Fin ℓ → ℝ,
      (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S} ≤ g α) :
    (pairProdUnif ℓ).real S ≤ ∫ α : Fin ℓ → ℝ, g α ∂prodUnifMeasure (Fin ℓ) := by
  obtain ⟨hint, heq⟩ := integrable_slice_measureReal hS
  rw [heq]; exact integral_mono hint hg hslice

private lemma integral_le_pairProdUnif_real {ℓ : ℕ}
    {S : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ))} (hS : MeasurableSet S)
    {g : (Fin ℓ → ℝ) → ℝ} (hg : Integrable g (prodUnifMeasure (Fin ℓ)))
    (hslice : ∀ α : Fin ℓ → ℝ,
      g α ≤ (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S}) :
    ∫ α : Fin ℓ → ℝ, g α ∂prodUnifMeasure (Fin ℓ) ≤ (pairProdUnif ℓ).real S := by
  obtain ⟨hint, heq⟩ := integrable_slice_measureReal hS
  rw [heq]; exact integral_mono hg hint hslice

private lemma prodUnifMeasure_weighted_sum_chernoff_of_le {ℓ : ℕ} (c : Fin ℓ → ℝ)
    {B t u : ℝ} (ht : 0 < t) (hc_le : ∑ i : Fin ℓ, c i ^ 2 ≤ B) (hu : u ≤ t ^ 2 / (2 * B)) :
    (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | t ≤ |∑ i : Fin ℓ, c i * α i|} ≤
      2 * Real.exp (-u) := by
  by_cases hsum0 : ∑ i : Fin ℓ, c i ^ 2 = 0
  · have hc0 : ∀ i : Fin ℓ, c i = 0 := fun i ↦ sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (f := fun k ↦ c k ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans hsum0.le) (sq_nonneg _)
    have hempty : {α : Fin ℓ → ℝ | t ≤ |∑ i : Fin ℓ, c i * α i|} = ∅ := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Finset.sum_eq_zero fun i _ ↦ by simp [hc0 i], abs_zero]; exact ht
    rw [hempty, measureReal_empty]; positivity
  · have hsum_pos : 0 < ∑ i : Fin ℓ, c i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum0)
    have hden_pos : 0 < 2 * ∑ i : Fin ℓ, c i ^ 2 := by positivity
    have hdiv : t ^ 2 / (2 * B) ≤ t ^ 2 / (2 * ∑ i : Fin ℓ, c i ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)
    have hexp_le : -t ^ 2 / (2 * ∑ i : Fin ℓ, c i ^ 2) ≤ -u := by
      rw [neg_div]; linarith
    exact (prodUnifMeasure_weighted_sum_chernoff_le Finset.univ c ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))

private lemma sq_col_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : m₀ConstructX ≤ m) {r : Fin m}
    (hcol : Real.sqrt (∑ i : Fin ℓ, V i r ^ 2) ≤
      (10 : ℝ)⁻¹ * (m : ℝ) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-13 / 38 : ℝ)) :
    ∑ i : Fin ℓ, V i r ^ 2 ≤
      (100 : ℝ)⁻¹ * (m : ℝ) ^ (-6 / 19 : ℝ) * (Real.log m) ^ (-13 / 19 : ℝ) := by
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith [one_lt_log_of_m0_le hm]
  have hsq : ∑ i : Fin ℓ, V i r ^ 2 ≤
      ((10 : ℝ)⁻¹ * (m : ℝ) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-13 / 38 : ℝ)) ^ 2 := by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hcol 2
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm_pos.le,
    ← Real.rpow_natCast ((Real.log m) ^ _), ← Real.rpow_mul hlog_pos.le]; norm_num

private lemma rho1_sq_eq {m : ℕ} (hm : m₀ConstructX ≤ m) :
    rho1 m ^ 2 = (m : ℝ) ^ (2 / 19 : ℝ) * (Real.log m) ^ (-2 / 19 : ℝ) := by
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith [one_lt_log_of_m0_le hm]
  rw [rho1_def, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm_pos.le,
    ← Real.rpow_natCast ((Real.log m) ^ _), ← Real.rpow_mul hlog_pos.le]; norm_num

private lemma exp_neg_mul_log (m : ℕ) (hm : 0 < (m : ℝ)) (k : ℕ) :
    Real.exp (-((k : ℝ) * Real.log m)) = 1 / (m : ℝ) ^ k := by
  rw [← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos hm k), one_div]

private lemma prob_X0_coord_gt_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : m₀ConstructX ≤ m)
    {r : Fin m}
    (hcol : Real.sqrt (∑ i : Fin ℓ, V i r ^ 2) ≤
      (10 : ℝ)⁻¹ * (m : ℝ) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-13 / 38 : ℝ)) :
    (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | (1 / 3 : ℝ) < |X0 m V α r|} ≤
      2 / (m : ℝ) ^ 5 := by
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith [one_lt_log_of_m0_le hm]
  let c : Fin ℓ → ℝ := fun i ↦ rho0 m * V i r
  have hsub : {α : Fin ℓ → ℝ | (1 / 3 : ℝ) < |X0 m V α r|} ⊆
      {α : Fin ℓ → ℝ | (1 / 3 : ℝ) ≤ |∑ i : Fin ℓ, c i * α i|} := fun α hα ↦ by
    have hsum : rho0 m * ∑ i : Fin ℓ, α i * V i r = ∑ i : Fin ℓ, c i * α i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; ring
    rw [Set.mem_ofPred_eq] at hα ⊢; rw [X0_apply, hsum] at hα; exact hα.le
  have hrho_sq : rho0 m ^ 2 = (m : ℝ) ^ (6 / 19 : ℝ) * (Real.log m) ^ (-6 / 19 : ℝ) := by
    rw [rho0_def, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm_pos.le,
      ← Real.rpow_natCast ((Real.log m) ^ _), ← Real.rpow_mul hlog_pos.le]; norm_num
  have hsum_le : ∑ i : Fin ℓ, c i ^ 2 ≤ (100 : ℝ)⁻¹ * (Real.log m)⁻¹ := by
    have hm0 : (m : ℝ) ^ (6 / 19 : ℝ) * (m : ℝ) ^ (-6 / 19 : ℝ) = 1 := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hl1 : (Real.log m) ^ (-6 / 19 : ℝ) * (Real.log m) ^ (-13 / 19 : ℝ) =
        (Real.log m)⁻¹ := by
      rw [← Real.rpow_add hlog_pos]; norm_num; exact Real.rpow_neg_one _
    calc ∑ i : Fin ℓ, c i ^ 2 = rho0 m ^ 2 * ∑ i : Fin ℓ, V i r ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; ring
      _ ≤ rho0 m ^ 2 * ((100 : ℝ)⁻¹ * (m : ℝ) ^ (-6 / 19 : ℝ) * (Real.log m) ^ (-13 / 19 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sq_col_le hm hcol) (sq_nonneg _)
      _ = (100 : ℝ)⁻¹ * ((m : ℝ) ^ (6 / 19 : ℝ) * (m : ℝ) ^ (-6 / 19 : ℝ)) *
            ((Real.log m) ^ (-6 / 19 : ℝ) * (Real.log m) ^ (-13 / 19 : ℝ)) := by
          rw [hrho_sq]; ring
      _ = (100 : ℝ)⁻¹ * (Real.log m)⁻¹ := by rw [hm0, hl1]; ring
  have hu : 5 * Real.log m ≤ (1 / 3 : ℝ) ^ 2 / (2 * ((100 : ℝ)⁻¹ * (Real.log m)⁻¹)) := by
    have heq : (1 / 3 : ℝ) ^ 2 / (2 * ((100 : ℝ)⁻¹ * (Real.log m)⁻¹)) =
        (50 / 9 : ℝ) * Real.log m := by field_simp; norm_num
    linarith
  have hch := prodUnifMeasure_weighted_sum_chernoff_of_le c (by norm_num) hsum_le hu
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hch.trans_eq ?_)
  rw [show -(5 * Real.log m) = -((5 : ℕ) * Real.log m) by norm_num,
    exp_neg_mul_log m hm_pos 5]; ring

private lemma prob_X1_coord_gt_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : m₀ConstructX ≤ m)
    (lam α : Fin ℓ → ℝ) {r : Fin m}
    (hcol : Real.sqrt (∑ i : Fin ℓ, V i r ^ 2) ≤
      (10 : ℝ)⁻¹ * (m : ℝ) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-13 / 38 : ℝ)) :
    (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (1 / 6 : ℝ) < |X1 m V lam α β r|} ≤
      1 / (m : ℝ) ^ 5 := by
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith [one_lt_log_of_m0_le hm]
  let c : Fin ℓ → ℝ := fun i ↦ rho1 m * (if IsBad m V lam α i then V i r else 0)
  have hsub : {β : Fin ℓ → ℝ | (1 / 6 : ℝ) < |X1 m V lam α β r|} ⊆
      {β : Fin ℓ → ℝ | (1 / 6 : ℝ) ≤ |∑ i : Fin ℓ, c i * β i|} := fun β hβ ↦ by
    have hsum : rho1 m * ∑ i : Fin ℓ, (if IsBad m V lam α i then β i else 0) * V i r =
        ∑ i : Fin ℓ, c i * β i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; split_ifs <;> ring
    rw [Set.mem_ofPred_eq] at hβ ⊢; rw [X1_apply, hsum] at hβ; exact hβ.le
  have hcsq : ∑ i : Fin ℓ, c i ^ 2 ≤ rho1 m ^ 2 * ∑ i : Fin ℓ, V i r ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [c]; split_ifs
    · rw [mul_pow]
    · rw [mul_zero, zero_pow (by norm_num)]; positivity
  have hsum_le : ∑ i : Fin ℓ, c i ^ 2 ≤
      (100 : ℝ)⁻¹ * (m : ℝ) ^ (-4 / 19 : ℝ) * (Real.log m) ^ (-15 / 19 : ℝ) := by
    have hm_exp : (m : ℝ) ^ (2 / 19 : ℝ) * (m : ℝ) ^ (-6 / 19 : ℝ) =
        (m : ℝ) ^ (-4 / 19 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
    have hl_exp : (Real.log m) ^ (-2 / 19 : ℝ) * (Real.log m) ^ (-13 / 19 : ℝ) =
        (Real.log m) ^ (-15 / 19 : ℝ) := by rw [← Real.rpow_add hlog_pos]; norm_num
    calc ∑ i : Fin ℓ, c i ^ 2 ≤ rho1 m ^ 2 * ∑ i : Fin ℓ, V i r ^ 2 := hcsq
      _ ≤ rho1 m ^ 2 * ((100 : ℝ)⁻¹ * (m : ℝ) ^ (-6 / 19 : ℝ) * (Real.log m) ^ (-13 / 19 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sq_col_le hm hcol) (sq_nonneg _)
      _ = (100 : ℝ)⁻¹ * ((m : ℝ) ^ (2 / 19 : ℝ) * (m : ℝ) ^ (-6 / 19 : ℝ)) *
            ((Real.log m) ^ (-2 / 19 : ℝ) * (Real.log m) ^ (-13 / 19 : ℝ)) := by
          rw [rho1_sq_eq hm]; ring
      _ = (100 : ℝ)⁻¹ * (m : ℝ) ^ (-4 / 19 : ℝ) * (Real.log m) ^ (-15 / 19 : ℝ) := by
          rw [hm_exp, hl_exp]
  have hu : 5 * Real.log m + Real.log 2 ≤ (1 / 6 : ℝ) ^ 2 /
      (2 * ((100 : ℝ)⁻¹ * (m : ℝ) ^ (-4 / 19 : ℝ) * (Real.log m) ^ (-15 / 19 : ℝ))) := by
    have heq : (1 / 6 : ℝ) ^ 2 /
          (2 * ((100 : ℝ)⁻¹ * (m : ℝ) ^ (-4 / 19 : ℝ) * (Real.log m) ^ (-15 / 19 : ℝ))) =
        (25 / 18 : ℝ) * (m : ℝ) ^ (4 / 19 : ℝ) * (Real.log m) ^ (15 / 19 : ℝ) := by
      rw [show (-4 / 19 : ℝ) = -(4 / 19) by norm_num,
        show (-15 / 19 : ℝ) = -(15 / 19) by norm_num,
        Real.rpow_neg hm_pos.le, Real.rpow_neg hlog_pos.le]
      field_simp; norm_num
    linarith [hoeffding_X1_exponent_le hm]
  have hch := prodUnifMeasure_weighted_sum_chernoff_of_le c (by norm_num) hsum_le hu
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hch.trans_eq ?_)
  rw [neg_add, Real.exp_add, show -(5 * Real.log m) = -((5 : ℕ) * Real.log m) by norm_num,
    exp_neg_mul_log m hm_pos 5, Real.exp_neg, Real.exp_log (by norm_num)]
  field_simp

/-- High-probability `ℓ_∞`-bound `1 - 1 / m^2 ≤ P(‖X‖_∞ ≤ 1 / 2)` for the two-stage random
vector `X = X₀ + X₁` under `pairProdUnif ℓ`. -/
theorem prob_XVec_linf_le_half {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : m₀ConstructX ≤ m)
    (lam : Fin ℓ → ℝ)
    (hcol : ∀ j : Fin m, Real.sqrt (∑ i : Fin ℓ, V i j ^ 2) ≤
      (10 : ℝ)⁻¹ * (m : ℝ) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-13 / 38 : ℝ)) :
    1 - 1 / (m : ℝ) ^ 2 ≤
      (pairProdUnif ℓ).real
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | ∀ r : Fin m, |XVec m V lam ω r| ≤ 1 / 2} := by
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let A : Set (Fin ℓ → ℝ) := {α | ∀ r : Fin m, |X0 m V α r| ≤ 1 / 3}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋂ r : Fin m, {α : Fin ℓ → ℝ | |X0 m V α r| ≤ 1 / 3} by
      ext α; simp only [A, Set.mem_ofPred_eq, Set.mem_iInter]]
    exact MeasurableSet.iInter fun r ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_X0_apply m V r)) measurable_const
  have hA_bound : 1 - 2 / (m : ℝ) ^ 4 ≤ (prodUnifMeasure (Fin ℓ)).real A := by
    have hc : (prodUnifMeasure (Fin ℓ)).real Aᶜ ≤ 2 / (m : ℝ) ^ 4 := by
      rw [show Aᶜ = ⋃ r : Fin m, {α : Fin ℓ → ℝ | (1 / 3 : ℝ) < |X0 m V α r|} by ext α; simp [A]]
      calc (prodUnifMeasure (Fin ℓ)).real (⋃ r : Fin m, {α | (1 / 3 : ℝ) < |X0 m V α r|})
          ≤ ∑ r : Fin m, (prodUnifMeasure (Fin ℓ)).real {α | (1 / 3 : ℝ) < |X0 m V α r|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _r : Fin m, 2 / (m : ℝ) ^ 5 :=
            Finset.sum_le_sum fun r _ ↦ prob_X0_coord_gt_le hm (hcol r)
        _ = 2 / (m : ℝ) ^ 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    linarith [show (prodUnifMeasure (Fin ℓ)).real Aᶜ = 1 - (prodUnifMeasure (Fin ℓ)).real A by
      rw [measureReal_compl hA_meas, probReal_univ]]
  have hB_bound : ∀ α : Fin ℓ → ℝ, 1 - 1 / (m : ℝ) ^ 4 ≤
      (prodUnifMeasure (Fin ℓ)).real
        {β : Fin ℓ → ℝ | ∀ r : Fin m, |X1 m V lam α β r| ≤ 1 / 6} := by
    intro α
    let B : Set (Fin ℓ → ℝ) := {β | ∀ r : Fin m, |X1 m V lam α β r| ≤ 1 / 6}
    have hB_meas : MeasurableSet B := by
      rw [show B = ⋂ r : Fin m, {β : Fin ℓ → ℝ | |X1 m V lam α β r| ≤ 1 / 6} by
        ext β; simp only [B, Set.mem_ofPred_eq, Set.mem_iInter]]
      refine MeasurableSet.iInter fun r ↦ measurableSet_le (continuous_abs.measurable.comp ?_)
        measurable_const
      simp_rw [X1_apply]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      by_cases hb : IsBad m V lam α i
      · simp_rw [hb, ite_true]; exact (measurable_pi_apply i).mul measurable_const
      · simp_rw [hb, ite_false, zero_mul]; exact measurable_const
    have hc : (prodUnifMeasure (Fin ℓ)).real Bᶜ ≤ 1 / (m : ℝ) ^ 4 := by
      rw [show Bᶜ = ⋃ r : Fin m, {β : Fin ℓ → ℝ | (1 / 6 : ℝ) < |X1 m V lam α β r|} by
        ext β; simp [B]]
      calc (prodUnifMeasure (Fin ℓ)).real (⋃ r : Fin m, {β | (1 / 6 : ℝ) < |X1 m V lam α β r|})
          ≤ ∑ r : Fin m, (prodUnifMeasure (Fin ℓ)).real {β | (1 / 6 : ℝ) < |X1 m V lam α β r|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _r : Fin m, 1 / (m : ℝ) ^ 5 :=
            Finset.sum_le_sum fun r _ ↦ prob_X1_coord_gt_le hm lam α (hcol r)
        _ = 1 / (m : ℝ) ^ 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    linarith [show (prodUnifMeasure (Fin ℓ)).real Bᶜ = 1 - (prodUnifMeasure (Fin ℓ)).real B by
      rw [measureReal_compl hB_meas, probReal_univ]]
  let G : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) :=
    {ω | (∀ r : Fin m, |X0 m V ω.1 r| ≤ 1 / 3) ∧ (∀ r : Fin m, |X1 m V lam ω.1 ω.2 r| ≤ 1 / 6)}
  have hG_meas : MeasurableSet G := by
    rw [show G = Prod.fst ⁻¹' A ∩ ⋂ r : Fin m,
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | |X1 m V lam ω.1 ω.2 r| ≤ 1 / 6} by
      ext ω; simp only [G, A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_iInter]]
    exact (hA_meas.preimage measurable_fst).inter (MeasurableSet.iInter fun r ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_X1_apply m V lam r))
        measurable_const)
  have hG_sub : G ⊆ {ω | ∀ r : Fin m, |XVec m V lam ω r| ≤ 1 / 2} := fun ω ⟨h0, h1⟩ r ↦ by
    rw [XVec_apply]; exact (abs_add_le _ _).trans (by linarith [h0 r, h1 r])
  let cB : ℝ := 1 - 1 / (m : ℝ) ^ 4
  have hcB_nonneg : 0 ≤ cB := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    dsimp [cB]; linarith [div_le_one_of_le₀ hm1 (by positivity)]
  have hslice : ∀ α : Fin ℓ → ℝ, A.indicator (fun _ ↦ cB) α ≤
      (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ G} := fun α ↦ by
    by_cases hα : α ∈ A
    · rw [Set.indicator_of_mem hα]
      have heq : {β : Fin ℓ → ℝ | (α, β) ∈ G} =
          {β : Fin ℓ → ℝ | ∀ r : Fin m, |X1 m V lam α β r| ≤ 1 / 6} := by
        ext β; simp only [G, Set.mem_ofPred_eq, and_iff_right_iff_imp]; intro _; exact hα
      rw [heq]; exact hB_bound α
    · rw [Set.indicator_of_notMem hα]; exact measureReal_nonneg
  have hprod_ge : (prodUnifMeasure (Fin ℓ)).real A * cB ≤ (pairProdUnif ℓ).real G := by
    calc (prodUnifMeasure (Fin ℓ)).real A * cB
        = ∫ α : Fin ℓ → ℝ, A.indicator (fun _ ↦ cB) α ∂prodUnifMeasure (Fin ℓ) := by
          rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul]
      _ ≤ (pairProdUnif ℓ).real G :=
          integral_le_pairProdUnif_real hG_meas ((integrable_const cB).indicator hA_meas) hslice
  have hcomb : 1 - 1 / (m : ℝ) ^ 2 ≤ (1 - 2 / (m : ℝ) ^ 4) * cB := by
    dsimp [cB]
    have hm2 : (3 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hstep : 3 / (m : ℝ) ^ 4 ≤ 1 / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hm_pos 4) (pow_pos hm_pos 2)]; nlinarith [pow_pos hm_pos 2]
    have hnonneg2 : 0 ≤ 2 / (m : ℝ) ^ 8 := by positivity
    have hid : (1 - 2 / (m : ℝ) ^ 4) * (1 - 1 / (m : ℝ) ^ 4) =
        1 - 3 / (m : ℝ) ^ 4 + 2 / (m : ℝ) ^ 8 := by field_simp; ring
    linarith
  exact hcomb.trans ((mul_le_mul_of_nonneg_right hA_bound hcB_nonneg).trans
    (hprod_ge.trans (measureReal_mono hG_sub (measure_ne_top _ _))))

/-- Continuous Littlewood–Offord bound on `eventE1`:
`(prodUnifMeasure (Fin ℓ)).real (eventE1 m V lam j t) ≤ 40 * t * √(log m) / (ρ₀(m) * √(S_j))`. -/
theorem prob_eventE1_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : 2 ≤ m)
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ) (j : Fin ℓ)
    {t : ℝ} (ht : 0 ≤ t) :
    (prodUnifMeasure (Fin ℓ)).real (eventE1 m V lam j t) ≤
      40 * t * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt (SVal V j)) := by
  have hrho : 0 < rho0 m := rho0_pos hm
  have hS1 : 1 ≤ SVal V j := one_le_SVal (hrow j)
  let c : Fin ℓ → ℝ := fun i ↦ rho0 m * ∑ r : Fin m, V i r * V j r
  have hsum_eq : ∑ i : Fin ℓ, c i ^ 2 = rho0 m ^ 2 * SVal V j := by
    rw [SVal_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [c]
    rw [show ∑ r : Fin m, V i r * V j r = ∑ r : Fin m, V j r * V i r from
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _, mul_pow]
  have hsum_pos : 0 < ∑ i : Fin ℓ, c i ^ 2 := by rw [hsum_eq]; positivity
  have hset : eventE1 m V lam j t =
      {α : Fin ℓ → ℝ | |∑ i : Fin ℓ, c i * α i - lam j| ≤ 10 * t * Real.sqrt (Real.log m)} := by
    ext α; simp only [mem_eventE1_iff, Set.mem_ofPred_eq, X0_dot_eq]
    have heq : rho0 m * ∑ i : Fin ℓ, α i * ∑ r : Fin m, V i r * V j r =
        ∑ i : Fin ℓ, c i * α i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; ring
    rw [heq]
  rw [hset]
  have hlo := prodUnifMeasure_weighted_sum_abs_sub_le_le Finset.univ c hsum_pos (lam j)
    (t := 10 * t * Real.sqrt (Real.log m)) (by positivity)
  refine hlo.trans ?_
  have hsqrt_den : Real.sqrt ((∑ i : Fin ℓ, c i ^ 2) / 3) =
      rho0 m * Real.sqrt (SVal V j) / Real.sqrt 3 := by
    rw [hsum_eq, show rho0 m ^ 2 * SVal V j / 3 = rho0 m ^ 2 * (SVal V j / 3) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrho.le, Real.sqrt_div (by linarith)]; ring
  have hden_le : rho0 m * Real.sqrt (SVal V j) / 2 ≤
      Real.sqrt ((∑ i : Fin ℓ, c i ^ 2) / 3) := by
    rw [hsqrt_den]
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) hsqrt3
  calc 2 * (10 * t * Real.sqrt (Real.log m)) / Real.sqrt ((∑ i : Fin ℓ, c i ^ 2) / 3)
      ≤ 2 * (10 * t * Real.sqrt (Real.log m)) / (rho0 m * Real.sqrt (SVal V j) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    _ = 40 * t * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt (SVal V j)) := by ring

/-- Anti-concentration bound for `IsBad`:
`(prodUnifMeasure (Fin ℓ)).real {α | IsBad m V lam α i} ≤ 40 * √(log m) / (ρ₀(m) * √(S_i))`. -/
theorem prob_isBad_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : 2 ≤ m)
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ) (i : Fin ℓ) :
    (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | IsBad m V lam α i} ≤
      40 * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt (SVal V i)) := by
  have hset : {α : Fin ℓ → ℝ | IsBad m V lam α i} = eventE1 m V lam i 1 := by
    ext α; simp [isBad_iff, mem_eventE1_iff]
  rw [hset]; simpa using prob_eventE1_le hm hrow lam i (t := 1) zero_le_one

/-- For fixed `α` such that `j` is neither bad nor activated,
`P_β(IsClose m V lam (α, β) j) ≤ 2 / m^2`. -/
theorem prob_isClose_slice_of_not_bad_not_activated_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    {lam α : Fin ℓ → ℝ} {j : Fin ℓ} (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤ (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ))
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1)
    (hnb : ¬ IsBad m V lam α j) (hna : ¬ IsActivated m V lam α j) :
    (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | IsClose m V lam (α, β) j} ≤
      2 / (m : ℝ) ^ 2 := by
  classical
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog1 : (1 : ℝ) < Real.log (m : ℝ) := one_lt_log_of_m0_le hm
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  let d : ℝ := |∑ r : Fin m, X0 m V α r * V j r - lam j|
  have hd_gt : 10 * Real.sqrt (Real.log m) < d := by simpa [isBad_iff, d] using hnb
  have hex : ∃ h : ℕ, d ≤ 10 * (2 : ℝ) ^ h * Real.sqrt (Real.log m) := by
    have hsqrt_pos : 0 < 10 * Real.sqrt (Real.log m) := by positivity
    obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (d / (10 * Real.sqrt (Real.log m)))
      (by norm_num : (1 : ℝ) < 2)
    exact ⟨h, by linarith [(div_le_iff₀ hsqrt_pos).mp hh.le]⟩
  let h : ℕ := Nat.find hex
  have hh_spec : d ≤ 10 * (2 : ℝ) ^ h * Real.sqrt (Real.log m) := Nat.find_spec hex
  have hh_pos : 0 < h := by
    by_contra h0; have hz := Nat.eq_zero_of_not_pos h0
    rw [hz, pow_zero, mul_one] at hh_spec; linarith
  let t : ℝ := (2 : ℝ) ^ h
  have ht_ge2 : (2 : ℝ) ≤ t :=
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hh_pos
  have hd_lower : 5 * t * Real.sqrt (Real.log m) < d := by
    have hmin := Nat.find_min hex (Nat.sub_lt hh_pos zero_lt_one)
    push Not at hmin
    have hpow : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ (h - 1) := by
      conv_lhs => rw [show h = h - 1 + 1 from (Nat.sub_add_cancel hh_pos).symm, pow_succ']
    dsimp [t]; rw [hpow]; linarith
  have hvar_bound : (1 / 3 : ℝ) * rho1 m ^ 2 *
      ∑ i : Fin ℓ, (if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0) ≤
        t ^ 2 / 4 := by
    by_cases hceil : h ≤ ⌈Real.logb 2 m⌉₊
    · have hna_h : ¬ IsTActivated m V lam α j t := fun hact ↦ hna ⟨h, hceil, hact⟩
      rw [isTActivated_iff, mem_eventE1_iff, mem_eventE2_iff] at hna_h
      exact not_lt.mp fun he2 ↦ hna_h ⟨hh_spec, he2⟩
    · have hm_lt_t : (m : ℝ) < t := by
        have hlogb_lt : Real.logb 2 (m : ℝ) < (h : ℝ) :=
          (Nat.le_ceil _).trans_lt (by exact_mod_cast (not_le.mp hceil))
        calc (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
              (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
          _ < (2 : ℝ) ^ (h : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlogb_lt
          _ = t := by dsimp [t]; rw [Real.rpow_natCast]
      have hsum_le_ell :
          ∑ i : Fin ℓ, (if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0) ≤
            (ℓ : ℝ) := by
        calc ∑ i : Fin ℓ, (if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0)
            ≤ ∑ _i : Fin ℓ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              split_ifs with hb
              · rw [← sq_abs]
                exact (pow_le_pow_left₀ (abs_nonneg _)
                  (abs_sum_mul_le_one (hrow i) (hrow j)) 2).trans_eq (one_pow 2)
              · exact zero_le_one
          _ = (ℓ : ℝ) := by simp
      have hprod_le : (1 / 3 : ℝ) * rho1 m ^ 2 * (ℓ : ℝ) ≤ (m : ℝ) ^ 2 / 4 := by
        have hm_exp : (m : ℝ) ^ (2 / 19 : ℝ) * (m : ℝ) ^ (13 / 19 : ℝ) =
            (m : ℝ) ^ (15 / 19 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
        have hl_exp : (Real.log m) ^ (-2 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ) =
            (Real.log m) ^ (-34 / 19 : ℝ) := by rw [← Real.rpow_add hlog_pos]; norm_num
        have hm_pow2 : (m : ℝ) ^ (15 / 19 : ℝ) ≤ (m : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (m : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hl_le1 : (Real.log m) ^ (-34 / 19 : ℝ) ≤ 1 := by
          rw [← Real.rpow_zero (Real.log m)]
          exact Real.rpow_le_rpow_of_exponent_le hlog1.le (by norm_num)
        calc (1 / 3 : ℝ) * rho1 m ^ 2 * (ℓ : ℝ)
            ≤ (1 / 3 : ℝ) * rho1 m ^ 2 *
                ((10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) :=
              mul_le_mul_of_nonneg_left hℓ (by positivity)
          _ = ((1 / 3 : ℝ) * (10 : ℝ)⁻¹ ^ 10) *
                ((m : ℝ) ^ (2 / 19 : ℝ) * (m : ℝ) ^ (13 / 19 : ℝ)) *
                ((Real.log m) ^ (-2 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) := by
              rw [rho1_sq_eq hm]; ring
          _ = ((1 / 3 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (m : ℝ) ^ (15 / 19 : ℝ) *
                (Real.log m) ^ (-34 / 19 : ℝ) := by rw [hm_exp, hl_exp]
          _ ≤ ((1 / 3 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (m : ℝ) ^ 2 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm_pow2 (by positivity))
                hl_le1 (by positivity) (by positivity)
          _ ≤ (m : ℝ) ^ 2 / 4 := by nlinarith [pow_pos hm_pos 2]
      have hm2_lt : (m : ℝ) ^ 2 / 4 < t ^ 2 / 4 := by
        linarith [pow_lt_pow_left₀ hm_lt_t hm_pos.le (by norm_num : 2 ≠ 0)]
      exact (mul_le_mul_of_nonneg_left hsum_le_ell (by positivity)).trans (hprod_le.trans hm2_lt.le)
  let c : Fin ℓ → ℝ :=
    fun i ↦ rho1 m * (if IsBad m V lam α i then ∑ r : Fin m, V i r * V j r else 0)
  have hsub : {β : Fin ℓ → ℝ | IsClose m V lam (α, β) j} ⊆
      {β : Fin ℓ → ℝ | 2 * t * Real.sqrt (Real.log m) ≤ |∑ i : Fin ℓ, c i * β i|} := by
    intro β hβ
    rw [Set.mem_ofPred_eq, isClose_iff, XVec_dot_eq] at hβ
    have hX1 : ∑ r : Fin m, X1 m V lam α β r * V j r = ∑ i : Fin ℓ, c i * β i := by
      rw [X1_dot_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; split_ifs <;> ring
    have hid : ∑ r : Fin m, X0 m V α r * V j r - lam j =
        (∑ r : Fin m, X0 m V α r * V j r + ∑ r : Fin m, X1 m V lam α β r * V j r - lam j) -
          ∑ r : Fin m, X1 m V lam α β r * V j r := by ring
    have htri : d ≤ |∑ r : Fin m, X0 m V α r * V j r +
          ∑ r : Fin m, X1 m V lam α β r * V j r - lam j| +
        |∑ r : Fin m, X1 m V lam α β r * V j r| := by
      rw [show d = |∑ r : Fin m, X0 m V α r * V j r - lam j| from rfl, hid]
      exact abs_sub _ _
    have hge_5 : (5 * t - 5) * Real.sqrt (Real.log m) ≤ |∑ i : Fin ℓ, c i * β i| := by
      rw [← hX1]; linarith
    have h2t : 2 * t * Real.sqrt (Real.log m) ≤ (5 * t - 5) * Real.sqrt (Real.log m) := by
      nlinarith [Real.sqrt_nonneg (Real.log m)]
    exact Set.mem_ofPred_eq.mpr (h2t.trans hge_5)
  have hcsq_le : ∑ i : Fin ℓ, c i ^ 2 ≤ 3 * t ^ 2 / 4 := by
    have hcsq_eq : ∑ i : Fin ℓ, c i ^ 2 = rho1 m ^ 2 *
        ∑ i : Fin ℓ, (if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; split_ifs <;> ring
    linarith
  have hu : 2 * Real.log m ≤ (2 * t * Real.sqrt (Real.log m)) ^ 2 / (2 * (3 * t ^ 2 / 4)) := by
    have ht0 : t ≠ 0 := by linarith
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le]
    have heq : 4 * t ^ 2 * Real.log m / (2 * (3 * t ^ 2 / 4)) = (8 / 3 : ℝ) * Real.log m := by
      field_simp; norm_num
    linarith
  have hch := prodUnifMeasure_weighted_sum_chernoff_of_le c (by positivity) hcsq_le hu
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hch.trans_eq ?_)
  rw [show -(2 * Real.log m) = -((2 : ℕ) * Real.log m) by norm_num,
    exp_neg_mul_log m hm_pos 2]; ring

/-- Joint probability bound for indices that are not bad, not activated, and close:
`(pairProdUnif ℓ).real {ω | ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧`
`IsClose m V lam ω j} ≤ 2 / m^2`. -/
theorem prob_not_bad_not_activated_isClose_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤ (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ))
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ) (j : Fin ℓ) :
    (pairProdUnif ℓ).real
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
          ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j} ≤
      2 / (m : ℝ) ^ 2 := by
  let S : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) :=
    {ω | ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j}
  have hS_meas : MeasurableSet S :=
    ((measurableSet_isBad m V lam j).compl.preimage measurable_fst).inter
      (((measurableSet_isActivated m V lam j).compl.preimage measurable_fst).inter
        (measurableSet_isClose m V lam j))
  have hslice : ∀ α : Fin ℓ → ℝ,
      (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S} ≤ 2 / (m : ℝ) ^ 2 := fun α ↦ by
    by_cases hcond : ¬ IsBad m V lam α j ∧ ¬ IsActivated m V lam α j
    · have heq : {β : Fin ℓ → ℝ | (α, β) ∈ S} = {β : Fin ℓ → ℝ | IsClose m V lam (α, β) j} := by
        ext β; simp only [S, Set.mem_ofPred_eq, hcond.1, hcond.2, not_false_eq_true, true_and]
      rw [heq]; exact prob_isClose_slice_of_not_bad_not_activated_le hm hℓ hrow hcond.1 hcond.2
    · have hempty : {β : Fin ℓ → ℝ | (α, β) ∈ S} = ∅ := by
        ext β; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hmem ↦ hcond ⟨hmem.1, hmem.2.1⟩
      rw [hempty, measureReal_empty]; positivity
  calc (pairProdUnif ℓ).real S
      ≤ ∫ _α : Fin ℓ → ℝ, 2 / (m : ℝ) ^ 2 ∂prodUnifMeasure (Fin ℓ) :=
        pairProdUnif_real_le_integral hS_meas (integrable_const _) hslice
    _ = 2 / (m : ℝ) ^ 2 := by simp

private lemma prob_tActivated_and_close_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : m₀ConstructX ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1)
    (lam : Fin ℓ → ℝ) (j : Fin ℓ) (h : ℕ) :
    (pairProdUnif ℓ).real
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
          IsTActivated m V lam ω.1 j ((2 : ℝ) ^ h) ∧ IsClose m V lam ω j} ≤
      800 * Real.log m / (rho0 m * Real.sqrt (SVal V j)) := by
  have hm2 : 2 ≤ m := le_trans (by norm_num [m₀ConstructX_def]) hm
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith [one_lt_log_of_m0_le hm]
  let t : ℝ := (2 : ℝ) ^ h
  have ht_pos : 0 < t := by positivity
  let T : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) :=
    {ω | IsTActivated m V lam ω.1 j t ∧ IsClose m V lam ω j}
  have hT_meas : MeasurableSet T :=
    ((measurableSet_isTActivated m V lam j t).preimage measurable_fst).inter
      (measurableSet_isClose m V lam j)
  let bound : ℝ := 20 * Real.sqrt (Real.log m) / t
  have hbound_nonneg : 0 ≤ bound := by positivity
  have hslice : ∀ α : Fin ℓ → ℝ,
      (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ T} ≤
        (eventE1 m V lam j t).indicator (fun _ ↦ bound) α := fun α ↦ by
    by_cases hact : IsTActivated m V lam α j t
    · rw [Set.indicator_of_mem hact.1]
      have he12 := hact.2; rw [mem_eventE2_iff] at he12
      let c : Fin ℓ → ℝ :=
        fun i ↦ rho1 m * (if IsBad m V lam α i then ∑ r : Fin m, V i r * V j r else 0)
      have hsum : ∑ i : Fin ℓ, c i ^ 2 = rho1 m ^ 2 *
          ∑ i : Fin ℓ, if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [c]; split_ifs <;> ring
      have hcsq : (∑ i : Fin ℓ, c i ^ 2) / 3 = (1 / 3 : ℝ) * rho1 m ^ 2 *
          ∑ i : Fin ℓ, if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0 := by
        rw [hsum]; ring
      have hvar_gt : t ^ 2 / 4 < (∑ i : Fin ℓ, c i ^ 2) / 3 := by linarith
      have hsum_pos : 0 < ∑ i : Fin ℓ, c i ^ 2 := by linarith [show 0 < t ^ 2 / 4 by positivity]
      have hsub : {β : Fin ℓ → ℝ | (α, β) ∈ T} ⊆
          {β : Fin ℓ → ℝ |
            |∑ i : Fin ℓ, c i * β i - (lam j - ∑ r : Fin m, X0 m V α r * V j r)| ≤
              5 * Real.sqrt (Real.log m)} := fun β hβ ↦ by
        have hclose : IsClose m V lam (α, β) j := hβ.2
        rw [isClose_iff, XVec_dot_eq] at hclose
        have hX1 : ∑ r : Fin m, X1 m V lam α β r * V j r = ∑ i : Fin ℓ, c i * β i := by
          rw [X1_dot_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [c]; split_ifs <;> ring
        have heq : ∑ i : Fin ℓ, c i * β i - (lam j - ∑ r : Fin m, X0 m V α r * V j r) =
            ∑ r : Fin m, X0 m V α r * V j r + ∑ r : Fin m, X1 m V lam α β r * V j r - lam j := by
          rw [← hX1]; ring
        rw [Set.mem_ofPred_eq, heq]; exact hclose
      have hlo := prodUnifMeasure_weighted_sum_abs_sub_le_le Finset.univ c hsum_pos
        (lam j - ∑ r : Fin m, X0 m V α r * V j r) (t := 5 * Real.sqrt (Real.log m)) (by positivity)
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hlo.trans ?_)
      have hsqrt_ge : t / 2 ≤ Real.sqrt ((∑ i : Fin ℓ, c i ^ 2) / 3) := by
        rw [show t / 2 = Real.sqrt (t ^ 2 / 4) by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ht_pos.le,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hvar_gt.le
      calc 2 * (5 * Real.sqrt (Real.log m)) / Real.sqrt ((∑ i : Fin ℓ, c i ^ 2) / 3)
          ≤ 2 * (5 * Real.sqrt (Real.log m)) / (t / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
        _ = bound := by dsimp [bound]; ring
    · have hempty : {β : Fin ℓ → ℝ | (α, β) ∈ T} = ∅ := by
        ext β; simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hmem ↦ hact hmem.1
      rw [hempty, measureReal_empty]
      exact Set.indicator_apply_nonneg fun _ ↦ hbound_nonneg
  have he1 := prob_eventE1_le hm2 hrow lam j ht_pos.le
  calc (pairProdUnif ℓ).real T
      ≤ ∫ α : Fin ℓ → ℝ, (eventE1 m V lam j t).indicator (fun _ ↦ bound) α
          ∂prodUnifMeasure (Fin ℓ) := pairProdUnif_real_le_integral hT_meas
            ((integrable_const bound).indicator (measurableSet_eventE1 m V lam j t)) hslice
    _ = (prodUnifMeasure (Fin ℓ)).real (eventE1 m V lam j t) * bound := by
        rw [integral_indicator (measurableSet_eventE1 m V lam j t), setIntegral_const, smul_eq_mul]
    _ ≤ (40 * t * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt (SVal V j))) * bound :=
        mul_le_mul_of_nonneg_right he1 hbound_nonneg
    _ = 800 * Real.log m / (rho0 m * Real.sqrt (SVal V j)) := by
        dsimp [bound]; have ht0 : t ≠ 0 := ht_pos.ne'
        rw [show (40 * t * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt (SVal V j))) *
            (20 * Real.sqrt (Real.log m) / t) =
            800 * (Real.sqrt (Real.log m)) ^ 2 / (rho0 m * Real.sqrt (SVal V j)) by
          field_simp; ring, Real.sq_sqrt hlog_pos.le]

/-- Joint probability bound for indices that are activated and close:
`(pairProdUnif ℓ).real {ω | IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j} ≤`
`1600 * (log m)^2 / (ρ₀(m) * √(S_j))`. -/
theorem prob_activated_and_close_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : m₀ConstructX ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1)
    (lam : Fin ℓ → ℝ) (j : Fin ℓ) :
    (pairProdUnif ℓ).real
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
          IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j} ≤
      1600 * (Real.log m) ^ 2 / (rho0 m * Real.sqrt (SVal V j)) := by
  have hm2 : 2 ≤ m := le_trans (by norm_num [m₀ConstructX_def]) hm
  have hrho : 0 < rho0 m := rho0_pos hm2
  have hS1 : 1 ≤ SVal V j := one_le_SVal (hrow j)
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith [one_lt_log_of_m0_le hm]
  let N : ℕ := ⌈Real.logb 2 (m : ℝ)⌉₊ + 1
  have hset : {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
        IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j} =
      ⋃ h ∈ Finset.range N,
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
          IsTActivated m V lam ω.1 j ((2 : ℝ) ^ h) ∧ IsClose m V lam ω j} := by
    ext ω
    simp only [N, isActivated_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      exists_prop, Nat.lt_succ_iff]
    tauto
  rw [hset]
  calc (pairProdUnif ℓ).real (⋃ h ∈ Finset.range N,
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
            IsTActivated m V lam ω.1 j ((2 : ℝ) ^ h) ∧ IsClose m V lam ω j})
      ≤ ∑ h ∈ Finset.range N, (pairProdUnif ℓ).real
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
            IsTActivated m V lam ω.1 j ((2 : ℝ) ^ h) ∧ IsClose m V lam ω j} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Finset.range N, 800 * Real.log m / (rho0 m * Real.sqrt (SVal V j)) :=
        Finset.sum_le_sum fun h _ ↦ prob_tActivated_and_close_le hm hrow lam j h
    _ = (N : ℝ) * (800 * Real.log m / (rho0 m * Real.sqrt (SVal V j))) := by simp [nsmul_eq_mul]
    _ ≤ (2 * Real.log m) * (800 * Real.log m / (rho0 m * Real.sqrt (SVal V j))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := ceil_logb_two_add_one_le hm; push_cast [N]; exact this
    _ = 1600 * (Real.log m) ^ 2 / (rho0 m * Real.sqrt (SVal V j)) := by ring

/-- Five-way case partition for every index `j : Fin ℓ` and any outcome `α`:
`j` is (1) bad, (2) not bad and not activated, (3) activated and heavy,
(4) light and near bad, or (5) activated and not near bad. -/
theorem close_categories (m : ℕ) {ℓ : ℕ} (V : Fin ℓ → Fin m → ℝ) (lam : Fin ℓ → ℝ)
    (α : Fin ℓ → ℝ) (j : Fin ℓ) :
    IsBad m V lam α j ∨
    (¬ IsBad m V lam α j ∧ ¬ IsActivated m V lam α j) ∨
    (IsActivated m V lam α j ∧ IsHeavy m V j) ∨
    (IsLight m V j ∧ IsNearBad m V lam α j) ∨
    (IsActivated m V lam α j ∧ ¬ IsNearBad m V lam α j) := by
  by_cases hb : IsBad m V lam α j
  · exact Or.inl hb
  · by_cases ha : IsActivated m V lam α j
    · by_cases hh : IsHeavy m V j
      · exact Or.inr (Or.inr (Or.inl ⟨ha, hh⟩))
      · by_cases hnb : IsNearBad m V lam α j
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, hnb⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hnb⟩)))
    · exact Or.inr (Or.inl ⟨hb, ha⟩)

end ProbabilityBounds

end Papers.arxiv_2510_16592

end
