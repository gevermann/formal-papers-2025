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

public import Papers.arxiv_2510_16592.ConstructX.AlmostIndep
public import Papers.arxiv_2510_16592.ConstructX.BadAndNearBad
public import Papers.arxiv_2510_16592.ConstructX.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction of a Point Far From Most Hyperplanes

This module completes Section 4 and Section 5 of Sauermann and Xu ("Improved lower bound for
hypercube edge slicing", `arXiv:2510.16592`) under standard Lean axioms, combining the five-case
analysis of close hyperplane indices into the expected-size bound `expected_isClose_card_le` and
deriving the deterministic point-existence statement `exists_linf_le_half_card_isClose_le`.

## Main declarations

* `expected_isClose_card_le`: expected number of close indices under `pairProdUnif ℓ` is at most
  `√m / 400`.
* `exists_linf_le_half_card_isClose_le`: existence of `X : Fin m → ℝ` with `|X r| ≤ 1 / 2` for all
  `r` and at most `√m / 200` close hyperplane indices `i : Fin ℓ`.

## Source correspondence

* Expected number of close indices (`prop:expected-size-F` in `main.tex`):
  `expected_isClose_card_le`.
* Existence of a point far from most hyperplanes (`prop:construct-X` in `main.tex`):
  `exists_linf_le_half_card_isClose_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16592

open MeasureTheory ProbabilityTheory
open scoped Finset

/-! ### Private Measure and Exponent Helpers -/

section Helpers

private lemma card_filter_eq_sum_indicator {ℓ : ℕ}
    (P : Fin ℓ → (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → Prop)
    [∀ ω, DecidablePred fun j ↦ P j ω] :
    (fun ω ↦ ((Finset.univ.filter fun j ↦ P j ω).card : ℝ)) =
      fun ω ↦ ∑ j : Fin ℓ, {ω' | P j ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  ext ω
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : P j ω <;> simp [hj]

private lemma measurable_card_filter {ℓ : ℕ}
    (P : Fin ℓ → (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → Prop)
    [∀ ω, DecidablePred fun j ↦ P j ω]
    (hP : ∀ j : Fin ℓ, MeasurableSet {ω | P j ω}) :
    Measurable fun ω ↦ ((Finset.univ.filter fun j ↦ P j ω).card : ℝ) := by
  rw [card_filter_eq_sum_indicator P]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator (hP j)

private lemma integrable_card_filter_pairProdUnif {ℓ : ℕ}
    (P : Fin ℓ → (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → Prop)
    [∀ ω, DecidablePred fun j ↦ P j ω]
    (hP : ∀ j : Fin ℓ, MeasurableSet {ω | P j ω}) :
    Integrable (fun ω ↦ ((Finset.univ.filter fun j ↦ P j ω).card : ℝ)) (pairProdUnif ℓ) := by
  rw [card_filter_eq_sum_indicator P]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hP j)

private lemma expected_not_bad_not_activated_isClose_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ))
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    [∀ ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ),
      DecidablePred fun j ↦
        ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j] :
    ∫ ω, ((Finset.univ.filter fun j ↦
          ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j).card : ℝ)
        ∂pairProdUnif ℓ ≤
      (ℓ : ℝ) * (2 / (m : ℝ) ^ 2) := by
  have hmeas : ∀ j : Fin ℓ, MeasurableSet
      {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
        ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j} :=
    fun j ↦ ((measurableSet_isBad m V lam j).compl.preimage measurable_fst).inter
      (((measurableSet_isActivated m V lam j).compl.preimage measurable_fst).inter
        (measurableSet_isClose m V lam j))
  rw [integral_card_filter_pairProdUnif_eq
    (fun j ω ↦ ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j)
    hmeas]
  calc ∑ j : Fin ℓ, (pairProdUnif ℓ).real
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
            ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j}
      ≤ ∑ _j : Fin ℓ, 2 / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ prob_not_bad_not_activated_isClose_le hm hℓ hrow lam j
    _ = (ℓ : ℝ) * (2 / (m : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma two_le_of_m0_le {m : ℕ} (hm : m₀ConstructX ≤ m) : 2 ≤ m :=
  le_trans (by norm_num [m₀ConstructX_def]) hm

private lemma one_le_cast_of_m0_le {m : ℕ} (hm : m₀ConstructX ≤ m) : (1 : ℝ) ≤ (m : ℝ) := by
  exact_mod_cast le_trans (by norm_num [m₀ConstructX_def]) hm

private lemma pos_cast_of_m0_le {m : ℕ} (hm : m₀ConstructX ≤ m) : (0 : ℝ) < (m : ℝ) := by
  linarith [one_le_cast_of_m0_le hm]

private lemma log_pos_of_m0_le {m : ℕ} (hm : m₀ConstructX ≤ m) : 0 < Real.log (m : ℝ) := by
  linarith [one_lt_log_of_m0_le hm]

private lemma term_bad_isClose_le {m ℓ : ℕ} (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) :
    800 * (ℓ : ℝ) * Real.log m / (rho0 m * rho1 m) ≤
      8 * (10 : ℝ)⁻¹ ^ 8 * Real.sqrt (m : ℝ) := by
  have hm_pos := pos_cast_of_m0_le hm
  have hlog_pos := log_pos_of_m0_le hm
  have hrho0 : 0 < rho0 m := rho0_pos (two_le_of_m0_le hm)
  have hrho1 : 0 < rho1 m := rho1_pos (two_le_of_m0_le hm)
  have hm_rpow : (m : ℝ) ^ (13 / 19 : ℝ) / ((m : ℝ) ^ (3 / 19 : ℝ) * (m : ℝ) ^ (1 / 19 : ℝ)) =
      (m : ℝ) ^ (9 / 19 : ℝ) := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_sub hm_pos]; norm_num
  have hlog_rpow : (Real.log m) ^ (-32 / 19 : ℝ) * Real.log m /
        ((Real.log m) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-1 / 19 : ℝ)) =
      (Real.log m) ^ (-9 / 19 : ℝ) := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (Real.log m)]
    rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos, ← Real.rpow_sub hlog_pos]; norm_num
  have hm_sqrt : (m : ℝ) ^ (9 / 19 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_cast_of_m0_le hm) (by norm_num)
  have hlog_le1 : (Real.log m) ^ (-9 / 19 : ℝ) ≤ 1 := by
    rw [← Real.rpow_zero (Real.log m)]
    exact Real.rpow_le_rpow_of_exponent_le (one_lt_log_of_m0_le hm).le (by norm_num)
  calc 800 * (ℓ : ℝ) * Real.log m / (rho0 m * rho1 m)
      ≤ 800 * ((10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) *
            Real.log m / (rho0 m * rho1 m) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ (by norm_num)) hlog_pos.le)
            (by positivity)
    _ = (800 * (10 : ℝ)⁻¹ ^ 10) *
            ((m : ℝ) ^ (13 / 19 : ℝ) / ((m : ℝ) ^ (3 / 19 : ℝ) * (m : ℝ) ^ (1 / 19 : ℝ))) *
            ((Real.log m) ^ (-32 / 19 : ℝ) * Real.log m /
              ((Real.log m) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-1 / 19 : ℝ))) := by
          rw [rho0_def, rho1_def]; ring
    _ = (8 * (10 : ℝ)⁻¹ ^ 8) * (m : ℝ) ^ (9 / 19 : ℝ) * (Real.log m) ^ (-9 / 19 : ℝ) := by
          rw [hm_rpow, hlog_rpow]; norm_num
    _ ≤ (8 * (10 : ℝ)⁻¹ ^ 8) * Real.sqrt (m : ℝ) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_sqrt (by positivity)) hlog_le1
            (by positivity) (by positivity)
    _ = 8 * (10 : ℝ)⁻¹ ^ 8 * Real.sqrt (m : ℝ) := by ring

private lemma term_not_bad_not_activated_isClose_le {m ℓ : ℕ} (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) :
    (ℓ : ℝ) * (2 / (m : ℝ) ^ 2) ≤ (10 : ℝ)⁻¹ ^ 8 * Real.sqrt (m : ℝ) := by
  have hm_pos := pos_cast_of_m0_le hm
  have hm_pow : (m : ℝ) ^ (13 / 19 : ℝ) ≤ (m : ℝ) := by
    calc (m : ℝ) ^ (13 / 19 : ℝ)
        ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_cast_of_m0_le hm) (by norm_num)
      _ = (m : ℝ) := Real.rpow_one _
  have hlog_le1 : (Real.log m) ^ (-32 / 19 : ℝ) ≤ 1 := by
    rw [← Real.rpow_zero (Real.log m)]
    exact Real.rpow_le_rpow_of_exponent_le (one_lt_log_of_m0_le hm).le (by norm_num)
  have hℓ_le_m : (ℓ : ℝ) ≤ (m : ℝ) := by
    calc (ℓ : ℝ)
        ≤ (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ) := hℓ
      _ ≤ 1 * (m : ℝ) * 1 :=
          mul_le_mul (mul_le_mul (by norm_num) hm_pow (by positivity) (by norm_num)) hlog_le1
            (by positivity) (by positivity)
      _ = (m : ℝ) := by ring
  calc (ℓ : ℝ) * (2 / (m : ℝ) ^ 2)
      ≤ (m : ℝ) * (2 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hℓ_le_m (by positivity)
    _ = 2 / (m : ℝ) := by field_simp
    _ ≤ (10 : ℝ)⁻¹ ^ 8 * Real.sqrt (m : ℝ) := two_div_le_ten_neg_eight_mul_sqrt hm

private lemma term_heavy_isClose_le {m ℓ : ℕ} (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) :
    1600 * (ℓ : ℝ) * (Real.log m) ^ 2 / (rho0 m * deltaParam m) ≤
      2 * (10 : ℝ)⁻¹ ^ 7 * Real.sqrt (m : ℝ) := by
  have hm_pos := pos_cast_of_m0_le hm
  have hlog_pos := log_pos_of_m0_le hm
  have hrho0 : 0 < rho0 m := rho0_pos (two_le_of_m0_le hm)
  have hdelta : 0 < deltaParam m := deltaParam_pos (two_le_of_m0_le hm)
  have hm_rpow : (m : ℝ) ^ (13 / 19 : ℝ) / ((m : ℝ) ^ (3 / 19 : ℝ) * (m : ℝ) ^ (1 / 38 : ℝ)) =
      Real.sqrt (m : ℝ) := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_sub hm_pos, Real.sqrt_eq_rpow]; norm_num
  have hlog_rpow : (Real.log m) ^ (-32 / 19 : ℝ) * (Real.log m) ^ 2 /
        ((Real.log m) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (9 / 19 : ℝ)) = 1 := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_natCast]
    rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos, ← Real.rpow_sub hlog_pos]; norm_num
  calc 1600 * (ℓ : ℝ) * (Real.log m) ^ 2 / (rho0 m * deltaParam m)
      ≤ 1600 * ((10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) *
            (Real.log m) ^ 2 / (rho0 m * deltaParam m) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ (by norm_num))
              (sq_nonneg _))
            (by positivity)
    _ = (1600 * (10 : ℝ)⁻¹ ^ 10) *
            ((m : ℝ) ^ (13 / 19 : ℝ) / ((m : ℝ) ^ (3 / 19 : ℝ) * (m : ℝ) ^ (1 / 38 : ℝ))) *
            ((Real.log m) ^ (-32 / 19 : ℝ) * (Real.log m) ^ 2 /
              ((Real.log m) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (9 / 19 : ℝ))) := by
          rw [rho0_def, deltaParam_def]; ring
    _ = (1600 * (10 : ℝ)⁻¹ ^ 10) * Real.sqrt (m : ℝ) := by rw [hm_rpow, hlog_rpow, mul_one]
    _ ≤ 2 * (10 : ℝ)⁻¹ ^ 7 * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

private lemma term_light_isNearBad_isClose_le {m ℓ : ℕ} (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) :
    2000 * deltaParam m * (ℓ : ℝ) * Real.log m / (rho0 m * rho1 m) ≤
      2 * (10 : ℝ)⁻¹ ^ 7 * Real.sqrt (m : ℝ) := by
  have hm_pos := pos_cast_of_m0_le hm
  have hlog_pos := log_pos_of_m0_le hm
  have hrho0 : 0 < rho0 m := rho0_pos (two_le_of_m0_le hm)
  have hrho1 : 0 < rho1 m := rho1_pos (two_le_of_m0_le hm)
  have hdelta : 0 < deltaParam m := deltaParam_pos (two_le_of_m0_le hm)
  have hm_rpow : (m : ℝ) ^ (1 / 38 : ℝ) * (m : ℝ) ^ (13 / 19 : ℝ) /
        ((m : ℝ) ^ (3 / 19 : ℝ) * (m : ℝ) ^ (1 / 19 : ℝ)) = Real.sqrt (m : ℝ) := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_sub hm_pos, Real.sqrt_eq_rpow]
    norm_num
  have hlog_rpow : (Real.log m) ^ (9 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ) * Real.log m /
        ((Real.log m) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-1 / 19 : ℝ)) = 1 := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (Real.log m)]
    rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos,
      ← Real.rpow_sub hlog_pos]
    norm_num
  calc 2000 * deltaParam m * (ℓ : ℝ) * Real.log m / (rho0 m * rho1 m)
      ≤ 2000 * deltaParam m *
            ((10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) *
            Real.log m / (rho0 m * rho1 m) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ (by positivity)) hlog_pos.le)
            (by positivity)
    _ = (2000 * (10 : ℝ)⁻¹ ^ 10) *
            ((m : ℝ) ^ (1 / 38 : ℝ) * (m : ℝ) ^ (13 / 19 : ℝ) /
              ((m : ℝ) ^ (3 / 19 : ℝ) * (m : ℝ) ^ (1 / 19 : ℝ))) *
            ((Real.log m) ^ (9 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ) * Real.log m /
              ((Real.log m) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-1 / 19 : ℝ))) := by
          rw [deltaParam_def, rho0_def, rho1_def]; ring
    _ = 2 * (10 : ℝ)⁻¹ ^ 7 * Real.sqrt (m : ℝ) := by
          rw [hm_rpow, hlog_rpow, mul_one]; norm_num

private lemma term_activated_not_isNearBad_isClose_le {m ℓ : ℕ} (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) :
    (10 : ℝ) ^ 5 * rho1 m * (ℓ : ℝ) * (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 5 * Real.sqrt (m : ℝ) := by
  have hm_pos := pos_cast_of_m0_le hm
  have hlog_pos := log_pos_of_m0_le hm
  have hrho0 : 0 < rho0 m := rho0_pos (two_le_of_m0_le hm)
  have hrho1 : 0 < rho1 m := rho1_pos (two_le_of_m0_le hm)
  have hrho0_pow : rho0 m ^ (3 / 2 : ℝ) =
      (m : ℝ) ^ (9 / 38 : ℝ) * (Real.log m) ^ (-9 / 38 : ℝ) := by
    rw [rho0_def,
      Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hlog_pos.le _),
      ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hlog_pos.le]
    norm_num
  have hm_rpow : (m : ℝ) ^ (1 / 19 : ℝ) * (m : ℝ) ^ (13 / 19 : ℝ) / (m : ℝ) ^ (9 / 38 : ℝ) =
      Real.sqrt (m : ℝ) := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_sub hm_pos, Real.sqrt_eq_rpow]; norm_num
  have hlog_rpow : (Real.log m) ^ (-1 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ) *
        (Real.log m) ^ (3 / 2 : ℝ) / (Real.log m) ^ (-9 / 38 : ℝ) = 1 := by
    rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos, ← Real.rpow_sub hlog_pos]; norm_num
  calc (10 : ℝ) ^ 5 * rho1 m * (ℓ : ℝ) * (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ)
      ≤ (10 : ℝ) ^ 5 * rho1 m *
            ((10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ)) *
            (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ (by positivity))
              (by positivity))
            (by positivity)
    _ = ((10 : ℝ) ^ 5 * (10 : ℝ)⁻¹ ^ 10) *
            ((m : ℝ) ^ (1 / 19 : ℝ) * (m : ℝ) ^ (13 / 19 : ℝ) / (m : ℝ) ^ (9 / 38 : ℝ)) *
            ((Real.log m) ^ (-1 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ) *
              (Real.log m) ^ (3 / 2 : ℝ) / (Real.log m) ^ (-9 / 38 : ℝ)) := by
          rw [rho1_def, hrho0_pow]; ring
    _ = (10 : ℝ)⁻¹ ^ 5 * Real.sqrt (m : ℝ) := by
          rw [hm_rpow, hlog_rpow, mul_one]; norm_num

end Helpers

/-! ### Main Propositions -/

section MainPropositions

/-- Expected number of close hyperplane indices under `pairProdUnif ℓ` is at most
`Real.sqrt (m : ℝ) / 400`. -/
theorem expected_isClose_card_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ))
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    [∀ ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ), DecidablePred fun j ↦ IsClose m V lam ω j] :
    ∫ ω, ((Finset.univ.filter fun j ↦ IsClose m V lam ω j).card : ℝ) ∂pairProdUnif ℓ ≤
      Real.sqrt (m : ℝ) / 400 := by
  classical
  have hm2 : 2 ≤ m := le_trans (by norm_num [m₀ConstructX_def]) hm
  let f1 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ := fun ω ↦
    ((Finset.univ.filter fun j ↦ IsBad m V lam ω.1 j ∧ IsClose m V lam ω j).card : ℝ)
  let f2 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ := fun ω ↦
    ((Finset.univ.filter fun j ↦
      ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j).card : ℝ)
  let f3 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ := fun ω ↦
    ((Finset.univ.filter fun j ↦
      IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j).card : ℝ)
  let f4 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ := fun ω ↦
    ((Finset.univ.filter fun j ↦
      IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j).card : ℝ)
  let f5 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ := fun ω ↦
    ((Finset.univ.filter fun j ↦
      IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j).card : ℝ)
  have hf_int : Integrable
      (fun ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
        ((Finset.univ.filter fun j ↦ IsClose m V lam ω j).card : ℝ))
      (pairProdUnif ℓ) :=
    integrable_card_filter_pairProdUnif (fun j ω ↦ IsClose m V lam ω j)
      (measurableSet_isClose m V lam)
  have hf1_int : Integrable f1 (pairProdUnif ℓ) :=
    integrable_card_filter_pairProdUnif
      (fun j ω ↦ IsBad m V lam ω.1 j ∧ IsClose m V lam ω j)
      fun j ↦ ((measurableSet_isBad m V lam j).preimage measurable_fst).inter
        (measurableSet_isClose m V lam j)
  have hf2_int : Integrable f2 (pairProdUnif ℓ) :=
    integrable_card_filter_pairProdUnif
      (fun j ω ↦ ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j)
      fun j ↦ ((measurableSet_isBad m V lam j).compl.preimage measurable_fst).inter
        (((measurableSet_isActivated m V lam j).compl.preimage measurable_fst).inter
          (measurableSet_isClose m V lam j))
  have hf3_int : Integrable f3 (pairProdUnif ℓ) :=
    integrable_card_filter_pairProdUnif
      (fun j ω ↦ IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j)
      fun j ↦ ((measurableSet_isActivated m V lam j).preimage measurable_fst).inter
        ((MeasurableSet.const (IsHeavy m V j)).inter (measurableSet_isClose m V lam j))
  have hf4_int : Integrable f4 (pairProdUnif ℓ) :=
    integrable_card_filter_pairProdUnif
      (fun j ω ↦ IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j)
      fun j ↦ (MeasurableSet.const (IsLight m V j)).inter
        (((measurableSet_isNearBad m V lam j).preimage measurable_fst).inter
          (measurableSet_isClose m V lam j))
  have hf5_int : Integrable f5 (pairProdUnif ℓ) :=
    integrable_card_filter_pairProdUnif
      (fun j ω ↦ IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j)
      fun j ↦ ((measurableSet_isActivated m V lam j).preimage measurable_fst).inter
        (((measurableSet_isNearBad m V lam j).compl.preimage measurable_fst).inter
          (measurableSet_isClose m V lam j))
  have hpoint : ∀ ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ),
      ((Finset.univ.filter fun j ↦ IsClose m V lam ω j).card : ℝ) ≤
        f1 ω + f2 ω + f3 ω + f4 ω + f5 ω := fun ω ↦ by
    let F := Finset.univ.filter fun j ↦ IsClose m V lam ω j
    let F1 := Finset.univ.filter fun j ↦ IsBad m V lam ω.1 j ∧ IsClose m V lam ω j
    let F2 := Finset.univ.filter fun j ↦
      ¬ IsBad m V lam ω.1 j ∧ ¬ IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j
    let F3 := Finset.univ.filter fun j ↦
      IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j
    let F4 := Finset.univ.filter fun j ↦
      IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j
    let F5 := Finset.univ.filter fun j ↦
      IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j
    have hsub : F ⊆ F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 := by
      intro j hj
      have hclose : IsClose m V lam ω j := (Finset.mem_filter.mp hj).2
      rcases close_categories m V lam ω.1 j with h | h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h, hclose⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.1, h.2, hclose⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.1, h.2, hclose⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.1, h.2, hclose⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.1, h.2, hclose⟩)
    have hcard_nat : F.card ≤ F1.card + F2.card + F3.card + F4.card + F5.card := by
      calc F.card
          ≤ (F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5).card := Finset.card_le_card hsub
        _ ≤ (F1 ∪ F2 ∪ F3 ∪ F4).card + F5.card := Finset.card_union_le _ _
        _ ≤ (F1 ∪ F2 ∪ F3).card + F4.card + F5.card := by
            linarith [Finset.card_union_le (F1 ∪ F2 ∪ F3) F4]
        _ ≤ (F1 ∪ F2).card + F3.card + F4.card + F5.card := by
            linarith [Finset.card_union_le (F1 ∪ F2) F3]
        _ ≤ F1.card + F2.card + F3.card + F4.card + F5.card := by
            linarith [Finset.card_union_le F1 F2]
    dsimp only [f1, f2, f3, f4, f5]
    exact_mod_cast hcard_nat
  have h1 : ∫ ω, f1 ω ∂pairProdUnif ℓ ≤ 8 * (10 : ℝ)⁻¹ ^ 8 * Real.sqrt (m : ℝ) :=
    (expected_isBad_and_isClose_le hm2 hrow lam).trans (term_bad_isClose_le hm hℓ)
  have h2 : ∫ ω, f2 ω ∂pairProdUnif ℓ ≤ (10 : ℝ)⁻¹ ^ 8 * Real.sqrt (m : ℝ) :=
    (expected_not_bad_not_activated_isClose_le hm hℓ hrow lam).trans
      (term_not_bad_not_activated_isClose_le hm hℓ)
  have h3 : ∫ ω, f3 ω ∂pairProdUnif ℓ ≤ 2 * (10 : ℝ)⁻¹ ^ 7 * Real.sqrt (m : ℝ) :=
    (expected_isActivated_isHeavy_isClose_le hm hrow lam).trans (term_heavy_isClose_le hm hℓ)
  have h4 : ∫ ω, f4 ω ∂pairProdUnif ℓ ≤ 2 * (10 : ℝ)⁻¹ ^ 7 * Real.sqrt (m : ℝ) :=
    (expected_isLight_isNearBad_isClose_le hm2 hrow lam).trans
      (term_light_isNearBad_isClose_le hm hℓ)
  have h5_eq : (fun ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦ f5 ω) =
      fun ω ↦ (Set.ncard {j : Fin ℓ |
        IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} : ℝ) := by
    ext ω
    let s5 : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦
      IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j
    have hs5 : (s5 : Set (Fin ℓ)) = {j : Fin ℓ |
        IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} := by
      ext j; simp only [s5, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
    rw [← hs5, Set.ncard_coe_finset]
  have h5 : ∫ ω, f5 ω ∂pairProdUnif ℓ ≤ (10 : ℝ)⁻¹ ^ 5 * Real.sqrt (m : ℝ) := by
    rw [h5_eq]
    exact (expected_isActivated_not_isNearBad_isClose_le hm hrow lam).trans
      (term_activated_not_isNearBad_isClose_le hm hℓ)
  have hf12 : Integrable (fun ω ↦ f1 ω + f2 ω) (pairProdUnif ℓ) := hf1_int.add hf2_int
  have hf123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) (pairProdUnif ℓ) := hf12.add hf3_int
  have hf1234 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω) (pairProdUnif ℓ) :=
    hf123.add hf4_int
  have hf12345 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) (pairProdUnif ℓ) :=
    hf1234.add hf5_int
  have hint_sum : ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) ∂pairProdUnif ℓ =
      ∫ ω, f1 ω ∂pairProdUnif ℓ + ∫ ω, f2 ω ∂pairProdUnif ℓ + ∫ ω, f3 ω ∂pairProdUnif ℓ +
        ∫ ω, f4 ω ∂pairProdUnif ℓ + ∫ ω, f5 ω ∂pairProdUnif ℓ := by
    rw [integral_add hf1234 hf5_int, integral_add hf123 hf4_int,
      integral_add hf12 hf3_int, integral_add hf1_int hf2_int]
  calc ∫ ω, ((Finset.univ.filter fun j ↦ IsClose m V lam ω j).card : ℝ) ∂pairProdUnif ℓ
      ≤ ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) ∂pairProdUnif ℓ :=
        integral_mono hf_int hf12345 hpoint
    _ = ∫ ω, f1 ω ∂pairProdUnif ℓ + ∫ ω, f2 ω ∂pairProdUnif ℓ + ∫ ω, f3 ω ∂pairProdUnif ℓ +
          ∫ ω, f4 ω ∂pairProdUnif ℓ + ∫ ω, f5 ω ∂pairProdUnif ℓ := hint_sum
    _ ≤ (8 * (10 : ℝ)⁻¹ ^ 8 + (10 : ℝ)⁻¹ ^ 8 + 2 * (10 : ℝ)⁻¹ ^ 7 + 2 * (10 : ℝ)⁻¹ ^ 7 +
          (10 : ℝ)⁻¹ ^ 5) * Real.sqrt (m : ℝ) := by linarith
    _ ≤ Real.sqrt (m : ℝ) / 400 := by
        have hcoeff : (8 * (10 : ℝ)⁻¹ ^ 8 + (10 : ℝ)⁻¹ ^ 8 + 2 * (10 : ℝ)⁻¹ ^ 7 +
            2 * (10 : ℝ)⁻¹ ^ 7 + (10 : ℝ)⁻¹ ^ 5 : ℝ) ≤ 1 / 400 := by norm_num
        nlinarith [Real.sqrt_nonneg (m : ℝ)]

/-- Existence of `X : Fin m → ℝ` in `[-1 / 2, 1 / 2]^m` that is within `5 * √(log m)` of at most
`√m / 200` hyperplanes `⟨v_i, X⟩ = λ_i`. -/
theorem exists_linf_le_half_card_isClose_le {m ℓ : ℕ} (hm : m₀ConstructX ≤ m)
    (hℓ : (ℓ : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log m) ^ (-32 / 19 : ℝ))
    {V : Fin ℓ → Fin m → ℝ}
    (hrow : ∀ i : Fin ℓ, Real.sqrt (∑ r : Fin m, V i r ^ 2) = 1)
    (hcol : ∀ j : Fin m, Real.sqrt (∑ i : Fin ℓ, V i j ^ 2) ≤
      (10 : ℝ)⁻¹ * (m : ℝ) ^ (-3 / 19 : ℝ) * (Real.log m) ^ (-13 / 38 : ℝ))
    (lam : Fin ℓ → ℝ) :
    ∃ X : Fin m → ℝ, (∀ r : Fin m, |X r| ≤ 1 / 2) ∧
      (((Finset.univ.filter fun i : Fin ℓ ↦
        |∑ r : Fin m, V i r * X r - lam i| ≤ 5 * Real.sqrt (Real.log m)).card : ℝ) ≤
        Real.sqrt (m : ℝ) / 200) := by
  classical
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrow_sq : ∀ i : Fin ℓ, ∑ r : Fin m, V i r ^ 2 = 1 := fun i ↦ by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hrow i, one_pow]
  let A : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) := {ω | ∀ r : Fin m, |XVec m V lam ω r| ≤ 1 / 2}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋂ r : Fin m, {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | |XVec m V lam ω r| ≤ 1 / 2} by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_iInter]]
    exact MeasurableSet.iInter fun r ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_XVec_apply m V lam r))
        measurable_const
  have hAc_le : (pairProdUnif ℓ).real Aᶜ ≤ 1 / (m : ℝ) ^ 2 := by
    have hA_ge := prob_XVec_linf_le_half hm lam hcol
    rw [measureReal_compl hA_meas, probReal_univ]
    linarith
  let f : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ :=
    fun ω ↦ ((Finset.univ.filter fun i : Fin ℓ ↦ IsClose m V lam ω i).card : ℝ)
  have hf_nn : 0 ≤ᵐ[pairProdUnif ℓ] f := ae_of_all _ fun _ ↦ Nat.cast_nonneg _
  have hf_int : Integrable f (pairProdUnif ℓ) :=
    integrable_card_filter_pairProdUnif (fun i ω ↦ IsClose m V lam ω i)
      (measurableSet_isClose m V lam)
  have hf_meas : Measurable f :=
    measurable_card_filter (fun i ω ↦ IsClose m V lam ω i) (measurableSet_isClose m V lam)
  let B : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) := {ω | f ω ≤ Real.sqrt (m : ℝ) / 200}
  have hB_meas : MeasurableSet B := measurableSet_le hf_meas measurable_const
  have hBc_le : (pairProdUnif ℓ).real Bᶜ ≤ 1 / 2 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int (Real.sqrt (m : ℝ) / 200)
    have hexp := expected_isClose_card_le hm hℓ hrow_sq lam
    have hsub : Bᶜ ⊆ {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | Real.sqrt (m : ℝ) / 200 ≤ f ω} := by
      intro ω hω
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      exact Set.mem_ofPred_eq.mpr hω.le
    have hmul_le : (Real.sqrt (m : ℝ) / 200) * (pairProdUnif ℓ).real Bᶜ ≤
        Real.sqrt (m : ℝ) / 400 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
        (by positivity)).trans (hmarkov.trans hexp)
    have hdiv : (Real.sqrt (m : ℝ) / 200) * (pairProdUnif ℓ).real Bᶜ ≤
        (Real.sqrt (m : ℝ) / 200) * (1 / 2) := by linarith
    exact le_of_mul_le_mul_left hdiv (by positivity)
  have hm2_gt : (2 : ℝ) < (m : ℝ) ^ 2 := by nlinarith
  have hAB_pos : 0 < (pairProdUnif ℓ).real (A ∩ B) := by
    have hunion : (pairProdUnif ℓ).real (Aᶜ ∪ Bᶜ) ≤ 1 / (m : ℝ) ^ 2 + 1 / 2 :=
      (measureReal_union_le Aᶜ Bᶜ).trans (add_le_add hAc_le hBc_le)
    have hlt1 : (pairProdUnif ℓ).real (Aᶜ ∪ Bᶜ) < 1 := by
      have hinv : 1 / (m : ℝ) ^ 2 < 1 / 2 := by
        rw [div_lt_div_iff₀ (pow_pos hm_pos 2) (by norm_num)]; linarith
      linarith
    have hcompl : (pairProdUnif ℓ).real (Aᶜ ∪ Bᶜ) = 1 - (pairProdUnif ℓ).real (A ∩ B) := by
      rw [← Set.compl_inter, measureReal_compl (hA_meas.inter hB_meas), probReal_univ]
    linarith
  have hne : (A ∩ B).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hAB_pos
    exact lt_irrefl _ hAB_pos
  obtain ⟨ω, hωA, hωB⟩ := hne
  refine ⟨XVec m V lam ω, hωA, ?_⟩
  have hfilt : (Finset.univ.filter fun i : Fin ℓ ↦
        |∑ r : Fin m, V i r * XVec m V lam ω r - lam i| ≤ 5 * Real.sqrt (Real.log m)) =
      Finset.univ.filter fun i : Fin ℓ ↦ IsClose m V lam ω i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isClose_iff]
    rw [Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]
  rw [hfilt]
  exact hωB

end MainPropositions

end Papers.arxiv_2510_16592

end
