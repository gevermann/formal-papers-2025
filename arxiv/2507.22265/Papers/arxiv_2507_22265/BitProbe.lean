module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.BitProbeHelpers
public import Papers.arxiv_2507_22265.KikuchiEven
public import Papers.arxiv_2507_22265.KikuchiOdd
public import Papers.arxiv_2507_22265.KikuchiSmallArity

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonadaptive Bit-Probe Lower Bounds (Section 5.1: Theorems 10 and 4)

Formalizes:
- **Theorem 10 (`thm:nonadaptive-bit-probe`, `main.tex:666-674`)**: deterministic certification
  (`thm_nonadaptive_bit_probe_cert`) and probability upper bound
  `Pr_{b ~ D}[b ∈ Set.range C.eval] ≤ 2 / 3` (`thm_nonadaptive_bit_probe`) for every `NC^0_t`
  circuit (`t ≥ 3`) with `m ≥ cNonAdaptive ^ t * n ^ ((t - 1) / 2) * log n` under small-bias
  distributions (including literal `(cBias * n) ^ (-3)` bias for the flagship `t = 3` case
  `thm_nonadaptive_bit_probe_t3` and uniform `(cBias * n) ^ (-2 * t)` bias for all `t ≥ 3`).
- **Theorem 4 (`thm: nonadaptive-ds-lb`, `main.tex:173-180`)**: static nonadaptive bit-probe
  space lower bound `S ≥ (m / (cNonAdaptive ^ t * log m)) ^ (2 / (t - 1))`
  (`thm_nonadaptive_ds_lb`).
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Constants and Core Nonadaptive Refutation Engine -/

/-- Universal small-bias base constant `c_bias = 2 ^ 100` (`main.tex:667`). -/
noncomputable def cBias : ℝ := (2 : ℝ) ^ (100 : ℕ)

/-- Explicit value of `cBias`. -/
theorem cBias_eq : cBias = (2 : ℝ) ^ (100 : ℕ) := by rfl

/-- Universal nonadaptive stretch base constant `c_nonadaptive = 2 ^ 8000` (`main.tex:670`). -/
noncomputable def cNonAdaptive : ℝ := (2 : ℝ) ^ (8000 : ℕ)

/-- Explicit value of `cNonAdaptive`. -/
theorem cNonAdaptive_eq : cNonAdaptive = (2 : ℝ) ^ (8000 : ℕ) := by rfl

/-- Core nonadaptive refutation engine at `p = ⌈Real.log n / 2000⌉₊` handling ALL arities
`s ∈ {0, ..., t - 1}` simultaneously under `η ≤ (cBias * n) ^ (-(if t = 3 then 3 else 2 * t))`. -/
private theorem refute_nonadaptive_scheme {s t n m' : ℕ}
    (ht : 3 ≤ t) (h2tn : 2 * t ≤ n) (hs : s < t) (hm' : 0 < m')
    {η : ℝ} (hη : 0 ≤ η)
    (hη_le : η ≤ (cBias * (n : ℝ)) ^ (-(if t = 3 then (3 : ℤ) else (2 * (t : ℤ)))))
    {D' : PMF (Fin m' → Bool)} (hD' : IsSmallBias η D')
    (ψ : WeightedKXORScheme s n m')
    (hm'_ge :
      (1 / 2 : ℝ) * cNonAdaptive ^ t * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n ≤ m') :
    let ε : ℝ := 1 / ((t : ℝ) * (2 : ℝ) ^ (2 * t))
    ∃ cert : (Fin m' → Bool) → Prop,
      (∀ b, cert b → ψ.val b ≤ ε) ∧
      (D'.toOuterMeasure {b | ¬cert b}).toReal ≤ 1 / (3 * (t : ℝ) * (2 : ℝ) ^ t) := by
  intro ε
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge]
  have hm'R : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    have h1 : (1 : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ (2 * t) := by
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
      have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t) := one_le_pow₀ (by norm_num)
      nlinarith only [ht1, h21]
    exact div_le_one_of_le₀ h1 (by positivity)
  have hinv_ε_le : 1 / ε ≤ (2 : ℝ) ^ (3 * t) := by
    dsimp only [ε]
    rw [one_div_one_div]
    have ht_le : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (t : ℝ) * (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * t) := by gcongr
      _ = (2 : ℝ) ^ (3 * t) := by rw [← pow_add]; congr 1; ring
  let p : ℕ := ⌈Real.log n / 2000⌉₊
  have hp_pos : 0 < p := Nat.ceil_pos.mpr (by positivity)
  have hp_le_log : (p : ℝ) ≤ 4 * Real.log n := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.log n / 2000 by positivity)
    linarith only [hlt, hlogn_ge]
  -- Universal decay helper 1: `(2 * n) ^ t * (2 ^ (-(7000 * t))) ^ p ≤ 1 / (6 * t * 2 ^ t)`
  have htarget : (2 : ℝ) ^ (-(100 * (t : ℤ))) ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
    rw [show -(100 * (t : ℤ)) = -((100 * t : ℕ) : ℤ) by push_cast; ring,
      _root_.zpow_neg, zpow_natCast, ← one_div]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have h6t : 6 * (t : ℝ) ≤ (2 : ℝ) ^ (4 * t) := by
      have ht2 : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
      have h6 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 * t) := by
        have : (6 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
        exact this.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      calc 6 * (t : ℝ) ≤ (2 : ℝ) ^ (3 * t) * (2 : ℝ) ^ t := by gcongr
        _ = (2 : ℝ) ^ (4 * t) := by rw [← pow_add]; congr 1; ring
    calc 6 * (t : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (4 * t) * (2 : ℝ) ^ t := by gcongr
      _ = (2 : ℝ) ^ (5 * t) := by rw [← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (100 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [this]
  have hdecay1 : (2 * (n : ℝ)) ^ t * ((2 : ℝ) ^ (-(7000 * (t : ℤ)))) ^ p ≤
      1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
    refine le_trans ?_ htarget
    rw [show -(7000 * (t : ℤ)) = -((7000 * t : ℕ) : ℤ) by push_cast; ring,
      show -(100 * (t : ℤ)) = -((100 * t : ℕ) : ℤ) by push_cast; ring,
      _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, inv_pow, ← pow_mul,
      mul_inv_le_iff₀ (by positivity), ← inv_mul_le_iff₀ (by positivity), inv_inv, mul_comm]
    by_cases hsmall : Real.log n ≤ 2000
    · have hn_le : 2 * (n : ℝ) ≤ (2 : ℝ) ^ (3201 : ℕ) := by
        have hn_exp : (n : ℝ) ≤ Real.exp 2000 := by
          rw [← Real.exp_log hn_pos]; exact Real.exp_le_exp.mpr hsmall
        have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
        have he3200 : Real.exp 2000 ≤ (2 : ℝ) ^ (3200 : ℕ) := by
          calc Real.exp 2000 = Real.exp ((2000 : ℕ) * (1 : ℝ)) := by norm_num
            _ = (Real.exp 1) ^ (2000 : ℕ) := Real.exp_nat_mul 1 2000
            _ ≤ (3 : ℝ) ^ (2000 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 2000
            _ = ((3 : ℝ) ^ (5 : ℕ)) ^ (400 : ℕ) := by rw [← pow_mul]
            _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (400 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 400
            _ = (2 : ℝ) ^ (3200 : ℕ) := by rw [← pow_mul]
        calc 2 * (n : ℝ) ≤ 2 * (2 : ℝ) ^ (3200 : ℕ) :=
              mul_le_mul_of_nonneg_left (hn_exp.trans he3200) zero_le_two
          _ = (2 : ℝ) ^ (3201 : ℕ) := (pow_succ' (2 : ℝ) 3200).symm
      calc (2 * (n : ℝ)) ^ t * (2 : ℝ) ^ (100 * t)
          ≤ ((2 : ℝ) ^ (3201 : ℕ)) ^ t * (2 : ℝ) ^ (100 * t) := by gcongr
        _ = (2 : ℝ) ^ (3301 * t) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (7000 * t * p) :=
            pow_le_pow_right₀ (by norm_num) (by
              have : 7000 * t * 1 ≤ 7000 * t * p := Nat.mul_le_mul_left _ hp_pos
              omega)
    · push Not at hsmall
      have h2101_le_n : (2 : ℝ) ^ (101 : ℕ) ≤ n := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (101 : ℕ)), ← Real.exp_log hn_pos]
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow]
        push_cast
        nlinarith only [hlog2_le1, hsmall]
      have h2n100 : 2 * (n : ℝ) * (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) ^ 2 := by
        have h1 : 2 * (n : ℝ) * (2 : ℝ) ^ (100 : ℕ) = (2 : ℝ) ^ (101 : ℕ) * n := by
          rw [pow_succ']; ring
        rw [h1, sq]
        exact mul_le_mul_of_nonneg_right h2101_le_n hn_pos.le
      have hp_ge : Real.log n / 2000 ≤ p := Nat.le_ceil _
      have hlog2_ge : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hexp_cmp : (n : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ (7000 * t * p) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) ^ (2 * t)),
          ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (7000 * t * p))]
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow, Real.log_pow]
        push_cast
        have hmul : (2 : ℝ) * Real.log n ≤ 7000 * (p : ℝ) * Real.log 2 := by
          nlinarith only [hp_ge, hlog2_ge, hlogn_pos]
        nlinarith only [hmul, ht_pos]
      calc (2 * (n : ℝ)) ^ t * (2 : ℝ) ^ (100 * t)
          = (2 * (n : ℝ)) ^ t * ((2 : ℝ) ^ (100 : ℕ)) ^ t := by rw [← pow_mul]
        _ = (2 * (n : ℝ) * (2 : ℝ) ^ (100 : ℕ)) ^ t := (mul_pow _ _ _).symm
        _ ≤ ((n : ℝ) ^ 2) ^ t := pow_le_pow_left₀ (by positivity) h2n100 t
        _ = (n : ℝ) ^ (2 * t) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (7000 * t * p) := hexp_cmp
  -- Universal decay helper 2 (bias term): handles BOTH `t = 3` (`-3`) and `t ≥ 4` (`-2 * t`)
  have hdecay2_t3 : t = 3 → (n : ℝ) * η * ((2 : ℝ) ^ (24 : ℕ)) ^ p ≤
      1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
    intro ht3
    subst ht3
    simp only [↓reduceIte] at hη_le
    have hη' : η ≤ ((2 : ℝ) ^ (300 : ℕ))⁻¹ * ((n : ℝ) ^ 3)⁻¹ := by
      rw [cBias_eq, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast,
        mul_pow, ← pow_mul, mul_inv] at hη_le
      simpa using hη_le
    by_cases hsmall : Real.log n ≤ 2000
    · have hp1 : p = 1 := by
        have hle1 : p ≤ 1 := Nat.ceil_le.mpr (by linarith only [hsmall])
        omega
      rw [hp1, pow_one]
      have hn2R : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
      have h1 : (n : ℝ) * (((2 : ℝ) ^ (300 : ℕ))⁻¹ * ((n : ℝ) ^ 3)⁻¹) * (2 : ℝ) ^ (24 : ℕ) =
          ((n : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ (276 : ℕ))⁻¹ := by
        rw [show (300 : ℕ) = 276 + 24 by rfl, pow_add, mul_inv]
        field_simp
      calc (n : ℝ) * η * (2 : ℝ) ^ (24 : ℕ)
          ≤ (n : ℝ) * (((2 : ℝ) ^ (300 : ℕ))⁻¹ * ((n : ℝ) ^ 3)⁻¹) * (2 : ℝ) ^ (24 : ℕ) := by
            gcongr
        _ = ((n : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ (276 : ℕ))⁻¹ := h1
        _ ≤ 1 * ((2 : ℝ) ^ (276 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn2R) (by positivity)
        _ = ((2 : ℝ) ^ (276 : ℕ))⁻¹ := one_mul _
        _ ≤ 1 / (6 * ((3 : ℕ) : ℝ) * (2 : ℝ) ^ (3 : ℕ)) := by
            rw [← one_div]
            apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
            have h144 : (6 * ((3 : ℕ) : ℝ) * (2 : ℝ) ^ (3 : ℕ)) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
            exact h144.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    · push Not at hsmall
      have hp_le : (p : ℝ) ≤ Real.log n / 1000 := by
        have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.log n / 2000 by positivity)
        linarith only [hlt, hsmall]
      have hpow_le : ((2 : ℝ) ^ (24 : ℕ)) ^ p ≤ (n : ℝ) ^ 2 := by
        rw [← pow_mul, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (24 * p)),
          ← Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow, Real.log_pow]
        push_cast
        nlinarith only [hp_le, hlog2_le1, hlogn_pos]
      have h1 : (n : ℝ) * (((2 : ℝ) ^ (300 : ℕ))⁻¹ * ((n : ℝ) ^ 3)⁻¹) * (n : ℝ) ^ 2 =
          ((2 : ℝ) ^ (300 : ℕ))⁻¹ := by
        field_simp
      calc (n : ℝ) * η * ((2 : ℝ) ^ (24 : ℕ)) ^ p
          ≤ (n : ℝ) * (((2 : ℝ) ^ (300 : ℕ))⁻¹ * ((n : ℝ) ^ 3)⁻¹) * (n : ℝ) ^ 2 := by
            gcongr
        _ = ((2 : ℝ) ^ (300 : ℕ))⁻¹ := h1
        _ ≤ 1 / (6 * ((3 : ℕ) : ℝ) * (2 : ℝ) ^ (3 : ℕ)) := by
            simpa [show -(100 * ((3 : ℕ) : ℤ)) = -((300 : ℕ) : ℤ) by norm_num,
              _root_.zpow_neg, zpow_natCast] using htarget
  have hdecay2_ge4 : 4 ≤ t → (2 * (n : ℝ)) ^ t * η * ((2 : ℝ) ^ (16 * t)) ^ p ≤
      1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
    intro ht4
    have hne3 : t ≠ 3 := by omega
    simp only [hne3, ↓reduceIte] at hη_le
    have hη' : η ≤ ((2 : ℝ) ^ (200 * t))⁻¹ * ((n : ℝ) ^ (2 * t))⁻¹ := by
      rw [cBias_eq, show -(2 * (t : ℤ)) = -((2 * t : ℕ) : ℤ) by push_cast; ring,
        _root_.zpow_neg, zpow_natCast, mul_pow, ← pow_mul, mul_inv] at hη_le
      simpa [show 100 * (2 * t) = 200 * t by ring] using hη_le
    refine le_trans ?_ htarget
    rw [show -(100 * (t : ℤ)) = -((100 * t : ℕ) : ℤ) by push_cast; ring,
      _root_.zpow_neg, zpow_natCast]
    by_cases hsmall : Real.log n ≤ 2000
    · have hp1 : p = 1 := by
        have hle1 : p ≤ 1 := Nat.ceil_le.mpr (by linarith only [hsmall])
        omega
      rw [hp1, pow_one]
      have hnt_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
      have h1 : (2 * (n : ℝ)) ^ t * (((2 : ℝ) ^ (200 * t))⁻¹ * ((n : ℝ) ^ (2 * t))⁻¹) *
            (2 : ℝ) ^ (16 * t) =
          ((n : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ (183 * t))⁻¹ := by
        rw [mul_pow, show 2 * t = t + t by ring, pow_add (n : ℝ) t t, mul_inv,
          show 200 * t = 183 * t + (t + 16 * t) by ring, pow_add (2 : ℝ) (183 * t),
          pow_add (2 : ℝ) t (16 * t), mul_inv, mul_inv]
        field_simp
      calc (2 * (n : ℝ)) ^ t * η * (2 : ℝ) ^ (16 * t)
          ≤ (2 * (n : ℝ)) ^ t * (((2 : ℝ) ^ (200 * t))⁻¹ * ((n : ℝ) ^ (2 * t))⁻¹) *
              (2 : ℝ) ^ (16 * t) := by gcongr
        _ = ((n : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ (183 * t))⁻¹ := h1
        _ ≤ 1 * ((2 : ℝ) ^ (183 * t))⁻¹ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hnt_ge1) (by positivity)
        _ = ((2 : ℝ) ^ (183 * t))⁻¹ := one_mul _
        _ ≤ ((2 : ℝ) ^ (100 * t))⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    · push Not at hsmall
      have hp_le : (p : ℝ) ≤ Real.log n / 1000 := by
        have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.log n / 2000 by positivity)
        linarith only [hlt, hsmall]
      have hpow_le : ((2 : ℝ) ^ (16 * t)) ^ p ≤ (n : ℝ) ^ t := by
        rw [← pow_mul, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (16 * t * p)),
          ← Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) ^ t)]
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow, Real.log_pow]
        push_cast
        have hmul : 16 * (p : ℝ) * Real.log 2 ≤ Real.log n := by
          nlinarith only [hp_le, hlog2_le1, hlogn_pos]
        nlinarith only [hmul, ht_pos]
      have h1 : (2 * (n : ℝ)) ^ t * (((2 : ℝ) ^ (200 * t))⁻¹ * ((n : ℝ) ^ (2 * t))⁻¹) *
            (n : ℝ) ^ t = ((2 : ℝ) ^ (199 * t))⁻¹ := by
        rw [mul_pow, show 2 * t = t + t by ring, pow_add (n : ℝ) t t, mul_inv,
          show 200 * t = 199 * t + t by ring, pow_add (2 : ℝ) (199 * t) t, mul_inv]
        field_simp
      calc (2 * (n : ℝ)) ^ t * η * ((2 : ℝ) ^ (16 * t)) ^ p
          ≤ (2 * (n : ℝ)) ^ t * (((2 : ℝ) ^ (200 * t))⁻¹ * ((n : ℝ) ^ (2 * t))⁻¹) *
              (n : ℝ) ^ t := by gcongr
        _ = ((2 : ℝ) ^ (199 * t))⁻¹ := h1
        _ ≤ ((2 : ℝ) ^ (100 * t))⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  -- Common `m'` denominator lower bound
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hhalf_ge1 : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) / 2 := by
    have : (2 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t - 1 by omega)
    linarith only [this]
  have hm'_base : (2 : ℝ) ^ (8000 * t - 1) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n ≤
      m' := by
    rw [cNonAdaptive_eq, ← pow_mul] at hm'_ge
    have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ (8000 * t) = (2 : ℝ) ^ (8000 * t - 1) := by
      have hsplit : 8000 * t = (8000 * t - 1) + 1 := by omega
      conv_lhs => rw [hsplit, pow_succ]
      ring
    linarith only [hm'_ge,
      show (1 / 2 : ℝ) * (2 : ℝ) ^ (8000 * t) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n =
        (2 : ℝ) ^ (8000 * t - 1) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n by rw [hpow]]
  have hD'_kw : ∀ ℓ : ℕ, IsKWiseSmallBias ℓ η D' := fun _ S hS _ ↦ hD' S hS
  have h2eps_pow : (2 / ε) ^ (2 * p) ≤ ((2 : ℝ) ^ (8 * t)) ^ p := by
    have hbase : 2 / ε ≤ (2 : ℝ) ^ (4 * t) := by
      calc 2 / ε = 2 * (1 / ε) := by ring
        _ ≤ 2 * (2 : ℝ) ^ (3 * t) := by gcongr
        _ ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ (3 * t) := by
            gcongr; exact le_self_pow₀ (by norm_num) (by omega)
        _ = (2 : ℝ) ^ (4 * t) := by rw [← pow_add]; congr 1; ring
    have hsq : (2 / ε) ^ 2 ≤ (2 : ℝ) ^ (8 * t) := by
      calc (2 / ε) ^ 2 ≤ ((2 : ℝ) ^ (4 * t)) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
        _ = (2 : ℝ) ^ (8 * t) := by rw [← pow_mul]; congr 1; ring
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hsq p
  have hterm2_unified : ∀ {q : ℕ}, q ≤ 1 ∨ (4 ≤ t ∧ q ≤ t) →
      (n : ℝ) ^ q * η * (2 / ε) ^ (2 * p) ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
    intro q hq
    by_cases ht3 : t = 3
    · have hq1 : q ≤ 1 := by
        rcases hq with h | h
        · exact h
        · omega
      have hnq : (n : ℝ) ^ q ≤ (n : ℝ) := by simpa using pow_le_pow_right₀ hn_ge1 hq1
      have h824 : ((2 : ℝ) ^ (8 * t)) ^ p = ((2 : ℝ) ^ (24 : ℕ)) ^ p := by rw [ht3]
      calc (n : ℝ) ^ q * η * (2 / ε) ^ (2 * p)
          ≤ (n : ℝ) * η * ((2 : ℝ) ^ (24 : ℕ)) ^ p := by
            rw [← h824]; exact mul_le_mul (mul_le_mul_of_nonneg_right hnq hη) h2eps_pow
              (by positivity) (by positivity)
        _ ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := hdecay2_t3 ht3
    · have ht4 : 4 ≤ t := by omega
      have hqt : q ≤ t := by
        rcases hq with h | h
        · omega
        · exact h.2
      have hnq : (n : ℝ) ^ q ≤ (2 * (n : ℝ)) ^ t := by
        calc (n : ℝ) ^ q ≤ (n : ℝ) ^ t := pow_le_pow_right₀ hn_ge1 hqt
          _ ≤ (2 * (n : ℝ)) ^ t := pow_le_pow_left₀ hn_pos.le (by linarith only [hn_pos]) t
      have h816 : ((2 : ℝ) ^ (8 * t)) ^ p ≤ ((2 : ℝ) ^ (16 * t)) ^ p :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) p
      calc (n : ℝ) ^ q * η * (2 / ε) ^ (2 * p)
          ≤ (2 * (n : ℝ)) ^ t * η * ((2 : ℝ) ^ (16 * t)) ^ p :=
            mul_le_mul (mul_le_mul_of_nonneg_right hnq hη) (h2eps_pow.trans h816)
              (by positivity) (by positivity)
        _ ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := hdecay2_ge4 ht4
  -- Dispatch the 4 arity cases: `s = 0`, `s = 1`, even `s = 2q`, odd `s ≥ 3`
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨fun b ↦ ψ.val b ≤ ε, fun _ h ↦ h, ?_⟩
    have hset : {b : Fin m' → Bool | ¬(ψ.val b ≤ ε)} = {b | ε < ψ.val b} := by
      ext b; simp [not_le]
    rw [hset]
    have hprob := refute_zero_xor_prob hm' hp_pos hε_pos hη (hD'_kw (2 * p)) ψ
    have hrat : 4 * (p : ℝ) / (ε ^ 2 * (m' : ℝ)) ≤ (2 : ℝ) ^ (-(7000 * (t : ℤ))) := by
      rw [show -(7000 * (t : ℤ)) = -((7000 * t : ℕ) : ℤ) by push_cast; ring,
        _root_.zpow_neg, zpow_natCast, div_le_iff₀ (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) :=
        Real.one_le_rpow hn_ge1 (by positivity)
      have hnum : 4 * (p : ℝ) * (2 : ℝ) ^ (7000 * t) * (1 / ε) ^ 2 ≤
          (2 : ℝ) ^ (8000 * t - 1) * Real.log n := by
        calc 4 * (p : ℝ) * (2 : ℝ) ^ (7000 * t) * (1 / ε) ^ 2
            ≤ 4 * (4 * Real.log n) * (2 : ℝ) ^ (7000 * t) * ((2 : ℝ) ^ (3 * t)) ^ 2 := by gcongr
          _ = (2 : ℝ) ^ (4 + 7000 * t + 6 * t) * Real.log n := by
              rw [← pow_mul, show (4 : ℝ) * (4 * Real.log n) = (2 : ℝ) ^ (4 : ℕ) * Real.log n by
                norm_num; ring, pow_add, pow_add]; ring
          _ ≤ (2 : ℝ) ^ (8000 * t - 1) * Real.log n :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hlogn_pos.le
      have hm'_le : (2 : ℝ) ^ (8000 * t - 1) * Real.log n ≤ m' := by
        calc (2 : ℝ) ^ (8000 * t - 1) * Real.log n
            = (2 : ℝ) ^ (8000 * t - 1) * 1 * Real.log n := by ring
          _ ≤ (2 : ℝ) ^ (8000 * t - 1) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := by gcongr
          _ ≤ m' := hm'_base
      have hstep := hnum.trans hm'_le
      have heq : 4 * (p : ℝ) * (2 : ℝ) ^ (7000 * t) * (1 / ε) ^ 2 =
          4 * (p : ℝ) * (2 : ℝ) ^ (7000 * t) / ε ^ 2 := by field_simp
      rw [heq, div_le_iff₀ (pow_pos hε_pos 2)] at hstep
      linarith only [hstep]
    have ht1 : (4 * (p : ℝ) / (ε ^ 2 * (m' : ℝ))) ^ p ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
      have h2n1 : (1 : ℝ) ≤ (2 * (n : ℝ)) ^ t := one_le_pow₀ (by linarith only [hn_ge1])
      calc (4 * (p : ℝ) / (ε ^ 2 * (m' : ℝ))) ^ p
          ≤ ((2 : ℝ) ^ (-(7000 * (t : ℤ)))) ^ p := pow_le_pow_left₀ (by positivity) hrat p
        _ = 1 * ((2 : ℝ) ^ (-(7000 * (t : ℤ)))) ^ p := (one_mul _).symm
        _ ≤ (2 * (n : ℝ)) ^ t * ((2 : ℝ) ^ (-(7000 * (t : ℤ)))) ^ p :=
            mul_le_mul_of_nonneg_right h2n1 (by positivity)
        _ ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := hdecay1
    have ht2 : η / ε ^ (2 * p) ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
      have hle : η / ε ^ (2 * p) ≤ (n : ℝ) ^ 0 * η * (2 / ε) ^ (2 * p) := by
        rw [pow_zero, one_mul, div_pow (2 : ℝ) ε (2 * p), mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p) := one_le_pow₀ (by norm_num)
        nlinarith only [hη, h1]
      exact hle.trans (hterm2_unified (Or.inl (by omega)))
    have hsum : 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) + 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) =
        1 / (3 * (t : ℝ) * (2 : ℝ) ^ t) := by ring
    linarith only [hprob, ht1, ht2, hsum]
  · by_cases hs1 : s = 1
    · subst hs1
      refine ⟨fun b ↦ ψ.val b ≤ ε, fun _ h ↦ h, ?_⟩
      have hset : {b : Fin m' → Bool | ¬(ψ.val b ≤ ε)} = {b | ε < ψ.val b} := by
        ext b; simp [not_le]
      rw [hset]
      have hprob := refute_one_xor_prob (by omega) hm' hp_pos hε_pos hη (hD'_kw (2 * p)) ψ
      have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hhalf_ge1
      have hrat : 16 * (p : ℝ) * (n : ℝ) / (ε ^ 2 * (m' : ℝ)) ≤ (2 : ℝ) ^ (-(7000 * (t : ℤ))) := by
        rw [show -(7000 * (t : ℤ)) = -((7000 * t : ℕ) : ℤ) by push_cast; ring,
          _root_.zpow_neg, zpow_natCast, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity)]
        have hnum : 16 * (p : ℝ) * (n : ℝ) * (2 : ℝ) ^ (7000 * t) * (1 / ε) ^ 2 ≤ m' := by
          calc 16 * (p : ℝ) * (n : ℝ) * (2 : ℝ) ^ (7000 * t) * (1 / ε) ^ 2
              ≤ 16 * (4 * Real.log n) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) *
                  (2 : ℝ) ^ (7000 * t) * ((2 : ℝ) ^ (3 * t)) ^ 2 := by gcongr
            _ = (2 : ℝ) ^ (6 + 7000 * t + 6 * t) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) *
                  Real.log n := by
                rw [← pow_mul, show (16 : ℝ) * (4 * Real.log n) = (2 : ℝ) ^ (6 : ℕ) * Real.log n by
                  norm_num; ring, pow_add, pow_add]; ring
            _ ≤ (2 : ℝ) ^ (8000 * t - 1) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                    (by positivity)) hlogn_pos.le
            _ ≤ m' := hm'_base
        have heq : 16 * (p : ℝ) * (n : ℝ) * (2 : ℝ) ^ (7000 * t) * (1 / ε) ^ 2 =
            16 * (p : ℝ) * (n : ℝ) * (2 : ℝ) ^ (7000 * t) / ε ^ 2 := by field_simp
        rw [heq, div_le_iff₀ (pow_pos hε_pos 2)] at hnum
        linarith only [hnum]
      have ht1 : (n : ℝ) * (16 * (p : ℝ) * (n : ℝ) / (ε ^ 2 * (m' : ℝ))) ^ p ≤
          1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
        have hnt : (n : ℝ) ≤ (2 * (n : ℝ)) ^ t := by
          calc (n : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hn_pos]
            _ ≤ (2 * (n : ℝ)) ^ t := le_self_pow₀ (by linarith only [hn_ge1]) (by omega)
        calc (n : ℝ) * (16 * (p : ℝ) * (n : ℝ) / (ε ^ 2 * (m' : ℝ))) ^ p
            ≤ (2 * (n : ℝ)) ^ t * ((2 : ℝ) ^ (-(7000 * (t : ℤ)))) ^ p :=
              mul_le_mul hnt (pow_le_pow_left₀ (by positivity) hrat p)
                (by positivity) (by positivity)
          _ ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := hdecay1
      have ht2 : (n : ℝ) * (η * (2 / ε) ^ (2 * p)) ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
        simpa [mul_assoc] using hterm2_unified (q := 1) (Or.inl le_rfl)
      have hsum : 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) + 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) =
          1 / (3 * (t : ℝ) * (2 : ℝ) ^ t) := by ring
      rw [mul_add] at hprob
      linarith only [hprob, ht1, ht2, hsum]
    · by_cases heven : Even s
      · obtain ⟨q, hsq⟩ := heven
        have hsq2 : s = 2 * q := by omega
        subst hsq2
        have hq1 : 1 ≤ q := by omega
        have hq_le_half : (q : ℝ) ≤ ((t - 1 : ℕ) : ℝ) / 2 := by
          have hnat : 2 * q ≤ t - 1 := by omega
          have hR : 2 * (q : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have hnq_le_rpow : (n : ℝ) ^ q ≤ (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hq_le_half
        have hpm : (p : ℝ) * (n : ℝ) ^ q ≤ m' := by
          have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (8000 * t - 1) := by
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ (8000 * t - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          calc (p : ℝ) * (n : ℝ) ^ q
              ≤ (4 * Real.log n) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by gcongr
            _ = 4 * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := by ring
            _ ≤ (2 : ℝ) ^ (8000 * t - 1) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := by
                gcongr
            _ ≤ m' := hm'_base
        obtain ⟨hsound, hfail⟩ := evenKikuchi_refute_at_min_level hq1 (by omega) hm' hp_pos hε_pos
          hη (hD'_kw (2 * p)) ψ hpm
        refine ⟨_, hsound, ?_⟩
        have hrat : 16 * (p : ℝ) * (n : ℝ) ^ q / (ε ^ 2 * (m' : ℝ)) ≤
            (2 : ℝ) ^ (-(7000 * (t : ℤ))) := by
          rw [show -(7000 * (t : ℤ)) = -((7000 * t : ℕ) : ℤ) by push_cast; ring,
            _root_.zpow_neg, zpow_natCast, div_le_iff₀ (by positivity), inv_mul_eq_div,
            le_div_iff₀ (by positivity)]
          have hnum : 16 * (p : ℝ) * (n : ℝ) ^ q * (2 : ℝ) ^ (7000 * t) * (1 / ε) ^ 2 ≤ m' := by
            calc 16 * (p : ℝ) * (n : ℝ) ^ q * (2 : ℝ) ^ (7000 * t) * (1 / ε) ^ 2
                ≤ 16 * (4 * Real.log n) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) *
                    (2 : ℝ) ^ (7000 * t) * ((2 : ℝ) ^ (3 * t)) ^ 2 := by gcongr
              _ = (2 : ℝ) ^ (6 + 7000 * t + 6 * t) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) *
                    Real.log n := by
                  rw [← pow_mul, show (16 : ℝ) * (4 * Real.log n) =
                    (2 : ℝ) ^ (6 : ℕ) * Real.log n by norm_num; ring, pow_add, pow_add]; ring
              _ ≤ (2 : ℝ) ^ (8000 * t - 1) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                      (by positivity)) hlogn_pos.le
              _ ≤ m' := hm'_base
          have heq : 16 * (p : ℝ) * (n : ℝ) ^ q * (2 : ℝ) ^ (7000 * t) * (1 / ε) ^ 2 =
              16 * (p : ℝ) * (n : ℝ) ^ q * (2 : ℝ) ^ (7000 * t) / ε ^ 2 := by field_simp
          rw [heq, div_le_iff₀ (pow_pos hε_pos 2)] at hnum
          linarith only [hnum]
        have ht1 : (n : ℝ) ^ q * (16 * (p : ℝ) * (n : ℝ) ^ q / (ε ^ 2 * (m' : ℝ))) ^ p ≤
            1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
          have hnq_le : (n : ℝ) ^ q ≤ (2 * (n : ℝ)) ^ t := by
            calc (n : ℝ) ^ q ≤ (n : ℝ) ^ t := pow_le_pow_right₀ hn_ge1 (by omega)
              _ ≤ (2 * (n : ℝ)) ^ t := pow_le_pow_left₀ hn_pos.le (by linarith only [hn_pos]) t
          calc (n : ℝ) ^ q * (16 * (p : ℝ) * (n : ℝ) ^ q / (ε ^ 2 * (m' : ℝ))) ^ p
              ≤ (2 * (n : ℝ)) ^ t * ((2 : ℝ) ^ (-(7000 * (t : ℤ)))) ^ p :=
                mul_le_mul hnq_le (pow_le_pow_left₀ (by positivity) hrat p)
                  (by positivity) (by positivity)
            _ ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := hdecay1
        have ht2 : η * (n : ℝ) ^ q / (ε / 2) ^ (2 * p) ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
          have heq : η * (n : ℝ) ^ q / (ε / 2) ^ (2 * p) =
              (n : ℝ) ^ q * η * (2 / ε) ^ (2 * p) := by
            rw [div_pow ε (2 : ℝ) (2 * p), div_pow (2 : ℝ) ε (2 * p)]; field_simp
          rw [heq]
          have hqcond : q ≤ 1 ∨ (4 ≤ t ∧ q ≤ t) := by
            by_cases h3 : t = 3
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, by omega⟩
          exact hterm2_unified hqcond
        have hsum : 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) + 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) =
            1 / (3 * (t : ℝ) * (2 : ℝ) ^ t) := by ring
        linarith only [hfail, ht1, ht2, hsum]
      · -- Odd `s ≥ 3` (`s < t`, so `4 ≤ t`), level `r = s - 1`
        have hs3 : 3 ≤ s := by
          by_contra hlt
          have : s = 2 := by omega
          exact heven ⟨1, by omega⟩
        have ht4 : 4 ≤ t := by omega
        let r : ℕ := s - 1
        have hr2 : 2 ≤ r := by dsimp only [r]; omega
        have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
        have hnr_le : ((n : ℝ) / r) ^ ((s : ℝ) / 2) ≤ (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by
          have h1 : (n : ℝ) / r ≤ n := div_le_self hn_pos.le hr_ge1
          have h2 : ((s : ℝ) / 2) ≤ ((t - 1 : ℕ) : ℝ) / 2 := by
            have : (s : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ t - 1 by omega)
            linarith only [this]
          calc ((n : ℝ) / r) ^ ((s : ℝ) / 2)
              ≤ (n : ℝ) ^ ((s : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
            _ ≤ (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hn_ge1 h2
        have hnr_sub_le : (n : ℝ) * ((n : ℝ) / r) ^ ((s : ℝ) / 2 - 1) ≤
            (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by
          have h1 : (n : ℝ) / r ≤ n := div_le_self hn_pos.le hr_ge1
          have hpos_exp : (0 : ℝ) ≤ (s : ℝ) / 2 - 1 := by
            have hs3R : (3 : ℝ) ≤ s := by exact_mod_cast hs3
            linarith only [hs3R]
          calc (n : ℝ) * ((n : ℝ) / r) ^ ((s : ℝ) / 2 - 1)
              ≤ (n : ℝ) * (n : ℝ) ^ ((s : ℝ) / 2 - 1) := by gcongr
            _ = (n : ℝ) ^ ((s : ℝ) / 2) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn_pos]; congr 1; ring
            _ ≤ (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by
                apply Real.rpow_le_rpow_of_exponent_le hn_ge1
                have : (s : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ t - 1 by omega)
                linarith only [this]
        have hm_left : (n : ℝ) * (2 * ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) *
            ((n : ℝ) / r) ^ ((s : ℝ) / 2 - 1)) ≤ (ε / 8) * (m' : ℝ) := by
          have hτ_le : ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ 66 * (2 : ℝ) ^ (6 * t) := by
            have hceil : (⌈64 / ε ^ 2⌉₊ : ℝ) ≤ 64 / ε ^ 2 + 1 :=
              (Nat.ceil_lt_add_one (by positivity)).le
            have h64 : 64 / ε ^ 2 ≤ 64 * (2 : ℝ) ^ (6 * t) := by
              calc 64 / ε ^ 2 = 64 * (1 / ε) ^ 2 := by field_simp
                _ ≤ 64 * ((2 : ℝ) ^ (3 * t)) ^ 2 := by gcongr
                _ = 64 * (2 : ℝ) ^ (6 * t) := by rw [← pow_mul]; congr 2; ring
            have h26t : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * t) := one_le_pow₀ (by norm_num)
            have hmax : ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) = max (2 : ℝ) (⌈64 / ε ^ 2⌉₊ : ℝ) := by
              push_cast; rfl
            rw [hmax]
            apply max_le
            · nlinarith only [h26t]
            · linarith only [hceil, h64, h26t]
          have hε_lb : ((2 : ℝ) ^ (3 * t))⁻¹ ≤ ε := by
            rw [inv_le_comm₀ (by positivity) hε_pos, ← one_div]; exact hinv_ε_le
          have h2_66 : 2 * (66 * (2 : ℝ) ^ (6 * t)) ≤ (2 : ℝ) ^ (8 + 6 * t) := by
            rw [pow_add]
            have h26 : (0 : ℝ) < (2 : ℝ) ^ (6 * t) := by positivity
            have h28 : (2 : ℝ) ^ (8 : ℕ) = 256 := by norm_num
            nlinarith only [h26, h28]
          calc (n : ℝ) * (2 * ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) *
                  ((n : ℝ) / r) ^ ((s : ℝ) / 2 - 1))
              = 2 * ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) *
                  ((n : ℝ) * ((n : ℝ) / r) ^ ((s : ℝ) / 2 - 1)) := by ring
            _ ≤ 2 * (66 * (2 : ℝ) ^ (6 * t)) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by gcongr
            _ ≤ (2 : ℝ) ^ (8 + 6 * t) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by gcongr
            _ ≤ (((2 : ℝ) ^ (3 * t))⁻¹ / 8) *
                  ((2 : ℝ) ^ (8000 * t - 1) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) *
                    (1 / 2 : ℝ)) := by
                have hcoeff : (2 : ℝ) ^ (8 + 6 * t) ≤
                    (((2 : ℝ) ^ (3 * t))⁻¹ / 8) * ((2 : ℝ) ^ (8000 * t - 1) * (1 / 2 : ℝ)) := by
                  have hrew : (((2 : ℝ) ^ (3 * t))⁻¹ / 8) *
                        ((2 : ℝ) ^ (8000 * t - 1) * (1 / 2 : ℝ)) =
                      (2 : ℝ) ^ (8000 * t - 1 - (3 * t + 4)) := by
                    have hsplit : 8000 * t - 1 =
                        (8000 * t - 1 - (3 * t + 4)) + (3 * t + 4) := by omega
                    conv_lhs => rw [hsplit, pow_add, pow_add]
                    have h24 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
                    rw [h24]; field_simp; norm_num
                  rw [hrew]
                  exact pow_le_pow_right₀ (by norm_num) (by omega)
                calc (2 : ℝ) ^ (8 + 6 * t) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2)
                    ≤ ((((2 : ℝ) ^ (3 * t))⁻¹ / 8) * ((2 : ℝ) ^ (8000 * t - 1) * (1 / 2 : ℝ))) *
                        (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) :=
                      mul_le_mul_of_nonneg_right hcoeff (by positivity)
                  _ = _ := by ring
            _ ≤ (ε / 8) * ((2 : ℝ) ^ (8000 * t - 1) *
                  (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n) := by gcongr
            _ ≤ (ε / 8) * m' := by gcongr
        have hnum_le : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
            ((n : ℝ) / r) ^ ((s : ℝ) / 2) * (4096 / ε ^ 4) ≤
            (2 : ℝ) ^ (-(7000 * (t : ℤ))) * (m' : ℝ) := by
          have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ t := by
            have : s ≤ 2 ^ t := (show s ≤ t by omega).trans Nat.lt_two_pow_self.le
            exact_mod_cast this
          have h288 : (288 : ℝ) ^ s ≤ (2 : ℝ) ^ (9 * t) := by
            calc (288 : ℝ) ^ s ≤ (512 : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
              _ ≤ (512 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
              _ = ((2 : ℝ) ^ (9 : ℕ)) ^ t := by norm_num
              _ = (2 : ℝ) ^ (9 * t) := by rw [← pow_mul]
          have h4096 : 4096 / ε ^ 4 ≤ 4096 * (2 : ℝ) ^ (12 * t) := by
            calc 4096 / ε ^ 4 = 4096 * (1 / ε) ^ 4 := by field_simp
              _ ≤ 4096 * ((2 : ℝ) ^ (3 * t)) ^ 4 := by gcongr
              _ = 4096 * (2 : ℝ) ^ (12 * t) := by rw [← pow_mul]; congr 2; ring
          have h27 : 32 * (4 * Real.log n) * (256 * (2 : ℝ) ^ (9 * t)) * (2 : ℝ) ^ t *
                (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * (4096 * (2 : ℝ) ^ (12 * t)) =
              (2 : ℝ) ^ (27 + 22 * t) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := by
            have hc : (32 : ℝ) * 4 * 256 * 4096 = (2 : ℝ) ^ (27 : ℕ) := by norm_num
            calc _ = ((32 : ℝ) * 4 * 256 * 4096) * ((2 : ℝ) ^ (9 * t) * (2 : ℝ) ^ t *
                  (2 : ℝ) ^ (12 * t)) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := by ring
              _ = (2 : ℝ) ^ (27 : ℕ) * (2 : ℝ) ^ (22 * t) *
                    (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := by
                  rw [hc, ← pow_add, ← pow_add]; congr 3; ring
              _ = (2 : ℝ) ^ (27 + 22 * t) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := by
                  rw [pow_add]
          have hcoeff : (2 : ℝ) ^ (27 + 22 * t) ≤
              (2 : ℝ) ^ (-(7000 * (t : ℤ))) * (2 : ℝ) ^ (8000 * t - 1) := by
            rw [show -(7000 * (t : ℤ)) = -((7000 * t : ℕ) : ℤ) by push_cast; ring,
              _root_.zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          calc 32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
                ((n : ℝ) / r) ^ ((s : ℝ) / 2) * (4096 / ε ^ 4)
              ≤ 32 * (4 * Real.log n) * (256 * (2 : ℝ) ^ (9 * t)) * (2 : ℝ) ^ t *
                  (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * (4096 * (2 : ℝ) ^ (12 * t)) := by gcongr
            _ = (2 : ℝ) ^ (27 + 22 * t) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := h27
            _ ≤ ((2 : ℝ) ^ (-(7000 * (t : ℤ))) * (2 : ℝ) ^ (8000 * t - 1)) *
                  (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := by gcongr
            _ = (2 : ℝ) ^ (-(7000 * (t : ℤ))) *
                  ((2 : ℝ) ^ (8000 * t - 1) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n) := by
                ring
            _ ≤ (2 : ℝ) ^ (-(7000 * (t : ℤ))) * (m' : ℝ) := by gcongr
        have hm_ratio : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
            ((n : ℝ) / r) ^ ((s : ℝ) / 2) * (4096 / ε ^ 4) ≤ m' :=
          hnum_le.trans (mul_le_of_le_one_left hm'R.le
            (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)))
        obtain ⟨cert, hsound, hfail⟩ := oddKikuchi_refute_flexible hm' hs3 le_rfl (by omega)
          (by omega) hp_pos hε_pos hε_le1 hη hm_left hm_ratio (hD'_kw (4 * p)) ψ
        refine ⟨cert, hsound, ?_⟩
        have hch_mul : ((s - 1 : ℕ) : ℝ) * ((2 * n).choose r : ℝ) ≤ (2 * (n : ℝ)) ^ t := by
          have hch : ((2 * n).choose r : ℝ) ≤ (2 * (n : ℝ)) ^ r := by
            simpa using choose_le_pow_real (2 * n) r
          have hs_le_2n : ((s - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
            exact_mod_cast (show s - 1 ≤ 2 * n by omega)
          calc ((s - 1 : ℕ) : ℝ) * ((2 * n).choose r : ℝ)
              ≤ (2 * (n : ℝ)) * (2 * (n : ℝ)) ^ r :=
                mul_le_mul hs_le_2n hch (Nat.cast_nonneg _) (by positivity)
            _ = (2 * (n : ℝ)) ^ (r + 1) := (pow_succ' _ _).symm
            _ ≤ (2 * (n : ℝ)) ^ t :=
                pow_le_pow_right₀ (by linarith only [hn_ge1]) (by dsimp only [r]; omega)
        have hrat : (32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
            ((n : ℝ) / r) ^ ((s : ℝ) / 2) * (4096 / ε ^ 4)) / (m' : ℝ) ≤
            (2 : ℝ) ^ (-(7000 * (t : ℤ))) :=
          (div_le_iff₀ hm'R).mpr hnum_le
        have ht1 : ((s - 1 : ℕ) : ℝ) * (((2 * n).choose r : ℝ) *
            ((32 * (p : ℝ) * (256 * (288 : ℝ) ^ s) * (s : ℝ) *
              ((n : ℝ) / r) ^ ((s : ℝ) / 2) * (4096 / ε ^ 4)) / (m' : ℝ)) ^ p) ≤
            1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
          rw [← mul_assoc]
          calc (((s - 1 : ℕ) : ℝ) * ((2 * n).choose r : ℝ)) * _
              ≤ (2 * (n : ℝ)) ^ t * ((2 : ℝ) ^ (-(7000 * (t : ℤ)))) ^ p :=
                mul_le_mul hch_mul (pow_le_pow_left₀ (by positivity) hrat p)
                  (by positivity) (by positivity)
            _ ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := hdecay1
        have ht2 : ((s - 1 : ℕ) : ℝ) * (η * ((2 * n).choose r : ℝ) / (ε ^ 2 / 64) ^ (2 * p)) ≤
            1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := by
          have hinv64 : (64 / ε ^ 2) ^ (2 * p) ≤ ((2 : ℝ) ^ (16 * t)) ^ p := by
            have hbase : 64 / ε ^ 2 ≤ (2 : ℝ) ^ (8 * t) := by
              calc 64 / ε ^ 2 = 64 * (1 / ε) ^ 2 := by field_simp
                _ ≤ 64 * ((2 : ℝ) ^ (3 * t)) ^ 2 := by gcongr
                _ = (2 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (6 * t) := by
                    rw [← pow_mul, show 3 * t * 2 = 6 * t by ring]; norm_num
                _ = (2 : ℝ) ^ (6 + 6 * t) := (pow_add _ _ _).symm
                _ ≤ (2 : ℝ) ^ (8 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
            have hsq : (64 / ε ^ 2) ^ 2 ≤ (2 : ℝ) ^ (16 * t) := by
              calc (64 / ε ^ 2) ^ 2 ≤ ((2 : ℝ) ^ (8 * t)) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hbase 2
                _ = (2 : ℝ) ^ (16 * t) := by rw [← pow_mul]; congr 1; ring
            rw [pow_mul]
            exact pow_le_pow_left₀ (by positivity) hsq p
          have hrew : ((s - 1 : ℕ) : ℝ) * (η * ((2 * n).choose r : ℝ) / (ε ^ 2 / 64) ^ (2 * p)) =
              (((s - 1 : ℕ) : ℝ) * ((2 * n).choose r : ℝ)) * η * (64 / ε ^ 2) ^ (2 * p) := by
            rw [div_pow (ε ^ 2) (64 : ℝ) (2 * p), div_pow (64 : ℝ) (ε ^ 2) (2 * p)]
            field_simp
          rw [hrew]
          calc (((s - 1 : ℕ) : ℝ) * ((2 * n).choose r : ℝ)) * η * (64 / ε ^ 2) ^ (2 * p)
              ≤ (2 * (n : ℝ)) ^ t * η * ((2 : ℝ) ^ (16 * t)) ^ p :=
                mul_le_mul (mul_le_mul_of_nonneg_right hch_mul hη) hinv64
                  (by positivity) (by positivity)
            _ ≤ 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) := hdecay2_ge4 ht4
        have hsum : 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) + 1 / (6 * (t : ℝ) * (2 : ℝ) ^ t) =
            1 / (3 * (t : ℝ) * (2 : ℝ) ^ t) := by ring
        rw [mul_add] at hfail
        linarith only [hfail, ht1, ht2, hsum]

/-! ### Theorem 10 (`thm:nonadaptive-bit-probe`) and Theorem 4 (`thm: nonadaptive-ds-lb`) -/

/-- **Deterministic Certification Version of Theorem 10 (`thm:nonadaptive-bit-probe`)**:
Under the hypotheses of Theorem 10 (`3 ≤ t`, `2 ≤ n`, `m ≥ cNonAdaptive ^ t * n ^ ((t - 1) / 2) *
log n`, and `η`-biased `D` with `η ≤ (cBias * n) ^ (-(if t = 3 then 3 else 2 * t))`), there exists
a deterministic certificate `cert : (Fin m → Bool) → Prop` such that
`cert b → b ∉ Set.range C.eval` and `1 / 3 ≤ Pr[cert b]`. -/
theorem thm_nonadaptive_bit_probe_cert {t n m : ℕ}
    (ht : 3 ≤ t) (hn : 2 ≤ n) (hm : 0 < m)
    {η : ℝ} (hη : 0 ≤ η)
    (hη_le : η ≤ (cBias * (n : ℝ)) ^ (-(if t = 3 then (3 : ℤ) else (2 * (t : ℤ)))))
    {D : PMF (Fin m → Bool)} (hD : IsSmallBias η D)
    (C : NC0Circuit t n m)
    (hm_ge : cNonAdaptive ^ t * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n ≤ m) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → b ∉ Set.range C.eval) ∧
      (1 / 3 : ℝ) ≤ (D.toOuterMeasure {b | cert b}).toReal := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hhalf_ge1 : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) / 2 := by
    have : (2 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t - 1 by omega)
    linarith only [this]
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnrpow_ge_n : (n : ℝ) ≤ (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hhalf_ge1
  have hm_ge_big : (2 : ℝ) ^ (8000 * t - 1) * (n : ℝ) ≤ m := by
    rw [cNonAdaptive_eq, ← pow_mul] at hm_ge
    calc (2 : ℝ) ^ (8000 * t - 1) * (n : ℝ)
        = (2 : ℝ) ^ (8000 * t) * (n : ℝ) * (1 / 2 : ℝ) := by
          have hsplit : 8000 * t = (8000 * t - 1) + 1 := by omega
          conv_rhs => rw [hsplit, pow_succ]
          ring
      _ ≤ (2 : ℝ) ^ (8000 * t) * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n := by gcongr
      _ ≤ m := hm_ge
  by_cases h2tn : 2 * t ≤ n
  · let X : Finset (Fin m) := univ.filter (fun i : Fin m ↦ IsXorOrNxorAt C i)
    by_cases hmany : n + 1 ≤ #X
    · obtain ⟨J, c₀, hJne, _, hrel⟩ := exists_parity_relation_of_many_parities
        (fun i x ↦ C.eval x i) X (by omega) (fun i hi ↦ isXorOrNxorAt_iff.mp (mem_filter.mp hi).2)
      refine ⟨fun b ↦ parityOn J b ≠ c₀, fun b hcert ⟨x, hx⟩ ↦ hcert (hx ▸ hrel x), ?_⟩
      have hfail_le : (D.toOuterMeasure {b | parityOn J b = c₀}).toReal ≤ (1 + η) / 2 := by
        have hcomp := toOuterMeasure_toReal_add_compl D {b : Fin m → Bool | parityOn J b = false}
        have hiff := isSmallBias_iff_prob_even_parity.mp hD J hJne
        cases c₀ with
        | false => exact hiff.2
        | true =>
          have hcompl : {b : Fin m → Bool | parityOn J b = false}ᶜ =
              {b : Fin m → Bool | parityOn J b = true} := by
            ext b; simp [Set.mem_compl_iff]
          rw [hcompl] at hcomp
          linarith only [hcomp, hiff.1]
      have hη_small : η ≤ 1 / 3 := by
        have hbase_ge : (2 : ℝ) ^ (100 : ℕ) ≤ cBias * (n : ℝ) := by
          rw [cBias_eq]; nlinarith only [hn_ge1, show (0 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by positivity]
        by_cases ht3 : t = 3
        · simp only [ht3, ↓reduceIte] at hη_le
          have h1 : (cBias * (n : ℝ)) ^ (-3 : ℤ) ≤ ((2 : ℝ) ^ (100 : ℕ)) ^ (-3 : ℤ) := by
            rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, _root_.zpow_neg, _root_.zpow_neg,
              zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase_ge 3)
          refine (hη_le.trans h1).trans ?_
          rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast, ← pow_mul]
          have : (3 : ℝ) ≤ (2 : ℝ) ^ (100 * 3) := by
            calc (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ (100 * 3) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
        · simp only [ht3, ↓reduceIte] at hη_le
          have h1 : (cBias * (n : ℝ)) ^ (-(2 * (t : ℤ))) ≤
              ((2 : ℝ) ^ (100 : ℕ)) ^ (-(2 * (t : ℤ))) := by
            rw [show -(2 * (t : ℤ)) = -((2 * t : ℕ) : ℤ) by push_cast; ring,
              _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase_ge (2 * t))
          refine (hη_le.trans h1).trans ?_
          rw [show -(2 * (t : ℤ)) = -((2 * t : ℕ) : ℤ) by push_cast; ring,
            _root_.zpow_neg, zpow_natCast, ← pow_mul]
          have : (3 : ℝ) ≤ (2 : ℝ) ^ (100 * (2 * t)) := by
            calc (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ (100 * (2 * t)) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
      have hcomp := toOuterMeasure_toReal_add_compl D {b : Fin m → Bool | parityOn J b ≠ c₀}
      have heq : {b : Fin m → Bool | parityOn J b ≠ c₀}ᶜ =
          {b : Fin m → Bool | parityOn J b = c₀} := by ext b; simp [Set.mem_compl_iff]
      rw [heq] at hcomp
      linarith only [hcomp, hfail_le, hη_small]
    · push Not at hmany
      have hX_le : #X ≤ n := by omega
      let I : Finset (Fin m) := univ \ X
      let m' : ℕ := #I
      have hm'_eq : m' = m - #X := by
        dsimp only [m', I]
        rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin]
      have h2n_le_m : 2 * n ≤ m := by
        have h1 : (2 : ℝ) * n ≤ (2 : ℝ) ^ (8000 * t - 1) * n := by
          gcongr
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (8000 * t - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact_mod_cast h1.trans hm_ge_big
      have hm'_ge_half : (m : ℝ) / 2 ≤ m' := by
        have hnat : m ≤ 2 * m' := by omega
        have hR : (m : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have hm'_pos : 0 < m' := by omega
      have hm'_ge : (1 / 2 : ℝ) * cNonAdaptive ^ t * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) *
          Real.log n ≤ m' := by
        calc _ = (cNonAdaptive ^ t * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n) / 2 := by ring
          _ ≤ (m : ℝ) / 2 := div_le_div_of_nonneg_right hm_ge (by norm_num)
          _ ≤ m' := hm'_ge_half
      let e : Fin m' ≃ I := (Finset.equivFin I).symm
      let proj (b : Fin m → Bool) : Fin m' → Bool := fun j ↦ b (e j).1
      let D' : PMF (Fin m' → Bool) := D.map proj
      have hD' : IsSmallBias η D' := isSmallBias_marginal hD I
      let C' : NC0Circuit t n m' :=
        { vars := fun j ↦ C.vars (e j).1
          pred := fun j ↦ C.pred (e j).1 }
      have hno' : ∀ j : Fin m', ¬IsXorOrNxorAt C' j := by
        intro j hxor'
        obtain ⟨S, c, h⟩ := isXorOrNxorAt_iff.mp hxor'
        have hxorC : IsXorOrNxorAt C (e j).1 := isXorOrNxorAt_iff.mpr ⟨S, c, fun x ↦ by
          have hx := h x
          simpa [C', NC0Circuit.eval_apply] using hx⟩
        have hmemX : (e j).1 ∈ X := mem_filter.mpr ⟨mem_univ _, hxorC⟩
        exact (mem_sdiff.mp (e j).2).2 hmemX
      obtain ⟨schemes, hschemes⟩ := exists_nonadaptive_xor_schemes (by omega) (by omega) hm'_pos
        C' hno'
      have hex_cert : ∀ (s : Fin t) (α : Finset (Fin t)),
          ∃ cert : (Fin m' → Bool) → Prop,
            (∀ y, cert y → (schemes s α).val y ≤ 1 / ((t : ℝ) * (2 : ℝ) ^ (2 * t))) ∧
            (D'.toOuterMeasure {y | ¬cert y}).toReal ≤ 1 / (3 * (t : ℝ) * (2 : ℝ) ^ t) :=
        fun s α ↦ refute_nonadaptive_scheme ht h2tn s.isLt hm'_pos hη hη_le hD' (schemes s α)
          hm'_ge
      choose cert_sa hsound_sa hfail_sa using hex_cert
      let cert (b : Fin m → Bool) : Prop := ∀ (s : Fin t) (α : Finset (Fin t)), cert_sa s α (proj b)
      refine ⟨cert, ?_, ?_⟩
      · intro b hcert ⟨x, hx⟩
        apply hschemes (proj b) (fun s α ↦ hsound_sa s α (proj b) (hcert s α))
        refine ⟨x, ?_⟩
        funext j
        rw [NC0Circuit.eval_apply]
        dsimp only [C', proj]
        rw [← NC0Circuit.eval_apply, hx]
      · have hbad_sub : {b : Fin m → Bool | ¬cert b} ⊆
            ⋃ p ∈ (univ : Finset (Fin t × Finset (Fin t))),
              {b : Fin m → Bool | ¬cert_sa p.1 p.2 (proj b)} := by
          intro b hb
          simp only [Set.mem_ofPred_eq, cert, not_forall] at hb
          obtain ⟨s, α, hfail⟩ := hb
          exact Set.mem_biUnion (mem_univ (s, α)) hfail
        have hmap_prob : ∀ (s : Fin t) (α : Finset (Fin t)),
            (D.toOuterMeasure {b : Fin m → Bool | ¬cert_sa s α (proj b)}).toReal =
              (D'.toOuterMeasure {y : Fin m' → Bool | ¬cert_sa s α y}).toReal := by
          intro s α
          rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite]
          exact (sum_map_mul D proj (fun y ↦ if y ∈ {y | ¬cert_sa s α y} then (1 : ℝ) else 0)).symm
        have hfail_tot : (D.toOuterMeasure {b | ¬cert b}).toReal ≤ 1 / 3 := by
          have hmono : (D.toOuterMeasure {b | ¬cert b}).toReal ≤
              (D.toOuterMeasure (⋃ p ∈ (univ : Finset (Fin t × Finset (Fin t))),
                {b | ¬cert_sa p.1 p.2 (proj b)})).toReal :=
            ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hbad_sub)
          have hunion := pmf_prob_biUnion_le D (univ : Finset (Fin t × Finset (Fin t)))
            (fun p ↦ {b | ¬cert_sa p.1 p.2 (proj b)})
          calc (D.toOuterMeasure {b | ¬cert b}).toReal
              ≤ ∑ p : Fin t × Finset (Fin t),
                  (D.toOuterMeasure {b | ¬cert_sa p.1 p.2 (proj b)}).toReal := hmono.trans hunion
            _ = ∑ p : Fin t × Finset (Fin t),
                  (D'.toOuterMeasure {y | ¬cert_sa p.1 p.2 y}).toReal :=
                sum_congr rfl fun p _ ↦ hmap_prob p.1 p.2
            _ ≤ ∑ _p : Fin t × Finset (Fin t), (1 / (3 * (t : ℝ) * (2 : ℝ) ^ t)) :=
                sum_le_sum fun p _ ↦ hfail_sa p.1 p.2
            _ = (t : ℝ) * (2 : ℝ) ^ t * (1 / (3 * (t : ℝ) * (2 : ℝ) ^ t)) := by
                simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            _ = 1 / 3 := by
                have htpos : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
                have h2pos : (2 : ℝ) ^ t ≠ 0 := by positivity
                field_simp
        have hcomp := toOuterMeasure_toReal_add_compl D {b : Fin m → Bool | cert b}
        have heq : {b : Fin m → Bool | cert b}ᶜ = {b : Fin m → Bool | ¬cert b} := rfl
        rw [heq] at hcomp
        linarith only [hcomp, hfail_tot]
  · push Not at h2tn
    refine ⟨fun b ↦ b ∉ Set.range C.eval, fun _ h ↦ h, ?_⟩
    have hrange := prob_mem_range_le_two_pow_mul C.eval hη hD
    have hm_ge_4t : 4 * t ≤ m := by
      have h1 : (4 * (t : ℝ)) ≤ (2 : ℝ) ^ (8000 * t - 1) * n := by
        have ht_le : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
        calc 4 * (t : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ t := by gcongr; norm_num
          _ = (2 : ℝ) ^ (2 + t) := (pow_add _ _ _).symm
          _ ≤ (2 : ℝ) ^ (8000 * t - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (2 : ℝ) ^ (8000 * t - 1) * n := le_mul_of_one_le_right (by positivity) hn_ge1
      exact_mod_cast h1.trans hm_ge_big
    have hterm1 : (2 : ℝ) ^ n * ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 3 := by
      have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2m : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ (4 * t))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm_ge_4t)
      calc (2 : ℝ) ^ n * ((2 : ℝ) ^ m)⁻¹
          ≤ (2 : ℝ) ^ (2 * t) * ((2 : ℝ) ^ (4 * t))⁻¹ :=
            mul_le_mul h2n h2m (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (2 * t))⁻¹ := by
            rw [show 4 * t = 2 * t + 2 * t by ring, pow_add, mul_inv]; field_simp
        _ ≤ 1 / 3 := by
            have : (3 : ℝ) ≤ (2 : ℝ) ^ (2 * t) := by
              calc (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
                _ ≤ (2 : ℝ) ^ (2 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
            exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
    have hterm2 : (2 : ℝ) ^ n * η ≤ 1 / 3 := by
      have hbase_ge : (2 : ℝ) ^ (100 : ℕ) ≤ cBias * (n : ℝ) := by
        rw [cBias_eq]; nlinarith only [hn_ge1, show (0 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by positivity]
      by_cases ht3 : t = 3
      · simp only [ht3, ↓reduceIte] at hη_le
        have h1 : η ≤ ((2 : ℝ) ^ (300 : ℕ))⁻¹ := by
          refine hη_le.trans ?_
          rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast]
          exact inv_anti₀ (by positivity)
            ((pow_le_pow_left₀ (by positivity) hbase_ge 3).trans_eq' (by rw [← pow_mul]))
        calc (2 : ℝ) ^ n * η ≤ (2 : ℝ) ^ (6 : ℕ) * ((2 : ℝ) ^ (300 : ℕ))⁻¹ :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) h1 hη (by positivity)
          _ ≤ 1 / 3 := by
              rw [show (300 : ℕ) = 6 + 294 by rfl, pow_add, mul_inv]
              have heq : (2 : ℝ) ^ (6 : ℕ) * (((2 : ℝ) ^ (6 : ℕ))⁻¹ * ((2 : ℝ) ^ (294 : ℕ))⁻¹) =
                  ((2 : ℝ) ^ (294 : ℕ))⁻¹ := by field_simp
              rw [heq]
              have : (3 : ℝ) ≤ (2 : ℝ) ^ (294 : ℕ) := by
                calc (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
                  _ ≤ (2 : ℝ) ^ (294 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
              exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
      · simp only [ht3, ↓reduceIte] at hη_le
        have h1 : η ≤ ((2 : ℝ) ^ (200 * t))⁻¹ := by
          refine hη_le.trans ?_
          rw [show -(2 * (t : ℤ)) = -((2 * t : ℕ) : ℤ) by push_cast; ring,
            _root_.zpow_neg, zpow_natCast]
          exact inv_anti₀ (by positivity)
            ((pow_le_pow_left₀ (by positivity) hbase_ge (2 * t)).trans_eq'
              (by rw [← pow_mul, show 100 * (2 * t) = 200 * t by ring]))
        calc (2 : ℝ) ^ n * η ≤ (2 : ℝ) ^ (2 * t) * ((2 : ℝ) ^ (200 * t))⁻¹ :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) h1 hη (by positivity)
          _ = ((2 : ℝ) ^ (198 * t))⁻¹ := by
              rw [show 200 * t = 2 * t + 198 * t by ring, pow_add, mul_inv]; field_simp
          _ ≤ 1 / 3 := by
              have : (3 : ℝ) ≤ (2 : ℝ) ^ (198 * t) := by
                calc (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
                  _ ≤ (2 : ℝ) ^ (198 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
              exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
    have hcomp := toOuterMeasure_toReal_add_compl D {b : Fin m → Bool | b ∉ Set.range C.eval}
    have heq : {b : Fin m → Bool | b ∉ Set.range C.eval}ᶜ =
        {b : Fin m → Bool | b ∈ Set.range C.eval} := by ext b; simp [Set.mem_compl_iff]
    rw [heq] at hcomp
    rw [mul_add] at hrange
    linarith only [hcomp, hrange, hterm1, hterm2]

/-- **Theorem 10 (`thm:nonadaptive-bit-probe`, `main.tex:666-674`)**:
For any `t ≥ 3`, `n ≥ 2`, `m ≥ cNonAdaptive ^ t * n ^ ((t - 1) / 2) * log n`, any `η`-biased
distribution `D` over `Fin m → Bool` with `η ≤ (cBias * n) ^ (-(if t = 3 then 3 else 2 * t))`,
and any `NC^0_t` circuit `C : (Fin n → Bool) → (Fin m → Bool)`:
`Pr_{b ~ D}[b ∈ Set.range C.eval] ≤ 2 / 3`. -/
theorem thm_nonadaptive_bit_probe {t n m : ℕ}
    (ht : 3 ≤ t) (hn : 2 ≤ n) (hm : 0 < m)
    {η : ℝ} (hη : 0 ≤ η)
    (hη_le : η ≤ (cBias * (n : ℝ)) ^ (-(if t = 3 then (3 : ℤ) else (2 * (t : ℤ)))))
    {D : PMF (Fin m → Bool)} (hD : IsSmallBias η D)
    (C : NC0Circuit t n m)
    (hm_ge : cNonAdaptive ^ t * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n ≤ m) :
    (D.toOuterMeasure {b | b ∈ Set.range C.eval}).toReal ≤ 2 / 3 := by
  obtain ⟨cert, hsound, hprob⟩ := thm_nonadaptive_bit_probe_cert ht hn hm hη hη_le hD C hm_ge
  have hsub : {b : Fin m → Bool | b ∈ Set.range C.eval} ⊆ {b | cert b}ᶜ := by
    intro b hb hcert
    exact hsound b hcert hb
  have hmono : (D.toOuterMeasure {b | b ∈ Set.range C.eval}).toReal ≤
      (D.toOuterMeasure {b | cert b}ᶜ).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
  have hcomp := toOuterMeasure_toReal_add_compl D {b : Fin m → Bool | cert b}
  linarith only [hmono, hcomp, hprob]

/-- **Flagship `t = 3` Case of Theorem 10 (`main.tex:666-674`)**:
With literal `(cBias * n) ^ (-3)` bias (matching `main.tex:667` verbatim!), for any `n ≥ 2`,
`m ≥ cNonAdaptive ^ 3 * n * log n`, and any `NC^0_3` circuit `C`:
`Pr_{b ~ D}[b ∈ Set.range C.eval] ≤ 2 / 3`. -/
theorem thm_nonadaptive_bit_probe_t3 {n m : ℕ}
    (hn : 2 ≤ n) (hm : 0 < m)
    {η : ℝ} (hη : 0 ≤ η) (hη_le : η ≤ (cBias * (n : ℝ)) ^ (-3 : ℤ))
    {D : PMF (Fin m → Bool)} (hD : IsSmallBias η D)
    (C : NC0Circuit 3 n m)
    (hm_ge : cNonAdaptive ^ 3 * (n : ℝ) * Real.log n ≤ m) :
    (D.toOuterMeasure {b | b ∈ Set.range C.eval}).toReal ≤ 2 / 3 := by
  have hm_ge' : cNonAdaptive ^ 3 * (n : ℝ) ^ (((3 - 1 : ℕ) : ℝ) / 2) * Real.log n ≤ m := by
    have h1 : (((3 - 1 : ℕ) : ℝ) / 2) = (1 : ℝ) := by norm_num
    rwa [h1, Real.rpow_one]
  exact thm_nonadaptive_bit_probe le_rfl hn hm hη (by simpa using hη_le) hD C hm_ge'

/-- **Theorem 4 (`thm: nonadaptive-ds-lb`, `main.tex:173-180`)**:
If a static nonadaptive bit-probe data structure `DS` with time `t ≥ 3` and space `S` solves a
problem `f : Fin N → Fin m → Bool` whose rows cover the support of an `η`-biased distribution `D`
over `Fin m → Bool` (`m ≥ 2`, `η ≤ (cBias * max 2 S) ^ (-(if t = 3 then 3 else 2 * t))`), then
`S ≥ (m / (cNonAdaptive ^ t * log m)) ^ (2 / (t - 1))`. -/
theorem thm_nonadaptive_ds_lb {N m S t : ℕ} {f : Fin N → Fin m → Bool}
    (ht : 3 ≤ t) (hm : 2 ≤ m)
    {η : ℝ} (hη : 0 ≤ η)
    (hη_le : η ≤ (cBias * (max 2 S : ℕ)) ^ (-(if t = 3 then (3 : ℤ) else (2 * (t : ℤ)))))
    {D : PMF (Fin m → Bool)} (hD : IsSmallBias η D)
    (DS : StaticNonAdaptiveBitProbeDS f S t)
    (hcov : ∀ b ∈ D.support, ∃ i : Fin N, f i = b) :
    ((m : ℝ) / (cNonAdaptive ^ t * Real.log m)) ^ (2 / ((t - 1 : ℕ) : ℝ)) ≤ S := by
  have hm_pos : 0 < m := by omega
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hc_pos : 0 < cNonAdaptive ^ t := by rw [cNonAdaptive_eq]; positivity
  have hmem_range : ∀ b ∈ D.support, b ∈ Set.range DS.query.eval := by
    intro b hb
    obtain ⟨i, rfl⟩ := hcov b hb
    exact ⟨DS.init i, funext fun j ↦ DS.correct i j⟩
  have hprob1 : (D.toOuterMeasure {b | b ∈ Set.range DS.query.eval}).toReal = 1 := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    have h1 : ∀ b : Fin m → Bool,
        (D b).toReal * (if b ∈ {b | b ∈ Set.range DS.query.eval} then (1 : ℝ) else 0) =
          (D b).toReal := by
      intro b
      by_cases hmem : b ∈ D.support
      · rw [ite_eq_left (show b ∈ {b | b ∈ Set.range DS.query.eval} from hmem_range b hmem),
          mul_one]
      · have h0 : D b = 0 := by simpa [PMF.mem_support_iff] using hmem
        simp [h0]
    simp_rw [h1, sum_toReal]
  have hS2 : 2 ≤ S := by
    by_contra hlt
    push Not at hlt
    have hS1 : S ≤ 1 := by omega
    have hmax2 : (max 2 S : ℕ) = 2 := by omega
    rw [hmax2] at hη_le
    have hη_le16 : η ≤ 1 / 16 := by
      have hbase_ge : (2 : ℝ) ^ (100 : ℕ) ≤ cBias * ((2 : ℕ) : ℝ) := by
        rw [cBias_eq]; norm_num
      by_cases ht3 : t = 3
      · simp only [ht3, ↓reduceIte] at hη_le
        refine hη_le.trans ?_
        rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast]
        have h2 : (16 : ℝ) ≤ (cBias * ((2 : ℕ) : ℝ)) ^ 3 := by
          calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (300 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ = ((2 : ℝ) ^ (100 : ℕ)) ^ 3 := by rw [← pow_mul]
            _ ≤ (cBias * ((2 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hbase_ge 3
        exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
      · simp only [ht3, ↓reduceIte] at hη_le
        refine hη_le.trans ?_
        rw [show -(2 * (t : ℤ)) = -((2 * t : ℕ) : ℤ) by push_cast; ring,
          _root_.zpow_neg, zpow_natCast]
        have h2 : (16 : ℝ) ≤ (cBias * ((2 : ℕ) : ℝ)) ^ (2 * t) := by
          calc (16 : ℝ) ≤ ((2 : ℝ) ^ (100 : ℕ)) ^ (2 * t) := by
                rw [← pow_mul]
                calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
                  _ ≤ (2 : ℝ) ^ (100 * (2 * t)) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ ≤ (cBias * ((2 : ℕ) : ℝ)) ^ (2 * t) :=
                pow_le_pow_left₀ (by positivity) hbase_ge (2 * t)
        exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
    have hrange := prob_mem_range_le_two_pow_mul DS.query.eval hη hD
    have h2S : (2 : ℝ) ^ S ≤ 2 := by
      calc (2 : ℝ) ^ S ≤ (2 : ℝ) ^ (1 : ℕ) := pow_le_pow_right₀ (by norm_num) hS1
        _ = 2 := by norm_num
    have h2m : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 4 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
    have hlt1 : (2 : ℝ) ^ S * (((2 : ℝ) ^ m)⁻¹ + η) < 1 := by
      calc (2 : ℝ) ^ S * (((2 : ℝ) ^ m)⁻¹ + η)
          ≤ 2 * (1 / 4 + 1 / 16) := mul_le_mul h2S (by linarith only [h2m, hη_le16])
            (by positivity) (by norm_num)
        _ < 1 := by norm_num
    linarith only [hprob1, hrange, hlt1]
  by_contra hlt
  push Not at hlt
  have hS_pos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hmaxS : (max 2 S : ℕ) = S := max_eq_right hS2
  rw [hmaxS] at hη_le
  have hexp_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) / 2 := by
    have : (2 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t - 1 by omega)
    linarith only [this]
  have hpow_lt : (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) <
      (m : ℝ) / (cNonAdaptive ^ t * Real.log m) := by
    have h1 := Real.rpow_lt_rpow hS_pos.le hlt hexp_pos
    rw [← Real.rpow_mul (by positivity)] at h1
    have hcancel : (2 / ((t - 1 : ℕ) : ℝ)) * (((t - 1 : ℕ) : ℝ) / 2) = 1 := by
      have hne : (((t - 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (show t - 1 ≠ 0 by omega)
      field_simp
    rwa [hcancel, Real.rpow_one] at h1
  have hm_gt : cNonAdaptive ^ t * (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log m < m := by
    have h1 := (lt_div_iff₀ (mul_pos hc_pos hlogm_pos)).mp hpow_lt
    linarith only [h1]
  have hSm : (S : ℝ) ≤ m := by
    have hS_ge1 : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
    have hS_le_rpow : (S : ℝ) ≤ (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := by
      calc (S : ℝ) = (S : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hS_ge1 (by
              have : (2 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t - 1 by omega)
              linarith only [this])
    have hcl_ge1 : (1 : ℝ) ≤ cNonAdaptive ^ t * Real.log m := by
      have hlogm_ge : (1 / 2 : ℝ) ≤ Real.log m :=
        (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
      have hc2 : (2 : ℝ) ≤ cNonAdaptive ^ t := by
        rw [cNonAdaptive_eq, ← pow_mul]
        exact le_self_pow₀ (by norm_num) (by omega)
      nlinarith only [hlogm_ge, hc2]
    have h1 : (S : ℝ) ≤ cNonAdaptive ^ t * (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log m := by
      calc (S : ℝ) ≤ (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := hS_le_rpow
        _ = 1 * (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) := (one_mul _).symm
        _ ≤ (cNonAdaptive ^ t * Real.log m) * (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hcl_ge1 (by positivity)
        _ = cNonAdaptive ^ t * (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log m := by ring
    linarith only [h1, hm_gt]
  have hm_ge : cNonAdaptive ^ t * (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log S ≤ m := by
    have hlog_le : Real.log S ≤ Real.log m := Real.log_le_log hS_pos hSm
    have h1 : cNonAdaptive ^ t * (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log S ≤
        cNonAdaptive ^ t * (S : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log m := by gcongr
    linarith only [h1, hm_gt]
  have hle23 := thm_nonadaptive_bit_probe ht hS2 hm_pos hη hη_le hD DS.query hm_ge
  linarith only [hprob1, hle23]

end Papers.arxiv_2507_22265
