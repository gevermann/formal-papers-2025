module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.Finite.Basic

/-!
# Section 5.2 (Part 1): Asymptotic Factorial, Double-Factorial, and `|GL_k(q)|` Bounds

This module formalizes the asymptotic counting lemmas of Section 5.2 (`sec:swap-operators`,
`main.tex:867-927`) of Guyot and Jaques, *On the Addressability Problem on CSS Codes*, together
with compiling counterexamples for the literal pointwise statements and intermediate `|GL_k(q)|`
inequality.

## Main results

- `counterexample_integral_pas_beau_pointwise`, `counterexample_double_factorial_pointwise`:
  counterexamples showing that the literal pointwise inequalities `ρ_n + ρ'_n > 1` and
  `½ ρ_n + ρ'_n > 1` in Lemma `integral_pas_beau` and Corollary `cor:count-double-factorial`
  require a uniform positive gap `ε > 0`.
- `eventually_factorial_div_lt_factorial`: repaired Lemma `integral_pas_beau` (`main.tex:867-887`).
- `eventually_factorial_div_lt_doubleFactorial`,
  `eventually_factorial_div_lt_matching_doubleFactorial`: repaired Corollary
  `cor:count-double-factorial` (`main.tex:889-899`).
- `card_GL_fin2_zmod2_lt_eight`, `pow_sq_lt_mul_card_GL`,
  `eventually_factorial_div_lt_pow_and_card_GL`: counterexample to the literal intermediate bound
  `q^(k^2 - 1) ≤ |GL_k(q)|` (`main.tex:924`) at `k = q = 2`, together with the sharp bound
  `q^(k^2) < q^2 * |GL_k(q)|` and Lemma `lem:count-GLn` (`main.tex:901-927`).
-/

open scoped Matrix Nat

namespace Papers.arxiv_2502_13889

public section

/-! ### 1. Elementary factorial and double-factorial inequalities -/

/-- For `b ≤ n`, `n! / b! ≤ n^(n - b)`. -/
theorem factorial_div_le_pow {n b : ℕ} (hb : b ≤ n) :
    n.factorial / b.factorial ≤ n ^ (n - b) := by
  have hsub : n - (n - b) = b := Nat.sub_sub_self hb
  have hdesc : n.descFactorial (n - b) = n.factorial / b.factorial := by
    rw [Nat.descFactorial_eq_div (Nat.sub_le n b), hsub]
  rw [← hdesc]
  exact Nat.descFactorial_le_pow n (n - b)

/-- Real-cast version of `factorial_div_le_pow`: `(n! / b! : ℝ) ≤ n^(n - b)` when `b ≤ n`. -/
theorem cast_factorial_div_le_pow {n b : ℕ} (hb : b ≤ n) :
    ((n.factorial / b.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ (n - b) := by
  exact_mod_cast factorial_div_le_pow hb

/-- Stirling-free elementary lower bound: `a^a / exp(a) ≤ a!`. -/
theorem pow_div_exp_le_factorial (a : ℕ) :
    (a : ℝ) ^ a / Real.exp (a : ℝ) ≤ (a.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (a : ℝ) (Nat.cast_nonneg a) a
  have hexp : (0 : ℝ) < Real.exp (a : ℝ) := Real.exp_pos _
  have hfac : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  rw [div_le_iff₀ hexp]
  rw [div_le_iff₀ hfac] at h
  linarith

/-- Elementary inequality `a! ≤ (a‼)^2`. -/
theorem factorial_le_doubleFactorial_sq : ∀ a : ℕ, a.factorial ≤ (a.doubleFactorial) ^ 2
  | 0 => by decide
  | 1 => by decide
  | a + 2 => by
    have ih := factorial_le_doubleFactorial_sq a
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.doubleFactorial_add_two, mul_pow]
    have h1 : (a + 2) * (a + 1) ≤ (a + 2) ^ 2 := by nlinarith
    calc (a + 2) * ((a + 1) * a.factorial)
        = ((a + 2) * (a + 1)) * a.factorial := by ring
      _ ≤ (a + 2) ^ 2 * (a.doubleFactorial) ^ 2 := Nat.mul_le_mul h1 ih

/-- Monotonicity of double factorials: `a ≤ b → a‼ ≤ b‼`. -/
theorem doubleFactorial_mono : ∀ {a b : ℕ}, a ≤ b → a.doubleFactorial ≤ b.doubleFactorial := by
  have hstep : ∀ n : ℕ, n.doubleFactorial ≤ (n + 1).doubleFactorial := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => decide
      | 1 => decide
      | m + 2 =>
        rw [Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
        exact Nat.mul_le_mul (by omega) (ih m (by omega))
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (hstep _)

private lemma factorial_lt_two_mul_doubleFactorial {n : ℕ} (hn : 1 ≤ n) :
    n.factorial < (2 * n).doubleFactorial := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hih := ih hk
      have heq : 2 * (k + 2) = 2 * (k + 1) + 2 := by omega
      rw [heq, Nat.doubleFactorial_add_two, Nat.factorial_succ]
      have h1 : k + 2 < 2 * (k + 2) := by omega
      exact Nat.mul_lt_mul_of_lt_of_le' h1 (le_of_lt hih) (Nat.factorial_pos _)

/-! ### 2. Lemma `integral_pas_beau` and Corollary `cor:count-double-factorial` -/

/-- **Counterexample to literal Lemma `integral_pas_beau`** (`main.tex:867-887`):
Pointwise `a n / n + b n / n > 1` (without a uniform positive gap `ε > 0`) does NOT imply
`n! / (b n)! < (a n)!` eventually. Taking `a n = b n = n / 2 + 1` gives `a n / n + b n / n > 1`
for all `n ≥ 2`, yet `((m + 1)!)^2 ≤ (2m)!`, hence `(2m)! / (m + 1)! ≥ (m + 1)!`, for all
`m ≥ 3`. -/
theorem counterexample_integral_pas_beau_pointwise :
    let a : ℕ → ℕ := fun n ↦ n / 2 + 1
    let b : ℕ → ℕ := fun n ↦ n / 2 + 1
    (∀ n ≥ 2, (1 : ℝ) < (a n : ℝ) / (n : ℝ) + (b n : ℝ) / (n : ℝ)) ∧
    (∀ n₀ : ℕ, ∃ n ≥ n₀, b n ≤ n ∧ ¬ (n.factorial / (b n).factorial < (a n).factorial)) := by
  intro a b
  constructor
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [← add_div, one_lt_div hn_pos]
    have hnat : n < a n + b n := by dsimp [a, b]; omega
    exact_mod_cast hnat
  · have hsq : ∀ m ≥ 3, ((m + 1).factorial) ^ 2 ≤ (2 * m).factorial := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have heq : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [heq, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, mul_pow]
        have hcmp : (k + 2) ^ 2 ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
        calc (k + 2) ^ 2 * ((k + 1).factorial) ^ 2
            ≤ ((2 * k + 2) * (2 * k + 1)) * (2 * k).factorial := Nat.mul_le_mul hcmp ih
          _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by ring
    intro n₀
    let m := max n₀ 3
    refine ⟨2 * m, by omega, by dsimp [b]; omega, ?_⟩
    have hm3 : 3 ≤ m := le_max_right n₀ 3
    have hab : a (2 * m) = m + 1 := by dsimp [a]; omega
    have hbb : b (2 * m) = m + 1 := by dsimp [b]; omega
    rw [hab, hbb, not_lt]
    have hle : (m + 1).factorial * (m + 1).factorial ≤ (2 * m).factorial := by
      simpa [sq] using hsq m hm3
    exact (Nat.le_div_iff_mul_le (Nat.factorial_pos (m + 1))).mpr hle

private lemma exists_eventually_ge_max {P : ℕ → Prop} (n₁ N : ℕ)
    (h : ∀ n, n₁ ≤ n → 2 ≤ n → N ≤ n → P n) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, P n :=
  ⟨max (max n₁ 2) N, fun n hn ↦
    h n (le_trans (le_trans (le_max_left n₁ 2) (le_max_left _ N)) hn)
      (le_trans (le_trans (le_max_right n₁ 2) (le_max_left _ N)) hn)
      (le_trans (le_max_right _ N) hn)⟩

/-- **Lemma `integral_pas_beau` (repaired)** (`main.tex:867-887`):
If `b n ≤ n` and `(a n : ℝ) / n + (b n : ℝ) / n ≥ 1 + ε` eventually for a fixed `ε > 0`,
then `n! / (b n)! < (a n)!` for all sufficiently large `n`. -/
theorem eventually_factorial_div_lt_factorial {a b : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (n₁ : ℕ)
    (hb : ∀ n ≥ n₁, b n ≤ n)
    (hrate : ∀ n ≥ n₁, (1 : ℝ) + ε ≤ (a n : ℝ) / (n : ℝ) + (b n : ℝ) / (n : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, n.factorial / (b n).factorial < (a n).factorial := by
  let C : ℝ := |Real.log ε| + 1
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (C / ε))
  refine exists_eventually_ge_max n₁ N fun n hn1 hn2 hnN ↦ ?_
  have hbn : b n ≤ n := hb n hn1
  by_cases ha_big : n < a n
  · calc n.factorial / (b n).factorial
        ≤ n.factorial := Nat.div_le_self _ _
      _ < (n + 1).factorial := by
        rw [Nat.factorial_succ]
        have hpos : 0 < n.factorial := Nat.factorial_pos n
        nlinarith
      _ ≤ (a n).factorial := Nat.factorial_le (by omega)
  · push Not at ha_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum : (1 + ε) * (n : ℝ) ≤ (a n : ℝ) + (b n : ℝ) := by
      have hr := hrate n hn1
      rw [← add_div, le_div_iff₀ hn_pos] at hr
      linarith
    have ha_lower : ε * (n : ℝ) ≤ (a n : ℝ) := by
      have hbnR : (b n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
      linarith
    have ha_pos : (0 : ℝ) < (a n : ℝ) := lt_of_lt_of_le (mul_pos hε hn_pos) ha_lower
    have ha_upper : (a n : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_big
    have hsub_le : ((n - b n : ℕ) : ℝ) ≤ (a n : ℝ) - ε * (n : ℝ) := by
      rw [Nat.cast_sub hbn]; linarith
    have hlog_n_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_n_gt : C / ε < Real.log (n : ℝ) := by
      have hgt : Real.exp (C / ε) < (n : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast hnN)
      calc C / ε = Real.log (Real.exp (C / ε)) := (Real.log_exp _).symm
        _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos _) hgt
    have hε_log_n : C < ε * Real.log (n : ℝ) := by
      rwa [div_lt_iff₀ hε, mul_comm] at hlog_n_gt
    have hlog_a_ge : Real.log ε + Real.log (n : ℝ) ≤ Real.log (a n : ℝ) := by
      rw [← Real.log_mul (ne_of_gt hε) (ne_of_gt hn_pos)]
      exact Real.log_le_log (mul_pos hε hn_pos) ha_lower
    have hlog_eps_ge : -C ≤ Real.log ε - 1 := by
      dsimp [C]; linarith [neg_abs_le (Real.log ε)]
    have ha_term : -(n : ℝ) * C ≤ (a n : ℝ) * (Real.log ε - 1) := by
      have h1 : (a n : ℝ) * (-C) ≤ (a n : ℝ) * (Real.log ε - 1) :=
        mul_le_mul_of_nonneg_left hlog_eps_ge (le_of_lt ha_pos)
      have hC_nonneg : 0 ≤ C := by dsimp [C]; linarith [abs_nonneg (Real.log ε)]
      nlinarith
    have hlog_lt :
        ((n - b n : ℕ) : ℝ) * Real.log (n : ℝ) <
          (a n : ℝ) * Real.log (a n : ℝ) - (a n : ℝ) := by
      have h1 : ((n - b n : ℕ) : ℝ) * Real.log (n : ℝ) ≤
          ((a n : ℝ) - ε * (n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsub_le (le_of_lt hlog_n_pos)
      have h2 : (a n : ℝ) * (Real.log ε + Real.log (n : ℝ)) - (a n : ℝ) ≤
          (a n : ℝ) * Real.log (a n : ℝ) - (a n : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_a_ge (le_of_lt ha_pos)]
      have h3 : 0 < (n : ℝ) * (ε * Real.log (n : ℝ) - C) :=
        mul_pos hn_pos (sub_pos.mpr hε_log_n)
      linarith
    have hexp_lt :
        (n : ℝ) ^ (n - b n) < (a n : ℝ) ^ (a n) / Real.exp (a n : ℝ) := by
      have hlhs : Real.exp (((n - b n : ℕ) : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (n - b n) := by
        rw [Real.exp_nat_mul, Real.exp_log hn_pos]
      have hrhs : Real.exp ((a n : ℝ) * Real.log (a n : ℝ) - (a n : ℝ)) =
          (a n : ℝ) ^ (a n) / Real.exp (a n : ℝ) := by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log ha_pos]
      rw [← hlhs, ← hrhs]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hreal : ((n.factorial / (b n).factorial : ℕ) : ℝ) < ((a n).factorial : ℝ) :=
      lt_of_le_of_lt (cast_factorial_div_le_pow hbn)
        (lt_of_lt_of_le hexp_lt (pow_div_exp_le_factorial (a n)))
    exact_mod_cast hreal

/-- **Counterexample to literal Corollary `cor:count-double-factorial`** (`main.tex:889-899`):
Pointwise `½ (a n / n) + b n / n > 1` without a uniform gap `ε > 0` does NOT imply
`n! / (b n)! < (a n)‼` eventually. Taking `a n = n` and `b n = n / 2 + 1` gives
`½ (a n / n) + b n / n > 1` for all `n ≥ 2`, yet `(m + 1)! * (2m)‼ ≤ (2m)!` for all `m ≥ 5`. -/
theorem counterexample_double_factorial_pointwise :
    let a : ℕ → ℕ := fun n ↦ n
    let b : ℕ → ℕ := fun n ↦ n / 2 + 1
    (∀ n ≥ 2, (1 : ℝ) < (1 / 2 : ℝ) * ((a n : ℝ) / (n : ℝ)) + (b n : ℝ) / (n : ℝ)) ∧
    (∀ n₀ : ℕ, ∃ n ≥ n₀, b n ≤ n ∧
      ¬ (n.factorial / (b n).factorial < (a n).doubleFactorial)) := by
  intro a b
  constructor
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (a n : ℝ) / (n : ℝ) = 1 := div_self (ne_of_gt hn_pos)
    rw [h1, mul_one]
    have h2 : (1 / 2 : ℝ) < (b n : ℝ) / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hn_pos]
      have hnat : n < 2 * b n := by dsimp [b]; omega
      have hR : (n : ℝ) < 2 * (b n : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  · have hmul : ∀ m ≥ 5, (m + 1).factorial * (2 * m).doubleFactorial ≤ (2 * m).factorial := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have heq : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [heq, Nat.doubleFactorial_add_two, Nat.factorial_succ, Nat.factorial_succ,
          Nat.factorial_succ]
        have hcmp : k + 2 ≤ 2 * k + 1 := by omega
        calc ((k + 2) * (k + 1).factorial) * ((2 * k + 2) * (2 * k).doubleFactorial)
            = (2 * k + 2) * ((k + 2) * ((k + 1).factorial * (2 * k).doubleFactorial)) := by ring
          _ ≤ (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hcmp ih)
    intro n₀
    let m := max n₀ 5
    refine ⟨2 * m, by omega, by dsimp [b]; omega, ?_⟩
    have hm5 : 5 ≤ m := le_max_right n₀ 5
    have hab : a (2 * m) = 2 * m := rfl
    have hbb : b (2 * m) = m + 1 := by dsimp [b]; omega
    rw [hab, hbb, not_lt]
    have hle : (2 * m).doubleFactorial * (m + 1).factorial ≤ (2 * m).factorial := by
      rw [mul_comm]; exact hmul m hm5
    exact (Nat.le_div_iff_mul_le (Nat.factorial_pos (m + 1))).mpr hle

/-- **Corollary `cor:count-double-factorial` (repaired)** (`main.tex:889-899`):
If `b n ≤ n` and `(1 / 2) * (a n / n) + (b n / n) ≥ 1 + ε` eventually for a fixed `ε > 0`,
then `n! / (b n)! < (a n)‼` for all sufficiently large `n`. -/
theorem eventually_factorial_div_lt_doubleFactorial {a b : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (n₁ : ℕ)
    (hb : ∀ n ≥ n₁, b n ≤ n)
    (hrate : ∀ n ≥ n₁, (1 : ℝ) + ε ≤
      (1 / 2 : ℝ) * ((a n : ℝ) / (n : ℝ)) + (b n : ℝ) / (n : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, n.factorial / (b n).factorial < (a n).doubleFactorial := by
  let C : ℝ := |Real.log (2 * ε)| + 1
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (C / ε))
  refine exists_eventually_ge_max n₁ N fun n hn1 hn2 hnN ↦ ?_
  have hbn : b n ≤ n := hb n hn1
  by_cases ha_big : 2 * n ≤ a n
  · calc n.factorial / (b n).factorial
        ≤ n.factorial := Nat.div_le_self _ _
      _ < (2 * n).doubleFactorial := factorial_lt_two_mul_doubleFactorial (by omega)
      _ ≤ (a n).doubleFactorial := doubleFactorial_mono ha_big
  · push Not at ha_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum : (2 + 2 * ε) * (n : ℝ) ≤ (a n : ℝ) + 2 * (b n : ℝ) := by
      have hr := hrate n hn1
      have hr' : (1 + ε) * (n : ℝ) ≤ (1 / 2 : ℝ) * (a n : ℝ) + (b n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hr (le_of_lt hn_pos)
        have hsimp : ((1 / 2 : ℝ) * ((a n : ℝ) / (n : ℝ)) + (b n : ℝ) / (n : ℝ)) * (n : ℝ) =
            (1 / 2 : ℝ) * (a n : ℝ) + (b n : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        linarith
      linarith
    have h2ε : 0 < 2 * ε := by linarith
    have ha_lower : (2 * ε) * (n : ℝ) ≤ (a n : ℝ) := by
      have hbnR : (b n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
      linarith
    have ha_pos : (0 : ℝ) < (a n : ℝ) := lt_of_lt_of_le (mul_pos h2ε hn_pos) ha_lower
    have ha_upper : (a n : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (le_of_lt ha_big)
    have hsub_le : (2 * ((n - b n : ℕ) : ℝ)) ≤ (a n : ℝ) - (2 * ε) * (n : ℝ) := by
      rw [Nat.cast_sub hbn]; linarith
    have hlog_n_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_n_gt : C / ε < Real.log (n : ℝ) := by
      have hgt : Real.exp (C / ε) < (n : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast hnN)
      calc C / ε = Real.log (Real.exp (C / ε)) := (Real.log_exp _).symm
        _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos _) hgt
    have hε_log_n : C < ε * Real.log (n : ℝ) := by
      rwa [div_lt_iff₀ hε, mul_comm] at hlog_n_gt
    have hlog_a_ge : Real.log (2 * ε) + Real.log (n : ℝ) ≤ Real.log (a n : ℝ) := by
      rw [← Real.log_mul (ne_of_gt h2ε) (ne_of_gt hn_pos)]
      exact Real.log_le_log (mul_pos h2ε hn_pos) ha_lower
    have hlog_2eps_ge : -C ≤ Real.log (2 * ε) - 1 := by
      dsimp [C]; linarith [neg_abs_le (Real.log (2 * ε))]
    have ha_term : -2 * (n : ℝ) * C ≤ (a n : ℝ) * (Real.log (2 * ε) - 1) := by
      have h1 : (a n : ℝ) * (-C) ≤ (a n : ℝ) * (Real.log (2 * ε) - 1) :=
        mul_le_mul_of_nonneg_left hlog_2eps_ge (le_of_lt ha_pos)
      have hC_nonneg : 0 ≤ C := by dsimp [C]; linarith [abs_nonneg (Real.log (2 * ε))]
      nlinarith
    have hlog_lt :
        ((2 * (n - b n) : ℕ) : ℝ) * Real.log (n : ℝ) <
          (a n : ℝ) * Real.log (a n : ℝ) - (a n : ℝ) := by
      have hcast : ((2 * (n - b n) : ℕ) : ℝ) = 2 * ((n - b n : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have h1 : (2 * ((n - b n : ℕ) : ℝ)) * Real.log (n : ℝ) ≤
          ((a n : ℝ) - 2 * ε * (n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsub_le (le_of_lt hlog_n_pos)
      have h2 : (a n : ℝ) * (Real.log (2 * ε) + Real.log (n : ℝ)) - (a n : ℝ) ≤
          (a n : ℝ) * Real.log (a n : ℝ) - (a n : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_a_ge (le_of_lt ha_pos)]
      have h3 : 0 < 2 * (n : ℝ) * (ε * Real.log (n : ℝ) - C) :=
        mul_pos (by linarith) (sub_pos.mpr hε_log_n)
      linarith
    have hexp_lt :
        (n : ℝ) ^ (2 * (n - b n)) < (a n : ℝ) ^ (a n) / Real.exp (a n : ℝ) := by
      have hlhs : Real.exp (((2 * (n - b n) : ℕ) : ℝ) * Real.log (n : ℝ)) =
          (n : ℝ) ^ (2 * (n - b n)) := by
        rw [Real.exp_nat_mul, Real.exp_log hn_pos]
      have hrhs : Real.exp ((a n : ℝ) * Real.log (a n : ℝ) - (a n : ℝ)) =
          (a n : ℝ) ^ (a n) / Real.exp (a n : ℝ) := by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log ha_pos]
      rw [← hlhs, ← hrhs]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hsq_real :
        (((n.factorial / (b n).factorial) ^ 2 : ℕ) : ℝ) <
          (((a n).doubleFactorial ^ 2 : ℕ) : ℝ) := by
      have hpow_le : (((n.factorial / (b n).factorial) ^ 2 : ℕ) : ℝ) ≤
          (n : ℝ) ^ (2 * (n - b n)) := by
        have hnat := Nat.pow_le_pow_left (factorial_div_le_pow hbn) 2
        rw [← pow_mul, mul_comm (n - b n) 2] at hnat
        exact_mod_cast hnat
      have hdf_le : ((a n).factorial : ℝ) ≤ (((a n).doubleFactorial ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast factorial_le_doubleFactorial_sq (a n)
      exact lt_of_le_of_lt hpow_le (lt_of_lt_of_le hexp_lt (le_trans
        (pow_div_exp_le_factorial (a n)) hdf_le))
    have hsq_nat : (n.factorial / (b n).factorial) ^ 2 < (a n).doubleFactorial ^ 2 := by
      exact_mod_cast hsq_real
    nlinarith

/-- Shifted version of Corollary `cor:count-double-factorial` for `(2 * (a n / 2) - 1)‼`,
which is the exact number of perfect matchings on `2 * (a n / 2)` logical qubits. -/
theorem eventually_factorial_div_lt_matching_doubleFactorial {a b : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (n₁ : ℕ)
    (hb : ∀ n ≥ n₁, b n ≤ n)
    (hrate : ∀ n ≥ n₁, (1 : ℝ) + ε ≤
      (1 / 2 : ℝ) * ((a n : ℝ) / (n : ℝ)) + (b n : ℝ) / (n : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      n.factorial / (b n).factorial < (2 * (a n / 2) - 1).doubleFactorial := by
  let a' : ℕ → ℕ := fun n ↦ 2 * (a n / 2) - 1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hε2 : 0 < ε / 2 := by linarith
  have hrate' : ∀ n ≥ max (max n₁ 1) N, (1 : ℝ) + ε / 2 ≤
      (1 / 2 : ℝ) * ((a' n : ℝ) / (n : ℝ)) + (b n : ℝ) / (n : ℝ) := by
    intro n hn
    have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left n₁ 1) (le_max_left _ N)) hn
    have hn_pos_nat : 1 ≤ n := le_trans (le_trans (le_max_right n₁ 1) (le_max_left _ N)) hn
    have hnN : N ≤ n := le_trans (le_max_right _ N) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
    have ha_ge : (a n : ℝ) - 2 ≤ (a' n : ℝ) := by
      by_cases h2 : 2 ≤ a n
      · have hnat : a n - 2 ≤ a' n := by dsimp [a']; omega
        have hcast : ((a n - 2 : ℕ) : ℝ) ≤ (a' n : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub h2] at hcast
        simpa using hcast
      · have h0 : (a n : ℝ) ≤ 2 := by exact_mod_cast (by omega : a n ≤ 2)
        have h0' : (0 : ℝ) ≤ (a' n : ℝ) := Nat.cast_nonneg _
        linarith
    have hdiv_ge : (a n : ℝ) / (n : ℝ) - 2 / (n : ℝ) ≤ (a' n : ℝ) / (n : ℝ) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right ha_ge (le_of_lt hn_pos)
    have h2n : 1 / (n : ℝ) < ε / 2 := by
      have hgt : 2 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
      have h1 : 2 < ε * (n : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hgt
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hhalf : (1 / 2 : ℝ) * ((a n : ℝ) / (n : ℝ) - 2 / (n : ℝ)) =
        (1 / 2 : ℝ) * ((a n : ℝ) / (n : ℝ)) - 1 / (n : ℝ) := by ring
    have hr := hrate n hn1
    linarith
  exact eventually_factorial_div_lt_doubleFactorial hε2 (max (max n₁ 1) N)
    (fun n hn ↦ hb n (le_trans (le_trans (le_max_left n₁ 1) (le_max_left _ N)) hn)) hrate'

/-! ### 3. `|GL_k(q)|` lower bound and Lemma `lem:count-GLn` -/

/-- **Counterexample to literal `main.tex:924` intermediate bound**:
`|GL_2(𝔽_2)| = 6 < 8 = 2^(2^2 - 1)`, so `q^(k^2 - 1) ≤ |GL_k(q)|` fails at `k = q = 2`. -/
theorem card_GL_fin2_zmod2_lt_eight :
    Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
    ¬ (2 ^ (2 ^ 2 - 1) ≤ Nat.card (GL (Fin 2) (ZMod 2))) := by
  have hcard : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 2) (n := 2)]
    decide
  exact ⟨hcard, by rw [hcard]; decide⟩

private lemma weierstrass_prod_one_sub {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := (hf a (Finset.mem_insert_self a t)).1
    have ha1 : f a ≤ 1 := (hf a (Finset.mem_insert_self a t)).2
    have iht := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    have hsum_nonneg : 0 ≤ ∑ x ∈ t, f x :=
      Finset.sum_nonneg fun x hx ↦ (hf x (Finset.mem_insert_of_mem hx)).1
    have hmul : (1 - f a) * (1 - ∑ x ∈ t, f x) ≤ (1 - f a) * ∏ x ∈ t, (1 - f x) :=
      mul_le_mul_of_nonneg_left iht (by linarith)
    nlinarith

/-- Sharp universal lower bound repairing `main.tex:924`:
for every finite field `F` of order `q` and every `k : ℕ`, `q^(k^2) < q^2 * |GL_k(F)|`. -/
theorem pow_sq_lt_mul_card_GL (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    (Fintype.card F) ^ (k ^ 2) < (Fintype.card F) ^ 2 * Nat.card (GL (Fin k) F) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hcard : Nat.card (GL (Fin k) F) = ∏ i : Fin k, (q ^ k - q ^ (i : ℕ)) :=
    Matrix.card_GL_field (𝔽 := F) (n := k)
  have hprod_eq : (Nat.card (GL (Fin k) F) : ℝ) =
      (q : ℝ) ^ (k ^ 2) * ∏ j ∈ Finset.Icc 1 k, (1 - ((q : ℝ)⁻¹) ^ j) := by
    rw [hcard, Nat.cast_prod]
    have h1 : ∀ i : Fin k, ((q ^ k - q ^ (i : ℕ) : ℕ) : ℝ) =
        (q : ℝ) ^ k * (1 - ((q : ℝ)⁻¹) ^ (k - (i : ℕ))) := by
      intro i
      have hle : q ^ (i : ℕ) ≤ q ^ k := Nat.pow_le_pow_right (by omega) (le_of_lt i.isLt)
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, mul_sub, mul_one, inv_pow]
      have hsplit : (q : ℝ) ^ k = (q : ℝ) ^ (i : ℕ) * (q : ℝ) ^ (k - (i : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt i.isLt)]
      rw [hsplit]
      have hne : (q : ℝ) ^ (k - (i : ℕ)) ≠ 0 := pow_ne_zero _ (ne_of_gt hqR_pos)
      field_simp [hne]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, ← sq]
    congr 1
    refine Finset.prod_bij (fun (i : Fin k) _ ↦ k - (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le k i⟩
    · intro i₁ _ i₂ _ heq; ext; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨⟨k - j, by omega⟩, Finset.mem_univ _, ?_⟩
      simp; omega
    · intro i _; rfl
  suffices hreal : ((q : ℝ)⁻¹) ^ 2 < ∏ j ∈ Finset.Icc 1 k, (1 - ((q : ℝ)⁻¹) ^ j) by
    have hmul : (q : ℝ) ^ (k ^ 2) < (q : ℝ) ^ 2 * (Nat.card (GL (Fin k) F) : ℝ) := by
      rw [hprod_eq]
      have hpos : (0 : ℝ) < (q : ℝ) ^ (k ^ 2) := pow_pos hqR_pos _
      have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hqR_pos 2
      have h1 : (1 : ℝ) < (q : ℝ) ^ 2 * ∏ j ∈ Finset.Icc 1 k, (1 - ((q : ℝ)⁻¹) ^ j) := by
        have := mul_lt_mul_of_pos_left hreal hq2pos
        rwa [inv_pow, mul_inv_cancel₀ (ne_of_gt hq2pos)] at this
      nlinarith
    exact_mod_cast hmul
  set r : ℝ := (q : ℝ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hqR_pos
  have hr_le : r ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    rw [one_div]; exact inv_anti₀ (by norm_num) this
  have hterm : ∀ j : ℕ, 0 ≤ r ^ j ∧ r ^ j ≤ 1 := fun j ↦
    ⟨pow_nonneg (le_of_lt hr_pos) j, pow_le_one₀ (le_of_lt hr_pos) (by linarith)⟩
  by_cases hq3 : 3 ≤ q
  · have hr3 : r ≤ 1 / 3 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      rw [one_div]; exact inv_anti₀ (by norm_num) this
    have hsum : ∑ j ∈ Finset.Icc 1 k, r ^ j < 1 / 2 := by
      have hbij : ∑ j ∈ Finset.Icc 1 k, r ^ j = r * ∑ m ∈ Finset.range k, r ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [pow_succ']
      rw [hbij, geom_sum_eq (by linarith : r ≠ 1)]
      have hden : (0 : ℝ) < 1 - r := by linarith
      have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
      have h1 : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        have hne' : 1 - r ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [h1]
      have h2 : (1 - r ^ k) / (1 - r) < 1 / (1 - r) :=
        div_lt_div_of_pos_right (by linarith) hden
      have h3 : r * (1 / (1 - r)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hden]; linarith
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h2 hr_pos) h3
    have hw := weierstrass_prod_one_sub (Finset.Icc 1 k) (fun j ↦ r ^ j) (fun j _ ↦ hterm j)
    have hr2 : r ^ 2 ≤ 1 / 9 := by nlinarith
    linarith
  · have hq_eq : q = 2 := by omega
    have hr_eq : r = 1 / 2 := by simp [r, hq_eq]
    rw [hr_eq]
    match k with
    | 0 => norm_num
    | 1 => norm_num
    | 2 =>
      have hset : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hset]; norm_num
    | m + 3 =>
      have hsplit : Finset.Icc 1 (m + 3) = insert 1 (insert 2 (Finset.Icc 3 (m + 3))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have hsum : ∑ j ∈ Finset.Icc 3 (m + 3), ((1 / 2 : ℝ) ^ j) < 1 / 4 := by
        have hbij : ∑ j ∈ Finset.Icc 3 (m + 3), ((1 / 2 : ℝ) ^ j) =
            (1 / 8 : ℝ) * ∑ t ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ ↦ j - 3) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro t ht; rw [Finset.mem_range] at ht
            exact ⟨t + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; rw [Finset.mem_Icc] at hj
            have : j = 3 + (j - 3) := by omega
            conv_lhs => rw [this]
            rw [pow_add]; norm_num
        rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
        have hsimp : (1 / 8 : ℝ) * (((1 / 2 : ℝ) ^ (m + 1) - 1) / (1 / 2 - 1)) =
            1 / 4 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by ring
        linarith
      have hw := weierstrass_prod_one_sub (Finset.Icc 3 (m + 3))
        (fun j ↦ (1 / 2 : ℝ) ^ j) (fun j _ ↦ ⟨by positivity,
          pow_le_one₀ (by norm_num) (by norm_num)⟩)
      have htail : (3 / 4 : ℝ) < ∏ j ∈ Finset.Icc 3 (m + 3), (1 - (1 / 2 : ℝ) ^ j) := by linarith
      nlinarith

/-- **Lemma `lem:count-GLn`** (`main.tex:901-927`):
For any finite field `F` of size `q = Fintype.card F` and sequences `a, b : ℕ → ℕ` with `b n ≤ n`
and `(a n : ℝ) / n ≥ √(log n / (n * log q)) + c / √n` eventually for some `c > 0`, we have
eventually both `n! / (b n)! < q^((a n)^2 - 1)` and `n! / (b n)! < |GL_{a n}(F)|`. -/
theorem eventually_factorial_div_lt_pow_and_card_GL (F : Type*) [Field F] [Fintype F]
    {a b : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (n₁ : ℕ)
    (hb : ∀ n ≥ n₁, b n ≤ n)
    (hrate : ∀ n ≥ n₁,
      Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * Real.log (Fintype.card F : ℝ))) +
        c / Real.sqrt (n : ℝ) ≤ (a n : ℝ) / (n : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      n.factorial / (b n).factorial < (Fintype.card F) ^ ((a n) ^ 2 - 1) ∧
      n.factorial / (b n).factorial < Nat.card (GL (Fin (a n)) F) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / c ^ 2) (1 / c ^ 2))
  refine exists_eventually_ge_max n₁ N fun n hn1 hn2 hnN ↦ ?_
  have hbn : b n ≤ n := hb n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1 : Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * Real.log (q : ℝ))) * (n : ℝ) +
      c * Real.sqrt (n : ℝ) ≤ (a n : ℝ) := by
    have hr := hrate n hn1
    have hmul := mul_le_mul_of_nonneg_right hr (le_of_lt hn_pos)
    have hsimp1 : (a n : ℝ) / (n : ℝ) * (n : ℝ) = (a n : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
    have hsimp2 : c / Real.sqrt (n : ℝ) * (n : ℝ) = c * Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      calc c / Real.sqrt (n : ℝ) * (n : ℝ)
          = c / Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
        _ = c * Real.sqrt (n : ℝ) := by field_simp [ne_of_gt hsqrt_pos]
    rw [add_mul, hsimp1, hsimp2] at hmul
    exact hmul
  have ha_sq : (n : ℝ) * Real.log (n : ℝ) / Real.log (q : ℝ) + c ^ 2 * (n : ℝ) ≤
      ((a n : ℝ)) ^ 2 := by
    set u := Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * Real.log (q : ℝ))) * (n : ℝ)
    set v := c * Real.sqrt (n : ℝ)
    have hu_nonneg : 0 ≤ u := by positivity
    have hv_nonneg : 0 ≤ v := by positivity
    have huv_sq : u ^ 2 + v ^ 2 ≤ (a n : ℝ) ^ 2 := by nlinarith
    have hu_sq : u ^ 2 = (n : ℝ) * Real.log (n : ℝ) / Real.log (q : ℝ) := by
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hn_pos, ne_of_gt hlogq_pos]
    have hv_sq : v ^ 2 = c ^ 2 * (n : ℝ) := by
      dsimp [v]
      rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    linarith
  have hc2n_gt : 2 < c ^ 2 * (n : ℝ) := by
    have hgt : 2 / c ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) (by exact_mod_cast hnN)
    rwa [div_lt_iff₀ (sq_pos_of_pos hc), mul_comm] at hgt
  have ha_pos_nat : 1 ≤ a n := by
    have ha_sq_gt : 1 < ((a n : ℝ)) ^ 2 := by
      have : 0 ≤ (n : ℝ) * Real.log (n : ℝ) / Real.log (q : ℝ) := by positivity
      linarith
    by_contra h0
    have ha0 : a n = 0 := by omega
    rw [ha0] at ha_sq_gt; norm_num at ha_sq_gt
  have hlog_ineq :
      2 * Real.log (q : ℝ) + (n : ℝ) * Real.log (n : ℝ) <
        ((a n) ^ 2 : ℕ) * Real.log (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right ha_sq (le_of_lt hlogq_pos)
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hlogq_pos)] at hmul
    have hcast : (((a n) ^ 2 : ℕ) : ℝ) = ((a n : ℝ)) ^ 2 := by push_cast; rfl
    rw [hcast]
    nlinarith
  have hexp_ineq :
      (q : ℝ) ^ 2 * (n : ℝ) ^ n < (q : ℝ) ^ ((a n) ^ 2) := by
    have hlhs : Real.exp (2 * Real.log (q : ℝ) + (n : ℝ) * Real.log (n : ℝ)) =
        (q : ℝ) ^ 2 * (n : ℝ) ^ n := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hn_pos]
      have h2 : (2 : ℝ) * Real.log (q : ℝ) = ((2 : ℕ) : ℝ) * Real.log (q : ℝ) := by norm_num
      rw [h2, Real.exp_nat_mul, Real.exp_log hqR_pos]
    have hrhs : Real.exp ((((a n) ^ 2 : ℕ) : ℝ) * Real.log (q : ℝ)) = (q : ℝ) ^ ((a n) ^ 2) := by
      rw [Real.exp_nat_mul, Real.exp_log hqR_pos]
    rw [← hlhs, ← hrhs]
    exact Real.exp_lt_exp.mpr hlog_ineq
  have hnat_ineq : q ^ 2 * n ^ n < q ^ ((a n) ^ 2) := by exact_mod_cast hexp_ineq
  have hdiv_le_nn : n.factorial / (b n).factorial ≤ n ^ n :=
    le_trans (factorial_div_le_pow hbn) (Nat.pow_le_pow_right (by omega) (Nat.sub_le n (b n)))
  have hmain : q ^ 2 * (n.factorial / (b n).factorial) < q ^ ((a n) ^ 2) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hdiv_le_nn) hnat_ineq
  constructor
  · have hpow_eq : q ^ ((a n) ^ 2) = q * q ^ ((a n) ^ 2 - 1) := by
      have h1le : 1 ≤ (a n) ^ 2 := by nlinarith
      conv_lhs => rw [← Nat.sub_add_cancel h1le, pow_succ']
    have hq_le_q2 : q ≤ q ^ 2 := by nlinarith
    have hlt : q * (n.factorial / (b n).factorial) < q * q ^ ((a n) ^ 2 - 1) := by
      rw [← hpow_eq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hq_le_q2) hmain
    exact Nat.lt_of_mul_lt_mul_left hlt
  · have hGL := pow_sq_lt_mul_card_GL F (a n)
    have hlt : q ^ 2 * (n.factorial / (b n).factorial) < q ^ 2 * Nat.card (GL (Fin (a n)) F) :=
      lt_trans hmain hGL
    exact Nat.lt_of_mul_lt_mul_left hlt

end

end Papers.arxiv_2502_13889
