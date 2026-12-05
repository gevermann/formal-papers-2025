module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20710.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Coefficient Weights and Condition `(2'1)` for Harmonic Error Functions

This module defines the positive operator weights and coefficient weights appearing in the
sufficient and necessary conditions of Section 2 of Altınkaya and Yalçın, *On the inclusion
properties for harmonic error functions* (`arXiv:2510.20710`), together with the Taylor
coefficients of the harmonic error operator $C_\lambda^k \mathcal{ERF}$.

## Main declarations

* `Papers.arxiv_2510_20710.erOpWeight`: the positive operator weight
  $\binom{n+\lambda-1}{\lambda} \frac{n^k}{(2n-1)(n-1)!}$ for $n \ge 1$.
* `Papers.arxiv_2510_20710.coeffWeightA`, `Papers.arxiv_2510_20710.coeffWeightB`:
  the analytic and co-analytic coefficient weights in condition `(2'1)`.
* `Papers.arxiv_2510_20710.coeffTerm`, `Papers.arxiv_2510_20710.CoeffSumLeTwo`:
  the coefficient inequality `(2'1)`.
* `Papers.arxiv_2510_20710.IsInClassH.isInClassH_alShaqsiDarusErF`: preservation of
  $\mathcal{H}$ by $C_\lambda^k \mathcal{ERF}$ and explicit formulas for its Taylor coefficients.

## Source correspondence

Corresponds to condition `(2'1)` in Theorem 1 and Section 1
operator definitions of `SA_SY_2023_Harmonik.tex` (`arXiv:2510.20710`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Section 2
theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal

/-! ### Operator and coefficient weights -/

section Weights

/-- Magnitude of the combined Al-Shaqsi–Darus and error-function multiplier:
`0` at `n = 0`, and $\binom{n+\lambda-1}{\lambda} \frac{n^k}{(2n-1)(n-1)!}$ for $n \ge 1$. -/
def erOpWeight (k lam n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | m + 1 =>
      ((Nat.choose (m + lam) lam : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k /
        (((2 * m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))

/-- Unfolding definition of `erOpWeight`. -/
theorem erOpWeight_def (k lam n : ℕ) :
    erOpWeight k lam n =
      match n with
      | 0 => 0
      | m + 1 =>
          ((Nat.choose (m + lam) lam : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k /
            (((2 * m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by rfl

/-- `erOpWeight k lam 0 = 0`. -/
@[simp, grind =]
theorem erOpWeight_zero (k lam : ℕ) : erOpWeight k lam 0 = 0 := by rfl

/-- Evaluation of `erOpWeight` at `m + 1`. -/
@[simp, grind =]
theorem erOpWeight_succ (k lam m : ℕ) :
    erOpWeight k lam (m + 1) =
      ((Nat.choose (m + lam) lam : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k /
        (((2 * m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by rfl

/-- `erOpWeight k lam 1 = 1`. -/
theorem erOpWeight_one (k lam : ℕ) : erOpWeight k lam 1 = 1 := by simp

/-- Evaluation of `erOpWeight` at `2`. -/
theorem erOpWeight_two (k lam : ℕ) :
    erOpWeight k lam 2 = (1 + (lam : ℝ)) * (2 : ℝ) ^ k / 3 := by
  have h := erOpWeight_succ k lam 1
  have hch : Nat.choose (1 + lam) lam = lam + 1 := by
    rw [show 1 + lam = lam + 1 by omega, Nat.choose_succ_self_right]
  rw [hch] at h
  change erOpWeight k lam 2 = _ at h
  rw [h]
  push_cast
  ring

/-- `erOpWeight k lam n` is positive for all `n ≥ 1`. -/
theorem erOpWeight_pos (k lam : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < erOpWeight k lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [erOpWeight_succ]
  have hch : 0 < Nat.choose (m + lam) lam := Nat.choose_pos (Nat.le_add_left lam m)
  have h1 : (0 : ℝ) < ((Nat.choose (m + lam) lam : ℕ) : ℝ) := Nat.cast_pos.mpr hch
  have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) k
  have h3 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (2 * m))
  have h4 : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  positivity

/-- `erOpWeight k lam n` is nonnegative for every `n`. -/
theorem erOpWeight_nonneg (k lam n : ℕ) : 0 ≤ erOpWeight k lam n := by
  rcases n with _ | m
  · simp
  · exact (erOpWeight_pos k lam (Nat.succ_pos m)).le

/-- Exact real-signed formula for `alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1)`. -/
theorem alShaqsiDarusFactor_mul_normErrorCoeff (k lam m : ℕ) :
    alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) =
      (((-1 : ℝ) ^ m * erOpWeight k lam (m + 1) : ℝ) : ℂ) := by
  rw [alShaqsiDarusFactor_succ, normErrorCoeff_succ, erOpWeight_succ]
  push_cast
  ring

/-- Norm of the combined multiplier `alShaqsiDarusFactor k lam n * normErrorCoeff n`. -/
theorem norm_alShaqsiDarusFactor_mul_normErrorCoeff (k lam n : ℕ) :
    ‖alShaqsiDarusFactor k lam n * normErrorCoeff n‖ = erOpWeight k lam n := by
  rcases n with _ | m
  · simp
  · rw [alShaqsiDarusFactor_mul_normErrorCoeff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (erOpWeight_nonneg k lam (m + 1))]

private lemma choose_add_le_pow_aux (m lam : ℕ) :
    Nat.choose (m + lam) lam ≤ (m + 1) ^ lam := by
  induction lam with
  | zero => simp
  | succ l ih =>
    have hmul :
        (l + 1) * Nat.choose (m + l + 1) (l + 1) = (m + l + 1) * Nat.choose (m + l) l := by
      have h1 := Nat.add_one_mul_choose_eq (m + l) l
      linarith
    have hstep : Nat.choose (m + (l + 1)) (l + 1) ≤ (m + 1) * Nat.choose (m + l) l := by
      have hle :
          (m + l + 1) * Nat.choose (m + l) l ≤ (l + 1) * ((m + 1) * Nat.choose (m + l) l) := by
        have hlin : m + l + 1 ≤ (l + 1) * (m + 1) := by nlinarith
        calc
          (m + l + 1) * Nat.choose (m + l) l
              ≤ ((l + 1) * (m + 1)) * Nat.choose (m + l) l := Nat.mul_le_mul_right _ hlin
          _ = (l + 1) * ((m + 1) * Nat.choose (m + l) l) := Nat.mul_assoc _ _ _
      have hre : m + (l + 1) = m + l + 1 := by omega
      rw [hre]
      exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hle) (Nat.succ_pos l)
    calc
      Nat.choose (m + (l + 1)) (l + 1)
          ≤ (m + 1) * Nat.choose (m + l) l := hstep
      _ ≤ (m + 1) * (m + 1) ^ l := Nat.mul_le_mul_left _ ih
      _ = (m + 1) ^ (l + 1) := (pow_succ' (m + 1) l).symm

/-- For every fixed `k, lam, p`, `(n : ℝ) ^ p * erOpWeight k lam n → 0` as `n → ∞`. -/
theorem tendsto_pow_mul_erOpWeight_zero (k lam p : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * erOpWeight k lam n) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hdom : Tendsto (fun m : ℕ ↦
      (((m + 1 : ℕ) : ℝ) ^ (p + lam + k) / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m / (m.factorial : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (p + lam + k) / (2 : ℝ) ^ (m + 1))
        atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p + lam + k) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt (p + lam + k) one_lt_two
      exact (tendsto_add_atTop_iff_nat 1).mpr hbase
    have h1' : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (p + lam + k) / (2 : ℝ) ^ m)
        atTop (𝓝 0) := by
      have hm := h1.const_mul (2 : ℝ)
      rw [mul_zero] at hm
      refine hm.congr fun m ↦ ?_
      rw [pow_succ]
      ring
    have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial 2).tendsto_atTop_zero
    simpa using h1'.mul h2
  refine squeeze_zero (fun m ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (erOpWeight_nonneg k lam (m + 1))) (fun m ↦ ?_) hdom
  rw [erOpWeight_succ]
  have hch : ((Nat.choose (m + lam) lam : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ lam := by
    exact_mod_cast choose_add_le_pow_aux m lam
  have h2m1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * m)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  calc
    ((m + 1 : ℕ) : ℝ) ^ p *
        (((Nat.choose (m + lam) lam : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k /
          (((2 * m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)))
        ≤ ((m + 1 : ℕ) : ℝ) ^ p *
            (((m + 1 : ℕ) : ℝ) ^ lam * ((m + 1 : ℕ) : ℝ) ^ k / (1 * (m.factorial : ℝ))) := by
          gcongr
    _ = (((m + 1 : ℕ) : ℝ) ^ (p + lam + k) / (2 : ℝ) ^ m) *
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) := by
          rw [one_mul, pow_add, pow_add]
          field_simp [hpow2_ne, hfac_pos.ne']

/-- `erOpWeight k lam n → 0` as `n → ∞`. -/
theorem erOpWeight_tendsto_zero (k lam : ℕ) :
    Tendsto (fun n : ℕ ↦ erOpWeight k lam n) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_erOpWeight_zero k lam 0

/-- Analytic coefficient weight in condition `(2'1)`:
`0` at `n = 0`, and $\binom{n+\lambda-1}{\lambda} \frac{n^k (n - \gamma)}{(1 - \gamma)(2n-1)(n-1)!}$
for $n \ge 1$. -/
def coeffWeightA (k lam : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else erOpWeight k lam n * ((n : ℝ) - γ) / (1 - γ)

/-- Unfolding definition of `coeffWeightA`. -/
theorem coeffWeightA_def (k lam : ℕ) (γ : ℝ) (n : ℕ) :
    coeffWeightA k lam γ n =
      if n = 0 then 0 else erOpWeight k lam n * ((n : ℝ) - γ) / (1 - γ) := by rfl

/-- `coeffWeightA k lam γ 0 = 0`. -/
@[simp, grind =]
theorem coeffWeightA_zero (k lam : ℕ) (γ : ℝ) : coeffWeightA k lam γ 0 = 0 := by rfl

/-- Evaluation of `coeffWeightA` at `m + 1`. -/
theorem coeffWeightA_succ (k lam : ℕ) (γ : ℝ) (m : ℕ) :
    coeffWeightA k lam γ (m + 1) =
      erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) - γ) / (1 - γ) := by
  rw [coeffWeightA_def]
  simp

/-- `coeffWeightA k lam γ 1 = 1` whenever `γ < 1`. -/
theorem coeffWeightA_one (k lam : ℕ) {γ : ℝ} (hγ1 : γ < 1) :
    coeffWeightA k lam γ 1 = 1 := by
  have h := coeffWeightA_succ k lam γ 0
  change coeffWeightA k lam γ 1 = _ at h
  rw [h, erOpWeight_one, one_mul]
  have hne : (1 : ℝ) - γ ≠ 0 := by linarith
  push_cast
  exact div_self hne

/-- Evaluation of `coeffWeightA` at `2`. -/
theorem coeffWeightA_two (k lam : ℕ) (γ : ℝ) :
    coeffWeightA k lam γ 2 =
      (2 : ℝ) ^ k * (2 - γ) * (1 + (lam : ℝ)) / (3 * (1 - γ)) := by
  have h := coeffWeightA_succ k lam γ 1
  change coeffWeightA k lam γ 2 = erOpWeight k lam 2 * (((2 : ℕ) : ℝ) - γ) / (1 - γ) at h
  rw [h, erOpWeight_two, div_mul_eq_mul_div, div_div]
  push_cast
  ring

/-- `coeffWeightA k lam γ n` is positive for `n ≥ 1` and `γ < 1`. -/
theorem coeffWeightA_pos (k lam : ℕ) {γ : ℝ} (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < coeffWeightA k lam γ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeffWeightA_succ]
  have hw : 0 < erOpWeight k lam (m + 1) := erOpWeight_pos k lam (Nat.succ_pos m)
  have hnum : 0 < ((m + 1 : ℕ) : ℝ) - γ := by
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have hden : 0 < 1 - γ := by linarith
  positivity

/-- `coeffWeightA k lam γ n` is nonnegative for `γ < 1`. -/
theorem coeffWeightA_nonneg (k lam : ℕ) {γ : ℝ} (hγ1 : γ < 1) (n : ℕ) :
    0 ≤ coeffWeightA k lam γ n := by
  rcases n with _ | m
  · simp
  · exact (coeffWeightA_pos k lam hγ1 (Nat.succ_pos m)).le

/-- Co-analytic coefficient weight in condition `(2'1)`:
`0` at `n = 0`, and $\binom{n+\lambda-1}{\lambda} \frac{n^k (n + \gamma)}{(1 - \gamma)(2n-1)(n-1)!}$
for $n \ge 1$. -/
def coeffWeightB (k lam : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else erOpWeight k lam n * ((n : ℝ) + γ) / (1 - γ)

/-- Unfolding definition of `coeffWeightB`. -/
theorem coeffWeightB_def (k lam : ℕ) (γ : ℝ) (n : ℕ) :
    coeffWeightB k lam γ n =
      if n = 0 then 0 else erOpWeight k lam n * ((n : ℝ) + γ) / (1 - γ) := by rfl

/-- `coeffWeightB k lam γ 0 = 0`. -/
@[simp, grind =]
theorem coeffWeightB_zero (k lam : ℕ) (γ : ℝ) : coeffWeightB k lam γ 0 = 0 := by rfl

/-- Evaluation of `coeffWeightB` at `m + 1`. -/
theorem coeffWeightB_succ (k lam : ℕ) (γ : ℝ) (m : ℕ) :
    coeffWeightB k lam γ (m + 1) =
      erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) / (1 - γ) := by
  rw [coeffWeightB_def]
  simp

/-- `coeffWeightB k lam γ 1 = (1 + γ) / (1 - γ)`. -/
theorem coeffWeightB_one (k lam : ℕ) (γ : ℝ) :
    coeffWeightB k lam γ 1 = (1 + γ) / (1 - γ) := by
  have h := coeffWeightB_succ k lam γ 0
  change coeffWeightB k lam γ 1 = _ at h
  rw [h, erOpWeight_one, one_mul]
  push_cast
  rfl

/-- `coeffWeightB k lam γ n` is positive for `n ≥ 1`, `0 ≤ γ`, and `γ < 1`. -/
theorem coeffWeightB_pos (k lam : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < coeffWeightB k lam γ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeffWeightB_succ]
  have hw : 0 < erOpWeight k lam (m + 1) := erOpWeight_pos k lam (Nat.succ_pos m)
  have hnum : 0 < ((m + 1 : ℕ) : ℝ) + γ := by
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have hden : 0 < 1 - γ := by linarith
  positivity

/-- `coeffWeightB k lam γ n` is nonnegative for `0 ≤ γ` and `γ < 1`. -/
theorem coeffWeightB_nonneg (k lam : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) :
    0 ≤ coeffWeightB k lam γ n := by
  rcases n with _ | m
  · simp
  · exact (coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos m)).le

/-- `coeffWeightA k lam γ n ≤ coeffWeightB k lam γ n` for `0 ≤ γ < 1`. -/
theorem coeffWeightA_le_coeffWeightB (k lam : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) :
    coeffWeightA k lam γ n ≤ coeffWeightB k lam γ n := by
  rcases n with _ | m
  · simp
  · rw [coeffWeightA_succ, coeffWeightB_succ]
    have hden : 0 < 1 - γ := by linarith
    have hw : 0 ≤ erOpWeight k lam (m + 1) := erOpWeight_nonneg k lam (m + 1)
    gcongr
    linarith

/-- `coeffWeightA k lam γ n → 0` as `n → ∞` for every `k, lam, γ`. -/
theorem coeffWeightA_tendsto_zero (k lam : ℕ) (γ : ℝ) :
    Tendsto (fun n : ℕ ↦ coeffWeightA k lam γ n) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_mul_erOpWeight_zero k lam 1).div_const (1 - γ)
  have h0 := ((erOpWeight_tendsto_zero k lam).const_mul γ).div_const (1 - γ)
  have hsub := h1.sub h0
  rw [zero_div, mul_zero, zero_div, sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [coeffWeightA_def, ite_eq_right hne, pow_one]
  ring

/-- `coeffWeightB k lam γ n → 0` as `n → ∞` for every `k, lam, γ`. -/
theorem coeffWeightB_tendsto_zero (k lam : ℕ) (γ : ℝ) :
    Tendsto (fun n : ℕ ↦ coeffWeightB k lam γ n) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_mul_erOpWeight_zero k lam 1).div_const (1 - γ)
  have h0 := ((erOpWeight_tendsto_zero k lam).const_mul γ).div_const (1 - γ)
  have hadd := h1.add h0
  rw [zero_div, mul_zero, zero_div, add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [coeffWeightB_def, ite_eq_right hne, pow_one]
  ring

/-- The `n`-th summand of the coefficient series in condition `(2'1)`. -/
def coeffTerm (k lam : ℕ) (γ : ℝ) (f : ℂ → ℂ) (n : ℕ) : ℝ :=
  coeffWeightA k lam γ n * ‖harmonicCoeffA f n‖ + coeffWeightB k lam γ n * ‖harmonicCoeffB f n‖

/-- Unfolding definition of `coeffTerm`. -/
theorem coeffTerm_def (k lam : ℕ) (γ : ℝ) (f : ℂ → ℂ) (n : ℕ) :
    coeffTerm k lam γ f n =
      coeffWeightA k lam γ n * ‖harmonicCoeffA f n‖ +
        coeffWeightB k lam γ n * ‖harmonicCoeffB f n‖ := by rfl

/-- `coeffTerm k lam γ f 0 = 0`. -/
@[simp, grind =]
theorem coeffTerm_zero (k lam : ℕ) (γ : ℝ) (f : ℂ → ℂ) :
    coeffTerm k lam γ f 0 = 0 := by
  rw [coeffTerm_def, coeffWeightA_zero, coeffWeightB_zero]
  ring

/-- Nonnegativity of `coeffTerm` for `0 ≤ γ < 1`. -/
theorem coeffTerm_nonneg (k lam : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (f : ℂ → ℂ) (n : ℕ) :
    0 ≤ coeffTerm k lam γ f n := by
  rw [coeffTerm_def]
  exact add_nonneg (mul_nonneg (coeffWeightA_nonneg k lam hγ1 n) (norm_nonneg _))
    (mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 n) (norm_nonneg _))

/-- Condition `(2'1)`: summability and $\sum_{n=1}^{\infty} \binom{n+\lambda-1}{\lambda}
\frac{n^k [(n-\gamma)|a_n| + (n+\gamma)|b_n|]}{(1-\gamma)(2n-1)(n-1)!} \le 2$. -/
def CoeffSumLeTwo (k lam : ℕ) (γ : ℝ) (f : ℂ → ℂ) : Prop :=
  Summable (coeffTerm k lam γ f) ∧ ∑' n : ℕ, coeffTerm k lam γ f n ≤ 2

/-- Unfolding definition of `CoeffSumLeTwo`. -/
theorem coeffSumLeTwo_def (k lam : ℕ) (γ : ℝ) (f : ℂ → ℂ) :
    CoeffSumLeTwo k lam γ f =
      (Summable (coeffTerm k lam γ f) ∧ ∑' n : ℕ, coeffTerm k lam γ f n ≤ 2) := by rfl

/-- Characterization of `CoeffSumLeTwo`. -/
@[simp, grind =]
theorem coeffSumLeTwo_iff {k lam : ℕ} {γ : ℝ} {f : ℂ → ℂ} :
    CoeffSumLeTwo k lam γ f ↔
      Summable (coeffTerm k lam γ f) ∧ ∑' n : ℕ, coeffTerm k lam γ f n ≤ 2 := by
  exact Iff.rfl

/-- Splitting off `n = 0` and the normalized `a_1 = 1` term from `CoeffSumLeTwo`. -/
theorem coeffSumLeTwo_iff_tail {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → ℂ} (hf : IsInClassH f) :
    CoeffSumLeTwo k lam γ f ↔
      Summable (fun m : ℕ ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) ∧
      Summable (fun m : ℕ ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) ∧
      (∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) +
        (∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) ≤ 1 := by
  let u : ℕ → ℝ := fun n ↦ coeffWeightA k lam γ n * ‖harmonicCoeffA f n‖
  let v : ℕ → ℝ := fun n ↦ coeffWeightB k lam γ n * ‖harmonicCoeffB f n‖
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ mul_nonneg (coeffWeightA_nonneg k lam hγ1 n) (norm_nonneg _)
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦
    mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 n) (norm_nonneg _)
  have hterm_eq : coeffTerm k lam γ f = fun n ↦ u n + v n := by
    ext n; exact coeffTerm_def k lam γ f n
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 1 := by simp [u, coeffWeightA_one k lam hγ1, hf.harmonicCoeffA_one]
  have hv0 : v 0 = 0 := by simp [v]
  constructor
  · rintro ⟨hs, hle⟩
    rw [hterm_eq] at hs hle
    have hsu : Summable u :=
      hs.of_nonneg_of_le hu_nn (fun n ↦ le_add_of_nonneg_right (hv_nn n))
    have hsv : Summable v :=
      hs.of_nonneg_of_le hv_nn (fun n ↦ le_add_of_nonneg_left (hu_nn n))
    have hsu2 : Summable (fun m : ℕ ↦ u (m + 2)) := (summable_nat_add_iff 2).mpr hsu
    have hsv1 : Summable (fun m : ℕ ↦ v (m + 1)) := (summable_nat_add_iff 1).mpr hsv
    refine ⟨hsu2, hsv1, ?_⟩
    have htsum_u : ∑' n, u n = 1 + ∑' m, u (m + 2) := by
      rw [← hsu.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, hu0, hu1,
        zero_add]
    have htsum_v : ∑' n, v n = ∑' m, v (m + 1) := by
      rw [← hsv.sum_add_tsum_nat_add 1, Finset.sum_range_one, hv0, zero_add]
    rw [hsu.tsum_add hsv, htsum_u, htsum_v] at hle
    linarith
  · rintro ⟨hsu2, hsv1, hle⟩
    have hsu : Summable u := (summable_nat_add_iff 2).mp hsu2
    have hsv : Summable v := (summable_nat_add_iff 1).mp hsv1
    rw [coeffSumLeTwo_iff, hterm_eq]
    refine ⟨hsu.add hsv, ?_⟩
    have htsum_u : ∑' n, u n = 1 + ∑' m, u (m + 2) := by
      rw [← hsu.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, hu0, hu1,
        zero_add]
    have htsum_v : ∑' n, v n = ∑' m, v (m + 1) := by
      rw [← hsv.sum_add_tsum_nat_add 1, Finset.sum_range_one, hv0, zero_add]
    rw [hsu.tsum_add hsv, htsum_u, htsum_v]
    linarith

/-- Bound on `‖harmonicCoeffB f 1‖` implied by `CoeffSumLeTwo`. -/
theorem norm_harmonicCoeffB_one_le_of_coeffSumLeTwo {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f) :
    (1 + γ) / (1 - γ) * ‖harmonicCoeffB f 1‖ ≤ 1 := by
  obtain ⟨hsa, hsb, hle⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hf).mp hc
  have h1 : coeffWeightB k lam γ 1 * ‖harmonicCoeffB f 1‖ ≤
      ∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖ :=
    hsb.le_tsum 0 fun m _ ↦ mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1)) (norm_nonneg _)
  have ha_nn : 0 ≤ ∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ :=
    tsum_nonneg fun m ↦ mul_nonneg (coeffWeightA_nonneg k lam hγ1 (m + 2)) (norm_nonneg _)
  rw [coeffWeightB_one] at h1
  linarith

/-- Strict inequality `‖harmonicCoeffB f 1‖ < 1` when `0 < γ < 1` and `CoeffSumLeTwo` holds. -/
theorem norm_harmonicCoeffB_one_lt_one_of_pos {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f) :
    ‖harmonicCoeffB f 1‖ < 1 := by
  have h1 := norm_harmonicCoeffB_one_le_of_coeffSumLeTwo hγ0.le hγ1 hf hc
  have hden : 0 < 1 - γ := by linarith
  have hmul : (1 + γ) * ‖harmonicCoeffB f 1‖ ≤ 1 - γ := by
    have h2 := mul_le_mul_of_nonneg_right h1 hden.le
    have hlhs : (1 + γ) / (1 - γ) * ‖harmonicCoeffB f 1‖ * (1 - γ) =
        (1 + γ) * ‖harmonicCoeffB f 1‖ := by
      field_simp [hden.ne']
    linarith
  nlinarith [norm_nonneg (harmonicCoeffB f 1)]

/-- Tail sum bound starting at `n = 2` implied by `CoeffSumLeTwo`. -/
theorem tail_sum_ge_two_le_of_coeffSumLeTwo {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f) :
    Summable (fun m : ℕ ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) ∧
    Summable (fun m : ℕ ↦ coeffWeightB k lam γ (m + 2) * ‖harmonicCoeffB f (m + 2)‖) ∧
    (∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) +
      (∑' m : ℕ, coeffWeightB k lam γ (m + 2) * ‖harmonicCoeffB f (m + 2)‖) ≤
      1 - (1 + γ) / (1 - γ) * ‖harmonicCoeffB f 1‖ := by
  obtain ⟨hsa, hsb, hle⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hf).mp hc
  have hsb2 : Summable (fun m : ℕ ↦ coeffWeightB k lam γ (m + 2) * ‖harmonicCoeffB f (m + 2)‖) := by
    have h := (summable_nat_add_iff 1).mpr hsb
    simpa [Nat.add_assoc] using h
  refine ⟨hsa, hsb2, ?_⟩
  have hsplit :
      (∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) =
        (1 + γ) / (1 - γ) * ‖harmonicCoeffB f 1‖ +
          ∑' m : ℕ, coeffWeightB k lam γ (m + 2) * ‖harmonicCoeffB f (m + 2)‖ := by
    rw [hsb.tsum_eq_zero_add, coeffWeightB_one]
  linarith

end Weights

/-! ### Taylor coefficients of $C_\lambda^k \mathcal{ERF}$ -/

section OperatorCoeffs

/-- Taylor coefficients of `alShaqsiDarusErAnalytic k lam h` at `0`. -/
theorem taylorCoeffZero_alShaqsiDarusErAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (alShaqsiDarusErAnalytic k lam h) n =
      alShaqsiDarusFactor k lam n * normErrorCoeff n * Complex.taylorCoeffZero h n := by
  rw [alShaqsiDarusErAnalytic_def,
    taylorCoeffZero_alShaqsiDarusAnalytic k lam
      (Complex.differentiableOn_hadamardProd hh differentiable_normErrorFunc.differentiableOn) n,
    Complex.taylorCoeffZero_hadamardProd hh differentiable_normErrorFunc.differentiableOn n,
    taylorCoeffZero_normErrorFunc n]
  ring

/-- `alShaqsiDarusErAnalytic k lam` preserves $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`). -/
theorem isNormalizedAnalytic_alShaqsiDarusErAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedAnalytic h) :
    Complex.IsNormalizedAnalytic (alShaqsiDarusErAnalytic k lam h) := by
  refine Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_alShaqsiDarusErAnalytic k lam hh.differentiableOn,
      alShaqsiDarusErAnalytic_zero k lam h, ?_⟩
  have h1 := taylorCoeffZero_alShaqsiDarusErAnalytic k lam hh.differentiableOn 1
  rw [Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_one, alShaqsiDarusFactor_one,
    normErrorCoeff_one, hh.deriv_zero] at h1
  simpa using h1

/-- `alShaqsiDarusErF k lam` preserves $\mathcal{H}$. -/
theorem IsInClassH.isInClassH_alShaqsiDarusErF (k lam : ℕ) {f : ℂ → ℂ} (hf : IsInClassH f) :
    IsInClassH (alShaqsiDarusErF k lam f) :=
  isInClassH_of_add_conj
    (isNormalizedAnalytic_alShaqsiDarusErAnalytic k lam hf.isNormalizedAnalytic_analyticPart)
    (differentiableOn_alShaqsiDarusErAnalytic k lam hf.differentiableOn_coanalyticPart)
    (alShaqsiDarusErAnalytic_zero k lam (coanalyticPart f))

/-- Analytic Taylor coefficients of `alShaqsiDarusErF k lam f`. -/
theorem IsInClassH.harmonicCoeffA_alShaqsiDarusErF (k lam : ℕ) {f : ℂ → ℂ} (hf : IsInClassH f)
    (n : ℕ) :
    harmonicCoeffA (alShaqsiDarusErF k lam f) n =
      alShaqsiDarusFactor k lam n * normErrorCoeff n * harmonicCoeffA f n := by
  rw [harmonicCoeffA_eq_of_eqOn
      (isNormalizedAnalytic_alShaqsiDarusErAnalytic k lam hf.isNormalizedAnalytic_analyticPart)
      (differentiableOn_alShaqsiDarusErAnalytic k lam hf.differentiableOn_coanalyticPart)
      (alShaqsiDarusErAnalytic_zero k lam (coanalyticPart f))
      (fun z _ ↦ alShaqsiDarusErF_apply k lam f z) n,
    taylorCoeffZero_alShaqsiDarusErAnalytic k lam
      hf.isNormalizedAnalytic_analyticPart.differentiableOn n,
    harmonicCoeffA_def]

/-- Co-analytic Taylor coefficients of `alShaqsiDarusErF k lam f`. -/
theorem IsInClassH.harmonicCoeffB_alShaqsiDarusErF (k lam : ℕ) {f : ℂ → ℂ} (hf : IsInClassH f)
    (n : ℕ) :
    harmonicCoeffB (alShaqsiDarusErF k lam f) n =
      alShaqsiDarusFactor k lam n * normErrorCoeff n * harmonicCoeffB f n := by
  rw [harmonicCoeffB_eq_of_eqOn
      (isNormalizedAnalytic_alShaqsiDarusErAnalytic k lam hf.isNormalizedAnalytic_analyticPart)
      (differentiableOn_alShaqsiDarusErAnalytic k lam hf.differentiableOn_coanalyticPart)
      (alShaqsiDarusErAnalytic_zero k lam (coanalyticPart f))
      (fun z _ ↦ alShaqsiDarusErF_apply k lam f z) n,
    taylorCoeffZero_alShaqsiDarusErAnalytic k lam hf.differentiableOn_coanalyticPart n,
    harmonicCoeffB_def]

end OperatorCoeffs

end Papers.arxiv_2510_20710
