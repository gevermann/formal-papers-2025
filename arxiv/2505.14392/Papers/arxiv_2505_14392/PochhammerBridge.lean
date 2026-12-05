module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2505_14392.Defs
public import Papers.arxiv_2505_14392.GammaKernel

/-!
# Pochhammer Product, Multisection, and Shifted-Quotient Sum Bridges

This module proves under standard Lean axioms the rising-factorial product, integer-shift, and
Gamma-multisection identities connecting iterated WZ trajectories on `gammaKernelSum` and
`altKernelSum` to explicit `pochhammer` and `hyperPochhammer` series for
John M. Campbell, *An iterative approach toward hypergeometric accelerations*
(`arXiv:2505.14392v1`).

## Main declarations

* `prod_range_linear_eq_pow_mul_pochhammer`: evaluates `∏ i ∈ Finset.range j, (α * i + β)` as
  `α ^ j * pochhammer (β / α) j` whenever `α ≠ 0`.
* `Gamma_add_nat_eq_mul_pochhammer`, `Gamma_add_two_mul_nat_eq`, `Gamma_add_three_mul_nat_eq`,
  `Gamma_sub_nat_eq_div_pochhammer`, `inv_Gamma_add_nat_eq`, `inv_Gamma_add_two_mul_nat_eq`,
  `inv_Gamma_add_three_mul_nat_eq`: step-`1`, step-`2`, step-`3`, and step-`(-1)` Gamma
  reductions along natural-number iteration indices.
* `pochhammer_add_one`, `pochhammer_add_two`, `pochhammer_two_eq`, `pochhammer_three_eq`:
  integer-offset reduction rules converting uncancelled rising factorials into rational factors.
* `tsum_shiftedPochhammer_quot_eq_gammaKernelSum`: exact bridge from any four-factor
  `shiftedPochhammer` infinite sum to `gammaKernelSum`.

## Source correspondence

* Supports Sections 3–5 of `IterativeV227.tex` (`arXiv:2505.14392v1`), bridging iterated WZ
  recurrences to Chu-style `hyperPochhammer` series.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_14392

/-- Linear finite product identity
`∏ i ∈ Finset.range j, (α * i + β) = α ^ j * pochhammer (β / α) j` for `α ≠ 0`. -/
theorem prod_range_linear_eq_pow_mul_pochhammer {α : ℝ} (β : ℝ) (hα : α ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, (α * (i : ℝ) + β)) = α ^ j * pochhammer (β / α) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, pochhammer_succ_right]
    field_simp
    ring

/-- Duplication identity `(x)_{2j} = 4^j (x / 2)_j ((x + 1) / 2)_j` for rising factorials. -/
theorem pochhammer_two_mul (x : ℝ) (j : ℕ) :
    pochhammer x (2 * j) =
      (4 : ℝ) ^ j * pochhammer (x / 2) j * pochhammer ((x + 1) / 2) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    rw [h2, pochhammer_succ_right, pochhammer_succ_right, ih, pow_succ, pochhammer_succ_right,
      pochhammer_succ_right]
    push_cast
    ring

/-- Triplication identity `(x)_{3j} = 27^j (x / 3)_j ((x + 1) / 3)_j ((x + 2) / 3)_j` for rising
factorials. -/
theorem pochhammer_three_mul (x : ℝ) (j : ℕ) :
    pochhammer x (3 * j) =
      (27 : ℝ) ^ j * pochhammer (x / 3) j * pochhammer ((x + 1) / 3) j *
        pochhammer ((x + 2) / 3) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h3 : 3 * (j + 1) = 3 * j + 1 + 1 + 1 := by omega
    rw [h3, pochhammer_succ_right, pochhammer_succ_right, pochhammer_succ_right, ih, pow_succ,
      pochhammer_succ_right, pochhammer_succ_right, pochhammer_succ_right]
    push_cast
    ring

/-- Unit-shift identity `Γ(x + j) = Γ(x) * (x)_j` when `x + k ≠ 0` for all `k : ℕ`. -/
theorem Gamma_add_nat_eq_mul_pochhammer {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (j : ℕ) :
    Real.Gamma (x + j) = Real.Gamma x * pochhammer x j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, show x + ((j : ℝ) + 1) = (x + j) + 1 by ring,
      Real.Gamma_add_one (hx j), ih, pochhammer_succ_right]
    ring

/-- Step-`2` Gamma shift identity
`Γ(x + 2j) = Γ(x) * 4^j * (x / 2)_j * ((x + 1) / 2)_j` when `x + k ≠ 0` for all `k : ℕ`. -/
theorem Gamma_add_two_mul_nat_eq {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (j : ℕ) :
    Real.Gamma (x + 2 * (j : ℝ)) =
      Real.Gamma x * (4 : ℝ) ^ j * pochhammer (x / 2) j * pochhammer ((x + 1) / 2) j := by
  have hcast : x + 2 * (j : ℝ) = x + ((2 * j : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Gamma_add_nat_eq_mul_pochhammer hx (2 * j), pochhammer_two_mul]
  ring

/-- Step-`3` Gamma shift identity
`Γ(x + 3j) = Γ(x) * 27^j * (x / 3)_j * ((x + 1) / 3)_j * ((x + 2) / 3)_j` when `x + k ≠ 0` for
all `k : ℕ`. -/
theorem Gamma_add_three_mul_nat_eq {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (j : ℕ) :
    Real.Gamma (x + 3 * (j : ℝ)) =
      Real.Gamma x * (27 : ℝ) ^ j * pochhammer (x / 3) j * pochhammer ((x + 1) / 3) j *
        pochhammer ((x + 2) / 3) j := by
  have hcast : x + 3 * (j : ℝ) = x + ((3 * j : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Gamma_add_nat_eq_mul_pochhammer hx (3 * j), pochhammer_three_mul]
  ring

/-- Negative integer-step Gamma identity
`Γ(x - j) = Γ(x) * (-1)^j / (1 - x)_j` when `1 - x + k ≠ 0` for all `k : ℕ`. -/
theorem Gamma_sub_nat_eq_div_pochhammer {x : ℝ} (hx : ∀ k : ℕ, 1 - x + k ≠ 0) (j : ℕ) :
    Real.Gamma (x - j) = Real.Gamma x * (-1 : ℝ) ^ j / pochhammer (1 - x) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hne_sub : x - ((j : ℝ) + 1) ≠ 0 := by
      intro h0
      exact hx j (by linarith)
    have hstep : Real.Gamma (x - j) = (x - ((j : ℝ) + 1)) * Real.Gamma (x - ((j : ℝ) + 1)) := by
      have := Real.Gamma_add_one hne_sub
      rwa [show x - ((j : ℝ) + 1) + 1 = x - j by ring] at this
    have hp_ne : pochhammer (1 - x) j ≠ 0 := pochhammer_ne_zero fun k _ ↦ hx k
    have h1x : 1 - x + (j : ℝ) ≠ 0 := hx j
    rw [Nat.cast_succ, pochhammer_succ_right, pow_succ]
    rw [ih] at hstep
    have hdiv : Real.Gamma (x - ((j : ℝ) + 1)) =
        (Real.Gamma x * (-1 : ℝ) ^ j / pochhammer (1 - x) j) / (x - ((j : ℝ) + 1)) := by
      field_simp [hne_sub] at hstep ⊢
      linarith
    rw [hdiv]
    field_simp [hp_ne, h1x, hne_sub]
    have hrel : -(x - ((j : ℝ) + 1)) = 1 - x + (j : ℝ) := by ring
    linear_combination Real.Gamma x * (-1 : ℝ) ^ j * hrel

/-- Reciprocal unit-shift Gamma identity
`(Γ(x + j))⁻¹ = (Γ(x))⁻¹ / (x)_j` when `x + k ≠ 0` for all `k : ℕ`. -/
theorem inv_Gamma_add_nat_eq {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (j : ℕ) :
    (Real.Gamma (x + j))⁻¹ = (Real.Gamma x)⁻¹ / pochhammer x j := by
  have hp : pochhammer x j ≠ 0 := pochhammer_ne_zero fun k _ ↦ hx k
  rw [eq_div_iff hp, inv_Gamma_eq_pochhammer_mul_inv_Gamma_add x j, mul_comm]

/-- Reciprocal step-`2` Gamma identity
`(Γ(x + 2j))⁻¹ = (Γ(x))⁻¹ / (4^j (x / 2)_j ((x + 1) / 2)_j)` when `x + k ≠ 0` for all `k : ℕ`. -/
theorem inv_Gamma_add_two_mul_nat_eq {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (j : ℕ) :
    (Real.Gamma (x + 2 * (j : ℝ)))⁻¹ =
      (Real.Gamma x)⁻¹ / ((4 : ℝ) ^ j * pochhammer (x / 2) j * pochhammer ((x + 1) / 2) j) := by
  have hcast : x + 2 * (j : ℝ) = x + ((2 * j : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, inv_Gamma_add_nat_eq hx (2 * j), pochhammer_two_mul]

/-- Reciprocal step-`3` Gamma identity
`(Γ(x + 3j))⁻¹ = (Γ(x))⁻¹ / (27^j (x / 3)_j ((x + 1) / 3)_j ((x + 2) / 3)_j)` when
`x + k ≠ 0` for all `k : ℕ`. -/
theorem inv_Gamma_add_three_mul_nat_eq {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (j : ℕ) :
    (Real.Gamma (x + 3 * (j : ℝ)))⁻¹ =
      (Real.Gamma x)⁻¹ /
        ((27 : ℝ) ^ j * pochhammer (x / 3) j * pochhammer ((x + 1) / 3) j *
          pochhammer ((x + 2) / 3) j) := by
  have hcast : x + 3 * (j : ℝ) = x + ((3 * j : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, inv_Gamma_add_nat_eq hx (3 * j), pochhammer_three_mul]

/-- Integer-offset identity `(x + 1)_j = (x)_j * ((x + j) / x)` for `x ≠ 0`. -/
theorem pochhammer_add_one {x : ℝ} (hx : x ≠ 0) (j : ℕ) :
    pochhammer (x + 1) j = pochhammer x j * ((x + j) / x) := by
  have h1 := pochhammer_succ_left x j
  have h2 := pochhammer_succ_right x j
  field_simp [hx]
  linarith

/-- Two-step integer-offset identity
`(x + 2)_j = (x)_j * ((x + j) * (x + 1 + j) / (x * (x + 1)))` for `x ≠ 0` and `x + 1 ≠ 0`. -/
theorem pochhammer_add_two {x : ℝ} (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) (j : ℕ) :
    pochhammer (x + 2) j =
      pochhammer x j * ((x + j) * (x + 1 + j) / (x * (x + 1))) := by
  rw [show x + 2 = (x + 1) + 1 by ring, pochhammer_add_one hx1, pochhammer_add_one hx0]
  field_simp [hx0, hx1]

/-- Specialization `(2)_j = (1)_j * (j + 1)`. -/
theorem pochhammer_two_eq (j : ℕ) :
    pochhammer 2 j = pochhammer 1 j * ((j : ℝ) + 1) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, pochhammer_add_one one_ne_zero j]
  ring

/-- Specialization `(3)_j = (1)_j * ((j + 1) * (j + 2) / 2)`. -/
theorem pochhammer_three_eq (j : ℕ) :
    pochhammer 3 j = pochhammer 1 j * (((j : ℝ) + 1) * ((j : ℝ) + 2) / 2) := by
  rw [show (3 : ℝ) = 1 + 2 by norm_num, pochhammer_add_two one_ne_zero (by norm_num) j]
  ring

/-- Positive-argument nonvanishing `pochhammer x j ≠ 0` for `0 < x`. -/
theorem pochhammer_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (j : ℕ) : pochhammer x j ≠ 0 :=
  (pochhammer_pos hx j).ne'

/-- Exact infinite-series bridge between a four-factor `shiftedPochhammer` quotient sum and
`gammaKernelSum`, holding unconditionally at any nonpositive-integer lower poles. -/
theorem tsum_shiftedPochhammer_quot_eq_gammaKernelSum
    {x₁ x₂ z₁ z₂ : ℝ} (y₁ y₂ w₁ w₂ : ℝ)
    (hx₁ : ∀ k : ℕ, x₁ ≠ -k) (hx₂ : ∀ k : ℕ, x₂ ≠ -k)
    (hz₁ : ∀ k : ℕ, z₁ ≠ -k) (hz₂ : ∀ k : ℕ, z₂ ≠ -k) :
    (∑' k : ℕ, shiftedPochhammer x₁ (k + y₁) * shiftedPochhammer x₂ (k + y₂) /
        (shiftedPochhammer z₁ (k + w₁) * shiftedPochhammer z₂ (k + w₂))) =
      (Real.Gamma z₁ * Real.Gamma z₂ / (Real.Gamma x₁ * Real.Gamma x₂)) *
        gammaKernelSum (x₁ + y₁) (x₂ + y₂) (z₁ + w₁) (z₂ + w₂) := by
  simp_rw [shiftedPochhammer_quot_eq_gammaKernelTerm y₁ y₂ w₁ w₂ hx₁ hx₂ hz₁ hz₂,
    gammaKernelSum_def, tsum_mul_left]

end Papers.arxiv_2505_14392
