module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Non-Hermitian
   Bose-Hubbard-like quantum models", arXiv:2512.07250 (v1), https://arxiv.org/abs/2512.07250,
   DOI: https://doi.org/10.1088/1742-6596/3152/1/012023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (CC-BY-4.0, https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07250.ContinuedFractions
public import Papers.arxiv_2512_07250.SingularValues

import Mathlib.Tactic.Ring

/-!
# Counterexamples and Sharp Repairs for Printed Formula Slips in `arXiv:2512.07250v1`

This module formalizes machine-checked `¬ (...)` counterexamples on the shared carriers (`ubh4`
from `SingularValues.lean` and `cfFixedPlus`/`cfFixedMinus` from `ContinuedFractions.lean`) for two
typographical slips in `MZconf29w.tex`, alongside the sharp quadratic remainder estimate for the
fixed-point multiplier expansion:

1. **Section 4.3 (`MZconf29w.tex`, line 953) — Uncorrelated radical sign in `σ_{±,±}(t)`**:
   The printed display `σ_{±,±}(t) = 5 + 5 t^2 ± 2 t ± 4 √(1 - t - t^3 + t^4)` writes fixed signs
   `- t - t^3` inside the square root instead of `- s₁ t - s₁ t^3` correlated with `+ 2 s₁ t`.
   For the `- 2 t` branches (`s₁ = -1`), this does not lie in `spectrum ℂ ((ubh4 t)ᴴ * ubh4 t)`
   at `t = 1` (`counterexample_ubh4_singularValueSq_uncorrelated_sign`), whereas the correlated
   formula `ubh4SingularValueSq` in `SingularValues.lean` holds for all `t : ℝ` and
   `s₁, s₂ ∈ {1, -1}`.

2. **Section 3.2 (`MZconf29w.tex`, line 737) — Linear coefficient in `[f_{FP}^{(±)}]^2 / 2`**:
   Under `β = √2 (1 + δ^2)`, the printed asymptotic `[f_{FP}^{(±)}]^2 / 2 = 1 ± √2 |δ| + O(δ^2)`
   omits a factor of `2` on the linear `|δ|` term (`counterexample_cfFixedPlus_linear_coeff` and
   `counterexample_cfFixedMinus_linear_coeff`); the exact coefficient is `± 2 √2 |δ|` with uniform
   `O(δ^2)` remainder on `[-1, 1]` (`cfFixed_sq_div_two_quadratic_remainder`).
-/

@[expose] public section

namespace Papers.arxiv_2512_07250

open Matrix Polynomial

/-! ### 1. Section 4.3 (`K = 4`) Uncorrelated Radical Sign Counterexample -/

/-- At `t = 1`, the value `8` produced by both `- 2 t` branches (`s₁ = -1`, `s₂ = ±1`) of the
printed uncorrelated-sign formula `5 + 5 t^2 ± 2 t ± 4 √(1 - t - t^3 + t^4)` is not in the
spectrum of `(ubh4 1)ᴴ * ubh4 1` (evaluating its characteristic polynomial to `1024 ≠ 0`). -/
theorem ubh4_printed_minus_branch_not_mem_spectrum_at_one :
    (8 : ℂ) ∉ spectrum ℂ ((ubh4 (1 : ℂ))ᴴ * ubh4 (1 : ℂ)) := by
  have hcp := charpoly_ubh4_conjTranspose_mul_self (1 : ℝ)
  norm_num at hcp
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hcp]
  norm_num

/-- Compiled `¬ (...)` counterexample refuting the literal uncorrelated-sign four-branch formula
`5 + 5 t^2 + 2 s₁ t + 4 s₂ √(1 - t - t^3 + t^4)` on the shared carrier `(ubh4 t)ᴴ * ubh4 t`
(Section 4.3, `MZconf29w.tex` line 953; compare `ubh4SingularValueSq_mem_spectrum`). -/
theorem counterexample_ubh4_singularValueSq_uncorrelated_sign :
    ¬ (∀ (t s₁ s₂ : ℝ), (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      ((5 + 5 * t ^ 2 + 2 * s₁ * t +
        4 * s₂ * Real.sqrt (1 - t - t ^ 3 + t ^ 4) : ℝ) : ℂ) ∈
        spectrum ℂ ((ubh4 (t : ℂ))ᴴ * ubh4 (t : ℂ))) := by
  intro hall
  have h1 := hall 1 (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hval : ((5 + 5 * (1 : ℝ) ^ 2 + 2 * (-1 : ℝ) * 1 +
      4 * (1 : ℝ) * Real.sqrt (1 - 1 - (1 : ℝ) ^ 3 + (1 : ℝ) ^ 4) : ℝ) : ℂ) = 8 := by
    norm_num
  rw [hval] at h1
  exact ubh4_printed_minus_branch_not_mem_spectrum_at_one h1

/-! ### 2. Section 3.2 Fixed-Point Multiplier `O(δ^2)` Slope Counterexample and Sharp Repair -/

@[local simp]
private lemma sqrt_one_add_half_sq_le (δ : ℝ) :
    Real.sqrt (1 + δ ^ 2 / 2) ≤ 1 + δ ^ 2 / 4 := by
  have hpos : 0 ≤ 1 + δ ^ 2 / 4 := by positivity
  rw [← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (δ ^ 2)]

/-- Sharp repaired `O(δ^2)` asymptotic for `[f_{FP}^{(±)}]^2 / 2` under `β = √2 (1 + δ^2)`:
for all `δ ∈ [-1, 1]`, both `cfFixedPlus` and `cfFixedMinus` satisfy
`|(f_{FP}^{(±)})^2 / 2 - (1 ± 2 √2 |δ|)| ≤ 11 * δ^2` (with exact linear slope `± 2 √2`). -/
theorem cfFixed_sq_div_two_quadratic_remainder {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) :
    let β := Real.sqrt 2 * (1 + δ ^ 2)
    |(cfFixedMinus β) ^ 2 / 2 - (1 - 2 * Real.sqrt 2 * |δ|)| ≤ 11 * δ ^ 2 ∧
      |(cfFixedPlus β) ^ 2 / 2 - (1 + 2 * Real.sqrt 2 * |δ|)| ≤ 11 * δ ^ 2 := by
  intro β
  obtain ⟨hminus, hplus⟩ := cfFixed_sq_div_two_delta δ
  have habs_le : |δ| ≤ 1 := abs_le.mpr hδ
  have hδ_sq_le : δ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg δ]
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + δ ^ 2 / 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have hsqrt_le : Real.sqrt (1 + δ ^ 2 / 2) ≤ 1 + δ ^ 2 / 4 := sqrt_one_add_half_sq_le δ
  let R := 2 * Real.sqrt 2 * |δ| * ((1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2) - 1)
  have hR_nonneg : 0 ≤ R := by
    have h1 : 1 ≤ (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2) := by
      nlinarith [sq_nonneg δ]
    dsimp [R]
    exact mul_nonneg (by positivity) (by linarith)
  have hR_le : R ≤ 5 * δ ^ 2 := by
    have hfac_le : (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2) - 1 ≤ (3 / 2) * δ ^ 2 := by
      have hprod : (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2) ≤ (1 + δ ^ 2) * (1 + δ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      nlinarith [sq_nonneg δ]
    have hmul1 : R ≤ 2 * Real.sqrt 2 * |δ| * ((3 / 2) * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hfac_le (by positivity)
    have hmul2 :
        2 * Real.sqrt 2 * |δ| * ((3 / 2) * δ ^ 2) ≤ 2 * (3 / 2) * 1 * ((3 / 2) * δ ^ 2) := by
      have h2s : 2 * Real.sqrt 2 ≤ 3 := by linarith
      have h2sa : 2 * Real.sqrt 2 * |δ| ≤ 3 := by
        calc
          2 * Real.sqrt 2 * |δ| ≤ 3 * 1 :=
            mul_le_mul h2s habs_le (abs_nonneg δ) (by norm_num)
          _ = 3 := mul_one 3
      nlinarith [sq_nonneg δ]
    linarith
  have hQ_nonneg : 0 ≤ 2 * δ ^ 2 * (2 + δ ^ 2) := by positivity
  have hQ_le : 2 * δ ^ 2 * (2 + δ ^ 2) ≤ 6 * δ ^ 2 := by nlinarith [sq_nonneg δ]
  constructor
  · have heq : (cfFixedMinus β) ^ 2 / 2 - (1 - 2 * Real.sqrt 2 * |δ|) =
        2 * δ ^ 2 * (2 + δ ^ 2) - R := by
      dsimp [β, R] at hminus ⊢
      linarith
    rw [heq, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have heq : (cfFixedPlus β) ^ 2 / 2 - (1 + 2 * Real.sqrt 2 * |δ|) =
        2 * δ ^ 2 * (2 + δ ^ 2) + R := by
      dsimp [β, R] at hplus ⊢
      linarith
    rw [heq, abs_of_nonneg (by linarith)]
    linarith

/-- Compiled `¬ (...)` counterexample refuting the printed linear coefficient `+ √2 |δ|` in
`[f_{FP}^{(+)}]^2 / 2 = 1 + √2 |δ| + O(δ^2)` on `[-1, 1]`
(Section 3.2, `MZconf29w.tex` line 737). -/
theorem counterexample_cfFixedPlus_linear_coeff :
    ¬ (∃ C : ℝ, ∀ δ ∈ Set.Icc (-1 : ℝ) 1,
      |(cfFixedPlus (Real.sqrt 2 * (1 + δ ^ 2))) ^ 2 / 2 - (1 + Real.sqrt 2 * |δ|)| ≤
        C * δ ^ 2) := by
  rintro ⟨C, hC⟩
  let M : ℝ := max C 1 + 1
  have hM_pos : 1 < M := by
    dsimp [M]
    linarith [le_max_left C 1, le_max_right C 1]
  let δ : ℝ := 1 / M
  have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
  have hδ_le_one : δ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hδ_mem : δ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hδ_le_one⟩
  have hbound := hC δ hδ_mem
  obtain ⟨_, hplus⟩ := cfFixed_sq_div_two_delta δ
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + δ ^ 2 / 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have habs_δ : |δ| = δ := abs_of_pos hδ_pos
  have hdiff_ge :
      Real.sqrt 2 * δ ≤
        (cfFixedPlus (Real.sqrt 2 * (1 + δ ^ 2))) ^ 2 / 2 - (1 + Real.sqrt 2 * |δ|) := by
    rw [hplus, habs_δ]
    have h1 : 1 ≤ (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2) := by nlinarith [sq_nonneg δ]
    have h2 : 2 * Real.sqrt 2 * δ ≤
        2 * Real.sqrt 2 * δ * ((1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2)) :=
      le_mul_of_one_le_right (by positivity) h1
    have h3 : 0 ≤ 2 * δ ^ 2 * (2 + δ ^ 2) := by positivity
    linarith
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hle_abs : Real.sqrt 2 * δ ≤ C * δ ^ 2 :=
    le_trans hdiff_ge (le_trans (le_abs_self _) hbound)
  have hC_ge : Real.sqrt 2 ≤ C * δ := by
    have hmul : Real.sqrt 2 * δ ≤ (C * δ) * δ := by linarith
    exact le_of_mul_le_mul_right hmul hδ_pos
  have hCM : C ≤ M - 1 := by
    dsimp [M]
    linarith [le_max_left C 1]
  have hCδ_lt_one : C * δ < 1 := by
    have hle : C * δ ≤ (M - 1) * (1 / M) :=
      mul_le_mul_of_nonneg_right hCM hδ_pos.le
    have hlt : (M - 1) * (1 / M) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    linarith
  linarith

/-- Compiled `¬ (...)` counterexample refuting the printed linear coefficient `- √2 |δ|` in
`[f_{FP}^{(-)}]^2 / 2 = 1 - √2 |δ| + O(δ^2)` on `[-1, 1]`
(Section 3.2, `MZconf29w.tex` line 737). -/
theorem counterexample_cfFixedMinus_linear_coeff :
    ¬ (∃ C : ℝ, ∀ δ ∈ Set.Icc (-1 : ℝ) 1,
      |(cfFixedMinus (Real.sqrt 2 * (1 + δ ^ 2))) ^ 2 / 2 - (1 - Real.sqrt 2 * |δ|)| ≤
        C * δ ^ 2) := by
  rintro ⟨C, hC⟩
  let M : ℝ := max C 1 + 12
  have hM_gt : 12 < M := by
    dsimp [M]
    linarith [le_max_left C 1, le_max_right C 1]
  let δ : ℝ := 1 / M
  have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
  have hδ_le_one : δ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hδ_mem : δ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hδ_le_one⟩
  have hbound := hC δ hδ_mem
  obtain ⟨hrem_minus, _⟩ := cfFixed_sq_div_two_quadratic_remainder hδ_mem
  have habs_δ : |δ| = δ := abs_of_pos hδ_pos
  have htri :
      Real.sqrt 2 * δ ≤
        |(cfFixedMinus (Real.sqrt 2 * (1 + δ ^ 2))) ^ 2 / 2 - (1 - Real.sqrt 2 * |δ|)| +
          |(cfFixedMinus (Real.sqrt 2 * (1 + δ ^ 2))) ^ 2 / 2 -
            (1 - 2 * Real.sqrt 2 * |δ|)| := by
    let a := (cfFixedMinus (Real.sqrt 2 * (1 + δ ^ 2))) ^ 2 / 2 - (1 - Real.sqrt 2 * |δ|)
    let b := (cfFixedMinus (Real.sqrt 2 * (1 + δ ^ 2))) ^ 2 / 2 - (1 - 2 * Real.sqrt 2 * |δ|)
    have hba : b - a = Real.sqrt 2 * δ := by
      dsimp [a, b]
      rw [habs_δ]
      ring
    calc
      Real.sqrt 2 * δ = |b - a| := by
        rw [hba, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hδ_pos)]
      _ ≤ |b| + |a| := abs_sub b a
      _ = |a| + |b| := add_comm _ _
  have hsum : Real.sqrt 2 * δ ≤ (C + 11) * δ ^ 2 := by
    linarith [hbound, hrem_minus, htri]
  have hdiv : Real.sqrt 2 ≤ (C + 11) * δ := by
    have hmul : Real.sqrt 2 * δ ≤ ((C + 11) * δ) * δ := by linarith
    exact le_of_mul_le_mul_right hmul hδ_pos
  have hCM : C + 11 ≤ M - 1 := by
    dsimp [M]
    linarith [le_max_left C 1]
  have hlt1 : (C + 11) * δ < 1 := by
    have hle : (C + 11) * δ ≤ (M - 1) * (1 / M) :=
      mul_le_mul_of_nonneg_right hCM hδ_pos.le
    have hlt : (M - 1) * (1 / M) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    linarith
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2512_07250

end
