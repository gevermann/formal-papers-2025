module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik J. Gustafson, Henry Lamm, Diyi Liu,
   Edison M. Murairi, Shuchen Zhu, "Synthesis of Single Qutrit Circuits from Clifford+R",
   arXiv:2503.20203, https://arxiv.org/abs/2503.20203, DOI: https://doi.org/10.1103/98q1-3yv8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20203.HouseholderSearch
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumeration Bounds, Norm Equation Solver, and `|v₃|` Bound (`arXiv:2503.20203`, App. A–C)

This module formalizes Appendices A, B, and C of E. J. Gustafson, H. Lamm, D. Liu, E. M. Murairi,
and S. Zhu, *Synthesis of Single Qutrit Circuits from Clifford+R* (`arXiv:2503.20203`,
`main.tex:663-763`), together with unconditional non-degenerate joint witnesses for the main
theorems:

- **Appendix A (`app:enumeration`, `main.tex:663-721`)**: half-integer parametrization of `ℒ₂`,
  Lemma 1 (`lemma_y4_bound`, `|y₄| ≤ √(r₂² - r₁²)` under `0 ≤ r₁`, plus counterexample for
  `r₁ < 0`), sampling range for `q₂`, reduced 2D `(p₁, q₁)` constraints (`eq:q1-p1`), sharp `p₂`
  interval under `r₂ / √2 ≤ r₁`, a concrete Eisenstein-lattice counterexample to `main.tex:706-712`
  at `r₁ = 3/5, r₂ = 1`, and the unconditional lower bound `p₂ ≥ -√(r₂² - 3 q₂²)`.
- **Appendix B (`app:norm-eq`, `main.tex:723-747`)**: half-integer norm equation `p² + 3q² = N`,
  discriminant `Δ = 4N - 12q² ≥ 0` (`norm_eq_discriminant_nonneg`), sharp half-integer bound
  `|q| ≤ (⌊2√(N/3)⌋)/2` with counterexamples to `|q| ≤ ⌊√(N/3)⌋` (`main.tex:735`) at `N = 1` and
  `N = 7`, a verified computable `O(√N)` exhaustive solver `solveNormEq`, multiplicativity of the
  Eisenstein norm, Euclidean division in `ℛ₃`, prime splitting for `p = 3`, `p ≡ 2 (mod 3)` (stays
  prime in `ℛ₃`), and `p ≡ 1 (mod 3)` (splits with `∃ η, η.norm = p`), and the complete norm
  characterization `exists_eisenstein_norm_eq_iff`.
- **Appendix C (`app:v3--normbound`, `main.tex:748-763`)**: `‖y'‖² ≥ r₁²`,
  `|v₁|² + |v₂|² ≥ 3^{-(f mod 2)} r₁²`, `3^{2⌈f/2⌉ - (f mod 2)} = 3^f`, and
  `|v₃| ≤ 3^{f/2} ε √(1 - ε²/4)`.
- **Joint Non-Vacuity Witnesses**: concrete non-degenerate intended-domain witnesses for
  `unitaryEisensteinLoc` / `exact_synthesis_decomposition` (`sde = 2`), `HornCondition3`
  (interior point `(1/2, 1/2, 1/2)`), and `householder_search_sound` / `v3_norm_le` (`f = 1`).
-/

public section

namespace Papers.arxiv_2503_20203

open scoped Matrix QuadraticAlgebra

/-! ### 1. Appendix A: 4D Lattice Enumeration Bounds (`main.tex:663-721`) -/

/-- Half-integer parametrization identities for `(v₁, v₂) ∈ ℛ₃²` (`main.tex:667-673`). -/
theorem eisensteinPair_halfInt_identities (v₁ v₂ : EisensteinInt) :
    let p₁ : ℝ := (v₁.re : ℝ) - (v₁.im : ℝ) / 2
    let q₁ : ℝ := (v₁.im : ℝ) / 2
    let p₂ : ℝ := (v₂.re : ℝ) - (v₂.im : ℝ) / 2
    let q₂ : ℝ := (v₂.im : ℝ) / 2
    p₁ + q₁ = (v₁.re : ℝ) ∧
    p₂ + q₂ = (v₂.re : ℝ) ∧
    eisPairToR4 v₁ v₂ 0 = p₁ ∧
    eisPairToR4 v₁ v₂ 1 = Real.sqrt 3 * q₁ ∧
    eisPairToR4 v₁ v₂ 2 = p₂ ∧
    eisPairToR4 v₁ v₂ 3 = Real.sqrt 3 * q₂ ∧
    ∑ i : Fin 4, (eisPairToR4 v₁ v₂ i) ^ 2 = p₁ ^ 2 + 3 * q₁ ^ 2 + p₂ ^ 2 + 3 * q₂ ^ 2 := by
  intro p₁ q₁ p₂ q₂
  refine ⟨by ring, by ring, by simp [p₁], by simp [q₁]; ring, by simp [p₂], by simp [q₂]; ring, ?_⟩
  rw [Fin.sum_univ_four]
  simp only [eisPairToR4_zero, eisPairToR4_one, eisPairToR4_two, eisPairToR4_three]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only [p₁, q₁, p₂, q₂]
  linear_combination ((v₁.im : ℝ) ^ 2 / 4 + (v₂.im : ℝ) ^ 2 / 4) * hsq3

/-- **Appendix A, Lemma 1 (`lemma:y4-bound`, `main.tex:676-689`)**: for every
`y ∈ 𝒟(u(θ), f, ε)` with `0 ≤ r₁(f, ε)` (equivalently `ε² ≤ 2`), the fourth coordinate satisfies
`|y 3| ≤ √(r₂(f)² - r₁(f, ε)²)`. -/
theorem lemma_y4_bound {θ ε : ℝ} {f : ℕ} {y : EuclideanSpace ℝ (Fin 4)}
    (hr1 : 0 ≤ radiusR1 f ε)
    (hy : y ∈ searchCap4D (householderTargetVecR4 θ) f ε) :
    |y 3| ≤ Real.sqrt (radiusR2 f ^ 2 - radiusR1 f ε ^ 2) := by
  rw [mem_searchCap4D_iff] at hy
  rcases hy with ⟨hlin, hnorm⟩
  rw [Fin.sum_univ_four] at hlin hnorm
  simp only [householderTargetVecR4_zero, householderTargetVecR4_one, householderTargetVecR4_two,
    householderTargetVecR4_three, zero_mul, add_zero] at hlin
  set u0 := Real.cos (θ / 2) / Real.sqrt 2
  set u1 := Real.sin (θ / 2) / Real.sqrt 2
  set u2 := -1 / Real.sqrt 2
  have hu_sq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 := by
    have hunit := householderTargetVecR4_unit θ
    rw [Fin.sum_univ_four] at hunit
    simpa [u0, u1, u2] using hunit
  -- Cauchy–Schwarz on the first three coordinates (`Π₃ y`).
  have hcs : (u0 * y 0 + u1 * y 1 + u2 * y 2) ^ 2 ≤
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    have hdiff : (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) -
        (u0 * y 0 + u1 * y 1 + u2 * y 2) ^ 2 =
        (u0 * y 1 - u1 * y 0) ^ 2 + (u0 * y 2 - u2 * y 0) ^ 2 + (u1 * y 2 - u2 * y 1) ^ 2 := by
      ring
    nlinarith [sq_nonneg (u0 * y 1 - u1 * y 0), sq_nonneg (u0 * y 2 - u2 * y 0),
      sq_nonneg (u1 * y 2 - u2 * y 1)]
  rw [hu_sq, one_mul] at hcs
  have hproj : radiusR1 f ε ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    have hsq : radiusR1 f ε ^ 2 ≤ (u0 * y 0 + u1 * y 1 + u2 * y 2) ^ 2 := by nlinarith
    linarith
  have hy3_sq : y 3 ^ 2 ≤ radiusR2 f ^ 2 - radiusR1 f ε ^ 2 := by linarith
  have hrad_nn : 0 ≤ radiusR2 f ^ 2 - radiusR1 f ε ^ 2 := by nlinarith [sq_nonneg (y 3)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hy3_sq

/-- Concrete counterexample showing `0 ≤ r₁(f, ε)` is required in Lemma 1 (`lemma:y4-bound`,
`main.tex:676`): for `f = 0, θ = 0, ε = 2` (`r₁ = -1 < 0`, `r₂ = 1`), `y = (0, 0, 0, 1)` lies in
`𝒟(u(0), 0, 2)` yet `|y 3| = 1 > 0 = √(r₂² - r₁²)`. -/
theorem lemma_y4_bound_counterexample_neg_r1 :
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1]
    y ∈ searchCap4D (householderTargetVecR4 0) 0 2 ∧
    ¬ (|y 3| ≤ Real.sqrt (radiusR2 0 ^ 2 - radiusR1 0 2 ^ 2)) := by
  intro y
  have hr1 : radiusR1 0 2 = -1 := by simp [radiusR1_eq, ceilHalf_eq, eta_eq]; norm_num
  have hr2 : radiusR2 0 = 1 := by simp [radiusR2_eq, ceilHalf_eq]
  refine ⟨?_, ?_⟩
  · rw [mem_searchCap4D_iff, Fin.sum_univ_four, Fin.sum_univ_four, hr1, hr2]
    simp [y]
  · rw [hr1, hr2]
    simp [y]

/-- Half-integer sampling interval for `q₂` (`main.tex:693`): if `q₂ = b / 2` (`b : ℤ`) and
`|√3 q₂| ≤ √(r₂² - r₁²)` with `0 ≤ r₂² - r₁²`, then
`⌈-2 √((r₂² - r₁²)/3)⌉ / 2 ≤ q₂ ≤ ⌊2 √((r₂² - r₁²)/3)⌋ / 2`. -/
theorem sampling_q2_halfInt_interval {q₂ r₁ r₂ : ℝ} {b : ℤ} (hq₂ : q₂ = (b : ℝ) / 2)
    (hdiff : 0 ≤ r₂ ^ 2 - r₁ ^ 2)
    (habs : |Real.sqrt 3 * q₂| ≤ Real.sqrt (r₂ ^ 2 - r₁ ^ 2)) :
    (⌈-2 * Real.sqrt ((r₂ ^ 2 - r₁ ^ 2) / 3)⌉ : ℝ) / 2 ≤ q₂ ∧
      q₂ ≤ (⌊2 * Real.sqrt ((r₂ ^ 2 - r₁ ^ 2) / 3)⌋ : ℝ) / 2 := by
  rw [hq₂, abs_le] at habs
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : Real.sqrt ((r₂ ^ 2 - r₁ ^ 2) / 3) = Real.sqrt (r₂ ^ 2 - r₁ ^ 2) / Real.sqrt 3 :=
    Real.sqrt_div hdiff 3
  have hlo : -2 * Real.sqrt ((r₂ ^ 2 - r₁ ^ 2) / 3) ≤ (b : ℝ) := by
    rw [hdiv]
    have h1 : -2 * Real.sqrt (r₂ ^ 2 - r₁ ^ 2) ≤ Real.sqrt 3 * (b : ℝ) := by linarith
    calc -2 * (Real.sqrt (r₂ ^ 2 - r₁ ^ 2) / Real.sqrt 3)
        = (-2 * Real.sqrt (r₂ ^ 2 - r₁ ^ 2)) / Real.sqrt 3 := by ring
      _ ≤ (Real.sqrt 3 * (b : ℝ)) / Real.sqrt 3 :=
          div_le_div_of_nonneg_right h1 (le_of_lt hsqrt3)
      _ = (b : ℝ) := mul_div_cancel_left₀ _ (ne_of_gt hsqrt3)
  have hhi : (b : ℝ) ≤ 2 * Real.sqrt ((r₂ ^ 2 - r₁ ^ 2) / 3) := by
    rw [hdiv]
    have h1 : Real.sqrt 3 * (b : ℝ) ≤ 2 * Real.sqrt (r₂ ^ 2 - r₁ ^ 2) := by linarith
    calc (b : ℝ) = (Real.sqrt 3 * (b : ℝ)) / Real.sqrt 3 :=
          (mul_div_cancel_left₀ _ (ne_of_gt hsqrt3)).symm
      _ ≤ (2 * Real.sqrt (r₂ ^ 2 - r₁ ^ 2)) / Real.sqrt 3 :=
          div_le_div_of_nonneg_right h1 (le_of_lt hsqrt3)
      _ = 2 * (Real.sqrt (r₂ ^ 2 - r₁ ^ 2) / Real.sqrt 3) := by ring
  have hceil : (⌈-2 * Real.sqrt ((r₂ ^ 2 - r₁ ^ 2) / 3)⌉ : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast Int.ceil_le.mpr hlo
  have hfloor : (b : ℝ) ≤ (⌊2 * Real.sqrt ((r₂ ^ 2 - r₁ ^ 2) / 3)⌋ : ℝ) := by
    exact_mod_cast Int.le_floor.mpr hhi
  rw [hq₂]
  exact ⟨by linarith, by linarith⟩

/-- Reduced 2D constraints on `(p₁, q₁)` given `(p₂, q₂)` (`eq:enum-p2`, `eq:q1-p1`,
`main.tex:698-720`). -/
theorem mem_searchCap4D_iff_reduced_2D (θ ε : ℝ) (f : ℕ) (p₁ q₁ p₂ q₂ : ℝ) :
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![p₁, Real.sqrt 3 * q₁, p₂, Real.sqrt 3 * q₂]
    y ∈ searchCap4D (householderTargetVecR4 θ) f ε ↔
      p₁ * Real.cos (θ / 2) + Real.sqrt 3 * q₁ * Real.sin (θ / 2) ≥
        Real.sqrt 2 * radiusR1 f ε + p₂ ∧
      p₁ ^ 2 + 3 * q₁ ^ 2 ≤ radiusR2 f ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2 := by
  intro y
  rw [mem_searchCap4D_iff, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [y, householderTargetVecR4_zero, householderTargetVecR4_one,
    householderTargetVecR4_two, householderTargetVecR4_three, zero_mul, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : Real.cos (θ / 2) / Real.sqrt 2 * p₁ +
      Real.sin (θ / 2) / Real.sqrt 2 * (Real.sqrt 3 * q₁) +
      -1 / Real.sqrt 2 * p₂ ≥ radiusR1 f ε ↔
      p₁ * Real.cos (θ / 2) + Real.sqrt 3 * q₁ * Real.sin (θ / 2) ≥
        Real.sqrt 2 * radiusR1 f ε + p₂ := by
    have hrew : Real.cos (θ / 2) / Real.sqrt 2 * p₁ +
        Real.sin (θ / 2) / Real.sqrt 2 * (Real.sqrt 3 * q₁) + -1 / Real.sqrt 2 * p₂ =
        (p₁ * Real.cos (θ / 2) + Real.sqrt 3 * q₁ * Real.sin (θ / 2) - p₂) / Real.sqrt 2 := by
      ring
    rw [hrew, ge_iff_le, ge_iff_le, le_div_iff₀ hsq2_pos]
    constructor <;> intro h <;> linarith
  have h2 : p₁ ^ 2 + (Real.sqrt 3 * q₁) ^ 2 + p₂ ^ 2 + (Real.sqrt 3 * q₂) ^ 2 ≤ radiusR2 f ^ 2 ↔
      p₁ ^ 2 + 3 * q₁ ^ 2 ≤ radiusR2 f ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2 := by
    rw [mul_pow, mul_pow, hsq3]
    constructor <;> intro h <;> linarith
  exact and_congr h1 h2

/-- Lower endpoint `p_{2,min} = (-r₁ - √(r₂² - r₁² - 3 q₂²)) / √2` (`main.tex:712`). -/
noncomputable def p2Min (r₁ r₂ q₂ : ℝ) : ℝ :=
  (-r₁ - Real.sqrt (r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2)) / Real.sqrt 2

/-- Upper endpoint `p_{2,max} = (-r₁ + √(r₂² - r₁² - 3 q₂²)) / √2` (`main.tex:712`). -/
noncomputable def p2Max (r₁ r₂ q₂ : ℝ) : ℝ :=
  (-r₁ + Real.sqrt (r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2)) / Real.sqrt 2

/-- Definitional expansion of `p2Min`. -/
theorem p2Min_eq (r₁ r₂ q₂ : ℝ) :
    p2Min r₁ r₂ q₂ = (-r₁ - Real.sqrt (r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2)) / Real.sqrt 2 := by rfl

/-- Definitional expansion of `p2Max`. -/
theorem p2Max_eq (r₁ r₂ q₂ : ℝ) :
    p2Max r₁ r₂ q₂ = (-r₁ + Real.sqrt (r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2)) / Real.sqrt 2 := by rfl

/-- Sharp `p₂` sampling interval (`main.tex:706-712`): under `r₂ / √2 ≤ r₁` (satisfied for
`0 ≤ ε ≤ √(2 - √2)`), any `(p₁, q₁, p₂, q₂)` satisfying `eq:q1-p1` satisfies
`|√2 r₁ + p₂| ≤ √(r₂² - 3 q₂² - p₂²)` and `p_{2,min} ≤ p₂ ≤ p_{2,max}`. -/
theorem sampling_p2_sharp_bounds {p₁ q₁ p₂ q₂ α r₁ r₂ : ℝ} (hr2 : 0 ≤ r₂)
    (hr1_ge : r₂ / Real.sqrt 2 ≤ r₁)
    (hlin : p₁ * Real.cos α + Real.sqrt 3 * q₁ * Real.sin α ≥ Real.sqrt 2 * r₁ + p₂)
    (hnorm : p₁ ^ 2 + 3 * q₁ ^ 2 ≤ r₂ ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2) :
    |Real.sqrt 2 * r₁ + p₂| ≤ Real.sqrt (r₂ ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2) ∧
    0 ≤ r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2 ∧
    p2Min r₁ r₂ q₂ ≤ p₂ ∧ p₂ ≤ p2Max r₁ r₂ q₂ := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrem_nn : 0 ≤ r₂ ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2 := by
    nlinarith [sq_nonneg p₁, sq_nonneg q₁]
  have hp2_ge_neg_r2 : -r₂ ≤ p₂ := by
    have : p₂ ^ 2 ≤ r₂ ^ 2 := by nlinarith [sq_nonneg q₂]
    nlinarith
  have hpos_rhs : 0 ≤ Real.sqrt 2 * r₁ + p₂ := by
    have h1 : r₂ ≤ Real.sqrt 2 * r₁ := by
      have := (div_le_iff₀ hsq2_pos).mp hr1_ge
      linarith
    linarith
  have hcs : (p₁ * Real.cos α + Real.sqrt 3 * q₁ * Real.sin α) ^ 2 ≤ p₁ ^ 2 + 3 * q₁ ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq α
    have hdiff : (p₁ ^ 2 + 3 * q₁ ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) -
        (p₁ * Real.cos α + Real.sqrt 3 * q₁ * Real.sin α) ^ 2 =
        (p₁ * Real.sin α - Real.sqrt 3 * q₁ * Real.cos α) ^ 2 := by
      linear_combination -(q₁ ^ 2 * Real.sin α ^ 2 + q₁ ^ 2 * Real.cos α ^ 2) * hsq3_sq
    nlinarith [sq_nonneg (p₁ * Real.sin α - Real.sqrt 3 * q₁ * Real.cos α)]
  have hsq_bound : (Real.sqrt 2 * r₁ + p₂) ^ 2 ≤ r₂ ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2 := by
    have h1 : (Real.sqrt 2 * r₁ + p₂) ^ 2 ≤
        (p₁ * Real.cos α + Real.sqrt 3 * q₁ * Real.sin α) ^ 2 := by nlinarith
    linarith
  have habs : |Real.sqrt 2 * r₁ + p₂| ≤ Real.sqrt (r₂ ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_bound
  -- Complete the square: `(√2 p₂ + r₁)² = 2 p₂² + 2 √2 r₁ p₂ + r₁² ≤ r₂² - r₁² - 3 q₂²`.
  have hcomp : (Real.sqrt 2 * p₂ + r₁) ^ 2 ≤ r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2 := by
    have hident : (Real.sqrt 2 * p₂ + r₁) ^ 2 - (r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2) =
        ((Real.sqrt 2 * r₁ + p₂) ^ 2 - (r₂ ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2)) := by
      linear_combination (p₂ ^ 2 - r₁ ^ 2) * hsq2_sq
    linarith
  have hrad_nn : 0 ≤ r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2 := le_trans (sq_nonneg _) hcomp
  have habs_p2 : |Real.sqrt 2 * p₂ + r₁| ≤ Real.sqrt (r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcomp
  rw [abs_le] at habs_p2
  have hlo : p2Min r₁ r₂ q₂ ≤ p₂ := by
    rw [p2Min_eq, div_le_iff₀ hsq2_pos]; linarith
  have hhi : p₂ ≤ p2Max r₁ r₂ q₂ := by
    rw [p2Max_eq, le_div_iff₀ hsq2_pos]; linarith
  exact ⟨habs, hrad_nn, hlo, hhi⟩

/-- Unconditional `p₂` bounds for `0 ≤ r₁` (`main.tex:706-712` repaired without requiring
`r₂ / √2 ≤ r₁`): `-√(r₂² - 3 q₂²) ≤ p₂ ≤ p_{2,max}`. -/
theorem sampling_p2_unconditional_bounds {p₁ q₁ p₂ q₂ α r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁)
    (hlin : p₁ * Real.cos α + Real.sqrt 3 * q₁ * Real.sin α ≥ Real.sqrt 2 * r₁ + p₂)
    (hnorm : p₁ ^ 2 + 3 * q₁ ^ 2 ≤ r₂ ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2) :
    -Real.sqrt (r₂ ^ 2 - 3 * q₂ ^ 2) ≤ p₂ ∧ p₂ ≤ p2Max r₁ r₂ q₂ := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp2_sq : p₂ ^ 2 ≤ r₂ ^ 2 - 3 * q₂ ^ 2 := by nlinarith [sq_nonneg p₁, sq_nonneg q₁]
  have hlo : -Real.sqrt (r₂ ^ 2 - 3 * q₂ ^ 2) ≤ p₂ := by
    have : |p₂| ≤ Real.sqrt (r₂ ^ 2 - 3 * q₂ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hp2_sq
    exact (abs_le.mp this).1
  have hhi : p₂ ≤ p2Max r₁ r₂ q₂ := by
    by_cases hneg : Real.sqrt 2 * r₁ + p₂ < 0
    · rw [p2Max_eq, le_div_iff₀ hsq2_pos]
      have hsr : 0 ≤ Real.sqrt (r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2) := Real.sqrt_nonneg _
      have : p₂ * Real.sqrt 2 < -2 * r₁ := by
        have h1 : Real.sqrt 2 * (Real.sqrt 2 * r₁ + p₂) < 0 := mul_neg_of_pos_of_neg hsq2_pos hneg
        nlinarith [hsq2_sq]
      linarith
    · push Not at hneg
      have hcs : (p₁ * Real.cos α + Real.sqrt 3 * q₁ * Real.sin α) ^ 2 ≤ p₁ ^ 2 + 3 * q₁ ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq α
        have hdiff : (p₁ ^ 2 + 3 * q₁ ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) -
            (p₁ * Real.cos α + Real.sqrt 3 * q₁ * Real.sin α) ^ 2 =
            (p₁ * Real.sin α - Real.sqrt 3 * q₁ * Real.cos α) ^ 2 := by
          linear_combination -(q₁ ^ 2 * Real.sin α ^ 2 + q₁ ^ 2 * Real.cos α ^ 2) * hsq3_sq
        nlinarith [sq_nonneg (p₁ * Real.sin α - Real.sqrt 3 * q₁ * Real.cos α)]
      have hsq_bound : (Real.sqrt 2 * r₁ + p₂) ^ 2 ≤ r₂ ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2 := by
        nlinarith
      have hcomp : (Real.sqrt 2 * p₂ + r₁) ^ 2 ≤ r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2 := by
        have hident : (Real.sqrt 2 * p₂ + r₁) ^ 2 - (r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2) =
            ((Real.sqrt 2 * r₁ + p₂) ^ 2 - (r₂ ^ 2 - 3 * q₂ ^ 2 - p₂ ^ 2)) := by
          linear_combination (p₂ ^ 2 - r₁ ^ 2) * hsq2_sq
        linarith
      have habs_p2 : |Real.sqrt 2 * p₂ + r₁| ≤ Real.sqrt (r₂ ^ 2 - r₁ ^ 2 - 3 * q₂ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcomp
      rw [p2Max_eq, le_div_iff₀ hsq2_pos]
      linarith [(abs_le.mp habs_p2).2]
  exact ⟨hlo, hhi⟩

/-- Concrete Eisenstein-lattice counterexample showing `r₂ / √2 ≤ r₁` is necessary in
Eqs. (`main.tex:706-712`): for `f = 0, θ = 0, ε = √(4/5)` (`r₁ = 3/5, r₂ = 1`), the lattice point
`y = eisPairToR4 0 (-1) = (0, 0, -1, 0) ∈ ℒ₂ ∩ 𝒟(u(0), 0, √(4/5))` violates both
`|√2 r₁ + p₂| ≤ √(r₂² - 3 q₂² - p₂²)` and `p_{2,min} ≤ p₂`. -/
theorem sampling_p2_paper_counterexample :
    let ε : ℝ := Real.sqrt (4 / 5)
    let y : EuclideanSpace ℝ (Fin 4) := eisPairToR4 0 (-1)
    y ∈ eisLatticeL2 ∧
    y ∈ searchCap4D (householderTargetVecR4 0) 0 ε ∧
    ¬ (|Real.sqrt 2 * radiusR1 0 ε + (-1 : ℝ)| ≤
        Real.sqrt (radiusR2 0 ^ 2 - 3 * (0 : ℝ) ^ 2 - (-1 : ℝ) ^ 2)) ∧
    ¬ (p2Min (radiusR1 0 ε) (radiusR2 0) 0 ≤ (-1 : ℝ)) := by
  intro ε y
  have hr1 : radiusR1 0 ε = 3 / 5 := by
    rw [radiusR1_eq, ceilHalf_eq, eta_eq]
    simp only [ε, Real.sq_sqrt (show (0 : ℝ) ≤ 4 / 5 by norm_num)]
    norm_num
  have hr2 : radiusR2 0 = 1 := by simp [radiusR2_eq, ceilHalf_eq]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨(mem_eisLatticeL2_iff y).mpr ⟨0, -1, rfl⟩, ?_, ?_, ?_⟩
  · rw [mem_searchCap4D_iff, Fin.sum_univ_four, Fin.sum_univ_four, hr1, hr2]
    simp only [y, householderTargetVecR4_zero, householderTargetVecR4_one,
      householderTargetVecR4_two, householderTargetVecR4_three, eisPairToR4_zero, eisPairToR4_one,
      eisPairToR4_two, eisPairToR4_three, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, Int.cast_zero, Int.cast_neg, Int.cast_one, neg_zero, zero_div,
      sub_zero, zero_mul, mul_zero, add_zero, zero_add, one_pow, ge_iff_le]
    constructor
    · rw [show -1 / Real.sqrt 2 * -1 = 1 / Real.sqrt 2 by ring, le_div_iff₀ hsq2_pos]
      have : (3 / 5 * Real.sqrt 2) ^ 2 < 1 ^ 2 := by rw [mul_pow, hsq2_sq]; norm_num
      nlinarith
    · norm_num
  · rw [hr1, hr2]
    have hrad : Real.sqrt ((1 : ℝ) ^ 2 - 3 * (0 : ℝ) ^ 2 - (-1 : ℝ) ^ 2) = 0 := by norm_num
    rw [hrad, not_le]
    have hne : Real.sqrt 2 * (3 / 5 : ℝ) + (-1 : ℝ) ≠ 0 := by
      intro h0
      have hsq : (Real.sqrt 2 * (3 / 5 : ℝ)) ^ 2 = 1 ^ 2 := by nlinarith
      rw [mul_pow, hsq2_sq] at hsq
      norm_num at hsq
    exact abs_pos.mpr hne
  · rw [hr1, hr2, p2Min_eq, not_le]
    have hrad : Real.sqrt ((1 : ℝ) ^ 2 - (3 / 5 : ℝ) ^ 2 - 3 * (0 : ℝ) ^ 2) = 4 / 5 := by
      rw [show (1 : ℝ) ^ 2 - (3 / 5 : ℝ) ^ 2 - 3 * (0 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hrad, lt_div_iff₀ hsq2_pos]
    have hsq : (7 / 5 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hsq2_sq]; norm_num
    nlinarith

/-! ### 2. Appendix B: Norm Equation, Solver, and Prime Splitting in `ℛ₃` (`main.tex:723-747`) -/

/-- Half-integer reformulation of the Eisenstein norm equation:
`|a + bω|² = N ↔ p² + 3 q² = N` where `p = a - b/2, q = b/2` (`main.tex:726-729`). -/
theorem eisenstein_norm_eq_halfInt (x : EisensteinInt) (N : ℕ) :
    x.norm = (N : ℤ) ↔
      ((x.re : ℝ) - (x.im : ℝ) / 2) ^ 2 + 3 * ((x.im : ℝ) / 2) ^ 2 = (N : ℝ) := by
  rw [eisenstein_norm_eq]
  have hcast : (x.re ^ 2 - x.re * x.im + x.im ^ 2 = (N : ℤ)) ↔
      ((x.re : ℝ) ^ 2 - (x.re : ℝ) * (x.im : ℝ) + (x.im : ℝ) ^ 2 = (N : ℝ)) := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  have halg : ((x.re : ℝ) - (x.im : ℝ) / 2) ^ 2 + 3 * ((x.im : ℝ) / 2) ^ 2 =
      (x.re : ℝ) ^ 2 - (x.re : ℝ) * (x.im : ℝ) + (x.im : ℝ) ^ 2 := by ring
  rw [halg]

/-- Discriminant nonnegativity `Δ = 4N - 12q² ≥ 0 ↔ q² ≤ N / 3` (`main.tex:731-733`). -/
theorem norm_eq_discriminant_nonneg {p q : ℝ} {N : ℕ} (h : p ^ 2 + 3 * q ^ 2 = (N : ℝ)) :
    0 ≤ 4 * (N : ℝ) - 12 * q ^ 2 ∧ q ^ 2 ≤ (N : ℝ) / 3 := by
  exact ⟨by nlinarith [sq_nonneg p], by nlinarith [sq_nonneg p]⟩

/-- Sharp half-integer bound for `q` in the norm equation `|x|² = N` (`main.tex:735`, repaired
for half-integers): `|q| ≤ (⌊2 √(N / 3)⌋) / 2`. -/
theorem norm_eq_q_sharp_bound {x : EisensteinInt} {N : ℕ} (h : x.norm = (N : ℤ)) :
    |(x.im : ℝ) / 2| ≤ (⌊2 * Real.sqrt ((N : ℝ) / 3)⌋ : ℝ) / 2 := by
  have hh := (eisenstein_norm_eq_halfInt x N).mp h
  have hq2 : ((x.im : ℝ) / 2) ^ 2 ≤ (N : ℝ) / 3 := (norm_eq_discriminant_nonneg hh).2
  have hsq : |(x.im : ℝ)| ≤ 2 * Real.sqrt ((N : ℝ) / 3) := by
    have h1 : |(x.im : ℝ) / 2| ≤ Real.sqrt ((N : ℝ) / 3) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hq2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have habs_int : ((|x.im| : ℤ) : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) / 3) := by
    rw [Int.cast_abs]; exact hsq
  have hfloor : |x.im| ≤ ⌊2 * Real.sqrt ((N : ℝ) / 3)⌋ :=
    Int.le_floor.mpr habs_int
  have hfloor_r : |(x.im : ℝ)| ≤ (⌊2 * Real.sqrt ((N : ℝ) / 3)⌋ : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hfloor
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Concrete counterexamples showing the floor bound `|q| ≤ ⌊√(N/3)⌋` on `main.tex:735` misses
valid half-integer solutions (both `N = 1, x = 1 + ω` with `q = 1/2 > 0` and
`N = 7, x = 2 + 3ω` with `q = 3/2 > 1`). -/
theorem norm_eq_q_floor_paper_counterexample :
    let x₁ : EisensteinInt := ⟨1, 1⟩
    let x₇ : EisensteinInt := ⟨2, 3⟩
    (x₁.norm = 1 ∧ ¬ (|(x₁.im : ℝ) / 2| ≤ (⌊Real.sqrt ((1 : ℝ) / 3)⌋ : ℝ))) ∧
    (x₇.norm = 7 ∧ ¬ (|(x₇.im : ℝ) / 2| ≤ (⌊Real.sqrt ((7 : ℝ) / 3)⌋ : ℝ))) := by
  intro x₁ x₇
  have h1 : x₁.norm = 1 := by rw [eisenstein_norm_eq]; norm_num [x₁]
  have h7 : x₇.norm = 7 := by rw [eisenstein_norm_eq]; norm_num [x₇]
  have hf1 : ⌊Real.sqrt ((1 : ℝ) / 3)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    constructor
    · simp only [Int.cast_zero]; exact Real.sqrt_nonneg _
    · have : Real.sqrt ((1 : ℝ) / 3) ^ 2 < (1 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg ((1 : ℝ) / 3)]
  have hf7 : ⌊Real.sqrt ((7 : ℝ) / 3)⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · have : (1 : ℝ) ^ 2 ≤ Real.sqrt ((7 : ℝ) / 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg ((7 : ℝ) / 3)]
    · have : Real.sqrt ((7 : ℝ) / 3) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg ((7 : ℝ) / 3)]
  refine ⟨⟨h1, ?_⟩, ⟨h7, ?_⟩⟩
  · rw [hf1]; simp [x₁]
  · rw [hf7]; simp [x₇]; norm_num

/-- Reconstruction of an Eisenstein integer `x = (p + q) + (2q) ω` from a half-integer solution
`(p, q)` of `p² + 3q² = N` (`main.tex:737`). -/
theorem norm_eq_reconstruct {p q : ℝ} {a b : ℤ} {N : ℕ}
    (ha : p + q = (a : ℝ)) (hb : 2 * q = (b : ℝ)) (h : p ^ 2 + 3 * q ^ 2 = (N : ℝ)) :
    (⟨a, b⟩ : EisensteinInt).norm = (N : ℤ) := by
  rw [eisenstein_norm_eq_halfInt]
  have hp : (a : ℝ) - (b : ℝ) / 2 = p := by linarith
  have hq : (b : ℝ) / 2 = q := by linarith
  dsimp only
  rw [hp, hq]
  exact h

/-- Symmetry of the norm equation under `q ↦ -q` (`star` on `ℛ₃`, `main.tex:737`). -/
theorem norm_eq_q_symmetry (x : EisensteinInt) :
    (star x).norm = x.norm ∧ ((star x).im : ℝ) / 2 = -((x.im : ℝ) / 2) := by
  refine ⟨?_, ?_⟩
  · rw [eisenstein_norm_eq, eisenstein_norm_eq]
    simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    ring
  · simp only [QuadraticAlgebra.im_star, Int.cast_neg]; ring

/-- Computable `O(√N)` exhaustive solver for the Eisenstein norm equation `|x|² = N`
(`app:norm-eq`, `main.tex:726-739`). -/
def solveNormEq (N : ℕ) : List EisensteinInt :=
  (List.range (Nat.sqrt (4 * N / 3) + 1)).flatMap fun m ↦
    let d := 4 * N - 3 * m * m
    let s := Nat.sqrt d
    if s * s = d then
      let bs : List ℤ := if m = 0 then [0] else [(m : ℤ), -(m : ℤ)]
      let ts : List ℤ := if s = 0 then [0] else [(s : ℤ), -(s : ℤ)]
      bs.flatMap fun b ↦
        ts.filterMap fun t ↦
          if (t + b) % 2 = 0 then some ⟨(t + b) / 2, b⟩ else none
    else []

/-- Soundness and completeness of the computable `O(√N)` norm-equation solver `solveNormEq`
(`main.tex:726-739`): `x ∈ solveNormEq N ↔ x.norm = N`. -/
theorem mem_solveNormEq_iff (N : ℕ) (x : EisensteinInt) :
    x ∈ solveNormEq N ↔ x.norm = (N : ℤ) := by
  unfold solveNormEq
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨m, hm, hbody⟩
    by_cases hsq : Nat.sqrt (4 * N - 3 * m * m) * Nat.sqrt (4 * N - 3 * m * m) = 4 * N - 3 * m * m
    · simp only [hsq, ↓reduceIte, List.mem_flatMap, List.mem_filterMap] at hbody
      rcases hbody with ⟨b, hb, t, ht, heven⟩
      by_cases hmod : (t + b) % 2 = 0
      · simp only [hmod, ↓reduceIte, Option.some.injEq] at heven
        have hm3 : 3 * m * m ≤ 4 * N := by
          have hmle : m ≤ Nat.sqrt (4 * N / 3) := Nat.lt_succ_iff.mp hm
          have hsqle : m * m ≤ 4 * N / 3 := Nat.le_sqrt.mp hmle
          have hmul : m * m * 3 ≤ 4 * N :=
            (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mp hsqle
          nlinarith
        have hb2 : b ^ 2 = (m : ℤ) ^ 2 := by
          by_cases hm0 : m = 0
          · simp only [hm0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
            rw [hb, hm0]; norm_num
          · simp only [hm0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl <;> ring
        have ht2 : t ^ 2 = (Nat.sqrt (4 * N - 3 * m * m) : ℤ) ^ 2 := by
          by_cases hs0 : Nat.sqrt (4 * N - 3 * m * m) = 0
          · simp only [hs0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
            rw [ht, hs0]; norm_num
          · simp only [hs0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> ring
        have hsum : t ^ 2 + 3 * b ^ 2 = 4 * (N : ℤ) := by
          rw [ht2, hb2]
          have hnat : Nat.sqrt (4 * N - 3 * m * m) * Nat.sqrt (4 * N - 3 * m * m) + 3 * m * m =
              4 * N := by omega
          have hz : ((Nat.sqrt (4 * N - 3 * m * m) * Nat.sqrt (4 * N - 3 * m * m) + 3 * m * m :
              ℕ) : ℤ) = (4 * N : ℕ) := by exact_mod_cast hnat
          push_cast at hz
          nlinarith
        set a : ℤ := (t + b) / 2
        have ht_eq : 2 * a - b = t := by omega
        subst heven
        rw [eisenstein_norm_eq]
        change a ^ 2 - a * b + b ^ 2 = (N : ℤ)
        have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
        rw [ht_eq, hsum] at h4
        omega
      · simp only [hmod, ↓reduceIte, reduceCtorEq] at heven
    · simp only [hsq, ↓reduceIte, List.not_mem_nil] at hbody
  · intro hx
    have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 4 * (N : ℤ) := by
      rw [eisenstein_norm_eq] at hx; nlinarith
    set m : ℕ := x.im.natAbs
    set t : ℤ := 2 * x.re - x.im
    set s : ℕ := t.natAbs
    have hm_sq : (m : ℤ) ^ 2 = x.im ^ 2 := Int.natAbs_sq x.im
    have hs_sq : (s : ℤ) ^ 2 = t ^ 2 := Int.natAbs_sq t
    have hnat : s * s + 3 * m * m = 4 * N := by
      have hz : ((s * s + 3 * m * m : ℕ) : ℤ) = (4 * N : ℕ) := by
        push_cast; nlinarith
      exact_mod_cast hz
    have hm_range : m < Nat.sqrt (4 * N / 3) + 1 := by
      rw [Nat.lt_succ_iff, Nat.le_sqrt, Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
      nlinarith
    have hd : 4 * N - 3 * m * m = s * s := by omega
    have hsqrt_d : Nat.sqrt (4 * N - 3 * m * m) = s := by
      rw [hd, Nat.sqrt_eq]
    refine ⟨m, hm_range, ?_⟩
    rw [hsqrt_d, hd]
    simp only [↓reduceIte, List.mem_flatMap, List.mem_filterMap]
    refine ⟨x.im, ?_, t, ?_, ?_⟩
    · split_ifs with hm0
      · simp [Int.natAbs_eq_zero.mp hm0]
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact Int.natAbs_eq x.im
    · split_ifs with hs0
      · simp [Int.natAbs_eq_zero.mp hs0]
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact Int.natAbs_eq t
    · have hmod : (t + x.im) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, Option.some.injEq]
      ext
      · dsimp only; omega
      · rfl

/-- Multiplicativity of the Eisenstein norm over finite products (`main.tex:743`). -/
theorem eisenstein_norm_finset_prod {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∏ i ∈ s, f i).norm = ∏ i ∈ s, (f i).norm :=
  map_prod QuadraticAlgebra.norm f s

/-- Ramified prime `3`: `(1 - ω).norm = 3` (`main.tex:744`). -/
theorem norm_one_sub_omegaEis : (1 - omegaEis).norm = 3 := by
  rw [eisenstein_norm_eq]
  simp [omegaEis_re, omegaEis_im]

/-- Helper: `b * star b = (b.norm : EisensteinInt)` in `ℛ₃`. -/
private lemma eisenstein_mul_star_eq_norm (b : EisensteinInt) :
    b * star b = (b.norm : EisensteinInt) := by
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      QuadraticAlgebra.re_intCast, Int.cast_id, eisenstein_norm_eq]; ring
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      QuadraticAlgebra.im_intCast]; ring

/-- Euclidean division in the Eisenstein integers `ℛ₃`: for all `a, b ∈ ℛ₃` with `b ≠ 0`,
there exist `q, r ∈ ℛ₃` with `a = b * q + r` and `r.norm < b.norm`. -/
theorem eisenstein_euclidean_div (a b : EisensteinInt) (hb : b ≠ 0) :
    ∃ q r : EisensteinInt, a = b * q + r ∧ r.norm < b.norm := by
  set n : ℤ := b.norm
  have hn_pos : 0 < n := by
    have hge := eisenstein_norm_nonneg b
    have hne : n ≠ 0 := fun h0 ↦ hb ((eisenstein_norm_eq_zero_iff b).mp h0)
    omega
  set w : EisensteinInt := a * star b
  set q₁ : ℤ := (2 * w.re + n) / (2 * n)
  set q₂ : ℤ := (2 * w.im + n) / (2 * n)
  set q : EisensteinInt := ⟨q₁, q₂⟩
  set r : EisensteinInt := a - b * q
  refine ⟨q, r, by ring, ?_⟩
  have h1_rem : 0 ≤ (2 * w.re + n) % (2 * n) ∧ (2 * w.re + n) % (2 * n) < 2 * n :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have h1_div : (2 * n) * q₁ + (2 * w.re + n) % (2 * n) = 2 * w.re + n :=
    Int.mul_ediv_add_emod (2 * w.re + n) (2 * n)
  have h2_rem : 0 ≤ (2 * w.im + n) % (2 * n) ∧ (2 * w.im + n) % (2 * n) < 2 * n :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have h2_div : (2 * n) * q₂ + (2 * w.im + n) % (2 * n) = 2 * w.im + n :=
    Int.mul_ediv_add_emod (2 * w.im + n) (2 * n)
  set r₁ : ℤ := w.re - n * q₁
  set r₂ : ℤ := w.im - n * q₂
  have hr1_sq : (2 * r₁) ^ 2 ≤ n ^ 2 := by nlinarith
  have hr2_sq : (2 * r₂) ^ 2 ≤ n ^ 2 := by nlinarith
  have hr_star : r * star b = ⟨r₁, r₂⟩ := by
    have hmul : r * star b = w - (n : EisensteinInt) * q := by
      calc r * star b = a * star b - b * q * star b := by simp [r, sub_mul]
        _ = w - (b * star b) * q := by ring
        _ = w - (n : EisensteinInt) * q := by rw [eisenstein_mul_star_eq_norm]
    rw [hmul]
    ext <;> simp [r₁, r₂, q]
  have hnorm_mul : r.norm * n = r₁ ^ 2 - r₁ * r₂ + r₂ ^ 2 := by
    have h1 : (r * star b).norm = r.norm * (star b).norm := map_mul QuadraticAlgebra.norm r (star b)
    rw [(norm_eq_q_symmetry b).1, hr_star, eisenstein_norm_eq] at h1
    exact h1.symm
  have hstrict : 4 * (r₁ ^ 2 - r₁ * r₂ + r₂ ^ 2) < 4 * n ^ 2 := by
    have hle : 2 * (3 * n ^ 2 - ((2 * r₁) ^ 2 - (2 * r₁) * (2 * r₂) + (2 * r₂) ^ 2)) =
        3 * (n ^ 2 - (2 * r₁) ^ 2) + 3 * (n ^ 2 - (2 * r₂) ^ 2) + (2 * r₁ + 2 * r₂) ^ 2 := by
      ring
    nlinarith [sq_nonneg (2 * r₁ + 2 * r₂)]
  nlinarith

/-- Bézout / principal-ideal generator for any two Eisenstein integers not both zero. -/
private lemma eisenstein_bezout (u v : EisensteinInt) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ g x₀ y₀ : EisensteinInt, g ≠ 0 ∧ g = u * x₀ + v * y₀ ∧ g ∣ u ∧ g ∣ v := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ x y : EisensteinInt, u * x + v * y ≠ 0 ∧ (u * x + v * y).norm.toNat = k
  have hne : ∃ k, P k := by
    rcases huv with hu | hv
    · refine ⟨u.norm.toNat, 1, 0, ?_, ?_⟩ <;> simp [hu]
    · refine ⟨v.norm.toNat, 0, 1, ?_, ?_⟩ <;> simp [hv]
  set k := Nat.find hne
  obtain ⟨x₀, y₀, hg_ne, hg_norm⟩ := Nat.find_spec hne
  set g : EisensteinInt := u * x₀ + v * y₀
  have hdvd_comb : ∀ x y : EisensteinInt, g ∣ u * x + v * y := by
    intro x y
    obtain ⟨q, r, hqr, hlt⟩ := eisenstein_euclidean_div (u * x + v * y) g hg_ne
    by_cases hr : r = 0
    · exact ⟨q, by rw [hqr, hr, add_zero]⟩
    · exfalso
      have hr_comb : r = u * (x - x₀ * q) + v * (y - y₀ * q) := by
        calc r = (u * x + v * y) - g * q := by linear_combination -hqr
          _ = u * (x - x₀ * q) + v * (y - y₀ * q) := by simp only [g]; ring
      have hr_nn : 0 ≤ r.norm := eisenstein_norm_nonneg r
      have hg_nn : 0 ≤ g.norm := eisenstein_norm_nonneg g
      have hnat_lt : r.norm.toNat < k := by
        have hk_eq : k = g.norm.toNat := hg_norm.symm
        omega
      exact Nat.find_min hne hnat_lt ⟨x - x₀ * q, y - y₀ * q, by rw [← hr_comb]; exact hr,
        by rw [← hr_comb]⟩
  refine ⟨g, x₀, y₀, hg_ne, rfl, ?_, ?_⟩
  · simpa using hdvd_comb 1 0
  · simpa using hdvd_comb 0 1

/-- Inert primes `p ≡ 2 (mod 3)` (`main.tex:744`): every rational prime `p ≡ 2 (mod 3)` has no
Eisenstein element of norm `p` and remains prime in `ℛ₃`. -/
theorem prime_eisenstein_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) :
    (¬ ∃ x : EisensteinInt, x.norm = (p : ℤ)) ∧ Prime (p : EisensteinInt) := by
  have hno : ¬ ∃ x : EisensteinInt, x.norm = (p : ℤ) := by
    rintro ⟨x, hx⟩
    have hm := eisenstein_norm_mod_three x
    omega
  refine ⟨hno, ?_⟩
  have hp_ne : (p : EisensteinInt) ≠ 0 := by
    intro h0
    have hre := congrArg QuadraticAlgebra.re h0
    simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero] at hre
    have : p = 0 := by exact_mod_cast hre
    exact hp.ne_zero this
  have hp_norm : (p : EisensteinInt).norm = (p : ℤ) ^ 2 := by
    rw [eisenstein_norm_eq]; simp
  have hp_not_unit : ¬ IsUnit (p : EisensteinInt) := by
    rintro ⟨u, hu⟩
    have h1 : ((u : EisensteinInt) * (u⁻¹ : EisensteinIntˣ)).norm = 1 := by simp
    rw [map_mul, hu, hp_norm] at h1
    have hp2 : (p : ℤ) ^ 2 ≥ 4 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      nlinarith
    have hnn : 0 ≤ ((u⁻¹ : EisensteinIntˣ) : EisensteinInt).norm := eisenstein_norm_nonneg _
    have hcases : ((u⁻¹ : EisensteinIntˣ) : EisensteinInt).norm = 0 ∨
        1 ≤ ((u⁻¹ : EisensteinIntˣ) : EisensteinInt).norm := by omega
    rcases hcases with h0 | h1' <;> nlinarith
  refine ⟨hp_ne, hp_not_unit, fun a b hdvd ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hna, hnb⟩
  obtain ⟨g, x₀, y₀, hg_ne, hg_eq, hgp, hga⟩ :=
    eisenstein_bezout (p : EisensteinInt) a (Or.inl hp_ne)
  obtain ⟨c, hc⟩ := hgp
  have hnorm_prod : g.norm * c.norm = (p : ℤ) ^ 2 := by
    rw [← map_mul, ← hc, hp_norm]
  have hg_pos : 0 < g.norm := by
    have hge := eisenstein_norm_nonneg g
    have hne : g.norm ≠ 0 := fun h0 ↦ hg_ne ((eisenstein_norm_eq_zero_iff g).mp h0)
    omega
  have hc_pos : 0 < c.norm := by
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by
      have : (0 : ℤ) < p := by exact_mod_cast hp.pos
      positivity
    nlinarith [eisenstein_norm_nonneg c]
  have hgnat_dvd : g.norm.toNat ∣ p ^ 2 := by
    refine ⟨c.norm.toNat, ?_⟩
    have : ((g.norm.toNat * c.norm.toNat : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg (le_of_lt hg_pos), Int.toNat_of_nonneg (le_of_lt hc_pos), hnorm_prod]
    exact_mod_cast this.symm
  rw [Nat.dvd_prime_pow hp] at hgnat_dvd
  rcases hgnat_dvd with ⟨k, hk, hgk⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- `g.norm = 1`, so `g` is a unit, giving `1 = p x + a y`, hence `p ∣ b`!
    simp only [pow_zero] at hgk
    have hg1 : g.norm = 1 := by omega
    have hunit_mul : g * star g = 1 := by
      rw [eisenstein_mul_star_eq_norm, hg1]; norm_cast
    rcases hdvd with ⟨d, hd⟩
    apply hnb
    refine ⟨x₀ * star g * b + d * y₀ * star g, ?_⟩
    calc b = 1 * b := (one_mul b).symm
      _ = (g * star g) * b := by rw [hunit_mul]
      _ = (p : EisensteinInt) * x₀ * star g * b + (a * b) * y₀ * star g := by
          rw [hg_eq]; ring
      _ = (p : EisensteinInt) * x₀ * star g * b +
          ((p : EisensteinInt) * d) * y₀ * star g := by rw [hd]
      _ = (p : EisensteinInt) * (x₀ * star g * b + d * y₀ * star g) := by ring
  · -- `g.norm = p`, impossible by `hno`.
    exact hno ⟨g, by simp at hgk; omega⟩
  · -- `g.norm = p²`, so `c.norm = 1`, `c` is a unit, hence `p ∣ g ∣ a`, contradicting `hna`.
    have hg_p2 : g.norm = (p : ℤ) ^ 2 := by
      have : (g.norm.toNat : ℤ) = (p : ℤ) ^ 2 := by exact_mod_cast hgk
      omega
    have hc1 : c.norm = 1 := by nlinarith
    have hc_unit : c * star c = 1 := by
      rw [eisenstein_mul_star_eq_norm, hc1]; norm_cast
    rcases hga with ⟨e, he⟩
    apply hna
    refine ⟨star c * e, ?_⟩
    calc a = g * e := he
      _ = g * (c * star c) * e := by rw [hc_unit, mul_one]
      _ = (g * c) * (star c * e) := by ring
      _ = (p : EisensteinInt) * (star c * e) := by rw [← hc]

/-- Splitting primes `p ≡ 1 (mod 3)` (`main.tex:744`): every rational prime `p ≡ 1 (mod 3)` is
the norm of an Eisenstein integer `η ∈ ℛ₃`. -/
theorem exists_eisenstein_norm_eq_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ η : EisensteinInt, η.norm = (p : ℤ) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdvd3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd3
  have hu3 : (u : ZMod p) ^ 3 = 1 := by
    have h1 := pow_orderOf_eq_one u
    rw [hu] at h1
    have h2 := congrArg Units.val h1
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h2
  have hu_ne1 : (u : ZMod p) ≠ 1 := by
    intro h1
    have : u = 1 := Units.ext h1
    rw [this, orderOf_one] at hu
    omega
  set t : ℤ := ((u : ZMod p).val : ℤ)
  have ht_cast : (t : ZMod p) = (u : ZMod p) := by
    simp only [t, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hp_dvd_prod : (p : ℤ) ∣ (t - 1) * (t ^ 2 + t + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ht_cast]
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) =
        (u : ZMod p) ^ 3 - 1 := by ring
    rw [hfac, hu3, sub_self]
  have hp_not_dvd_sub : ¬ (p : ℤ) ∣ (t - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ht_cast, sub_eq_zero]
    exact hu_ne1
  have hp_dvd : (p : ℤ) ∣ t ^ 2 + t + 1 := by
    have hnat : p ∣ (t - 1).natAbs * (t ^ 2 + t + 1).natAbs := by
      rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hp_dvd_prod
    rcases hp.dvd_mul.mp hnat with h1 | h2
    · exact absurd (Int.natCast_dvd.mpr h1) hp_not_dvd_sub
    · exact Int.natCast_dvd.mpr h2
  -- Take the Bézout generator `g` of the ideal `(p, t - ω) ⊆ ℛ₃`.
  set α : EisensteinInt := ⟨t, -1⟩
  have hα_norm : α.norm = t ^ 2 + t + 1 := by
    rw [eisenstein_norm_eq]; dsimp only [α]; ring
  have hp_ne : (p : EisensteinInt) ≠ 0 := by
    intro h0
    have hre := congrArg QuadraticAlgebra.re h0
    simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero] at hre
    exact hp.ne_zero (by exact_mod_cast hre)
  obtain ⟨g, x₀, y₀, hg_ne, hg_eq, hgp, hgα⟩ :=
    eisenstein_bezout (p : EisensteinInt) α (Or.inl hp_ne)
  obtain ⟨c, hc⟩ := hgp
  have hp_norm : (p : EisensteinInt).norm = (p : ℤ) ^ 2 := by
    rw [eisenstein_norm_eq]; simp
  have hnorm_prod : g.norm * c.norm = (p : ℤ) ^ 2 := by
    rw [← map_mul, ← hc, hp_norm]
  have hg_pos : 0 < g.norm := by
    have hge := eisenstein_norm_nonneg g
    have hne : g.norm ≠ 0 := fun h0 ↦ hg_ne ((eisenstein_norm_eq_zero_iff g).mp h0)
    omega
  have hc_pos : 0 < c.norm := by
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by
      have : (0 : ℤ) < p := by exact_mod_cast hp.pos
      positivity
    nlinarith [eisenstein_norm_nonneg c]
  have hgnat_dvd : g.norm.toNat ∣ p ^ 2 := by
    refine ⟨c.norm.toNat, ?_⟩
    have : ((g.norm.toNat * c.norm.toNat : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg (le_of_lt hg_pos), Int.toNat_of_nonneg (le_of_lt hc_pos), hnorm_prod]
    exact_mod_cast this.symm
  rw [Nat.dvd_prime_pow hp] at hgnat_dvd
  rcases hgnat_dvd with ⟨k, hk, hgk⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- `g.norm = 1` is impossible because `p` would divide `star α` (which has `im = 1`).
    exfalso
    simp only [pow_zero] at hgk
    have hg1 : g.norm = 1 := by omega
    have hunit : g * star g = 1 := by
      rw [eisenstein_mul_star_eq_norm, hg1]; norm_cast
    rcases hp_dvd with ⟨m, hm⟩
    let w : EisensteinInt := x₀ * star g * star α + (m : EisensteinInt) * y₀ * star g
    have hstarα : star α = (p : EisensteinInt) * w := by
      have hα_prod : α * star α = (p : EisensteinInt) * (m : EisensteinInt) := by
        rw [eisenstein_mul_star_eq_norm, hα_norm, hm]; push_cast; rfl
      calc star α = 1 * star α := (one_mul _).symm
        _ = (g * star g) * star α := by rw [hunit]
        _ = (p : EisensteinInt) * x₀ * star g * star α + (α * star α) * y₀ * star g := by
            rw [hg_eq]; ring
        _ = (p : EisensteinInt) * x₀ * star g * star α +
            ((p : EisensteinInt) * (m : EisensteinInt)) * y₀ * star g := by rw [hα_prod]
        _ = (p : EisensteinInt) * w := by simp only [w]; ring
    have him := congrArg QuadraticAlgebra.im hstarα
    rw [QuadraticAlgebra.im_mul] at him
    simp only [QuadraticAlgebra.im_star, QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero, α] at him
    have hdvd1 : (p : ℤ) ∣ 1 := ⟨w.im, by linarith⟩
    have : p ∣ 1 := by exact_mod_cast hdvd1
    exact hp.not_dvd_one this
  · -- `g.norm = p`!
    refine ⟨g, ?_⟩
    simp only [pow_one] at hgk
    omega
  · -- `g.norm = p²` is impossible because `p` would divide `α` (which has `im = -1`).
    exfalso
    have hg_p2 : g.norm = (p : ℤ) ^ 2 := by
      have : (g.norm.toNat : ℤ) = (p : ℤ) ^ 2 := by exact_mod_cast hgk
      omega
    have hc1 : c.norm = 1 := by nlinarith
    have hc_unit : c * star c = 1 := by
      rw [eisenstein_mul_star_eq_norm, hc1]; norm_cast
    rcases hgα with ⟨e, he⟩
    let w : EisensteinInt := star c * e
    have hpα : α = (p : EisensteinInt) * w := by
      calc α = g * e := he
        _ = g * (c * star c) * e := by rw [hc_unit, mul_one]
        _ = (g * c) * w := by simp only [w]; ring
        _ = (p : EisensteinInt) * w := by rw [← hc]
    have him := congrArg QuadraticAlgebra.im hpα
    rw [QuadraticAlgebra.im_mul] at him
    simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, zero_mul, mul_zero,
      add_zero, α] at him
    have hdvd1 : (p : ℤ) ∣ 1 := ⟨-w.im, by linarith⟩
    have : p ∣ 1 := by exact_mod_cast hdvd1
    exact hp.not_dvd_one this

/-- **Complete Characterization of Eisenstein Norms (`app:norm-eq`, `main.tex:741-746`)**:
a positive natural number `N` is the norm of an Eisenstein integer `x ∈ ℛ₃` if and only if every
rational prime `p ≡ 2 (mod 3)` divides `N` with even multiplicity. -/
theorem exists_eisenstein_norm_eq_iff {N : ℕ} (hN : N ≠ 0) :
    (∃ x : EisensteinInt, x.norm = (N : ℤ)) ↔
      ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (N.factorization p) := by
  constructor
  · -- Forward direction: strong induction on `N`.
    intro ⟨x, hx⟩ p hp hmod
    induction N using Nat.strongRecOn generalizing x with
    | ind n ih =>
      by_cases hp_dvd : p ∣ n
      · have hprime := (prime_eisenstein_of_mod_three_eq_two hp hmod).2
        have hdvd_prod : (p : EisensteinInt) ∣ x * star x := by
          rcases hp_dvd with ⟨k, hk⟩
          refine ⟨(k : EisensteinInt), ?_⟩
          rw [eisenstein_mul_star_eq_norm, hx, hk]
          push_cast; rfl
        have hp_dvd_x : (p : EisensteinInt) ∣ x := by
          rcases hprime.dvd_or_dvd hdvd_prod with h1 | h2
          · exact h1
          · rcases h2 with ⟨y, hy⟩
            refine ⟨star y, ?_⟩
            have := congrArg star hy
            simp only [star_star, star_mul', star_natCast] at this
            exact this
        rcases hp_dvd_x with ⟨y, rfl⟩
        have hnorm_y : (p : ℤ) ^ 2 * y.norm = (n : ℤ) := by
          rw [map_mul, show (p : EisensteinInt).norm = (p : ℤ) ^ 2 by rw [eisenstein_norm_eq]; simp]
            at hx
          exact hx
        have hy_nn : 0 ≤ y.norm := eisenstein_norm_nonneg y
        set m : ℕ := y.norm.toNat
        have hm_z : (m : ℤ) = y.norm := Int.toNat_of_nonneg hy_nn
        have hn_eq : n = p * p * m := by
          have : (n : ℤ) = ((p * p * m : ℕ) : ℤ) := by
            push_cast; rw [hm_z]; linear_combination -hnorm_y
          exact_mod_cast this
        have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hn_eq; exact hN hn_eq
        have hm_lt : m < n := by
          have hp2 : 4 ≤ p * p := by nlinarith [hp.two_le]
          have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
          nlinarith
        have hrec : Even (m.factorization p) := ih m hm_lt hm_ne y hm_z.symm
        have hfac : n.factorization p = m.factorization p + 2 := by
          rw [hn_eq, Nat.factorization_mul (mul_ne_zero hp.ne_zero hp.ne_zero) hm_ne,
            Nat.factorization_mul hp.ne_zero hp.ne_zero]
          simp [hp.factorization_self]
          omega
        rw [hfac]
        exact hrec.add ⟨1, rfl⟩
      · rw [Nat.factorization_eq_zero_of_not_dvd hp_dvd]
        exact ⟨0, rfl⟩
  · -- Backward direction: strong induction on `N`.
    intro heven
    induction N using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn1 : n = 1
      · subst hn1; exact ⟨1, by rw [eisenstein_norm_eq]; simp⟩
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        have hmod3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
        rcases hmod3 with h0 | h1 | h2
        · -- `p = 3`
          have hp3 : p = 3 := by
            have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
            exact (hp.eq_one_or_self_of_dvd 3 h3p).resolve_left (by norm_num) |>.symm
          subst hp3
          rcases hpn with ⟨m, rfl⟩
          have hm_ne : m ≠ 0 := fun h0 ↦ hN (by simp [h0])
          have hm_lt : m < 3 * m := by omega
          have hm_even : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (m.factorization q) := by
            intro q hq hqm
            have hq3 : ¬ q ∣ 3 := by
              rw [Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)]; omega
            have h := heven q hq hqm
            rw [Nat.factorization_mul (by norm_num) hm_ne] at h
            simpa [Nat.factorization_eq_zero_of_not_dvd hq3] using h
          obtain ⟨y, hy⟩ := ih m hm_lt hm_ne hm_even
          refine ⟨(1 - omegaEis) * y, ?_⟩
          rw [map_mul, norm_one_sub_omegaEis, hy]
          push_cast; ring
        · -- `p ≡ 1 (mod 3)`
          obtain ⟨η, hη⟩ := exists_eisenstein_norm_eq_of_mod_three_eq_one hp h1
          rcases hpn with ⟨m, rfl⟩
          have hm_ne : m ≠ 0 := fun h0 ↦ hN (by simp [h0])
          have hm_lt : m < p * m := by nlinarith [hp.two_le, Nat.pos_of_ne_zero hm_ne]
          have hm_even : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (m.factorization q) := by
            intro q hq hqm
            have hqp : ¬ q ∣ p := by
              rw [Nat.prime_dvd_prime_iff_eq hq hp]; omega
            have h := heven q hq hqm
            rw [Nat.factorization_mul hp.ne_zero hm_ne] at h
            simpa [Nat.factorization_eq_zero_of_not_dvd hqp] using h
          obtain ⟨y, hy⟩ := ih m hm_lt hm_ne hm_even
          refine ⟨η * y, ?_⟩
          rw [map_mul, hη, hy]
          push_cast; ring
        · -- `p ≡ 2 (mod 3)`: multiplicity is positive and even, so `p² ∣ n`.
          have hpos : 0 < n.factorization p := hp.factorization_pos_of_dvd hN hpn
          have hev := heven p hp h2
          rcases hev with ⟨k, hk⟩
          have hge2 : 2 ≤ n.factorization p := by omega
          have hp2_dvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hN).mpr hge2
          rcases hp2_dvd with ⟨m, rfl⟩
          have hm_ne : m ≠ 0 := fun h0 ↦ hN (by simp [h0])
          have hm_lt : m < p ^ 2 * m := by
            have hp2_gt1 : 1 < p ^ 2 := by nlinarith [hp.two_le]
            nlinarith [Nat.pos_of_ne_zero hm_ne]
          have hm_even : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (m.factorization q) := by
            intro q hq hqm
            have h := heven q hq hqm
            rw [Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm_ne] at h
            by_cases hqp : q = p
            · subst hqp
              simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow,
                Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at h
              rcases h with ⟨r, hr⟩
              exact ⟨r - 1, by omega⟩
            · have hndvd : ¬ q ∣ p := by rw [Nat.prime_dvd_prime_iff_eq hq hp]; exact hqp
              simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow,
                Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero, zero_add] at h
              exact h
          obtain ⟨y, hy⟩ := ih m hm_lt hm_ne hm_even
          refine ⟨(p : EisensteinInt) * y, ?_⟩
          rw [map_mul, show (p : EisensteinInt).norm = (p : ℤ) ^ 2 by rw [eisenstein_norm_eq]; simp,
            hy]
          push_cast; ring

/-! ### 3. Appendix C: Upper Bound on `|v₃|` (`main.tex:748-763`) -/

/-- Lower norm bound on points in the 4D hyperspherical cap (`main.tex:751`): for any unit vector
`u ∈ ℝ⁴`, `0 ≤ r₁(f, ε)`, and `y ∈ 𝒟(u, f, ε)`, `r₁(f, ε)² ≤ ‖y‖²`. -/
theorem sq_norm_ge_r1_sq_of_mem_searchCap4D {u : EuclideanSpace ℝ (Fin 4)}
    (hu : ∑ i : Fin 4, (u i) ^ 2 = 1) {f : ℕ} {ε : ℝ}
    (hr1 : 0 ≤ radiusR1 f ε) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ searchCap4D u f ε) :
    radiusR1 f ε ^ 2 ≤ ∑ i : Fin 4, (y i) ^ 2 := by
  have hlin := (mem_searchCap4D_iff.mp hy).1
  rw [Fin.sum_univ_four] at hu hlin ⊢
  have hcs : (u 0 * y 0 + u 1 * y 1 + u 2 * y 2 + u 3 * y 3) ^ 2 ≤
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
    have hdiff : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) *
          (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) -
        (u 0 * y 0 + u 1 * y 1 + u 2 * y 2 + u 3 * y 3) ^ 2 =
        (u 0 * y 1 - u 1 * y 0) ^ 2 + (u 0 * y 2 - u 2 * y 0) ^ 2 +
        (u 0 * y 3 - u 3 * y 0) ^ 2 + (u 1 * y 2 - u 2 * y 1) ^ 2 +
        (u 1 * y 3 - u 3 * y 1) ^ 2 + (u 2 * y 3 - u 3 * y 2) ^ 2 := by ring
    nlinarith [sq_nonneg (u 0 * y 1 - u 1 * y 0), sq_nonneg (u 0 * y 2 - u 2 * y 0),
      sq_nonneg (u 0 * y 3 - u 3 * y 0), sq_nonneg (u 1 * y 2 - u 2 * y 1),
      sq_nonneg (u 1 * y 3 - u 3 * y 1), sq_nonneg (u 2 * y 3 - u 3 * y 2)]
  rw [hu, one_mul] at hcs
  nlinarith

/-- Lower bound `|v₁|² + |v₂|² ≥ 3^{-(f mod 2)} r₁(f, ε)²` (`main.tex:757`). -/
theorem v1_v2_norm_ge {θ ε : ℝ} {f : ℕ} {v₁ v₂ : EisensteinInt}
    (hr1 : 0 ≤ radiusR1 f ε)
    (hy : eisPairToR4 (gammaFactor f * v₁) (gammaFactor f * v₂) ∈
      searchCap4D (householderTargetVecR4 θ) f ε) :
    (3 : ℝ) ^ (-(modTwo f : ℤ)) * radiusR1 f ε ^ 2 ≤
      ‖eisToComplex v₁‖ ^ 2 + ‖eisToComplex v₂‖ ^ 2 := by
  have h1 := sq_norm_ge_r1_sq_of_mem_searchCap4D (householderTargetVecR4_unit θ) hr1 hy
  rw [eisPairToR4_norm_sq, norm_gammaFactor_mul_sq, norm_gammaFactor_mul_sq, ← mul_add] at h1
  have hpos : (0 : ℝ) < (3 : ℝ) ^ modTwo f := by positivity
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_le_iff₀ hpos, mul_comm]
  exact h1

/-- Real-power identity `3^{2 ⌈f/2⌉ - (f mod 2)} = 3^f` (`main.tex:759`). -/
theorem pow_three_two_mul_ceilHalf_sub_modTwo (f : ℕ) :
    (3 : ℝ) ^ (2 * ceilHalf f - modTwo f) = (3 : ℝ) ^ f := by
  rw [two_mul_ceilHalf_sub_modTwo]

/-- **Appendix C Main Bound on `|v₃|` (`app:v3--normbound`, `main.tex:761`)**: for `0 ≤ ε ≤ √2`,
any unit Eisenstein vector `(v₁, v₂, v₃) / χ^f` whose transformed pair lies in
`𝒟(u(θ), f, ε)` satisfies `|v₃| ≤ 3^{f/2} ε √(1 - ε²/4)`. -/
theorem v3_norm_le {θ ε : ℝ} {f : ℕ} {v₁ v₂ v₃ : EisensteinInt}
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ Real.sqrt 2)
    (hy : eisPairToR4 (gammaFactor f * v₁) (gammaFactor f * v₂) ∈
      searchCap4D (householderTargetVecR4 θ) f ε)
    (hv3 : IsUnitEisensteinVec f v₁ v₂ v₃) :
    ‖eisToComplex v₃‖ ≤ (3 : ℝ) ^ ((f : ℝ) / 2) * ε * Real.sqrt (1 - ε ^ 2 / 4) := by
  have hr1 : 0 ≤ radiusR1 f ε := by
    rw [radiusR1_eq, eta_eq]
    have h1 : 0 ≤ 1 - ε ^ 2 / 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact mul_nonneg (by positivity) h1
  have h12 := v1_v2_norm_ge hr1 hy
  have hsum :
      ‖eisToComplex v₁‖ ^ 2 + ‖eisToComplex v₂‖ ^ 2 + ‖eisToComplex v₃‖ ^ 2 = (3 : ℝ) ^ f := by
    rw [norm_eisToComplex_sq, norm_eisToComplex_sq, norm_eisToComplex_sq]
    have h := congrArg (fun z : ℤ ↦ (z : ℝ)) ((isUnitEisensteinVec_iff f v₁ v₂ v₃).mp hv3)
    push_cast at h
    exact h
  have hcoeff : (3 : ℝ) ^ (-(modTwo f : ℤ)) * radiusR1 f ε ^ 2 = (3 : ℝ) ^ f * eta ε ^ 2 := by
    rw [radiusR1_eq, mul_pow, ← pow_mul, mul_comm (ceilHalf f) 2, ← mul_assoc,
      zpow_neg, zpow_natCast, inv_mul_eq_div]
    have hsplit : (3 : ℝ) ^ (2 * ceilHalf f) = (3 : ℝ) ^ f * (3 : ℝ) ^ modTwo f := by
      rw [two_mul_ceilHalf_eq, pow_add]
    rw [hsplit, mul_div_cancel_right₀ _ (by positivity)]
  rw [hcoeff] at h12
  have hv3_sq : ‖eisToComplex v₃‖ ^ 2 ≤ (3 : ℝ) ^ f * (ε ^ 2 * (1 - ε ^ 2 / 4)) := by
    have heta : 1 - eta ε ^ 2 = ε ^ 2 * (1 - ε ^ 2 / 4) := by rw [eta_eq]; ring
    have : ‖eisToComplex v₃‖ ^ 2 ≤ (3 : ℝ) ^ f * (1 - eta ε ^ 2) := by linarith
    rwa [heta] at this
  have hrad_nn : 0 ≤ 1 - ε ^ 2 / 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hrhs_nn : 0 ≤ (3 : ℝ) ^ ((f : ℝ) / 2) * ε * Real.sqrt (1 - ε ^ 2 / 4) := by positivity
  have hrhs_sq : ((3 : ℝ) ^ ((f : ℝ) / 2) * ε * Real.sqrt (1 - ε ^ 2 / 4)) ^ 2 =
      (3 : ℝ) ^ f * (ε ^ 2 * (1 - ε ^ 2 / 4)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn, ← Real.rpow_natCast ((3 : ℝ) ^ ((f : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num)]
    have hexp : (f : ℝ) / 2 * (2 : ℕ) = (f : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    ring
  nlinarith [norm_nonneg (eisToComplex v₃)]

/-! ### 4. Unconditional Non-Degenerate Joint Witnesses -/

/-- Non-degenerate witness for `unitaryEisensteinLoc`, `cliffordRGroup_eq_unitaryEisensteinLoc`,
`sde_eq_of_mem_unitaryEisensteinLoc`, and `exact_synthesis_decomposition`: the non-Clifford gate
`U = H R Hᴴ` lies in `(C + R)₃ = U(3, ℛ_{3,χ})`, is non-diagonal, and has `sde(U) = 2 > 0`. -/
theorem nonvacuous_unitaryEisensteinLoc_sde_two :
    let U : Matrix.unitaryGroup (Fin 3) ℂ := qutritHUnitary * qutritRUnitary * qutritHUnitary⁻¹
    U ∈ cliffordRGroup ∧ U ∈ unitaryEisensteinLoc ∧ U.1 0 1 ≠ 0 ∧ matSde U.1 = 2 := by
  intro U
  have hH_mem : qutritHUnitary ∈ cliffordRGroup := by
    rw [cliffordRGroup_eq_closure]; exact Subgroup.subset_closure (by simp)
  have hR_mem : qutritRUnitary ∈ cliffordRGroup := by
    rw [cliffordRGroup_eq_closure]; exact Subgroup.subset_closure (by simp)
  have hU_cliff : U ∈ cliffordRGroup :=
    mul_mem (mul_mem hH_mem hR_mem) (inv_mem hH_mem)
  have hU_loc : U ∈ unitaryEisensteinLoc :=
    cliffordRGroup_le_unitaryEisensteinLoc hU_cliff
  have hHinv : (qutritHUnitary⁻¹ : Matrix.unitaryGroup (Fin 3) ℂ).1 = qutritHᴴ := by
    simp [Matrix.star_eq_conjTranspose]
  -- Compute `U 0 0 = 1/3 = -1 / χ²` and `U 0 1 = -2/3 * ω` directly.
  have hU00 : U.1 0 0 = (1 : ℂ) / 3 := by
    simp only [U, Submonoid.coe_mul, hHinv, qutritHUnitary_coe, qutritRUnitary_coe,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, qutritH_apply,
      qutritR_apply, star_div₀, star_pow, star_omegaC, star_chiC]
    have hne : chiC ≠ 0 := chiC_ne_zero
    have hsq : chiC ^ 2 = -3 := chiC_sq
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul, pow_zero, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_neg, neg_mul, add_zero, zero_add]
    field_simp [hne]
    linear_combination -hsq
  have hU01 : U.1 0 1 = -2 / 3 * omegaC := by
    simp only [U, Submonoid.coe_mul, hHinv, qutritHUnitary_coe, qutritRUnitary_coe,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, qutritH_apply,
      qutritR_apply, star_div₀, star_pow, star_omegaC, star_chiC]
    have hne : chiC ≠ 0 := chiC_ne_zero
    have hsq : chiC ^ 2 = -3 := chiC_sq
    have hw := omegaC_sq_add_omegaC_add_one
    have hw4 : omegaC ^ 4 = omegaC := by rw [omegaC_pow_mod_three]; simp
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul, pow_zero, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_neg, neg_mul, add_zero, zero_add]
    field_simp [hne]
    ring_nf
    rw [hw4]
    linear_combination (2 * omegaC) * hsq - 3 * hw
  have h01_ne : U.1 0 1 ≠ 0 := by
    rw [hU01]
    have hw_ne : omegaC ≠ 0 := by
      intro h0
      have := omegaC_cube
      rw [h0] at this
      norm_num at this
    exact mul_ne_zero (by norm_num) hw_ne
  have hsde : matSde U.1 = 2 := by
    rw [matSde_eq, hU00]
    have h13 : (1 : ℂ) / 3 = eisToComplex (-1 : EisensteinInt) / chiC ^ 2 := by
      rw [map_neg, map_one, chiC_sq]; ring
    rw [h13]
    have hnotdvd : ¬ chiEis ∣ (-1 : EisensteinInt) := by
      rw [chiEis_dvd_iff]
      simp
    exact sde_div_chiC_pow_eq hnotdvd
  exact ⟨hU_cliff, hU_loc, h01_ne, hsde⟩

/-- Non-degenerate interior witness for Horn's theorem (`exists_unitaryGroup_diag_iff`):
`(1/2, 1/2, 1/2)` strictly satisfies all four Horn inequalities and occurs as the diagonal of a
genuine non-diagonal unitary matrix `U ∈ U(3)`. -/
theorem nonvacuous_hornCondition3_interior :
    let d : Fin 3 → ℂ := fun _ ↦ (1 / 2 : ℂ)
    HornCondition3 d ∧
    ∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
      (∀ i : Fin 3, U i i = d i) ∧ ∃ j : Fin 3, j ≠ 0 ∧ U 0 j ≠ 0 := by
  intro d
  have hnorm : ∀ i : Fin 3, ‖d i‖ = 1 / 2 := fun _ ↦ by
    simp only [d, norm_div, norm_one, Complex.norm_ofNat]
  have hH : HornCondition3 d := by
    rw [hornCondition3_iff]
    simp only [hnorm]
    refine ⟨fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨U, hU, hdiag⟩ := (exists_unitaryGroup_diag_iff d).mpr hH
  refine ⟨hH, U, hU, hdiag, ?_⟩
  by_contra hno
  push Not at hno
  have h01 : U 0 1 = 0 := hno 1 (by decide)
  have h02 : U 0 2 = 0 := hno 2 (by decide)
  have hrow := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M 0 0).re)
    (Matrix.mem_unitaryGroup_iff.mp hU)
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum, Fin.sum_univ_three] at hrow
  simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.conjTranspose_apply, h01, h02,
    star_zero, mul_zero, hdiag 0, d] at hrow
  norm_num [Complex.star_def] at hrow

/-- Non-degenerate joint witness for Algorithm 2 (`householder_search_sound`) and Appendix C
(`v3_norm_le`): at `f = 2, θ = 0, ε = 1`, the unit Eisenstein vector `(-2, 2, 1) / χ²` satisfies
`IsUnitEisensteinVec 2 (-2) 2 1` and
`eisPairToR4 (Γ(2) * (-2)) (Γ(2) * 2) ∈ ℒ₂ ∩ 𝒟(u(0), 2, 1)`. -/
theorem nonvacuous_householder_f2_witness :
    IsUnitEisensteinVec 2 (-2) 2 1 ∧
    eisPairToR4 (gammaFactor 2 * (-2)) (gammaFactor 2 * 2) ∈ eisLatticeL2 ∧
    eisPairToR4 (gammaFactor 2 * (-2)) (gammaFactor 2 * 2) ∈
      searchCap4D (householderTargetVecR4 0) 2 1 := by
  have hu : IsUnitEisensteinVec 2 (-2) 2 1 := by
    rw [isUnitEisensteinVec_iff, eisenstein_norm_eq, eisenstein_norm_eq, eisenstein_norm_eq]
    norm_num
  refine ⟨hu, (mem_eisLatticeL2_iff _).mpr ⟨_, _, rfl⟩, ?_⟩
  rw [mem_searchCap4D_iff_householder_approx]
  have hchi2 : chiC ^ 2 = -3 := chiC_sq
  have h2c : eisToComplex (2 : EisensteinInt) = (2 : ℂ) := by
    rw [show (2 : EisensteinInt) = 1 + 1 by ring, map_add, map_one]; norm_num
  have hm2c : eisToComplex (-2 : EisensteinInt) = (-2 : ℂ) := by
    rw [map_neg, h2c]
  have hstar_s2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [householderTargetVec_zero, householderTargetVec_one, zero_div, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, star_div₀, star_one, star_neg, hstar_s2, hm2c, h2c, hchi2, eta_eq]
  constructor
  · have hre : ((1 : ℂ) / (Real.sqrt 2 : ℂ) * ((-2 : ℂ) / (-3 : ℂ)) +
        (-(1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((2 : ℂ) / (-3 : ℂ))).re =
        4 / (3 * Real.sqrt 2) := by
      have hval : (1 : ℂ) / (Real.sqrt 2 : ℂ) * ((-2 : ℂ) / (-3 : ℂ)) +
          (-(1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((2 : ℂ) / (-3 : ℂ)) =
          ((4 / (3 * Real.sqrt 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hval, Complex.ofReal_re]
    rw [hre, ge_iff_le, le_div_iff₀ (by positivity : 0 < 3 * Real.sqrt 2)]
    have hsq : ((1 - (1 : ℝ) ^ 2 / 2) * (3 * Real.sqrt 2)) ^ 2 ≤ 4 ^ 2 := by
      have : ((1 - (1 : ℝ) ^ 2 / 2) * (3 * Real.sqrt 2)) ^ 2 = (9 / 4 : ℝ) * Real.sqrt 2 ^ 2 := by
        ring
      rw [this, hsq2_sq]; norm_num
    nlinarith
  · rw [norm_div, norm_div, norm_neg, norm_neg, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num

end Papers.arxiv_2503_20203
