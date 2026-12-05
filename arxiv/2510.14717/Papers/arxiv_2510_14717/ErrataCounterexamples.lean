module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Depen Morwani, Jingfeng
   Wu, Costin-Andrei Oncescu, Cengiz Pehlevan, Sham Kakade, "Seesaw: Accelerating Training by
   Balancing Learning Rate and Batch Size Scheduling", arXiv:2510.14717 (v1),
   https://arxiv.org/abs/2510.14717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14717.Defs

/-!
# Counterexamples for Intermediate Proof Inequalities and Corollary Hypotheses

This module provides concrete, compiling counterexamples on 1D quadratic regression instances
(`ι = Fin 1`) illustrating the exact scope of four minor statement/proof discrepancies recorded
in `README.md#formalization-notes`:
1. Single-step variance coefficient `(1 + 2c)` vs `(1 + 4c)` in `arxiv.tex:542`.
2. Lower-bound geometric-series inequality in `arxiv.tex:605` outside the linear regime
   `(β_1 / α_2)^k η λ_i ≤ 1`.
3. Upper-bound geometric-series inequality in `arxiv.tex:628` when omitting the factor
   `1 - (1 - 1.01 η λ_i / α_2^k)^{2 β_1^k}`.
4. Omitted effective step-size bound `η̃ ≤ 0.01 / Tr(H)` and non-divergence condition
   `α_i ≥ √β_i` in Corollary `cor:normalized_sgd_bounded_risks` (`arxiv.tex:342`).

## Main declarations

- `counterexample_single_step_two_c`: shows `(1 + 2c)` in `arxiv.tex:542` can fail while
  `(1 + 4c)` holds.
- `counterexample_lower_bound_step_605`: shows `arxiv.tex:605` fails when `β_1 > α_2` and `k`
  is large (`k = 10`).
- `counterexample_upper_bound_step_628`: shows `arxiv.tex:628` fails for `k = 2` when the
  numerator factor `1 - (1 - u)^{2 β_1^k}` is omitted.
- `counterexample_corollary_342_hypotheses`: exhibits parameters satisfying the literal text of
  `arxiv.tex:342` (`η ≤ 0.01 / Tr(H)`, `α_1 √β_1 = α_2 √β_2`) where `η̃ > 0.01 / Tr(H)` and
  `α_1 < √β_1` (the divergent regime).

## Source correspondence

- `README.md#formalization-notes` items 1–4 (`arxiv.tex:342, 542, 605, 628`).
-/

public section

namespace Papers.arxiv_2510_14717

/-- Counterexample to the `(1 + 2c)` coefficient in `arxiv.tex:542`: for `ι = Fin 1`, `λ_0 = 1`,
`σ^2 = 1`, `η = 0.01`, `B = 1`, `c = 2`, and `m_0 = 3`, the bounded-risk condition
`excessRiskDiag λ m + σ^2 / 2 ≤ c * σ^2` holds (`2 ≤ 2`), yet `sgdDiagStep` strictly exceeds
`(1 - η λ_0)^2 m_0 + (1 + 2c) (η^2 σ^2 / B) λ_0` because of the omitted `Λ^2 m` term. -/
theorem counterexample_single_step_two_c :
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let m : Fin 1 → ℝ := fun _ ↦ 3
    let sigmaSq : ℝ := 1
    let eta : ℝ := 0.01
    let B : ℝ := 1
    let c : ℝ := 2
    excessRiskDiag lam m + sigmaSq / 2 ≤ c * sigmaSq ∧
      (1 - eta * lam 0) ^ 2 * m 0 + (1 + 2 * c) * (eta ^ 2 * sigmaSq / B) * lam 0 <
        sgdDiagStep lam sigmaSq eta B m 0 := by
  dsimp only
  rw [excessRiskDiag_def, sgdDiagStep_apply, sgdDiagOperator_apply]
  simp only [Fin.sum_univ_one]
  norm_num

/-- Counterexample to the intermediate lower-bound inequality in `arxiv.tex:605`: for
`α_1 = 1, β_1 = 4, α_2 = 2, β_2 = 2` (`α_1 β_1 = α_2 β_2 = 4`, `α_1 ≤ α_2`), `η = 0.01`,
`B = 1`, `σ^2 = 1`, `λ_0 = 1`, and `k = 10`, the LHS of `arxiv.tex:605` is strictly smaller
than the RHS because `β_1 > α_2` puts `(β_1 / α_2)^k η λ_0` in the saturated regime. -/
theorem counterexample_lower_bound_step_605 :
    let alpha1 : ℝ := 1
    let beta1 : ℝ := 4
    let alpha2 : ℝ := 2
    let beta2 : ℝ := 2
    let eta : ℝ := 0.01
    let B : ℝ := 1
    let sigmaSq : ℝ := 1
    let lam0 : ℝ := 1
    let k : ℕ := 10
    alpha1 * beta1 = alpha2 * beta2 ∧ alpha1 ≤ alpha2 ∧
      (1 / 2 : ℝ) * (eta * sigmaSq / (B * alpha2 ^ k * beta2 ^ k)) *
        (1 - (1 - eta * lam0 / alpha2 ^ k) ^ (2 * (4 ^ k : ℕ))) <
      (1 / 4 : ℝ) * (eta ^ 2 * sigmaSq / B) * (beta1 / (alpha2 ^ 2 * beta2)) ^ k * lam0 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * 4 ^ 10 := ⟨_, rfl⟩
  rw [← hm]
  set r : ℝ := (1 - (0.01 : ℝ) * 1 / 2 ^ 10) ^ m
  have hnonneg : 0 ≤ r := pow_nonneg (by norm_num) m
  have h1 : 1 - r ≤ 1 := by linarith
  have h2 : (1 / 2 : ℝ) * ((0.01 : ℝ) * 1 / (1 * 2 ^ 10 * 2 ^ 10)) * (1 - r) ≤
      (1 / 2 : ℝ) * ((0.01 : ℝ) * 1 / (1 * 2 ^ 10 * 2 ^ 10)) * 1 := by
    gcongr
  have h3 : (1 / 2 : ℝ) * ((0.01 : ℝ) * 1 / (1 * 2 ^ 10 * 2 ^ 10)) * 1 <
      (1 / 4 : ℝ) * ((0.01 : ℝ) ^ 2 * 1 / 1) * (4 / (2 ^ 2 * 2)) ^ 10 * 1 := by
    norm_num
  exact lt_of_le_of_lt h2 h3

/-- Counterexample to the intermediate upper-bound inequality in `arxiv.tex:628`: for
`α_1 = 1, β_1 = 2, α_2 = 2, β_2 = 1` (`α_1 β_1 = α_2 β_2 = 2`, `α_1 ≤ α_2`), `η = 0.01`,
`B = 1`, `σ^2 = 1`, `λ_0 = 1`, `c = 2`, and `k = 2`, omitting the numerator factor
`1 - (1 - 1.01 η λ_0 / α_2^k)^{2 β_1^k}` makes the RHS strictly smaller than the LHS. -/
theorem counterexample_upper_bound_step_628 :
    let alpha1 : ℝ := 1
    let beta1 : ℝ := 2
    let alpha2 : ℝ := 2
    let beta2 : ℝ := 1
    let eta : ℝ := 0.01
    let B : ℝ := 1
    let sigmaSq : ℝ := 1
    let lam0 : ℝ := 1
    let c : ℝ := 2
    let k : ℕ := 2
    alpha1 * beta1 = alpha2 * beta2 ∧ alpha1 ≤ alpha2 ∧
      2 * 1.01 ^ 2 * (1 + 2 * c) * (eta ^ 2 * sigmaSq / B) * (1 / (alpha1 * alpha2)) ^ k * lam0 <
      1.01 ^ 2 * (1 + 2 * c) * (eta ^ 2 * sigmaSq / (B * alpha1 ^ (2 * k) * beta1 ^ k)) *
        (∑ i ∈ Finset.range (2 ^ k), (1 - 1.01 * eta * lam0 / alpha2 ^ k) ^ (2 * i)) * lam0 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (2 ^ 2 : ℕ) = 4 by norm_num]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Counterexample showing why Corollary `cor:normalized_sgd_bounded_risks` (`arxiv.tex:342`)
requires the effective step-size bound `η̃ = η √B / (σ √Tr(H)) ≤ 0.01 / Tr(H)` and
non-divergence condition `α_i ≥ √β_i` rather than merely `η ≤ 0.01 / Tr(H)`: for `trH = 1`,
`σ^2 = 1`, `η = 0.01`, `B = 10000`, and `(α_1, β_1) = (2, 9)`, `(α_2, β_2) = (3, 4)`, all
hypotheses printed in `arxiv.tex:342` hold, yet `η̃ = 1 > 0.01 / trH` and `α_1 < √β_1`. -/
theorem counterexample_corollary_342_hypotheses :
    let trH : ℝ := 1
    let sigma : ℝ := 1
    let eta : ℝ := 0.01
    let B : ℝ := 10000
    let alpha1 : ℝ := 2
    let beta1 : ℝ := 9
    let alpha2 : ℝ := 3
    let beta2 : ℝ := 4
    eta ≤ 0.01 / trH ∧
      alpha1 * Real.sqrt beta1 = alpha2 * Real.sqrt beta2 ∧
      0.01 / trH < nsgdEffectiveLR eta ((sigma ^ 2 / B) * trH) ∧
      alpha1 < Real.sqrt beta1 := by
  dsimp only
  rw [nsgdEffectiveLR_def]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden : Real.sqrt (1 ^ 2 / 10000 * 1) = 1 / 100 := by
    rw [show (1 : ℝ) ^ 2 / 10000 * 1 = (1 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9, h4, hden]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2510_14717
