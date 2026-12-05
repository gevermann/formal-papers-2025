module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "Concentration Inequalities
   for Sub-Weibull Random Tensors", arXiv:2509.03439 (v2), https://arxiv.org/abs/2509.03439.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03439.Basic

import Papers.arxiv_2509_03439.HansonWrightBase
import Papers.arxiv_2509_03439.HansonWrightSubExp
import Papers.arxiv_2509_03439.HansonWrightInterp

/-!
# Sub-Weibull Hanson–Wright Inequality (`thm:3.1`)

This module unifies the full-range (`0 < α ≤ 2`) sub-Weibull Hanson–Wright concentration bounds
for Theorem 3.1 (`\label{thm:3.1}`, `main.tex:178-183`) of *Concentration Inequalities for
Sub-Weibull Random Tensors* (`arXiv:2509.03439v2`):
- `HansonWrightBase`: diagonal concentration for `0 < α ≤ 2` and the full sub-Gaussian `α = 2`
  Hanson–Wright inequality.
- `HansonWrightSubExp`: the sub-exponential regime `0 < α ≤ 1`.
- `HansonWrightInterp`: the interpolation regime `1 < α < 2`.

## Main results

* `hanson_wright_diag_tail_bound`: diagonal Hanson–Wright tail bound for `0 < α ≤ 2`.
* `hanson_wright_offDiag_tail_lt_two`: off-diagonal Hanson–Wright tail bound for `0 < α < 2`.
* `hanson_wright_subWeibull`: unified Theorem 3.1 (`thm:3.1`) for all `0 < α ≤ 2`.
* `hanson_wright_subWeibull_ge_one`: Theorem 3.1 specialized to `1 ≤ α ≤ 2` (class `S_α`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_03439

/-- **Diagonal Hanson–Wright tail bound (`0 < α ≤ 2`)**: concentration of the centered diagonal
part `∑ i, A i i * (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂μ)` governed by `‖A‖_F^2` and `‖A‖`. -/
theorem hanson_wright_diag_tail_bound {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |∑ i : Fin n, A i i * (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂μ)|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2))
                ((t / (K ^ 2 * ‖A‖)) ^ (α / 2))) :=
  hanson_wright_diag_tail hα0 hα2

/-- **Off-diagonal Hanson–Wright tail bound (`0 < α < 2`)**: concentration of
`quadForm A.offDiagPart X` governed by `‖A‖_F^2` and `‖A‖`. -/
theorem hanson_wright_offDiag_tail_lt_two {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A.offDiagPart X ω|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2))
                ((t / (K ^ 2 * ‖A‖)) ^ (α / 2))) := by
  by_cases hα1 : α ≤ 1
  · exact hanson_wright_offDiag_tail_subExp hα0 hα1
  · exact hanson_wright_offDiag_tail_interp (not_le.mp hα1) hα2

/-- **Hanson–Wright inequality for sub-Weibull random vectors (`thm:3.1`, `0 < α ≤ 2`)**:
for mutually independent centered coordinates `X i` with `psiOrliczNorm α (X i) μ ≤ K` (`K > 0`),
any matrix `A : Matrix (Fin n) (Fin n) ℝ`, and every `t ≥ 0`,
`μ.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ|} ≤ 2 * exp (-c * min (t^2 / (K^4 *
varianceProxy A)) ((t / (K^2 * operatorScale A))^(α/2)))` for a universal constant `c > 0`
depending only on `α`. -/
theorem hanson_wright_subWeibull {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * varianceProxy A))
                ((t / (K ^ 2 * operatorScale A)) ^ (α / 2))) := by
  by_cases hα1 : α ≤ 1
  · exact hanson_wright_subExp hα0 hα1
  · by_cases hα_eq2 : α = 2
    · subst hα_eq2
      refine ⟨1 / 2048, by norm_num, ?_⟩
      intro Ω mΩ μ n X hindep hXm hmean K hK hmem hnorm A t ht
      simpa only [show ((2 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] using
        hanson_wright_alpha_two hindep hXm hmean hK hmem hnorm A ht
    · exact hanson_wright_interp (not_le.mp hα1) (lt_of_le_of_ne hα2 hα_eq2)

/-- **Hanson–Wright inequality for class `S_α` (`thm:3.1`, `1 ≤ α ≤ 2`)**: specialization of
`hanson_wright_subWeibull` to the manuscript's standing parameter range `1 ≤ α ≤ 2`. -/
theorem hanson_wright_subWeibull_ge_one {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * varianceProxy A))
                ((t / (K ^ 2 * operatorScale A)) ^ (α / 2))) :=
  hanson_wright_subWeibull (zero_lt_one.trans_le hα1) hα2

end Papers.arxiv_2509_03439
