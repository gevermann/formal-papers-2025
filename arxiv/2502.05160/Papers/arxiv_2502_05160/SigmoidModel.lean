module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Köppl, René Zander, Louis Henkel,
   Nikolay Tcholtchev, "A parameter study for LLL and BKZ with application to shortest vector
   problems", arXiv:2502.05160, https://arxiv.org/abs/2502.05160. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sigmoid Recovery-Probability Model and 50% Threshold

Formalizes the analytic sigmoid model used to fit LLL secret-recovery probabilities in Section 4.1
(Figures 1 and 2, `main.tex:234-244`) of `arXiv:2502.05160`:

`p_{ρ, σ}(n) = 1 - (1 + exp(ρ - σ n))⁻¹`.

For `σ > 0`, `p_{ρ, σ}` takes values in `(0, 1)`, is strictly decreasing in `n`, and attains the
`50%` recovery threshold `p_{ρ, σ}(n) ≥ 1 / 2` precisely for `n ≤ ρ / σ`, justifying the formula
`n = ρ / σ` stated in the caption of Figure 2 (`main.tex:242`).

## Main definitions

* `Papers.arxiv_2502_05160.sigmoidSuccessProb`: the sigmoid recovery curve
  `p_{ρ, σ}(x) = 1 - (1 + exp(ρ - σ x))⁻¹` (`main.tex:236`).

## Main results

* `Papers.arxiv_2502_05160.sigmoidSuccessProb_mem_Ioo`: `0 < p_{ρ, σ}(x) < 1`.
* `Papers.arxiv_2502_05160.sigmoidSuccessProb_strictAnti`: for `0 < σ`, `p_{ρ, σ}` is strictly
  antitone.
* `Papers.arxiv_2502_05160.sigmoidSuccessProb_ge_half_iff`: for `0 < σ`,
  `1 / 2 ≤ p_{ρ, σ}(x) ↔ x ≤ ρ / σ` (`main.tex:242`).
* `Papers.arxiv_2502_05160.sigmoidSuccessProb_isGreatest_half`: for `0 < σ`, `ρ / σ` is the
  greatest real key length `x` with `p_{ρ, σ}(x) ≥ 1 / 2` (`main.tex:242`).
-/

public section

namespace Papers.arxiv_2502_05160

/-- The sigmoid recovery-probability function `p_{ρ, σ}(x) = 1 - (1 + exp(ρ - σ x))⁻¹` from
Figure 1 (`main.tex:236`). -/
noncomputable def sigmoidSuccessProb (ρ σ x : ℝ) : ℝ :=
  1 - (1 + Real.exp (ρ - σ * x))⁻¹

/-- Equivalent logistic fraction form `p_{ρ, σ}(x) = exp(ρ - σ x) / (1 + exp(ρ - σ x))`. -/
theorem sigmoidSuccessProb_eq_div (ρ σ x : ℝ) :
    sigmoidSuccessProb ρ σ x = Real.exp (ρ - σ * x) / (1 + Real.exp (ρ - σ * x)) := by
  have hpos : 0 < 1 + Real.exp (ρ - σ * x) := by positivity
  rw [sigmoidSuccessProb]
  field_simp [hpos.ne']
  ring

/-- The sigmoid recovery probability always lies strictly in `(0, 1)`. -/
theorem sigmoidSuccessProb_mem_Ioo (ρ σ x : ℝ) :
    sigmoidSuccessProb ρ σ x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hexp : 0 < Real.exp (ρ - σ * x) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (ρ - σ * x) := by linarith
  rw [sigmoidSuccessProb_eq_div]
  exact ⟨div_pos hexp hden, (div_lt_one hden).2 (by linarith)⟩

/-- For positive slope `0 < σ`, the sigmoid recovery probability `p_{ρ, σ}` is strictly
decreasing in the key length `x`. -/
theorem sigmoidSuccessProb_strictAnti {ρ σ : ℝ} (hσ : 0 < σ) :
    StrictAnti (sigmoidSuccessProb ρ σ) := by
  intro x y hxy
  have harg : ρ - σ * y < ρ - σ * x := by nlinarith
  have hexp : Real.exp (ρ - σ * y) < Real.exp (ρ - σ * x) := Real.exp_lt_exp.2 harg
  have hpos_y : 0 < 1 + Real.exp (ρ - σ * y) := by positivity
  have hinv : (1 + Real.exp (ρ - σ * x))⁻¹ < (1 + Real.exp (ρ - σ * y))⁻¹ :=
    inv_strictAnti₀ hpos_y (by linarith)
  simp only [sigmoidSuccessProb]
  linarith

/-- At `x = ρ / σ` (`σ ≠ 0`), the sigmoid recovery probability equals exactly `1 / 2`
(`main.tex:242`). -/
theorem sigmoidSuccessProb_div_eq_half {ρ σ : ℝ} (hσ : σ ≠ 0) :
    sigmoidSuccessProb ρ σ (ρ / σ) = 1 / 2 := by
  rw [sigmoidSuccessProb, mul_div_cancel₀ _ hσ, sub_self, Real.exp_zero]
  norm_num

/-- **Figure 2 50% threshold characterization (`main.tex:242`)**: for `0 < σ`,
`p_{ρ, σ}(x) ≥ 1 / 2` holds if and only if `x ≤ ρ / σ`. -/
theorem sigmoidSuccessProb_ge_half_iff {ρ σ x : ℝ} (hσ : 0 < σ) :
    (1 : ℝ) / 2 ≤ sigmoidSuccessProb ρ σ x ↔ x ≤ ρ / σ := by
  have hden : 0 < 1 + Real.exp (ρ - σ * x) := by positivity
  rw [sigmoidSuccessProb_eq_div, div_le_div_iff₀ (by norm_num) hden]
  constructor
  · intro h
    have hexp : (1 : ℝ) ≤ Real.exp (ρ - σ * x) := by linarith
    have hnonneg : 0 ≤ ρ - σ * x := by
      rwa [← Real.exp_zero, Real.exp_le_exp] at hexp
    exact (le_div_iff₀ hσ).2 (by linarith)
  · intro h
    have hnonneg : 0 ≤ ρ - σ * x := by
      have hmul : x * σ ≤ ρ := (le_div_iff₀ hσ).1 h
      linarith
    have hexp : (1 : ℝ) ≤ Real.exp (ρ - σ * x) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 hnonneg
    linarith

/-- For `0 < σ`, `p_{ρ, σ}(x) = 1 / 2` holds if and only if `x = ρ / σ`. -/
theorem sigmoidSuccessProb_eq_half_iff {ρ σ x : ℝ} (hσ : 0 < σ) :
    sigmoidSuccessProb ρ σ x = 1 / 2 ↔ x = ρ / σ := by
  constructor
  · intro h
    exact (sigmoidSuccessProb_strictAnti hσ).injective
      (h.trans (sigmoidSuccessProb_div_eq_half hσ.ne').symm)
  · rintro rfl
    exact sigmoidSuccessProb_div_eq_half hσ.ne'

/-- **Maximum key length for `≥ 50%` recovery probability (Figure 2, `main.tex:242`)**: for
`0 < σ`, `ρ / σ` is the greatest key length `x` satisfying `p_{ρ, σ}(x) ≥ 1 / 2`. -/
theorem sigmoidSuccessProb_isGreatest_half {ρ σ : ℝ} (hσ : 0 < σ) :
    IsGreatest {x : ℝ | (1 : ℝ) / 2 ≤ sigmoidSuccessProb ρ σ x} (ρ / σ) :=
  ⟨by rw [Set.mem_ofPred_eq, sigmoidSuccessProb_div_eq_half hσ.ne'],
    fun _ hx ↦ (sigmoidSuccessProb_ge_half_iff hσ).1 hx⟩

/-- Concrete non-vacuity check on the three fitted parameter pairs `(ρ, σ)` reported in Figure 1
(`main.tex:236`) for moduli `q ∈ {71, 401, 3329}`. -/
theorem sigmoidSuccessProb_fig1_thresholds :
    IsGreatest {x : ℝ | (1 : ℝ) / 2 ≤ sigmoidSuccessProb (932 / 100) (35 / 100) x}
      ((932 / 100 : ℝ) / (35 / 100)) ∧
    IsGreatest {x : ℝ | (1 : ℝ) / 2 ≤ sigmoidSuccessProb 17 (36 / 100) x}
      ((17 : ℝ) / (36 / 100)) ∧
    IsGreatest {x : ℝ | (1 : ℝ) / 2 ≤ sigmoidSuccessProb (2694 / 100) (38 / 100) x}
      ((2694 / 100 : ℝ) / (38 / 100)) :=
  ⟨sigmoidSuccessProb_isGreatest_half (by norm_num),
   sigmoidSuccessProb_isGreatest_half (by norm_num),
   sigmoidSuccessProb_isGreatest_half (by norm_num)⟩

end Papers.arxiv_2502_05160
