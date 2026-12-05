module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hypersphere Marginal Concentration Probability

Formalization of the Section 4 (`sec:experiments`, line 589) unit-hypersphere marginal tail
probability `ℙ(|uᵀ v| ≥ h)` for `v ~ Uniform(Sⁿ)` and unit `u ∈ Sⁿ` in Andrieu and Sanz-Serna
("On the unconventional Hug integrator", `arXiv:2502.10199`):

## Main declarations

- `sphereMarginalTailProb`: exact integral formula
  `(∫ w in h..1, (1 - w²)^((n - 2)/2)) / (∫ w in 0..1, (1 - w²)^((n - 2)/2))`.
- `sphereMarginalTailProb_zero`, `sphereMarginalTailProb_one`, `sphereMarginalTailProb_nonneg`,
  `sphereMarginalTailProb_le_one`, `sphereMarginalTailProb_antitone`: boundary values, probability
  bounds on `[0, 1]`, and antitonicity in the threshold `h ∈ [0, 1]`.
- `sphereMarginalTailProb_two`, `sphereMarginalTailProb_four`: closed-form evaluations at `n = 2`
  (Archimedes' hat-box formula `1 - h`) and `n = 4` (`(1 - h)² (2 + h) / 2`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_10199

section HypersphereMarginalTail

/-- Marginal tail probability `ℙ(|uᵀ v| ≥ h)` for `v ~ Uniform(Sⁿ)` and unit `u` (`§4`, line 589):
`(∫ w in h..1, (1 - w²)^((n - 2)/2)) / (∫ w in 0..1, (1 - w²)^((n - 2)/2))`. -/
def sphereMarginalTailProb (n : ℕ) (h : ℝ) : ℝ :=
  (∫ w in h..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) /
    (∫ w in (0 : ℝ)..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2))

theorem sphereMarginalTailProb_def (n : ℕ) (h : ℝ) :
    sphereMarginalTailProb n h =
      (∫ w in h..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) /
        (∫ w in (0 : ℝ)..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) := rfl

private lemma continuous_sphereMarginalIntegrand {n : ℕ} (hn : 2 ≤ n) :
    Continuous (fun w : ℝ ↦ (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) := by
  have hexp : 0 ≤ ((n : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr hexp

private lemma sphereMarginalIntegrand_nonneg {n : ℕ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2) := by
  have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
  exact Real.rpow_nonneg (sub_nonneg.mpr hw2) _

private lemma integral_sphereMarginalIntegrand_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < ∫ w in (0 : ℝ)..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2) := by
  refine intervalIntegral.integral_pos zero_lt_one
    (continuous_sphereMarginalIntegrand hn).continuousOn
    (fun w hw ↦ sphereMarginalIntegrand_nonneg ⟨hw.1.le, hw.2⟩)
    ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp

theorem sphereMarginalTailProb_zero {n : ℕ} (hn : 2 ≤ n) :
    sphereMarginalTailProb n 0 = 1 := by
  rw [sphereMarginalTailProb_def]
  exact div_self (integral_sphereMarginalIntegrand_pos hn).ne'

theorem sphereMarginalTailProb_one (n : ℕ) :
    sphereMarginalTailProb n 1 = 0 := by
  simp [sphereMarginalTailProb_def]

theorem sphereMarginalTailProb_nonneg {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    0 ≤ sphereMarginalTailProb n h := by
  rw [sphereMarginalTailProb_def]
  refine div_nonneg ?_ (integral_sphereMarginalIntegrand_pos hn).le
  exact intervalIntegral.integral_nonneg hh₁
    (fun w hw ↦ sphereMarginalIntegrand_nonneg ⟨hh₀.trans hw.1, hw.2⟩)

theorem sphereMarginalTailProb_le_one {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    sphereMarginalTailProb n h ≤ 1 := by
  rw [sphereMarginalTailProb_def, div_le_one (integral_sphereMarginalIntegrand_pos hn)]
  have hcont := continuous_sphereMarginalIntegrand hn
  have hsplit : (∫ w in (0 : ℝ)..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) =
      (∫ w in (0 : ℝ)..h, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) +
      (∫ w in h..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 h) (hcont.intervalIntegrable h 1)).symm
  have hhead : 0 ≤ ∫ w in (0 : ℝ)..h, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2) :=
    intervalIntegral.integral_nonneg hh₀
      (fun w hw ↦ sphereMarginalIntegrand_nonneg ⟨hw.1, hw.2.trans hh₁⟩)
  linarith

theorem sphereMarginalTailProb_antitone {n : ℕ} (hn : 2 ≤ n) :
    AntitoneOn (sphereMarginalTailProb n) (Set.Icc 0 1) := by
  intro h₁ hh₁ h₂ hh₂ hle
  rw [sphereMarginalTailProb_def, sphereMarginalTailProb_def]
  refine div_le_div_of_nonneg_right ?_ (integral_sphereMarginalIntegrand_pos hn).le
  have hcont := continuous_sphereMarginalIntegrand hn
  have hsplit : (∫ w in h₁..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) =
      (∫ w in h₁..h₂, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) +
      (∫ w in h₂..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable h₁ h₂) (hcont.intervalIntegrable h₂ 1)).symm
  have hmid : 0 ≤ ∫ w in h₁..h₂, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2) :=
    intervalIntegral.integral_nonneg hle
      (fun w hw ↦ sphereMarginalIntegrand_nonneg ⟨hh₁.1.trans hw.1, hw.2.trans hh₂.2⟩)
  linarith

/-- For `n = 2` (Archimedes' hat-box theorem on `S²`), the marginal distribution on `[-1, 1]` is
uniform, so `sphereMarginalTailProb 2 h = 1 - h`. -/
theorem sphereMarginalTailProb_two (h : ℝ) :
    sphereMarginalTailProb 2 h = 1 - h := by
  simp [sphereMarginalTailProb_def]

/-- For `n = 4` (`S⁴`), `sphereMarginalTailProb 4 h = (1 - h)² (2 + h) / 2`. -/
theorem sphereMarginalTailProb_four (h : ℝ) :
    sphereMarginalTailProb 4 h = (1 - h) ^ 2 * (2 + h) / 2 := by
  have hint : ∀ a b : ℝ,
      (∫ w in a..b, (1 - w ^ 2) ^ ((((4 : ℕ) : ℝ) - 2) / 2)) =
        (b - b ^ 3 / 3) - (a - a ^ 3 / 3) := by
    intro a b
    have heq : (fun w : ℝ ↦ (1 - w ^ 2) ^ ((((4 : ℕ) : ℝ) - 2) / 2)) = fun w : ℝ ↦ 1 - w ^ 2 := by
      ext w; push_cast; norm_num
    rw [heq]
    have hd : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun w : ℝ ↦ w - w ^ 3 * (1 / 3)) (1 - x ^ 2) x := by
      intro x _
      refine ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).mul_const (1 / 3))).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_id.pow 2)).intervalIntegrable a b)]
    ring
  rw [sphereMarginalTailProb_def, hint h 1, hint 0 1]
  ring

end HypersphereMarginalTail

end Papers.arxiv_2502_10199
