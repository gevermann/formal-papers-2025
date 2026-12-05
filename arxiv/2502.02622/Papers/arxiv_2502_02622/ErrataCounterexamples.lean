module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinith Lakshmanan, Xavier Guichet, Antonio
   Sciarretta, "Backcasting the Optimal Decisions in Transport Systems: An Example with Electric
   Vehicle Purchase Incentives", arXiv:2502.02622, https://arxiv.org/abs/2502.02622. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02622.ReducedOrderModel
public import Papers.arxiv_2502_02622.FullOrderModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples to Source Typographical Discrepancies

This module constructs compiling Lean 4 counterexamples, all verified on genuine parameter choices
satisfying every standing assumption of `main.tex`
(arXiv:2502.02622), demonstrating the exact discrepancies corrected in `ReducedOrderModel` and
`FullOrderModel`.

## Main declarations

* `Papers.arxiv_2502_02622.literalCumEmissionFormula`,
  `Papers.arxiv_2502_02622.literalETlamFormula`,
  `Papers.arxiv_2502_02622.erratum_cumEsol_counterexample`,
  `Papers.arxiv_2502_02622.erratum_ETlam_counterexample`: counterexamples showing that fixing the
  inner upper index at `T` and initial decay factor at `η ^ T` miscalculates cumulative emissions.
* `Papers.arxiv_2502_02622.literalStock1Formula`,
  `Papers.arxiv_2502_02622.literalAdjointLambda`,
  `Papers.arxiv_2502_02622.literalCoeffA`,
  `Papers.arxiv_2502_02622.erratum_initialTime_counterexample`: counterexample at `t₀ = 1`
  demonstrating the `t₀ > 0` time-shift mismatch in the stock formula, adjoint `λ(t)`
  transversality `λ(T) = 0`, and coefficient `a(t)`.
* `Papers.arxiv_2502_02622.literalFullSalesNoSumV`,
  `Papers.arxiv_2502_02622.literalFullSalesWithSumV`,
  `Papers.arxiv_2502_02622.erratum_fullSales_counterexample`: counterexample at `A = 2` showing
  that both literal sign/parenthesization readings of the full-order sales equation disagree with
  `fullSales` and violate fleet conservation.

## Source correspondence

* Cumulative emission formulas: `main.tex`, Eqs. (11) and (22).
* Initial-time `t₀ > 0` exponents: `main.tex`, Eq. (10), adjoint solution Eq. (19), and `a(t)`
  definition following Eq. (21).
* Full-order sales equation: `main.tex`, Eq. (28).
-/

@[expose] public section

namespace Papers.arxiv_2502_02622

/-! ### Erratum 1: Cumulative emission integration -/

/-- Literal transcription of the source cumulative emission formula with fixed upper summation bound
`T` and unshifted initial-stock decay factor `η ^ T`. -/
noncomputable def literalCumEmissionFormula (G : ℕ → ℝ) (η M ε₁ : ℝ) (P Q R u : ℕ → ℝ)
    (t₀ T : ℕ) (S₁₀ E₀ : ℝ) : ℝ :=
  E₀ + ∑ _t ∈ Finset.Icc (t₀ + 1) T, M * ε₁ *
    (η ^ T * S₁₀ + ∑ τ ∈ Finset.Icc (t₀ + 1) T,
      η ^ (T - τ) * reducedSales G η M τ * logitProb1 (P τ) (Q τ) (R τ) (u τ))

/-- Unfolding lemma for `literalCumEmissionFormula`. -/
theorem literalCumEmissionFormula_def (G : ℕ → ℝ) (η M ε₁ : ℝ) (P Q R u : ℕ → ℝ)
    (t₀ T : ℕ) (S₁₀ E₀ : ℝ) :
    literalCumEmissionFormula G η M ε₁ P Q R u t₀ T S₁₀ E₀ =
      E₀ + ∑ _t ∈ Finset.Icc (t₀ + 1) T, M * ε₁ *
        (η ^ T * S₁₀ + ∑ τ ∈ Finset.Icc (t₀ + 1) T,
          η ^ (T - τ) * reducedSales G η M τ * logitProb1 (P τ) (Q τ) (R τ) (u τ)) := rfl

/-- Literal transcription of the source optimal cumulative emission formula in terms of the Lambert
`W` solution, with fixed upper summation bound `T`, `η ^ T`, and omitted `E₀`. -/
noncomputable def literalETlamFormula (G : ℕ → ℝ) (η M ε₁ nu₀ : ℝ) (P Q R : ℕ → ℝ)
    (t₀ T : ℕ) (S₁₀ : ℝ) : ℝ :=
  ∑ _t ∈ Finset.Icc (t₀ + 1) T, M * ε₁ *
    (η ^ T * S₁₀ + ∑ τ ∈ Finset.Icc (t₀ + 1) T,
      η ^ (T - τ) * reducedSales G η M τ *
        (1 + reducedLambertW
          (M * ε₁ * nu₀ * Real.log (R τ) * ((η ^ (T - (τ - t₀)) - η⁻¹) / (1 - η⁻¹)) - 1)
          (-Q τ / P τ))⁻¹)

/-- Unfolding lemma for `literalETlamFormula`. -/
theorem literalETlamFormula_def (G : ℕ → ℝ) (η M ε₁ nu₀ : ℝ) (P Q R : ℕ → ℝ)
    (t₀ T : ℕ) (S₁₀ : ℝ) :
    literalETlamFormula G η M ε₁ nu₀ P Q R t₀ T S₁₀ =
      ∑ _t ∈ Finset.Icc (t₀ + 1) T, M * ε₁ *
        (η ^ T * S₁₀ + ∑ τ ∈ Finset.Icc (t₀ + 1) T,
          η ^ (T - τ) * reducedSales G η M τ *
            (1 + reducedLambertW
              (M * ε₁ * nu₀ * Real.log (R τ) * ((η ^ (T - (τ - t₀)) - η⁻¹) / (1 - η⁻¹)) - 1)
              (-Q τ / P τ))⁻¹) := rfl

/-- Counterexample showing that `literalCumEmissionFormula` disagrees with `reducedCumEmission` even
when `t₀ = 0` and `E₀ = 0` under all standing positivity assumptions. -/
theorem erratum_cumEsol_counterexample :
    let G : ℕ → ℝ := fun _ => 1
    let η : ℝ := 1 / 2
    let M : ℝ := 1
    let ε₁ : ℝ := 1
    let P : ℕ → ℝ := fun _ => 1
    let Q : ℕ → ℝ := fun _ => 1
    let R : ℕ → ℝ := fun _ => 2
    let u : ℕ → ℝ := fun _ => 0
    let S₁₀ : ℝ := 1
    (0 < η ∧ η < 1 ∧ 0 < M ∧ 0 < ε₁ ∧ (∀ t, 0 < P t) ∧ (∀ t, 0 < Q t) ∧
      (∀ t, 1 < R t) ∧ (∀ t, 0 < reducedSales G η M t) ∧ 0 < S₁₀) ∧
      reducedCumEmission G η M ε₁ P Q R u 0 S₁₀ 0 2 = 11 / 8 ∧
      literalCumEmissionFormula G η M ε₁ P Q R u 0 2 S₁₀ 0 = 5 / 4 ∧
      literalCumEmissionFormula G η M ε₁ P Q R u 0 2 S₁₀ 0 ≠
        reducedCumEmission G η M ε₁ P Q R u 0 S₁₀ 0 2 := by
  intro G η M ε₁ P Q R u S₁₀
  have hN : ∀ t, 0 < reducedSales G η M t := fun t => by
    rw [reducedSales_def]
    dsimp [G, η, M]
    norm_num
  have hprob : ∀ t, logitProb1 (P t) (Q t) (R t) (u t) = 1 / 2 := fun t => by
    rw [logitProb1_def]
    dsimp [P, Q, R, u]
    norm_num
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hs1 : reducedStock1 G η M P Q R u 0 S₁₀ 1 = 3 / 4 := by
    rw [reducedStock1_step G η M P Q R u 0 S₁₀ (by omega),
      reducedStock1_base G η M P Q R u 0 S₁₀, hprob 1, reducedSales_def]
    dsimp [G, η, M, S₁₀]
    norm_num
  have hs2 : reducedStock1 G η M P Q R u 0 S₁₀ 2 = 5 / 8 := by
    rw [reducedStock1_step G η M P Q R u 0 S₁₀ (by omega), hs1, hprob 2, reducedSales_def]
    dsimp [G, η, M]
    norm_num
  have hcum : reducedCumEmission G η M ε₁ P Q R u 0 S₁₀ 0 2 = 11 / 8 := by
    rw [reducedCumEmission_step G η M ε₁ P Q R u 0 S₁₀ 0 (by omega),
      reducedCumEmission_step G η M ε₁ P Q R u 0 S₁₀ 0 (by omega),
      reducedCumEmission_base G η M ε₁ P Q R u 0 S₁₀ 0, hs1, hs2]
    dsimp [M, ε₁]
    norm_num
  have hlit : literalCumEmissionFormula G η M ε₁ P Q R u 0 2 S₁₀ 0 = 5 / 4 := by
    rw [literalCumEmissionFormula_def, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [hprob, reducedSales_def]
    dsimp [G, η, M, ε₁, S₁₀]
    norm_num
  refine ⟨⟨by norm_num [η], by norm_num [η], by norm_num [M], by norm_num [ε₁],
    fun _ => by norm_num [P], fun _ => by norm_num [Q], fun _ => by norm_num [R], hN,
    by norm_num [S₁₀]⟩, hcum, hlit, ?_⟩
  rw [hcum, hlit]
  norm_num

/-- Counterexample showing that `literalETlamFormula` strictly underestimates the true optimal
cumulative emissions `reducedCumEmission ... (reducedOptPolicy ...)` even for `t₀ = 0`, `E₀ = 0`
under all standing positivity assumptions. -/
theorem erratum_ETlam_counterexample :
    let G : ℕ → ℝ := fun t => if t = 0 then 10 else if t = 1 then 6 else 4
    let η : ℝ := 1 / 2
    let M : ℝ := 1
    let ε₁ : ℝ := 1
    let P : ℕ → ℝ := fun _ => 1
    let Q : ℕ → ℝ := fun _ => 1
    let R : ℕ → ℝ := fun _ => 2
    let nu₀ : ℝ := 5
    let S₁₀ : ℝ := 10
    (0 < η ∧ η < 1 ∧ 0 < M ∧ 0 < ε₁ ∧ 0 < nu₀ ∧ (∀ t, 0 < P t) ∧ (∀ t, 0 < Q t) ∧
      (∀ t, 1 < R t) ∧ (∀ t, 0 < reducedSales G η M t) ∧ 0 < S₁₀) ∧
      (∀ t ∈ Finset.Icc 1 2, 0 < reducedOptPolicy M ε₁ η nu₀ P Q R 2 t) ∧
      literalETlamFormula G η M ε₁ nu₀ P Q R 0 2 S₁₀ <
        reducedCumEmission G η M ε₁ P Q R
          (reducedOptPolicy M ε₁ η nu₀ P Q R 2) 0 S₁₀ 0 2 ∧
      literalETlamFormula G η M ε₁ nu₀ P Q R 0 2 S₁₀ ≠
        reducedCumEmission G η M ε₁ P Q R
          (reducedOptPolicy M ε₁ η nu₀ P Q R 2) 0 S₁₀ 0 2 := by
  intro G η M ε₁ P Q R nu₀ S₁₀
  have hN : ∀ t, 0 < reducedSales G η M t := fun t => by
    rw [reducedSales_def]
    rcases t with _ | _ | _ | k <;> dsimp [G, η, M] <;> norm_num
  have hN1 : reducedSales G η M 1 = 1 := by
    rw [reducedSales_def]
    dsimp [G, η, M]
    norm_num
  have hN2 : reducedSales G η M 2 = 1 := by
    rw [reducedSales_def]
    dsimp [G, η, M]
    norm_num
  let a₁ : ℝ := reducedCoeffA M ε₁ η nu₀ (Real.log 2) 2 1
  let a₂ : ℝ := reducedCoeffA M ε₁ η nu₀ (Real.log 2) 2 2
  let w₁ : ℝ := (1 + reducedLambertW a₁ (-1 / 1))⁻¹
  let w₂ : ℝ := (1 + reducedLambertW a₂ (-1 / 1))⁻¹
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have ha₁_gt : 1 < a₁ := by
    dsimp [a₁]
    rw [reducedCoeffA_def]
    have hsum : ∑ k ∈ Finset.range (2 - 1 + 1), η ^ k = 3 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      dsimp [η]
      norm_num
    rw [hsum]
    dsimp [M, ε₁, nu₀]
    linarith
  have ha₂_gt : 1 < a₂ := by
    dsimp [a₂]
    rw [reducedCoeffA_def]
    have hsum : ∑ k ∈ Finset.range (2 - 2 + 1), η ^ k = 1 := by
      rw [Finset.sum_range_one, pow_zero]
    rw [hsum]
    dsimp [M, ε₁, nu₀]
    linarith
  have hW_lt_self : ∀ {a : ℝ}, 1 < a → reducedLambertW a (-1 / 1) < a := by
    intro a ha
    rw [reducedLambertW_def, show -(-1 / 1 : ℝ) = 1 by ring, one_mul]
    have hexp_pos : 0 < Real.exp a := Real.exp_pos a
    have h1 : -Real.exp (-1) ≤ Real.exp a :=
      le_trans (neg_lt_zero.mpr (Real.exp_pos (-1))).le hexp_pos.le
    have h2 : -Real.exp (-1) ≤ a * Real.exp a :=
      le_trans h1 (le_mul_of_one_le_left hexp_pos.le ha.le)
    have hlt : Real.exp a < a * Real.exp a := lt_mul_of_one_lt_left hexp_pos ha
    calc
      Real.lambertW (Real.exp a) < Real.lambertW (a * Real.exp a) :=
        Real.lambertW_strictMonoOn h1 h2 hlt
      _ = a := Real.lambertW_mul_exp_self (by linarith)
  have hu_pos : ∀ t ∈ Finset.Icc 1 2, 0 < reducedOptPolicy M ε₁ η nu₀ P Q R 2 t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [reducedOptPolicy_def, reducedOptControl_def]
    dsimp [P, Q, R]
    rw [show (-(1 : ℝ) / 1) = (-1 / 1 : ℝ) by norm_num]
    rcases Nat.eq_or_lt_of_le ht.1 with rfl | ht2
    · exact div_pos (sub_pos.mpr (hW_lt_self ha₁_gt)) hlog2_pos
    · have ht_eq : t = 2 := by omega
      subst ht_eq
      exact div_pos (sub_pos.mpr (hW_lt_self ha₂_gt)) hlog2_pos
  have hw_pos : ∀ a : ℝ, 0 < reducedLambertW a (-1 / 1) := fun a => by
    rw [reducedLambertW_def, show -(-1 / 1 : ℝ) = 1 by ring]
    exact Real.lambertW_pos (by positivity)
  have hw1_pos : 0 < w₁ := by
    have hpos := hw_pos a₁
    dsimp [w₁]
    positivity
  have hw2_lt_one : w₂ < 1 := by
    have hpos := hw_pos a₂
    dsimp [w₂]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hp1 : logitProb1 (P 1) (Q 1) (R 1) (reducedOptPolicy M ε₁ η nu₀ P Q R 2 1) = w₁ := by
    rw [reducedOptPolicy_def]
    exact logitProb1_reducedOptControl (by norm_num [P]) (by norm_num [Q]) (by norm_num [R]) a₁
  have hp2 : logitProb1 (P 2) (Q 2) (R 2) (reducedOptPolicy M ε₁ η nu₀ P Q R 2 2) = w₂ := by
    rw [reducedOptPolicy_def]
    exact logitProb1_reducedOptControl (by norm_num [P]) (by norm_num [Q]) (by norm_num [R]) a₂
  have hs1 :
      reducedStock1 G η M P Q R (reducedOptPolicy M ε₁ η nu₀ P Q R 2) 0 S₁₀ 1 = 5 + w₁ := by
    rw [reducedStock1_step G η M P Q R _ 0 S₁₀ (by omega),
      reducedStock1_base G η M P Q R _ 0 S₁₀, hp1, hN1]
    dsimp [η, S₁₀]
    ring
  have hs2 :
      reducedStock1 G η M P Q R (reducedOptPolicy M ε₁ η nu₀ P Q R 2) 0 S₁₀ 2 =
        5 / 2 + (1 / 2) * w₁ + w₂ := by
    rw [reducedStock1_step G η M P Q R _ 0 S₁₀ (by omega), hs1, hp2, hN2]
    dsimp [η]
    ring
  have hcum :
      reducedCumEmission G η M ε₁ P Q R
          (reducedOptPolicy M ε₁ η nu₀ P Q R 2) 0 S₁₀ 0 2 =
        15 / 2 + (3 / 2) * w₁ + w₂ := by
    rw [reducedCumEmission_step G η M ε₁ P Q R _ 0 S₁₀ 0 (by omega),
      reducedCumEmission_step G η M ε₁ P Q R _ 0 S₁₀ 0 (by omega),
      reducedCumEmission_base G η M ε₁ P Q R _ 0 S₁₀ 0, hs1, hs2]
    dsimp [M, ε₁]
    ring
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have ha₁_div :
      M * ε₁ * nu₀ * Real.log (R 1) * ((η ^ (2 - (1 - 0)) - η⁻¹) / (1 - η⁻¹)) - 1 = a₁ :=
    (reducedCoeffA_eq_div M ε₁ (by norm_num [η]) (by norm_num [η]) nu₀ (Real.log 2) 2 1).symm
  have ha₂_div :
      M * ε₁ * nu₀ * Real.log (R 2) * ((η ^ (2 - (2 - 0)) - η⁻¹) / (1 - η⁻¹)) - 1 = a₂ :=
    (reducedCoeffA_eq_div M ε₁ (by norm_num [η]) (by norm_num [η]) nu₀ (Real.log 2) 2 2).symm
  have hlit : literalETlamFormula G η M ε₁ nu₀ P Q R 0 2 S₁₀ = 5 + w₁ + 2 * w₂ := by
    rw [literalETlamFormula_def, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    rw [ha₁_div, ha₂_div, hN1, hN2]
    dsimp [P, Q, η, M, ε₁, S₁₀, w₁, w₂]
    norm_num
    ring
  have hlt :
      literalETlamFormula G η M ε₁ nu₀ P Q R 0 2 S₁₀ <
        reducedCumEmission G η M ε₁ P Q R
          (reducedOptPolicy M ε₁ η nu₀ P Q R 2) 0 S₁₀ 0 2 := by
    linarith
  refine ⟨⟨by norm_num [η], by norm_num [η], by norm_num [M], by norm_num [ε₁],
    by norm_num [nu₀], fun _ => by norm_num [P], fun _ => by norm_num [Q],
    fun _ => by norm_num [R], hN, by norm_num [S₁₀]⟩, hu_pos, hlt, hlt.ne⟩

/-! ### Erratum 2: Time-shift exponents for `t₀ > 0` -/

/-- Literal transcription of the integrated thermal stock equation with unshifted `η ^ T`. -/
noncomputable def literalStock1Formula (G : ℕ → ℝ) (η M : ℝ) (P Q R u : ℕ → ℝ)
    (t₀ T : ℕ) (S₁₀ : ℝ) : ℝ :=
  η ^ T * S₁₀ +
    ∑ t ∈ Finset.Icc (t₀ + 1) T,
      η ^ (T - t) * reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (u t)

/-- Unfolding lemma for `literalStock1Formula`. -/
theorem literalStock1Formula_def (G : ℕ → ℝ) (η M : ℝ) (P Q R u : ℕ → ℝ)
    (t₀ T : ℕ) (S₁₀ : ℝ) :
    literalStock1Formula G η M P Q R u t₀ T S₁₀ =
      η ^ T * S₁₀ +
        ∑ t ∈ Finset.Icc (t₀ + 1) T,
          η ^ (T - t) * reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (u t) := rfl

/-- Literal transcription of the source adjoint formula `λ(t)` with exponent `T - t + t₀`. -/
noncomputable def literalAdjointLambda (nu₀ M ε₁ η : ℝ) (t₀ T t : ℕ) : ℝ :=
  nu₀ * M * ε₁ * η * (1 - η ^ (T - t + t₀)) / (1 - η)

/-- Unfolding lemma for `literalAdjointLambda`. -/
theorem literalAdjointLambda_def (nu₀ M ε₁ η : ℝ) (t₀ T t : ℕ) :
    literalAdjointLambda nu₀ M ε₁ η t₀ T t =
      nu₀ * M * ε₁ * η * (1 - η ^ (T - t + t₀)) / (1 - η) := rfl

/-- Literal transcription of the source coefficient `a(t)` with exponent `T - (t - t₀)`. -/
noncomputable def literalCoeffA (M ε₁ η nu₀ c : ℝ) (t₀ T t : ℕ) : ℝ :=
  M * ε₁ * nu₀ * c * ((η ^ (T - (t - t₀)) - η⁻¹) / (1 - η⁻¹)) - 1

/-- Unfolding lemma for `literalCoeffA`. -/
theorem literalCoeffA_def (M ε₁ η nu₀ c : ℝ) (t₀ T t : ℕ) :
    literalCoeffA M ε₁ η nu₀ c t₀ T t =
      M * ε₁ * nu₀ * c * ((η ^ (T - (t - t₀)) - η⁻¹) / (1 - η⁻¹)) - 1 := rfl

/-- Counterexample at `t₀ = 1`, `T = 2` under all standing positivity assumptions showing that the
literal `t₀ > 0` exponents fail for the thermal stock `S₁(T)`, violate transversality `λ(T) = 0`,
and distort the optimal control coefficient `a(t)`. -/
theorem erratum_initialTime_counterexample :
    let G : ℕ → ℝ := fun _ => 1
    let η : ℝ := 1 / 2
    let M : ℝ := 1
    let ε₁ : ℝ := 1
    let nu₀ : ℝ := 1
    let P : ℕ → ℝ := fun _ => 1
    let Q : ℕ → ℝ := fun _ => 1
    let R : ℕ → ℝ := fun _ => 2
    let u : ℕ → ℝ := fun _ => 0
    let S₁₀ : ℝ := 1
    (0 < η ∧ η < 1 ∧ 0 < M ∧ 0 < ε₁ ∧ 0 < nu₀ ∧ (∀ t, 0 < P t) ∧ (∀ t, 0 < Q t) ∧
      (∀ t, 1 < R t) ∧ (∀ t, 0 < reducedSales G η M t) ∧ 0 < S₁₀ ∧ 0 < Real.log 2) ∧
      reducedStock1 G η M P Q R u 1 S₁₀ 2 = 3 / 4 ∧
      literalStock1Formula G η M P Q R u 1 2 S₁₀ = 1 / 2 ∧
      literalStock1Formula G η M P Q R u 1 2 S₁₀ ≠
        reducedStock1 G η M P Q R u 1 S₁₀ 2 ∧
      literalAdjointLambda nu₀ M ε₁ η 1 2 2 = 1 / 2 ∧
      reducedAdjointLambda nu₀ M ε₁ η 2 2 = 0 ∧
      literalAdjointLambda nu₀ M ε₁ η 1 2 2 ≠ reducedAdjointLambda nu₀ M ε₁ η 2 2 ∧
      literalCoeffA M ε₁ η nu₀ (Real.log 2) 1 2 2 = (3 / 2) * Real.log 2 - 1 ∧
      reducedCoeffA M ε₁ η nu₀ (Real.log 2) 2 2 = Real.log 2 - 1 ∧
      literalCoeffA M ε₁ η nu₀ (Real.log 2) 1 2 2 ≠
        reducedCoeffA M ε₁ η nu₀ (Real.log 2) 2 2 := by
  intro G η M ε₁ nu₀ P Q R u S₁₀
  have hN : ∀ t, 0 < reducedSales G η M t := fun t => by
    rw [reducedSales_def]
    dsimp [G, η, M]
    norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprob : logitProb1 (P 2) (Q 2) (R 2) (u 2) = 1 / 2 := by
    rw [logitProb1_def]
    dsimp [P, Q, R, u]
    norm_num
  have hIcc : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
  have hs1 : reducedStock1 G η M P Q R u 1 S₁₀ 2 = 3 / 4 := by
    rw [reducedStock1_eq G η M P Q R u (by omega : 1 ≤ 2) S₁₀, hIcc, Finset.sum_singleton,
      hprob, reducedSales_def]
    dsimp [G, η, M, S₁₀]
    norm_num
  have hslit : literalStock1Formula G η M P Q R u 1 2 S₁₀ = 1 / 2 := by
    rw [literalStock1Formula_def, hIcc, Finset.sum_singleton, hprob, reducedSales_def]
    dsimp [G, η, M, S₁₀]
    norm_num
  have hlam_lit : literalAdjointLambda nu₀ M ε₁ η 1 2 2 = 1 / 2 := by
    rw [literalAdjointLambda_def]
    dsimp [nu₀, M, ε₁, η]
    norm_num
  have hlam_red : reducedAdjointLambda nu₀ M ε₁ η 2 2 = 0 :=
    reducedAdjointLambda_terminal nu₀ M ε₁ η 2
  have ha_lit : literalCoeffA M ε₁ η nu₀ (Real.log 2) 1 2 2 = (3 / 2) * Real.log 2 - 1 := by
    rw [literalCoeffA_def]
    dsimp [M, ε₁, η, nu₀]
    norm_num
    ring
  have ha_red : reducedCoeffA M ε₁ η nu₀ (Real.log 2) 2 2 = Real.log 2 - 1 := by
    rw [reducedCoeffA_def]
    dsimp [M, ε₁, η, nu₀]
    norm_num
  have hstock_ne :
      literalStock1Formula G η M P Q R u 1 2 S₁₀ ≠ reducedStock1 G η M P Q R u 1 S₁₀ 2 := by
    rw [hslit, hs1]
    norm_num
  have hlam_ne :
      literalAdjointLambda nu₀ M ε₁ η 1 2 2 ≠ reducedAdjointLambda nu₀ M ε₁ η 2 2 := by
    rw [hlam_lit, hlam_red]
    norm_num
  have ha_ne :
      literalCoeffA M ε₁ η nu₀ (Real.log 2) 1 2 2 ≠
        reducedCoeffA M ε₁ η nu₀ (Real.log 2) 2 2 := by
    rw [ha_lit, ha_red]
    intro h
    linarith
  exact ⟨⟨by norm_num [η], by norm_num [η], by norm_num [M], by norm_num [ε₁],
    by norm_num [nu₀], fun _ => by norm_num [P], fun _ => by norm_num [Q],
    fun _ => by norm_num [R], hN, by norm_num [S₁₀], hlog⟩,
    hs1, hslit, hstock_ne, hlam_lit, hlam_red, hlam_ne, ha_lit, ha_red, ha_ne⟩

/-! ### Erratum 3: Full-order sales equation sign and `v`-sum -/

/-- Literal reading of the full-order sales equation without grouping parentheses and without the
`v`-sum over the oldest-age survival terms (evaluated at `v = 0`). -/
noncomputable def literalFullSalesNoSumV (A : ℕ) (hA : 0 < A) (G M : ℝ)
    (η : Fin (A + 1) → ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ) : ℝ :=
  G / M -
    (∑ v : Fin 2,
      ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
        ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
      η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
    η ⟨A, Nat.lt_succ_self A⟩ * sPrev 0 ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
    η ⟨A, Nat.lt_succ_self A⟩ * sPrev 0 ⟨A, Nat.lt_succ_self A⟩

/-- Unfolding lemma for `literalFullSalesNoSumV`. -/
theorem literalFullSalesNoSumV_def (A : ℕ) (hA : 0 < A) (G M : ℝ)
    (η : Fin (A + 1) → ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ) :
    literalFullSalesNoSumV A hA G M η sPrev =
      G / M -
        (∑ v : Fin 2,
          ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
            ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
          η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
        η ⟨A, Nat.lt_succ_self A⟩ * sPrev 0 ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
        η ⟨A, Nat.lt_succ_self A⟩ * sPrev 0 ⟨A, Nat.lt_succ_self A⟩ := rfl

/-- Literal reading of the full-order sales equation with the `v`-sum extended to the oldest-age
terms but without minus-sign distribution over those terms. -/
noncomputable def literalFullSalesWithSumV (A : ℕ) (hA : 0 < A) (G M : ℝ)
    (η : Fin (A + 1) → ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ) : ℝ :=
  G / M -
    (∑ v : Fin 2,
      ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
        ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
      η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
    ∑ v : Fin 2,
      (η ⟨A, Nat.lt_succ_self A⟩ * sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
        η ⟨A, Nat.lt_succ_self A⟩ * sPrev v ⟨A, Nat.lt_succ_self A⟩)

/-- Unfolding lemma for `literalFullSalesWithSumV`. -/
theorem literalFullSalesWithSumV_def (A : ℕ) (hA : 0 < A) (G M : ℝ)
    (η : Fin (A + 1) → ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ) :
    literalFullSalesWithSumV A hA G M η sPrev =
      G / M -
        (∑ v : Fin 2,
          ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
            ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
          η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
        ∑ v : Fin 2,
          (η ⟨A, Nat.lt_succ_self A⟩ * sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
            η ⟨A, Nat.lt_succ_self A⟩ * sPrev v ⟨A, Nat.lt_succ_self A⟩) := rfl

/-- Counterexample at `A = 2` under positive survival rates, positive initial stocks, and
demand-compatible total stock showing that both literal readings of the full-order sales formula
disagree with `fullSales` and violate fleet conservation `∑ v, ∑ a, S_{v,a} = G / M`. -/
theorem erratum_fullSales_counterexample :
    let hA : 0 < (2 : ℕ) := Nat.succ_pos 1
    let G : ℝ := 10
    let M : ℝ := 1
    let η : Fin 3 → ℝ := fun _ => 1 / 2
    let sPrev : Fin 2 → Fin 3 → ℝ := fun _ _ => 1
    let P₁ : ℝ := 1 / 2
    let stepNoSumV : Fin 2 → Fin 3 → ℝ := fun v a =>
      if a.1 = 0 then (if v = 0 then P₁ else 1 - P₁) * literalFullSalesNoSumV 2 hA G M η sPrev
      else fullStep 2 G M η P₁ sPrev v a
    let stepWithSumV : Fin 2 → Fin 3 → ℝ := fun v a =>
      if a.1 = 0 then (if v = 0 then P₁ else 1 - P₁) * literalFullSalesWithSumV 2 hA G M η sPrev
      else fullStep 2 G M η P₁ sPrev v a
    ((∀ a, 0 < η a ∧ η a ≤ 1) ∧ (∀ v a, 0 < sPrev v a) ∧
      (∑ v : Fin 2, ∑ a : Fin 3, sPrev v a ≤ G / M) ∧ 0 < P₁ ∧ P₁ < 1) ∧
      fullSales 2 G M η sPrev = 7 ∧
      (∑ v : Fin 2, ∑ a : Fin 3, fullStep 2 G M η P₁ sPrev v a = 10 ∧
        (10 : ℝ) = G / M) ∧
      literalFullSalesNoSumV 2 hA G M η sPrev = 10 ∧
      literalFullSalesNoSumV 2 hA G M η sPrev ≠ fullSales 2 G M η sPrev ∧
      (∑ v : Fin 2, ∑ a : Fin 3, stepNoSumV v a = 13 ∧ (13 : ℝ) ≠ G / M) ∧
      literalFullSalesWithSumV 2 hA G M η sPrev = 11 ∧
      literalFullSalesWithSumV 2 hA G M η sPrev ≠ fullSales 2 G M η sPrev ∧
      (∑ v : Fin 2, ∑ a : Fin 3, stepWithSumV v a = 14 ∧ (14 : ℝ) ≠ G / M) := by
  intro hA G M η sPrev P₁ stepNoSumV stepWithSumV
  have hIcc :
      Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin 3)
          ⟨2 - 1, Nat.lt_succ_of_le (Nat.sub_le 2 1)⟩ =
        ({⟨1, by decide⟩} : Finset (Fin 3)) := by decide
  have hfull : fullSales 2 G M η sPrev = 7 := by
    rw [fullSales_def, Fin.sum_univ_two, Fin.sum_univ_three]
    dsimp [G, M, η, sPrev]
    norm_num
  have hcons : ∑ v : Fin 2, ∑ a : Fin 3, fullStep 2 G M η P₁ sPrev v a = 10 := by
    rw [fullStep_sum_eq_div 2 hA G M η P₁ sPrev]
    dsimp [G, M]
    norm_num
  have hnoSum : literalFullSalesNoSumV 2 hA G M η sPrev = 10 := by
    rw [literalFullSalesNoSumV_def, hIcc]
    simp only [Finset.sum_singleton, Fin.sum_univ_two]
    dsimp [G, M, η, sPrev]
    norm_num
  have hwithSum : literalFullSalesWithSumV 2 hA G M η sPrev = 11 := by
    rw [literalFullSalesWithSumV_def, hIcc]
    simp only [Finset.sum_singleton, Fin.sum_univ_two]
    dsimp [G, M, η, sPrev]
    norm_num
  have hstep1 : ∀ v : Fin 2, fullStep 2 G M η P₁ sPrev v 1 = 1 / 2 := fun v => by
    rw [fullStep_of_pos_of_lt 2 G M η P₁ sPrev v (by decide) (by decide)]
    dsimp [η, sPrev]
    norm_num
  have hstep2 : ∀ v : Fin 2, fullStep 2 G M η P₁ sPrev v 2 = 1 := fun v => by
    have h2 : (2 : Fin 3) = ⟨2, Nat.lt_succ_self 2⟩ := Fin.ext rfl
    rw [h2, fullStep_last 2 hA G M η P₁ sPrev v]
    dsimp [η, sPrev]
    norm_num
  have hstock_noSum : ∑ v : Fin 2, ∑ a : Fin 3, stepNoSumV v a = 13 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp [stepNoSumV]
    rw [hstep1 0, hstep1 1, hstep2 0, hstep2 1, hnoSum]
    dsimp [P₁]
    norm_num
  have hstock_withSum : ∑ v : Fin 2, ∑ a : Fin 3, stepWithSumV v a = 14 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp [stepWithSumV]
    rw [hstep1 0, hstep1 1, hstep2 0, hstep2 1, hwithSum]
    dsimp [P₁]
    norm_num
  have hvalid :
      (∀ a, 0 < η a ∧ η a ≤ 1) ∧ (∀ v a, 0 < sPrev v a) ∧
        (∑ v : Fin 2, ∑ a : Fin 3, sPrev v a ≤ G / M) ∧ 0 < P₁ ∧ P₁ < 1 := by
    refine ⟨fun _ => ⟨by norm_num [η], by norm_num [η]⟩, fun _ _ => by norm_num [sPrev], ?_,
      by norm_num [P₁], by norm_num [P₁]⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    dsimp [G, M, sPrev]
    norm_num
  refine ⟨hvalid, hfull, ⟨hcons, by norm_num [G, M]⟩, hnoSum, ?_, ⟨hstock_noSum, ?_⟩,
    hwithSum, ?_, ⟨hstock_withSum, ?_⟩⟩
  · rw [hnoSum, hfull]; norm_num
  · norm_num [G, M]
  · rw [hwithSum, hfull]; norm_num
  · norm_num [G, M]

end Papers.arxiv_2502_02622
