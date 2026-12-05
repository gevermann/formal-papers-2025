module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20997.InnerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Slot Inhabitation & Closed-Loop Rate Separation (`arXiv:2508.20997`, Section III-B)

Concrete $\mathsf{Q} = 2$ non-degenerate inhabitation witness for the posterior coded beam
acquisition scheme satisfying all standing threshold and short-term power hypotheses
(`exists_nondegenerate_posteriorCodedScheme`), and concrete $\mathsf{Q} = 2$ rate separation
(`exists_multiSlot_closedLoop_lt_posteriorCodedSensingRate`) proving that under valid high-SNR
parameters ($M = 4$, $q = 1$, $\mathsf{Q} = 2$, $\nu = 6$, $B = 64$, $n_0 = 2$, $b \equiv 32$),
`blockSensingRate` on `closedLoopProbingPolicy` is at most $\log 2$ while Proposition 1's
`posteriorCodedSensingRate` strictly exceeds $\log 2$, from Siyao Li, Shuangyang Li, and Giuseppe
Caire, *On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.exists_nondegenerate_posteriorCodedScheme`,
  `Papers.arxiv_2508_20997.exists_multiSlot_closedLoop_lt_posteriorCodedSensingRate`,
  `Papers.arxiv_2508_20997.exists_multiSlot_uniformClosedLoop_lt_posteriorCodedSensingRate`.

## Source correspondence

- Proposition 1 (`\label{lemma:bi-section}`, lines 817–832):
  `exists_nondegenerate_posteriorCodedScheme`,
  `exists_multiSlot_closedLoop_lt_posteriorCodedSensingRate`,
  `exists_multiSlot_uniformClosedLoop_lt_posteriorCodedSensingRate`.

## Formalization Notes

1. **Multi-slot ($\mathsf{Q} \ge 2$) closed-loop sensing rate vs. Proposition 1 objective
   (lines 817–832)**:
   For $\mathsf{Q} \ge 2$, any semi-bisection policy (whether deterministic
   `closedLoopProbingPolicy` or the literal randomized uniform policy
   `uniformClosedLoopProbingPolicy` of lines 736–737) selecting a nonempty slot-2 beam subset
   inside the disjoint active candidate branch $\mathcal{B}_{Z_1}(\underline{X}_1)$ reveals $Z_1$
   from $(\underline{X}_1, \underline{X}_2)$, so $I(\underline{S}; Z^2 \mid \underline{X}^2) \le
   \log 2$, whereas Proposition 1's symmetric tree objective strictly exceeds $\log 2$ on valid
   high-SNR parameters (`exists_multiSlot_closedLoop_lt_posteriorCodedSensingRate`,
   `exists_multiSlot_uniformClosedLoop_lt_posteriorCodedSensingRate`), alongside the off-branch
   cardinality difference in `exists_off_branch_card_ne_candidateCountSeq`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

namespace Papers.arxiv_2508_20997

section MultiSlotWitnessAndSeparation

private lemma exp_five_halves_bounds :
    (7 : ℝ) < Real.exp (5 / 2) ∧ Real.exp (5 / 2) < 49 / 4 := by
  have hexp5 : Real.exp (5 / 2) * Real.exp (5 / 2) = Real.exp 1 ^ 5 := by
    rw [← Real.exp_add, show (5 : ℝ) / 2 + 5 / 2 = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have hgt1 := Real.exp_one_gt_d9
  have hlt1 := Real.exp_one_lt_d9
  have hsq_gt : (7 : ℝ) ^ 2 < Real.exp (5 / 2) ^ 2 := by
    rw [sq, sq, hexp5]
    have : (2.718 : ℝ) < Real.exp 1 := by linarith
    have : (2.718 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
      pow_lt_pow_left₀ this (by norm_num) (by norm_num)
    linarith [show (7 : ℝ) * 7 < 2.718 ^ 5 by norm_num]
  have hsq_lt : Real.exp (5 / 2) ^ 2 < (49 / 4 : ℝ) ^ 2 := by
    rw [sq, sq, hexp5]
    have : Real.exp 1 < 2.7183 := by linarith
    have : Real.exp 1 ^ 5 < (2.7183 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ this (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7183 : ℝ) ^ 5 < (49 / 4) * (49 / 4) by norm_num]
  have hexp_pos : (0 : ℝ) < Real.exp (5 / 2) := Real.exp_pos _
  exact ⟨by nlinarith, by nlinarith⟩

private lemma exp_neg_two_lt_four_div_twenty_five :
    Real.exp (-2) < 4 / 25 := by
  rw [Real.exp_neg]
  have hgt1 := Real.exp_one_gt_d9
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have h25_4 : (25 / 4 : ℝ) < Real.exp 2 := by
    rw [hexp2]
    nlinarith
  rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
  linarith

private lemma cdf_chiSquared_four_five :
    cdf (chiSquaredMeasure 4) 5 = 1 - (7 / 2 : ℝ) * Real.exp (-(5 / 2)) := by
  rw [cdf_chiSquaredMeasure_eq (by norm_num)]
  have hshape : (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
  rw [hshape, regularizedGamma_natCast (by decide) (by positivity)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  ring

private lemma cdf_chiSquared_six_five :
    cdf (chiSquaredMeasure 6) 5 = 1 - (53 / 8 : ℝ) * Real.exp (-(5 / 2)) := by
  rw [cdf_chiSquaredMeasure_eq (by norm_num)]
  have hshape : (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
  rw [hshape, regularizedGamma_natCast (by decide) (by positivity)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat]
  ring

private lemma pFA_two_five_lt_one_half :
    binaryFeedbackTransition 2 5 4 true false < 1 / 2 :=
  binaryFeedbackTransition_true_false_lt_one_half_of_two_mul_le (by decide) (by norm_num) 4

private lemma pMD_two_five_four_lt_one_half :
    binaryFeedbackTransition 2 5 4 false true < 1 / 2 := by
  rw [binaryFeedbackTransition_false_true, show (2 : ℝ) * (2 : ℕ) = 4 by norm_num]
  have hsum := hasSum_cdf_noncentralChiSquaredMeasure (k := 4) (by norm_num) 4 5
  have hpois : HasSum (fun n : ℕ ↦
      Real.exp (-(4 : ℝ) / 2) * ((4 : ℝ) / 2) ^ n / (n.factorial : ℝ)) 1 := by
    have hexp : HasSum (fun n : ℕ ↦ ((4 : ℝ) / 2) ^ n / (n.factorial : ℝ))
        (Real.exp ((4 : ℝ) / 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((4 : ℝ) / 2)
    have hmul := hexp.mul_left (Real.exp (-(4 : ℝ) / 2))
    rwa [← Real.exp_add, show -(4 : ℝ) / 2 + 4 / 2 = 0 by ring, Real.exp_zero,
      show (fun n : ℕ ↦ Real.exp (-(4 : ℝ) / 2) * (((4 : ℝ) / 2) ^ n / (n.factorial : ℝ))) =
        fun n : ℕ ↦ Real.exp (-(4 : ℝ) / 2) * ((4 : ℝ) / 2) ^ n / (n.factorial : ℝ) by
        ext n; ring] at hmul
  let w : ℕ → ℝ := fun n ↦ Real.exp (-(4 : ℝ) / 2) * ((4 : ℝ) / 2) ^ n / (n.factorial : ℝ)
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by dsimp only [w]; positivity
  have hcdf_le_six : ∀ n : ℕ,
      cdf (chiSquaredMeasure (4 + 2 * ((n + 1 : ℕ) : ℝ))) 5 ≤ cdf (chiSquaredMeasure 6) 5 := by
    intro n
    rw [← noncentralChiSquaredMeasure_zero_noncentrality (4 + 2 * ((n + 1 : ℕ) : ℝ)),
      ← noncentralChiSquaredMeasure_zero_noncentrality 6]
    exact cdf_noncentralChiSquaredMeasure_le (by norm_num) (by push_cast; linarith) le_rfl 5
  have hterm_le : ∀ n : ℕ,
      w n * cdf (chiSquaredMeasure (4 + 2 * (n : ℝ))) 5 ≤
        w n * cdf (chiSquaredMeasure 6) 5 +
          (if n = 0 then
            w 0 * (cdf (chiSquaredMeasure 4) 5 - cdf (chiSquaredMeasure 6) 5)
          else 0) := by
    intro n
    rcases n with _ | n
    · simp; ring_nf; exact le_rfl
    · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (hcdf_le_six n) (hw_nn (n + 1))
  have hsum_rhs : HasSum (fun n : ℕ ↦
      w n * cdf (chiSquaredMeasure 6) 5 +
        (if n = 0 then
          w 0 * (cdf (chiSquaredMeasure 4) 5 - cdf (chiSquaredMeasure 6) 5)
        else 0))
      (cdf (chiSquaredMeasure 6) 5 +
        w 0 * (cdf (chiSquaredMeasure 4) 5 - cdf (chiSquaredMeasure 6) 5)) := by
    have h1 : HasSum (fun n : ℕ ↦ w n * cdf (chiSquaredMeasure 6) 5)
        (1 * cdf (chiSquaredMeasure 6) 5) := hpois.mul_right _
    rw [one_mul] at h1
    exact h1.add
      (hasSum_ite_eq 0 (w 0 * (cdf (chiSquaredMeasure 4) 5 - cdf (chiSquaredMeasure 6) 5)))
  have hle_bound : cdf (noncentralChiSquaredMeasure 4 4) 5 ≤
      cdf (chiSquaredMeasure 6) 5 +
        w 0 * (cdf (chiSquaredMeasure 4) 5 - cdf (chiSquaredMeasure 6) 5) :=
    hasSum_le hterm_le hsum hsum_rhs
  have hw0 : w 0 = Real.exp (-2) := by dsimp only [w]; norm_num
  rw [hw0, cdf_chiSquared_four_five, cdf_chiSquared_six_five] at hle_bound
  have hexp_bound := exp_five_halves_bounds.2
  have hexp_neg2 := exp_neg_two_lt_four_div_twenty_five
  have hexp_pos := Real.exp_pos (5 / 2)
  have hstrict : 1 - (53 / 8 : ℝ) * Real.exp (-(5 / 2)) +
      Real.exp (-2) * (1 - (7 / 2 : ℝ) * Real.exp (-(5 / 2)) -
        (1 - (53 / 8 : ℝ) * Real.exp (-(5 / 2)))) < 1 / 2 := by
    have hrew : 1 - (53 / 8 : ℝ) * Real.exp (-(5 / 2)) +
        Real.exp (-2) * (1 - (7 / 2 : ℝ) * Real.exp (-(5 / 2)) -
          (1 - (53 / 8 : ℝ) * Real.exp (-(5 / 2)))) =
        1 - (53 / 8 - 25 / 8 * Real.exp (-2)) * (Real.exp (5 / 2))⁻¹ := by
      rw [Real.exp_neg]; ring
    rw [hrew]
    have hnum_gt : (49 / 8 : ℝ) < 53 / 8 - 25 / 8 * Real.exp (-2) := by linarith
    have hinv_gt : (49 / 4 : ℝ)⁻¹ < (Real.exp (5 / 2))⁻¹ :=
      inv_strictAnti₀ hexp_pos hexp_bound
    have hprod_gt : (1 / 2 : ℝ) < (53 / 8 - 25 / 8 * Real.exp (-2)) * (Real.exp (5 / 2))⁻¹ := by
      calc (1 / 2 : ℝ) = (49 / 8) * (49 / 4 : ℝ)⁻¹ := by norm_num
        _ < (53 / 8 - 25 / 8 * Real.exp (-2)) * (Real.exp (5 / 2))⁻¹ :=
          mul_lt_mul'' hnum_gt hinv_gt (by norm_num) (by norm_num)
    linarith
  exact hle_bound.trans_lt hstrict

/-- **Non-degenerate multi-slot inhabitation witness**:
for $M = 4$, $q = 2$, $\mathsf{Q} = 2$, $B = 4$, $\nu = 5$, $n_0 = 2$, and constant per-beam power
$b \equiv 4$, `IsPosteriorPowerFeasible` holds, both $P_{\mathrm{FA}} < 1/2$ and
$P_{\mathrm{MD}} < 1/2$ hold at every stage, and $0 \le R_{\mathrm{s}} \le \log 4$. -/
theorem exists_nondegenerate_posteriorCodedScheme :
    ∃ (n₀ : ℕ) (b : ∀ j : Fin 2, (Fin j.1 → Bool) → ℝ≥0),
      1 ≤ n₀ ∧ n₀ ≤ 4 / 2 ∧
      IsPosteriorPowerFeasible 4 2 5 4 n₀ b ∧
      (∀ (j : Fin 2) (z : Fin j.1 → Bool) (t : Bool),
        binaryFeedbackTransition 2 5 (b j z) (!t) t < 1 / 2 ∧
          (1 / 2 : ℝ) < binaryFeedbackTransition 2 5 (b j z) t t) ∧
      0 ≤ posteriorCodedSensingRate 4 2 5 n₀ b ∧
      posteriorCodedSensingRate 4 2 5 n₀ b ≤ Real.log 4 := by
  let b : ∀ j : Fin 2, (Fin j.1 → Bool) → ℝ≥0 := fun _ _ ↦ 4
  refine ⟨2, b, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [isPosteriorPowerFeasible_iff]
    intro j
    fin_cases j
    · rw [slotExpectedProbingEnergy_zero (by decide) 2 5 (by decide) 2 b]
      have hsemi : semiBisectionBeamCount 2 4 = 2 := by decide
      rw [hsemi]
      norm_num [b]
    · rw [slotExpectedProbingEnergy_def]
      have hsemi_z : ∀ z : Fin 1 → Bool,
          semiBisectionBeamCount 2 (candidateCountSeq 4 2 z) = 1 := by decide
      simp_rw [hsemi_z, Nat.cast_one, one_mul]
      dsimp only [b]
      rw [Finset.sum_comm]
      have hinner : ∀ t : Fin 1 → Bool,
          (∑ x : Fin 1 → Bool,
            ((4 : ℝ≥0) : ℝ) * ((candidateCountSeq 4 2 t : ℝ) / ((4 : ℕ) : ℝ)) *
              pathFeedbackTransition 2 5 (fun (_ : Fin 1) _ ↦ (4 : ℝ≥0)) x t) =
            ((4 : ℝ≥0) : ℝ) * ((candidateCountSeq 4 2 t : ℝ) / ((4 : ℕ) : ℝ)) := by
        intro t
        simp_rw [← Finset.mul_sum, sum_pathFeedbackTransition, mul_one]
      have hsum_eq :
          (∑ t : Fin 1 → Bool, ∑ x : Fin 1 → Bool,
            ((4 : ℝ≥0) : ℝ) * ((candidateCountSeq 4 2 t : ℝ) / ((4 : ℕ) : ℝ)) *
              pathFeedbackTransition 2 5 (fun (_ : Fin 1) _ ↦ (4 : ℝ≥0)) x t) =
            ((4 : ℝ≥0) : ℝ) := by
        simp_rw [hinner, ← Finset.mul_sum]
        rw [sum_candidateCountSeq_div_eq_one (by decide : 0 < 4) 2 1, mul_one]
      rw [hsum_eq]
      norm_num
  · intro j z t
    dsimp only [b]
    have hFA := pFA_two_five_lt_one_half
    have hMD := pMD_two_five_four_lt_one_half
    have hcomp := binaryFeedbackTransition_self_eq_one_sub_not 2 5 4 t
    cases t
    · simp only [Bool.not_false] at hcomp ⊢
      exact ⟨hFA, by linarith⟩
    · simp only [Bool.not_true] at hcomp ⊢
      exact ⟨hMD, by linarith⟩
  · exact posteriorCodedSensingRate_nonneg 4 2 5 2 b
  · simpa using posteriorCodedSensingRate_le_log 4 2 5 2 b

private lemma two_slot_const_power_posteriorCodedSensingRate_eq (q : ℕ) (ν : ℝ) (b₀ : ℝ≥0) :
    posteriorCodedSensingRate 4 q ν 2 (fun (_ : Fin 2) _ ↦ b₀) =
      2 * posteriorCodedSensingRate 4 q ν 2 (fun (_ : Fin 1) _ ↦ b₀) := by
  have hcand2 : ∀ t : Fin 2 → Bool, candidateCountSeq 4 2 t = 1 := by decide
  have hcand1 : ∀ t : Fin 1 → Bool, candidateCountSeq 4 2 t = 2 := by decide
  set W : Bool → Bool → ℝ := binaryFeedbackTransition q ν b₀
  have hW_nn : ∀ z t, 0 ≤ W z t := fun z t ↦ binaryFeedbackTransition_nonneg q ν b₀ z t
  have hpath2 : ∀ z t : Fin 2 → Bool,
      pathFeedbackTransition q ν (fun (_ : Fin 2) _ ↦ b₀) z t = W (z 0) (t 0) * W (z 1) (t 1) := by
    intro z t
    rw [pathFeedbackTransition_def, Fin.prod_univ_two]
  have hpath1 : ∀ z t : Fin 1 → Bool,
      pathFeedbackTransition q ν (fun (_ : Fin 1) _ ↦ b₀) z t = W (z 0) (t 0) := by
    intro z t
    rw [pathFeedbackTransition_def, Fin.prod_univ_one]
  let e2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun b i ↦ if i = 0 then b.1 else b.2
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  have h1_eq : posteriorCodedSensingRate 4 q ν 2 (fun (_ : Fin 1) _ ↦ b₀) =
      ∑ z₀ : Bool, ∑ t₀ : Bool,
        (1 / 2 : ℝ) * W z₀ t₀ * Real.log ((2 * W z₀ t₀) / ∑ t' : Bool, W z₀ t') := by
    rw [posteriorCodedSensingRate_def, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    change ((candidateCountSeq 4 2 (fun _ : Fin 1 ↦ t₀) : ℝ) / (4 : ℝ)) *
        pathFeedbackTransition q ν (fun (_ : Fin 1) _ ↦ b₀) (fun _ ↦ z₀) (fun _ ↦ t₀) *
        Real.log (((4 : ℝ) *
          pathFeedbackTransition q ν (fun (_ : Fin 1) _ ↦ b₀) (fun _ ↦ z₀) (fun _ ↦ t₀)) /
          ∑ t' : Fin 1 → Bool,
            (candidateCountSeq 4 2 t' : ℝ) *
              pathFeedbackTransition q ν (fun (_ : Fin 1) _ ↦ b₀) (fun _ ↦ z₀) t') = _
    have hden : (∑ t' : Fin 1 → Bool,
        (candidateCountSeq 4 2 t' : ℝ) *
          pathFeedbackTransition q ν (fun (_ : Fin 1) _ ↦ b₀) (fun _ ↦ z₀) t') =
        2 * ∑ t' : Bool, W z₀ t' := by
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      change (candidateCountSeq 4 2 (fun _ : Fin 1 ↦ t') : ℝ) *
        pathFeedbackTransition q ν (fun (_ : Fin 1) _ ↦ b₀) (fun _ ↦ z₀) (fun _ ↦ t') = _
      rw [hcand1, hpath1]
      norm_num
    rw [hcand1, hpath1, hden, Nat.cast_ofNat]
    have hfrac : (4 : ℝ) * W z₀ t₀ / (2 * ∑ t' : Bool, W z₀ t') =
        2 * W z₀ t₀ / ∑ t' : Bool, W z₀ t' := by
      calc (4 : ℝ) * W z₀ t₀ / (2 * ∑ t' : Bool, W z₀ t')
          = (2 * (2 * W z₀ t₀)) / (2 * ∑ t' : Bool, W z₀ t') := by ring
        _ = 2 * W z₀ t₀ / ∑ t' : Bool, W z₀ t' :=
          mul_div_mul_left _ _ (by norm_num)
    rw [hfrac]
    ring
  rw [posteriorCodedSensingRate_def, ← e2.sum_comp]
  simp_rw [← e2.sum_comp]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hden2 : ∀ z₀ z₁ : Bool,
      (∑ u₀ : Bool, ∑ u₁ : Bool,
        (candidateCountSeq 4 2 (e2 (u₀, u₁)) : ℝ) *
          pathFeedbackTransition q ν (fun (_ : Fin 2) _ ↦ b₀) (e2 (z₀, z₁)) (e2 (u₀, u₁))) =
      (∑ u₀ : Bool, W z₀ u₀) * ∑ u₁ : Bool, W z₁ u₁ := by
    intro z₀ z₁
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u₁ _ ↦ by simp [hcand2, hpath2, e2]
  have hterm2 : ∀ z₀ z₁ t₀ t₁ : Bool,
      ((1 : ℝ) / 4) * (W z₀ t₀ * W z₁ t₁) *
        Real.log ((4 * (W z₀ t₀ * W z₁ t₁)) /
          ((∑ u₀ : Bool, W z₀ u₀) * ∑ u₁ : Bool, W z₁ u₁)) =
      (1 / 2 : ℝ) * W z₁ t₁ *
        ((1 / 2 : ℝ) * W z₀ t₀ * Real.log ((2 * W z₀ t₀) / ∑ u₀ : Bool, W z₀ u₀)) +
      (1 / 2 : ℝ) * W z₀ t₀ *
        ((1 / 2 : ℝ) * W z₁ t₁ * Real.log ((2 * W z₁ t₁) / ∑ u₁ : Bool, W z₁ u₁)) := by
    intro z₀ z₁ t₀ t₁
    by_cases hw0 : W z₀ t₀ = 0
    · simp [hw0]
    by_cases hw1 : W z₁ t₁ = 0
    · simp [hw1]
    have hp0 : 0 < W z₀ t₀ := lt_of_le_of_ne (hW_nn z₀ t₀) (Ne.symm hw0)
    have hp1 : 0 < W z₁ t₁ := lt_of_le_of_ne (hW_nn z₁ t₁) (Ne.symm hw1)
    have hS0 : 0 < ∑ u₀ : Bool, W z₀ u₀ :=
      lt_of_lt_of_le hp0 (Finset.single_le_sum (fun u _ ↦ hW_nn z₀ u) (Finset.mem_univ t₀))
    have hS1 : 0 < ∑ u₁ : Bool, W z₁ u₁ :=
      lt_of_lt_of_le hp1 (Finset.single_le_sum (fun u _ ↦ hW_nn z₁ u) (Finset.mem_univ t₁))
    have hsplit_arg : (4 * (W z₀ t₀ * W z₁ t₁)) /
        ((∑ u₀ : Bool, W z₀ u₀) * ∑ u₁ : Bool, W z₁ u₁) =
        ((2 * W z₀ t₀) / ∑ u₀ : Bool, W z₀ u₀) * ((2 * W z₁ t₁) / ∑ u₁ : Bool, W z₁ u₁) := by
      field_simp [hS0.ne', hS1.ne']
      ring
    rw [hsplit_arg, Real.log_mul (div_pos (by linarith) hS0).ne' (div_pos (by linarith) hS1).ne']
    ring
  have hlhs_simp :
      (∑ z₀ : Bool, ∑ z₁ : Bool, ∑ t₀ : Bool, ∑ t₁ : Bool,
        ((candidateCountSeq 4 2 (e2 (t₀, t₁)) : ℝ) / ((4 : ℕ) : ℝ)) *
          pathFeedbackTransition q ν (fun (_ : Fin 2) _ ↦ b₀) (e2 (z₀, z₁)) (e2 (t₀, t₁)) *
          Real.log ((((4 : ℕ) : ℝ) *
            pathFeedbackTransition q ν (fun (_ : Fin 2) _ ↦ b₀) (e2 (z₀, z₁)) (e2 (t₀, t₁))) /
            ∑ u₀ : Bool, ∑ u₁ : Bool,
              (candidateCountSeq 4 2 (e2 (u₀, u₁)) : ℝ) *
                pathFeedbackTransition q ν (fun (_ : Fin 2) _ ↦ b₀)
                  (e2 (z₀, z₁)) (e2 (u₀, u₁)))) =
      ∑ z₀ : Bool, ∑ z₁ : Bool, ∑ t₀ : Bool, ∑ t₁ : Bool,
        ((1 : ℝ) / 4) * (W z₀ t₀ * W z₁ t₁) *
          Real.log ((4 * (W z₀ t₀ * W z₁ t₁)) /
            ((∑ u₀ : Bool, W z₀ u₀) * ∑ u₁ : Bool, W z₁ u₁)) := by
    refine Finset.sum_congr rfl fun z₀ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦
      Finset.sum_congr rfl fun t₀ _ ↦ Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [hden2 z₀ z₁]
    simp [hcand2, hpath2, e2]
  rw [hlhs_simp]
  simp_rw [hterm2, Finset.sum_add_distrib]
  have hsumW : ∀ t : Bool, (∑ z : Bool, W z t) = 1 := fun t ↦
    sum_binaryFeedbackTransition q ν b₀ t
  have hsum_wt : (∑ z : Bool, ∑ t : Bool, (1 / 2 : ℝ) * W z t) = 1 := by
    rw [Finset.sum_comm]
    have h_inner : ∀ t : Bool, (∑ z : Bool, (1 / 2 : ℝ) * W z t) = 1 / 2 := fun t ↦ by
      rw [← Finset.mul_sum, hsumW t, mul_one]
    simp_rw [h_inner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  let f : Bool → Bool → ℝ := fun z t ↦
    (1 / 2 : ℝ) * W z t * Real.log ((2 * W z t) / ∑ u : Bool, W z u)
  have hfirst :
      (∑ z₀ : Bool, ∑ z₁ : Bool, ∑ t₀ : Bool, ∑ t₁ : Bool,
        (1 / 2 : ℝ) * W z₁ t₁ * f z₀ t₀) =
      ∑ z₀ : Bool, ∑ t₀ : Bool, f z₀ t₀ := by
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    rw [← Finset.sum_mul, hsum_wt, one_mul]
  have hsecond :
      (∑ z₀ : Bool, ∑ z₁ : Bool, ∑ t₀ : Bool, ∑ t₁ : Bool,
        (1 / 2 : ℝ) * W z₀ t₀ * f z₁ t₁) =
      ∑ z₁ : Bool, ∑ t₁ : Bool, f z₁ t₁ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    have hpull : ∀ z₀ : Bool,
        (∑ t₀ : Bool, (1 / 2 : ℝ) * W z₀ t₀ * ∑ t₁ : Bool, f z₁ t₁) =
          (∑ t₀ : Bool, (1 / 2 : ℝ) * W z₀ t₀) * ∑ t₁ : Bool, f z₁ t₁ :=
      fun _ ↦ (Finset.sum_mul _ _ _).symm
    simp_rw [hpull]
    rw [← Finset.sum_mul, hsum_wt, one_mul]
  change (∑ z₀ : Bool, ∑ z₁ : Bool, ∑ t₀ : Bool, ∑ t₁ : Bool,
      (1 / 2 : ℝ) * W z₁ t₁ * f z₀ t₀) +
    (∑ z₀ : Bool, ∑ z₁ : Bool, ∑ t₀ : Bool, ∑ t₁ : Bool,
      (1 / 2 : ℝ) * W z₀ t₀ * f z₁ t₁) = _
  rw [hfirst, hsecond, ← h1_eq]
  ring

private lemma binEntropy_ge_four_sevenths {p : ℝ} (hp0 : 9 / 20 ≤ p) (hp1 : p ≤ 11 / 20) :
    (4 / 7 : ℝ) ≤ Real.binEntropy p := by
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_le : 1 - p ≤ 11 / 20 := by linarith
  have hexp_lt : Real.exp 4 < (20 / 11 : ℝ) ^ 7 := by
    have hlt := Real.exp_one_lt_d9
    have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [he4]
    have hpow : Real.exp 1 ^ 4 < (2.7183 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7183 : ℝ) ^ 4 < (20 / 11 : ℝ) ^ 7 by norm_num]
  have hlog_gt : (4 / 7 : ℝ) < -Real.log (11 / 20) := by
    have h1 := Real.log_lt_log (Real.exp_pos 4) hexp_lt
    rw [Real.log_exp, Real.log_pow,
      show (20 / 11 : ℝ) = (11 / 20 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
    push_cast at h1
    linarith
  have hp_log : (4 / 7 : ℝ) * p ≤ Real.negMulLog p := by
    have hle := Real.log_le_log hp_pos hp1
    rw [Real.negMulLog]
    nlinarith
  have h1p_log : (4 / 7 : ℝ) * (1 - p) ≤ Real.negMulLog (1 - p) := by
    have hle := Real.log_le_log h1p_pos h1p_le
    rw [Real.negMulLog]
    nlinarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

private lemma binEntropy_le_one_fifth_of_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 20) :
    Real.binEntropy u ≤ 1 / 5 := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  have hexp3_gt : (20 : ℝ) < Real.exp 3 := by
    have hgt := Real.exp_one_gt_d9
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [he3]
    have hpow : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    linarith [show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]
  have hlog20_lt : Real.log 20 < 3 := by
    have h := Real.log_lt_log (by norm_num) hexp3_gt
    rwa [Real.log_exp] at h
  have h1 : Real.negMulLog u ≤ 3 / 20 := by
    have hinv_le := Real.log_le_sub_one_of_pos (show 0 < 1 / (20 * u) by positivity)
    have hlog_eq : Real.log (1 / (20 * u)) = -Real.log 20 - Real.log u := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hu_pos.ne']
      ring
    rw [hlog_eq] at hinv_le
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : -Real.log u ≤ 2 + 1 / (20 * u)) hu_pos.le
    have hrhs : u * (2 + 1 / (20 * u)) = 2 * u + 1 / 20 := by
      field_simp [hu_pos.ne']
    rw [Real.negMulLog]
    linarith
  have h2 : Real.negMulLog (1 - u) ≤ 1 / 20 := by
    have h1u_pos : 0 < 1 - u := by linarith
    have hinv_le := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - u) by positivity)
    rw [one_div, Real.log_inv] at hinv_le
    have hmul := mul_le_mul_of_nonneg_left hinv_le h1u_pos.le
    have hrhs : (1 - u) * ((1 - u)⁻¹ - 1) = u := by
      field_simp [h1u_pos.ne']
      ring
    rw [Real.negMulLog]
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

private lemma pFA_one_six_le_one_twentieth :
    binaryFeedbackTransition 1 6 32 true false ≤ 1 / 20 := by
  rw [binaryFeedbackTransition_true_false, show (2 : ℝ) * (1 : ℕ) = 2 by norm_num,
    chiSquaredMeasure_two, cdf_expMeasure_eq (by norm_num)]
  split_ifs with h0
  · rw [show -(1 / 2 * (6 : ℝ)) = -3 by norm_num, sub_sub_cancel, Real.exp_neg]
    have hgt := Real.exp_one_gt_d9
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h20 : (1 / 20 : ℝ)⁻¹ ≤ Real.exp 3 := by
      rw [he3]
      have hpow : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      linarith [show (1 / 20 : ℝ)⁻¹ < (2.718 : ℝ) ^ 3 by norm_num]
    exact (inv_le_comm₀ (Real.exp_pos 3) (by norm_num)).2 h20
  · exact absurd (by norm_num : (0 : ℝ) ≤ 6) h0

private lemma hasSum_ite_range (w : ℕ → ℝ) (k : ℕ) :
    HasSum (fun n : ℕ ↦ if n ∈ Finset.range k then w n else 0) (∑ n ∈ Finset.range k, w n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfn : (fun n : ℕ ↦ if n ∈ Finset.range (k + 1) then w n else 0) =
        fun n : ℕ ↦ (if n ∈ Finset.range k then w n else 0) + (if n = k then w k else 0) := by
      ext n
      by_cases hnk : n = k
      · subst hnk; simp
      · have hmem : n ∈ Finset.range (k + 1) ↔ n ∈ Finset.range k := by
          simp only [Finset.mem_range]; omega
        by_cases hm : n ∈ Finset.range k <;> simp [hmem, hm, hnk]
    rw [hfn, Finset.sum_range_succ]
    exact ih.add (hasSum_ite_eq k (w k))

private lemma pMD_one_six_thirty_two_le_one_twentieth :
    binaryFeedbackTransition 1 6 32 false true ≤ 1 / 20 := by
  rw [binaryFeedbackTransition_false_true, show (2 : ℝ) * (1 : ℕ) = 2 by norm_num]
  have hsum := hasSum_cdf_noncentralChiSquaredMeasure (k := 2) (by norm_num) 32 6
  let w : ℕ → ℝ := fun n ↦ Real.exp (-(32 : ℝ) / 2) * ((32 : ℝ) / 2) ^ n / (n.factorial : ℝ)
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by dsimp only [w]; positivity
  have hpois : HasSum w 1 := by
    have hexp : HasSum (fun n : ℕ ↦ ((32 : ℝ) / 2) ^ n / (n.factorial : ℝ))
        (Real.exp ((32 : ℝ) / 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((32 : ℝ) / 2)
    have hmul := hexp.mul_left (Real.exp (-(32 : ℝ) / 2))
    rwa [← Real.exp_add, show -(32 : ℝ) / 2 + 32 / 2 = 0 by ring, Real.exp_zero,
      show (fun n : ℕ ↦ Real.exp (-(32 : ℝ) / 2) * (((32 : ℝ) / 2) ^ n / (n.factorial : ℝ))) =
        w by ext n; dsimp [w]; ring] at hmul
  have hcdf14 : cdf (chiSquaredMeasure 14) 6 = 1 - (1553 / 80 : ℝ) * Real.exp (-3) := by
    rw [cdf_chiSquaredMeasure_eq (by norm_num)]
    have hshape : (14 : ℝ) / 2 = ((7 : ℕ) : ℝ) := by norm_num
    rw [hshape, regularizedGamma_natCast (by decide) (by positivity)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two]
    norm_num [Nat.factorial]
    ring
  have hcdf_le : ∀ n : ℕ, 6 ≤ n →
      cdf (chiSquaredMeasure (2 + 2 * (n : ℝ))) 6 ≤ cdf (chiSquaredMeasure 14) 6 := fun n hn ↦ by
    have hn_r : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    rw [← noncentralChiSquaredMeasure_zero_noncentrality (2 + 2 * (n : ℝ)),
      ← noncentralChiSquaredMeasure_zero_noncentrality 14]
    exact cdf_noncentralChiSquaredMeasure_le (by norm_num) (by linarith) le_rfl 6
  have hterm_le : ∀ n : ℕ,
      w n * cdf (chiSquaredMeasure (2 + 2 * (n : ℝ))) 6 ≤
        w n * cdf (chiSquaredMeasure 14) 6 + if n ∈ Finset.range 6 then w n else 0 := fun n ↦ by
    by_cases hn : n ∈ Finset.range 6
    · simp only [hn, ↓reduceIte]
      have hk : (0 : ℝ) ≤ 2 + 2 * (n : ℝ) := by positivity
      let _ := isProbabilityMeasure_chiSquaredMeasure hk
      have hcdf1 : cdf (chiSquaredMeasure (2 + 2 * (n : ℝ))) 6 ≤ 1 := cdf_le_one _ _
      have hcdf14_nn : 0 ≤ cdf (chiSquaredMeasure 14) 6 := by
        let _ := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 14)
        exact cdf_nonneg _ _
      nlinarith [hw_nn n]
    · simp only [hn, ↓reduceIte, add_zero]
      have hn6 : 6 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.1 hn)
      exact mul_le_mul_of_nonneg_left (hcdf_le n hn6) (hw_nn n)
  have hfin_hasSum : HasSum (fun n : ℕ ↦ if n ∈ Finset.range 6 then w n else 0)
      (∑ n ∈ Finset.range 6, w n) :=
    hasSum_ite_range w 6
  have hsum_rhs : HasSum
      (fun n : ℕ ↦ w n * cdf (chiSquaredMeasure 14) 6 + if n ∈ Finset.range 6 then w n else 0)
      (cdf (chiSquaredMeasure 14) 6 + ∑ n ∈ Finset.range 6, w n) := by
    have h1 := hpois.mul_right (cdf (chiSquaredMeasure 14) 6)
    rw [one_mul] at h1
    exact h1.add hfin_hasSum
  have hle_tot : cdf (noncentralChiSquaredMeasure 2 32) 6 ≤
      cdf (chiSquaredMeasure 14) 6 + ∑ n ∈ Finset.range 6, w n :=
    hasSum_le hterm_le hsum hsum_rhs
  have hexp3_lt : Real.exp 3 < 2009 / 100 := by
    have hlt := Real.exp_one_lt_d9
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [he3]
    have hpow : Real.exp 1 ^ 3 < (2.7183 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7183 : ℝ) ^ 3 < 2009 / 100 by norm_num]
  have hcdf14_lt : cdf (chiSquaredMeasure 14) 6 < 1 / 25 := by
    rw [hcdf14, Real.exp_neg]
    have hinv_gt : (2009 / 100 : ℝ)⁻¹ < (Real.exp 3)⁻¹ :=
      inv_strictAnti₀ (Real.exp_pos 3) hexp3_lt
    linarith [mul_lt_mul_of_pos_left hinv_gt (by norm_num : (0 : ℝ) < 1553 / 80)]
  have htail_lt : (∑ n ∈ Finset.range 6, w n) < 1 / 100 := by
    have hsum6 : (∑ n ∈ Finset.range 6, w n) = (184447 / 15 : ℝ) * Real.exp (-16) := by
      simp only [w, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.factorial]
      ring
    rw [hsum6, Real.exp_neg]
    have hgt := Real.exp_one_gt_d9
    have he16 : Real.exp 16 = Real.exp 1 ^ 16 := by
      rw [show (16 : ℝ) = (16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have hexp16_gt : (2000000 : ℝ) < Real.exp 16 := by
      rw [he16]
      have hpow : (5 / 2 : ℝ) ^ 16 < Real.exp 1 ^ 16 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      linarith [show (2000000 : ℝ) < (5 / 2 : ℝ) ^ 16 by norm_num]
    have hinv_lt : (Real.exp 16)⁻¹ < (2000000 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hexp16_gt
    linarith [mul_lt_mul_of_pos_left hinv_lt (by norm_num : (0 : ℝ) < 184447 / 15)]
  linarith

/-- **Multi-slot ($\mathsf{Q} = 2$) closed-loop vs. Proposition 1 rate separation**:
at $M = 4$, $q = 1$, $\mathsf{Q} = 2$, $\nu = 6$, $B = 64$, $n_0 = 2$, and constant per-beam power
$b \equiv 32$, all standing hypotheses hold ($\nu \ge 2 q$, $P_{\mathrm{FA}} < 1/2$,
$P_{\mathrm{MD}} < 1/2$, `IsPosteriorPowerFeasible`, and `closedLoopProbingPolicy` belongs to
`admissibleMarginalPolicies`), yet every two-slot policy $\pi$ whose slot-2 action has disjoint
support between $Z_1 = \mathrm{true}$ and $Z_1 = \mathrm{false}$ (in particular
`closedLoopProbingPolicy`) satisfies
`blockSensingRate 4 K π ≤ log 2 < posteriorCodedSensingRate 4 1 6 2 b`. -/
theorem exists_multiSlot_closedLoop_lt_posteriorCodedSensingRate :
    let b : ∀ j : Fin 2, (Fin j.1 → Bool) → ℝ≥0 := fun _ _ ↦ 32
    let K : Finset (Fin 4) × Unit → Fin 4 → PMF Bool :=
      fun eb s ↦ probedBeamChannelKernel 1 6 (eb.1, 32) s
    let cost : Finset (Fin 4) × Unit → ℝ := fun eb ↦ (eb.1.card : ℝ) * 32
    let π₀ := closedLoopProbingPolicy 4 2 (Q := 2) (fun _ _ ↦ ())
    IsPosteriorPowerFeasible 4 1 6 64 2 b ∧
      (∀ (j : Fin 2) (z : Fin j.1 → Bool) (t : Bool),
        binaryFeedbackTransition 1 6 (b j z) (!t) t < 1 / 2 ∧
          (1 / 2 : ℝ) < binaryFeedbackTransition 1 6 (b j z) t t) ∧
      π₀ ∈ admissibleMarginalPolicies 4 2 K cost ((1 : ℕ) * 64) ∧
      blockSensingRate 4 K π₀ ≤ Real.log 2 ∧
      Real.log 2 < posteriorCodedSensingRate 4 1 6 2 b ∧
      blockSensingRate 4 K π₀ < posteriorCodedSensingRate 4 1 6 2 b := by
  let b : ∀ j : Fin 2, (Fin j.1 → Bool) → ℝ≥0 := fun _ _ ↦ 32
  let K : Finset (Fin 4) × Unit → Fin 4 → PMF Bool :=
    fun eb s ↦ probedBeamChannelKernel 1 6 (eb.1, 32) s
  let cost : Finset (Fin 4) × Unit → ℝ := fun eb ↦ (eb.1.card : ℝ) * 32
  let π₀ := closedLoopProbingPolicy 4 2 (Q := 2) (fun _ _ ↦ ())
  have hFA_le := pFA_one_six_le_one_twentieth
  have hMD_le := pMD_one_six_thirty_two_le_one_twentieth
  have hFA_nn := binaryFeedbackTransition_nonneg 1 6 32 true false
  have hMD_nn := binaryFeedbackTransition_nonneg 1 6 32 false true
  have hpow : IsPosteriorPowerFeasible 4 1 6 64 2 b := by
    rw [isPosteriorPowerFeasible_iff]
    intro j
    fin_cases j
    · rw [slotExpectedProbingEnergy_zero (by decide) 1 6 (by decide) 2 b]
      have hsemi : semiBisectionBeamCount 2 4 = 2 := by decide
      rw [hsemi]
      norm_num [b]
    · rw [slotExpectedProbingEnergy_def]
      have hsemi_z : ∀ z : Fin 1 → Bool,
          semiBisectionBeamCount 2 (candidateCountSeq 4 2 z) = 1 := by decide
      simp_rw [hsemi_z, Nat.cast_one, one_mul]
      dsimp only [b]
      rw [Finset.sum_comm]
      have hinner : ∀ t : Fin 1 → Bool,
          (∑ x : Fin 1 → Bool,
            ((32 : ℝ≥0) : ℝ) * ((candidateCountSeq 4 2 t : ℝ) / ((4 : ℕ) : ℝ)) *
              pathFeedbackTransition 1 6 (fun (_ : Fin 1) _ ↦ (32 : ℝ≥0)) x t) =
            ((32 : ℝ≥0) : ℝ) * ((candidateCountSeq 4 2 t : ℝ) / ((4 : ℕ) : ℝ)) := fun t ↦ by
        simp_rw [← Finset.mul_sum, sum_pathFeedbackTransition, mul_one]
      simp_rw [hinner, ← Finset.mul_sum]
      rw [sum_candidateCountSeq_div_eq_one (by decide : 0 < 4) 2 1, mul_one]
      norm_num
  have hthresh : ∀ (j : Fin 2) (z : Fin j.1 → Bool) (t : Bool),
      binaryFeedbackTransition 1 6 (b j z) (!t) t < 1 / 2 ∧
        (1 / 2 : ℝ) < binaryFeedbackTransition 1 6 (b j z) t t := fun j z t ↦ by
    dsimp only [b]
    have hcomp := binaryFeedbackTransition_self_eq_one_sub_not 1 6 32 t
    cases t
    · simp only [Bool.not_false] at hcomp ⊢
      exact ⟨by linarith, by linarith⟩
    · simp only [Bool.not_true] at hcomp ⊢
      exact ⟨by linarith, by linarith⟩
  have hcost_le : ∀ eb : Finset (Fin 4) × Unit, cost eb ≤ 64 * 2 := fun eb ↦ by
    have hcard : eb.1.card ≤ 4 := by simpa using eb.1.card_le_univ
    have hcard_r : (eb.1.card : ℝ) ≤ 4 := Nat.cast_le.2 hcard
    dsimp [cost]
    linarith
  have hmem_adm : π₀ ∈ admissibleMarginalPolicies 4 2 K cost ((1 : ℕ) * 64) := by
    have hadm_hist : π₀ ∈ admissibleHistoryPolicies 2
        (admissibleStagePolicies cost ((1 : ℕ) * 64)) := by
      rw [mem_admissibleHistoryPolicies_iff]
      intro j x_prev z_prev
      rw [mem_admissibleStagePolicies_iff]
      dsimp only [π₀]
      rw [closedLoopProbingPolicy_apply]
      set B_prev := trueAlignmentCandidateSet (fun k ↦ (x_prev k).1) z_prev
      set x_sel : Finset (Fin 4) × Unit :=
        (selectLowestBeams (semiBisectionBeamCount 2 B_prev.card) B_prev, ())
      rw [Finset.sum_eq_single x_sel]
      · rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, one_mul]
        have hcard_sel : x_sel.1.card = semiBisectionBeamCount 2 B_prev.card :=
          card_selectLowestBeams _ _ (semiBisectionBeamCount_le 2 _)
        have hle2 : semiBisectionBeamCount 2 B_prev.card ≤ 2 := by
          rw [semiBisectionBeamCount_def]
          split_ifs <;> omega
        have hle2_r : (x_sel.1.card : ℝ) ≤ 2 := by
          rw [hcard_sel]
          exact Nat.cast_le.2 hle2
        dsimp [cost]
        push_cast
        linarith
      · intro x _ hx
        rw [PMF.pure_apply, ite_eq_right hx, ENNReal.toReal_zero, zero_mul]
      · intro hx
        exact absurd (Finset.mem_univ x_sel) hx
    exact admissibleHistoryPolicies_subset_admissibleMarginalPolicies K cost _ hadm_hist
  have hdisj : ∀ x₀ x₁ : Finset (Fin 4) × Unit,
      π₀ 1 (fun _ ↦ x₀) (fun _ ↦ true) x₁ ≠ 0 → π₀ 1 (fun _ ↦ x₀) (fun _ ↦ false) x₁ = 0 := by
    intro x₀ x₁ ht_ne
    dsimp only [π₀] at ht_ne ⊢
    rw [closedLoopProbingPolicy_apply, PMF.pure_apply] at ht_ne ⊢
    split_ifs at ht_ne with hxt
    · subst hxt
      refine ite_eq_right fun hxf ↦ ?_
      have heq_set : selectLowestBeams (semiBisectionBeamCount 2
            (trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun _ ↦ false)).card)
            (trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun _ ↦ false)) =
          selectLowestBeams (semiBisectionBeamCount 2
            (trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun _ ↦ true)).card)
            (trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun _ ↦ true)) :=
        (congrArg Prod.fst hxf).symm
      let Bt := trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun _ ↦ true)
      let Bf := trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun _ ↦ false)
      have hdisj_B : Disjoint Bt Bf :=
        disjoint_trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun h ↦ by
          have := congrFun h 0; simp at this)
      have hsum_B : Bt.card + Bf.card = 4 := by
        have h := sum_card_trueAlignmentCandidateSet (E := fun _ : Fin 1 ↦ x₀.1)
        rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool] at h
        exact h
      rcases Nat.eq_zero_or_pos Bt.card with hBt0 | hBt_pos
      · have hBf4 : Bf.card = 4 := by omega
        have hcard_f : (selectLowestBeams (semiBisectionBeamCount 2 Bf.card) Bf).card = 2 := by
          rw [card_selectLowestBeams _ _ (semiBisectionBeamCount_le 2 _), hBf4]
          decide
        have hcard_t : (selectLowestBeams (semiBisectionBeamCount 2 Bt.card) Bt).card = 0 := by
          rw [hBt0, semiBisectionBeamCount_zero, selectLowestBeams_zero, Finset.card_empty]
        rw [heq_set, hcard_t] at hcard_f
        omega
      · have hcard_t_pos : 0 < (selectLowestBeams (semiBisectionBeamCount 2 Bt.card) Bt).card := by
          rw [card_selectLowestBeams _ _ (semiBisectionBeamCount_le 2 _)]
          exact semiBisectionBeamCount_pos 2 hBt_pos
        obtain ⟨m, hm⟩ := Finset.card_pos.1 hcard_t_pos
        have hm_Bt : m ∈ Bt := selectLowestBeams_subset _ _ hm
        have hm_Bf : m ∈ Bf := selectLowestBeams_subset _ _ (heq_set.symm ▸ hm)
        exact Finset.disjoint_left.1 hdisj_B hm_Bt hm_Bf
    · exact absurd rfl ht_ne
  have hrate_le : blockSensingRate 4 K π₀ ≤ Real.log 2 :=
    blockSensingRate_twoSlot_le_log_two_of_disjoint_support K π₀ hdisj
  have hprop1_gt : Real.log 2 < posteriorCodedSensingRate 4 1 6 2 b := by
    have h2_eq := two_slot_const_power_posteriorCodedSensingRate_eq 1 6 32
    have h1_closed := posteriorCodedSensingRate_singleSlot_eq (M := 4) (n₀ := 2)
      (by decide) (by decide) 1 6 (fun _ _ ↦ 32)
    dsimp only at h1_closed
    set pFA := binaryFeedbackTransition 1 6 32 true false
    set pMD := binaryFeedbackTransition 1 6 32 false true
    have havg : (((2 : ℕ) : ℝ) * (1 - pMD) + ((4 - 2 : ℕ) : ℝ) * pFA) / ((4 : ℕ) : ℝ) =
        ((1 - pMD) + pFA) / 2 := by norm_num; ring
    have hcond : (((2 : ℕ) : ℝ) * Real.binEntropy (1 - pMD) +
        ((4 - 2 : ℕ) : ℝ) * Real.binEntropy pFA) / ((4 : ℕ) : ℝ) =
        (Real.binEntropy pMD + Real.binEntropy pFA) / 2 := by
      rw [Real.binEntropy_one_sub]
      norm_num
      ring
    have hge1 : (4 / 7 : ℝ) ≤ Real.binEntropy (((1 - pMD) + pFA) / 2) :=
      binEntropy_ge_four_sevenths (by linarith) (by linarith)
    have hle_md : Real.binEntropy pMD ≤ 1 / 5 := binEntropy_le_one_fifth_of_le hMD_nn hMD_le
    have hle_fa : Real.binEntropy pFA ≤ 1 / 5 := binEntropy_le_one_fifth_of_le hFA_nn hFA_le
    have hlog2 := Real.log_two_lt_d9
    dsimp [b]
    rw [h2_eq, h1_closed, havg, hcond]
    linarith
  exact ⟨hpow, hthresh, hmem_adm, hrate_le, hprop1_gt, hrate_le.trans_lt hprop1_gt⟩

/-- **Multi-slot ($\mathsf{Q} = 2$) rate separation for the literal randomized uniform probing
policy (Section III-B, lines 736–737, Proposition 1)**:
at $M = 4$, $q = 1$, $\mathsf{Q} = 2$, $\nu = 6$, $B = 64$, $n_0 = 2$, and constant per-beam power
$b \equiv 32$ (realized on the physical GBP AWGN channel `gbpMatrixFeedbackPMF 3` via
`beamProbingMatrix (q := 1) eb.1 16`), the literal randomized uniform policy
`uniformClosedLoopProbingPolicy` satisfies all standing threshold and marginal power hypotheses,
yet satisfies
`blockSensingRate 4 K π_unif ≤ log 2 < posteriorCodedSensingRate 4 1 6 2 b`. -/
theorem exists_multiSlot_uniformClosedLoop_lt_posteriorCodedSensingRate :
    let b : ∀ j : Fin 2, (Fin j.1 → Bool) → ℝ≥0 := fun _ _ ↦ 32
    let K : Finset (Fin 4) × Unit → Fin 4 → PMF Bool :=
      fun eb s ↦ probedBeamChannelKernel 1 6 (eb.1, 32) s
    let cost : Finset (Fin 4) × Unit → ℝ := fun eb ↦ (eb.1.card : ℝ) * 32
    let π_unif := uniformClosedLoopProbingPolicy 4 2 (Q := 2) (fun _ _ ↦ ())
    IsPosteriorPowerFeasible 4 1 6 64 2 b ∧
      (∀ (j : Fin 2) (z : Fin j.1 → Bool) (t : Bool),
        binaryFeedbackTransition 1 6 (b j z) (!t) t < 1 / 2 ∧
          (1 / 2 : ℝ) < binaryFeedbackTransition 1 6 (b j z) t t) ∧
      (∀ (eb : Finset (Fin 4) × Unit) (s : Fin 4),
        gbpMatrixFeedbackPMF 3 (beamProbingMatrix (q := 1) eb.1 16) s = K eb s) ∧
      π_unif ∈ admissibleMarginalPolicies 4 2 K cost ((1 : ℕ) * 64) ∧
      blockSensingRate 4 K π_unif ≤ Real.log 2 ∧
      Real.log 2 < posteriorCodedSensingRate 4 1 6 2 b ∧
      blockSensingRate 4 K π_unif < posteriorCodedSensingRate 4 1 6 2 b := by
  classical
  let b : ∀ j : Fin 2, (Fin j.1 → Bool) → ℝ≥0 := fun _ _ ↦ 32
  let K : Finset (Fin 4) × Unit → Fin 4 → PMF Bool :=
    fun eb s ↦ probedBeamChannelKernel 1 6 (eb.1, 32) s
  let cost : Finset (Fin 4) × Unit → ℝ := fun eb ↦ (eb.1.card : ℝ) * 32
  let π_unif := uniformClosedLoopProbingPolicy 4 2 (Q := 2) (fun _ _ ↦ ())
  obtain ⟨hpow, hthresh, _, _, hprop1_gt, _⟩ :=
    exists_multiSlot_closedLoop_lt_posteriorCodedSensingRate
  have hphys : ∀ (eb : Finset (Fin 4) × Unit) (s : Fin 4),
      gbpMatrixFeedbackPMF 3 (beamProbingMatrix (q := 1) eb.1 16) s = K eb s := fun eb s ↦ by
    have h := gbpMatrixFeedbackPMF_beamProbingMatrix (M := 4) (q := 1) Nat.one_pos 3 eb.1 16 s
    have h6 : (2 : ℝ) * 3 = 6 := by norm_num
    have h32 : (2 : ℝ≥0) * 16 = 32 := by norm_num
    rw [h6, h32] at h
    exact h
  have hmem_adm : π_unif ∈ admissibleMarginalPolicies 4 2 K cost ((1 : ℕ) * 64) := by
    have hadm_hist : π_unif ∈ admissibleHistoryPolicies 2
        (admissibleStagePolicies cost ((1 : ℕ) * 64)) := by
      rw [mem_admissibleHistoryPolicies_iff]
      intro j x_prev z_prev
      rw [mem_admissibleStagePolicies_iff]
      set B_prev := trueAlignmentCandidateSet (fun k ↦ (x_prev k).1) z_prev
      have hle2 : semiBisectionBeamCount 2 B_prev.card ≤ 2 := by
        rw [semiBisectionBeamCount_def]
        split_ifs <;> omega
      have hterm : ∀ eb : Finset (Fin 4) × Unit,
          (π_unif j x_prev z_prev eb).toReal * cost eb ≤
            (π_unif j x_prev z_prev eb).toReal * ((1 : ℕ) * 64 : ℝ) := fun eb ↦ by
        by_cases h0 : (π_unif j x_prev z_prev eb).toReal = 0
        · rw [h0, zero_mul, zero_mul]
        · have hmem : eb ∈ (π_unif j x_prev z_prev).support := by
            rw [PMF.mem_support_iff]
            intro hzero
            exact h0 (by rw [hzero, ENNReal.toReal_zero])
          dsimp only [π_unif] at hmem
          rw [uniformClosedLoopProbingPolicy_apply, PMF.mem_support_map_iff] at hmem
          rcases hmem with ⟨E, hE, rfl⟩
          rw [PMF.mem_support_iff, PaperLib.PMF.uniformOfFinset_def, PMF.ofFinset_apply,
            Set.indicator_apply] at hE
          replace hE : E ∈ B_prev.powersetCard (semiBisectionBeamCount 2 B_prev.card) := by
            by_contra hnot; exact hE (ite_eq_right (Finset.mem_coe.not.2 hnot))
          rw [Finset.mem_powersetCard] at hE
          have hcard_r : (E.card : ℝ) ≤ 2 := by
            rw [hE.2]
            exact Nat.cast_le.2 hle2
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          dsimp [cost]
          push_cast
          linarith
      calc ∑ eb : Finset (Fin 4) × Unit, (π_unif j x_prev z_prev eb).toReal * cost eb
          ≤ ∑ eb : Finset (Fin 4) × Unit,
              (π_unif j x_prev z_prev eb).toReal * ((1 : ℕ) * 64 : ℝ) :=
            Finset.sum_le_sum fun eb _ ↦ hterm eb
        _ = ((1 : ℕ) * 64 : ℝ) := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    exact admissibleHistoryPolicies_subset_admissibleMarginalPolicies K cost _ hadm_hist
  have hdisj : ∀ x₀ x₁ : Finset (Fin 4) × Unit,
      π_unif 1 (fun _ ↦ x₀) (fun _ ↦ true) x₁ ≠ 0 →
        π_unif 1 (fun _ ↦ x₀) (fun _ ↦ false) x₁ = 0 := by
    intro x₀ x₁ ht_ne
    by_contra hf_ne
    have ht_mem : x₁ ∈ (π_unif 1 (fun _ ↦ x₀) (fun _ ↦ true)).support :=
      (PMF.mem_support_iff _ _).2 ht_ne
    have hf_mem : x₁ ∈ (π_unif 1 (fun _ ↦ x₀) (fun _ ↦ false)).support :=
      (PMF.mem_support_iff _ _).2 hf_ne
    dsimp only [π_unif] at ht_mem hf_mem
    rw [uniformClosedLoopProbingPolicy_apply, PMF.mem_support_map_iff] at ht_mem hf_mem
    rcases ht_mem with ⟨Et, hEt, hEt_eq⟩
    rcases hf_mem with ⟨Ef, hEf, hEf_eq⟩
    have hE_eq : Et = Ef := (congrArg Prod.fst (hEt_eq.trans hEf_eq.symm))
    subst hE_eq
    let Bt := trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun _ ↦ true)
    let Bf := trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun _ ↦ false)
    rw [PMF.mem_support_iff, PaperLib.PMF.uniformOfFinset_def, PMF.ofFinset_apply,
      Set.indicator_apply] at hEt hEf
    replace hEt : Et ∈ Bt.powersetCard (semiBisectionBeamCount 2 Bt.card) := by
      by_contra hnot; exact hEt (ite_eq_right (Finset.mem_coe.not.2 hnot))
    replace hEf : Et ∈ Bf.powersetCard (semiBisectionBeamCount 2 Bf.card) := by
      by_contra hnot; exact hEf (ite_eq_right (Finset.mem_coe.not.2 hnot))
    rw [Finset.mem_powersetCard] at hEt hEf
    have hdisj_B : Disjoint Bt Bf :=
      disjoint_trueAlignmentCandidateSet (fun _ : Fin 1 ↦ x₀.1) (fun h ↦ by
        have := congrFun h 0; simp at this)
    have hsum_B : Bt.card + Bf.card = 4 := by
      have h := sum_card_trueAlignmentCandidateSet (E := fun _ : Fin 1 ↦ x₀.1)
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool] at h
      exact h
    rcases Nat.eq_zero_or_pos Bt.card with hBt0 | hBt_pos
    · have hBf4 : Bf.card = 4 := by omega
      have hcard_f : Et.card = 2 := by
        rw [hEf.2, hBf4]
        decide
      have hcard_t : Et.card = 0 := by
        rw [hEt.2, hBt0]
        rfl
      omega
    · have hcard_pos : 0 < Et.card := by
        rw [hEt.2]
        exact semiBisectionBeamCount_pos 2 hBt_pos
      obtain ⟨m, hm⟩ := Finset.card_pos.1 hcard_pos
      exact Finset.disjoint_left.1 hdisj_B (hEt.1 hm) (hEf.1 hm)
  have hrate_le : blockSensingRate 4 K π_unif ≤ Real.log 2 :=
    blockSensingRate_twoSlot_le_log_two_of_disjoint_support K π_unif hdisj
  exact ⟨hpow, hthresh, hphys, hmem_adm, hrate_le, hprop1_gt, hrate_le.trans_lt hprop1_gt⟩

end MultiSlotWitnessAndSeparation

end Papers.arxiv_2508_20997

end
