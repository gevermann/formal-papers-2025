module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Mayrink Verdun, Alex Oesterling,
   Himabindu Lakkaraju, Flavio P. Calmon, "Soft Best-of-n Sampling for Model Alignment",
   arXiv:2505.03156 (v1), https://arxiv.org/abs/2505.03156. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03156.UpperBounds

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Additive-Reward and Blockwise Soft Best-of-n Bounds

This module formalizes Section IV.C and Appendix Sections B–D of `arXiv:2505.03156v1`, covering
the blockwise Soft Best-of-`n` singleton representation and Jensen lower bound, repaired
non-asymptotic KL upper bounds (both coefficient-of-variation and hyperbolic `cosh` forms) for
blockwise additive rewards, explicit counterexamples to the flawed literal formulas in Theorem 4,
Corollary 2, and `\label{eq:lambda-match}`, and the sharp repaired temperature thresholds and
symbolwise-vs-blockwise matching equivalence.

## Main declarations

* `Papers.arxiv_2505_03156.lem_blockwise_softBon_eq`,
  `Papers.arxiv_2505_03156.lem_blockwise_softBon_lb`:
  exact formula and Jensen lower bound for `(blockwiseSoftBonMeasure P r m n lam).real`.
* `Papers.arxiv_2505_03156.thm_KL_additive_reward_literal_counterexample`:
  fair-coin counterexample (`m = 2`, `n = 1`, `λ = 10`) refuting both literal bounds in Theorem 4.
* `Papers.arxiv_2505_03156.thm_KL_additive_reward_repaired_cv`,
  `Papers.arxiv_2505_03156.thm_KL_additive_reward_repaired_cosh`:
  repaired blockwise KL upper bounds with `A ^ m - 1` and `(cosh(1 / (2 m λ))) ^ (2 m) - 1`.
* `Papers.arxiv_2505_03156.cosh_blockwise_bound_le_sinh`:
  comparison `(cosh(1 / (2 m λ))) ^ (2 m) - 1 ≤ (sinh(1 / (2 λ))) ^ 2`.
* `Papers.arxiv_2505_03156.cor_lambda_additive_reward_literal_counterexample`:
  fair-coin counterexample (`m = 3`, `n = 1`, `ε = 1 / 10000`) refuting the literal conditions in
  Corollary 2 (`additive_reward.tex:85`, `appendix.tex:571`) and `\label{eq:lambda-match}`.
* `Papers.arxiv_2505_03156.cor_lambda_additive_reward_repaired`:
  sharp repaired temperature lower bound ensuring `klDiv ≤ ENNReal.ofReal ε`.
* `Papers.arxiv_2505_03156.eq_lambda_match_repaired_iff`,
  `Papers.arxiv_2505_03156.eq_lambda_match_repaired`:
  repaired equivalence between symbolwise temperature `λ'` and blockwise sample count `n`,
  together with the matched blockwise KL guarantee.

## Source correspondence

* `arxiv/appendix.tex:417-457`:
  blockwise Soft Best-of-`n` singleton lemma (`lem_blockwise_softBon_eq`,
  `lem_blockwise_softBon_lb`).
* `arxiv/additive_reward.tex:68-75` & `appendix.tex:463-503`:
  Theorem 4.
* `arxiv/additive_reward.tex:83-94` & `appendix.tex:509-572`:
  Corollary 2 and `\label{eq:lambda-match}`.

## Formalization Notes

* In `arxiv/additive_reward.tex:71` and `appendix.tex:491-502`, the paper writes `(A - 1)^m`
  (`CV(e^{r(X)/(m λ)})^{2m}`, and `E_{P_X^{\otimes m}}` on single-symbol terms in the main text)
  in place of `A^m - 1`, where
  `A = E_P[e^{2 r(X) / (m λ)}] / E_P[e^{r(X) / (m λ)}]^2`. At `additive_reward.tex:74`, the
  bounded-reward bound is misprinted as `(1 / n) * sinh(1 / (m λ))^(2 m)` instead of
  `(1 / n) * ((cosh(1 / (2 m λ)))^(2 m) - 1)`. Both literal inequalities fail in general
  (`thm_KL_additive_reward_literal_counterexample`).
* In `additive_reward.tex:85`, `appendix.tex:571`, and
  `\label{eq:lambda-match}` (`additive_reward.tex:91`), the thresholds
  `2 / log(1 + 4 (n ε)^{1/m})` and `2 / (m log(1 + 4 (n (e^ε - 1))^{1/m}))` fail in general
  (`cor_lambda_additive_reward_literal_counterexample`); the sharp repair replaces
  `(n ε)^{1/m}` by `(1 + n ε)^{1/m} - 1` and removes the spurious factor `2`
  (`cor_lambda_additive_reward_repaired`, `eq_lambda_match_repaired`).

-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2505_03156

section Helpers

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma sq_sinh_half_inv_eq {t : ℝ} (ht : t ≠ 0) :
    (Real.sinh (1 / (2 * t))) ^ 2 = (Real.exp (1 / t) - 1) ^ 2 / (4 * Real.exp (1 / t)) := by
  have hneg : Real.exp (-(1 / (2 * t))) = (Real.exp (1 / (2 * t)))⁻¹ := Real.exp_neg _
  have hsq : Real.exp (1 / (2 * t)) ^ 2 = Real.exp (1 / t) := by
    rw [sq, ← Real.exp_add]; congr 1; field_simp; ring
  rw [Real.sinh_eq, hneg, ← hsq]
  have he : Real.exp (1 / (2 * t)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp; ring

private lemma sq_cosh_eq_one_add_sq_sinh (x : ℝ) :
    (Real.cosh x) ^ 2 = 1 + (Real.sinh x) ^ 2 := by
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma exp_le_inv_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ (1 - t)⁻¹ := by
  have hneg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  simpa [Real.exp_neg] using inv_anti₀ (sub_pos.mpr ht) hneg

private lemma cosh_pow_le_cosh_mul (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (Real.cosh u) ^ k ≤ Real.cosh (k * u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul_eq : ((k + 1 : ℕ) : ℝ) * u = (k : ℝ) * u + u := by push_cast; ring
    rw [pow_succ, hmul_eq, Real.cosh_add]
    have h1 := mul_le_mul_of_nonneg_right ih (Real.cosh_pos u).le
    have h2 : 0 ≤ Real.sinh ((k : ℝ) * u) * Real.sinh u :=
      mul_nonneg (sinh_nonneg_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hu))
        (sinh_nonneg_of_nonneg hu)
    linarith

private lemma softBonMeasure_one_eq {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (Q : Measure Y) [IsProbabilityMeasure Q]
    (f : Y → ℝ) (lam : ℝ) :
    softBonMeasure Q f 1 lam = Q := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have _ := isProbabilityMeasure_softBonMeasure Q f Nat.one_pos lam
  refine Measure.ext_of_singleton fun y ↦ ?_
  have h_real : (softBonMeasure Q f 1 lam).real {y} = Q.real {y} := by
    rw [softBonMeasure_real_singleton Q f Nat.one_pos lam y,
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Y) _
        (fun z : Y ↦ Q.real {z} * ({y} : Set Y).indicator (fun _ ↦ (1 : ℝ)) z) ?_]
    · rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy]) (by simp)]; simp
    · intro xs
      have hw : softBonWeight f 1 lam xs 0 = 1 := by
        rw [softBonWeight_def, Fin.sum_univ_one, div_self (Real.exp_pos _).ne']
      rw [Fin.prod_univ_one, Fin.sum_univ_one]; simp [Equiv.funUnique, hw]
  have h_eq := congrArg ENNReal.ofReal h_real
  simp only [Measure.real] at h_eq
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h_eq

private def fairReward (b : Bool) : ℝ := if b then 1 else 0

private lemma bernoulliHalf_klDiv_tilted_lower_bound {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (((Real.exp t - 1) / (Real.exp t + 1)) ^ 2 / 2) ≤
      klDiv
        (tiltedDist (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
          fairReward (1 / t))
        (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP_false : P.real {false} = 1 / 2 := by simp [P]; norm_num
  have hP_true : P.real {true} = 1 / 2 := by simp [P]
  have hdiv : ∀ b : Bool, fairReward b / (1 / t) = if b then t else 0 := by
    intro b; cases b <;> simp [fairReward]
  have hZ : ∫ x : Bool, Real.exp (fairReward x / (1 / t)) ∂P = (1 + Real.exp t) / 2 := by
    rw [integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true,
      hdiv false, hdiv true]; simp; ring
  have hden : 0 < 1 + Real.exp t := by positivity
  have ht_true : (tiltedDist P fairReward (1 / t)).real {true} =
      Real.exp t / (1 + Real.exp t) := by
    rw [tiltedDist_real_singleton, hP_true, hZ, hdiv true]
    simp only [ite_true]; field_simp
  have ht_false : (tiltedDist P fairReward (1 / t)).real {false} =
      1 / (1 + Real.exp t) := by
    rw [tiltedDist_real_singleton, hP_false, hZ, hdiv false]
    simp only [Bool.false_eq_true, ite_false, Real.exp_zero]; field_simp
  have hfin : klDiv (tiltedDist P fairReward (1 / t)) P ≠ ⊤ := by
    rw [klDiv_prob_eq_ofReal_sum_log_singleton (fun b hb ↦ by
      rw [tiltedDist_singleton_eq_zero_iff]; exact hb)]
    exact ENNReal.ofReal_ne_top
  have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have htv_eq : probTvDist (tiltedDist P fairReward (1 / t)) P =
      (Real.exp t - 1) / (2 * (Real.exp t + 1)) := by
    rw [probTvDist_eq_half_sum_abs, Fintype.sum_bool, ht_true, ht_false, hP_true, hP_false,
      abs_of_pos (by rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith),
      abs_of_neg (by rw [sub_neg, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)]
    field_simp; ring
  have hpinsker := probTvDist_le_sqrt_half_klDiv hfin
  rw [htv_eq] at hpinsker
  have hsq := pow_le_pow_left₀ (by positivity) hpinsker 2
  rw [Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg (by norm_num))] at hsq
  have h_eq : ((Real.exp t - 1) / (2 * (Real.exp t + 1))) ^ 2 =
      ((Real.exp t - 1) / (Real.exp t + 1)) ^ 2 / 4 := by field_simp; ring
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma bernoulliHalf_blockwise_kl_lb {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal ((m : ℝ) * (((Real.exp (1 / (m * lam)) - 1) /
        (Real.exp (1 / (m * lam)) + 1)) ^ 2 / 2)) ≤
      klDiv
        (blockwiseTiltedDist (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
          fairReward m lam)
        (blockwiseSoftBonMeasure (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
          fairReward m 1 lam) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  set t : ℝ := 1 / (m * lam)
  have ht_pos : 0 < t := div_pos one_pos (mul_pos (Nat.cast_pos.mpr hm) hlam)
  have hlam_eq : 1 / t = (m : ℝ) * lam := by dsimp only [t]; rw [one_div_one_div]
  have hkl_eq : klDiv (blockwiseTiltedDist P fairReward m lam)
        (blockwiseSoftBonMeasure P fairReward m 1 lam) =
      (m : ℝ≥0∞) * klDiv (tiltedDist P fairReward (1 / t)) P := by
    rw [blockwiseTiltedDist_eq_pi_tiltedDist, blockwiseSoftBonMeasure_def,
      softBonMeasure_one_eq, klDiv_pi_const, Fintype.card_fin, hlam_eq]
  have h_mul : ENNReal.ofReal ((m : ℝ) * (((Real.exp t - 1) / (Real.exp t + 1)) ^ 2 / 2)) ≤
      (m : ℝ≥0∞) * klDiv (tiltedDist P fairReward (1 / t)) P := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_left (bernoulliHalf_klDiv_tilted_lower_bound ht_pos) (by positivity)
  change ENNReal.ofReal ((m : ℝ) * (((Real.exp t - 1) / (Real.exp t + 1)) ^ 2 / 2)) ≤
      klDiv (blockwiseTiltedDist P fairReward m lam) (blockwiseSoftBonMeasure P fairReward m 1 lam)
  rw [hkl_eq]
  exact h_mul

end Helpers

section BlockwiseLemma

/-- Exact singleton probability representation for blockwise Soft Best-of-`n` sampling
(`appendix.tex:417-457`). -/
theorem lem_blockwise_softBon_eq {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {m n : ℕ} (hn : 0 < n) (lam : ℝ) (ys : Fin m → X) :
    (blockwiseSoftBonMeasure P r m n lam).real {ys} =
      (Measure.pi fun _ : Fin m ↦ P).real {ys} * Real.exp (additiveReward r m ys / lam) *
        ∫ xss : Fin (n - 1) → (Fin m → X), 1 / ((1 / (n : ℝ)) *
          (Real.exp (additiveReward r m ys / lam) +
            ∑ i : Fin (n - 1), Real.exp (additiveReward r m (xss i) / lam)))
          ∂(Measure.pi fun _ : Fin (n - 1) ↦ Measure.pi fun _ : Fin m ↦ P) := by
  rw [blockwiseSoftBonMeasure_def]
  exact lem_p_char_eq (Measure.pi fun _ : Fin m ↦ P) (additiveReward r m) hn lam ys

/-- Jensen lower bound for the blockwise Soft Best-of-`n` singleton probability with factored
partition denominator `(E_P[exp(r(X) / (m λ))])^m` (`appendix.tex:417-457`). -/
theorem lem_blockwise_softBon_lb {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {m n : ℕ} (hn : 0 < n) (lam : ℝ) (ys : Fin m → X) :
    (Measure.pi fun _ : Fin m ↦ P).real {ys} * Real.exp (additiveReward r m ys / lam) *
        ((1 / (n : ℝ)) * Real.exp (additiveReward r m ys / lam) +
          ((n - 1 : ℝ) / n) * (∫ x, Real.exp (r x / (m * lam)) ∂P) ^ m)⁻¹ ≤
      (blockwiseSoftBonMeasure P r m n lam).real {ys} := by
  rw [blockwiseSoftBonMeasure_def, ← integral_exp_additiveReward_pi_eq P r m lam]
  exact lem_p_char_lb (Measure.pi fun _ : Fin m ↦ P) (additiveReward r m) hn lam ys

end BlockwiseLemma

section Theorem4

/-- Fair-coin counterexample (`m = 2`, `n = 1`, `λ = 10`) refuting both literal inequalities in
Theorem 4 (`\label{thm:KL-additive-reward}`, `additive_reward.tex:71,74`). -/
theorem thm_KL_additive_reward_literal_counterexample :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (r : Bool → ℝ) (m n : ℕ) (lam : ℝ),
      0 < m ∧ 0 < n ∧ 0 < lam ∧ (∀ x : Bool, 0 ≤ r x ∧ r x ≤ 1) ∧
        ENNReal.ofReal (Real.log (1 + (1 / (n : ℝ)) *
          ((∫ x, Real.exp (2 * r x / (m * lam)) ∂P) /
            (∫ x, Real.exp (r x / (m * lam)) ∂P) ^ 2 - 1) ^ m)) <
          klDiv (blockwiseTiltedDist P r m lam) (blockwiseSoftBonMeasure P r m n lam) ∧
        ENNReal.ofReal ((1 / (n : ℝ)) * (Real.sinh (1 / (m * lam))) ^ (2 * m)) <
          klDiv (blockwiseTiltedDist P r m lam) (blockwiseSoftBonMeasure P r m n lam) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsProbabilityMeasure P := inferInstance
  have hP_false : P.real {false} = 1 / 2 := by simp [P]; norm_num
  have hP_true : P.real {true} = 1 / 2 := by simp [P]
  refine ⟨P, hP, fairReward, 2, 1, 10, by norm_num, Nat.one_pos, by norm_num, ?_, ?_, ?_⟩
  · intro x; cases x <;> norm_num [fairReward]
  all_goals
    have hlb : ENNReal.ofReal (((Real.exp (1 / 20) - 1) / (Real.exp (1 / 20) + 1)) ^ 2) ≤
        klDiv (blockwiseTiltedDist P fairReward 2 10)
          (blockwiseSoftBonMeasure P fairReward 2 1 10) := by
      have h0 := bernoulliHalf_blockwise_kl_lb (m := 2) (by norm_num) (lam := 10) (by norm_num)
      have h_eq : ((2 : ℕ) : ℝ) * (((Real.exp (1 / ((2 : ℕ) * (10 : ℝ))) - 1) /
          (Real.exp (1 / ((2 : ℕ) * (10 : ℝ))) + 1)) ^ 2 / 2) =
          ((Real.exp (1 / 20) - 1) / (Real.exp (1 / 20) + 1)) ^ 2 := by norm_num; ring
      rwa [h_eq] at h0
    have h_exp_lb : (21 / 20 : ℝ) ≤ Real.exp (1 / 20) := by
      linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
    have h_exp_ub : Real.exp (1 / 20) ≤ 20 / 19 := by
      linarith [exp_le_inv_one_sub (by norm_num : (1 / 20 : ℝ) < 1),
        show ((1 - (1 / 20 : ℝ))⁻¹ = 20 / 19) by norm_num]
    have h_ratio_pos : 0 < (Real.exp (1 / 20) - 1) / (Real.exp (1 / 20) + 1) :=
      div_pos (by linarith) (by positivity)
  · have hA :
        (∫ x, Real.exp (2 * fairReward x / (((2 : ℕ) : ℝ) * 10)) ∂P) /
          (∫ x, Real.exp (fairReward x / (((2 : ℕ) : ℝ) * 10)) ∂P) ^ 2 - 1 =
        ((Real.exp (1 / 20) - 1) / (Real.exp (1 / 20) + 1)) ^ 2 := by
      have hr1 : ∀ x : Bool,
          fairReward x / (((2 : ℕ) : ℝ) * 10) = if x then (1 / 20 : ℝ) else 0 := by
        intro x; cases x <;> norm_num [fairReward]
      have hr2 : ∀ x : Bool,
          2 * fairReward x / (((2 : ℕ) : ℝ) * 10) = if x then (1 / 10 : ℝ) else 0 := by
        intro x; cases x <;> norm_num [fairReward]
      have hZ1 : ∫ x : Bool, Real.exp (fairReward x / (((2 : ℕ) : ℝ) * 10)) ∂P =
          (1 + Real.exp (1 / 20)) / 2 := by
        rw [integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true,
          hr1 false, hr1 true]; simp; ring
      have hZ2 : ∫ x : Bool, Real.exp (2 * fairReward x / (((2 : ℕ) : ℝ) * 10)) ∂P =
          (1 + Real.exp (1 / 10)) / 2 := by
        rw [integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true,
          hr2 false, hr2 true]; simp; ring
      have hsq_exp : Real.exp (1 / 10) = Real.exp (1 / 20) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      rw [hZ1, hZ2, hsq_exp]
      have hden : 0 < 1 + Real.exp (1 / 20) := by positivity
      field_simp; ring
    set u := ((Real.exp (1 / 20) - 1) / (Real.exp (1 / 20) + 1)) ^ 2
    have hu_pos : 0 < u := sq_pos_of_pos h_ratio_pos
    have hu_lt_one : u < 1 := by
      have : (Real.exp (1 / 20) - 1) / (Real.exp (1 / 20) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    have h_strict : Real.log (1 + (1 / ((1 : ℕ) : ℝ)) * u ^ (2 : ℕ)) < u := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (1 / ((1 : ℕ) : ℝ)) * u ^ 2)
      simp only [Nat.cast_one, div_one, one_mul] at h1 ⊢; nlinarith
    rw [hA]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr h_strict) hlb
  · have h_sinh_ub : Real.sinh (1 / (((2 : ℕ) : ℝ) * 10)) < 1 / 10 := by
      have hneg_lb : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20)) := by
        linarith [Real.add_one_le_exp (-(1 / 20) : ℝ)]
      rw [show 1 / (((2 : ℕ) : ℝ) * 10) = (1 / 20 : ℝ) by norm_num, Real.sinh_eq]; linarith
    have h_pow_lt : (1 / ((1 : ℕ) : ℝ)) * (Real.sinh (1 / (((2 : ℕ) : ℝ) * 10))) ^ (2 * 2) <
        (1 / 10 : ℝ) ^ 4 := by
      simp only [Nat.cast_one, div_one, one_mul]
      exact pow_lt_pow_left₀ h_sinh_ub (sinh_nonneg_of_nonneg (by positivity)) (by norm_num)
    have h_ratio_lb : (1 / 50 : ℝ) ≤ (Real.exp (1 / 20) - 1) / (Real.exp (1 / 20) + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h_sq_lb : (1 / 2500 : ℝ) ≤ ((Real.exp (1 / 20) - 1) / (Real.exp (1 / 20) + 1)) ^ 2 := by
      linarith [pow_le_pow_left₀ (by norm_num) h_ratio_lb 2,
        show ((1 / 50 : ℝ) ^ 2) = 1 / 2500 by norm_num]
    have h_strict : (1 / ((1 : ℕ) : ℝ)) * (Real.sinh (1 / (((2 : ℕ) : ℝ) * 10))) ^ (2 * 2) <
        ((Real.exp (1 / 20) - 1) / (Real.exp (1 / 20) + 1)) ^ 2 := by
      linarith [show (1 / 10 : ℝ) ^ 4 < 1 / 2500 by norm_num]
    exact lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos h_ratio_pos)).mpr h_strict) hlb

/-- Repaired coefficient-of-variation KL upper bound for blockwise additive rewards: replaces
the flawed `(A - 1) ^ m` factor by `A ^ m - 1`. -/
theorem thm_KL_additive_reward_repaired_cv {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {m n : ℕ} (_ : 0 < m) (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    klDiv (blockwiseTiltedDist P r m lam) (blockwiseSoftBonMeasure P r m n lam) ≤
      ENNReal.ofReal (Real.log (1 + (1 / (n : ℝ)) *
        (((∫ x, Real.exp (2 * r x / (m * lam)) ∂P) /
          (∫ x, Real.exp (r x / (m * lam)) ∂P) ^ 2) ^ m - 1))) := by
  let μ : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  let W : (Fin m → X) → ℝ := fun xs ↦ Real.exp (additiveReward r m xs / lam)
  let Z : ℝ := ∫ x, Real.exp (r x / (m * lam)) ∂P
  have hZ : 0 < Z := integral_exp_div_pos P r (m * lam)
  have hEW : ∫ xs, W xs ∂μ = Z ^ m := integral_exp_additiveReward_pi_eq P r m lam
  have hEW2 : ∫ xs, (W ^ 2) xs ∂μ = (∫ x, Real.exp (2 * r x / (m * lam)) ∂P) ^ m := by
    calc
      ∫ xs, (W ^ 2) xs ∂μ
          = ∫ xs, ∏ i : Fin m, Real.exp (2 * r (xs i) / (m * lam)) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun xs ↦ ?_)
            dsimp only [W, Pi.pow_apply]
            rw [sq, ← Real.exp_add, additiveReward_apply, div_div, Finset.sum_div,
              ← two_mul, Finset.mul_sum, Real.exp_sum]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            congr 1; ring
      _ = (∫ x, Real.exp (2 * r x / (m * lam)) ∂P) ^ m := by
            rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (2 * r x / (m * lam))),
              Fintype.card_fin]
  have hMemLp : MemLp W 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hvar : variance W μ / (∫ xs, W xs ∂μ) ^ 2 =
      ((∫ x, Real.exp (2 * r x / (m * lam)) ∂P) / Z ^ 2) ^ m - 1 := by
    rw [variance_eq_sub hMemLp, hEW2, hEW]
    have hpow : (Z ^ m) ^ 2 = (Z ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
    rw [sub_div, div_self (pow_ne_zero 2 (pow_ne_zero m hZ.ne')), hpow, ← div_pow]
  rw [blockwiseTiltedDist_def, blockwiseSoftBonMeasure_def]
  simpa only [W, Z, hvar] using thm_KL_bound_cv μ (additiveReward r m) hn hlam

/-- Repaired bounded-reward hyperbolic KL upper bound: for
`0 ≤ r ≤ 1`, `KL(P^{*m}_λ ‖ P^m_{n,λ}) ≤ (1 / n) * ((cosh(1 / (2 m λ))) ^ (2 m) - 1)`. -/
theorem thm_KL_additive_reward_repaired_cosh {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) :
    klDiv (blockwiseTiltedDist P r m lam) (blockwiseSoftBonMeasure P r m n lam) ≤
      ENNReal.ofReal ((1 / (n : ℝ)) * ((Real.cosh (1 / (2 * m * lam))) ^ (2 * m) - 1)) := by
  let Z : ℝ := ∫ x, Real.exp (r x / (m * lam)) ∂P
  let W : X → ℝ := fun x ↦ Real.exp (r x / (m * lam))
  let c : ℝ := Real.exp (1 / (m * lam))
  have hZ_pos : 0 < Z := integral_exp_div_pos P r (m * lam)
  have hmlam_pos : 0 < (m : ℝ) * lam := mul_pos (Nat.cast_pos.mpr hm) hlam
  have hmem : ∀ᵐ x ∂P, W x ∈ Set.Icc 1 c := ae_of_all _ fun x ↦
    ⟨by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (div_nonneg (hr x).1 hmlam_pos.le),
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hr x).2 hmlam_pos.le)⟩
  have hbd := ProbabilityTheory.variance_le_sub_mul_sub hmem (measurable_of_finite _).aemeasurable
  have hcv_le : variance W P / Z ^ 2 ≤ (c - 1) ^ 2 / (4 * c) := by
    have h1 : variance W P / Z ^ 2 ≤ (c - Z) * (Z - 1) / Z ^ 2 :=
      div_le_div_of_nonneg_right hbd (sq_nonneg Z)
    have hc_pos : 0 < c := Real.exp_pos _
    have h2 : (c - Z) * (Z - 1) / Z ^ 2 ≤ (c - 1) ^ 2 / (4 * c) := by
      rw [div_le_div_iff₀ (sq_pos_of_ne_zero hZ_pos.ne') (by positivity)]
      linarith [sq_nonneg ((c + 1) * Z - 2 * c)]
    exact h1.trans h2
  have hsinh : (c - 1) ^ 2 / (4 * c) = (Real.sinh (1 / (2 * (m * lam)))) ^ 2 :=
    (sq_sinh_half_inv_eq hmlam_pos.ne').symm
  have hMemLp : MemLp W 2 P :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hA_eq : (∫ x, Real.exp (2 * r x / (m * lam)) ∂P) / Z ^ 2 = 1 + variance W P / Z ^ 2 := by
    have hW2 : ∫ x, (W ^ 2) x ∂P = ∫ x, Real.exp (2 * r x / (m * lam)) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [W, Pi.pow_apply]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [variance_eq_sub hMemLp, hW2, sub_div, div_self (sq_pos_of_ne_zero hZ_pos.ne').ne']; ring
  have hA_le : (∫ x, Real.exp (2 * r x / (m * lam)) ∂P) / Z ^ 2 ≤
      (Real.cosh (1 / (2 * m * lam))) ^ 2 := by
    rw [hA_eq, show (2 : ℝ) * m * lam = 2 * (m * lam) by ring, sq_cosh_eq_one_add_sq_sinh]
    linarith [hcv_le, hsinh]
  have hA_pow : ((∫ x, Real.exp (2 * r x / (m * lam)) ∂P) / Z ^ 2) ^ m ≤
      (Real.cosh (1 / (2 * m * lam))) ^ (2 * m) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hA_le m
  have hA_ge_one : 1 ≤ ((∫ x, Real.exp (2 * r x / (m * lam)) ∂P) / Z ^ 2) ^ m := by
    refine one_le_pow₀ ?_
    rw [hA_eq]
    linarith [div_nonneg (variance_nonneg W P) (sq_nonneg Z)]
  have harg_pos : 0 < 1 + (1 / (n : ℝ)) *
      (((∫ x, Real.exp (2 * r x / (m * lam)) ∂P) / Z ^ 2) ^ m - 1) := by
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / n) (sub_nonneg.mpr hA_ge_one)]
  have hlog_le : Real.log (1 + (1 / (n : ℝ)) *
      (((∫ x, Real.exp (2 * r x / (m * lam)) ∂P) / Z ^ 2) ^ m - 1)) ≤
      (1 / (n : ℝ)) * ((Real.cosh (1 / (2 * m * lam))) ^ (2 * m) - 1) := by
    have h1 := Real.log_le_sub_one_of_pos harg_pos
    have h2 : (1 / (n : ℝ)) *
        (((∫ x, Real.exp (2 * r x / (m * lam)) ∂P) / Z ^ 2) ^ m - 1) ≤
        (1 / (n : ℝ)) * ((Real.cosh (1 / (2 * m * lam))) ^ (2 * m) - 1) := by gcongr
    linarith
  exact (thm_KL_additive_reward_repaired_cv P r hm hn hlam).trans
    (ENNReal.ofReal_le_ofReal hlog_le)

/-- Comparison showing the blockwise `cosh` factor never exceeds the single-step `sinh` factor at
the same temperature `lam`: `(cosh(1 / (2 m λ))) ^ (2 m) - 1 ≤ (sinh(1 / (2 λ))) ^ 2`. -/
theorem cosh_blockwise_bound_le_sinh {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    (Real.cosh (1 / (2 * m * lam))) ^ (2 * m) - 1 ≤ (Real.sinh (1 / (2 * lam))) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have h1 : (Real.cosh (1 / (2 * (m : ℝ) * lam))) ^ m ≤ Real.cosh (1 / (2 * lam)) := by
    have hmul : (m : ℝ) * (1 / (2 * (m : ℝ) * lam)) = 1 / (2 * lam) := by
      field_simp [hm_ne, hlam.ne']
    have h0 := cosh_pow_le_cosh_mul m (u := 1 / (2 * (m : ℝ) * lam)) (by positivity)
    rwa [hmul] at h0
  have h2 : (Real.cosh (1 / (2 * (m : ℝ) * lam))) ^ (2 * m) ≤
      (Real.cosh (1 / (2 * lam))) ^ 2 := by
    rw [mul_comm 2 m, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (Real.cosh_pos _).le m) h1 2
  rw [sq_cosh_eq_one_add_sq_sinh] at h2
  linarith

end Theorem4

section Corollary2

/-- Fair-coin counterexample (`m = 3`, `n = 1`, `ε = 1 / 10000`) refuting both literal versions of
Corollary 2 (`additive_reward.tex:85`, `appendix.tex:571`) and `\label{eq:lambda-match}`
(`additive_reward.tex:91`). -/
theorem cor_lambda_additive_reward_literal_counterexample :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (r : Bool → ℝ) (m n : ℕ)
      (eps lam : ℝ),
      0 < m ∧ 0 < n ∧ 0 < eps ∧ 0 < lam ∧ (∀ x : Bool, 0 ≤ r x ∧ r x ≤ 1) ∧
        2 / Real.log (1 + 4 * ((n : ℝ) * eps) ^ (1 / (m : ℝ))) ≤ lam ∧
        2 / ((m : ℝ) *
          Real.log (1 + 4 * ((n : ℝ) * (Real.exp eps - 1)) ^ (1 / (m : ℝ)))) ≤ lam ∧
        (2 / Real.log (1 + 4 * ((n : ℝ) * eps) ^ (1 / (m : ℝ))) ≤ (m : ℝ) * lam ∧
          (1 / eps) * ((Real.exp (2 / ((m : ℝ) * lam)) - 1) / 4) ^ m ≤ (n : ℝ)) ∧
        Measure.pi (fun _ : Fin m ↦ tiltedDist P r ((m : ℝ) * lam)) =
          blockwiseTiltedDist P r m lam ∧
        ENNReal.ofReal eps <
          klDiv (blockwiseTiltedDist P r m lam) (blockwiseSoftBonMeasure P r m n lam) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsProbabilityMeasure P := inferInstance
  let eps : ℝ := 1 / 10000
  let L : ℝ := Real.log (1 + 4 * ((1 : ℝ) * eps) ^ (1 / (3 : ℝ)))
  let lam : ℝ := 2 / L
  have heps : 0 < eps := by norm_num [eps]
  have hrpow_pos : 0 < ((1 : ℝ) * eps) ^ (1 / (3 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hlam_pos : 0 < lam := div_pos (by norm_num) hL_pos
  refine ⟨P, hP, fairReward, 3, 1, eps, lam, by norm_num, Nat.one_pos, heps, hlam_pos,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; cases x <;> norm_num [fairReward]
  · simp [lam, L]
  · have hexp_eps : eps < Real.exp eps - 1 := by linarith [Real.add_one_lt_exp heps.ne']
    have hrpow_lt : ((1 : ℝ) * eps) ^ (1 / (3 : ℝ)) <
        ((1 : ℝ) * (Real.exp eps - 1)) ^ (1 / (3 : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
    have hlog_lt : L < Real.log (1 + 4 * ((1 : ℝ) * (Real.exp eps - 1)) ^ (1 / (3 : ℝ))) :=
      Real.log_lt_log (by linarith) (by linarith)
    have hmul_le : L ≤ (3 : ℝ) *
        Real.log (1 + 4 * ((1 : ℝ) * (Real.exp eps - 1)) ^ (1 / (3 : ℝ))) := by linarith
    simpa [lam] using div_le_div_of_nonneg_left (by norm_num) hL_pos hmul_le
  · refine ⟨?_, ?_⟩
    · simp only [Nat.cast_one, Nat.cast_ofNat]; change lam ≤ 3 * lam; linarith
    · have h2_lam : 2 / ((3 : ℝ) * lam) = L / 3 := by dsimp only [lam]; field_simp [hL_pos.ne']
      have hexp_le : Real.exp (2 / ((3 : ℝ) * lam)) ≤
          1 + 4 * ((1 : ℝ) * eps) ^ (1 / (3 : ℝ)) := by
        rw [h2_lam]
        exact (Real.exp_le_exp.mpr (by linarith : L / 3 ≤ L)).trans_eq
          (Real.exp_log (by positivity))
      have hdiv_le : (Real.exp (2 / ((3 : ℝ) * lam)) - 1) / 4 ≤ eps ^ (1 / (3 : ℝ)) := by
        simpa using (by linarith :
          (Real.exp (2 / ((3 : ℝ) * lam)) - 1) / 4 ≤ ((1 : ℝ) * eps) ^ (1 / (3 : ℝ)))
      have hexp_ge : 1 ≤ Real.exp (2 / ((3 : ℝ) * lam)) :=
        Real.one_le_exp (div_nonneg (by norm_num) (by positivity))
      have hpow_le : ((Real.exp (2 / ((3 : ℝ) * lam)) - 1) / 4) ^ 3 ≤ eps := by
        calc
          ((Real.exp (2 / ((3 : ℝ) * lam)) - 1) / 4) ^ 3 ≤ (eps ^ (1 / (3 : ℝ))) ^ 3 :=
            pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hexp_ge) (by norm_num)) hdiv_le 3
          _ = eps := by rw [← Real.rpow_natCast, ← Real.rpow_mul heps.le]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 1 / eps)
      simp only [Nat.cast_one, Nat.cast_ofNat]; simpa [inv_mul_cancel₀ heps.ne'] using hmul
  · exact (blockwiseTiltedDist_eq_pi_tiltedDist P fairReward 3 lam).symm
  · set t : ℝ := 1 / (3 * lam)
    have ht_eq : t = L / 6 := by dsimp only [t, lam]; field_simp [hL_pos.ne']; ring
    have hrpow_lb : (1 / 25 : ℝ) < eps ^ (1 / (3 : ℝ)) := by
      have h1 : ((1 / 25 : ℝ) ^ (3 : ℕ)) < eps := by norm_num [eps]
      rw [← Real.rpow_natCast] at h1
      have h2 := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
    have hrpow_ub : eps ^ (1 / (3 : ℝ)) < (1 / 20 : ℝ) := by
      have h1 : eps < ((1 / 20 : ℝ) ^ (3 : ℕ)) := by norm_num [eps]
      rw [← Real.rpow_natCast] at h1
      have h2 := Real.rpow_lt_rpow heps.le h1 (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
    have hL_lb : (4 / 29 : ℝ) ≤ L := by
      have h29 : (29 / 25 : ℝ) ≤ 1 + 4 * ((1 : ℝ) * eps) ^ (1 / (3 : ℝ)) := by
        simpa using (by linarith : (29 / 25 : ℝ) ≤ 1 + 4 * eps ^ (1 / (3 : ℝ)))
      have hlog2 : (4 / 29 : ℝ) ≤ Real.log (29 / 25 : ℝ) := by
        have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 29)
        have h4 : Real.log (25 / 29 : ℝ) = -Real.log (29 / 25 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        linarith
      exact hlog2.trans (Real.log_le_log (by norm_num) h29)
    have hL_ub : L ≤ 1 / 5 := by
      have harg : 1 + 4 * ((1 : ℝ) * eps) ^ (1 / (3 : ℝ)) ≤ 6 / 5 := by
        simpa using (by linarith : 1 + 4 * eps ^ (1 / (3 : ℝ)) ≤ 6 / 5)
      have hlog1 : L ≤ Real.log (6 / 5 : ℝ) := Real.log_le_log (by positivity) harg
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
    have ht_lb : (2 / 87 : ℝ) ≤ t := by rw [ht_eq]; linarith
    have ht_ub : t ≤ 1 / 30 := by rw [ht_eq]; linarith
    have hexp_t_lb : (2 / 87 : ℝ) ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have hexp_t_ub : Real.exp t ≤ 30 / 29 := by
      linarith [exp_le_inv_one_sub (by linarith : t < 1),
        inv_anti₀ (by norm_num : (0 : ℝ) < 29 / 30) (by linarith : (29 / 30 : ℝ) ≤ 1 - t)]
    have h_ratio_lb : (2 / 177 : ℝ) ≤ (Real.exp t - 1) / (Real.exp t + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h_kl_lb : (6 / 31329 : ℝ) ≤
        ((3 : ℕ) : ℝ) * (((Real.exp t - 1) / (Real.exp t + 1)) ^ 2 / 2) := by
      have hsq := pow_le_pow_left₀ (by norm_num) h_ratio_lb 2
      linarith [show ((3 : ℕ) : ℝ) * ((2 / 177 : ℝ) ^ 2 / 2) = 6 / 31329 by norm_num]
    have h_strict : eps < ((3 : ℕ) : ℝ) * (((Real.exp t - 1) / (Real.exp t + 1)) ^ 2 / 2) := by
      linarith [show eps < 6 / 31329 by norm_num [eps]]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h_strict)
      (bernoulliHalf_blockwise_kl_lb (m := 3) (by norm_num) hlam_pos)

/-- Repaired temperature lower bound for Corollary 2:
`1 / (m * log(1 + 4 ((1 + n ε) ^ (1 / m) - 1))) ≤ λ` ensures `klDiv ≤ ENNReal.ofReal ε`. -/
theorem cor_lambda_additive_reward_repaired {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {eps lam : ℝ} (heps : 0 < eps)
    (hlam : 1 / ((m : ℝ) * Real.log (1 + 4 * ((1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) - 1))) ≤
      lam) :
    klDiv (blockwiseTiltedDist P r m lam) (blockwiseSoftBonMeasure P r m n lam) ≤
      ENNReal.ofReal eps := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let η : ℝ := (1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) - 1
  have hη_pos : 0 < η := by
    have h1 : 1 < (1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) :=
      Real.one_lt_rpow (by linarith [mul_pos hn_pos heps]) (div_pos one_pos hm_pos)
    dsimp only [η]; linarith
  let B : ℝ := 1 + 4 * η
  have hlog_pos : 0 < Real.log B := Real.log_pos (by dsimp only [B]; linarith)
  have hden_pos : 0 < (m : ℝ) * Real.log B := mul_pos hm_pos hlog_pos
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos one_pos hden_pos) hlam
  have h_inv_le : 1 / ((m : ℝ) * lam) ≤ Real.log B := by
    have h1 : 1 / ((m : ℝ) * Real.log B) ≤ lam := hlam
    rw [div_le_iff₀ hden_pos] at h1; rw [div_le_iff₀ (mul_pos hm_pos hlam_pos)]; linarith
  let c : ℝ := Real.exp (1 / ((m : ℝ) * lam))
  have hc_ge : 1 ≤ c := Real.one_le_exp (div_nonneg zero_le_one (mul_pos hm_pos hlam_pos).le)
  have hc_le : c ≤ B :=
    (Real.exp_le_exp.mpr h_inv_le).trans_eq (Real.exp_log (by dsimp only [B]; positivity))
  have hcosh_sq : (Real.cosh (1 / (2 * (m : ℝ) * lam))) ^ 2 = 1 + (c - 1) ^ 2 / (4 * c) := by
    rw [sq_cosh_eq_one_add_sq_sinh, show 2 * (m : ℝ) * lam = 2 * ((m : ℝ) * lam) by ring,
      sq_sinh_half_inv_eq (mul_pos hm_pos hlam_pos).ne']
  have h_frac_le : (c - 1) ^ 2 / (4 * c) ≤ (c - 1) / 4 := by
    have hc_pos : 0 < c := Real.exp_pos _
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (c - 1) * (4 * c) - (c - 1) ^ 2 * 4 = 4 * (c - 1) by ring]
  have hcosh_le : (Real.cosh (1 / (2 * (m : ℝ) * lam))) ^ 2 ≤
      (1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) := by
    rw [hcosh_sq]
    have h_c_eta : (c - 1) / 4 ≤ η := by dsimp only [B] at hc_le; linarith
    have h_eta_eq : 1 + η = (1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) := by dsimp only [η]; ring
    linarith
  have hcosh_pow : (Real.cosh (1 / (2 * (m : ℝ) * lam))) ^ (2 * m) ≤ 1 + (n : ℝ) * eps := by
    calc
      (Real.cosh (1 / (2 * (m : ℝ) * lam))) ^ (2 * m)
          = ((Real.cosh (1 / (2 * (m : ℝ) * lam))) ^ 2) ^ m := by rw [← pow_mul]
      _ ≤ ((1 + (n : ℝ) * eps) ^ (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (sq_nonneg _) hcosh_le m
      _ = 1 + (n : ℝ) * eps := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have h_kl_le : (1 / (n : ℝ)) * ((Real.cosh (1 / (2 * (m : ℝ) * lam))) ^ (2 * m) - 1) ≤ eps := by
    calc
      (1 / (n : ℝ)) * ((Real.cosh (1 / (2 * (m : ℝ) * lam))) ^ (2 * m) - 1)
          ≤ (1 / (n : ℝ)) * ((n : ℝ) * eps) := by gcongr; linarith
      _ = eps := by field_simp [hn_pos.ne']
  exact (thm_KL_additive_reward_repaired_cosh P r hr hm hn hlam_pos).trans
    (ENNReal.ofReal_le_ofReal h_kl_le)

/-- Algebraic equivalence between the repaired symbolwise temperature condition for `λ'` and the
repaired blockwise sample-count threshold for `n`. -/
theorem eq_lambda_match_repaired_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {eps lam' : ℝ} (heps : 0 < eps) (hlam' : 0 < lam') :
    1 / Real.log (1 + 4 * ((1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) - 1)) ≤ lam' ↔
      (1 / eps) * ((1 + (Real.exp (1 / lam') - 1) / 4) ^ m - 1) ≤ (n : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let η : ℝ := (1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) - 1
  have hη_pos : 0 < η := by
    have h1 : 1 < (1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) :=
      Real.one_lt_rpow (by linarith [mul_pos hn_pos heps]) (div_pos one_pos hm_pos)
    dsimp only [η]; linarith
  have hB_pos : 0 < 1 + 4 * η := by linarith
  have hlog_pos : 0 < Real.log (1 + 4 * η) := Real.log_pos (by linarith)
  have h_step1 : 1 / Real.log (1 + 4 * η) ≤ lam' ↔ 1 / lam' ≤ Real.log (1 + 4 * η) := by
    rw [div_le_iff₀ hlog_pos, div_le_iff₀ hlam', mul_comm]
  have h_step2 : 1 / lam' ≤ Real.log (1 + 4 * η) ↔ Real.exp (1 / lam') ≤ 1 + 4 * η := by
    rw [← Real.exp_le_exp, Real.exp_log hB_pos]
  have h_step3 : Real.exp (1 / lam') ≤ 1 + 4 * η ↔
      1 + (Real.exp (1 / lam') - 1) / 4 ≤ (1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) := by
    dsimp only [η]; constructor <;> intro h <;> linarith
  have h_step4 : 1 + (Real.exp (1 / lam') - 1) / 4 ≤ (1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) ↔
      (1 + (Real.exp (1 / lam') - 1) / 4) ^ m ≤ 1 + (n : ℝ) * eps := by
    have hexp_ge : 1 ≤ Real.exp (1 / lam') := Real.one_le_exp (div_nonneg zero_le_one hlam'.le)
    rw [← pow_le_pow_iff_left₀ (by linarith) (by positivity) hm.ne']
    have hrhs : ((1 + (n : ℝ) * eps) ^ (1 / (m : ℝ))) ^ m = 1 + (n : ℝ) * eps := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    rw [hrhs]
  have h_step5 : (1 + (Real.exp (1 / lam') - 1) / 4) ^ m ≤ 1 + (n : ℝ) * eps ↔
      (1 / eps) * ((1 + (Real.exp (1 / lam') - 1) / 4) ^ m - 1) ≤ (n : ℝ) := by
    constructor
    · intro h
      calc
        (1 / eps) * ((1 + (Real.exp (1 / lam') - 1) / 4) ^ m - 1) ≤
            (1 / eps) * ((n : ℝ) * eps) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (n : ℝ) := by field_simp [heps.ne']
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h heps.le
      rw [← mul_assoc, mul_one_div_cancel heps.ne', one_mul] at h1; linarith
  exact h_step1.trans (h_step2.trans (h_step3.trans (h_step4.trans h_step5)))

/-- Repaired symbolwise-vs-blockwise matching equivalence with the
resulting product-distribution factorization and `ε`-KL guarantee at `λ = λ' / m`. -/
theorem eq_lambda_match_repaired {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {eps lam' : ℝ} (heps : 0 < eps) (hlam' : 0 < lam') :
    (1 / Real.log (1 + 4 * ((1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) - 1)) ≤ lam' ↔
        (1 / eps) * ((1 + (Real.exp (1 / lam') - 1) / 4) ^ m - 1) ≤ (n : ℝ)) ∧
      ((1 / eps) * ((1 + (Real.exp (1 / lam') - 1) / 4) ^ m - 1) ≤ (n : ℝ) →
        Measure.pi (fun _ : Fin m ↦ tiltedDist P r lam') =
          blockwiseTiltedDist P r m (lam' / m) ∧
        klDiv (blockwiseTiltedDist P r m (lam' / m))
          (blockwiseSoftBonMeasure P r m n (lam' / m)) ≤ ENNReal.ofReal eps) := by
  have h_iff := eq_lambda_match_repaired_iff hm hn heps hlam'
  refine ⟨h_iff, fun hn_ge ↦ ⟨?_, ?_⟩⟩
  · have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    rw [blockwiseTiltedDist_eq_pi_tiltedDist, mul_div_cancel₀ _ hm_ne]
  · have h_lam' := h_iff.mpr hn_ge
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h_lam :
        1 / ((m : ℝ) * Real.log (1 + 4 * ((1 + (n : ℝ) * eps) ^ (1 / (m : ℝ)) - 1))) ≤
          lam' / (m : ℝ) := by
      have h1 := div_le_div_of_nonneg_right h_lam' hm_pos.le
      rwa [div_div, mul_comm _ (m : ℝ)] at h1
    exact cor_lambda_additive_reward_repaired P r hr hm hn heps h_lam

end Corollary2

end Papers.arxiv_2505_03156
