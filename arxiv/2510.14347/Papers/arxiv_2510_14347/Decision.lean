module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Rohit Chatterjee, Yunqi
   Li, Prashant Nalini Vasudevan, "Decoding Balanced Linear Codes With Preprocessing",
   arXiv:2510.14347, https://arxiv.org/abs/2510.14347. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2510_14347.Defs
public import Papers.arxiv_2510_14347.Distributions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Hamming

/-!
# Decision Algorithm and Advice Bounds

Formalizes the decision algorithm analysis of Section 3 (`algo.tex:9-12, 255-345, 401-406`) of
Bogdanov, Chatterjee, Li, and Vasudevan, *Decoding Balanced Linear Codes With Preprocessing*
(`arXiv:2510.14347`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_14347.ellDec`: even test-weight parameter `2 * ⌈n / log₂(1/β)⌉` and its
  exponential decay bounds.
* `Papers.arxiv_2510_14347.bound_exp_dec_literal_strict_counterexample`: explicit Case-1
  counterexample (`n = 3, m = 64, β = 1/8, η = 1/16, ℓ = 2`) refuting the literal strict
  inequality `< 2^{-n}` in `lem:bound_exp_dec`.
* `Papers.arxiv_2510_14347.bound_exp_dec_close` and
  `Papers.arxiv_2510_14347.bound_exp_dec_separated`: repaired expectation separation bounds for
  `lem:bound_exp_dec` (`≤ 2^{-n}` for `β`-separated instances).
* `Papers.arxiv_2510_14347.dec_gap_ineq`, `Papers.arxiv_2510_14347.dec_adv_prob_ge`,
  `Papers.arxiv_2510_14347.dec_advice_size_bound`: explicit `n ≥ 7` expectation gap,
  sub-Gaussian concentration plus union bound (`lem:dec_adv`), and advice/runtime bounds.
* `Papers.arxiv_2510_14347.exists_good_decide_advice`,
  `Papers.arxiv_2510_14347.dec_alg_correct_ge_seven`, and
  `Papers.arxiv_2510_14347.dec_alg_correct`: existence of universal good advice for all
  `DBNCP` inputs and unconditional correctness/complexity of the preprocessing decision algorithm
  (`the:dec_alg`) for all `m > 0`, `n : ℕ`, `0 < β, η < 1/6`.

## Source correspondence

* `algo.tex:9-12, 401-405` — `the:dec_alg` (`dec_alg_correct`, `dec_alg_correct_ge_seven`).
* `algo.tex:255-293` — `lem:bound_exp_dec` (`bound_exp_dec_close`, `bound_exp_dec_separated`).
* `algo.tex:301-345` — `lem:dec_adv` (`dec_adv_prob_ge`, `dec_advice_size_bound`).

## Formalization notes

* At `algo.tex:263` (`lem:bound_exp_dec`, separated case) and `algo.tex:290`, the literal strict
  inequality `< 2^{-n}` does not hold when `n / log₂(1/β)` is an integer; the explicit `6`-variable
  bent-function instance (`m = 64, n = 3, β = 1/8, η = 1/16`) attains `2^{-3}`. Replacing `< 2^{-n}`
  with `≤ 2^{-n}` preserves the strict separation gap `2^{-n} < δ` for all `n ≥ 7` (`dec_gap_ineq`),
  and setting the internal dimension parameter to `max n 7` yields `the:dec_alg` (`dec_alg_correct`)
  for all `n : ℕ` without restricting `n`. See `Papers/arxiv_2510_14347/README.md`.
-/

public section

namespace Papers.arxiv_2510_14347

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Matrix TauCeti

local instance instFactNatPrimeTwoDec : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Test-weight parameter `ellDec` -/

/-- Even test-weight parameter `2 * ⌈n / log₂(1 / β)⌉` for the decision test distribution. -/
noncomputable def ellDec (n : ℕ) (β : ℝ) : ℕ :=
  2 * Nat.ceil ((n : ℝ) / Real.logb 2 (1 / β))

lemma ellDec_def (n : ℕ) (β : ℝ) :
    ellDec n β = 2 * Nat.ceil ((n : ℝ) / Real.logb 2 (1 / β)) := by rfl

lemma even_ellDec (n : ℕ) (β : ℝ) : Even (ellDec n β) := by
  rw [ellDec_def]; exact even_two_mul _

lemma ellDec_ge (n : ℕ) (β : ℝ) :
    2 * ((n : ℝ) / Real.logb 2 (1 / β)) ≤ (ellDec n β : ℝ) := by
  rw [ellDec_def]; push_cast; gcongr; exact Nat.le_ceil _

lemma ellDec_le {n : ℕ} {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    (ellDec n β : ℝ) < 2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1) := by
  rw [ellDec_def]
  have hlog_pos : 0 < Real.logb 2 (1 / β) := Real.logb_pos one_lt_two ((one_lt_div hβ).mpr hβ1)
  have hnonneg : 0 ≤ (n : ℝ) / Real.logb 2 (1 / β) := by positivity
  push_cast; gcongr; exact Nat.ceil_lt_add_one hnonneg

private lemma two_pow_mul_rpow_two_mul_div_logb {n : ℕ} {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    (2 : ℝ) ^ n * β ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β))) = (2 : ℝ) ^ (-(n : ℝ)) := by
  have hlog_neg : Real.log β < 0 := Real.log_neg hβ hβ1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrpow : β ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β))) = (2 : ℝ) ^ (-2 * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hβ, Real.rpow_def_of_pos two_pos, Real.logb, one_div, Real.log_inv]
    congr 1
    field_simp [hlog_neg.ne, hlog2_pos.ne']
  rw [hrpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos]
  congr 1; ring

/-- Upper bound `2^n * β ^ (ellDec n β) ≤ 2^(-n)` for `0 < β < 1 / 6`. -/
theorem two_pow_mul_pow_ellDec_le {n : ℕ} {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1 / 6) :
    (2 : ℝ) ^ n * β ^ (ellDec n β) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
  have hβ_lt1 : β < 1 := hβ1.trans (by norm_num)
  have hpow : β ^ (ellDec n β) ≤ β ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β))) := by
    rw [← Real.rpow_natCast β (ellDec n β)]
    exact Real.rpow_le_rpow_of_exponent_ge hβ hβ_lt1.le (ellDec_ge n β)
  calc (2 : ℝ) ^ n * β ^ (ellDec n β)
      ≤ (2 : ℝ) ^ n * β ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β))) := by gcongr
    _ = (2 : ℝ) ^ (-(n : ℝ)) := two_pow_mul_rpow_two_mul_div_logb hβ hβ_lt1

/-- Strict bound `2^n * β ^ (ellDec n β) < 2^(-n)` when `n / log₂(1 / β)` is not an integer. -/
theorem two_pow_mul_pow_ellDec_lt_of_not_int {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1 / 6) (hnot : ¬ ∃ k : ℕ, (n : ℝ) / Real.logb 2 (1 / β) = k) :
    (2 : ℝ) ^ n * β ^ (ellDec n β) < (2 : ℝ) ^ (-(n : ℝ)) := by
  have hβ_lt1 : β < 1 := hβ1.trans (by norm_num)
  have hlt_ceil :
      (n : ℝ) / Real.logb 2 (1 / β) < (Nat.ceil ((n : ℝ) / Real.logb 2 (1 / β)) : ℝ) :=
    lt_of_le_of_ne (Nat.le_ceil _) fun heq ↦
      hnot ⟨Nat.ceil ((n : ℝ) / Real.logb 2 (1 / β)), heq⟩
  have hlt_ell : 2 * ((n : ℝ) / Real.logb 2 (1 / β)) < (ellDec n β : ℝ) := by
    rw [ellDec_def]; push_cast; linarith
  have hpow : β ^ (ellDec n β) < β ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β))) := by
    rw [← Real.rpow_natCast β (ellDec n β)]
    exact Real.rpow_lt_rpow_of_exponent_gt hβ hβ_lt1 hlt_ell
  calc (2 : ℝ) ^ n * β ^ (ellDec n β)
      < (2 : ℝ) ^ n * β ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β))) :=
        mul_lt_mul_of_pos_left hpow (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℝ)) := two_pow_mul_rpow_two_mul_div_logb hβ hβ_lt1

/-- Strict bound `(2^n - 1) * β ^ (ellDec n β) < 2^(-n)` for `0 < n` and `0 < β < 1 / 6`. -/
theorem two_pow_sub_one_mul_pow_ellDec_lt {n : ℕ} {β : ℝ} (_hn : 0 < n) (hβ : 0 < β)
    (hβ1 : β < 1 / 6) :
    ((2 : ℝ) ^ n - 1) * β ^ (ellDec n β) < (2 : ℝ) ^ (-(n : ℝ)) := by
  have hpow_pos : 0 < β ^ (ellDec n β) := pow_pos hβ _
  have hlt : ((2 : ℝ) ^ n - 1) * β ^ (ellDec n β) < (2 : ℝ) ^ n * β ^ (ellDec n β) := by
    nlinarith
  exact hlt.trans_le (two_pow_mul_pow_ellDec_le hβ hβ1)

/-! ### Case-1 counterexample to strict `< 2^{-n}` on separated instances -/

private def cexMatrix : Matrix (Fin 64) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ if Nat.testBit i.val j.val then 1 else 0

private def cexWord : Fin 64 → ZMod 2 := fun i ↦
  (if Nat.testBit i.val 0 ∧ Nat.testBit i.val 1 then 1 else 0) +
  (if Nat.testBit i.val 2 ∧ Nat.testBit i.val 3 then 1 else 0) +
  (if Nat.testBit i.val 4 ∧ Nat.testBit i.val 5 then 1 else 0)

private def vec3 (a b c : ZMod 2) : Fin 3 → ZMod 2 :=
  fun j ↦ match j with | 0 => a | 1 => b | 2 => c

private lemma vec3_eq (x : Fin 3 → ZMod 2) : x = vec3 (x 0) (x 1) (x 2) := by
  ext j; fin_cases j <;> rfl

private lemma cexMatrix_mulVec_weight_aux :
    ∀ a b c : ZMod 2, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (Finset.univ.filter fun i : Fin 64 ↦ (cexMatrix *ᵥ vec3 a b c) i ≠ 0).card = 32 := by
  decide

private lemma cexWord_add_mulVec_weight_aux :
    ∀ a b c : ZMod 2,
      (Finset.univ.filter fun i : Fin 64 ↦
        (cexWord + cexMatrix *ᵥ vec3 a b c) i ≠ 0).card = 28 ∨
      (Finset.univ.filter fun i : Fin 64 ↦
        (cexWord + cexMatrix *ᵥ vec3 a b c) i ≠ 0).card = 36 := by
  decide

private lemma cexMatrix_mulVec_weight (x : Fin 3 → ZMod 2) (hx : x ≠ 0) :
    hammingNorm (cexMatrix *ᵥ x) = 32 := by
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (by ext j; fin_cases j <;> simp [h])
  rw [vec3_eq x]
  exact cexMatrix_mulVec_weight_aux (x 0) (x 1) (x 2) hne

private lemma cexWord_add_mulVec_weight (x : Fin 3 → ZMod 2) :
    hammingNorm (cexWord + cexMatrix *ᵥ x) = 28 ∨
      hammingNorm (cexWord + cexMatrix *ᵥ x) = 36 := by
  rw [vec3_eq x]
  exact cexWord_add_mulVec_weight_aux (x 0) (x 1) (x 2)

private lemma cexMatrix_isFullRank : IsFullRank cexMatrix := by
  rw [isFullRank_iff_ker_eq_bot]
  intro x hx
  by_contra hx0
  have hw := cexMatrix_mulVec_weight x hx0
  rw [hx, hammingNorm_zero] at hw
  omega

private lemma ellDec_three_one_eighth : ellDec 3 (1 / 8 : ℝ) = 2 := by
  rw [ellDec_def]
  have h8 : (1 : ℝ) / (1 / 8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [show Real.logb 2 (1 / (1 / 8 : ℝ)) = 3 by
    rw [h8, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num]
  norm_num

private lemma cex_fourierCoeff_eq :
    fourierCoeff (distDC cexMatrix 2) cexWord = (2 : ℝ) ^ (-(3 : ℝ)) := by
  classical
  rw [fourierCoeff_distDC_eq_div (by omega) cexMatrix_isFullRank (by decide : Even 2) cexWord]
  have hfilter : Finset.univ.filter (· ∈ codeOfMatrix cexMatrix) =
      Finset.image cexMatrix.mulVecLin Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_codeOfMatrix_iff,
      Finset.mem_image, Matrix.mulVecLin_apply]
  rw [hfilter,
    Finset.sum_image (fun x _ y _ hxy ↦ (isFullRank_def cexMatrix).mp cexMatrix_isFullRank hxy),
    Finset.sum_image (fun x _ y _ hxy ↦ (isFullRank_def cexMatrix).mp cexMatrix_isFullRank hxy)]
  simp only [Matrix.mulVecLin_apply]
  have hden : (∑ x : Fin 3 → ZMod 2, fourierCoeff (distD 64 2) (cexMatrix *ᵥ x)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 3 → ZMod 2)]
    · simp
    · intro x _ hx0
      rw [fourierCoeff_distD (by omega), cexMatrix_mulVec_weight x hx0]; norm_num
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  have hnum_term : ∀ x : Fin 3 → ZMod 2,
      fourierCoeff (distD 64 2) (cexMatrix *ᵥ x + cexWord) = 1 / 64 := by
    intro x
    rw [fourierCoeff_distD (by omega), add_comm]
    rcases cexWord_add_mulVec_weight x with hwt | hwt <;> rw [hwt] <;> norm_num
  have hnum : (∑ x : Fin 3 → ZMod 2, fourierCoeff (distD 64 2) (cexMatrix *ᵥ x + cexWord)) =
      1 / 8 := by
    simp_rw [hnum_term, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    norm_num
  rw [hnum, hden, div_one]; norm_num

/-- Explicit counterexample refuting the literal strict bound `< 2^{-n}` for `β`-separated
inputs: with `m = 64`, `n = 3`, `β = 1/8`, `η = 1/16`, `ℓ = 2`, the code generated by the first
three coordinate projections and the `6`-variable bent word `w` form a valid `DBNCP` `NO`
instance with `fourierCoeff (distDC C 2) w = 2^{-3}`. -/
theorem bound_exp_dec_literal_strict_counterexample :
    ∃ (C : Matrix (Fin 64) (Fin 3) (ZMod 2)) (w : Fin 64 → ZMod 2),
      IsDBNCPInstance (1 / 8 : ℝ) (1 / 16 : ℝ) C w ∧
      IsBetaSeparated (1 / 8 : ℝ) (codeOfMatrix C) w ∧
      ellDec 3 (1 / 8 : ℝ) = 2 ∧
      fourierCoeff (distDC C (ellDec 3 (1 / 8 : ℝ))) w = (2 : ℝ) ^ (-(3 : ℝ)) ∧
      ¬ (fourierCoeff (distDC C (ellDec 3 (1 / 8 : ℝ))) w < (2 : ℝ) ^ (-(3 : ℝ))) := by
  have hsep : IsBetaSeparated (1 / 8 : ℝ) (codeOfMatrix cexMatrix) cexWord := by
    rw [isBetaSeparated_def]
    intro v hv
    obtain ⟨x, rfl⟩ := (mem_codeOfMatrix_iff cexMatrix v).mp hv
    rw [isBalancedVec_def]
    rcases cexWord_add_mulVec_weight x with hwt | hwt <;> rw [hwt] <;> norm_num
  have hbal : IsBalancedCode (1 / 8 : ℝ) (codeOfMatrix cexMatrix) := by
    rw [isBalancedCode_def]
    intro v hv hv0
    obtain ⟨x, rfl⟩ := (mem_codeOfMatrix_iff cexMatrix v).mp hv
    have hx0 : x ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
    rw [isBalancedVec_def, cexMatrix_mulVec_weight x hx0]; norm_num
  refine ⟨cexMatrix, cexWord, ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    cexMatrix_isFullRank, hbal, Or.inr hsep⟩, hsep, ellDec_three_one_eighth, ?_, ?_⟩
  · rw [ellDec_three_one_eighth]; exact cex_fourierCoeff_eq
  · rw [ellDec_three_one_eighth, cex_fourierCoeff_eq]; exact lt_irrefl _

/-! ### Repaired Fourier expectation separation bounds -/

private lemma card_filter_codeOfMatrix {m n : ℕ} {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hFR : IsFullRank C) [DecidablePred (· ∈ codeOfMatrix C)] :
    (Finset.univ.filter (· ∈ codeOfMatrix C)).card = 2 ^ n := by
  have himg : Finset.univ.filter (· ∈ codeOfMatrix C) =
      Finset.image C.mulVecLin Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_codeOfMatrix_iff,
      Finset.mem_image, Matrix.mulVecLin_apply]
  rw [himg, Finset.card_image_of_injective _ ((isFullRank_def C).mp hFR), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma fourierCoeff_distD_le_pow_of_isBalancedVec {m ℓ : ℕ} (hm : 0 < m) {β : ℝ}
    (hℓ : Even ℓ) {v : Fin m → ZMod 2} (hv : IsBalancedVec β v) :
    fourierCoeff (distD m ℓ) v ≤ β ^ ℓ := by
  rw [fourierCoeff_distD hm v]
  have habs : |1 - 2 * (hammingNorm v : ℝ) / (m : ℝ)| ≤ β :=
    (isBalancedVec_iff_bias hm β v).mp hv
  obtain ⟨k, hk⟩ := hℓ
  rw [hk, ← two_mul, pow_mul, pow_mul, ← sq_abs]
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) habs 2) k

private lemma sum_fourierCoeff_distD_lt_one_add {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1 / 6) {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hFR : IsFullRank C) (hbal : IsBalancedCode β (codeOfMatrix C))
    [DecidablePred (· ∈ codeOfMatrix C)] :
    ∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), fourierCoeff (distD m (ellDec n β)) v <
      1 + (2 : ℝ) ^ (-(n : ℝ)) := by
  let S := Finset.univ.filter (· ∈ codeOfMatrix C)
  have h0S : (0 : Fin m → ZMod 2) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (codeOfMatrix C).zero_mem⟩
  have hsplit : ∑ v ∈ S, fourierCoeff (distD m (ellDec n β)) v =
      1 + ∑ v ∈ S.erase 0, fourierCoeff (distD m (ellDec n β)) v := by
    rw [← Finset.add_sum_erase S (fun v ↦ fourierCoeff (distD m (ellDec n β)) v) h0S,
      fourierCoeff_zero]
  rw [isBalancedCode_def] at hbal
  have hterm : ∀ v ∈ S.erase 0,
      fourierCoeff (distD m (ellDec n β)) v ≤ β ^ (ellDec n β) := fun v hv ↦
    fourierCoeff_distD_le_pow_of_isBalancedVec hm (even_ellDec n β)
      (hbal v (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2 (Finset.ne_of_mem_erase hv))
  have hsum_le : ∑ v ∈ S.erase 0, fourierCoeff (distD m (ellDec n β)) v ≤
      ((2 : ℝ) ^ n - 1) * β ^ (ellDec n β) := by
    calc ∑ v ∈ S.erase 0, fourierCoeff (distD m (ellDec n β)) v
        ≤ ∑ _v ∈ S.erase 0, β ^ (ellDec n β) := Finset.sum_le_sum hterm
      _ = ((S.erase 0).card : ℝ) * β ^ (ellDec n β) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 : ℝ) ^ n - 1) * β ^ (ellDec n β) := by
          rw [Finset.card_erase_of_mem h0S, card_filter_codeOfMatrix hFR,
            Nat.cast_sub Nat.one_le_two_pow]
          norm_num
  linarith [hsplit, hsum_le.trans_lt (two_pow_sub_one_mul_pow_ellDec_lt hn hβ hβ1)]

/-- Repaired expectation lower bound for `η`-close inputs. -/
theorem bound_exp_dec_close {m n : ℕ} {β η : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hβ : 0 < β) (hβ1 : β < 1 / 6) (hη : 0 ≤ η) (hη1 : η < 1 / 6)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) {w : Fin m → ZMod 2}
    (hclose : IsEtaClose η (codeOfMatrix C) w) :
    (1 / 2 : ℝ) * (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) <
      fourierCoeff (distDC C (ellDec n β)) w := by
  classical
  let ℓ := ellDec n β
  let S := Finset.univ.filter (· ∈ codeOfMatrix C)
  rw [fourierCoeff_distDC_eq_div hm hFR (even_ellDec n β) w]
  obtain ⟨v₀, hv₀C, hv₀le⟩ := (isEtaClose_iff_exists η (codeOfMatrix C) w).mp hclose
  have hv₀S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀C⟩
  have hnum_ge : fourierCoeff (distD m ℓ) (v₀ + w) ≤
      ∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w) :=
    Finset.single_le_sum (fun v _ ↦ fourierCoeff_distD_nonneg hm (even_ellDec n β) (v + w)) hv₀S
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h12η_pos : 0 < 1 - 2 * η := by linarith
  have hbias_ge : 1 - 2 * η ≤ 1 - 2 * (hammingNorm (v₀ + w) : ℝ) / (m : ℝ) := by
    have hdiv : (hammingNorm (v₀ + w) : ℝ) / (m : ℝ) ≤ η := (div_le_iff₀ hm0).mpr hv₀le
    rw [mul_div_assoc]; linarith
  have hpow_ge : (1 - 2 * η) ^ ℓ ≤ fourierCoeff (distD m ℓ) (v₀ + w) := by
    rw [fourierCoeff_distD hm]
    exact pow_le_pow_left₀ h12η_pos.le hbias_ge ℓ
  have hrpow_ge : (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) ≤ (1 - 2 * η) ^ ℓ := by
    rw [← Real.rpow_natCast (1 - 2 * η) ℓ]
    exact Real.rpow_le_rpow_of_exponent_ge h12η_pos (by linarith)
      (ellDec_le hβ (hβ1.trans (by norm_num))).le
  have hnum_lb := hrpow_ge.trans (hpow_ge.trans hnum_ge)
  have hden_ge : 1 ≤ ∑ v ∈ S, fourierCoeff (distD m ℓ) v :=
    one_le_sum_fourierCoeff_distD hm C (even_ellDec n β)
  have hden_lt : ∑ v ∈ S, fourierCoeff (distD m ℓ) v < 1 + (2 : ℝ) ^ (-(n : ℝ)) :=
    sum_fourierCoeff_distD_lt_one_add hm hn hβ hβ1 hFR hbal
  have h2n_lt1 : (2 : ℝ) ^ (-(n : ℝ)) < 1 := by
    rw [Real.rpow_neg two_pos.le, inv_lt_one_iff₀]
    refine Or.inr ?_
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Nat.cast_pos.mpr hn)
  have hden_lt2 : ∑ v ∈ S, fourierCoeff (distD m ℓ) v < 2 := by linarith
  have hden_pos : 0 < ∑ v ∈ S, fourierCoeff (distD m ℓ) v := by linarith
  have hA_pos : 0 < (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) :=
    Real.rpow_pos_of_pos h12η_pos _
  calc (1 / 2 : ℝ) * (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1))
      = (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) / 2 := by ring
    _ < (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) /
          (∑ v ∈ S, fourierCoeff (distD m ℓ) v) :=
        div_lt_div_of_pos_left hA_pos hden_pos hden_lt2
    _ ≤ (∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w)) /
          (∑ v ∈ S, fourierCoeff (distD m ℓ) v) :=
        div_le_div_of_nonneg_right hnum_lb hden_pos.le

/-- Repaired expectation upper bound for `β`-separated inputs (`≤ 2^{-n}`). -/
theorem bound_exp_dec_separated {m n : ℕ} {β : ℝ} (hm : 0 < m) (_hn : 0 < n)
    (hβ : 0 < β) (hβ1 : β < 1 / 6) {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hFR : IsFullRank C) (_hbal : IsBalancedCode β (codeOfMatrix C)) {w : Fin m → ZMod 2}
    (hsep : IsBetaSeparated β (codeOfMatrix C) w) :
    fourierCoeff (distDC C (ellDec n β)) w ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
  classical
  let ℓ := ellDec n β
  let S := Finset.univ.filter (· ∈ codeOfMatrix C)
  rw [fourierCoeff_distDC_eq_div hm hFR (even_ellDec n β) w]
  have hden_ge := one_le_sum_fourierCoeff_distD hm C (even_ellDec n β)
  have hnum_nonneg : 0 ≤ ∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w) :=
    Finset.sum_nonneg fun v _ ↦ fourierCoeff_distD_nonneg hm (even_ellDec n β) (v + w)
  have hdiv_le := div_le_self hnum_nonneg hden_ge
  rw [isBetaSeparated_def] at hsep
  have hterm : ∀ v ∈ S, fourierCoeff (distD m ℓ) (v + w) ≤ β ^ ℓ := fun v hv ↦ by
    have hbal_wv := hsep v (Finset.mem_filter.mp hv).2
    rw [add_comm] at hbal_wv
    exact fourierCoeff_distD_le_pow_of_isBalancedVec hm (even_ellDec n β) hbal_wv
  have hsum_le : ∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w) ≤ (2 : ℝ) ^ n * β ^ ℓ := by
    calc ∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w)
        ≤ ∑ _v ∈ S, β ^ ℓ := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * β ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ n * β ^ ℓ := by rw [card_filter_codeOfMatrix hFR]; norm_num
  exact hdiv_le.trans (hsum_le.trans (two_pow_mul_pow_ellDec_le hβ hβ1))

/-! ### Threshold, sample complexity, and `n ≥ 7` expectation gap -/

/-- Acceptance threshold `(1/3) * (1 - 2η)^{2(n / log₂(1/β) + 1)}` for the decision test. -/
noncomputable def decideThresh (n : ℕ) (β η : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1))

lemma decideThresh_def (n : ℕ) (β η : ℝ) :
    decideThresh n β η =
      (1 / 3 : ℝ) * (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) := by rfl

/-- Sample count `⌈2m / (t/2)²⌉` for the decision preprocessing advice. -/
noncomputable def decideNumSamples (m n : ℕ) (β η : ℝ) : ℕ :=
  Nat.ceil (2 * (m : ℝ) / (decideThresh n β η / 2) ^ 2)

lemma decideNumSamples_def (m n : ℕ) (β η : ℝ) :
    decideNumSamples m n β η =
      Nat.ceil (2 * (m : ℝ) / (decideThresh n β η / 2) ^ 2) := by rfl

private lemma logb_two_inv_beta_gt {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1 / 6) :
    (18 / 7 : ℝ) < Real.logb 2 (1 / β) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1β : 6 < 1 / β := (lt_div_iff₀ hβ).mpr (by linarith)
  have hpow_beta : (2 : ℝ) ^ (18 : ℕ) < (1 / β) ^ (7 : ℕ) :=
    (by norm_num : (2 : ℝ) ^ (18 : ℕ) < (6 : ℝ) ^ (7 : ℕ)).trans
      (pow_lt_pow_left₀ h1β (by norm_num) (by norm_num))
  have hlog_lt : 18 * Real.log 2 < 7 * Real.log (1 / β) := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hpow_beta
  rw [Real.logb, div_lt_div_iff₀ (by norm_num) hlog2_pos]
  linarith

/-- Explicit `n ≥ 7` expectation gap separating `2^{-n}` from `(1/6)(1 - 2η)^{2(n / log₂(1/β) + 1)}`
whenever `0 < β < 1/6` and `0 ≤ η < 1/6`. -/
theorem dec_gap_ineq {n : ℕ} {β η : ℝ} (hn : 7 ≤ n) (hβ : 0 < β) (hβ1 : β < 1 / 6)
    (_hη : 0 ≤ η) (hη1 : η < 1 / 6) :
    (2 : ℝ) ^ (-(n : ℝ)) <
      (1 / 6 : ℝ) * (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) := by
  have hlog_gt := logb_two_inv_beta_gt hβ hβ1
  have hn0 : (0 : ℝ) < n := by positivity
  have hexp_lt : 2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1) < 7 * (n : ℝ) / 9 + 2 := by
    have := div_lt_div_of_pos_left hn0 (by norm_num) hlog_gt
    linarith
  have hexp_nonneg : 0 ≤ 2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1) := by
    have : 0 < Real.logb 2 (1 / β) := lt_trans (by norm_num) hlog_gt
    positivity
  have hrpow12 : (2 / 3 : ℝ) ^ (7 * (n : ℝ) / 9 + 2) <
      (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) :=
    (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hexp_lt).trans_le
      (Real.rpow_le_rpow (by norm_num) (by linarith) hexp_nonneg)
  have hbase7 : (2 : ℝ) ^ (-7 : ℝ) < (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (67 / 9 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 9 (by positivity) ?_
    have hlhs : ((2 : ℝ) ^ (-7 : ℝ)) ^ (9 : ℕ) = ((2 : ℝ) ^ (63 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        show (-7 : ℝ) * ((9 : ℕ) : ℝ) = -((63 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have hrhs : ((1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (67 / 9 : ℝ)) ^ (9 : ℕ) =
        (2 : ℝ) ^ (58 : ℕ) / (3 : ℝ) ^ (76 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 / 3 : ℝ) ^ (67 / 9 : ℝ)) 9,
        ← Real.rpow_mul (by norm_num),
        show (67 / 9 : ℝ) * ((9 : ℕ) : ℝ) = ((67 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hlhs, hrhs, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (3 : ℝ) ^ (76 : ℕ) = (3 : ℝ) ^ (76 : ℕ) := one_mul _
      _ < (2 : ℝ) ^ (121 : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (58 : ℕ) * (2 : ℝ) ^ (63 : ℕ) := by norm_num
  have hstep : (2 : ℝ) ^ (-1 : ℝ) < (2 / 3 : ℝ) ^ (7 / 9 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 9 (by positivity) ?_
    have hlhs : ((2 : ℝ) ^ (-1 : ℝ)) ^ (9 : ℕ) = (2 : ℝ) ^ (-9 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have hrhs : ((2 / 3 : ℝ) ^ (7 / 9 : ℝ)) ^ (9 : ℕ) = (2 / 3 : ℝ) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (7 / 9 : ℝ) * ((9 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hlhs, hrhs]; norm_num
  have hn_sub : (0 : ℝ) ≤ (n : ℝ) - 7 := by
    have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htail_le : (2 : ℝ) ^ (-((n : ℝ) - 7)) ≤ ((2 / 3 : ℝ) ^ (7 / 9 : ℝ)) ^ ((n : ℝ) - 7) := by
    rw [show (2 : ℝ) ^ (-((n : ℝ) - 7)) = ((2 : ℝ) ^ (-1 : ℝ)) ^ ((n : ℝ) - 7) by
      rw [← Real.rpow_mul two_pos.le]; congr 1; ring]
    exact Real.rpow_le_rpow (by positivity) hstep.le hn_sub
  have hlhs_split : (2 : ℝ) ^ (-(n : ℝ)) = (2 : ℝ) ^ (-7 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - 7)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hrhs_split : (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (7 * (n : ℝ) / 9 + 2) =
      ((1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (67 / 9 : ℝ)) *
        ((2 / 3 : ℝ) ^ (7 / 9 : ℝ)) ^ ((n : ℝ) - 7) := by
    rw [← Real.rpow_mul (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2; ring
  have hcomp : (2 : ℝ) ^ (-(n : ℝ)) < (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (7 * (n : ℝ) / 9 + 2) := by
    rw [hlhs_split, hrhs_split]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hbase7 htail_le (by positivity) (by positivity)
  exact hcomp.trans (by gcongr)

private lemma two_mul_exp_neg_one_lt :
    2 * Real.exp (-1 : ℝ) < (2 : ℝ) ^ (-0.4 : ℝ) := by
  have hexp_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hinv_lt : Real.exp (-1 : ℝ) < 1 / 2.718 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp_gt
  refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
  have hrhs : ((2 : ℝ) ^ (-0.4 : ℝ)) ^ (5 : ℕ) = (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  have hlt5 : (2 * Real.exp (-1 : ℝ)) ^ (5 : ℕ) < (2 * (1 / 2.718 : ℝ)) ^ (5 : ℕ) :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  rw [hrhs]
  exact hlt5.trans (by norm_num)

/-- Under the product measure `distDC C (ellDec n β)^N`, with probability at least
`1 - (2 * exp(-1))^m > 1 - 2^(-0.4 m)`, the sampled advice works for every `w : Fin m → ZMod 2`
simultaneously. -/
theorem dec_adv_prob_ge {m n : ℕ} {β η : ℝ} (hm : 0 < m) (hn : 7 ≤ n)
    (hβ : 0 < β) (hβ1 : β < 1 / 6) (hη : 0 ≤ η) (hη1 : η < 1 / 6)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) :
    let ℓ := ellDec n β
    let t := decideThresh n β η
    let N := decideNumSamples m n β η
    let P := Measure.pi (fun _ : Fin N ↦ distDC C ℓ)
    1 - (2 : ℝ) ^ (-0.4 * (m : ℝ)) < 1 - (2 * Real.exp (-1 : ℝ)) ^ m ∧
      1 - (2 * Real.exp (-1 : ℝ)) ^ m ≤
        P.real {H : Fin N → Fin m → ZMod 2 | ∀ w : Fin m → ZMod 2,
          (IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
          (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false)} := by
  classical
  dsimp only
  let ℓ := ellDec n β
  let t := decideThresh n β η
  let δ := t / 2
  let N := decideNumSamples m n β η
  let μ := distDC C ℓ
  let P := Measure.pi (fun _ : Fin N ↦ μ)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : 0 < n := lt_of_lt_of_le (by omega) hn
  have h12η_pos : 0 < 1 - 2 * η := by linarith
  have ht_pos : 0 < t := by dsimp [t]; rw [decideThresh_def]; positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_eq : δ = (1 / 6 : ℝ) * (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) := by
    dsimp [δ, t]; rw [decideThresh_def]; ring
  have hN_ge : 2 * (m : ℝ) / δ ^ 2 ≤ (N : ℝ) := by
    dsimp [N]; rw [decideNumSamples_def]; exact Nat.le_ceil _
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hm_le_rate : (m : ℝ) ≤ δ ^ 2 * (N : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hN_ge (sq_nonneg δ)
    rw [show 2 * (m : ℝ) / δ ^ 2 * δ ^ 2 = 2 * (m : ℝ) by field_simp [hδ_pos.ne']] at hmul
    linarith
  have hbad_le : ∀ w : Fin m → ZMod 2,
      P.real {H : Fin N → Fin m → ZMod 2 |
        ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
           (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} ≤
        Real.exp (-(m : ℝ)) := by
    intro w
    let Y : Fin N → (Fin N → Fin m → ZMod 2) → ℝ := fun k H ↦ (-1 : ℝ) ^ (bitInner (H k) w).val
    have hindep : iIndepFun Y P :=
      (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
        (fun _ h ↦ (-1 : ℝ) ^ (bitInner h w).val) (fun _ ↦ measurable_of_countable _)
    have hmean : ∀ k : Fin N, P[Y k] = fourierCoeff μ w := fun k ↦ by
      have hlaw := (measurePreserving_eval (fun _ : Fin N ↦ μ) k).map_eq
      have himg : P[Y k] = ∫ h : Fin m → ZMod 2, (-1 : ℝ) ^ (bitInner h w).val ∂μ := by
        conv_rhs =>
          rw [← hlaw, integral_map (φ := fun H : Fin N → Fin m → ZMod 2 ↦ H k)
            (measurable_pi_apply k).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      rw [himg, fourierCoeff_def]
    have hsubG_pos : ∀ k : Fin N,
        HasSubgaussianMGF (fun H ↦ Y k H - fourierCoeff μ w) (1 : ℝ≥0) P := fun k ↦ by
      have hsub := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := Y k) (a := -1) (b := 1)
        (measurable_of_countable (Y k)).aemeasurable (ae_of_all _ fun H ↦ by
          dsimp [Y]; rw [Set.mem_Icc, ← abs_le, negOnePow_bit_abs])
      rw [show (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) by ext; norm_num, hmean k] at hsub
      exact hsub
    have hsubG_neg : ∀ k : Fin N,
        HasSubgaussianMGF (fun H ↦ -(Y k H - fourierCoeff μ w)) (1 : ℝ≥0) P :=
      fun k ↦ (hsubG_pos k).neg
    have hindep_c : iIndepFun (fun k H ↦ Y k H - fourierCoeff μ w) P := by
      simpa [Function.comp_def] using
        hindep.comp (fun _ y ↦ y - fourierCoeff μ w) (fun _ ↦ by fun_prop)
    have hindep_nc : iIndepFun (fun k H ↦ -(Y k H - fourierCoeff μ w)) P := by
      simpa [Function.comp_def] using
        hindep.comp (fun _ y ↦ -(y - fourierCoeff μ w)) (fun _ ↦ by fun_prop)
    have hsum_c : (∑ _k : Fin N, (1 : ℝ≥0)) = (N : ℝ≥0) := by simp [nsmul_eq_mul]
    have hrate : -(δ * (N : ℝ)) ^ 2 / (2 * ((N : ℝ≥0) : ℝ)) = -δ ^ 2 * (N : ℝ) / 2 := by
      push_cast; field_simp [hN0.ne']
    have hexp_le : Real.exp (-δ ^ 2 * (N : ℝ) / 2) ≤ Real.exp (-(m : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    by_cases hclose : IsEtaClose η (codeOfMatrix C) w
    · have hnotsep := not_isBetaSeparated_of_isEtaClose hm hβ1 hη1 hclose
      have hsub : {H : Fin N → Fin m → ZMod 2 |
          ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
             (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} ⊆
          {H | δ * (N : ℝ) ≤ ∑ k : Fin N, -(Y k H - fourierCoeff μ w)} := by
        intro H hH
        simp only [Set.mem_ofPred_eq] at hH ⊢
        have hfalse : decideEval N t H w = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hH ⟨fun _ ↦ ht, fun hs ↦ absurd hs hnotsep⟩
        rw [decideEval_eq_false_iff] at hfalse
        have hclose_exp := bound_exp_dec_close hm hn0 hβ hβ1 hη hη1 hFR hbal hclose
        have ht_lt : t < fourierCoeff μ w - δ := by
          have heq : t + δ =
              (1 / 2 : ℝ) * (1 - 2 * η) ^ (2 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) := by
            dsimp [δ, t]; rw [decideThresh_def]; ring
          linarith
        have hsum_le : ∑ k : Fin N, Y k H ≤ (fourierCoeff μ w - δ) * (N : ℝ) :=
          hfalse.trans (mul_lt_mul_of_pos_right ht_lt hN0).le
        simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_nc
        (s := Finset.univ) (fun k _ ↦ hsubG_neg k) (by positivity : 0 ≤ δ * (N : ℝ))
      rw [hsum_c, hrate] at hhoeff
      exact (measureReal_mono hsub).trans (hhoeff.trans hexp_le)
    · by_cases hsep : IsBetaSeparated β (codeOfMatrix C) w
      · have hsub : {H : Fin N → Fin m → ZMod 2 |
            ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
               (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} ⊆
            {H | δ * (N : ℝ) ≤ ∑ k : Fin N, (Y k H - fourierCoeff μ w)} := by
          intro H hH
          simp only [Set.mem_ofPred_eq] at hH ⊢
          have htrue : decideEval N t H w = true := by
            by_contra hnt
            exact hH ⟨fun hc ↦ absurd hc hclose, fun _ ↦ Bool.eq_false_iff.mpr hnt⟩
          rw [decideEval_eq_true_iff] at htrue
          have hsep_exp := bound_exp_dec_separated hm hn0 hβ hβ1 hFR hbal hsep
          have hgap := dec_gap_ineq hn hβ hβ1 hη hη1
          have ht_gt : fourierCoeff μ w + δ < t := by
            have heq : 2 * δ = t := by dsimp [δ]; ring
            linarith [hsep_exp, hgap, hδ_eq, heq]
          have hsum_ge : (fourierCoeff μ w + δ) * (N : ℝ) ≤ ∑ k : Fin N, Y k H :=
            (mul_lt_mul_of_pos_right ht_gt hN0).trans htrue |>.le
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          linarith
        have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_c
          (s := Finset.univ) (fun k _ ↦ hsubG_pos k) (by positivity : 0 ≤ δ * (N : ℝ))
        rw [hsum_c, hrate] at hhoeff
        exact (measureReal_mono hsub).trans (hhoeff.trans hexp_le)
      · have hempty : {H : Fin N → Fin m → ZMod 2 |
            ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
               (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} = ∅ := by
          ext H; simp [hclose, hsep]
        rw [hempty, measureReal_empty]; positivity
  have h1 : 1 - (2 : ℝ) ^ (-0.4 * (m : ℝ)) < 1 - (2 * Real.exp (-1 : ℝ)) ^ m := by
    have hlt := pow_lt_pow_left₀ two_mul_exp_neg_one_lt (by positivity) hm.ne'
    have hrhs : ((2 : ℝ) ^ (-0.4 : ℝ)) ^ m = (2 : ℝ) ^ (-0.4 * (m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    rw [hrhs] at hlt
    linarith
  refine ⟨h1, ?_⟩
  let Good : Set (Fin N → Fin m → ZMod 2) :=
    {H | ∀ w : Fin m → ZMod 2,
      (IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
      (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false)}
  have hcompl : Goodᶜ = ⋃ w ∈ (Finset.univ : Finset (Fin m → ZMod 2)),
      {H : Fin N → Fin m → ZMod 2 |
        ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
           (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} := by
    ext H; simp [Good]
  have hunion : P.real Goodᶜ ≤
      ∑ w : Fin m → ZMod 2, P.real {H : Fin N → Fin m → ZMod 2 |
        ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
           (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} := by
    rw [hcompl]; simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      (measure_biUnion_finset_le _ _)
  have hsum_bad : P.real Goodᶜ ≤ (2 * Real.exp (-1 : ℝ)) ^ m := by
    calc P.real Goodᶜ
        ≤ ∑ _w : Fin m → ZMod 2, Real.exp (-(m : ℝ)) :=
          hunion.trans (Finset.sum_le_sum fun w _ ↦ hbad_le w)
      _ = (2 : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ = (2 * Real.exp (-1 : ℝ)) ^ m := by
          rw [show Real.exp (-(m : ℝ)) = (Real.exp (-1 : ℝ)) ^ m by
            rw [← Real.exp_nat_mul]; congr 1; ring, mul_pow]
  have hprob_add : P.real Good + P.real Goodᶜ = 1 := by
    have hadd := measureReal_add_measureReal_compl (μ := P) (Set.toFinite Good).measurableSet
    rwa [probReal_univ] at hadd
  change 1 - (2 * Real.exp (-1 : ℝ)) ^ m ≤ P.real Good
  linarith

private lemma neg_log_one_sub_two_mul_le {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1 / 6) :
    -Real.log (1 - 2 * η) ≤ 3 * η := by
  have h12η_pos : 0 < 1 - 2 * η := by linarith
  have hlog_le := Real.log_le_sub_one_of_pos (inv_pos.mpr h12η_pos)
  rw [Real.log_inv] at hlog_le
  have hsub : (1 - 2 * η)⁻¹ - 1 = (2 * η) / (1 - 2 * η) := by field_simp [h12η_pos.ne']; ring
  have hdiv : (2 * η) / (1 - 2 * η) ≤ 3 * η := by rw [div_le_iff₀ h12η_pos]; nlinarith
  exact hlog_le.trans (hsub.le.trans hdiv)

/-- Advice length and asymptotic complexity bounds for `decideNumSamples`. -/
theorem dec_advice_size_bound :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {m n : ℕ} {β η : ℝ}, 0 < m → 0 < β → β < 1 / 6 → 0 ≤ η → η < 1 / 6 →
        (decideNumSamples m n β η : ℝ) ≤
          72 * (m : ℝ) * (1 - 2 * η) ^ (-4 * ((n : ℝ) / Real.logb 2 (1 / β) + 1)) + 1 ∧
        ((decideNumSamples m n β η * m : ℕ) : ℝ) ≤
          C₀ * (m : ℝ) ^ 2 * Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β)) + (m : ℝ) := by
  refine ⟨729 / 2, 12, by norm_num, by norm_num, ?_⟩
  intro m n β η _hm hβ hβ1 hη hη1
  have h12η_pos : 0 < 1 - 2 * η := by linarith
  have h12η_gt : (2 / 3 : ℝ) < 1 - 2 * η := by linarith
  have hβ_lt1 : β < 1 := hβ1.trans (by norm_num)
  have hlog_pos : 0 < Real.log (1 / β) := Real.log_pos ((one_lt_div hβ).mpr hβ_lt1)
  have hlogb_pos : 0 < Real.logb 2 (1 / β) := Real.logb_pos one_lt_two ((one_lt_div hβ).mpr hβ_lt1)
  let E := (n : ℝ) / Real.logb 2 (1 / β) + 1
  have harg_eq : 2 * (m : ℝ) / (decideThresh n β η / 2) ^ 2 =
      72 * (m : ℝ) * (1 - 2 * η) ^ (-4 * E) := by
    rw [decideThresh_def]
    have hsq : ((1 / 3 : ℝ) * (1 - 2 * η) ^ (2 * E) / 2) ^ 2 =
        (1 / 36 : ℝ) * (1 - 2 * η) ^ (4 * E) := by
      rw [div_pow, mul_pow, show ((1 - 2 * η) ^ (2 * E)) ^ (2 : ℕ) = (1 - 2 * η) ^ (4 * E) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h12η_pos.le]; congr 1; ring]
      norm_num; ring
    rw [hsq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg h12η_pos.le, neg_mul]
    ring
  have hN_le : (decideNumSamples m n β η : ℝ) ≤ 72 * (m : ℝ) * (1 - 2 * η) ^ (-4 * E) + 1 := by
    rw [decideNumSamples_def, harg_eq]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨hN_le, ?_⟩
  have hpow_split : (1 - 2 * η) ^ (-4 * E) =
      (1 - 2 * η) ^ (-4 : ℝ) * (1 - 2 * η) ^ (-4 * ((n : ℝ) / Real.logb 2 (1 / β))) := by
    rw [← Real.rpow_add h12η_pos]; congr 1; dsimp [E]; ring
  have hconst_le : (1 - 2 * η) ^ (-4 : ℝ) ≤ (81 / 16 : ℝ) := by
    rw [Real.rpow_neg h12η_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow4 : (16 / 81 : ℝ) ≤ (1 - 2 * η) ^ (4 : ℕ) :=
      (by norm_num : (16 / 81 : ℝ) = (2 / 3 : ℝ) ^ (4 : ℕ)).symm ▸
        pow_le_pow_left₀ (by norm_num) h12η_gt.le 4
    exact (inv_anti₀ (by norm_num) hpow4).trans (by norm_num)
  have hexp_le : (1 - 2 * η) ^ (-4 * ((n : ℝ) / Real.logb 2 (1 / β))) ≤
      Real.exp (12 * η * (n : ℝ) / Real.log (1 / β)) := by
    rw [Real.rpow_def_of_pos h12η_pos, Real.logb]
    refine Real.exp_le_exp.mpr ?_
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ 1 := (Real.log_lt_iff_lt_exp two_pos).mpr Real.exp_one_gt_two |>.le
    have hneg_log := neg_log_one_sub_two_mul_le hη hη1
    have hneg_log_nonneg : 0 ≤ -Real.log (1 - 2 * η) :=
      neg_nonneg.mpr (Real.log_nonpos h12η_pos.le (by linarith))
    rw [show Real.log (1 - 2 * η) * (-4 * ((n : ℝ) / (Real.log (1 / β) / Real.log 2))) =
        (4 * Real.log 2 * (-Real.log (1 - 2 * η))) * (n : ℝ) / Real.log (1 / β) by
      field_simp [hlog2_pos.ne', hlog_pos.ne']]
    have hcoeff : 4 * Real.log 2 * (-Real.log (1 - 2 * η)) ≤ 12 * η := by
      have h1 : 4 * Real.log 2 * (-Real.log (1 - 2 * η)) ≤ 4 * 1 * (-Real.log (1 - 2 * η)) :=
        mul_le_mul_of_nonneg_right (by linarith) hneg_log_nonneg
      linarith
    calc (4 * Real.log 2 * (-Real.log (1 - 2 * η))) * (n : ℝ) / Real.log (1 / β)
        ≤ (12 * η) * (n : ℝ) / Real.log (1 / β) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n))
            hlog_pos.le
      _ = 12 * η * (n : ℝ) / Real.log (1 / β) := by ring
  have hmul_m : ((decideNumSamples m n β η * m : ℕ) : ℝ) ≤
      (72 * (m : ℝ) * (1 - 2 * η) ^ (-4 * E) + 1) * (m : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_right hN_le (Nat.cast_nonneg m)
  have hcomb : (1 - 2 * η) ^ (-4 * E) ≤
      (81 / 16 : ℝ) * Real.exp (12 * η * (n : ℝ) / Real.log (1 / β)) := by
    rw [hpow_split]
    exact mul_le_mul hconst_le hexp_le (Real.rpow_nonneg h12η_pos.le _) (by positivity)
  calc ((decideNumSamples m n β η * m : ℕ) : ℝ)
      ≤ 72 * (m : ℝ) ^ 2 * (1 - 2 * η) ^ (-4 * E) + (m : ℝ) := by linarith [hmul_m]
    _ ≤ 72 * (m : ℝ) ^ 2 * ((81 / 16 : ℝ) * Real.exp (12 * η * (n : ℝ) / Real.log (1 / β))) +
          (m : ℝ) := by gcongr
    _ = (729 / 2 : ℝ) * (m : ℝ) ^ 2 * Real.exp (12 * η * (n : ℝ) / Real.log (1 / β)) +
          (m : ℝ) := by ring

/-! ### Good advice existence and preprocessing decision algorithm correctness -/

/-- Existence of good preprocessing advice `(h₁, ..., h_N)` deciding every `η`-close and
`β`-separated input `w` simultaneously. -/
theorem exists_good_decide_advice {m n : ℕ} {β η : ℝ} (hm : 0 < m) (hn : 7 ≤ n)
    (hβ : 0 < β) (hβ1 : β < 1 / 6) (hη : 0 ≤ η) (hη1 : η < 1 / 6)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) :
    ∃ H : Fin (decideNumSamples m n β η) → Fin m → ZMod 2,
      ∀ w : Fin m → ZMod 2,
        (IsEtaClose η (codeOfMatrix C) w →
          decideEval (decideNumSamples m n β η) (decideThresh n β η) H w = true) ∧
        (IsBetaSeparated β (codeOfMatrix C) w →
          decideEval (decideNumSamples m n β η) (decideThresh n β η) H w = false) := by
  have ⟨h1, h2⟩ := dec_adv_prob_ge hm hn hβ hβ1 hη hη1 hFR hbal
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpow_lt1 : (2 : ℝ) ^ (-0.4 * (m : ℝ)) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  let Good : Set (Fin (decideNumSamples m n β η) → Fin m → ZMod 2) :=
    {H | ∀ w : Fin m → ZMod 2,
      (IsEtaClose η (codeOfMatrix C) w →
        decideEval (decideNumSamples m n β η) (decideThresh n β η) H w = true) ∧
      (IsBetaSeparated β (codeOfMatrix C) w →
        decideEval (decideNumSamples m n β η) (decideThresh n β η) H w = false)}
  have hpos : 0 < (Measure.pi fun _ : Fin (decideNumSamples m n β η) ↦
      distDC C (ellDec n β)).real Good := by linarith [h1, h2]
  by_contra hnone; push Not at hnone
  have hempty : Good = ∅ := by ext H; simpa [Good] using hnone H
  rw [hempty, measureReal_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Preprocessing decision algorithm correctness and complexity for `n ≥ 7` with exact
`decideNumSamples m n β η`: for `0 < m`, `n ≥ 7`, `0 < β < 1/6`, and `0 < η < 1/6`, there is a
`PreprocessingAlgo` using `decideEval` that correctly classifies every `DBNCP` instance with
advice size and running time `N * m` bounded by
`C₀ * m² * exp(C₁ * η * n / log(1/β)) + m`. -/
theorem dec_alg_correct_ge_seven :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {m n : ℕ} {β η : ℝ},
        0 < m → 7 ≤ n → 0 < β → β < 1 / 6 → 0 < η → η < 1 / 6 →
        ∃ H : Matrix (Fin m) (Fin n) (ZMod 2) →
            Fin (decideNumSamples m n β η) → Fin m → ZMod 2,
          let N := decideNumSamples m n β η
          let t := decideThresh n β η
          let A := decideAlgo N t H (N * m) (N * m)
          (∀ (C : Matrix (Fin m) (Fin n) (ZMod 2)) (w : Fin m → ZMod 2),
            IsDBNCPInstance β η C w →
              (IsEtaClose η (codeOfMatrix C) w → A.eval (A.advice C) w = true) ∧
              (IsBetaSeparated β (codeOfMatrix C) w → A.eval (A.advice C) w = false)) ∧
          A.adviceBits = N * m ∧ A.timeSteps = N * m ∧
          (N * m : ℝ) ≤
            C₀ * (m : ℝ) ^ 2 * Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β)) + (m : ℝ) := by
  classical
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ := dec_advice_size_bound
  refine ⟨C₀, C₁, hC₀, hC₁, fun {m n β η} hm hn hβ hβ1 hη hη1 ↦ ?_⟩
  let H : Matrix (Fin m) (Fin n) (ZMod 2) →
      Fin (decideNumSamples m n β η) → Fin m → ZMod 2 := fun C ↦
    if h : IsFullRank C ∧ IsBalancedCode β (codeOfMatrix C) then
      Classical.choose (exists_good_decide_advice hm hn hβ hβ1 hη.le hη1 h.1 h.2)
    else 0
  refine ⟨H, fun C w hinst ↦ ?_, decideAlgo_adviceBits _ _ _ _ _,
    decideAlgo_timeSteps _ _ _ _ _, by simpa using (hbound hm hβ hβ1 hη.le hη1).2⟩
  have hcond : IsFullRank C ∧ IsBalancedCode β (codeOfMatrix C) := ⟨hinst.fullRank, hinst.balanced⟩
  have hH : H C = Classical.choose
      (exists_good_decide_advice hm hn hβ hβ1 hη.le hη1 hcond.1 hcond.2) := by
    dsimp only [H]; split_ifs; rfl
  simpa [decideAlgo_eval, decideAlgo_advice, hH] using
    Classical.choose_spec (exists_good_decide_advice hm hn hβ hβ1 hη.le hη1 hcond.1 hcond.2) w

private lemma exists_good_decide_advice_of_le {m n n' : ℕ} {β η : ℝ} (hm : 0 < m)
    (hn' : 7 ≤ n') (hn_le : n ≤ n')
    (hβ : 0 < β) (hβ1 : β < 1 / 6) (hη : 0 ≤ η) (hη1 : η < 1 / 6)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) :
    ∃ H : Fin (decideNumSamples m n' β η) → Fin m → ZMod 2,
      ∀ w : Fin m → ZMod 2,
        (IsEtaClose η (codeOfMatrix C) w →
          decideEval (decideNumSamples m n' β η) (decideThresh n' β η) H w = true) ∧
        (IsBetaSeparated β (codeOfMatrix C) w →
          decideEval (decideNumSamples m n' β η) (decideThresh n' β η) H w = false) := by
  classical
  let ℓ := ellDec n' β
  let t := decideThresh n' β η
  let δ := t / 2
  let N := decideNumSamples m n' β η
  let μ := distDC C ℓ
  let P := Measure.pi (fun _ : Fin N ↦ μ)
  let S := Finset.univ.filter (· ∈ codeOfMatrix C)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn'0 : 0 < n' := lt_of_lt_of_le (by omega) hn'
  have h12η_pos : 0 < 1 - 2 * η := by linarith
  have ht_pos : 0 < t := by dsimp [t]; rw [decideThresh_def]; positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_eq : δ = (1 / 6 : ℝ) * (1 - 2 * η) ^ (2 * ((n' : ℝ) / Real.logb 2 (1 / β) + 1)) := by
    dsimp [δ, t]; rw [decideThresh_def]; ring
  have hN_ge : 2 * (m : ℝ) / δ ^ 2 ≤ (N : ℝ) := by
    dsimp [N]; rw [decideNumSamples_def]; exact Nat.le_ceil _
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hm_le_rate : (m : ℝ) ≤ δ ^ 2 * (N : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hN_ge (sq_nonneg δ)
    rw [show 2 * (m : ℝ) / δ ^ 2 * δ ^ 2 = 2 * (m : ℝ) by field_simp [hδ_pos.ne']] at hmul
    linarith
  have h2pow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n' :=
    pow_le_pow_right₀ one_le_two hn_le
  have hden_lt2 : ∑ v ∈ S, fourierCoeff (distD m ℓ) v < 2 := by
    have h0S : (0 : Fin m → ZMod 2) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (codeOfMatrix C).zero_mem⟩
    have hsplit : ∑ v ∈ S, fourierCoeff (distD m ℓ) v =
        1 + ∑ v ∈ S.erase 0, fourierCoeff (distD m ℓ) v := by
      rw [← Finset.add_sum_erase S (fun v ↦ fourierCoeff (distD m ℓ) v) h0S, fourierCoeff_zero]
    have hterm : ∀ v ∈ S.erase 0, fourierCoeff (distD m ℓ) v ≤ β ^ ℓ := fun v hv ↦
      fourierCoeff_distD_le_pow_of_isBalancedVec hm (even_ellDec n' β)
        ((isBalancedCode_def _ _).mp hbal v (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
          (Finset.ne_of_mem_erase hv))
    have hsum_le : ∑ v ∈ S.erase 0, fourierCoeff (distD m ℓ) v ≤ ((2 : ℝ) ^ n' - 1) * β ^ ℓ := by
      calc ∑ v ∈ S.erase 0, fourierCoeff (distD m ℓ) v
          ≤ ∑ _v ∈ S.erase 0, β ^ ℓ := Finset.sum_le_sum hterm
        _ = ((S.erase 0).card : ℝ) * β ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 : ℝ) ^ n - 1) * β ^ ℓ := by
            rw [Finset.card_erase_of_mem h0S, card_filter_codeOfMatrix hFR,
              Nat.cast_sub Nat.one_le_two_pow]
            norm_num
        _ ≤ ((2 : ℝ) ^ n' - 1) * β ^ ℓ :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hβ.le ℓ)
    have hlt := hsum_le.trans_lt (two_pow_sub_one_mul_pow_ellDec_lt hn'0 hβ hβ1)
    have h2n'_lt1 : (2 : ℝ) ^ (-(n' : ℝ)) < 1 := by
      rw [Real.rpow_neg two_pos.le, inv_lt_one_iff₀]
      refine Or.inr ?_
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Nat.cast_pos.mpr hn'0)
    linarith
  have hclose_exp_bound : ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
      (1 / 2 : ℝ) * (1 - 2 * η) ^ (2 * ((n' : ℝ) / Real.logb 2 (1 / β) + 1)) <
        fourierCoeff μ w := by
    intro w hclose
    dsimp [μ]
    rw [fourierCoeff_distDC_eq_div hm hFR (even_ellDec n' β) w]
    obtain ⟨v₀, hv₀C, hv₀le⟩ := (isEtaClose_iff_exists η (codeOfMatrix C) w).mp hclose
    have hv₀S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀C⟩
    have hnum_ge : fourierCoeff (distD m ℓ) (v₀ + w) ≤
        ∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w) :=
      Finset.single_le_sum (fun v _ ↦ fourierCoeff_distD_nonneg hm (even_ellDec n' β) (v + w)) hv₀S
    have hbias_ge : 1 - 2 * η ≤ 1 - 2 * (hammingNorm (v₀ + w) : ℝ) / (m : ℝ) := by
      have hdiv : (hammingNorm (v₀ + w) : ℝ) / (m : ℝ) ≤ η := (div_le_iff₀ hm0).mpr hv₀le
      rw [mul_div_assoc]; linarith
    have hpow_ge : (1 - 2 * η) ^ ℓ ≤ fourierCoeff (distD m ℓ) (v₀ + w) := by
      rw [fourierCoeff_distD hm]
      exact pow_le_pow_left₀ h12η_pos.le hbias_ge ℓ
    have hrpow_ge : (1 - 2 * η) ^ (2 * ((n' : ℝ) / Real.logb 2 (1 / β) + 1)) ≤ (1 - 2 * η) ^ ℓ := by
      rw [← Real.rpow_natCast (1 - 2 * η) ℓ]
      exact Real.rpow_le_rpow_of_exponent_ge h12η_pos (by linarith)
        (ellDec_le hβ (hβ1.trans (by norm_num))).le
    have hnum_lb := hrpow_ge.trans (hpow_ge.trans hnum_ge)
    have hden_ge : 1 ≤ ∑ v ∈ S, fourierCoeff (distD m ℓ) v :=
      one_le_sum_fourierCoeff_distD hm C (even_ellDec n' β)
    have hden_pos : 0 < ∑ v ∈ S, fourierCoeff (distD m ℓ) v := by linarith
    have hA_pos : 0 < (1 - 2 * η) ^ (2 * ((n' : ℝ) / Real.logb 2 (1 / β) + 1)) :=
      Real.rpow_pos_of_pos h12η_pos _
    calc (1 / 2 : ℝ) * (1 - 2 * η) ^ (2 * ((n' : ℝ) / Real.logb 2 (1 / β) + 1))
        = (1 - 2 * η) ^ (2 * ((n' : ℝ) / Real.logb 2 (1 / β) + 1)) / 2 := by ring
      _ < (1 - 2 * η) ^ (2 * ((n' : ℝ) / Real.logb 2 (1 / β) + 1)) /
            (∑ v ∈ S, fourierCoeff (distD m ℓ) v) :=
          div_lt_div_of_pos_left hA_pos hden_pos hden_lt2
      _ ≤ (∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w)) /
            (∑ v ∈ S, fourierCoeff (distD m ℓ) v) :=
          div_le_div_of_nonneg_right hnum_lb hden_pos.le
  have hsep_exp_bound : ∀ w : Fin m → ZMod 2, IsBetaSeparated β (codeOfMatrix C) w →
      fourierCoeff μ w ≤ (2 : ℝ) ^ (-(n' : ℝ)) := by
    intro w hsep
    dsimp [μ]
    rw [fourierCoeff_distDC_eq_div hm hFR (even_ellDec n' β) w]
    have hden_ge := one_le_sum_fourierCoeff_distD hm C (even_ellDec n' β)
    have hnum_nonneg : 0 ≤ ∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w) :=
      Finset.sum_nonneg fun v _ ↦ fourierCoeff_distD_nonneg hm (even_ellDec n' β) (v + w)
    have hdiv_le := div_le_self hnum_nonneg hden_ge
    rw [isBetaSeparated_def] at hsep
    have hterm : ∀ v ∈ S, fourierCoeff (distD m ℓ) (v + w) ≤ β ^ ℓ := fun v hv ↦ by
      have hbal_wv := hsep v (Finset.mem_filter.mp hv).2
      rw [add_comm] at hbal_wv
      exact fourierCoeff_distD_le_pow_of_isBalancedVec hm (even_ellDec n' β) hbal_wv
    have hsum_le : ∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w) ≤ (2 : ℝ) ^ n' * β ^ ℓ := by
      calc ∑ v ∈ S, fourierCoeff (distD m ℓ) (v + w)
          ≤ ∑ _v ∈ S, β ^ ℓ := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * β ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 : ℝ) ^ n * β ^ ℓ := by rw [card_filter_codeOfMatrix hFR]; norm_num
        _ ≤ (2 : ℝ) ^ n' * β ^ ℓ := mul_le_mul_of_nonneg_right h2pow_le (pow_nonneg hβ.le ℓ)
    exact hdiv_le.trans (hsum_le.trans (two_pow_mul_pow_ellDec_le hβ hβ1))
  have hbad_le : ∀ w : Fin m → ZMod 2,
      P.real {H : Fin N → Fin m → ZMod 2 |
        ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
           (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} ≤
        Real.exp (-(m : ℝ)) := by
    intro w
    let Y : Fin N → (Fin N → Fin m → ZMod 2) → ℝ := fun k H ↦ (-1 : ℝ) ^ (bitInner (H k) w).val
    have hindep : iIndepFun Y P :=
      (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
        (fun _ h ↦ (-1 : ℝ) ^ (bitInner h w).val) (fun _ ↦ measurable_of_countable _)
    have hmean : ∀ k : Fin N, P[Y k] = fourierCoeff μ w := fun k ↦ by
      have hlaw := (measurePreserving_eval (fun _ : Fin N ↦ μ) k).map_eq
      have himg : P[Y k] = ∫ h : Fin m → ZMod 2, (-1 : ℝ) ^ (bitInner h w).val ∂μ := by
        conv_rhs =>
          rw [← hlaw, integral_map (φ := fun H : Fin N → Fin m → ZMod 2 ↦ H k)
            (measurable_pi_apply k).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      rw [himg, fourierCoeff_def]
    have hsubG_pos : ∀ k : Fin N,
        HasSubgaussianMGF (fun H ↦ Y k H - fourierCoeff μ w) (1 : ℝ≥0) P := fun k ↦ by
      have hsub := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := Y k) (a := -1) (b := 1)
        (measurable_of_countable (Y k)).aemeasurable (ae_of_all _ fun H ↦ by
          dsimp [Y]; rw [Set.mem_Icc, ← abs_le, negOnePow_bit_abs])
      rw [show (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) by ext; norm_num, hmean k] at hsub
      exact hsub
    have hsubG_neg : ∀ k : Fin N,
        HasSubgaussianMGF (fun H ↦ -(Y k H - fourierCoeff μ w)) (1 : ℝ≥0) P :=
      fun k ↦ (hsubG_pos k).neg
    have hindep_c : iIndepFun (fun k H ↦ Y k H - fourierCoeff μ w) P := by
      simpa [Function.comp_def] using
        hindep.comp (fun _ y ↦ y - fourierCoeff μ w) (fun _ ↦ by fun_prop)
    have hindep_nc : iIndepFun (fun k H ↦ -(Y k H - fourierCoeff μ w)) P := by
      simpa [Function.comp_def] using
        hindep.comp (fun _ y ↦ -(y - fourierCoeff μ w)) (fun _ ↦ by fun_prop)
    have hsum_c : (∑ _k : Fin N, (1 : ℝ≥0)) = (N : ℝ≥0) := by simp [nsmul_eq_mul]
    have hrate : -(δ * (N : ℝ)) ^ 2 / (2 * ((N : ℝ≥0) : ℝ)) = -δ ^ 2 * (N : ℝ) / 2 := by
      push_cast; field_simp [hN0.ne']
    have hexp_le : Real.exp (-δ ^ 2 * (N : ℝ) / 2) ≤ Real.exp (-(m : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    by_cases hclose : IsEtaClose η (codeOfMatrix C) w
    · have hnotsep := not_isBetaSeparated_of_isEtaClose hm hβ1 hη1 hclose
      have hsub : {H : Fin N → Fin m → ZMod 2 |
          ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
             (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} ⊆
          {H | δ * (N : ℝ) ≤ ∑ k : Fin N, -(Y k H - fourierCoeff μ w)} := by
        intro H hH
        simp only [Set.mem_ofPred_eq] at hH ⊢
        have hfalse : decideEval N t H w = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hH ⟨fun _ ↦ ht, fun hs ↦ absurd hs hnotsep⟩
        rw [decideEval_eq_false_iff] at hfalse
        have hclose_exp := hclose_exp_bound w hclose
        have ht_lt : t < fourierCoeff μ w - δ := by
          have heq : t + δ =
              (1 / 2 : ℝ) * (1 - 2 * η) ^ (2 * ((n' : ℝ) / Real.logb 2 (1 / β) + 1)) := by
            dsimp [δ, t]; rw [decideThresh_def]; ring
          linarith
        have hsum_le : ∑ k : Fin N, Y k H ≤ (fourierCoeff μ w - δ) * (N : ℝ) :=
          hfalse.trans (mul_lt_mul_of_pos_right ht_lt hN0).le
        simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_nc
        (s := Finset.univ) (fun k _ ↦ hsubG_neg k) (by positivity : 0 ≤ δ * (N : ℝ))
      rw [hsum_c, hrate] at hhoeff
      exact (measureReal_mono hsub).trans (hhoeff.trans hexp_le)
    · by_cases hsep : IsBetaSeparated β (codeOfMatrix C) w
      · have hsub : {H : Fin N → Fin m → ZMod 2 |
            ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
               (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} ⊆
            {H | δ * (N : ℝ) ≤ ∑ k : Fin N, (Y k H - fourierCoeff μ w)} := by
          intro H hH
          simp only [Set.mem_ofPred_eq] at hH ⊢
          have htrue : decideEval N t H w = true := by
            by_contra hnt
            exact hH ⟨fun hc ↦ absurd hc hclose, fun _ ↦ Bool.eq_false_iff.mpr hnt⟩
          rw [decideEval_eq_true_iff] at htrue
          have hsep_exp := hsep_exp_bound w hsep
          have hgap := dec_gap_ineq hn' hβ hβ1 hη hη1
          have ht_gt : fourierCoeff μ w + δ < t := by
            have heq : 2 * δ = t := by dsimp [δ]; ring
            linarith [hsep_exp, hgap, hδ_eq, heq]
          have hsum_ge : (fourierCoeff μ w + δ) * (N : ℝ) ≤ ∑ k : Fin N, Y k H :=
            (mul_lt_mul_of_pos_right ht_gt hN0).trans htrue |>.le
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          linarith
        have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_c
          (s := Finset.univ) (fun k _ ↦ hsubG_pos k) (by positivity : 0 ≤ δ * (N : ℝ))
        rw [hsum_c, hrate] at hhoeff
        exact (measureReal_mono hsub).trans (hhoeff.trans hexp_le)
      · have hempty : {H : Fin N → Fin m → ZMod 2 |
            ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
               (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} = ∅ := by
          ext H; simp [hclose, hsep]
        rw [hempty, measureReal_empty]; positivity
  let Good : Set (Fin N → Fin m → ZMod 2) :=
    {H | ∀ w : Fin m → ZMod 2,
      (IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
      (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false)}
  have hcompl : Goodᶜ = ⋃ w ∈ (Finset.univ : Finset (Fin m → ZMod 2)),
      {H : Fin N → Fin m → ZMod 2 |
        ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
           (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} := by
    ext H; simp [Good]
  have hunion : P.real Goodᶜ ≤
      ∑ w : Fin m → ZMod 2, P.real {H : Fin N → Fin m → ZMod 2 |
        ¬ ((IsEtaClose η (codeOfMatrix C) w → decideEval N t H w = true) ∧
           (IsBetaSeparated β (codeOfMatrix C) w → decideEval N t H w = false))} := by
    rw [hcompl]; simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      (measure_biUnion_finset_le _ _)
  have hsum_bad : P.real Goodᶜ ≤ (2 * Real.exp (-1 : ℝ)) ^ m := by
    calc P.real Goodᶜ
        ≤ ∑ _w : Fin m → ZMod 2, Real.exp (-(m : ℝ)) :=
          hunion.trans (Finset.sum_le_sum fun w _ ↦ hbad_le w)
      _ = (2 : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ = (2 * Real.exp (-1 : ℝ)) ^ m := by
          rw [show Real.exp (-(m : ℝ)) = (Real.exp (-1 : ℝ)) ^ m by
            rw [← Real.exp_nat_mul]; congr 1; ring, mul_pow]
  have hlt1 : (2 * Real.exp (-1 : ℝ)) ^ m < 1 :=
    (pow_lt_pow_left₀ two_mul_exp_neg_one_lt (by positivity) hm.ne').trans
      (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
  have hprob_add : P.real Good + P.real Goodᶜ = 1 := by
    have hadd := measureReal_add_measureReal_compl (μ := P) (Set.toFinite Good).measurableSet
    rwa [probReal_univ] at hadd
  have hpos : 0 < P.real Good := by linarith
  by_contra hnone; push Not at hnone
  have hempty : Good = ∅ := by ext H; simpa [Good] using hnone H
  rw [hempty, measureReal_empty] at hpos
  exact lt_irrefl 0 hpos

/-- **Proposition 3.1 (`the:dec_alg`, `algo.tex:9-12`)**:
for all `m, n ∈ ℕ` with `m > 0`, `0 < β < 1/6`, and `0 < η < 1/6`, there is an algorithm with
preprocessing (`decideAlgo`) for `DBNCP_{β, η}` whose advice size and running time are both
bounded by `C₀ * m² * exp(C₁ * η * n / log(1/β))`. -/
theorem dec_alg_correct :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {m n : ℕ} {β η : ℝ},
        0 < m → 0 < β → β < 1 / 6 → 0 < η → η < 1 / 6 →
        ∃ (N : ℕ) (t : ℝ)
          (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2),
          let A := decideAlgo N t H (N * m) (N * m)
          (∀ (C : Matrix (Fin m) (Fin n) (ZMod 2)) (w : Fin m → ZMod 2),
            IsDBNCPInstance β η C w →
              (IsEtaClose η (codeOfMatrix C) w → A.eval (A.advice C) w = true) ∧
              (IsBetaSeparated β (codeOfMatrix C) w → A.eval (A.advice C) w = false)) ∧
          A.adviceBits = N * m ∧ A.timeSteps = N * m ∧
          (N * m : ℝ) ≤
            C₀ * (m : ℝ) ^ 2 * Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β)) := by
  classical
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ := dec_advice_size_bound
  refine ⟨C₀ * Real.exp (7 * C₁) + 1, C₁, by positivity, hC₁,
    fun {m n β η} hm hβ hβ1 hη hη1 ↦ ?_⟩
  let n' := max n 7
  let N := decideNumSamples m n' β η
  let t := decideThresh n' β η
  have hn' : 7 ≤ n' := le_max_right n 7
  have hn_le : n ≤ n' := le_max_left n 7
  let H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2 := fun C ↦
    if h : IsFullRank C ∧ IsBalancedCode β (codeOfMatrix C) then
      Classical.choose (exists_good_decide_advice_of_le hm hn' hn_le hβ hβ1 hη.le hη1 h.1 h.2)
    else 0
  refine ⟨N, t, H, fun C w hinst ↦ ?_, decideAlgo_adviceBits _ _ _ _ _,
    decideAlgo_timeSteps _ _ _ _ _, ?_⟩
  · have hcond : IsFullRank C ∧ IsBalancedCode β (codeOfMatrix C) :=
    ⟨hinst.fullRank, hinst.balanced⟩
    have hH : H C = Classical.choose
        (exists_good_decide_advice_of_le hm hn' hn_le hβ hβ1 hη.le hη1 hcond.1 hcond.2) := by
      dsimp only [H]; split_ifs; rfl
    simpa [decideAlgo_eval, decideAlgo_advice, hH] using
      Classical.choose_spec
        (exists_good_decide_advice_of_le hm hn' hn_le hβ hβ1 hη.le hη1 hcond.1 hcond.2) w
  · have hb := (hbound (n := n') hm hβ hβ1 hη.le hη1).2
    have hn'_le : (n' : ℝ) ≤ (n : ℝ) + 7 := by
      dsimp [n']
      exact_mod_cast Nat.max_le.mpr ⟨by omega, by omega⟩
    have h1β : Real.exp 1 < 1 / β := by
      have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h6 : (6 : ℝ) < 1 / β := (lt_div_iff₀ hβ).mpr (by linarith)
      linarith
    have hlog1 : 1 < Real.log (1 / β) := by
      simpa using Real.log_lt_log (Real.exp_pos 1) h1β
    have hlog_pos : 0 < Real.log (1 / β) := lt_trans zero_lt_one hlog1
    have hexp_n' : Real.exp (C₁ * η * (n' : ℝ) / Real.log (1 / β)) ≤
        Real.exp (7 * C₁) * Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : C₁ * η * (n' : ℝ) / Real.log (1 / β) ≤
          C₁ * η * ((n : ℝ) + 7) / Real.log (1 / β) := by gcongr
      have h2 : C₁ * η * ((n : ℝ) + 7) / Real.log (1 / β) =
          C₁ * η * (n : ℝ) / Real.log (1 / β) + 7 * C₁ * (η / Real.log (1 / β)) := by ring
      have h3 : η / Real.log (1 / β) ≤ 1 := (div_le_one hlog_pos).mpr (by linarith)
      have h4 : 7 * C₁ * (η / Real.log (1 / β)) ≤ 7 * C₁ * 1 := by gcongr
      linarith
    have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 * Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β)) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have hexp1 : (1 : ℝ) ≤ Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β)) :=
        Real.one_le_exp (by positivity)
      calc (m : ℝ) ≤ (m : ℝ) ^ 2 * 1 := by linarith
        _ ≤ (m : ℝ) ^ 2 * Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β)) := by gcongr
    have hcast : ((N * m : ℕ) : ℝ) = (N : ℝ) * (m : ℝ) := by push_cast; rfl
    rw [← hcast]
    calc ((N * m : ℕ) : ℝ)
        ≤ C₀ * (m : ℝ) ^ 2 * Real.exp (C₁ * η * (n' : ℝ) / Real.log (1 / β)) + (m : ℝ) := hb
      _ ≤ C₀ * (m : ℝ) ^ 2 *
            (Real.exp (7 * C₁) * Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β))) +
          (m : ℝ) ^ 2 * Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β)) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_n' (by positivity)) hm_sq
      _ = (C₀ * Real.exp (7 * C₁) + 1) * (m : ℝ) ^ 2 *
            Real.exp (C₁ * η * (n : ℝ) / Real.log (1 / β)) := by ring

private def witnessMatrix : Matrix (Fin 128) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ if Nat.testBit i.val j.val then 1 else 0

private lemma witnessMatrix_mulVec_weight (x : Fin 7 → ZMod 2) (hx : x ≠ 0) :
    hammingNorm (witnessMatrix *ᵥ x) = 64 := by
  classical
  have hz_two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hx0 : x j₀ = 1 := (hz_two (x j₀)).resolve_left hj₀
  let σ : Fin 128 → Fin 128 := fun i ↦
    ⟨i.val ^^^ 2 ^ j₀.val, Nat.xor_lt_two_pow (n := 7) i.isLt
      (Nat.pow_lt_pow_right (by omega) j₀.isLt)⟩
  have hσ_invol : Function.Involutive σ := fun i ↦ by ext; simp [σ, Nat.xor_assoc]
  have hflip : ∀ i : Fin 128, (witnessMatrix *ᵥ x) (σ i) = (witnessMatrix *ᵥ x) i + 1 := by
    intro i
    have hcol : ∀ j : Fin 7, witnessMatrix (σ i) j =
        if j = j₀ then witnessMatrix i j + 1 else witnessMatrix i j := fun j ↦ by
      simp only [witnessMatrix, Matrix.of_apply, σ, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hj : j = j₀
      · subst hj; simp only [decide_true]; cases Nat.testBit i.val j.val <;> decide
      · have hne : j₀.val ≠ j.val := Fin.val_ne_of_ne (Ne.symm hj); simp [hj, hne]
    simp only [mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin 7))
        (fun j ↦ witnessMatrix i j * x j) (Finset.mem_univ j₀)]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, witnessMatrix (σ i) j * x j =
        ∑ j ∈ Finset.univ.erase j₀, witnessMatrix i j * x j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hcol j, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hj))]
    rw [hcol j₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hx0, mul_one, mul_one, hrest]; ring
  let S1 := Finset.univ.filter fun i : Fin 128 ↦ (witnessMatrix *ᵥ x) i ≠ 0
  let S0 := Finset.univ.filter fun i : Fin 128 ↦ (witnessMatrix *ᵥ x) i = 0
  have hbij : S1.card = S0.card := by
    refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_)
      (fun _ _ _ _ hab ↦ hσ_invol.injective hab) (fun i hi ↦ ?_)
    · simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hflip i, (hz_two _).resolve_left hi]
      exact CharTwo.add_self_eq_zero 1
    · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨σ i, ?_, hσ_invol i⟩
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hflip i, hi, zero_add]; decide
  have hpart : S1.card + S0.card = 128 := by
    have hdisj : Disjoint S1 S0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 ↦ h1 h0
    have hunion : S1 ∪ S0 = Finset.univ := by
      ext i
      simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      exact iff_true_intro (ne_or_eq _ _)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hnorm : hammingNorm (witnessMatrix *ᵥ x) = S1.card := by rfl
  omega

/-- Non-vacuity witness showing the `n ≥ 7` decision hypotheses hold on a genuine `DBNCP`
code (`m = 128, n = 7, β = 1/8, η = 1/16`), where all nonzero codewords have weight `64`. -/
theorem exists_nontrivial_dbncp_witness_ge_seven :
    ∃ (C : Matrix (Fin 128) (Fin 7) (ZMod 2)) (w : Fin 128 → ZMod 2),
      IsDBNCPInstance (1 / 8 : ℝ) (1 / 16 : ℝ) C w ∧
      IsEtaClose (1 / 16 : ℝ) (codeOfMatrix C) w := by
  have hFR : IsFullRank witnessMatrix := by
    rw [isFullRank_iff_ker_eq_bot]
    intro x hx
    by_contra hx0
    have hw := witnessMatrix_mulVec_weight x hx0
    rw [hx, hammingNorm_zero] at hw; omega
  have hbal : IsBalancedCode (1 / 8 : ℝ) (codeOfMatrix witnessMatrix) := by
    rw [isBalancedCode_def]
    intro v hv hv0
    obtain ⟨x, rfl⟩ := (mem_codeOfMatrix_iff witnessMatrix v).mp hv
    rw [isBalancedVec_def, witnessMatrix_mulVec_weight x fun h0 ↦ hv0 (by simp [h0])]
    norm_num
  have hclose : IsEtaClose (1 / 16 : ℝ) (codeOfMatrix witnessMatrix) 0 := by
    rw [isEtaClose_iff_exists]
    exact ⟨0, (codeOfMatrix witnessMatrix).zero_mem, by simp⟩
  exact ⟨witnessMatrix, 0, ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    hFR, hbal, Or.inl hclose⟩, hclose⟩

end Papers.arxiv_2510_14347
