/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrityunjoy Charan, Jaban Meher, and Siddhi
   Pathak, "Variant of Ramanujan polynomials and a conjecture of Maji & Sarkar",
   arXiv:2507.12080 (v1), https://arxiv.org/abs/2507.12080. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12080.PolynomialDefs
public import Papers.arxiv_2507_12080.ZetaBounds

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.Harmonic.OddZetaBound
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Polynomial.Basic

/-!
# Real Zeros of Variant Ramanujan Polynomials

Formalizes real zeros at `±1` (Proposition 3.1), real-root counts and simplicity for odd `\ell`
(Proposition 3.2 via Descartes' rule of signs), lower bounds on real-root counts for even
`\ell ≥ 2` (Proposition 3.3), and the canonical largest real roots `betaZero` (`\beta_{k,\ell}`)
and `alphaZero` (`\alpha_{k,\ell}`) from
`On_Maji-Sarkar_conjecture.tex` (arXiv:2507.12080).

## Main declarations

* `Papers.arxiv_2507_12080.eval_one_ramanujanVariantPoly_eq_zero`,
  `Papers.arxiv_2507_12080.eval_neg_one_ramanujanVariantPoly_eq_zero`,
  `Papers.arxiv_2507_12080.eval_one_monicEvenCounterpart_eq_zero`,
  `Papers.arxiv_2507_12080.eval_neg_one_monicEvenCounterpart_eq_zero`: zeros at `±1` for even `k`.
* `Papers.arxiv_2507_12080.eval_one_monicEvenCounterpart_lt_zero_of_odd`,
  `Papers.arxiv_2507_12080.eval_neg_one_monicEvenCounterpart_lt_zero_of_odd`,
  `Papers.arxiv_2507_12080.eval_one_monicEvenCounterpart_lt_zero_of_even_odd`,
  `Papers.arxiv_2507_12080.derivative_eval_one_monicEvenCounterpart_lt_zero`: negativity at `1`.
* `Papers.arxiv_2507_12080.existsUnique_gt_one_isRoot_monicEvenCounterpart_of_odd`,
  `Papers.arxiv_2507_12080.isRoot_real_monicEvenCounterpart_iff_of_odd`,
  `Papers.arxiv_2507_12080.card_roots_toFinset_monicEvenCounterpart_of_odd`,
  `Papers.arxiv_2507_12080.card_roots_monicEvenCounterpart_of_odd`: exact characterization of the
  four simple real roots `±\beta, ±\beta⁻¹` for odd `\ell`.
* `Papers.arxiv_2507_12080.exists_gt_one_isRoot_monicEvenCounterpart_of_even_odd`,
  `Papers.arxiv_2507_12080.exists_four_real_roots_monicEvenCounterpart_of_even_odd`,
  `Papers.arxiv_2507_12080.exists_gt_one_isRoot_monicEvenCounterpart_of_even_even`,
  `Papers.arxiv_2507_12080.exists_six_real_roots_monicEvenCounterpart_of_even_even`,
  `Papers.arxiv_2507_12080.exists_gt_one_isRoot_monicEvenCounterpart`: real roots for even
  `\ell ≥ 2`.
* `Papers.arxiv_2507_12080.betaZero`, `Papers.arxiv_2507_12080.alphaZero`,
  `Papers.arxiv_2507_12080.betaZero_spec`, `Papers.arxiv_2507_12080.one_lt_betaZero`,
  `Papers.arxiv_2507_12080.isRoot_betaZero_monicEvenCounterpart`,
  `Papers.arxiv_2507_12080.eval_monicEvenCounterpart_lt_zero_iff_of_odd`,
  `Papers.arxiv_2507_12080.eval_monicEvenCounterpart_pos_iff_of_odd`,
  `Papers.arxiv_2507_12080.one_lt_alphaZero`,
  `Papers.arxiv_2507_12080.isRoot_alphaZero_ramanujanVariantPoly`: canonical largest real roots.

## Source correspondence

* `\label{plus-minus-1-as-zero-prop}`: `eval_one_ramanujanVariantPoly_eq_zero`,
  `eval_neg_one_ramanujanVariantPoly_eq_zero`, `eval_one_monicEvenCounterpart_eq_zero`,
  `eval_neg_one_monicEvenCounterpart_eq_zero`.
* `\label{l-odd-real-zero-prop}`: `eval_one_monicEvenCounterpart_lt_zero_of_odd`,
  `existsUnique_gt_one_isRoot_monicEvenCounterpart_of_odd`,
  `isRoot_real_monicEvenCounterpart_iff_of_odd`, `card_roots_monicEvenCounterpart_of_odd`.
* `\label{l-even-real-zero-prop}`: `eval_one_monicEvenCounterpart_lt_zero_of_even_odd`,
  `exists_four_real_roots_monicEvenCounterpart_of_even_odd`,
  `derivative_eval_one_monicEvenCounterpart_lt_zero`,
  `exists_six_real_roots_monicEvenCounterpart_of_even_even`.

## Formalization Notes

* **Prose constant note** (`\label{l-even-real-zero-prop}`, L584): the paper states that the
  intermediate lower bound involving `4 \zeta(4)^2 \frac{k - 3}{k + 1} (\dots^2 - 1)` exceeds
  `1.5` for all even `k ≥ 4`. At `k = 4` that expression is `\approx 1.152 < 1.5`, though it is
  strictly `> 1`, which suffices for `H_{k,\ell} > 1` and `M'_{k,\ell}(1) < 0`.
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Filter Finset Polynomial
open scoped Topology

section Prop31ZerosAtOne

/-- When `k` and `ℓ` are both even, `ramanujanVariantPoly k ℓ` vanishes at `1`. -/
theorem eval_one_ramanujanVariantPoly_eq_zero {k ℓ : ℕ} (hke : Even k) (hℓe : Even ℓ) :
    (ramanujanVariantPoly k ℓ).eval 1 = 0 := by
  have h := pow_mul_eval_inv_ramanujanVariantPoly (k := k) (ℓ := ℓ) (x := 1) one_ne_zero
  have hodd : Odd ((ℓ + 1) * (k + 1)) := (hℓe.add_one).mul (hke.add_one)
  rw [inv_one, one_pow, one_mul, hodd.neg_one_pow, neg_one_mul] at h
  linarith

/-- When `k` is even and `ℓ` is odd, `ramanujanVariantPoly k ℓ` vanishes at `-1`. -/
theorem eval_neg_one_ramanujanVariantPoly_eq_zero {k ℓ : ℕ} (hke : Even k) (hℓo : Odd ℓ) :
    (ramanujanVariantPoly k ℓ).eval (-1) = 0 := by
  have h := pow_mul_eval_inv_ramanujanVariantPoly (k := k) (ℓ := ℓ) (x := -1) (by norm_num)
  have hpow : (-1 : ℝ) ^ (k + 1) = -1 := (hke.add_one).neg_one_pow
  have heven : Even ((ℓ + 1) * (k + 1)) := (hℓo.add_one).mul_right (k + 1)
  rw [inv_neg, inv_one, hpow, heven.neg_one_pow, one_mul, neg_one_mul] at h
  linarith

/-- When `k` and `ℓ` are both even, `monicEvenCounterpart k ℓ` vanishes at `1`. -/
theorem eval_one_monicEvenCounterpart_eq_zero {k ℓ : ℕ} (hke : Even k) (hℓe : Even ℓ) :
    (monicEvenCounterpart k ℓ).eval 1 = 0 := by
  rw [eval_monicEvenCounterpart_eq_zero_iff, one_pow]
  exact eval_one_ramanujanVariantPoly_eq_zero hke hℓe

/-- When `k` and `ℓ` are both even, `monicEvenCounterpart k ℓ` vanishes at `-1`. -/
theorem eval_neg_one_monicEvenCounterpart_eq_zero {k ℓ : ℕ} (hke : Even k) (hℓe : Even ℓ) :
    (monicEvenCounterpart k ℓ).eval (-1) = 0 := by
  rw [eval_neg_monicEvenCounterpart]
  exact eval_one_monicEvenCounterpart_eq_zero hke hℓe

end Prop31ZerosAtOne

section SharedHelpers

private lemma monicEvenCounterpart_eq_sum_qCoeff (k ℓ : ℕ) :
    monicEvenCounterpart k ℓ =
      X ^ (2 * k + 2) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) -
        C ((2 : ℝ) ^ ℓ) *
          ∑ j ∈ Icc 1 k,
            C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j) ^ ℓ) * X ^ (2 * j) := by
  rw [monicEvenCounterpart_eq_sum_zeta]
  simp_rw [qCoeff_def]

private lemma eval_monicEvenCounterpart_eq_sum_qCoeff (k ℓ : ℕ) (x : ℝ) :
    (monicEvenCounterpart k ℓ).eval x =
      x ^ (2 * k + 2) + (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) -
        (2 : ℝ) ^ ℓ *
          ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j) ^ ℓ * x ^ (2 * j) := by
  rw [monicEvenCounterpart_eq_sum_qCoeff, eval_sub, eval_add, eval_pow, eval_X, eval_C,
    eval_mul, eval_C, eval_finsetSum]
  refine congrArg (_ - (2 : ℝ) ^ ℓ * ·) (sum_congr rfl fun j _ ↦ ?_)
  rw [eval_mul, eval_C, eval_pow, eval_X]

private lemma exists_gt_isRoot_of_eval_lt_zero {P : ℝ[X]} (hdeg : 0 < P.degree)
    (hlc : 0 ≤ P.leadingCoeff) {a : ℝ} (ha : P.eval a < 0) :
    ∃ β : ℝ, a < β ∧ P.IsRoot β := by
  obtain ⟨β, hβa, hβr⟩ := intermediate_value_Ioi P.continuous.continuousOn
    (P.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc) (show (0 : ℝ) ∈ Set.Ioi (P.eval a) from ha)
  exact ⟨β, hβa, hβr⟩

private lemma exists_gt_isRoot_monicEvenCounterpart_of_eval_lt_zero {k ℓ : ℕ} {a : ℝ}
    (ha : (monicEvenCounterpart k ℓ).eval a < 0) :
    ∃ β : ℝ, a < β ∧ (monicEvenCounterpart k ℓ).IsRoot β := by
  let M := monicEvenCounterpart k ℓ
  have hdeg : 0 < M.degree := by
    rw [degree_eq_natDegree (monicEvenCounterpart_ne_zero k ℓ), natDegree_monicEvenCounterpart]
    exact_mod_cast (by omega : 0 < 2 * k + 2)
  have hlc : 0 ≤ M.leadingCoeff := by
    rw [(monic_monicEvenCounterpart k ℓ).leadingCoeff]; exact zero_le_one
  exact exists_gt_isRoot_of_eval_lt_zero hdeg hlc ha

private lemma strict_order_four {β : ℝ} (hβ : 1 < β) :
    -β < -1 ∧ -1 < -β⁻¹ ∧ -β⁻¹ < β⁻¹ ∧ β⁻¹ < 1 ∧ 1 < β := by
  have hinv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hinv_pos : 0 < β⁻¹ := inv_pos.mpr (by positivity)
  exact ⟨by linarith, by linarith, by linarith, hinv_lt, hβ⟩

private lemma card_four_of_one_lt {β : ℝ} (hβ : 1 < β) :
    ({β, -β, β⁻¹, -β⁻¹} : Finset ℝ).card = 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := strict_order_four hβ
  simp [show β ≠ -β by linarith, show β ≠ β⁻¹ by linarith, show β ≠ -β⁻¹ by linarith,
    show -β ≠ β⁻¹ by linarith, show -β ≠ -β⁻¹ by linarith, show β⁻¹ ≠ -β⁻¹ by linarith]

private lemma card_six_of_one_lt {β : ℝ} (hβ : 1 < β) :
    ({-1, 1, β, -β, β⁻¹, -β⁻¹} : Finset ℝ).card = 6 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := strict_order_four hβ
  simp [show (-1 : ℝ) ≠ 1 by linarith, show (-1 : ℝ) ≠ β by linarith,
    show (-1 : ℝ) ≠ -β by linarith, show (-1 : ℝ) ≠ β⁻¹ by linarith,
    show (-1 : ℝ) ≠ -β⁻¹ by linarith, show (1 : ℝ) ≠ β by linarith,
    show (1 : ℝ) ≠ -β by linarith, show (1 : ℝ) ≠ β⁻¹ by linarith,
    show (1 : ℝ) ≠ -β⁻¹ by linarith, show β ≠ -β by linarith,
    show β ≠ β⁻¹ by linarith, show β ≠ -β⁻¹ by linarith,
    show -β ≠ β⁻¹ by linarith, show -β ≠ -β⁻¹ by linarith,
    show β⁻¹ ≠ -β⁻¹ by linarith]

end SharedHelpers

section Prop32OddL

/-- When `1 ≤ k` and `ℓ` is odd, `monicEvenCounterpart k ℓ` is strictly negative at `1`. -/
theorem eval_one_monicEvenCounterpart_lt_zero_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : Odd ℓ) :
    (monicEvenCounterpart k ℓ).eval 1 < 0 := by
  have hℓ1 : 1 ≤ ℓ := hℓ.pos
  rw [eval_monicEvenCounterpart_eq_sum_qCoeff k ℓ 1]
  have hsign1 : (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) = 1 :=
    ((hℓ.add_one).mul_right (k + 1)).neg_one_pow
  have hsum : ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j) ^ ℓ * 1 ^ (2 * j) =
      ∑ j ∈ Icc 1 k, (qCoeff k j) ^ ℓ :=
    sum_congr rfl fun j _ ↦ by
      rw [((hℓ.add_one).mul_right (k + j)).neg_one_pow, one_mul, one_pow, mul_one]
  rw [one_pow, hsign1, hsum]
  have hterm1 : 1 < (qCoeff k 1) ^ ℓ :=
    one_lt_pow₀ (one_lt_qCoeff hk le_rfl hk) (by omega)
  have hsingle : (qCoeff k 1) ^ ℓ ≤ ∑ j ∈ Icc 1 k, (qCoeff k j) ^ ℓ :=
    single_le_sum (fun j hj ↦ by
      rw [mem_Icc] at hj
      exact pow_nonneg (zero_le_one.trans (one_lt_qCoeff hk hj.1 hj.2).le) ℓ)
      (mem_Icc.mpr ⟨le_rfl, hk⟩)
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ1
  nlinarith

/-- When `1 ≤ k` and `ℓ` is odd, `monicEvenCounterpart k ℓ` is strictly negative at `-1`. -/
theorem eval_neg_one_monicEvenCounterpart_lt_zero_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : Odd ℓ) :
    (monicEvenCounterpart k ℓ).eval (-1) < 0 := by
  rw [eval_neg_monicEvenCounterpart]
  exact eval_one_monicEvenCounterpart_lt_zero_of_odd hk hℓ

private lemma length_destutter_one_cons_append_one (ms : List SignType)
    (hms : ∀ x ∈ ms, x = -1) :
    ((1 :: (ms ++ [1])).destutter (· ≠ ·)).length ≤ 3 := by
  cases ms with
  | nil => decide
  | cons m ms' =>
    have hm : m = -1 := hms m (by simp)
    have hms' : ∀ x ∈ ms', x = -1 := fun x hx ↦ hms x (by simp [hx])
    have htail : ((ms' ++ [1]).destutter' (· ≠ ·) (-1)) = [-1, 1] := by
      clear hm hms m
      induction ms' with
      | nil => decide
      | cons y ys ih =>
        have hy : y = -1 := hms' y (by simp)
        rw [List.cons_append, hy]
        simp only [List.destutter']
        rw [ite_eq_right (by decide : ¬ ((-1 : SignType) ≠ -1))]
        exact ih fun x hx ↦ hms' x (by simp [hx])
    have hne : (1 : SignType) ≠ -1 := by decide
    rw [hm, List.cons_append, List.destutter_cons_cons, ite_eq_left hne, htail]
    norm_num

private lemma signVariations_le_two_of_coeff_nonpos {P : ℝ[X]}
    (h0 : 0 < P.coeff 0) (hlc : 0 < P.leadingCoeff) (hdeg : 2 ≤ P.natDegree)
    (hmid : ∀ i, 0 < i → i < P.natDegree → P.coeff i ≤ 0) :
    P.signVariations ≤ 2 := by
  have hP0 : P ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
  rw [Polynomial.signVariations, P.coeffList_of_ne_zero hP0]
  have hrange : List.range (P.natDegree + 1) =
      0 :: ((List.range (P.natDegree - 1)).map (· + 1) ++ [P.natDegree]) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.natDegree ≠ 0) with ⟨d, hd⟩
    rw [hd, List.range_succ, List.range_succ_eq_map]
    simp [Nat.succ_eq_add_one]
  have hrev : (List.range (P.natDegree + 1)).reverse =
      P.natDegree :: (((List.range (P.natDegree - 1)).map (· + 1)).reverse ++ [0]) := by
    rw [hrange, List.reverse_cons, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.cons_append]
  let midSigns : List SignType :=
    ((List.range (P.natDegree - 1)).map (· + 1)).reverse.map
      (fun i ↦ SignType.sign (P.coeff i))
  have hs_map : (((List.range (P.natDegree + 1)).reverse.map P.coeff).map SignType.sign) =
      1 :: (midSigns ++ [1]) := by
    rw [hrev, List.map_cons, List.map_cons, List.map_append, List.map_append,
      List.map_singleton, List.map_singleton, P.coeff_natDegree, sign_pos hlc, sign_pos h0,
      List.map_map]
    rfl
  have hfilter :
      ((((List.range (P.natDegree + 1)).reverse.map P.coeff).map SignType.sign).filter
        (· ≠ 0)) = 1 :: (midSigns.filter (· ≠ 0) ++ [1]) := by
    rw [hs_map]
    change List.filter (· ≠ 0) (1 :: (midSigns ++ [1])) = _
    rw [List.filter_cons, ite_eq_left (by decide), List.filter_append, List.filter_cons,
      ite_eq_left (by decide), List.filter_nil]
  have hms : ∀ x ∈ midSigns.filter (· ≠ 0), x = -1 := by
    intro x hx
    rw [List.mem_filter] at hx
    rcases hx with ⟨hx_mem, hx_ne⟩
    dsimp only [midSigns] at hx_mem
    rw [List.mem_map] at hx_mem
    rcases hx_mem with ⟨i, hi_mem, rfl⟩
    rw [List.mem_reverse, List.mem_map] at hi_mem
    rcases hi_mem with ⟨r, hr_mem, rfl⟩
    rw [List.mem_range] at hr_mem
    have hle := hmid (r + 1) (by omega) (by omega)
    have hnot1 : SignType.sign (P.coeff (r + 1)) ≠ 1 := fun h1 ↦ by
      rw [sign_eq_one_iff] at h1; linarith
    have hx_ne' : SignType.sign (P.coeff (r + 1)) ≠ 0 := by simpa using hx_ne
    cases hs : SignType.sign (P.coeff (r + 1)) <;> simp_all
  rw [List.signVariations, hfilter]
  have hlen := length_destutter_one_cons_append_one (midSigns.filter (· ≠ 0)) hms
  omega

private lemma signVariations_monicEvenCounterpart_le_two {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : Odd ℓ) :
    (monicEvenCounterpart k ℓ).signVariations ≤ 2 := by
  have heven : Even ((ℓ + 1) * (k + 1)) := (hℓ.add_one).mul_right (k + 1)
  refine signVariations_le_two_of_coeff_nonpos ?_ ?_ ?_ ?_
  · rw [coeff_zero_monicEvenCounterpart, heven.neg_one_pow]; exact zero_lt_one
  · rw [(monic_monicEvenCounterpart k ℓ).leadingCoeff]; exact zero_lt_one
  · rw [natDegree_monicEvenCounterpart]; omega
  · intro i _ hi_lt
    rw [natDegree_monicEvenCounterpart] at hi_lt
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | hi_odd
    · rw [show j + j = 2 * j by ring]
      have hj1 : 1 ≤ j := by omega
      have hjk : j ≤ k := by omega
      rw [monicEvenCounterpart_eq_sum_qCoeff, coeff_sub, coeff_add, coeff_X_pow,
        ite_eq_right (by omega), coeff_C, ite_eq_right (by omega), zero_add, zero_sub,
        coeff_C_mul, finsetSum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      rw [sum_eq_single j (fun m _ hm ↦ ite_eq_right (by omega))
        (fun hnot ↦ False.elim (hnot (mem_Icc.mpr ⟨hj1, hjk⟩))), ite_eq_left rfl,
        ((hℓ.add_one).mul_right (k + j)).neg_one_pow, one_mul]
      have hqpos : 0 ≤ (qCoeff k j) ^ ℓ :=
        pow_nonneg (zero_le_one.trans (one_lt_qCoeff hk hj1 hjk).le) ℓ
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ) hqpos]
    · rw [coeff_monicEvenCounterpart_of_odd hi_odd]

/-- For `1 ≤ k` and odd `ℓ`, `monicEvenCounterpart k ℓ` has a unique real root in `(1, ∞)`. -/
theorem existsUnique_gt_one_isRoot_monicEvenCounterpart_of_odd {k ℓ : ℕ} (hk : 1 ≤ k)
    (hℓ : Odd ℓ) : ∃! β : ℝ, 1 < β ∧ (monicEvenCounterpart k ℓ).IsRoot β := by
  let M := monicEvenCounterpart k ℓ
  obtain ⟨β, hβ1, hβr⟩ := exists_gt_isRoot_monicEvenCounterpart_of_eval_lt_zero
    (eval_one_monicEvenCounterpart_lt_zero_of_odd hk hℓ)
  refine ⟨β, ⟨hβ1, hβr⟩, ?_⟩
  rintro γ ⟨hγ1, hγr⟩
  by_contra hne
  have hinv_r : M.IsRoot β⁻¹ :=
    (eval_inv_monicEvenCounterpart_eq_zero_iff (by positivity)).mpr hβr
  have hinv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ1
  have hinv_pos : 0 < β⁻¹ := inv_pos.mpr (by positivity)
  let S : Finset ℝ := {β, γ, β⁻¹}
  have hS_card : S.card = 3 := by
    have hbg : β ≠ γ := fun h ↦ hne h.symm
    simp [S, hbg, show β ≠ β⁻¹ by linarith, show γ ≠ β⁻¹ by linarith]
  have hS_sub : S.val ≤ M.roots.filter (0 < ·) := by
    rw [Finset.val_le_iff_val_subset]
    intro x hx
    rw [Multiset.mem_filter, mem_roots (monicEvenCounterpart_ne_zero k ℓ)]
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton, S] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hβr, by linarith⟩
    · exact ⟨hγr, by linarith⟩
    · exact ⟨hinv_r, hinv_pos⟩
  have hcard_le := Multiset.card_le_card hS_sub
  rw [Finset.card_val, ← Multiset.countP_eq_card_filter] at hcard_le
  have hdes : M.roots.countP (0 < ·) ≤ 2 :=
    (M.roots_countP_pos_le_signVariations).trans (signVariations_monicEvenCounterpart_le_two hk hℓ)
  omega

/-- For `1 ≤ k`, odd `ℓ`, and any real root `β > 1` of `monicEvenCounterpart k ℓ`, the real roots
of `monicEvenCounterpart k ℓ` are precisely `β`, `-β`, `β⁻¹`, and `-β⁻¹`. -/
theorem isRoot_real_monicEvenCounterpart_iff_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : Odd ℓ)
    {β : ℝ} (hβ1 : 1 < β) (hβr : (monicEvenCounterpart k ℓ).IsRoot β) (x : ℝ) :
    (monicEvenCounterpart k ℓ).IsRoot x ↔ x = β ∨ x = -β ∨ x = β⁻¹ ∨ x = -β⁻¹ := by
  let M := monicEvenCounterpart k ℓ
  have hinv_r : M.IsRoot β⁻¹ :=
    (eval_inv_monicEvenCounterpart_eq_zero_iff (by positivity)).mpr hβr
  refine ⟨fun hxr ↦ ?_, fun hx ↦ ?_⟩
  · have hx0 : x ≠ 0 := fun hzero ↦ by simp [hzero] at hxr
    have hpos_case : ∀ {y : ℝ}, 0 < y → M.IsRoot y → y = β ∨ y = β⁻¹ := by
      intro y hy hyr
      let S : Finset ℝ := (M.roots.filter (0 < ·)).toFinset
      have hpair_sub : ({β, β⁻¹} : Finset ℝ) ⊆ S := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Multiset.mem_toFinset, Multiset.mem_filter,
          mem_roots (monicEvenCounterpart_ne_zero k ℓ)]
        rcases hz with rfl | rfl
        · exact ⟨hβr, by linarith⟩
        · exact ⟨hinv_r, inv_pos.mpr (by positivity)⟩
      have hS_le : S.card ≤ 2 :=
        (Multiset.toFinset_card_le _).trans
          ((Multiset.countP_eq_card_filter (p := (0 < ·)) M.roots).symm ▸
            (M.roots_countP_pos_le_signVariations).trans
              (signVariations_monicEvenCounterpart_le_two hk hℓ))
      have hpair_card : ({β, β⁻¹} : Finset ℝ).card = 2 :=
        Finset.card_pair (by linarith [inv_lt_one_of_one_lt₀ hβ1])
      have heq : ({β, β⁻¹} : Finset ℝ) = S :=
        Finset.eq_of_subset_of_card_le hpair_sub (by linarith)
      have hy_mem : y ∈ ({β, β⁻¹} : Finset ℝ) := by
        rw [heq, Multiset.mem_toFinset, Multiset.mem_filter,
          mem_roots (monicEvenCounterpart_ne_zero k ℓ)]
        exact ⟨hyr, hy⟩
      simpa using hy_mem
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have hneg_r : M.IsRoot (-x) := by
        rw [IsRoot.def, eval_neg_monicEvenCounterpart]; exact hxr
      rcases hpos_case (neg_pos.mpr hx_neg) hneg_r with h1 | h2
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · rcases hpos_case hx_pos hxr with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
  · rcases hx with rfl | rfl | rfl | rfl
    · exact hβr
    · rwa [IsRoot.def, eval_neg_monicEvenCounterpart]
    · exact hinv_r
    · rwa [IsRoot.def, eval_neg_monicEvenCounterpart]

/-- For `1 ≤ k` and odd `ℓ`, `monicEvenCounterpart k ℓ` has exactly 4 distinct real roots. -/
theorem card_roots_toFinset_monicEvenCounterpart_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : Odd ℓ) :
    (monicEvenCounterpart k ℓ).roots.toFinset.card = 4 := by
  obtain ⟨β, ⟨hβ1, hβr⟩, _⟩ := existsUnique_gt_one_isRoot_monicEvenCounterpart_of_odd hk hℓ
  have heq : (monicEvenCounterpart k ℓ).roots.toFinset = {β, -β, β⁻¹, -β⁻¹} := by
    ext x
    rw [Multiset.mem_toFinset, mem_roots (monicEvenCounterpart_ne_zero k ℓ),
      isRoot_real_monicEvenCounterpart_iff_of_odd hk hℓ hβ1 hβr]
    simp
  rw [heq]
  exact card_four_of_one_lt hβ1

/-- For `1 ≤ k` and odd `ℓ`, `monicEvenCounterpart k ℓ` has exactly 4 real roots counted with
multiplicity (so all four real roots are simple). -/
theorem card_roots_monicEvenCounterpart_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : Odd ℓ) :
    (monicEvenCounterpart k ℓ).roots.card = 4 := by
  let M := monicEvenCounterpart k ℓ
  obtain ⟨β, ⟨hβ1, hβr⟩, _⟩ := existsUnique_gt_one_isRoot_monicEvenCounterpart_of_odd hk hℓ
  have hinv_r : M.IsRoot β⁻¹ :=
    (eval_inv_monicEvenCounterpart_eq_zero_iff (by positivity)).mpr hβr
  have hpos_ge : 2 ≤ M.roots.countP (0 < ·) := by
    rw [Multiset.countP_eq_card_filter (p := (0 < ·))]
    have hsub : ({β, β⁻¹} : Finset ℝ).val ≤ M.roots.filter (0 < ·) := by
      rw [Finset.val_le_iff_val_subset]
      intro x hx
      rw [Multiset.mem_filter, mem_roots (monicEvenCounterpart_ne_zero k ℓ)]
      simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hβr, by linarith⟩
      · exact ⟨hinv_r, inv_pos.mpr (by positivity)⟩
    have hcard := Multiset.card_le_card hsub
    rwa [Finset.card_val, Finset.card_pair (by linarith [inv_lt_one_of_one_lt₀ hβ1] : β ≠ β⁻¹)]
      at hcard
  have hpos_eq : M.roots.countP (0 < ·) = 2 :=
    le_antisymm ((M.roots_countP_pos_le_signVariations).trans
      (signVariations_monicEvenCounterpart_le_two hk hℓ)) hpos_ge
  have hneg_eq : M.roots.countP (· < 0) = 2 := by
    have hcomp : (M.comp (-X)).roots = M.roots.map (-·) := roots_comp_neg_X M
    rw [monicEvenCounterpart_comp_neg_X] at hcomp
    have hcnt : (M.roots.map (-·)).countP (0 < ·) = M.roots.countP (· < 0) := by
      rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      exact Multiset.countP_congr rfl fun x _ ↦ propext neg_pos
    rw [← hcnt, ← hcomp, hpos_eq]
  have hnot0 : (0 : ℝ) ∉ M.roots := by
    rw [mem_roots (monicEvenCounterpart_ne_zero k ℓ), IsRoot.def]
    exact eval_zero_monicEvenCounterpart_ne_zero k ℓ
  have h1 := M.roots.card_eq_countP_add_countP (0 < ·)
  have h2 : M.roots.countP (fun x ↦ ¬ (0 < x)) = M.roots.countP (· < 0) := by
    refine Multiset.countP_congr rfl fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ hnot0 (h ▸ hx)
    exact propext ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) hx0, fun h ↦ not_lt.mpr h.le⟩
  rw [h1, h2, hpos_eq, hneg_eq]

end Prop32OddL

section Prop33EvenL

private noncomputable def gSum (k ℓ : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ j * (qCoeff k j) ^ ℓ

private lemma sum_Icc_one_two_mul_neg_one_pow_mul_qCoeff_nonpos {k ℓ : ℕ} :
    ∀ t : ℕ, 2 * t ≤ (k + 1) / 2 →
      ∑ j ∈ Icc 1 (2 * t), (-1 : ℝ) ^ j * (qCoeff k j) ^ ℓ ≤ 0 := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hsplit : Icc 1 (2 * (t + 1)) =
        insert (2 * t + 2) (insert (2 * t + 1) (Icc 1 (2 * t))) := by
      ext j; rw [mem_insert, mem_insert, mem_Icc, mem_Icc]; omega
    rw [hsplit, sum_insert (by rw [mem_insert, mem_Icc]; omega),
      sum_insert (by rw [mem_Icc]; omega)]
    have hq_pow : (qCoeff k (2 * t + 2)) ^ ℓ ≤ (qCoeff k (2 * t + 1)) ^ ℓ :=
      pow_le_pow_left₀ (zero_le_one.trans (one_lt_qCoeff (by omega) (by omega) (by omega)).le)
        (qCoeff_lt_of_lt (by omega) (by omega) (by omega)).le ℓ
    have hsign1 : (-1 : ℝ) ^ (2 * t + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hsign2 : (-1 : ℝ) ^ (2 * t + 2) = 1 := by
      rw [show 2 * t + 2 = 2 * (t + 1) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hsign1, hsign2, neg_one_mul, one_mul]
    linarith [ih (by omega)]

private lemma gSum_lt_neg_one {k ℓ : ℕ} (hk : Odd k) (hℓ : 1 ≤ ℓ) : gSum k ℓ < -1 := by
  obtain ⟨m, rfl⟩ := hk
  dsimp only [gSum]
  have hsplit : ∑ j ∈ Icc 1 (2 * m + 1), (-1 : ℝ) ^ j * (qCoeff (2 * m + 1) j) ^ ℓ =
      2 * (∑ j ∈ Icc 1 m, (-1 : ℝ) ^ j * (qCoeff (2 * m + 1) j) ^ ℓ) +
        (-1 : ℝ) ^ (m + 1) * (qCoeff (2 * m + 1) (m + 1)) ^ ℓ := by
    have hunion : Icc 1 (2 * m + 1) =
        insert (m + 1) (Icc 1 m ∪ Icc (m + 2) (2 * m + 1)) := by
      ext j; rw [mem_insert, mem_union, mem_Icc, mem_Icc, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 m) (Icc (m + 2) (2 * m + 1)) := by
      rw [disjoint_left]; intro j hj1 hj2; rw [mem_Icc] at hj1 hj2; omega
    have hsymm :
        ∑ j ∈ Icc (m + 2) (2 * m + 1), (-1 : ℝ) ^ j * (qCoeff (2 * m + 1) j) ^ ℓ =
          ∑ j ∈ Icc 1 m, (-1 : ℝ) ^ j * (qCoeff (2 * m + 1) j) ^ ℓ := by
      refine sum_bij (fun j _ ↦ 2 * m + 2 - j)
        (fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
        (fun j hj ↦ by rw [mem_Icc] at hj; exact ⟨2 * m + 2 - j, mem_Icc.mpr (by omega), by omega⟩)
        fun j hj ↦ ?_
      rw [mem_Icc] at hj
      have hq := qCoeff_symm (k := 2 * m + 1) (j := j) (by omega)
      rw [show (2 * m + 1) + 1 - j = 2 * m + 2 - j by omega] at hq
      have hmul : (-1 : ℝ) ^ (2 * m + 2 - j) * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, show 2 * m + 2 - j + j = 2 * (m + 1) by omega,
          pow_mul, neg_one_sq, one_pow]
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsign := mul_right_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0))
        (hmul.trans hsq.symm)
      rw [hsign, hq]
    rw [hunion, sum_insert (by rw [mem_union, mem_Icc, mem_Icc]; omega),
      sum_union hdisj, hsymm]; ring
  rw [hsplit]
  have hmid_gt : 1 < (qCoeff (2 * m + 1) (m + 1)) ^ ℓ :=
    one_lt_pow₀ (one_lt_qCoeff (by omega) (by omega) (by omega)) (by omega)
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hsum_le :
        ∑ j ∈ Icc 1 (t + t), (-1 : ℝ) ^ j * (qCoeff (2 * (t + t) + 1) j) ^ ℓ ≤ 0 := by
      rw [show t + t = 2 * t by ring]
      exact sum_Icc_one_two_mul_neg_one_pow_mul_qCoeff_nonpos t (by omega)
    have hsign : (-1 : ℝ) ^ (t + t + 1) = -1 := by
      rw [show t + t + 1 = 2 * t + 1 by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
        pow_one]
    rw [hsign, neg_one_mul]; linarith
  · have hu : Icc 1 (2 * t + 1) = insert (2 * t + 1) (Icc 1 (2 * t)) := by
      ext j; rw [mem_insert, mem_Icc, mem_Icc]; omega
    have hsign1 : (-1 : ℝ) ^ (2 * t + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hsum_split :
        ∑ j ∈ Icc 1 (2 * t + 1), (-1 : ℝ) ^ j * (qCoeff (2 * (2 * t + 1) + 1) j) ^ ℓ =
          (∑ j ∈ Icc 1 (2 * t), (-1 : ℝ) ^ j * (qCoeff (2 * (2 * t + 1) + 1) j) ^ ℓ) -
            (qCoeff (2 * (2 * t + 1) + 1) (2 * t + 1)) ^ ℓ := by
      rw [hu, sum_insert (by rw [mem_Icc]; omega), hsign1, neg_one_mul]; ring
    have hsum_le := sum_Icc_one_two_mul_neg_one_pow_mul_qCoeff_nonpos
      (k := 2 * (2 * t + 1) + 1) (ℓ := ℓ) t (by omega)
    have hq_pow_lt : (qCoeff (2 * (2 * t + 1) + 1) (2 * t + 2)) ^ ℓ <
        (qCoeff (2 * (2 * t + 1) + 1) (2 * t + 1)) ^ ℓ :=
      pow_lt_pow_left₀ (qCoeff_lt_of_lt (by omega) (by omega) (by omega))
        (zero_le_one.trans (one_lt_qCoeff (by omega) (by omega) (by omega)).le) (by omega)
    have hprev_gt : 1 < (qCoeff (2 * (2 * t + 1) + 1) (2 * t + 1)) ^ ℓ :=
      one_lt_pow₀ (one_lt_qCoeff (by omega) (by omega) (by omega)) (by omega)
    have hsign2 : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hsum_split, hsign2, one_mul]; linarith

/-- For odd `k` and even `ℓ ≥ 2`, `monicEvenCounterpart k ℓ` is strictly negative at `1`. -/
theorem eval_one_monicEvenCounterpart_lt_zero_of_even_odd {k ℓ : ℕ} (hk : Odd k) (hℓ : Even ℓ)
    (hℓ2 : 2 ≤ ℓ) : (monicEvenCounterpart k ℓ).eval 1 < 0 := by
  have hℓ1 : 1 ≤ ℓ := by omega
  rw [eval_monicEvenCounterpart_eq_sum_qCoeff k ℓ 1, one_pow]
  have hsign1 : (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) = 1 :=
    ((hk.add_one).mul_left (ℓ + 1)).neg_one_pow
  have hsum : ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j) ^ ℓ * 1 ^ (2 * j) =
      -gSum k ℓ := by
    dsimp only [gSum]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, pow_mul, (hℓ.add_one).neg_one_pow]
    obtain ⟨m, rfl⟩ := hk
    rw [show 2 * m + 1 + j = j + 1 + 2 * m by ring, pow_add, pow_succ, pow_mul,
      neg_one_sq, one_pow, mul_one, mul_neg_one]
    ring
  rw [hsign1, hsum, mul_neg, sub_neg_eq_add]
  have hg := gSum_lt_neg_one hk hℓ1
  have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ2
    norm_num at this ⊢; exact this
  nlinarith

/-- For odd `k` and even `ℓ ≥ 2`, `monicEvenCounterpart k ℓ` has a real root `β > 1`. -/
theorem exists_gt_one_isRoot_monicEvenCounterpart_of_even_odd {k ℓ : ℕ} (hk : Odd k) (hℓ : Even ℓ)
    (hℓ2 : 2 ≤ ℓ) : ∃ β : ℝ, 1 < β ∧ (monicEvenCounterpart k ℓ).IsRoot β :=
  exists_gt_isRoot_monicEvenCounterpart_of_eval_lt_zero
    (eval_one_monicEvenCounterpart_lt_zero_of_even_odd hk hℓ hℓ2)

/-- For odd `k` and even `ℓ ≥ 2`, `monicEvenCounterpart k ℓ` has at least 4 distinct real roots
of the form `β, -β, β⁻¹, -β⁻¹` with `β > 1`. -/
theorem exists_four_real_roots_monicEvenCounterpart_of_even_odd {k ℓ : ℕ} (hk : Odd k)
    (hℓ : Even ℓ) (hℓ2 : 2 ≤ ℓ) :
    ∃ β : ℝ, 1 < β ∧ ({β, -β, β⁻¹, -β⁻¹} : Finset ℝ).card = 4 ∧
      ∀ x ∈ ({β, -β, β⁻¹, -β⁻¹} : Finset ℝ), (monicEvenCounterpart k ℓ).IsRoot x := by
  obtain ⟨β, hβ1, hβr⟩ := exists_gt_one_isRoot_monicEvenCounterpart_of_even_odd hk hℓ hℓ2
  refine ⟨β, hβ1, card_four_of_one_lt hβ1, fun x hx ↦ ?_⟩
  have hinv : (monicEvenCounterpart k ℓ).IsRoot β⁻¹ :=
    (eval_inv_monicEvenCounterpart_eq_zero_iff (by positivity)).mpr hβr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hβr
  · rwa [IsRoot.def, eval_neg_monicEvenCounterpart]
  · exact hinv
  · rwa [IsRoot.def, eval_neg_monicEvenCounterpart]

private noncomputable def hSum (k ℓ : ℕ) : ℝ :=
  ((2 : ℝ) ^ ℓ / ((k : ℝ) + 1)) * ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ j * (j : ℝ) * (qCoeff k j) ^ ℓ

private lemma hSum_even_eq {m ℓ : ℕ} :
    hSum (2 * m) ℓ =
      ((2 : ℝ) ^ ℓ / (2 * (m : ℝ) + 1)) *
        ∑ j ∈ Icc 1 m, (-1 : ℝ) ^ (j + 1) * (2 * (m : ℝ) + 1 - 2 * (j : ℝ)) *
          (qCoeff (2 * m) j) ^ ℓ := by
  dsimp only [hSum]; push_cast; congr 1
  have hunion : Icc 1 (2 * m) = Icc 1 m ∪ Icc (m + 1) (2 * m) := by
    ext j; rw [mem_union, mem_Icc, mem_Icc, mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 m) (Icc (m + 1) (2 * m)) := by
    rw [disjoint_left]; intro j hj1 hj2; rw [mem_Icc] at hj1 hj2; omega
  have hsymm :
      ∑ j ∈ Icc (m + 1) (2 * m), (-1 : ℝ) ^ j * (j : ℝ) * (qCoeff (2 * m) j) ^ ℓ =
        ∑ j ∈ Icc 1 m, (-1 : ℝ) ^ (j + 1) * (2 * (m : ℝ) + 1 - (j : ℝ)) *
          (qCoeff (2 * m) j) ^ ℓ := by
    refine sum_bij (fun j _ ↦ 2 * m + 1 - j)
      (fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
      (fun j hj ↦ by
        rw [mem_Icc] at hj; exact ⟨2 * m + 1 - j, mem_Icc.mpr (by omega), by omega⟩)
      fun j hj ↦ ?_
    rw [mem_Icc] at hj
    have hq := qCoeff_symm (k := 2 * m) (j := j) (by omega)
    have hcast : ((2 * m + 1 - j : ℕ) : ℝ) = 2 * (m : ℝ) + 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsign : (-1 : ℝ) ^ (2 * m + 1 - j) = (-1 : ℝ) ^ (j + 1) := by
      have hmul : (-1 : ℝ) ^ (2 * m + 1 - j) * (-1 : ℝ) ^ (j + 1) = 1 := by
        rw [← pow_add, show 2 * m + 1 - j + (j + 1) = 2 * (m + 1) by omega,
          pow_mul, neg_one_sq, one_pow]
      have hsq : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      exact mul_right_cancel₀ (pow_ne_zero (j + 1) (by norm_num : (-1 : ℝ) ≠ 0))
        (hmul.trans hsq.symm)
    rw [hq, hcast, show 2 * (m : ℝ) + 1 - (2 * (m : ℝ) + 1 - (j : ℝ)) = (j : ℝ) by ring]
    have hsign' : (-1 : ℝ) ^ (2 * m + 1 - j + 1) = (-1 : ℝ) ^ j := by
      rw [pow_succ, hsign, pow_succ]; ring
    rw [hsign']
  rw [hunion, sum_union hdisj, hsymm, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ]; ring

private lemma sum_Icc_three_two_mul_add_two_nonneg {m ℓ : ℕ} :
    ∀ t : ℕ, 2 * t + 2 ≤ m →
      0 ≤ ∑ j ∈ Icc 3 (2 * t + 2),
        (-1 : ℝ) ^ (j + 1) * (2 * (m : ℝ) + 1 - 2 * (j : ℝ)) * (qCoeff (2 * m) j) ^ ℓ := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hsplit : Icc 3 (2 * (t + 1) + 2) =
        insert (2 * t + 4) (insert (2 * t + 3) (Icc 3 (2 * t + 2))) := by
      ext j; rw [mem_insert, mem_insert, mem_Icc, mem_Icc]; omega
    rw [hsplit, sum_insert (by rw [mem_insert, mem_Icc]; omega),
      sum_insert (by rw [mem_Icc]; omega)]
    have hsign1 : (-1 : ℝ) ^ (2 * t + 3 + 1) = 1 := by
      rw [show 2 * t + 3 + 1 = 2 * (t + 2) by ring, pow_mul, neg_one_sq, one_pow]
    have hsign2 : (-1 : ℝ) ^ (2 * t + 4 + 1) = -1 := by
      rw [show 2 * t + 4 + 1 = 2 * (t + 2) + 1 by ring, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, pow_one]
    have hq_pow : (qCoeff (2 * m) (2 * t + 4)) ^ ℓ ≤ (qCoeff (2 * m) (2 * t + 3)) ^ ℓ :=
      pow_le_pow_left₀ (zero_le_one.trans (one_lt_qCoeff (by omega) (by omega) (by omega)).le)
        (qCoeff_lt_of_lt (by omega) (by omega) (by omega)).le ℓ
    have hq_nonneg : 0 ≤ (qCoeff (2 * m) (2 * t + 3)) ^ ℓ :=
      pow_nonneg (zero_le_one.trans (one_lt_qCoeff (by omega) (by omega) (by omega)).le) ℓ
    have hc_pos : 0 ≤ 2 * (m : ℝ) + 1 - 2 * ((2 * t + 4 : ℕ) : ℝ) := by
      have hm_le : ((2 * t + 4 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast ht
      linarith
    push_cast at hc_pos ⊢
    rw [hsign1, hsign2, one_mul, neg_one_mul]
    have hpair : 0 ≤ -(2 * (m : ℝ) + 1 - 2 * (2 * (t : ℝ) + 4)) * (qCoeff (2 * m) (2 * t + 4)) ^ ℓ +
        (2 * (m : ℝ) + 1 - 2 * (2 * (t : ℝ) + 3)) * (qCoeff (2 * m) (2 * t + 3)) ^ ℓ := by
      nlinarith
    linarith [ih (by omega)]

private lemma sum_Icc_three_nonneg {m ℓ : ℕ} (hm : 2 ≤ m) :
    0 ≤ ∑ j ∈ Icc 3 m,
      (-1 : ℝ) ^ (j + 1) * (2 * (m : ℝ) + 1 - 2 * (j : ℝ)) * (qCoeff (2 * m) j) ^ ℓ := by
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
    rw [show (r + 1) + (r + 1) = 2 * r + 2 by ring]
    exact sum_Icc_three_two_mul_add_two_nonneg r (by omega)
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
    rw [show 2 * (r + 1) + 1 = 2 * r + 3 by ring]
    have hsplit : Icc 3 (2 * r + 3) = insert (2 * r + 3) (Icc 3 (2 * r + 2)) := by
      ext j; rw [mem_insert, mem_Icc, mem_Icc]; omega
    rw [hsplit, sum_insert (by rw [mem_Icc]; omega)]
    have hsign : (-1 : ℝ) ^ (2 * r + 3 + 1) = 1 := by
      rw [show 2 * r + 3 + 1 = 2 * (r + 2) by ring, pow_mul, neg_one_sq, one_pow]
    have hterm : 0 ≤
        (-1 : ℝ) ^ (2 * r + 3 + 1) *
            (2 * ((2 * r + 3 : ℕ) : ℝ) + 1 - 2 * ((2 * r + 3 : ℕ) : ℝ)) *
          (qCoeff (2 * (2 * r + 3)) (2 * r + 3)) ^ ℓ := by
      rw [hsign, one_mul]
      have hq : 0 ≤ (qCoeff (2 * (2 * r + 3)) (2 * r + 3)) ^ ℓ :=
        pow_nonneg (zero_le_one.trans (one_lt_qCoeff (by omega) (by omega) (by omega)).le) ℓ
      linarith
    linarith [sum_Icc_three_two_mul_add_two_nonneg (m := 2 * r + 3) (ℓ := ℓ) r (by omega)]

private lemma qCoeff_one_sub_two_gt {m ℓ : ℕ} (hm2 : 2 ≤ m) (hℓ2 : 2 ≤ ℓ) :
    (10823 / 10000 : ℝ) ^ 2 *
        (((15 / (31416 / 10000 : ℝ) ^ 2) * (320 / 327 : ℝ)) ^ 2 - 1) <
      (qCoeff (2 * m) 1) ^ ℓ - (qCoeff (2 * m) 2) ^ ℓ := by
  have hq2_gt : (riemannZeta 4).re < qCoeff (2 * m) 2 := by
    rw [qCoeff_def, show ((2 * 2 : ℕ) : ℂ) = 4 by norm_num,
      lt_div_iff₀ (Harmonic.riemannZeta_nat_re_pos (by omega))]
    exact mul_lt_mul_of_pos_left (riemannZeta_nat_re_lt_of_lt (by omega) (by omega))
      (Harmonic.riemannZeta_nat_re_pos (n := 4) (by omega))
  have hq2_pos : 0 < qCoeff (2 * m) 2 :=
    zero_lt_one.trans (one_lt_qCoeff (by omega) (by omega) (by omega))
  have hratio_gt : 1 < qCoeff (2 * m) 1 / qCoeff (2 * m) 2 :=
    (one_lt_div hq2_pos).mpr (qCoeff_lt_of_lt (by omega) (by omega) (by omega))
  have hdiff_ge : (qCoeff (2 * m) 2) ^ 2 * ((qCoeff (2 * m) 1 / qCoeff (2 * m) 2) ^ 2 - 1) ≤
      (qCoeff (2 * m) 1) ^ ℓ - (qCoeff (2 * m) 2) ^ ℓ := by
    have heq_l : (qCoeff (2 * m) 1) ^ ℓ - (qCoeff (2 * m) 2) ^ ℓ =
        (qCoeff (2 * m) 2) ^ ℓ * ((qCoeff (2 * m) 1 / qCoeff (2 * m) 2) ^ ℓ - 1) := by
      rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero ℓ hq2_pos.ne')]
    rw [heq_l]
    exact mul_le_mul (pow_le_pow_right₀ (one_lt_qCoeff (by omega) (by omega) (by omega)).le hℓ2)
      (by linarith [pow_le_pow_right₀ hratio_gt.le hℓ2]) (by nlinarith) (by positivity)
  have hz_upper : (riemannZeta ((4 * m - 2 : ℕ) : ℂ)).re < 327 / 320 := by
    have hn : 6 ≤ 4 * m - 2 := by omega
    have hb := riemannZeta_re_lt_one_add_mul_two_inv_pow (by omega : 2 ≤ 4 * m - 2)
    have h6 : (6 : ℝ) ≤ ((4 * m - 2 : ℕ) : ℝ) := by exact_mod_cast hn
    have hcast : (((4 * m - 2 : ℕ) : ℝ) + 1) / (((4 * m - 2 : ℕ) : ℝ) - 1) ≤ 7 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn
    have hmul := mul_le_mul hcast hpow (by positivity) (by norm_num)
    norm_num at hmul; linarith
  have hq_ratio_eq : qCoeff (2 * m) 1 / qCoeff (2 * m) 2 =
      (15 / Real.pi ^ 2) * ((riemannZeta ((4 * m : ℕ) : ℂ)).re /
        (riemannZeta ((4 * m - 2 : ℕ) : ℂ)).re) := by
    simp only [qCoeff_def]
    rw [show ((2 * 1 : ℕ) : ℂ) = 2 by norm_num, show ((2 * 2 : ℕ) : ℂ) = 4 by norm_num,
      show 2 * (2 * m) + 2 - 2 * 1 = 4 * m by omega,
      show 2 * (2 * m) + 2 - 2 * 2 = 4 * m - 2 by omega,
      Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd1 := (Harmonic.riemannZeta_nat_re_pos (by omega : 2 ≤ 2 * (2 * m) + 2)).ne'
    have hd3 := (Harmonic.riemannZeta_nat_re_pos (by omega : 2 ≤ 4 * m - 2)).ne'
    field_simp; ring
  have h15_gt : 15 / (31416 / 10000 : ℝ) ^ 2 < 15 / Real.pi ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (pow_pos Real.pi_pos 2)
      (pow_lt_pow_left₀ (lt_trans Harmonic.pi_lt_d20_rat (by norm_num)) Real.pi_pos.le (by decide))
  have hratio_num : (15 / (31416 / 10000 : ℝ) ^ 2) * (320 / 327 : ℝ) <
      qCoeff (2 * m) 1 / qCoeff (2 * m) 2 := by
    rw [hq_ratio_eq]
    have hz4m := one_lt_riemannZeta_nat_re (by omega : 2 ≤ 4 * m)
    have hz4m2_pos := Harmonic.riemannZeta_nat_re_pos (by omega : 2 ≤ 4 * m - 2)
    have hdiv_gt : (320 / 327 : ℝ) < (riemannZeta ((4 * m : ℕ) : ℂ)).re /
        (riemannZeta ((4 * m - 2 : ℕ) : ℂ)).re := by
      rw [div_lt_div_iff₀ (by norm_num) hz4m2_pos]; nlinarith
    exact mul_lt_mul' h15_gt.le hdiv_gt (by norm_num) (by positivity)
  have hq2_sq_gt : (10823 / 10000 : ℝ) ^ 2 < (qCoeff (2 * m) 2) ^ 2 :=
    pow_lt_pow_left₀ (lt_trans (lt_trans (by norm_num) Harmonic.riemannZeta_four_re_gt_d20) hq2_gt)
      (by norm_num) (by decide)
  have hr_sq_gt : ((15 / (31416 / 10000 : ℝ) ^ 2) * (320 / 327 : ℝ)) ^ 2 - 1 <
      (qCoeff (2 * m) 1 / qCoeff (2 * m) 2) ^ 2 - 1 := by
    linarith [pow_lt_pow_left₀ hratio_num (by positivity) (by decide : 2 ≠ 0)]
  exact lt_of_lt_of_le (mul_lt_mul'' hq2_sq_gt hr_sq_gt (by positivity) (by norm_num)) hdiff_ge

private lemma one_lt_hSum {k ℓ : ℕ} (hk2 : 2 ≤ k) (hke : Even k) (hℓ2 : 2 ≤ ℓ) :
    1 < hSum k ℓ := by
  obtain ⟨m, rfl⟩ := hke
  rw [show m + m = 2 * m by ring, hSum_even_eq]
  rcases eq_or_lt_of_le (by omega : 1 ≤ m) with rfl | hm2
  · have hIcc : Icc 1 1 = {1} := by ext j; rw [mem_Icc, mem_singleton]; omega
    rw [hIcc, sum_singleton, qCoeff_two_one]; norm_num
    rw [show ((2 : ℝ) ^ ℓ / 3) * (7 / 4 : ℝ) ^ ℓ = (7 / 2 : ℝ) ^ ℓ / 3 by
      rw [div_mul_eq_mul_div, ← mul_pow]; norm_num]
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7 / 2) hℓ2
    norm_num at hpow; linarith
  · have hsplit : Icc 1 m = insert 1 (insert 2 (Icc 3 m)) := by
      ext j; rw [mem_insert, mem_insert, mem_Icc, mem_Icc]; omega
    have htail := sum_Icc_three_nonneg (m := m) (ℓ := ℓ) hm2
    have hsum_gt :
        (2 * (m : ℝ) - 3) * ((qCoeff (2 * m) 1) ^ ℓ - (qCoeff (2 * m) 2) ^ ℓ) <
          ∑ j ∈ Icc 1 m, (-1 : ℝ) ^ (j + 1) * (2 * (m : ℝ) + 1 - 2 * (j : ℝ)) *
            (qCoeff (2 * m) j) ^ ℓ := by
      rw [hsplit, sum_insert (by rw [mem_insert, mem_Icc]; omega),
        sum_insert (by rw [mem_Icc]; omega)]
      norm_num
      have hq1_pos : 0 < (qCoeff (2 * m) 1) ^ ℓ :=
        pow_pos (zero_lt_one.trans (one_lt_qCoeff (by omega) (by omega) (by omega))) ℓ
      linarith
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have h2l : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ2
      norm_num at this ⊢; exact this
    have hcoeff : (1 / 5 : ℝ) ≤ (2 * (m : ℝ) - 3) / (2 * (m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hdiff_gt := qCoeff_one_sub_two_gt hm2 hℓ2
    have hnum_gt : (1 : ℝ) < 4 * (1 / 5 : ℝ) * (10823 / 10000 : ℝ) ^ 2 *
        (((15 / (31416 / 10000 : ℝ) ^ 2) * (320 / 327 : ℝ)) ^ 2 - 1) := by norm_num
    have hprod_ge : 4 * (1 / 5 : ℝ) * ((qCoeff (2 * m) 1) ^ ℓ - (qCoeff (2 * m) 2) ^ ℓ) ≤
        ((2 : ℝ) ^ ℓ / (2 * (m : ℝ) + 1)) *
          ((2 * (m : ℝ) - 3) * ((qCoeff (2 * m) 1) ^ ℓ - (qCoeff (2 * m) 2) ^ ℓ)) := by
      rw [show ((2 : ℝ) ^ ℓ / (2 * (m : ℝ) + 1)) *
          ((2 * (m : ℝ) - 3) * ((qCoeff (2 * m) 1) ^ ℓ - (qCoeff (2 * m) 2) ^ ℓ)) =
          (2 : ℝ) ^ ℓ * ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) + 1)) *
            ((qCoeff (2 * m) 1) ^ ℓ - (qCoeff (2 * m) 2) ^ ℓ) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h2l hcoeff (by norm_num) (by positivity))
        (by nlinarith)
    have hfinal_lt := mul_lt_mul_of_pos_left hsum_gt
      (by positivity : 0 < (2 : ℝ) ^ ℓ / (2 * (m : ℝ) + 1))
    linarith

/-- For even `k ≥ 2` and even `ℓ ≥ 2`, `(derivative (monicEvenCounterpart k ℓ)).eval 1 < 0`. -/
theorem derivative_eval_one_monicEvenCounterpart_lt_zero {k ℓ : ℕ} (hk2 : 2 ≤ k) (hke : Even k)
    (hℓe : Even ℓ) (hℓ2 : 2 ≤ ℓ) :
    (derivative (monicEvenCounterpart k ℓ)).eval 1 < 0 := by
  have hderiv : derivative (monicEvenCounterpart k ℓ) =
      C ((2 * k + 2 : ℕ) : ℝ) * X ^ (2 * k + 1) -
        C ((2 : ℝ) ^ ℓ) *
          ∑ j ∈ Icc 1 k,
            C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j) ^ ℓ * ((2 * j : ℕ) : ℝ)) *
              X ^ (2 * j - 1) := by
    rw [monicEvenCounterpart_eq_sum_qCoeff, derivative_sub, derivative_add,
      derivative_X_pow, derivative_C, add_zero, derivative_C_mul, derivative_sum]
    push_cast
    simp_rw [derivative_C_mul, derivative_X_pow]
    congr 1
    refine congrArg (C (2 ^ ℓ) * ·) (sum_congr rfl fun j _ ↦ ?_)
    rw [← mul_assoc, ← C_mul]
    push_cast; ring
  rw [hderiv, eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, eval_mul, eval_C,
    eval_finsetSum]
  have hsum_eq :
      ∑ j ∈ Icc 1 k,
          (C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j) ^ ℓ * ((2 * j : ℕ) : ℝ)) *
            X ^ (2 * j - 1)).eval 1 =
        2 * ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ j * (j : ℝ) * (qCoeff k j) ^ ℓ := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    obtain ⟨m, rfl⟩ := hke
    rw [pow_mul, (hℓe.add_one).neg_one_pow, show m + m + j = j + 2 * m by ring, pow_add,
      pow_mul, neg_one_sq, one_pow, mul_one]
    push_cast; ring
  rw [hsum_eq]
  have heq_fac : ((2 * k + 2 : ℕ) : ℝ) - (2 : ℝ) ^ ℓ *
        (2 * ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ j * (j : ℝ) * (qCoeff k j) ^ ℓ) =
      (2 * (k : ℝ) + 2) * (1 - hSum k ℓ) := by
    dsimp only [hSum]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  rw [heq_fac]
  have hh := one_lt_hSum hk2 hke hℓ2
  nlinarith

/-- For even `k ≥ 2` and even `ℓ ≥ 2`, `monicEvenCounterpart k ℓ` has a real root `β > 1`. -/
theorem exists_gt_one_isRoot_monicEvenCounterpart_of_even_even {k ℓ : ℕ} (hk2 : 2 ≤ k)
    (hke : Even k) (hℓe : Even ℓ) (hℓ2 : 2 ≤ ℓ) :
    ∃ β : ℝ, 1 < β ∧ (monicEvenCounterpart k ℓ).IsRoot β := by
  let M := monicEvenCounterpart k ℓ
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (eval_one_monicEvenCounterpart_eq_zero hke hℓe)
  have hQ_neg1 : Q.eval (-1) = 0 := by
    have hev := congrArg (eval (-1)) hQ
    rw [eval_mul, eval_sub, eval_X, eval_C] at hev
    linarith [eval_neg_one_monicEvenCounterpart_eq_zero hke hℓe]
  obtain ⟨P, hP⟩ := dvd_iff_isRoot.mpr hQ_neg1
  have hM_fac : M = (X ^ 2 - 1) * P := by
    dsimp only [M]; rw [hQ, hP, ← mul_assoc]; congr 1; rw [map_neg, C_1]; ring
  have hderiv_1 : (derivative M).eval 1 = 2 * P.eval 1 := by
    have hderiv_eq : derivative M = (C 2 * X) * P + (X ^ 2 - 1) * derivative P := by
      rw [hM_fac, derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero]
      simp
    rw [hderiv_eq, eval_add, eval_mul, eval_mul, eval_C, eval_X, eval_mul, eval_sub, eval_pow,
      eval_X, eval_one]
    norm_num
  have hP1 : P.eval 1 < 0 := by
    linarith [derivative_eval_one_monicEvenCounterpart_lt_zero hk2 hke hℓe hℓ2]
  have hX2_monic : (X ^ 2 - 1 : ℝ[X]).Monic := by
    rw [← C_1]; exact monic_X_pow_sub_C 1 (by norm_num)
  have hP0 : P ≠ 0 := fun hzero ↦
    monicEvenCounterpart_ne_zero k ℓ (by change M = 0; rw [hM_fac, hzero, mul_zero])
  have hP_monic : P.Monic := by
    have hM_monic : M.Monic := monic_monicEvenCounterpart k ℓ
    rwa [hM_fac, Monic, leadingCoeff_monic_mul hX2_monic] at hM_monic
  have hP_deg_nat : P.natDegree = 2 * k := by
    have hM_deg : M.natDegree = 2 * k + 2 := natDegree_monicEvenCounterpart k ℓ
    have hX2_deg : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by
      rw [← C_1]; exact natDegree_X_pow_sub_C (n := 2) (a := (1 : ℝ))
    rw [hM_fac, natDegree_mul hX2_monic.ne_zero hP0, hX2_deg] at hM_deg
    omega
  have hP_deg : 0 < P.degree := by
    rw [degree_eq_natDegree hP0, hP_deg_nat]
    exact_mod_cast (by omega : 0 < 2 * k)
  obtain ⟨β, hβ1, hβP⟩ := exists_gt_isRoot_of_eval_lt_zero hP_deg
    (by rw [hP_monic.leadingCoeff]; exact zero_le_one) hP1
  refine ⟨β, hβ1, ?_⟩
  change M.eval β = 0
  rw [hM_fac, eval_mul, hβP, mul_zero]

/-- When `k ≥ 2` and `ℓ ≥ 2` are both even, `monicEvenCounterpart k ℓ` has at least 6 distinct
real roots `-1, 1, β, -β, β⁻¹, -β⁻¹` with `β > 1`. -/
theorem exists_six_real_roots_monicEvenCounterpart_of_even_even {k ℓ : ℕ} (hk2 : 2 ≤ k)
    (hke : Even k) (hℓe : Even ℓ) (hℓ2 : 2 ≤ ℓ) :
    ∃ β : ℝ, 1 < β ∧ ({-1, 1, β, -β, β⁻¹, -β⁻¹} : Finset ℝ).card = 6 ∧
      ∀ x ∈ ({-1, 1, β, -β, β⁻¹, -β⁻¹} : Finset ℝ), (monicEvenCounterpart k ℓ).IsRoot x := by
  obtain ⟨β, hβ1, hβr⟩ := exists_gt_one_isRoot_monicEvenCounterpart_of_even_even hk2 hke hℓe hℓ2
  refine ⟨β, hβ1, card_six_of_one_lt hβ1, fun x hx ↦ ?_⟩
  have hinv : (monicEvenCounterpart k ℓ).IsRoot β⁻¹ :=
    (eval_inv_monicEvenCounterpart_eq_zero_iff (by positivity)).mpr hβr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact eval_neg_one_monicEvenCounterpart_eq_zero hke hℓe
  · exact eval_one_monicEvenCounterpart_eq_zero hke hℓe
  · exact hβr
  · rwa [IsRoot.def, eval_neg_monicEvenCounterpart]
  · exact hinv
  · rwa [IsRoot.def, eval_neg_monicEvenCounterpart]

/-- For all integers `1 ≤ k` and `1 ≤ ℓ`, `monicEvenCounterpart k ℓ` has at least one real root
`β > 1`. -/
theorem exists_gt_one_isRoot_monicEvenCounterpart {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ∃ β : ℝ, 1 < β ∧ (monicEvenCounterpart k ℓ).IsRoot β := by
  rcases Nat.even_or_odd ℓ with hℓe | hℓo
  · have hℓ2 : 2 ≤ ℓ := by rcases hℓe with ⟨r, rfl⟩; omega
    rcases Nat.even_or_odd k with hke | hko
    · have hk2 : 2 ≤ k := by rcases hke with ⟨s, rfl⟩; omega
      exact exists_gt_one_isRoot_monicEvenCounterpart_of_even_even hk2 hke hℓe hℓ2
    · exact exists_gt_one_isRoot_monicEvenCounterpart_of_even_odd hko hℓe hℓ2
  · obtain ⟨β, hβ, _⟩ := existsUnique_gt_one_isRoot_monicEvenCounterpart_of_odd hk hℓo
    exact ⟨β, hβ⟩

end Prop33EvenL

section CanonicalRoots

/-- Canonical real root `\beta_{k,\ell} > 1` of `monicEvenCounterpart k ℓ`, chosen via
`Classical.choose` when a real root `> 1` exists (in particular for all `1 ≤ k`, `1 ≤ ℓ`), and
defaulting to `0` otherwise. -/
noncomputable def betaZero (k ℓ : ℕ) : ℝ :=
  dite (∃ β : ℝ, 1 < β ∧ (monicEvenCounterpart k ℓ).IsRoot β)
    (h := Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional expansion of `Papers.arxiv_2507_12080.betaZero`. -/
theorem betaZero_def (k ℓ : ℕ) :
    betaZero k ℓ =
      dite (∃ β : ℝ, 1 < β ∧ (monicEvenCounterpart k ℓ).IsRoot β)
        (h := Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

/-- For `1 ≤ k` and `1 ≤ ℓ`, `1 < betaZero k ℓ` and `betaZero k ℓ` is a root of
`monicEvenCounterpart k ℓ`. -/
theorem betaZero_spec {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    1 < betaZero k ℓ ∧ (monicEvenCounterpart k ℓ).IsRoot (betaZero k ℓ) := by
  have hex := exists_gt_one_isRoot_monicEvenCounterpart hk hℓ
  rw [betaZero_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- For `1 ≤ k` and `1 ≤ ℓ`, `1 < betaZero k ℓ`. -/
theorem one_lt_betaZero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) : 1 < betaZero k ℓ :=
  (betaZero_spec hk hℓ).1

/-- For `1 ≤ k` and `1 ≤ ℓ`, `0 < betaZero k ℓ`. -/
theorem betaZero_pos {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) : 0 < betaZero k ℓ :=
  zero_lt_one.trans (one_lt_betaZero hk hℓ)

/-- For `1 ≤ k` and `1 ≤ ℓ`, `betaZero k ℓ` is a root of `monicEvenCounterpart k ℓ`. -/
theorem isRoot_betaZero_monicEvenCounterpart {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (monicEvenCounterpart k ℓ).IsRoot (betaZero k ℓ) :=
  (betaZero_spec hk hℓ).2

/-- For `1 ≤ k` and `1 ≤ ℓ`, `(monicEvenCounterpart k ℓ).eval (betaZero k ℓ) = 0`. -/
theorem eval_betaZero_monicEvenCounterpart {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (monicEvenCounterpart k ℓ).eval (betaZero k ℓ) = 0 :=
  isRoot_betaZero_monicEvenCounterpart hk hℓ

/-- For `1 ≤ k` and `1 ≤ ℓ`, `(monicEvenCounterpart k ℓ).eval (betaZero k ℓ)⁻¹ = 0`. -/
theorem eval_inv_betaZero_monicEvenCounterpart {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (monicEvenCounterpart k ℓ).eval (betaZero k ℓ)⁻¹ = 0 :=
  (eval_inv_monicEvenCounterpart_eq_zero_iff (betaZero_pos hk hℓ).ne').mpr
    (eval_betaZero_monicEvenCounterpart hk hℓ)

/-- For `1 ≤ k` and odd `ℓ`, any real root `β > 1` of `monicEvenCounterpart k ℓ` equals
`betaZero k ℓ`. -/
theorem betaZero_eq_of_isRoot_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : Odd ℓ) {β : ℝ}
    (hβ1 : 1 < β) (hβr : (monicEvenCounterpart k ℓ).IsRoot β) :
    betaZero k ℓ = β := by
  obtain ⟨_, _, huniq⟩ := existsUnique_gt_one_isRoot_monicEvenCounterpart_of_odd hk hℓ
  exact (huniq (betaZero k ℓ) (betaZero_spec hk hℓ.pos)).trans (huniq β ⟨hβ1, hβr⟩).symm

/-- For `1 ≤ k` and odd `ℓ`, at any `x ≥ 1`, `(monicEvenCounterpart k ℓ).eval x < 0` if and only
if `x < betaZero k ℓ`. -/
theorem eval_monicEvenCounterpart_lt_zero_iff_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : Odd ℓ)
    {x : ℝ} (hx : 1 ≤ x) :
    (monicEvenCounterpart k ℓ).eval x < 0 ↔ x < betaZero k ℓ := by
  let M := monicEvenCounterpart k ℓ
  have hβ1 : 1 < betaZero k ℓ := one_lt_betaZero hk hℓ.pos
  have hβr : M.IsRoot (betaZero k ℓ) := isRoot_betaZero_monicEvenCounterpart hk hℓ.pos
  have hM1 : M.eval 1 < 0 := eval_one_monicEvenCounterpart_lt_zero_of_odd hk hℓ
  have hgt : ∀ {y : ℝ}, betaZero k ℓ < y → 0 < M.eval y := by
    intro y hy
    by_contra hy_le
    rw [not_lt] at hy_le
    rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
    · have hyeq := betaZero_eq_of_isRoot_of_odd hk hℓ (lt_trans hβ1 hy) hy_eq
      linarith
    · obtain ⟨γ, hγy, hγr⟩ := exists_gt_isRoot_monicEvenCounterpart_of_eval_lt_zero hy_lt
      have hγeq := betaZero_eq_of_isRoot_of_odd hk hℓ (lt_trans hβ1 (lt_trans hy hγy)) hγr
      linarith
  have hlt : ∀ {y : ℝ}, 1 ≤ y → y < betaZero k ℓ → M.eval y < 0 := by
    intro y hy1 hyb
    rcases eq_or_lt_of_le hy1 with rfl | hy1_lt
    · exact hM1
    · by_contra hy_ge
      rw [not_lt] at hy_ge
      rcases eq_or_lt_of_le hy_ge with hy_eq | hy_pos
      · have hyeq := betaZero_eq_of_isRoot_of_odd hk hℓ hy1_lt hy_eq.symm
        linarith
      · obtain ⟨γ, hγ_mem, hγ_eval⟩ := intermediate_value_Icc hy1 M.continuous.continuousOn
          ⟨hM1.le, hy_pos.le⟩
        have hγ1 : 1 < γ := lt_of_le_of_ne hγ_mem.1 (fun h ↦ by subst h; linarith)
        have hγeq := betaZero_eq_of_isRoot_of_odd hk hℓ hγ1 hγ_eval
        linarith [hγ_mem.2]
  refine ⟨fun hMx ↦ ?_, fun hxb ↦ hlt hx hxb⟩
  by_contra hx_ge
  rw [not_lt] at hx_ge
  rcases eq_or_lt_of_le hx_ge with rfl | hbx
  · rw [hβr] at hMx; exact lt_irrefl 0 hMx
  · linarith [hgt hbx]

/-- For `1 ≤ k` and odd `ℓ`, at any `x ≥ 1`, `0 < (monicEvenCounterpart k ℓ).eval x` if and only
if `betaZero k ℓ < x`. -/
theorem eval_monicEvenCounterpart_pos_iff_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : Odd ℓ)
    {x : ℝ} (hx : 1 ≤ x) :
    0 < (monicEvenCounterpart k ℓ).eval x ↔ betaZero k ℓ < x := by
  have hlt := eval_monicEvenCounterpart_lt_zero_iff_of_odd hk hℓ hx
  constructor
  · intro hpos
    by_contra hx_le
    rw [not_lt] at hx_le
    rcases eq_or_lt_of_le hx_le with rfl | hxb
    · rw [eval_betaZero_monicEvenCounterpart hk hℓ.pos] at hpos; exact lt_irrefl 0 hpos
    · linarith [hlt.mpr hxb]
  · intro hbx
    by_contra hle
    rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hneg
    · have heq' := betaZero_eq_of_isRoot_of_odd hk hℓ
        (lt_trans (one_lt_betaZero hk hℓ.pos) hbx) heq
      linarith
    · linarith [hlt.mp hneg]

/-- Canonical largest real root `\alpha_{k,\ell} = \beta_{k,\ell}^2 > 1` of
`ramanujanVariantPoly k ℓ`. -/
noncomputable def alphaZero (k ℓ : ℕ) : ℝ :=
  (betaZero k ℓ) ^ 2

/-- Definitional expansion of `Papers.arxiv_2507_12080.alphaZero`. -/
theorem alphaZero_def (k ℓ : ℕ) : alphaZero k ℓ = (betaZero k ℓ) ^ 2 :=
  rfl

/-- For `1 ≤ k` and `1 ≤ ℓ`, `1 < alphaZero k ℓ`. -/
theorem one_lt_alphaZero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) : 1 < alphaZero k ℓ := by
  rw [alphaZero_def]
  have h1 := one_lt_betaZero hk hℓ
  nlinarith

/-- For `1 ≤ k` and `1 ≤ ℓ`, `0 < alphaZero k ℓ`. -/
theorem alphaZero_pos {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) : 0 < alphaZero k ℓ :=
  zero_lt_one.trans (one_lt_alphaZero hk hℓ)

/-- For `1 ≤ k` and `1 ≤ ℓ`, `alphaZero k ℓ` is a root of `ramanujanVariantPoly k ℓ`. -/
theorem isRoot_alphaZero_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ramanujanVariantPoly k ℓ).IsRoot (alphaZero k ℓ) := by
  rw [IsRoot.def, alphaZero_def, ← eval_monicEvenCounterpart_eq_zero_iff]
  exact eval_betaZero_monicEvenCounterpart hk hℓ

/-- For `1 ≤ k` and `1 ≤ ℓ`, `(ramanujanVariantPoly k ℓ).eval (alphaZero k ℓ) = 0`. -/
theorem eval_alphaZero_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ramanujanVariantPoly k ℓ).eval (alphaZero k ℓ) = 0 :=
  isRoot_alphaZero_ramanujanVariantPoly hk hℓ

/-- For `1 ≤ k` and `1 ≤ ℓ`, `(ramanujanVariantPoly k ℓ).eval (alphaZero k ℓ)⁻¹ = 0`. -/
theorem eval_inv_alphaZero_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ramanujanVariantPoly k ℓ).eval (alphaZero k ℓ)⁻¹ = 0 :=
  (eval_inv_ramanujanVariantPoly_eq_zero_iff (alphaZero_pos hk hℓ).ne').mpr
    (eval_alphaZero_ramanujanVariantPoly hk hℓ)

end CanonicalRoots

end Papers.arxiv_2507_12080
