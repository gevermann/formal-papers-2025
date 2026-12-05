module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2510_25578.CodeDu
public import Papers.arxiv_2510_25578.CodeDPrime

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Papers.arxiv_2510_25578.CodeDPrimeSums
import Papers.arxiv_2510_25578.CodeDuCounts
import Papers.arxiv_2510_25578.Partitions
import Papers.arxiv_2510_25578.RootTrace
import Papers.arxiv_2510_25578.WSums
import Papers.arxiv_2510_25578.WeilSumIdentities

/-!
# Odd-$s$ Sign-Twist Counterexamples, Weight-Count Witnesses, and Non-Vacuity

This module formalizes concrete odd-$s$ sign-twist counterexamples in
`main.tex` (`arXiv:2510.25578v2`), provides small-parameter
$t$-weight count witnesses clarifying that v2 `Th1` and `Th2` state "at most" $t$ weights while
the Abstract, Introduction, `Table 7`, and Concluding remarks retain unqualified exact $t$-weight
wording, proves the quadratic reciprocity obstruction showing Theorem `Th2(1)` (`Table 1`,
`main.tex:1206–1231`) is vacuously satisfied, and constructs unconditional `GaloisField`
non-vacuity witnesses for every inhabited branch of `Th1` and `Th2`, all under standard Lean
axioms.

## Main declarations

1. **Odd-$s$ sign-twist counterexamples**: `erratum_le2d_odd_sParam`, `erratum_le5d_odd_sParam`,
   `erratum_eq12b_odd_sParam`, `erratum_lx2_part4_odd_sParam`, and their unconditional
   `GaloisField` witness `erratum_odd_sParam_witness`.
2. **Small-parameter $t$-weight count witnesses** (satisfying v2 `Th1`/`Th2` "at most" $t$
   weights, and witnessing fewer than $t$ weights for the unqualified summary wording in Abstract,
   Introduction, `Table 7`, and Concluding remarks):
   `th1_case2_three_weight_at_k_eq_one`, `th1_case4_three_weight_at_e_eq_two`,
   `th1_case6_three_weight_at_e_eq_two`, `th2_case3_eq_fewer_weights_at_k_eq_one`,
   `th2_case3_neg_fewer_weights_at_k_eq_one`, `th2_case4_five_weight_at_k_eq_one`.
3. **Quadratic reciprocity obstruction and non-vacuity witnesses**:
   `p_mod_four_eq_three_of_mod_eq_one`, `not_mod_one_and_mod_four_one`,
   `nonvacuity_th1_all_cases`, `nonvacuity_th2_inhabited_cases` (`Table 1` / `Th2(1)`,
   `main.tex:1206–1231`).
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### Private Arithmetic, Order, and Quadratic-Bent Helpers -/

section PrivateHelpers

private lemma ord_zmod_4 {M : ℕ} (a : ℕ) (h4 : (a : ZMod M) ^ 4 = 1)
    (h2 : (a : ZMod M) ^ 2 ≠ 1) : orderOf (a : ZMod M) = 4 :=
  orderOf_eq_of_pow_and_pow_div_prime h4 fun q hq hdvd ↦ by
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow (by simpa using hdvd : q ∣ 2 ^ 2))
    subst hq2; exact h2

private lemma ord_zmod_6 {M : ℕ} (a : ℕ) (h6 : (a : ZMod M) ^ 6 = 1)
    (h3 : (a : ZMod M) ^ 3 ≠ 1) (h2 : (a : ZMod M) ^ 2 ≠ 1) : orderOf (a : ZMod M) = 6 :=
  orderOf_eq_of_pow_and_pow_div_prime h6 fun q hq hdvd ↦ by
    rcases hq.dvd_mul.mp (show q ∣ 2 * 3 from hdvd) with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h]; exact h3
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h]; exact h2

private lemma ord_5_mod_6 : orderOf (5 : ZMod (2 * 3 ^ 1)) = eTot 3 1 := by
  rw [eTot_def]
  exact orderOf_eq_of_pow_and_pow_div_prime (n := 2) (by decide) fun q hq hdvd ↦ by
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd]; decide

private lemma ord_3_mod_10 : orderOf (3 : ZMod (2 * 5 ^ 1)) = eTot 5 1 := by
  rw [eTot_def]; exact ord_zmod_4 3 (by decide) (by decide)

private lemma ord_7_mod_10 : orderOf (7 : ZMod (2 * 5 ^ 1)) = eTot 5 1 := by
  rw [eTot_def]; exact ord_zmod_4 7 (by decide) (by decide)

private lemma ord_3_mod_14 : orderOf (3 : ZMod (2 * 7 ^ 1)) = eTot 7 1 := by
  rw [eTot_def]; exact ord_zmod_6 3 (by decide) (by decide) (by decide)

private lemma ord_5_mod_14 : orderOf (5 : ZMod (2 * 7 ^ 1)) = eTot 7 1 := by
  rw [eTot_def]; exact ord_zmod_6 5 (by decide) (by decide) (by decide)

private lemma ord_5_mod_18 : orderOf (5 : ZMod (2 * 3 ^ 2)) = eTot 3 2 := by
  rw [eTot_def]; exact ord_zmod_6 5 (by decide) (by decide) (by decide)

private lemma ord_3_mod_50 : orderOf (3 : ZMod (2 * 5 ^ 2)) = eTot 5 2 := by
  rw [eTot_def]
  exact orderOf_eq_of_pow_and_pow_div_prime (n := 20) (by decide) fun q hq hdvd ↦ by
    rcases hq.dvd_mul.mp (show q ∣ 2 ^ 2 * 5 from hdvd) with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)]; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h]; decide

private lemma ord_5_mod_98 : orderOf (5 : ZMod (2 * 7 ^ 2)) = eTot 7 2 := by
  rw [eTot_def]
  exact orderOf_eq_of_pow_and_pow_div_prime (n := 42) (by decide) fun q hq hdvd ↦ by
    rcases hq.dvd_mul.mp (show q ∣ 2 * (3 * 7) from hdvd) with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h]; decide
    · rcases hq.dvd_mul.mp h with h3 | h7
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3]; decide
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7]; decide

private lemma eTot_3_1 : eTot 3 1 = 2 := by rw [eTot_def]; decide
private lemma eHalf_3_1 : eHalf 3 1 = 1 := by rw [eHalf_def, eTot_3_1]
private lemma expN_5_3_1 : expN 5 3 1 = 4 := by rw [expN_def, eTot_3_1]; decide
private lemma sParam_5_3_1 : sParam 5 3 1 = 1 := by rw [sParam_def, eHalf_3_1]; decide
private lemma eTot_5_1 : eTot 5 1 = 4 := by rw [eTot_def]; decide
private lemma eHalf_5_1 : eHalf 5 1 = 2 := by rw [eHalf_def, eTot_5_1]
private lemma expN_3_5_1 : expN 3 5 1 = 8 := by rw [expN_def, eTot_5_1]; decide
private lemma sParam_3_5_1 : sParam 3 5 1 = 1 := by rw [sParam_def, eHalf_5_1]; decide
private lemma spsDivP_3_5_1 : spsDivP 3 5 1 = 3 := by rw [spsDivP_def, eHalf_5_1]; decide
private lemma eTot_7_1 : eTot 7 1 = 6 := by rw [eTot_def]; decide
private lemma eTot_3_2 : eTot 3 2 = 6 := by rw [eTot_def]; decide
private lemma eTot_7_2 : eTot 7 2 = 42 := by rw [eTot_def]; decide
private lemma eTot_5_2 : eTot 5 2 = 20 := by rw [eTot_def]; decide

private lemma negIndMod_one {ℓ k : ℕ} {Fq : Type*} [Field Fq] [Finite Fq] (α : Fqˣ) :
    negIndMod ℓ k α (1 : Fq) = 0 := by
  have h0 : ind α (1 : Fq) = 0 := by
    simpa using ind_pow_eq α (n := 0) (isOfFinOrder_of_finite α).orderOf_pos
  rw [negIndMod_def, h0]; simp

private lemma isRF_trace_sq_aux {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) :
    IsRF p (fun x : Fq ↦ Algebra.trace (ZMod p) Fq (x ^ 2))
      (fun lam : Fq ↦ Algebra.trace (ZMod p) Fq (-(lam ^ 2 * (4 : Fq)⁻¹))) (-1) := by
  classical
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hfr : Module.finrank (ZMod p) Fq = eTot ℓ k := finrank_zmod_eq_eTot hcard
  have hodd : Odd (eTot ℓ k - 1) := by
    obtain ⟨r, hr⟩ := even_eTot hℓ hℓ2 hk; have := eTot_pos hℓ hk; exact ⟨r - 1, by omega⟩
  rw [isRF_def, isWeaklyRegularBent_def]
  refine ⟨⟨Or.inr rfl, fun lam ↦ ?_⟩, by simp, 2, by decide, by decide, by simp, fun c _ x ↦ ?_⟩
  · rw [walshTransform_def]
    have hsum : ∑ x : Fq,
        ZMod.stdAddChar (Algebra.trace (ZMod p) Fq (x ^ 2) - Algebra.trace (ZMod p) Fq (lam * x)) =
        ∑ x : Fq, AddChar.FiniteField.stdAddChar Fq ((1 : Fq) * x ^ 2 + (-lam) * x + 0) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [← map_sub, ← stdAddChar_eq_zmod_trace]; congr 1; ring
    rw [hsum, sum_quadratic_eq_paper hp2 one_ne_zero (-lam) 0,
      gaussSum_quadraticChar_eq_paper hp2 hcard, stdAddChar_eq_zmod_trace, hodd.neg_one_pow, hfr]
    have hq1 : (quadraticChar Fq 1 : ℂ) = 1 := by simp
    rw [hq1, mul_one, show (0 : Fq) - (-lam) ^ 2 * (4 * 1)⁻¹ = -(lam ^ 2 * (4 : Fq)⁻¹) by ring]
    push_cast; ring
  · have hsmul : (c • x) ^ 2 = c ^ 2 • x ^ 2 := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]
    rw [hsmul, map_smul, smul_eq_mul]

private lemma isQuadraticDual_trace_sq_aux {p : ℕ} {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq] :
    IsQuadraticDual p (fun lam : Fq ↦ Algebra.trace (ZMod p) Fq (-(lam ^ 2 * (4 : Fq)⁻¹))) := by
  rw [isQuadraticDual_def]; intro c _ x
  have hsmul : -((c • x) ^ 2 * (4 : Fq)⁻¹) = c ^ 2 • -(x ^ 2 * (4 : Fq)⁻¹) := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]; ring
  rw [hsmul, map_smul, smul_eq_mul]

private lemma qChar_eq_neg_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha0 : a ≠ 0)
    (hns : ¬ IsSquare a) : quadraticChar (ZMod p) a = -1 := by
  rw [quadraticChar_apply, quadraticCharFun, ite_eq_right ha0, ite_eq_right hns]

private lemma zmod_stdAddChar_ne_of_zmod5 :
    ZMod.stdAddChar (3 : ZMod 5) ≠ ZMod.stdAddChar (2 : ZMod 5) := by
  intro h
  have h1 : ZMod.stdAddChar (1 : ZMod 5) = 1 := by
    rw [show (3 : ZMod 5) = (2 : ZMod 5) + 1 by decide, AddChar.map_add_eq_mul] at h
    have hne : ZMod.stdAddChar (2 : ZMod 5) ≠ 0 := by
      rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _
    exact mul_left_cancel₀ hne (by simpa using h)
  have hcoe : ZMod.stdAddChar ((1 : ℤ) : ZMod 5) = Complex.exp (2 * Real.pi * Complex.I * 1 / 5) :=
    by simpa using ZMod.stdAddChar_coe (N := 5) 1
  rw [Int.cast_one, h1] at hcoe
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hcoe.symm
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h5 : (5 : ℂ) * (n : ℂ) = 1 := by
    apply mul_right_cancel₀ hpi
    have h' := congrArg (· * (5 : ℂ)) hn
    rw [div_mul_cancel₀ _ (by norm_num : (5 : ℂ) ≠ 0)] at h'; linear_combination -h'
  have h5z : (5 : ℤ) * n = 1 := by exact_mod_cast h5
  omega

private lemma exists_fintype_galoisField (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    ∃ (_ : Fintype (GaloisField p n)), Fintype.card (GaloisField p n) = p ^ n := by
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  exact ⟨inferInstance, by rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]⟩

end PrivateHelpers

/-! ### Part 1: Odd-`s` Sign-Twist Counterexamples (`s = (p^{e/2} + 1) / (2ℓ^k)`) -/

section OddSParamErrata

/-- Erratum counterexample for Lemma `Le2(d)` (`main.tex:368–371`) at $p = 5, \ell = 3, k = 1$
($e = 2$, $s = 1$ odd): the literal paper formula omitting $(-1)^s$ disagrees with
`weilSum 5 3 1 1 1`. -/
theorem erratum_le2d_odd_sParam {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ eTot 3 1)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    weilSum 5 3 1 (1 : Fq) 1 ≠
      (Real.sqrt ((5 : ℝ) ^ eTot 3 1) : ℂ) *
          AddChar.FiniteField.stdAddChar Fq (1 * (1 : Fq)⁻¹ ^ expN 5 3 1) -
        (((Real.sqrt ((5 : ℝ) ^ eTot 3 1) : ℂ) + 1) / (2 * (3 : ℂ) ^ 1)) *
          xiSum 5 3 1 α (1 * (1 : Fq)⁻¹ ^ expN 5 3 1) := by
  have hneg2 : (-(2 : ZMod 5)) = (3 : ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : CharP Fq 5 := (Algebra.charP_iff (ZMod 5) Fq 5).mp inferInstance
  rw [weilSum_ne_zero_sqrt (by decide) (by decide) (by decide) (by decide) one_pos ord_5_mod_6
    hcard hα (1 : Fq) one_ne_zero, sParam_5_3_1, pow_one,
    xiSum_neg_mul (by decide) (by decide) (by decide) (by decide) one_pos ord_5_mod_6 hcard hα]
  intro heq
  have hmul : (Real.sqrt ((5 : ℝ) ^ eTot 3 1) : ℂ) *
      AddChar.FiniteField.stdAddChar Fq ((-1 : Fq) * (1 * (1 : Fq)⁻¹ ^ expN 5 3 1)) =
      (Real.sqrt ((5 : ℝ) ^ eTot 3 1) : ℂ) *
        AddChar.FiniteField.stdAddChar Fq (1 * (1 : Fq)⁻¹ ^ expN 5 3 1) := by
    linear_combination heq
  have hsqrt : (Real.sqrt ((5 : ℝ) ^ eTot 3 1) : ℂ) ≠ 0 := by
    rw [eTot_3_1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hchar := mul_left_cancel₀ hsqrt hmul
  simp only [inv_one, one_pow, mul_one] at hchar
  rw [stdAddChar_eq_zmod_trace (p := 5), stdAddChar_eq_zmod_trace (p := 5)] at hchar
  have htr1 : Algebra.trace (ZMod 5) Fq (1 : Fq) = (2 : ZMod 5) := by
    have h := Algebra.trace_algebraMap (R := ZMod 5) (S := Fq) 1
    rw [map_one, finrank_zmod_eq_eTot hcard, eTot_3_1] at h; simpa using h
  rw [map_neg, htr1, hneg2] at hchar; exact zmod_stdAddChar_ne_of_zmod5 hchar

/-- Erratum counterexample for Lemma `Le5(d)(i)` (`main.tex:491–497`) at
$p = 5, \ell = 3, k = 1$, $u = 2 = e \in \mathbb{F}_5$, $b = 1 \in \mathbb{F}_q^*$: the true sum
is $-4$, whereas the literal formula without $(-1)^s$ evaluates to $21$. -/
theorem erratum_le5d_odd_sParam {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ eTot 3 1) :
    wSum 5 3 1 (2 : ZMod 5) (1 : Fq) ≠
      1 + (5 : ℂ) * (Real.sqrt ((5 : ℝ) ^ eTot 3 1) : ℂ) -
        (5 : ℂ) * (((Real.sqrt ((5 : ℝ) ^ eTot 3 1) : ℂ) + 1) / (2 * (3 : ℂ) ^ 1)) := by
  have hu : (2 : ZMod 5) ≠ 0 := by decide
  have hc1 : ¬ (((-1 : ZMod 5) ^ 1 * 2 = (2 : ZMod 5)) ∧
      ((-1 : ZMod 5) ^ 1 * 2) ^ 2 ≠ (1 : ZMod 5) ^ 2) := by decide
  have hc2 : ((-1 : ZMod 5) ^ 1 * 2 = -(2 : ZMod 5)) ∧
      ((-1 : ZMod 5) ^ 1 * 2) ^ 2 ≠ (1 : ZMod 5) ^ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : CharP Fq 5 := (Algebra.charP_iff (ZMod 5) Fq 5).mp inferInstance
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  have hw := wSum_ne_zero_ne_zero (p := 5) (ℓ := 3) (k := 1) (by decide) (by decide) (by decide)
    (by decide) one_pos ord_5_mod_6 hcard hα hu (b := (1 : Fq)) one_ne_zero
  dsimp only at hw; rw [eTot_3_1, eHalf_3_1, sParam_5_3_1, negIndMod_one α] at hw
  have hval : wSum 5 3 1 (2 : ZMod 5) (1 : Fq) = -4 := by
    rw [hw]; simp only [Nat.cast_ofNat, Nat.sub_self, pow_zero, Nat.cast_one]
    rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_right (by decide : (0 : ℕ) ≠ 3 ^ 1)]; norm_num
  rw [hval, eTot_3_1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; norm_num

/-- Erratum counterexample for Lemma `EQ12(b)(ii)` (`main.tex:665–673`) at
$p = 5, \ell = 3, k = 1$, $u = 2 \in \mathbb{F}_5$, $\gamma = 1, \delta = 1$:
`countCodewordZero1` is $20$, whereas the literal formula without $(-1)^s$ gives $45$. -/
theorem erratum_eq12b_odd_sParam {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ eTot 3 1) :
    (countCodewordZero1 5 3 1 (Fq := Fq) (2 : ZMod 5) 1 1 : ℂ) ≠
      (5 : ℂ) ^ (2 * eTot 3 1 - 2) +
        (5 : ℂ) ^ (eTot 3 1 - 1) * (Real.sqrt ((5 : ℝ) ^ eTot 3 1) : ℂ) -
        (5 : ℂ) ^ (eTot 3 1 - 1) *
          (((Real.sqrt ((5 : ℝ) ^ eTot 3 1) : ℂ) + 1) / (2 * (3 : ℂ) ^ 1)) := by
  have hu : (2 : ZMod 5) ≠ 0 := by decide
  have h1z : (1 : ZMod 5) ≠ 0 := by decide
  have hc1 : ¬ (((-1 : ZMod 5) ^ 1 * 2 = (2 : ZMod 5)) ∧
      ((-1 : ZMod 5) ^ 1 * 2) ^ 2 ≠ (1 : ZMod 5) ^ 2) := by decide
  have hc2 : ((-1 : ZMod 5) ^ 1 * 2 = -(2 : ZMod 5)) ∧
      ((-1 : ZMod 5) ^ 1 * 2) ^ 2 ≠ (1 : ZMod 5) ^ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : CharP Fq 5 := (Algebra.charP_iff (ZMod 5) Fq 5).mp inferInstance
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  have hc := countCodewordZero1_ne_zero_nat (p := 5) (ℓ := 3) (k := 1) (by decide) (by decide)
    (by decide) (by decide) one_pos ord_5_mod_6 hcard hα hu (γ := (1 : Fq)) (δ := (1 : Fq))
    (by simp)
  have hγ : ∃ g : ZMod 5, g ≠ 0 ∧ algebraMap (ZMod 5) Fq g = 1 := ⟨1, h1z, map_one _⟩
  dsimp only at hc; rw [eTot_3_1, eHalf_3_1, sParam_5_3_1, negIndMod_one α] at hc
  have hval : countCodewordZero1 5 3 1 (Fq := Fq) (2 : ZMod 5) 1 1 = 20 := by
    rw [hc, ite_eq_left hγ, ite_eq_right one_ne_zero]
    simp only [Nat.cast_ofNat, Nat.sub_self, pow_zero, Nat.cast_one]
    rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_right (by decide : (0 : ℕ) ≠ 3 ^ 1)]; norm_num
  rw [hval, eTot_3_1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; norm_num

/-- Erratum counterexample for Lemma `LX2(4)` (`main.tex:1084–1093`) at $p = 3, \ell = 5, k = 1$
($e = 4$, $s = 1$ odd, $\ell \not\equiv 1 \pmod p$, $p \equiv 3 \pmod 4$), using the quadratic
bent function $f(x) = \mathrm{Tr}_1^4(x^2)$ ($\varepsilon = -1$) at $\gamma = 1, \delta = 1$:
`countCodewordZero2` equals $836$, whereas the literal formula omitting $(-1)^s$ gives $782$. -/
theorem erratum_lx2_part4_odd_sParam {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 3) Fq] (hcard : Fintype.card Fq = 3 ^ eTot 5 1) :
    let f : Fq → ZMod 3 := fun x ↦ Algebra.trace (ZMod 3) Fq (x ^ 2)
    let fStar : Fq → ZMod 3 := fun lam ↦ Algebra.trace (ZMod 3) Fq (-(lam ^ 2 * (4 : Fq)⁻¹))
    let q : ℂ := (3 : ℂ) ^ eTot 5 1
    let sqq : ℂ := (Real.sqrt ((3 : ℝ) ^ eTot 5 1) : ℂ)
    (countCodewordZero2 3 5 1 f (1 : Fq) 1 : ℂ) ≠
      q ^ 2 / (3 : ℂ) ^ 2 + (-1 : ℂ) * sqrtPStar 3 ^ eTot 5 1 *
        (q * ((3 : ℂ) - 1) / (3 : ℂ) ^ 2 +
          sqq / 3 * (1 - (quadraticChar (ZMod 3) (fStar 1) : ℂ) *
            (quadraticChar (ZMod 3) (eTot 5 1 : ZMod 3) : ℂ)) -
          (q + sqq) / ((3 : ℂ) * (5 : ℂ) ^ (1 - 1))) - 1 := by
  intro f fStar q sqq
  have h4z : (4 : ZMod 3) = (1 : ZMod 3) := by decide
  have h2ne : (2 : ZMod 3) ≠ 0 := by decide
  have h2ns : ¬ IsSquare (2 : ZMod 3) := by decide
  have hm4 : -(4 • (1 : ZMod 3)) = (2 : ZMod 3) := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : CharP Fq 3 := (Algebra.charP_iff (ZMod 3) Fq 3).mp inferInstance
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  have hf : IsRF 3 f fStar (-1) := isRF_trace_sq_aux (p := 3) (ℓ := 5) (k := 1) (by decide)
    (by decide) (by decide) one_pos hcard
  have hfq : IsQuadraticDual 3 fStar := isQuadraticDual_trace_sq_aux (p := 3) (Fq := Fq)
  have h4 : (4 : Fq) = 1 := by rw [← map_ofNat (algebraMap (ZMod 3) Fq) 4, h4z, map_one]
  have hf1 : fStar 1 = (2 : ZMod 3) := by
    change Algebra.trace (ZMod 3) Fq (-((1 : Fq) ^ 2 * (4 : Fq)⁻¹)) = (2 : ZMod 3)
    rw [one_pow, h4, inv_one, mul_one, map_neg]
    have htr := Algebra.trace_algebraMap (R := ZMod 3) (S := Fq) 1
    rw [map_one, finrank_zmod_eq_eTot hcard, eTot_5_1] at htr; rw [htr, hm4]
  have hq2 : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 := qChar_eq_neg_one h2ne h2ns
  have hq4 : quadraticChar (ZMod 3) (4 : ZMod 3) = 1 := by rw [h4z, map_one]
  have hc := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three
    (p := 3) (ℓ := 5) (k := 1) (by decide) (by decide) (by decide) (by decide) one_pos ord_3_mod_10
    hcard hα hf hfq (γ := (1 : Fq)) (δ := (1 : Fq)) (by rw [hf1]; exact h2ne) one_ne_zero
    (by decide) (by decide)
  rw [negIndMod_one α, ite_eq_left rfl, eTot_5_1, eHalf_5_1, sParam_3_5_1, spsDivP_3_5_1, hf1,
    hq2] at hc
  simp only [Nat.cast_ofNat] at hc; rw [hq4] at hc
  have hactual : (countCodewordZero2 3 5 1 f (1 : Fq) 1 : ℂ) = 836 := by
    have hz : (countCodewordZero2 3 5 1 f (1 : Fq) 1 : ℤ) = 836 := by norm_num at hc ⊢; linarith
    exact_mod_cast hz
  have hsqrt3 : sqrtPStar 3 ^ 4 = 9 := by
    rw [sqrtPStar_even_pow (by decide : Even 4), pStar_def]; norm_num
  have hsqq : sqq = 9 := by
    dsimp [sqq]; rw [eTot_5_1, show (3 : ℝ) ^ 4 = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hactual]; dsimp only [q]
  rw [eTot_5_1, hsqrt3, hsqq, hf1, hq2]; simp only [Nat.cast_ofNat]; rw [hq4]; norm_num

/-- Unconditional `GaloisField` inhabitation witnessing that the counterexample fields in
`erratum_le2d_odd_sParam`, `erratum_le5d_odd_sParam`, `erratum_eq12b_odd_sParam`, and
`erratum_lx2_part4_odd_sParam` genuinely exist. -/
theorem erratum_odd_sParam_witness :
    (∃ (_ : Fintype (@GaloisField 5 ⟨by decide⟩ 2)),
        Fintype.card (@GaloisField 5 ⟨by decide⟩ 2) = 5 ^ eTot 3 1 ∧
        ∃ α : (@GaloisField 5 ⟨by decide⟩ 2)ˣ, Subgroup.zpowers α = ⊤) ∧
      (∃ (_ : Fintype (@GaloisField 3 ⟨by decide⟩ 4)),
        Fintype.card (@GaloisField 3 ⟨by decide⟩ 4) = 3 ^ eTot 5 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨inst5, h5⟩ := exists_fintype_galoisField 5 2 (by decide)
  obtain ⟨inst3, h3⟩ := exists_fintype_galoisField 3 4 (by decide)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (GaloisField 5 2)ˣ)
  exact ⟨⟨inst5, by rw [eTot_3_1]; exact h5, α, eq_top_iff.mpr fun x _ ↦ hα x⟩,
    ⟨inst3, by rw [eTot_5_1]; exact h3⟩⟩

end OddSParamErrata

/-! ### Part 2: Small-Parameter Weight-Count Witnesses for `Th1` and `Th2` -/

section SmallParameterWeightCountWitnesses

/-- Small-parameter weight-count witness for `Th1(2)` (`Table 9`, `main.tex:810`) at
$p = 5, \ell = 3, k = 1, u = 0$: $\mathcal{C}_{D_0}$ has $3$ nonzero weights since the $w_3$
frequency vanishes at $k = 1$. This satisfies `Th1(2)`'s "at most four-weight" statement
(`main.tex:810`), while witnessing fewer than $4$ weights for the exact $t$-weight summary
wording in Abstract (`main.tex:123`), Intro (`main.tex:183`), `Table 7` (`main.tex:259–270`),
and Concluding remarks (`main.tex:1430`). -/
theorem th1_case2_three_weight_at_k_eq_one {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ eTot 3 1) :
    #{w ∈ Finset.Icc 1 (5 ^ (2 * eTot 3 1 - 1) - 1) |
        (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0) :
          Set (↥(definingSetD1 5 3 1 (Fq := Fq) 0) → ZMod 5)).weightDistribution w ≠ 0} = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact card_nonzero_weights_tracePairCode_definingSetD1_case2_of_k_eq_one
    (p := 5) (ℓ := 3) (by decide) (by decide) (by decide) (by decide) ord_5_mod_6 hcard (by decide)

/-- Small-parameter weight-count witness for `Th1(4)` (`Table 11`, `main.tex:851`) at
$p = 5, \ell = 3, k = 1, u = 2 \in \mathbb{F}_5$ ($e = 2$): $w_1 = w_3 = 105$ collide, giving
the 3-weight polynomial $1 + 16 X^{80} + 524 X^{100} + 84 X^{105}$ and $3$ nonzero weights.
This satisfies `Th1(4)`'s "at most four-weight" statement (`main.tex:851`), while witnessing
fewer than $4$ weights for the exact $t$-weight summary wording in Abstract (`main.tex:123`),
Intro (`main.tex:183`), `Table 7` (`main.tex:259–270`), and Concluding remarks
(`main.tex:1430`). -/
theorem th1_case4_three_weight_at_e_eq_two {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ eTot 3 1) :
    (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) (2 : ZMod 5)) :
        Set (↥(definingSetD1 5 3 1 (Fq := Fq) (2 : ZMod 5)) → ZMod 5)).weightPolynomial =
      1 + 16 • Polynomial.X ^ 80 + 524 • Polynomial.X ^ 100 + 84 • Polynomial.X ^ 105 ∧
      #{w ∈ Finset.Icc 1 125 |
          (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) (2 : ZMod 5)) :
            Set (↥(definingSetD1 5 3 1 (Fq := Fq) (2 : ZMod 5)) → ZMod 5)).weightDistribution w ≠
          0} = 3 := by
  have hu : (2 : ZMod 5) ≠ 0 := by decide
  have hu1 : (2 : ZMod 5) ^ 2 = (eTot 3 1 : ZMod 5) ^ 2 := by rw [eTot_3_1]; decide
  have hu2 : (2 : ZMod 5) ^ 2 ≠ ((3 ^ (1 - 1) : ℕ) : ZMod 5) ^ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpoly := weightPolynomial_tracePairCode_definingSetD1_case4 (p := 5) (ℓ := 3) (k := 1)
    (by decide) (by decide) (by decide) (by decide) one_pos ord_5_mod_6 hcard hu hu1 hu2
  have hdist := weightDistribution_tracePairCode_definingSetD1_case4 (p := 5) (ℓ := 3) (k := 1)
    (by decide) (by decide) (by decide) (by decide) one_pos ord_5_mod_6 hcard hu hu1 hu2
  rw [eTot_3_1, eHalf_3_1, expN_5_3_1, sParam_5_3_1] at hpoly hdist
  constructor
  · rw [hpoly]; simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd]
    rw [show (84 : ℕ) = 4 + 80 from rfl, add_nsmul]; abel
  · have hfilt : (Finset.Icc 1 125).filter (fun w ↦
        (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) (2 : ZMod 5)) :
          Set (↥(definingSetD1 5 3 1 (Fq := Fq) (2 : ZMod 5)) → ZMod 5)).weightDistribution w ≠
        0) = {80, 100, 105} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      rw [hdist w]; simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd]
      split_ifs <;> omega
    rw [hfilt]; decide

/-- Small-parameter weight-count witness for `Th1(6)` (`Table 13`, `main.tex:899`) at
$p = 5, \ell = 3, k = 1, u = 1 \in \mathbb{F}_5$ ($e = 2$): $w_1 = w_2 = 85$ collide, yielding
$3$ nonzero weights. This satisfies `Th1(6)`'s "at most four-weight" statement
(`main.tex:899`), while witnessing fewer than $4$ weights for the exact $t$-weight summary
wording in Abstract (`main.tex:123`), Intro (`main.tex:183`), `Table 7` (`main.tex:259–270`),
and Concluding remarks (`main.tex:1430`). -/
theorem th1_case6_three_weight_at_e_eq_two {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ eTot 3 1) :
    #{w ∈ Finset.Icc 1 125 |
        (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) (1 : ZMod 5)) :
          Set (↥(definingSetD1 5 3 1 (Fq := Fq) (1 : ZMod 5)) → ZMod 5)).weightDistribution w ≠
        0} = 3 := by
  have hu : (1 : ZMod 5) ≠ 0 := by decide
  have hu1 : (1 : ZMod 5) ^ 2 ≠ (eTot 3 1 : ZMod 5) ^ 2 := by rw [eTot_3_1]; decide
  have hu2 : (1 : ZMod 5) ^ 2 = ((3 ^ (1 - 1) : ℕ) : ZMod 5) ^ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdist := weightDistribution_tracePairCode_definingSetD1_case6 (p := 5) (ℓ := 3) (k := 1)
    (by decide) (by decide) (by decide) (by decide) one_pos ord_5_mod_6 hcard hu hu1 hu2
  rw [eTot_3_1, eHalf_3_1, expN_5_3_1, sParam_5_3_1] at hdist
  have hfilt : (Finset.Icc 1 125).filter (fun w ↦
      (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) (1 : ZMod 5)) :
        Set (↥(definingSetD1 5 3 1 (Fq := Fq) (1 : ZMod 5)) → ZMod 5)).weightDistribution w ≠
      0) = {85, 100, 110} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    rw [hdist w]; simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd]
    split_ifs <;> omega
  rw [hfilt]; decide

/-- Small-parameter weight-count witness for `Th2(3)` (`Table 3`, `main.tex:1263`) at
$p = 5, \ell = 7, k = 1$ with $f(x) = \mathrm{Tr}_1^6(x^2)$ ($\varepsilon = -1$): both
`case3EqFreq 5 7 1 (-1) 2 = 0` and `case3EqFreq 5 7 1 (-1) 7 = 0`, so $\mathcal{C}_{D'}$ has
at most $6$ nonzero weights. This satisfies `Th2(3)`'s "at most eight-weight" statement
(`main.tex:1263`), while witnessing fewer than $8$ weights for the exact $t$-weight summary
wording in Abstract (`main.tex:123`), Intro (`main.tex:183`), `Table 7` (`main.tex:259–270`),
and Concluding remarks (`main.tex:1430`). -/
theorem th2_case3_eq_fewer_weights_at_k_eq_one {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ eTot 7 1) :
    let f : Fq → ZMod 5 := fun x ↦ Algebra.trace (ZMod 5) Fq (x ^ 2)
    case3EqFreq 5 7 1 (-1) 2 = 0 ∧ case3EqFreq 5 7 1 (-1) 7 = 0 ∧
      #{w ∈ Finset.Icc 1 (case3Length 5 7 1 (-1)) |
          (tracePairCode 5 (definingSetD2 5 7 1 (Fq := Fq) f) :
            Set (↥(definingSetD2 5 7 1 (Fq := Fq) f) → ZMod 5)).weightDistribution w ≠ 0} ≤ 6 := by
  intro f
  have h6z : (6 : ZMod 5) = (1 : ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf := isRF_trace_sq_aux (p := 5) (ℓ := 7) (k := 1) (by decide) (by decide) (by decide)
    one_pos hcard
  have hfq := isQuadraticDual_trace_sq_aux (p := 5) (Fq := Fq)
  have hη : case3Eta1 5 7 1 = case3Eta2 5 7 1 := by
    rw [case3Eta1_def, case3Eta2_def, eTot_7_1, Nat.cast_ofNat, h6z]; simp
  have hf2 : case3EqFreq 5 7 1 (-1) 2 = 0 := by rw [case3EqFreq_def, case3EqFreqInt_eq]; simp
  have hf7 : case3EqFreq 5 7 1 (-1) 7 = 0 := by rw [case3EqFreq_def, case3EqFreqInt_eq]; simp
  refine ⟨hf2, hf7, ?_⟩
  have hdist := weightDistribution_definingSetD2_case3_eq (p := 5) (ℓ := 7) (k := 1) (by decide)
    (by decide) (by decide) (by decide) one_pos ord_5_mod_14 hcard hf hfq (by decide) (by decide)
    hη
  let S : Finset (Fin 8) := {0, 1, 3, 4, 5, 6}
  have hsub : (Finset.Icc 1 (case3Length 5 7 1 (-1))).filter (fun w ↦
      (tracePairCode 5 (definingSetD2 5 7 1 (Fq := Fq) f) :
        Set (↥(definingSetD2 5 7 1 (Fq := Fq) f) → ZMod 5)).weightDistribution w ≠ 0) ⊆
      S.image (case3EqWeight 5 7 1 (-1)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_Icc] at hw
    rw [hdist w, ite_eq_right (by omega), zero_add] at hw
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw.2
    have hwi : w = case3EqWeight 5 7 1 (-1) i := by by_contra hne; simp [hne] at hi
    have hi2 : i ≠ 2 := fun h ↦ by subst h; simp [hf2] at hi
    have hi7 : i ≠ 7 := fun h ↦ by subst h; simp [hf7] at hi
    have hiS : i ∈ S := by fin_cases i <;> simp_all [S]
    exact Finset.mem_image.mpr ⟨i, hiS, hwi.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide))

/-- Small-parameter weight-count witness for `Th2(3)` (`Table 4`, `main.tex:1263`) at
$p = 5, \ell = 3, k = 1$ with $f(x) = \mathrm{Tr}_1^2(x^2)$ ($\varepsilon = -1$): frequencies
$f_0 = f_2 = 0$ vanish and $w_4 = w_6 = 112$ collide, giving $6$ nonzero weights. This
satisfies `Th2(3)`'s "at most nine-weight" statement (`main.tex:1263`), while witnessing fewer
than $9$ weights for the exact $t$-weight summary wording in Abstract (`main.tex:123`), Intro
(`main.tex:183`), `Table 7` (`main.tex:259–270`), and Concluding remarks (`main.tex:1430`). -/
theorem th2_case3_neg_fewer_weights_at_k_eq_one {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ eTot 3 1) :
    let f : Fq → ZMod 5 := fun x ↦ Algebra.trace (ZMod 5) Fq (x ^ 2)
    #{w ∈ Finset.Icc 1 (case3Length 5 3 1 (-1)) |
        (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).weightDistribution w ≠ 0} = 6 := by
  intro f
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have h2ns : ¬ IsSquare (2 : ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf := isRF_trace_sq_aux (p := 5) (ℓ := 3) (k := 1) (by decide) (by decide) (by decide)
    one_pos hcard
  have hfq := isQuadraticDual_trace_sq_aux (p := 5) (Fq := Fq)
  have hsps : spsDivP 5 3 1 = 1 := by rw [spsDivP_def, eHalf_3_1]; decide
  have hq2 : quadraticChar (ZMod 5) (2 : ZMod 5) = -1 := qChar_eq_neg_one h2ne h2ns
  have hη1 : case3Eta1 5 3 1 = -1 := by rw [case3Eta1_def, eTot_3_1, Nat.cast_ofNat]; exact hq2
  have hη2 : case3Eta2 5 3 1 = 1 := by rw [case3Eta2_def]; simp
  have hT : case3T 5 3 1 = 1 := by rw [case3T_def, eTot_3_1, Nat.cast_ofNat, hq2]; simp
  have hlen : case3Length 5 3 1 (-1) = 144 := by
    rw [case3Length_def, eTot_3_1, hsps, expN_5_3_1]; norm_num
  have hdist := weightDistribution_definingSetD2_case3_neg (p := 5) (ℓ := 3) (k := 1) (by decide)
    (by decide) (by decide) (by decide) one_pos ord_5_mod_6 hcard hf hfq (by decide) (by decide)
    (by rw [hη1, hη2])
  have hfilt : (Finset.Icc 1 (case3Length 5 3 1 (-1))).filter (fun w ↦
      (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
        Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).weightDistribution w ≠ 0) =
      {108, 112, 118, 120, 122, 128} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, hlen]
    rw [hdist w, Fin.sum_univ_succ, Fin.sum_univ_eight]
    simp only [case3NegWeight_def, case3NegFreq_def, case3NegWeightInt_eq, case3NegFreqInt_eq,
      baseWeightD2_def, case3FStarZeroWeight_def, case3DeltaZeroWeight_def, case3NonzeroWeight_def,
      case3M1_def, case3M2_def, eTot_3_1, eHalf_3_1, expN_5_3_1, sParam_5_3_1, hsps, hη1, hT,
      Fin.reduceEq, ite_true, ite_false]
    norm_num; omega
  rw [hfilt]; decide

/-- Small-parameter weight-count witness for `Th2(4)` (`Table 5`, `main.tex:1320`) at
$p = 3, \ell = 5, k = 1$ with $f(x) = \mathrm{Tr}_1^4(x^2)$ ($\varepsilon = -1$):
`case4Freq 3 5 1 (-1) 2 = 0` and $\mathcal{C}_{D'}$ has $5$ nonzero weights
$\{1458, 1584, 1620, 1638, 1692\}$. This satisfies `Th2(4)`'s "at most six-weight" statement
(`main.tex:1320`), while witnessing fewer than $6$ weights for the exact $t$-weight summary
wording in Abstract (`main.tex:123`), Intro (`main.tex:183`), `Table 7` (`main.tex:259–270`),
and Concluding remarks (`main.tex:1430`). -/
theorem th2_case4_five_weight_at_k_eq_one {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod 3) Fq] (hcard : Fintype.card Fq = 3 ^ eTot 5 1) :
    let f : Fq → ZMod 3 := fun x ↦ Algebra.trace (ZMod 3) Fq (x ^ 2)
    case4Freq 3 5 1 (-1) 2 = 0 ∧
      #{w ∈ Finset.Icc 1 (case4Length 3 5 1 (-1)) |
          (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f) :
            Set (↥(definingSetD2 3 5 1 (Fq := Fq) f) → ZMod 3)).weightDistribution w ≠ 0} = 5 := by
  intro f
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf := isRF_trace_sq_aux (p := 3) (ℓ := 5) (k := 1) (by decide) (by decide) (by decide)
    one_pos hcard
  have hfq := isQuadraticDual_trace_sq_aux (p := 3) (Fq := Fq)
  have hlen : case4Length 3 5 1 (-1) = 2420 := by
    rw [case4Length_def, eTot_5_1, spsDivP_3_5_1, expN_3_5_1]; norm_num
  have hf2 : case4Freq 3 5 1 (-1) 2 = 0 := by rw [case4Freq_apply, case4FreqInt_apply]; simp
  refine ⟨hf2, ?_⟩
  have hdist := weightDistribution_definingSetD2_case4 (p := 3) (ℓ := 5) (k := 1) (by decide)
    (by decide) (by decide) (by decide) one_pos ord_3_mod_10 hcard hf hfq (by decide) (by decide)
  have hfilt : (Finset.Icc 1 (case4Length 3 5 1 (-1))).filter (fun w ↦
      (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f) :
        Set (↥(definingSetD2 3 5 1 (Fq := Fq) f) → ZMod 3)).weightDistribution w ≠ 0) =
      {1458, 1584, 1620, 1638, 1692} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, hlen]
    rw [hdist w, Fin.sum_univ_six]
    simp only [case4Weight_apply, case4Freq_apply, case4WeightInt_apply, case4FreqInt_apply,
      baseWeightD2_def, case4FStarZeroWeight_def, case4DeltaZeroWeight_def, case4NonzeroWeight_def,
      case3M1_def, case3M2_def, eTot_5_1, eHalf_5_1, expN_3_5_1, sParam_3_5_1, spsDivP_3_5_1,
      Fin.reduceEq, ite_true, ite_false]
    norm_num; omega
  rw [hfilt]; decide

end SmallParameterWeightCountWitnesses

/-! ### Part 3: Quadratic Reciprocity Obstruction for `Th2(1)` and Non-Vacuity Witnesses -/

section QuadraticReciprocityAndNonVacuity

/-- Quadratic reciprocity obstruction: whenever $p$ is a primitive root modulo $2\ell^k$ and
$\ell \equiv 1 \pmod p$, necessarily $p \equiv 3 \pmod 4$. -/
theorem p_mod_four_eq_three_of_mod_eq_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) :
    p % 4 = 3 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  by_contra hne
  have hp1 : p % 4 = 1 := by omega
  have : Fact p.Prime := ⟨hp⟩; have : Fact ℓ.Prime := ⟨hℓ⟩
  have hsq_p : IsSquare (ℓ : ZMod p) := by
    rw [← ZMod.natCast_mod, hmod, Nat.cast_one]; exact ⟨1, by ring⟩
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp1 hℓ2).mp hsq_p
  have hpa : (p : ZMod ℓ) ≠ 0 := fun h0 ↦
    hpℓ ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp ((ZMod.natCast_eq_zero_iff p ℓ).mp h0)).symm
  have ha0 : a ≠ 0 := fun h0 ↦ by subst h0; simp only [mul_zero] at ha; exact hpa ha
  have hpow_half : (p : ZMod ℓ) ^ ((ℓ - 1) / 2) = 1 := by
    rw [ha, ← sq, ← pow_mul, show 2 * ((ℓ - 1) / 2) = ℓ - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha0
  have heh_eq : eHalf ℓ k = ((ℓ - 1) / 2) * ℓ ^ (k - 1) := by
    have h2 : ℓ - 1 = 2 * ((ℓ - 1) / 2) := by omega
    rw [eHalf_def, eTot_eq hℓ hk]; nth_rw 1 [h2]; rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  have h1 : (p : ZMod ℓ) ^ eHalf ℓ k = 1 := by rw [heh_eq, pow_mul, hpow_half, one_pow]
  have hdvd : ℓ ∣ p ^ eHalf ℓ k + 1 :=
    (dvd_mul_of_dvd_right (dvd_pow_self ℓ hk.ne') 2).trans
      (two_mul_pow_dvd_pow_eHalf_add_one hp hp2 hℓ hℓ2 hpℓ hk hord)
  have hneg1 : (p : ZMod ℓ) ^ eHalf ℓ k + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]; exact hdvd
  rw [h1] at hneg1
  have h2z : ((2 : ℕ) : ZMod ℓ) = 0 := by
    simpa [Nat.cast_ofNat] using (by linear_combination hneg1 : (2 : ZMod ℓ) = 0)
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 ℓ).mp h2z))

/-- Corollary: the regime $\ell \equiv 1 \pmod p \land p \equiv 1 \pmod 4$ of Theorem `Th2(1)`
(`Table 1`, `main.tex:1206–1231`) is empty under the standing primitive-root hypotheses. -/
theorem not_mod_one_and_mod_four_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    ¬ (ℓ % p = 1 ∧ p % 4 = 1) := by
  rintro ⟨hmod, hp1⟩
  have hp3 := p_mod_four_eq_three_of_mod_eq_one hp hp2 hℓ hℓ2 hpℓ hk hord hmod
  omega

private lemma exists_galois_bent (p ℓ k n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hn : eTot ℓ k = n) (hn0 : n ≠ 0) :
    ∃ (_ : Fintype (GaloisField p n)), Fintype.card (GaloisField p n) = p ^ eTot ℓ k ∧
      ∃ (f fStar : GaloisField p n → ZMod p) (ε : ℤ),
        IsRF p f fStar ε ∧ IsQuadraticDual p fStar := by
  obtain ⟨inst, hcard⟩ := exists_fintype_galoisField p n hn0
  have hc : @Fintype.card (GaloisField p n) inst = p ^ eTot ℓ k := by rw [hn]; exact hcard
  exact ⟨inst, hc, _, _, -1, isRF_trace_sq_aux (Fq := GaloisField p n) hp2 hℓ hℓ2 hk hc,
    isQuadraticDual_trace_sq_aux⟩

/-- Unconditional `GaloisField` non-vacuity witnesses for all six cases of Theorem `Th1`:
Case `(1)` at $(3, 7, 1, 0)$, Case `(2)` ($2 \le k$) at $(5, 3, 2, 0)$, Case `(3)` at
$(7, 5, 1, 2)$, Case `(4)` ($4 \le e$) at $(7, 5, 1, 3)$, Case `(5)` at $(3, 5, 1, 1)$, and
Case `(6)` ($4 \le e$) at $(3, 7, 1, 1)$. -/
theorem nonvacuity_th1_all_cases :
    (Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ Nat.Prime 7 ∧ (7 : ℕ) ≠ 2 ∧ (3 : ℕ) ≠ 7 ∧ (0 : ℕ) < 1 ∧
        orderOf (3 : ZMod (2 * 7 ^ 1)) = eTot 7 1 ∧ 7 % 3 = 1 ∧
        ∃ (_ : Fintype (@GaloisField 3 ⟨by decide⟩ 6)),
          Fintype.card (@GaloisField 3 ⟨by decide⟩ 6) = 3 ^ eTot 7 1) ∧
      (Nat.Prime 5 ∧ (5 : ℕ) ≠ 2 ∧ Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ (5 : ℕ) ≠ 3 ∧ (2 : ℕ) ≤ 2 ∧
        orderOf (5 : ZMod (2 * 3 ^ 2)) = eTot 3 2 ∧ 3 % 5 ≠ 1 ∧
        ∃ (_ : Fintype (@GaloisField 5 ⟨by decide⟩ 6)),
          Fintype.card (@GaloisField 5 ⟨by decide⟩ 6) = 5 ^ eTot 3 2) ∧
      (Nat.Prime 7 ∧ (7 : ℕ) ≠ 2 ∧ Nat.Prime 5 ∧ (5 : ℕ) ≠ 2 ∧ (7 : ℕ) ≠ 5 ∧ (0 : ℕ) < 1 ∧
        orderOf (7 : ZMod (2 * 5 ^ 1)) = eTot 5 1 ∧ (2 : ZMod 7) ≠ 0 ∧
        (2 : ZMod 7) ^ 2 ≠ (eTot 5 1 : ZMod 7) ^ 2 ∧
        (2 : ZMod 7) ^ 2 ≠ ((5 ^ (1 - 1) : ℕ) : ZMod 7) ^ 2 ∧
        ∃ (_ : Fintype (@GaloisField 7 ⟨by decide⟩ 4)),
          Fintype.card (@GaloisField 7 ⟨by decide⟩ 4) = 7 ^ eTot 5 1) ∧
      (Nat.Prime 7 ∧ (7 : ℕ) ≠ 2 ∧ Nat.Prime 5 ∧ (5 : ℕ) ≠ 2 ∧ (7 : ℕ) ≠ 5 ∧ (0 : ℕ) < 1 ∧
        orderOf (7 : ZMod (2 * 5 ^ 1)) = eTot 5 1 ∧ 4 ≤ eTot 5 1 ∧ (3 : ZMod 7) ≠ 0 ∧
        (3 : ZMod 7) ^ 2 = (eTot 5 1 : ZMod 7) ^ 2 ∧
        (3 : ZMod 7) ^ 2 ≠ ((5 ^ (1 - 1) : ℕ) : ZMod 7) ^ 2 ∧
        ∃ (_ : Fintype (@GaloisField 7 ⟨by decide⟩ 4)),
          Fintype.card (@GaloisField 7 ⟨by decide⟩ 4) = 7 ^ eTot 5 1) ∧
      (Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ Nat.Prime 5 ∧ (5 : ℕ) ≠ 2 ∧ (3 : ℕ) ≠ 5 ∧ (0 : ℕ) < 1 ∧
        orderOf (3 : ZMod (2 * 5 ^ 1)) = eTot 5 1 ∧ (1 : ZMod 3) ≠ 0 ∧
        ((1 : ZMod 3) = (eTot 5 1 : ZMod 3) ∧
          (eTot 5 1 : ZMod 3) = ((5 ^ (1 - 1) : ℕ) : ZMod 3)) ∧
        ∃ (_ : Fintype (@GaloisField 3 ⟨by decide⟩ 4)),
          Fintype.card (@GaloisField 3 ⟨by decide⟩ 4) = 3 ^ eTot 5 1) ∧
      (Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ Nat.Prime 7 ∧ (7 : ℕ) ≠ 2 ∧ (3 : ℕ) ≠ 7 ∧ (0 : ℕ) < 1 ∧
        orderOf (3 : ZMod (2 * 7 ^ 1)) = eTot 7 1 ∧ 4 ≤ eTot 7 1 ∧ (1 : ZMod 3) ≠ 0 ∧
        (1 : ZMod 3) ^ 2 ≠ (eTot 7 1 : ZMod 3) ^ 2 ∧
        (1 : ZMod 3) ^ 2 = ((7 ^ (1 - 1) : ℕ) : ZMod 3) ^ 2 ∧
        ∃ (_ : Fintype (@GaloisField 3 ⟨by decide⟩ 6)),
          Fintype.card (@GaloisField 3 ⟨by decide⟩ 6) = 3 ^ eTot 7 1) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, ord_3_mod_14,
      by decide, by rw [eTot_7_1]; exact @exists_fintype_galoisField 3 6 ⟨by decide⟩ (by decide)⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, ord_5_mod_18,
      by decide, by rw [eTot_3_2]; exact @exists_fintype_galoisField 5 6 ⟨by decide⟩ (by decide)⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, ord_7_mod_10, by decide,
      by rw [eTot_5_1]; decide, by decide,
      by rw [eTot_5_1]; exact @exists_fintype_galoisField 7 4 ⟨by decide⟩ (by decide)⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, ord_7_mod_10,
      by rw [eTot_5_1], by decide, by rw [eTot_5_1]; decide, by decide,
      by rw [eTot_5_1]; exact @exists_fintype_galoisField 7 4 ⟨by decide⟩ (by decide)⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, ord_3_mod_10, by decide,
      ⟨by rw [eTot_5_1]; decide, by rw [eTot_5_1]; decide⟩,
      by rw [eTot_5_1]; exact @exists_fintype_galoisField 3 4 ⟨by decide⟩ (by decide)⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, ord_3_mod_14,
      by rw [eTot_7_1]; decide, by decide, by rw [eTot_7_1]; decide, by decide,
      by rw [eTot_7_1]; exact @exists_fintype_galoisField 3 6 ⟨by decide⟩ (by decide)⟩⟩

/-- Unconditional `GaloisField` non-vacuity witnesses for all four inhabited branches of Theorem
`Th2`: Case `(2)` at $(3, 7, 1)$, Case `(3a)` ($2 \le k$) at $(5, 7, 2)$, Case `(3b)` ($2 \le k$)
at $(5, 3, 2)$, and Case `(4)` ($2 \le k$) at $(3, 5, 2)$, each paired with the quadratic bent
function $f(x) = \mathrm{Tr}_1^e(x^2) \in \mathcal{RF}$ and its quadratic dual $f^*$. -/
theorem nonvacuity_th2_inhabited_cases :
    (orderOf (3 : ZMod (2 * 7 ^ 1)) = eTot 7 1 ∧ 7 % 3 = 1 ∧ 3 % 4 = 3 ∧
        ∃ (_ : Fintype (@GaloisField 3 ⟨by decide⟩ 6)),
          Fintype.card (@GaloisField 3 ⟨by decide⟩ 6) = 3 ^ eTot 7 1 ∧
          ∃ (f fStar : @GaloisField 3 ⟨by decide⟩ 6 → ZMod 3) (ε : ℤ),
            IsRF 3 f fStar ε ∧ IsQuadraticDual 3 fStar) ∧
      (orderOf (5 : ZMod (2 * 7 ^ 2)) = eTot 7 2 ∧ 7 % 5 ≠ 1 ∧ 5 % 4 = 1 ∧
        @case3Eta1 5 7 2 ⟨by decide⟩ = @case3Eta2 5 7 2 ⟨by decide⟩ ∧
        ∃ (_ : Fintype (@GaloisField 5 ⟨by decide⟩ 42)),
          Fintype.card (@GaloisField 5 ⟨by decide⟩ 42) = 5 ^ eTot 7 2 ∧
          ∃ (f fStar : @GaloisField 5 ⟨by decide⟩ 42 → ZMod 5) (ε : ℤ),
            @IsRF 5 ⟨by decide⟩ _ _ _ _ f fStar ε ∧ IsQuadraticDual 5 fStar) ∧
      (orderOf (5 : ZMod (2 * 3 ^ 2)) = eTot 3 2 ∧ 3 % 5 ≠ 1 ∧ 5 % 4 = 1 ∧
        @case3Eta1 5 3 2 ⟨by decide⟩ = -@case3Eta2 5 3 2 ⟨by decide⟩ ∧
        ∃ (_ : Fintype (@GaloisField 5 ⟨by decide⟩ 6)),
          Fintype.card (@GaloisField 5 ⟨by decide⟩ 6) = 5 ^ eTot 3 2 ∧
          ∃ (f fStar : @GaloisField 5 ⟨by decide⟩ 6 → ZMod 5) (ε : ℤ),
            @IsRF 5 ⟨by decide⟩ _ _ _ _ f fStar ε ∧ IsQuadraticDual 5 fStar) ∧
      (orderOf (3 : ZMod (2 * 5 ^ 2)) = eTot 5 2 ∧ 5 % 3 ≠ 1 ∧ 3 % 4 = 3 ∧
        ∃ (_ : Fintype (@GaloisField 3 ⟨by decide⟩ 20)),
          Fintype.card (@GaloisField 3 ⟨by decide⟩ 20) = 3 ^ eTot 5 2 ∧
          ∃ (f fStar : @GaloisField 3 ⟨by decide⟩ 20 → ZMod 3) (ε : ℤ),
            IsRF 3 f fStar ε ∧ IsQuadraticDual 3 fStar) := by
  have h42z : (42 : ZMod 5) = ((7 ^ (2 - 1) : ℕ) : ZMod 5) := by decide
  have h6z : (6 : ZMod 5) = (1 : ZMod 5) := by decide
  have h3p : ((3 ^ (2 - 1) : ℕ) : ZMod 5) = (3 : ZMod 5) := by decide
  have h3ne : (3 : ZMod 5) ≠ 0 := by decide
  have h3ns : ¬ IsSquare (3 : ZMod 5) := by decide
  have hη572 : @case3Eta1 5 7 2 ⟨by decide⟩ = @case3Eta2 5 7 2 ⟨by decide⟩ := by
    rw [case3Eta1_def, case3Eta2_def, eTot_7_2, Nat.cast_ofNat, h42z]
  have hη532 : @case3Eta1 5 3 2 ⟨by decide⟩ = -@case3Eta2 5 3 2 ⟨by decide⟩ := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [case3Eta1_def, case3Eta2_def, eTot_3_2, Nat.cast_ofNat, h6z, h3p, map_one,
      qChar_eq_neg_one h3ne h3ns]
    decide
  refine ⟨⟨ord_3_mod_14, by decide, by decide,
      @exists_galois_bent 3 7 1 6 ⟨by decide⟩ (by decide) (by decide) (by decide) one_pos eTot_7_1
        (by decide)⟩,
    ⟨ord_5_mod_98, by decide, by decide, hη572,
      @exists_galois_bent 5 7 2 42 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
        eTot_7_2 (by decide)⟩,
    ⟨ord_5_mod_18, by decide, by decide, hη532,
      @exists_galois_bent 5 3 2 6 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
        eTot_3_2 (by decide)⟩,
    ⟨ord_3_mod_50, by decide, by decide,
      @exists_galois_bent 3 5 2 20 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
        eTot_5_2 (by decide)⟩⟩

end QuadraticReciprocityAndNonVacuity

end Papers.arxiv_2510_25578
