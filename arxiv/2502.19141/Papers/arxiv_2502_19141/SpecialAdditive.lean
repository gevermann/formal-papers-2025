module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Reis, "Iterating additive polynomials
   over finite fields", arXiv:2502.19141, https://arxiv.org/abs/2502.19141, DOI:
   https://doi.org/10.1017/S0013091525000173. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2502_19141.Basic
public import Papers.arxiv_2502_19141.MainTheoremCore
public import Papers.arxiv_2502_19141.PolynomialOrder

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Special $q$-Linearized Additive Polynomials and Odoni's Formula

This module formalizes Section 4.1 (`\label{thm:special}`) of Reis (arXiv:2502.19141) under
standard Lean axioms, together with Odoni's classical formula for $X^p - X$ over $\mathbb{F}_p$
and counterexamples documenting the scope boundaries `1 ≤ f.natDegree` and `1 ≤ n` in
`\label{thm:special}`.

## Main declarations

* `qLinearizedMap_X_pow_mul`, `polyIterate_qLinearizedMap_X_pow_mul`,
  `splittingDegIter_qLinearizedMap_X_pow_mul`: reduction of $L_{X^r F}$ to $L_F$.
* `separable_qLinearizedMap_of_not_X_dvd`, `splits_qLinearizedMap_extField_iff`,
  `splittingDeg_qLinearizedMap_eq_polyOrder`, `splittingDegIter_qLinearizedMap_eq_polyOrder_pow`:
  splitting degrees of $q$-linearized polynomials via multiplicative polynomial order.
* `not_isExceptionalAdditive_qLinearizedMap`, `splittingDegIter_qLinearizedMap_eq`,
  `limitConstant_qLinearizedMap_eq`, `theorem_special`: repaired Theorem 4.1.
* `X_pow_sub_X_eq_qLinearizedMap`, `splittingDegIter_X_pow_sub_X`,
  `limitConstant_X_pow_sub_X`: Odoni's corollary for $X^p - X$ over $\mathbb{F}_p$.
* `thm_special_counterexample_const`, `thm_special_counterexample_zero`: explicit counterexamples
  at $\deg(f) = 0$ and $n = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2502_19141

open Polynomial

/-! ### 1. General $X^r F$ Reduction -/

section XPowMulReduction

variable {K : Type*} [Field K] [Finite K]

/-- Over a finite field $K$ of cardinality $q = |K|$, multiplying $F$ by $X^r$ raises
$\mathcal{L}_q(F)$ to the $q^r$-th power. -/
theorem qLinearizedMap_X_pow_mul (r : ℕ) (F : K[X]) :
    qLinearizedMap K (Nat.card K) (X ^ r * F) =
      qLinearizedMap K (Nat.card K) F ^ Nat.card K ^ r := by
  have hp : (ringChar K).Prime := CharP.prime_ringChar K
  have _ : Fact (ringChar K).Prime := ⟨hp⟩
  have _ : CharP K (ringChar K) := ringChar.charP K
  have _ : CharP K[X] (ringChar K) :=
    RingHom.charP Polynomial.C Polynomial.C_injective (ringChar K)
  let _ := Fintype.ofFinite K
  obtain ⟨e, _, hcard⟩ := FiniteField.card K (ringChar K)
  rw [← Nat.card_eq_fintype_card] at hcard
  have hpow_char : Nat.card K ^ r = ringChar K ^ ((e : ℕ) * r) := by rw [hcard, ← pow_mul]
  induction F using Polynomial.induction_on' with
  | add p q hpq hqq =>
    rw [mul_add, map_add, map_add, hpq, hqq, hpow_char, add_pow_char_pow]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add,
      qLinearizedMap_C_mul_X_pow, qLinearizedMap_C_mul_X_pow,
      mul_pow, ← C_pow, ← pow_mul, ← pow_add, add_comm i r]
    congr 2
    rw [Nat.card_eq_fintype_card]
    exact (FiniteField.pow_card_pow r a).symm

/-- Iterating $\mathcal{L}_{|K|}(X^r F)$ $n$ times equals the $|K|^{rn}$-th power of the $n$-th
iterate of $\mathcal{L}_{|K|}(F)$. -/
theorem polyIterate_qLinearizedMap_X_pow_mul (r : ℕ) (F : K[X]) (n : ℕ) :
    (qLinearizedMap K (Nat.card K) (X ^ r * F)).polyIterate n =
      (qLinearizedMap K (Nat.card K) F).polyIterate n ^ Nat.card K ^ (r * n) := by
  rw [polyIterate_qLinearizedMap, mul_pow, ← pow_mul, qLinearizedMap_X_pow_mul,
    ← polyIterate_qLinearizedMap]

private lemma splittingDeg_pow_eq (P : K[X]) {m : ℕ} (hm : 0 < m) :
    splittingDeg K (P ^ m) = splittingDeg K P := by
  rw [splittingDeg_def, splittingDeg_def]
  congr 1; ext s
  refine and_congr_right fun _ ↦ ?_
  rw [Polynomial.map_pow]
  constructor
  · intro hsp
    rcases eq_or_ne P 0 with rfl | hP0
    · rw [Polynomial.map_zero, zero_pow hm.ne'] at hsp
      simpa only [Polynomial.map_zero] using hsp
    · exact hsp.of_dvd (pow_ne_zero m (map_ne_zero hP0)) (dvd_pow_self _ hm.ne')
  · exact fun hsp ↦ hsp.pow m

/-- Multiplying $F$ by $X^r$ does not change the iterated splitting degrees of
$\mathcal{L}_{|K|}(F)$. -/
theorem splittingDegIter_qLinearizedMap_X_pow_mul (r : ℕ) (F : K[X]) (n : ℕ) :
    splittingDegIter K (qLinearizedMap K (Nat.card K) (X ^ r * F)) n =
      splittingDegIter K (qLinearizedMap K (Nat.card K) F) n := by
  rw [splittingDegIter_def, splittingDegIter_def, polyIterate_qLinearizedMap_X_pow_mul]
  exact splittingDeg_pow_eq _ (pow_pos Finite.card_pos (r * n))

end XPowMulReduction

/-! ### 2. Separable $q$-Linearized Splitting and Polynomial Order -/

section LinearizedSplittingAndOrder

variable {K : Type*} [Field K] [Finite K]

/-- If $X \nmid g$, then $\mathcal{L}_{|K|}(g)$ is separable. -/
theorem separable_qLinearizedMap_of_not_X_dvd {g : K[X]} (hX : ¬ X ∣ g) :
    (qLinearizedMap K (Nat.card K) g).Separable := by
  have hA : IsAdditivePoly K (qLinearizedMap K (Nat.card K) g) :=
    IsAdditivePoly.of_isQLinearized_natCard (isQLinearized_qLinearizedMap _ _)
  rw [hA.separable_iff_coeff_one_ne_zero]
  have hc1 : (qLinearizedMap K (Nat.card K) g).coeff 1 = g.coeff 0 := by
    simpa only [pow_zero] using coeff_qLinearizedMap_pow Finite.one_lt_card g 0
  rw [hc1]
  exact mt X_dvd_iff.mpr hX

/-- For $g$ with $X \nmid g$ and $s \ge 1$, $\mathcal{L}_{|K|}(g)$ splits over `extField K s` if
and only if $g \mid X^s - 1$. -/
theorem splits_qLinearizedMap_extField_iff {g : K[X]} (hX : ¬ X ∣ g) {s : ℕ} (hs : 1 ≤ s) :
    ((qLinearizedMap K (Nat.card K) g).map (algebraMap K (extField K s))).Splits ↔
      g ∣ X ^ s - 1 := by
  have hA : IsAdditivePoly K (qLinearizedMap K (Nat.card K) g) :=
    IsAdditivePoly.of_isQLinearized_natCard (isQLinearized_qLinearizedMap _ _)
  have hsep := separable_qLinearizedMap_of_not_X_dvd hX
  have hS : frobeniusDiffPoly K s 0 = qLinearizedMap K (Nat.card K) (X ^ s - 1) := by
    simpa only [add_zero, pow_zero] using frobeniusDiffPoly_eq_qLinearizedMap (K := K) s 0
  constructor
  · intro hsp
    have hdvd := separable_additive_dvd_frobeniusDiffPoly_zero hA hsep hs hsp
    rwa [hS, qLinearizedMap_dvd_iff] at hdvd
  · intro hdvd
    rw [← qLinearizedMap_dvd_iff (F := K), ← hS] at hdvd
    have hmem : ∃ r : ℕ, qLinearizedMap K (Nat.card K) g ∣ frobeniusDiffPoly K s r := ⟨0, hdvd⟩
    exact ((splits_extField_tfae_frobeniusDiffPoly hA hsep.ne_zero hs).out 2 1).mp hmem

/-- For $g$ with $X \nmid g$, the splitting degree of $\mathcal{L}_{|K|}(g)$ equals
`polyOrder g`. -/
theorem splittingDeg_qLinearizedMap_eq_polyOrder {g : K[X]} (hX : ¬ X ∣ g) :
    splittingDeg K (qLinearizedMap K (Nat.card K) g) = polyOrder g := by
  rw [splittingDeg_def, polyOrder_def]
  congr 1; ext s
  exact and_congr_right fun hs ↦ splits_qLinearizedMap_extField_iff hX hs

/-- For $f$ with $X \nmid f$ and any $n \ge 0$, the splitting degree of the $n$-th iterate of
$\mathcal{L}_{|K|}(f)$ equals `polyOrder (f ^ n)`. -/
theorem splittingDegIter_qLinearizedMap_eq_polyOrder_pow {f : K[X]} (hX : ¬ X ∣ f) (n : ℕ) :
    splittingDegIter K (qLinearizedMap K (Nat.card K) f) n = polyOrder (f ^ n) := by
  have hXn : ¬ X ∣ f ^ n := fun hd ↦ hX (Polynomial.prime_X.dvd_of_dvd_pow hd)
  rw [splittingDegIter_def, polyIterate_qLinearizedMap,
    splittingDeg_qLinearizedMap_eq_polyOrder hXn]

end LinearizedSplittingAndOrder

/-! ### 3. Special Case Formula and Limit Constant -/

section SpecialTheorem

open Filter
open scoped Topology

variable {K : Type*} [Field K] [Finite K]

/-- If $\deg(f) \ge 1$ and $X \nmid f$, then $\mathcal{L}_{|K|}(f)$ is not exceptional additive. -/
theorem not_isExceptionalAdditive_qLinearizedMap {f : K[X]}
    (hf : 1 ≤ f.natDegree) (hX : ¬ X ∣ f) :
    ¬ IsExceptionalAdditive K (qLinearizedMap K (Nat.card K) f) := by
  rintro ⟨a, h, hAeq⟩
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hc1 : (qLinearizedMap K (Nat.card K) f).coeff 1 ≠ 0 := by
    have hc := coeff_qLinearizedMap_pow hq f 0
    rw [pow_zero] at hc
    rw [hc]
    exact mt X_dvd_iff.mpr hX
  have ha0 : a ≠ 0 := fun ha ↦ by
    rw [ha, C_0, zero_mul] at hAeq
    simp [hAeq] at hc1
  have hdeg_A : (qLinearizedMap K (Nat.card K) f).natDegree = Nat.card K ^ f.natDegree :=
    natDegree_qLinearizedMap hq hf0
  have hdeg_mon : (C a * X ^ (ringChar K ^ h) : K[X]).natDegree = ringChar K ^ h := by
    rw [natDegree_C_mul_X_pow _ _ ha0]
  have hdeg_eq : Nat.card K ^ f.natDegree = ringChar K ^ h := by
    rw [← hdeg_A, hAeq, hdeg_mon]
  have hgt1 : 1 < ringChar K ^ h := by
    rw [← hdeg_eq]
    exact lt_of_lt_of_le hq (Nat.le_self_pow (Nat.ne_of_gt hf) _)
  have hc0 : (C a * X ^ (ringChar K ^ h) : K[X]).coeff 1 = 0 := by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hgt1.ne), mul_zero]
  exact hc1 (hAeq ▸ hc0)

/-- For $\deg(f) \ge 1$, $X \nmid f$, and $n \ge 1$, the splitting degree of the $n$-th iterate of
$\mathcal{L}_{|K|}(f)$ is
$\mathrm{ord}(f_0) \cdot \mathrm{ringChar}(K)^{\lceil \log_p(n e) \rceil}$. -/
theorem splittingDegIter_qLinearizedMap_eq {f : K[X]}
    (hf : 1 ≤ f.natDegree) (hX : ¬ X ∣ f) {n : ℕ} (hn : 1 ≤ n) :
    splittingDegIter K (qLinearizedMap K (Nat.card K) f) n =
      polyOrder (squarefreePart f) *
        ringChar K ^ Nat.ceil (Real.logb (ringChar K) (n * maxFactorMult f)) := by
  rw [splittingDegIter_qLinearizedMap_eq_polyOrder_pow hX n,
    polyOrder_pow_eq_mul_char_pow hf hX hn]

/-- For $\deg(f) \ge 1$ and $X \nmid f$, the limit constant of $\mathcal{L}_{|K|}(f)$ equals
$\mathrm{ord}(f_0) \cdot e$. -/
theorem limitConstant_qLinearizedMap_eq {f : K[X]}
    (hf : 1 ≤ f.natDegree) (hX : ¬ X ∣ f) :
    limitConstant K (qLinearizedMap K (Nat.card K) f) =
      (polyOrder (squarefreePart f) * maxFactorMult f : ℝ) := by
  set A := qLinearizedMap K (Nat.card K) f
  set p := ringChar K
  set E := polyOrder (squarefreePart f)
  set e := maxFactorMult f
  set k₀ := Nat.ceil (Real.logb p e)
  have hA : IsAdditivePoly K A :=
    IsAdditivePoly.of_isQLinearized_natCard (isQLinearized_qLinearizedMap _ _)
  have hne : ¬ IsExceptionalAdditive K A := not_isExceptionalAdditive_qLinearizedMap hf hX
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hp : p.Prime := CharP.prime_ringChar K
  have he_pos : 0 < e := maxFactorMult_pos hf0
  have hE_pos : 0 < E := polyOrder_pos (not_X_dvd_squarefreePart hX)
  have hs1 : splittingDegIter K A 1 = E * p ^ k₀ := by
    simpa only [Nat.cast_one, one_mul] using splittingDegIter_qLinearizedMap_eq hf hX le_rfl
  have hceil_eq : ∀ {j i : ℕ}, 1 ≤ j →
      splittingDegIter K A j = splittingDegIter K A 1 * p ^ i →
      Nat.ceil (Real.logb p ((j * e : ℕ) : ℝ)) = k₀ + i := by
    intro j i hj heq
    rw [splittingDegIter_qLinearizedMap_eq hf hX hj, hs1, mul_assoc, ← pow_add] at heq
    have hpow := Nat.eq_of_mul_eq_mul_left hE_pos heq
    simpa only [Nat.cast_mul] using Nat.pow_right_injective hp.one_lt hpow
  have hmul_le_of_mem : ∀ {j i : ℕ}, 1 ≤ j →
      splittingDegIter K A j = splittingDegIter K A 1 * p ^ i →
      j * e ≤ p ^ (k₀ + i) := by
    intro j i hj heq
    have hspec := (ceil_logb_spec hp.one_lt (Nat.mul_pos hj he_pos)).1
    rwa [hceil_eq hj heq] at hspec
  have h_le : ∀ i : ℕ, plateauMax K A i * e ≤ p ^ (k₀ + i) := fun i ↦
    hmul_le_of_mem (plateauMax_pos hA hne i) (splittingDegIter_plateauMax hA hne i)
  have h_lt : ∀ i : ℕ, p ^ (k₀ + i) < (plateauMax K A i + 1) * e := by
    intro i
    set s := plateauMax K A i
    have hs_pos : 1 ≤ s := plateauMax_pos hA hne i
    have hs_ceil := hceil_eq hs_pos (splittingDegIter_plateauMax hA hne i)
    by_contra! hle
    have hp_real : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have h_ceil_le : Nat.ceil (Real.logb p (((s + 1) * e : ℕ) : ℝ)) ≤ k₀ + i := by
      refine Nat.ceil_le.mpr ((Real.logb_le_iff_le_rpow hp_real (by positivity)).mpr ?_)
      rw [Real.rpow_natCast]
      exact_mod_cast hle
    have h_le_ceil : k₀ + i ≤ Nat.ceil (Real.logb p (((s + 1) * e : ℕ) : ℝ)) := by
      rcases Nat.eq_zero_or_pos (k₀ + i) with h0 | hpos
      · exact h0 ▸ Nat.zero_le _
      · have hj_lt : k₀ + i - 1 < k₀ + i := Nat.sub_lt hpos Nat.one_pos
        have h1 := (ceil_logb_spec hp.one_lt (Nat.mul_pos hs_pos he_pos)).2 (k₀ + i - 1)
          (hs_ceil ▸ hj_lt)
        have h2 := (ceil_logb_spec hp.one_lt (Nat.mul_pos (Nat.succ_pos s) he_pos)).1
        have h3 : p ^ (k₀ + i - 1) < p ^ Nat.ceil (Real.logb p (((s + 1) * e : ℕ) : ℝ)) :=
          lt_of_lt_of_le (lt_of_lt_of_le h1 (Nat.mul_le_mul_right e (Nat.le_succ s))) h2
        have h4 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp h3
        omega
    have hs1_eq : splittingDegIter K A (s + 1) = splittingDegIter K A 1 * p ^ i := by
      rw [splittingDegIter_qLinearizedMap_eq hf hX (Nat.succ_pos s), hs1, mul_assoc, ← pow_add]
      congr 2
      have hceil_eq' : Nat.ceil (Real.logb p (((s + 1) * e : ℕ) : ℝ)) = k₀ + i :=
        le_antisymm h_ceil_le h_le_ceil
      simpa only [Nat.cast_mul] using hceil_eq'
    have hbdd : BddAbove
        {j : ℕ | 0 < j ∧ splittingDegIter K A j = splittingDegIter K A 1 * p ^ i} :=
      ⟨p ^ (k₀ + i), fun j ⟨hj_pos, hj_eq⟩ ↦
        (Nat.le_mul_of_pos_right j he_pos).trans (hmul_le_of_mem hj_pos hj_eq)⟩
    have hsup := le_csSup hbdd ⟨Nat.succ_pos s, hs1_eq⟩
    rw [← plateauMax_def] at hsup
    omega
  have hs_real_pos : ∀ i : ℕ, (0 : ℝ) < plateauMax K A i :=
    fun i ↦ Nat.cast_pos.mpr (plateauMax_pos hA hne i)
  have hratio_eq : ∀ i : ℕ,
      splittingRatio K A (plateauMax K A i) = (E : ℝ) * (p : ℝ) ^ (k₀ + i) / plateauMax K A i :=
    fun i ↦ by
      rw [splittingRatio_def, splittingDegIter_plateauMax hA hne i, hs1, mul_assoc, ← pow_add]
      push_cast; rfl
  have h_lo : ∀ i : ℕ, (E * e : ℝ) ≤ splittingRatio K A (plateauMax K A i) := fun i ↦ by
    rw [hratio_eq i, le_div_iff₀ (hs_real_pos i)]
    have hmul : E * (plateauMax K A i * e) ≤ E * p ^ (k₀ + i) :=
      Nat.mul_le_mul_left E (h_le i)
    have hmul_r : (E : ℝ) * ((plateauMax K A i : ℝ) * e) ≤ (E : ℝ) * (p : ℝ) ^ (k₀ + i) := by
      exact_mod_cast hmul
    linarith
  have h_hi : ∀ i : ℕ,
      splittingRatio K A (plateauMax K A i) ≤ (E * e : ℝ) * (1 + 1 / (plateauMax K A i : ℝ)) :=
    fun i ↦ by
      rw [hratio_eq i]
      have hlt_r : (p : ℝ) ^ (k₀ + i) ≤ ((plateauMax K A i : ℝ) + 1) * e := by
        exact_mod_cast (h_lt i).le
      have hmul_r : (E : ℝ) * (p : ℝ) ^ (k₀ + i) ≤ (E : ℝ) * (((plateauMax K A i : ℝ) + 1) * e) :=
        mul_le_mul_of_nonneg_left hlt_r (Nat.cast_nonneg E)
      have hdiv := div_le_div_of_nonneg_right hmul_r (hs_real_pos i).le
      refine hdiv.trans_eq ?_
      field_simp [(hs_real_pos i).ne']
  have hs_atTop : Tendsto (plateauMax K A) atTop atTop :=
    (plateauMax_strictMono hA hne).tendsto_atTop
  have h_inv : Tendsto (fun i ↦ (1 : ℝ) / (plateauMax K A i : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs_atTop)
  have h_hi_tend : Tendsto (fun i ↦ (E * e : ℝ) * (1 + 1 / (plateauMax K A i : ℝ)))
      atTop (nhds (E * e : ℝ)) := by
    simpa only [add_zero, mul_one] using
      (tendsto_const_nhds (x := (E * e : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add h_inv)
  have h_tend_Ee :
      Tendsto (fun i ↦ splittingRatio K A (plateauMax K A i)) atTop (nhds (E * e : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_hi_tend h_lo h_hi
  exact tendsto_nhds_unique (tendsto_splittingRatio_plateauMax hA hne) h_tend_Ee

/-- Bundled special-case theorem for $\mathcal{L}_{|K|}(f)$ with $\deg(f) \ge 1$ and
$X \nmid f$: non-exceptionality, the explicit splitting-degree formula for $n \ge 1$, and
the limit constant formula $c_A = E e$. -/
theorem theorem_special {f : K[X]} (hf : 1 ≤ f.natDegree) (hX : ¬ X ∣ f) :
    ¬ IsExceptionalAdditive K (qLinearizedMap K (Nat.card K) f) ∧
      (∀ n : ℕ, 1 ≤ n →
        splittingDegIter K (qLinearizedMap K (Nat.card K) f) n =
          polyOrder (squarefreePart f) *
            ringChar K ^ Nat.ceil (Real.logb (ringChar K) (n * maxFactorMult f))) ∧
      limitConstant K (qLinearizedMap K (Nat.card K) f) =
        (polyOrder (squarefreePart f) * maxFactorMult f : ℝ) :=
  ⟨not_isExceptionalAdditive_qLinearizedMap hf hX,
    fun _ hn ↦ splittingDegIter_qLinearizedMap_eq hf hX hn,
    limitConstant_qLinearizedMap_eq hf hX⟩

end SpecialTheorem

/-! ### 4. Odoni's Formula for $X^p - X$ over $\mathbb{F}_p$ -/

section OdoniCorollary

private lemma X_sub_one_props (p : ℕ) [Fact p.Prime] :
    1 ≤ (X - 1 : (ZMod p)[X]).natDegree ∧
      ¬ X ∣ (X - 1 : (ZMod p)[X]) ∧
      polyOrder (squarefreePart (X - 1 : (ZMod p)[X])) = 1 ∧
      maxFactorMult (X - 1 : (ZMod p)[X]) = 1 := by
  have hdeg : 1 ≤ (X - 1 : (ZMod p)[X]).natDegree := by
    rw [← C_1, natDegree_X_sub_C]
  have hX : ¬ X ∣ (X - 1 : (ZMod p)[X]) := by
    rw [X_dvd_iff, ← C_1, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_eq_zero]
    exact one_ne_zero
  have hirr : Irreducible (X - 1 : (ZMod p)[X]) := by
    rw [← C_1]; exact Polynomial.irreducible_X_sub_C (1 : ZMod p)
  have hsq : Squarefree (X - 1 : (ZMod p)[X]) := hirr.squarefree
  have hE : polyOrder (squarefreePart (X - 1 : (ZMod p)[X])) = 1 := by
    rw [polyOrder_eq_of_associated (associated_squarefreePart_of_squarefree hsq)]
    have hpos : 0 < polyOrder (X - 1 : (ZMod p)[X]) := polyOrder_pos hX
    have hle : polyOrder (X - 1 : (ZMod p)[X]) ≤ 1 := by
      rw [polyOrder_def]
      exact Nat.sInf_le ⟨Nat.one_pos, by rw [pow_one]⟩
    omega
  exact ⟨hdeg, hX, hE, maxFactorMult_eq_one_of_squarefree hsq⟩

/-- Over $\mathbb{F}_p$, $X^p - X$ equals $\mathcal{L}_p(X - 1)$. -/
theorem X_pow_sub_X_eq_qLinearizedMap (p : ℕ) [Fact p.Prime] :
    (X ^ p - X : (ZMod p)[X]) =
      qLinearizedMap (ZMod p) (Nat.card (ZMod p)) (X - 1) := by
  rw [map_sub, qLinearizedMap_X, qLinearizedMap_one, Nat.card_zmod]

/-- Odoni's formula: over $\mathbb{F}_p$, for all $n \ge 1$, the splitting degree of the $n$-th
iterate of $X^p - X$ equals $p^{\lceil \log_p n \rceil}$. -/
theorem splittingDegIter_X_pow_sub_X (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    splittingDegIter (ZMod p) (X ^ p - X) n = p ^ Nat.ceil (Real.logb p n) := by
  obtain ⟨hdeg, hX, hE, he⟩ := X_sub_one_props p
  rw [X_pow_sub_X_eq_qLinearizedMap, splittingDegIter_qLinearizedMap_eq hdeg hX hn,
    hE, he, ZMod.ringChar_zmod_n]
  simp

/-- Over $\mathbb{F}_p$, the limit constant of $X^p - X$ equals $1$. -/
theorem limitConstant_X_pow_sub_X (p : ℕ) [Fact p.Prime] :
    limitConstant (ZMod p) (X ^ p - X) = 1 := by
  obtain ⟨hdeg, hX, hE, he⟩ := X_sub_one_props p
  rw [X_pow_sub_X_eq_qLinearizedMap, limitConstant_qLinearizedMap_eq hdeg hX, hE, he]
  norm_num

end OdoniCorollary

/-! ### 5. Counterexamples to Unconstrained Formulations -/

section Counterexamples

/-- Counterexample when $\deg(f) = 0$: over $\mathbb{F}_2$ with $f = 1$, we have $X \nmid f$,
$\mathcal{L}_2(f) = X$ is exceptional additive, $s_A(2) = 1$, yet the special formula gives $2$. -/
theorem thm_special_counterexample_const :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : (ZMod 2)[X] := 1
    let A := qLinearizedMap (ZMod 2) (Nat.card (ZMod 2)) f
    ¬ X ∣ f ∧ IsExceptionalAdditive (ZMod 2) A ∧
      splittingDegIter (ZMod 2) A 2 = 1 ∧
      polyOrder (squarefreePart f) *
        ringChar (ZMod 2) ^ Nat.ceil (Real.logb (ringChar (ZMod 2)) (2 * maxFactorMult f)) = 2 ∧
      splittingDegIter (ZMod 2) A 2 ≠
        polyOrder (squarefreePart f) *
          ringChar (ZMod 2) ^ Nat.ceil (Real.logb (ringChar (ZMod 2)) (2 * maxFactorMult f)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  have hX : ¬ X ∣ (1 : (ZMod 2)[X]) := Polynomial.prime_X.not_dvd_one
  have hExc : IsExceptionalAdditive (ZMod 2) (qLinearizedMap (ZMod 2) (Nat.card (ZMod 2)) 1) :=
    ⟨1, 0, by rw [qLinearizedMap_one, C_1, one_mul, pow_zero, pow_one]⟩
  have hs2 : splittingDegIter (ZMod 2) (qLinearizedMap (ZMod 2) (Nat.card (ZMod 2)) 1) 2 = 1 := by
    rw [splittingDegIter_qLinearizedMap_eq_polyOrder_pow hX 2, one_pow]
    have hpos : 0 < polyOrder (1 : (ZMod 2)[X]) := polyOrder_pos hX
    have hle : polyOrder (1 : (ZMod 2)[X]) ≤ 1 := by
      rw [polyOrder_def]
      exact Nat.sInf_le ⟨Nat.one_pos, one_dvd _⟩
    omega
  have hsq : Squarefree (1 : (ZMod 2)[X]) := squarefree_one
  have hE : polyOrder (squarefreePart (1 : (ZMod 2)[X])) = 1 := by
    rw [polyOrder_eq_of_associated (associated_squarefreePart_of_squarefree hsq)]
    have hpos : 0 < polyOrder (1 : (ZMod 2)[X]) := polyOrder_pos hX
    have hle : polyOrder (1 : (ZMod 2)[X]) ≤ 1 := by
      rw [polyOrder_def]
      exact Nat.sInf_le ⟨Nat.one_pos, one_dvd _⟩
    omega
  have he : maxFactorMult (1 : (ZMod 2)[X]) = 1 := maxFactorMult_eq_one_of_squarefree hsq
  have hrhs : polyOrder (squarefreePart (1 : (ZMod 2)[X])) *
      ringChar (ZMod 2) ^
        Nat.ceil (Real.logb (ringChar (ZMod 2)) (2 * maxFactorMult (1 : (ZMod 2)[X]))) = 2 := by
    rw [hE, he, ZMod.ringChar_zmod_n, Nat.cast_one, mul_one]
    have hceil : Nat.ceil (Real.logb ((2 : ℕ) : ℝ) 2) = 1 := by simp
    rw [hceil, pow_one, one_mul]
  exact ⟨hX, hExc, hs2, hrhs, by rw [hs2, hrhs]; decide⟩

/-- Counterexample at $n = 0$: over $\mathbb{F}_2$ with $f = X^2 + X + 1$, we have $X \nmid f$,
$\deg(f) \ge 1$, $s_A(0) = 1$, and $\mathrm{ord}(f_0) = 3$, so no exponent $k \in \mathbb{Z}$
gives $\mathrm{ord}(f_0) \cdot 2^k = s_A(0)$. -/
theorem thm_special_counterexample_zero :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : (ZMod 2)[X] := X ^ 2 + X + 1
    let A := qLinearizedMap (ZMod 2) (Nat.card (ZMod 2)) f
    ¬ X ∣ f ∧ 1 ≤ f.natDegree ∧
      splittingDegIter (ZMod 2) A 0 = 1 ∧
      polyOrder (squarefreePart f) = 3 ∧
      splittingDegIter (ZMod 2) A 0 ≠
        polyOrder (squarefreePart f) *
          ringChar (ZMod 2) ^ Nat.ceil (Real.logb (ringChar (ZMod 2)) (0 * maxFactorMult f)) ∧
      ∀ k : ℤ, (polyOrder (squarefreePart f) : ℝ) * (ringChar (ZMod 2) : ℝ) ^ k ≠
        (splittingDegIter (ZMod 2) A 0 : ℝ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  set f : (ZMod 2)[X] := X ^ 2 + X + 1
  have hdeg : f.natDegree = 2 := by
    have hlt : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ 2 : (ZMod 2)[X]).natDegree := by
      have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
        (natDegree_add_le X 1).trans (by simp)
      rw [natDegree_X_pow]
      omega
    rw [show f = X ^ 2 + (X + 1) from add_assoc _ _ _,
      natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hX : ¬ X ∣ f := by
    rw [X_dvd_iff]
    dsimp only [f]
    rw [← C_1, coeff_add, coeff_add, coeff_X_pow, coeff_X_zero, coeff_C_zero]
    decide
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hs0 :
      splittingDegIter (ZMod 2) (qLinearizedMap (ZMod 2) (Nat.card (ZMod 2)) f) 0 = 1 :=
    splittingDegIter_zero (ZMod 2) _
  have hno_root : ∀ r : ZMod 2, f.eval r ≠ 0 := by
    intro r
    dsimp only [f]
    rw [eval_add, eval_add, eval_pow, eval_X, ← C_1, eval_C]
    fin_cases r <;> decide
  have hirr : Irreducible f := by
    rw [irreducible_iff]
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
    by_contra! hnu
    have hp0 : p ≠ 0 := fun h ↦ hf0 (by simp [hpq, h])
    have hq0 : q ≠ 0 := fun h ↦ hf0 (by simp [hpq, h])
    have hp_deg : 1 ≤ p.natDegree := by
      by_contra h0
      have hp1 : p.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hp1
      exact hnu.1 (isUnit_C.mpr (Ne.isUnit (fun hc ↦ hp0 (by simp [hc]))))
    have hq_deg : 1 ≤ q.natDegree := by
      by_contra h0
      have hq1 : q.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hq1
      exact hnu.2 (isUnit_C.mpr (Ne.isUnit (fun hc ↦ hq0 (by simp [hc]))))
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    have hp_one : p.natDegree = 1 := by omega
    have hp_eq : p = C (p.coeff 1) * X + C (p.coeff 0) :=
      eq_X_add_C_of_natDegree_le_one hp_one.le
    have hlc : p.coeff 1 ≠ 0 := by
      have := leadingCoeff_ne_zero.mpr hp0
      rwa [leadingCoeff, hp_one] at this
    let r : ZMod 2 := -(p.coeff 0) * (p.coeff 1)⁻¹
    have hpr : p.eval r = 0 := by
      conv_lhs => rw [hp_eq]
      rw [eval_add, eval_mul, eval_C, eval_C, eval_X]
      dsimp only [r]
      rw [mul_left_comm, mul_inv_cancel₀ hlc, mul_one, neg_add_cancel]
    exact hno_root r (by rw [hpq, eval_mul, hpr, zero_mul])
  have hE : polyOrder (squarefreePart f) = 3 := by
    rw [polyOrder_eq_of_associated (associated_squarefreePart_of_squarefree hirr.squarefree)]
    have hpos : 0 < polyOrder f := polyOrder_pos hX
    have hle : polyOrder f ≤ 3 := by
      rw [polyOrder_def]
      exact Nat.sInf_le ⟨by decide, ⟨X - 1, by dsimp only [f]; ring⟩⟩
    have hdvd : f ∣ X ^ polyOrder f - 1 := dvd_X_pow_polyOrder_sub_one hX
    have hne1 : polyOrder f ≠ 1 := by
      intro h1
      rw [h1, pow_one] at hdvd
      have h1deg : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by rw [← C_1, natDegree_X_sub_C]
      have hne0 : (X - 1 : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by
        rw [h0, natDegree_zero] at h1deg; omega
      have hle_deg := natDegree_le_of_dvd hdvd hne0
      rw [hdeg, h1deg] at hle_deg
      omega
    have hne2 : polyOrder f ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      have hsub : f - (X ^ 2 - 1 : (ZMod 2)[X]) = X := by
        have h2zero : (2 : (ZMod 2)[X]) = 0 := by
          rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, C_0]
        calc
          f - (X ^ 2 - 1) = X + 2 := by dsimp only [f]; ring
          _ = X := by rw [h2zero, add_zero]
      have hdvdX : f ∣ X := hsub ▸ dvd_sub (dvd_refl f) hdvd
      have hle_deg := natDegree_le_of_dvd hdvdX X_ne_zero
      rw [hdeg, natDegree_X] at hle_deg
      omega
    omega
  refine ⟨hX, by omega, hs0, hE, ?_, ?_⟩
  · rw [hs0, hE]
    omega
  · intro k hk
    rw [hs0, hE, ZMod.ringChar_zmod_n] at hk
    push_cast at hk
    rcases le_or_gt 0 k with hk0 | hk0
    · set m : ℕ := k.toNat
      have hm : (m : ℤ) = k := Int.toNat_of_nonneg hk0
      rw [← hm, zpow_natCast] at hk
      have hnat : 3 * 2 ^ m = 1 := by exact_mod_cast hk
      omega
    · set m : ℕ := (-k).toNat
      have hm0 : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hm : -(m : ℤ) = k := by omega
      have hm_ne : m ≠ 0 := by omega
      rw [← hm, zpow_neg, zpow_natCast] at hk
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hmul := congrArg (· * (2 : ℝ) ^ m) hk
      rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at hmul
      have hnat : 3 = 2 ^ m := by exact_mod_cast hmul
      have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 hm_ne
      rw [← hnat] at hdvd
      exact absurd hdvd (by decide)

end Counterexamples

end Papers.arxiv_2502_19141
