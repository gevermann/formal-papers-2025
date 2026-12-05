module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766, https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import Papers.arxiv_2506_23766.FunakuraOrder
public import Papers.arxiv_2506_23766.IntegralBasisMod2
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.Global.Orders.Basic

import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant

/-!
# Funakura's Integral Bases and Discriminants for Pure Quartic Fields

This file proves Funakura's theorem (Theorem 3.1 of `Apr_14.tex`) and its discriminant corollary
(Corollary 3.2 of `Apr_14.tex`) for pure quartic number fields `K_m = ℚ(m^{1/4})` in Funakura
normal form `m = a * b ^ 2 * c ^ 3`, building on `FunakuraOrder` and `IntegralBasisMod2`.

## Main declarations

* `Papers.arxiv_2506_23766.funakuraOrder_eq_maximal`: `funakuraOrder` equals the maximal order.
* `Papers.arxiv_2506_23766.ringOfIntegers_span_funakuraBasis_eq_top`: Theorem 3.1 (the `ℤ`-span
  of `B_*` equals the full ring of integers `𝓞 K_m`).
* `Papers.arxiv_2506_23766.funakuraIntegralBasis`: the `ℤ`-basis of `𝓞 K_m` given by `B_*`.
* `Papers.arxiv_2506_23766.discr_pureQuarticField_of_isFunakuraNormal`: Corollary 3.2
  (`NumberField.discr (PureQuarticField m) = -(2 ^ discTwoExp t) * a ^ 3 * b ^ 2 * c ^ 3`).

## Source correspondence

* Theorem 3.1 (`IB funakura`) and Corollary 3.2 (`funakura corollary`) of `Apr_14.tex`
  (`arXiv:2506.23766`).

All results are proved under standard Lean axioms.
-/

public section

open Polynomial NumberField
open scoped Matrix

namespace Papers.arxiv_2506_23766

/-! ### 1. Ruling out odd primes `p` -/

private lemma odd_prime_dvd_of_dvd_left {p a b c w1 w2 w3 : ℤ} (hpZ : Prime p)
    (hsa : Squarefree a) (hpa : p ∣ a) (hpb : ¬ p ∣ b) (hpc : ¬ p ∣ c)
    (hc2' : p ^ 2 ∣ a * c * (w1 ^ 2 + 2 * b * w2 * w3))
    (hc0'' : p ^ 4 ∣ a * c * (a * c * w1 ^ 4 - 4 * a * b * c * w1 ^ 2 * w2 * w3 -
      a ^ 2 * b ^ 2 * w3 ^ 4 + 2 * a * b ^ 2 * c * w2 ^ 2 * w3 ^ 2 - b ^ 2 * c ^ 2 * w2 ^ 4)) :
    p ∣ w1 ∧ p ∣ w2 ∧ p ∣ w3 := by
  have hp0 : p ≠ 0 := hpZ.ne_zero
  obtain ⟨a1, rfl⟩ := hpa
  have hpa1 : ¬ p ∣ a1 := fun ⟨t, ht⟩ ↦
    hpZ.not_isUnit (hsa p ⟨t, by rw [ht]; ring⟩)
  have hcop_ac : IsCoprime p (a1 * c) :=
    (hpZ.coprime_iff_not_dvd.mpr hpa1).mul_right (hpZ.coprime_iff_not_dvd.mpr hpc)
  have h1 : p ∣ w1 ^ 2 + 2 * b * w2 * w3 := hcop_ac.dvd_of_dvd_mul_left <| by
    obtain ⟨k, hk⟩ := hc2'; exact ⟨k, mul_left_cancel₀ hp0 (by linear_combination hk)⟩
  have h3 : p ^ 3 ∣ (p * a1 * c * w1 ^ 4 - 4 * (p * a1) * b * c * w1 ^ 2 * w2 * w3 -
      (p * a1) ^ 2 * b ^ 2 * w3 ^ 4 + 2 * (p * a1) * b ^ 2 * c * w2 ^ 2 * w3 ^ 2 -
      b ^ 2 * c ^ 2 * w2 ^ 4) := hcop_ac.pow_left.dvd_of_dvd_mul_left <| by
    obtain ⟨k, hk⟩ := hc0''; exact ⟨k, mul_left_cancel₀ hp0 (by linear_combination hk)⟩
  have hw2 : p ∣ w2 := by
    obtain ⟨k, hk⟩ := h3
    have hdiv1 : p ∣ b ^ 2 * c ^ 2 * w2 ^ 4 :=
      ⟨a1 * c * w1 ^ 4 - 4 * a1 * b * c * w1 ^ 2 * w2 * w3 - p * a1 ^ 2 * b ^ 2 * w3 ^ 4 +
        2 * a1 * b ^ 2 * c * w2 ^ 2 * w3 ^ 2 - p ^ 2 * k, by linear_combination -hk⟩
    have hcop_bc : IsCoprime p (b ^ 2 * c ^ 2) :=
      ((hpZ.coprime_iff_not_dvd.mpr hpb).pow_right).mul_right
        ((hpZ.coprime_iff_not_dvd.mpr hpc).pow_right)
    exact hpZ.dvd_of_dvd_pow (hcop_bc.dvd_of_dvd_mul_left hdiv1)
  have hw1 : p ∣ w1 := by
    obtain ⟨u2, rfl⟩ := hw2; obtain ⟨k, hk⟩ := h1
    exact hpZ.dvd_of_dvd_pow (n := 2) ⟨k - 2 * b * u2 * w3, by linear_combination hk⟩
  have hw3 : p ∣ w3 := by
    obtain ⟨u1, rfl⟩ := hw1; obtain ⟨u2, rfl⟩ := hw2; obtain ⟨k, hk⟩ := h3
    have hdiv3 : p ^ 3 ∣ p ^ 2 * (a1 ^ 2 * b ^ 2 * w3 ^ 4) :=
      ⟨p ^ 2 * a1 * c * u1 ^ 4 - 4 * p * a1 * b * c * u1 ^ 2 * u2 * w3 +
        2 * a1 * b ^ 2 * c * u2 ^ 2 * w3 ^ 2 - p * b ^ 2 * c ^ 2 * u2 ^ 4 - k,
        by linear_combination -hk⟩
    obtain ⟨m, hm⟩ := hdiv3
    have hdiv1 : p ∣ a1 ^ 2 * b ^ 2 * w3 ^ 4 :=
      ⟨m, mul_left_cancel₀ (pow_ne_zero 2 hp0) (by linear_combination hm)⟩
    have hcop_ab : IsCoprime p (a1 ^ 2 * b ^ 2) :=
      ((hpZ.coprime_iff_not_dvd.mpr hpa1).pow_right).mul_right
        ((hpZ.coprime_iff_not_dvd.mpr hpb).pow_right)
    exact hpZ.dvd_of_dvd_pow (hcop_ab.dvd_of_dvd_mul_left hdiv1)
  exact ⟨hw1, hw2, hw3⟩

private lemma odd_prime_dvd_all_of_isIntegral {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_abc : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b ∨ (p : ℤ) ∣ c)
    {w0 w1 w2 w3 : ℤ}
    (hint : IsIntegral ℤ
      (((w0 : ℚ) / p) • basisIIVec a b c 0 + ((w1 : ℚ) / p) • basisIIVec a b c 1 +
        ((w2 : ℚ) / p) • basisIIVec a b c 2 + ((w3 : ℚ) / p) • basisIIVec a b c 3)) :
    (p : ℤ) ∣ w0 ∧ (p : ℤ) ∣ w1 ∧ (p : ℤ) ∣ w2 ∧ (p : ℤ) ∣ w3 := by
  obtain ⟨_, hb0, hc0⟩ := normal_ne_zero hF
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
  have hp_not2 : ¬ (p : ℤ) ∣ 2 := fun h ↦ by
    rcases (Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h) with h1 | h1
    · exact hp.ne_one h1
    · exact hp2 h1
  have hw0 : (p : ℤ) ∣ w0 := by
    obtain ⟨hc3, _, _, _⟩ := dvd_charpolyCoeffs_of_isIntegral hb0 hc0 hp0 hint
    rw [cpC3_def] at hc3
    have h4w : (p : ℤ) ∣ 4 * w0 := by obtain ⟨k, hk⟩ := hc3; exact ⟨-k, by linear_combination -hk⟩
    rcases hpZ.dvd_or_dvd h4w with h4 | hw
    · exfalso
      rcases hpZ.dvd_or_dvd (show (p : ℤ) ∣ 2 * 2 by simpa using h4) with h | h <;> exact hp_not2 h
    · exact hw
  obtain ⟨q0, rfl⟩ := hw0
  have hint' : IsIntegral ℤ
      ((((0 : ℤ) : ℚ) / (p : ℤ)) • basisIIVec a b c 0 +
        ((w1 : ℚ) / (p : ℤ)) • basisIIVec a b c 1 +
        ((w2 : ℚ) / (p : ℤ)) • basisIIVec a b c 2 +
        ((w3 : ℚ) / (p : ℤ)) • basisIIVec a b c 3) := by
    have hsub : (((0 : ℤ) : ℚ) / (p : ℤ)) • basisIIVec a b c 0 +
        ((w1 : ℚ) / (p : ℤ)) • basisIIVec a b c 1 +
        ((w2 : ℚ) / (p : ℤ)) • basisIIVec a b c 2 +
        ((w3 : ℚ) / (p : ℤ)) • basisIIVec a b c 3 =
        ((((p * q0 : ℤ) : ℚ) / p) • basisIIVec a b c 0 +
          ((w1 : ℚ) / p) • basisIIVec a b c 1 +
          ((w2 : ℚ) / p) • basisIIVec a b c 2 +
          ((w3 : ℚ) / p) • basisIIVec a b c 3) -
        ((q0 : ℤ) : PureQuarticField (tripleValue a b c)) := by
      have hpQ : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp0
      have hq : (((p * q0 : ℤ) : ℚ) / (p : ℚ)) = (q0 : ℚ) := by
        push_cast; exact mul_div_cancel_left₀ (q0 : ℚ) hpQ
      rw [hq]
      have h1 : ((q0 : ℤ) : PureQuarticField (tripleValue a b c)) =
          (q0 : ℚ) • basisIIVec a b c 0 := by
        simp [Algebra.smul_def]
      rw [h1]; simp; abel
    rw [hsub]; exact hint.sub (isIntegral_intCast (R := ℤ) q0)
  obtain ⟨_, hc2, _, hc0'⟩ := dvd_charpolyCoeffs_of_isIntegral hb0 hc0 hp0 hint'
  have hc2' : (p : ℤ) ^ 2 ∣ a * c * (w1 ^ 2 + 2 * b * w2 * w3) := by
    rw [cpC2_def] at hc2
    have h2 : (p : ℤ) ^ 2 ∣ 2 * (a * c * (w1 ^ 2 + 2 * b * w2 * w3)) := by
      obtain ⟨k, hk⟩ := hc2; exact ⟨-k, by linear_combination -hk⟩
    exact (IsCoprime.pow_left (hpZ.coprime_iff_not_dvd.mpr hp_not2)).dvd_of_dvd_mul_left h2
  have hc0'' : (p : ℤ) ^ 4 ∣ a * c *
      (a * c * w1 ^ 4 - 4 * a * b * c * w1 ^ 2 * w2 * w3 - a ^ 2 * b ^ 2 * w3 ^ 4 +
        2 * a * b ^ 2 * c * w2 ^ 2 * w3 ^ 2 - b ^ 2 * c ^ 2 * w2 ^ 4) := by
    rw [cpC0_def] at hc0'; obtain ⟨k, hk⟩ := hc0'; exact ⟨k, by linear_combination hk⟩
  rw [isFunakuraNormal_iff, isTripleNorm_iff] at hF
  rcases hF with ⟨⟨hsa, hsb, hsc, hab, hbc, hca, _, _, _, _, _⟩, _, _, _⟩
  refine ⟨dvd_mul_right _ _, ?_⟩
  rcases hp_abc with hpa | hpb | hpc
  · exact odd_prime_dvd_of_dvd_left hpZ hsa hpa
      (fun h ↦ hpZ.not_isUnit (hab.isUnit_of_dvd' hpa h))
      (fun h ↦ hpZ.not_isUnit (hca.isUnit_of_dvd' h hpa)) hc2' hc0''
  · have hpa : ¬ (p : ℤ) ∣ a := fun h ↦ hpZ.not_isUnit (hab.isUnit_of_dvd' h hpb)
    have hpc : ¬ (p : ℤ) ∣ c := fun h ↦ hpZ.not_isUnit (hbc.isUnit_of_dvd' hpb h)
    obtain ⟨b1, rfl⟩ := hpb
    have hpb1 : ¬ (p : ℤ) ∣ b1 := fun ⟨t, ht⟩ ↦
      hpZ.not_isUnit (hsb p ⟨t, by rw [ht]; ring⟩)
    have hcop_ac : IsCoprime (p : ℤ) (a * c) :=
      (hpZ.coprime_iff_not_dvd.mpr hpa).mul_right (hpZ.coprime_iff_not_dvd.mpr hpc)
    have h2 : (p : ℤ) ^ 2 ∣ w1 ^ 2 + 2 * (p * b1) * w2 * w3 :=
      hcop_ac.pow_left.dvd_of_dvd_mul_left hc2'
    have hw1 : (p : ℤ) ∣ w1 := by
      obtain ⟨k, hk⟩ := h2
      exact hpZ.dvd_of_dvd_pow (n := 2) ⟨p * k - 2 * b1 * w2 * w3, by linear_combination hk⟩
    obtain ⟨u1, rfl⟩ := hw1
    have hw23 : (p : ℤ) ∣ w2 ∨ (p : ℤ) ∣ w3 := by
      have : (p : ℤ) ∣ 2 * b1 * (w2 * w3) := by
        obtain ⟨k, hk⟩ := h2
        exact ⟨k - u1 ^ 2, mul_left_cancel₀ hp0 (by linear_combination hk)⟩
      have hcop_2b : IsCoprime (p : ℤ) (2 * b1) :=
        (hpZ.coprime_iff_not_dvd.mpr hp_not2).mul_right (hpZ.coprime_iff_not_dvd.mpr hpb1)
      exact hpZ.dvd_or_dvd (hcop_2b.dvd_of_dvd_mul_left this)
    have h4 : (p : ℤ) ^ 4 ∣
        (a * c * (p * u1) ^ 4 - 4 * a * (p * b1) * c * (p * u1) ^ 2 * w2 * w3 -
          a ^ 2 * (p * b1) ^ 2 * w3 ^ 4 + 2 * a * (p * b1) ^ 2 * c * w2 ^ 2 * w3 ^ 2 -
          (p * b1) ^ 2 * c ^ 2 * w2 ^ 4) := hcop_ac.pow_left.dvd_of_dvd_mul_left hc0''
    have hsum : (p : ℤ) ^ 2 ∣ b1 ^ 2 * (a ^ 2 * w3 ^ 4 + c ^ 2 * w2 ^ 4) := by
      rcases hw23 with ⟨u2, rfl⟩ | ⟨u3, rfl⟩ <;> obtain ⟨k, hk⟩ := h4
      · refine ⟨a * c * u1 ^ 4 - 4 * a * b1 * c * u1 ^ 2 * u2 * w3 +
          2 * a * b1 ^ 2 * c * u2 ^ 2 * w3 ^ 2 - k, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
        linear_combination (norm := ring) -hk
      · refine ⟨a * c * u1 ^ 4 - 4 * a * b1 * c * u1 ^ 2 * w2 * u3 +
          2 * a * b1 ^ 2 * c * w2 ^ 2 * u3 ^ 2 - k, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
        linear_combination (norm := ring) -hk
    have hsum' : (p : ℤ) ∣ a ^ 2 * w3 ^ 4 + c ^ 2 * w2 ^ 4 :=
      dvd_trans ⟨(p : ℤ), by ring⟩
        (((hpZ.coprime_iff_not_dvd.mpr hpb1).pow_right).pow_left.dvd_of_dvd_mul_left hsum)
    rcases hw23 with hw2 | hw3
    · refine ⟨dvd_mul_right _ _, hw2, ?_⟩
      obtain ⟨u2, rfl⟩ := hw2; obtain ⟨k, hk⟩ := hsum'
      have hpa2 : IsCoprime (p : ℤ) (a ^ 2) := (hpZ.coprime_iff_not_dvd.mpr hpa).pow_right
      refine hpZ.dvd_of_dvd_pow (n := 4)
        (hpa2.dvd_of_dvd_mul_left ⟨k - c ^ 2 * p ^ 3 * u2 ^ 4, ?_⟩)
      calc a ^ 2 * w3 ^ 4 = (a ^ 2 * w3 ^ 4 + c ^ 2 * ((p : ℤ) * u2) ^ 4) -
            c ^ 2 * ((p : ℤ) * u2) ^ 4 := by ring
        _ = (p : ℤ) * (k - c ^ 2 * (p : ℤ) ^ 3 * u2 ^ 4) := by rw [hk]; ring
    · refine ⟨dvd_mul_right _ _, ?_, hw3⟩
      obtain ⟨u3, rfl⟩ := hw3; obtain ⟨k, hk⟩ := hsum'
      have hpc2 : IsCoprime (p : ℤ) (c ^ 2) := (hpZ.coprime_iff_not_dvd.mpr hpc).pow_right
      refine hpZ.dvd_of_dvd_pow (n := 4)
        (hpc2.dvd_of_dvd_mul_left ⟨k - a ^ 2 * p ^ 3 * u3 ^ 4, ?_⟩)
      calc c ^ 2 * w2 ^ 4 = (a ^ 2 * ((p : ℤ) * u3) ^ 4 + c ^ 2 * w2 ^ 4) -
            a ^ 2 * ((p : ℤ) * u3) ^ 4 := by ring
        _ = (p : ℤ) * (k - a ^ 2 * (p : ℤ) ^ 3 * u3 ^ 4) := by rw [hk]; ring
  · have ⟨hw1, hw3, hw2⟩ := odd_prime_dvd_of_dvd_left (w1 := w1) (w2 := w3) (w3 := w2) hpZ hsc hpc
      (fun h ↦ hpZ.not_isUnit (hbc.isUnit_of_dvd' h hpc))
      (fun h ↦ hpZ.not_isUnit (hca.isUnit_of_dvd' hpc h))
      (by convert hc2' using 1; ring) (by convert hc0'' using 1; ring)
    exact ⟨hw1, hw2, hw3⟩

/-! ### 2. Main theorems: Theorem 3.1 and Corollary 3.2 -/

private lemma eight_mul_funakuraBasisVec_mem_span_II (t : QuarticType) (a b c : ℤ) (i : Fin 4) :
    (8 : ℤ) • funakuraBasisVec t a b c i ∈ Submodule.span ℤ (Set.range (basisIIVec a b c)) := by
  have hmem : ∀ (k0 k1 k2 k3 : ℤ),
      k0 • basisIIVec a b c 0 + k1 • basisIIVec a b c 1 +
      k2 • basisIIVec a b c 2 + k3 • basisIIVec a b c 3 ∈
      Submodule.span ℤ (Set.range (basisIIVec a b c)) := fun k0 k1 k2 k3 ↦
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  have hzs : ∀ (k : ℤ) (v : PureQuarticField (tripleValue a b c)), k • v = (k : ℚ) • v :=
    fun k v ↦ by simp [Algebra.smul_def]
  have h8 : ∀ (k0 k1 k2 k3 : ℤ),
      (8 : ℚ) • (∑ j : Fin 4, changeMatrix t a b i j • basisIIVec a b c j) =
      (k0 : ℚ) • basisIIVec a b c 0 + (k1 : ℚ) • basisIIVec a b c 1 +
      (k2 : ℚ) • basisIIVec a b c 2 + (k3 : ℚ) • basisIIVec a b c 3 →
      (8 : ℤ) • funakuraBasisVec t a b c i ∈ Submodule.span ℤ (Set.range (basisIIVec a b c)) := by
    intro k0 k1 k2 k3 hEq
    rw [funakuraBasisVec_eq_sum_smul, hzs]
    convert hmem k0 k1 k2 k3 using 1
    simp only [hzs]; exact hEq
  cases t <;> fin_cases i
  · exact h8 8 0 0 0 (by simp [Fin.sum_univ_four])
  · exact h8 4 4 0 0 (by simp [Fin.sum_univ_four]; module)
  · exact h8 0 0 8 0 (by simp [Fin.sum_univ_four])
  · exact h8 (2 * a * b) 2 (2 * b) 2 (by simp [Fin.sum_univ_four]; module)
  · exact h8 8 0 0 0 (by simp [Fin.sum_univ_four])
  · exact h8 0 8 0 0 (by simp [Fin.sum_univ_four])
  · exact h8 0 0 8 0 (by simp [Fin.sum_univ_four])
  · exact h8 0 0 0 8 (by simp [Fin.sum_univ_four])
  · exact h8 8 0 0 0 (by simp [Fin.sum_univ_four])
  · exact h8 4 4 0 0 (by simp [Fin.sum_univ_four]; module)
  · exact h8 0 0 8 0 (by simp [Fin.sum_univ_four])
  · exact h8 0 0 4 4 (by simp [Fin.sum_univ_four]; module)
  · exact h8 8 0 0 0 (by simp [Fin.sum_univ_four])
  · exact h8 0 8 0 0 (by simp [Fin.sum_univ_four])
  · exact h8 4 4 4 0 (by simp [Fin.sum_univ_four]; module)
  · exact h8 0 0 4 4 (by simp [Fin.sum_univ_four]; module)
  · exact h8 8 0 0 0 (by simp [Fin.sum_univ_four])
  · exact h8 0 8 0 0 (by simp [Fin.sum_univ_four])
  · exact h8 4 4 4 0 (by simp [Fin.sum_univ_four]; module)
  · exact h8 0 4 b 2 (by simp [Fin.sum_univ_four]; module)

private lemma funakuraOrder_index_eq_one {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    (funakuraOrder hF).index = 1 := by
  obtain ⟨ha0, hb0, hc0⟩ := normal_ne_zero hF
  set K := PureQuarticField (tripleValue a b c)
  set O := funakuraOrder hF
  set L : Submodule ℤ (𝓞 K) := O.toRingOfIntegers.toSubmodule
  set t := quarticTypeOf (tripleValue a b c)
  have hmem_iff : ∀ y : 𝓞 K,
      y ∈ L ↔ (y : K) ∈ Submodule.span ℤ (Set.range (funakuraBasisVec t a b c)) := by
    intro y
    rw [Subalgebra.mem_toSubmodule,
      TauCeti.GlobalNumberFields.NumberFieldOrder.mem_toRingOfIntegers, funakuraOrder_toSubalgebra]
    exact mem_funakuraSubalgebra hF
  have hv_mem : ∀ i : Fin 4,
      (⟨funakuraBasisVec t a b c i, isIntegral_funakuraBasisVec hF i⟩ : 𝓞 K) ∈ L := fun i ↦
    (hmem_iff _).mpr (Submodule.subset_span ⟨i, rfl⟩)
  let vL : Fin 4 → L :=
    fun i ↦ ⟨⟨funakuraBasisVec t a b c i, isIntegral_funakuraBasisVec hF i⟩, hv_mem i⟩
  have hvL_li : LinearIndependent ℤ vL := by
    have hliQ : LinearIndependent ℚ (fun i ↦ funakuraBasisVec t a b c i) := by
      have hB := (funakuraBasis t (a := a) hb0 hc0).linearIndependent
      have hfn : ⇑(funakuraBasis t (a := a) hb0 hc0) = funakuraBasisVec t a b c := by
        ext i; exact funakuraBasis_apply t hb0 hc0 i
      rwa [hfn] at hB
    have hliZ : LinearIndependent ℤ (fun i ↦ funakuraBasisVec t a b c i) :=
      hliQ.restrict_scalars' ℤ
    let φ : L →ₗ[ℤ] K := (algebraMap (𝓞 K) K).toIntLinearMap.comp L.subtype
    have hcomp : φ ∘ vL = fun i ↦ funakuraBasisVec t a b c i := rfl
    exact LinearIndependent.of_comp φ (hcomp.symm ▸ hliZ)
  have hvL_sp : ⊤ ≤ Submodule.span ℤ (Set.range vL) := by
    intro x _
    have hx : ((x : 𝓞 K) : K) ∈ Submodule.span ℤ (Set.range (funakuraBasisVec t a b c)) :=
      (hmem_iff (x : 𝓞 K)).mp x.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
    obtain ⟨f, hf⟩ := hx
    refine ⟨f, Subtype.ext (Subtype.ext ?_)⟩
    let φ : L →+ K :=
      ((algebraMap (𝓞 K) K).toIntLinearMap.comp L.subtype).toAddMonoidHom
    calc φ (∑ i : Fin 4, f i • vL i)
        = ∑ i : Fin 4, φ (f i • vL i) := map_sum φ _ _
      _ = ∑ i : Fin 4, f i • funakuraBasisVec t a b c i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_zsmul]
          rfl
      _ = ((x : 𝓞 K) : K) := hf
  let bL : Module.Basis (Fin 4) ℤ L := Module.Basis.mk hvL_li hvL_sp
  have hcard : Fintype.card (Fin 4) = Module.finrank ℤ (𝓞 K) := by
    rw [Fintype.card_fin, NumberField.RingOfIntegers.rank, finrank_pureQuarticField hb0 hc0]
  have hdiscr_rel : Algebra.discr ℚ (funakuraBasisVec t a b c) =
      (L.cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    have hsub := Submodule.discr_eq_cardQuot_sq_mul_discr L bL hcard
    have hfun : (fun i ↦ (algebraMap (𝓞 K) K) (bL i : 𝓞 K)) = funakuraBasisVec t a b c := by
      ext i
      rw [show (bL i : 𝓞 K) = (vL i : 𝓞 K) by simp [bL]]
      rfl
    rwa [hfun] at hsub
  have hdiscr_val : Algebra.discr ℚ (funakuraBasisVec t a b c) =
      -((2 ^ discTwoExp t : ℤ) : ℚ) * (a : ℚ) ^ 3 * (b : ℚ) ^ 2 * (c : ℚ) ^ 3 :=
    discr_funakuraBasisVec t hb0 hc0
  rw [hdiscr_val] at hdiscr_rel
  have hdiscr_int : -((2 : ℤ) ^ discTwoExp t) * a ^ 3 * b ^ 2 * c ^ 3 =
      (L.cardQuot : ℤ) ^ 2 * NumberField.discr K := by
    apply Int.cast_injective (α := ℚ)
    exact_mod_cast hdiscr_rel
  have hidx_eq : O.index = L.cardQuot := by rw [O.index_def]; rfl
  rw [hidx_eq]
  by_contra hne1
  have hL_ne0 : L.cardQuot ≠ 0 := by rw [← hidx_eq]; exact O.index_ne_zero
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have : Fact p.Prime := ⟨hp⟩
  have hfinQ : Finite (𝓞 K ⧸ L) := Nat.finite_of_card_ne_zero hL_ne0
  have : Fintype (𝓞 K ⧸ L) := Fintype.ofFinite _
  have hpdvd_card : p ∣ Fintype.card (𝓞 K ⧸ L) := by
    rw [← Nat.card_eq_fintype_card]; exact hpdvd
  obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card p hpdvd_card
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L q
  have hx_not : x ∉ L := fun hx ↦ by
    have h0 : (Submodule.Quotient.mk x : 𝓞 K ⧸ L) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hx
    rw [h0, addOrderOf_zero] at hq_ord; exact hp.ne_one hq_ord.symm
  have hpx_mem : p • x ∈ L := by
    rw [← Submodule.Quotient.mk_eq_zero L]
    have hmq :
        (Submodule.Quotient.mk (p • x) : 𝓞 K ⧸ L) =
          p • (Submodule.Quotient.mk x : 𝓞 K ⧸ L) := rfl
    rw [hmq, ← hq_ord, addOrderOf_nsmul_eq_zero]
  have hzs : ∀ (k : ℤ) (v : K), k • v = (k : ℚ) • v := fun k v ↦ by
    simp [Algebra.smul_def]
  by_cases hp2 : p = 2
  · subst hp2
    have h2x : ((2 • x : 𝓞 K) : K) ∈ Submodule.span ℤ (Set.range (funakuraBasisVec t a b c)) :=
      (hmem_iff _).mp hpx_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at h2x
    obtain ⟨f, hf⟩ := h2x
    let z : Fin 4 → ℤ := fun i ↦ f i % 2
    let qv : Fin 4 → ℤ := fun i ↦ f i / 2
    have hfq : ∀ i, f i = 2 * qv i + z i := fun i ↦ (Int.mul_ediv_add_emod (f i) 2).symm
    have h2' : (2 : ℚ) • (x : K) = ((2 • x : 𝓞 K) : K) := by
      have h2x' : ((2 • x : 𝓞 K) : K) = (2 : ℕ) • (x : K) := by
        simp [two_smul]
      rw [h2x', nsmul_eq_mul, Algebra.smul_def]
      norm_cast
    have hz_ne : ¬ (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0) := by
      rintro ⟨h0, h1, h2, h3⟩
      apply hx_not
      have hEq : (x : K) = ∑ i : Fin 4, qv i • funakuraBasisVec t a b c i := by
        apply smul_right_injective K (by norm_num : (2 : ℚ) ≠ 0)
        dsimp only
        rw [h2', ← hf, Fin.sum_univ_four, Fin.sum_univ_four,
          hfq 0, hfq 1, hfq 2, hfq 3, h0, h1, h2, h3]
        simp only [add_zero, hzs]; push_cast; module
      rw [hmem_iff, hEq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let yK : K := (1 / 2 : ℚ) • ((z 0 : ℚ) • funakuraBasisVec t a b c 0 +
      (z 1 : ℚ) • funakuraBasisVec t a b c 1 +
      (z 2 : ℚ) • funakuraBasisVec t a b c 2 +
      (z 3 : ℚ) • funakuraBasisVec t a b c 3)
    have hyK_eq : yK = (x : K) - ∑ i : Fin 4, qv i • funakuraBasisVec t a b c i := by
      apply smul_right_injective K (by norm_num : (2 : ℚ) ≠ 0)
      dsimp only
      rw [smul_sub, h2', ← hf]
      simp only [yK, smul_smul, Fin.sum_univ_four, hfq 0, hfq 1, hfq 2, hfq 3, hzs]
      push_cast; module
    have hyK_int : IsIntegral ℤ yK := by
      rw [hyK_eq]; refine x.2.sub ?_
      have hmem : ∑ i : Fin 4, qv i • funakuraBasisVec t a b c i ∈ O.toSubalgebra := by
        rw [show O.toSubalgebra = funakuraSubalgebra hF from funakuraOrder_toSubalgebra hF]
        exact (mem_funakuraSubalgebra hF).mpr
          (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      exact O.isIntegral ⟨_, hmem⟩
    have hz_bin : ∀ i : Fin 4, z i = 0 ∨ z i = 1 := fun i ↦ Int.emod_two_eq_zero_or_one (f i)
    exact not_two_div_index_funakuraOrder hF (z 0) (z 1) (z 2) (z 3)
      (hz_bin 0) (hz_bin 1) (hz_bin 2) (hz_bin 3) hz_ne hyK_int
  · have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_not2 : ¬ (p : ℤ) ∣ 2 := fun h ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h) with h1 | h1
      · exact hp.ne_one h1
      · exact hp2 h1
    have hp_abc : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b ∨ (p : ℤ) ∣ c := by
      obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mpr hpdvd
      have hdiv : (p : ℤ) ∣ (2 ^ discTwoExp t : ℤ) * a ^ 3 * b ^ 2 * c ^ 3 := by
        refine ⟨-(p : ℤ) * k ^ 2 * NumberField.discr K, ?_⟩
        calc (2 ^ discTwoExp t : ℤ) * a ^ 3 * b ^ 2 * c ^ 3
            = -((L.cardQuot : ℤ) ^ 2 * NumberField.discr K) := by
              linear_combination -hdiscr_int
          _ = -(((p : ℤ) * k) ^ 2 * NumberField.discr K) := by rw [hk]
          _ = (p : ℤ) * (-(p : ℤ) * k ^ 2 * NumberField.discr K) := by ring
      rcases hpZ.dvd_or_dvd hdiv with h1 | h3
      · rcases hpZ.dvd_or_dvd h1 with h11 | h2
        · rcases hpZ.dvd_or_dvd h11 with hpow2 | ha3
          · exfalso; exact hp_not2 (hpZ.dvd_of_dvd_pow hpow2)
          · exact Or.inl (hpZ.dvd_of_dvd_pow ha3)
        · exact Or.inr (Or.inl (hpZ.dvd_of_dvd_pow h2))
      · exact Or.inr (Or.inr (hpZ.dvd_of_dvd_pow h3))
    have h8x_not : (8 : ℕ) • x ∉ L := fun hmem ↦ by
      have h0 : (8 : ℕ) • (Submodule.Quotient.mk x : 𝓞 K ⧸ L) = 0 := by
        change Submodule.Quotient.mk ((8 : ℕ) • x) = 0
        exact (Submodule.Quotient.mk_eq_zero L).mpr hmem
      have hpdvd8 : p ∣ 8 := by rw [← hq_ord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
      exact hp_not2
        (Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow (n := 3) (by simpa using hpdvd8)))
    have hp8x_spanII : ((p • ((8 : ℕ) • x) : 𝓞 K) : K) ∈
        Submodule.span ℤ (Set.range (basisIIVec a b c)) := by
      have hmem : ((p • x : 𝓞 K) : K) ∈ Submodule.span ℤ (Set.range (funakuraBasisVec t a b c)) :=
        (hmem_iff _).mp hpx_mem
      have h8eq : ((p • ((8 : ℕ) • x) : 𝓞 K) : K) = (8 : ℤ) • ((p • x : 𝓞 K) : K) := by
        rw [nsmul_left_comm]
        change (algebraMap (𝓞 K) K) ((8 : ℕ) • (p • x)) =
          (8 : ℤ) • (algebraMap (𝓞 K) K) (p • x)
        rw [map_nsmul]
        rfl
      rw [h8eq]; rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨f, hf⟩ := hmem
      rw [← hf, Finset.smul_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [smul_comm]
      exact Submodule.smul_mem _ (f i) (eight_mul_funakuraBasisVec_mem_span_II t a b c i)
    rw [Submodule.mem_span_range_iff_exists_fun] at hp8x_spanII
    obtain ⟨w, hw⟩ := hp8x_spanII
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h8x_eq : (((8 : ℕ) • x : 𝓞 K) : K) =
        ((w 0 : ℚ) / p) • basisIIVec a b c 0 + ((w 1 : ℚ) / p) • basisIIVec a b c 1 +
        ((w 2 : ℚ) / p) • basisIIVec a b c 2 + ((w 3 : ℚ) / p) • basisIIVec a b c 3 := by
      apply smul_right_injective K hpQ
      dsimp only
      have hLhs : (p : ℚ) • (((8 : ℕ) • x : 𝓞 K) : K) = ((p • ((8 : ℕ) • x) : 𝓞 K) : K) := by
        simp [Algebra.smul_def]
      rw [hLhs, ← hw, Fin.sum_univ_four]
      simp only [hzs, smul_add, smul_smul, mul_div_cancel₀ _ hpQ]
    have h8x_int : IsIntegral ℤ
        (((w 0 : ℚ) / p) • basisIIVec a b c 0 + ((w 1 : ℚ) / p) • basisIIVec a b c 1 +
          ((w 2 : ℚ) / p) • basisIIVec a b c 2 + ((w 3 : ℚ) / p) • basisIIVec a b c 3) := by
      rw [← h8x_eq]; exact ((8 : ℕ) • x).2
    obtain ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩⟩ :=
      odd_prime_dvd_all_of_isIntegral hF hp hp2 hp_abc h8x_int
    apply h8x_not
    rw [hmem_iff]
    have hEq' : (((8 : ℕ) • x : 𝓞 K) : K) =
        r0 • basisIIVec a b c 0 + r1 • basisIIVec a b c 1 +
        r2 • basisIIVec a b c 2 + r3 • basisIIVec a b c 3 := by
      rw [h8x_eq, hr0, hr1, hr2, hr3]
      have hdiv : ∀ r : ℤ, (((p * r : ℤ) : ℚ) / (p : ℚ)) = (r : ℚ) := fun r ↦ by
        push_cast; exact mul_div_cancel_left₀ (r : ℚ) hpQ
      simp only [hdiv, hzs]
    rw [hEq']
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _
        ((mem_funakuraSubalgebra hF).mp (basisIIVec_mem_funakuraSubalgebra hF _))

/-- The Funakura order `O_*` coincides with the maximal order `maximalNumberFieldOrder K_m`. -/
theorem funakuraOrder_eq_maximal {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    funakuraOrder hF =
      TauCeti.GlobalNumberFields.maximalNumberFieldOrder
        (PureQuarticField (tripleValue a b c)) :=
  (TauCeti.GlobalNumberFields.NumberFieldOrder.index_eq_one_iff (O := funakuraOrder hF)).mp
    (funakuraOrder_index_eq_one hF)

/-- **Theorem 3.1** (Funakura's integral basis theorem, `Apr_14.tex`): for every triple `(a, b, c)`
in Funakura normal form, the `ℤ`-span of `B_*` equals the full ring of integers `𝓞 K_m`. -/
theorem ringOfIntegers_span_funakuraBasis_eq_top {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    Submodule.span ℤ
      (Set.range fun i : Fin 4 ↦
        (⟨funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i,
          isIntegral_funakuraBasisVec hF i⟩ :
          𝓞 (PureQuarticField (tripleValue a b c)))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : PureQuarticField (tripleValue a b c)) ∈
      Submodule.span ℤ
        (Set.range (funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c)) := by
    rw [← mem_funakuraSubalgebra hF, ← funakuraOrder_toSubalgebra hF]
    have hsub := congrArg TauCeti.GlobalNumberFields.NumberFieldOrder.toSubalgebra
      (funakuraOrder_eq_maximal hF)
    rw [hsub, TauCeti.GlobalNumberFields.maximalNumberFieldOrder_toSubalgebra]
    exact x.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
  obtain ⟨f, hf⟩ := hx
  refine ⟨f, Subtype.ext ?_⟩
  simpa using hf

/-- The `ℤ`-basis of `𝓞 (PureQuarticField (tripleValue a b c))` given by `B_*`. -/
noncomputable def funakuraIntegralBasis {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    Module.Basis (Fin 4) ℤ (𝓞 (PureQuarticField (tripleValue a b c))) :=
  Module.Basis.mk
    (v := fun i : Fin 4 ↦
      (⟨funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i,
        isIntegral_funakuraBasisVec hF i⟩ :
        𝓞 (PureQuarticField (tripleValue a b c))))
    (by
      have hne := normal_ne_zero hF
      have hliQ : LinearIndependent ℚ
          (fun i ↦ funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i) := by
        have hB := (funakuraBasis (quarticTypeOf (tripleValue a b c)) (a := a)
          hne.2.1 hne.2.2).linearIndependent
        have hfn : ⇑(funakuraBasis (quarticTypeOf (tripleValue a b c)) (a := a)
            hne.2.1 hne.2.2) =
            funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c := by
          ext i; exact funakuraBasis_apply _ hne.2.1 hne.2.2 i
        rwa [hfn] at hB
      have hliZ : LinearIndependent ℤ
          (fun i ↦ funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i) :=
        hliQ.restrict_scalars' ℤ
      let φ : 𝓞 (PureQuarticField (tripleValue a b c)) →ₗ[ℤ]
          PureQuarticField (tripleValue a b c) :=
        (algebraMap (𝓞 (PureQuarticField (tripleValue a b c)))
          (PureQuarticField (tripleValue a b c))).toIntLinearMap
      exact LinearIndependent.of_comp φ hliZ)
    (by exact (ringOfIntegers_span_funakuraBasis_eq_top hF).ge)

/-- Evaluation of `funakuraIntegralBasis` in `PureQuarticField (tripleValue a b c)`. -/
@[simp]
theorem coe_funakuraIntegralBasis_apply {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] (i : Fin 4) :
    ((funakuraIntegralBasis hF i : 𝓞 (PureQuarticField (tripleValue a b c))) :
      PureQuarticField (tripleValue a b c)) =
      funakuraBasisVec (quarticTypeOf (tripleValue a b c)) a b c i := by
  dsimp [funakuraIntegralBasis]
  erw [Module.Basis.coe_mk]
  rfl

/-- **Corollary 3.2** (`Apr_14.tex`): the field discriminant of
`PureQuarticField (tripleValue a b c)` for `(a, b, c)` in Funakura normal form equals
`-(2 ^ discTwoExp t) * a ^ 3 * b ^ 2 * c ^ 3`. -/
theorem discr_pureQuarticField_of_isFunakuraNormal {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    NumberField.discr (PureQuarticField (tripleValue a b c)) =
      -(2 ^ discTwoExp (quarticTypeOf (tripleValue a b c)) : ℤ) * a ^ 3 * b ^ 2 * c ^ 3 := by
  obtain ⟨_, hb0, hc0⟩ := normal_ne_zero hF
  set t := quarticTypeOf (tripleValue a b c)
  refine NumberField.discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int
    (funakuraBasis t (a := a) hb0 hc0)
    (fun i ↦ by rw [funakuraBasis_apply]; exact isIntegral_funakuraBasisVec hF i)
    (by
      have hset : (Set.range fun i : Fin 4 ↦
          (⟨(funakuraBasis t (a := a) hb0 hc0) i,
            by rw [funakuraBasis_apply]; exact isIntegral_funakuraBasisVec hF i⟩ :
            𝓞 (PureQuarticField (tripleValue a b c)))) =
          (Set.range fun i : Fin 4 ↦
            (⟨funakuraBasisVec t a b c i,
              isIntegral_funakuraBasisVec hF i⟩ :
              𝓞 (PureQuarticField (tripleValue a b c)))) := by
        ext y; simp [funakuraBasis_apply]
      rw [hset]
      exact ringOfIntegers_span_funakuraBasis_eq_top hF)
    ?_
  have hfn : ⇑(funakuraBasis t (a := a) hb0 hc0) = funakuraBasisVec t a b c := by
    ext i; exact funakuraBasis_apply t hb0 hc0 i
  change Algebra.discr ℚ ⇑(funakuraBasis t (a := a) hb0 hc0) = _
  have hdiscr := discr_funakuraBasisVec t (a := a) hb0 hc0
  rw [hfn]
  have hcast : ((-((2 : ℤ) ^ discTwoExp t) * a ^ 3 * b ^ 2 * c ^ 3 : ℤ) : ℚ) =
      -((2 ^ discTwoExp t : ℤ) : ℚ) * (a : ℚ) ^ 3 * (b : ℚ) ^ 2 * (c : ℚ) ^ 3 := by
    push_cast; ring
  calc Algebra.discr ℚ (funakuraBasisVec t a b c)
      = -((2 ^ discTwoExp t : ℤ) : ℚ) * (a : ℚ) ^ 3 * (b : ℚ) ^ 2 * (c : ℚ) ^ 3 := hdiscr
    _ = ((-((2 : ℤ) ^ discTwoExp t) * a ^ 3 * b ^ 2 * c ^ 3 : ℤ) : ℚ) := hcast.symm

end Papers.arxiv_2506_23766
