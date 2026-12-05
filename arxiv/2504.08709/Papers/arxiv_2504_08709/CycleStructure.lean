module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Leite, António Machiavelo, "On
   the Cycle Structure of the Metacommutation Map", arXiv:2504.08709 (v1),
   https://arxiv.org/abs/2504.08709v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08709.CohnKumar
public import Papers.arxiv_2504_08709.FixedPoints
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Cycle Structure of the Metacommutation Map

This module formalizes Section 2 and the existence/distinct-fixed-point propositions of Section 3
of Leite and Machiavelo (`arXiv:2504.08709v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_08709.not_isCoprime_charQuadPoly_cyclotomic_iff`,
  `Papers.arxiv_2504_08709.nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic`:
  exact cyclotomic greatest-common-divisor characterization of `ℓ_{ξ,p}` (Theorem 2), proving `¬
  IsCoprime (charQuadPoly p q ξ) (cyclotomic t (ZMod p)) ↔
  ∃ k : ℕ, t = p ^ k * ℓ_{ξ,p}` for all `1 < t`, and `ℓ_{ξ,p} = t` when `t = p ∨ ¬ p ∣ t`.
* `Papers.arxiv_2504_08709.resultant_charQuadPoly_cyclotomic_eq_zero_iff`,
  `Papers.arxiv_2504_08709.nonTrivialCycleLength_eq_iff_resultant_eq_zero`:
  resultant reformulation (Remark 3).
* `Papers.arxiv_2504_08709.nonTrivialCycleLength_eq_two_iff`,
  `Papers.arxiv_2504_08709.nonTrivialCycleLength_eq_three_iff`:
  Corollary 4 (`ℓ_{ξ,p} = 2 ↔ IsPureMod p ξ` and `ℓ_{ξ,p} = 3 ↔ (p : ℤ) ∣ (q : ℤ) - tr ξ ^ 2`).
* `Papers.arxiv_2504_08709.nonTrivialCycleLength_eq_four_iff`,
  `Papers.arxiv_2504_08709.nonTrivialCycleLength_eq_six_iff`,
  `Papers.arxiv_2504_08709.cycleType_of_nonTrivialCycleLength_eq_four`,
  `Papers.arxiv_2504_08709.nonTrivialCycleLength_eq_five_iff`,
  `Papers.arxiv_2504_08709.nonTrivialCycleLength_p19_re_one_eq_five_iff`,
  `Papers.arxiv_2504_08709.counterexample_p19_re_one_q5`:
  Corollary 5 (`ℓ_{ξ,p} = 4` and `ℓ_{ξ,p} = 6` for `p ≠ 3`), the `p % 4 = 1` vs `p % 4 = 3`
  cycle decomposition when `ℓ_{ξ,p} = 4`, and the `ℓ_{ξ,p} = 5` quadratic trace criterion with
  the `p = 19` examples and two-root correction.
* `Papers.arxiv_2504_08709.exists_hurwitzPrime_nonTrivialCycleLength_eq_prime`,
  `Papers.arxiv_2504_08709.exists_two_hurwitzPrimes_cycleLength_eq_prime_diff_fixedPoint`:
  Proposition 6 and Proposition 10 constructing Hurwitz primes with `ℓ_{ξ,p} = p` and distinct
  fixed points for every odd prime `p`.

## Source correspondence

* Section 2 (`MetaCycleStructure_08042025.tex`, lines 270–476): Theorem 2,
  Remark 3, Corollaries 4 and 5, `ℓ = 4` cycle decomposition, `ℓ = 5` criterion and `p = 19`
  examples, and Proposition 6.
* Section 3 (`MetaCycleStructure_08042025.tex`, lines 630–691): Proposition 10.

## Formalization Notes

* Theorem 2 (`MetaCycleStructure_08042025.tex`, lines 277–287) and Remark 3 (lines 355–361): when
  `p ∣ t` and `t ≠ p`, `¬ IsCoprime (charQuadPoly p q ξ) (cyclotomic t (ZMod p))` and vanishing
  resultant hold whenever `t = p ^ k * ℓ_{ξ,p}` with `k ≥ 1`, so `ℓ_{ξ,p} ≠ t`. Verified by
  `counterexample_theorem2_p3_t6` (`p = 3, q = 5, ξ = 2i + j, t = 6`) and
  `counterexample_theorem2_p3_t9` (`p = 3, q = 7, ξ = 1 + 2i + j + k, t = 9`).
* Corollary 5 (`MetaCycleStructure_08042025.tex`, lines 387–392): the `ℓ_{ξ,p} = 6` equivalence
  requires `p ≠ 3`, because at `p = 3` we have `3 * N(ξ) - Tr(ξ)^2 ≡ -Tr(ξ)^2 (mod 3)`, which
  characterizes `ℓ_{ξ,3} = 2` rather than `6`. Verified by `counterexample_corollary5_p3`.
* Worked example `p = 19, Re(ξ) = 1` (`MetaCycleStructure_08042025.tex`, lines 420–423): the
  text asserts that `ℓ_{ξ,19} = 5` is equivalent to `N(ξ) ≡ 7 (mod 19)`, overlooking the
  second root `α = 5` of `α^2 - α - 1 = 0` in `ZMod 19` (`N(ξ) ≡ 5 (mod 19)`). Verified by
  `nonTrivialCycleLength_p19_re_one_eq_five_iff` and `counterexample_p19_re_one_q5`.
-/

public section

open scoped Quaternion
open Polynomial

namespace Papers.arxiv_2504_08709

/-! ### Part 1: Cyclotomic GCD criterion (Theorem 2) and Resultant formulation (Remark 3) -/

private lemma zmod_prime_ne_zero_cs {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h
  exact hpq ((Nat.dvd_prime hq).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private lemma charQuadPoly_monic {p q : ℕ} [Fact p.Prime] (ξ : HurwitzQuaternion) :
    (charQuadPoly p q ξ).Monic := by
  rw [charQuadPoly_def]
  monicity!

private lemma charQuadPoly_natDegree {p q : ℕ} [Fact p.Prime] (ξ : HurwitzQuaternion) :
    (charQuadPoly p q ξ).natDegree = 2 := by
  rw [charQuadPoly_def]
  compute_degree!

private lemma exists_root_in_splittingField {p q : ℕ} [Fact p.Prime] (ξ : HurwitzQuaternion) :
    ∃ μ : (charQuadPoly p q ξ).SplittingField,
      ((charQuadPoly p q ξ).map
        (algebraMap (ZMod p) (charQuadPoly p q ξ).SplittingField)).IsRoot μ := by
  let L := (charQuadPoly p q ξ).SplittingField
  have hsplits : ((charQuadPoly p q ξ).map (algebraMap (ZMod p) L)).Splits :=
    Polynomial.SplittingField.splits (charQuadPoly p q ξ)
  have hdeg : ((charQuadPoly p q ξ).map (algebraMap (ZMod p) L)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero (charQuadPoly_monic ξ).ne_zero),
      Polynomial.natDegree_map, charQuadPoly_natDegree]
    decide
  obtain ⟨μ, hμ⟩ := hsplits.exists_eval_eq_zero hdeg
  exact ⟨μ, hμ⟩

private lemma exists_common_root_of_not_isCoprime {p q t : ℕ} [Fact p.Prime]
    (ξ : HurwitzQuaternion)
    (hncop : ¬ IsCoprime (charQuadPoly p q ξ) (Polynomial.cyclotomic t (ZMod p))) :
    ∃ ν : (charQuadPoly p q ξ).SplittingField,
      ((charQuadPoly p q ξ).map
          (algebraMap (ZMod p) (charQuadPoly p q ξ).SplittingField)).IsRoot ν ∧
        (Polynomial.cyclotomic t (charQuadPoly p q ξ).SplittingField).IsRoot ν := by
  classical
  let L := (charQuadPoly p q ξ).SplittingField
  let f := charQuadPoly p q ξ
  let Φ := Polynomial.cyclotomic t (ZMod p)
  let g := EuclideanDomain.gcd f Φ
  have hf_ne : f ≠ 0 := (charQuadPoly_monic ξ).ne_zero
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf_ne (zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_left f Φ))
  have hg_deg : g.natDegree ≠ 0 := by
    intro hd0
    apply hncop
    have hg_eq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : g.coeff 0 ≠ 0 := fun h0 ↦ hg_ne (by rw [hg_eq, h0, map_zero])
    refine ⟨EuclideanDomain.gcdA f Φ * C (g.coeff 0)⁻¹,
      EuclideanDomain.gcdB f Φ * C (g.coeff 0)⁻¹, ?_⟩
    have hbez : g = f * EuclideanDomain.gcdA f Φ + Φ * EuclideanDomain.gcdB f Φ :=
      EuclideanDomain.gcd_eq_gcd_ab f Φ
    calc EuclideanDomain.gcdA f Φ * C (g.coeff 0)⁻¹ * f +
          EuclideanDomain.gcdB f Φ * C (g.coeff 0)⁻¹ * Φ
        = (f * EuclideanDomain.gcdA f Φ + Φ * EuclideanDomain.gcdB f Φ) * C (g.coeff 0)⁻¹ := by
            ring
      _ = g * C (g.coeff 0)⁻¹ := by rw [← hbez]
      _ = C (g.coeff 0) * C (g.coeff 0)⁻¹ := congrArg (· * C (g.coeff 0)⁻¹) hg_eq
      _ = C (g.coeff 0 * (g.coeff 0)⁻¹) := by rw [← C_mul]
      _ = 1 := by rw [mul_inv_cancel₀ hc0, C_1]
  have hsplits_f : (f.map (algebraMap (ZMod p) L)).Splits :=
    Polynomial.SplittingField.splits f
  have hdvd_f : g.map (algebraMap (ZMod p) L) ∣ f.map (algebraMap (ZMod p) L) :=
    Polynomial.map_dvd (algebraMap (ZMod p) L) (EuclideanDomain.gcd_dvd_left f Φ)
  have hsplits_g : (g.map (algebraMap (ZMod p) L)).Splits :=
    hsplits_f.of_dvd (Polynomial.map_ne_zero hf_ne) hdvd_f
  have hg_map_deg : (g.map (algebraMap (ZMod p) L)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hg_ne), Polynomial.natDegree_map]
    exact Nat.cast_ne_zero.mpr hg_deg
  obtain ⟨ν, hνg⟩ := hsplits_g.exists_eval_eq_zero hg_map_deg
  have hdvd_Φ : g.map (algebraMap (ZMod p) L) ∣ Φ.map (algebraMap (ZMod p) L) :=
    Polynomial.map_dvd (algebraMap (ZMod p) L) (EuclideanDomain.gcd_dvd_right f Φ)
  refine ⟨ν, ?_, ?_⟩
  · obtain ⟨q₁, hq₁⟩ := hdvd_f
    rw [IsRoot.def, hq₁, eval_mul, hνg, zero_mul]
  · rw [← Polynomial.map_cyclotomic t (algebraMap (ZMod p) L), IsRoot.def]
    obtain ⟨q₂, hq₂⟩ := hdvd_Φ
    rw [hq₂, eval_mul, hνg, zero_mul]

private lemma not_isCoprime_of_common_root {p q t : ℕ} [Fact p.Prime] (ξ : HurwitzQuaternion)
    {L : Type*} [Field L] [Algebra (ZMod p) L] {μ : L}
    (hf : ((charQuadPoly p q ξ).map (algebraMap (ZMod p) L)).IsRoot μ)
    (hΦ : (Polynomial.cyclotomic t L).IsRoot μ) :
    ¬ IsCoprime (charQuadPoly p q ξ) (Polynomial.cyclotomic t (ZMod p)) := by
  intro hcop
  obtain ⟨a, b, hab⟩ := hcop
  have hmap := congrArg (Polynomial.map (algebraMap (ZMod p) L)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_cyclotomic] at hmap
  have heval := congrArg (Polynomial.eval μ) hmap
  simp only [eval_add, eval_mul, eval_one, hf.eq_zero, hΦ.eq_zero, mul_zero, add_zero] at heval
  exact zero_ne_one heval

private lemma exists_prime_pow_mul_not_dvd {p t : ℕ} [Fact p.Prime] (ht : 0 < t) :
    ∃ k m : ℕ, ¬ p ∣ m ∧ t = p ^ k * m := by
  refine ⟨t.factorization p, t / p ^ (t.factorization p), ?_, ?_⟩
  · exact Nat.not_dvd_ordCompl Fact.out ht.ne'
  · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd t p)).symm

/-- For an odd prime `p`, prime `q ≠ p`, and Hurwitz prime `ξ` of reduced norm `q` not congruent to
an integer modulo `p`, `charQuadPoly p q ξ` and `cyclotomic ℓ_{ξ,p} (ZMod p)` are not coprime. -/
theorem not_isCoprime_charQuadPoly_cyclotomic_of_eq {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    ¬ IsCoprime (charQuadPoly p q ξ)
      (Polynomial.cyclotomic (nonTrivialCycleLength hp2 hq hpq ξ hξ hnc) (ZMod p)) := by
  let L := (charQuadPoly p q ξ).SplittingField
  let _ : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  obtain ⟨μ, hμ⟩ := exists_root_in_splittingField (p := p) (q := q) ξ
  have hbr := isPrimitiveRoot_of_isRoot_charQuadPoly hp2 hq hpq ξ hξ hnc L hμ
  by_cases hℓ : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p
  · have hμ1 : μ = 1 := hbr.1 hℓ
    apply not_isCoprime_of_common_root ξ hμ
    rw [hℓ, hμ1]
    let _ : NeZero ((1 : ℕ) : L) := ⟨by simp⟩
    have hcyc : (Polynomial.cyclotomic (p ^ 1 * 1) L).IsRoot (1 : L) :=
      (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := p) (k := 1) (m := 1)
        (μ := (1 : L))).mpr IsPrimitiveRoot.one
    simpa only [pow_one, mul_one] using hcyc
  · have hprim : IsPrimitiveRoot μ (nonTrivialCycleLength hp2 hq hpq ξ hξ hnc) := hbr.2 hℓ
    have hndvd : ¬ p ∣ nonTrivialCycleLength hp2 hq hpq ξ hξ hnc :=
      not_dvd_nonTrivialCycleLength_of_ne hp2 hq hpq ξ hξ hnc hℓ
    have hne0 : ((nonTrivialCycleLength hp2 hq hpq ξ hξ hnc : ℕ) : L) ≠ 0 := fun h0 ↦
      hndvd ((CharP.cast_eq_zero_iff L p (nonTrivialCycleLength hp2 hq hpq ξ hξ hnc)).mp h0)
    let _ : NeZero ((nonTrivialCycleLength hp2 hq hpq ξ hξ hnc : ℕ) : L) := ⟨hne0⟩
    apply not_isCoprime_of_common_root ξ hμ
    have hcyc := (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP
      (p := p) (k := 0) (m := nonTrivialCycleLength hp2 hq hpq ξ hξ hnc) (μ := μ)).mpr hprim
    simpa using hcyc

/-- Sharp characterization of when `charQuadPoly p q ξ` and `cyclotomic t (ZMod p)` share a
non-trivial factor for `1 < t`: they fail to be coprime if and only if `t = p ^ k * ℓ_{ξ,p}` for
some `k : ℕ`. -/
theorem not_isCoprime_charQuadPoly_cyclotomic_iff {p q t : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) (ht : 1 < t) :
    ¬ IsCoprime (charQuadPoly p q ξ) (Polynomial.cyclotomic t (ZMod p)) ↔
      ∃ k : ℕ, t = p ^ k * nonTrivialCycleLength hp2 hq hpq ξ hξ hnc := by
  let L := (charQuadPoly p q ξ).SplittingField
  let _ : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  constructor
  · intro hncop
    obtain ⟨ν, hνf, hνΦ⟩ := exists_common_root_of_not_isCoprime ξ hncop
    obtain ⟨k, m, hm_ndvd, htm⟩ := exists_prime_pow_mul_not_dvd (p := p) (by omega : 0 < t)
    have hm_ne0 : (m : L) ≠ 0 := fun h0 ↦ hm_ndvd ((CharP.cast_eq_zero_iff L p m).mp h0)
    let _ : NeZero (m : L) := ⟨hm_ne0⟩
    rw [htm] at hνΦ
    have hprim_m : IsPrimitiveRoot ν m :=
      (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP
        (p := p) (k := k) (m := m) (μ := ν)).mp hνΦ
    have hbr := isPrimitiveRoot_of_isRoot_charQuadPoly hp2 hq hpq ξ hξ hnc L hνf
    by_cases hℓ : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p
    · have hν1 : ν = 1 := hbr.1 hℓ
      rw [hν1] at hprim_m
      have hm1 : m = 1 := Nat.dvd_one.mp (hprim_m.dvd_of_pow_eq_one 1 (pow_one 1))
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        simp only [not_le, Nat.lt_one_iff] at hk0
        rw [hk0, hm1, pow_zero, mul_one] at htm
        omega
      refine ⟨k - 1, ?_⟩
      rw [htm, hm1, hℓ, mul_one]
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    · have hprim_ℓ : IsPrimitiveRoot ν (nonTrivialCycleLength hp2 hq hpq ξ hξ hnc) := hbr.2 hℓ
      have hℓm : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = m :=
        hprim_ℓ.eq_orderOf.trans hprim_m.eq_orderOf.symm
      exact ⟨k, by rw [htm, hℓm]⟩
  · rintro ⟨k, htk⟩
    obtain ⟨μ, hμ⟩ := exists_root_in_splittingField (p := p) (q := q) ξ
    have hbr := isPrimitiveRoot_of_isRoot_charQuadPoly hp2 hq hpq ξ hξ hnc L hμ
    apply not_isCoprime_of_common_root ξ hμ
    by_cases hℓ : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p
    · have hμ1 : μ = 1 := hbr.1 hℓ
      have htk' : t = p ^ (k + 1) * 1 := by
        rw [htk, hℓ, pow_succ, mul_one]
      rw [htk', hμ1]
      let _ : NeZero ((1 : ℕ) : L) := ⟨by simp⟩
      exact (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP
        (p := p) (k := k + 1) (m := 1) (μ := (1 : L))).mpr IsPrimitiveRoot.one
    · have hprim : IsPrimitiveRoot μ (nonTrivialCycleLength hp2 hq hpq ξ hξ hnc) := hbr.2 hℓ
      have hndvd : ¬ p ∣ nonTrivialCycleLength hp2 hq hpq ξ hξ hnc :=
        not_dvd_nonTrivialCycleLength_of_ne hp2 hq hpq ξ hξ hnc hℓ
      have hne0 : ((nonTrivialCycleLength hp2 hq hpq ξ hξ hnc : ℕ) : L) ≠ 0 := fun h0 ↦
        hndvd ((CharP.cast_eq_zero_iff L p (nonTrivialCycleLength hp2 hq hpq ξ hξ hnc)).mp h0)
      let _ : NeZero ((nonTrivialCycleLength hp2 hq hpq ξ hξ hnc : ℕ) : L) := ⟨hne0⟩
      rw [htk]
      exact (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP
        (p := p) (k := k) (m := nonTrivialCycleLength hp2 hq hpq ξ hξ hnc) (μ := μ)).mpr hprim

/-- Cyclotomic greatest-common-divisor characterization of `ℓ_{ξ,p}`: for an odd prime `p`, prime
`q ≠ p`, Hurwitz prime `ξ` of reduced norm `q` not congruent to an integer modulo `p`, and `1 < t`
with `t = p` or `¬ p ∣ t`, `ℓ_{ξ,p} = t` if and only if `charQuadPoly p q ξ` and
`cyclotomic t (ZMod p)` are not coprime. -/
theorem nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic {p q t : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) (ht : 1 < t) (htp : t = p ∨ ¬ p ∣ t) :
    nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = t ↔
      ¬ IsCoprime (charQuadPoly p q ξ) (Polynomial.cyclotomic t (ZMod p)) := by
  have hp : p.Prime := Fact.out
  rw [not_isCoprime_charQuadPoly_cyclotomic_iff hp2 hq hpq ξ hξ hnc ht]
  constructor
  · intro hℓt
    exact ⟨0, by rw [pow_zero, one_mul, hℓt]⟩
  · rintro ⟨k, htk⟩
    cases k with
    | zero =>
      rw [pow_zero, one_mul] at htk
      exact htk.symm
    | succ k' =>
      exfalso
      have hpdvd : p ∣ t := ⟨p ^ k' * nonTrivialCycleLength hp2 hq hpq ξ hξ hnc, by
        rw [htk, pow_succ', mul_assoc]⟩
      rcases htp with rfl | hndvd
      · have h1lt := one_lt_nonTrivialCycleLength hp2 hq hpq ξ hξ hnc
        have hpow : 1 ≤ t ^ k' := Nat.one_le_pow k' t hp.pos
        have hmul : t * 2 ≤ t * (t ^ k' * nonTrivialCycleLength hp2 hq hpq ξ hξ hnc) :=
          Nat.mul_le_mul_left t (by nlinarith)
        rw [← mul_assoc, ← pow_succ'] at hmul
        omega
      · exact hndvd hpdvd

/-- Resultant characterization of common divisors of `charQuadPoly p q ξ` and
`cyclotomic t (ZMod p)`: for `1 < t`, their resultant vanishes in `ZMod p` if and only if
`t = p ^ k * ℓ_{ξ,p}` for some `k : ℕ`. -/
theorem resultant_charQuadPoly_cyclotomic_eq_zero_iff {p q t : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) (ht : 1 < t) :
    Polynomial.resultant (charQuadPoly p q ξ) (Polynomial.cyclotomic t (ZMod p)) = 0 ↔
      ∃ k : ℕ, t = p ^ k * nonTrivialCycleLength hp2 hq hpq ξ hξ hnc := by
  rw [Polynomial.resultant_eq_zero_iff]
  have hf_ne : charQuadPoly p q ξ ≠ 0 := (charQuadPoly_monic ξ).ne_zero
  simp only [hf_ne, ne_eq, not_false_eq_true, true_or, true_and]
  exact not_isCoprime_charQuadPoly_cyclotomic_iff hp2 hq hpq ξ hξ hnc ht

/-- Resultant criterion for `ℓ_{ξ,p}`: for `1 < t` with `t = p` or `¬ p ∣ t`, `ℓ_{ξ,p} = t` if and
only if `Polynomial.resultant (charQuadPoly p q ξ) (Polynomial.cyclotomic t (ZMod p)) = 0`. -/
theorem nonTrivialCycleLength_eq_iff_resultant_eq_zero {p q t : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) (ht : 1 < t) (htp : t = p ∨ ¬ p ∣ t) :
    nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = t ↔
      Polynomial.resultant (charQuadPoly p q ξ) (Polynomial.cyclotomic t (ZMod p)) = 0 := by
  rw [resultant_charQuadPoly_cyclotomic_eq_zero_iff hp2 hq hpq ξ hξ hnc ht,
    ← not_isCoprime_charQuadPoly_cyclotomic_iff hp2 hq hpq ξ hξ hnc ht]
  exact nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic hp2 hq hpq ξ hξ hnc ht htp

/-- Counterexample showing that `t = p ∨ ¬ p ∣ t` cannot be omitted in the cyclotomic or resultant
criterion: at `p = 3`, `q = 5`, `ξ = 2i + j`, and `t = 6`, `charQuadPoly 3 5 ξ` and
`cyclotomic 6 (ZMod 3)` fail to be coprime and have resultant `0`, yet `ℓ_{ξ,3} = 2 ≠ 6`. -/
theorem counterexample_theorem2_p3_t6 :
    let ξ := lipschitzToHurwitz ⟨0, 2, 1, 0⟩
    have hξ : ξ.normSq = (5 : ℤ) := by decide
    have hnc : ¬ CongruentToIntMod 3 ξ := by
      rw [congruentToIntMod_iff_modPRingHom_im 3 (by decide)]
      simp only [ξ, modPRingHom_lipschitzToHurwitz]
      decide
    nonTrivialCycleLength (p := 3) (q := 5) (by decide) (by decide) (by decide) ξ hξ hnc = 2 ∧
      ¬ IsCoprime (charQuadPoly 3 5 ξ) (Polynomial.cyclotomic 6 (ZMod 3)) ∧
      Polynomial.resultant (charQuadPoly 3 5 ξ) (Polynomial.cyclotomic 6 (ZMod 3)) = 0 := by
  intro ξ hξ hnc
  have hℓ : nonTrivialCycleLength (p := 3) (q := 5)
      (by decide) (by decide) (by decide) ξ hξ hnc = 2 := by
    have hiff := nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic
      (p := 3) (q := 5) (t := 2) (by decide) (by decide) (by decide) ξ hξ hnc
      (by decide) (Or.inr (by decide))
    refine hiff.mpr ?_
    rw [Polynomial.cyclotomic_two]
    have hdiv : (X + 1 : (ZMod 3)[X]) ∣ charQuadPoly 3 5 ξ := by
      refine ⟨X + 1, ?_⟩
      rw [charQuadPoly_def]
      have htr : ((tr ξ : ℤ) : ZMod 3) = 0 := by decide
      have hcoeff : (2 - (0 : ZMod 3) ^ 2 * ((5 : ℕ) : ZMod 3)⁻¹ : ZMod 3) = 2 := by simp
      have h2 : (C (2 : ZMod 3) : (ZMod 3)[X]) = 2 := rfl
      rw [htr, hcoeff, h2]
      ring
    intro hcop
    obtain ⟨a, b, hab⟩ := hcop
    obtain ⟨c, hc⟩ := hdiv
    have h1 : (X + 1 : (ZMod 3)[X]) ∣ 1 := ⟨a * c + b, by
      calc (1 : (ZMod 3)[X]) = a * charQuadPoly 3 5 ξ + b * (X + 1) := hab.symm
        _ = (X + 1) * (a * c + b) := by rw [hc]; ring⟩
    have hdeg := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
    rw [Polynomial.natDegree_one] at hdeg
    have hdeg2 : (X + 1 : (ZMod 3)[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    omega
  refine ⟨hℓ, ?_, ?_⟩
  · rw [not_isCoprime_charQuadPoly_cyclotomic_iff (p := 3) (q := 5) (t := 6)
      (by decide) (by decide) (by decide) ξ hξ hnc (by decide)]
    exact ⟨1, by rw [hℓ]; norm_num⟩
  · rw [resultant_charQuadPoly_cyclotomic_eq_zero_iff (p := 3) (q := 5) (t := 6)
      (by decide) (by decide) (by decide) ξ hξ hnc (by decide)]
    exact ⟨1, by rw [hℓ]; norm_num⟩

/-- Second counterexample showing that `t = p ∨ ¬ p ∣ t` cannot be omitted even when `t` is a pure
power of `p`: at `p = 3`, `q = 7`, `ξ = 1 + 2i + j + k`, and `t = 9`, `charQuadPoly 3 7 ξ` and
`cyclotomic 9 (ZMod 3)` fail to be coprime and have resultant `0`, yet `ℓ_{ξ,3} = 3 ≠ 9`. -/
theorem counterexample_theorem2_p3_t9 :
    let ξ := lipschitzToHurwitz ⟨1, 2, 1, 1⟩
    have hξ : ξ.normSq = (7 : ℤ) := by decide
    have hnc : ¬ CongruentToIntMod 3 ξ := by
      rw [congruentToIntMod_iff_modPRingHom_im 3 (by decide)]
      simp only [ξ, modPRingHom_lipschitzToHurwitz]
      decide
    nonTrivialCycleLength (p := 3) (q := 7) (by decide) (by decide) (by decide) ξ hξ hnc = 3 ∧
      ¬ IsCoprime (charQuadPoly 3 7 ξ) (Polynomial.cyclotomic 9 (ZMod 3)) ∧
      Polynomial.resultant (charQuadPoly 3 7 ξ) (Polynomial.cyclotomic 9 (ZMod 3)) = 0 := by
  intro ξ hξ hnc
  have hℓ : nonTrivialCycleLength (p := 3) (q := 7)
      (by decide) (by decide) (by decide) ξ hξ hnc = 3 := by
    rw [nonTrivialCycleLength_eq_prime_iff]
    decide
  refine ⟨hℓ, ?_, ?_⟩
  · rw [not_isCoprime_charQuadPoly_cyclotomic_iff (p := 3) (q := 7) (t := 9)
      (by decide) (by decide) (by decide) ξ hξ hnc (by decide)]
    exact ⟨1, by rw [hℓ]; norm_num⟩
  · rw [resultant_charQuadPoly_cyclotomic_eq_zero_iff (p := 3) (q := 7) (t := 9)
      (by decide) (by decide) (by decide) ξ hξ hnc (by decide)]
    exact ⟨1, by rw [hℓ]; norm_num⟩

/-! ### Part 2: Small-length criteria (Corollaries 4 and 5) and length-4, length-5 cases -/

private lemma not_isCoprime_quad_one_iff {K : Type*} [Field K] (α β : K) :
    ¬ IsCoprime (X ^ 2 + C α * X + 1 : K[X]) (X ^ 2 + C β * X + 1) ↔ α = β := by
  constructor
  · intro hncop
    by_contra hne
    apply hncop
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hne
    let u : K := (α - β)⁻¹
    refine ⟨1 - C u * (X + C α), C u * (X + C α), ?_⟩
    have hu : u * (α - β) = 1 := inv_mul_cancel₀ hsub
    have hpoly :
        (1 - C u * (X + C α)) * (X ^ 2 + C α * X + 1) +
          (C u * (X + C α)) * (X ^ 2 + C β * X + 1) =
          1 - C (u * (α - β) - 1) * (X ^ 2 + C α * X) := by
      simp only [C_sub, C_mul, C_1]
      ring
    rw [hpoly, hu, sub_self, map_zero, zero_mul, sub_zero]
  · rintro rfl hcop
    obtain ⟨a, b, hab⟩ := hcop
    have hdvd : (X ^ 2 + C α * X + 1 : K[X]) ∣ 1 := ⟨a + b, by
      calc (1 : K[X]) = a * (X ^ 2 + C α * X + 1) + b * (X ^ 2 + C α * X + 1) := hab.symm
        _ = (X ^ 2 + C α * X + 1) * (a + b) := by ring⟩
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    rw [Polynomial.natDegree_one] at hdeg
    have hdeg2 : (X ^ 2 + C α * X + 1 : K[X]).natDegree = 2 := by compute_degree!
    omega

private lemma coeff_alpha_eq_iff_dvd {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q)
    (ξ : HurwitzQuaternion) (c : ℤ) :
    (2 - ((tr ξ : ℤ) : ZMod p) ^ 2 * (q : ZMod p)⁻¹ : ZMod p) = ((2 - c : ℤ) : ZMod p) ↔
      (p : ℤ) ∣ c * (q : ℤ) - tr ξ ^ 2 := by
  have hq0 : (q : ZMod p) ≠ 0 := zmod_prime_ne_zero_cs hq hpq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · intro h
    have h1 : ((tr ξ : ℤ) : ZMod p) ^ 2 * (q : ZMod p)⁻¹ = (c : ZMod p) := by
      linear_combination -h
    have h2 : ((tr ξ : ℤ) : ZMod p) ^ 2 = (c : ZMod p) * (q : ZMod p) := by
      calc ((tr ξ : ℤ) : ZMod p) ^ 2
          = (((tr ξ : ℤ) : ZMod p) ^ 2 * (q : ZMod p)⁻¹) * (q : ZMod p) := by
              rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one]
        _ = (c : ZMod p) * (q : ZMod p) := by rw [h1]
    exact sub_eq_zero.mpr h2.symm
  · intro h
    have h2 : ((tr ξ : ℤ) : ZMod p) ^ 2 = (c : ZMod p) * (q : ZMod p) :=
      (sub_eq_zero.mp h).symm
    rw [h2, mul_assoc, mul_inv_cancel₀ hq0, mul_one]

/-- For an odd prime `p`, prime `q ≠ p`, and Hurwitz prime `ξ` of reduced norm `q` not congruent to
an integer modulo `p`, `ℓ_{ξ,p} = 2` if and only if `ξ` is pure modulo `p` (`tr ξ ≡ 0 (mod p)`). -/
theorem nonTrivialCycleLength_eq_two_iff {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = 2 ↔ IsPureMod p ξ := by
  have hp : p.Prime := Fact.out
  have hndvd2 : ¬ p ∣ 2 := fun h ↦
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  rw [nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic hp2 hq hpq ξ hξ hnc
    (by decide) (Or.inr hndvd2), Polynomial.cyclotomic_two]
  have hcop_iff : ¬ IsCoprime (charQuadPoly p q ξ) (X + 1 : (ZMod p)[X]) ↔
      (charQuadPoly p q ξ).eval (-1) = 0 := by
    constructor
    · intro hncop
      by_contra hne0
      apply hncop
      let u : ZMod p := ((charQuadPoly p q ξ).eval (-1))⁻¹
      have hu : u * (charQuadPoly p q ξ).eval (-1) = 1 := inv_mul_cancel₀ hne0
      obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr
        (show ((charQuadPoly p q ξ - C ((charQuadPoly p q ξ).eval (-1))).IsRoot (-1)) by
          simp [IsRoot.def])
      refine ⟨C u, -C u * g, ?_⟩
      have hg' : (X + 1 : (ZMod p)[X]) * g =
          charQuadPoly p q ξ - C ((charQuadPoly p q ξ).eval (-1)) := by
        simpa [sub_neg_eq_add] using hg.symm
      calc C u * charQuadPoly p q ξ + (-C u * g) * (X + 1)
          = C u * (charQuadPoly p q ξ - (X + 1) * g) := by ring
        _ = C u * C ((charQuadPoly p q ξ).eval (-1)) := by rw [hg']; ring
        _ = C (u * (charQuadPoly p q ξ).eval (-1)) := by rw [C_mul]
        _ = 1 := by rw [hu, C_1]
    · intro hev hcop
      obtain ⟨a, b, hab⟩ := hcop
      have heval := congrArg (Polynomial.eval (-1)) hab
      simp only [eval_add, eval_mul, hev, mul_zero, eval_X, eval_one, neg_add_cancel,
        add_zero] at heval
      exact zero_ne_one heval
  rw [hcop_iff, charQuadPoly_def]
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  have hq0 : (q : ZMod p) ≠ 0 := zmod_prime_ne_zero_cs hq hpq
  have heval : (-1 : ZMod p) ^ 2 + (2 - ((tr ξ : ℤ) : ZMod p) ^ 2 * (q : ZMod p)⁻¹) * (-1) + 1 =
      ((tr ξ : ℤ) : ZMod p) ^ 2 * (q : ZMod p)⁻¹ := by ring
  rw [heval, mul_eq_zero, inv_eq_zero, or_iff_left hq0, sq_eq_zero_iff,
    isPureMod_iff_re_modPRingHom_eq_zero p hp2]
  have htr : ((tr ξ : ℤ) : ZMod p) = 2 * (modPRingHom p hp2 ξ).re := by
    rw [← two_mul_re_modPRingHom p hp2 ξ]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hndvd2 hdvd
  rw [htr, mul_eq_zero, or_iff_right h2ne]

/-- For an odd prime `p`, prime `q ≠ p`, and Hurwitz prime `ξ` of reduced norm `q` not congruent to
an integer modulo `p`, `ℓ_{ξ,p} = 3` if and only if `p ∣ q - tr ξ ^ 2`. -/
theorem nonTrivialCycleLength_eq_three_iff {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = 3 ↔ (p : ℤ) ∣ (q : ℤ) - tr ξ ^ 2 := by
  have hp : p.Prime := Fact.out
  have htp : (3 : ℕ) = p ∨ ¬ p ∣ 3 := by
    by_cases hp3 : p = 3
    · exact Or.inl hp3.symm
    · exact Or.inr fun h ↦ hp3 ((Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left hp.ne_one)
  rw [nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic hp2 hq hpq ξ hξ hnc (by decide) htp,
    Polynomial.cyclotomic_three, charQuadPoly_def]
  have h3 : (X ^ 2 + X + 1 : (ZMod p)[X]) = X ^ 2 + C 1 * X + 1 := by simp
  rw [h3, not_isCoprime_quad_one_iff]
  have h1 : (1 : ZMod p) = ((2 - 1 : ℤ) : ZMod p) := by norm_num
  rw [h1, coeff_alpha_eq_iff_dvd hq hpq ξ 1, one_mul]

/-- For an odd prime `p`, prime `q ≠ p`, and Hurwitz prime `ξ` of reduced norm `q` not congruent to
an integer modulo `p`, `ℓ_{ξ,p} = 4` if and only if `p ∣ 2 * q - tr ξ ^ 2`. -/
theorem nonTrivialCycleLength_eq_four_iff {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = 4 ↔ (p : ℤ) ∣ 2 * (q : ℤ) - tr ξ ^ 2 := by
  have hp : p.Prime := Fact.out
  have hndvd4 : ¬ p ∣ 4 := by
    intro h
    have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one)
  rw [nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic hp2 hq hpq ξ hξ hnc
    (by decide) (Or.inr hndvd4)]
  have hcyc4 : Polynomial.cyclotomic 4 (ZMod p) = X ^ 2 + C 0 * X + 1 := by
    have h4 : (4 : ℕ) = 2 ^ (1 + 1) := rfl
    rw [h4, Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ]
    ring
  rw [hcyc4, charQuadPoly_def, not_isCoprime_quad_one_iff]
  have h0 : (0 : ZMod p) = ((2 - 2 : ℤ) : ZMod p) := by norm_num
  rw [h0, coeff_alpha_eq_iff_dvd hq hpq ξ 2]

/-- For an odd prime `p ≠ 3`, prime `q ≠ p`, and Hurwitz prime `ξ` of reduced norm `q` not congruent
to an integer modulo `p`, `ℓ_{ξ,p} = 6` if and only if `p ∣ 3 * q - tr ξ ^ 2`. -/
theorem nonTrivialCycleLength_eq_six_iff {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = 6 ↔ (p : ℤ) ∣ 3 * (q : ℤ) - tr ξ ^ 2 := by
  have hp : p.Prime := Fact.out
  have hndvd6 : ¬ p ∣ 6 := by
    intro h
    rcases hp.dvd_mul.mp (show p ∣ 2 * 3 by simpa using h) with h2 | h3
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
    · exact hp3 ((Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp.ne_one)
  rw [nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic hp2 hq hpq ξ hξ hnc
    (by decide) (Or.inr hndvd6), Polynomial.cyclotomic_six, charQuadPoly_def]
  have h6 : (X ^ 2 - X + 1 : (ZMod p)[X]) = X ^ 2 + C (-1) * X + 1 := by
    simp only [map_neg, map_one]; ring
  rw [h6, not_isCoprime_quad_one_iff]
  have hm1 : (-1 : ZMod p) = ((2 - 3 : ℤ) : ZMod p) := by norm_num
  rw [hm1, coeff_alpha_eq_iff_dvd hq hpq ξ 3]

/-- Counterexample showing that `p ≠ 3` cannot be omitted in the length-`6` criterion: at `p = 3`,
`q = 5`, and `ξ = 2i + j`, we have `3 ∣ 3 * 5 - tr ξ ^ 2`, yet `ℓ_{ξ,3} = 2 ≠ 6`. -/
theorem counterexample_corollary5_p3 :
    let ξ := lipschitzToHurwitz ⟨0, 2, 1, 0⟩
    have hξ : ξ.normSq = (5 : ℤ) := by decide
    have hnc : ¬ CongruentToIntMod 3 ξ := by
      rw [congruentToIntMod_iff_modPRingHom_im 3 (by decide)]
      simp only [ξ, modPRingHom_lipschitzToHurwitz]
      decide
    (3 : ℤ) ∣ 3 * (5 : ℤ) - tr ξ ^ 2 ∧
      nonTrivialCycleLength (p := 3) (q := 5)
        (by decide) (by decide) (by decide) ξ hξ hnc = 2 := by
  intro ξ hξ hnc
  refine ⟨by decide, ?_⟩
  rw [nonTrivialCycleLength_eq_two_iff]
  decide

/-- Cycle-type decomposition when `ℓ_{ξ,p} = 4`: `τ_{ξ,p}` has `2` fixed points and `(p - 1) / 4`
cycles of length `4` when `p ≡ 1 (mod 4)`, and `0` fixed points and `(p + 1) / 4` cycles of length
`4` when `p ≡ 3 (mod 4)`. -/
theorem cycleType_of_nonTrivialCycleLength_eq_four {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ)
    (hℓ4 : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = 4) :
    let τ := metacommutationPerm Fact.out hq hpq ξ hξ
    (p % 4 = 1 ∧ (Finset.univ.filter fun x ↦ τ x = x).card = 2 ∧
      τ.cycleType = Multiset.replicate ((p - 1) / 4) 4) ∨
    (p % 4 = 3 ∧ (Finset.univ.filter fun x ↦ τ x = x).card = 0 ∧
      τ.cycleType = Multiset.replicate ((p + 1) / 4) 4) := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨_, _, hcases⟩ := cycleType_metacommutationPerm_eq_replicate hp2 hq hpq ξ hξ hnc
  rcases hcases with ⟨hℓp, _, _, _⟩ | ⟨hdvd, _, hct, hfix⟩ | ⟨hdvd, _, hct, hfix⟩
  · have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ (Fact.out : p.Prime)) (by decide)
    omega
  · left
    rw [hℓ4] at hdvd hct
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨by omega, hfix, hct⟩
  · right
    rw [hℓ4] at hdvd hct
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨by omega, hfix, hct⟩

/-- Length-`5` criterion: for an odd prime `p`, prime `q ≠ p`, and Hurwitz prime `ξ` of reduced norm
`q` not congruent to an integer modulo `p`, `ℓ_{ξ,p} = 5` if and only if `α ^ 2 - α - 1 = 0` in
`ZMod p`, where `α = 2 - tr ξ ^ 2 * q⁻¹`. -/
theorem nonTrivialCycleLength_eq_five_iff {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    let α : ZMod p := 2 - ((tr ξ : ℤ) : ZMod p) ^ 2 * (q : ZMod p)⁻¹
    nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = 5 ↔ α ^ 2 - α - 1 = 0 := by
  intro α
  have hp : p.Prime := Fact.out
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have htp : (5 : ℕ) = p ∨ ¬ p ∣ 5 := by
    by_cases hp5 : p = 5
    · exact Or.inl hp5.symm
    · exact Or.inr fun h ↦ hp5 ((Nat.dvd_prime Nat.prime_five).mp h |>.resolve_left hp.ne_one)
  rw [nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic hp2 hq hpq ξ hξ hnc (by decide) htp,
    Polynomial.cyclotomic_prime (ZMod p) 5, charQuadPoly_def]
  have hsum : (∑ i ∈ Finset.range 5, (X : (ZMod p)[X]) ^ i) =
      X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum]
  change ¬ IsCoprime (X ^ 2 + C α * X + 1) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ↔ α ^ 2 - α - 1 = 0
  have hid :
      (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod p)[X]) =
        (X ^ 2 + C (1 - α) * X + 1) * (X ^ 2 + C α * X + 1) +
          C (α ^ 2 - α - 1) * X ^ 2 := by
    simp only [C_sub, C_1, map_pow]
    ring
  constructor
  · intro hncop
    by_contra hne
    apply hncop
    let u : (ZMod p) := (α ^ 2 - α - 1)⁻¹
    have hu : u * (α ^ 2 - α - 1) = 1 := inv_mul_cancel₀ hne
    let A : (ZMod p)[X] :=
      (1 - C α * X) - (C α * X + C (α ^ 2 - 1)) * C u * (X ^ 2 + C (1 - α) * X + 1)
    let B : (ZMod p)[X] := (C α * X + C (α ^ 2 - 1)) * C u
    refine ⟨A, B, ?_⟩
    have hX2 : C u * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod p)[X]) -
        C u * (X ^ 2 + C (1 - α) * X + 1) * (X ^ 2 + C α * X + 1) = X ^ 2 := by
      rw [hid]
      have h1 : C u * C (α ^ 2 - α - 1) = (1 : (ZMod p)[X]) := by
        rw [← C_mul, hu, C_1]
      calc C u * ((X ^ 2 + C (1 - α) * X + 1) * (X ^ 2 + C α * X + 1) +
            C (α ^ 2 - α - 1) * X ^ 2) -
            C u * (X ^ 2 + C (1 - α) * X + 1) * (X ^ 2 + C α * X + 1)
          = (C u * C (α ^ 2 - α - 1)) * X ^ 2 := by ring
        _ = X ^ 2 := by rw [h1, one_mul]
    calc A * (X ^ 2 + C α * X + 1) + B * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
        = (1 - C α * X) * (X ^ 2 + C α * X + 1) +
            (C α * X + C (α ^ 2 - 1)) *
              (C u * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) -
                C u * (X ^ 2 + C (1 - α) * X + 1) * (X ^ 2 + C α * X + 1)) := by
            simp only [A, B]; ring
      _ = (1 - C α * X) * (X ^ 2 + C α * X + 1) +
            (C α * X + C (α ^ 2 - 1)) * X ^ 2 := by rw [hX2]
      _ = 1 := by
            simp only [C_sub, C_1, map_pow]
            ring
  · intro h0 hcop
    obtain ⟨a, b, hab⟩ := hcop
    rw [hid, h0, map_zero, zero_mul, add_zero] at hab
    have hdvd : (X ^ 2 + C α * X + 1 : (ZMod p)[X]) ∣ 1 :=
      ⟨a + b * (X ^ 2 + C (1 - α) * X + 1), by
        calc (1 : (ZMod p)[X]) =
              a * (X ^ 2 + C α * X + 1) +
                b * ((X ^ 2 + C (1 - α) * X + 1) * (X ^ 2 + C α * X + 1)) := hab.symm
          _ = (X ^ 2 + C α * X + 1) * (a + b * (X ^ 2 + C (1 - α) * X + 1)) := by ring⟩
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    rw [Polynomial.natDegree_one] at hdeg
    have hdeg2 : (X ^ 2 + C α * X + 1 : (ZMod p)[X]).natDegree = 2 := by compute_degree!
    omega

/-- For `p = 19` and `ξ = 1 + 2i + j + k` (reduced norm `q = 7`), the non-trivial cycles of
`τ_{ξ,19}` have length `5`. -/
theorem example_p19_q7_cycleLength_five :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    let ξ := lipschitzToHurwitz ⟨1, 2, 1, 1⟩
    have hξ : ξ.normSq = (7 : ℤ) := by decide
    have hnc : ¬ CongruentToIntMod 19 ξ := by
      rw [congruentToIntMod_iff_modPRingHom_im 19 (by decide)]
      simp only [ξ, modPRingHom_lipschitzToHurwitz]
      decide
    nonTrivialCycleLength (p := 19) (q := 7) (by decide) (by decide) (by decide) ξ hξ hnc = 5 := by
  intro _ ξ hξ hnc
  have h5 := nonTrivialCycleLength_eq_five_iff (p := 19) (q := 7) (by decide) (by decide)
    (by decide) ξ hξ hnc
  dsimp only at h5
  rw [h5]
  have hinv : ((7 : ℕ) : ZMod 19)⁻¹ = 11 := inv_eq_of_mul_eq_one_right (by decide)
  have htr : tr ξ = 2 := by simp [ξ]
  rw [htr, hinv]
  decide

private lemma zmod19_re_one_five_iff (x : ZMod 19) :
    (2 - (((2 : ℤ) : ZMod 19)) ^ 2 * x⁻¹) ^ 2 -
        (2 - (((2 : ℤ) : ZMod 19)) ^ 2 * x⁻¹) - 1 = 0 ↔
      x = 5 ∨ x = 7 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h19 : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  have hsq : (((2 : ℤ) : ZMod 19)) ^ 2 = 4 := by norm_num
  rw [hsq]
  have hfac : ∀ α : ZMod 19, α ^ 2 - α - 1 = 0 ↔ α = 5 ∨ α = 15 := by
    intro α
    have hpoly : α ^ 2 - α - 1 = (α - 5) * (α - 15) := by
      linear_combination (α - 4) * h19
    rw [hpoly, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [hfac]
  have hinv4 : (4 : ZMod 19)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by linear_combination h19)
  have hinv5 : (5 : ZMod 19)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by linear_combination h19)
  have hinv7 : (7 : ZMod 19)⁻¹ = 11 := inv_eq_of_mul_eq_one_right (by linear_combination 4 * h19)
  have hinv11 : (11 : ZMod 19)⁻¹ = 7 := inv_eq_of_mul_eq_one_right (by linear_combination 4 * h19)
  constructor
  · rintro (h | h)
    · have h1 : x⁻¹ = 4 := by
        have h2 : 5 * (2 - 4 * x⁻¹) = 5 * 5 := congrArg (5 * ·) h
        linear_combination -h2 - (x⁻¹ + 1) * h19
      exact Or.inl ((inv_inv x).symm.trans ((congrArg Inv.inv h1).trans hinv4))
    · have h1 : x⁻¹ = 11 := by
        have h2 : 5 * (2 - 4 * x⁻¹) = 5 * 15 := congrArg (5 * ·) h
        linear_combination -h2 - (x⁻¹ + 4) * h19
      exact Or.inr ((inv_inv x).symm.trans ((congrArg Inv.inv h1).trans hinv11))
  · rintro (rfl | rfl)
    · left; rw [hinv5]; linear_combination -h19
    · right; rw [hinv7]; linear_combination -3 * h19

/-- For `p = 19`, prime `q ≠ 19`, and a Hurwitz prime `ξ` of norm `q` with `Re(ξ) = 1`
(i.e. `tr ξ = 2`) not congruent to an integer modulo `19`, the condition `ℓ_{ξ,19} = 5` is
equivalent to `(q : ZMod 19) = 5 ∨ (q : ZMod 19) = 7` (corresponding to the two roots `5, 15`
of `α ^ 2 - α - 1 = 0` in `ZMod 19`), rather than only `q ≡ 7 (mod 19)` as claimed in the
source text. -/
theorem nonTrivialCycleLength_p19_re_one_eq_five_iff
    {q : ℕ} (hq : q.Prime) (hpq : 19 ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod 19 ξ) (htr : tr ξ = 2) :
    @nonTrivialCycleLength 19 q ⟨by decide⟩ (by decide) hq hpq ξ hξ hnc = 5 ↔
      (q : ZMod 19) = 5 ∨ (q : ZMod 19) = 7 := by
  have h5 := @nonTrivialCycleLength_eq_five_iff 19 q ⟨by decide⟩ (by decide) hq hpq ξ hξ hnc
  dsimp only at h5
  rw [h5, htr]
  exact zmod19_re_one_five_iff (q : ZMod 19)

/-- Counterexample to the worked-example equivalence claim (`MetaCycleStructure_08042025.tex`,
lines 420–423) for `p = 19, Re(ξ) = 1`: `ξ = 1 + 2i` has prime norm `q = 5 ≠ 19`, `Re(ξ) = 1`
(`tr ξ = 2`), `¬ CongruentToIntMod 19 ξ`, and `ℓ_{ξ,19} = 5`, while `(5 : ZMod 19) ≠ 7`. -/
theorem counterexample_p19_re_one_q5 :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    let ξ := lipschitzToHurwitz ⟨1, 2, 0, 0⟩
    have hξ : ξ.normSq = (5 : ℤ) := by decide
    have hnc : ¬ CongruentToIntMod 19 ξ := by
      rw [congruentToIntMod_iff_modPRingHom_im 19 (by decide)]
      simp only [ξ, modPRingHom_lipschitzToHurwitz]
      decide
    tr ξ = 2 ∧
      nonTrivialCycleLength (p := 19) (q := 5) (by decide) (by decide) (by decide) ξ hξ hnc = 5 ∧
      ((5 : ℕ) : ZMod 19) ≠ 7 := by
  intro _ ξ hξ hnc
  have htr : tr ξ = 2 := by simp [ξ]
  refine ⟨htr, ?_, by decide⟩
  exact (nonTrivialCycleLength_p19_re_one_eq_five_iff (q := 5)
    (by decide) (by decide) ξ hξ hnc htr).mpr (Or.inl (by decide))

/-- For `p = 19` and `ξ = 3 - 2i - 2j` (reduced norm `q = 17`),
`charQuadPoly 19 17 ξ = cyclotomic 3 (ZMod 19)` and `ℓ_{ξ,19} = 3`. -/
theorem example_p19_q17_cycleLength_three :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    let ξ := lipschitzToHurwitz ⟨3, -2, -2, 0⟩
    have hξ : ξ.normSq = (17 : ℤ) := by decide
    have hnc : ¬ CongruentToIntMod 19 ξ := by
      rw [congruentToIntMod_iff_modPRingHom_im 19 (by decide)]
      simp only [ξ, modPRingHom_lipschitzToHurwitz]
      decide
    charQuadPoly 19 17 ξ = Polynomial.cyclotomic 3 (ZMod 19) ∧
      nonTrivialCycleLength (p := 19) (q := 17)
        (by decide) (by decide) (by decide) ξ hξ hnc = 3 := by
  intro _ ξ hξ hnc
  have htr : tr ξ = 6 := by simp [ξ]
  refine ⟨?_, ?_⟩
  · rw [charQuadPoly_def, Polynomial.cyclotomic_three]
    have hinv : ((17 : ℕ) : ZMod 19)⁻¹ = 9 := inv_eq_of_mul_eq_one_right (by decide)
    have hcoeff : (2 - ((tr ξ : ℤ) : ZMod 19) ^ 2 * ((17 : ℕ) : ZMod 19)⁻¹ : ZMod 19) = 1 := by
      rw [htr, hinv]
      decide
    rw [hcoeff]
    simp
  · rw [nonTrivialCycleLength_eq_three_iff, htr]
    decide

/-! ### Part 3: Existence of Hurwitz primes with `ℓ_{ξ,p} = p` and distinct fixed points -/

private lemma exists_lipschitz_two_cycleLength_eq_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (q b c d : ℕ) (hq : q.Prime) (hpq : p ≠ q),
      ¬ p ∣ b ∧ 2 ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = q ∧
      ∀ (hξ : (lipschitzToHurwitz ⟨2, (b : ℤ), (c : ℤ), (d : ℤ)⟩).normSq = (q : ℤ))
        (hnc : ¬ CongruentToIntMod p (lipschitzToHurwitz ⟨2, (b : ℤ), (c : ℤ), (d : ℤ)⟩)),
        nonTrivialCycleLength hp2 hq hpq
          (lipschitzToHurwitz ⟨2, (b : ℤ), (c : ℤ), (d : ℤ)⟩) hξ hnc = p := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  let r := p % 8
  have hr_lt : r < 8 := Nat.mod_lt p (by decide)
  have hr_odd : r % 2 = 1 := by
    have h1 := Nat.odd_iff.mp hp_odd
    omega
  let s := if p ∣ r then r + 8 else r
  have hs_pos : 1 ≤ s := by
    dsimp [s]
    split_ifs <;> omega
  have hps_mod8 : (p * s) % 8 = 1 := by
    have hpr : (p * r) % 8 = (r * r) % 8 := by
      rw [Nat.mul_mod, Nat.mod_mod]
    have hrr : (r * r) % 8 = 1 := by
      interval_cases r <;> simp_all
    dsimp [s]
    split_ifs
    · rw [mul_add, Nat.add_mod, hpr, hrr]
      have : (p * 8) % 8 = 0 := Nat.mul_mod_left p 8
      omega
    · omega
  have hp_ndvd_s : ¬ p ∣ s := by
    dsimp [s]
    split_ifs with hpr
    · intro hps
      have hp8 : p ∣ 8 := (Nat.dvd_add_right hpr).mp hps
      have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using hp8)
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp2' |>.resolve_left hp.ne_one)
    · exact hpr
  have hs_odd : s % 2 = 1 := by
    dsimp [s]
    split_ifs <;> omega
  have hs_cop8 : s.Coprime 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.coprime_pow_right_iff (by decide)]
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hs_odd)
  have hs_cop_p : s.Coprime p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_s).symm
  let a₀ := 4 + p * s
  have ha₀_odd : a₀ % 2 = 1 := by omega
  have ha₀_cop8 : a₀.Coprime 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.coprime_pow_right_iff (by decide)]
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha₀_odd)
  have hp_ndvd_a₀ : ¬ p ∣ a₀ := by
    intro ha₀
    have hp4 : p ∣ 4 := (Nat.dvd_add_left (dvd_mul_right p s)).mp ha₀
    have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp2' |>.resolve_left hp.ne_one)
  have ha₀_cop_p2 : a₀.Coprime (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr hp_ndvd_a₀).symm.pow_right 2
  have ha₀_cop : a₀.Coprime (8 * p ^ 2) := ha₀_cop8.mul_right ha₀_cop_p2
  have hmod_ne0 : 8 * p ^ 2 ≠ 0 := (Nat.mul_pos (by decide) (pow_pos hp.pos 2)).ne'
  obtain ⟨q, hq_gt, hq, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq a₀ hmod_ne0 ha₀_cop
  have hpq : p ≠ q := by
    have : p < q := by
      have : p ≤ p * s := Nat.le_mul_of_pos_right p hs_pos
      omega
    exact this.ne
  have hdvd_sub : 8 * p ^ 2 ∣ q - a₀ :=
    (Nat.modEq_iff_dvd' hq_gt.le).mp hq_mod.symm
  obtain ⟨m, hm⟩ := hdvd_sub
  let N := p * (s + 8 * p * m)
  have hq_eq : q = 4 + N := by
    have hN_expand : N = p * s + 8 * p ^ 2 * m := by dsimp [N]; ring
    dsimp [a₀] at hm ⊢
    omega
  have hN_mod4 : N % 4 = 1 := by
    have hN_eq : N = p * s + 8 * (p ^ 2 * m) := by dsimp [N]; ring
    have hN_mod8 : N % 8 = 1 := by
      rw [hN_eq, Nat.add_mul_mod_self_left, hps_mod8]
    omega
  obtain ⟨x, y, z, hxyz⟩ := Nat.isSumThreeSquares_of_mod_four_eq_one hN_mod4
  have hnot_all : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
    rintro ⟨hx, hy, hz⟩
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    obtain ⟨z', rfl⟩ := hz
    have hp2_dvd : p ^ 2 ∣ N := ⟨x' ^ 2 + y' ^ 2 + z' ^ 2, by rw [← hxyz]; ring⟩
    have hp_dvd_sum : p ∣ s + 8 * p * m := by
      obtain ⟨t', ht'⟩ := hp2_dvd
      refine ⟨t', ?_⟩
      have hmul : p * (s + 8 * p * m) = p * (p * t') := by
        calc p * (s + 8 * p * m) = N := rfl
          _ = p ^ 2 * t' := ht'
          _ = p * (p * t') := by ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hps : p ∣ s := (Nat.dvd_add_left ⟨8 * m, by ring⟩).mp hp_dvd_sum
    exact hp_ndvd_s hps
  have hex_bcd : ∃ b c d : ℕ, ¬ p ∣ b ∧ b ^ 2 + c ^ 2 + d ^ 2 = N := by
    by_cases hx : p ∣ x
    · by_cases hy : p ∣ y
      · have hz : ¬ p ∣ z := fun hz ↦ hnot_all ⟨hx, hy, hz⟩
        exact ⟨z, x, y, hz, by linarith⟩
      · exact ⟨y, x, z, hy, by linarith⟩
    · exact ⟨x, y, z, hx, hxyz⟩
  obtain ⟨b, c, d, hb_ndvd, hbcd⟩ := hex_bcd
  refine ⟨q, b, c, d, hq, hpq, hb_ndvd, by omega, fun hξ hnc ↦ ?_⟩
  rw [nonTrivialCycleLength_eq_prime_iff hp2 hq hpq _ hξ hnc]
  have htr : tr (lipschitzToHurwitz ⟨2, (b : ℤ), (c : ℤ), (d : ℤ)⟩) = 4 := by
    simp
  rw [htr]
  refine ⟨-4 * ((s + 8 * p * m : ℕ) : ℤ), ?_⟩
  have hqZ : (q : ℤ) = 4 + (p : ℤ) * ((s + 8 * p * m : ℕ) : ℤ) := by
    exact_mod_cast hq_eq
  linarith

/-- For every odd rational prime `p`, there exist a rational prime `q ≠ p` and a Hurwitz prime `ξ`
of reduced norm `q` such that `τ_{ξ,p}` has a single fixed point and a single cycle of length `p`
(`ℓ_{ξ,p} = p`). -/
theorem exists_hurwitzPrime_nonTrivialCycleLength_eq_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (q : ℕ) (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
      (hnc : ¬ CongruentToIntMod p ξ),
      nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p := by
  obtain ⟨q, b, c, d, hq, hpq, hb_ndvd, hsum, hlen⟩ :=
    exists_lipschitz_two_cycleLength_eq_prime hp2
  let ξ := lipschitzToHurwitz ⟨2, (b : ℤ), (c : ℤ), (d : ℤ)⟩
  have hξ : ξ.normSq = (q : ℤ) := by
    rw [normSq_lipschitzToHurwitz, Quaternion.normSq_def']
    dsimp
    exact_mod_cast hsum
  have hnc : ¬ CongruentToIntMod p ξ := by
    rw [congruentToIntMod_iff_modPRingHom_im p hp2]
    rintro ⟨hi, _, _⟩
    simp only [ξ, modPRingHom_lipschitzToHurwitz] at hi
    exact hb_ndvd ((ZMod.natCast_eq_zero_iff b p).mp (by simpa using hi))
  exact ⟨q, hq, hpq, ξ, hξ, hnc, hlen hξ hnc⟩

private lemma re_test0_diff_neg_i (π₀ : ℍ[ℤ]) (b c d : ℤ) :
    scaledCoord (fixedTestQuat π₀ 0 * lipschitzToHurwitz π₀ * lipschitzToHurwitz ⟨2, b, c, d⟩) 0 -
      scaledCoord
        (fixedTestQuat π₀ 0 * lipschitzToHurwitz π₀ * lipschitzToHurwitz ⟨2, -b, c, d⟩) 0 =
        -2 * b * (π₀.re ^ 2 + π₀.imI ^ 2) := by
  simp only [fixedTestQuat_zero, ← map_mul, scaledCoord_lipschitzToHurwitz, Matrix.cons_val_zero,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

private lemma re_test1_diff_neg_j (π₀ : ℍ[ℤ]) (hj : π₀.imJ = 0) (b c d : ℤ) :
    scaledCoord (fixedTestQuat π₀ 1 * lipschitzToHurwitz π₀ * lipschitzToHurwitz ⟨2, b, c, d⟩) 0 -
      scaledCoord
        (fixedTestQuat π₀ 1 * lipschitzToHurwitz π₀ * lipschitzToHurwitz ⟨2, b, -c, d⟩) 0 =
        -2 * c * π₀.re ^ 2 := by
  simp only [fixedTestQuat_one, ← map_mul, scaledCoord_lipschitzToHurwitz, Matrix.cons_val_zero,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hj]
  ring

private lemma re_test1_diff_swap_neg (π₀ : ℍ[ℤ]) (hj : π₀.imJ = 0) (hk : π₀.imK = 0)
    (b c d : ℤ) :
    scaledCoord (fixedTestQuat π₀ 1 * lipschitzToHurwitz π₀ * lipschitzToHurwitz ⟨2, b, c, d⟩) 0 -
      scaledCoord
        (fixedTestQuat π₀ 1 * lipschitzToHurwitz π₀ * lipschitzToHurwitz ⟨2, -c, -b, d⟩) 0 =
        -(b + c) * π₀.re ^ 2 := by
  simp only [fixedTestQuat_one, ← map_mul, scaledCoord_lipschitzToHurwitz, Matrix.cons_val_zero,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hj, hk]
  ring

private lemma not_congruentToIntMod_lipschitz_of_imI {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a b c d : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    ¬ CongruentToIntMod p (lipschitzToHurwitz ⟨a, b, c, d⟩) := by
  rw [congruentToIntMod_iff_modPRingHom_im p hp2]
  rintro ⟨hi, _, _⟩
  simp only [modPRingHom_lipschitzToHurwitz, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
  exact hb hi

private lemma not_congruentToIntMod_lipschitz_of_imJ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a b c d : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ¬ CongruentToIntMod p (lipschitzToHurwitz ⟨a, b, c, d⟩) := by
  rw [congruentToIntMod_iff_modPRingHom_im p hp2]
  rintro ⟨_, hj, _⟩
  simp only [modPRingHom_lipschitzToHurwitz, ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
  exact hc hj

private lemma exists_unique_fixedPoint_of_cycleLength_eq_prime {p q : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ)
    (hℓ : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p) :
    ∃ x : HurwitzPrimeClass p,
      ∀ y : HurwitzPrimeClass p, metacommutationPerm Fact.out hq hpq ξ hξ y = y ↔ y = x := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, hcases⟩ := cycleType_metacommutationPerm_eq_replicate hp2 hq hpq ξ hξ hnc
  have hcard1 :
      (Finset.univ.filter fun x ↦ metacommutationPerm hp hq hpq ξ hξ x = x).card = 1 := by
    rcases hcases with ⟨_, _, _, hfix⟩ | ⟨hdvd, _, _, _⟩ | ⟨hdvd, _, _, _⟩
    · exact hfix
    · exfalso; rw [hℓ] at hdvd
      exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
        (Nat.sub_lt hp.pos Nat.one_pos) hdvd
    · exfalso; rw [hℓ] at hdvd
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hdvd)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
  refine ⟨x, fun y ↦ ?_⟩
  have hmem :
      (y ∈ Finset.univ.filter fun z ↦ metacommutationPerm hp hq hpq ξ hξ z = z) ↔ y = x := by
    rw [hx, Finset.mem_singleton]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem

/-- For every odd rational prime `p`, there exist Hurwitz primes `ξ` and `ξ'` (of the same reduced
norm `q ≠ p`) whose metacommutation permutations `τ_{ξ,p}` and `τ_{ξ',p}` both consist of one fixed
point and one `p`-cycle (`ℓ_{ξ,p} = ℓ_{ξ',p} = p`) and have distinct unique fixed points in
`HurwitzPrimeClass p`. -/
theorem exists_two_hurwitzPrimes_cycleLength_eq_prime_diff_fixedPoint
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (q : ℕ) (hq : q.Prime) (hpq : p ≠ q)
      (ξ ξ' : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) (hξ' : ξ'.normSq = (q : ℤ))
      (hnc : ¬ CongruentToIntMod p ξ) (hnc' : ¬ CongruentToIntMod p ξ'),
      nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p ∧
      nonTrivialCycleLength hp2 hq hpq ξ' hξ' hnc' = p ∧
      ∃ x x' : HurwitzPrimeClass p, x ≠ x' ∧
        (∀ y : HurwitzPrimeClass p, metacommutationPerm Fact.out hq hpq ξ hξ y = y ↔ y = x) ∧
        (∀ y : HurwitzPrimeClass p, metacommutationPerm Fact.out hq hpq ξ' hξ' y = y ↔ y = x') := by
  have hp : p.Prime := Fact.out
  obtain ⟨q, b, c, d, hq, hpq, hb_ndvd, hsum, hlen⟩ :=
    exists_lipschitz_two_cycleLength_eq_prime hp2
  have hbZ_ndvd : ¬ (p : ℤ) ∣ (b : ℤ) := fun h ↦ hb_ndvd (Int.ofNat_dvd.mp h)
  have hsumZ : (4 : ℤ) + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (q : ℤ) := by
    exact_mod_cast hsum
  let ξ := lipschitzToHurwitz ⟨2, (b : ℤ), (c : ℤ), (d : ℤ)⟩
  have hξ : ξ.normSq = (q : ℤ) := by
    rw [normSq_lipschitzToHurwitz, Quaternion.normSq_def']; dsimp; exact hsumZ
  have hnc : ¬ CongruentToIntMod p ξ :=
    not_congruentToIntMod_lipschitz_of_imI hp2 2 b c d hbZ_ndvd
  have hℓ : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p := hlen hξ hnc
  obtain ⟨π_cls, hπ_iff⟩ :=
    exists_unique_fixedPoint_of_cycleLength_eq_prime hp2 hq hpq ξ hξ hnc hℓ
  have hπ_fixed : metacommutationPerm hp hq hpq ξ hξ π_cls = π_cls := (hπ_iff π_cls).mpr rfl
  have hfinish : ∀ (ξ' : HurwitzQuaternion) (hξ' : ξ'.normSq = (q : ℤ))
      (hnc' : ¬ CongruentToIntMod p ξ'),
      nonTrivialCycleLength hp2 hq hpq ξ' hξ' hnc' = p →
      metacommutationPerm hp hq hpq ξ' hξ' π_cls ≠ π_cls →
      ∃ x x' : HurwitzPrimeClass p, x ≠ x' ∧
        (∀ y : HurwitzPrimeClass p, metacommutationPerm hp hq hpq ξ hξ y = y ↔ y = x) ∧
        (∀ y : HurwitzPrimeClass p, metacommutationPerm hp hq hpq ξ' hξ' y = y ↔ y = x') := by
    intro ξ' hξ' hnc' hℓ' hnotfix
    obtain ⟨π'_cls, hπ'_iff⟩ :=
      exists_unique_fixedPoint_of_cycleLength_eq_prime hp2 hq hpq ξ' hξ' hnc' hℓ'
    refine ⟨π_cls, π'_cls, fun heq ↦ hnotfix ((hπ'_iff π_cls).mpr heq), hπ_iff, hπ'_iff⟩
  obtain ⟨π₀, hπ₀_norm, hπ₀_re, hπ₀_eq⟩ :=
    exists_lipschitz_rep_with_re_ne_zero hp.ne_zero π_cls
  have hπ₀_fixed :
      metacommutationPerm hp hq hpq ξ hξ
        ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀_norm⟩⟧ =
      ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀_norm⟩⟧ := by
    rw [hπ₀_eq]; exact hπ_fixed
  have hξ_conds := (metacommutationPerm_fixed_iff_re_mul_dvd hp hp2 hq hpq π₀ hπ₀_norm
    ⟨2, (b : ℤ), (c : ℤ), (d : ℤ)⟩ (by rw [Quaternion.normSq_def']; dsimp; exact hsumZ)).mp
    hπ₀_fixed
  have htr_div : (p : ℤ) ∣ (4 : ℤ) ^ 2 - 4 * (q : ℤ) := by
    have htr_eq : tr ξ = 4 := by simp [ξ]
    have h1 := (nonTrivialCycleLength_eq_prime_iff hp2 hq hpq ξ hξ hnc).mp hℓ
    rwa [htr_eq] at h1
  have hℓ_of_re_two : ∀ (b' c' d' : ℤ)
      (hξ' : (lipschitzToHurwitz ⟨2, b', c', d'⟩).normSq = (q : ℤ))
      (hnc' : ¬ CongruentToIntMod p (lipschitzToHurwitz ⟨2, b', c', d'⟩)),
      nonTrivialCycleLength hp2 hq hpq (lipschitzToHurwitz ⟨2, b', c', d'⟩) hξ' hnc' = p := by
    intro b' c' d' hξ' hnc'
    rw [nonTrivialCycleLength_eq_prime_iff hp2 hq hpq _ hξ' hnc']
    have htr' : tr (lipschitzToHurwitz ⟨2, b', c', d'⟩) = 4 := by simp
    rw [htr']
    exact htr_div
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ndvd_neg2 : ¬ ((p : ℤ) ∣ (-2 : ℤ)) := by
    intro h2
    have h2' : (p : ℤ) ∣ (2 : ℤ) := by simpa using dvd_neg.mpr h2
    have h2N : p ∣ 2 := Int.ofNat_dvd.mp h2'
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2N |>.resolve_left hp.ne_one)
  let ξ₁ := lipschitzToHurwitz ⟨2, -(b : ℤ), (c : ℤ), (d : ℤ)⟩
  have hξ₁ : ξ₁.normSq = (q : ℤ) := by
    rw [normSq_lipschitzToHurwitz, Quaternion.normSq_def']; dsimp; linarith [neg_sq (b : ℤ)]
  have hnc₁ : ¬ CongruentToIntMod p ξ₁ :=
    not_congruentToIntMod_lipschitz_of_imI hp2 2 (-b) c d (by simpa using hbZ_ndvd)
  have hℓ₁ : nonTrivialCycleLength hp2 hq hpq ξ₁ hξ₁ hnc₁ = p :=
    hℓ_of_re_two (-b) c d hξ₁ hnc₁
  by_cases hfix₁ : metacommutationPerm hp hq hpq ξ₁ hξ₁ π_cls = π_cls
  · have hπ₀_fixed₁ :
        metacommutationPerm hp hq hpq ξ₁ hξ₁
          ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀_norm⟩⟧ =
        ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀_norm⟩⟧ := by
      rw [hπ₀_eq]; exact hfix₁
    have hξ₁_conds := (metacommutationPerm_fixed_iff_re_mul_dvd hp hp2 hq hpq π₀ hπ₀_norm
      ⟨2, -(b : ℤ), (c : ℤ), (d : ℤ)⟩
      (by rw [Quaternion.normSq_def']; dsimp; linarith [neg_sq (b : ℤ)])).mp hπ₀_fixed₁
    have hdvd_diff0 : (p : ℤ) ∣ -2 * (b : ℤ) * (π₀.re ^ 2 + π₀.imI ^ 2) := by
      rw [← re_test0_diff_neg_i π₀ b c d]
      exact dvd_sub (hξ_conds 0) (hξ₁_conds 0)
    have hdvd_sum01 : (p : ℤ) ∣ π₀.re ^ 2 + π₀.imI ^ 2 := by
      rcases hpZ.dvd_mul.mp hdvd_diff0 with h2b | hsum01
      · exfalso
        rcases hpZ.dvd_mul.mp h2b with h2 | hb
        · exact hp_ndvd_neg2 h2
        · exact hbZ_ndvd hb
      · exact hsum01
    have hnorm_π₀ : π₀.re ^ 2 + π₀.imI ^ 2 + π₀.imJ ^ 2 + π₀.imK ^ 2 = (p : ℤ) := by
      have hn := hπ₀_norm
      rw [Quaternion.normSq_def'] at hn
      exact hn
    have hre_sq_pos : 0 < π₀.re ^ 2 := sq_pos_of_ne_zero hπ₀_re
    have hsum01_eq_p : π₀.re ^ 2 + π₀.imI ^ 2 = (p : ℤ) := by
      obtain ⟨k01, hk01⟩ := hdvd_sum01
      have hk_pos : 1 ≤ k01 := by
        by_contra hk0
        have hk_le : k01 ≤ 0 := by omega
        have hnonpos : (p : ℤ) * k01 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) hk_le
        nlinarith [sq_nonneg π₀.imI]
      have hk_le1 : k01 ≤ 1 := by
        by_contra hk2
        have hk_ge2 : 2 ≤ k01 := by omega
        have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
        have hgt : 2 * (p : ℤ) ≤ (p : ℤ) * k01 := by nlinarith
        nlinarith [sq_nonneg π₀.imJ, sq_nonneg π₀.imK]
      have hk1 : k01 = 1 := by omega
      rw [hk01, hk1, mul_one]
    have hπ₀_imJ : π₀.imJ = 0 := by nlinarith [sq_nonneg π₀.imJ, sq_nonneg π₀.imK]
    have hπ₀_imK : π₀.imK = 0 := by nlinarith [sq_nonneg π₀.imJ, sq_nonneg π₀.imK]
    have hp_ndvd_re_sq : ¬ ((p : ℤ) ∣ π₀.re ^ 2) := by
      intro hdvd_re2
      have hdvd_re : (p : ℤ) ∣ π₀.re := hpZ.dvd_of_dvd_pow hdvd_re2
      obtain ⟨r0, hr0⟩ := hdvd_re
      have hr0_ne : r0 ≠ 0 := fun h0 ↦ hπ₀_re (by simp [hr0, h0])
      have hr0_sq : 1 ≤ r0 ^ 2 := by rcases lt_or_gt_of_ne hr0_ne with hlt | hgt <;> nlinarith
      have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr hp.two_le
      have hp2_le : (p : ℤ) ^ 2 ≤ π₀.re ^ 2 := by rw [hr0, mul_pow]; nlinarith
      nlinarith [sq_nonneg π₀.imI]
    by_cases hc_dvd : p ∣ c
    · have hcZ_dvd : (p : ℤ) ∣ (c : ℤ) := Int.ofNat_dvd.mpr hc_dvd
      let ξ₃ := lipschitzToHurwitz ⟨2, -(c : ℤ), -(b : ℤ), (d : ℤ)⟩
      have hξ₃ : ξ₃.normSq = (q : ℤ) := by
        rw [normSq_lipschitzToHurwitz, Quaternion.normSq_def']; dsimp; linarith
      have hnc₃ : ¬ CongruentToIntMod p ξ₃ :=
        not_congruentToIntMod_lipschitz_of_imJ hp2 2 (-c) (-b) d (by simpa using hbZ_ndvd)
      have hℓ₃ : nonTrivialCycleLength hp2 hq hpq ξ₃ hξ₃ hnc₃ = p :=
        hℓ_of_re_two (-c) (-b) d hξ₃ hnc₃
      refine ⟨q, hq, hpq, ξ, ξ₃, hξ, hξ₃, hnc, hnc₃, hℓ, hℓ₃, hfinish ξ₃ hξ₃ hnc₃ hℓ₃ fun hx₃ ↦ ?_⟩
      have hπ₀_fixed₃ :
          metacommutationPerm hp hq hpq ξ₃ hξ₃
            ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀_norm⟩⟧ =
          ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀_norm⟩⟧ := by
        rw [hπ₀_eq]; exact hx₃
      have hξ₃_conds := (metacommutationPerm_fixed_iff_re_mul_dvd hp hp2 hq hpq π₀ hπ₀_norm
        ⟨2, -(c : ℤ), -(b : ℤ), (d : ℤ)⟩
        (by rw [Quaternion.normSq_def']; dsimp; linarith)).mp
        hπ₀_fixed₃
      have hdvd_diff1 : (p : ℤ) ∣ -((b : ℤ) + (c : ℤ)) * π₀.re ^ 2 := by
        rw [← re_test1_diff_swap_neg π₀ hπ₀_imJ hπ₀_imK b c d]
        exact dvd_sub (hξ_conds 1) (hξ₃_conds 1)
      rcases hpZ.dvd_mul.mp hdvd_diff1 with hbc | hre2
      · have hbc' : (p : ℤ) ∣ (b : ℤ) + (c : ℤ) := by simpa using dvd_neg.mpr hbc
        exact hbZ_ndvd ((dvd_add_left hcZ_dvd).mp hbc')
      · exact hp_ndvd_re_sq hre2
    · have hcZ_ndvd : ¬ (p : ℤ) ∣ (c : ℤ) := fun h ↦ hc_dvd (Int.ofNat_dvd.mp h)
      let ξ₂ := lipschitzToHurwitz ⟨2, (b : ℤ), -(c : ℤ), (d : ℤ)⟩
      have hξ₂ : ξ₂.normSq = (q : ℤ) := by
        rw [normSq_lipschitzToHurwitz, Quaternion.normSq_def']; dsimp; linarith [neg_sq (c : ℤ)]
      have hnc₂ : ¬ CongruentToIntMod p ξ₂ :=
        not_congruentToIntMod_lipschitz_of_imI hp2 2 b (-c) d hbZ_ndvd
      have hℓ₂ : nonTrivialCycleLength hp2 hq hpq ξ₂ hξ₂ hnc₂ = p :=
        hℓ_of_re_two b (-c) d hξ₂ hnc₂
      refine ⟨q, hq, hpq, ξ, ξ₂, hξ, hξ₂, hnc, hnc₂, hℓ, hℓ₂, hfinish ξ₂ hξ₂ hnc₂ hℓ₂ fun hx₂ ↦ ?_⟩
      have hπ₀_fixed₂ :
          metacommutationPerm hp hq hpq ξ₂ hξ₂
            ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀_norm⟩⟧ =
          ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀_norm⟩⟧ := by
        rw [hπ₀_eq]; exact hx₂
      have hξ₂_conds := (metacommutationPerm_fixed_iff_re_mul_dvd hp hp2 hq hpq π₀ hπ₀_norm
        ⟨2, (b : ℤ), -(c : ℤ), (d : ℤ)⟩
        (by rw [Quaternion.normSq_def']; dsimp; linarith [neg_sq (c : ℤ)])).mp hπ₀_fixed₂
      have hdvd_diff1 : (p : ℤ) ∣ -2 * (c : ℤ) * π₀.re ^ 2 := by
        rw [← re_test1_diff_neg_j π₀ hπ₀_imJ b c d]
        exact dvd_sub (hξ_conds 1) (hξ₂_conds 1)
      rcases hpZ.dvd_mul.mp hdvd_diff1 with h2c | hre2
      · rcases hpZ.dvd_mul.mp h2c with h2 | hc
        · exact hp_ndvd_neg2 h2
        · exact hcZ_ndvd hc
      · exact hp_ndvd_re_sq hre2
  · exact ⟨q, hq, hpq, ξ, ξ₁, hξ, hξ₁, hnc, hnc₁, hℓ, hℓ₁, hfinish ξ₁ hξ₁ hnc₁ hℓ₁ hfix₁⟩

end Papers.arxiv_2504_08709
