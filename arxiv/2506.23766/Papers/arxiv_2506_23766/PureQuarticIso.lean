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
public import Papers.arxiv_2506_23766.IntegralBasis
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Squarefree

/-!
# Isomorphism Classification of Pure Quartic Fields

This file establishes the isomorphism classification of pure quartic number fields
`PureQuarticField (tripleValue a b c)` for triples `(a, b, c)` satisfying `IsTripleNorm`, proves
the uniqueness and existence of Funakura normal form representatives, and constructs the explicit
bijection between Funakura normal triples and isomorphism classes of pure quartic fields.

## Main declarations

* `Papers.arxiv_2506_23766.tripleValue_inj_of_isTripleNorm`: uniqueness of the
  `(a, b, c)` factorization of `m = a * b ^ 2 * c ^ 3` under `IsTripleNorm`.
* `Papers.arxiv_2506_23766.swapTriple`: the involution `(a, b, c) ↦ (sign a * c, b, |a|)`.
* `Papers.arxiv_2506_23766.pureQuarticField_ringEquiv_swap`: explicit ring isomorphism between
  `PureQuarticField (tripleValue a b c)` and its swapped counterpart.
* `Papers.arxiv_2506_23766.pureQuarticField_ringEquiv_iff`: full isomorphism classification of
  pure quartic fields parameterized by `IsTripleNorm`.
* `Papers.arxiv_2506_23766.isFunakuraNormal_ringEquiv_iff_eq`: uniqueness of Funakura normal
  form representatives up to field isomorphism.
* `Papers.arxiv_2506_23766.PureQuarticIsoClass`: quotient of `IsTripleNorm` triples by field
  isomorphism.
* `Papers.arxiv_2506_23766.funakuraNormalEquivIsoClass`: bijection between `IsFunakuraNormal`
  triples and `PureQuarticIsoClass`.

All results are proved under standard Lean axioms.
-/

public section

open Polynomial NumberField

namespace Papers.arxiv_2506_23766

/-! ### 1. Uniqueness of the `(a, b, c)` Factorization -/

private lemma squarefree_of_unit_mul {u x : ℤ} (hu : IsUnit u) (hx : Squarefree x) :
    Squarefree (u * x) := by
  rcases Int.isUnit_iff.mp hu with rfl | rfl
  · simpa using hx
  · intro y ⟨k, hk⟩
    exact hx y ⟨-k, by linarith⟩

private lemma factorization_le_one_of_squarefree {n : ℕ} (hsn : Squarefree n) (p : ℕ) :
    n.factorization p ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ n.factorization p := by omega
  have hp_ne : n.factorization p ≠ 0 := by omega
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hp_ne)
  have hdvd : p ^ 2 ∣ n := dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd n p)
  have hu : IsUnit p := hsn p (by simpa [sq] using hdvd)
  exact hp.ne_one (Nat.isUnit_iff.mp hu)

private lemma factorization_eq_zero_or_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) (p : ℕ) :
    m.factorization p = 0 ∨ n.factorization p = 0 := by
  by_contra h
  push Not at h
  obtain ⟨hm, hn⟩ := h
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hm)
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hm)
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hn)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)

private lemma natAbs_tripleValue (a b c : ℤ) :
    (tripleValue a b c).natAbs = a.natAbs * b.natAbs ^ 2 * c.natAbs ^ 3 := by
  rw [tripleValue_def]
  simp [Int.natAbs_mul, Int.natAbs_pow]

private lemma tripleValue_factorization_of_isTripleNorm {a b c : ℤ} (hT : IsTripleNorm a b c)
    (p : ℕ) :
    (tripleValue a b c).natAbs.factorization p =
      a.natAbs.factorization p + 2 * b.natAbs.factorization p +
        3 * c.natAbs.factorization p ∧
      a.natAbs.factorization p ≤ 1 ∧ b.natAbs.factorization p ≤ 1 ∧
      c.natAbs.factorization p ≤ 1 ∧
      (a.natAbs.factorization p = 0 ∨ b.natAbs.factorization p = 0) ∧
      (b.natAbs.factorization p = 0 ∨ c.natAbs.factorization p = 0) ∧
      (c.natAbs.factorization p = 0 ∨ a.natAbs.factorization p = 0) := by
  rcases (isTripleNorm_iff a b c).mp hT with
    ⟨hsa, hsb, hsc, hab, hbc, hca, hb, hc, ha0, _, _⟩
  have ha_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
  have hb_ne : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hc_ne : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  refine ⟨?_,
    factorization_le_one_of_squarefree (Int.squarefree_natAbs.mpr hsa) p,
    factorization_le_one_of_squarefree (Int.squarefree_natAbs.mpr hsb) p,
    factorization_le_one_of_squarefree (Int.squarefree_natAbs.mpr hsc) p,
    factorization_eq_zero_or_of_coprime (Int.isCoprime_iff_nat_coprime.mp hab) p,
    factorization_eq_zero_or_of_coprime (Int.isCoprime_iff_nat_coprime.mp hbc) p,
    factorization_eq_zero_or_of_coprime (Int.isCoprime_iff_nat_coprime.mp hca) p⟩
  rw [natAbs_tripleValue, Nat.factorization_mul (mul_ne_zero ha_ne (pow_ne_zero 2 hb_ne))
    (pow_ne_zero 3 hc_ne), Nat.factorization_mul ha_ne (pow_ne_zero 2 hb_ne),
    Nat.factorization_pow, Nat.factorization_pow]
  simp [Finsupp.add_apply, Finsupp.smul_apply]

/-- Uniqueness of the `(a, b, c)` factorization of `tripleValue a b c` under `IsTripleNorm`. -/
theorem tripleValue_inj_of_isTripleNorm {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hT₁ : IsTripleNorm a₁ b₁ c₁) (hT₂ : IsTripleNorm a₂ b₂ c₂)
    (heq : tripleValue a₁ b₁ c₁ = tripleValue a₂ b₂ c₂) :
    (a₁, b₁, c₁) = (a₂, b₂, c₂) := by
  have hfact : ∀ p : ℕ,
      a₁.natAbs.factorization p = a₂.natAbs.factorization p ∧
      b₁.natAbs.factorization p = b₂.natAbs.factorization p ∧
      c₁.natAbs.factorization p = c₂.natAbs.factorization p := fun p ↦ by
    have h1 := tripleValue_factorization_of_isTripleNorm hT₁ p
    have h2 := tripleValue_factorization_of_isTripleNorm hT₂ p
    have hm : (tripleValue a₁ b₁ c₁).natAbs.factorization p =
        (tripleValue a₂ b₂ c₂).natAbs.factorization p := by rw [heq]
    omega
  rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with ⟨_, _, _, _, _, _, hb₁, hc₁, ha₁0, _, _⟩
  rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, _, hb₂, hc₂, ha₂0, _, _⟩
  have hb_abs : b₁.natAbs = b₂.natAbs :=
    Nat.eq_of_factorization_eq (Int.natAbs_ne_zero.mpr (by omega))
      (Int.natAbs_ne_zero.mpr (by omega)) fun p ↦ (hfact p).2.1
  have hc_abs : c₁.natAbs = c₂.natAbs :=
    Nat.eq_of_factorization_eq (Int.natAbs_ne_zero.mpr (by omega))
      (Int.natAbs_ne_zero.mpr (by omega)) fun p ↦ (hfact p).2.2
  have hb_eq : b₁ = b₂ := by omega
  have hc_eq : c₁ = c₂ := by omega
  have ha_eq : a₁ = a₂ := by
    rw [tripleValue_def, tripleValue_def, hb_eq, hc_eq] at heq
    have hbc_ne : b₂ ^ 2 * c₂ ^ 3 ≠ 0 := by positivity
    apply mul_right_cancel₀ hbc_ne
    linear_combination heq
  exact Prod.ext ha_eq (Prod.ext hb_eq hc_eq)

/-! ### 2. The Swap Involution on Triples -/

/-- The involution `(a, b, c) ↦ (sign a * c, b, |a|)` swapping `a` and `c` while preserving the
sign of `a`. -/
def swapTriple (a b c : ℤ) : ℤ × ℤ × ℤ :=
  (Int.sign a * c, b, (a.natAbs : ℤ))

/-- Definitional equation for `swapTriple`. -/
theorem swapTriple_def (a b c : ℤ) :
    swapTriple a b c = (Int.sign a * c, b, (a.natAbs : ℤ)) := by
  rfl

private lemma isUnit_sign_of_ne_zero {a : ℤ} (ha : a ≠ 0) : IsUnit (Int.sign a) := by
  rcases Int.lt_or_gt_of_ne ha with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; exact isUnit_one.neg
  · rw [Int.sign_eq_one_of_pos h]; exact isUnit_one

private lemma sign_mul_natAbs_eq (a : ℤ) : Int.sign a * (a.natAbs : ℤ) = a :=
  Int.sign_mul_natAbs a

/-- `swapTriple` preserves `IsTripleNorm`. -/
theorem isTripleNorm_swap {a b c : ℤ} (hT : IsTripleNorm a b c) :
    IsTripleNorm (swapTriple a b c).1 (swapTriple a b c).2.1 (swapTriple a b c).2.2 := by
  rcases (isTripleNorm_iff a b c).mp hT with
    ⟨hsa, hsb, hsc, hab, hbc, hca, hb, hc, ha0, ha1c1, hm4⟩
  rw [swapTriple_def, isTripleNorm_iff]
  have hu : IsUnit (Int.sign a) := isUnit_sign_of_ne_zero ha0
  have hsign_val : Int.sign a = 1 ∨ Int.sign a = -1 := Int.isUnit_iff.mp hu
  have hsa' : Squarefree (Int.sign a * c) := squarefree_of_unit_mul hu hsc
  have hsc' : Squarefree (a.natAbs : ℤ) :=
    Int.squarefree_natAbs.mp (by rw [Int.natAbs_natCast]; exact Int.squarefree_natAbs.mpr hsa)
  have hcop_u : ∀ x : ℤ, IsCoprime (Int.sign a) x := fun x ↦ by
    rcases hsign_val with hs | hs
    · rw [hs]; exact isCoprime_one_left
    · rw [hs]; exact isCoprime_one_left.neg_left
  have hab' : IsCoprime (Int.sign a * c) b := (hcop_u b).mul_left hbc.symm
  have hbc' : IsCoprime b (a.natAbs : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (Int.isCoprime_iff_nat_coprime.mp hab).symm
  have hca' : IsCoprime (a.natAbs : ℤ) (Int.sign a * c) := by
    refine (hcop_u (a.natAbs : ℤ)).symm.mul_right ?_
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (Int.isCoprime_iff_nat_coprime.mp hca).symm
  have ha'_ne : Int.sign a * c ≠ 0 := mul_ne_zero hu.ne_zero (by omega)
  have hc'_pos : (0 : ℤ) < (a.natAbs : ℤ) := Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha0)
  have hnot11 : ¬ (Int.sign a * c = 1 ∧ (a.natAbs : ℤ) = 1) := by
    rintro ⟨h1, h2⟩
    rcases hsign_val with hs | hs
    · rw [hs, one_mul] at h1
      have ha1 : a = 1 := by
        have := sign_mul_natAbs_eq a; rw [hs, h2] at this; omega
      exact ha1c1 ⟨ha1, h1⟩
    · rw [hs] at h1; omega
  have hnot4 : tripleValue (Int.sign a * c) b (a.natAbs : ℤ) ≠ -4 := by
    intro h4
    rw [tripleValue_def] at h4
    have ha_le : (a.natAbs : ℤ) ≤ 1 := by
      by_contra hgt
      have h2 : (2 : ℤ) ≤ (a.natAbs : ℤ) := by omega
      have hcube : (8 : ℤ) ≤ (a.natAbs : ℤ) ^ 3 :=
        calc (8 : ℤ) = 2 ^ 3 := by norm_num
          _ ≤ (a.natAbs : ℤ) ^ 3 := pow_le_pow_left₀ (by decide) h2 3
      have hbc2 : (1 : ℤ) ≤ c * b ^ 2 := by nlinarith
      rcases hsign_val with hs | hs
      · rw [hs, one_mul] at h4; nlinarith
      · rw [hs] at h4; nlinarith
    have ha_abs1 : (a.natAbs : ℤ) = 1 := by omega
    rw [ha_abs1, one_pow, mul_one] at h4
    rcases hsign_val with hs | hs
    · rw [hs, one_mul] at h4; nlinarith
    · rw [hs] at h4
      have hcb2 : c * b ^ 2 = 4 := by linarith
      have hb_le : b ≤ 2 := by nlinarith
      rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
      · have hc4 : c = 4 := by linarith
        rw [hc4] at hsc
        exact TauCeti.Int.not_four_dvd_of_squarefree hsc dvd_rfl
      · have hc1 : c = 1 := by linarith
        have ha_neg1 : a = -1 := by
          have := sign_mul_natAbs_eq a; rw [hs, ha_abs1] at this; omega
        apply hm4
        rw [tripleValue_def, ha_neg1, hc1]; norm_num
  exact ⟨hsa', hsb, hsc', hab', hbc', hca', hb, hc'_pos, ha'_ne, hnot11, hnot4⟩

/-- `swapTriple` is an involution on triples satisfying `IsTripleNorm`. -/
theorem swapTriple_involutive {a b c : ℤ} (hT : IsTripleNorm a b c) :
    swapTriple (swapTriple a b c).1 (swapTriple a b c).2.1 (swapTriple a b c).2.2 =
      (a, b, c) := by
  rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, _, hc, ha0, _, _⟩
  rw [swapTriple_def, swapTriple_def]
  have hsign_c : Int.sign (Int.sign a * c) = Int.sign a := by
    rcases Int.lt_or_gt_of_ne ha0 with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      exact Int.sign_eq_neg_one_of_neg (by nlinarith)
    · rw [Int.sign_eq_one_of_pos h, one_mul]
      exact Int.sign_eq_one_of_pos hc
  have hnat_c : ((Int.sign a * c).natAbs : ℤ) = c := by
    have hu : (Int.sign a).natAbs = 1 := by
      rcases Int.isUnit_iff.mp (isUnit_sign_of_ne_zero ha0) with h | h <;> simp [h]
    rw [Int.natAbs_mul, hu, one_mul]
    omega
  refine Prod.ext ?_ (Prod.ext rfl hnat_c)
  rw [hsign_c]
  exact sign_mul_natAbs_eq a

/-- Cubic identity relating `tripleValue a b c` to its swapped triple. -/
theorem tripleValue_cube_eq_swap (a b c : ℤ) :
    (tripleValue a b c) ^ 3 =
      tripleValue (swapTriple a b c).1 (swapTriple a b c).2.1 (swapTriple a b c).2.2 *
        (b * c ^ 2) ^ 4 := by
  rw [swapTriple_def, tripleValue_def, tripleValue_def]
  have hcube : Int.sign a * (a.natAbs : ℤ) ^ 3 = a ^ 3 := by
    have h1 : Int.sign a * (a.natAbs : ℤ) = a := sign_mul_natAbs_eq a
    have h2 : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
    calc Int.sign a * (a.natAbs : ℤ) ^ 3
        = (Int.sign a * (a.natAbs : ℤ)) * (a.natAbs : ℤ) ^ 2 := by ring
      _ = a * a ^ 2 := by rw [h1, h2]
      _ = a ^ 3 := by ring
  calc (a * b ^ 2 * c ^ 3) ^ 3
      = a ^ 3 * b ^ 6 * c ^ 9 := by ring
    _ = (Int.sign a * (a.natAbs : ℤ) ^ 3) * b ^ 6 * c ^ 9 := by rw [hcube]
    _ = Int.sign a * c * b ^ 2 * (a.natAbs : ℤ) ^ 3 * (b * c ^ 2) ^ 4 := by ring

/-! ### 3. Explicit Field Isomorphism for Swapped Triples -/

private lemma gammaGen_pow_four_eq_swap {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    gammaGen b c (tripleValue a b c) ^ 4 =
      AdjoinRoot.of (quarticPoly (tripleValue a b c))
        ((tripleValue (swapTriple a b c).1 (swapTriple a b c).2.1
          (swapTriple a b c).2.2 : ℚ)) := by
  have hbc : (b : ℚ) * (c : ℚ) ^ 2 ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hb) (pow_ne_zero 2 (Int.cast_ne_zero.mpr hc))
  rw [gammaGen_def]
  calc
    (betaGen (tripleValue a b c) ^ 3 *
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ) ^ 2)⁻¹) ^ 4
        = (betaGen (tripleValue a b c) ^ 4) ^ 3 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c))
              (((b : ℚ) * (c : ℚ) ^ 2)⁻¹ ^ 4) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, map_pow]
    _ = AdjoinRoot.of (quarticPoly (tripleValue a b c))
          (((tripleValue a b c : ℚ) ^ 3) * ((b : ℚ) * (c : ℚ) ^ 2)⁻¹ ^ 4) := by
          rw [betaGen_pow_four]
          change (AdjoinRoot.of (quarticPoly (tripleValue a b c)) (tripleValue a b c : ℚ)) ^ 3 *
            _ = _
          rw [← map_pow, ← map_mul]
    _ = AdjoinRoot.of (quarticPoly (tripleValue a b c))
          ((tripleValue (swapTriple a b c).1 (swapTriple a b c).2.1
            (swapTriple a b c).2.2 : ℚ)) := by
          congr 1
          have hcube : ((tripleValue a b c : ℚ) ^ 3) =
              ((tripleValue (swapTriple a b c).1 (swapTriple a b c).2.1
                (swapTriple a b c).2.2 : ℚ)) * ((b : ℚ) * (c : ℚ) ^ 2) ^ 4 := by
            exact_mod_cast tripleValue_cube_eq_swap a b c
          rw [hcube]
          field_simp [hbc]

private lemma gammaGen_cube {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    gammaGen b c (tripleValue a b c) ^ 3 =
      AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((a : ℚ) ^ 2 * (b : ℚ)) *
        betaGen (tripleValue a b c) := by
  calc gammaGen b c (tripleValue a b c) ^ 3
      = gammaGen b c (tripleValue a b c) ^ 2 * gammaGen b c (tripleValue a b c) := by ring
    _ = ((a * b : ℚ) : PureQuarticField (tripleValue a b c)) *
          (alphaGen b c (tripleValue a b c) * gammaGen b c (tripleValue a b c)) := by
        rw [gammaGen_sq hb hc, mul_assoc]
    _ = ((a * b : ℚ) : PureQuarticField (tripleValue a b c)) *
          (((a : ℚ) : PureQuarticField (tripleValue a b c)) * betaGen (tripleValue a b c)) := by
        rw [alphaGen_mul_gammaGen hb hc]
    _ = AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((a : ℚ) ^ 2 * (b : ℚ)) *
          betaGen (tripleValue a b c) := by
        rw [← mul_assoc, ← map_mul]
        congr 2
        ring

private noncomputable def swapAlgHomTo {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hb₂ : b₂ ≠ 0) (hc₂ : c₂ ≠ 0) (h : swapTriple a₂ b₂ c₂ = (a₁, b₁, c₁)) :
    PureQuarticField (tripleValue a₁ b₁ c₁) →ₐ[ℚ]
      PureQuarticField (tripleValue a₂ b₂ c₂) := by
  refine AdjoinRoot.liftAlgHom (quarticPoly (tripleValue a₁ b₁ c₁))
    (Algebra.ofId ℚ (PureQuarticField (tripleValue a₂ b₂ c₂)))
    (gammaGen b₂ c₂ (tripleValue a₂ b₂ c₂)) ?_
  rw [quarticPoly_def (tripleValue a₁ b₁ c₁), eval₂_sub, eval₂_X_pow, eval₂_C]
  have hpow := gammaGen_pow_four_eq_swap (a := a₂) hb₂ hc₂
  have hsw : tripleValue (swapTriple a₂ b₂ c₂).1 (swapTriple a₂ b₂ c₂).2.1
      (swapTriple a₂ b₂ c₂).2.2 = tripleValue a₁ b₁ c₁ := by
    rw [h]
  rw [hsw] at hpow
  exact sub_eq_zero.mpr hpow

private lemma swapAlgHomTo_comp {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (hc₁ : c₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h12 : swapTriple a₁ b₁ c₁ = (a₂, b₂, c₂)) (h21 : swapTriple a₂ b₂ c₂ = (a₁, b₁, c₁)) :
    (swapAlgHomTo hb₁ hc₁ h12).comp (swapAlgHomTo hb₂ hc₂ h21) =
      AlgHom.id ℚ (PureQuarticField (tripleValue a₁ b₁ c₁)) := by
  apply AdjoinRoot.algHom_ext
  have hroot1 :
      (swapAlgHomTo hb₂ hc₂ h21) (AdjoinRoot.root (quarticPoly (tripleValue a₁ b₁ c₁))) =
        gammaGen b₂ c₂ (tripleValue a₂ b₂ c₂) := by
    simp [swapAlgHomTo]
  have hroot2 : (swapAlgHomTo hb₁ hc₁ h12) (betaGen (tripleValue a₂ b₂ c₂)) =
      gammaGen b₁ c₁ (tripleValue a₁ b₁ c₁) := by
    rw [betaGen_def]; simp [swapAlgHomTo]
  have hof : ∀ q : ℚ,
      (swapAlgHomTo hb₁ hc₁ h12) (AdjoinRoot.of (quarticPoly (tripleValue a₂ b₂ c₂)) q) =
        AdjoinRoot.of (quarticPoly (tripleValue a₁ b₁ c₁)) q := fun q ↦
    (swapAlgHomTo hb₁ hc₁ h12).commutes q
  rw [AlgHom.comp_apply, AlgHom.id_apply, hroot1, gammaGen_def, map_mul, map_pow, hroot2, hof,
    gammaGen_cube hb₁ hc₁, mul_right_comm, ← map_mul]
  have hb₂_eq : b₂ = b₁ := by
    have := congrArg (fun t : ℤ × ℤ × ℤ ↦ t.2.1) h12.symm
    simpa [swapTriple_def] using this
  have hc₂_eq : c₂ = (a₁.natAbs : ℤ) := by
    have := congrArg (fun t : ℤ × ℤ × ℤ ↦ t.2.2) h12.symm
    simpa [swapTriple_def] using this
  have hprod : ((a₁ : ℚ) ^ 2 * (b₁ : ℚ)) * ((b₂ : ℚ) * (c₂ : ℚ) ^ 2)⁻¹ = 1 := by
    have hsq : (c₂ : ℤ) ^ 2 = a₁ ^ 2 := by rw [hc₂_eq, Int.natAbs_sq]
    have hsqQ : (c₂ : ℚ) ^ 2 = (a₁ : ℚ) ^ 2 := by exact_mod_cast hsq
    have hne : (a₁ : ℚ) ^ 2 * (b₁ : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr ha₁)) (Int.cast_ne_zero.mpr hb₁)
    rw [hb₂_eq, hsqQ]
    field_simp [hne]
  rw [hprod, map_one, one_mul, betaGen_def]

/-- Explicit ring isomorphism between `PureQuarticField (tripleValue a b c)` and
`PureQuarticField (tripleValue a' b' c')` where `(a', b', c') = swapTriple a b c`,
sending `β_m ↦ γ_{m'}`. -/
noncomputable def pureQuarticField_ringEquiv_swap {a b c : ℤ} (hT : IsTripleNorm a b c) :
    PureQuarticField (tripleValue a b c) ≃+*
      PureQuarticField
        (tripleValue (swapTriple a b c).1 (swapTriple a b c).2.1 (swapTriple a b c).2.2) := by
  have hT' := isTripleNorm_swap hT
  rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, hb, hc, ha0, _, _⟩
  rcases (isTripleNorm_iff _ _ _).mp hT' with ⟨_, _, _, _, _, _, hb', hc', ha0', _, _⟩
  have hb0 : b ≠ 0 := by omega
  have hc0 : c ≠ 0 := by omega
  have hb'0 : (swapTriple a b c).2.1 ≠ 0 := by omega
  have hc'0 : (swapTriple a b c).2.2 ≠ 0 := by omega
  have hinv := swapTriple_involutive hT
  refine (AlgEquiv.ofAlgHom
    (swapAlgHomTo hb'0 hc'0 hinv)
    (swapAlgHomTo hb0 hc0 rfl)
    (swapAlgHomTo_comp ha0' hb'0 hc'0 hb0 hc0 hinv rfl)
    (swapAlgHomTo_comp ha0 hb0 hc0 hb'0 hc'0 rfl hinv)).toRingEquiv

/-- Evaluating `pureQuarticField_ringEquiv_swap` on `betaGen` yields `gammaGen` of the swapped
triple. -/
@[simp]
theorem pureQuarticField_ringEquiv_swap_betaGen {a b c : ℤ} (hT : IsTripleNorm a b c) :
    pureQuarticField_ringEquiv_swap hT (betaGen (tripleValue a b c)) =
      gammaGen (swapTriple a b c).2.1 (swapTriple a b c).2.2
        (tripleValue (swapTriple a b c).1 (swapTriple a b c).2.1 (swapTriple a b c).2.2) := by
  rw [pureQuarticField_ringEquiv_swap, betaGen_def]
  simp [swapAlgHomTo]

/-! ### 4. Full Isomorphism Classification -/

/-- Any ring isomorphism between number fields preserves the field discriminant. -/
theorem discr_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) : NumberField.discr K = NumberField.discr L := by
  let eAlg : K ≃ₐ[ℚ] L :=
    { e with
      commutes' := fun q ↦ by
        change e (algebraMap ℚ K q) = algebraMap ℚ L q
        rw [eq_ratCast (algebraMap ℚ K) q, eq_ratCast (algebraMap ℚ L) q, map_ratCast] }
  exact NumberField.discr_eq_discr_of_algEquiv (K := K) eAlg

private lemma map_of_ringEquiv {m₁ m₂ : ℤ}
    [Fact (Irreducible (quarticPoly m₁))] [Fact (Irreducible (quarticPoly m₂))]
    (f : PureQuarticField m₁ ≃+* PureQuarticField m₂) (q : ℚ) :
    f (AdjoinRoot.of (quarticPoly m₁) q) = AdjoinRoot.of (quarticPoly m₂) q := by
  rw [eq_ratCast (AdjoinRoot.of (quarticPoly m₁)) q,
    eq_ratCast (AdjoinRoot.of (quarticPoly m₂)) q, map_ratCast]

private lemma rat_sq_eq_int_mul_sq_imp_zero {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1)
    {x y : ℚ} (h : x ^ 2 = (d : ℚ) * y ^ 2) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    have hx2 : x ^ 2 = 0 := by simpa using h
    exact ⟨sq_eq_zero_iff.mp hx2, rfl⟩
  · exfalso
    set q : ℚ := x / y
    have hq2 : q ^ 2 = (d : ℚ) := by
      rw [show q = x / y from rfl, div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hy)]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hnum_eq : ((q.num : ℤ) : ℚ) ^ 2 = (d : ℚ) * ((q.den : ℤ) : ℚ) ^ 2 := by
      have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hq, div_pow] at hq2
      calc ((q.num : ℤ) : ℚ) ^ 2
          = ((q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2) * (q.den : ℚ) ^ 2 := by
            field_simp [hden_ne]
        _ = (d : ℚ) * ((q.den : ℤ) : ℚ) ^ 2 := by rw [hq2]; push_cast; rfl
    have hZ : q.num ^ 2 = d * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum_eq
    have hcop : IsCoprime q.num (q.den : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
    have hden_unit : IsUnit ((q.den : ℤ) ^ 2) :=
      (hcop.symm.pow_left.pow_right).isUnit_of_dvd' dvd_rfl ⟨d, by rw [mul_comm, hZ]⟩
    have hden1 : q.den = 1 := by
      have h1 : (q.den : ℤ) ^ 2 = 1 := by
        rcases Int.isUnit_iff.mp hden_unit with h | h
        · exact h
        · nlinarith
      have : (q.den : ℤ) = 1 := by nlinarith [q.den_pos]
      omega
    rw [hden1, Nat.cast_one, one_pow, mul_one] at hZ
    have hnum_unit : IsUnit q.num := hsf q.num ⟨1, by rw [mul_one, ← sq, hZ]⟩
    have hnum_sq : q.num ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp hnum_unit with h | h <;> rw [h] <;> norm_num
    exact hd1 (hZ.symm.trans hnum_sq)

private lemma squarefree_mul_of_isTripleNorm {a b c : ℤ} (hT : IsTripleNorm a b c) :
    Squarefree (a * c) := by
  rcases (isTripleNorm_iff a b c).mp hT with ⟨hsa, _, hsc, _, _, hca, _, hc, ha0, _, _⟩
  intro x ⟨k, hk⟩
  by_contra hnu
  have ha_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
  have hc_ne : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hx_ne : x.natAbs ≠ 0 := by
    intro h0
    have hx0 : x = 0 := Int.natAbs_eq_zero.mp h0
    rw [hx0, zero_mul, zero_mul] at hk
    exact mul_ne_zero ha0 (by omega) hk
  have hx_ne1 : x.natAbs ≠ 1 := fun h ↦ hnu (Int.isUnit_iff_natAbs_eq.mpr h)
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx_ne1
  have hp2 : p ^ 2 ∣ a.natAbs * c.natAbs := by
    have hN : a.natAbs * c.natAbs = x.natAbs * x.natAbs * k.natAbs := by
      have := congrArg Int.natAbs hk
      simpa [Int.natAbs_mul, mul_assoc] using this
    obtain ⟨q, hq⟩ := hpx
    exact ⟨q ^ 2 * k.natAbs, by rw [hN, hq]; ring⟩
  have hfac_ge : 2 ≤ (a.natAbs * c.natAbs).factorization p := by
    obtain ⟨m, hm⟩ := hp2
    have hm_ne : m ≠ 0 := by
      rintro rfl; simp only [mul_zero] at hm; exact mul_ne_zero ha_ne hc_ne hm
    rw [hm, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul]
    omega
  rw [Nat.factorization_mul ha_ne hc_ne, Finsupp.add_apply] at hfac_ge
  have hfa := factorization_le_one_of_squarefree (Int.squarefree_natAbs.mpr hsa) p
  have hfc := factorization_le_one_of_squarefree (Int.squarefree_natAbs.mpr hsc) p
  have hcop := factorization_eq_zero_or_of_coprime (Int.isCoprime_iff_nat_coprime.mp hca.symm) p
  omega

private lemma ac_ne_one_of_isTripleNorm {a b c : ℤ} (hT : IsTripleNorm a b c) : a * c ≠ 1 := by
  rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, _, hc, _, ha1c1, _⟩
  intro h
  have hc_unit : IsUnit c := isUnit_iff_exists_inv'.mpr ⟨a, h⟩
  have hc1 : c = 1 := by rcases Int.isUnit_iff.mp hc_unit with h1 | h1 <;> omega
  rw [hc1, mul_one] at h
  exact ha1c1 ⟨h, hc1⟩

private lemma neg_ac_ne_one_of_not {a b c : ℤ} (hT : IsTripleNorm a b c)
    (hnot : ¬ (a = -1 ∧ c = 1)) : -(a * c) ≠ 1 := by
  rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, _, hc, _, _, _⟩
  intro h
  have h1 : (-a) * c = 1 := by linarith
  have hc_unit : IsUnit c := isUnit_iff_exists_inv'.mpr ⟨-a, h1⟩
  have hc1 : c = 1 := by rcases Int.isUnit_iff.mp hc_unit with h2 | h2 <;> omega
  rw [hc1, mul_one] at h1
  exact hnot ⟨by omega, hc1⟩

private lemma repr_sq_basisII {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (w : PureQuarticField (tripleValue a b c)) :
    let B := basisIIBasis (a := a) hb hc
    let w0 := B.repr w 0
    let w1 := B.repr w 1
    let w2 := B.repr w 2
    let w3 := B.repr w 3
    B.repr (w ^ 2) 0 = w0 ^ 2 + (a * c : ℚ) * w1 ^ 2 + 2 * (a * b * c : ℚ) * w2 * w3 ∧
    B.repr (w ^ 2) 1 = 2 * w0 * w1 + (b * c : ℚ) * w2 ^ 2 + (a * b : ℚ) * w3 ^ 2 ∧
    B.repr (w ^ 2) 2 = 2 * w0 * w2 + 2 * (a : ℚ) * w1 * w3 ∧
    B.repr (w ^ 2) 3 = 2 * w0 * w3 + 2 * (c : ℚ) * w1 * w2 := by
  dsimp only
  set B := basisIIBasis (a := a) hb hc
  set w0 := B.repr w 0
  set w1 := B.repr w 1
  set w2 := B.repr w 2
  set w3 := B.repr w 3
  have hB0 : B 0 = 1 := by rw [basisIIBasis_apply]; rfl
  have hB1 : B 1 = alphaGen b c (tripleValue a b c) := by rw [basisIIBasis_apply]; rfl
  have hB2 : B 2 = betaGen (tripleValue a b c) := by rw [basisIIBasis_apply]; rfl
  have hB3 : B 3 = gammaGen b c (tripleValue a b c) := by rw [basisIIBasis_apply]; rfl
  have hw : w = w0 • B 0 + w1 • B 1 + w2 • B 2 + w3 • B 3 := by
    have hsum := (B.sum_repr w).symm
    rw [Fin.sum_univ_four] at hsum
    simpa [w0, w1, w2, w3, add_assoc] using hsum
  have hsmul : ∀ (q : ℚ) (x : PureQuarticField (tripleValue a b c)),
      q • x = AdjoinRoot.of (quarticPoly (tripleValue a b c)) q * x := fun q x ↦ by
    rw [Algebra.smul_def]; rfl
  have hw2 : w ^ 2 =
      (w0 ^ 2 + (a * c : ℚ) * w1 ^ 2 + 2 * (a * b * c : ℚ) * w2 * w3) • B 0 +
      (2 * w0 * w1 + (b * c : ℚ) * w2 ^ 2 + (a * b : ℚ) * w3 ^ 2) • B 1 +
      (2 * w0 * w2 + 2 * (a : ℚ) * w1 * w3) • B 2 +
      (2 * w0 * w3 + 2 * (c : ℚ) * w1 * w2) • B 3 := by
    have h11 : B 1 * B 1 = AdjoinRoot.of (quarticPoly (tripleValue a b c)) (a * c : ℚ) := by
      rw [hB1, ← sq, alphaGen_sq hb hc]
    have h22 : B 2 * B 2 = AdjoinRoot.of (quarticPoly (tripleValue a b c)) (b * c : ℚ) * B 1 := by
      rw [hB2, ← sq, betaGen_sq_eq hb hc, hB1]
    have h33 : B 3 * B 3 = AdjoinRoot.of (quarticPoly (tripleValue a b c)) (a * b : ℚ) * B 1 := by
      rw [hB3, ← sq, gammaGen_sq hb hc, hB1]
    have h12 : B 1 * B 2 = AdjoinRoot.of (quarticPoly (tripleValue a b c)) (c : ℚ) * B 3 := by
      rw [hB1, hB2, alphaGen_mul_betaGen hc, hB3]
    have h13 : B 1 * B 3 = AdjoinRoot.of (quarticPoly (tripleValue a b c)) (a : ℚ) * B 2 := by
      rw [hB1, hB3, alphaGen_mul_gammaGen hb hc, hB2]
    have h23 : B 2 * B 3 = AdjoinRoot.of (quarticPoly (tripleValue a b c)) (a * b * c : ℚ) := by
      rw [hB2, hB3, betaGen_mul_gammaGen hb hc]
    let ι := AdjoinRoot.of (quarticPoly (tripleValue a b c))
    rw [hw]
    simp only [hsmul, hB0, mul_one]
    change (ι w0 + ι w1 * B 1 + ι w2 * B 2 + ι w3 * B 3) ^ 2 =
      ι (w0 ^ 2 + (a * c : ℚ) * w1 ^ 2 + 2 * (a * b * c : ℚ) * w2 * w3) +
      ι (2 * w0 * w1 + (b * c : ℚ) * w2 ^ 2 + (a * b : ℚ) * w3 ^ 2) * B 1 +
      ι (2 * w0 * w2 + 2 * (a : ℚ) * w1 * w3) * B 2 +
      ι (2 * w0 * w3 + 2 * (c : ℚ) * w1 * w2) * B 3
    calc
      (ι w0 + ι w1 * B 1 + ι w2 * B 2 + ι w3 * B 3) ^ 2
          = ι w0 ^ 2 + ι w1 ^ 2 * (B 1 * B 1) + ι w2 ^ 2 * (B 2 * B 2) +
              ι w3 ^ 2 * (B 3 * B 3) + 2 * ι w0 * ι w1 * B 1 + 2 * ι w0 * ι w2 * B 2 +
              2 * ι w0 * ι w3 * B 3 + 2 * ι w1 * ι w2 * (B 1 * B 2) +
              2 * ι w1 * ι w3 * (B 1 * B 3) + 2 * ι w2 * ι w3 * (B 2 * B 3) := by ring
      _ = ι w0 ^ 2 + ι w1 ^ 2 * ι (a * c : ℚ) + ι w2 ^ 2 * (ι (b * c : ℚ) * B 1) +
            ι w3 ^ 2 * (ι (a * b : ℚ) * B 1) + 2 * ι w0 * ι w1 * B 1 + 2 * ι w0 * ι w2 * B 2 +
            2 * ι w0 * ι w3 * B 3 + 2 * ι w1 * ι w2 * (ι (c : ℚ) * B 3) +
            2 * ι w1 * ι w3 * (ι (a : ℚ) * B 2) + 2 * ι w2 * ι w3 * ι (a * b * c : ℚ) := by
          rw [h11, h22, h33, h12, h13, h23]
      _ = _ := by
          simp only [map_add, map_mul, map_pow, map_ofNat]
          ring
  have hrep : ∀ (c0 c1 c2 c3 : ℚ) (i : Fin 4),
      B.repr (c0 • B 0 + c1 • B 1 + c2 • B 2 + c3 • B 3) i = ![c0, c1, c2, c3] i := by
    intro c0 c1 c2 c3 i
    simp only [map_add, map_smul, B.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    fin_cases i <;> simp
  rw [hw2]
  exact ⟨hrep _ _ _ _ 0, hrep _ _ _ _ 1, hrep _ _ _ _ 2, hrep _ _ _ _ 3⟩

private lemma quad_elem_classification {a b c : ℤ} (hT : IsTripleNorm a b c)
    (w : PureQuarticField (tripleValue a b c))
    (hsq : ∃ q : ℚ, w ^ 2 = AdjoinRoot.of (quarticPoly (tripleValue a b c)) q)
    (hnotq : ∀ q : ℚ, w ≠ AdjoinRoot.of (quarticPoly (tripleValue a b c)) q) :
    (∃ w₁ : ℚ, w = w₁ • alphaGen b c (tripleValue a b c)) ∨ (a = -1 ∧ c = 1) := by
  rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, hb, hc, _, _, _⟩
  have hb0 : b ≠ 0 := by omega
  have hc0 : c ≠ 0 := by omega
  set B := basisIIBasis (a := a) hb0 hc0
  set w0 := B.repr w 0
  set w1 := B.repr w 1
  set w2 := B.repr w 2
  set w3 := B.repr w 3
  obtain ⟨q, hq⟩ := hsq
  have hrep_q : ∀ i : Fin 4, i ≠ 0 → B.repr (w ^ 2) i = 0 := fun i hi ↦ by
    have hq' : w ^ 2 = q • B 0 := by
      rw [hq, basisIIBasis_apply, basisIIVec_zero, Algebra.smul_def, mul_one]; rfl
    rw [hq', map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hi), smul_zero]
  obtain ⟨_, h1, h2, h3⟩ := repr_sq_basisII (a := a) hb0 hc0 w
  have e1 : 2 * w0 * w1 + (b * c : ℚ) * w2 ^ 2 + (a * b : ℚ) * w3 ^ 2 = 0 := by
    rw [← h1]; exact hrep_q 1 (by decide)
  have e2 : 2 * w0 * w2 + 2 * (a : ℚ) * w1 * w3 = 0 := by
    rw [← h2]; exact hrep_q 2 (by decide)
  have e3 : 2 * w0 * w3 + 2 * (c : ℚ) * w1 * w2 = 0 := by
    rw [← h3]; exact hrep_q 3 (by decide)
  have hdet2 : (w0 ^ 2 - (a * c : ℚ) * w1 ^ 2) * w2 = 0 := by
    linear_combination (w0 / 2) * e2 - ((a : ℚ) * w1 / 2) * e3
  have hdet3 : (w0 ^ 2 - (a * c : ℚ) * w1 ^ 2) * w3 = 0 := by
    linear_combination (w0 / 2) * e3 - ((c : ℚ) * w1 / 2) * e2
  have hw_expand : w = w0 • B 0 + w1 • B 1 + w2 • B 2 + w3 • B 3 := by
    have hsum := (B.sum_repr w).symm
    rw [Fin.sum_univ_four] at hsum
    simpa [w0, w1, w2, w3, add_assoc] using hsum
  by_cases hdet : w0 ^ 2 - (a * c : ℚ) * w1 ^ 2 = 0
  · right
    have h01 : w0 = 0 ∧ w1 = 0 :=
      rat_sq_eq_int_mul_sq_imp_zero (squarefree_mul_of_isTripleNorm hT)
        (ac_ne_one_of_isTripleNorm hT) (x := w0) (y := w1) (by push_cast; linarith)
    rw [h01.1, h01.2] at e1
    have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
    have hcw2 : ((c : ℚ) * w2) ^ 2 = ((-(a * c) : ℤ) : ℚ) * w3 ^ 2 := by
      have hbc_cancel : (c : ℚ) * w2 ^ 2 + (a : ℚ) * w3 ^ 2 = 0 := by
        apply mul_left_cancel₀ hbQ
        linear_combination e1
      push_cast
      linear_combination (c : ℚ) * hbc_cancel
    by_contra hnot
    have hsf_neg : Squarefree (-(a * c)) := by
      simpa using squarefree_of_unit_mul isUnit_one.neg (squarefree_mul_of_isTripleNorm hT)
    have h23 := rat_sq_eq_int_mul_sq_imp_zero hsf_neg (neg_ac_ne_one_of_not hT hnot) hcw2
    have hw2_0 : w2 = 0 := (mul_eq_zero.mp h23.1).resolve_left hcQ
    have hw3_0 : w3 = 0 := h23.2
    apply hnotq 0
    rw [hw_expand, h01.1, h01.2, hw2_0, hw3_0]
    simp
  · left
    have hw2_0 : w2 = 0 := (mul_eq_zero.mp hdet2).resolve_left hdet
    have hw3_0 : w3 = 0 := (mul_eq_zero.mp hdet3).resolve_left hdet
    rw [hw2_0, hw3_0] at e1
    have h01 : w0 = 0 ∨ w1 = 0 := mul_eq_zero.mp (by linarith)
    rcases h01 with hw0_0 | hw1_0
    · refine ⟨w1, ?_⟩
      rw [hw_expand, hw0_0, hw2_0, hw3_0]
      simp [B, basisIIBasis_apply]
    · exfalso
      apply hnotq w0
      rw [hw_expand, hw1_0, hw2_0, hw3_0]
      simp [B, basisIIBasis_apply, Algebra.smul_def]

private lemma tripleValue_eq_of_rat_pow_four_mul {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hT₁ : IsTripleNorm a₁ b₁ c₁) (hT₂ : IsTripleNorm a₂ b₂ c₂)
    {q : ℚ} (hq : (tripleValue a₁ b₁ c₁ : ℚ) = q ^ 4 * (tripleValue a₂ b₂ c₂ : ℚ)) :
    tripleValue a₁ b₁ c₁ = tripleValue a₂ b₂ c₂ := by
  have hm₁_ne : tripleValue a₁ b₁ c₁ ≠ 0 := by
    rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with ⟨_, _, _, _, _, _, hb, hc, ha0, _, _⟩
    rw [tripleValue_def]
    exact mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero 2 (by omega))) (pow_ne_zero 3 (by omega))
  have hm₂_ne : tripleValue a₂ b₂ c₂ ≠ 0 := by
    rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, _, hb, hc, ha0, _, _⟩
    rw [tripleValue_def]
    exact mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero 2 (by omega))) (pow_ne_zero 3 (by omega))
  have hq_ne : q ≠ 0 := by
    rintro rfl
    have : (tripleValue a₁ b₁ c₁ : ℚ) = 0 := by simpa using hq
    exact hm₁_ne (Int.cast_eq_zero.mp this)
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hZ_rat : ((q.den : ℤ) : ℚ) ^ 4 * (tripleValue a₁ b₁ c₁ : ℚ) =
      ((q.num : ℤ) : ℚ) ^ 4 * (tripleValue a₂ b₂ c₂ : ℚ) := by
    have hq' : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq', div_pow] at hq
    calc ((q.den : ℤ) : ℚ) ^ 4 * (tripleValue a₁ b₁ c₁ : ℚ)
        = (q.den : ℚ) ^ 4 * ((q.num : ℚ) ^ 4 / (q.den : ℚ) ^ 4 * (tripleValue a₂ b₂ c₂ : ℚ)) := by
          rw [hq]; push_cast; rfl
      _ = ((q.num : ℤ) : ℚ) ^ 4 * (tripleValue a₂ b₂ c₂ : ℚ) := by
          field_simp [hden_ne]
  have hZ : (q.den : ℤ) ^ 4 * tripleValue a₁ b₁ c₁ = q.num ^ 4 * tripleValue a₂ b₂ c₂ := by
    exact_mod_cast hZ_rat
  have hN : q.den ^ 4 * (tripleValue a₁ b₁ c₁).natAbs =
      q.num.natAbs ^ 4 * (tripleValue a₂ b₂ c₂).natAbs := by
    have := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq_ne)
  have hfact_eq : ∀ p : ℕ, q.den.factorization p = q.num.natAbs.factorization p := fun p ↦ by
    have h1 := tripleValue_factorization_of_isTripleNorm hT₁ p
    have h2 := tripleValue_factorization_of_isTripleNorm hT₂ p
    have hm1_le : (tripleValue a₁ b₁ c₁).natAbs.factorization p ≤ 3 := by omega
    have hm2_le : (tripleValue a₂ b₂ c₂).natAbs.factorization p ≤ 3 := by omega
    have hfacN := congrArg (fun n : ℕ ↦ n.factorization p) hN
    rw [Nat.factorization_mul (pow_ne_zero 4 q.den_nz) (Int.natAbs_ne_zero.mpr hm₁_ne),
      Nat.factorization_mul (pow_ne_zero 4 hnum_ne) (Int.natAbs_ne_zero.mpr hm₂_ne),
      Nat.factorization_pow, Nat.factorization_pow] at hfacN
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfacN
    omega
  have hden_eq_num : q.den = q.num.natAbs :=
    Nat.eq_of_factorization_eq q.den_nz hnum_ne hfact_eq
  have hpow4 : (q.den : ℤ) ^ 4 = q.num ^ 4 := by
    have hsq : (q.num.natAbs : ℤ) ^ 2 = q.num ^ 2 := Int.natAbs_sq q.num
    rw [hden_eq_num]
    calc (q.num.natAbs : ℤ) ^ 4 = ((q.num.natAbs : ℤ) ^ 2) ^ 2 := by ring
      _ = (q.num ^ 2) ^ 2 := by rw [hsq]
      _ = q.num ^ 4 := by ring
  rw [hpow4] at hZ
  exact mul_left_cancel₀ (pow_ne_zero 4 (Rat.num_ne_zero.mpr hq_ne)) hZ

private lemma discTwoExp_neg_sq {b : ℤ} (hsb : Squarefree b) :
    (Odd b → discTwoExp (quarticTypeOf (tripleValue (-1) b 1)) = 8) ∧
    (Even b → discTwoExp (quarticTypeOf (tripleValue (-1) b 1)) = 2) := by
  have h4b : ¬ (4 : ℤ) ∣ b := TauCeti.Int.not_four_dvd_of_squarefree hsb
  have hb4 : b % 4 ≠ 0 := fun h ↦ h4b (Int.dvd_of_emod_eq_zero h)
  constructor
  · rintro ⟨k, rfl⟩
    have hm : tripleValue (-1) (2 * k + 1) 1 = -(2 * k + 1) ^ 2 := by
      rw [tripleValue_def]; ring
    have h8 : ¬ (8 : ℤ) ∣ tripleValue (-1) (2 * k + 1) 1 := by
      rw [hm]; intro ⟨t, ht⟩; ring_nf at ht; omega
    have hmod : tripleValue (-1) (2 * k + 1) 1 % 4 = 3 := by
      rw [hm]; ring_nf; omega
    have ht : quarticTypeOf (tripleValue (-1) (2 * k + 1) 1) = .II :=
      (quarticTypeOf_eq_iff_of_not_eight_dvd h8).2.1.mpr (Or.inr hmod)
    rw [ht, discTwoExp_II]
  · rintro ⟨k, hk⟩
    set s := k / 2
    have hk_eq : k = 2 * s + 1 := by omega
    have hm : tripleValue (-1) b 1 = -4 - 16 * (s * (s + 1)) := by
      rw [tripleValue_def, hk, hk_eq]; ring
    have hs_even : ∃ u : ℤ, s * (s + 1) = 2 * u := by
      rcases Int.even_or_odd s with ⟨u, hs⟩ | ⟨u, hs⟩
      · exact ⟨u * (2 * u + 1), by rw [hs]; ring⟩
      · exact ⟨(2 * u + 1) * (u + 1), by rw [hs]; ring⟩
    obtain ⟨u, hu⟩ := hs_even
    have hm' : tripleValue (-1) b 1 = -4 - 32 * u := by rw [hm, hu]; ring
    have h8 : ¬ (8 : ℤ) ∣ tripleValue (-1) b 1 := by
      rw [hm']; intro ⟨t, ht⟩; omega
    have hmod32 : tripleValue (-1) b 1 % 32 = 28 := by
      rw [hm']; omega
    have ht : quarticTypeOf (tripleValue (-1) b 1) = .V :=
      (quarticTypeOf_eq_iff_of_not_eight_dvd h8).2.2.2.2.mpr hmod32
    rw [ht, discTwoExp_V]

/-- Full isomorphism classification of pure quartic fields parameterized by `IsTripleNorm`:
two pure quartic fields `PureQuarticField (tripleValue a₁ b₁ c₁)` and
`PureQuarticField (tripleValue a₂ b₂ c₂)` are ring-isomorphic if and only if
`(a₁, b₁, c₁) = (a₂, b₂, c₂)` or `(a₁, b₁, c₁) = swapTriple a₂ b₂ c₂`. -/
theorem pureQuarticField_ringEquiv_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hT₁ : IsTripleNorm a₁ b₁ c₁) (hT₂ : IsTripleNorm a₂ b₂ c₂)
    [Fact (Irreducible (quarticPoly (tripleValue a₁ b₁ c₁)))]
    [Fact (Irreducible (quarticPoly (tripleValue a₂ b₂ c₂)))] :
    Nonempty (PureQuarticField (tripleValue a₁ b₁ c₁) ≃+*
      PureQuarticField (tripleValue a₂ b₂ c₂)) ↔
      (a₁, b₁, c₁) = (a₂, b₂, c₂) ∨ (a₁, b₁, c₁) = swapTriple a₂ b₂ c₂ := by
  constructor
  · rintro ⟨f⟩
    set m₁ := tripleValue a₁ b₁ c₁
    set m₂ := tripleValue a₂ b₂ c₂
    rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with
      ⟨_, hsb₁, _, _, _, _, hb₁_pos, hc₁_pos, ha₁0, _, _⟩
    rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with
      ⟨_, hsb₂, _, _, _, _, hb₂_pos, hc₂_pos, ha₂, _, _⟩
    have hb₁ : b₁ ≠ 0 := by omega
    have hc₁ : c₁ ≠ 0 := by omega
    have hb₂ : b₂ ≠ 0 := by omega
    have hc₂ : c₂ ≠ 0 := by omega
    have hof_inj₁ : Function.Injective (AdjoinRoot.of (quarticPoly m₁)) :=
      (AdjoinRoot.of (quarticPoly m₁)).injective
    have hof_inj₂ : Function.Injective (AdjoinRoot.of (quarticPoly m₂)) :=
      (AdjoinRoot.of (quarticPoly m₂)).injective
    by_cases hneg : a₂ = -1 ∧ c₂ = 1
    · rcases hneg with ⟨rfl, rfl⟩
      let u : PureQuarticField m₁ := f.symm (alphaGen b₂ 1 m₂)
      have hu2 : u ^ 2 = AdjoinRoot.of (quarticPoly m₁) (-1 : ℚ) := by
        have h2 : alphaGen b₂ 1 m₂ ^ 2 = AdjoinRoot.of (quarticPoly m₂) (-1 : ℚ) := by
          rw [alphaGen_sq hb₂ hc₂]
          change AdjoinRoot.of _ ((-1 : ℤ) * (1 : ℤ) : ℚ) = _
          norm_num
        calc u ^ 2 = f.symm (alphaGen b₂ 1 m₂ ^ 2) := (map_pow f.symm _ 2).symm
          _ = f.symm (AdjoinRoot.of (quarticPoly m₂) (-1 : ℚ)) := by rw [h2]
          _ = AdjoinRoot.of (quarticPoly m₁) (-1 : ℚ) := map_of_ringEquiv f.symm (-1)
      have hu_notq : ∀ q : ℚ, u ≠ AdjoinRoot.of (quarticPoly m₁) q := fun q hq ↦ by
        have hq2 : AdjoinRoot.of (quarticPoly m₁) (q ^ 2) =
            AdjoinRoot.of (quarticPoly m₁) (-1 : ℚ) := by
          rw [map_pow, ← hq, hu2]
        have : q ^ 2 = -1 := hof_inj₁ hq2
        nlinarith
      have ha₁c₁ : a₁ = -1 ∧ c₁ = 1 := by
        rcases quad_elem_classification hT₁ u ⟨-1, hu2⟩ hu_notq with ⟨u₁, hu₁⟩ | h
        · by_contra hnot
          have hu₁2 : AdjoinRoot.of (quarticPoly m₁) (-1 : ℚ) =
              AdjoinRoot.of (quarticPoly m₁) (u₁ ^ 2 * (a₁ * c₁ : ℚ)) := by
            rw [← hu2, hu₁, smul_pow, alphaGen_sq hb₁ hc₁, Algebra.smul_def]
            change AdjoinRoot.of _ (u₁ ^ 2) * AdjoinRoot.of _ (a₁ * c₁ : ℚ) = _
            rw [← map_mul]
          have hrat : (1 : ℚ) ^ 2 = ((-(a₁ * c₁) : ℤ) : ℚ) * u₁ ^ 2 := by
            have := hof_inj₁ hu₁2
            push_cast
            linarith
          have hsf_neg : Squarefree (-(a₁ * c₁)) := by
            simpa using squarefree_of_unit_mul isUnit_one.neg (squarefree_mul_of_isTripleNorm hT₁)
          have hzero := rat_sq_eq_int_mul_sq_imp_zero hsf_neg (neg_ac_ne_one_of_not hT₁ hnot) hrat
          norm_num at hzero
        · exact h
      rcases ha₁c₁ with ⟨rfl, rfl⟩
      have hF₁ : IsFunakuraNormal (-1) b₁ 1 :=
        (isFunakuraNormal_iff (-1) b₁ 1).mpr ⟨hT₁, by decide, odd_one, fun _ ↦ le_rfl⟩
      have hF₂ : IsFunakuraNormal (-1) b₂ 1 :=
        (isFunakuraNormal_iff (-1) b₂ 1).mpr ⟨hT₂, by decide, odd_one, fun _ ↦ le_rfl⟩
      have : NumberField (PureQuarticField (tripleValue (-1) b₁ 1)) :=
        numberField_pureQuarticField (tripleValue (-1) b₁ 1)
      have : NumberField (PureQuarticField (tripleValue (-1) b₂ 1)) :=
        numberField_pureQuarticField (tripleValue (-1) b₂ 1)
      have hdiscr := discr_eq_of_ringEquiv f
      rw [discr_pureQuarticField_of_isFunakuraNormal hF₁,
        discr_pureQuarticField_of_isFunakuraNormal hF₂] at hdiscr
      have hdiscr' : (2 : ℤ) ^ discTwoExp (quarticTypeOf (tripleValue (-1) b₁ 1)) * b₁ ^ 2 =
          (2 : ℤ) ^ discTwoExp (quarticTypeOf (tripleValue (-1) b₂ 1)) * b₂ ^ 2 := by
        linear_combination hdiscr
      have h4b₁ : ¬ (4 : ℤ) ∣ b₁ := TauCeti.Int.not_four_dvd_of_squarefree hsb₁
      have h4b₂ : ¬ (4 : ℤ) ∣ b₂ := TauCeti.Int.not_four_dvd_of_squarefree hsb₂
      have hb_eq : b₁ = b₂ := by
        rcases Int.even_or_odd b₁ with he₁ | ho₁ <;> rcases Int.even_or_odd b₂ with he₂ | ho₂
        · rw [(discTwoExp_neg_sq hsb₁).2 he₁, (discTwoExp_neg_sq hsb₂).2 he₂] at hdiscr'
          nlinarith
        · rw [(discTwoExp_neg_sq hsb₁).2 he₁, (discTwoExp_neg_sq hsb₂).1 ho₂] at hdiscr'
          obtain ⟨k, hk⟩ := he₁
          have hk_odd : k % 2 = 1 := by
            have : b₁ % 4 ≠ 0 := fun h ↦ h4b₁ (Int.dvd_of_emod_eq_zero h)
            omega
          have h16 : k ^ 2 = 16 * b₂ ^ 2 := by rw [hk] at hdiscr'; linarith
          have : k ^ 2 % 2 = 1 := by
            rw [show k = 2 * (k / 2) + 1 by omega]; ring_nf; omega
          omega
        · rw [(discTwoExp_neg_sq hsb₁).1 ho₁, (discTwoExp_neg_sq hsb₂).2 he₂] at hdiscr'
          obtain ⟨k, hk⟩ := he₂
          have hk_odd : k % 2 = 1 := by
            have : b₂ % 4 ≠ 0 := fun h ↦ h4b₂ (Int.dvd_of_emod_eq_zero h)
            omega
          have h16 : 16 * b₁ ^ 2 = k ^ 2 := by rw [hk] at hdiscr'; linarith
          have : k ^ 2 % 2 = 1 := by
            rw [show k = 2 * (k / 2) + 1 by omega]; ring_nf; omega
          omega
        · rw [(discTwoExp_neg_sq hsb₁).1 ho₁, (discTwoExp_neg_sq hsb₂).1 ho₂] at hdiscr'
          nlinarith
      exact Or.inl (by rw [hb_eq])
    · let z : PureQuarticField m₂ := f (betaGen m₁)
      let w : PureQuarticField m₂ := z ^ 2
      have hw2 : w ^ 2 = AdjoinRoot.of (quarticPoly m₂) (m₁ : ℚ) := by
        calc w ^ 2 = f (betaGen m₁ ^ 4) := by
              dsimp only [w, z]; rw [← pow_mul, map_pow]
          _ = f (AdjoinRoot.of (quarticPoly m₁) (m₁ : ℚ)) := by rw [betaGen_pow_four]
          _ = AdjoinRoot.of (quarticPoly m₂) (m₁ : ℚ) := map_of_ringEquiv f (m₁ : ℚ)
      have hw_notq : ∀ q : ℚ, w ≠ AdjoinRoot.of (quarticPoly m₂) q := fun q hq ↦ by
        have h1 : f (betaGen m₁ ^ 2) = f (AdjoinRoot.of (quarticPoly m₁) q) := by
          rw [map_pow, map_of_ringEquiv f q]; exact hq
        have h2 : betaGen m₁ ^ 2 = AdjoinRoot.of (quarticPoly m₁) q := f.injective h1
        set B₁ := basisIIBasis (a := a₁) hb₁ hc₁
        have hrep1 : B₁.repr (betaGen m₁ ^ 2) 1 = (b₁ * c₁ : ℚ) := by
          rw [betaGen_sq_eq hb₁ hc₁]
          have hB1 : alphaGen b₁ c₁ m₁ = B₁ 1 := by rw [basisIIBasis_apply]; rfl
          rw [hB1, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, B₁.repr_self,
            Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        have hrep2 : B₁.repr (AdjoinRoot.of (quarticPoly m₁) q) 1 = 0 := by
          have hB0 : AdjoinRoot.of (quarticPoly m₁) q = q • B₁ 0 := by
            rw [basisIIBasis_apply, basisIIVec_zero, Algebra.smul_def, mul_one]; rfl
          rw [hB0, map_smul, B₁.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr (by decide), smul_zero]
        rw [h2, hrep2] at hrep1
        have hbc1 : (b₁ * c₁ : ℚ) ≠ 0 :=
          mul_ne_zero (Int.cast_ne_zero.mpr hb₁) (Int.cast_ne_zero.mpr hc₁)
        exact hbc1 hrep1.symm
      have hw_alpha : ∃ w₁ : ℚ, w = w₁ • alphaGen b₂ c₂ m₂ :=
        (quad_elem_classification hT₂ w ⟨(m₁ : ℚ), hw2⟩ hw_notq).resolve_right hneg
      obtain ⟨w₁, hw₁⟩ := hw_alpha
      set B₂ := basisIIBasis (a := a₂) hb₂ hc₂
      set x0 := B₂.repr z 0
      set x1 := B₂.repr z 1
      set x2 := B₂.repr z 2
      set x3 := B₂.repr z 3
      have hz_expand : z = x0 • B₂ 0 + x1 • B₂ 1 + x2 • B₂ 2 + x3 • B₂ 3 := by
        have hsum := (B₂.sum_repr z).symm
        rw [Fin.sum_univ_four] at hsum
        simpa [x0, x1, x2, x3, add_assoc] using hsum
      have hrep_z2 : ∀ i : Fin 4, i ≠ 1 → B₂.repr (z ^ 2) i = 0 := fun i hi ↦ by
        have hB1 : alphaGen b₂ c₂ m₂ = B₂ 1 := by rw [basisIIBasis_apply]; rfl
        change B₂.repr w i = 0
        rw [hw₁, hB1, map_smul, B₂.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hi), smul_zero]
      obtain ⟨e0', _, e2', e3'⟩ := repr_sq_basisII (a := a₂) hb₂ hc₂ z
      have e0 : x0 ^ 2 + (a₂ * c₂ : ℚ) * x1 ^ 2 + 2 * (a₂ * b₂ * c₂ : ℚ) * x2 * x3 = 0 := by
        rw [← e0']; exact hrep_z2 0 (by decide)
      have e2 : 2 * x0 * x2 + 2 * (a₂ : ℚ) * x1 * x3 = 0 := by
        rw [← e2']; exact hrep_z2 2 (by decide)
      have e3 : 2 * x0 * x3 + 2 * (c₂ : ℚ) * x1 * x2 = 0 := by
        rw [← e3']; exact hrep_z2 3 (by decide)
      have hdet2 : (x0 ^ 2 - (a₂ * c₂ : ℚ) * x1 ^ 2) * x2 = 0 := by
        linear_combination (x0 / 2) * e2 - ((a₂ : ℚ) * x1 / 2) * e3
      have hdet3 : (x0 ^ 2 - (a₂ * c₂ : ℚ) * x1 ^ 2) * x3 = 0 := by
        linear_combination (x0 / 2) * e3 - ((c₂ : ℚ) * x1 / 2) * e2
      have hx23_ne : x2 ≠ 0 ∨ x3 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        rw [hboth.1, hboth.2] at e0
        have hsf_neg : Squarefree (-(a₂ * c₂)) := by
          simpa using squarefree_of_unit_mul isUnit_one.neg (squarefree_mul_of_isTripleNorm hT₂)
        have h01 := rat_sq_eq_int_mul_sq_imp_zero hsf_neg (neg_ac_ne_one_of_not hT₂ hneg)
          (x := x0) (y := x1) (by push_cast; linarith)
        have hz0 : z = 0 := by
          rw [hz_expand, h01.1, h01.2, hboth.1, hboth.2]; simp
        have hm₁0 : AdjoinRoot.of (quarticPoly m₂) (m₁ : ℚ) = 0 := by
          rw [← hw2]; simp [w, hz0]
        have hm₁Q : (m₁ : ℚ) = 0 := hof_inj₂ (by simpa using hm₁0)
        have hm₁_ne : m₁ ≠ 0 := by
          dsimp only [m₁]; rw [tripleValue_def]
          exact mul_ne_zero (mul_ne_zero ha₁0 (pow_ne_zero 2 hb₁)) (pow_ne_zero 3 hc₁)
        exact hm₁_ne (Int.cast_eq_zero.mp hm₁Q)
      have hdet0 : x0 ^ 2 - (a₂ * c₂ : ℚ) * x1 ^ 2 = 0 := by
        rcases hx23_ne with hx2 | hx3
        · exact (mul_eq_zero.mp hdet2).resolve_right hx2
        · exact (mul_eq_zero.mp hdet3).resolve_right hx3
      have h01 : x0 = 0 ∧ x1 = 0 :=
        rat_sq_eq_int_mul_sq_imp_zero (squarefree_mul_of_isTripleNorm hT₂)
          (ac_ne_one_of_isTripleNorm hT₂) (x := x0) (y := x1) (by push_cast; linarith)
      rw [h01.1, h01.2] at e0
      have habc₂ : (2 : ℚ) * (a₂ * b₂ * c₂ : ℚ) ≠ 0 :=
        mul_ne_zero two_ne_zero
          (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ha₂) (Int.cast_ne_zero.mpr hb₂))
            (Int.cast_ne_zero.mpr hc₂))
      have hx2_or_x3 : x2 = 0 ∨ x3 = 0 :=
        mul_eq_zero.mp ((mul_eq_zero.mp (by linarith :
          (2 * (a₂ * b₂ * c₂ : ℚ)) * (x2 * x3) = 0)).resolve_left habc₂)
      rcases hx2_or_x3 with hx2_0 | hx3_0
      · right
        have hz_eq : z = x3 • gammaGen b₂ c₂ m₂ := by
          rw [hz_expand, h01.1, h01.2, hx2_0]
          simp [B₂, basisIIBasis_apply, m₂]
        have hz4 : AdjoinRoot.of (quarticPoly m₂) (m₁ : ℚ) =
            AdjoinRoot.of (quarticPoly m₂)
              (x3 ^ 4 * (tripleValue (swapTriple a₂ b₂ c₂).1 (swapTriple a₂ b₂ c₂).2.1
                (swapTriple a₂ b₂ c₂).2.2 : ℚ)) := by
          rw [← hw2]
          calc (z ^ 2) ^ 2 = z ^ 4 := by ring
            _ = (x3 ^ 4) • (gammaGen b₂ c₂ m₂ ^ 4) := by rw [hz_eq, smul_pow]
            _ = AdjoinRoot.of (quarticPoly m₂) (x3 ^ 4) *
                  AdjoinRoot.of (quarticPoly m₂)
                    ((tripleValue (swapTriple a₂ b₂ c₂).1 (swapTriple a₂ b₂ c₂).2.1
                      (swapTriple a₂ b₂ c₂).2.2 : ℚ)) := by
                rw [gammaGen_pow_four_eq_swap hb₂ hc₂, Algebra.smul_def]; rfl
            _ = _ := (map_mul _ _ _).symm
        have hm_eq :=
          tripleValue_eq_of_rat_pow_four_mul hT₁ (isTripleNorm_swap hT₂) (hof_inj₂ hz4)
        exact tripleValue_inj_of_isTripleNorm hT₁ (isTripleNorm_swap hT₂) hm_eq
      · left
        have hz_eq : z = x2 • betaGen m₂ := by
          rw [hz_expand, h01.1, h01.2, hx3_0]
          simp [B₂, basisIIBasis_apply, m₂]
        have hz4 : AdjoinRoot.of (quarticPoly m₂) (m₁ : ℚ) =
            AdjoinRoot.of (quarticPoly m₂) (x2 ^ 4 * (m₂ : ℚ)) := by
          rw [← hw2]
          calc (z ^ 2) ^ 2 = z ^ 4 := by ring
            _ = (x2 ^ 4) • (betaGen m₂ ^ 4) := by rw [hz_eq, smul_pow]
            _ = AdjoinRoot.of (quarticPoly m₂) (x2 ^ 4) *
                  AdjoinRoot.of (quarticPoly m₂) (m₂ : ℚ) := by
                rw [betaGen_pow_four, Algebra.smul_def]; rfl
            _ = _ := (map_mul _ _ _).symm
        have hm_eq := tripleValue_eq_of_rat_pow_four_mul hT₁ hT₂ (hof_inj₂ hz4)
        exact tripleValue_inj_of_isTripleNorm hT₁ hT₂ hm_eq
  · rintro (h | h)
    · rcases Prod.mk.inj h with ⟨rfl, hbc⟩
      rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      exact ⟨RingEquiv.refl _⟩
    · have h1 : a₁ = (swapTriple a₂ b₂ c₂).1 := congrArg Prod.fst h
      have h2 : b₁ = (swapTriple a₂ b₂ c₂).2.1 := congrArg (fun t ↦ t.2.1) h
      have h3 : c₁ = (swapTriple a₂ b₂ c₂).2.2 := congrArg (fun t ↦ t.2.2) h
      subst h1; subst h2; subst h3
      exact ⟨(pureQuarticField_ringEquiv_swap hT₂).symm⟩

/-! ### 5. Uniqueness and Existence of Funakura Normal Representatives -/

/-- For every `IsTripleNorm` triple `(a, b, c)`, either `(a, b, c)` or `swapTriple a b c` is in
Funakura normal form. -/
theorem isFunakuraNormal_of_isTripleNorm_or_swap {a b c : ℤ} (hT : IsTripleNorm a b c) :
    IsFunakuraNormal a b c ∨
      IsFunakuraNormal (swapTriple a b c).1 (swapTriple a b c).2.1 (swapTriple a b c).2.2 := by
  have hT' := isTripleNorm_swap hT
  rcases (isTripleNorm_iff a b c).mp hT with
    ⟨_, _, _, _, _, hca, _, hc, ha0, ha1c1, _⟩
  by_cases hc_odd : Odd c
  · by_cases ha_odd : Odd a
    · by_cases hle : c.natAbs ≤ a.natAbs
      · left
        have ha1 : a ≠ 1 := by
          intro h1
          have hc1 : c = 1 := by rw [h1] at hle; omega
          exact ha1c1 ⟨h1, hc1⟩
        exact (isFunakuraNormal_iff a b c).mpr ⟨hT, ha1, hc_odd, fun _ ↦ hle⟩
      · right
        rw [swapTriple_def, isFunakuraNormal_iff]
        dsimp only
        have hsign_abs : (Int.sign a).natAbs = 1 := by
          rcases Int.isUnit_iff.mp (isUnit_sign_of_ne_zero ha0) with h | h <;> simp [h]
        refine ⟨hT', ?_, ?_, ?_⟩
        · intro h1
          have h1_abs : (Int.sign a * c).natAbs = 1 := by rw [h1]; rfl
          rw [Int.natAbs_mul, hsign_abs, one_mul] at h1_abs
          have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
          omega
        · refine Int.odd_iff.mpr ?_
          have hmod := Int.odd_iff.mp ha_odd
          rcases le_total 0 a with h | h <;> omega
        · intro _
          rw [Int.natAbs_natCast, Int.natAbs_mul, hsign_abs, one_mul]
          omega
    · left
      have ha1 : a ≠ 1 := fun h1 ↦ ha_odd (h1 ▸ odd_one)
      exact (isFunakuraNormal_iff a b c).mpr ⟨hT, ha1, hc_odd, fun h ↦ absurd h ha_odd⟩
  · right
    have hc_even : Even c := Int.not_odd_iff_even.mp hc_odd
    have h2c : (2 : ℤ) ∣ c := even_iff_two_dvd.mp hc_even
    have h2a : ¬ (2 : ℤ) ∣ a := fun h2a ↦ by
      have hu : IsUnit (2 : ℤ) := hca.isUnit_of_dvd' h2c h2a
      rcases Int.isUnit_iff.mp hu with h | h <;> omega
    have ha_odd : Odd a := Int.odd_iff.mpr (by omega)
    rw [swapTriple_def, isFunakuraNormal_iff]
    dsimp only
    have ha'_not_odd : ¬ Odd (Int.sign a * c) :=
      Int.not_odd_iff_even.mpr (hc_even.mul_left (Int.sign a))
    refine ⟨hT', fun h1 ↦ ha'_not_odd (h1 ▸ odd_one), ?_, fun h ↦ absurd h ha'_not_odd⟩
    refine Int.odd_iff.mpr ?_
    have hmod := Int.odd_iff.mp ha_odd
    rcases le_total 0 a with h | h <;> omega

/-- Every pure quartic field parameterized by `IsTripleNorm` is ring-isomorphic to one in Funakura
normal form. -/
theorem exists_isFunakuraNormal_ringEquiv {a b c : ℤ} (hT : IsTripleNorm a b c) :
    ∃ a' b' c' : ℤ, IsFunakuraNormal a' b' c' ∧
      Nonempty (PureQuarticField (tripleValue a b c) ≃+*
        PureQuarticField (tripleValue a' b' c')) := by
  rcases isFunakuraNormal_of_isTripleNorm_or_swap hT with hF | hF'
  · exact ⟨a, b, c, hF, ⟨RingEquiv.refl _⟩⟩
  · exact ⟨(swapTriple a b c).1, (swapTriple a b c).2.1, (swapTriple a b c).2.2, hF',
      ⟨pureQuarticField_ringEquiv_swap hT⟩⟩

/-- Two Funakura normal triples define ring-isomorphic pure quartic fields if and only if the
triples are equal. -/
theorem isFunakuraNormal_ringEquiv_iff_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂) :
    Nonempty (PureQuarticField (tripleValue a₁ b₁ c₁) ≃+*
      PureQuarticField (tripleValue a₂ b₂ c₂)) ↔
      (a₁, b₁, c₁) = (a₂, b₂, c₂) := by
  rcases (isFunakuraNormal_iff a₁ b₁ c₁).mp hF₁ with ⟨hT₁, _, hc₁_odd, hle₁⟩
  rcases (isFunakuraNormal_iff a₂ b₂ c₂).mp hF₂ with ⟨hT₂, ha₂_ne1, hc₂_odd, hle₂⟩
  have := fact_irreducible_quarticPoly_of_isTripleNorm hT₁
  have := fact_irreducible_quarticPoly_of_isTripleNorm hT₂
  rw [pureQuarticField_ringEquiv_iff hT₁ hT₂]
  constructor
  · rintro (h | h)
    · exact h
    · rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, hca₂, _, hc₂_pos, ha₂0, _, _⟩
      have ha₁ : a₁ = Int.sign a₂ * c₂ := congrArg Prod.fst h
      have hc₁ : c₁ = (a₂.natAbs : ℤ) := congrArg (fun t ↦ t.2.2) h
      have hsign_abs : (Int.sign a₂).natAbs = 1 := by
        rcases Int.isUnit_iff.mp (isUnit_sign_of_ne_zero ha₂0) with h1 | h1 <;> simp [h1]
      have ha₂_odd : Odd a₂ := by
        have hc₁_odd' : Odd (a₂.natAbs : ℤ) := hc₁ ▸ hc₁_odd
        have := Int.odd_iff.mp hc₁_odd'
        exact Int.odd_iff.mpr (by omega)
      have ha₁_odd : Odd a₁ := by
        rw [ha₁]
        have hu : Odd (Int.sign a₂) := by
          rcases Int.isUnit_iff.mp (isUnit_sign_of_ne_zero ha₂0) with h1 | h1
          · rw [h1]; exact odd_one
          · rw [h1]; exact ⟨-1, by norm_num⟩
        exact hu.mul hc₂_odd
      have h1 : c₂.natAbs ≤ a₂.natAbs := hle₂ ha₂_odd
      have h2 : a₂.natAbs ≤ c₂.natAbs := by
        have := hle₁ ha₁_odd
        rw [ha₁, hc₁, Int.natAbs_natCast, Int.natAbs_mul, hsign_abs, one_mul] at this
        exact this
      have heq_abs : a₂.natAbs = c₂.natAbs := le_antisymm h2 h1
      have hcop : Nat.Coprime c₂.natAbs a₂.natAbs := Int.isCoprime_iff_nat_coprime.mp hca₂
      rw [← heq_abs, Nat.coprime_self] at hcop
      have hc₂1 : c₂ = 1 := by omega
      have ha₂_neg1 : a₂ = -1 := by omega
      have hsw_fix : swapTriple a₂ b₂ c₂ = (a₂, b₂, c₂) := by
        rw [swapTriple_def, ha₂_neg1, hc₂1]; simp
      exact h.trans hsw_fix
  · exact Or.inl

/-- The setoid on `IsTripleNorm` triples induced by ring isomorphism of pure quartic fields. -/
def pureQuarticIsoSetoid : Setoid { t : ℤ × ℤ × ℤ // IsTripleNorm t.1 t.2.1 t.2.2 } where
  r s t := Nonempty (PureQuarticField (tripleValue s.1.1 s.1.2.1 s.1.2.2) ≃+*
    PureQuarticField (tripleValue t.1.1 t.1.2.1 t.1.2.2))
  iseqv :=
    { refl := fun _ ↦ ⟨RingEquiv.refl _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of pure quartic fields parameterized by `IsTripleNorm` triples. -/
abbrev PureQuarticIsoClass : Type := Quotient pureQuarticIsoSetoid

/-- Bijection between Funakura normal triples and isomorphism classes of pure quartic fields. -/
noncomputable def funakuraNormalEquivIsoClass :
    { t : ℤ × ℤ × ℤ // IsFunakuraNormal t.1 t.2.1 t.2.2 } ≃ PureQuarticIsoClass :=
  Equiv.ofBijective
    (fun t ↦ Quotient.mk pureQuarticIsoSetoid ⟨t.1, ((isFunakuraNormal_iff _ _ _).mp t.2).1⟩)
    ⟨fun s t h ↦ by
        have hrel : pureQuarticIsoSetoid.r
            ⟨s.1, ((isFunakuraNormal_iff _ _ _).mp s.2).1⟩
            ⟨t.1, ((isFunakuraNormal_iff _ _ _).mp t.2).1⟩ := Quotient.exact h
        have heq : s.1 = t.1 := (isFunakuraNormal_ringEquiv_iff_eq s.2 t.2).mp hrel
        exact Subtype.ext heq,
      fun q ↦ Quotient.inductionOn q fun ⟨⟨a, b, c⟩, hT⟩ ↦ by
        rcases isFunakuraNormal_of_isTripleNorm_or_swap hT with hF | hF'
        · exact ⟨⟨(a, b, c), hF⟩, rfl⟩
        · refine ⟨⟨swapTriple a b c, hF'⟩, ?_⟩
          exact Quotient.sound (s := pureQuarticIsoSetoid)
            ⟨(pureQuarticField_ringEquiv_swap hT).symm⟩⟩

/-- Evaluation of `funakuraNormalEquivIsoClass` as the canonical quotient projection. -/
@[simp]
theorem funakuraNormalEquivIsoClass_apply
    (t : { t : ℤ × ℤ × ℤ // IsFunakuraNormal t.1 t.2.1 t.2.2 }) :
    funakuraNormalEquivIsoClass t =
      Quotient.mk pureQuarticIsoSetoid ⟨t.1, ((isFunakuraNormal_iff _ _ _).mp t.2).1⟩ := by
  rfl

end Papers.arxiv_2506_23766
