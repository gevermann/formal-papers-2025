module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "Locally-APN Binomials with Low Boomerang Uniformity in Odd Characteristic",
   arXiv:2512.17603 (v2), https://arxiv.org/abs/2512.17603v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.MulCharPoly
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.SplittingField.Construction
public import Papers.arxiv_2512_17603.Preliminaries

import PaperLib.Data.Nat.PowGcd
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Section 2 Character Sums, Weil Bounds, and Coulter–Matthews Equivalence

This module formalizes Lemmas 2.3–2.8 of Koo, Kwon, Ko, and Kim (`arXiv:2512.17603v2`, §2):

1. Character-partition set cardinalities (`card_charSet_of_mod_four_eq_one`,
   `card_charSet_of_mod_four_eq_three`, Lemma 2.3).
2. Quadratic and odd character sum identities (`sum_quadraticChar_quadratic`, Lemma 2.4;
   `sum_quadraticChar_of_odd`, `sum_quadraticChar_mul_sq_sub_one`, Lemma 2.5).
3. Full Weil bound on multiplicative character sums (`norm_sum_mulChar_mul_eval_le_of_splits`,
   `norm_sum_mulChar_mul_eval_le`, `norm_sum_mulChar_mul_eval_le_algebraicClosure`, Lemma 2.6),
   plus the `quadraticChar` specializations `abs_sum_quadraticChar_eval_le` and
   `abs_sum_quadraticChar_eval_le_of_squarefree`.
4. Power-GCD identity (`gcd_pow_add_one_pow_sub_one`, Lemma 2.7) and Coulter–Matthews linear
   equivalence in odd characteristic `p` (`linearlyEquivalent_fBinomial_coulterMatthews`,
   `spectrumCount_fBinomial_coulterMatthews`, Lemma 2.8).

## Main declarations

- `Papers.arxiv_2512_17603.card_charSet_of_mod_four_eq_one`
- `Papers.arxiv_2512_17603.card_charSet_of_mod_four_eq_three`
- `Papers.arxiv_2512_17603.sum_quadraticChar_quadratic`
- `Papers.arxiv_2512_17603.sum_quadraticChar_of_odd`
- `Papers.arxiv_2512_17603.sum_quadraticChar_mul_sq_sub_one`
- `Papers.arxiv_2512_17603.norm_sum_mulChar_mul_eval_le_of_splits`
- `Papers.arxiv_2512_17603.norm_sum_mulChar_mul_eval_le`
- `Papers.arxiv_2512_17603.norm_sum_mulChar_mul_eval_le_algebraicClosure`
- `Papers.arxiv_2512_17603.abs_sum_quadraticChar_eval_le`
- `Papers.arxiv_2512_17603.abs_sum_quadraticChar_eval_le_of_squarefree`
- `Papers.arxiv_2512_17603.gcd_pow_add_one_pow_sub_one`
- `Papers.arxiv_2512_17603.linearlyEquivalent_fBinomial_coulterMatthews`
- `Papers.arxiv_2512_17603.spectrumCount_fBinomial_coulterMatthews`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Section 2, Lemma 2.3, Lemma 2.4, Lemma 2.5, Lemma 2.6, Lemma 2.7,
  and Lemma 2.8.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section Lemma2_3_to_2_5

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def indChar (i j : ℕ) (x : F) : ℤ :=
  if quadraticChar F x = (-1 : ℤ) ^ i ∧ quadraticChar F (x + 1) = (-1 : ℤ) ^ j then 1 else 0

private lemma sum_chi_add_right (hchar : ringChar F ≠ 2) (c : F) :
    ∑ x : F, quadraticChar F (x + c) = 0 :=
  (Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ ↦ rfl).trans (quadraticChar_sum_zero hchar)

private lemma sum_chi_mul_add (hchar : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + c) = -1 := by
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F)), quadraticChar_zero, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun x hx ↦ by
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      rw [← map_mul, show x * (x + c) = x ^ 2 * (1 + c * x⁻¹) by field_simp,
        map_mul, quadraticChar_sq_one' hx0, one_mul],
    Finset.sum_bij (fun x _ ↦ 1 + c * x⁻¹)
      (fun x hx ↦ mem_erase.mpr ⟨fun h1 ↦
        mul_ne_zero hc (inv_ne_zero (mem_erase.mp hx).1) (add_eq_left.mp h1), mem_univ _⟩)
      (fun _ _ _ _ h12 ↦ inv_injective (mul_left_cancel₀ hc (add_left_cancel h12)))
      (fun y hy ↦ ⟨c * (y - 1)⁻¹, mem_erase.mpr
        ⟨mul_ne_zero hc (inv_ne_zero (sub_ne_zero.mpr (mem_erase.mp hy).1)), mem_univ _⟩,
        by field_simp; ring⟩)
      (fun _ _ ↦ rfl)]
  have htot := quadraticChar_sum_zero hchar
  rw [← Finset.sum_erase_add _ _ (mem_univ (1 : F)), MulChar.map_one] at htot
  linarith

private lemma indChar_relations (x : F) :
    indChar 0 0 x + indChar 0 1 x + indChar 1 0 x + indChar 1 1 x =
      1 - (if x = 0 then 1 else 0) - (if x = -1 then 1 else 0) ∧
    indChar 0 0 x + indChar 0 1 x - indChar 1 0 x - indChar 1 1 x =
      quadraticChar F x - (if x = -1 then quadraticChar F (-1) else 0) ∧
    indChar 0 0 x - indChar 0 1 x + indChar 1 0 x - indChar 1 1 x =
      quadraticChar F (x + 1) - (if x = 0 then 1 else 0) ∧
    indChar 0 0 x - indChar 0 1 x - indChar 1 0 x + indChar 1 1 x =
      quadraticChar F x * quadraticChar F (x + 1) := by
  have h01 : (0 : F) ≠ -1 := fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)
  have hne01 : ∀ {a b : ℤ}, quadraticChar F x = a → quadraticChar F (x + 1) = b →
      a ≠ 0 → b ≠ 0 → x ≠ 0 ∧ x ≠ -1 := fun ha hb ha0 hb0 ↦
    ⟨fun h0 ↦ ha0 (by simp [h0] at ha; exact ha.symm),
      fun h1 ↦ hb0 (by simp [h1] at hb; exact hb.symm)⟩
  rcases mem_charSet_cases x with rfl | rfl | h | h | h | h
  · simp [indChar, h01]
  · simp [indChar, h01.symm]
  · obtain ⟨ha, hb⟩ := mem_charSet_zero_zero.mp h
    obtain ⟨hx0, hx1⟩ := hne01 ha hb (by decide) (by decide)
    simp [indChar, ha, hb, hx0, hx1]
  · obtain ⟨ha, hb⟩ := mem_charSet_zero_one.mp h
    obtain ⟨hx0, hx1⟩ := hne01 ha hb (by decide) (by decide)
    simp [indChar, ha, hb, hx0, hx1]
  · obtain ⟨ha, hb⟩ := mem_charSet_one_zero.mp h
    obtain ⟨hx0, hx1⟩ := hne01 ha hb (by decide) (by decide)
    simp [indChar, ha, hb, hx0, hx1]
  · obtain ⟨ha, hb⟩ := mem_charSet_one_one.mp h
    obtain ⟨hx0, hx1⟩ := hne01 ha hb (by decide) (by decide)
    simp [indChar, ha, hb, hx0, hx1]

private lemma charSet_card_equations (hchar : ringChar F ≠ 2) :
    ((charSet F 0 0).card : ℤ) + (charSet F 0 1).card +
        (charSet F 1 0).card + (charSet F 1 1).card = (Fintype.card F : ℤ) - 2 ∧
      ((charSet F 0 0).card : ℤ) + (charSet F 0 1).card -
        (charSet F 1 0).card - (charSet F 1 1).card = -quadraticChar F (-1) ∧
      ((charSet F 0 0).card : ℤ) - (charSet F 0 1).card +
        (charSet F 1 0).card - (charSet F 1 1).card = -1 ∧
      ((charSet F 0 0).card : ℤ) - (charSet F 0 1).card -
        (charSet F 1 0).card + (charSet F 1 1).card = -1 := by
  have hcard : ∀ i j : ℕ, ((charSet F i j).card : ℤ) = ∑ x : F, indChar i j x := fun i j ↦ by
    rw [charSet_def, Finset.card_filter, Nat.cast_sum]
    simp [indChar]
  simp only [hcard, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [fun x ↦ (indChar_relations x).1, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', mem_univ]
    simp
    ring
  · simp_rw [fun x ↦ (indChar_relations x).2.1, Finset.sum_sub_distrib,
      quadraticChar_sum_zero hchar, Finset.sum_ite_eq', mem_univ]
    simp
  · simp_rw [fun x ↦ (indChar_relations x).2.2.1, Finset.sum_sub_distrib,
      sum_chi_add_right hchar 1, Finset.sum_ite_eq', mem_univ]
    simp
  · simp_rw [fun x ↦ (indChar_relations x).2.2.2]
    exact sum_chi_mul_add hchar one_ne_zero

/-- **Lemma 2.3** (`\label{Sset num of elts}`, case `q ≡ 1 (mod 4)`). -/
theorem card_charSet_of_mod_four_eq_one (hq : Fintype.card F % 4 = 1) :
    (charSet F 0 0).card = (Fintype.card F - 5) / 4 ∧
      (charSet F 0 1).card = (Fintype.card F - 1) / 4 ∧
      (charSet F 1 0).card = (Fintype.card F - 1) / 4 ∧
      (charSet F 1 1).card = (Fintype.card F - 1) / 4 := by
  have hchar : ringChar F ≠ 2 := fun h2 ↦ by
    have := FiniteField.even_card_of_char_two h2
    omega
  have hneg1 : quadraticChar F (-1 : F) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff]
    omega
  obtain ⟨e1, e2, e3, e4⟩ := charSet_card_equations hchar
  rw [hneg1] at e2
  omega

/-- **Lemma 2.3** (`\label{Sset num of elts}`, case `q ≡ 3 (mod 4)`). -/
theorem card_charSet_of_mod_four_eq_three (hq : Fintype.card F % 4 = 3) :
    (charSet F 0 0).card = (Fintype.card F - 3) / 4 ∧
      (charSet F 0 1).card = (Fintype.card F + 1) / 4 ∧
      (charSet F 1 0).card = (Fintype.card F - 3) / 4 ∧
      (charSet F 1 1).card = (Fintype.card F - 3) / 4 := by
  obtain ⟨e1, e2, e3, e4⟩ := charSet_card_equations (char_ne_two hq)
  rw [chi_neg_one hq] at e2
  omega

/-- **Lemma 2.4** (`\label{chi_lemma quad}`, Theorem 5.48 of Lidl–Niederreiter). -/
theorem sum_quadraticChar_quadratic (hchar : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F) :
    ∑ x : F, quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀) =
      if a₁ ^ 2 - 4 * a₀ * a₂ ≠ 0 then -quadraticChar F a₂
      else ((Fintype.card F : ℤ) - 1) * quadraticChar F a₂ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  set d := a₁ ^ 2 - 4 * a₀ * a₂
  set c := d / (4 * a₂ ^ 2)
  simp_rw [show ∀ x : F, a₂ * x ^ 2 + a₁ * x + a₀ = a₂ * ((x + a₁ / (2 * a₂)) ^ 2 - c)
    from fun x ↦ by dsimp [c, d]; field_simp; ring, map_mul, ← Finset.mul_sum]
  rw [Fintype.sum_equiv (Equiv.addRight (a₁ / (2 * a₂)))
    (fun x ↦ quadraticChar F ((x + a₁ / (2 * a₂)) ^ 2 - c))
    (fun y ↦ quadraticChar F (y ^ 2 - c)) (fun _ ↦ rfl)]
  by_cases hd : d = 0
  · simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte, show c = 0 by simp [c, hd], sub_zero]
    rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F)), zero_pow two_ne_zero, quadraticChar_zero,
      add_zero, Finset.sum_congr rfl fun _ hy ↦ quadraticChar_sq_one' (mem_erase.mp hy).1,
      Finset.sum_const, Finset.card_erase_of_mem (mem_univ (0 : F)), Finset.card_univ,
      nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, mul_comm]
    simp
  · simp only [hd, ne_eq, not_false_eq_true, ↓reduceIte]
    have hsum : ∑ y : F, quadraticChar F (y ^ 2 - c) = -1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : F ↦ y ^ 2) (fun _ _ ↦ mem_univ _)]
      simp_rw [show ∀ u : F,
          ∑ y ∈ Finset.univ.filter (fun y : F ↦ y ^ 2 = u), quadraticChar F (y ^ 2 - c) =
            (quadraticChar F u + 1) * quadraticChar F (u - c) from fun u ↦ by
          have hset : (Finset.univ.filter fun y : F ↦ y ^ 2 = u) =
              {y : F | y ^ 2 = u}.toFinset := by ext; simp
          rw [Finset.sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2], Finset.sum_const,
            nsmul_eq_mul, hset, quadraticChar_card_sqrts hchar u],
          add_mul, one_mul, sub_eq_add_neg]
      rw [Finset.sum_add_distrib, sum_chi_add_right hchar (-c), add_zero]
      exact sum_chi_mul_add hchar
        (neg_ne_zero.mpr (div_ne_zero hd (mul_ne_zero h4 (pow_ne_zero 2 ha₂))))
    rw [hsum]
    ring

/-- **Lemma 2.5**: character sum of an odd map vanishes (`q ≡ 3`). -/
theorem sum_quadraticChar_of_odd (hq : Fintype.card F % 4 = 3) {f : F → F}
    (hf : ∀ x : F, f (-x) = -f x) : ∑ x : F, quadraticChar F (f x) = 0 :=
  quadraticChar_sum_comp_eq_zero_of_odd (mt FiniteField.isSquare_neg_one_iff.mp (by omega)) hf

/-- Corollary of Lemma 2.5: `∑_{x ∈ F} χ(x(x^2 - 1)) = 0` when `q ≡ 3 (mod 4)`. -/
theorem sum_quadraticChar_mul_sq_sub_one (hq : Fintype.card F % 4 = 3) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 - 1)) = 0 :=
  sum_quadraticChar_of_odd hq fun x ↦ by ring

end Lemma2_3_to_2_5

section Lemma2_6

open Polynomial

private lemma norm_mulChar_le_one {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ) (x : F) :
    ‖χ x‖ ≤ 1 := by
  have := Fintype.ofFinite F
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, norm_zero]
    exact zero_le_one
  · have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    have hpow : (χ x) ^ (Fintype.card F - 1) = 1 := by
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, MulChar.map_one]
    have hn : ‖χ x‖ ^ (Fintype.card F - 1) = 1 := by rw [← norm_pow, hpow, norm_one]
    by_contra hgt
    push Not at hgt
    exact (one_lt_pow₀ hgt hq1.ne').ne' hn

private lemma monic_irred_factorization {F : Type*} [Field F] {f : F[X]} (hf_mon : f.Monic) :
    ∃ (S : Finset F[X]) (v : F[X] → ℕ),
      (∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ v π) ∧ f = ∏ π ∈ S, π ^ v π := by
  classical
  set nf := UniqueFactorizationMonoid.normalizedFactors f
  set S : Finset F[X] := nf.toFinset
  let v : F[X] → ℕ := fun π ↦ nf.count π
  have hS_mem : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ v π := fun π hπ ↦ by
    have hnf := Multiset.mem_toFinset.mp hπ
    obtain ⟨hirr, hmon, _⟩ := (Polynomial.mem_normalizedFactors_iff hf_mon.ne_zero).mp hnf
    exact ⟨hmon, hirr, Multiset.count_pos.mpr hnf⟩
  have hprod_S : ∏ π ∈ S, π ^ v π = nf.prod := by
    conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq nf]
    rw [Multiset.prod_sum]
    exact prod_congr rfl fun π _ ↦ by rw [Multiset.prod_nsmul, Multiset.prod_singleton]
  have hprod_mon : (∏ π ∈ S, π ^ v π).Monic :=
    monic_prod_of_monic S _ fun π hπ ↦ (hS_mem π hπ).1.pow _
  exact ⟨S, v, hS_mem, eq_of_monic_of_associated hf_mon hprod_mon
    ((UniqueFactorizationMonoid.prod_normalizedFactors hf_mon.ne_zero).symm.trans
      (Associated.of_eq hprod_S.symm))⟩

private lemma prod_irred_natDegree_eq_card_roots {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [DecidableEq K] {f : F[X]} (hf_mon : f.Monic)
    {S : Finset F[X]} {v : F[X] → ℕ}
    (hS_mem : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ v π)
    (hf_fac : f = ∏ π ∈ S, π ^ v π) (hsplit : (f.map (algebraMap F K)).Splits) :
    (∏ π ∈ S, π).natDegree = (f.map (algebraMap F K)).roots.toFinset.card := by
  set R : F[X] := ∏ π ∈ S, π
  have hR_mon : R.Monic := monic_prod_of_monic S _ fun π hπ ↦ (hS_mem π hπ).1
  have hR_sqf : Squarefree R := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun π₁ h₁ π₂ h₂ hne ↦ ((hS_mem π₁ h₁).2.1.coprime_iff_not_dvd.mpr fun hdvd ↦ hne <|
      eq_of_monic_of_associated (hS_mem π₁ h₁).1 (hS_mem π₂ h₂).1
        ((hS_mem π₁ h₁).2.1.associated_of_dvd (hS_mem π₂ h₂).2.1 hdvd)).isRelPrime)
    fun π hπ ↦ (hS_mem π hπ).2.1.squarefree
  have hR_sep : R.Separable := PerfectField.separable_iff_squarefree.mpr hR_sqf
  have hR_dvd : R ∣ f := by
    rw [hf_fac]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun π hπ ↦
      dvd_pow_self π (by have := (hS_mem π hπ).2.2; omega)
  have hR_split : (R.map (algebraMap F K)).Splits :=
    hsplit.of_dvd (map_ne_zero hf_mon.ne_zero) (Polynomial.map_dvd (algebraMap F K) hR_dvd)
  have hroots_eq : (R.map (algebraMap F K)).roots.toFinset =
      (f.map (algebraMap F K)).roots.toFinset := by
    ext z
    simp only [Multiset.mem_toFinset, mem_roots (map_ne_zero hR_mon.ne_zero),
      mem_roots (map_ne_zero hf_mon.ne_zero), IsRoot.def, eval_map]
    refine ⟨fun hRz ↦ ?_, fun hfz ↦ ?_⟩
    · obtain ⟨q, hq⟩ := hR_dvd
      rw [hq, eval₂_mul, hRz, zero_mul]
    · rw [hf_fac, eval₂_finsetProd] at hfz
      obtain ⟨π, hπS, hπpow⟩ := Finset.prod_eq_zero_iff.mp hfz
      rw [eval₂_pow] at hπpow
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem id hπS
      change R = π * q at hq
      rw [hq, eval₂_mul, eq_zero_of_pow_eq_zero hπpow, zero_mul]
  rw [← hroots_eq, Multiset.toFinset_card_of_nodup (nodup_roots hR_sep.map),
    ← hR_split.natDegree_eq_card_roots, natDegree_map]

/-- **Lemma 2.6** (`\label{chi_lemma inequal}`, Theorem 5.41 of Lidl–Niederreiter) over any
splitting extension `K / F`: for a multiplicative character `η` of order `m > 1`, a monic
polynomial `f ∈ F[X]` of positive degree that is not an `m`-th power in `F[X]` splitting in `K`,
and any `a ∈ F`, `‖∑ x : F, η (a * f.eval x)‖ ≤ (d - 1) * √|F|`, where `d` is the number of
distinct roots of `f` in `K`. -/
theorem norm_sum_mulChar_mul_eval_le_of_splits {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [DecidableEq K] (η : MulChar F ℂ) (hm : 1 < orderOf η)
    {f : F[X]} (hf_mon : f.Monic) (hf_deg : 0 < f.natDegree)
    (hf_pow : ¬ ∃ g : F[X], f = g ^ orderOf η)
    (hsplit : (f.map (algebraMap F K)).Splits) (a : F) :
    let d := (f.map (algebraMap F K)).roots.toFinset.card
    ‖∑ x : F, η (a * f.eval x)‖ ≤ ((d : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  intro d
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, MulChar.map_zero, sum_const_zero, norm_zero]
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero
      (hsplit.roots_ne_zero (by rw [natDegree_map]; exact hf_deg.ne'))
    have hd1 : 1 ≤ d := Finset.card_pos.mpr ⟨r, Multiset.mem_toFinset.mpr hr⟩
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd1)) (Real.sqrt_nonneg _)
  set m := orderOf η
  have hm_pos : 0 < m := by omega
  obtain ⟨S, v, hS_mem, hf_fac⟩ := monic_irred_factorization hf_mon
  have hex_ndvd : ∃ π ∈ S, ¬ m ∣ v π := by
    by_contra hall
    push Not at hall
    refine hf_pow ⟨∏ π ∈ S, π ^ (v π / m), ?_⟩
    rw [← Finset.prod_pow, prod_congr rfl fun π hπ ↦ by
      rw [← pow_mul, Nat.div_mul_cancel (hall π hπ)]]
    exact hf_fac
  set S₁ := S.filter (fun π ↦ ¬ m ∣ v π)
  set S₀ := S.filter (fun π ↦ m ∣ v π)
  have hS₁_ne : S₁.Nonempty := let ⟨π, hπS, hnd⟩ := hex_ndvd; ⟨π, mem_filter.mpr ⟨hπS, hnd⟩⟩
  have hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π := fun π hπ ↦
    ⟨(hS_mem π (mem_filter.mp hπ).1).1, (hS_mem π (mem_filter.mp hπ).1).2.1⟩
  set R₁ : F[X] := ∏ π ∈ S₁, π
  set R₀ : F[X] := ∏ π ∈ S₀, π
  have hR₁_mon : R₁.Monic := monic_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1
  have hR₀_mon : R₀.Monic :=
    monic_prod_of_monic S₀ _ fun π hπ ↦ (hS_mem π (mem_filter.mp hπ).1).1
  have hd_eq : R₁.natDegree + R₀.natDegree = d := by
    have hR_split : (∏ π ∈ S, π) = R₁ * R₀ := by
      rw [← prod_filter_mul_prod_filter_not S (fun π ↦ ¬ m ∣ v π)]; simp only [not_not]; rfl
    rw [← hR₁_mon.natDegree_mul hR₀_mon, ← hR_split]
    exact prod_irred_natDegree_eq_card_roots hf_mon hS_mem hf_fac hsplit
  have hdeg_R₁_pos : 1 ≤ R₁.natDegree := by
    obtain ⟨π₀, hπ₀⟩ := hS₁_ne
    rw [natDegree_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1]
    exact lt_of_lt_of_le
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS₁ π₀ hπ₀).2))
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) hπ₀)
  set g := Nat.gcd m (S₁.gcd v)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm_pos
  have hg_m : g ∣ m := Nat.gcd_dvd_left _ _
  have hg_v : ∀ π ∈ S₁, g ∣ v π := fun π hπ ↦
    (Nat.gcd_dvd_right m (S₁.gcd v)).trans (Finset.gcd_dvd hπ)
  set e := m / g
  set η' : MulChar F ℂ := η ^ g
  have hη'_ord : orderOf η' = e := orderOf_pow_of_dvd hg_pos.ne' hg_m
  have he_ge2 : 2 ≤ e := by
    have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd hm_pos hg_m) hg_pos
    have he_ne1 : e ≠ 1 := fun h1 ↦ by
      obtain ⟨π, hπ⟩ := hS₁_ne
      have hmul := Nat.mul_div_cancel' hg_m
      rw [show m / g = 1 from h1, mul_one] at hmul
      exact (mem_filter.mp hπ).2 (hmul ▸ hg_v π hπ)
    omega
  let c : F[X] → ℕ := fun π ↦ v π / g
  have hc_mul : ∀ π ∈ S₁, g * c π = v π := fun π hπ ↦ Nat.mul_div_cancel' (hg_v π hπ)
  have hc_pos : ∀ π ∈ S₁, 1 ≤ c π := fun π hπ ↦
    Nat.div_pos (Nat.le_of_dvd (hS_mem π (mem_filter.mp hπ).1).2.2 (hg_v π hπ)) hg_pos
  have hnot_all : ∀ p : ℕ, p.Prime → p ∣ orderOf η' → ∃ π ∈ S₁, ¬ p ∣ c π := fun p hp hpd ↦ by
    by_contra hall; push Not at hall
    have hgp_m : g * p ∣ m := by
      rw [hη'_ord] at hpd
      exact (Nat.mul_dvd_mul_left g hpd).trans ⟨1, by rw [mul_one, Nat.mul_div_cancel' hg_m]⟩
    have hgp_g : g * p ∣ g := Nat.dvd_gcd hgp_m (Finset.dvd_gcd fun π hπ ↦ by
      rw [← hc_mul π hπ]; exact Nat.mul_dvd_mul_left g (hall π hπ))
    exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_left hg_pos).mp (by rwa [mul_one]))
  set f₂ : F[X] := ∏ π ∈ S₁, π ^ c π
  set f₁ : F[X] := ∏ π ∈ S₁, π ^ v π
  set f₀ : F[X] := ∏ π ∈ S₀, π ^ v π
  have hf_split : f = f₁ * f₀ := by
    conv_lhs => rw [hf_fac]
    rw [← prod_filter_mul_prod_filter_not S (fun π ↦ ¬ m ∣ v π)]; simp only [not_not]; rfl
  have hη'_f₂ : ∀ x : F, η' (f₂.eval x) = η (f₁.eval x) := fun x ↦ by
    rw [MulChar.pow_apply' η hg_pos.ne', ← map_pow, ← eval_pow, ← Finset.prod_pow]
    congr 2; exact prod_congr rfl fun π hπ ↦ by rw [← pow_mul, mul_comm (c π) g, hc_mul π hπ]
  have hcore := ExponentialSum.norm_sum_mulChar_prod_pow_le
    (hη'_ord ▸ he_ge2) hS₁_ne hS₁ hc_pos hnot_all
  have hsum_decomp : (∑ x : F, η (f.eval x)) =
      (∑ x : F, η' (f₂.eval x)) + ∑ x : F, η' (f₂.eval x) * (η (f₀.eval x) - 1) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun x _ ↦ ?_
    conv_lhs => rw [hf_split]
    rw [eval_mul, map_mul, ← hη'_f₂ x]; ring
  have herr_le : ‖∑ x : F, η' (f₂.eval x) * (η (f₀.eval x) - 1)‖ ≤ (R₀.natDegree : ℝ) := by
    have hpt : ∀ x : F, ‖η' (f₂.eval x) * (η (f₀.eval x) - 1)‖ ≤
        if R₀.eval x = 0 then 1 else 0 := fun x ↦ by
      by_cases hx0 : R₀.eval x = 0
      · simp only [hx0, ↓reduceIte]
        rw [eval_prod, prod_eq_zero_iff] at hx0; obtain ⟨π, hπ, hπx⟩ := hx0
        have hf₀_x : f₀.eval x = 0 := by
          rw [eval_prod]
          exact prod_eq_zero hπ (by
            rw [eval_pow, hπx, zero_pow (by have := (hS_mem π (mem_filter.mp hπ).1).2.2; omega)])
        rw [hf₀_x, MulChar.map_zero, zero_sub, norm_mul, norm_neg, norm_one, mul_one]
        exact norm_mulChar_le_one η' _
      · simp only [hx0, ↓reduceIte]
        have hf₀_one : η (f₀.eval x) = 1 := by
          rw [eval_prod, map_prod]; refine prod_eq_one fun π hπ ↦ ?_
          have hπ_ne : π.eval x ≠ 0 := fun h0 ↦ hx0 (by rw [eval_prod]; exact prod_eq_zero hπ h0)
          obtain ⟨k, hk⟩ := (mem_filter.mp hπ).2
          rw [eval_pow, hk, pow_mul, map_pow, map_pow, ← MulChar.pow_apply' η hm_pos.ne',
            pow_orderOf_eq_one η, MulChar.one_apply (isUnit_iff_ne_zero.mpr hπ_ne), one_pow]
        rw [hf₀_one, sub_self, mul_zero, norm_zero]
    calc ‖∑ x : F, η' (f₂.eval x) * (η (f₀.eval x) - 1)‖
        ≤ ∑ x : F, if R₀.eval x = 0 then (1 : ℝ) else 0 :=
          (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ hpt x)
      _ = ((univ.filter fun x : F ↦ R₀.eval x = 0).card : ℝ) := by simp
      _ ≤ (R₀.natDegree : ℝ) := by
          exact_mod_cast (card_le_card fun x hx ↦ by
            rw [Multiset.mem_toFinset, mem_roots hR₀_mon.ne_zero]
            exact (mem_filter.mp hx).2).trans ((Multiset.toFinset_card_le _).trans (card_roots' R₀))
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  have hbase : ‖∑ x : F, η (f.eval x)‖ ≤ ((d : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
    rw [hsum_decomp, ← hd_eq, Nat.cast_add]
    calc ‖(∑ x : F, η' (f₂.eval x)) + ∑ x : F, η' (f₂.eval x) * (η (f₀.eval x) - 1)‖
        ≤ ‖∑ x : F, η' (f₂.eval x)‖ + ‖∑ x : F, η' (f₂.eval x) * (η (f₀.eval x) - 1)‖ :=
          norm_add_le _ _
      _ ≤ ((R₁.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) + (R₀.natDegree : ℝ) :=
          add_le_add hcore herr_le
      _ ≤ ((R₁.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) +
            (R₀.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
          gcongr; simpa using mul_le_mul_of_nonneg_left hsqrt_ge1 (Nat.cast_nonneg _)
      _ = ((R₁.natDegree : ℝ) + (R₀.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
          rw [Nat.cast_sub hdeg_R₁_pos, Nat.cast_one]; ring
  rw [show (∑ x : F, η (a * f.eval x)) = η a * ∑ x : F, η (f.eval x) by
    rw [Finset.mul_sum]; exact sum_congr rfl fun x _ ↦ map_mul η a (f.eval x), norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mulChar_le_one η a)).trans hbase

/-- **Lemma 2.6** (`\label{chi_lemma inequal}`, Theorem 5.41 of Lidl–Niederreiter): for a
multiplicative character `η` of order `m > 1`, a monic polynomial `f ∈ F[X]` of positive degree
that is not an `m`-th power in `F[X]`, and any `a ∈ F`,
`‖∑ x : F, η (a * f.eval x)‖ ≤ (d - 1) * √|F|`, where `d` is the number of distinct roots of `f`
in its splitting field over `F`. -/
theorem norm_sum_mulChar_mul_eval_le {F : Type*} [Field F] [Fintype F]
    (η : MulChar F ℂ) (hm : 1 < orderOf η) {f : F[X]} (hf_mon : f.Monic)
    (hf_deg : 0 < f.natDegree) (hf_pow : ¬ ∃ g : F[X], f = g ^ orderOf η) (a : F) :
    let d := (@Multiset.toFinset _ (Classical.decEq _)
      (f.map (algebraMap F f.SplittingField)).roots).card
    ‖∑ x : F, η (a * f.eval x)‖ ≤ ((d : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  exact norm_sum_mulChar_mul_eval_le_of_splits η hm hf_mon hf_deg hf_pow
    (SplittingField.splits f) a

/-- Corollary of Lemma 2.6 over `AlgebraicClosure F`: for a multiplicative character `η` of order
`m > 1`, a monic polynomial `f ∈ F[X]` of positive degree that is not an `m`-th power in `F[X]`,
and any `a ∈ F`, `‖∑ x : F, η (a * f.eval x)‖ ≤ (d - 1) * √|F|`, where `d` is the number of
distinct roots of `f` in `AlgebraicClosure F`. -/
theorem norm_sum_mulChar_mul_eval_le_algebraicClosure {F : Type*} [Field F] [Fintype F]
    (η : MulChar F ℂ) (hm : 1 < orderOf η) {f : F[X]} (hf_mon : f.Monic)
    (hf_deg : 0 < f.natDegree) (hf_pow : ¬ ∃ g : F[X], f = g ^ orderOf η) (a : F) :
    let d := (@Multiset.toFinset _ (Classical.decEq _)
      (f.map (algebraMap F (AlgebraicClosure F))).roots).card
    ‖∑ x : F, η (a * f.eval x)‖ ≤ ((d : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  exact norm_sum_mulChar_mul_eval_le_of_splits η hm hf_mon hf_deg hf_pow
    (IsAlgClosed.splits _) a

section QuadraticCharWeil

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Lemma 2.6** (`\label{chi_lemma inequal}`, Weil bound for quadratic character sums). -/
theorem abs_sum_quadraticChar_eval_le (hchar : ringChar F ≠ 2) {f : F[X]}
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F)))) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  simpa only [Int.cast_sum] using FiniteField.abs_sum_quadraticChar_eval_le_sub_one hchar hf

/-- Squarefree specialization of Lemma 2.6: `|∑ x, χ(f(x))| ≤ (deg f - 1) * √|F|`. -/
theorem abs_sum_quadraticChar_eval_le_of_squarefree (hchar : ringChar F ≠ 2) {f : F[X]}
    (hf_deg : 0 < f.natDegree) (hf_sqf : Squarefree f) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  refine abs_sum_quadraticChar_eval_le hchar ?_
  rintro ⟨g, hg⟩
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hf_sqf
  have hcop : IsCoprime (f.map (algebraMap F (AlgebraicClosure F)))
      (f.map (algebraMap F (AlgebraicClosure F))).derivative := hsep.map
  have hdvd1 : g ∣ f.map (algebraMap F (AlgebraicClosure F)) := ⟨g, hg⟩
  have hdvd2 : g ∣ (f.map (algebraMap F (AlgebraicClosure F))).derivative := by
    rw [hg, derivative_mul]
    exact ⟨2 * g.derivative, by ring⟩
  have hunit : IsUnit g := hcop.isUnit_of_dvd' hdvd1 hdvd2
  have hdeg_map : (f.map (algebraMap F (AlgebraicClosure F))).natDegree = 0 := by
    rw [hg, natDegree_mul hunit.ne_zero hunit.ne_zero, natDegree_eq_zero_of_isUnit hunit]
  rw [natDegree_map] at hdeg_map; omega

end QuadraticCharWeil

end Lemma2_6

section Lemmas2_7_and_2_8

/-- **Lemma 2.7**: `gcd(p^k + 1, p^n - 1) = 2` (`p` odd, `n / gcd` odd). -/
theorem gcd_pow_add_one_pow_sub_one {p k n : ℕ} (hp : Odd p)
    (hodd : Odd (n / Nat.gcd k n)) : Nat.gcd (p ^ k + 1) (p ^ n - 1) = 2 := by
  rw [Nat.gcd_comm] at hodd ⊢
  rw [Nat.gcd_pow_sub_one_pow_add_one_of_odd_div hp.pos hodd,
    ite_eq_right (Nat.not_even_iff_odd.mpr hp)]

/-- **Lemma 2.8**: `F_{(p^k+1)/2}` and `F_{(p^{n-k}+1)/2}` are
linearly equivalent in odd characteristic `p` for all `n` and `k ≤ n` (in particular for `n` odd
as stated in Lemma 2.8). -/
theorem linearlyEquivalent_fBinomial_coulterMatthews {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p : ℕ} (hp : Odd p) (hchar : ringChar F = p) {n k : ℕ}
    (hcard : Fintype.card F = p ^ n) (hk : k ≤ n) :
    LinearlyEquivalent (fBinomial F ((p ^ k + 1) / 2))
      (fBinomial F ((p ^ (n - k) + 1) / 2)) := by
  have : CharP F p := ringChar.of_eq hchar
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hchar2 : ringChar F ≠ 2 := by
    rcases hp with ⟨m, hm⟩
    omega
  let frob : F ≃+ F := ⟨⟨fun x ↦ x ^ (p ^ (n - k)), fun x ↦ x ^ (p ^ k),
    fun x ↦ by
      dsimp; rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hk, ← hcard, FiniteField.pow_card],
    fun x ↦ by
      dsimp; rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hk, ← hcard, FiniteField.pow_card]⟩,
    fun x y ↦ add_pow_char_pow (p := p) x y (n - k)⟩
  rw [linearlyEquivalent_iff]
  refine ⟨AddEquiv.refl F, frob, fun x ↦ ?_⟩
  simp only [AddEquiv.refl_apply, fBinomial_apply, frob, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  by_cases hx : x = 0
  · have hpos : ∀ m : ℕ, 0 < (p ^ m + 1) / 2 := fun m ↦
      Nat.div_pos (by have := Nat.one_le_pow m p hp.pos; omega) two_pos
    have hpnk : p ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hp.pos.ne'
    rw [hx, zero_pow (hpos (n - k)).ne', zero_pow hpnk, zero_pow (hpos k).ne']
  · have hchi : (quadraticChar F (x ^ (p ^ (n - k))) : F) = (quadraticChar F x : F) := by
      rw [map_pow]
      rcases quadraticChar_dichotomy hx with h1 | h1 <;> simp [h1, hp.pow.neg_one_pow]
    have hexp :
        p ^ (n - k) * ((p ^ k + 1) / 2) = Fintype.card F / 2 + (p ^ (n - k) + 1) / 2 := by
      have hhalf_add : ∀ m : ℕ, 2 * ((p ^ m + 1) / 2) = p ^ m + 1 := fun m ↦
        Nat.mul_div_cancel' (Even.two_dvd (hp.pow.add_odd odd_one))
      have hdiv2 : 2 * (Fintype.card F / 2) = p ^ n - 1 := by
        rw [hcard]
        have hsub : 2 * ((p ^ n - 1) / 2) = p ^ n - 1 :=
          Nat.mul_div_cancel' (two_dvd_pow_sub_one hp n)
        omega
      have hpn1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
      have hsum : p ^ (n - k) * (p ^ k + 1) = (p ^ n - 1) + (p ^ (n - k) + 1) := by
        rw [mul_add, ← pow_add, mul_one, Nat.sub_add_cancel hk]
        omega
      have h2eq : 2 * (p ^ (n - k) * ((p ^ k + 1) / 2)) =
          2 * (Fintype.card F / 2 + (p ^ (n - k) + 1) / 2) := by
        rw [← mul_assoc, mul_comm 2, mul_assoc, hhalf_add k, hsum, mul_add,
          hdiv2, hhalf_add (n - k)]
      omega
    rw [hchi, ← pow_mul, hexp, pow_add, ← quadraticChar_eq_pow_of_char_ne_two' hchar2 x]
    rcases quadraticChar_dichotomy hx with h1 | h1 <;> simp [h1]

/-- Spectrum equality between `F_{(p^k+1)/2}` and `F_{(p^{n-k}+1)/2}` (Lemma 2.8). -/
theorem spectrumCount_fBinomial_coulterMatthews {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p : ℕ} (hp : Odd p) (hchar : ringChar F = p) {n k : ℕ}
    (hcard : Fintype.card F = p ^ n) (hq : Fintype.card F % 4 = 3) (hk : k ≤ n) (i : ℕ) :
    diffSpectrumCount (fBinomial F ((p ^ k + 1) / 2)) i =
        diffSpectrumCount (fBinomial F ((p ^ (n - k) + 1) / 2)) i ∧
      boomerangSpectrumCount (fBinomial F ((p ^ k + 1) / 2)) i =
        boomerangSpectrumCount (fBinomial F ((p ^ (n - k) + 1) / 2)) i := by
  have heq := linearlyEquivalent_fBinomial_coulterMatthews hp hchar hcard hk
  exact ⟨(heq.diffSpectrumCount_eq
      (fun _ ha ↦ diffTableCount_fBinomial_eq_one_of_ne_zero hq _ ha) i).symm,
    (heq.boomerangSpectrumCount_eq
      (fun _ ha ↦ boomerangCount_fBinomial_eq_one_of_ne_zero hq _ ha) i).symm⟩

end Lemmas2_7_and_2_8

end Papers.arxiv_2512_17603
