module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. S. Gireesh, HemanthKumar B, "On
   $7^k$-regular partitions modulo powers of $7$", arXiv:2503.02366,
   https://arxiv.org/abs/2503.02366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02366.Defs
public import Papers.arxiv_2503_02366.ModularEquation

import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Huffing Operator Modulo 7 and Garvan's Huffing Identities (`arXiv:2503.02366`)

This module develops the modulo-$7$ huffing operator `huff7` on formal Laurent series and gives a
purely algebraic proof of Garvan's huffing formulas for $\xi^{-i}$ and $\xi^{-4i}$ via the
$7 \times 7$ multiplication matrix and Newton's identities (`Matrix.charpolyRev`), in Lean with
standard axioms.

## Main declarations

* **Huffing operator modulo $7$**: `huff7`, `huff7_def`, `coeff_huff7`, `coeff_huff7_of_dvd`,
  `coeff_huff7_of_not_dvd`, `support_huff7_subset`, `huff7_zero`, `huff7_add`, `huff7_neg`,
  `huff7_sub`, `huff7_smul`, `huff7_one`, `huff7_C`, `huff7_sum`, `huff7_finsum`, `huff7_idem`,
  `huff7_eq_self_of_not_dvd_eq_zero`, `huff7_eq_self_iff`, `huff7_mul_of_left`,
  `huff7_mul_of_right`, `huff7_single_mul_coe`, `huff7_coe_powerSeries`,
  `eq_of_single_mul_coe_expand_eq`, `coeff_coe_expand_seven_not_dvd`.
* **Garvan's huffing identities for $\xi^{-i}$ and $\xi^{-4i}$**: `huff7_xiInv_pow_eq_sum`,
  `huff7_xiInv_pow`, `huff7_xiUnit_zpow_neg`, `huff7_xiInv_four_mul_pow_eq_sum`,
  `huff7_xiInv_four_mul_pow`.

## Source correspondence

* `main.tex`:
  - Section 2 (`Preliminaries`, lines 170--181, `\eqref{Gu1}`--`\eqref{Gu2}`): `huff7`,
    `huff7_xiInv_pow_eq_sum`, `huff7_xiInv_pow`, `huff7_xiUnit_zpow_neg`,
    `huff7_xiInv_four_mul_pow_eq_sum`, `huff7_xiInv_four_mul_pow`.

## Formalization Notes

None.
-/

public section

open scoped LaurentSeries PowerSeries

namespace Papers.arxiv_2503_02366

/-! ### 1. The Huffing Operator Modulo 7 (`huff7`) -/

/-- The modulo-$7$ huffing operator $H(\sum a(n) q^n) = \sum a(7n) q^{7n}$ on `R⸨X⸩`. -/
@[expose] def huff7 {R : Type*} [Semiring R] (f : R⸨X⸩) : R⸨X⸩ where
  coeff n := if (7 : ℤ) ∣ n then f.coeff n else 0
  isPWO_support' := f.isPWO_support.mono fun n hn ↦ by
    simp only [Function.mem_support, ne_eq] at hn
    rw [HahnSeries.mem_support]
    split_ifs at hn
    · exact hn
    · exact absurd rfl hn

/-- Definitional unfolding of `huff7`. -/
theorem huff7_def {R : Type*} [Semiring R] (f : R⸨X⸩) :
    huff7 f =
      { coeff := fun n ↦ if (7 : ℤ) ∣ n then f.coeff n else 0
        isPWO_support' := f.isPWO_support.mono fun n hn ↦ by
          simp only [Function.mem_support, ne_eq] at hn
          rw [HahnSeries.mem_support]
          split_ifs at hn
          · exact hn
          · exact absurd rfl hn } := rfl

/-- Coefficient extraction for `huff7`. -/
@[simp, grind =]
theorem coeff_huff7 {R : Type*} [Semiring R] (f : R⸨X⸩) (n : ℤ) :
    (huff7 f).coeff n = if (7 : ℤ) ∣ n then f.coeff n else 0 := rfl

/-- Coefficient of `huff7 f` at an exponent divisible by `7`. -/
theorem coeff_huff7_of_dvd {R : Type*} [Semiring R] {n : ℤ} (hn : (7 : ℤ) ∣ n) (f : R⸨X⸩) :
    (huff7 f).coeff n = f.coeff n := by
  rw [coeff_huff7, ite_eq_left hn]

/-- Coefficient of `huff7 f` at an exponent not divisible by `7`. -/
theorem coeff_huff7_of_not_dvd {R : Type*} [Semiring R] {n : ℤ} (hn : ¬ (7 : ℤ) ∣ n)
    (f : R⸨X⸩) : (huff7 f).coeff n = 0 := by
  rw [coeff_huff7, ite_eq_right hn]

/-- Support of `huff7 f` is contained in the support of `f`. -/
theorem support_huff7_subset {R : Type*} [Semiring R] (f : R⸨X⸩) :
    (huff7 f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  rw [coeff_huff7] at hn
  split_ifs at hn
  · exact hn
  · exact absurd rfl hn

/-- `huff7` maps `0` to `0`. -/
@[simp]
theorem huff7_zero {R : Type*} [Semiring R] : huff7 (0 : R⸨X⸩) = 0 := by
  ext n; simp

/-- `huff7` distributes over addition. -/
@[simp]
theorem huff7_add {R : Type*} [Semiring R] (f g : R⸨X⸩) :
    huff7 (f + g) = huff7 f + huff7 g := by
  ext n
  by_cases hn : (7 : ℤ) ∣ n <;> simp [hn]

/-- `huff7` commutes with negation. -/
@[simp]
theorem huff7_neg {R : Type*} [Ring R] (f : R⸨X⸩) : huff7 (-f) = -huff7 f := by
  ext n
  by_cases hn : (7 : ℤ) ∣ n <;> simp [hn]

/-- `huff7` distributes over subtraction. -/
@[simp]
theorem huff7_sub {R : Type*} [Ring R] (f g : R⸨X⸩) :
    huff7 (f - g) = huff7 f - huff7 g := by
  rw [sub_eq_add_neg, huff7_add, huff7_neg, ← sub_eq_add_neg]

/-- `huff7` commutes with scalar multiplication. -/
@[simp]
theorem huff7_smul {R : Type*} [Semiring R] (c : R) (f : R⸨X⸩) :
    huff7 (c • f) = c • huff7 f := by
  ext n
  by_cases hn : (7 : ℤ) ∣ n <;> simp [hn]

/-- `huff7` fixes `1`. -/
@[simp]
theorem huff7_one {R : Type*} [Semiring R] : huff7 (1 : R⸨X⸩) = 1 := by
  ext n
  classical
  by_cases hdvd : (7 : ℤ) ∣ n <;> by_cases h0 : n = 0
  · subst h0; simp [hdvd]
  · simp [hdvd, h0]
  · subst h0; exact absurd (dvd_zero 7) hdvd
  · simp [hdvd, h0]

/-- `huff7` fixes constant Laurent series `HahnSeries.C c`. -/
theorem huff7_C {R : Type*} [Semiring R] (c : R) :
    huff7 (HahnSeries.C c) = HahnSeries.C c := by
  ext n
  classical
  by_cases hdvd : (7 : ℤ) ∣ n <;> by_cases h0 : n = 0
  · subst h0; simp [HahnSeries.C_apply, hdvd]
  · simp [HahnSeries.C_apply, hdvd, h0]
  · subst h0; exact absurd (dvd_zero 7) hdvd
  · simp [HahnSeries.C_apply, hdvd, h0]

/-- `huff7` commutes with finite sums. -/
theorem huff7_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R⸨X⸩) :
    huff7 (∑ i ∈ s, f i) = ∑ i ∈ s, huff7 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, huff7_add, ih, Finset.sum_insert ha]

/-- `huff7` commutes with finitely supported `finsum`s. -/
theorem huff7_finsum {R ι : Type*} [Semiring R] {f : ι → R⸨X⸩}
    (hf : (Function.support f).Finite) :
    huff7 (∑ᶠ i, f i) = ∑ᶠ i, huff7 (f i) := by
  classical
  have hsub : Function.support (fun i ↦ huff7 (f i)) ⊆ Function.support f := by
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi ⊢
    intro h0
    apply hi
    rw [h0, huff7_zero]
  rw [finsum_eq_sum_of_support_subset f hf.coe_toFinset.symm.subset,
    finsum_eq_sum_of_support_subset _ (hsub.trans hf.coe_toFinset.symm.subset), huff7_sum]

/-- `huff7` is idempotent. -/
@[simp]
theorem huff7_idem {R : Type*} [Semiring R] (f : R⸨X⸩) : huff7 (huff7 f) = huff7 f := by
  ext n
  by_cases hn : (7 : ℤ) ∣ n <;> simp [hn]

/-- A series supported solely on exponents divisible by `7` is fixed by `huff7`. -/
theorem huff7_eq_self_of_not_dvd_eq_zero {R : Type*} [Semiring R] {g : R⸨X⸩}
    (hg : ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → g.coeff m = 0) : huff7 g = g := by
  ext n
  rw [coeff_huff7]
  split_ifs with hd
  · rfl
  · exact (hg n hd).symm

/-- Characterization of `huff7 g = g` via vanishing of coefficients outside multiples of `7`. -/
theorem huff7_eq_self_iff {R : Type*} [Semiring R] {g : R⸨X⸩} :
    huff7 g = g ↔ ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → g.coeff m = 0 :=
  ⟨fun h m hm ↦ by rw [← h, coeff_huff7_of_not_dvd hm], huff7_eq_self_of_not_dvd_eq_zero⟩

/-- Left multiplication by a $7$-invariant Laurent series commutes with `huff7`. -/
theorem huff7_mul_of_left {R : Type*} [Semiring R] {g : R⸨X⸩}
    (hg : ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → g.coeff m = 0) (f : R⸨X⸩) :
    huff7 (g * f) = g * huff7 f := by
  ext n
  rw [coeff_huff7, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' f.isPWO_support (support_huff7_subset f)]
  split_ifs with hn
  · refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases h1 : (7 : ℤ) ∣ ij.1
    · have h2 : (7 : ℤ) ∣ ij.2 := by
        rw [show ij.2 = n - ij.1 by omega]
        exact dvd_sub hn h1
      rw [coeff_huff7_of_dvd h2]
    · rw [hg ij.1 h1, zero_mul, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases h1 : (7 : ℤ) ∣ ij.1
    · have h2 : ¬ (7 : ℤ) ∣ ij.2 := fun h2 ↦ hn (by rw [← hsum]; exact dvd_add h1 h2)
      rw [coeff_huff7_of_not_dvd h2, mul_zero]
    · rw [hg ij.1 h1, zero_mul]

/-- Right multiplication by a $7$-invariant Laurent series commutes with `huff7`. -/
theorem huff7_mul_of_right {R : Type*} [Semiring R] (f : R⸨X⸩) {g : R⸨X⸩}
    (hg : ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → g.coeff m = 0) :
    huff7 (f * g) = huff7 f * g := by
  ext n
  rw [coeff_huff7, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' f.isPWO_support (support_huff7_subset f)]
  split_ifs with hn
  · refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases h2 : (7 : ℤ) ∣ ij.2
    · have h1 : (7 : ℤ) ∣ ij.1 := by
        rw [show ij.1 = n - ij.2 by omega]
        exact dvd_sub hn h2
      rw [coeff_huff7_of_dvd h1]
    · rw [hg ij.2 h2, mul_zero, mul_zero]
  · symm
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases h2 : (7 : ℤ) ∣ ij.2
    · have h1 : ¬ (7 : ℤ) ∣ ij.1 := fun h1 ↦ hn (by rw [← hsum]; exact dvd_add h1 h2)
      rw [coeff_huff7_of_not_dvd h1, zero_mul]
    · rw [hg ij.2 h2, mul_zero]

/-- Bridge between `huff7` on shifted coerced power series and `PowerSeries.dissect 7 r`. -/
theorem huff7_single_mul_coe {R : Type*} [CommRing R] {s q : ℤ} {r : ℕ} (hr : r < 7)
    (hsq : s + (r : ℤ) = 7 * q) (g : R⟦X⟧) :
    huff7 (HahnSeries.single s 1 * (g : R⸨X⸩)) =
      HahnSeries.single (7 * q) 1 *
        ((PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.dissect 7 r g) : R⟦X⟧) : R⸨X⸩) := by
  ext m
  rw [coeff_huff7, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hm : (7 : ℤ) ∣ m
  · rw [ite_eq_left hm]
    obtain ⟨a, rfl⟩ := hm
    by_cases haq : q ≤ a
    · have h1 : ¬ 7 * a - s < 0 := by omega
      have h2 : ¬ 7 * a - 7 * q < 0 := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      set t : ℕ := (a - q).natAbs
      have ht : (t : ℤ) = a - q := Int.natAbs_of_nonneg (by omega)
      have hn1 : (7 * a - s).natAbs = 7 * t + r := by omega
      have hn2 : (7 * a - 7 * q).natAbs = 7 * t := by omega
      rw [hn1, hn2, PowerSeries.coeff_expand_mul, PowerSeries.coeff_dissect]
    · have h1 : 7 * a - s < 0 := by omega
      have h2 : 7 * a - 7 * q < 0 := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right hm]
    symm
    split_ifs with hlt
    · rfl
    · refine PowerSeries.coeff_expand_of_not_dvd 7 (NeZero.ne 7) _ ?_
      intro hdvd
      apply hm
      have hsub : (7 : ℤ) ∣ (m - 7 * q) := by
        have hnat : ((m - 7 * q).natAbs : ℤ) = m - 7 * q := Int.natAbs_of_nonneg (by omega)
        rw [← hnat]
        exact Int.natCast_dvd_natCast.mpr hdvd
      rw [show m = (m - 7 * q) + 7 * q by omega]
      exact dvd_add hsub (dvd_mul_right 7 q)

/-- Specialization of `huff7_single_mul_coe` to unshifted power series. -/
theorem huff7_coe_powerSeries {R : Type*} [CommRing R] (f : R⟦X⟧) :
    huff7 (f : R⸨X⸩) =
      ((PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.dissect 7 0 f) : R⟦X⟧) : R⸨X⸩) := by
  have h := huff7_single_mul_coe (R := R) (s := 0) (q := 0) (r := 0) (by decide) rfl f
  simpa only [mul_zero, HahnSeries.single_zero_one, one_mul] using h

/-- Recovering equality of power series from equality after shifting and expanding by `7`. -/
theorem eq_of_single_mul_coe_expand_eq {R : Type*} [CommRing R] (k : ℤ) {f g : R⟦X⟧}
    (h : HahnSeries.single k 1 *
        ((PowerSeries.expand 7 (NeZero.ne 7) f : R⟦X⟧) : R⸨X⸩) =
      HahnSeries.single k 1 *
        ((PowerSeries.expand 7 (NeZero.ne 7) g : R⟦X⟧) : R⸨X⸩)) :
    f = g := by
  ext n
  have hn := congrArg (fun x : R⸨X⸩ ↦ x.coeff (k + (7 * n : ℕ))) h
  have hnonneg : ¬ (7 * (n : ℤ)) < 0 := by omega
  have hnat : (7 * (n : ℤ)).natAbs = 7 * n := by omega
  simpa [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, hnonneg, hnat] using hn

/-- Coerced $7$-expanded power series vanish outside multiples of `7`. -/
theorem coeff_coe_expand_seven_not_dvd {R : Type*} [CommRing R] (g : R⟦X⟧) {m : ℤ}
    (hm : ¬ (7 : ℤ) ∣ m) :
    ((PowerSeries.expand 7 (NeZero.ne 7) g : R⟦X⟧) : R⸨X⸩).coeff m = 0 := by
  rw [PowerSeries.coeff_coe]
  split_ifs with hlt
  · rfl
  · refine PowerSeries.coeff_expand_of_not_dvd 7 (NeZero.ne 7) g ?_
    intro hdvd
    apply hm
    have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by omega)
    rw [← hnat]
    exact Int.natCast_dvd_natCast.mpr hdvd

/-! ### 2. Algebraic Proof of Garvan's Lemma for $\xi^{-i}$ -/

private def sevenInvariantSubring : Subring ℤ⸨X⸩ where
  carrier := {g : ℤ⸨X⸩ | ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → g.coeff m = 0}
  zero_mem' m _ := rfl
  one_mem' m hm := by
    classical
    rw [HahnSeries.coeff_one]
    split_ifs with h0
    · subst h0; exact absurd (dvd_zero 7) hm
    · rfl
  add_mem' ha hb m hm := by simp [ha m hm, hb m hm]
  neg_mem' ha m hm := by simp [ha m hm]
  mul_mem' {a b} ha hb m hm := by
    have hmul : huff7 (a * b) = a * b := by
      rw [huff7_mul_of_left ha b, huff7_eq_self_of_not_dvd_eq_zero hb]
    have h := congrArg (fun x : ℤ⸨X⸩ ↦ x.coeff m) hmul
    rw [coeff_huff7_of_not_dvd hm] at h
    exact h.symm

private lemma mem_sevenInvariant_single_seven_mul (k : ℤ) :
    HahnSeries.single (7 * k) (1 : ℤ) ∈ sevenInvariantSubring := by
  intro m hm
  rw [HahnSeries.coeff_single]
  split_ifs with hmk
  · subst hmk; exact absurd (dvd_mul_right 7 k) hm
  · rfl

private lemma garvanTInv_mem : garvanTInv ∈ sevenInvariantSubring :=
  coeff_garvanTInv_eq_zero_of_not_dvd

private lemma intCast_mem (c : ℤ) : (c : ℤ⸨X⸩) ∈ sevenInvariantSubring := by
  intro m hm
  rw [← HahnSeries.single_zero_intCast, HahnSeries.coeff_single]
  split_ifs with h0
  · subst h0; exact absurd (dvd_zero 7) hm
  · rfl

private noncomputable def proj7 (r : Fin 7) (f : ℤ⸨X⸩) : sevenInvariantSubring :=
  ⟨huff7 (HahnSeries.single (-(r : ℤ)) 1 * f), fun _ hm ↦ coeff_huff7_of_not_dvd hm _⟩

private lemma proj7_add (r : Fin 7) (f g : ℤ⸨X⸩) :
    proj7 r (f + g) = proj7 r f + proj7 r g := by
  apply Subtype.ext
  change huff7 (HahnSeries.single (-(r : ℤ)) 1 * (f + g)) =
    huff7 (HahnSeries.single (-(r : ℤ)) 1 * f) + huff7 (HahnSeries.single (-(r : ℤ)) 1 * g)
  rw [mul_add, huff7_add]

private lemma proj7_mul_subring (r : Fin 7) (f : ℤ⸨X⸩) (c : sevenInvariantSubring) :
    proj7 r (f * (c : ℤ⸨X⸩)) = proj7 r f * c := by
  apply Subtype.ext
  change huff7 (HahnSeries.single (-(r : ℤ)) 1 * (f * (c : ℤ⸨X⸩))) =
    huff7 (HahnSeries.single (-(r : ℤ)) 1 * f) * (c : ℤ⸨X⸩)
  rw [← mul_assoc, huff7_mul_of_right _ c.2]

private lemma proj7_single (r s : Fin 7) :
    proj7 r (HahnSeries.single (s : ℤ) (1 : ℤ)) = if r = s then 1 else 0 := by
  apply Subtype.ext
  change huff7 (HahnSeries.single (-(r : ℤ)) 1 * HahnSeries.single (s : ℤ) (1 : ℤ)) =
    ((if r = s then (1 : sevenInvariantSubring) else 0 : sevenInvariantSubring) : ℤ⸨X⸩)
  rw [HahnSeries.single_mul_single, one_mul]
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left rfl, neg_add_cancel, HahnSeries.single_zero_one, huff7_one]
    rfl
  · rw [ite_eq_right hrs]
    change huff7 (HahnSeries.single (-(r : ℤ) + (s : ℤ)) (1 : ℤ)) = 0
    ext m
    rw [coeff_huff7, HahnSeries.coeff_zero, HahnSeries.coeff_single]
    split_ifs with hdvd hm
    · exfalso
      subst hm
      obtain ⟨q, hq⟩ := hdvd
      omega
    · rfl
    · rfl

private lemma sum_single_mul_proj7 (f : ℤ⸨X⸩) :
    ∑ s : Fin 7, HahnSeries.single (s : ℤ) 1 * (proj7 s f : ℤ⸨X⸩) = f := by
  ext n
  rw [HahnSeries.coeff_sum]
  have hterm : ∀ s : Fin 7,
      (HahnSeries.single (s : ℤ) 1 * (proj7 s f : ℤ⸨X⸩)).coeff n =
        if (7 : ℤ) ∣ (n - (s : ℤ)) then f.coeff n else 0 := fun s ↦ by
    change (HahnSeries.single (s : ℤ) 1 * huff7 (HahnSeries.single (-(s : ℤ)) 1 * f)).coeff n = _
    rw [HahnSeries.coeff_single_mul, one_mul, coeff_huff7]
    split_ifs with hdvd
    · rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel]
    · rfl
  simp_rw [hterm]
  let s₀ : Fin 7 := ⟨(n % 7).toNat, by
    have h1 := Int.emod_nonneg n (by decide : (7 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 7)
    omega⟩
  have hs₀ : (s₀ : ℤ) = n % 7 := by
    have h1 := Int.emod_nonneg n (by decide : (7 : ℤ) ≠ 0)
    exact Int.toNat_of_nonneg h1
  have hdvd₀ : (7 : ℤ) ∣ (n - (s₀ : ℤ)) := by
    rw [hs₀]
    exact ⟨n / 7, by omega⟩
  rw [Finset.sum_eq_single s₀]
  · rw [ite_eq_left hdvd₀]
  · intro s _ hs
    rw [ite_eq_right]
    intro hdvd
    apply hs
    apply Fin.ext
    have hsub : (7 : ℤ) ∣ ((s : ℤ) - (s₀ : ℤ)) := by
      have : (s : ℤ) - (s₀ : ℤ) = (n - (s₀ : ℤ)) - (n - (s : ℤ)) := by omega
      rw [this]
      exact dvd_sub hdvd₀ hdvd
    obtain ⟨q, hq⟩ := hsub
    omega
  · intro hnot; exact absurd (Finset.mem_univ s₀) hnot

private noncomputable def mulMat7 (f : ℤ⸨X⸩) : Matrix (Fin 7) (Fin 7) sevenInvariantSubring :=
  Matrix.of fun r s ↦ proj7 r (f * HahnSeries.single (s : ℤ) 1)

private noncomputable def mulMat7Hom : ℤ⸨X⸩ →+* Matrix (Fin 7) (Fin 7) sevenInvariantSubring where
  toFun := mulMat7
  map_one' := by
    refine Matrix.ext fun r s ↦ ?_
    simp only [mulMat7, Matrix.of_apply, one_mul, proj7_single, Matrix.one_apply]
  map_zero' := by
    refine Matrix.ext fun r s ↦ ?_
    simp only [mulMat7, Matrix.of_apply, zero_mul, Matrix.zero_apply]
    apply Subtype.ext
    change huff7 (HahnSeries.single (-(r : ℤ)) 1 * 0) = 0
    simp
  map_add' f g := by
    refine Matrix.ext fun r s ↦ ?_
    simp only [mulMat7, Matrix.of_apply, add_mul, proj7_add, Matrix.add_apply]
  map_mul' f g := by
    refine Matrix.ext fun r s ↦ ?_
    simp only [mulMat7, Matrix.of_apply, Matrix.mul_apply]
    have hdecomp := congrArg (f * ·) (sum_single_mul_proj7 (g * HahnSeries.single (s : ℤ) 1))
    rw [Finset.mul_sum] at hdecomp
    have h1 : f * g * HahnSeries.single (s : ℤ) 1 =
        ∑ k : Fin 7, (f * HahnSeries.single (k : ℤ) 1) *
          (proj7 k (g * HahnSeries.single (s : ℤ) 1) : ℤ⸨X⸩) := by
      rw [mul_assoc, ← hdecomp]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1]
    have hproj_sum : ∀ (t : Finset (Fin 7)) (u : Fin 7 → ℤ⸨X⸩),
        proj7 r (∑ k ∈ t, u k) = ∑ k ∈ t, proj7 r (u k) := fun t u ↦ by
      classical
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        apply Subtype.ext
        change huff7 (HahnSeries.single (-(r : ℤ)) 1 * 0) = 0
        simp
      | insert a t ha ih => rw [Finset.sum_insert ha, proj7_add, ih, Finset.sum_insert ha]
    rw [hproj_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact proj7_mul_subring r (f * HahnSeries.single (k : ℤ) 1) _

private lemma mulMat7Hom_diag (f : ℤ⸨X⸩) (r : Fin 7) :
    (mulMat7Hom f r r : ℤ⸨X⸩) = huff7 f := by
  change huff7 (HahnSeries.single (-(r : ℤ)) 1 * (f * HahnSeries.single (r : ℤ) 1)) = huff7 f
  rw [mul_comm f _, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
    HahnSeries.single_zero_one, one_mul]

private lemma trace_mulMat7Hom (f : ℤ⸨X⸩) :
    ((mulMat7Hom f).trace : ℤ⸨X⸩) = 7 * huff7 f := by
  change sevenInvariantSubring.subtype (mulMat7Hom f).trace = 7 * huff7 f
  rw [Matrix.trace, map_sum]
  simp_rw [Matrix.diag_apply]
  change ∑ i : Fin 7, (mulMat7Hom f i i : ℤ⸨X⸩) = 7 * huff7 f
  simp_rw [mulMat7Hom_diag]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  norm_cast

private lemma coeff_xiInv_pow_lt (k : ℕ) :
    ∀ m : ℤ, m < 2 * (k : ℤ) → (xiInv ^ k).coeff m = 0 := by
  induction k with
  | zero =>
    intro m hm
    classical
    rw [pow_zero, HahnSeries.coeff_one, ite_eq_right (by omega)]
  | succ k ih =>
    intro m hm
    rw [pow_succ', HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = m := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases h1 : ij.1 < 2
    · rw [coeff_xiInv_lt_two ij.1 h1, zero_mul]
    · have h2 : ij.2 < 2 * (k : ℤ) := by omega
      rw [ih ij.2 h2, mul_zero]

private lemma coeff_xiInv_pow_two_mul (k : ℕ) :
    (xiInv ^ k).coeff (2 * (k : ℤ)) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', HahnSeries.coeff_mul]
    have hmem : (2, 2 * (k : ℤ)) ∈ Finset.antidiagonal xiInv.isPWO_support
        (xiInv ^ k).isPWO_support (2 * ((k + 1 : ℕ) : ℤ)) := by
      rw [Finset.mem_antidiagonal]
      refine ⟨?_, ?_, by push_cast; ring⟩
      · rw [HahnSeries.mem_support, coeff_xiInv_two]; exact one_ne_zero
      · rw [HahnSeries.mem_support, ih]; exact one_ne_zero
    rw [Finset.sum_eq_single (2, 2 * (k : ℤ)) _ (fun h ↦ absurd hmem h)]
    · rw [coeff_xiInv_two, ih, one_mul]
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = 2 * ((k + 1 : ℕ) : ℤ) := (Finset.mem_antidiagonal.mp hij).2.2
      by_cases h1 : ij.1 < 2
      · rw [coeff_xiInv_lt_two ij.1 h1, zero_mul]
      · by_cases h2 : ij.2 < 2 * (k : ℤ)
        · rw [coeff_xiInv_pow_lt k ij.2 h2, mul_zero]
        · exfalso
          apply hne
          ext <;> dsimp <;> omega

private lemma coeff_prod_eq_of_forall_lt_coeff_eq_zero {ι : Type*} (s : Finset ι)
    (g : ι → ℤ⸨X⸩) (a : ι → ℤ) (hg : ∀ k ∈ s, ∀ m < a k, (g k).coeff m = 0) :
    (∀ m < ∑ k ∈ s, a k, (∏ k ∈ s, g k).coeff m = 0) ∧
      (∏ k ∈ s, g k).coeff (∑ k ∈ s, a k) = ∏ k ∈ s, (g k).coeff (a k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, HahnSeries.coeff_one]
    exact ⟨fun m hm ↦ ite_eq_right (by omega), rfl⟩
  | insert i s hi ih =>
    have hg_s := ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    constructor
    · intro m hm
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      have hsum : xy.1 + xy.2 = m := (Finset.mem_antidiagonal.mp hxy).2.2
      by_cases hx : xy.1 < a i
      · rw [hg i (Finset.mem_insert_self i s) xy.1 hx, zero_mul]
      · rw [hg_s.1 xy.2 (by omega), mul_zero]
    · rw [HahnSeries.coeff_mul]
      by_cases hzero : (g i).coeff (a i) = 0 ∨ (∏ k ∈ s, g k).coeff (∑ k ∈ s, a k) = 0
      · rcases hzero with h0 | h0
        · rw [h0, zero_mul]
          refine Finset.sum_eq_zero fun xy hxy ↦ ?_
          have hsum : xy.1 + xy.2 = a i + ∑ k ∈ s, a k := (Finset.mem_antidiagonal.mp hxy).2.2
          by_cases hx : xy.1 < a i
          · rw [hg i (Finset.mem_insert_self i s) xy.1 hx, zero_mul]
          · by_cases hy : xy.2 < ∑ k ∈ s, a k
            · rw [hg_s.1 xy.2 hy, mul_zero]
            · have hxeq : xy.1 = a i := by omega
              rw [hxeq, h0, zero_mul]
        · rw [← hg_s.2, h0, mul_zero]
          refine Finset.sum_eq_zero fun xy hxy ↦ ?_
          have hsum : xy.1 + xy.2 = a i + ∑ k ∈ s, a k := (Finset.mem_antidiagonal.mp hxy).2.2
          by_cases hx : xy.1 < a i
          · rw [hg i (Finset.mem_insert_self i s) xy.1 hx, zero_mul]
          · by_cases hy : xy.2 < ∑ k ∈ s, a k
            · rw [hg_s.1 xy.2 hy, mul_zero]
            · have hyeq : xy.2 = ∑ k ∈ s, a k := by omega
              rw [hyeq, h0, mul_zero]
      · push Not at hzero
        have hmem : (a i, ∑ k ∈ s, a k) ∈
            Finset.antidiagonal (g i).isPWO_support (∏ k ∈ s, g k).isPWO_support
              (a i + ∑ k ∈ s, a k) := by
          rw [Finset.mem_antidiagonal]
          exact ⟨hzero.1, hzero.2, rfl⟩
        rw [Finset.sum_eq_single (a i, ∑ k ∈ s, a k) _ (fun h ↦ absurd hmem h), hg_s.2]
        intro xy hxy hne
        have hsum : xy.1 + xy.2 = a i + ∑ k ∈ s, a k := (Finset.mem_antidiagonal.mp hxy).2.2
        by_cases hx : xy.1 < a i
        · rw [hg i (Finset.mem_insert_self i s) xy.1 hx, zero_mul]
        · by_cases hy : xy.2 < ∑ k ∈ s, a k
          · rw [hg_s.1 xy.2 hy, mul_zero]
          · exfalso; apply hne; ext <;> dsimp <;> omega

private noncomputable def basisMat : Matrix (Fin 7) (Fin 7) sevenInvariantSubring :=
  Matrix.of fun r k ↦ proj7 r (xiInv ^ (k : ℕ))

private noncomputable def companionCoeffs : Fin 7 → sevenInvariantSubring
  | 0 => ⟨garvanTInv ^ 2, sevenInvariantSubring.pow_mem garvanTInv_mem 2⟩
  | 1 => ⟨7 * garvanTInv ^ 2, sevenInvariantSubring.mul_mem (intCast_mem 7)
      (sevenInvariantSubring.pow_mem garvanTInv_mem 2)⟩
  | 2 => ⟨21 * garvanTInv ^ 2, sevenInvariantSubring.mul_mem (intCast_mem 21)
      (sevenInvariantSubring.pow_mem garvanTInv_mem 2)⟩
  | 3 => ⟨49 * garvanTInv ^ 2, sevenInvariantSubring.mul_mem (intCast_mem 49)
      (sevenInvariantSubring.pow_mem garvanTInv_mem 2)⟩
  | 4 => ⟨7 * garvanTInv + 147 * garvanTInv ^ 2, sevenInvariantSubring.add_mem
      (sevenInvariantSubring.mul_mem (intCast_mem 7) garvanTInv_mem)
      (sevenInvariantSubring.mul_mem (intCast_mem 147)
        (sevenInvariantSubring.pow_mem garvanTInv_mem 2))⟩
  | 5 => ⟨35 * garvanTInv + 343 * garvanTInv ^ 2, sevenInvariantSubring.add_mem
      (sevenInvariantSubring.mul_mem (intCast_mem 35) garvanTInv_mem)
      (sevenInvariantSubring.mul_mem (intCast_mem 343)
        (sevenInvariantSubring.pow_mem garvanTInv_mem 2))⟩
  | 6 => ⟨49 * garvanTInv + 343 * garvanTInv ^ 2, sevenInvariantSubring.add_mem
      (sevenInvariantSubring.mul_mem (intCast_mem 49) garvanTInv_mem)
      (sevenInvariantSubring.mul_mem (intCast_mem 343)
        (sevenInvariantSubring.pow_mem garvanTInv_mem 2))⟩

private noncomputable def compMat : Matrix (Fin 7) (Fin 7) sevenInvariantSubring :=
  Matrix.of fun i k ↦
    if (k : ℕ) < 6 then (if (i : ℕ) = (k : ℕ) + 1 then 1 else 0)
    else companionCoeffs i

private lemma proj7_eq_mulMat7Hom_col_zero (f : ℤ⸨X⸩) (r : Fin 7) :
    proj7 r f = mulMat7Hom f r 0 := by
  change proj7 r f = proj7 r (f * HahnSeries.single (0 : ℤ) 1)
  rw [HahnSeries.single_zero_one, mul_one]

private lemma proj7_sum (r : Fin 7) {ι : Type*} (s : Finset ι) (u : ι → ℤ⸨X⸩) :
    proj7 r (∑ i ∈ s, u i) = ∑ i ∈ s, proj7 r (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    apply Subtype.ext
    change huff7 (HahnSeries.single (-(r : ℤ)) 1 * 0) = 0
    simp
  | insert a t ha ih => rw [Finset.sum_insert ha, proj7_add, ih, Finset.sum_insert ha]

private lemma mulMat7Hom_xiInv_mul_basisMat :
    mulMat7Hom xiInv * basisMat = basisMat * compMat := by
  refine Matrix.ext fun r k ↦ ?_
  have hL : (mulMat7Hom xiInv * basisMat) r k = proj7 r (xiInv ^ ((k : ℕ) + 1)) := by
    rw [Matrix.mul_apply]
    have hcol : ∀ i : Fin 7, basisMat i k = mulMat7Hom (xiInv ^ (k : ℕ)) i 0 := fun i ↦ by
      simp only [basisMat, Matrix.of_apply, proj7_eq_mulMat7Hom_col_zero]
    simp_rw [hcol]
    change (mulMat7Hom xiInv * mulMat7Hom (xiInv ^ (k : ℕ))) r 0 = _
    rw [← map_mul, ← pow_succ', proj7_eq_mulMat7Hom_col_zero]
  rw [hL, Matrix.mul_apply]
  by_cases hk6 : (k : ℕ) < 6
  · have hsum : ∑ i : Fin 7, basisMat r i * compMat i k = basisMat r ⟨(k : ℕ) + 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨(k : ℕ) + 1, by omega⟩]
      · simp [compMat, hk6]
      · intro i _ hi
        have hne : (i : ℕ) ≠ (k : ℕ) + 1 := fun heq ↦ hi (Fin.ext heq)
        simp [compMat, hk6, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum]
    rfl
  · have hk_eq : (k : ℕ) = 6 := by omega
    have hRHS : xiInv ^ 7 = ∑ i : Fin 7, xiInv ^ (i : ℕ) * (companionCoeffs i : ℤ⸨X⸩) := by
      rw [xiInv_pow_seven_eq, Fin.sum_univ_seven]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, companionCoeffs]
      change _ =
        xiInv ^ 0 * (garvanTInv ^ 2) + xiInv ^ 1 * (7 * garvanTInv ^ 2) +
          xiInv ^ 2 * (21 * garvanTInv ^ 2) + xiInv ^ (3 : Fin 7).1 * (49 * garvanTInv ^ 2) +
          xiInv ^ (4 : Fin 7).1 * (7 * garvanTInv + 147 * garvanTInv ^ 2) +
          xiInv ^ (5 : Fin 7).1 * (35 * garvanTInv + 343 * garvanTInv ^ 2) +
          xiInv ^ (6 : Fin 7).1 * (49 * garvanTInv + 343 * garvanTInv ^ 2)
      norm_num
      ring
    have hR : ∑ i : Fin 7, basisMat r i * compMat i k = proj7 r (xiInv ^ 7) := by
      rw [hRHS, proj7_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : compMat i k = companionCoeffs i := by simp [compMat, hk6]
      rw [hc, basisMat, Matrix.of_apply, proj7_mul_subring]
    rw [hR, hk_eq]

private def perm2 : Equiv.Perm (Fin 7) where
  toFun k := ⟨(2 * k.1) % 7, Nat.mod_lt _ (by decide)⟩
  invFun r := ⟨(4 * r.1) % 7, Nat.mod_lt _ (by decide)⟩
  left_inv k := by fin_cases k <;> rfl
  right_inv r := by fin_cases r <;> rfl

private lemma perm2_dvd (k : Fin 7) : (7 : ℤ) ∣ (2 * (k : ℤ) - (perm2 k : ℤ)) := by
  fin_cases k <;> decide

private noncomputable def nonnegSubring : Subring ℤ⸨X⸩ where
  carrier := {x : ℤ⸨X⸩ | ∀ m < 0, x.coeff m = 0}
  zero_mem' := fun _ _ ↦ HahnSeries.coeff_zero
  one_mem' := fun m hm ↦ by
    rw [HahnSeries.coeff_one]
    exact ite_eq_right (by omega)
  add_mem' := fun hx hy m hm ↦ by
    rw [HahnSeries.coeff_add, hx m hm, hy m hm, add_zero]
  neg_mem' := fun hx m hm ↦ by
    rw [HahnSeries.coeff_neg, hx m hm, neg_zero]
  mul_mem' := fun {x y} hx hy m hm ↦ by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    simp only [Finset.mem_antidiagonal] at hij
    rcases (by omega : ij.1 < 0 ∨ ij.2 < 0) with h1 | h2
    · rw [hx ij.1 h1, zero_mul]
    · rw [hy ij.2 h2, mul_zero]

private noncomputable def constCoeffHom : nonnegSubring →+* ℤ where
  toFun x := x.1.coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := HahnSeries.coeff_add
  map_mul' x y := by
    change (x.1 * y.1).coeff 0 = x.1.coeff 0 * y.1.coeff 0
    rw [HahnSeries.coeff_mul]
    by_cases h0 : (0 : ℤ) ∈ x.1.support ∧ (0 : ℤ) ∈ y.1.support
    · rw [Finset.sum_eq_single (0, 0)]
      · intro ij hij hne
        simp only [Finset.mem_antidiagonal] at hij
        rcases (by by_contra! hge; exact hne (Prod.ext (by omega) (by omega)) :
            ij.1 < 0 ∨ ij.2 < 0) with h1 | h2
        · rw [x.2 ij.1 h1, zero_mul]
        · rw [y.2 ij.2 h2, mul_zero]
      · intro hnot
        exfalso; apply hnot
        simp only [Finset.mem_antidiagonal]
        exact ⟨h0.1, h0.2, add_zero 0⟩
    · have hsum0 : ∑ ij ∈ Finset.antidiagonal x.1.isPWO_support y.1.isPWO_support 0,
          x.1.coeff ij.1 * y.1.coeff ij.2 = 0 := by
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        simp only [Finset.mem_antidiagonal] at hij
        by_cases h1 : ij.1 < 0
        · rw [x.2 ij.1 h1, zero_mul]
        · by_cases h2 : ij.2 < 0
          · rw [y.2 ij.2 h2, mul_zero]
          · exfalso; apply h0
            have h01 : ij.1 = 0 := by omega
            have h02 : ij.2 = 0 := by omega
            exact ⟨h01 ▸ hij.1, h02 ▸ hij.2.1⟩
      rw [hsum0]
      rcases not_and_or.mp h0 with hx0 | hy0
      · have : x.1.coeff 0 = 0 := by simpa [HahnSeries.mem_support] using hx0
        rw [this, zero_mul]
      · have : y.1.coeff 0 = 0 := by simpa [HahnSeries.mem_support] using hy0
        rw [this, mul_zero]

private lemma scaledBasisEntry_mem (r k : Fin 7) :
    HahnSeries.single ((r : ℤ) - 2 * (k : ℤ)) 1 * (basisMat r k : ℤ⸨X⸩) ∈ nonnegSubring := by
  intro m hm
  change (HahnSeries.single ((r : ℤ) - 2 * (k : ℤ)) 1 *
    huff7 (HahnSeries.single (-(r : ℤ)) 1 * xiInv ^ (k : ℕ))).coeff m = 0
  rw [HahnSeries.coeff_single_mul, one_mul, coeff_huff7, HahnSeries.coeff_single_mul, one_mul]
  split_ifs
  · exact coeff_xiInv_pow_lt (k : ℕ) _ (by omega)
  · rfl

private noncomputable def scaledBasisMat : Matrix (Fin 7) (Fin 7) nonnegSubring :=
  Matrix.of fun r k ↦ ⟨_, scaledBasisEntry_mem r k⟩

private lemma constCoeffHom_scaledBasisMat (r k : Fin 7) :
    constCoeffHom (scaledBasisMat r k) = if r = perm2 k then (1 : ℤ) else 0 := by
  change (HahnSeries.single ((r : ℤ) - 2 * (k : ℤ)) 1 *
    huff7 (HahnSeries.single (-(r : ℤ)) 1 * xiInv ^ (k : ℕ))).coeff 0 = _
  rw [HahnSeries.coeff_single_mul, one_mul]
  have hsub : 0 - ((r : ℤ) - 2 * (k : ℤ)) = 2 * (k : ℤ) - (r : ℤ) := by ring
  rw [hsub]
  by_cases hr : r = perm2 k
  · subst hr
    rw [ite_eq_left rfl, coeff_huff7_of_dvd (perm2_dvd k), HahnSeries.coeff_single_mul,
      one_mul, sub_neg_eq_add, show 2 * (k : ℤ) - (perm2 k : ℤ) + (perm2 k : ℤ) = 2 * (k : ℤ)
        by ring, coeff_xiInv_pow_two_mul]
  · rw [ite_eq_right hr]
    have hnd : ¬ (7 : ℤ) ∣ 2 * (k : ℤ) - (r : ℤ) := by
      intro hdvd
      apply hr
      apply Fin.ext
      have h1 : (2 * (k : ℤ) - (r : ℤ)) % 7 = 0 := Int.emod_eq_zero_of_dvd hdvd
      have h2 : (perm2 k : ℕ) = (2 * (k : ℕ)) % 7 := rfl
      omega
    exact coeff_huff7_of_not_dvd hnd _

private lemma scaledBasisMat_map_eq :
    scaledBasisMat.map nonnegSubring.subtype =
      Matrix.diagonal (fun r : Fin 7 ↦ HahnSeries.single (r : ℤ) 1) *
        basisMat.map sevenInvariantSubring.subtype *
        Matrix.diagonal (fun k : Fin 7 ↦ HahnSeries.single (-(2 * (k : ℤ))) 1) := by
  apply Matrix.ext
  intro r k
  simp only [Matrix.map_apply, scaledBasisMat, Matrix.of_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Subring.coe_subtype]
  rw [mul_assoc, mul_comm (basisMat r k : ℤ⸨X⸩), ← mul_assoc, HahnSeries.single_mul_single,
    one_mul, sub_eq_add_neg]

private lemma scaledBasisMat_constCoeff :
    scaledBasisMat.map constCoeffHom =
      (1 : Matrix (Fin 7) (Fin 7) ℤ).submatrix perm2.symm id := by
  ext r k
  simp only [Matrix.map_apply, constCoeffHom_scaledBasisMat, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Equiv.symm_apply_eq]

private lemma det_map_eq_zero_of_det_eq_zero {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype n] [DecidableEq n] (f : R →+* S) {M : Matrix n n R} (hM : M.det = 0) :
    (M.map f).det = 0 := by
  have hm := RingHom.map_det f M
  rw [RingHom.mapMatrix_apply, hM, map_zero] at hm
  exact hm.symm

private lemma det_one_submatrix_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : ((1 : Matrix n n ℤ).submatrix σ id).det ≠ 0 := by
  rw [Matrix.det_permute, Matrix.det_one, mul_one]
  exact Units.ne_zero _

private lemma scaledBasisMat_det_ne_zero : scaledBasisMat.det ≠ 0 := by
  intro hB_det
  have hc_det := det_map_eq_zero_of_det_eq_zero constCoeffHom hB_det
  rw [scaledBasisMat_constCoeff] at hc_det
  exact det_one_submatrix_ne_zero perm2.symm hc_det

private lemma det_mul_mul_eq_zero_of_det_eq_zero {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {A M B : Matrix n n R} (hM : M.det = 0) :
    (A * M * B).det = 0 := by
  rw [Matrix.det_mul, Matrix.det_mul, hM, mul_zero, zero_mul]

private lemma scaledBasisMat_map_det_zero
    (hmap_det : (basisMat.map sevenInvariantSubring.subtype).det = 0) :
    (scaledBasisMat.map nonnegSubring.subtype).det = 0 := by
  rw [scaledBasisMat_map_eq]
  exact det_mul_mul_eq_zero_of_det_eq_zero hmap_det

private lemma scaledBasisMat_det_zero_of_map
    (hmap_det : (basisMat.map sevenInvariantSubring.subtype).det = 0) :
    scaledBasisMat.det = 0 := by
  apply nonnegSubring.subtype_injective
  have hm := RingHom.map_det nonnegSubring.subtype scaledBasisMat
  rw [RingHom.mapMatrix_apply, scaledBasisMat_map_det_zero hmap_det] at hm
  exact hm.trans (map_zero _).symm

private lemma basisMat_det_ne_zero : basisMat.det ≠ 0 := by
  intro hdet
  exact scaledBasisMat_det_ne_zero (scaledBasisMat_det_zero_of_map
    (det_map_eq_zero_of_det_eq_zero sevenInvariantSubring.subtype hdet))

private lemma det_compPolyMat {A : Type*} [CommRing A] (n : ℕ) (x : A) (v : Fin (n + 1) → A) :
    (Matrix.of (fun i j : Fin (n + 1) ↦
      (if (i : ℕ) = (j : ℕ) then (1 : A) else 0) -
      x * (if (j : ℕ) < n then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) else v i))).det =
      1 - ∑ k : Fin (n + 1), v (Fin.rev k) * x ^ ((k : ℕ) + 1) := by
  induction n with
  | zero =>
    rw [Matrix.det_eq_elem_of_card_eq_one (Fintype.card_fin 1) 0]
    simp [mul_comm]
  | succ n ih =>
    let M : Matrix (Fin (n + 2)) (Fin (n + 2)) A := Matrix.of (fun i j : Fin (n + 2) ↦
      (if (i : ℕ) = (j : ℕ) then (1 : A) else 0) -
      x * (if (j : ℕ) < n + 1 then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) else v i))
    rw [Matrix.det_succ_row_zero (n := n + 1)]
    have hsplit : ∑ j : Fin (n + 2), (-1 : A) ^ (j : ℕ) * M 0 j *
        (M.submatrix Fin.succ j.succAbove).det =
        (-1 : A) ^ 0 * M 0 0 * (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det +
        (-1 : A) ^ (n + 1) * M 0 ⟨n + 1, by omega⟩ *
          (M.submatrix Fin.succ (⟨n + 1, by omega⟩ : Fin (n + 2)).succAbove).det := by
      have h0 : (0 : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by simp [Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase (0 : Fin (n + 2))).erase ⟨n + 1, by omega⟩,
          (-1 : A) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          (Fin.ext h)
        have hjn : (j : ℕ) ≤ n := by
          have hne : j ≠ ⟨n + 1, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hlt : (j : ℕ) < n + 2 := j.isLt
          have hne' : (j : ℕ) ≠ n + 1 := fun h ↦ hne (Fin.ext h)
          omega
        simp [M, hj0.symm, hjn]
      rw [hrest, add_zero]
      simp only [Fin.val_zero, pow_zero, one_mul]
    change ∑ j : Fin (n + 2), (-1 : A) ^ (j : ℕ) * M 0 j *
        (M.submatrix Fin.succ j.succAbove).det = _
    rw [hsplit]
    have hM00 : M 0 0 = 1 := by simp [M]
    have hM0n : M 0 ⟨n + 1, by omega⟩ = -(v 0 * x) := by
      simp [M]
      ring
    have hsub0 : M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
        Matrix.of (fun i j : Fin (n + 1) ↦
          (if (i : ℕ) = (j : ℕ) then (1 : A) else 0) -
          x * (if (j : ℕ) < n then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0)
            else (v ∘ Fin.succ) i)) := by
      ext i j
      simp [M]
    have hsubn_tri : (M.submatrix Fin.succ
        (⟨n + 1, by omega⟩ : Fin (n + 2)).succAbove).IsUpperTriangular := by
      intro i j hij
      have hji : (j : ℕ) < (i : ℕ) := hij
      have hj_lt : ((⟨n + 1, by omega⟩ : Fin (n + 2)).succAbove j : ℕ) = j := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact j.isLt
      have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hne1 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
      have hne2 : (i : ℕ) ≠ (j : ℕ) := by omega
      simp [M, hj_lt, hj_le, hne1, hne2]
    have hsubn_det : (M.submatrix Fin.succ
        (⟨n + 1, by omega⟩ : Fin (n + 2)).succAbove).det = (-x) ^ (n + 1) := by
      rw [Matrix.det_of_isUpperTriangular hsubn_tri]
      have hdiag : ∀ i : Fin (n + 1),
          (M.submatrix Fin.succ (⟨n + 1, by omega⟩ : Fin (n + 2)).succAbove) i i = -x := by
        intro i
        have hi_lt : ((⟨n + 1, by omega⟩ : Fin (n + 2)).succAbove i : ℕ) = i := by
          rw [Fin.succAbove_of_castSucc_lt]
          · rfl
          · exact i.isLt
        have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
        simp [M, hi_lt, hi_le]
      simp_rw [hdiag]
      rw [Finset.prod_const, Finset.card_fin]
    rw [hM00, hM0n, hsub0, ih (v ∘ Fin.succ), hsubn_det]
    have hsign : (-1 : A) ^ 0 = 1 := pow_zero _
    have hsign2 : (-1 : A) ^ (n + 1) * -(v 0 * x) * (-x) ^ (n + 1) =
        -(v 0 * x ^ (n + 2)) := by
      calc (-1 : A) ^ (n + 1) * -(v 0 * x) * (-x) ^ (n + 1)
          = - (v 0 * x * ((-1 : A) * -x) ^ (n + 1)) := by rw [mul_pow]; ring
        _ = - (v 0 * x ^ (n + 2)) := by
            rw [neg_one_mul, neg_neg, mul_assoc (v 0), ← pow_succ']
    rw [hsign, one_mul, one_mul, hsign2]
    conv_rhs => rw [Fin.sum_univ_castSucc, Fin.rev_last, Fin.val_last]
    have hrev : ∀ k : Fin (n + 1),
        (v ∘ Fin.succ) (Fin.rev k) * x ^ ((k : ℕ) + 1) =
          v (Fin.rev k.castSucc) * x ^ ((k.castSucc : ℕ) + 1) := fun k ↦ by
      simp [Fin.rev_castSucc]
    simp_rw [hrev]
    ring

private lemma charpolyRev_compMat :
    compMat.charpolyRev =
      1 - ∑ k : Fin 7, Polynomial.C (companionCoeffs (Fin.rev k)) *
        Polynomial.X ^ ((k : ℕ) + 1) := by
  rw [Matrix.charpolyRev]
  have hmat : 1 - (Polynomial.X : Polynomial sevenInvariantSubring) •
      compMat.map Polynomial.C =
      Matrix.of (fun i j : Fin 7 ↦
        (if (i : ℕ) = (j : ℕ) then (1 : Polynomial sevenInvariantSubring) else 0) -
        Polynomial.X * (if (j : ℕ) < 6 then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0)
          else Polynomial.C (companionCoeffs i))) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, compMat, Matrix.of_apply]
    have hif1 : (if i = j then (1 : Polynomial sevenInvariantSubring) else 0) =
        if (i : ℕ) = (j : ℕ) then 1 else 0 := by
      split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (Fin.ext h2) h1 |
        exact absurd (congrArg Fin.val h1) h2
    rw [hif1]
    congr 2
    split_ifs <;> simp
  rw [hmat, det_compPolyMat 6 Polynomial.X (fun i ↦ Polynomial.C (companionCoeffs i))]

private lemma charpolyRev_mulMat7Hom_xiInv :
    (mulMat7Hom xiInv).charpolyRev = compMat.charpolyRev := by
  let L := sevenInvariantSubring
  let K := FractionRing L
  let φ : L →+* K := algebraMap L K
  have hφ : Function.Injective φ := IsFractionRing.injective L K
  have hdetK : (basisMat.map φ).det ≠ 0 := by
    have hdet : φ basisMat.det = (basisMat.map φ).det := RingHom.map_det φ basisMat
    rw [← hdet]
    exact fun h ↦ basisMat_det_ne_zero (hφ (h.trans (map_zero φ).symm))
  let Pu : (Matrix (Fin 7) (Fin 7) K)ˣ :=
    Matrix.nonsingInvUnit (basisMat.map φ) (Ne.isUnit hdetK)
  have hPu : (Pu : Matrix (Fin 7) (Fin 7) K) = basisMat.map φ := rfl
  have hconj : (mulMat7Hom xiInv).map φ * (Pu : Matrix (Fin 7) (Fin 7) K) =
      (Pu : Matrix (Fin 7) (Fin 7) K) * compMat.map φ := by
    have h := congrArg (Matrix.map · φ) mulMat7Hom_xiInv_mul_basisMat
    rw [Matrix.map_mul, Matrix.map_mul] at h
    simpa only [hPu] using h
  have hM : (mulMat7Hom xiInv).map φ =
      (Pu : Matrix (Fin 7) (Fin 7) K) *
        (compMat.map φ * ((Pu⁻¹ : _) : Matrix (Fin 7) (Fin 7) K)) := by
    calc (mulMat7Hom xiInv).map φ
        = ((mulMat7Hom xiInv).map φ * (Pu : Matrix (Fin 7) (Fin 7) K)) *
            ((Pu⁻¹ : _) : Matrix (Fin 7) (Fin 7) K) := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = ((Pu : Matrix (Fin 7) (Fin 7) K) * compMat.map φ) *
            ((Pu⁻¹ : _) : Matrix (Fin 7) (Fin 7) K) := by rw [hconj]
      _ = _ := by rw [Matrix.mul_assoc]
  have hcharK : ((mulMat7Hom xiInv).map φ).charpolyRev = (compMat.map φ).charpolyRev := by
    rw [hM, Matrix.charpolyRev_mul_comm, Matrix.mul_assoc (compMat.map φ),
      Units.inv_mul, Matrix.mul_one]
  rw [Matrix.charpolyRev_map, Matrix.charpolyRev_map] at hcharK
  exact Polynomial.map_injective φ hφ hcharK

private noncomputable def garvanMSevenRowPoly (i : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (2 * i + 1), Polynomial.C (garvanM i j) * Polynomial.X ^ j

private noncomputable def compCoeffPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => -(49 * Polynomial.X + 343 * Polynomial.X ^ 2)
  | 2 => -(35 * Polynomial.X + 343 * Polynomial.X ^ 2)
  | 3 => -(7 * Polynomial.X + 147 * Polynomial.X ^ 2)
  | 4 => -(49 * Polynomial.X ^ 2)
  | 5 => -(21 * Polynomial.X ^ 2)
  | 6 => -(7 * Polynomial.X ^ 2)
  | 7 => -(Polynomial.X ^ 2)
  | _ => 0

private lemma aeval_compCoeffPoly (r : ℕ) :
    Polynomial.aeval (⟨garvanTInv, garvanTInv_mem⟩ : sevenInvariantSubring)
        (compCoeffPoly r) = compMat.charpolyRev.coeff r := by
  rw [charpolyRev_compMat]
  have hcoeff : ∀ k : Fin 7,
      (Polynomial.C (companionCoeffs (Fin.rev k)) *
        Polynomial.X ^ ((k : ℕ) + 1)).coeff r =
        if r = (k : ℕ) + 1 then companionCoeffs (Fin.rev k) else 0 := fun k ↦ by
    rw [Polynomial.coeff_C_mul_X_pow]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [compCoeffPoly]
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_one, hr0, ↓reduceIte, zero_sub,
      Fin.sum_univ_seven, Polynomial.coeff_add, hcoeff]
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ 8 ≤ r) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr8
    · refine sevenInvariantSubring.subtype_injective ?_
      simp only [compCoeffPoly, companionCoeffs, map_neg, map_add, map_mul, map_pow,
        map_ofNat, Polynomial.aeval_X, Fin.rev]
      dsimp; ring
    · refine sevenInvariantSubring.subtype_injective ?_
      simp only [compCoeffPoly, companionCoeffs, map_neg, map_add, map_mul, map_pow,
        map_ofNat, Polynomial.aeval_X, Fin.rev]
      dsimp; ring
    · refine sevenInvariantSubring.subtype_injective ?_
      simp only [compCoeffPoly, companionCoeffs, map_neg, map_add, map_mul, map_pow,
        map_ofNat, Polynomial.aeval_X, Fin.rev]
      dsimp; ring
    · refine sevenInvariantSubring.subtype_injective ?_
      simp only [compCoeffPoly, companionCoeffs, map_neg, map_mul, map_pow,
        map_ofNat, Polynomial.aeval_X, Fin.rev]
      dsimp; ring
    · refine sevenInvariantSubring.subtype_injective ?_
      simp only [compCoeffPoly, companionCoeffs, map_neg, map_mul, map_pow,
        map_ofNat, Polynomial.aeval_X, Fin.rev]
      dsimp; ring
    · refine sevenInvariantSubring.subtype_injective ?_
      simp only [compCoeffPoly, companionCoeffs, map_neg, map_mul, map_pow,
        map_ofNat, Polynomial.aeval_X, Fin.rev]
      dsimp; ring
    · apply Subtype.ext
      simp only [compCoeffPoly, companionCoeffs, map_neg, map_pow,
        Polynomial.aeval_X, Fin.rev]
      dsimp; ring
    · apply Subtype.ext
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · simp [compCoeffPoly]

private lemma garvanMBase_eq (i j : ℕ) (v : ℤ) (h : (garvanMBase i j == v) = true) :
    garvanMBase i j = v :=
  beq_iff_eq.mp h

private lemma garvanMSevenRowPoly_eq (i : ℕ) (hi1 : 1 ≤ i) (hi7 : i ≤ 7) :
    garvanMSevenRowPoly i =
      ∑ j ∈ Finset.range (2 * i + 1), Polynomial.C (garvanMBase i j) * Polynomial.X ^ j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · have hi' : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [garvanM_zero_right, garvanMBase_eq _ 0 0 rfl]
  · rw [garvanM_of_le_seven (by omega : i ≠ 0) hj0 hi7]

private lemma garvanMSevenRowPoly_1 :
    garvanMSevenRowPoly 1 = 7 * Polynomial.X + 7 ^ 2 * Polynomial.X ^ 2 := by
  rw [garvanMSevenRowPoly_eq 1 (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [garvanMBase_eq 1 0 0 rfl, garvanMBase_eq 1 1 7 rfl, garvanMBase_eq 1 2 (7 ^ 2) rfl]
  norm_num

private lemma garvanMSevenRowPoly_2 :
    garvanMSevenRowPoly 2 =
      10 * Polynomial.X + (9 * 7 ^ 2) * Polynomial.X ^ 2 +
        (2 * 7 ^ 4) * Polynomial.X ^ 3 + 7 ^ 5 * Polynomial.X ^ 4 := by
  rw [garvanMSevenRowPoly_eq 2 (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [garvanMBase_eq 2 0 0 rfl, garvanMBase_eq 2 1 10 rfl,
    garvanMBase_eq 2 2 (9 * 7 ^ 2) rfl, garvanMBase_eq 2 3 (2 * 7 ^ 4) rfl,
    garvanMBase_eq 2 4 (7 ^ 5) rfl]
  norm_num

private lemma garvanMSevenRowPoly_3 :
    garvanMSevenRowPoly 3 =
      3 * Polynomial.X + (114 * 7) * Polynomial.X ^ 2 +
        (85 * 7 ^ 3) * Polynomial.X ^ 3 + (24 * 7 ^ 5) * Polynomial.X ^ 4 +
        (3 * 7 ^ 7) * Polynomial.X ^ 5 + 7 ^ 8 * Polynomial.X ^ 6 := by
  rw [garvanMSevenRowPoly_eq 3 (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [garvanMBase_eq 3 0 0 rfl, garvanMBase_eq 3 1 3 rfl,
    garvanMBase_eq 3 2 (114 * 7) rfl, garvanMBase_eq 3 3 (85 * 7 ^ 3) rfl,
    garvanMBase_eq 3 4 (24 * 7 ^ 5) rfl, garvanMBase_eq 3 5 (3 * 7 ^ 7) rfl,
    garvanMBase_eq 3 6 (7 ^ 8) rfl]
  norm_num

private lemma garvanMSevenRowPoly_4 :
    garvanMSevenRowPoly 4 =
      (82 * 7) * Polynomial.X ^ 2 + (176 * 7 ^ 3) * Polynomial.X ^ 3 +
        (845 * 7 ^ 4) * Polynomial.X ^ 4 + (272 * 7 ^ 6) * Polynomial.X ^ 5 +
        (46 * 7 ^ 8) * Polynomial.X ^ 6 + (4 * 7 ^ 10) * Polynomial.X ^ 7 +
        7 ^ 11 * Polynomial.X ^ 8 := by
  rw [garvanMSevenRowPoly_eq 4 (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [garvanMBase_eq 4 0 0 rfl, garvanMBase_eq 4 1 0 rfl,
    garvanMBase_eq 4 2 (82 * 7) rfl, garvanMBase_eq 4 3 (176 * 7 ^ 3) rfl,
    garvanMBase_eq 4 4 (845 * 7 ^ 4) rfl, garvanMBase_eq 4 5 (272 * 7 ^ 6) rfl,
    garvanMBase_eq 4 6 (46 * 7 ^ 8) rfl, garvanMBase_eq 4 7 (4 * 7 ^ 10) rfl,
    garvanMBase_eq 4 8 (7 ^ 11) rfl]
  norm_num

private lemma garvanMSevenRowPoly_5 :
    garvanMSevenRowPoly 5 =
      190 * Polynomial.X ^ 2 + (1265 * 7 ^ 2) * Polynomial.X ^ 3 +
        (1895 * 7 ^ 4) * Polynomial.X ^ 4 + (1233 * 7 ^ 6) * Polynomial.X ^ 5 +
        (3025 * 7 ^ 7) * Polynomial.X ^ 6 + (620 * 7 ^ 9) * Polynomial.X ^ 7 +
        (75 * 7 ^ 11) * Polynomial.X ^ 8 + (5 * 7 ^ 13) * Polynomial.X ^ 9 +
        7 ^ 14 * Polynomial.X ^ 10 := by
  rw [garvanMSevenRowPoly_eq 5 (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [garvanMBase_eq 5 0 0 rfl, garvanMBase_eq 5 1 0 rfl,
    garvanMBase_eq 5 2 190 rfl, garvanMBase_eq 5 3 (1265 * 7 ^ 2) rfl,
    garvanMBase_eq 5 4 (1895 * 7 ^ 4) rfl, garvanMBase_eq 5 5 (1233 * 7 ^ 6) rfl,
    garvanMBase_eq 5 6 (3025 * 7 ^ 7) rfl, garvanMBase_eq 5 7 (620 * 7 ^ 9) rfl,
    garvanMBase_eq 5 8 (75 * 7 ^ 11) rfl, garvanMBase_eq 5 9 (5 * 7 ^ 13) rfl,
    garvanMBase_eq 5 10 (7 ^ 14) rfl]
  norm_num

private lemma garvanMSevenRowPoly_6 :
    garvanMSevenRowPoly 6 =
      27 * Polynomial.X ^ 2 + (736 * 7 ^ 2) * Polynomial.X ^ 3 +
        (16782 * 7 ^ 3) * Polynomial.X ^ 4 + (20424 * 7 ^ 5) * Polynomial.X ^ 5 +
        (12825 * 7 ^ 7) * Polynomial.X ^ 6 + (4770 * 7 ^ 9) * Polynomial.X ^ 7 +
        (7830 * 7 ^ 10) * Polynomial.X ^ 8 + (1178 * 7 ^ 12) * Polynomial.X ^ 9 +
        (111 * 7 ^ 14) * Polynomial.X ^ 10 + (6 * 7 ^ 16) * Polynomial.X ^ 11 +
        7 ^ 17 * Polynomial.X ^ 12 := by
  rw [garvanMSevenRowPoly_eq 6 (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [garvanMBase_eq 6 0 0 rfl, garvanMBase_eq 6 1 0 rfl,
    garvanMBase_eq 6 2 27 rfl, garvanMBase_eq 6 3 (736 * 7 ^ 2) rfl,
    garvanMBase_eq 6 4 (16782 * 7 ^ 3) rfl, garvanMBase_eq 6 5 (20424 * 7 ^ 5) rfl,
    garvanMBase_eq 6 6 (12825 * 7 ^ 7) rfl, garvanMBase_eq 6 7 (4770 * 7 ^ 9) rfl,
    garvanMBase_eq 6 8 (7830 * 7 ^ 10) rfl, garvanMBase_eq 6 9 (1178 * 7 ^ 12) rfl,
    garvanMBase_eq 6 10 (111 * 7 ^ 14) rfl, garvanMBase_eq 6 11 (6 * 7 ^ 16) rfl,
    garvanMBase_eq 6 12 (7 ^ 17) rfl]
  norm_num

private lemma garvanMSevenRowPoly_7 :
    garvanMSevenRowPoly 7 =
      Polynomial.X ^ 2 + (253 * 7 ^ 2) * Polynomial.X ^ 3 +
        (1902 * 7 ^ 4) * Polynomial.X ^ 4 + (4246 * 7 ^ 6) * Polynomial.X ^ 5 +
        (31540 * 7 ^ 7) * Polynomial.X ^ 6 + (19302 * 7 ^ 9) * Polynomial.X ^ 7 +
        (7501 * 7 ^ 11) * Polynomial.X ^ 8 + (1944 * 7 ^ 13) * Polynomial.X ^ 9 +
        (2397 * 7 ^ 14) * Polynomial.X ^ 10 + (285 * 7 ^ 16) * Polynomial.X ^ 11 +
        (22 * 7 ^ 18) * Polynomial.X ^ 12 + 7 ^ 20 * Polynomial.X ^ 13 +
        7 ^ 20 * Polynomial.X ^ 14 := by
  rw [garvanMSevenRowPoly_eq 7 (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [garvanMBase_eq 7 0 0 rfl, garvanMBase_eq 7 1 0 rfl,
    garvanMBase_eq 7 2 1 rfl, garvanMBase_eq 7 3 (253 * 7 ^ 2) rfl,
    garvanMBase_eq 7 4 (1902 * 7 ^ 4) rfl, garvanMBase_eq 7 5 (4246 * 7 ^ 6) rfl,
    garvanMBase_eq 7 6 (31540 * 7 ^ 7) rfl, garvanMBase_eq 7 7 (19302 * 7 ^ 9) rfl,
    garvanMBase_eq 7 8 (7501 * 7 ^ 11) rfl, garvanMBase_eq 7 9 (1944 * 7 ^ 13) rfl,
    garvanMBase_eq 7 10 (2397 * 7 ^ 14) rfl, garvanMBase_eq 7 11 (285 * 7 ^ 16) rfl,
    garvanMBase_eq 7 12 (22 * 7 ^ 18) rfl, garvanMBase_eq 7 13 (7 ^ 20) rfl,
    garvanMBase_eq 7 14 (7 ^ 20) rfl]
  norm_num

private lemma newton_check_le_seven (r : ℕ) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) :
    (r : Polynomial ℤ) * compCoeffPoly r +
      ∑ j ∈ Finset.range r, compCoeffPoly (r - (j + 1)) *
        (7 * garvanMSevenRowPoly (j + 1)) = 0 := by
  interval_cases r
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    simp only [compCoeffPoly, garvanMSevenRowPoly_1]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    simp only [compCoeffPoly, garvanMSevenRowPoly_1, garvanMSevenRowPoly_2]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    simp only [compCoeffPoly, garvanMSevenRowPoly_1, garvanMSevenRowPoly_2,
      garvanMSevenRowPoly_3]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    simp only [compCoeffPoly, garvanMSevenRowPoly_1, garvanMSevenRowPoly_2,
      garvanMSevenRowPoly_3, garvanMSevenRowPoly_4]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    simp only [compCoeffPoly, garvanMSevenRowPoly_1, garvanMSevenRowPoly_2,
      garvanMSevenRowPoly_3, garvanMSevenRowPoly_4, garvanMSevenRowPoly_5]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    simp only [compCoeffPoly, garvanMSevenRowPoly_1, garvanMSevenRowPoly_2,
      garvanMSevenRowPoly_3, garvanMSevenRowPoly_4, garvanMSevenRowPoly_5,
      garvanMSevenRowPoly_6]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    simp only [compCoeffPoly, garvanMSevenRowPoly_1, garvanMSevenRowPoly_2,
      garvanMSevenRowPoly_3, garvanMSevenRowPoly_4, garvanMSevenRowPoly_5,
      garvanMSevenRowPoly_6, garvanMSevenRowPoly_7]; ring

private lemma huff7_xiInv_pow_base {r : ℕ} (hr1 : 1 ≤ r) (hr7 : r ≤ 7) :
    huff7 (xiInv ^ r) = ∑ j ∈ Finset.Icc 1 (2 * r), (garvanM r j : ℤ⸨X⸩) * garvanTInv ^ j := by
  let u : sevenInvariantSubring := ⟨garvanTInv, garvanTInv_mem⟩
  let target : ℕ → sevenInvariantSubring := fun i ↦
    Polynomial.aeval u (garvanMSevenRowPoly i)
  suffices htr : ∀ m : ℕ, 1 ≤ m → m ≤ 7 → (mulMat7Hom xiInv ^ m).trace = 7 * target m by
    have htr_pow : (mulMat7Hom xiInv ^ r).trace = (mulMat7Hom (xiInv ^ r)).trace :=
      congrArg Matrix.trace (map_pow mulMat7Hom xiInv r).symm
    have hcoe := congrArg sevenInvariantSubring.subtype (htr r hr1 hr7)
    rw [htr_pow, map_mul] at hcoe
    change ((mulMat7Hom (xiInv ^ r)).trace : ℤ⸨X⸩) = _ at hcoe
    rw [trace_mulMat7Hom] at hcoe
    have htarget : sevenInvariantSubring.subtype (target r) =
        ∑ j ∈ Finset.Icc 1 (2 * r), (garvanM r j : ℤ⸨X⸩) * garvanTInv ^ j := by
      simp only [target, garvanMSevenRowPoly, map_sum, map_mul, map_pow,
        Polynomial.aeval_X, eq_intCast, map_intCast]
      change ∑ x ∈ Finset.range (2 * r + 1), (garvanM r x : ℤ⸨X⸩) * garvanTInv ^ x = _
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * r + 1),
        garvanM_zero_right, Int.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have h7 : (7 : ℤ⸨X⸩) ≠ 0 := by
      intro h0
      have := congrArg (fun x : ℤ⸨X⸩ ↦ x.coeff 0) h0
      rw [← HahnSeries.single_zero_ofNat 7, HahnSeries.coeff_single, ite_eq_left rfl,
        HahnSeries.coeff_zero] at this
      exact absurd this (by decide)
    have hcoe7 : sevenInvariantSubring.subtype 7 = (7 : ℤ⸨X⸩) := rfl
    rw [hcoe7, htarget] at hcoe
    exact mul_left_cancel₀ h7 hcoe
  intro m hm1 hm7
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm' : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
    obtain ⟨m₀, rfl⟩ := hm'
    have hnewton := Matrix.mul_coeff_charpolyRev_eq_neg_sum (mulMat7Hom xiInv) (m₀ + 1)
    rw [charpolyRev_mulMat7Hom_xiInv] at hnewton
    have heval := congrArg (Polynomial.aeval u) (newton_check_le_seven (m₀ + 1) hm1 hm7)
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_sum, map_zero] at heval
    have haev : ∀ k : ℕ, Polynomial.aeval u (compCoeffPoly k) = compMat.charpolyRev.coeff k :=
      aeval_compCoeffPoly
    simp_rw [haev] at heval
    have hIH : ∑ j ∈ Finset.range m₀, compMat.charpolyRev.coeff (m₀ + 1 - (j + 1)) *
        ((mulMat7Hom xiInv ^ (j + 1)).trace) =
        ∑ j ∈ Finset.range m₀, compMat.charpolyRev.coeff (m₀ + 1 - (j + 1)) *
          (7 * target (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m₀ := Finset.mem_range.mp hj
      rw [ih (j + 1) (by omega) (by omega) (by omega)]
    rw [Finset.sum_range_succ, Nat.sub_self, Matrix.coeff_charpolyRev_zero, one_mul]
      at hnewton heval
    rw [hIH] at hnewton
    change _ = 7 * Polynomial.aeval u (garvanMSevenRowPoly (m₀ + 1))
    linear_combination hnewton - heval

/-- Garvan's huffing formula for $\xi^{-i}$ (finite-sum form):
$H(\xi^{-i}) = \sum_{j = 1}^{2i} m_{i, j} T^{-j}$ for all $i \ge 1$. -/
theorem huff7_xiInv_pow_eq_sum {i : ℕ} (hi : 1 ≤ i) :
    huff7 (xiInv ^ i) = ∑ j ∈ Finset.Icc 1 (2 * i), (garvanM i j : ℤ⸨X⸩) * garvanTInv ^ j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi7 : i ≤ 7
    · exact huff7_xiInv_pow_base hi hi7
    · have hi8 : 8 ≤ i := by omega
      have hpow : xiInv ^ i = xiInv ^ 7 * xiInv ^ (i - 7) := by
        rw [← pow_add]; congr 1; omega
      have hmul := congrArg (· * xiInv ^ (i - 7)) xiInv_pow_seven_eq
      rw [← hpow] at hmul
      have hR : ((49 * garvanTInv + 343 * garvanTInv ^ 2) * xiInv ^ 6 +
            (35 * garvanTInv + 343 * garvanTInv ^ 2) * xiInv ^ 5 +
            (7 * garvanTInv + 147 * garvanTInv ^ 2) * xiInv ^ 4 +
            49 * garvanTInv ^ 2 * xiInv ^ 3 + 21 * garvanTInv ^ 2 * xiInv ^ 2 +
            7 * garvanTInv ^ 2 * xiInv + garvanTInv ^ 2) * xiInv ^ (i - 7) =
          ((7 : ℤ) : ℤ⸨X⸩) * garvanTInv * xiInv ^ (i - 3) +
            ((35 : ℤ) : ℤ⸨X⸩) * garvanTInv * xiInv ^ (i - 2) +
            ((49 : ℤ) : ℤ⸨X⸩) * garvanTInv * xiInv ^ (i - 1) +
            garvanTInv ^ 2 * xiInv ^ (i - 7) +
            ((7 : ℤ) : ℤ⸨X⸩) * garvanTInv ^ 2 * xiInv ^ (i - 6) +
            ((21 : ℤ) : ℤ⸨X⸩) * garvanTInv ^ 2 * xiInv ^ (i - 5) +
            ((49 : ℤ) : ℤ⸨X⸩) * garvanTInv ^ 2 * xiInv ^ (i - 4) +
            ((147 : ℤ) : ℤ⸨X⸩) * garvanTInv ^ 2 * xiInv ^ (i - 3) +
            ((343 : ℤ) : ℤ⸨X⸩) * garvanTInv ^ 2 * xiInv ^ (i - 2) +
            ((343 : ℤ) : ℤ⸨X⸩) * garvanTInv ^ 2 * xiInv ^ (i - 1) := by
        have h6 : xiInv ^ 6 * xiInv ^ (i - 7) = xiInv ^ (i - 1) := by
          rw [← pow_add]; congr 1; omega
        have h5 : xiInv ^ 5 * xiInv ^ (i - 7) = xiInv ^ (i - 2) := by
          rw [← pow_add]; congr 1; omega
        have h4 : xiInv ^ 4 * xiInv ^ (i - 7) = xiInv ^ (i - 3) := by
          rw [← pow_add]; congr 1; omega
        have h3 : xiInv ^ 3 * xiInv ^ (i - 7) = xiInv ^ (i - 4) := by
          rw [← pow_add]; congr 1; omega
        have h2 : xiInv ^ 2 * xiInv ^ (i - 7) = xiInv ^ (i - 5) := by
          rw [← pow_add]; congr 1; omega
        have h1' : xiInv ^ 1 * xiInv ^ (i - 7) = xiInv ^ (i - 6) := by
          rw [← pow_add]; congr 1; omega
        calc _ = (49 * garvanTInv + 343 * garvanTInv ^ 2) * (xiInv ^ 6 * xiInv ^ (i - 7)) +
              (35 * garvanTInv + 343 * garvanTInv ^ 2) * (xiInv ^ 5 * xiInv ^ (i - 7)) +
              (7 * garvanTInv + 147 * garvanTInv ^ 2) * (xiInv ^ 4 * xiInv ^ (i - 7)) +
              49 * garvanTInv ^ 2 * (xiInv ^ 3 * xiInv ^ (i - 7)) +
              21 * garvanTInv ^ 2 * (xiInv ^ 2 * xiInv ^ (i - 7)) +
              7 * garvanTInv ^ 2 * (xiInv ^ 1 * xiInv ^ (i - 7)) +
              garvanTInv ^ 2 * xiInv ^ (i - 7) := by ring
          _ = _ := by rw [h6, h5, h4, h3, h2, h1']; norm_num; ring
      rw [hmul, hR]
      have h7T1 : ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → garvanTInv.coeff m = 0 :=
        coeff_garvanTInv_eq_zero_of_not_dvd
      have h7T2 : garvanTInv ^ 2 ∈ sevenInvariantSubring :=
        sevenInvariantSubring.pow_mem garvanTInv_mem 2
      have h7c : ∀ (c : ℤ) (x : ℤ⸨X⸩) (hx : ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → x.coeff m = 0),
          ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → ((c : ℤ⸨X⸩) * x).coeff m = 0 := fun c x hx ↦
        sevenInvariantSubring.mul_mem (intCast_mem c) hx
      simp only [huff7_add]
      rw [huff7_mul_of_left (h7c 7 _ h7T1), huff7_mul_of_left (h7c 35 _ h7T1),
        huff7_mul_of_left (h7c 49 _ h7T1), huff7_mul_of_left h7T2,
        huff7_mul_of_left (h7c 7 _ h7T2), huff7_mul_of_left (h7c 21 _ h7T2),
        huff7_mul_of_left (h7c 49 _ h7T2), huff7_mul_of_left (h7c 147 _ h7T2),
        huff7_mul_of_left (h7c 343 _ h7T2), huff7_mul_of_left (h7c 343 _ h7T2)]
      have shift1 : ∀ m : ℕ, 1 ≤ m → m ≤ i - 1 →
          garvanTInv * huff7 (xiInv ^ m) =
            ∑ j ∈ Finset.Icc 1 (2 * i), (garvanM m (j - 1) : ℤ⸨X⸩) * garvanTInv ^ j := by
        intro m hm1 hmi
        rw [ih m (by omega) hm1]
        have hsub : Finset.Icc 1 (2 * m) ⊆ Finset.Icc 1 (2 * i - 1) :=
          Finset.Icc_subset_Icc_right (by omega)
        have hext : ∑ k ∈ Finset.Icc 1 (2 * m), (garvanM m k : ℤ⸨X⸩) * garvanTInv ^ k =
            ∑ k ∈ Finset.Icc 1 (2 * i - 1), (garvanM m k : ℤ⸨X⸩) * garvanTInv ^ k :=
          Finset.sum_subset hsub fun k hk hknot ↦ by
            rw [Finset.mem_Icc] at hk hknot
            rw [garvanM_eq_zero_of_gt (by omega)]; simp
        rw [hext, Finset.mul_sum]
        have hbij : ∑ k ∈ Finset.Icc 1 (2 * i - 1),
              garvanTInv * ((garvanM m k : ℤ⸨X⸩) * garvanTInv ^ k) =
            ∑ j ∈ Finset.Icc 2 (2 * i), (garvanM m (j - 1) : ℤ⸨X⸩) * garvanTInv ^ j := by
          refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro a _ b _ h; exact Nat.succ.inj h
          · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩
          · intro k _; dsimp; rw [pow_succ]; ring
        rw [hbij]
        refine Finset.sum_subset (Finset.Icc_subset_Icc (by decide) le_rfl) fun j hj hjnot ↦ ?_
        rw [Finset.mem_Icc] at hj hjnot
        have hj1 : j = 1 := by omega
        subst hj1; simp
      have shift2 : ∀ m : ℕ, 1 ≤ m → m ≤ i - 1 →
          garvanTInv ^ 2 * huff7 (xiInv ^ m) =
            ∑ j ∈ Finset.Icc 1 (2 * i), (garvanM m (j - 2) : ℤ⸨X⸩) * garvanTInv ^ j := by
        intro m hm1 hmi
        rw [ih m (by omega) hm1]
        have hsub : Finset.Icc 1 (2 * m) ⊆ Finset.Icc 1 (2 * i - 2) :=
          Finset.Icc_subset_Icc_right (by omega)
        have hext : ∑ k ∈ Finset.Icc 1 (2 * m), (garvanM m k : ℤ⸨X⸩) * garvanTInv ^ k =
            ∑ k ∈ Finset.Icc 1 (2 * i - 2), (garvanM m k : ℤ⸨X⸩) * garvanTInv ^ k :=
          Finset.sum_subset hsub fun k hk hknot ↦ by
            rw [Finset.mem_Icc] at hk hknot
            rw [garvanM_eq_zero_of_gt (by omega)]; simp
        rw [hext, Finset.mul_sum]
        have hbij : ∑ k ∈ Finset.Icc 1 (2 * i - 2),
              garvanTInv ^ 2 * ((garvanM m k : ℤ⸨X⸩) * garvanTInv ^ k) =
            ∑ j ∈ Finset.Icc 3 (2 * i), (garvanM m (j - 2) : ℤ⸨X⸩) * garvanTInv ^ j := by
          refine Finset.sum_nbij (fun k ↦ k + 2) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro a _ b _ h; exact Nat.succ.inj (Nat.succ.inj h)
          · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
            exact ⟨j - 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩
          · intro k _; rw [Nat.add_sub_cancel, pow_add garvanTInv k 2]; ring
        rw [hbij]
        refine Finset.sum_subset (Finset.Icc_subset_Icc (by decide) le_rfl) fun j hj hjnot ↦ ?_
        rw [Finset.mem_Icc] at hj hjnot
        have hj12 : j = 1 ∨ j = 2 := by omega
        rcases hj12 with rfl | rfl <;> simp
      have smul_sum : ∀ (c : ℤ) (f : ℕ → ℤ),
          (c : ℤ⸨X⸩) * ∑ j ∈ Finset.Icc 1 (2 * i), (f j : ℤ⸨X⸩) * garvanTInv ^ j =
            ∑ j ∈ Finset.Icc 1 (2 * i), ((c * f j : ℤ) : ℤ⸨X⸩) * garvanTInv ^ j := by
        intro c f
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; ring
      rw [mul_assoc ((7 : ℤ) : ℤ⸨X⸩), shift1 (i - 3) (by omega) (by omega), smul_sum,
        mul_assoc ((35 : ℤ) : ℤ⸨X⸩), shift1 (i - 2) (by omega) (by omega), smul_sum,
        mul_assoc ((49 : ℤ) : ℤ⸨X⸩), shift1 (i - 1) (by omega) (by omega), smul_sum,
        shift2 (i - 7) (by omega) (by omega),
        mul_assoc ((7 : ℤ) : ℤ⸨X⸩), shift2 (i - 6) (by omega) (by omega), smul_sum,
        mul_assoc ((21 : ℤ) : ℤ⸨X⸩), shift2 (i - 5) (by omega) (by omega), smul_sum,
        mul_assoc ((49 : ℤ) : ℤ⸨X⸩), shift2 (i - 4) (by omega) (by omega), smul_sum,
        mul_assoc ((147 : ℤ) : ℤ⸨X⸩), shift2 (i - 3) (by omega) (by omega), smul_sum,
        mul_assoc ((343 : ℤ) : ℤ⸨X⸩), shift2 (i - 2) (by omega) (by omega), smul_sum,
        mul_assoc ((343 : ℤ) : ℤ⸨X⸩), shift2 (i - 1) (by omega) (by omega), smul_sum]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [garvanM_rec hi8 j]
      push_cast; ring

/-- Garvan's huffing formula for $\xi^{-i}$ (`finsum` form):
$H(\xi^{-i}) = \sum_{j \ge 1} m_{i, j} T^{-j}$ for all $i \ge 1$. -/
theorem huff7_xiInv_pow {i : ℕ} (hi : 1 ≤ i) :
    huff7 (xiInv ^ i) = ∑ᶠ j : ℕ, (garvanM i j : ℤ⸨X⸩) * garvanTInv ^ j := by
  rw [huff7_xiInv_pow_eq_sum hi]
  symm
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  rw [Function.mem_support, ne_eq] at hj
  rw [Finset.coe_Icc, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    apply hj; rw [show j = 0 by omega]; simp
  · by_contra! hgt
    apply hj; rw [garvanM_eq_zero_of_gt hgt]; simp

/-- Unit-power form of Garvan's huffing formula for $\xi^{-i}$:
$H(\xi^{-i}) = \sum_{j \ge 1} m_{i, j} T^{-j}$ for all $i \ge 1$. -/
theorem huff7_xiUnit_zpow_neg {i : ℕ} (hi : 1 ≤ i) :
    huff7 ((xiUnit ^ (-(i : ℤ)) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) =
      ∑ᶠ j : ℕ, (garvanM i j : ℤ⸨X⸩) * ((garvanTUnit ^ (-(j : ℤ)) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  have h1 : ((xiUnit ^ (-(i : ℤ)) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) = xiInv ^ i := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl
  have h2 : ∀ j : ℕ, ((garvanTUnit ^ (-(j : ℤ)) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) = garvanTInv ^ j := fun j ↦ by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl
  simp_rw [h1, h2]
  exact huff7_xiInv_pow hi

/-- Garvan's huffing formula for $\xi^{-4i}$ (finite-sum form):
$H(\xi^{-4i}) = \sum_{j = 1}^{7i} m_{4i, i+j} T^{-i-j}$ for all $i \ge 1$. -/
theorem huff7_xiInv_four_mul_pow_eq_sum {i : ℕ} (hi : 1 ≤ i) :
    huff7 (xiInv ^ (4 * i)) =
      ∑ j ∈ Finset.Icc 1 (7 * i), (garvanM (4 * i) (i + j) : ℤ⸨X⸩) * garvanTInv ^ (i + j) := by
  rw [huff7_xiInv_pow_eq_sum (by omega : 1 ≤ 4 * i)]
  have hsub : Finset.Icc (i + 1) (2 * (4 * i)) ⊆ Finset.Icc 1 (2 * (4 * i)) :=
    Finset.Icc_subset_Icc (by omega) le_rfl
  have htrim : ∑ s ∈ Finset.Icc 1 (2 * (4 * i)),
        (garvanM (4 * i) s : ℤ⸨X⸩) * garvanTInv ^ s =
      ∑ s ∈ Finset.Icc (i + 1) (2 * (4 * i)),
        (garvanM (4 * i) s : ℤ⸨X⸩) * garvanTInv ^ s := by
    symm
    refine Finset.sum_subset hsub fun s hs hsnot ↦ ?_
    rw [Finset.mem_Icc] at hs hsnot
    rw [garvanM_eq_zero_of_lt (by omega)]; simp
  rw [htrim]
  refine Finset.sum_nbij (fun s ↦ s - i) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
  · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at h; omega
  · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨i + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩
  · intro s hs
    have hs1 : i + 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [show i + (s - i) = s by omega]

/-- Garvan's huffing formula for $\xi^{-4i}$ (`finsum` form):
$H(\xi^{-4i}) = \sum_{j \ge 1} m_{4i, i+j} T^{-i-j}$ for all $i \ge 1$. -/
theorem huff7_xiInv_four_mul_pow {i : ℕ} (hi : 1 ≤ i) :
    huff7 (xiInv ^ (4 * i)) =
      ∑ᶠ j : ℕ, if 1 ≤ j then (garvanM (4 * i) (i + j) : ℤ⸨X⸩) * garvanTInv ^ (i + j) else 0 := by
  rw [huff7_xiInv_four_mul_pow_eq_sum hi]
  refine Eq.trans ?_ (finsum_eq_sum_of_support_subset
    (fun j : ℕ ↦ if 1 ≤ j then (garvanM (4 * i) (i + j) : ℤ⸨X⸩) * garvanTInv ^ (i + j) else 0)
    (s := Finset.Icc 1 (7 * i)) fun j hj ↦ ?_).symm
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_left (Finset.mem_Icc.mp hj).1]
  · rw [Function.mem_support, ne_eq] at hj
    rw [Finset.coe_Icc, Set.mem_Icc]
    split_ifs at hj with hj1
    · refine ⟨hj1, ?_⟩
      by_contra! hgt
      apply hj; rw [garvanM_eq_zero_of_gt (by omega)]; simp
    · exact absurd rfl hj

end Papers.arxiv_2503_02366
