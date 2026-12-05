/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithra P, Shushma Rani, R. Venkatesh,
   "Marked multi-colorings and marked chromatic polynomials of hypergraphs and subspace
   arrangements", arXiv:2507.20847 (v2), https://arxiv.org/abs/2507.20847. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.RingTheory.Binomial

/-!
# Tuples, Binomial Series, and Subset Power Series for `arXiv:2507.20847v2`

Foundational definitions and `@[simp]`/`_def` APIs for Sections 1–2 of `arXiv:2507.20847v2`:

1. **Multiplicity tuples, falling-factorial polynomials, and series operations**:
   `supp`, `weight`, `monomDeg`, `multisetOfTuple`, `tupleOfMultiset`, `binomPoly`,
   `SeriesNonneg`, and `evalNegX` (`x ↦ -x` substitution on `MvPowerSeries (Fin n) ℚ`).
2. **Subset power series and ordered multiset partitions (§2)**:
   `subsetTerm`, `subsetSeries`, `subsetSeriesPow`, and `orderedMultisetPartitions`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`,
  Section 1, lines 208–236; Section 2, lines 337–345).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Finset Polynomial
open MvPowerSeries

/-! ### 1. Multiplicity Tuples, Binomial Polynomials, and Series Operations -/

section BasicTuplesAndSeries

/-- Support `{i | m i ≠ 0}` of a multiplicity tuple `m : Fin n → ℕ`. -/
def supp {n : ℕ} (m : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ m i ≠ 0

lemma supp_def {n : ℕ} (m : Fin n → ℕ) :
    supp m = Finset.univ.filter fun i ↦ m i ≠ 0 := by rfl

@[simp, grind =] theorem mem_supp_iff {n : ℕ} {m : Fin n → ℕ} {i : Fin n} :
    i ∈ supp m ↔ m i ≠ 0 := by
  simp [supp_def]

@[simp] theorem supp_zero {n : ℕ} : supp (fun _ : Fin n ↦ 0) = ∅ := by
  ext i; simp

theorem supp_eq_empty_iff {n : ℕ} {m : Fin n → ℕ} : supp m = ∅ ↔ m = 0 := by
  simp [Finset.ext_iff, funext_iff]

/-- Total weight `|m| = ∑ i, m i` of a multiplicity tuple `m : Fin n → ℕ`. -/
def weight {n : ℕ} (m : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, m i

lemma weight_def {n : ℕ} (m : Fin n → ℕ) : weight m = ∑ i : Fin n, m i := by rfl

@[simp] theorem weight_zero {n : ℕ} : weight (0 : Fin n → ℕ) = 0 := by
  simp [weight_def]

@[simp] theorem weight_add {n : ℕ} (m₁ m₂ : Fin n → ℕ) :
    weight (m₁ + m₂) = weight m₁ + weight m₂ := by
  simp [weight_def, Finset.sum_add_distrib]

theorem weight_eq_zero_iff {n : ℕ} {m : Fin n → ℕ} : weight m = 0 ↔ m = 0 := by
  simp [weight_def, funext_iff]

/-- Finitely supported exponent vector corresponding to `m : Fin n → ℕ`. -/
noncomputable def monomDeg {n : ℕ} (m : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m

lemma monomDeg_def {n : ℕ} (m : Fin n → ℕ) :
    monomDeg m = Finsupp.equivFunOnFinite.symm m := by rfl

@[simp, grind =] theorem monomDeg_apply {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    monomDeg m i = m i := by
  simp [monomDeg_def]

@[simp] theorem monomDeg_zero {n : ℕ} : monomDeg (0 : Fin n → ℕ) = 0 := by
  ext i; simp

@[simp] theorem monomDeg_add {n : ℕ} (m₁ m₂ : Fin n → ℕ) :
    monomDeg (m₁ + m₂) = monomDeg m₁ + monomDeg m₂ := by
  ext i; simp

theorem monomDeg_injective {n : ℕ} : Function.Injective (monomDeg (n := n)) := by
  intro m₁ m₂ h
  ext i
  simpa using DFunLike.congr_fun h i

@[simp] theorem monomDeg_fun_apply {n : ℕ} (d : Fin n →₀ ℕ) :
    monomDeg (fun i ↦ d i) = d := by
  ext i; simp

@[simp] theorem degree_monomDeg {n : ℕ} (m : Fin n → ℕ) :
    (monomDeg m).degree = weight m := by
  simp only [Finsupp.degree, weight_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simpa using Finsupp.notMem_support_iff.mp hi

/-- Canonical multiset in `Fin n` where `i` occurs with multiplicity `m i`. -/
def multisetOfTuple {n : ℕ} (m : Fin n → ℕ) : Multiset (Fin n) :=
  ∑ i : Fin n, Multiset.replicate (m i) i

lemma multisetOfTuple_def {n : ℕ} (m : Fin n → ℕ) :
    multisetOfTuple m = ∑ i : Fin n, Multiset.replicate (m i) i := by rfl

@[simp, grind =] theorem count_multisetOfTuple {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    (multisetOfTuple m).count i = m i := by
  rw [multisetOfTuple_def, Multiset.count_sum']
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Multiset.count_replicate, hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp] theorem mem_multisetOfTuple_iff {n : ℕ} {m : Fin n → ℕ} {i : Fin n} :
    i ∈ multisetOfTuple m ↔ m i ≠ 0 := by
  rw [← Multiset.count_pos, count_multisetOfTuple, Nat.pos_iff_ne_zero]

@[simp] theorem card_multisetOfTuple {n : ℕ} (m : Fin n → ℕ) :
    (multisetOfTuple m).card = weight m := by
  simp [multisetOfTuple_def, weight_def, Multiset.card_sum]

@[simp] theorem multisetOfTuple_zero {n : ℕ} : multisetOfTuple (0 : Fin n → ℕ) = 0 := by
  simp [multisetOfTuple_def]

@[simp] theorem multisetOfTuple_add {n : ℕ} (m₁ m₂ : Fin n → ℕ) :
    multisetOfTuple (m₁ + m₂) = multisetOfTuple m₁ + multisetOfTuple m₂ := by
  ext i; simp

@[simp] theorem toFinset_multisetOfTuple {n : ℕ} (m : Fin n → ℕ) :
    (multisetOfTuple m).toFinset = supp m := by
  ext i; simp

/-- Multiplicity tuple `i ↦ U.count i` extracted from `U : Multiset (Fin n)`. -/
def tupleOfMultiset {n : ℕ} (U : Multiset (Fin n)) : Fin n → ℕ :=
  fun i ↦ U.count i

lemma tupleOfMultiset_def {n : ℕ} (U : Multiset (Fin n)) :
    tupleOfMultiset U = fun i ↦ U.count i := by rfl

@[simp, grind =] theorem tupleOfMultiset_apply {n : ℕ} (U : Multiset (Fin n)) (i : Fin n) :
    tupleOfMultiset U i = U.count i := by rfl

@[simp] theorem multisetOfTuple_tupleOfMultiset {n : ℕ} (U : Multiset (Fin n)) :
    multisetOfTuple (tupleOfMultiset U) = U := by
  ext i; simp

@[simp] theorem tupleOfMultiset_multisetOfTuple {n : ℕ} (m : Fin n → ℕ) :
    tupleOfMultiset (multisetOfTuple m) = m := by
  ext i; simp

private lemma descPochhammer_smeval_eq_eval (r : ℚ) (k : ℕ) :
    (descPochhammer ℤ k).smeval r = (descPochhammer ℚ k).eval r := by
  induction k with
  | zero => simp [descPochhammer_zero]
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_eval, Polynomial.smeval_mul, ih,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, nsmul_eq_mul]
    simp

/-- Rational polynomial `x ↦ Ring.choose (x - b) k` in `ℚ[X]`. -/
noncomputable def binomPoly (b : ℚ) (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial k : ℚ)⁻¹) *
    (descPochhammer ℚ k).comp (Polynomial.X - Polynomial.C b)

lemma binomPoly_def (b : ℚ) (k : ℕ) :
    binomPoly b k =
      Polynomial.C ((Nat.factorial k : ℚ)⁻¹) *
        (descPochhammer ℚ k).comp (Polynomial.X - Polynomial.C b) := by
  rfl

@[simp] theorem eval_binomPoly (b : ℚ) (k : ℕ) (x : ℚ) :
    (binomPoly b k).eval x = Ring.choose (x - b) k := by
  rw [binomPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Ring.choose_eq_smul, smul_eq_mul,
    descPochhammer_smeval_eq_eval]

theorem eval_binomPoly_natCast_sub {b q k : ℕ} (hb : b ≤ q) :
    (binomPoly (b : ℚ) k).eval (q : ℚ) = ((q - b).choose k : ℚ) := by
  rw [eval_binomPoly, ← Nat.cast_sub hb, Ring.choose_natCast]

theorem eval_binomPoly_natCast (q k : ℕ) :
    (binomPoly 0 k).eval (q : ℚ) = (q.choose k : ℚ) := by
  simpa using eval_binomPoly_natCast_sub (Nat.zero_le q)

/-- Coefficientwise nonnegativity `f ≥ 0` on `MvPowerSeries σ ℚ`. -/
def SeriesNonneg {σ : Type*} (f : MvPowerSeries σ ℚ) : Prop :=
  ∀ d : σ →₀ ℕ, 0 ≤ MvPowerSeries.coeff d f

lemma seriesNonneg_def {σ : Type*} (f : MvPowerSeries σ ℚ) :
    SeriesNonneg f ↔ ∀ d : σ →₀ ℕ, 0 ≤ MvPowerSeries.coeff d f := by rfl

@[simp, grind =] theorem seriesNonneg_iff {σ : Type*} {f : MvPowerSeries σ ℚ} :
    SeriesNonneg f ↔ ∀ d : σ →₀ ℕ, 0 ≤ MvPowerSeries.coeff d f := by rfl

private lemma hasSubst_neg_X (n : ℕ) :
    MvPowerSeries.HasSubst (fun i : Fin n ↦ -(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp

/-- Variable negation `f(x₁, ..., xₙ) ↦ f(-x₁, ..., -xₙ)` in `MvPowerSeries (Fin n) ℚ`. -/
noncomputable def evalNegX {n : ℕ} (f : MvPowerSeries (Fin n) ℚ) : MvPowerSeries (Fin n) ℚ :=
  MvPowerSeries.subst (fun i ↦ -(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) f

lemma evalNegX_def {n : ℕ} (f : MvPowerSeries (Fin n) ℚ) :
    evalNegX f =
      MvPowerSeries.subst (fun i ↦ -(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) f := by
  rfl

private lemma prod_neg_X_eq_monomial {n : ℕ} (d : Fin n →₀ ℕ) :
    (d.prod fun s k ↦ (-(MvPowerSeries.X s : MvPowerSeries (Fin n) ℚ)) ^ k) =
      MvPowerSeries.monomial d ((-1 : ℚ) ^ d.degree) := by
  have h1 := (MvPowerSeries.monomial_eq (R := ℚ) d (fun _ ↦ (-1 : ℚ))).symm
  simp only [neg_one_smul] at h1
  rw [h1, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

@[simp] theorem coeff_evalNegX {n : ℕ} (f : MvPowerSeries (Fin n) ℚ) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (evalNegX f) = (-1 : ℚ) ^ d.degree * MvPowerSeries.coeff d f := by
  rw [evalNegX_def, MvPowerSeries.coeff_subst (hasSubst_neg_X n) f d]
  simp_rw [prod_neg_X_eq_monomial, MvPowerSeries.coeff_monomial, smul_ite, smul_zero,
    smul_eq_mul]
  rw [finsum_eq_single _ d (fun d' hd' ↦ by simp [hd'.symm])]
  simp [mul_comm]

@[simp] theorem constantCoeff_evalNegX {n : ℕ} (f : MvPowerSeries (Fin n) ℚ) :
    MvPowerSeries.constantCoeff (evalNegX f) = MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_evalNegX]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff]

@[simp] theorem evalNegX_one {n : ℕ} : evalNegX (1 : MvPowerSeries (Fin n) ℚ) = 1 := by
  ext d; classical
  rw [coeff_evalNegX, MvPowerSeries.coeff_one]
  split_ifs with hd <;> simp [hd]

@[simp] theorem evalNegX_C {n : ℕ} (c : ℚ) :
    evalNegX (MvPowerSeries.C c : MvPowerSeries (Fin n) ℚ) = MvPowerSeries.C c := by
  ext d; classical
  rw [coeff_evalNegX, MvPowerSeries.coeff_C]
  split_ifs with hd <;> simp [hd]

@[simp] theorem evalNegX_X {n : ℕ} (i : Fin n) :
    evalNegX (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) = -(MvPowerSeries.X i) := by
  ext d; classical
  rw [coeff_evalNegX, map_neg, MvPowerSeries.coeff_X]
  split_ifs with hd
  · subst hd; simp
  · simp

@[simp] theorem evalNegX_add {n : ℕ} (f g : MvPowerSeries (Fin n) ℚ) :
    evalNegX (f + g) = evalNegX f + evalNegX g := by
  rw [evalNegX_def, evalNegX_def, evalNegX_def, MvPowerSeries.subst_add (hasSubst_neg_X n)]

@[simp] theorem evalNegX_mul {n : ℕ} (f g : MvPowerSeries (Fin n) ℚ) :
    evalNegX (f * g) = evalNegX f * evalNegX g := by
  rw [evalNegX_def, evalNegX_def, evalNegX_def, MvPowerSeries.subst_mul (hasSubst_neg_X n)]

theorem evalNegX_binomialPow {n : ℕ} (r : ℚ) {f : MvPowerSeries (Fin n) ℚ}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    evalNegX (MvPowerSeries.binomialPow r f) = MvPowerSeries.binomialPow r (evalNegX f) := by
  rw [evalNegX_def, evalNegX_def, MvPowerSeries.subst_binomialPow (hasSubst_neg_X n) r
    (by simp [hf])]

end BasicTuplesAndSeries

/-! ### 2. Subset Power Series and Ordered Multiset Partitions -/

section SubsetSeries

/-- Series term `(∏ i ∈ A \ S, x_i) * (∏ i ∈ A ∩ S, x_i / (1 - x_i))` for `A ⊆ Fin n`. -/
noncomputable def subsetTerm {n : ℕ} (S A : Finset (Fin n)) : MvPowerSeries (Fin n) ℚ :=
  (∏ i ∈ A \ S, MvPowerSeries.X i) *
    ∏ i ∈ A ∩ S, (MvPowerSeries.X i * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X i))

lemma subsetTerm_def {n : ℕ} (S A : Finset (Fin n)) :
    subsetTerm S A = (∏ i ∈ A \ S, MvPowerSeries.X i) *
      ∏ i ∈ A ∩ S,
        (MvPowerSeries.X i * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X i)) := by
  rfl

@[simp] theorem subsetTerm_empty {n : ℕ} (S : Finset (Fin n)) :
    subsetTerm S ∅ = 1 := by
  simp [subsetTerm_def]

theorem constantCoeff_subsetTerm {n : ℕ} (S A : Finset (Fin n)) :
    MvPowerSeries.constantCoeff (subsetTerm S A) = if A = ∅ then 1 else 0 := by
  by_cases hA : A = ∅
  · subst hA; simp
  · simp only [hA, ↓reduceIte, subsetTerm_def, map_mul, map_prod]
    obtain ⟨i, hiA⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    by_cases hiS : i ∈ S
    · have h0 : (∏ x ∈ A ∩ S,
          MvPowerSeries.constantCoeff (MvPowerSeries.X x : MvPowerSeries (Fin n) ℚ) *
            MvPowerSeries.constantCoeff (MvPowerSeries.binomialPow (-1 : ℤ)
              (-(MvPowerSeries.X x : MvPowerSeries (Fin n) ℚ)))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_inter.mpr ⟨hiA, hiS⟩) (by simp)
      rw [h0, mul_zero]
    · have h0 : (∏ j ∈ A \ S,
          MvPowerSeries.constantCoeff (MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hiA, hiS⟩) (by simp)
      rw [h0, zero_mul]

private lemma coeff_X_mul_inv_one_sub_X {n : ℕ} (i : Fin n) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d
        ((MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) *
          MvPowerSeries.binomialPow (-1 : ℤ) (-(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ))) =
      if 0 < d i ∧ ∀ j, j ≠ i → d j = 0 then (1 : ℚ) else 0 := by
  have h1 : (1 - (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) *
      MvPowerSeries.binomialPow (-1 : ℤ) (-(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) = 1 := by
    have hpos := MvPowerSeries.binomialPow_one_left (R := ℤ)
      (f := -(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) (by simp)
    rw [← sub_eq_add_neg] at hpos
    rw [← hpos, mul_comm]
    simpa using MvPowerSeries.binomialPow_neg_mul_self (1 : ℤ)
      (f := -(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) (by simp)
  let g : MvPowerSeries (Fin n) ℚ := (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) *
    MvPowerSeries.binomialPow (-1 : ℤ) (-(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ))
  have hrec : g = MvPowerSeries.X i + MvPowerSeries.X i * g := by
    calc
      g = MvPowerSeries.X i *
            ((1 - MvPowerSeries.X i) *
              MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X i) + g) := by
            dsimp only [g]; ring
      _ = MvPowerSeries.X i * (1 + g) := by rw [h1]
      _ = MvPowerSeries.X i + MvPowerSeries.X i * g := by ring
  have hcoeff : ∀ k : ℕ, ∀ d : Fin n →₀ ℕ, d i = k →
      MvPowerSeries.coeff d g = if 0 < d i ∧ ∀ j, j ≠ i → d j = 0 then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro d hdi
      have h0 : ¬ 0 < d i := by omega
      simp only [h0, false_and, ↓reduceIte]
      dsimp only [g]
      rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
      have hle : ¬ Finsupp.single i (1 : ℕ) ≤ d := fun hle ↦ by
        have := hle i; simp [hdi] at this
      simp [hle]
    | succ k ih =>
      intro d hdi
      have hg_eq : MvPowerSeries.coeff d g =
          MvPowerSeries.coeff d (MvPowerSeries.X i) +
            MvPowerSeries.coeff d (MvPowerSeries.X i * g) :=
        congrArg (MvPowerSeries.coeff d) hrec
      rw [hg_eq]
      conv_lhs => rhs; rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single i (1 : ℕ) ≤ d := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [hdi]
        · simp [hj]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), one_mul]
      have hih := ih (d - Finsupp.single i (1 : ℕ)) (by simp [hdi])
      rw [hih]
      by_cases hk0 : k = 0
      · subst hk0
        have hx : MvPowerSeries.coeff d (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) =
            if d = Finsupp.single i 1 then 1 else 0 := by
          rw [MvPowerSeries.coeff_X]
        rw [hx]
        by_cases hall : ∀ j, j ≠ i → d j = 0
        · have hd_eq : d = Finsupp.single i 1 := by
            ext j; by_cases hj : j = i
            · subst hj; simp [hdi]
            · simp [hj, hall j hj]
          subst hd_eq
          have hall_single : ∀ j : Fin n, j ≠ i → (Finsupp.single i (1 : ℕ)) j = 0 :=
            fun j hj ↦ Finsupp.single_eq_of_ne hj
          rw [tsub_self, Finsupp.coe_zero, Pi.zero_apply]
          simp only [lt_self_iff_false, false_and, ↓reduceIte, add_zero]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by simp, hall_single⟩).elim)]
        · have hne : d ≠ Finsupp.single i 1 := fun h ↦ hall fun j hj ↦ by simp [h, hj]
          simp [hne, hdi, hall]
      · have hne : d ≠ Finsupp.single i 1 := fun h ↦ hk0 (by
          have := DFunLike.congr_fun h i; simp [hdi] at this; omega)
        have hx : MvPowerSeries.coeff d (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) = 0 := by
          rw [MvPowerSeries.coeff_X]; simp [hne]
        rw [hx, zero_add]
        refine if_congr ⟨fun h ↦ ⟨by omega, fun j hj ↦ ?_⟩, fun h ↦ ⟨?_, fun j hj ↦ ?_⟩⟩ rfl rfl
        · simpa [Finsupp.single_eq_of_ne hj] using h.2 j hj
        · rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj, Nat.sub_zero]
          exact h.2 j hj
  exact hcoeff (d i) d rfl

private lemma coeff_prod_single_vars {n : ℕ} (T : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (∏ i ∈ T, (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) =
      if ∀ i : Fin n, (i ∈ T → d i = 1) ∧ (i ∉ T → d i = 0) then 1 else 0 := by
  classical
  induction T using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_implies, true_and]
    rw [MvPowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd; simp
    · have hnot : ¬ ∀ i : Fin n, d i = 0 := fun h ↦ hd (Finsupp.ext h)
      simp [hd, hnot]
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    by_cases hle : Finsupp.single a (1 : ℕ) ≤ d
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), one_mul, ih (d - Finsupp.single a (1 : ℕ))]
      have hda : 1 ≤ d a := by simpa using hle a
      refine if_congr (forall_congr' fun i ↦ ?_) rfl rfl
      by_cases hia : i = a
      · subst hia
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        simp [ha]
        omega
      · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hia, Nat.sub_zero]
        simp [Finset.mem_insert, hia]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)]
      have hnot : ¬ ∀ i : Fin n, (i ∈ insert a T → d i = 1) ∧ (i ∉ insert a T → d i = 0) := by
        intro h; apply hle; intro j
        by_cases hj : j = a
        · subst hj; simpa using (h j).1 (Finset.mem_insert_self _ _) |>.ge
        · simp [hj]
      exact (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim).symm

private lemma coeff_prod_marked_vars {n : ℕ} (U : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d
        (∏ i ∈ U, ((MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) *
          MvPowerSeries.binomialPow (-1 : ℤ) (-(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)))) =
      if ∀ i : Fin n, i ∈ U ↔ 0 < d i then 1 else 0 := by
  classical
  induction U using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_iff, not_lt, Nat.le_zero]
    rw [MvPowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd; simp
    · have hnot : ¬ ∀ i : Fin n, d i = 0 := fun h ↦ hd (Finsupp.ext h)
      simp [hd, hnot]
  | @insert a U ha ih =>
    rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
    let d₁ : Fin n →₀ ℕ := Finsupp.single a (d a)
    let d₂ : Fin n →₀ ℕ := d - d₁
    by_cases hda : 0 < d a
    · have hsum : d₁ + d₂ = d := by
        ext j; by_cases hj : j = a <;> simp [d₁, d₂, hj]
      have hmem : (d₁, d₂) ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.mpr hsum
      rw [Finset.sum_eq_single (d₁, d₂)]
      · rw [coeff_X_mul_inv_one_sub_X, ih d₂]
        have hc1 : 0 < d₁ a ∧ ∀ j, j ≠ a → d₁ j = 0 :=
          ⟨by simp [d₁, hda], fun j hj ↦ by simp [d₁, hj]⟩
        have hc1' : (if 0 < d₁ a ∧ ∀ j, j ≠ a → d₁ j = 0 then (1 : ℚ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ (h hc1).elim
        rw [hc1', one_mul]
        have hcond : (∀ i : Fin n, i ∈ U ↔ 0 < d₂ i) ↔
            ∀ i : Fin n, i ∈ insert a U ↔ 0 < d i := by
          refine forall_congr' fun i ↦ ?_
          by_cases hia : i = a
          · subst hia; simp [ha, d₁, d₂, hda]
          · simp [Finset.mem_insert, hia, d₁, d₂]
        simp [hcond]
      · rintro ⟨p₁, p₂⟩ hp hne
        have hp_sum : p₁ + p₂ = d := Finset.mem_antidiagonal.mp hp
        rw [coeff_X_mul_inv_one_sub_X, ih p₂]
        split_ifs with h1 h2
        · exfalso; apply hne; ext j
          · by_cases hj : j = a
            · subst hj
              have hp2a : p₂ j = 0 := by
                by_contra hnz; exact ha ((h2 j).mpr (Nat.pos_of_ne_zero hnz))
              have hd1 := DFunLike.congr_fun hp_sum j
              simp only [Finsupp.coe_add, Pi.add_apply, hp2a, add_zero] at hd1
              simp [d₁, hd1]
            · simp [d₁, hj, h1.2 j hj]
          · have hp1j : ∀ j, j ≠ a → p₁ j = 0 := h1.2
            by_cases hj : j = a
            · subst hj
              have hp2a : p₂ j = 0 := by
                by_contra hnz; exact ha ((h2 j).mpr (Nat.pos_of_ne_zero hnz))
              simp [d₁, d₂, hp2a]
            · have hd1 := DFunLike.congr_fun hp_sum j
              simp only [Finsupp.coe_add, Pi.add_apply, hp1j j hj, zero_add] at hd1
              simp [d₁, d₂, hj, hd1]
        · ring
        · ring
        · ring
      · intro hnot; exact (hnot hmem).elim
    · have h0 : ∑ p ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff p.1 ((MvPowerSeries.X a : MvPowerSeries (Fin n) ℚ) *
              MvPowerSeries.binomialPow (-1 : ℤ) (-(MvPowerSeries.X a : MvPowerSeries (Fin n) ℚ))) *
            MvPowerSeries.coeff p.2 (∏ i ∈ U, ((MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) *
                MvPowerSeries.binomialPow (-1 : ℤ)
                  (-(MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)))) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpa : p.1 a ≤ d a := by
          have := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) a
          simp only [Finsupp.coe_add, Pi.add_apply] at this; omega
        rw [coeff_X_mul_inv_one_sub_X]
        have hnot : ¬ 0 < p.1 a := by omega
        simp [hnot]
      rw [h0]
      have hnot : ¬ ∀ i : Fin n, i ∈ insert a U ↔ 0 < d i := fun h ↦
        hda ((h a).mp (Finset.mem_insert_self a U))
      exact (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim).symm

@[simp] theorem coeff_subsetTerm {n : ℕ} (S A : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (subsetTerm S A) =
      if (∀ i : Fin n, i ∈ A ↔ 0 < d i) ∧ (∀ i : Fin n, i ∉ S → d i ≤ 1) then 1 else 0 := by
  classical
  let d₁ : Fin n →₀ ℕ := Finsupp.onFinset (A \ S) (fun i ↦ if i ∈ A \ S then d i else 0)
    fun _ hi ↦ by by_contra hnot; simp [hnot] at hi
  let d₂ : Fin n →₀ ℕ := Finsupp.onFinset (A ∩ S) (fun i ↦ if i ∈ A ∩ S then d i else 0)
    fun _ hi ↦ by by_contra hnot; simp [hnot] at hi
  rw [subsetTerm_def, MvPowerSeries.coeff_mul]
  by_cases hcond : (∀ i : Fin n, i ∈ A ↔ 0 < d i) ∧ (∀ i : Fin n, i ∉ S → d i ≤ 1)
  · have hsum : d₁ + d₂ = d := by
      ext i
      by_cases hiA : i ∈ A
      · by_cases hiS : i ∈ S <;> simp [d₁, d₂, hiA, hiS]
      · have hdi : d i = 0 := Nat.eq_zero_of_not_pos (fun h ↦ hiA ((hcond.1 i).mpr h))
        simp [d₁, d₂, hiA, hdi]
    have hmem : (d₁, d₂) ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.mpr hsum
    rw [Finset.sum_eq_single (d₁, d₂)]
    · rw [coeff_prod_single_vars, coeff_prod_marked_vars]
      have hc1 : ∀ i : Fin n, (i ∈ A \ S → d₁ i = 1) ∧ (i ∉ A \ S → d₁ i = 0) := fun i ↦ by
        by_cases hi : i ∈ A \ S
        · have hi' := Finset.mem_sdiff.mp hi
          have hpos : 0 < d i := (hcond.1 i).mp hi'.1
          have hle : d i ≤ 1 := hcond.2 i hi'.2
          refine ⟨fun _ ↦ ?_, fun h ↦ (h hi).elim⟩
          dsimp only [d₁]; rw [Finsupp.onFinset_apply, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
          omega
        · refine ⟨fun h ↦ (hi h).elim, fun _ ↦ ?_⟩
          dsimp only [d₁]; rw [Finsupp.onFinset_apply, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
      have hc2 : ∀ i : Fin n, i ∈ A ∩ S ↔ 0 < d₂ i := fun i ↦ by
        by_cases hi : i ∈ A ∩ S
        · have hpos : 0 < d i := (hcond.1 i).mp (Finset.mem_inter.mp hi).1
          dsimp only [d₂]; rw [Finsupp.onFinset_apply, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
          exact iff_of_true hi hpos
        · dsimp only [d₂]; rw [Finsupp.onFinset_apply, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
          exact iff_of_false hi (Nat.not_lt_zero 0)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hc1).elim), ite_eq_left_iff.mpr (fun h ↦ (h hc2).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), one_mul]
    · rintro ⟨p₁, p₂⟩ hp hne
      have hp_sum : p₁ + p₂ = d := Finset.mem_antidiagonal.mp hp
      rw [coeff_prod_single_vars, coeff_prod_marked_vars]
      split_ifs with h1 h2
      · exfalso; apply hne
        have hp1_eq : p₁ = d₁ := by
          ext i; by_cases hi : i ∈ A \ S
          · have h2i : p₂ i = 0 := by
              by_contra hnz
              exact (Finset.mem_sdiff.mp hi).2
                (Finset.mem_inter.mp ((h2 i).mpr (Nat.pos_of_ne_zero hnz))).2
            have hd := DFunLike.congr_fun hp_sum i
            simp only [Finsupp.coe_add, Pi.add_apply, h2i, add_zero] at hd
            dsimp only [d₁]; rw [Finsupp.onFinset_apply, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
            exact hd
          · dsimp only [d₁]; rw [Finsupp.onFinset_apply, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
            exact (h1 i).2 hi
        have hp2_eq : p₂ = d₂ := by
          ext i
          have hd := DFunLike.congr_fun hp_sum i
          have hd1 := DFunLike.congr_fun hsum i
          have h12 := DFunLike.congr_fun hp1_eq i
          simp only [Finsupp.coe_add, Pi.add_apply] at hd hd1; omega
        exact Prod.ext hp1_eq hp2_eq
      · ring
      · ring
      · ring
    · intro hnot; exact (hnot hmem).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    rw [coeff_prod_single_vars, coeff_prod_marked_vars]
    split_ifs with h1 h2
    · exfalso; apply hcond
      refine ⟨fun i ↦ ?_, fun i hiS ↦ ?_⟩
      · have hd := DFunLike.congr_fun hp_sum i
        simp only [Finsupp.coe_add, Pi.add_apply] at hd
        by_cases hiA : i ∈ A
        · by_cases hiS : i ∈ S
          · have hpos : 0 < p.2 i := (h2 i).mp (Finset.mem_inter.mpr ⟨hiA, hiS⟩)
            simp only [hiA, true_iff]; omega
          · have h1i : p.1 i = 1 := (h1 i).1 (Finset.mem_sdiff.mpr ⟨hiA, hiS⟩)
            simp only [hiA, true_iff]; omega
        · have h1i : p.1 i = 0 := (h1 i).2 (fun h ↦ hiA (Finset.mem_sdiff.mp h).1)
          have h2i : p.2 i = 0 := by
            by_contra hnz
            exact hiA (Finset.mem_inter.mp ((h2 i).mpr (Nat.pos_of_ne_zero hnz))).1
          simp only [hiA, false_iff, not_lt, Nat.le_zero]; omega
      · have hd := DFunLike.congr_fun hp_sum i
        simp only [Finsupp.coe_add, Pi.add_apply] at hd
        have h2i : p.2 i = 0 := by
          by_contra hnz
          exact hiS (Finset.mem_inter.mp ((h2 i).mpr (Nat.pos_of_ne_zero hnz))).2
        by_cases hiA : i ∈ A
        · have h1i : p.1 i = 1 := (h1 i).1 (Finset.mem_sdiff.mpr ⟨hiA, hiS⟩); omega
        · have h1i : p.1 i = 0 := (h1 i).2 (fun h ↦ hiA (Finset.mem_sdiff.mp h).1); omega
    · ring
    · ring
    · ring

/-- Power series `I_S(𝒜, x) = ∑ A ∈ 𝒜, (∏_{i ∈ A \ S} x_i) * (∏_{i ∈ A ∩ S} x_i / (1 - x_i))`. -/
noncomputable def subsetSeries {n : ℕ} (S : Finset (Fin n)) (𝒜 : Finset (Finset (Fin n))) :
    MvPowerSeries (Fin n) ℚ :=
  ∑ A ∈ 𝒜, subsetTerm S A

lemma subsetSeries_def {n : ℕ} (S : Finset (Fin n)) (𝒜 : Finset (Finset (Fin n))) :
    subsetSeries S 𝒜 = ∑ A ∈ 𝒜, subsetTerm S A := by rfl

theorem constantCoeff_subsetSeries {n : ℕ} (S : Finset (Fin n)) {𝒜 : Finset (Finset (Fin n))}
    (h0 : ∅ ∈ 𝒜) : MvPowerSeries.constantCoeff (subsetSeries S 𝒜) = 1 := by
  rw [subsetSeries_def, map_sum, Finset.sum_eq_single ∅]
  · simp
  · intro A _ hA; simp [constantCoeff_subsetTerm, hA]
  · intro hn; exact (hn h0).elim

@[simp] theorem coeff_subsetSeries {n : ℕ} (S : Finset (Fin n)) (𝒜 : Finset (Finset (Fin n)))
    (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (subsetSeries S 𝒜) =
      if (supp fun i ↦ d i) ∈ 𝒜 ∧ ∀ i : Fin n, i ∉ S → d i ≤ 1 then 1 else 0 := by
  classical
  rw [subsetSeries_def, map_sum]
  let A₀ : Finset (Fin n) := supp fun i ↦ d i
  have hiff : ∀ A : Finset (Fin n), (∀ i : Fin n, i ∈ A ↔ 0 < d i) ↔ A = A₀ := fun A ↦ by
    simp only [Finset.ext_iff, mem_supp_iff, A₀, Nat.pos_iff_ne_zero]
  by_cases hcond : A₀ ∈ 𝒜 ∧ ∀ i : Fin n, i ∉ S → d i ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), Finset.sum_eq_single A₀]
    · simp only [coeff_subsetTerm, hiff A₀, true_and]
      exact ite_eq_left_iff.mpr (fun h ↦ (h hcond.2).elim)
    · intro A _ hAA₀
      have hnot : ¬ ∀ i : Fin n, i ∈ A ↔ 0 < d i := fun h ↦ hAA₀ ((hiff A).mp h)
      simp [coeff_subsetTerm, hnot]
    · intro hn; exact (hn hcond.1).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    rw [coeff_subsetTerm]
    split_ifs with hc
    · exfalso; exact hcond ⟨((hiff A).mp hc.1) ▸ hA, hc.2⟩
    · rfl

/-- Integer-exponent binomial power `I_S(𝒜, x)^q` in `MvPowerSeries (Fin n) ℚ`. -/
noncomputable def subsetSeriesPow {n : ℕ} (S : Finset (Fin n)) (𝒜 : Finset (Finset (Fin n)))
    (q : ℤ) : MvPowerSeries (Fin n) ℚ :=
  MvPowerSeries.binomialPow (q : ℚ) (subsetSeries S 𝒜 - 1)

lemma subsetSeriesPow_def {n : ℕ} (S : Finset (Fin n)) (𝒜 : Finset (Finset (Fin n))) (q : ℤ) :
    subsetSeriesPow S 𝒜 q = MvPowerSeries.binomialPow (q : ℚ) (subsetSeries S 𝒜 - 1) := by rfl

theorem subsetSeriesPow_natCast {n : ℕ} (S : Finset (Fin n)) {𝒜 : Finset (Finset (Fin n))}
    (h0 : ∅ ∈ 𝒜) (q : ℕ) :
    subsetSeriesPow S 𝒜 q = (subsetSeries S 𝒜) ^ q := by
  have hc : MvPowerSeries.constantCoeff (subsetSeries S 𝒜 - 1) = 0 := by
    simp [constantCoeff_subsetSeries S h0]
  rw [subsetSeriesPow_def, Int.cast_natCast, ← Rat.cast_natCast (n := q)]
  simpa using MvPowerSeries.binomialPow_natCast (R := ℚ) q hc

theorem subsetSeriesPow_mul_neg {n : ℕ} (S : Finset (Fin n)) {𝒜 : Finset (Finset (Fin n))}
    (h0 : ∅ ∈ 𝒜) (q : ℤ) :
    subsetSeriesPow S 𝒜 q * subsetSeriesPow S 𝒜 (-q) = 1 := by
  have hc : MvPowerSeries.constantCoeff (subsetSeries S 𝒜 - 1) = 0 := by
    simp [constantCoeff_subsetSeries S h0]
  rw [subsetSeriesPow_def, subsetSeriesPow_def, Int.cast_neg]
  exact MvPowerSeries.binomialPow_mul_neg_self (q : ℚ) hc

/-- Ordered `k`-tuples `P_k^S(𝒜, m)` of nonempty multisets with underlying sets in `𝒜`,
multiplicities `≤ 1` outside `S`, and multiset sum `multisetOfTuple m`. -/
noncomputable def orderedMultisetPartitions {n : ℕ} (S : Finset (Fin n))
    (𝒜 : Finset (Finset (Fin n))) (m : Fin n → ℕ) (k : ℕ) :
    Finset (Fin k → Multiset (Fin n)) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k ↦ (multisetOfTuple m).powerset.toFinset).filter fun A ↦
    (∀ j : Fin k, A j ≠ 0) ∧
      (∀ j : Fin k, (A j).toFinset ∈ 𝒜) ∧
        (∀ j : Fin k, ∀ i : Fin n, i ∉ S → (A j).count i ≤ 1) ∧
          (∑ j : Fin k, A j = multisetOfTuple m)

lemma orderedMultisetPartitions_def {n : ℕ} (S : Finset (Fin n))
    (𝒜 : Finset (Finset (Fin n))) (m : Fin n → ℕ) (k : ℕ)
    [DecidablePred fun A : Fin k → Multiset (Fin n) ↦
      (∀ j : Fin k, A j ≠ 0) ∧ (∀ j : Fin k, (A j).toFinset ∈ 𝒜) ∧
        (∀ j : Fin k, ∀ i : Fin n, i ∉ S → (A j).count i ≤ 1) ∧
          (∑ j : Fin k, A j = multisetOfTuple m)] :
    orderedMultisetPartitions S 𝒜 m k =
      (Fintype.piFinset fun _ : Fin k ↦ (multisetOfTuple m).powerset.toFinset).filter fun A ↦
        (∀ j : Fin k, A j ≠ 0) ∧
          (∀ j : Fin k, (A j).toFinset ∈ 𝒜) ∧
            (∀ j : Fin k, ∀ i : Fin n, i ∉ S → (A j).count i ≤ 1) ∧
              (∑ j : Fin k, A j = multisetOfTuple m) := by
  classical
  ext A
  simp only [orderedMultisetPartitions, Finset.mem_filter, Fintype.mem_piFinset,
    Multiset.mem_toFinset, Multiset.mem_powerset]

@[simp, grind =] theorem mem_orderedMultisetPartitions_iff {n : ℕ} {S : Finset (Fin n)}
    {𝒜 : Finset (Finset (Fin n))} {m : Fin n → ℕ} {k : ℕ} {A : Fin k → Multiset (Fin n)} :
    A ∈ orderedMultisetPartitions S 𝒜 m k ↔
      (∀ j : Fin k, A j ≠ 0) ∧
        (∀ j : Fin k, (A j).toFinset ∈ 𝒜) ∧
          (∀ j : Fin k, ∀ i : Fin n, i ∉ S → (A j).count i ≤ 1) ∧
            (∑ j : Fin k, A j = multisetOfTuple m) := by
  classical
  simp only [orderedMultisetPartitions_def, Finset.mem_filter, Fintype.mem_piFinset,
    Multiset.mem_toFinset, Multiset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, _, _, hsum⟩ j
  have hle : A j ≤ ∑ r : Fin k, A r :=
    Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ j)
  exact hsum ▸ hle

end SubsetSeries

end Papers.arxiv_2507_20847
