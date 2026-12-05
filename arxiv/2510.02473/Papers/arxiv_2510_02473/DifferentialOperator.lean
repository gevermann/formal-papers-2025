module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton Sawczuk, Edinah Gnang, "Two Proofs
   of the Hamiltonian Cycle Identity", arXiv:2510.02473 (v1), https://arxiv.org/abs/2510.02473v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial
public import Papers.arxiv_2510_02473.SymbolicBackground

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Multiset / Finset Partial Differential Operators and Variable-Weighted Matrices

Formalizes the differential-operator half of Section 2 (`\label{s:background}`, lines 404–445) and
the shared variable-weighted matrix `weightedXMatrix` from Section 3 of Sawczuk and Gnang,
*Two Proofs of the Hamiltonian Cycle Identity* (`arXiv:2510.02473v1`), under standard Lean axioms:

1. **Multiset and Finset Partial Differential Operators** (`multiPDeriv`, `finsetPDeriv`) via
   `MvPolynomial.iterPDeriv`, monomial differentiation, homogeneity degree bounds, variable-support
   vanishing lemmas, and the **Multivariable Product Rule** (`multivariable_product_rule`,
   `multivariable_product_rule_univ`).
2. **Column-Variable-Weighted Matrix** (`weightedXMatrix`) representing
   $A \mathrm{diag}(\mathbf{x})$ over `MvPolynomial ι R`, together with its row-sum vector and
   principal-minor factorizations.

## Main declarations

- `Papers.arxiv_2510_02473.multiPDeriv`, `Papers.arxiv_2510_02473.finsetPDeriv`,
  `Papers.arxiv_2510_02473.finsetPDeriv_eq_multiPDeriv`
- `Papers.arxiv_2510_02473.finsetPDeriv_monomial`,
  `Papers.arxiv_2510_02473.finsetPDeriv_isHomogeneous`,
  `Papers.arxiv_2510_02473.finsetPDeriv_prod_X_eq_ite`,
  `Papers.arxiv_2510_02473.finsetPDeriv_eq_zero_of_isHomogeneous_lt`,
  `Papers.arxiv_2510_02473.finsetPDeriv_monomial_of_isHomogeneous`,
  `Papers.arxiv_2510_02473.finsetPDeriv_eq_C_coeff_of_isHomogeneous`,
  `Papers.arxiv_2510_02473.finsetPDeriv_eq_zero_of_notMem_vars`
- `Papers.arxiv_2510_02473.multivariable_product_rule`,
  `Papers.arxiv_2510_02473.multivariable_product_rule_univ`
- `Papers.arxiv_2510_02473.weightedXMatrix`,
  `Papers.arxiv_2510_02473.weightedXMatrix_principalMinor`,
  `Papers.arxiv_2510_02473.neg_weightedXMatrix_principalMinor`

## Source correspondence

Corresponds to `main.tex` (lines 404–445 and 467–576):
- Definition (`main.tex:404–413`, $\boldsymbol{\partial}_S$): `multiPDeriv`, `finsetPDeriv`,
  `finsetPDeriv_eq_multiPDeriv`
- Lemma (`main.tex:415–445`, Multivariable Product Rule): `multivariable_product_rule`,
  `multivariable_product_rule_univ`
- Variable-weighted matrix $A\mathrm{diag}(\boldsymbol{x})$ (`main.tex:467–576`, `630–672`):
  `weightedXMatrix`, `weightedXMatrix_principalMinor`, `neg_weightedXMatrix_principalMinor`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02473

open Finset
open scoped Matrix

/-! ### Multiset / Finset Partial Differential Operator and Multivariable Product Rule -/

section DifferentialOperator

variable {ι R : Type*}

/-- Multiset partial differential operator `\boldsymbol{\partial}_s` acting on `MvPolynomial ι R`,
defined as `MvPolynomial.iterPDeriv s.toFinsupp` (`main.tex:404–413`). -/
noncomputable def multiPDeriv [CommSemiring R] (s : Multiset ι) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  let _ := Classical.decEq ι
  MvPolynomial.iterPDeriv s.toFinsupp

/-- Definitional expansion of `multiPDeriv`. -/
theorem multiPDeriv_def [DecidableEq ι] [CommSemiring R] (s : Multiset ι) :
    multiPDeriv (R := R) s = MvPolynomial.iterPDeriv s.toFinsupp := by
  classical
  have h : (let _ := Classical.decEq ι; s.toFinsupp) = s.toFinsupp := by
    ext a
    simp only [Multiset.toFinsupp_apply]
    congr! 1
  change MvPolynomial.iterPDeriv (let _ := Classical.decEq ι; s.toFinsupp) = _
  rw [h]

/-- The empty multiset differential operator is the identity linear map. -/
@[simp]
theorem multiPDeriv_zero [CommSemiring R] :
    multiPDeriv (R := R) (0 : Multiset ι) = LinearMap.id := by
  classical
  rw [multiPDeriv_def, Multiset.toFinsupp_zero, MvPolynomial.iterPDeriv_zero]

/-- Applying `multiPDeriv` to `i ::ₘ s` differentiates `multiPDeriv s P` with respect to `i`. -/
@[simp]
theorem multiPDeriv_cons [CommSemiring R] (i : ι) (s : Multiset ι) (P : MvPolynomial ι R) :
    multiPDeriv (i ::ₘ s) P = MvPolynomial.pderiv i (multiPDeriv s P) := by
  classical
  rw [multiPDeriv_def, multiPDeriv_def, ← Multiset.singleton_add, Multiset.toFinsupp_add,
    Multiset.toFinsupp_singleton, MvPolynomial.iterPDeriv_add, mul_apply_eq_comp,
    MvPolynomial.iterPDeriv_single, pow_one]
  rfl

/-- Finset partial differential operator `\boldsymbol{\partial}_S` acting on `MvPolynomial ι R`,
differentiating once with respect to each coordinate `i ∈ S`. -/
noncomputable def finsetPDeriv [CommSemiring R] (S : Finset ι) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  MvPolynomial.iterPDeriv (∑ i ∈ S, Finsupp.single i 1)

/-- Definitional expansion of `finsetPDeriv`. -/
theorem finsetPDeriv_def [CommSemiring R] (S : Finset ι) :
    finsetPDeriv (R := R) S = MvPolynomial.iterPDeriv (∑ i ∈ S, Finsupp.single i 1) := by rfl

private lemma finset_sum_single_eq_val_toFinsupp [DecidableEq ι] (S : Finset ι) :
    (∑ i ∈ S, Finsupp.single i 1) = S.val.toFinsupp := by
  induction S using Finset.induction_on with
  | empty => simp [Multiset.toFinsupp_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, ih]

/-- `finsetPDeriv S` agrees with `multiPDeriv S.val`. -/
theorem finsetPDeriv_eq_multiPDeriv [CommSemiring R] (S : Finset ι) :
    finsetPDeriv (R := R) S = multiPDeriv S.val := by
  classical
  rw [finsetPDeriv_def, multiPDeriv_def, finset_sum_single_eq_val_toFinsupp]

/-- The empty finset differential operator is the identity linear map. -/
@[simp]
theorem finsetPDeriv_empty [CommSemiring R] :
    finsetPDeriv (R := R) (∅ : Finset ι) = LinearMap.id := by
  rw [finsetPDeriv_def, Finset.sum_empty, MvPolynomial.iterPDeriv_zero]

/-- Inserting `i ∉ S` applies `MvPolynomial.pderiv i` outside `finsetPDeriv S`. -/
theorem finsetPDeriv_insert [DecidableEq ι] [CommSemiring R] {i : ι} {S : Finset ι}
    (hi : i ∉ S) (P : MvPolynomial ι R) :
    finsetPDeriv (insert i S) P = MvPolynomial.pderiv i (finsetPDeriv S P) := by
  rw [finsetPDeriv_eq_multiPDeriv, finsetPDeriv_eq_multiPDeriv, Finset.insert_val_of_notMem hi,
    multiPDeriv_cons]

/-- Inserting `i ∉ S` commutes `MvPolynomial.pderiv i` inside `finsetPDeriv S`. -/
theorem finsetPDeriv_insert_comm [DecidableEq ι] [CommSemiring R] {i : ι} {S : Finset ι}
    (hi : i ∉ S) (P : MvPolynomial ι R) :
    finsetPDeriv (insert i S) P = finsetPDeriv S (MvPolynomial.pderiv i P) := by
  rw [finsetPDeriv_def, finsetPDeriv_def, Finset.sum_insert hi, add_comm,
    MvPolynomial.iterPDeriv_add, mul_apply_eq_comp, MvPolynomial.iterPDeriv_single, pow_one]
  rfl

/-- Applying `finsetPDeriv {i}` coincides with `MvPolynomial.pderiv i`. -/
@[simp]
theorem finsetPDeriv_singleton [CommSemiring R] (i : ι) (P : MvPolynomial ι R) :
    finsetPDeriv ({i} : Finset ι) P = MvPolynomial.pderiv i P := by
  rw [finsetPDeriv_def, Finset.sum_singleton, MvPolynomial.iterPDeriv_single, pow_one]
  rfl

/-- On disjoint finsets `S` and `T`, `finsetPDeriv (S ∪ T)` composes `finsetPDeriv S` and
`finsetPDeriv T`. -/
theorem finsetPDeriv_union_disjoint [DecidableEq ι] [CommSemiring R] {S T : Finset ι}
    (hST : Disjoint S T) (P : MvPolynomial ι R) :
    finsetPDeriv (S ∪ T) P = finsetPDeriv S (finsetPDeriv T P) := by
  rw [finsetPDeriv_def, finsetPDeriv_def, finsetPDeriv_def, Finset.sum_union hST,
    MvPolynomial.iterPDeriv_add, mul_apply_eq_comp]

/-- `finsetPDeriv S` commutes with scalar multiplication by `MvPolynomial.C c`. -/
@[simp]
theorem finsetPDeriv_C_mul [CommSemiring R] (S : Finset ι) (c : R) (P : MvPolynomial ι R) :
    finsetPDeriv S (MvPolynomial.C c * P) = MvPolynomial.C c * finsetPDeriv S P := by
  rw [← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul]

/-- `finsetPDeriv S` commutes with right multiplication by `MvPolynomial.C c`. -/
@[simp]
theorem finsetPDeriv_mul_C [CommSemiring R] (S : Finset ι) (P : MvPolynomial ι R) (c : R) :
    finsetPDeriv S (P * MvPolynomial.C c) = finsetPDeriv S P * MvPolynomial.C c := by
  rw [mul_comm, finsetPDeriv_C_mul, mul_comm]

/-- `finsetPDeriv S` annihilates constants whenever `S` is nonempty. -/
theorem finsetPDeriv_C_of_nonempty [CommSemiring R] {S : Finset ι}
    (hS : S.Nonempty) (c : R) :
    finsetPDeriv S (MvPolynomial.C c : MvPolynomial ι R) = 0 := by
  classical
  obtain ⟨i, hi⟩ := hS
  rw [← Finset.insert_erase hi, finsetPDeriv_insert_comm (Finset.notMem_erase i S),
    MvPolynomial.pderiv_C, map_zero]

private lemma sum_single_one_apply_mem (S : Finset ι) {i : ι} (hi : i ∈ S) :
    (∑ j ∈ S, Finsupp.single j 1) i = 1 := by
  change (Finsupp.applyAddHom i) (∑ j ∈ S, Finsupp.single j 1) = 1
  rw [map_sum, Finset.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro j _ hji; exact Finsupp.single_eq_of_ne hji.symm
  · exact fun h ↦ absurd hi h

private lemma sum_single_one_apply_notMem (S : Finset ι) {i : ι} (hi : i ∉ S) :
    (∑ j ∈ S, Finsupp.single j 1) i = 0 := by
  change (Finsupp.applyAddHom i) (∑ j ∈ S, Finsupp.single j 1) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne fun h ↦ hi (h ▸ hj)

/-- Action of `finsetPDeriv S` on a monomial `MvPolynomial.monomial m a`. -/
theorem finsetPDeriv_monomial [CommSemiring R]
    (S : Finset ι) (m : ι →₀ ℕ) (a : R) :
    finsetPDeriv S (MvPolynomial.monomial m a) =
      MvPolynomial.monomial (m - ∑ i ∈ S, Finsupp.single i 1) (a * ∏ i ∈ S, (m i : R)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [finsetPDeriv_insert hi, ih, MvPolynomial.pderiv_monomial, Finset.sum_insert hi,
      Finset.prod_insert hi, Finsupp.tsub_apply, sum_single_one_apply_notMem S hi, Nat.sub_zero,
      mul_assoc, mul_comm (m i : R)]
    have hexp :
        m - ∑ x ∈ S, Finsupp.single x 1 - Finsupp.single i 1 =
          m - (Finsupp.single i 1 + ∑ x ∈ S, Finsupp.single x 1) := by
      ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    rw [hexp]

/-- `finsetPDeriv S` sends homogeneous polynomials of degree `d` to homogeneous polynomials of
degree `d - #S`. -/
theorem finsetPDeriv_isHomogeneous [CommSemiring R] {d : ℕ} {P : MvPolynomial ι R}
    (hP : P.IsHomogeneous d) (S : Finset ι) :
    (finsetPDeriv S P).IsHomogeneous (d - #S) := by
  classical
  rw [finsetPDeriv_def]
  have hsum : (∑ i ∈ S, Finsupp.single i 1).sum (fun _ k ↦ k) = #S := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha]
      omega
  simpa [hsum] using hP.iterPDeriv (∑ i ∈ S, Finsupp.single i 1)

private lemma prod_X_eq_monomial_sum_single [CommSemiring R] (T : Finset ι) :
    (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι R)) =
      MvPolynomial.monomial (∑ i ∈ T, Finsupp.single i 1) (1 : R) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Differentiating `∏ i ∈ T, MvPolynomial.X i` with respect to `S` yields `∏ i ∈ T \ S, X i`
if `S ⊆ T` and `0` otherwise. -/
theorem finsetPDeriv_prod_X_eq_ite [DecidableEq ι] [CommSemiring R] (S T : Finset ι) :
    finsetPDeriv S (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι R)) =
      if S ⊆ T then ∏ i ∈ T \ S, MvPolynomial.X i else 0 := by
  rw [prod_X_eq_monomial_sum_single, finsetPDeriv_monomial]
  by_cases hST : S ⊆ T
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hST h]
    have hprod : (∏ i ∈ S, (((∑ j ∈ T, Finsupp.single j 1) i : ℕ) : R)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by rw [sum_single_one_apply_mem T (hST hi), Nat.cast_one]
    have hexp :
        (∑ j ∈ T, Finsupp.single j 1) - (∑ i ∈ S, Finsupp.single i 1) =
          ∑ i ∈ T \ S, Finsupp.single i 1 := by
      ext k; rw [Finsupp.tsub_apply]
      by_cases hkT : k ∈ T <;> by_cases hkS : k ∈ S
      · rw [sum_single_one_apply_mem T hkT, sum_single_one_apply_mem S hkS,
          sum_single_one_apply_notMem (T \ S) (fun h ↦ (Finset.mem_sdiff.mp h).2 hkS)]
      · rw [sum_single_one_apply_mem T hkT, sum_single_one_apply_notMem S hkS,
          sum_single_one_apply_mem (T \ S) (Finset.mem_sdiff.mpr ⟨hkT, hkS⟩)]
      · rw [sum_single_one_apply_notMem T hkT, sum_single_one_apply_mem S hkS,
          sum_single_one_apply_notMem (T \ S) (fun h ↦ hkT (Finset.mem_sdiff.mp h).1)]
      · rw [sum_single_one_apply_notMem T hkT, sum_single_one_apply_notMem S hkS,
          sum_single_one_apply_notMem (T \ S) (fun h ↦ hkT (Finset.mem_sdiff.mp h).1)]
    rw [hprod, mul_one, hexp, prod_X_eq_monomial_sum_single]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hST]
    obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hST
    have hprod : (∏ j ∈ S, (((∑ k ∈ T, Finsupp.single k 1) j : ℕ) : R)) = 0 :=
      Finset.prod_eq_zero hiS (by rw [sum_single_one_apply_notMem T hiT, Nat.cast_zero])
    rw [hprod, mul_zero, MvPolynomial.monomial_zero]

/-- If `S ⊆ T`, differentiating `∏ i ∈ T, MvPolynomial.X i` with respect to `S` yields
`∏ i ∈ T \ S, MvPolynomial.X i`. -/
theorem finsetPDeriv_prod_X_of_subset [DecidableEq ι] [CommSemiring R] {S T : Finset ι}
    (hST : S ⊆ T) :
    finsetPDeriv S (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι R)) =
      ∏ i ∈ T \ S, MvPolynomial.X i := by
  rw [finsetPDeriv_prod_X_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd hST h]

/-- Differentiating `∏ i ∈ S, MvPolynomial.X i` with respect to `S` yields `1`. -/
@[simp]
theorem finsetPDeriv_prod_X_self [CommSemiring R] (S : Finset ι) :
    finsetPDeriv S (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι R)) = 1 := by
  classical
  rw [finsetPDeriv_prod_X_of_subset Subset.rfl, Finset.sdiff_self, Finset.prod_empty]

private lemma exists_apply_eq_zero_of_degree_lt {m : ι →₀ ℕ} {S : Finset ι}
    (h : m.degree < #S) : ∃ i ∈ S, m i = 0 := by
  classical
  by_contra hall; push Not at hall
  have hsub : S ⊆ m.support := fun i hi ↦ Finsupp.mem_support_iff.mpr (hall i hi)
  have hle : #S ≤ m.degree := by
    calc #S = ∑ _i ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, m i := Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (hall i hi)
      _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum_of_subset hsub
      _ = m.degree := rfl
  omega

/-- If `P` is homogeneous of degree `d < #S`, then `finsetPDeriv S P = 0`. -/
theorem finsetPDeriv_eq_zero_of_isHomogeneous_lt [CommSemiring R] {d : ℕ}
    {P : MvPolynomial ι R} (hP : P.IsHomogeneous d) {S : Finset ι} (hd : d < #S) :
    finsetPDeriv S P = 0 := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp hm)
  obtain ⟨i, hiS, hmi⟩ := exists_apply_eq_zero_of_degree_lt (hdeg ▸ hd)
  rw [finsetPDeriv_monomial, Finset.prod_eq_zero hiS (by simp [hmi]), mul_zero,
    MvPolynomial.monomial_zero]

/-- On a monomial whose total degree equals `#S`, `finsetPDeriv S` extracts `MvPolynomial.C a`
if the exponent equals `∑ i ∈ S, Finsupp.single i 1` and `0` otherwise. -/
theorem finsetPDeriv_monomial_of_isHomogeneous [DecidableEq ι] [CommSemiring R]
    (S : Finset ι) {m : ι →₀ ℕ} (hm : m.sum (fun _ k ↦ k) = #S) (a : R) :
    finsetPDeriv S (MvPolynomial.monomial m a) =
      if m = ∑ i ∈ S, Finsupp.single i 1 then MvPolynomial.C a else 0 := by
  rw [finsetPDeriv_monomial]
  by_cases heq : m = ∑ i ∈ S, Finsupp.single i 1
  · subst heq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tsub_self]
    have hprod : (∏ i ∈ S, (((∑ j ∈ S, Finsupp.single j 1) i : ℕ) : R)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by rw [sum_single_one_apply_mem S hi, Nat.cast_one]
    rw [hprod, mul_one, MvPolynomial.monomial_zero']
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
    have hex : ∃ i ∈ S, m i = 0 := by
      by_contra hall; push Not at hall
      have h1 : ∀ i ∈ S, 1 ≤ m i := fun i hi ↦ Nat.pos_of_ne_zero (hall i hi)
      have hsub : S ⊆ m.support := fun i hi ↦ Finsupp.mem_support_iff.mpr (hall i hi)
      have hdeg : (∑ i ∈ m.support, m i) = #S := hm
      have hle_sum : #S ≤ ∑ i ∈ S, m i := by simpa using Finset.sum_le_sum h1
      have hle2 : ∑ i ∈ S, m i ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum_of_subset hsub
      have hdiff0 : ∑ i ∈ m.support \ S, m i = 0 := by
        have := Finset.sum_sdiff hsub (f := fun i ↦ m i); omega
      apply heq; ext i
      by_cases hi : i ∈ S
      · rw [sum_single_one_apply_mem S hi]
        by_contra hne
        have hlt := Finset.sum_lt_sum (f := fun _ ↦ 1) h1
          ⟨i, hi, lt_of_le_of_ne (h1 i hi) (Ne.symm hne)⟩
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt; omega
      · rw [sum_single_one_apply_notMem S hi]
        by_cases him : i ∈ m.support
        · exact Finset.sum_eq_zero_iff.mp hdiff0 i (Finset.mem_sdiff.mpr ⟨him, hi⟩)
        · exact Finsupp.notMem_support_iff.mp him
    obtain ⟨i, hiS, hmi⟩ := hex
    rw [Finset.prod_eq_zero hiS (by simp [hmi]), mul_zero, MvPolynomial.monomial_zero]

/-- On any homogeneous polynomial of degree `#S`, `finsetPDeriv S` is the constant polynomial
corresponding to the multilinear coefficient `∑ i ∈ S, Finsupp.single i 1`. -/
theorem finsetPDeriv_eq_C_coeff_of_isHomogeneous [CommSemiring R]
    {S : Finset ι} {P : MvPolynomial ι R} (hP : P.IsHomogeneous #S) :
    finsetPDeriv S P = MvPolynomial.C (P.coeff (∑ i ∈ S, Finsupp.single i 1)) := by
  classical
  let α : ι →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  have hterm : ∀ m ∈ P.support,
      finsetPDeriv S (MvPolynomial.monomial m (P.coeff m)) =
        if m = α then MvPolynomial.C (P.coeff α) else 0 := fun m hm ↦ by
    have hdeg : m.sum (fun _ k ↦ k) = #S := by
      change m.degree = #S
      rw [Finsupp.degree_eq_weight_one]
      exact hP (MvPolynomial.mem_support_iff.mp hm)
    rw [finsetPDeriv_monomial_of_isHomogeneous S hdeg]
    split_ifs with hma
    · rw [hma]
    · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α]
    · simp [α]
    · intro m _ hmα; simp [hmα]
    · exact fun h ↦ absurd hα h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]
    · intro m hm; simp [show m ≠ α from fun h ↦ hα (h ▸ hm)]

/-- If variable `i ∈ S` does not appear in `P.vars`, then `finsetPDeriv S P = 0`. -/
theorem finsetPDeriv_eq_zero_of_notMem_vars [CommSemiring R]
    {S : Finset ι} {P : MvPolynomial ι R} {i : ι} (hiS : i ∈ S) (hiP : i ∉ P.vars) :
    finsetPDeriv S P = 0 := by
  classical
  rw [← Finset.insert_erase hiS, finsetPDeriv_insert_comm (Finset.notMem_erase i S),
    MvPolynomial.pderiv_eq_zero_of_notMem_vars hiP, map_zero]

/-- If `finsetPDeriv S P ≠ 0`, then every variable in `S` belongs to `P.vars`. -/
theorem finsetPDeriv_subset_vars_of_ne_zero [CommSemiring R]
    {S : Finset ι} {P : MvPolynomial ι R} (h : finsetPDeriv S P ≠ 0) :
    S ⊆ P.vars := fun _ hi ↦ by
  by_contra hiP
  exact h (finsetPDeriv_eq_zero_of_notMem_vars hi hiP)

/-- If some `i ∈ S` vanishes on every exponent in `P.support`, then `finsetPDeriv S P = 0`. -/
theorem finsetPDeriv_eq_zero_of_forall_support_apply_eq_zero [CommSemiring R]
    {S : Finset ι} {P : MvPolynomial ι R} {i : ι} (hiS : i ∈ S)
    (hiP : ∀ m ∈ P.support, m i = 0) :
    finsetPDeriv S P = 0 := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [finsetPDeriv_monomial, Finset.prod_eq_zero hiS (by simp [hiP m hm]), mul_zero,
    MvPolynomial.monomial_zero]

/-- **Multivariable Product Rule** (`main.tex:415–445`):
for any finite set `U : Finset ι`,
`finsetPDeriv U (P * Q) = ∑ S ∈ U.powerset, finsetPDeriv S P * finsetPDeriv (U \ S) Q`. -/
theorem multivariable_product_rule [DecidableEq ι] [CommSemiring R]
    (U : Finset ι) (P Q : MvPolynomial ι R) :
    finsetPDeriv U (P * Q) =
      ∑ S ∈ U.powerset, finsetPDeriv S P * finsetPDeriv (U \ S) Q := by
  induction U using Finset.induction_on generalizing P Q with
  | empty => simp
  | @insert a U ha ih =>
    rw [finsetPDeriv_insert_comm ha, MvPolynomial.pderiv_mul, map_add, ih, ih]
    have h1 :
        (∑ S ∈ U.powerset, finsetPDeriv S (MvPolynomial.pderiv a P) * finsetPDeriv (U \ S) Q) =
          ∑ T ∈ U.powerset.image (insert a),
            finsetPDeriv T P * finsetPDeriv (insert a U \ T) Q := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
        have hsdiff : U \ S = insert a U \ insert a S := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨hxU, hxS⟩ ↦ ⟨Or.inr hxU, fun h ↦ h.elim (fun h ↦ ha (h ▸ hxU)) hxS⟩,
            fun ⟨hxU, hxS⟩ ↦ ⟨hxU.resolve_left fun h ↦ hxS (Or.inl h), fun h ↦ hxS (Or.inr h)⟩⟩
        rw [← finsetPDeriv_insert_comm haS, hsdiff]
      · intro S₁ hS₁ S₂ hS₂ h
        simpa [Finset.erase_insert (fun h' ↦ ha (Finset.mem_powerset.mp hS₁ h')),
          Finset.erase_insert (fun h' ↦ ha (Finset.mem_powerset.mp hS₂ h'))] using
          congrArg (fun W : Finset ι ↦ W.erase a) h
    have h2 :
        (∑ S ∈ U.powerset, finsetPDeriv S P * finsetPDeriv (U \ S) (MvPolynomial.pderiv a Q)) =
          ∑ S ∈ U.powerset, finsetPDeriv S P * finsetPDeriv (insert a U \ S) Q := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      have haUS : a ∉ U \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      rw [← finsetPDeriv_insert_comm haUS, Finset.insert_sdiff_of_notMem _ haS]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun W hW1 hW2 ↦ by
        rcases Finset.mem_image.mp hW2 with ⟨_, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hW1 (Finset.mem_insert_self a _))
    rw [h1, h2, add_comm, ← Finset.sum_union hdisj, ← Finset.powerset_insert]

/-- Universal specialization of the Multivariable Product Rule to `Finset.univ`:
`finsetPDeriv Finset.univ (P * Q) = ∑ S : Finset ι, finsetPDeriv S P * finsetPDeriv Sᶜ Q`. -/
theorem multivariable_product_rule_univ [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (P Q : MvPolynomial ι R) :
    finsetPDeriv Finset.univ (P * Q) =
      ∑ S : Finset ι, finsetPDeriv S P * finsetPDeriv Sᶜ Q := by
  rw [multivariable_product_rule, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.compl_eq_univ_sdiff]

end DifferentialOperator

/-! ### Column-Variable-Weighted Matrix -/

section WeightedMatrix

variable {ι R : Type*}

/-- Column-variable-weighted matrix `A \mathrm{diag}(\boldsymbol{x})` over `MvPolynomial ι R`,
whose `(i, j)` entry is `C (A i j) * X j`. -/
noncomputable def weightedXMatrix [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) : Matrix ι ι (MvPolynomial ι R) :=
  A.map MvPolynomial.C * Matrix.diagonal MvPolynomial.X

/-- Definitional expansion of `weightedXMatrix`. -/
theorem weightedXMatrix_def [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    weightedXMatrix A = A.map MvPolynomial.C * Matrix.diagonal MvPolynomial.X := by rfl

/-- Entry `(i, j)` of `weightedXMatrix A` equals `MvPolynomial.C (A i j) * MvPolynomial.X j`. -/
@[simp, grind =]
theorem weightedXMatrix_apply [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i j : ι) :
    weightedXMatrix A i j = MvPolynomial.C (A i j) * MvPolynomial.X j := by
  rw [weightedXMatrix_def, Matrix.mul_diagonal, Matrix.map_apply]

/-- Negating `A` negates `weightedXMatrix A`. -/
@[simp]
theorem weightedXMatrix_neg [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    weightedXMatrix (-A) = -weightedXMatrix A := by
  ext i j
  simp

/-- Row-sum vector `weightedXMatrix A *ᵥ 1`, matching `A \boldsymbol{x}`. -/
@[simp]
theorem weightedXMatrix_mulVec_one [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i : ι) :
    (weightedXMatrix A *ᵥ 1) i = ∑ j : ι, MvPolynomial.C (A i j) * MvPolynomial.X j := by
  simp [Matrix.mulVec, dotProduct]

/-- Principal minor of `weightedXMatrix A` on `S` factors out `∏ i ∈ S, MvPolynomial.X i`. -/
theorem weightedXMatrix_principalMinor [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (S : Finset ι) :
    (weightedXMatrix A).principalMinor S =
      MvPolynomial.C (A.principalMinor S) * ∏ i ∈ S, MvPolynomial.X i := by
  rw [weightedXMatrix_def, principalMinor_mul_diagonal]
  congr 1
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
  exact (RingHom.map_det_submatrix MvPolynomial.C A (Subtype.val : ↥S → ι) Subtype.val).symm

/-- Principal minor of `-weightedXMatrix A` on `S` equals
`MvPolynomial.C ((-A).principalMinor S) * ∏ i ∈ S, MvPolynomial.X i`. -/
theorem neg_weightedXMatrix_principalMinor [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (S : Finset ι) :
    (-weightedXMatrix A).principalMinor S =
      MvPolynomial.C ((-A).principalMinor S) * ∏ i ∈ S, MvPolynomial.X i := by
  rw [← weightedXMatrix_neg, weightedXMatrix_principalMinor]

end WeightedMatrix

end Papers.arxiv_2510_02473
