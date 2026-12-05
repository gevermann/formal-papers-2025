module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi and Jyamira Oppekepenguin,
   "Spectral decomposition of power-bounded operators: The finite spectrum case",
   arXiv:2501.02769, https://arxiv.org/abs/2501.02769 (2025-01-06).
   Original paper copyright (c) 2025 Shiho Oi and Jyamira Oppekepenguin, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Lagrange-Projection Characterization of Finite Spectral Decompositions

This module formalizes the polynomial-algebraic characterization of finite systems of mutually
orthogonal idempotents decomposing an element of a unital algebra (`\label{ilis}` in
`main.tex`), together with its specialization to bounded linear
operators on complex normed spaces and the resulting algebraicity conclusion.

## Main declarations

- `Papers.arxiv_2501_02769.aeval_prod_X_sub_C_eq_list_prod`
- `Papers.arxiv_2501_02769.aeval_lagrange_basis_eq_list_prod`
- `Papers.arxiv_2501_02769.spectralProjections_iff_lagrange_of_injective`
- `Papers.arxiv_2501_02769.spectralProjections_iff_lagrange`
- `Papers.arxiv_2501_02769.isAlgebraic_of_spectralProjections`

## Source correspondence

- `\label{ilis}` (`main.tex`):
  `Papers.arxiv_2501_02769.spectralProjections_iff_lagrange` (proved via the general unital
  algebra equivalence `Papers.arxiv_2501_02769.spectralProjections_iff_lagrange_of_injective`),
  and `Papers.arxiv_2501_02769.isAlgebraic_of_spectralProjections` for the annihilating
  polynomial step.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2501_02769

private lemma multiset_coe_filter_finRange_eq_erase_val {m : ℕ} (j : Fin m) :
    (((List.finRange m).filter (· ≠ j) : List (Fin m)) : Multiset (Fin m)) =
      (Finset.univ.erase j).val := by
  have hfin :
      Finset.mk (((List.finRange m).filter (· ≠ j) : List (Fin m)) : Multiset (Fin m))
          (Multiset.coe_nodup.mpr ((List.nodup_finRange m).filter _)) =
        Finset.univ.erase j := by
    ext i
    simp [List.mem_filter, List.mem_finRange]
  exact congrArg Finset.val hfin

/-- Evaluation of the monic nodal product `∏ j, (X - C (lam j))` at an element `a` of a (possibly
noncommutative) unital algebra equals the ordered list product of `a - algebraMap F A (lam j)`. -/
theorem aeval_prod_X_sub_C_eq_list_prod {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    {m : ℕ} (a : A) (lam : Fin m → F) :
    Polynomial.aeval a (∏ j : Fin m, (Polynomial.X - Polynomial.C (lam j))) =
      ((List.finRange m).map fun j ↦ a - algebraMap F A (lam j)).prod := by
  rw [Fin.prod_univ_def, map_list_prod, List.map_map]
  simp [Function.comp_def]

/-- Evaluation of the Lagrange basis polynomial `Lagrange.basis Finset.univ lam j` at an element
`a` of a unital algebra over a field equals the scalar-normalized ordered list product over indices
distinct from `j`. -/
theorem aeval_lagrange_basis_eq_list_prod {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {m : ℕ} (a : A) (lam : Fin m → F) (j : Fin m) :
    Polynomial.aeval a (Lagrange.basis Finset.univ lam j) =
      (∏ i ∈ Finset.univ.erase j, (lam j - lam i))⁻¹ •
        (((List.finRange m).filter (· ≠ j)).map fun i ↦ a - algebraMap F A (lam i)).prod := by
  have hbasis :
      Lagrange.basis Finset.univ lam j =
        Polynomial.C (∏ i ∈ Finset.univ.erase j, (lam j - lam i))⁻¹ *
          (((List.finRange m).filter (· ≠ j)).map fun i ↦
            Polynomial.X - Polynomial.C (lam i)).prod := by
    rw [Lagrange.basis]
    simp_rw [Lagrange.basisDivisor]
    rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib]
    congr 1
    rw [Finset.prod_eq_multiset_prod, ← multiset_coe_filter_finRange_eq_erase_val j,
      Multiset.map_coe, Multiset.prod_coe]
  rw [hbasis, map_mul, Polynomial.aeval_C, ← Algebra.smul_def, map_list_prod, List.map_map]
  simp [Function.comp_def]

private lemma list_prod_sub_mul_proj {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {m : ℕ} {a : A} {P : Fin m → A} {lam : Fin m → F}
    (ha : a = ∑ j, lam j • P j) (hP_idem : ∀ j, P j * P j = P j)
    (hP_orth : ∀ i j, i ≠ j → P i * P j = 0) (l : List (Fin m)) (j : Fin m) :
    (l.map fun i ↦ a - algebraMap F A (lam i)).prod * P j =
      (l.map fun i ↦ lam j - lam i).prod • P j := by
  have hsingle (i : Fin m) : (a - algebraMap F A (lam i)) * P j = (lam j - lam i) • P j := by
    have haP : a * P j = lam j • P j := by
      rw [ha, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [smul_mul_assoc, hP_idem]
      · intro k _ hkj
        rw [smul_mul_assoc, hP_orth k j hkj, smul_zero]
      · simp
    rw [sub_mul, haP, ← Algebra.smul_def, ← sub_smul]
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, hsingle,
      smul_smul, mul_comm (lam j - lam i)]

private lemma list_prod_sub_eq_sum_proj {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {m : ℕ} {a : A} {P : Fin m → A} {lam : Fin m → F}
    (ha : a = ∑ j, lam j • P j) (hP_idem : ∀ j, P j * P j = P j)
    (hP_sum : (1 : A) = ∑ j, P j) (hP_orth : ∀ i j, i ≠ j → P i * P j = 0)
    (l : List (Fin m)) :
    (l.map fun i ↦ a - algebraMap F A (lam i)).prod =
      ∑ j : Fin m, (l.map fun i ↦ lam j - lam i).prod • P j := by
  calc
    (l.map fun i ↦ a - algebraMap F A (lam i)).prod
        = (l.map fun i ↦ a - algebraMap F A (lam i)).prod * (1 : A) := (mul_one _).symm
    _   = (l.map fun i ↦ a - algebraMap F A (lam i)).prod * ∑ j, P j := by rw [← hP_sum]
    _   = ∑ j, (l.map fun i ↦ a - algebraMap F A (lam i)).prod * P j := Finset.mul_sum _ _ _
    _   = ∑ j, (l.map fun i ↦ lam j - lam i).prod • P j :=
          Finset.sum_congr rfl fun j _ ↦ list_prod_sub_mul_proj ha hP_idem hP_orth l j

private lemma aeval_eq_zero_of_forall_eval_eq_zero {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {m : ℕ} {a : A} {lam : Fin m → F} (hlam : Function.Injective lam)
    (haq : Polynomial.aeval a (∏ j : Fin m, (Polynomial.X - Polynomial.C (lam j))) = 0)
    {p : F[X]} (hp : ∀ j : Fin m, p.eval (lam j) = 0) :
    Polynomial.aeval a p = 0 := by
  have hdvd : (∏ j : Fin m, (Polynomial.X - Polynomial.C (lam j))) ∣ p :=
    Finset.prod_dvd_of_coprime
      (fun i _ j _ hij ↦ Polynomial.pairwise_coprime_X_sub_C hlam hij)
      (fun j _ ↦ Polynomial.dvd_iff_isRoot.mpr (hp j))
  obtain ⟨r, rfl⟩ := hdvd
  rw [map_mul, haq, zero_mul]

/-- In any unital algebra over a field, for pairwise distinct scalars `lam : Fin m → F`, an
element `a` admits a decomposition `a = ∑ j, lam j • P j` into mutually orthogonal idempotents
`P j` summing to `1` if and only if the nodal product vanishes at `a` and each `P j` is the
evaluated Lagrange basis polynomial at `a`. -/
theorem spectralProjections_iff_lagrange_of_injective {F A : Type*} [Field F] [Ring A]
    [Algebra F A] {m : ℕ} (a : A) (P : Fin m → A) {lam : Fin m → F}
    (hlam : Function.Injective lam) :
    (a = ∑ j, lam j • P j ∧ (∀ j, P j * P j = P j) ∧
        (1 : A) = ∑ j, P j ∧ (∀ i j, i ≠ j → P i * P j = 0)) ↔
      (((List.finRange m).map fun j ↦ a - algebraMap F A (lam j)).prod = 0 ∧
        ∀ j, P j = (∏ i ∈ Finset.univ.erase j, (lam j - lam i))⁻¹ •
          (((List.finRange m).filter (· ≠ j)).map fun i ↦
            a - algebraMap F A (lam i)).prod) := by
  constructor
  · rintro ⟨ha, hP_idem, hP_sum, hP_orth⟩
    refine ⟨?_, fun j₀ ↦ ?_⟩
    · rw [list_prod_sub_eq_sum_proj ha hP_idem hP_sum hP_orth (List.finRange m)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hzero : ((List.finRange m).map fun i ↦ lam j - lam i).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨j, List.mem_finRange j, sub_self _⟩)
      rw [hzero, zero_smul]
    · have hprod :
          (((List.finRange m).filter (· ≠ j₀)).map fun i ↦ a - algebraMap F A (lam i)).prod =
            (((List.finRange m).filter (· ≠ j₀)).map fun i ↦ lam j₀ - lam i).prod • P j₀ := by
        rw [list_prod_sub_eq_sum_proj ha hP_idem hP_sum hP_orth]
        refine Finset.sum_eq_single j₀ ?_ (fun hj ↦ absurd (Finset.mem_univ j₀) hj)
        intro j _ hjj₀
        have hzero :
            (((List.finRange m).filter (· ≠ j₀)).map fun i ↦ lam j - lam i).prod = 0 :=
          List.prod_eq_zero <| List.mem_map.mpr
            ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hjj₀]⟩, sub_self _⟩
        rw [hzero, zero_smul]
      have hscalar :
          (((List.finRange m).filter (· ≠ j₀)).map fun i ↦ lam j₀ - lam i).prod =
            ∏ i ∈ Finset.univ.erase j₀, (lam j₀ - lam i) := by
        rw [Finset.prod_eq_multiset_prod, ← multiset_coe_filter_finRange_eq_erase_val j₀]
        simp
      have hne : (∏ i ∈ Finset.univ.erase j₀, (lam j₀ - lam i)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i hi
        exact sub_ne_zero_of_ne (hlam.ne (Finset.ne_of_mem_erase hi).symm)
      rw [hprod, hscalar, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rintro ⟨hprod, hP⟩
    have haq :
        Polynomial.aeval a (∏ j : Fin m, (Polynomial.X - Polynomial.C (lam j))) = 0 := by
      rwa [aeval_prod_X_sub_C_eq_list_prod]
    have hPL : ∀ j : Fin m, P j = Polynomial.aeval a (Lagrange.basis Finset.univ lam j) := by
      intro j
      rw [aeval_lagrange_basis_eq_list_prod]
      exact hP j
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hzero :
          Polynomial.aeval a
            (Polynomial.X - ∑ j : Fin m, Polynomial.C (lam j) *
              Lagrange.basis Finset.univ lam j) = 0 := by
        refine aeval_eq_zero_of_forall_eval_eq_zero hlam haq fun k ↦ ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C]
        rw [Finset.sum_eq_single k]
        · rw [Lagrange.eval_basis_self hlam.injOn (Finset.mem_univ k), mul_one, sub_self]
        · intro j _ hjk
          rw [Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k), mul_zero]
        · simp
      rw [map_sub, Polynomial.aeval_X, map_sum] at hzero
      have hsum :
          (∑ j : Fin m, Polynomial.aeval a
            (Polynomial.C (lam j) * Lagrange.basis Finset.univ lam j)) =
              ∑ j : Fin m, lam j • P j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, hPL j]
      rw [hsum, sub_eq_zero] at hzero
      exact hzero
    · intro j
      have hzero :
          Polynomial.aeval a
            (Lagrange.basis Finset.univ lam j * Lagrange.basis Finset.univ lam j -
              Lagrange.basis Finset.univ lam j) = 0 := by
        refine aeval_eq_zero_of_forall_eval_eq_zero hlam haq fun k ↦ ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_mul]
        rcases eq_or_ne k j with rfl | hkj
        · rw [Lagrange.eval_basis_self hlam.injOn (Finset.mem_univ k), mul_one, sub_self]
        · rw [Lagrange.eval_basis_of_ne hkj.symm (Finset.mem_univ k), mul_zero, sub_self]
      rw [map_sub, map_mul, ← hPL j, sub_eq_zero] at hzero
      exact hzero
    · have hzero :
          Polynomial.aeval a (1 - ∑ j : Fin m, Lagrange.basis Finset.univ lam j) = 0 := by
        refine aeval_eq_zero_of_forall_eval_eq_zero hlam haq fun k ↦ ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum]
        rw [Finset.sum_eq_single k]
        · rw [Lagrange.eval_basis_self hlam.injOn (Finset.mem_univ k), sub_self]
        · intro j _ hjk
          rw [Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)]
        · simp
      rw [map_sub, map_one, map_sum, sub_eq_zero] at hzero
      simpa [hPL] using hzero
    · intro i j hij
      have hzero :
          Polynomial.aeval a
            (Lagrange.basis Finset.univ lam i * Lagrange.basis Finset.univ lam j) = 0 := by
        refine aeval_eq_zero_of_forall_eval_eq_zero hlam haq fun k ↦ ?_
        rw [Polynomial.eval_mul]
        rcases eq_or_ne k i with rfl | hki
        · rw [Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ k), mul_zero]
        · rw [Lagrange.eval_basis_of_ne hki.symm (Finset.mem_univ k), zero_mul]
      rw [map_mul, ← hPL i, ← hPL j] at hzero
      exact hzero

/-- A bounded linear operator `T` on a complex normed space decomposes as `∑ j, lam j • P j`
with mutually orthogonal projections `P j` summing to the identity (for pairwise distinct
scalars `lam : Fin m → ℂ`) if and only if `∏ j, (T - lam j • 1) = 0` and each `P j` is the
corresponding Lagrange interpolation polynomial evaluated at `T`. -/
theorem spectralProjections_iff_lagrange {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} (T : X →L[ℂ] X) (P : Fin m → (X →L[ℂ] X)) {lam : Fin m → ℂ}
    (hlam : Function.Injective lam) :
    (T = ∑ j, lam j • P j ∧ (∀ j, P j * P j = P j) ∧
        (1 : X →L[ℂ] X) = ∑ j, P j ∧ (∀ i j, i ≠ j → P i * P j = 0)) ↔
      (((List.finRange m).map fun j ↦ T - lam j • (1 : X →L[ℂ] X)).prod = 0 ∧
        ∀ j, P j = (∏ i ∈ Finset.univ.erase j, (lam j - lam i))⁻¹ •
          (((List.finRange m).filter (· ≠ j)).map fun i ↦
            T - lam i • (1 : X →L[ℂ] X)).prod) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using
    spectralProjections_iff_lagrange_of_injective T P hlam

/-- Any bounded linear operator `T` on a complex normed space admitting a finite decomposition
`T = ∑ j, lam j • P j` by mutually orthogonal projections summing to the identity (with pairwise
distinct scalars `lam`) is algebraic over `ℂ` and annihilated by
`∏ j, (T - lam j • 1)`. -/
theorem isAlgebraic_of_spectralProjections {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} (T : X →L[ℂ] X) (P : Fin m → (X →L[ℂ] X)) {lam : Fin m → ℂ}
    (hlam : Function.Injective lam) (hT : T = ∑ j, lam j • P j)
    (hP_idem : ∀ j, P j * P j = P j) (hP_sum : (1 : X →L[ℂ] X) = ∑ j, P j)
    (hP_orth : ∀ i j, i ≠ j → P i * P j = 0) :
    IsAlgebraic ℂ T ∧
      ((List.finRange m).map fun j ↦ T - lam j • (1 : X →L[ℂ] X)).prod = 0 := by
  have hprod : ((List.finRange m).map fun j ↦ T - lam j • (1 : X →L[ℂ] X)).prod = 0 :=
    ((spectralProjections_iff_lagrange T P hlam).mp ⟨hT, hP_idem, hP_sum, hP_orth⟩).1
  refine ⟨⟨∏ j : Fin m, (Polynomial.X - Polynomial.C (lam j)), ?_, ?_⟩, hprod⟩
  · exact (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (lam j)).ne_zero
  · rw [aeval_prod_X_sub_C_eq_list_prod]
    simpa only [Algebra.algebraMap_eq_smul_one] using hprod

end Papers.arxiv_2501_02769
