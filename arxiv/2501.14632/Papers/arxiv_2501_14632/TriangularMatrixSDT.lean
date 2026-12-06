/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Javan, Ahmad Moussavi, Peter Danchev,
   "Generalizing Semi-$n$-Potent Rings", arXiv:2501.14632v1, https://arxiv.org/abs/2501.14632.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LocalRing.Bleached
public import Papers.arxiv_2501_14632.Basic
public import Papers.arxiv_2501_14632.Structure
public import Papers.arxiv_2501_14632.TriangularMatrix

import PaperLib.RingTheory.Jacobson.Quotient
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Main Characterization of Strongly Δ-Tripotent Triangular Matrix Rings (`arXiv:2501.14632v1`)

This module completes Section 4 (*Triangular Matrix Rings*, `main.tex:763–920`) of Arash Javan,
Ahmad Moussavi, and Peter Danchev, *Generalizing Semi-$n$-Potent Rings* (`arXiv:2501.14632v1`):

1. **Main Characterization of SDT Triangular Matrix Rings (Theorem 4.4, `main.tex:763–858`,
   `n > 2`)**:
   for a local ring `R` and `n > 2`, `Matrix.upperTriangularSubring (Fin n) R` is an SDT ring if
   and only if either:
   - `(2.1)` `R` is bleached and `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)`, or
   - `(2.2)` `R` is bleached, `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3)`, and for all
     `a, b : R` with `a - 1 ∈ Ring.deltaSubring R` and `b + 1 ∈ Ring.deltaSubring R`,
     `Ring.leftMulSubRightMul a b` is surjective
   (`IsLocalRing.isSDTRing_upperTriangularSubring_iff`, together with the `n`-independent
   sufficiency theorems `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_two`
   and `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_three`).
2. **`2 × 2` Triangular Matrices Over SDT Integral Domains (Example 4.5, `main.tex:862–920`)**:
   for any integral domain `R` that is an SDT ring, `Matrix.upperTriangularSubring (Fin 2) R` is an
   SDT ring (`CommRing.isSDTRing_upperTriangularSubring_two_of_isDomain`).
3. **Concrete Intended-Domain Witnesses**:
   - `IsLocalRing.isSDTRing_upperTriangularSubring_fin_three_zmod_four`:
     `Matrix.upperTriangularSubring (Fin 3) (ZMod 4)` is an SDT ring (branch `(2.1)`).
   - `IsLocalRing.isSDTRing_upperTriangularSubring_fin_three_zmod_nine`:
     `Matrix.upperTriangularSubring (Fin 3) (ZMod 9)` is an SDT ring (branch `(2.2)`).

## Main declarations

* `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_two`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_three`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_iff`:
  main characterization Theorem 4.4 (`main.tex:763–858`) for `T_n(R)` over a local ring `R`.
* `CommRing.isSDTRing_upperTriangularSubring_two_of_isDomain`:
  Section 4 Example 4.5 (`main.tex:862–920`) for `T_2(R)` over an SDT integral domain `R`.
* `IsLocalRing.isSDTRing_upperTriangularSubring_fin_three_zmod_four`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_fin_three_zmod_nine`:
  non-commutative intended-domain witnesses.

## Source mapping

* Section 4, Theorem 4.4 (`main.tex:763–860`):
  `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_two`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_three`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_iff`.
* Section 4, Example 4.5 (`main.tex:862–920`):
  `CommRing.isSDTRing_upperTriangularSubring_two_of_isDomain`.
-/

public section

namespace Papers.arxiv_2501_14632

open _root_.Ring _root_.Matrix _root_.ZMod

/-! ### 1. Corner Reductions and Diagonal Projections on `T_n(R)` -/

section CornerReductions

variable {R : Type*} [Ring R]

private def diagHom {n : ℕ} (i : Fin n) : Matrix.upperTriangularSubring (Fin n) R →+* R where
  toFun M := M.1 i i
  map_one' := Matrix.one_apply_eq i
  map_mul' A B :=
    Matrix.mul_apply_diag_of_isUpperTriangular
      (Matrix.mem_upperTriangularSubring.mp A.2)
      (Matrix.mem_upperTriangularSubring.mp B.2) i
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma mem_deltaSubring_diag_of_mem_deltaSubring {n : ℕ}
    {J : Matrix.upperTriangularSubring (Fin n) R}
    (hJ : J ∈ Ring.deltaSubring (Matrix.upperTriangularSubring (Fin n) R)) (i : Fin n) :
    J.1 i i ∈ Ring.deltaSubring R := by
  rw [Ring.mem_deltaSubring_iff] at hJ ⊢
  intro u hu
  let U : Matrix.upperTriangularSubring (Fin n) R :=
    ⟨Matrix.diagonal (fun _ : Fin n ↦ u),
     Matrix.mem_upperTriangularSubring.mpr (Matrix.blockTriangular_diagonal _)⟩
  have hU : IsUnit U := by
    rw [Matrix.isUnit_upperTriangularSubring_iff]
    intro j
    simpa [U] using hu
  have hJU : IsUnit (J + U) := hJ U hU
  have hdiag := (Matrix.isUnit_upperTriangularSubring_iff.mp hJU) i
  simpa [U] using hdiag

private def upperTwoOfEntries (a v b : R) : Matrix.upperTriangularSubring (Fin 2) R :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then a else if i = 0 ∧ j = 1 then v else if i = 1 ∧ j = 1 then b else 0,
   Matrix.mem_upperTriangularSubring.mpr fun i j hij ↦ by
     fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

private def topLeftTwoIdem (n : ℕ) : Matrix.upperTriangularSubring (Fin n) R :=
  ⟨Matrix.diagonal (fun i : Fin n ↦ if i.1 < 2 then (1 : R) else 0),
   Matrix.mem_upperTriangularSubring.mpr (Matrix.blockTriangular_diagonal _)⟩

private lemma isIdempotentElem_topLeftTwoIdem (n : ℕ) :
    IsIdempotentElem (topLeftTwoIdem (R := R) n) := by
  ext i j
  simp only [topLeftTwoIdem, Subring.coe_mul, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  split_ifs <;> simp_all

private noncomputable def cornerTopLeftTwoEquiv {n : ℕ} (hn : 2 ≤ n) :
    (isIdempotentElem_topLeftTwoIdem (R := R) n).Corner ≃+*
      Matrix.upperTriangularSubring (Fin 2) R where
  toFun x :=
    ⟨Matrix.of fun a b : Fin 2 ↦ x.1.1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩,
     Matrix.mem_upperTriangularSubring.mpr fun a b hab ↦
       (Matrix.mem_upperTriangularSubring.mp x.1.2) (Fin.lt_def.mpr hab)⟩
  invFun M :=
    ⟨⟨Matrix.of fun i j : Fin n ↦
        if hi : i.1 < 2 then if hj : j.1 < 2 then M.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0,
      Matrix.mem_upperTriangularSubring.mpr fun i j hij ↦ by
        simp only [Matrix.of_apply]
        split_ifs with hi hj
        · exact (Matrix.mem_upperTriangularSubring.mp M.2) (Fin.lt_def.mpr hij)
        · rfl
        · rfl⟩,
     by
      rw [Subsemigroup.mem_corner_iff (isIdempotentElem_topLeftTwoIdem (R := R) n)]
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · ext i j
        simp only [topLeftTwoIdem, Subring.coe_mul, Matrix.diagonal_mul, Matrix.of_apply]
        split_ifs <;> simp
      · ext i j
        simp only [topLeftTwoIdem, Subring.coe_mul, Matrix.mul_diagonal, Matrix.of_apply]
        split_ifs <;> simp⟩
  left_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    have hL : (topLeftTwoIdem (R := R) n * x.1).1 i j = x.1.1 i j :=
      congrArg (fun N : Matrix.upperTriangularSubring (Fin n) R ↦ N.1 i j)
        ((Subsemigroup.mem_corner_iff (isIdempotentElem_topLeftTwoIdem (R := R) n)).mp x.2).1
    have hR : (x.1 * topLeftTwoIdem (R := R) n).1 i j = x.1.1 i j :=
      congrArg (fun N : Matrix.upperTriangularSubring (Fin n) R ↦ N.1 i j)
        ((Subsemigroup.mem_corner_iff (isIdempotentElem_topLeftTwoIdem (R := R) n)).mp x.2).2
    simp only [topLeftTwoIdem, Subring.coe_mul, Matrix.diagonal_mul, Matrix.mul_diagonal] at hL hR
    simp only [Matrix.of_apply]
    split_ifs at hL hR ⊢ <;> simp_all
  right_inv M := by
    refine Subtype.ext ?_
    ext a b
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all <;> omega
  map_mul' x y := by
    refine Subtype.ext ?_
    ext a b
    change (x.1.1 * y.1.1) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
      ∑ j : Fin 2, x.1.1 ⟨a.1, by omega⟩ ⟨j.1, by omega⟩ * y.1.1 ⟨j.1, by omega⟩ ⟨b.1, by omega⟩
    rw [Matrix.mul_apply]
    have hR : (x.1 * topLeftTwoIdem (R := R) n).1 = x.1.1 :=
      congrArg Subtype.val
        ((Subsemigroup.mem_corner_iff (isIdempotentElem_topLeftTwoIdem (R := R) n)).mp x.2).2
    let S2 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.1 < 2)
    have hsum :
        (∑ k : Fin n, x.1.1 ⟨a.1, by omega⟩ k * y.1.1 k ⟨b.1, by omega⟩) =
          ∑ k ∈ S2, x.1.1 ⟨a.1, by omega⟩ k * y.1.1 k ⟨b.1, by omega⟩ := by
      rw [← Finset.sum_subset (Finset.subset_univ S2)]
      intro k _ hk
      have hk2 : ¬ k.1 < 2 := fun hlt ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
      have hxk : x.1.1 ⟨a.1, by omega⟩ k = 0 := by
        have h := congrArg (fun N : Matrix (Fin n) (Fin n) R ↦ N ⟨a.1, by omega⟩ k) hR
        simp only [topLeftTwoIdem, Subring.coe_mul, Matrix.mul_diagonal, hk2,
          ↓reduceIte, mul_zero] at h
        exact h.symm
      rw [hxk, zero_mul]
    rw [hsum]
    refine (Finset.sum_bij (fun (k : Fin 2) _ ↦ (⟨k.1, by omega⟩ : Fin n))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  map_add' _ _ := by
    refine Subtype.ext ?_
    ext a b
    rfl

private lemma isSDTRing_upperTriangularSubring_two_of_le {n : ℕ} (hn : 2 ≤ n)
    (h : Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin n) R)) :
    Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin 2) R) :=
  (RingEquiv.isSDTRing_iff (cornerTopLeftTwoEquiv (R := R) hn)).mp
    (IsIdempotentElem.isSDTRing_corner (isIdempotentElem_topLeftTwoIdem (R := R) n))

private lemma isSDTRing_base_of_upperTriangularSubring_two
    (h : Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin 2) R)) :
    Ring.IsSDTRing R where
  isSDTElem a := by
    obtain ⟨E, D, hE, hD, hcomm, ha⟩ :=
      Ring.isSDTElem_iff.mp (h.isSDTElem (upperTwoOfEntries a 0 0))
    refine ⟨E.1 0 0, D.1 0 0, hE.map (diagHom 0),
      mem_deltaSubring_diag_of_mem_deltaSubring hD 0, hcomm.map (diagHom 0), ?_⟩
    have h0 : (upperTwoOfEntries a 0 0).1 0 0 = E.1 0 0 + D.1 0 0 :=
      congrArg (diagHom 0) ha
    simpa [diagHom, upperTwoOfEntries] using h0

end CornerReductions

/-! ### 2. Main Characterization of SDT Triangular Matrix Rings (Theorem 4.4) -/

namespace IsLocalRing

section Sufficiency

variable {R : Type*} [Ring R] [IsLocalRing R]

/-- **Branch `(2.1) ⇒ (1)` of Theorem 4.4 (`main.tex:763–858`)**: if `R` is a bleached local ring
with `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)`, then `Matrix.upperTriangularSubring (Fin n) R`
is an SDT ring for every `n : ℕ`. -/
theorem isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_two [Ring.IsBleached R]
    (hquot : Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)) (n : ℕ) :
    Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin n) R) where
  isSDTElem A := by
    obtain ⟨E, hEidem, hcomm, hsub⟩ :=
      IsLocalRing.exists_commuting_idempotent_sub_mem_jacobson_upperTriangularSubring hquot A
    exact ⟨E, A - E, IsTripotentElem.of_isIdempotentElem hEidem,
      Ring.mem_deltaSubring_of_mem_jacobson hsub,
      Commute.sub_right hcomm.symm (Commute.refl E), (add_sub_cancel E A).symm⟩

/-- **Branch `(2.2) ⇒ (1)` of Theorem 4.4 (`main.tex:763–858`)**: if `R` is a bleached local ring
with `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3)` such that `Ring.leftMulSubRightMul a b` is
surjective whenever `a - 1 ∈ Ring.deltaSubring R` and `b + 1 ∈ Ring.deltaSubring R`, then
`Matrix.upperTriangularSubring (Fin n) R` is an SDT ring for every `n : ℕ`. -/
theorem isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_three [Ring.IsBleached R]
    (hquot : Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3))
    (h1m1 : ∀ ⦃a b : R⦄, a - 1 ∈ Ring.deltaSubring R → b + 1 ∈ Ring.deltaSubring R →
      Function.Surjective (Ring.leftMulSubRightMul a b)) (n : ℕ) :
    Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin n) R) where
  isSDTElem A := by
    classical
    obtain ⟨q3⟩ := hquot
    have h2 : IsUnit (2 : R) := by
      have h2_q : IsUnit (q3 (Ideal.Quotient.mk (Ring.jacobson R) (2 : R))) := by
        have h2mk : q3 (Ideal.Quotient.mk (Ring.jacobson R) (2 : R)) = (2 : ZMod 3) := by
          rw [show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one,
            map_add, map_one]
          decide
        rw [h2mk]
        exact ⟨⟨(2 : ZMod 3), (2 : ZMod 3), by decide, by decide⟩, rfl⟩
      have h2_quot : IsUnit (Ideal.Quotient.mk (Ring.jacobson R) (2 : R)) :=
        (isUnit_map_iff q3 _).mp h2_q
      exact Ring.isUnit_quotient_jacobson_iff.mp h2_quot
    let eDiag : Fin n → R := fun i ↦
      let c := q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i))
      if c = 0 then 0 else if c = 1 then 1 else -1
    have heDiag_eq : ∀ i : Fin n,
        (q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i)) = 0 → eDiag i = 0) ∧
        (q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i)) = 1 → eDiag i = 1) ∧
        (q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i)) = -1 → eDiag i = -1) := fun i ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · change (if q3 _ = 0 then (0 : R) else if q3 _ = 1 then 1 else -1) = 0
        rw [ite_eq_left h]
      · have hne0 : q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i)) ≠ 0 := by rw [h]; decide
        change (if q3 _ = 0 then (0 : R) else if q3 _ = 1 then 1 else -1) = 1
        rw [ite_eq_right hne0, ite_eq_left h]
      · have hne0 : q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i)) ≠ 0 := by rw [h]; decide
        have hne1 : q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i)) ≠ 1 := by rw [h]; decide
        change (if q3 _ = 0 then (0 : R) else if q3 _ = 1 then 1 else -1) = -1
        rw [ite_eq_right hne0, ite_eq_right hne1]
    have heDiag_cases : ∀ i : Fin n, eDiag i = 0 ∨ eDiag i = 1 ∨ eDiag i = -1 := fun i ↦ by
      have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 := by decide
      rcases hcases (q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i))) with h | h | h
      · exact Or.inl ((heDiag_eq i).1 h)
      · exact Or.inr (Or.inl ((heDiag_eq i).2.1 h))
      · exact Or.inr (Or.inr ((heDiag_eq i).2.2 h))
    have he_tri : ∀ i : Fin n, IsTripotentElem (eDiag i) := fun i ↦ by
      rcases heDiag_cases i with h0 | h1 | hm1
      · rw [h0]; exact IsTripotentElem.zero
      · rw [h1]; exact IsTripotentElem.one
      · rw [hm1]; exact IsTripotentElem.one.neg
    have hdiag_sub : ∀ i : Fin n, A.1 i i - eDiag i ∈ Ring.jacobson R := fun i ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply q3.injective
      rw [map_zero]
      have hmap_sub :
          q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i - eDiag i)) =
            q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i)) -
              q3 (Ideal.Quotient.mk (Ring.jacobson R) (eDiag i)) := by
        rw [map_sub, map_sub]
      rw [hmap_sub, sub_eq_zero]
      have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 := by decide
      rcases hcases (q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i))) with hc | hc | hc
      · rw [(heDiag_eq i).1 hc, hc, map_zero, map_zero]
      · rw [(heDiag_eq i).2.1 hc, hc, map_one, map_one]
      · rw [(heDiag_eq i).2.2 hc, hc, map_neg, map_one, map_neg, map_one]
    have hsurj : ∀ i j : Fin n, i < j →
        ¬ Function.Surjective (Ring.leftMulSubRightMul (A.1 i i) (A.1 j j)) →
          eDiag i = eDiag j := by
      intro i j _ hnsurj
      by_contra hne
      have hi_mem : A.1 i i ∈ Ring.jacobson R ↔ eDiag i = 0 := by
        constructor
        · intro hi
          have h0 : q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 i i)) = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero]
          exact (heDiag_eq i).1 h0
        · intro hi0
          have hsub := hdiag_sub i
          rwa [hi0, sub_zero] at hsub
      have hj_mem : A.1 j j ∈ Ring.jacobson R ↔ eDiag j = 0 := by
        constructor
        · intro hj
          have h0 : q3 (Ideal.Quotient.mk (Ring.jacobson R) (A.1 j j)) = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero]
          exact (heDiag_eq j).1 h0
        · intro hj0
          have hsub := hdiag_sub j
          rwa [hj0, sub_zero] at hsub
      by_cases hi0 : eDiag i = 0
      · have hj0 : eDiag j ≠ 0 := fun h ↦ hne (hi0.trans h.symm)
        have huj : IsUnit (A.1 j j) :=
          not_not.mp (mt TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr (mt hj_mem.mp hj0))
        exact hnsurj (Ring.IsBleached.surjective_leftMulSubRightMul huj (hi_mem.mpr hi0)).2
      · by_cases hj0 : eDiag j = 0
        · have hui : IsUnit (A.1 i i) :=
            not_not.mp (mt TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr (mt hi_mem.mp hi0))
          exact hnsurj (Ring.IsBleached.surjective_leftMulSubRightMul hui (hj_mem.mpr hj0)).1
        · have hi_cases : eDiag i = 1 ∨ eDiag i = -1 :=
            (heDiag_cases i).resolve_left hi0
          have hj_cases : eDiag j = 1 ∨ eDiag j = -1 :=
            (heDiag_cases j).resolve_left hj0
          rcases hi_cases with hi1 | him1 <;> rcases hj_cases with hj1 | hjm1
          · exact hne (hi1.trans hj1.symm)
          · have ha1 : A.1 i i - 1 ∈ Ring.deltaSubring R :=
              Ring.mem_deltaSubring_of_mem_jacobson (hi1 ▸ hdiag_sub i)
            have hb1 : A.1 j j + 1 ∈ Ring.deltaSubring R := by
              have h := hdiag_sub j
              rw [hjm1, sub_neg_eq_add] at h
              exact Ring.mem_deltaSubring_of_mem_jacobson h
            exact hnsurj (h1m1 ha1 hb1)
          · have ha1 : -A.1 i i - 1 ∈ Ring.deltaSubring R := by
              have h := (Ring.jacobson R).neg_mem (hdiag_sub i)
              rw [him1, sub_neg_eq_add, neg_add'] at h
              exact Ring.mem_deltaSubring_of_mem_jacobson h
            have hb1 : -A.1 j j + 1 ∈ Ring.deltaSubring R := by
              have h := (Ring.jacobson R).neg_mem (hdiag_sub j)
              rw [hj1, neg_sub, sub_eq_add_neg, add_comm] at h
              exact Ring.mem_deltaSubring_of_mem_jacobson h
            apply hnsurj
            intro v
            obtain ⟨x, hx⟩ := h1m1 ha1 hb1 (-v)
            refine ⟨x, ?_⟩
            simp only [Ring.leftMulSubRightMul_apply, neg_mul, mul_neg, sub_neg_eq_add] at hx
            have hneg := congrArg Neg.neg hx
            simp only [Ring.leftMulSubRightMul_apply, neg_add_rev, neg_neg] at hneg ⊢
            rw [add_comm, ← sub_eq_add_neg] at hneg
            exact hneg
          · exact hne (him1.trans hjm1.symm)
    obtain ⟨E, hEtri, hcomm, hEdiag⟩ :=
      Matrix.upperTriangularSubring.exists_tripotent_commute_of_diag h2 A eDiag he_tri hsurj
    refine ⟨E, A - E, hEtri, Ring.mem_deltaSubring_of_mem_jacobson ?_,
      Commute.sub_right hcomm.symm (Commute.refl E), (add_sub_cancel E A).symm⟩
    rw [Matrix.mem_jacobson_upperTriangularSubring_iff]
    intro i
    change A.1 i i - E.1 i i ∈ Ring.jacobson R
    rw [hEdiag i]
    exact hdiag_sub i

end Sufficiency

section NecessityAndMainTheorem

variable {R : Type*} [Ring R] [IsLocalRing R]

omit [IsLocalRing R] in
private lemma commute_upperTwo_offDiag {a v b : R} {g j : Matrix.upperTriangularSubring (Fin 2) R}
    (hcomm : Commute g j) (hr : upperTwoOfEntries a v b = g + j) :
    a * g.1 0 1 - g.1 0 1 * b = g.1 0 0 * v - v * g.1 1 1 := by
  have ha_eq : a = g.1 0 0 + j.1 0 0 := by
    have h : (upperTwoOfEntries a v b).1 0 0 = g.1 0 0 + j.1 0 0 := congrArg (diagHom 0) hr
    simpa [upperTwoOfEntries] using h
  have hb_eq : b = g.1 1 1 + j.1 1 1 := by
    have h : (upperTwoOfEntries a v b).1 1 1 = g.1 1 1 + j.1 1 1 := congrArg (diagHom 1) hr
    simpa [upperTwoOfEntries] using h
  have hv_eq : v = g.1 0 1 + j.1 0 1 := by
    have h := congrArg (fun M : Matrix.upperTriangularSubring (Fin 2) R ↦ M.1 0 1) hr
    simpa [upperTwoOfEntries] using h
  have hcomm01 := congrArg (fun M : Matrix.upperTriangularSubring (Fin 2) R ↦ M.1 0 1) hcomm.eq
  simp only [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hcomm01
  have hj00 : j.1 0 0 = a - g.1 0 0 := eq_sub_of_add_eq' ha_eq.symm
  have hj11 : j.1 1 1 = b - g.1 1 1 := eq_sub_of_add_eq' hb_eq.symm
  have hj01 : j.1 0 1 = v - g.1 0 1 := eq_sub_of_add_eq' hv_eq.symm
  rw [hj00, hj11, hj01] at hcomm01
  calc a * g.1 0 1 - g.1 0 1 * b
      = (g.1 0 0 * v - v * g.1 1 1) +
          ((a - g.1 0 0) * g.1 0 1 + (v - g.1 0 1) * g.1 1 1 -
            (g.1 0 0 * (v - g.1 0 1) + g.1 0 1 * (b - g.1 1 1))) := by noncomm_ring
    _ = g.1 0 0 * v - v * g.1 1 1 := by rw [← hcomm01, sub_self, add_zero]

private lemma isBleached_of_isSDIRing_upperTwo
    (h2 : Ring.IsSDIRing (Matrix.upperTriangularSubring (Fin 2) R)) :
    Ring.IsBleached R where
  surjective_leftMulSubRightMul {a b} ha hb := by
    have hdelta_eq : Ring.deltaSubring R = (Ring.jacobson R).toNonUnitalSubring :=
      Ring.deltaSubring_eq_jacobson_of_isLocalRing
    constructor
    · intro v
      obtain ⟨g, j, hg, hj, hcomm, hr⟩ :=
        Ring.isSDIElem_iff.mp (h2.isSDIElem (upperTwoOfEntries a v b))
      have hj0 : j.1 0 0 ∈ Ring.jacobson R := by
        have h := mem_deltaSubring_diag_of_mem_deltaSubring hj 0
        rwa [hdelta_eq] at h
      have hj1 : j.1 1 1 ∈ Ring.jacobson R := by
        have h := mem_deltaSubring_diag_of_mem_deltaSubring hj 1
        rwa [hdelta_eq] at h
      have ha_eq : a = g.1 0 0 + j.1 0 0 := by
        have h : (upperTwoOfEntries a v b).1 0 0 = g.1 0 0 + j.1 0 0 :=
          congrArg (diagHom 0) hr
        simpa [upperTwoOfEntries] using h
      have hb_eq : b = g.1 1 1 + j.1 1 1 := by
        have h : (upperTwoOfEntries a v b).1 1 1 = g.1 1 1 + j.1 1 1 :=
          congrArg (diagHom 1) hr
        simpa [upperTwoOfEntries] using h
      have hg0_unit : IsUnit (g.1 0 0) := by
        have heq : g.1 0 0 = (-j.1 0 0) + a := by rw [ha_eq]; abel
        exact heq ▸ Ring.isUnit_add_of_mem_deltaSubring
          (Ring.mem_deltaSubring_of_mem_jacobson ((Ring.jacobson R).neg_mem hj0)) ha
      have hg0_one : g.1 0 0 = 1 :=
        (IsIdempotentElem.iff_eq_one_of_isUnit hg0_unit).mp (hg.map (diagHom 0))
      have hg1_jac : g.1 1 1 ∈ Ring.jacobson R := by
        have heq : g.1 1 1 = b - j.1 1 1 := by rw [hb_eq]; abel
        exact heq ▸ (Ring.jacobson R).sub_mem hb hj1
      have hg1_zero : g.1 1 1 = 0 :=
        (hg.map (diagHom 1)).eq_zero_of_mem_deltaSubring
          (Ring.mem_deltaSubring_of_mem_jacobson hg1_jac)
      have hcomm01 := commute_upperTwo_offDiag hcomm hr
      rw [hg0_one, hg1_zero, one_mul, mul_zero, sub_zero] at hcomm01
      exact ⟨g.1 0 1, by rw [Ring.leftMulSubRightMul_apply, hcomm01]⟩
    · intro v
      obtain ⟨g, j, hg, hj, hcomm, hr⟩ :=
        Ring.isSDIElem_iff.mp (h2.isSDIElem (upperTwoOfEntries b v a))
      have hj0 : j.1 0 0 ∈ Ring.jacobson R := by
        have h := mem_deltaSubring_diag_of_mem_deltaSubring hj 0
        rwa [hdelta_eq] at h
      have hj1 : j.1 1 1 ∈ Ring.jacobson R := by
        have h := mem_deltaSubring_diag_of_mem_deltaSubring hj 1
        rwa [hdelta_eq] at h
      have hb_eq : b = g.1 0 0 + j.1 0 0 := by
        have h : (upperTwoOfEntries b v a).1 0 0 = g.1 0 0 + j.1 0 0 :=
          congrArg (diagHom 0) hr
        simpa [upperTwoOfEntries] using h
      have ha_eq : a = g.1 1 1 + j.1 1 1 := by
        have h : (upperTwoOfEntries b v a).1 1 1 = g.1 1 1 + j.1 1 1 :=
          congrArg (diagHom 1) hr
        simpa [upperTwoOfEntries] using h
      have hg0_jac : g.1 0 0 ∈ Ring.jacobson R := by
        have heq : g.1 0 0 = b - j.1 0 0 := by rw [hb_eq]; abel
        exact heq ▸ (Ring.jacobson R).sub_mem hb hj0
      have hg0_zero : g.1 0 0 = 0 :=
        (hg.map (diagHom 0)).eq_zero_of_mem_deltaSubring
          (Ring.mem_deltaSubring_of_mem_jacobson hg0_jac)
      have hg1_unit : IsUnit (g.1 1 1) := by
        have heq : g.1 1 1 = (-j.1 1 1) + a := by rw [ha_eq]; abel
        exact heq ▸ Ring.isUnit_add_of_mem_deltaSubring
          (Ring.mem_deltaSubring_of_mem_jacobson ((Ring.jacobson R).neg_mem hj1)) ha
      have hg1_one : g.1 1 1 = 1 :=
        (IsIdempotentElem.iff_eq_one_of_isUnit hg1_unit).mp (hg.map (diagHom 1))
      have hcomm01 := commute_upperTwo_offDiag hcomm hr
      rw [hg0_zero, hg1_one, zero_mul, mul_one, zero_sub] at hcomm01
      refine ⟨-g.1 0 1, ?_⟩
      rw [Ring.leftMulSubRightMul_apply, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub,
        ← neg_sub, hcomm01, neg_neg]

private lemma unique_tripotent_of_isSDTRep_of_isUnit_two (h2 : IsUnit (2 : R))
    {e d f b : R} (he : IsTripotentElem e) (hd : d ∈ Ring.deltaSubring R)
    (hf : IsTripotentElem f) (hb : b ∈ Ring.deltaSubring R) (heq : e + d = f + b) :
    e = f := by
  have h1_notMem : (1 : R) ∉ Ring.jacobson R := fun h1 ↦
    Ring.one_notMem_deltaSubring (Ring.mem_deltaSubring_of_mem_jacobson h1)
  have h2_notMem : (2 : R) ∉ Ring.jacobson R :=
    TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.not.mpr (not_not.mpr h2)
  have hsub_mem : e - f ∈ Ring.jacobson R := by
    have hdelta_eq : Ring.deltaSubring R = (Ring.jacobson R).toNonUnitalSubring :=
      Ring.deltaSubring_eq_jacobson_of_isLocalRing
    have hdiff : e - f = b - d := sub_eq_iff_eq_add.mpr
      (eq_sub_iff_add_eq.mpr heq |> fun h ↦ by rw [h]; abel)
    have hmem : e - f ∈ Ring.deltaSubring R :=
      hdiff ▸ (Ring.deltaSubring R).sub_mem hb hd
    rwa [hdelta_eq] at hmem
  rcases eq_zero_or_one_or_neg_one_of_isTripotentElem h2 he with rfl | rfl | rfl <;>
    rcases eq_zero_or_one_or_neg_one_of_isTripotentElem h2 hf with rfl | rfl | rfl
  · rfl
  · exfalso
    rw [zero_sub] at hsub_mem
    exact h1_notMem (by simpa using (Ring.jacobson R).neg_mem hsub_mem)
  · exfalso
    rw [sub_neg_eq_add, zero_add] at hsub_mem
    exact h1_notMem hsub_mem
  · exfalso
    rw [sub_zero] at hsub_mem
    exact h1_notMem hsub_mem
  · rfl
  · exfalso
    rw [sub_neg_eq_add, one_add_one_eq_two] at hsub_mem
    exact h2_notMem hsub_mem
  · exfalso
    rw [sub_zero] at hsub_mem
    exact h1_notMem (by simpa using (Ring.jacobson R).neg_mem hsub_mem)
  · exfalso
    have h2mem : (2 : R) ∈ Ring.jacobson R := by
      have hneg := (Ring.jacobson R).neg_mem hsub_mem
      have heq2 : -((-1 : R) - 1) = 2 := by
        rw [neg_sub, sub_neg_eq_add, one_add_one_eq_two]
      rwa [heq2] at hneg
    exact h2_notMem h2mem
  · rfl

private lemma bleached_and_surj_of_isSDTRing_upperTwo_of_isUnit_two (h2 : IsUnit (2 : R))
    (hT2 : Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin 2) R)) :
    Ring.IsBleached R ∧
      ∀ ⦃a b : R⦄, a - 1 ∈ Ring.deltaSubring R → b + 1 ∈ Ring.deltaSubring R →
        Function.Surjective (Ring.leftMulSubRightMul a b) := by
  have hdelta_eq : Ring.deltaSubring R = (Ring.jacobson R).toNonUnitalSubring :=
    Ring.deltaSubring_eq_jacobson_of_isLocalRing
  refine ⟨⟨fun {a b} ha hb ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩, fun {a b} ha1 hb1 v ↦ ?_⟩
  · -- Surjectivity of l_a - r_b for a ∈ U(R), b ∈ J(R)
    obtain ⟨g, j, hg, hj, hcomm, hr⟩ :=
      Ring.isSDTElem_iff.mp (hT2.isSDTElem (upperTwoOfEntries a v b))
    have hj0 : j.1 0 0 ∈ Ring.jacobson R := by
      have h := mem_deltaSubring_diag_of_mem_deltaSubring hj 0
      rwa [hdelta_eq] at h
    have hj1 : j.1 1 1 ∈ Ring.jacobson R := by
      have h := mem_deltaSubring_diag_of_mem_deltaSubring hj 1
      rwa [hdelta_eq] at h
    have ha_eq : a = g.1 0 0 + j.1 0 0 := by
      have h : (upperTwoOfEntries a v b).1 0 0 = g.1 0 0 + j.1 0 0 :=
        congrArg (diagHom 0) hr
      simpa [upperTwoOfEntries] using h
    have hb_eq : b = g.1 1 1 + j.1 1 1 := by
      have h : (upperTwoOfEntries a v b).1 1 1 = g.1 1 1 + j.1 1 1 :=
        congrArg (diagHom 1) hr
      simpa [upperTwoOfEntries] using h
    have hg1_jac : g.1 1 1 ∈ Ring.jacobson R := by
      have heq : g.1 1 1 = b - j.1 1 1 := by rw [hb_eq]; abel
      exact heq ▸ (Ring.jacobson R).sub_mem hb hj1
    have hg1_zero : g.1 1 1 = 0 := by
      rcases eq_zero_or_one_or_neg_one_of_isTripotentElem h2 (hg.map (diagHom 1)) with h0 | h1 | hm1
      · exact h0
      · exfalso
        change g.1 1 1 = 1 at h1
        rw [h1] at hg1_jac
        exact Ring.one_notMem_deltaSubring (Ring.mem_deltaSubring_of_mem_jacobson hg1_jac)
      · exfalso
        change g.1 1 1 = -1 at hm1
        rw [hm1] at hg1_jac
        have h1mem : (1 : R) ∈ Ring.jacobson R :=
          neg_neg (1 : R) ▸ (Ring.jacobson R).neg_mem hg1_jac
        exact Ring.one_notMem_deltaSubring (Ring.mem_deltaSubring_of_mem_jacobson h1mem)
    have hg0_unit : IsUnit (g.1 0 0) := by
      have heq : g.1 0 0 = (-j.1 0 0) + a := by rw [ha_eq]; abel
      exact heq ▸ Ring.isUnit_add_of_mem_deltaSubring
        (Ring.mem_deltaSubring_of_mem_jacobson ((Ring.jacobson R).neg_mem hj0)) ha
    have hcomm01 := commute_upperTwo_offDiag hcomm hr
    rw [hg1_zero, mul_zero, sub_zero] at hcomm01
    rcases eq_zero_or_one_or_neg_one_of_isTripotentElem h2 (hg.map (diagHom 0)) with h0 | h1 | hm1
    · exfalso
      change g.1 0 0 = 0 at h0
      rw [h0] at hg0_unit
      exact not_isUnit_zero hg0_unit
    · change g.1 0 0 = 1 at h1
      rw [h1, one_mul] at hcomm01
      exact ⟨g.1 0 1, by rw [Ring.leftMulSubRightMul_apply, hcomm01]⟩
    · change g.1 0 0 = -1 at hm1
      rw [hm1, neg_one_mul] at hcomm01
      refine ⟨-g.1 0 1, ?_⟩
      rw [Ring.leftMulSubRightMul_apply, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub,
        ← neg_sub, hcomm01, neg_neg]
  · -- Surjectivity of l_b - r_a for a ∈ U(R), b ∈ J(R)
    obtain ⟨g, j, hg, hj, hcomm, hr⟩ :=
      Ring.isSDTElem_iff.mp (hT2.isSDTElem (upperTwoOfEntries b v a))
    have hj0 : j.1 0 0 ∈ Ring.jacobson R := by
      have h := mem_deltaSubring_diag_of_mem_deltaSubring hj 0
      rwa [hdelta_eq] at h
    have hj1 : j.1 1 1 ∈ Ring.jacobson R := by
      have h := mem_deltaSubring_diag_of_mem_deltaSubring hj 1
      rwa [hdelta_eq] at h
    have hb_eq : b = g.1 0 0 + j.1 0 0 := by
      have h : (upperTwoOfEntries b v a).1 0 0 = g.1 0 0 + j.1 0 0 :=
        congrArg (diagHom 0) hr
      simpa [upperTwoOfEntries] using h
    have ha_eq : a = g.1 1 1 + j.1 1 1 := by
      have h : (upperTwoOfEntries b v a).1 1 1 = g.1 1 1 + j.1 1 1 :=
        congrArg (diagHom 1) hr
      simpa [upperTwoOfEntries] using h
    have hg0_jac : g.1 0 0 ∈ Ring.jacobson R := by
      have heq : g.1 0 0 = b - j.1 0 0 := by rw [hb_eq]; abel
      exact heq ▸ (Ring.jacobson R).sub_mem hb hj0
    have hg0_zero : g.1 0 0 = 0 := by
      rcases eq_zero_or_one_or_neg_one_of_isTripotentElem h2 (hg.map (diagHom 0)) with h0 | h1 | hm1
      · exact h0
      · exfalso
        change g.1 0 0 = 1 at h1
        rw [h1] at hg0_jac
        exact Ring.one_notMem_deltaSubring (Ring.mem_deltaSubring_of_mem_jacobson hg0_jac)
      · exfalso
        change g.1 0 0 = -1 at hm1
        rw [hm1] at hg0_jac
        have h1mem : (1 : R) ∈ Ring.jacobson R :=
          neg_neg (1 : R) ▸ (Ring.jacobson R).neg_mem hg0_jac
        exact Ring.one_notMem_deltaSubring (Ring.mem_deltaSubring_of_mem_jacobson h1mem)
    have hg1_unit : IsUnit (g.1 1 1) := by
      have heq : g.1 1 1 = (-j.1 1 1) + a := by rw [ha_eq]; abel
      exact heq ▸ Ring.isUnit_add_of_mem_deltaSubring
        (Ring.mem_deltaSubring_of_mem_jacobson ((Ring.jacobson R).neg_mem hj1)) ha
    have hcomm01 := commute_upperTwo_offDiag hcomm hr
    rw [hg0_zero, zero_mul, zero_sub] at hcomm01
    rcases eq_zero_or_one_or_neg_one_of_isTripotentElem h2 (hg.map (diagHom 1)) with h0 | h1 | hm1
    · exfalso
      change g.1 1 1 = 0 at h0
      rw [h0] at hg1_unit
      exact not_isUnit_zero hg1_unit
    · change g.1 1 1 = 1 at h1
      rw [h1, mul_one] at hcomm01
      refine ⟨-g.1 0 1, ?_⟩
      rw [Ring.leftMulSubRightMul_apply, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub,
        ← neg_sub, hcomm01, neg_neg]
    · change g.1 1 1 = -1 at hm1
      rw [hm1, mul_neg_one, neg_neg] at hcomm01
      exact ⟨g.1 0 1, by rw [Ring.leftMulSubRightMul_apply, hcomm01]⟩
  · -- Surjectivity of l_a - r_b when a - 1 ∈ Δ(R) and b + 1 ∈ Δ(R)
    obtain ⟨u2, hu2⟩ := h2
    obtain ⟨g, j, hg, hj, hcomm, hr⟩ :=
      Ring.isSDTElem_iff.mp (hT2.isSDTElem (upperTwoOfEntries a v b))
    have ha_eq : a = g.1 0 0 + j.1 0 0 := by
      have h : (upperTwoOfEntries a v b).1 0 0 = g.1 0 0 + j.1 0 0 :=
        congrArg (diagHom 0) hr
      simpa [upperTwoOfEntries] using h
    have hb_eq : b = g.1 1 1 + j.1 1 1 := by
      have h : (upperTwoOfEntries a v b).1 1 1 = g.1 1 1 + j.1 1 1 :=
        congrArg (diagHom 1) hr
      simpa [upperTwoOfEntries] using h
    have hg0_one : g.1 0 0 = 1 :=
      unique_tripotent_of_isSDTRep_of_isUnit_two ⟨u2, hu2⟩ (hg.map (diagHom 0))
        (mem_deltaSubring_diag_of_mem_deltaSubring hj 0) IsTripotentElem.one ha1
        (ha_eq.symm.trans (add_sub_cancel 1 a).symm)
    have hg1_neg_one : g.1 1 1 = -1 :=
      unique_tripotent_of_isSDTRep_of_isUnit_two ⟨u2, hu2⟩ (hg.map (diagHom 1))
        (mem_deltaSubring_diag_of_mem_deltaSubring hj 1) IsTripotentElem.one.neg hb1
        (hb_eq.symm.trans (by abel))
    have hcomm01 := commute_upperTwo_offDiag hcomm hr
    rw [hg0_one, hg1_neg_one, one_mul, mul_neg_one, sub_neg_eq_add, ← two_mul] at hcomm01
    have hu2_inv_comm : Commute (↑u2⁻¹ : R) a := by
      have h2comm : (u2 : R) * a = a * (u2 : R) := by
        rw [hu2]
        exact (Commute.ofNat_left 2 a).eq
      calc (↑u2⁻¹ : R) * a = ↑u2⁻¹ * (a * ((u2 : R) * ↑u2⁻¹)) := by rw [u2.mul_inv, mul_one]
        _ = (↑u2⁻¹ * (a * (u2 : R))) * ↑u2⁻¹ := by simp only [mul_assoc]
        _ = (↑u2⁻¹ * ((u2 : R) * a)) * ↑u2⁻¹ := by rw [← h2comm]
        _ = a * ↑u2⁻¹ := by simp only [← mul_assoc, u2.inv_mul, one_mul]
    refine ⟨↑u2⁻¹ * g.1 0 1, ?_⟩
    rw [Ring.leftMulSubRightMul_apply]
    calc a * ((↑u2⁻¹ : R) * g.1 0 1) - ((↑u2⁻¹ : R) * g.1 0 1) * b
        = (a * ↑u2⁻¹) * g.1 0 1 - ↑u2⁻¹ * (g.1 0 1 * b) := by simp only [mul_assoc]
      _ = (↑u2⁻¹ * a) * g.1 0 1 - ↑u2⁻¹ * (g.1 0 1 * b) := by rw [hu2_inv_comm.eq]
      _ = ↑u2⁻¹ * (a * g.1 0 1 - g.1 0 1 * b) := by simp only [mul_assoc, mul_sub]
      _ = ↑u2⁻¹ * ((u2 : R) * v) := by rw [hcomm01, hu2]
      _ = v := by rw [← mul_assoc, u2.inv_mul, one_mul]

/-- **Main Characterization of SDT Triangular Matrix Rings** (Theorem 4.4, `main.tex:763–858`,
`n > 2`): for a local ring `R` and `n > 2`, `Matrix.upperTriangularSubring (Fin n) R` is an SDT
ring if and only if either:
- `(2.1)` `R` is bleached and `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)`, or
- `(2.2)` `R` is bleached, `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3)`, and for all `a, b : R`
  with `a - 1 ∈ Ring.deltaSubring R` and `b + 1 ∈ Ring.deltaSubring R`,
  `Ring.leftMulSubRightMul a b` is surjective. -/
theorem isSDTRing_upperTriangularSubring_iff {n : ℕ} (hn : 2 < n) :
    Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin n) R) ↔
      (Ring.IsBleached R ∧ Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)) ∨
      (Ring.IsBleached R ∧ Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3) ∧
        ∀ ⦃a b : R⦄, a - 1 ∈ Ring.deltaSubring R → b + 1 ∈ Ring.deltaSubring R →
          Function.Surjective (Ring.leftMulSubRightMul a b)) := by
  refine ⟨fun hTn ↦ ?_, ?_⟩
  · have hT2 : Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin 2) R) :=
      isSDTRing_upperTriangularSubring_two_of_le (le_of_lt hn) hTn
    have hR : Ring.IsSDTRing R := isSDTRing_base_of_upperTriangularSubring_two hT2
    by_cases h2u : IsUnit (2 : R)
    · right
      obtain ⟨hbl, h1m1⟩ := bleached_and_surj_of_isSDTRing_upperTwo_of_isUnit_two h2u hT2
      exact ⟨hbl, ⟨Ring.IsSDTRing.quotientJacobsonEquivZModThree h2u⟩, h1m1⟩
    · left
      have h2jac : (2 : R) ∈ Ring.jacobson R :=
        TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr h2u
      have h2jac_T2 :
          (2 : Matrix.upperTriangularSubring (Fin 2) R) ∈
            Ring.jacobson (Matrix.upperTriangularSubring (Fin 2) R) := by
        rw [Matrix.mem_jacobson_upperTriangularSubring_iff]
        intro i
        change ((2 : Matrix (Fin 2) (Fin 2) R) i i) ∈ Ring.jacobson R
        rw [Matrix.ofNat_apply]
        simpa using h2jac
      have h3u_T2 : IsUnit (3 : Matrix.upperTriangularSubring (Fin 2) R) :=
        Ring.IsSDTRing.isUnit_three_iff_two_mem_jacobson.mpr h2jac_T2
      have hSDI_T2 : Ring.IsSDIRing (Matrix.upperTriangularSubring (Fin 2) R) :=
        Ring.IsSDTRing.isSDIRing_of_isUnit_three h3u_T2
      exact ⟨isBleached_of_isSDIRing_upperTwo hSDI_T2,
        ⟨Ring.IsSDTRing.quotientJacobsonEquivZModTwo h2jac⟩⟩
  · rintro (⟨_, hq2⟩ | ⟨_, hq3, h1m1⟩)
    · exact isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_two hq2 n
    · exact isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_three hq3 h1m1 n

end NecessityAndMainTheorem

end IsLocalRing

/-! ### 3. `2 × 2` Triangular Matrices Over SDT Integral Domains (`Example`, l. 862–920) -/

namespace CommRing

/-- For any integral domain `R` that is an SDT ring, `Matrix.upperTriangularSubring (Fin 2) R` is
an SDT ring. -/
theorem isSDTRing_upperTriangularSubring_two_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    [Ring.IsSDTRing R] :
    Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin 2) R) := by
  let _ : IsLocalRing R := Ring.IsSDTRing.isLocalRing_of_isDomain (R := R)
  have _ : Ring.IsBleached R := CommRing.toIsBleached R
  rcases Ring.IsSDTRing.quotient_jacobson_equiv_zmod_two_or_three R with
    ⟨_, hq2⟩ | ⟨h2_unit, _, hq3⟩
  · exact IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_two hq2 2
  · refine IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_three hq3 ?_ 2
    intro a b ha1 hb1 v
    have hdelta_eq : Ring.deltaSubring R = (Ring.jacobson R).toNonUnitalSubring :=
      Ring.deltaSubring_eq_jacobson_of_isLocalRing
    have ha1_jac : a - 1 ∈ Ring.jacobson R := by rwa [hdelta_eq] at ha1
    have hb1_jac : b + 1 ∈ Ring.jacobson R := by rwa [hdelta_eq] at hb1
    have hab_sub : (a - b) - 2 ∈ Ring.jacobson R := by
      have heq : (a - b) - 2 = (a - 1) - (b + 1) := by ring
      exact heq ▸ (Ring.jacobson R).sub_mem ha1_jac hb1_jac
    have hab_unit : IsUnit (a - b) := by
      have heq : a - b = ((a - b) - 2) + 2 := (sub_add_cancel (a - b) 2).symm
      exact heq ▸ Ring.isUnit_add_of_mem_deltaSubring
        (Ring.mem_deltaSubring_of_mem_jacobson hab_sub) h2_unit
    obtain ⟨u, hu⟩ := hab_unit
    refine ⟨↑u⁻¹ * v, ?_⟩
    rw [Ring.leftMulSubRightMul_apply, mul_comm (↑u⁻¹ * v) b, ← sub_mul, ← hu,
      ← mul_assoc, u.mul_inv, one_mul]

end CommRing

/-! ### 4. Concrete Intended-Domain Witnesses -/

namespace IsLocalRing

private lemma ker_castHom_zmod_four :
    RingHom.ker (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = Ring.jacobson (ZMod 4) := by
  ext x
  rw [RingHom.mem_ker, Ring.jacobson_zmod_four, Ideal.mem_span_singleton']
  revert x
  decide

/-- Concrete intended-domain witness for branch `(2.1)` of Theorem 4.4 (`main.tex:763–858`):
`Matrix.upperTriangularSubring (Fin 3) (ZMod 4)` is an SDT ring. -/
theorem isSDTRing_upperTriangularSubring_fin_three_zmod_four :
    Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin 3) (ZMod 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  let _ : Ring.IsBleached (ZMod 4) := ZMod.isBleached_four
  have hquot : Nonempty ((ZMod 4 ⧸ Ring.jacobson (ZMod 4)) ≃+* ZMod 2) :=
    ⟨(Ideal.quotEquivOfEq ker_castHom_zmod_four.symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective (by decide : 2 ∣ 4)))⟩
  exact isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_two hquot 3

private lemma three_mem_jacobson_nine : (3 : ZMod 9) ∈ Ring.jacobson (ZMod 9) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : IsLocalRing (ZMod 9) := inferInstanceAs (IsLocalRing (ZMod (3 ^ 2)))
  rw [TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit]
  decide

private lemma castHom_nine_three_eq_zero_of_mem_jacobson {x : ZMod 9}
    (hx : x ∈ Ring.jacobson (ZMod 9)) :
    ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) x = 0 := by
  have hnt : Nontrivial (ZMod 9) := ⟨⟨0, 1, by decide⟩⟩
  have hnu : ¬ IsUnit x :=
    Ring.not_isUnit_of_mem_deltaSubring (Ring.mem_deltaSubring_of_mem_jacobson hx)
  have hdec : ∀ y : ZMod 9, ¬ IsUnit y → ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) y = 0 := by
    decide
  exact hdec x hnu

private lemma mem_jacobson_nine_of_val_cast_sub (x : ZMod 9) :
    (((ZMod.cast x : ZMod 3).val : ℕ) : ZMod 9) - x ∈ Ring.jacobson (ZMod 9) := by
  have h6 : (6 : ZMod 9) ∈ Ring.jacobson (ZMod 9) := by
    rw [show (6 : ZMod 9) = 3 + 3 by decide]
    exact (Ring.jacobson (ZMod 9)).add_mem three_mem_jacobson_nine three_mem_jacobson_nine
  have hcases : ∀ y : ZMod 9,
      (((ZMod.cast y : ZMod 3).val : ℕ) : ZMod 9) - y = 0 ∨
      (((ZMod.cast y : ZMod 3).val : ℕ) : ZMod 9) - y = 3 ∨
      (((ZMod.cast y : ZMod 3).val : ℕ) : ZMod 9) - y = 6 := by decide
  rcases hcases x with h0 | h3 | h6'
  · rw [h0]; exact (Ring.jacobson (ZMod 9)).zero_mem
  · rw [h3]; exact three_mem_jacobson_nine
  · rw [h6']; exact h6

/-- Concrete intended-domain witness for branch `(2.2)` of Theorem 4.4 (`main.tex:763–858`):
`Matrix.upperTriangularSubring (Fin 3) (ZMod 9)` is an SDT ring. -/
theorem isSDTRing_upperTriangularSubring_fin_three_zmod_nine :
    Ring.IsSDTRing (Matrix.upperTriangularSubring (Fin 3) (ZMod 9)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : IsLocalRing (ZMod 9) := inferInstanceAs (IsLocalRing (ZMod (3 ^ 2)))
  let _ : Ring.IsBleached (ZMod 9) := CommRing.toIsBleached (ZMod 9)
  let q93 : (ZMod 9 ⧸ Ring.jacobson (ZMod 9)) ≃+* ZMod 3 :=
    { Ideal.Quotient.lift (Ring.jacobson (ZMod 9))
        (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
        fun _ hx ↦ castHom_nine_three_eq_zero_of_mem_jacobson hx with
      invFun := fun z ↦ Ideal.Quotient.mk (Ring.jacobson (ZMod 9)) (z.val : ZMod 9)
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact Ideal.Quotient.eq.mpr (mem_jacobson_nine_of_val_cast_sub x)
      right_inv := fun z ↦ by
        change ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (z.val : ZMod 9) = z
        rw [map_natCast, ZMod.natCast_zmod_val] }
  refine isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_three ⟨q93⟩ ?_ 3
  intro a b ha1 hb1 v
  have hdelta_eq : Ring.deltaSubring (ZMod 9) = (Ring.jacobson (ZMod 9)).toNonUnitalSubring :=
    Ring.deltaSubring_eq_jacobson_of_isLocalRing
  have ha1_jac : a - 1 ∈ Ring.jacobson (ZMod 9) := by rwa [hdelta_eq] at ha1
  have hb1_jac : b + 1 ∈ Ring.jacobson (ZMod 9) := by rwa [hdelta_eq] at hb1
  have hab_sub : (a - b) - 2 ∈ Ring.jacobson (ZMod 9) := by
    have heq : (a - b) - 2 = (a - 1) - (b + 1) := by ring
    exact heq ▸ (Ring.jacobson (ZMod 9)).sub_mem ha1_jac hb1_jac
  have hab_unit : IsUnit (a - b) := by
    have heq : a - b = ((a - b) - 2) + 2 := (sub_add_cancel (a - b) 2).symm
    exact heq ▸ Ring.isUnit_add_of_mem_deltaSubring
      (Ring.mem_deltaSubring_of_mem_jacobson hab_sub)
      (⟨⟨2, 5, by decide, by decide⟩, rfl⟩ : IsUnit (2 : ZMod 9))
  obtain ⟨u, hu⟩ := hab_unit
  refine ⟨↑u⁻¹ * v, ?_⟩
  rw [Ring.leftMulSubRightMul_apply, mul_comm (↑u⁻¹ * v) b, ← sub_mul, ← hu,
    ← mul_assoc, u.mul_inv, one_mul]

end IsLocalRing

end Papers.arxiv_2501_14632
