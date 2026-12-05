module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Raza, Obaid Ullah Ahmad, Mudassir
   Shabbir, Xenofon Koutsoukos, Waseem Abbas, "An upper bound on generalized cospectral mates of
   oriented graphs using skew-walk matrices", arXiv:2504.17278,
   https://arxiv.org/abs/2504.17278, DOI: https://doi.org/10.1016/j.laa.2026.06.009. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17278.Defs
public import Papers.arxiv_2504_17278.RationalOrthogonal
public import Papers.arxiv_2504_17278.WalkParitySNF
public import Papers.arxiv_2504_17278.PrimeLevelMates

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Main Upper Bound and WDGSS Criterion for Oriented Graphs

This module proves the main theorem (`\label{theorem:main}`, `root.tex:332-337`, `674-687`) and
its WDGSS corollary (`\label{corollary:wdgss}`, `root.tex:691-694`) of Raza, Ahmad, Shabbir,
Koutsoukos, and Abbas (*An upper bound on generalized cospectral mates of oriented graphs using
skew-walk matrices*, `arXiv:2504.17278`):

* Every oriented graph `D ∈ ℱ_n` has at most `2 ^ k - 1` pairwise non-isomorphic generalized
  cospectral mates (across arbitrary finite vertex types), where `k` is the number of distinct odd
  prime factors of `det W(D)`.
* In particular, if `D ∈ ℱ_n` has `k = 0` distinct odd prime factors of `det W(D)`, then `D` is
  determined by the generalized skew spectrum (`IsDGSS D`).
* If `D` is not self-transpose and `2 ^ (-⌊n/2⌋) * det W(D)` is an odd prime (or `|det W(D)|` is
  `2 ^ ⌊n/2⌋ * p` for an odd prime `p`), then `D` is weakly determined by the generalized skew
  spectrum (`IsWDGSS D`).

## Main declarations

* `oddPrimeFactors`, `oddPrimeFactorCount`
* `skewWalkDetAbs`, `skewWalkOddPrimeFactorCount`
* `mateSetoid`, `theorem_main_family`, `theorem_main_fin_family`, `theorem_main`,
  `theorem_main_fin`
* `isDGSS_of_inFamilyF_of_oddPrimeFactorCount_eq_zero`
* `corollary_wdgss`, `corollary_wdgss_nat`, `corollary_wdgss_fin`, `corollary_wdgss_fin_nat`,
  `corollary_wdgss_of_oddPrimeFactorCount_eq_one`

## Source correspondence

Corresponds to `root.tex` (`arXiv:2504.17278`):
* `\label{theorem:main}` (lines 332-337, proof lines 674-687) -> `theorem_main_family`,
  `theorem_main_fin_family`, `theorem_main`, `theorem_main_fin`
* `\label{corollary:wdgss}` (lines 691-694) -> `corollary_wdgss`, `corollary_wdgss_nat`,
  `corollary_wdgss_fin`, `corollary_wdgss_fin_nat`, `corollary_wdgss_of_oddPrimeFactorCount_eq_one`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_17278

open Matrix

/-! ### 1. Distinct Odd Prime Factors of `det W(D)` -/

section OddPrimeFactors

/-- The finite set of distinct odd prime factors of an integer `z` (empty if `z = 0`). -/
def oddPrimeFactors (z : ℤ) : Finset ℕ :=
  z.natAbs.primeFactors.erase 2

/-- Definitional unfolding of `oddPrimeFactors`. -/
lemma oddPrimeFactors_def (z : ℤ) :
    oddPrimeFactors z = z.natAbs.primeFactors.erase 2 := by
  rfl

/-- Membership characterization for `oddPrimeFactors`. -/
@[simp]
lemma mem_oddPrimeFactors_iff {z : ℤ} {p : ℕ} :
    p ∈ oddPrimeFactors z ↔ p ≠ 2 ∧ p.Prime ∧ p ∣ z.natAbs ∧ z ≠ 0 := by
  rw [oddPrimeFactors_def, Finset.mem_erase, Nat.mem_primeFactors, Int.natAbs_ne_zero]

/-- `oddPrimeFactors (-z) = oddPrimeFactors z`. -/
@[simp]
lemma oddPrimeFactors_neg (z : ℤ) : oddPrimeFactors (-z) = oddPrimeFactors z := by
  simp [oddPrimeFactors_def]

/-- The number of distinct odd prime factors of an integer `z`. -/
def oddPrimeFactorCount (z : ℤ) : ℕ :=
  (oddPrimeFactors z).card

/-- Definitional unfolding of `oddPrimeFactorCount`. -/
lemma oddPrimeFactorCount_def (z : ℤ) :
    oddPrimeFactorCount z = (oddPrimeFactors z).card := by
  rfl

/-- `oddPrimeFactorCount (-z) = oddPrimeFactorCount z`. -/
@[simp]
lemma oddPrimeFactorCount_neg (z : ℤ) : oddPrimeFactorCount (-z) = oddPrimeFactorCount z := by
  simp [oddPrimeFactorCount_def]

/-- The absolute value `|det W(D)|` of the integral skew-walk matrix determinant, independent of
vertex ordering. -/
noncomputable def skewWalkDetAbs {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) : ℕ :=
  ((skewWalkMatrix ℤ D).submatrix (Fintype.equivFin V).symm id).det.natAbs

/-- Definitional unfolding of `skewWalkDetAbs`. -/
lemma skewWalkDetAbs_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    skewWalkDetAbs D =
      ((skewWalkMatrix ℤ D).submatrix (Fintype.equivFin V).symm id).det.natAbs := by
  rfl

/-- `skewWalkDetAbs D` agrees with `|(W(D).submatrix e.symm id).det|` for every equivalence
`e : V ≃ Fin (Fintype.card V)`. -/
theorem skewWalkDetAbs_eq_of_equiv {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (e : V ≃ Fin (Fintype.card V)) :
    skewWalkDetAbs D = ((skewWalkMatrix ℤ D).submatrix e.symm id).det.natAbs := by
  rw [skewWalkDetAbs_def, det_skewWalkMatrix_submatrix_eq_sign_mul D (Fintype.equivFin V) e]
  let u : ℤˣ := Equiv.Perm.sign ((Fintype.equivFin V).symm.trans e)
  rcases Int.units_eq_one_or u with hu | hu <;> simp [u, hu]

/-- On `Fin n`, `skewWalkDetAbs D` equals `(finSkewWalkMatrix ℤ D).det.natAbs`. -/
@[simp]
theorem skewWalkDetAbs_fin {n : ℕ} (D : Digraph (Fin n)) :
    skewWalkDetAbs D = (finSkewWalkMatrix ℤ D).det.natAbs := by
  rw [skewWalkDetAbs_eq_of_equiv D (finCongr (Fintype.card_fin n)).symm, Equiv.symm_symm,
    ← finSkewWalkMatrix_det_eq_submatrix]

/-- Digraph isomorphism preserves `skewWalkDetAbs`. -/
theorem Iso.skewWalkDetAbs_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph V} {C : Digraph W} (φ : D.Iso C) :
    skewWalkDetAbs D = skewWalkDetAbs C := by
  obtain ⟨eD⟩ := Fintype.truncEquivFin V
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  let eC : W ≃ Fin (Fintype.card W) := φ.toEquiv.symm.trans (eD.trans (finCongr hcard))
  rw [skewWalkDetAbs_eq_of_equiv D eD, skewWalkDetAbs_eq_of_equiv C eC]
  have hsub : (skewWalkMatrix ℤ C).submatrix eC.symm id =
      Matrix.reindex (finCongr hcard) (finCongr hcard)
        ((skewWalkMatrix ℤ D).submatrix eD.symm id) := by
    rw [← skewWalkMatrix_iso ℤ φ]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply, id_eq, eC, Equiv.symm_trans_apply,
      Equiv.symm_symm, finCongr_symm]
    exact congrArg (fun v ↦ skewWalkMatrix ℤ D v ((finCongr hcard.symm) j))
      (φ.symm_apply_apply _)
  rw [hsub, Matrix.det_reindex_self]

/-- Reversing all arcs preserves `skewWalkDetAbs`. -/
@[simp]
theorem skewWalkDetAbs_reverse {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) :
    skewWalkDetAbs D.reverse = skewWalkDetAbs D := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  rw [skewWalkDetAbs_eq_of_equiv D.reverse e, skewWalkDetAbs_eq_of_equiv D e,
    skewWalkMatrix_reverse ℤ D hD]
  have hm : (skewWalkMatrix ℤ D *
      diagonal (fun j : Fin (Fintype.card V) ↦ (-1 : ℤ) ^ (j : ℕ))).submatrix e.symm id =
      (skewWalkMatrix ℤ D).submatrix e.symm id *
        diagonal (fun j : Fin (Fintype.card V) ↦ (-1 : ℤ) ^ (j : ℕ)) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hm, Matrix.det_mul, Matrix.det_diagonal]
  let s : ℤ := ∏ j : Fin (Fintype.card V), (-1 : ℤ) ^ (j : ℕ)
  have hs : s = 1 ∨ s = -1 := by
    have hp : s ^ 2 = 1 := by
      dsimp [s]
      rw [sq, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ by rw [← mul_pow]; norm_num
    exact sq_eq_one_iff.mp hp
  rcases hs with hs1 | hs1 <;> simp [s, hs1]

/-- The number of distinct odd prime factors of `det W(D)`, independent of vertex ordering. -/
noncomputable def skewWalkOddPrimeFactorCount {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) : ℕ :=
  oddPrimeFactorCount (skewWalkDetAbs D : ℤ)

/-- Definitional unfolding of `skewWalkOddPrimeFactorCount`. -/
lemma skewWalkOddPrimeFactorCount_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    skewWalkOddPrimeFactorCount D = oddPrimeFactorCount (skewWalkDetAbs D : ℤ) := by
  rfl

/-- `skewWalkOddPrimeFactorCount D` agrees with `oddPrimeFactorCount` of the ordered walk
determinant for every equivalence `e : V ≃ Fin (Fintype.card V)`. -/
theorem skewWalkOddPrimeFactorCount_eq_of_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (e : V ≃ Fin (Fintype.card V)) :
    skewWalkOddPrimeFactorCount D =
      oddPrimeFactorCount ((skewWalkMatrix ℤ D).submatrix e.symm id).det := by
  simp only [skewWalkOddPrimeFactorCount_def, oddPrimeFactorCount_def, oddPrimeFactors_def,
    Int.natAbs_natCast, skewWalkDetAbs_eq_of_equiv D e]

/-- On `Fin n`, `skewWalkOddPrimeFactorCount D` equals
`oddPrimeFactorCount (finSkewWalkMatrix ℤ D).det`. -/
@[simp]
theorem skewWalkOddPrimeFactorCount_fin {n : ℕ} (D : Digraph (Fin n)) :
    skewWalkOddPrimeFactorCount D = oddPrimeFactorCount (finSkewWalkMatrix ℤ D).det := by
  rw [skewWalkOddPrimeFactorCount_def, oddPrimeFactorCount_def, oddPrimeFactors_def,
    Int.natAbs_natCast, skewWalkDetAbs_fin]
  rfl

/-- Digraph isomorphism preserves `skewWalkOddPrimeFactorCount`. -/
theorem Iso.skewWalkOddPrimeFactorCount_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {D : Digraph V} {C : Digraph W} (φ : D.Iso C) :
    skewWalkOddPrimeFactorCount D = skewWalkOddPrimeFactorCount C := by
  rw [skewWalkOddPrimeFactorCount_def, Iso.skewWalkDetAbs_eq φ, skewWalkOddPrimeFactorCount_def]

/-- Reversing all arcs preserves `skewWalkOddPrimeFactorCount`. -/
@[simp]
theorem skewWalkOddPrimeFactorCount_reverse {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) :
    skewWalkOddPrimeFactorCount D.reverse = skewWalkOddPrimeFactorCount D := by
  simp [skewWalkOddPrimeFactorCount_def, skewWalkDetAbs_reverse hD]

/-- When `det W(D) = 2 ^ (n / 2) * b` with `Odd b` and `b ≠ 0`, the odd prime factors of
`det W(D)` are precisely `b.natAbs.primeFactors`. -/
theorem oddPrimeFactors_of_det_eq_two_pow_mul {n : ℕ} {z b : ℤ}
    (hdet : z = (2 : ℤ) ^ (n / 2) * b) (hodd : Odd b) (hb0 : b ≠ 0) :
    oddPrimeFactors z = b.natAbs.primeFactors := by
  have hz_abs : z.natAbs = 2 ^ (n / 2) * b.natAbs := by
    rw [hdet, Int.natAbs_mul, Int.natAbs_pow]
    norm_num
  have h2_not_mem : 2 ∉ b.natAbs.primeFactors := by
    intro h2
    have hdvd : (2 : ℤ) ∣ b :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.mem_primeFactors.mp h2).2.1)
        (Int.natAbs_dvd.mpr dvd_rfl)
    obtain ⟨t, ht⟩ := hdvd
    obtain ⟨s, hs⟩ := hodd
    omega
  ext p
  rw [oddPrimeFactors_def, Finset.mem_erase, Nat.mem_primeFactors, Nat.mem_primeFactors]
  have hb_abs0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
  have hz_abs0 : z.natAbs ≠ 0 := by rw [hz_abs]; exact mul_ne_zero (by positivity) hb_abs0
  refine ⟨fun ⟨hne2, hp, hp_z, _⟩ ↦ ⟨hp, ?_, hb_abs0⟩, fun ⟨hp, hp_b, _⟩ ↦ ?_⟩
  · rw [hz_abs] at hp_z
    rcases hp.dvd_mul.mp hp_z with hp2 | hpb
    · exact False.elim (hne2 (((Nat.dvd_prime Nat.prime_two).mp
        (hp.dvd_of_dvd_pow hp2)).resolve_left hp.ne_one))
    · exact hpb
  · refine ⟨fun h2 ↦ h2_not_mem (h2 ▸ Nat.mem_primeFactors.mpr ⟨hp, hp_b, hb_abs0⟩), hp, ?_,
      hz_abs0⟩
    rw [hz_abs]
    exact dvd_mul_of_dvd_right hp_b _

end OddPrimeFactors

/-! ### 2. Divisors of Square-Free `b.natAbs` and Injection of Mates by `level` -/

section SquarefreeDivisorsAndInjection

private lemma squarefree_natAbs_of_squarefree {b : ℤ} (hb : Squarefree b) :
    Squarefree b.natAbs := by
  intro x hx
  have hxZ : (x : ℤ) * (x : ℤ) ∣ b := by
    have h1 : ((x * x : ℕ) : ℤ) ∣ (b.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hx
    rw [Nat.cast_mul] at h1
    exact dvd_trans h1 (Int.natAbs_dvd.mpr dvd_rfl)
  rcases Int.isUnit_iff.mp (hb (x : ℤ) hxZ) with h1 | h1
  · exact Nat.isUnit_iff.mpr (by omega)
  · exact False.elim (by omega)

private lemma prod_primeFactors_eq_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ∏ p ∈ m.primeFactors, p = m := by
  have hm0 : m ≠ 0 := hm.ne_zero
  calc
    ∏ p ∈ m.primeFactors, p = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp' := Nat.mem_primeFactors.mp hp
      have hpos : 0 < m.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp'.1 hm0 hp'.2.1
      have hle : m.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ m.factorization p := by omega
        have hsq : p * p ∣ m := by
          rw [← sq]
          exact dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd m p)
        exact hp'.1.ne_one (Nat.isUnit_iff.mp (hm p hsq))
      have h1 : m.factorization p = 1 := by omega
      rw [h1, pow_one]
    _ = m := (Nat.prod_primeFactors_pow_factorization hm0).symm

private lemma level_mem_powerset_oddPrimeFactors {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : InFamilyF D) {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) :
    (level Q).primeFactors ∈ (oddPrimeFactors (skewWalkDetAbs D : ℤ)).powerset := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  rcases (inFamilyF_iff_of_equiv D e).mp hD with ⟨_, b, hdet, hodd, hsq⟩
  rcases (mem_gammaSet_iff).mp hQ with ⟨_, _, C, hC, hS⟩
  obtain ⟨_, _, _, _, hlev_b⟩ := lemma_level_dn hD hQ hC hS e hdet
  have hb0 : b ≠ 0 := hsq.ne_zero
  have hodd_set : oddPrimeFactors (skewWalkDetAbs D : ℤ) = b.natAbs.primeFactors := by
    rw [oddPrimeFactors_def, Int.natAbs_natCast, skewWalkDetAbs_eq_of_equiv D e]
    exact oddPrimeFactors_of_det_eq_two_pow_mul hdet hodd hb0
  rw [hodd_set, Finset.mem_powerset]
  intro p hp
  have hp' := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr
    ⟨hp'.1, dvd_trans hp'.2.1 hlev_b, Int.natAbs_ne_zero.mpr hb0⟩

private lemma level_eq_prod_primeFactors_of_mem_gammaSet {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : InFamilyF D) {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) :
    ∏ p ∈ (level Q).primeFactors, p = level Q := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  rcases (inFamilyF_iff_of_equiv D e).mp hD with ⟨_, b, hdet, _, hsq⟩
  rcases (mem_gammaSet_iff).mp hQ with ⟨_, _, C, hC, hS⟩
  obtain ⟨_, _, _, _, hlev_b⟩ := lemma_level_dn hD hQ hC hS e hdet
  exact prod_primeFactors_eq_of_squarefree
    ((squarefree_natAbs_of_squarefree hsq).squarefree_of_dvd hlev_b)

private noncomputable def gammaOfMateOnSameType {V : Type*} [Fintype V] [DecidableEq V]
    {D C : Digraph V} (hD : InFamilyF D) (hC : IsGeneralizedSkewCospectralMate D C) :
    {Q : Matrix V V ℚ // Q ∈ gammaSet D ∧ Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C} :=
  have hex : ∃ Q : Matrix V V ℚ,
      Q ∈ gammaSet D ∧ Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C :=
    (theorem_q_mem_gammaSet hD.isOriented ((isGeneralizedSkewCospectralMate_iff D C).mp hC).1
      hD.isControllable ((isGeneralizedSkewCospectralMate_iff D C).mp hC).2.1).exists
  ⟨Classical.choose hex, Classical.choose_spec hex⟩

private lemma gammaOfMateOnSameType_spec {V : Type*} [Fintype V] [DecidableEq V]
    {D C : Digraph V} (hD : InFamilyF D) (hC : IsGeneralizedSkewCospectralMate D C) :
    (gammaOfMateOnSameType hD hC).1 ∈ gammaSet D ∧
      (gammaOfMateOnSameType hD hC).1ᵀ * skewAdjMatrix ℚ D * (gammaOfMateOnSameType hD hC).1 =
        skewAdjMatrix ℚ C :=
  (gammaOfMateOnSameType hD hC).2

private lemma level_gammaOfMate_ne_one {V : Type*} [Fintype V] [DecidableEq V]
    {D C : Digraph V} (hD : InFamilyF D) (hC : IsGeneralizedSkewCospectralMate D C) :
    level (gammaOfMateOnSameType hD hC).1 ≠ 1 := by
  intro hlev1
  have hQ := (gammaOfMateOnSameType_spec hD hC).1
  have hS := (gammaOfMateOnSameType_spec hD hC).2
  have hP := (level_eq_one_iff_isPermutationMatrix_of_mem_gammaSet hQ).mp hlev1
  have h1S : (1 : Matrix V V ℚ)ᵀ * skewAdjMatrix ℚ D * 1 = skewAdjMatrix ℚ D := by simp
  have hQeq : (gammaOfMateOnSameType hD hC).1 =
      (1 : Matrix V V ℚ) * (gammaOfMateOnSameType hD hC).1 := (Matrix.one_mul _).symm
  obtain ⟨hCOri, _, hCnon⟩ := (isGeneralizedSkewCospectralMate_iff D C).mp hC
  exact hCnon (lemma_permutation hD.isOriented hCOri (one_mem_gammaSet hD.isOriented) hQ
    h1S.symm hS.symm hP hQeq)

private lemma primeFactors_level_gammaOfMate_ne_empty {V : Type*} [Fintype V] [DecidableEq V]
    {D C : Digraph V} (hD : InFamilyF D) (hC : IsGeneralizedSkewCospectralMate D C) :
    (level (gammaOfMateOnSameType hD hC).1).primeFactors ≠ ∅ := by
  intro hemp
  have hprod := level_eq_prod_primeFactors_of_mem_gammaSet hD (gammaOfMateOnSameType_spec hD hC).1
  rw [hemp, Finset.prod_empty] at hprod
  exact level_gammaOfMate_ne_one hD hC hprod.symm

end SquarefreeDivisorsAndInjection

/-! ### 3. Main Theorem (`theorem:main`) and WDGSS Corollary (`corollary:wdgss`) -/

section MainResults

/-- **Main upper bound for arbitrary finite mate families (`theorem:main`, `root.tex:332-337`)**:
if `D ∈ ℱ_n` on a finite vertex type `V`, then any pairwise non-isomorphic family of generalized
cospectral mates `(C i)` of `D` (on arbitrary finite vertex types `W i`) has cardinality at most
`2 ^ k - 1`, where `k = skewWalkOddPrimeFactorCount D` is the number of distinct odd prime
factors of `det W(D)`. -/
theorem theorem_main_family {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : InFamilyF D) {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] (C : ∀ i, Digraph (W i))
    (hMates : ∀ i, IsGeneralizedSkewCospectralMate D (C i))
    (hNonIso : ∀ i j, i ≠ j → ¬ Nonempty ((C i).Iso (C j))) :
    Fintype.card ι ≤ 2 ^ skewWalkOddPrimeFactorCount D - 1 := by
  classical
  let pull : ∀ i : ι, {C' : Digraph V // Nonempty ((C i).Iso C') ∧
      IsGeneralizedSkewCospectralMate D C'} := fun i ↦
    ⟨Classical.choose (exists_iso_mate_on_same_type (hMates i)),
      Classical.choose_spec (exists_iso_mate_on_same_type (hMates i))⟩
  let Qof : ι → Matrix V V ℚ := fun i ↦ (gammaOfMateOnSameType hD (pull i).2.2).1
  let f : ι → Finset ℕ := fun i ↦ (level (Qof i)).primeFactors
  let S : Finset (Finset ℕ) := (oddPrimeFactors (skewWalkDetAbs D : ℤ)).powerset.erase ∅
  have hf_mem : ∀ i ∈ Finset.univ, f i ∈ S := fun i _ ↦ by
    rw [Finset.mem_erase]
    exact ⟨primeFactors_level_gammaOfMate_ne_empty hD (pull i).2.2,
      level_mem_powerset_oddPrimeFactors hD (gammaOfMateOnSameType_spec hD (pull i).2.2).1⟩
  have hf_inj : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, f i = f j → i = j := by
    intro i _ j _ hfeq
    by_contra hij
    have hQi := gammaOfMateOnSameType_spec hD (pull i).2.2
    have hQj := gammaOfMateOnSameType_spec hD (pull j).2.2
    have hlev : level (Qof i) = level (Qof j) := by
      rw [← level_eq_prod_primeFactors_of_mem_gammaSet hD hQi.1,
        ← level_eq_prod_primeFactors_of_mem_gammaSet hD hQj.1]
      exact Finset.prod_congr hfeq fun _ _ ↦ rfl
    have hOi := ((isGeneralizedSkewCospectralMate_iff D (pull i).1).mp (pull i).2.2).1
    have hOj := ((isGeneralizedSkewCospectralMate_iff D (pull j).1).mp (pull j).2.2).1
    have hiso' : Nonempty ((pull i).1.Iso (pull j).1) :=
      iso_of_mem_gammaSet_eq_level hD hOi hOj hQi.1 hQj.1 hQi.2 hQj.2 hlev
    obtain ⟨φi⟩ := (pull i).2.1
    obtain ⟨φj⟩ := (pull j).2.1
    obtain ⟨ψ⟩ := hiso'
    exact hNonIso i j hij ⟨(φi.trans ψ).trans φj.symm⟩
  have hcard_le : Fintype.card ι ≤ S.card := by
    simpa using Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hS_card : S.card = 2 ^ skewWalkOddPrimeFactorCount D - 1 := by
    have hemp : (∅ : Finset ℕ) ∈ (oddPrimeFactors (skewWalkDetAbs D : ℤ)).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [Finset.card_erase_of_mem hemp, Finset.card_powerset, skewWalkOddPrimeFactorCount_def,
      oddPrimeFactorCount_def]
  exact hcard_le.trans_eq hS_card

/-- Explicit `Fin m`-indexed version of `theorem_main_family` for mates on a type `W`. -/
theorem theorem_main_fin_family {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D : Digraph V} (hD : InFamilyF D) {m : ℕ} (C : Fin m → Digraph W)
    (hMates : ∀ i, IsGeneralizedSkewCospectralMate D (C i))
    (hNonIso : ∀ i j, i ≠ j → ¬ Nonempty ((C i).Iso (C j))) :
    m ≤ 2 ^ skewWalkOddPrimeFactorCount D - 1 := by
  simpa using theorem_main_family hD C hMates hNonIso

/-- Isomorphism equivalence relation on generalized cospectral mates of `D` on `V`. -/
def mateSetoid {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    Setoid {C : Digraph V // IsGeneralizedSkewCospectralMate D C} where
  r C₁ C₂ := Nonempty (C₁.1.Iso C₂.1)
  iseqv :=
    ⟨fun C ↦ ⟨RelIso.refl C.1.Adj⟩,
     fun ⟨φ⟩ ↦ ⟨φ.symm⟩,
     fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- Definitional characterization of `mateSetoid`. -/
lemma mateSetoid_iff {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (C₁ C₂ : {C : Digraph V // IsGeneralizedSkewCospectralMate D C}) :
    (mateSetoid D).r C₁ C₂ ↔ Nonempty (C₁.1.Iso C₂.1) :=
  Iff.rfl

/-- Finiteness of the isomorphism classes of generalized cospectral mates of `D` on finite `V`. -/
theorem finite_quotient_mateSetoid {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    Finite (Quotient (mateSetoid D)) := by
  let _ : Finite (Digraph V) :=
    Finite.of_injective (fun E : Digraph V ↦ E.Adj) fun E₁ E₂ h ↦ by
      cases E₁; cases E₂; dsimp at h; subst h; rfl
  let _ : Finite {C : Digraph V // IsGeneralizedSkewCospectralMate D C} := Subtype.finite
  exact Quotient.finite (mateSetoid D)

/-- **Main theorem (`theorem:main`, `root.tex:332-337`)**: for `D ∈ ℱ_n`, the number of
isomorphism classes of generalized cospectral mates of `D` is at most `2 ^ k - 1`, where
`k = skewWalkOddPrimeFactorCount D`. -/
theorem theorem_main {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} (hD : InFamilyF D) :
    Nat.card (Quotient (mateSetoid D)) ≤ 2 ^ skewWalkOddPrimeFactorCount D - 1 := by
  have hfin : Finite (Quotient (mateSetoid D)) := finite_quotient_mateSetoid D
  let _ : Fintype (Quotient (mateSetoid D)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let rep : Quotient (mateSetoid D) → {C : Digraph V // IsGeneralizedSkewCospectralMate D C} :=
    fun q ↦ Quotient.out q
  refine theorem_main_family hD (fun q ↦ (rep q).1) (fun q ↦ (rep q).2) (fun q₁ q₂ hne hiso ↦ ?_)
  have hrel : (mateSetoid D).r (rep q₁) (rep q₂) := hiso
  have heq : Quotient.mk (mateSetoid D) (rep q₁) = Quotient.mk (mateSetoid D) (rep q₂) :=
    Quotient.sound hrel
  rw [Quotient.out_eq, Quotient.out_eq] at heq
  exact hne heq

/-- `Fin n` specialization of `theorem_main` stating `k` directly via
`oddPrimeFactorCount (finSkewWalkMatrix ℤ D).det`. -/
theorem theorem_main_fin {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D) :
    Nat.card (Quotient (mateSetoid D)) ≤
      2 ^ oddPrimeFactorCount (finSkewWalkMatrix ℤ D).det - 1 := by
  simpa [skewWalkOddPrimeFactorCount_fin] using theorem_main hD

/-- When `D ∈ ℱ_n` has no odd prime factors dividing `det W(D)` (`k = 0`), `D` is determined by
its generalized skew spectrum (`IsDGSS D`). -/
theorem isDGSS_of_inFamilyF_of_oddPrimeFactorCount_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : InFamilyF D) (hk0 : skewWalkOddPrimeFactorCount D = 0) :
    IsDGSS D := by
  rw [isDGSS_def]
  intro C hC
  let f : Fin 1 → Digraph V := fun _ ↦ C
  have hle := theorem_main_fin_family hD f (fun _ ↦ hC) fun i j hij ↦ by
    fin_cases i; fin_cases j; exact False.elim (hij rfl)
  rw [hk0] at hle
  omega

/-- If `D ∈ ℱ_n`, `D` is not self-transpose, and `det W(D)` has `k = 1` distinct odd prime factor,
then `D` is weakly determined by its generalized skew spectrum (`IsWDGSS D`). -/
theorem corollary_wdgss_of_oddPrimeFactorCount_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : InFamilyF D) (hnot : ¬ IsSelfTranspose D)
    (hk1 : skewWalkOddPrimeFactorCount D = 1) :
    IsWDGSS D := by
  rw [isWDGSS_def]
  refine ⟨hnot, fun C hC ↦ ?_⟩
  by_contra hnot_iso
  let pair : Fin 2 → Digraph V := ![C, D.reverse]
  have hmates : ∀ i : Fin 2, IsGeneralizedSkewCospectralMate D (pair i) := fun i ↦ by
    fin_cases i
    · exact hC
    · exact isGeneralizedSkewCospectralMate_reverse hD.isOriented hnot
  have hnoniso : ∀ i j : Fin 2, i ≠ j → ¬ Nonempty ((pair i).Iso (pair j)) := by
    intro i j hij ⟨φ⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hnot_iso ⟨φ⟩
    · exact hnot_iso ⟨φ.symm⟩
    · exact hij rfl
  have hle := theorem_main_fin_family hD pair hmates hnoniso
  rw [hk1] at hle
  omega

/-- **WDGSS criterion (`corollary:wdgss`, `root.tex:691-694`)**: if an oriented graph `D` is not
self-transpose and `2 ^ (-⌊n/2⌋) * det W(D)` is an odd prime integer `q` (allowing either sign
`±p` under vertex orderings `e : V ≃ Fin (Fintype.card V)`), then `D` is WDGSS. -/
theorem corollary_wdgss {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOri : D.IsOriented) (hnot : ¬ IsSelfTranspose D) (e : V ≃ Fin (Fintype.card V))
    {q : ℤ} (hdet : ((skewWalkMatrix ℤ D).submatrix e.symm id).det =
      (2 : ℤ) ^ (Fintype.card V / 2) * q)
    (hq_prime : Prime q) (hq_odd : Odd q) :
    IsWDGSS D := by
  have hD : InFamilyF D := (inFamilyF_iff_of_equiv D e).mpr
    ⟨hOri, q, hdet, hq_odd, hq_prime.squarefree⟩
  have hp_nat : q.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hq_prime
  have hodd_set : oddPrimeFactors ((skewWalkMatrix ℤ D).submatrix e.symm id).det =
      q.natAbs.primeFactors :=
    oddPrimeFactors_of_det_eq_two_pow_mul hdet hq_odd hq_prime.ne_zero
  have hk1 : skewWalkOddPrimeFactorCount D = 1 := by
    rw [skewWalkOddPrimeFactorCount_eq_of_equiv D e, oddPrimeFactorCount_def, hodd_set,
      hp_nat.primeFactors, Finset.card_singleton]
  exact corollary_wdgss_of_oddPrimeFactorCount_eq_one hD hnot hk1

/-- Natural-prime variant of `corollary:wdgss`: if `D` is oriented, not self-transpose, and
`|(W(D).submatrix e.symm id).det| = 2 ^ (n / 2) * p` for an odd prime `p : ℕ`, then `D` is WDGSS.
-/
theorem corollary_wdgss_nat {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOri : D.IsOriented) (hnot : ¬ IsSelfTranspose D) (e : V ≃ Fin (Fintype.card V))
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hdet : ((skewWalkMatrix ℤ D).submatrix e.symm id).det.natAbs =
      2 ^ (Fintype.card V / 2) * p) :
    IsWDGSS D := by
  have hp_oddZ : Odd (p : ℤ) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp_odd
    exact ⟨(k : ℤ), by omega⟩
  have hsign := Int.natAbs_eq ((skewWalkMatrix ℤ D).submatrix e.symm id).det
  rcases hsign with hpos | hneg
  · have hdetZ : ((skewWalkMatrix ℤ D).submatrix e.symm id).det =
        (2 : ℤ) ^ (Fintype.card V / 2) * (p : ℤ) := by
      have hcast : (((skewWalkMatrix ℤ D).submatrix e.symm id).det.natAbs : ℤ) =
          (2 : ℤ) ^ (Fintype.card V / 2) * (p : ℤ) := by
        exact_mod_cast hdet
      rw [hpos, hcast]
    exact corollary_wdgss hOri hnot e hdetZ (Nat.prime_iff_prime_int.mp hp) hp_oddZ
  · have hdetZ : ((skewWalkMatrix ℤ D).submatrix e.symm id).det =
        (2 : ℤ) ^ (Fintype.card V / 2) * (-(p : ℤ)) := by
      have hcast : (((skewWalkMatrix ℤ D).submatrix e.symm id).det.natAbs : ℤ) =
          (2 : ℤ) ^ (Fintype.card V / 2) * (p : ℤ) := by
        exact_mod_cast hdet
      linarith
    have hneg_prime : Prime (-(p : ℤ)) :=
      Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact corollary_wdgss hOri hnot e hdetZ hneg_prime (Odd.neg hp_oddZ)

/-- `Fin n` specialization of `corollary_wdgss` (`\label{corollary:wdgss}`, `root.tex:691-694`). -/
theorem corollary_wdgss_fin {n : ℕ} {D : Digraph (Fin n)} (hOri : D.IsOriented)
    (hnot : ¬ IsSelfTranspose D) {q : ℤ}
    (hdet : (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * q)
    (hq_prime : Prime q) (hq_odd : Odd q) :
    IsWDGSS D := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
  have hdet' : ((skewWalkMatrix ℤ D).submatrix e.symm id).det =
      (2 : ℤ) ^ (Fintype.card (Fin n) / 2) * q := by
    rw [show e.symm = finCongr (Fintype.card_fin n) from Equiv.symm_symm _,
      ← finSkewWalkMatrix_det_eq_submatrix, Fintype.card_fin]
    exact hdet
  exact corollary_wdgss hOri hnot e hdet' hq_prime hq_odd

/-- `Fin n` natural-prime specialization of `corollary_wdgss`. -/
theorem corollary_wdgss_fin_nat {n : ℕ} {D : Digraph (Fin n)} (hOri : D.IsOriented)
    (hnot : ¬ IsSelfTranspose D) {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hdet : (finSkewWalkMatrix ℤ D).det.natAbs = 2 ^ (n / 2) * p) :
    IsWDGSS D := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
  have hdet' : ((skewWalkMatrix ℤ D).submatrix e.symm id).det.natAbs =
      2 ^ (Fintype.card (Fin n) / 2) * p := by
    rw [show e.symm = finCongr (Fintype.card_fin n) from Equiv.symm_symm _,
      ← finSkewWalkMatrix_det_eq_submatrix, Fintype.card_fin]
    exact hdet
  exact corollary_wdgss_nat hOri hnot e hp hp_odd hdet'

end MainResults

end Papers.arxiv_2504_17278
