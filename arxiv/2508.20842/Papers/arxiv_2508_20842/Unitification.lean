module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Khairnar, Sanjay More, "On Generalized
   Rickart $*$-rings", arXiv:2508.20842 (v1), https://arxiv.org/abs/2508.20842. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.StarAlgebra.FordSqrt
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2508_20842.WeaklyGeneralized

import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Module.Torsion.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitification of Generalized Weakly Rickart $*$-Rings

This module formalizes Section 3 of Anil Khairnar and Sanjay More,
*"On Generalized Rickart $*$-rings"* (`arXiv:2508.20842v1`), on the unitification
`Unitization K R` of a $*$-algebra $R$ over an involutory integral domain $K$, in Lean under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_20842.inr_pow_pnat`, `Papers.arxiv_2508_20842.inr_ppow`,
  `Papers.arxiv_2508_20842.inl_add_inr_pow_pnat`: positive power and binomial expansion formulas
  in `Unitization K R`.
* `Papers.arxiv_2508_20842.instIsProperStarUnitization`,
  `Papers.arxiv_2508_20842.isProperStar_unitization`,
  `Papers.arxiv_2508_20842.instIsWeaklyProperStarUnitization`,
  `Papers.arxiv_2508_20842.isWeaklyProperStar_unitization`: preservation of proper and weakly
  proper involutions on `Unitization K R` over an involutory integral domain $K$.
* `Papers.arxiv_2508_20842.isStarProjection_inr_iff`,
  `Papers.arxiv_2508_20842.isGenRightProjAt_inr_iff`,
  `Papers.arxiv_2508_20842.isGenRightProj_inr_iff`,
  `Papers.arxiv_2508_20842.isRightProj_inr_iff`: exact preservation and reflection of
  $*$-projections, generalized right projections, and right projections along the canonical
  embedding $R \hookrightarrow \mathrm{Unitization}(K, R)$.
* `Papers.arxiv_2508_20842.exists_isLUB_of_isWeaklyRickartStarRing`,
  `Papers.arxiv_2508_20842.exists_projLE_upperBound`: existence of binary joins and common
  projection upper bounds in any weakly Rickart $*$-ring.
* `Papers.arxiv_2508_20842.instIsRickartStarRingUnitization`,
  `Papers.arxiv_2508_20842.berberian_unitification`,
  `Papers.arxiv_2508_20842.thakare_waphare_unitification`: Berberian's torsion-free
  unitification theorem and Thakare–Waphare's torsion-bounded unitification theorem for weakly
  Rickart $*$-rings, proved directly on `Unitization K R` with preservation of right projections.
* `Papers.arxiv_2508_20842.DyadicTorsionFactor`,
  `Papers.arxiv_2508_20842.DyadicTorsionDirectSum`,
  `Papers.arxiv_2508_20842.dyadicTorsion_grp_upperBound`,
  `Papers.arxiv_2508_20842.not_exists_embedding_genRickartStarRing_of_dyadicTorsion`,
  `Papers.arxiv_2508_20842.not_isGenRickartStarRing_unitization_dyadicTorsion`: concrete
  direct-sum counterexample $\bigoplus_{k \in \mathbb{N}_+} \mathbb{Z}/2^k\mathbb{Z}$ over
  $K = \mathbb{Z}$ satisfying every hypothesis of the unamended unitification theorem for
  generalized weakly Rickart $*$-rings while admitting no injective non-unital ring homomorphism
  into any generalized Rickart $*$-ring.
* `Papers.arxiv_2508_20842.isGenRickartStarRing_unitization_of_exists_corner`,
  `Papers.arxiv_2508_20842.unitification_genWeaklyRickart_of_exists_corner`: sharp repaired
  unitification theorem for torsion-free generalized weakly Rickart $*$-algebras whose elements lie
  in projection corners, with preservation of generalized right projections.
* `Papers.arxiv_2508_20842.unitification_finSuppComplexSeq`,
  `Papers.arxiv_2508_20842.FinitelySupportedComplexDualSeq`,
  `Papers.arxiv_2508_20842.strict_genWeaklyRickart_unitification_witness`: concrete non-unital
  intended-domain witnesses (`finSuppComplexSeq` and finitely supported `DualNumber ℂ` sequences
  with non-proper involution) instantiating the repaired unitification theorem.

## Source correspondence

* `OnGeneralizedRickartrings.tex`:
  * Section 3, lines 415–434: unitification structure modeled via `Unitization K R` and
    `Unitization.inrNonUnitalStarAlgHom K R`.
  * Section 3, Theorem 3.1 (`\label{Th1}`, lines 436–438):
    `instIsRickartStarRingUnitization`, `berberian_unitification`.
  * Section 3, Theorem 3.2 (`\label{Th2}`, lines 444–451):
    `isRickartStarRing_unitization_of_lp_bound`, `thakare_waphare_unitification`.
  * Section 3, Proposition 3.3 (lines 459–466): `inr_pow_pnat`, `inr_ppow`.
  * Section 3, Proposition 3.4 (lines 468–481): `inl_add_inr_pow_pnat`.
  * Section 3, Lemma 3.5 (lines 483–494): `instIsWeaklyProperStarUnitization`,
    `isWeaklyProperStar_unitization`, `instIsProperStarUnitization`, `isProperStar_unitization`.
  * Section 3, Theorem 3.6 (lines 500–551): counterexample `DyadicTorsionDirectSum`
    (`counterexample_unitification_genWeaklyRickart`) and repaired theorem
    `unitification_genWeaklyRickart_of_exists_corner` (including lines 518–527 as
    `isGenRightProjAt_inr_iff` and `isGenRightProj_inr_iff`).

## Formalization Notes

* Section 3, Theorem 3.6 (`OnGeneralizedRickartrings.tex`, lines 500–551): the unamended statement
  asserts that a generalized weakly Rickart $*$-algebra $R$ over an involutory integral domain $K$
  embeds into a generalized Rickart $*$-ring whenever for each nonzero $\lambda \in K$ there is a
  projection $e_\lambda \in R$ bounding $\mathrm{GRP}(x)$ for all $x \in R$ with $\lambda x = 0$.
  Because nonzero nilpotent $\lambda$-torsion elements satisfy $\mathrm{GRP}(x) = 0 \le e_\lambda$
  automatically, condition (3) does not control nilpotent torsion of unbounded nilpotency index:
  the commutative $*$-algebra $R_0 = \bigoplus_{k \ge 1} \mathbb{Z}/2^k\mathbb{Z}$ over
  $K = \mathbb{Z}$ (`DyadicTorsionDirectSum`) satisfies every standing and local hypothesis of
  Theorem 3.6, yet admits no injective non-unital ring homomorphism into any generalized Rickart
  $*$-ring (`not_exists_embedding_genRickartStarRing_of_dyadicTorsion`), and in particular
  `Unitization ℤ DyadicTorsionDirectSum` is not a generalized Rickart $*$-ring
  (`not_isGenRickartStarRing_unitization_dyadicTorsion`). Under torsion-freeness over $K$ together
  with local projection corners (`∀ a : R, ∃ e : R, IsStarProjection e ∧ e * a = a ∧ a * e = a`),
  `Unitization K R` is a generalized Rickart $*$-ring and the canonical $*$-algebra embedding
  preserves generalized right projections (`unitification_genWeaklyRickart_of_exists_corner`).
-/

public section

namespace Papers.arxiv_2508_20842

/-! ### 1. Power Formulas and Involution Properness on `Unitization K R` -/

section PowerAndInvolution

/-- Positive integer powers of an embedded element `(a : Unitization K R)` coincide with the
embedding of `Semigroup.ppow a n`. -/
theorem inr_pow_pnat {K R : Type*} [CommSemiring K] [NonUnitalSemiring R] [Module K R]
    [IsScalarTower K R R] [SMulCommClass K R R] (a : R) (n : ℕ+) :
    (a : Unitization K R) ^ (n : ℕ) = ((Semigroup.ppow a n : R) : Unitization K R) := by
  induction n using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [PNat.add_coe, PNat.one_coe, pow_succ, ih, Semigroup.ppow_succ, Unitization.inr_mul]

/-- Positive semigroup powers of `(a : Unitization K R)` coincide with the embedding of
`Semigroup.ppow a n`. -/
theorem inr_ppow {K R : Type*} [CommSemiring K] [NonUnitalSemiring R] [Module K R]
    [IsScalarTower K R R] [SMulCommClass K R R] (a : R) (n : ℕ+) :
    Semigroup.ppow (a : Unitization K R) n = ((Semigroup.ppow a n : R) : Unitization K R) := by
  rw [Semigroup.ppow_eq_pow, inr_pow_pnat]

private lemma pnat_sub_coe_of_lt {a b : ℕ+} (h : b < a) :
    ((a - b : ℕ+) : ℕ) = (a : ℕ) - (b : ℕ) := by
  rw [PNat.sub_coe]
  split_ifs
  rfl

private lemma finset_Ico_pnat_insert_right (m : ℕ+) :
    Finset.Ico (1 : ℕ+) (m + 1) = insert m (Finset.Ico (1 : ℕ+) m) := by
  ext j
  simp only [Finset.mem_Ico, Finset.mem_insert, PNat.lt_add_one_iff]
  refine ⟨fun ⟨_, h⟩ ↦ (eq_or_lt_of_le h).imp_right fun hlt ↦ ⟨j.2, hlt⟩, ?_⟩
  rintro (rfl | ⟨_, h⟩)
  · exact ⟨j.2, le_rfl⟩
  · exact ⟨j.2, h.le⟩

private lemma finset_Ico_pnat_insert_one (m : ℕ+) :
    Finset.Ico (1 : ℕ+) (m + 1) = insert (1 : ℕ+) (Finset.Ico (2 : ℕ+) (m + 1)) := by
  ext j
  simp only [Finset.mem_Ico, Finset.mem_insert]
  refine ⟨fun ⟨_, hj⟩ ↦ ?_, ?_⟩
  · by_cases h1 : j = 1
    · exact Or.inl h1
    · refine Or.inr ⟨?_, hj⟩
      change 2 ≤ (j : ℕ)
      have hj_pos := j.pos
      have hj_ne : (j : ℕ) ≠ 1 := fun hc ↦ h1 (PNat.eq hc)
      omega
  · rintro (rfl | ⟨_, hj⟩)
    · exact ⟨le_rfl, PNat.lt_add_left 1 m⟩
    · exact ⟨j.2, hj⟩

private lemma pnat_sub_add_one_eq {m k : ℕ+} (hkm : k < m) : (m - k) + 1 = (m + 1) - k := by
  apply PNat.eq
  have hk_lt : (k : ℕ) < (m : ℕ) := hkm
  have hk_lt' : k < m + 1 := hkm.trans (PNat.lt_add_right m 1)
  rw [PNat.add_coe, PNat.one_coe, pnat_sub_coe_of_lt hkm, pnat_sub_coe_of_lt hk_lt',
    PNat.add_coe, PNat.one_coe]
  omega

private lemma pnat_add_one_sub_add_one (m k : ℕ+) (hkm : k < m) :
    (m + 1) - (k + 1) = m - k := by
  apply PNat.eq
  have hk_lt : (k : ℕ) < (m : ℕ) := hkm
  have hk1 : k + 1 < m + 1 := (PNat.coe_lt_coe _ _).mp (by
    rw [PNat.add_coe, PNat.add_coe, PNat.one_coe]; omega)
  rw [pnat_sub_coe_of_lt hk1, pnat_sub_coe_of_lt hkm, PNat.add_coe, PNat.add_coe, PNat.one_coe]
  omega

/-- Binomial expansion of `(Unitization.inl lam + a) ^ (n : ℕ)` in `Unitization K R` for every
positive integer `n : ℕ+`:
`((a, λ))^n = (a^n + ∑_{1 ≤ k < n} C(n, k) λ^k a^{n - k}, λ^n)`. -/
theorem inl_add_inr_pow_pnat {K R : Type*} [CommRing K] [NonUnitalRing R] [Module K R]
    [IsScalarTower K R R] [SMulCommClass K R R] (lam : K) (a : R) (n : ℕ+) :
    (Unitization.inl lam + (a : Unitization K R)) ^ (n : ℕ) =
      Unitization.inl (lam ^ (n : ℕ)) +
        (((Semigroup.ppow a n +
          ∑ k ∈ Finset.Ico (1 : ℕ+) n,
            Nat.choose (n : ℕ) (k : ℕ) • (lam ^ (k : ℕ) • Semigroup.ppow a (n - k))) : R) :
          Unitization K R) := by
  induction n using PNat.recOn with
  | one => simp
  | succ m ih =>
    let S : R := ∑ k ∈ Finset.Ico (1 : ℕ+) m,
      Nat.choose (m : ℕ) (k : ℕ) • (lam ^ (k : ℕ) • Semigroup.ppow a (m - k))
    have ih' : (Unitization.inl lam + (a : Unitization K R)) ^ (m : ℕ) =
        Unitization.inl (lam ^ (m : ℕ)) + ((Semigroup.ppow a m + S : R) : Unitization K R) := ih
    rw [PNat.add_coe, PNat.one_coe, pow_succ, ih']
    have hprod :
        (Unitization.inl (lam ^ (m : ℕ)) + ((Semigroup.ppow a m + S : R) : Unitization K R)) *
          (Unitization.inl lam + (a : Unitization K R)) =
        Unitization.inl (lam ^ ((m : ℕ) + 1)) +
          (((Semigroup.ppow a m + S) * a + lam • (Semigroup.ppow a m + S) +
            lam ^ (m : ℕ) • a : R) : Unitization K R) := by
      rw [add_mul, mul_add, mul_add, Unitization.inl_mul_inl, ← pow_succ,
        Unitization.inl_mul_inr, Unitization.inr_mul_inl, ← Unitization.inr_mul,
        ← Unitization.inr_add, add_assoc, ← Unitization.inr_add]
      congr 1
      rw [Unitization.inr_inj]
      abel
    rw [hprod]
    congr 1
    rw [Unitization.inr_inj]
    have hSa : S * a = ∑ k ∈ Finset.Ico (1 : ℕ+) m,
        Nat.choose (m : ℕ) (k : ℕ) • (lam ^ (k : ℕ) • Semigroup.ppow a ((m + 1) - k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := (Finset.mem_Ico.mp hk).2
      rw [smul_mul_assoc, smul_mul_assoc, ← Semigroup.ppow_succ, pnat_sub_add_one_eq hkm]
    have hSum1 : S * a + lam ^ (m : ℕ) • a =
        ∑ k ∈ Finset.Ico (1 : ℕ+) (m + 1),
          Nat.choose (m : ℕ) (k : ℕ) • (lam ^ (k : ℕ) • Semigroup.ppow a ((m + 1) - k)) := by
      have hm_notin : m ∉ Finset.Ico (1 : ℕ+) m := by simp
      have hm_sub : (m + 1) - m = 1 := PNat.eq (by
        rw [pnat_sub_coe_of_lt (PNat.lt_add_right m 1), PNat.add_coe, PNat.one_coe]; omega)
      rw [finset_Ico_pnat_insert_right m, Finset.sum_insert hm_notin, hm_sub,
        Nat.choose_self, one_smul, Semigroup.ppow_one, hSa, add_comm]
    have hSlam : lam • S = ∑ j ∈ Finset.Ico (2 : ℕ+) (m + 1),
        Nat.choose (m : ℕ) ((j : ℕ) - 1) •
          (lam ^ (j : ℕ) • Semigroup.ppow a ((m + 1) - j)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hkm : (k : ℕ) < (m : ℕ) := (Finset.mem_Ico.mp hk).2
        have hk_pos := k.pos
        rw [Finset.mem_Ico]
        exact ⟨(PNat.coe_le_coe _ _).mp
            (by rw [PNat.val_ofNat, PNat.add_coe, PNat.one_coe]; omega),
          (PNat.coe_lt_coe _ _).mp (by rw [PNat.add_coe, PNat.add_coe, PNat.one_coe]; omega)⟩
      · intro k₁ _ k₂ _ h; exact add_right_cancel h
      · intro j hj
        obtain ⟨hj2, hjm⟩ := Finset.mem_Ico.mp hj
        have hj2_nat : 2 ≤ (j : ℕ) := hj2
        let k : ℕ+ := ⟨(j : ℕ) - 1, by omega⟩
        have hk1 : k + 1 = j := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe, PNat.one_coe]; omega)
        refine ⟨k, Finset.mem_Ico.mpr ⟨k.2, ?_⟩, hk1⟩
        exact lt_of_add_lt_add_right (hk1.symm ▸ hjm)
      · intro k hk
        have hkm : k < m := (Finset.mem_Ico.mp hk).2
        rw [smul_comm lam, smul_smul, ← pow_succ', PNat.add_coe, PNat.one_coe,
          Nat.add_sub_cancel, pnat_add_one_sub_add_one m k hkm]
    have hSum2 : lam • Semigroup.ppow a m + lam • S =
        ∑ j ∈ Finset.Ico (1 : ℕ+) (m + 1),
          Nat.choose (m : ℕ) ((j : ℕ) - 1) •
            (lam ^ (j : ℕ) • Semigroup.ppow a ((m + 1) - j)) := by
      have h1_notin : (1 : ℕ+) ∉ Finset.Ico (2 : ℕ+) (m + 1) := by
        simp only [Finset.mem_Ico, not_and]
        intro h; have h' : ((2 : ℕ+) : ℕ) ≤ ((1 : ℕ+) : ℕ) := h
        rw [PNat.val_ofNat, PNat.one_coe] at h'; omega
      have h1_sub : (m + 1) - (1 : ℕ+) = m := PNat.eq (by
        rw [pnat_sub_coe_of_lt (PNat.lt_add_left 1 m), PNat.add_coe, PNat.one_coe]; omega)
      rw [finset_Ico_pnat_insert_one m, Finset.sum_insert h1_notin, PNat.one_coe,
        Nat.sub_self, Nat.choose_zero_right, one_smul, pow_one, h1_sub, hSlam]
    have hCombine :
        (∑ j ∈ Finset.Ico (1 : ℕ+) (m + 1),
          Nat.choose (m : ℕ) (j : ℕ) • (lam ^ (j : ℕ) • Semigroup.ppow a ((m + 1) - j))) +
        (∑ j ∈ Finset.Ico (1 : ℕ+) (m + 1),
          Nat.choose (m : ℕ) ((j : ℕ) - 1) • (lam ^ (j : ℕ) • Semigroup.ppow a ((m + 1) - j))) =
        ∑ j ∈ Finset.Ico (1 : ℕ+) (m + 1),
          Nat.choose ((m + 1 : ℕ+) : ℕ) (j : ℕ) •
            (lam ^ (j : ℕ) • Semigroup.ppow a ((m + 1) - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_pos := j.pos
      have hchoose : Nat.choose (m : ℕ) (j : ℕ) + Nat.choose (m : ℕ) ((j : ℕ) - 1) =
          Nat.choose ((m + 1 : ℕ+) : ℕ) (j : ℕ) := by
        have hj_eq : (j : ℕ) = ((j : ℕ) - 1) + 1 := by omega
        rw [PNat.add_coe, PNat.one_coe, hj_eq, add_comm (Nat.choose _ _),
          Nat.choose_succ_succ, Nat.add_sub_cancel]
      rw [← add_nsmul, hchoose]
    calc (Semigroup.ppow a m + S) * a + lam • (Semigroup.ppow a m + S) + lam ^ (m : ℕ) • a
      _ = Semigroup.ppow a m * a + ((S * a + lam ^ (m : ℕ) • a) +
            (lam • Semigroup.ppow a m + lam • S)) := by
            rw [add_mul, smul_add]; abel
      _ = Semigroup.ppow a (m + 1) +
            ∑ j ∈ Finset.Ico (1 : ℕ+) (m + 1),
              Nat.choose ((m + 1 : ℕ+) : ℕ) (j : ℕ) •
                (lam ^ (j : ℕ) • Semigroup.ppow a ((m + 1) - j)) := by
            rw [← Semigroup.ppow_succ, hSum1, hSum2, hCombine]

private lemma eq_zero_of_mul_star_self_domain {K : Type*} [CommRing K] [IsDomain K] [StarRing K]
    {lam : K} (h : lam * star lam = 0) : lam = 0 := by
  rcases mul_eq_zero.mp h with rfl | hstar
  · rfl
  · exact star_eq_zero.mp hstar

/-- If $R$ is a $*$-algebra with proper involution over an involutory integral domain $K$, then
`Unitization K R` also has a proper involution. -/
scoped instance instIsProperStarUnitization {K R : Type*} [CommRing K] [IsDomain K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [IsProperStar R] [Module K R] :
    IsProperStar (Unitization K R) where
  eq_zero_of_star_mul_self_eq_zero {z} hz := by
    induction z with
    | inl_add_inr lam a =>
      have hfst : star lam * lam = 0 := by
        simpa only [Unitization.fst_mul, Unitization.fst_star, Unitization.fst_add,
          Unitization.fst_inl, Unitization.fst_inr, add_zero, Unitization.fst_zero] using
          congrArg (fun u : Unitization K R ↦ u.fst) hz
      have hlam : lam = 0 := star_mul_self_eq_zero.mp hfst
      subst hlam
      rw [Unitization.inl_zero, zero_add, ← Unitization.inr_star, ← Unitization.inr_mul,
        ← Unitization.inr_zero K, Unitization.inr_inj] at hz
      rw [star_mul_self_eq_zero.mp hz, Unitization.inl_zero, Unitization.inr_zero, add_zero]

/-- Explicit theorem alias for `instIsProperStarUnitization`. -/
theorem isProperStar_unitization {K R : Type*} [CommRing K] [IsDomain K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [IsProperStar R] [Module K R] :
    IsProperStar (Unitization K R) :=
  inferInstance

/-- If $R$ is a $*$-algebra with weakly proper involution over an involutory integral domain $K$,
then `Unitization K R` also has a weakly proper involution. -/
instance instIsWeaklyProperStarUnitization {K R : Type*} [CommRing K] [IsDomain K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [IsWeaklyProperStar R] [Module K R] [IsScalarTower K R R]
    [SMulCommClass K R R] [StarModule K R] : IsWeaklyProperStar (Unitization K R) where
  exists_ppow_eq_zero_of_mul_star_self {z} hz := by
    induction z with
    | inl_add_inr lam a =>
      have hfst : lam * star lam = 0 := by
        simpa only [Unitization.fst_mul, Unitization.fst_star, Unitization.fst_add,
          Unitization.fst_inl, Unitization.fst_inr, add_zero, Unitization.fst_zero] using
          congrArg (fun u : Unitization K R ↦ u.fst) hz
      have hlam : lam = 0 := eq_zero_of_mul_star_self_domain hfst
      subst hlam
      rw [Unitization.inl_zero, zero_add, ← Unitization.inr_star, ← Unitization.inr_mul,
        ← Unitization.inr_zero K, Unitization.inr_inj] at hz
      obtain ⟨n, hn⟩ := IsWeaklyProperStar.exists_ppow_eq_zero_of_mul_star_self hz
      exact ⟨n, by rw [Unitization.inl_zero, zero_add, inr_ppow, hn, Unitization.inr_zero]⟩

/-- Explicit theorem alias for `instIsWeaklyProperStarUnitization`. -/
theorem isWeaklyProperStar_unitization {K R : Type*} [CommRing K] [IsDomain K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [IsWeaklyProperStar R] [Module K R] [IsScalarTower K R R]
    [SMulCommClass K R R] [StarModule K R] : IsWeaklyProperStar (Unitization K R) :=
  inferInstance

end PowerAndInvolution

/-! ### 2. Projection Preservation Along `Unitization.inr` and Projection Joins -/

section ProjectionPreservation

/-- An embedded element `(e : Unitization K R)` is a $*$-projection in `Unitization K R` if and
only if $e$ is a $*$-projection in $R$. -/
@[scoped simp] theorem isStarProjection_inr_iff {K R : Type*} [CommRing K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [Module K R] {e : R} :
    IsStarProjection (e : Unitization K R) ↔ IsStarProjection e := by
  rw [isStarProjection_iff', isStarProjection_iff', ← Unitization.inr_mul, ← Unitization.inr_star,
    Unitization.inr_inj, Unitization.inr_inj]

/-- The canonical embedding `R → Unitization K R` preserves and reflects generalized right
projections at every fixed exponent `n : ℕ+`. -/
@[simp] theorem isGenRightProjAt_inr_iff {K R : Type*} [CommRing K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [Module K R] [IsScalarTower K R R] [SMulCommClass K R R]
    [StarModule K R] {a e : R} {n : ℕ+} :
    IsGenRightProjAt (a : Unitization K R) n (e : Unitization K R) ↔ IsGenRightProjAt a n e := by
  rw [isGenRightProjAt_iff, isGenRightProjAt_iff, isStarProjection_inr_iff, inr_ppow,
    ← Unitization.inr_mul, Unitization.inr_inj]
  refine and_congr_right fun he ↦ and_congr_right fun hmul ↦
    ⟨fun hann y hy ↦ ?_, fun hann z hz ↦ ?_⟩
  · have hz0 : ((Semigroup.ppow a n : R) : Unitization K R) * (y : Unitization K R) = 0 := by
      rw [← Unitization.inr_mul, hy, Unitization.inr_zero]
    have hey := hann (y : Unitization K R) hz0
    rwa [← Unitization.inr_mul, ← Unitization.inr_zero K, Unitization.inr_inj] at hey
  · induction z with
    | inl_add_inr mu b =>
      have hz_eq : Semigroup.ppow a n * b + mu • Semigroup.ppow a n = 0 := by
        rw [mul_add, ← Unitization.inr_mul, Unitization.inr_mul_inl, ← Unitization.inr_add,
          ← Unitization.inr_zero K, Unitization.inr_inj, add_comm] at hz
        exact hz
      have hcomb : Semigroup.ppow a n * (b + mu • e) = 0 := by
        rw [mul_add, mul_smul_comm, hmul, hz_eq]
      have heb : e * (b + mu • e) = 0 := hann (b + mu • e) hcomb
      rw [mul_add, mul_smul_comm, he.isIdempotentElem.eq] at heb
      rw [mul_add, ← Unitization.inr_mul, Unitization.inr_mul_inl, ← Unitization.inr_add,
        add_comm (mu • e), heb, Unitization.inr_zero]

/-- The canonical embedding `R → Unitization K R` preserves and reflects `IsGenRightProj`. -/
@[simp] theorem isGenRightProj_inr_iff {K R : Type*} [CommRing K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [Module K R] [IsScalarTower K R R] [SMulCommClass K R R]
    [StarModule K R] {a e : R} :
    IsGenRightProj (a : Unitization K R) (e : Unitization K R) ↔ IsGenRightProj a e := by
  rw [isGenRightProj_iff, isGenRightProj_iff]
  exact exists_congr fun _ ↦ isGenRightProjAt_inr_iff

/-- The canonical embedding `R → Unitization K R` preserves and reflects `IsRightProj`. -/
@[simp] theorem isRightProj_inr_iff {K R : Type*} [CommRing K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [Module K R] [IsScalarTower K R R] [SMulCommClass K R R]
    [StarModule K R] {a e : R} :
    IsRightProj (a : Unitization K R) (e : Unitization K R) ↔ IsRightProj a e := by
  rw [isRightProj_def, isRightProj_def, isGenRightProjAt_inr_iff]

/-- Every pair of bundled $*$-projections in a weakly Rickart $*$-ring possesses a least upper
bound (`IsLUB`) in `StarProjection R`, constructed explicitly as $p + \mathrm{RP}(q - q p)$. -/
theorem exists_isLUB_of_isWeaklyRickartStarRing {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsWeaklyRickartStarRing R] (p q : StarProjection R) :
    ∃ e : StarProjection R, IsLUB {p, q} e := by
  obtain ⟨d, hd⟩ := IsWeaklyRickartStarRing.exists_isRightProj ((q : R) - (q : R) * (p : R))
  obtain ⟨hd_proj, hd_mul, hd_ann⟩ := isRightProj_iff.mp hd
  have hqp_p : ((q : R) - (q : R) * (p : R)) * (p : R) = 0 := by
    rw [sub_mul, mul_assoc, p.mul_self, sub_self]
  have hdp : d * (p : R) = 0 := hd_ann (p : R) hqp_p
  have hpd : (p : R) * d = 0 := by
    simpa only [star_mul, hd_proj.isSelfAdjoint.star_eq, p.star_coe, star_zero] using
      congrArg star hdp
  have he_proj : IsStarProjection ((p : R) + d) := by
    rw [isStarProjection_iff']
    refine ⟨?_, by rw [star_add, p.star_coe, hd_proj.isSelfAdjoint.star_eq]⟩
    rw [mul_add, add_mul, add_mul, p.mul_self, hpd, hdp, hd_proj.isIdempotentElem.eq,
      add_zero, zero_add]
  refine ⟨⟨(p : R) + d, he_proj⟩, ⟨?_, fun k hk ↦ ?_⟩⟩
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def]
    have hpe : (p : R) * ((p : R) + d) = (p : R) := by rw [mul_add, p.mul_self, hpd, add_zero]
    refine ⟨hpe.symm, ?_⟩
    have hq_sub : ((q : R) - (q : R) * (p : R)) * ((p : R) + d) = (q : R) - (q : R) * (p : R) := by
      rw [mul_add, hqp_p, hd_mul, zero_add]
    rw [sub_mul, mul_assoc, hpe] at hq_sub
    exact (sub_left_inj.mp hq_sub).symm
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def] at hk
    rw [StarProjection.le_def, StarProjection.coe_mk, add_mul, ← hk.1]
    have hqp_dk : ((q : R) - (q : R) * (p : R)) * (d - d * (k : R)) = 0 := by
      rw [mul_sub, hd_mul, ← mul_assoc, hd_mul, sub_mul, ← hk.2, mul_assoc, ← hk.1, sub_self]
    have hddk : d * (d - d * (k : R)) = 0 := hd_ann (d - d * (k : R)) hqp_dk
    rw [mul_sub, hd_proj.isIdempotentElem.eq, ← mul_assoc, hd_proj.isIdempotentElem.eq,
      sub_eq_zero] at hddk
    rw [← hddk]

/-- Any two $*$-projections in a weakly Rickart $*$-ring admit a common upper bound projection
with respect to `ProjLE`. -/
theorem exists_projLE_upperBound {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsWeaklyRickartStarRing R] {p q : R} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ∃ e : R, IsStarProjection e ∧ ProjLE p e ∧ ProjLE q e := by
  obtain ⟨e, he⟩ := exists_isLUB_of_isWeaklyRickartStarRing ⟨p, hp⟩ ⟨q, hq⟩
  have hmem := he.1
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at hmem
  exact ⟨(e : R), e.isStarProjection, StarProjection.projLE_coe_iff.mpr hmem.1,
    StarProjection.projLE_coe_iff.mpr hmem.2⟩

end ProjectionPreservation

/-! ### 3. Berberian's and Thakare–Waphare's Unitification Theorems for Weakly Rickart $*$-Rings -/

section WeaklyRickartUnitification

/-- Under a proper involution, every element has the same right annihilator as $z^* z$. -/
theorem rightAnnElem_eq_rightAnnElem_star_mul_self {S : Type*} [NonUnitalRing S] [StarRing S]
    [IsProperStar S] (z : S) : rightAnnElem z = rightAnnElem (star z * z) := by
  ext w
  simp only [mem_rightAnnElem_iff]
  refine ⟨fun h ↦ by rw [mul_assoc, h, mul_zero], fun h ↦ ?_⟩
  apply star_mul_self_eq_zero.mp
  rw [star_mul, mul_assoc, ← mul_assoc (star z), h, mul_zero]

private lemma isRickartStarRing_unitization_of_selfAdjoint_kill {K R : Type*} [CommRing K]
    [IsDomain K] [StarRing K] [NonUnitalRing R] [StarRing R] [IsWeaklyRickartStarRing R]
    [Module K R] [IsScalarTower K R R] [SMulCommClass K R R] [StarModule K R]
    (hCover : ∀ (mu : K) (c : R), mu ≠ 0 → star c = c →
      ∃ e : R, IsStarProjection e ∧ c * e = c ∧ ∀ w : R, mu • w = 0 → e * w = 0 → w = 0) :
    IsRickartStarRing (Unitization K R) where
  exists_rightAnnElem_eq z := by
    induction z with
    | inl_add_inr lam a =>
      by_cases hlam : lam = 0
      · subst hlam
        rw [Unitization.inl_zero, zero_add]
        obtain ⟨e, he⟩ := IsWeaklyRickartStarRing.exists_isRightProj a
        have he_inr : IsRightProj (a : Unitization K R) (e : Unitization K R) :=
          isRightProj_inr_iff.mpr he
        have he_proj : IsStarProjection (e : Unitization K R) := he_inr.isStarProjection
        refine ⟨1 - (e : Unitization K R), he_proj.one_sub, ?_⟩
        have hann := IsGenRightProjAt.rightAnnElem_eq he_inr
        rw [Semigroup.ppow_one] at hann
        exact hann.trans (rightAnnElem_eq_range_one_sub_mul he_proj.isIdempotentElem)
      · let z0 : Unitization K R := Unitization.inl lam + (a : Unitization K R)
        rw [rightAnnElem_eq_rightAnnElem_star_mul_self z0]
        let z' : Unitization K R := star z0 * z0
        let mu : K := z'.fst
        let c : R := z'.snd
        have hmu_ne : mu ≠ 0 := by
          have hmu_eq : mu = star lam * lam := by simp [mu, z', z0]
          rw [hmu_eq]
          exact mul_ne_zero (star_ne_zero.mpr hlam) hlam
        have hc_sa : star c = c := by
          have hz'_sa : star z' = z' := by simp [z', star_mul]
          simpa only [c, Unitization.snd_star] using
            congrArg (fun u : Unitization K R ↦ u.snd) hz'_sa
        obtain ⟨e, he, hce, he_kill⟩ := hCover mu c hmu_ne hc_sa
        have hec : e * c = c := by
          simpa only [star_mul, hc_sa, he.isSelfAdjoint.star_eq] using congrArg star hce
        obtain ⟨h, hh⟩ := IsWeaklyRickartStarRing.exists_isRightProj (c + mu • e)
        have h_fix : Semigroup.ppow (c + mu • e) 1 * e = Semigroup.ppow (c + mu • e) 1 := by
          simp only [Semigroup.ppow_one, add_mul, smul_mul_assoc, hce, he.isIdempotentElem.eq]
        have hle : (⟨h, hh.isStarProjection⟩ : StarProjection R) ≤ ⟨e, he⟩ :=
          IsGenRightProjAt.le_of_ppow_mul_eq hh he le_rfl h_fix
        have heh : h = e * h := StarProjection.le_iff_mul_left.mp hle
        have hg_proj : IsStarProjection (e - h) := StarProjection.sub_isStarProjection_of_le hle
        obtain ⟨_, hh_mul, hh_ann⟩ := isRightProj_iff.mp hh
        have heg : e * (e - h) = e - h := by rw [mul_sub, he.isIdempotentElem.eq, ← heh]
        have hbg : (c + mu • e) * (e - h) = 0 := by
          rw [mul_sub, add_mul, hce, smul_mul_assoc, he.isIdempotentElem.eq, hh_mul, sub_self]
        change ∃ g, IsStarProjection g ∧ rightAnnElem z' = Set.range (g * ·)
        rw [← Unitization.inl_fst_add_inr_snd_eq z']
        refine ⟨((e - h : R) : Unitization K R), isStarProjection_inr_iff.mpr hg_proj, ?_⟩
        ext w
        simp only [mem_rightAnnElem_iff, Set.mem_range]
        refine ⟨fun hw ↦ ?_, ?_⟩
        · induction w with
          | inl_add_inr nu y =>
            have hfst : mu * nu = 0 := by
              simpa only [mu, Unitization.fst_mul, Unitization.fst_add, Unitization.fst_inl,
                Unitization.fst_inr, add_zero, Unitization.fst_zero] using
                congrArg (fun u : Unitization K R ↦ u.fst) hw
            have hnu : nu = 0 := (mul_eq_zero.mp hfst).resolve_left hmu_ne
            subst hnu
            rw [Unitization.inl_zero, zero_add] at hw ⊢
            have hy_eq : mu • y + c * y = 0 := by
              rw [add_mul, Unitization.inl_mul_inr, ← Unitization.inr_mul, ← Unitization.inr_add,
                ← Unitization.inr_zero K, Unitization.inr_inj] at hw
              exact hw
            have hey_sub : e * (y - e * y) = 0 := by
              rw [mul_sub, ← mul_assoc, he.isIdempotentElem.eq, sub_self]
            have hmuy_sub : mu • (y - e * y) = 0 := by
              have he_hy : mu • (e * y) + c * y = 0 := by
                have h0 : e * (mu • y + c * y) = 0 := by rw [hy_eq, mul_zero]
                rwa [mul_add, mul_smul_comm, ← mul_assoc, hec] at h0
              rw [smul_sub]
              calc mu • y - mu • (e * y)
                _ = (mu • y + c * y) - (mu • (e * y) + c * y) := by abel
                _ = 0 := by rw [hy_eq, he_hy, sub_self]
            have hey : e * y = y := (sub_eq_zero.mp (he_kill (y - e * y) hmuy_sub hey_sub)).symm
            have hhy : h * y = 0 :=
              hh_ann y (by rw [add_mul, smul_mul_assoc, hey, add_comm, hy_eq])
            exact ⟨(y : Unitization K R),
              by rw [← Unitization.inr_mul, sub_mul, hey, hhy, sub_zero]⟩
        · rintro ⟨v, rfl⟩
          rw [← mul_assoc]
          have hzg : (Unitization.inl mu + (c : Unitization K R)) *
              ((e - h : R) : Unitization K R) = 0 := by
            rw [add_mul, Unitization.inl_mul_inr, ← Unitization.inr_mul, ← Unitization.inr_add]
            have hbg' : mu • (e - h) + c * (e - h) = 0 := by
              rwa [add_mul, smul_mul_assoc, heg, add_comm] at hbg
            rw [hbg', Unitization.inr_zero]
          rw [hzg, zero_mul]

/-- Berberian's unitification instance: if $R$ is a weakly Rickart $*$-ring that is a torsion-free
$*$-algebra over an involutory integral domain $K$, then `Unitization K R` is a Rickart
$*$-ring. -/
instance instIsRickartStarRingUnitization {K R : Type*} [CommRing K] [IsDomain K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [IsWeaklyRickartStarRing R] [Module K R] [IsScalarTower K R R]
    [SMulCommClass K R R] [StarModule K R] [Module.IsTorsionFree K R] :
    IsRickartStarRing (Unitization K R) :=
  isRickartStarRing_unitization_of_selfAdjoint_kill fun _ c hmu _ ↦ by
    obtain ⟨e₀, he₀⟩ := IsWeaklyRickartStarRing.exists_isRightProj c
    obtain ⟨he₀_proj, hce₀, _⟩ := isRightProj_iff.mp he₀
    exact ⟨e₀, he₀_proj, hce₀, fun _ hw _ ↦ (smul_eq_zero.mp hw).resolve_left hmu⟩

/-- Berberian's unitification theorem: if $R$ is a weakly Rickart $*$-ring and a torsion-free
$*$-algebra over an involutory integral domain $K$, then `Unitization K R` is a Rickart $*$-ring
and `Unitization.inrNonUnitalStarAlgHom K R` embeds $R$ injectively with preservation and
reflection of right projections. -/
theorem berberian_unitification (K R : Type*) [CommRing K] [IsDomain K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [IsWeaklyRickartStarRing R] [Module K R] [IsScalarTower K R R]
    [SMulCommClass K R R] [StarModule K R] [Module.IsTorsionFree K R] :
    IsRickartStarRing (Unitization K R) ∧
      Function.Injective (Unitization.inrNonUnitalStarAlgHom K R) ∧
      ∀ a e : R, IsRightProj a e ↔
        IsRightProj (Unitization.inrNonUnitalStarAlgHom K R a)
          (Unitization.inrNonUnitalStarAlgHom K R e) :=
  ⟨inferInstance, Unitization.inr_injective, fun _ _ ↦ isRightProj_inr_iff.symm⟩

/-- Thakare–Waphare's unitification criterion on `Unitization K R`: if $R$ is a weakly Rickart
$*$-algebra over an involutory integral domain $K$ such that for every nonzero $\lambda \in K$
there exists a projection $e_\lambda \in R$ bounding the left projections of all $\lambda$-torsion
elements of $R$, then `Unitization K R` is a Rickart $*$-ring. -/
theorem isRickartStarRing_unitization_of_lp_bound {K R : Type*} [CommRing K] [IsDomain K]
    [StarRing K] [NonUnitalRing R] [StarRing R] [IsWeaklyRickartStarRing R] [Module K R]
    [IsScalarTower K R R] [SMulCommClass K R R] [StarModule K R]
    (hBound : ∀ lam : K, lam ≠ 0 → ∃ eLam : R, IsStarProjection eLam ∧
      ∀ x f : R, lam • x = 0 → IsLeftProj x f → ProjLE f eLam) :
    IsRickartStarRing (Unitization K R) :=
  isRickartStarRing_unitization_of_selfAdjoint_kill fun mu c hmu _ ↦ by
    obtain ⟨e₀, he₀⟩ := IsWeaklyRickartStarRing.exists_isRightProj c
    obtain ⟨he₀_proj, hce₀, _⟩ := isRightProj_iff.mp he₀
    obtain ⟨eMu, heMu_proj, hMu_bound⟩ := hBound mu hmu
    obtain ⟨e, he_proj, hle₀, hleMu⟩ := exists_projLE_upperBound he₀_proj heMu_proj
    refine ⟨e, he_proj, by rw [← hce₀, mul_assoc, ← (projLE_iff.mp hle₀).2.2],
      fun w hmw hew ↦ ?_⟩
    obtain ⟨f, hf⟩ := IsWeaklyRickartStarRing.exists_isLeftProj w
    have hfleMu : ProjLE f eMu := hMu_bound w f hmw hf
    have hf_proj : IsStarProjection f := (projLE_iff.mp hfleMu).1
    have hfe : (⟨f, hf_proj⟩ : StarProjection R) ≤ ⟨e, he_proj⟩ :=
      le_trans ((StarProjection.mk_le_mk hf_proj heMu_proj).mpr (projLE_iff.mp hfleMu).2.2)
        ((StarProjection.mk_le_mk heMu_proj he_proj).mpr (projLE_iff.mp hleMu).2.2)
    have hfe_eq : f = f * e := StarProjection.le_def.mp hfe
    calc w = f * w := (isLeftProj_iff.mp hf).2.1.symm
      _ = (f * e) * w := by rw [← hfe_eq]
      _ = f * (e * w) := mul_assoc f e w
      _ = 0 := by rw [hew, mul_zero]

/-- Thakare–Waphare's unitification theorem: under the $\mathrm{LP}$-upper-bound hypothesis on
nonzero scalars $\lambda \in K$, `Unitization K R` is a Rickart $*$-ring and
`Unitization.inrNonUnitalStarAlgHom K R` embeds $R$ injectively with preservation and reflection of
right projections. -/
theorem thakare_waphare_unitification {K R : Type*} [CommRing K] [IsDomain K] [StarRing K]
    [NonUnitalRing R] [StarRing R] [IsWeaklyRickartStarRing R] [Module K R]
    [IsScalarTower K R R] [SMulCommClass K R R] [StarModule K R]
    (hBound : ∀ lam : K, lam ≠ 0 → ∃ eLam : R, IsStarProjection eLam ∧
      ∀ x f : R, lam • x = 0 → IsLeftProj x f → ProjLE f eLam) :
    IsRickartStarRing (Unitization K R) ∧
      Function.Injective (Unitization.inrNonUnitalStarAlgHom K R) ∧
      ∀ a e : R, IsRightProj a e ↔
        IsRightProj (Unitization.inrNonUnitalStarAlgHom K R a)
          (Unitization.inrNonUnitalStarAlgHom K R e) :=
  ⟨isRickartStarRing_unitization_of_lp_bound hBound, Unitization.inr_injective,
    fun _ _ ↦ isRightProj_inr_iff.symm⟩

end WeaklyRickartUnitification

/-! ### 4. Finitely Supported Direct Sums and the Dyadic Torsion Counterexample -/

section DyadicCounterexample

/-- Non-unital $*$-subalgebra of finitely supported dependent functions in $\prod_i A_i$. -/
def finitelySupportedSubalgebra (K : Type*) {ι : Type*} (A : ι → Type*)
    [CommRing K] [∀ i, NonUnitalRing (A i)] [∀ i, StarRing (A i)]
    [∀ i, Module K (A i)] :
    NonUnitalStarSubalgebra K (∀ i, A i) where
  carrier := {f : ∀ i, A i | {i : ι | f i ≠ 0}.Finite}
  mul_mem' {a b} ha _ := by
    refine ha.subset fun i hi ha0 ↦ hi ?_
    change (a * b) i ≠ 0 at hi; simp [ha0] at hi
  add_mem' {a b} ha hb := by
    refine (ha.union hb).subset fun i hi ↦ ?_
    change (a + b) i ≠ 0 at hi
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at h
    exact hi (by simp [h.1, h.2])
  zero_mem' := Set.finite_empty.subset fun _ hi ↦ hi rfl
  smul_mem' c {a} ha := by
    refine ha.subset fun i hi ha0 ↦ hi ?_
    change (c • a) i ≠ 0 at hi; simp [ha0] at hi
  star_mem' {a} ha := by
    refine ha.subset fun i hi ha0 ↦ hi ?_
    change (star a) i ≠ 0 at hi; simp [ha0] at hi

/-- Membership in `finitelySupportedSubalgebra K A` holds iff only finitely many coordinates are
nonzero. -/
@[simp] theorem mem_finitelySupportedSubalgebra_iff {K : Type*} {ι : Type*} {A : ι → Type*}
    [CommRing K] [∀ i, NonUnitalRing (A i)] [∀ i, StarRing (A i)]
    [∀ i, Module K (A i)] {f : ∀ i, A i} :
    f ∈ finitelySupportedSubalgebra K A ↔ {i : ι | f i ≠ 0}.Finite := Iff.rfl

private lemma mem_finitelySupported_single {K : Type*} {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [CommRing K] [∀ i, NonUnitalRing (A i)] [∀ i, StarRing (A i)]
    [∀ i, Module K (A i)] (i : ι) (v : A i) :
    Pi.single i v ∈ finitelySupportedSubalgebra K A := by
  rw [mem_finitelySupportedSubalgebra_iff]
  refine (Set.finite_singleton i).subset fun j hj ↦ ?_
  by_contra hji
  exact hj (Pi.single_eq_of_ne hji v)

/-- The $k$-th dyadic torsion factor $\mathbb{Z}/2^k\mathbb{Z}$ ($k \in \mathbb{N}_+$) equipped
with its commutative ring structure and identity involution. -/
def DyadicTorsionFactor (k : ℕ+) : Type := ZMod (2 ^ (k : ℕ))

/-- Commutative ring structure on `DyadicTorsionFactor k`. -/
instance instCommRingDyadicTorsionFactor (k : ℕ+) : CommRing (DyadicTorsionFactor k) :=
  inferInstanceAs (CommRing (ZMod (2 ^ (k : ℕ))))

/-- Decidable equality on `DyadicTorsionFactor k`. -/
instance instDecidableEqDyadicTorsionFactor (k : ℕ+) : DecidableEq (DyadicTorsionFactor k) :=
  inferInstanceAs (DecidableEq (ZMod (2 ^ (k : ℕ))))

/-- Identity $*$-ring structure on `DyadicTorsionFactor k`. -/
instance instStarRingDyadicTorsionFactor (k : ℕ+) : StarRing (DyadicTorsionFactor k) :=
  starRingOfComm

/-- Trivial-star instance on `DyadicTorsionFactor k`. -/
instance instTrivialStarDyadicTorsionFactor (k : ℕ+) : TrivialStar (DyadicTorsionFactor k) :=
  ⟨fun _ ↦ rfl⟩

/-- Canonical ring isomorphism between `DyadicTorsionFactor k` and `ZMod (2 ^ (k : ℕ))`. -/
def dyadicTorsionFactorEquiv (k : ℕ+) : DyadicTorsionFactor k ≃+* ZMod (2 ^ (k : ℕ)) :=
  RingEquiv.refl _

private lemma dyadic_even_pow_eq_zero {k : ℕ+} {x : ZMod (2 ^ (k : ℕ))}
    (heven : 2 ∣ x.val) {N : ℕ} (hkN : (k : ℕ) ≤ N) : x ^ N = 0 := by
  obtain ⟨q, hq⟩ := heven
  have hdvd : 2 ^ (k : ℕ) ∣ x.val ^ N := by
    rw [hq, mul_pow]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hkN) (q ^ N)
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact hdvd

private lemma dyadic_odd_isUnit {k : ℕ+} {x : ZMod (2 ^ (k : ℕ))} (hodd : ¬ 2 ∣ x.val) :
    IsUnit x := by
  have hcop2 : Nat.Coprime x.val 2 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_iff_coprime x.val (2 ^ (k : ℕ))).mpr (hcop2.pow_right (k : ℕ))

private lemma dyadic_isIdempotentElem_eq_zero_or_one {k : ℕ+} {e : ZMod (2 ^ (k : ℕ))}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  by_cases heven : 2 ∣ e.val
  · refine Or.inl ?_
    have hpow_eq : e ^ (k : ℕ) = e :=
      (Semigroup.ppow_eq_pow e k).symm.trans (Semigroup.IsIdempotentElem.ppow_eq he k)
    exact hpow_eq.symm.trans (dyadic_even_pow_eq_zero heven le_rfl)
  · have hu : IsUnit e := dyadic_odd_isUnit heven
    have hsub : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    exact Or.inr (sub_eq_zero.mp ((hu.mul_right_eq_zero).mp hsub))

private lemma dyadic_half_period_ne_zero (k : ℕ+) :
    ((2 ^ ((k : ℕ) - 1) : ℕ) : ZMod (2 ^ (k : ℕ))) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hk_pos := k.pos
  have hpos : 0 < 2 ^ ((k : ℕ) - 1) := by positivity
  have hlt : 2 ^ ((k : ℕ) - 1) < 2 ^ (k : ℕ) := Nat.pow_lt_pow_right (by omega) (by omega)
  exact Nat.not_dvd_of_pos_of_lt hpos hlt h

private lemma dyadic_even_ppow_mul_half_period {k n : ℕ+} {x : ZMod (2 ^ (k : ℕ))}
    (heven : 2 ∣ x.val) :
    x ^ (n : ℕ) * ((2 ^ ((k : ℕ) - 1) : ℕ) : ZMod (2 ^ (k : ℕ))) = 0 := by
  obtain ⟨q, hq⟩ := heven
  have hk_pos := k.pos
  have hn_pos := n.pos
  have hx_mul : x * ((2 ^ ((k : ℕ) - 1) : ℕ) : ZMod (2 ^ (k : ℕ))) = 0 := by
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hq]
    have hexp : 1 + ((k : ℕ) - 1) = (k : ℕ) := by omega
    refine ⟨q, ?_⟩
    calc 2 * q * 2 ^ ((k : ℕ) - 1) = (2 ^ 1 * 2 ^ ((k : ℕ) - 1)) * q := by ring
      _ = 2 ^ (k : ℕ) * q := by rw [← pow_add, hexp]
  have hn_eq : (n : ℕ) = ((n : ℕ) - 1) + 1 := by omega
  rw [hn_eq, pow_succ, mul_assoc, hx_mul, mul_zero]

/-- The direct sum $\bigoplus_{k \in \mathbb{N}_+} \mathbb{Z}/2^k\mathbb{Z}$ as a non-unital
commutative $*$-algebra over $\mathbb{Z}$. -/
abbrev DyadicTorsionDirectSum : Type := finitelySupportedSubalgebra ℤ DyadicTorsionFactor

private lemma coe_ppow_dyadic (x : DyadicTorsionDirectSum) (n : ℕ+) (k : ℕ+) :
    ((Semigroup.ppow x n : DyadicTorsionDirectSum) : ∀ j : ℕ+, DyadicTorsionFactor j) k =
      (x.1 k) ^ (n : ℕ) := by
  rw [coe_ppow_subalgebra, Semigroup.ppow_eq_pow, Pi.pow_apply]

/-- `DyadicTorsionDirectSum` is a generalized weakly Rickart $*$-ring. -/
instance instIsGenWeaklyRickartStarRingDyadicTorsion :
    IsGenWeaklyRickartStarRing DyadicTorsionDirectSum where
  exists_isGenRightProj x := by
    classical
    have hx_fin : {k : ℕ+ | x.1 k ≠ 0}.Finite := mem_finitelySupportedSubalgebra_iff.mp x.2
    let S : Finset ℕ+ := hx_fin.toFinset
    let N : ℕ+ := S.sup id
    let eFun : ∀ k : ℕ+, DyadicTorsionFactor k := fun k ↦
      if 2 ∣ (dyadicTorsionFactorEquiv k (x.1 k)).val then 0 else 1
    have he_mem : eFun ∈ finitelySupportedSubalgebra ℤ DyadicTorsionFactor := by
      rw [mem_finitelySupportedSubalgebra_iff]
      refine hx_fin.subset fun k hk hx0 ↦ hk ?_
      have hval0 : (dyadicTorsionFactorEquiv k (x.1 k)).val = 0 := by
        rw [hx0, map_zero, ZMod.val_zero]
      simp [eFun, hval0]
    let e : DyadicTorsionDirectSum := ⟨eFun, he_mem⟩
    have he_proj : IsStarProjection e := by
      rw [isStarProjection_subtype_iff, isStarProjection_iff']
      refine ⟨funext fun k ↦ ?_, star_trivial eFun⟩
      change eFun k * eFun k = eFun k; dsimp only [eFun]; split_ifs <;> simp
    refine ⟨e, N, isGenRightProjAt_iff.mpr ⟨he_proj, ?_, fun y hy ↦ ?_⟩⟩
    · apply Subtype.ext; funext k
      change ((Semigroup.ppow x N : DyadicTorsionDirectSum) : ∀ j, _) k * eFun k =
        ((Semigroup.ppow x N : DyadicTorsionDirectSum) : ∀ j, _) k
      rw [coe_ppow_dyadic]
      by_cases hx0 : x.1 k = 0
      · rw [hx0, zero_pow N.ne_zero, zero_mul]
      · have hkN : (k : ℕ) ≤ (N : ℕ) := Finset.le_sup (f := id) (hx_fin.mem_toFinset.mpr hx0)
        dsimp only [eFun]
        split_ifs with heven
        · have h0 : x.1 k ^ (N : ℕ) = 0 := dyadic_even_pow_eq_zero heven hkN
          rw [h0, mul_zero]
        · exact mul_one _
    · apply Subtype.ext; funext k
      change eFun k * y.1 k = 0
      dsimp only [eFun]
      split_ifs with heven
      · exact zero_mul _
      · rw [one_mul]
        have hyk : (x.1 k) ^ (N : ℕ) * y.1 k = 0 := by
          have h := congrFun (congrArg Subtype.val hy) k
          simpa only [MulMemClass.coe_mul, Pi.mul_apply, ZeroMemClass.coe_zero, Pi.zero_apply,
            coe_ppow_dyadic] using h
        have hu : IsUnit ((dyadicTorsionFactorEquiv k (x.1 k)) ^ (N : ℕ)) :=
          (dyadic_odd_isUnit heven).pow (N : ℕ)
        exact (hu.mul_right_eq_zero).mp hyk

/-- For every nonzero integer $\lambda \in \mathbb{Z}$, there exists a $*$-projection
$e_\lambda \in \mathrm{DyadicTorsionDirectSum}$ bounding $\mathrm{GRP}(x)$ for every $x$ with
$\lambda \cdot x = 0$. -/
theorem dyadicTorsion_grp_upperBound (lam : ℤ) (hlam : lam ≠ 0) :
    ∃ eLam : DyadicTorsionDirectSum, IsStarProjection eLam ∧
      ∀ x p : DyadicTorsionDirectSum, lam • x = 0 → IsGenRightProj x p → ProjLE p eLam := by
  classical
  let M : ℕ+ := ⟨lam.natAbs, Int.natAbs_pos.mpr hlam⟩
  let eFun : ∀ k : ℕ+, DyadicTorsionFactor k := fun k ↦ if k ≤ M then 1 else 0
  have he_mem : eFun ∈ finitelySupportedSubalgebra ℤ DyadicTorsionFactor := by
    rw [mem_finitelySupportedSubalgebra_iff]
    refine (Finset.Icc (1 : ℕ+) M).finite_toSet.subset fun k hk ↦ ?_
    simp only [Finset.coe_Icc, Set.mem_Icc]
    refine ⟨k.2, ?_⟩
    by_contra hkM
    exact hk (by simp [eFun, hkM])
  let eLam : DyadicTorsionDirectSum := ⟨eFun, he_mem⟩
  have heLam_proj : IsStarProjection eLam := by
    rw [isStarProjection_subtype_iff, isStarProjection_iff']
    refine ⟨funext fun k ↦ ?_, star_trivial eFun⟩
    change eFun k * eFun k = eFun k; dsimp only [eFun]; split_ifs <;> simp
  refine ⟨eLam, heLam_proj, fun x p hlx hgrp ↦ ?_⟩
  obtain ⟨n, hn⟩ := isGenRightProj_iff.mp hgrp
  obtain ⟨hp_proj, _, hp_ann⟩ := isGenRightProjAt_iff.mp hn
  rw [projLE_iff]
  refine ⟨hp_proj, heLam_proj, Subtype.ext <| funext fun k ↦ ?_⟩
  change p.1 k = p.1 k * eFun k
  dsimp only [eFun]
  split_ifs with hkM
  · exact (mul_one (p.1 k)).symm
  · rw [mul_zero]
    have hpk_idem : IsIdempotentElem (dyadicTorsionFactorEquiv k (p.1 k)) :=
      congrFun (isStarProjection_subtype_iff.mp hp_proj).isIdempotentElem.eq k
    rcases dyadic_isIdempotentElem_eq_zero_or_one hpk_idem with hp0 | hp1
    · exact hp0
    · exfalso
      have hk_gt : (M : ℕ) < (k : ℕ) := lt_of_not_ge hkM
      by_cases heven : 2 ∣ (dyadicTorsionFactorEquiv k (x.1 k)).val
      · let hVal : DyadicTorsionFactor k :=
          (dyadicTorsionFactorEquiv k).symm ((2 ^ ((k : ℕ) - 1) : ℕ) : ZMod (2 ^ (k : ℕ)))
        let y : DyadicTorsionDirectSum := ⟨Pi.single k hVal, mem_finitelySupported_single k hVal⟩
        have hxny : Semigroup.ppow x n * y = 0 := by
          apply Subtype.ext; funext j
          change ((Semigroup.ppow x n : DyadicTorsionDirectSum) : ∀ i, _) j *
            Pi.single k hVal j = 0
          rw [coe_ppow_dyadic]
          by_cases hjk : j = k
          · subst hjk; rw [Pi.single_eq_same]; exact dyadic_even_ppow_mul_half_period heven
          · rw [Pi.single_eq_of_ne hjk, mul_zero]
        have hpk_mul : p.1 k * hVal = 0 := by
          have h := congrFun (congrArg Subtype.val (hp_ann y hxny)) k
          simpa only [MulMemClass.coe_mul, Pi.mul_apply, ZeroMemClass.coe_zero, Pi.zero_apply,
            y, Pi.single_eq_same] using h
        have hp1' : p.1 k = 1 := hp1
        rw [hp1', one_mul] at hpk_mul
        exact dyadic_half_period_ne_zero k hpk_mul
      · have hu : IsUnit (dyadicTorsionFactorEquiv k (x.1 k)) := dyadic_odd_isUnit heven
        have hlxk : (lam : ZMod (2 ^ (k : ℕ))) * dyadicTorsionFactorEquiv k (x.1 k) = 0 := by
          have h := congrFun (congrArg Subtype.val hlx) k
          change lam • x.1 k = 0 at h; rwa [zsmul_eq_mul] at h
        have hlam_cast : (lam : ZMod (2 ^ (k : ℕ))) = 0 := (hu.mul_left_eq_zero).mp hlxk
        have hnatAbs_cast : ((lam.natAbs : ℕ) : ZMod (2 ^ (k : ℕ))) = 0 := by
          rcases Int.natAbs_eq lam with hpos | hneg
          · have hcast := congrArg (Int.cast (R := ZMod (2 ^ (k : ℕ)))) hpos
            simpa only [Int.cast_natCast, hlam_cast] using hcast.symm
          · have hcast := congrArg (Int.cast (R := ZMod (2 ^ (k : ℕ)))) hneg
            rw [hlam_cast, Int.cast_neg, Int.cast_natCast, eq_comm, neg_eq_zero] at hcast
            exact hcast
        have hdvd : 2 ^ (k : ℕ) ∣ lam.natAbs :=
          (ZMod.natCast_eq_zero_iff lam.natAbs (2 ^ (k : ℕ))).mp hnatAbs_cast
        have hle_abs : 2 ^ (k : ℕ) ≤ lam.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hlam) hdvd
        have hlt_abs : lam.natAbs < 2 ^ (k : ℕ) :=
          lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) hk_gt)
        omega

private lemma ppow_two_nsmul_unity {S : Type*} [NonUnitalRing S] {u : S}
    (hu : ∀ s : S, u * s = s ∧ s * u = s) (n : ℕ+) :
    Semigroup.ppow ((2 : ℕ) • u) n = (2 ^ (n : ℕ)) • u := by
  induction n using PNat.recOn with
  | one => simp
  | succ m ih =>
    rw [Semigroup.ppow_succ, ih, smul_mul_assoc, mul_smul_comm, (hu u).1, ← mul_nsmul,
      PNat.add_coe, PNat.one_coe, pow_succ, mul_comm 2 (2 ^ (m : ℕ))]

/-- No injective non-unital ring homomorphism exists from `DyadicTorsionDirectSum` into any
generalized Rickart $*$-ring $S$ (even without requiring $*$-preservation or $\mathrm{GRP}$
preservation). -/
theorem not_exists_embedding_genRickartStarRing_of_dyadicTorsion :
    ¬ ∃ (S : Type _) (_ : NonUnitalRing S) (_ : StarRing S) (_ : IsGenRickartStarRing S)
        (ι : DyadicTorsionDirectSum →ₙ+* S), Function.Injective ι := by
  classical
  rintro ⟨S, _, _, _, ι, hι⟩
  obtain ⟨u, _, hu⟩ := exists_unity_of_isGenRickartStarRing S
  obtain ⟨n, g, hg, hEq⟩ := IsGenRickartStarRing.exists_ppow_rightAnnElem_eq ((2 : ℕ) • u)
  rw [ppow_two_nsmul_unity hu n] at hEq
  have hg_mem : g ∈ rightAnnElem ((2 ^ (n : ℕ)) • u) := hEq ▸ ⟨u, (hu g).2⟩
  have h2ng : (2 ^ (n : ℕ)) • g = 0 := by
    rwa [mem_rightAnnElem_iff, smul_mul_assoc, (hu g).1] at hg_mem
  let k : ℕ+ := n + 1
  let w : DyadicTorsionDirectSum :=
    ⟨Pi.single k 1, mem_finitelySupported_single (A := DyadicTorsionFactor) k 1⟩
  have h2n1_w : (2 ^ ((n : ℕ) + 1)) • w = 0 := by
    apply Subtype.ext; funext j
    change (2 ^ ((n : ℕ) + 1)) • (Pi.single (M := DyadicTorsionFactor) k 1 j) = 0
    by_cases hjk : j = k
    · subst hjk; rw [Pi.single_eq_same, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
    · rw [Pi.single_eq_of_ne hjk, smul_zero]
  have h2w_mem : ι ((2 : ℕ) • w) ∈ rightAnnElem ((2 ^ (n : ℕ)) • u) := by
    rw [mem_rightAnnElem_iff, smul_mul_assoc, (hu _).1, ← map_nsmul, ← mul_nsmul,
      mul_comm 2 (2 ^ (n : ℕ)), ← pow_succ, h2n1_w, map_zero]
  have hg_fix : g * ι ((2 : ℕ) • w) = ι ((2 : ℕ) • w) := by
    rw [hEq] at h2w_mem
    obtain ⟨v, hv⟩ := h2w_mem
    rw [← hv, ← mul_assoc, hg.isIdempotentElem.eq]
  have hn_pos := n.pos
  have hn_eq : ((n : ℕ) - 1) + 1 = (n : ℕ) := by omega
  have h_img_zero : ι ((2 ^ (n : ℕ)) • w) = 0 := by
    calc ι ((2 ^ (n : ℕ)) • w)
      _ = (2 * 2 ^ ((n : ℕ) - 1)) • ι w := by rw [map_nsmul, ← pow_succ', hn_eq]
      _ = (2 ^ ((n : ℕ) - 1)) • ι ((2 : ℕ) • w) := by rw [mul_nsmul, ← map_nsmul ι 2 w]
      _ = (2 ^ ((n : ℕ) - 1)) • (g * ((2 : ℕ) • ι w)) := by
            conv_lhs => rw [← hg_fix]
            rw [map_nsmul ι 2 w]
      _ = (2 * 2 ^ ((n : ℕ) - 1)) • (g * ι w) := by rw [mul_smul_comm, ← mul_nsmul]
      _ = ((2 ^ (n : ℕ)) • g) * ι w := by rw [← pow_succ', hn_eq, smul_mul_assoc]
      _ = 0 := by rw [h2ng, zero_mul]
  have hw_2n : (2 ^ (n : ℕ)) • w = 0 := hι (h_img_zero.trans (map_zero ι).symm)
  have hcoord : ((2 ^ (n : ℕ) : ℕ) : ZMod (2 ^ ((n : ℕ) + 1))) = 0 := by
    have h := congrFun (congrArg Subtype.val hw_2n) k
    change (2 ^ (n : ℕ)) • (Pi.single (M := DyadicTorsionFactor) k 1 k) = 0 at h
    rwa [Pi.single_eq_same, nsmul_eq_mul, mul_one] at h
  have hdvd : 2 ^ ((n : ℕ) + 1) ∣ 2 ^ (n : ℕ) := (ZMod.natCast_eq_zero_iff _ _).mp hcoord
  have hpos : 0 < 2 ^ (n : ℕ) := by positivity
  have hlt : 2 ^ (n : ℕ) < 2 ^ ((n : ℕ) + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd

/-- In particular, `Unitization ℤ DyadicTorsionDirectSum` is not a generalized Rickart $*$-ring. -/
theorem not_isGenRickartStarRing_unitization_dyadicTorsion :
    ¬ IsGenRickartStarRing (Unitization ℤ DyadicTorsionDirectSum) := by
  intro hGen
  let ι : DyadicTorsionDirectSum →ₙ+* Unitization ℤ DyadicTorsionDirectSum :=
    { toFun := (↑)
      map_mul' := Unitization.inr_mul ℤ
      map_zero' := Unitization.inr_zero ℤ
      map_add' := Unitization.inr_add ℤ }
  exact not_exists_embedding_genRickartStarRing_of_dyadicTorsion
    ⟨Unitization ℤ DyadicTorsionDirectSum, inferInstance, inferInstance, hGen, ι,
      Unitization.inr_injective⟩

/-- Bundled counterexample statement witnessing that `DyadicTorsionDirectSum` over $K = \mathbb{Z}$
satisfies all hypotheses of the unamended generalized unitification theorem while admitting no
injective non-unital ring homomorphism into any generalized Rickart $*$-ring. -/
theorem counterexample_unitification_genWeaklyRickart :
    IsGenWeaklyRickartStarRing DyadicTorsionDirectSum ∧
      (∀ lam : ℤ, lam ≠ 0 → ∃ eLam : DyadicTorsionDirectSum, IsStarProjection eLam ∧
        ∀ x p : DyadicTorsionDirectSum, lam • x = 0 → IsGenRightProj x p → ProjLE p eLam) ∧
      ¬ IsGenRickartStarRing (Unitization ℤ DyadicTorsionDirectSum) ∧
      ¬ ∃ (S : Type _) (_ : NonUnitalRing S) (_ : StarRing S) (_ : IsGenRickartStarRing S)
          (ι : DyadicTorsionDirectSum →ₙ+* S), Function.Injective ι :=
  ⟨inferInstance, dyadicTorsion_grp_upperBound,
    not_isGenRickartStarRing_unitization_dyadicTorsion,
    not_exists_embedding_genRickartStarRing_of_dyadicTorsion⟩

end DyadicCounterexample

/-! ### 5. Repaired Generalized Unitification Theorem and Concrete Non-Vacuity Witnesses -/

section RepairedGeneralizedUnitification

private lemma add_pow_pnat_of_mul_eq_zero {S : Type*} [Ring S] {u v : S}
    (huv : u * v = 0) (hvu : v * u = 0) (n : ℕ+) :
    (u + v) ^ (n : ℕ) = u ^ (n : ℕ) + v ^ (n : ℕ) := by
  induction n using PNat.recOn with
  | one => simp
  | succ k ih =>
    have hk_eq : (k : ℕ) = ((k : ℕ) - 1) + 1 := by have := k.pos; omega
    have hukv : u ^ (k : ℕ) * v = 0 := by rw [hk_eq, pow_succ, mul_assoc, huv, mul_zero]
    have hvku : v ^ (k : ℕ) * u = 0 := by rw [hk_eq, pow_succ, mul_assoc, hvu, mul_zero]
    rw [PNat.add_coe, PNat.one_coe, pow_succ, ih, add_mul, mul_add, mul_add, ← pow_succ,
      ← pow_succ, hukv, hvku, add_zero, zero_add]

private lemma corner_ppow_mul_eq {R : Type*} [NonUnitalRing R] {e b : R}
    (heb : e * b = b) (hbe : b * e = b) (n : ℕ+) :
    e * Semigroup.ppow b n = Semigroup.ppow b n ∧ Semigroup.ppow b n * e = Semigroup.ppow b n := by
  induction n using PNat.recOn with
  | one => simp [heb, hbe]
  | succ k ih =>
    rw [Semigroup.ppow_succ]
    exact ⟨by rw [← mul_assoc, ih.1], by rw [mul_assoc, hbe]⟩

/-- If $R$ is a generalized weakly Rickart $*$-ring that is a torsion-free $*$-algebra over an
involutory integral domain $K$ and every element of $R$ lies in a $*$-projection corner
($\forall a \in R,\, \exists e \in R,\, e^* = e = e^2 \wedge e a = a \wedge a e = a$), then
`Unitization K R` is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_unitization_of_exists_corner {K R : Type*} [CommRing K] [IsDomain K]
    [StarRing K] [NonUnitalRing R] [StarRing R] [IsGenWeaklyRickartStarRing R] [Module K R]
    [IsScalarTower K R R] [SMulCommClass K R R] [StarModule K R] [Module.IsTorsionFree K R]
    (hCorner : ∀ a : R, ∃ e : R, IsStarProjection e ∧ e * a = a ∧ a * e = a) :
    IsGenRickartStarRing (Unitization K R) where
  exists_ppow_rightAnnElem_eq z := by
    induction z with
    | inl_add_inr lam a =>
      by_cases hlam : lam = 0
      · subst hlam
        rw [Unitization.inl_zero, zero_add]
        obtain ⟨e, n, hn⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj a
        have hn_inr : IsGenRightProjAt (a : Unitization K R) n (e : Unitization K R) :=
          isGenRightProjAt_inr_iff.mpr hn
        have he_proj : IsStarProjection (e : Unitization K R) := hn_inr.isStarProjection
        refine ⟨n, 1 - (e : Unitization K R), he_proj.one_sub, ?_⟩
        exact hn_inr.rightAnnElem_eq.trans
          (rightAnnElem_eq_range_one_sub_mul he_proj.isIdempotentElem)
      · obtain ⟨e, he, hea, hae⟩ := hCorner a
        let b : R := a + lam • e
        have heb : e * b = b := by
          rw [mul_add, mul_smul_comm, hea, he.isIdempotentElem.eq]
        have hbe : b * e = b := by
          rw [add_mul, smul_mul_assoc, hae, he.isIdempotentElem.eq]
        obtain ⟨h, n, hh⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj b
        obtain ⟨heb_n, hbe_n⟩ := corner_ppow_mul_eq heb hbe n
        have hle : (⟨h, hh.isStarProjection⟩ : StarProjection R) ≤ ⟨e, he⟩ :=
          hh.le_of_ppow_mul_eq he le_rfl hbe_n
        have heh : h = e * h := StarProjection.le_iff_mul_left.mp hle
        have hg_proj : IsStarProjection (e - h) := StarProjection.sub_isStarProjection_of_le hle
        let q : Unitization K R := 1 - (e : Unitization K R)
        have hq_idem : IsIdempotentElem q :=
          (isStarProjection_inr_iff (K := K).mpr he).one_sub.isIdempotentElem
        have hbq : (b : Unitization K R) * q = 0 := by
          rw [mul_sub, mul_one, ← Unitization.inr_mul, hbe, sub_self]
        have hqb : q * (b : Unitization K R) = 0 := by
          rw [sub_mul, one_mul, ← Unitization.inr_mul, heb, sub_self]
        have huv : (b : Unitization K R) * (Unitization.inl lam * q) = 0 := by
          have hcomm : (b : Unitization K R) * Unitization.inl lam =
              Unitization.inl lam * (b : Unitization K R) := by
            rw [Unitization.inr_mul_inl, Unitization.inl_mul_inr]
          rw [← mul_assoc, hcomm, mul_assoc, hbq, mul_zero]
        have hvu : (Unitization.inl lam * q) * (b : Unitization K R) = 0 := by
          rw [mul_assoc, hqb, mul_zero]
        have hz_decomp : Unitization.inl lam + (a : Unitization K R) =
            (b : Unitization K R) + Unitization.inl lam * q := by
          rw [mul_sub, mul_one, Unitization.inl_mul_inr, Unitization.inr_add]; abel
        have hlamq_pow : (Unitization.inl lam * q) ^ (n : ℕ) =
            Unitization.inl (lam ^ (n : ℕ)) * q := by
          have hcomm_q : Commute (Unitization.inl lam) q := by
            change Unitization.inl lam * (1 - (e : Unitization K R)) =
              (1 - (e : Unitization K R)) * Unitization.inl lam
            rw [mul_sub, sub_mul, mul_one, one_mul, Unitization.inl_mul_inr,
              Unitization.inr_mul_inl]
          have hq_pow : q ^ (n : ℕ) = q := by
            rw [← Semigroup.ppow_eq_pow, Semigroup.IsIdempotentElem.ppow_eq hq_idem n]
          have hinl_pow : (Unitization.inl lam : Unitization K R) ^ (n : ℕ) =
              Unitization.inl (lam ^ (n : ℕ)) :=
            (map_pow (Unitization.inlRingHom K R) lam (n : ℕ)).symm
          rw [hcomm_q.mul_pow, hinl_pow, hq_pow]
        have hz_pow : Semigroup.ppow (Unitization.inl lam + (a : Unitization K R)) n =
            ((Semigroup.ppow b n : R) : Unitization K R) +
              Unitization.inl (lam ^ (n : ℕ)) * q := by
          rw [Semigroup.ppow_eq_pow, hz_decomp, add_pow_pnat_of_mul_eq_zero huv hvu n,
            inr_pow_pnat, hlamq_pow]
        let P : Unitization K R := 1 - ((e - h : R) : Unitization K R)
        have hP_proj : IsStarProjection P :=
          (isStarProjection_inr_iff (K := K).mpr hg_proj).one_sub
        have hP_grp : IsGenRightProjAt (Unitization.inl lam + (a : Unitization K R)) n P := by
          rw [isGenRightProjAt_iff]
          refine ⟨hP_proj, ?_, fun w hw ↦ ?_⟩
          · have hzg : Semigroup.ppow (Unitization.inl lam + (a : Unitization K R)) n *
                ((e - h : R) : Unitization K R) = 0 := by
              rw [hz_pow, add_mul, ← Unitization.inr_mul, mul_sub, hbe_n, hh.ppow_mul, sub_self,
                Unitization.inr_zero, zero_add, mul_assoc]
              have hqg : q * ((e - h : R) : Unitization K R) = 0 := by
                rw [sub_mul, one_mul, ← Unitization.inr_mul, mul_sub, he.isIdempotentElem.eq,
                  ← heh, sub_self]
              rw [hqg, mul_zero]
            calc Semigroup.ppow (Unitization.inl lam + (a : Unitization K R)) n * P
              _ = Semigroup.ppow (Unitization.inl lam + (a : Unitization K R)) n -
                    Semigroup.ppow (Unitization.inl lam + (a : Unitization K R)) n *
                      ((e - h : R) : Unitization K R) := by rw [mul_sub, mul_one]
              _ = Semigroup.ppow (Unitization.inl lam + (a : Unitization K R)) n := by
                    rw [hzg, sub_zero]
          · induction w with
            | inl_add_inr mu y =>
              have hlam_n : lam ^ (n : ℕ) ≠ 0 := pow_ne_zero (n : ℕ) hlam
              have hq_fst : q.fst = 1 := by
                change (1 - (e : Unitization K R)).toProd.1 = 1; simp
              have hfst : lam ^ (n : ℕ) * mu = 0 := by
                rw [hz_pow] at hw
                simpa only [Unitization.fst_mul, Unitization.fst_add, Unitization.fst_inl,
                  Unitization.fst_inr, hq_fst, mul_one, zero_add, add_zero,
                  Unitization.fst_zero] using congrArg (fun u : Unitization K R ↦ u.fst) hw
              have hmu : mu = 0 := (mul_eq_zero.mp hfst).resolve_left hlam_n
              subst hmu
              rw [Unitization.inl_zero, zero_add] at hw ⊢
              have hy_eq : Semigroup.ppow b n * y + (lam ^ (n : ℕ)) • (y - e * y) = 0 := by
                rw [hz_pow, add_mul, ← Unitization.inr_mul, mul_assoc, sub_mul, one_mul,
                  ← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.inl_mul_inr,
                  ← Unitization.inr_add, ← Unitization.inr_zero K, Unitization.inr_inj] at hw
                exact hw
              have hbn_y : Semigroup.ppow b n * y = 0 := by
                have he_hy : e * (Semigroup.ppow b n * y + (lam ^ (n : ℕ)) • (y - e * y)) = 0 := by
                  rw [hy_eq, mul_zero]
                rwa [mul_add, ← mul_assoc, heb_n, mul_smul_comm, mul_sub, ← mul_assoc,
                  he.isIdempotentElem.eq, sub_self, smul_zero, add_zero] at he_hy
              have hlam_sub : (lam ^ (n : ℕ)) • (y - e * y) = 0 := by rwa [hbn_y, zero_add] at hy_eq
              have hy_sub : y - e * y = 0 := (smul_eq_zero.mp hlam_sub).resolve_left hlam_n
              have hhy : h * y = 0 := hh.mul_eq_zero_of_ppow_mul hbn_y
              have hy_eh : y - (e - h) * y = 0 := by rw [sub_mul, hhy, sub_zero]; exact hy_sub
              change (1 - ((e - h : R) : Unitization K R)) * (y : Unitization K R) = 0
              rw [sub_mul, one_mul, ← Unitization.inr_mul, ← Unitization.inr_sub, hy_eh,
                Unitization.inr_zero]
        refine ⟨n, ((e - h : R) : Unitization K R), isStarProjection_inr_iff.mpr hg_proj, ?_⟩
        rw [hP_grp.rightAnnElem_eq, rightAnnElem_eq_range_one_sub_mul hP_proj.isIdempotentElem,
          sub_sub_cancel 1 _]

/-- Sharp repaired unitification theorem for generalized weakly Rickart $*$-rings: under
torsion-freeness over an involutory integral domain $K$ and existence of local $*$-projection
corners in $R$, `Unitization K R` is a generalized Rickart $*$-ring and
`Unitization.inrNonUnitalStarAlgHom K R` embeds $R$ injectively with preservation and reflection of
generalized right projections. -/
theorem unitification_genWeaklyRickart_of_exists_corner {K R : Type*} [CommRing K] [IsDomain K]
    [StarRing K] [NonUnitalRing R] [StarRing R] [IsGenWeaklyRickartStarRing R] [Module K R]
    [IsScalarTower K R R] [SMulCommClass K R R] [StarModule K R] [Module.IsTorsionFree K R]
    (hCorner : ∀ a : R, ∃ e : R, IsStarProjection e ∧ e * a = a ∧ a * e = a) :
    IsGenRickartStarRing (Unitization K R) ∧
      Function.Injective (Unitization.inrNonUnitalStarAlgHom K R) ∧
      ∀ a e : R, IsGenRightProj a e ↔
        IsGenRightProj (Unitization.inrNonUnitalStarAlgHom K R a)
          (Unitization.inrNonUnitalStarAlgHom K R e) :=
  ⟨isGenRickartStarRing_unitization_of_exists_corner hCorner, Unitization.inr_injective,
    fun _ _ ↦ isGenRightProj_inr_iff.symm⟩

/-! #### Concrete Intended-Domain Non-Vacuity Witnesses -/

private lemma exists_corner_finitelySupported {K : Type*} {ι : Type*} {A : ι → Type*}
    [CommRing K] [∀ i, Ring (A i)] [∀ i, StarRing (A i)]
    [∀ i, Module K (A i)]
    (a : finitelySupportedSubalgebra K A) :
    ∃ e : finitelySupportedSubalgebra K A, IsStarProjection e ∧ e * a = a ∧ a * e = a := by
  classical
  have ha_fin : {i : ι | a.1 i ≠ 0}.Finite := mem_finitelySupportedSubalgebra_iff.mp a.2
  let eFun : ∀ i, A i := fun i ↦ if a.1 i = 0 then 0 else 1
  have he_mem : eFun ∈ finitelySupportedSubalgebra K A := by
    rw [mem_finitelySupportedSubalgebra_iff]
    exact ha_fin.subset fun i hi ha0 ↦ hi (by simp [eFun, ha0])
  let e : finitelySupportedSubalgebra K A := ⟨eFun, he_mem⟩
  have he_proj : IsStarProjection e := by
    rw [isStarProjection_subtype_iff, isStarProjection_iff']
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · change eFun i * eFun i = eFun i; dsimp only [eFun]; split_ifs <;> simp
    · change star (eFun i) = eFun i; dsimp only [eFun]; split_ifs <;> simp
  refine ⟨e, he_proj, Subtype.ext <| funext fun i ↦ ?_, Subtype.ext <| funext fun i ↦ ?_⟩
  · change eFun i * a.1 i = a.1 i; dsimp only [eFun]; split_ifs with ha0 <;> simp [ha0]
  · change a.1 i * eFun i = a.1 i; dsimp only [eFun]; split_ifs with ha0 <;> simp [ha0]

private lemma not_isGenRickartStarRing_finitelySupported {K : Type*} {ι : Type*} [Infinite ι]
    (A : ι → Type*) [CommRing K] [∀ i, Ring (A i)] [∀ i, StarRing (A i)]
    [∀ i, Nontrivial (A i)] [∀ i, Module K (A i)] :
    ¬ IsGenRickartStarRing (finitelySupportedSubalgebra K A) := by
  classical
  intro hGen
  obtain ⟨u, _, hu⟩ := exists_unity_of_isGenRickartStarRing (finitelySupportedSubalgebra K A)
  have hu_fin : {i : ι | u.1 i ≠ 0}.Finite := mem_finitelySupportedSubalgebra_iff.mp u.2
  obtain ⟨i, -, hi⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hu_fin
  have hui : u.1 i = 0 := Classical.not_not.mp hi
  let s : finitelySupportedSubalgebra K A := ⟨Pi.single i 1, mem_finitelySupported_single i 1⟩
  have hus : (u * s).1 i = s.1 i := congrFun (congrArg Subtype.val (hu s).1) i
  change u.1 i * Pi.single (M := A) i 1 i = Pi.single (M := A) i 1 i at hus
  rw [hui, Pi.single_eq_same, zero_mul] at hus
  exact zero_ne_one hus

/-- Every element of `finSuppComplexSeq` lies in a $*$-projection corner. -/
theorem exists_corner_finSuppComplexSeq (a : finSuppComplexSeq) :
    ∃ e : finSuppComplexSeq, IsStarProjection e ∧ e * a = a ∧ a * e = a := by
  classical
  let eFun : ℕ → ℂ := fun i ↦ if (a : ℕ → ℂ) i = 0 then 0 else 1
  have he_mem : eFun ∈ finSuppComplexSeq := by
    rw [mem_finSuppComplexSeq_iff]
    refine a.2.subset fun i hi ↦ ?_
    simp only [eFun, Function.mem_support] at hi ⊢
    intro hai; simp [hai] at hi
  let e : finSuppComplexSeq := ⟨eFun, he_mem⟩
  have he_proj : IsStarProjection e := by
    rw [isStarProjection_finSuppComplexSeq_iff]
    intro i; by_cases hai : (a : ℕ → ℂ) i = 0 <;> simp [e, eFun, hai]
  refine ⟨e, he_proj, Subtype.ext <| funext fun i ↦ ?_, Subtype.ext <| funext fun i ↦ ?_⟩
  · change eFun i * (a : ℕ → ℂ) i = (a : ℕ → ℂ) i
    by_cases hai : (a : ℕ → ℂ) i = 0 <;> simp [eFun, hai]
  · change (a : ℕ → ℂ) i * eFun i = (a : ℕ → ℂ) i
    by_cases hai : (a : ℕ → ℂ) i = 0 <;> simp [eFun, hai]

/-- Concrete instantiation of the repaired unitification theorem on `finSuppComplexSeq` over
$\mathbb{C}$: `finSuppComplexSeq` is not itself a generalized Rickart $*$-ring, yet
`Unitization ℂ finSuppComplexSeq` is a generalized Rickart $*$-ring (and a Rickart $*$-ring) into
which `finSuppComplexSeq` embeds with $\mathrm{GRP}$ preservation. -/
theorem unitification_finSuppComplexSeq :
    ¬ IsGenRickartStarRing finSuppComplexSeq ∧
      IsRickartStarRing (Unitization ℂ finSuppComplexSeq) ∧
      IsGenRickartStarRing (Unitization ℂ finSuppComplexSeq) ∧
      ∀ a e : finSuppComplexSeq, IsGenRightProj a e ↔
        IsGenRightProj (Unitization.inrNonUnitalStarAlgHom ℂ finSuppComplexSeq a)
          (Unitization.inrNonUnitalStarAlgHom ℂ finSuppComplexSeq e) := by
  obtain ⟨hGen, _, hPres⟩ := unitification_genWeaklyRickart_of_exists_corner (K := ℂ)
    exists_corner_finSuppComplexSeq
  exact ⟨not_isGenRickartStarRing_finSuppComplexSeq, inferInstance, hGen, hPres⟩

private lemma dualNumber_sq_eq_zero_of_fst_eq_zero {x : DualNumber ℂ} (hx : x.fst = 0) :
    x ^ 2 = 0 := by
  rw [sq]
  apply TrivSqZeroExt.ext <;> simp [hx]

private lemma dualNumber_isUnit_of_fst_ne_zero {x : DualNumber ℂ} (hx : x.fst ≠ 0) :
    IsUnit x := by
  let y : DualNumber ℂ := TrivSqZeroExt.inl x.fst⁻¹ - TrivSqZeroExt.inr (x.fst⁻¹ * x.fst⁻¹ * x.snd)
  have hxy : x * y = 1 := by
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.fst_one, y]
      exact mul_inv_cancel₀ hx
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        sub_zero, zero_sub, smul_eq_mul, TrivSqZeroExt.snd_one, y]
      change x.fst * -(x.fst⁻¹ * x.fst⁻¹ * x.snd) + x.snd * x.fst⁻¹ = 0
      have h1 : x.fst * x.fst⁻¹ = 1 := mul_inv_cancel₀ hx
      calc x.fst * -(x.fst⁻¹ * x.fst⁻¹ * x.snd) + x.snd * x.fst⁻¹
        _ = -((x.fst * x.fst⁻¹) * (x.fst⁻¹ * x.snd)) + x.snd * x.fst⁻¹ := by ring
        _ = -(1 * (x.fst⁻¹ * x.snd)) + x.snd * x.fst⁻¹ := by rw [h1]
        _ = 0 := by ring
  exact ⟨⟨x, y, hxy, mul_comm x y ▸ hxy⟩, rfl⟩

/-- Non-unital $\mathbb{C}$-$*$-algebra of finitely supported sequences in the complex dual numbers
`DualNumber ℂ` ($\mathbb{C}[\varepsilon]/(\varepsilon^2)$ with componentwise conjugation). -/
abbrev FinitelySupportedComplexDualSeq : Type :=
  finitelySupportedSubalgebra ℂ (fun _ : ℕ ↦ DualNumber ℂ)

/-- `FinitelySupportedComplexDualSeq` is a generalized weakly Rickart $*$-ring (at exponent
$n = 2$). -/
instance instIsGenWeaklyRickartStarRingFinitelySupportedComplexDualSeq :
    IsGenWeaklyRickartStarRing FinitelySupportedComplexDualSeq where
  exists_isGenRightProj x := by
    classical
    have hx_fin : {n : ℕ | x.1 n ≠ 0}.Finite := mem_finitelySupportedSubalgebra_iff.mp x.2
    let eFun : ℕ → DualNumber ℂ := fun n ↦ if (x.1 n).fst = 0 then 0 else 1
    have he_mem : eFun ∈ finitelySupportedSubalgebra ℂ (fun _ : ℕ ↦ DualNumber ℂ) := by
      rw [mem_finitelySupportedSubalgebra_iff]
      refine hx_fin.subset fun n hn hx0 ↦ hn ?_
      have hre : (x.1 n).fst = 0 := by simp [hx0]
      simp [eFun, hre]
    let e : FinitelySupportedComplexDualSeq := ⟨eFun, he_mem⟩
    have he_proj : IsStarProjection e := by
      rw [isStarProjection_subtype_iff, isStarProjection_iff']
      refine ⟨funext fun n ↦ ?_, funext fun n ↦ ?_⟩
      · change eFun n * eFun n = eFun n; dsimp only [eFun]; split_ifs <;> simp
      · change star (eFun n) = eFun n; dsimp only [eFun]; split_ifs <;> simp
    refine ⟨e, 2, isGenRightProjAt_iff.mpr ⟨he_proj, ?_, fun y hy ↦ ?_⟩⟩
    · apply Subtype.ext; funext n
      change ((Semigroup.ppow x 2 : FinitelySupportedComplexDualSeq) : ℕ → DualNumber ℂ) n *
          eFun n =
        ((Semigroup.ppow x 2 : FinitelySupportedComplexDualSeq) : ℕ → DualNumber ℂ) n
      rw [coe_ppow_subalgebra, Semigroup.ppow_eq_pow, PNat.val_ofNat, Pi.pow_apply]
      dsimp only [eFun]
      split_ifs with hre
      · rw [dualNumber_sq_eq_zero_of_fst_eq_zero hre, zero_mul]
      · exact mul_one _
    · apply Subtype.ext; funext n
      change eFun n * y.1 n = 0
      dsimp only [eFun]
      split_ifs with hre
      · exact zero_mul _
      · rw [one_mul]
        have hxy : (x.1 n) ^ 2 * y.1 n = 0 := by
          have h := congrFun (congrArg Subtype.val hy) n
          simpa only [MulMemClass.coe_mul, Pi.mul_apply, ZeroMemClass.coe_zero, Pi.zero_apply,
            coe_ppow_subalgebra, Semigroup.ppow_eq_pow, PNat.val_ofNat, Pi.pow_apply] using h
        have hu : IsUnit ((x.1 n) ^ 2) := (dualNumber_isUnit_of_fst_ne_zero hre).pow 2
        exact (hu.mul_right_eq_zero).mp hxy

/-- `FinitelySupportedComplexDualSeq` is not a weakly Rickart $*$-ring (its involution is not
proper, so Berberian's theorem for weakly Rickart $*$-rings does not apply to it), nor is it
unital, yet it satisfies all hypotheses of `unitification_genWeaklyRickart_of_exists_corner` over
$\mathbb{C}$ and embeds with $\mathrm{GRP}$ preservation into the generalized Rickart $*$-ring
`Unitization ℂ FinitelySupportedComplexDualSeq`. -/
theorem strict_genWeaklyRickart_unitification_witness :
    IsGenWeaklyRickartStarRing FinitelySupportedComplexDualSeq ∧
      ¬ IsWeaklyRickartStarRing FinitelySupportedComplexDualSeq ∧
      ¬ IsGenRickartStarRing FinitelySupportedComplexDualSeq ∧
      IsGenRickartStarRing (Unitization ℂ FinitelySupportedComplexDualSeq) ∧
      ∀ a e : FinitelySupportedComplexDualSeq, IsGenRightProj a e ↔
        IsGenRightProj (Unitization.inrNonUnitalStarAlgHom ℂ FinitelySupportedComplexDualSeq a)
          (Unitization.inrNonUnitalStarAlgHom ℂ FinitelySupportedComplexDualSeq e) := by
  classical
  have hnot_weak : ¬ IsWeaklyRickartStarRing FinitelySupportedComplexDualSeq := by
    intro hWeak
    let _ : IsProperStar FinitelySupportedComplexDualSeq :=
      @instIsProperStarOfIsWeaklyRickartStarRing FinitelySupportedComplexDualSeq _ _ hWeak
    let eps : DualNumber ℂ := TrivSqZeroExt.inr 1
    let s : FinitelySupportedComplexDualSeq :=
      ⟨Pi.single 0 eps,
        mem_finitelySupported_single (A := fun _ : ℕ ↦ DualNumber ℂ) 0 eps⟩
    have hs_star : s * star s = 0 := by
      apply Subtype.ext; funext n
      change Pi.single (M := fun _ : ℕ ↦ DualNumber ℂ) 0 eps n *
        star (Pi.single (M := fun _ : ℕ ↦ DualNumber ℂ) 0 eps n) = 0
      by_cases hn0 : n = 0
      · subst hn0
        rw [Pi.single_eq_same]
        apply TrivSqZeroExt.ext <;> simp [eps]
      · rw [Pi.single_eq_of_ne hn0, zero_mul]
    have hs0 : s = 0 := mul_star_self_eq_zero.mp hs_star
    have hsnd : (s.1 0).snd = 0 := by
      simpa using congrArg (fun z : FinitelySupportedComplexDualSeq ↦ (z.1 0).snd) hs0
    have hsnd1 : (s.1 0).snd = 1 := by
      change (Pi.single (M := fun _ : ℕ ↦ DualNumber ℂ) 0 eps 0).snd = 1
      rw [Pi.single_eq_same]
      simp [eps]
    exact one_ne_zero (hsnd1.symm.trans hsnd)
  obtain ⟨hUnitGen, _, hPres⟩ := unitification_genWeaklyRickart_of_exists_corner (K := ℂ)
    (fun a : FinitelySupportedComplexDualSeq ↦ exists_corner_finitelySupported a)
  exact ⟨inferInstance, hnot_weak,
    not_isGenRickartStarRing_finitelySupported (K := ℂ) (fun _ : ℕ ↦ DualNumber ℂ),
    hUnitGen, hPres⟩

end RepairedGeneralizedUnitification

end Papers.arxiv_2508_20842
