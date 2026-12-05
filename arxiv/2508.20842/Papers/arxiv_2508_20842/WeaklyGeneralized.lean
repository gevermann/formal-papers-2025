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

public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2508_20842.Defs

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalized Weakly Rickart $*$-Rings and Section 2 Structure Theory

This module formalizes Section 2 (lines 136–410) of Anil Khairnar and Sanjay More, *"On
Generalized Rickart $*$-rings"* (`arXiv:2508.20842v1`), in Lean under standard Lean axioms. It
develops the structure theory of generalized right and left projections, generalized Rickart
$*$-rings, and generalized weakly Rickart $*$-rings, together with the Section 2 finite, matrix, and
sequence examples and counterexamples plus sharp repairs for the two Section 2 discrepancies.

## Main declarations

* `Papers.arxiv_2508_20842.isStarProjection_zmod_four_iff`,
  `Papers.arxiv_2508_20842.rightAnnElem_two_zmod_four`,
  `Papers.arxiv_2508_20842.not_isRickartStarRing_zmod_four`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_zmod_four`: $\mathbb{Z}/4\mathbb{Z}$ example.
* `Papers.arxiv_2508_20842.exists_unity_of_isGenRickartStarRing`,
  `Papers.arxiv_2508_20842.IsGenRickartStarRing.toRing`,
  `Papers.arxiv_2508_20842.exists_isGenRightProjAt_of_isGenRickartStarRing`,
  `Papers.arxiv_2508_20842.IsGenRickartStarRing.toIsGenWeaklyRickartStarRing`,
  `Papers.arxiv_2508_20842.IsGenRickartStarRing.exists_isGenLeftProj`,
  `Papers.arxiv_2508_20842.IsGenRickartStarRing.exists_ppow_leftAnnElem_eq`: unity, generalized
  projections, and left-right symmetry in generalized Rickart $*$-rings.
* `Papers.arxiv_2508_20842.zmodFourMatA`, `Papers.arxiv_2508_20842.zmodFourMatB`,
  `Papers.arxiv_2508_20842.not_isGenRightProj_zmodFourMatA`,
  `Papers.arxiv_2508_20842.not_isGenWeaklyRickartStarRing_matrix_fin_four_zmod_four`,
  `Papers.arxiv_2508_20842.not_isGenRickartStarRing_matrix_fin_four_zmod_four`: algebraic proof
  that $M_4(\mathbb{Z}/4\mathbb{Z})$ with transpose involution fails both classes.
* `Papers.arxiv_2508_20842.IsGenRightProj.mul_isGenLeftProj_eq_zero`,
  `Papers.arxiv_2508_20842.IsGenRightProjAt.projLE_of_ppow_mul_eq`,
  `Papers.arxiv_2508_20842.IsGenRightProjAt.projLE_of_same_exp`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_matrix_fin_two_zmod_three`,
  `Papers.arxiv_2508_20842.exists_not_projLE_of_isGenRightProj_ppow_mul_eq`,
  `Papers.arxiv_2508_20842.exists_isGenRightProj_mul_isGenLeftProj_eq_zero_and_mul_ne_zero`:
  orthogonality of $\mathrm{GRP}(x)$ and $\mathrm{GLP}(y)$, fixed-exponent minimality, the
  $M_2(\mathbb{Z}/3\mathbb{Z})$ counterexample, and the $\mathbb{Z}/12\mathbb{Z}$ example.
* `Papers.arxiv_2508_20842.isGenRickartStarRing_subalgebra_of_exists_isGenRightProj`,
  `Papers.arxiv_2508_20842.IsGenRickartStarRing.subalgebra_of_forall_isGenRightProj`,
  `Papers.arxiv_2508_20842.mem_of_bicommutant_eq_of_isGenRightProj`,
  `Papers.arxiv_2508_20842.IsGenRickartStarRing.of_bicommutant_eq`,
  `Papers.arxiv_2508_20842.IsGenRightProj.exists_rightAnnElem_pow_eq_range_one_sub_mul`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_iff_exists_unity_and_rightAnnElem_eq`,
  `Papers.arxiv_2508_20842.isGenRickartStarRing_iff_isGenWeaklyRickartStarRing_and_exists_unity`:
  $*$-subring and bicommutant permanence, annihilator generator formulas, and characterizations.
* `Papers.arxiv_2508_20842.finSuppComplexSeq`,
  `Papers.arxiv_2508_20842.instIsGenWeaklyRickartStarRingFinSuppComplexSeq`,
  `Papers.arxiv_2508_20842.rightAnnElem_ppow_single_ne_range_finSuppComplexSeq`,
  `Papers.arxiv_2508_20842.not_isGenRickartStarRing_finSuppComplexSeq`: finitely supported
  complex sequences.
* `Papers.arxiv_2508_20842.instIsGenWeaklyRickartStarRingCenter`,
  `Papers.arxiv_2508_20842.IsGenWeaklyRickartStarRing.exists_ppow_rightAnnElem_inter_range_eq`,
  `Papers.arxiv_2508_20842.IsGenWeaklyRickartStarRing.toIsWeaklyProperStar`,
  `Papers.arxiv_2508_20842.IsGenWeaklyRickartStarRing.weaklyProper_and_exists_rightAnnElem_eq`,
  `Papers.arxiv_2508_20842.isGenWeaklyRickartStarRing_iff_of_leftAnn_univ_eq_zero`,
  `Papers.arxiv_2508_20842.antiDiagBlockSubring`,
  `Papers.arxiv_2508_20842.not_isGenWeaklyRickartStarRing_antiDiagBlockSubring`,
  `Papers.arxiv_2508_20842.StarProjection.instIsGenWeaklyRickartStarRingCorner`,
  `Papers.arxiv_2508_20842.mul_isGenRightProj_eq_of_mem_commutant`,
  `Papers.arxiv_2508_20842.instIsGenWeaklyRickartStarRingCommutant`: center, corner, and
  commutant permanence, weakly proper involution, sharp repaired characterization, and
  anti-diagonal matrix subring counterexample.

## Source correspondence

* `OnGeneralizedRickartrings.tex`:
  * Section 1, line 97: `IsGenRickartStarRing.exists_ppow_leftAnnElem_eq`.
  * Section 2, Example 2.5 (lines 138–144): `isStarProjection_zmod_four_iff`,
    `rightAnnElem_two_zmod_four`, `not_isRickartStarRing_zmod_four`,
    `isGenRickartStarRing_zmod_four`.
  * Section 2, Examples 2.6 & 2.13 (`\label{s2ex2}`, lines 148–150, 187–203): `zmodFourMatA`,
    `zmodFourMatB`, `not_isGenRightProj_zmodFourMatA`,
    `not_isGenWeaklyRickartStarRing_matrix_fin_four_zmod_four`,
    `not_isGenRickartStarRing_matrix_fin_four_zmod_four`.
  * Section 2, Proposition 2.7 (`\label{s2pr1}`, lines 154–160):
    `exists_unity_of_isGenRickartStarRing`, `IsGenRickartStarRing.toRing`.
  * Section 2, Proposition 2.8, Definitions 2.9–2.10, Remark 2.11, & Definition 2.12 (lines
    162–185):
    `exists_isGenRightProjAt_of_isGenRickartStarRing`,
    `IsGenRickartStarRing.toIsGenWeaklyRickartStarRing`,
    `IsGenRickartStarRing.exists_isGenLeftProj`.
  * Section 2, Proposition 2.14 (`\label{s2pr3}`, lines 206–220):
    `IsGenRightProj.mul_isGenLeftProj_eq_zero`, `IsGenRightProjAt.projLE_of_ppow_mul_eq`,
    `IsGenRightProjAt.projLE_of_same_exp`, `exists_not_projLE_of_isGenRightProj_ppow_mul_eq`.
  * Section 2, Example 2.15 (lines 224–227): `isStarProjection_zmod_twelve_iff`,
    `isGenRickartStarRing_zmod_twelve`, `isGenRightProj_two_zmod_twelve`,
    `isGenLeftProj_three_zmod_twelve`,
    `exists_isGenRightProj_mul_isGenLeftProj_eq_zero_and_mul_ne_zero`.
  * Section 2, Propositions 2.16–2.20 (`\label{s2pr4}`–`\label{s2pr8}`, lines 231–301):
    `isGenRickartStarRing_subalgebra_of_exists_isGenRightProj`,
    `IsGenRickartStarRing.subalgebra_of_forall_isGenRightProj`,
    `IsGenRickartStarRing.starSubalgebra_of_forall_isGenRightProj`,
    `mem_of_bicommutant_eq_of_isGenRightProj`, `IsGenRickartStarRing.of_bicommutant_eq`,
    `IsGenRightProjAt.rightAnnElem_pow_eq_range_one_sub_mul`,
    `IsGenRightProj.exists_rightAnnElem_pow_eq_range_one_sub_mul`,
    `isGenRickartStarRing_iff_exists_unity_and_rightAnnElem_eq`,
    `isGenRickartStarRing_iff_exists_rightAnnElem_eq`,
    `isGenRickartStarRing_iff_isGenWeaklyRickartStarRing_and_exists_unity`,
    `isGenRickartStarRing_iff_isGenWeaklyRickartStarRing`.
  * Section 2, Example 2.21 (lines 305–309): `finSuppComplexSeq`,
    `instIsGenWeaklyRickartStarRingFinSuppComplexSeq`,
    `rightAnnElem_ppow_single_ne_range_finSuppComplexSeq`,
    `not_isGenRickartStarRing_finSuppComplexSeq`.
  * Section 2, Propositions 2.22–2.27, Corollary 2.24, Lemma 2.28 (`\label{s2pr9}`–`\label{s2pr13}`,
    lines 315–410): `IsGenRightProj.mem_center_of_mem_center`,
    `instIsGenWeaklyRickartStarRingCenter`,
    `IsGenWeaklyRickartStarRing.exists_ppow_rightAnnElem_inter_range_eq`,
    `IsGenWeaklyRickartStarRing.toIsWeaklyProperStar`,
    `IsGenRickartStarRing.exists_ppow_rightAnnElem_inter_range_eq`,
    `IsGenRickartStarRing.isWeaklyProperStar`,
    `IsGenWeaklyRickartStarRing.weaklyProper_and_exists_rightAnnElem_eq`,
    `isGenWeaklyRickartStarRing_iff_of_leftAnn_univ_eq_zero`,
    `not_isGenWeaklyRickartStarRing_antiDiagBlockSubring`,
    `StarProjection.instIsGenWeaklyRickartStarRingCorner`,
    `StarProjection.instIsGenRickartStarRingCorner`,
    `mul_isGenRightProj_eq_of_mem_commutant`, `instIsGenWeaklyRickartStarRingCommutant`.

## Formalization Notes

* **Section 2, Proposition 2.14(2) (`\label{s2pr3}`, line 209, `arXiv:2508.20842v1`)**: The prose
  statement writes that $\mathrm{GRP}(x) = e$ is the smallest projection satisfying $x^n e = x^n$
  *"for some $n \in \mathbb{N}$"*, whereas the proof (lines 217–219) fixes the witness exponent $n$
  for $\mathrm{GRP}(x) = e$ and compares $e$ against projections $f$ with $x^n f = x^n$ at that
  same exponent $n$ (or $m \le n$). Across larger exponents $m > n$, minimality fails in the
  generalized Rickart $*$-ring $M_2(\mathbb{Z}/3\mathbb{Z})$ with transpose involution:
  $x = E_{0,1}$ satisfies `IsGenRightProjAt x 1 E_{1,1}`, while $f = 0$ satisfies $x^2 f = 0 = x^2$
  at $m = 2$ (and `IsGenRightProjAt x 2 0`) with $E_{1,1} \not\le 0$
  (`exists_not_projLE_of_isGenRightProj_ppow_mul_eq`). The sharp fixed-exponent statement is proved
  in `IsGenRightProjAt.projLE_of_ppow_mul_eq` and `IsGenRightProjAt.projLE_of_same_exp`.
* **Section 2, Proposition 2.25 (`\label{s2pr11}`, lines 356–375, `arXiv:2508.20842v1`)**: In the
  proof of $(2) \Rightarrow (1)$ (lines 371–372), the step $1 - e \in r(x^n) \implies x^n = x^n e$
  uses a multiplicative identity in a theorem on general (possibly non-unital) $*$-rings. Without
  trivial left ring annihilator $l(R) = \{0\}$, $(2) \Rightarrow (1)$ fails on the non-unital
  $*$-subring `antiDiagBlockSubring` of $3 \times 3$ integer matrices under anti-diagonal transpose
  (`not_isGenWeaklyRickartStarRing_antiDiagBlockSubring`). Both $(1) \Rightarrow (2)$
  unconditionally and the sharp equivalence under $l(R) = \{0\}$
  (`isGenWeaklyRickartStarRing_iff_of_leftAnn_univ_eq_zero`) are proved.
-/

@[expose] public section

namespace Papers.arxiv_2508_20842

/-! ### 1. Scoped Trivial Involution for Modular Residue Rings -/

/-- Trivial (identity) $*$-ring structure on $\mathbb{Z}/n\mathbb{Z}$, scoped to
`Papers.arxiv_2508_20842` without exporting a global orphan instance. -/
scoped instance weaklyGenZModStarRing (n : ℕ) : StarRing (ZMod n) := starRingOfComm

/-- Trivial-star property $\mathrm{star}(x) = x$ for `weaklyGenZModStarRing n`. -/
scoped instance weaklyGenZModTrivialStar (n : ℕ) : TrivialStar (ZMod n) := ⟨fun _ ↦ rfl⟩

/-! ### 2. Finite Residue Example $\mathbb{Z}/4\mathbb{Z}$ -/

section ZModFourExample

/-- The $*$-projections of $\mathbb{Z}/4\mathbb{Z}$ (with identity involution) are $0$ and $1$. -/
theorem isStarProjection_zmod_four_iff (x : ZMod 4) :
    IsStarProjection x ↔ x = 0 ∨ x = 1 := by
  simp only [isStarProjection_iff', star_trivial, and_true]
  exact (by decide : ∀ z : ZMod 4, z * z = z ↔ z = 0 ∨ z = 1) x

/-- In $\mathbb{Z}/4\mathbb{Z}$, the right annihilator of $2$ is $\{0, 2\}$. -/
theorem rightAnnElem_two_zmod_four :
    rightAnnElem (2 : ZMod 4) = ({0, 2} : Set (ZMod 4)) := by
  ext y
  rw [mem_rightAnnElem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact (by decide : ∀ z : ZMod 4, (2 : ZMod 4) * z = 0 ↔ z = 0 ∨ z = 2) y

/-- In $\mathbb{Z}/4\mathbb{Z}$, $r(2)$ is not generated on the left by any $*$-projection $e$. -/
theorem rightAnnElem_two_ne_range_proj_zmod_four {e : ZMod 4} (he : IsStarProjection e) :
    rightAnnElem (2 : ZMod 4) ≠ Set.range (e * ·) := by
  rcases (isStarProjection_zmod_four_iff e).mp he with rfl | rfl
  · intro h
    have h2 : (2 : ZMod 4) ∈ Set.range ((0 : ZMod 4) * ·) := by
      rw [← h, mem_rightAnnElem_iff]; decide
    rcases h2 with ⟨z, hz⟩
    simp only [zero_mul] at hz
    exact (by decide : (2 : ZMod 4) ≠ 0) hz.symm
  · intro h
    have h1 : (1 : ZMod 4) ∈ rightAnnElem (2 : ZMod 4) := by
      rw [h]; exact ⟨1, mul_one 1⟩
    rw [mem_rightAnnElem_iff] at h1
    exact (by decide : (2 : ZMod 4) * 1 ≠ 0) h1

/-- $\mathbb{Z}/4\mathbb{Z}$ with identity involution is not a Rickart $*$-ring. -/
theorem not_isRickartStarRing_zmod_four : ¬ IsRickartStarRing (ZMod 4) := fun hR ↦
  let ⟨_, he, hEq⟩ := @IsRickartStarRing.exists_rightAnnElem_eq (ZMod 4) _ _ hR 2
  rightAnnElem_two_ne_range_proj_zmod_four he hEq

/-- $\mathbb{Z}/4\mathbb{Z}$ with identity involution is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_zmod_four : IsGenRickartStarRing (ZMod 4) where
  exists_ppow_rightAnnElem_eq x := by
    have hproj : IsStarProjection (Semigroup.ppow x 2) := by
      simp only [isStarProjection_iff', Semigroup.ppow_eq_pow, star_trivial, and_true]
      exact (by decide : ∀ z : ZMod 4, z ^ 2 * z ^ 2 = z ^ 2) x
    exact ⟨2, 1 - Semigroup.ppow x 2, hproj.one_sub,
      rightAnnElem_eq_range_one_sub_mul hproj.isIdempotentElem⟩

end ZModFourExample

/-! ### 3. Unity, Generalized Right/Left Projections, and $M_4(\mathbb{Z}/4\mathbb{Z})$ -/

section UnityAndGenProjections

private lemma isStarProjection_of_isUnity {R : Type*} [NonUnitalRing R] [StarRing R] {u : R}
    (hu : ∀ x : R, u * x = x ∧ x * u = x) : IsStarProjection u := by
  refine isStarProjection_iff'.mpr ⟨(hu u).1, ?_⟩
  have h1 : u * star u = star u := (hu (star u)).1
  have h2 : u * star u = u := by simpa only [star_mul, star_star] using congrArg star h1
  exact h1.symm.trans h2

private lemma range_sub_unity_eq_rightAnnElem {R : Type*} [NonUnitalRing R] [StarRing R] {u g : R}
    (hu : ∀ x : R, u * x = x ∧ x * u = x) (hg : IsStarProjection g) :
    Set.range ((u - g) * ·) = rightAnnElem g := by
  ext y
  simp only [Set.mem_range, mem_rightAnnElem_iff]
  refine ⟨?_, fun hgy ↦ ⟨y, by rw [sub_mul, (hu y).1, hgy, sub_zero]⟩⟩
  rintro ⟨z, rfl⟩
  rw [← mul_assoc, mul_sub, (hu g).2, hg.isIdempotentElem.eq, sub_self, zero_mul]

/-- Every generalized Rickart $*$-ring possesses a two-sided multiplicative identity (which is
automatically a $*$-projection). -/
theorem exists_unity_of_isGenRickartStarRing (R : Type*) [NonUnitalRing R] [StarRing R]
    [IsGenRickartStarRing R] :
    ∃ e : R, IsStarProjection e ∧ ∀ x : R, e * x = x ∧ x * e = x := by
  obtain ⟨n, e, he, hAnn⟩ := IsGenRickartStarRing.exists_ppow_rightAnnElem_eq (0 : R)
  rw [ppow_zero, rightAnnElem_zero] at hAnn
  have hleft : ∀ x : R, e * x = x := fun x ↦ by
    rcases (hAnn ▸ Set.mem_univ x : x ∈ Set.range (e * ·)) with ⟨y, rfl⟩
    rw [← mul_assoc, he.isIdempotentElem.eq]
  refine ⟨e, he, fun x ↦ ⟨hleft x, ?_⟩⟩
  simpa only [star_mul, star_star, he.isSelfAdjoint.star_eq] using congrArg star (hleft (star x))

/-- Noncomputable upgrade of a generalized Rickart $*$-ring from `NonUnitalRing R` to `Ring R`
using its unity element. -/
@[instance_reducible]
noncomputable def IsGenRickartStarRing.toRing (R : Type*) [NonUnitalRing R] [StarRing R]
    [IsGenRickartStarRing R] : Ring R :=
  let u := (exists_unity_of_isGenRickartStarRing R).choose
  let hu := (exists_unity_of_isGenRickartStarRing R).choose_spec.2
  { ‹NonUnitalRing R› with
    one := u
    one_mul := fun x ↦ (hu x).1
    mul_one := fun x ↦ (hu x).2 }

/-- In a generalized Rickart $*$-ring, every element $x \in R$ possesses a generalized right
projection $e$ at some positive exponent $n \in \mathbb{N}_+$. -/
theorem exists_isGenRightProjAt_of_isGenRickartStarRing {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsGenRickartStarRing R] (x : R) :
    ∃ (n : ℕ+) (e : R), IsGenRightProjAt x n e := by
  obtain ⟨u, hu_proj, hu⟩ := exists_unity_of_isGenRickartStarRing R
  obtain ⟨n, g, hg, hAnn⟩ := IsGenRickartStarRing.exists_ppow_rightAnnElem_eq x
  refine ⟨n, u - g, isGenRightProjAt_iff.mpr ⟨hg.sub_of_mul_eq_left hu_proj (hu g).2, ?_, ?_⟩⟩
  · have hg_mem : g ∈ rightAnnElem (Semigroup.ppow x n) := by rw [hAnn]; exact ⟨u, (hu g).2⟩
    rw [mem_rightAnnElem_iff] at hg_mem
    rw [mul_sub, (hu (Semigroup.ppow x n)).2, hg_mem, sub_zero]
  · intro y hy
    rcases (hAnn ▸ mem_rightAnnElem_iff.mpr hy : y ∈ Set.range (g * ·)) with ⟨z, rfl⟩
    rw [sub_mul, (hu (g * z)).1, ← mul_assoc, hg.isIdempotentElem.eq, sub_self]

/-- Every generalized Rickart $*$-ring is a generalized weakly Rickart $*$-ring. -/
instance IsGenRickartStarRing.toIsGenWeaklyRickartStarRing {R : Type*} [NonUnitalRing R]
    [StarRing R] [IsGenRickartStarRing R] : IsGenWeaklyRickartStarRing R where
  exists_isGenRightProj x :=
    let ⟨n, e, he⟩ := exists_isGenRightProjAt_of_isGenRickartStarRing x
    ⟨e, n, he⟩

/-- Every element of a generalized Rickart $*$-ring possesses a generalized left projection. -/
theorem IsGenRickartStarRing.exists_isGenLeftProj {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsGenRickartStarRing R] (x : R) : ∃ f : R, IsGenLeftProj x f :=
  IsGenWeaklyRickartStarRing.exists_isGenLeftProj x

/-- Left-right symmetry of generalized Rickart $*$-rings: for every $x \in R$, there exist
$n \in \mathbb{N}_+$ and a $*$-projection $h \in R$ such that $l(x^n) = R h$. -/
theorem IsGenRickartStarRing.exists_ppow_leftAnnElem_eq {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsGenRickartStarRing R] (x : R) :
    ∃ (n : ℕ+) (h : R),
      IsStarProjection h ∧ leftAnnElem (Semigroup.ppow x n) = Set.range (· * h) := by
  obtain ⟨n, h, hh, hEq⟩ := IsGenRickartStarRing.exists_ppow_rightAnnElem_eq (star x)
  refine ⟨n, h, hh, ?_⟩
  ext y
  have hy : y * Semigroup.ppow x n = 0 ↔ star y ∈ rightAnnElem (Semigroup.ppow (star x) n) := by
    rw [mem_rightAnnElem_iff, ppow_star, ← star_mul, star_eq_zero]
  simp only [mem_leftAnnElem_iff, hy, hEq, Set.mem_range]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨star z, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨star w, ?_⟩⟩
  · simpa only [star_mul, star_star, hh.isSelfAdjoint.star_eq] using congrArg star hz
  · rw [← hw, star_mul, hh.isSelfAdjoint.star_eq]

end UnityAndGenProjections

section MatrixFinFourZModFour

/-- The $4 \times 4$ matrix over $\mathbb{Z}/4\mathbb{Z}$ with first row $(1, 1, 1, 1)$ and all
other rows zero. -/
def zmodFourMatA : Matrix (Fin 4) (Fin 4) (ZMod 4) :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional unfolding of `zmodFourMatA`. -/
theorem zmodFourMatA_def :
    zmodFourMatA = Matrix.of fun i _ : Fin 4 ↦ if i = 0 then (1 : ZMod 4) else 0 := rfl

/-- Entrywise evaluation of `zmodFourMatA`. -/
@[simp, grind =] theorem zmodFourMatA_apply (i j : Fin 4) :
    zmodFourMatA i j = if i = 0 then 1 else 0 := rfl

/-- The all-ones $4 \times 4$ matrix over $\mathbb{Z}/4\mathbb{Z}$. -/
def zmodFourMatB : Matrix (Fin 4) (Fin 4) (ZMod 4) :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `zmodFourMatB`. -/
theorem zmodFourMatB_def :
    zmodFourMatB = Matrix.of fun _ _ : Fin 4 ↦ (1 : ZMod 4) := rfl

/-- Entrywise evaluation of `zmodFourMatB`. -/
@[simp, grind =] theorem zmodFourMatB_apply (i j : Fin 4) :
    zmodFourMatB i j = 1 := rfl

/-- `zmodFourMatA` is idempotent ($A^2 = A$). -/
theorem isIdempotentElem_zmodFourMatA : IsIdempotentElem zmodFourMatA := by
  change zmodFourMatA * zmodFourMatA = zmodFourMatA
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  by_cases hi : i = 0 <;> simp [hi]

/-- Every positive power of `zmodFourMatA` equals `zmodFourMatA`. -/
theorem ppow_zmodFourMatA (n : ℕ+) :
    Semigroup.ppow zmodFourMatA n = zmodFourMatA :=
  Semigroup.IsIdempotentElem.ppow_eq isIdempotentElem_zmodFourMatA n

/-- `zmodFourMatA * zmodFourMatB = 0` in $M_4(\mathbb{Z}/4\mathbb{Z})$. -/
theorem zmodFourMatA_mul_zmodFourMatB : zmodFourMatA * zmodFourMatB = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [zmodFourMatA_apply, ↓reduceIte, zmodFourMatB_apply, mul_one]
    decide
  · simp [hi]

/-- In $M_4(\mathbb{Z}/4\mathbb{Z})$ with transpose involution, `zmodFourMatA` admits no
generalized right projection. -/
theorem not_isGenRightProj_zmodFourMatA (E : Matrix (Fin 4) (Fin 4) (ZMod 4)) :
    ¬ IsGenRightProj zmodFourMatA E := by
  rintro ⟨n, hEn⟩
  obtain ⟨hE, hAE, hAnn⟩ := isGenRightProjAt_iff.mp hEn
  rw [ppow_zmodFourMatA] at hAE hAnn
  have hEB : E * zmodFourMatB = 0 := hAnn zmodFourMatB zmodFourMatA_mul_zmodFourMatB
  have hsymm : ∀ k : Fin 4, E k 0 = E 0 k := fun k ↦ by
    have hstar := congrFun (congrFun hE.isSelfAdjoint.star_eq k) 0
    simpa only [Matrix.star_apply, star_trivial] using hstar.symm
  have hcol : E 0 0 + E 0 1 + E 0 2 + E 0 3 = 1 := by
    have h00 := congrFun (congrFun hAE 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h00
    simp only [zmodFourMatA_apply, ↓reduceIte, one_mul, hsymm] at h00
    simpa only [add_assoc] using h00
  have hrow : E 0 0 + E 0 1 + E 0 2 + E 0 3 = 0 := by
    have h00 := congrFun (congrFun hEB 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply] at h00
    simp only [zmodFourMatB_apply, mul_one] at h00
    simpa only [add_assoc] using h00
  exact (by decide : (1 : ZMod 4) ≠ 0) (hcol.symm.trans hrow)

/-- $M_4(\mathbb{Z}/4\mathbb{Z})$ with transpose involution is not a generalized weakly Rickart
$*$-ring. -/
theorem not_isGenWeaklyRickartStarRing_matrix_fin_four_zmod_four :
    ¬ IsGenWeaklyRickartStarRing (Matrix (Fin 4) (Fin 4) (ZMod 4)) := fun hR ↦
  let ⟨E, hE⟩ :=
    @IsGenWeaklyRickartStarRing.exists_isGenRightProj (Matrix (Fin 4) (Fin 4) (ZMod 4)) _ _ hR
      zmodFourMatA
  not_isGenRightProj_zmodFourMatA E hE

/-- $M_4(\mathbb{Z}/4\mathbb{Z})$ with transpose involution is not a generalized Rickart
$*$-ring. -/
theorem not_isGenRickartStarRing_matrix_fin_four_zmod_four :
    ¬ IsGenRickartStarRing (Matrix (Fin 4) (Fin 4) (ZMod 4)) := fun hR ↦
  not_isGenWeaklyRickartStarRing_matrix_fin_four_zmod_four
    (@IsGenRickartStarRing.toIsGenWeaklyRickartStarRing _ _ _ hR)

end MatrixFinFourZModFour

/-! ### 4. Orthogonality of $\mathrm{GRP}/\mathrm{GLP}$, Minimality, and Counterexamples -/

section OrthogonalityAndMinimality

/-- In any $*$-ring, if $x y = 0$, $e$ is a generalized right projection of $x$, and $f$ is a
generalized left projection of $y$, then $e f = 0$. -/
theorem IsGenRightProj.mul_isGenLeftProj_eq_zero {R : Type*} [NonUnitalRing R] [StarRing R]
    {x y e f : R} (hxy : x * y = 0) (he : IsGenRightProj x e) (hf : IsGenLeftProj y f) :
    e * f = 0 := by
  rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
  rcases isGenLeftProj_iff.mp hf with ⟨m, hfm⟩
  have hxny : Semigroup.ppow x n * y = 0 := by
    have hy1 : y ∈ rightAnnElem (Semigroup.ppow x 1) := by
      simpa only [Semigroup.ppow_one, mem_rightAnnElem_iff] using hxy
    exact mem_rightAnnElem_iff.mp (rightAnnElem_ppow_mono one_le hy1)
  have hey : e * y = 0 := hen.mul_eq_zero_of_ppow_mul hxny
  have heym : e * Semigroup.ppow y m = 0 := by
    have he1 : e ∈ leftAnnElem (Semigroup.ppow y 1) := by
      simpa only [Semigroup.ppow_one, mem_leftAnnElem_iff] using hey
    exact mem_leftAnnElem_iff.mp (leftAnnElem_ppow_mono one_le he1)
  exact hfm.mul_eq_zero_of_mul_ppow heym

/-- In a generalized Rickart $*$-ring, whenever $x y = 0$, $x$ and $y$ admit a generalized right
projection $e$ and a generalized left projection $f$ with $e f = 0$. -/
theorem IsGenRickartStarRing.exists_isGenRightProj_mul_isGenLeftProj_eq_zero {R : Type*}
    [NonUnitalRing R] [StarRing R] [IsGenRickartStarRing R] {x y : R} (hxy : x * y = 0) :
    ∃ e f : R, IsGenRightProj x e ∧ IsGenLeftProj y f ∧ e * f = 0 := by
  obtain ⟨e, he⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj x
  obtain ⟨f, hf⟩ := IsGenRickartStarRing.exists_isGenLeftProj y
  exact ⟨e, f, he, hf, he.mul_isGenLeftProj_eq_zero hxy hf⟩

/-- Unbundled sharp minimality of `IsGenRightProjAt x n e`: if $f$ is a $*$-projection satisfying
$x^m f = x^m$ for some $m \le n$, then `ProjLE e f` ($e = e f$). -/
theorem IsGenRightProjAt.projLE_of_ppow_mul_eq {R : Type*} [NonUnitalRing R] [StarRing R]
    {x e f : R} {m n : ℕ+} (he : IsGenRightProjAt x n e) (hf : IsStarProjection f) (hmn : m ≤ n)
    (hxf : Semigroup.ppow x m * f = Semigroup.ppow x m) : ProjLE e f :=
  projLE_iff.mpr ⟨he.isStarProjection, hf,
    (StarProjection.mk_le_mk he.isStarProjection hf).mp (he.le_of_ppow_mul_eq hf hmn hxf)⟩

/-- Same-exponent minimality of `IsGenRightProjAt x n e`: $e$ is the smallest $*$-projection $f$
satisfying $x^n f = x^n$ at that exponent $n$. -/
theorem IsGenRightProjAt.projLE_of_same_exp {R : Type*} [NonUnitalRing R] [StarRing R]
    {x e f : R} {n : ℕ+} (he : IsGenRightProjAt x n e) (hf : IsStarProjection f)
    (hxf : Semigroup.ppow x n * f = Semigroup.ppow x n) : ProjLE e f :=
  he.projLE_of_ppow_mul_eq hf le_rfl hxf

end OrthogonalityAndMinimality

section MatrixFinTwoZModThreeCounterexample

private lemma sq_eq_one_of_ne_zero_zmod_three {s : ZMod 3} (hs : s ≠ 0) : s * s = 1 :=
  (by decide : ∀ z : ZMod 3, z ≠ 0 → z * z = 1) s hs

private lemma sum_sq_ne_zero_zmod_three {a b : ZMod 3} (hab : ¬ (a = 0 ∧ b = 0)) :
    a * a + b * b ≠ 0 :=
  (by decide : ∀ u v : ZMod 3, ¬ (u = 0 ∧ v = 0) → u * u + v * v ≠ 0) a b hab

private lemma eq_zero_of_mul_eq_zero_zmod_three {s w : ZMod 3} (hs : s ≠ 0) (h : s * w = 0) :
    w = 0 := by
  have h1 := congrArg (s * ·) h
  rwa [← mul_assoc, sq_eq_one_of_ne_zero_zmod_three hs, one_mul, mul_zero] at h1

private lemma rankOneProj_zmod_three (u v : ZMod 3) (huv : ¬ (u = 0 ∧ v = 0)) :
    let s : ZMod 3 := u * u + v * v
    let vec : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then -v else u
    let g : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun i j ↦ s * vec i * vec j
    IsStarProjection g ∧
      (∀ j : Fin 2, u * g 0 j + v * g 1 j = 0) ∧
      ∀ y : Matrix (Fin 2) (Fin 2) (ZMod 3),
        (∀ j : Fin 2, u * y 0 j + v * y 1 j = 0) → g * y = y := by
  intro s vec g
  have hs_sq : s * s = 1 := sq_eq_one_of_ne_zero_zmod_three (sum_sq_ne_zero_zmod_three huv)
  have hvec_sq : vec 0 * vec 0 + vec 1 * vec 1 = s := by
    change (-v) * (-v) + u * u = u * u + v * v; ring
  refine ⟨isStarProjection_iff'.mpr ⟨?_, ?_⟩, fun j ↦ ?_, fun y hy ↦ ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hcalc :
        (s * vec i * vec 0) * (s * vec 0 * vec j) + (s * vec i * vec 1) * (s * vec 1 * vec j) =
          (s * s) * (vec 0 * vec 0 + vec 1 * vec 1) * vec i * vec j := by ring
    change (s * vec i * vec 0) * (s * vec 0 * vec j) +
      (s * vec i * vec 1) * (s * vec 1 * vec j) = s * vec i * vec j
    rw [hcalc, hs_sq, hvec_sq, one_mul]
  · ext i j
    change star (s * vec j * vec i) = s * vec i * vec j
    rw [star_trivial]; ring
  · change u * (s * (-v) * vec j) + v * (s * u * vec j) = 0; ring
  · ext i j
    have hj := hy j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    · have hid : (s * (-v) * (-v)) * y 0 j + (s * (-v) * u) * y 1 j =
          (s * (u * u + v * v)) * y 0 j - s * u * (u * y 0 j + v * y 1 j) := by ring
      change (s * (-v) * (-v)) * y 0 j + (s * (-v) * u) * y 1 j = y 0 j
      rw [hid, hj, mul_zero, sub_zero]
      change (s * s) * y 0 j = y 0 j
      rw [hs_sq, one_mul]
    · have hid : (s * u * (-v)) * y 0 j + (s * u * u) * y 1 j =
          (s * (u * u + v * v)) * y 1 j - s * v * (u * y 0 j + v * y 1 j) := by ring
      change (s * u * (-v)) * y 0 j + (s * u * u) * y 1 j = y 1 j
      rw [hid, hj, mul_zero, sub_zero]
      change (s * s) * y 1 j = y 1 j
      rw [hs_sq, one_mul]

/-- $M_2(\mathbb{Z}/3\mathbb{Z})$ with transpose involution is a Rickart $*$-ring. -/
theorem isRickartStarRing_matrix_fin_two_zmod_three :
    IsRickartStarRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) where
  exists_rightAnnElem_eq x := by
    by_cases hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 ≠ 0
    · refine ⟨0, .zero _, ?_⟩
      ext y
      simp only [mem_rightAnnElem_iff, Set.mem_range, zero_mul, exists_const]
      refine ⟨fun hxy ↦ (?_ : y = 0).symm, fun hy ↦ by rw [← hy, mul_zero]⟩
      ext i j
      have h0 : x 0 0 * y 0 j + x 0 1 * y 1 j = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hxy 0) j
      have h1 : x 1 0 * y 0 j + x 1 1 * y 1 j = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hxy 1) j
      fin_cases i
      · change y 0 j = 0
        apply eq_zero_of_mul_eq_zero_zmod_three hdet
        calc (x 0 0 * x 1 1 - x 0 1 * x 1 0) * y 0 j
            = x 1 1 * (x 0 0 * y 0 j + x 0 1 * y 1 j) -
                x 0 1 * (x 1 0 * y 0 j + x 1 1 * y 1 j) := by ring
          _ = 0 := by rw [h0, h1, mul_zero, mul_zero, sub_self]
      · change y 1 j = 0
        apply eq_zero_of_mul_eq_zero_zmod_three hdet
        calc (x 0 0 * x 1 1 - x 0 1 * x 1 0) * y 1 j
            = x 0 0 * (x 1 0 * y 0 j + x 1 1 * y 1 j) -
                x 1 0 * (x 0 0 * y 0 j + x 0 1 * y 1 j) := by ring
          _ = 0 := by rw [h0, h1, mul_zero, mul_zero, sub_self]
    · push Not at hdet
      by_cases hrow0 : ¬ (x 0 0 = 0 ∧ x 0 1 = 0)
      · obtain ⟨hg, hker0, hspan⟩ := rankOneProj_zmod_three (x 0 0) (x 0 1) hrow0
        set s : ZMod 3 := x 0 0 * x 0 0 + x 0 1 * x 0 1
        set vec : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then -x 0 1 else x 0 0
        set g : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun i j ↦ s * vec i * vec j
        have hxg : x * g = 0 := by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
          fin_cases i
          · exact hker0 j
          · change x 1 0 * (s * (-x 0 1) * vec j) + x 1 1 * (s * x 0 0 * vec j) = 0
            calc x 1 0 * (s * (-x 0 1) * vec j) + x 1 1 * (s * x 0 0 * vec j)
                = s * (x 0 0 * x 1 1 - x 0 1 * x 1 0) * vec j := by ring
              _ = 0 := by rw [hdet, mul_zero, zero_mul]
        refine ⟨g, hg, ?_⟩
        ext y
        simp only [mem_rightAnnElem_iff, Set.mem_range]
        refine ⟨fun hxy ↦ ⟨y, hspan y fun j ↦ ?_⟩, ?_⟩
        · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hxy 0) j
        · rintro ⟨z, rfl⟩; rw [← mul_assoc, hxg, zero_mul]
      · push Not at hrow0
        by_cases hrow1 : ¬ (x 1 0 = 0 ∧ x 1 1 = 0)
        · obtain ⟨hg, hker1, hspan⟩ := rankOneProj_zmod_three (x 1 0) (x 1 1) hrow1
          set s : ZMod 3 := x 1 0 * x 1 0 + x 1 1 * x 1 1
          set vec : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then -x 1 1 else x 1 0
          set g : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun i j ↦ s * vec i * vec j
          have hxg : x * g = 0 := by
            ext i j
            rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
            fin_cases i
            · simp [hrow0.1, hrow0.2]
            · exact hker1 j
          refine ⟨g, hg, ?_⟩
          ext y
          simp only [mem_rightAnnElem_iff, Set.mem_range]
          refine ⟨fun hxy ↦ ⟨y, hspan y fun j ↦ ?_⟩, ?_⟩
          · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hxy 1) j
          · rintro ⟨z, rfl⟩; rw [← mul_assoc, hxg, zero_mul]
        · push Not at hrow1
          have hx0 : x = 0 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hrow0.1, hrow0.2, hrow1.1, hrow1.2]
          subst hx0
          exact ⟨1, .one _, by ext y; simp⟩

/-- $M_2(\mathbb{Z}/3\mathbb{Z})$ with transpose involution is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_matrix_fin_two_zmod_three :
    IsGenRickartStarRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  let _ := isRickartStarRing_matrix_fin_two_zmod_three
  inferInstance

/-- Counterexample to cross-exponent minimality in generalized Rickart $*$-rings: in
$M_2(\mathbb{Z}/3\mathbb{Z})$ with transpose involution, $x = E_{0,1}$ has generalized right
projection $e = E_{1,1}$ at $n = 1$ and generalized right projection $f = 0$ at $m = 2$, so
$x^m f = x^m$ holds for $m = 2$, yet `¬ ProjLE e f`. -/
theorem exists_not_projLE_of_isGenRightProj_ppow_mul_eq :
    IsGenRickartStarRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧
      ∃ x e f : Matrix (Fin 2) (Fin 2) (ZMod 3),
        IsGenRightProjAt x 1 e ∧
        IsGenRightProj x e ∧
        IsGenRightProjAt x 2 f ∧
        IsStarProjection f ∧
        (∃ m : ℕ+, Semigroup.ppow x m * f = Semigroup.ppow x m) ∧
        e ≠ f ∧
        ¬ ProjLE e f := by
  let x : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 3)
  let e : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ZMod 3)
  have he_proj : IsStarProjection e := by
    refine isStarProjection_iff'.mpr ⟨by simp [e], ?_⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_trivial]
  have h1 : IsGenRightProjAt x 1 e := by
    refine isGenRightProjAt_iff.mpr ⟨he_proj, by simp [x, e], fun y hy ↦ ?_⟩
    ext i j
    rw [Semigroup.ppow_one] at hy
    have h0j : y 1 j = 0 := by
      simpa [x, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hy 0) j
    fin_cases i
    · simp [e, Matrix.mul_apply]
    · simpa [e, Matrix.mul_apply, Fin.sum_univ_two] using h0j
  have hx2 : Semigroup.ppow x 2 = 0 := by
    have h2 : (2 : ℕ+) = 1 + 1 := rfl
    rw [h2, Semigroup.ppow_succ, Semigroup.ppow_one]
    simp [x]
  have he_ne : e ≠ 0 := by
    intro hEq
    have h11 := congrFun (congrFun hEq 1) 1
    simp [e] at h11
  refine ⟨isGenRickartStarRing_matrix_fin_two_zmod_three, x, e, 0, h1, ⟨1, h1⟩,
    isGenRightProjAt_iff.mpr ⟨.zero _, by rw [hx2, zero_mul], fun _ _ ↦ zero_mul _⟩,
    .zero _, ⟨2, by rw [hx2, zero_mul]⟩, he_ne, ?_⟩
  rw [projLE_iff, mul_zero]
  exact fun ⟨_, _, hEq⟩ ↦ he_ne hEq

end MatrixFinTwoZModThreeCounterexample

section ZModTwelveExample

/-- The $*$-projections of $\mathbb{Z}/12\mathbb{Z}$ (with identity involution) are
$0, 1, 4, 9$. -/
theorem isStarProjection_zmod_twelve_iff (x : ZMod 12) :
    IsStarProjection x ↔ x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 9 := by
  simp only [isStarProjection_iff', star_trivial, and_true]
  exact (by decide : ∀ z : ZMod 12, z * z = z ↔ z = 0 ∨ z = 1 ∨ z = 4 ∨ z = 9) x

/-- $\mathbb{Z}/12\mathbb{Z}$ with identity involution is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_zmod_twelve : IsGenRickartStarRing (ZMod 12) where
  exists_ppow_rightAnnElem_eq x := by
    have hproj : IsStarProjection (Semigroup.ppow x 2) := by
      simp only [isStarProjection_iff', Semigroup.ppow_eq_pow, star_trivial, and_true]
      exact (by decide : ∀ z : ZMod 12, z ^ 2 * z ^ 2 = z ^ 2) x
    exact ⟨2, 1 - Semigroup.ppow x 2, hproj.one_sub,
      rightAnnElem_eq_range_one_sub_mul hproj.isIdempotentElem⟩

/-- In $\mathbb{Z}/12\mathbb{Z}$, $4$ is a generalized right projection of $2$ (at $n = 2$). -/
theorem isGenRightProj_two_zmod_twelve : IsGenRightProj (2 : ZMod 12) 4 := by
  refine ⟨2, isGenRightProjAt_iff.mpr ⟨?_, ?_, fun y hy ↦ ?_⟩⟩
  · rw [isStarProjection_zmod_twelve_iff]; simp
  · rw [Semigroup.ppow_eq_pow]; decide
  · have h2 : Semigroup.ppow (2 : ZMod 12) 2 = 4 := by rw [Semigroup.ppow_eq_pow]; decide
    rwa [h2] at hy

/-- In $\mathbb{Z}/12\mathbb{Z}$, $9$ is a generalized left projection of $3$ (at $n = 2$). -/
theorem isGenLeftProj_three_zmod_twelve : IsGenLeftProj (3 : ZMod 12) 9 := by
  refine ⟨2, isGenLeftProjAt_iff.mpr ⟨?_, ?_, fun y hy ↦ ?_⟩⟩
  · rw [isStarProjection_zmod_twelve_iff]; simp
  · rw [Semigroup.ppow_eq_pow]; decide
  · have h3 : Semigroup.ppow (3 : ZMod 12) 2 = 9 := by rw [Semigroup.ppow_eq_pow]; decide
    rwa [h3] at hy

/-- In $\mathbb{Z}/12\mathbb{Z}$, $\mathrm{GRP}(2) = 4$ and $\mathrm{GLP}(3) = 9$ satisfy
$4 \cdot 9 = 0$, whereas $2 \cdot 3 = 6 \neq 0$. -/
theorem exists_isGenRightProj_mul_isGenLeftProj_eq_zero_and_mul_ne_zero :
    IsGenRightProj (2 : ZMod 12) 4 ∧ IsGenLeftProj (3 : ZMod 12) 9 ∧
      (4 : ZMod 12) * 9 = 0 ∧ (2 : ZMod 12) * 3 ≠ 0 :=
  ⟨isGenRightProj_two_zmod_twelve, isGenLeftProj_three_zmod_twelve, by decide, by decide⟩

end ZModTwelveExample

/-! ### 5. Commutant Absorption, $*$-Subrings, Bicommutants, and Unitality Characterizations -/

section SubringsAndCharacterizations

private lemma ppow_comm_of_comm {R : Type*} [Semigroup R] {x s : R} (hxs : x * s = s * x)
    (n : ℕ+) : Semigroup.ppow x n * s = s * Semigroup.ppow x n := by
  induction n using PNat.recOn with
  | one => simpa only [Semigroup.ppow_one] using hxs
  | succ k ih =>
    rw [Semigroup.ppow_succ, mul_assoc, hxs, ← mul_assoc, ih, mul_assoc, ← Semigroup.ppow_succ]

private lemma isGenRightProjAt_subtype_of_mem {R : Type*} [NonUnitalRing R] [StarRing R]
    (B : NonUnitalStarSubalgebra ℤ R) {x : B} {n : ℕ+} {e : R} (heB : e ∈ B)
    (he : IsGenRightProjAt (x : R) n e) :
    IsGenRightProjAt x n (⟨e, heB⟩ : B) := by
  refine isGenRightProjAt_iff.mpr ⟨isStarProjection_subtype_iff.mpr he.isStarProjection, ?_, ?_⟩
  · apply Subtype.ext
    rw [MulMemClass.coe_mul, coe_ppow_subalgebra]
    exact he.ppow_mul
  · intro y hy
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ZeroMemClass.coe_zero]
    apply he.mul_eq_zero_of_ppow_mul
    have hyR : ((Semigroup.ppow x n * y : B) : R) = 0 := congrArg Subtype.val hy
    rwa [MulMemClass.coe_mul, coe_ppow_subalgebra] at hyR

/-- If $S$ is a self-adjoint subset of a $*$-ring $R$, $x \in S'$, and $e$ is a generalized right
projection of $x$, then $s e = e s e = e s$ for every $s \in S$. -/
theorem mul_isGenRightProj_eq_of_mem_commutant {R : Type*} [NonUnitalRing R] [StarRing R]
    {S : Set R} (hS : IsSelfAdjointSet S) {x e : R} (hx : x ∈ commutant S)
    (he : IsGenRightProj x e) :
    ∀ s ∈ S, s * e = e * s * e ∧ e * s * e = e * s := by
  rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
  have hstep : ∀ t ∈ S, e * t * e = e * t := fun t ht ↦ by
    have hxt : Semigroup.ppow x n * t = t * Semigroup.ppow x n :=
      ppow_comm_of_comm (mem_commutant_iff.mp hx t ht) n
    have hkill : Semigroup.ppow x n * (t * e - e * t) = 0 := by
      rw [mul_sub, ← mul_assoc, hxt, mul_assoc, hen.ppow_mul, ← mul_assoc, hen.ppow_mul, hxt,
        sub_self]
    have hekill : e * (t * e - e * t) = 0 := hen.mul_eq_zero_of_ppow_mul hkill
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hen.isStarProjection.isIdempotentElem.eq,
      sub_eq_zero] at hekill
    exact hekill
  intro s hs
  have h1 : e * s * e = e * s := hstep s hs
  have h2 : e * star s * e = e * star s := hstep (star s) (isSelfAdjointSet_iff.mp hS s hs)
  have h2' : s * e = e * s * e := by
    simpa only [star_mul, star_star, hen.isStarProjection.isSelfAdjoint.star_eq, mul_assoc] using
      (congrArg star h2).symm
  exact ⟨h2', h1⟩

/-- Every generalized right projection $e$ of $x \in S'$ for a self-adjoint subset $S \subseteq R$
belongs to the commutant $S'$. -/
theorem IsGenRightProj.mem_commutant_of_isSelfAdjointSet {R : Type*} [NonUnitalRing R] [StarRing R]
    {S : Set R} (hS : IsSelfAdjointSet S) {x e : R} (hx : x ∈ commutant S)
    (he : IsGenRightProj x e) : e ∈ commutant S :=
  mem_commutant_iff.mpr fun s hs ↦
    let ⟨h1, h2⟩ := mul_isGenRightProj_eq_of_mem_commutant hS hx he s hs
    (h1.trans h2).symm

/-- A $*$-subring $B$ of a $*$-ring $R$ that contains a unity element and contains a generalized
right projection in $R$ for each of its elements is a generalized Rickart $*$-ring. -/
theorem isGenRickartStarRing_subalgebra_of_exists_isGenRightProj {R : Type*} [NonUnitalRing R]
    [StarRing R] (B : NonUnitalStarSubalgebra ℤ R)
    (hu : ∃ u ∈ B, ∀ b ∈ B, u * b = b ∧ b * u = b)
    (hGRP : ∀ x ∈ B, ∃ e ∈ B, IsGenRightProj x e) :
    IsGenRickartStarRing B where
  exists_ppow_rightAnnElem_eq x := by
    rcases hu with ⟨u, huB, hu_id⟩
    let uB : B := ⟨u, huB⟩
    have huB_id : ∀ z : B, uB * z = z ∧ z * uB = z := fun z ↦
      ⟨Subtype.ext (hu_id z.1 z.2).1, Subtype.ext (hu_id z.1 z.2).2⟩
    have huB_proj : IsStarProjection uB := isStarProjection_of_isUnity huB_id
    obtain ⟨e, heB, he⟩ := hGRP (x : R) x.2
    rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
    let eB : B := ⟨e, heB⟩
    have henB : IsGenRightProjAt x n eB := isGenRightProjAt_subtype_of_mem B heB hen
    refine ⟨n, uB - eB, henB.isStarProjection.sub_of_mul_eq_left huB_proj (huB_id eB).2, ?_⟩
    rw [henB.rightAnnElem_eq, (range_sub_unity_eq_rightAnnElem huB_id henB.isStarProjection).symm]

/-- If $R$ is a generalized Rickart $*$-ring and $B$ is a $*$-subring of $R$ that possesses a unity
element and contains every generalized right projection in $R$ of each $x \in B$, then $B$ is a
generalized Rickart $*$-ring. -/
theorem IsGenRickartStarRing.subalgebra_of_forall_isGenRightProj {R : Type*} [NonUnitalRing R]
    [StarRing R] [IsGenRickartStarRing R] (B : NonUnitalStarSubalgebra ℤ R)
    (hu : ∃ u ∈ B, ∀ b ∈ B, u * b = b ∧ b * u = b)
    (hGRP : ∀ x ∈ B, ∀ e : R, IsGenRightProj x e → e ∈ B) :
    IsGenRickartStarRing B :=
  isGenRickartStarRing_subalgebra_of_exists_isGenRightProj B hu fun x hx ↦
    let ⟨e, he⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj x
    ⟨e, hGRP x hx e he, he⟩

/-- Unital `StarSubalgebra` specialization: if $R$ is a unital generalized Rickart $*$-ring and
$B : \mathrm{StarSubalgebra}\;\mathbb{Z}\;R$ contains the generalized right projections of its
elements, then $B$ is a generalized Rickart $*$-ring. -/
theorem IsGenRickartStarRing.starSubalgebra_of_forall_isGenRightProj {R : Type*} [Ring R]
    [StarRing R] [IsGenRickartStarRing R] (B : StarSubalgebra ℤ R)
    (hGRP : ∀ x ∈ B, ∀ e : R, IsGenRightProj x e → e ∈ B) :
    IsGenRickartStarRing B :=
  IsGenRickartStarRing.subalgebra_of_forall_isGenRightProj B.toNonUnitalStarSubalgebra
    ⟨1, one_mem B, fun b _ ↦ ⟨one_mul b, mul_one b⟩⟩ hGRP

/-- If $B$ is a $*$-subring of a $*$-ring $R$ satisfying $B = B''$, then every generalized right
projection $e \in R$ of any $x \in B$ belongs to $B$. -/
theorem mem_of_bicommutant_eq_of_isGenRightProj {R : Type*} [NonUnitalRing R] [StarRing R]
    (B : NonUnitalStarSubalgebra ℤ R) (hB : (B : Set R) = bicommutant (B : Set R))
    {x e : R} (hx : x ∈ B) (he : IsGenRightProj x e) : e ∈ B := by
  have hS : IsSelfAdjointSet (commutant (B : Set R)) :=
    IsSelfAdjointSet.commutant (isSelfAdjointSet_iff.mpr fun _ hb ↦ star_mem hb)
  have hx' : x ∈ commutant (commutant (B : Set R)) := by rw [← bicommutant_def, ← hB]; exact hx
  have he' : e ∈ bicommutant (B : Set R) := by
    rw [bicommutant_def]; exact he.mem_commutant_of_isSelfAdjointSet hS hx'
  rwa [← hB] at he'

/-- If $R$ is a generalized Rickart $*$-ring and $B$ is a $*$-subring of $R$ satisfying $B = B''$,
then $B$ is a generalized Rickart $*$-ring. -/
theorem IsGenRickartStarRing.of_bicommutant_eq {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsGenRickartStarRing R] (B : NonUnitalStarSubalgebra ℤ R)
    (hB : (B : Set R) = bicommutant (B : Set R)) :
    IsGenRickartStarRing B := by
  obtain ⟨u, _, hu⟩ := exists_unity_of_isGenRickartStarRing R
  have hu_mem : u ∈ B := by
    have hu_bicomm : u ∈ bicommutant (B : Set R) :=
      mem_bicommutant_iff.mpr fun y _ ↦ (hu y).1.trans (hu y).2.symm
    exact SetLike.mem_coe.mp (hB ▸ hu_bicomm)
  exact IsGenRickartStarRing.subalgebra_of_forall_isGenRightProj B
    ⟨u, hu_mem, fun b _ ↦ hu b⟩ (fun _ hx _ he ↦ mem_of_bicommutant_eq_of_isGenRightProj B hB hx he)

/-- In a unital $*$-ring $R$, `IsGenRightProjAt x n e` implies $r(x^n) = (1 - e) R$. -/
theorem IsGenRightProjAt.rightAnnElem_pow_eq_range_one_sub_mul {R : Type*} [Ring R] [StarRing R]
    {x e : R} {n : ℕ+} (he : IsGenRightProjAt x n e) :
    rightAnnElem (x ^ (n : ℕ)) = Set.range ((1 - e) * ·) := by
  rw [← Semigroup.ppow_eq_pow, he.rightAnnElem_eq,
    rightAnnElem_eq_range_one_sub_mul he.isStarProjection.isIdempotentElem]

/-- In a unital $*$-ring $R$, if $e$ is a generalized right projection of $x$, then
$r(x^n) = (1 - e) R$ for some $n \in \mathbb{N}_+$. -/
theorem IsGenRightProj.exists_rightAnnElem_pow_eq_range_one_sub_mul {R : Type*} [Ring R]
    [StarRing R] {x e : R} (he : IsGenRightProj x e) :
    ∃ n : ℕ+, rightAnnElem (x ^ (n : ℕ)) = Set.range ((1 - e) * ·) :=
  let ⟨n, hn⟩ := isGenRightProj_iff.mp he
  ⟨n, hn.rightAnnElem_pow_eq_range_one_sub_mul⟩

/-- In a unital generalized Rickart $*$-ring $R$, every $x \in R$ admits a generalized right
projection $e$ and $n \in \mathbb{N}_+$ with $r(x^n) = (1 - e) R$. -/
theorem IsGenRickartStarRing.exists_isGenRightProj_and_rightAnnElem_pow_eq {R : Type*} [Ring R]
    [StarRing R] [IsGenRickartStarRing R] (x : R) :
    ∃ (e : R) (n : ℕ+),
      IsGenRightProj x e ∧ rightAnnElem (x ^ (n : ℕ)) = Set.range ((1 - e) * ·) := by
  obtain ⟨e, he⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj x
  obtain ⟨n, hn⟩ := he.exists_rightAnnElem_pow_eq_range_one_sub_mul
  exact ⟨e, n, he, hn⟩

/-- A $*$-ring $R$ is a generalized Rickart $*$-ring if and only if $R$ has a unity element and
for every $x \in R$ there exist $n \in \mathbb{N}_+$ and a $*$-projection $e \in R$ with
$r(x^n) = r(e)$. -/
theorem isGenRickartStarRing_iff_exists_unity_and_rightAnnElem_eq (R : Type*) [NonUnitalRing R]
    [StarRing R] :
    IsGenRickartStarRing R ↔
      (∃ u : R, ∀ x : R, u * x = x ∧ x * u = x) ∧
        ∀ x : R, ∃ (n : ℕ+) (e : R),
          IsStarProjection e ∧ rightAnnElem (Semigroup.ppow x n) = rightAnnElem e := by
  refine ⟨fun hR ↦ ?_, fun ⟨⟨u, hu⟩, hAnn⟩ ↦ ?_⟩
  · obtain ⟨u, _, hu⟩ := @exists_unity_of_isGenRickartStarRing R _ _ hR
    refine ⟨⟨u, hu⟩, fun x ↦ ?_⟩
    obtain ⟨n, e, hen⟩ := @exists_isGenRightProjAt_of_isGenRickartStarRing R _ _ hR x
    exact ⟨n, e, hen.isStarProjection, hen.rightAnnElem_eq⟩
  · have hu_proj : IsStarProjection u := isStarProjection_of_isUnity hu
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨n, e, he, hEq⟩ := hAnn x
    refine ⟨n, u - e, he.sub_of_mul_eq_left hu_proj (hu e).2, ?_⟩
    rw [hEq, (range_sub_unity_eq_rightAnnElem hu he).symm]

/-- Unital specialization of `isGenRickartStarRing_iff_exists_unity_and_rightAnnElem_eq`. -/
theorem isGenRickartStarRing_iff_exists_rightAnnElem_eq (R : Type*) [Ring R] [StarRing R] :
    IsGenRickartStarRing R ↔
      ∀ x : R, ∃ (n : ℕ+) (e : R),
        IsStarProjection e ∧ rightAnnElem (Semigroup.ppow x n) = rightAnnElem e := by
  rw [isGenRickartStarRing_iff_exists_unity_and_rightAnnElem_eq]
  exact and_iff_right ⟨1, fun x ↦ ⟨one_mul x, mul_one x⟩⟩

/-- $R$ is a generalized Rickart $*$-ring if and only if $R$ is a generalized weakly Rickart
$*$-ring with unity. -/
theorem isGenRickartStarRing_iff_isGenWeaklyRickartStarRing_and_exists_unity (R : Type*)
    [NonUnitalRing R] [StarRing R] :
    IsGenRickartStarRing R ↔
      IsGenWeaklyRickartStarRing R ∧ ∃ u : R, ∀ x : R, u * x = x ∧ x * u = x := by
  refine ⟨fun hR ↦ ?_, fun ⟨hW, hu⟩ ↦ ?_⟩
  · obtain ⟨u, _, hu⟩ := @exists_unity_of_isGenRickartStarRing R _ _ hR
    exact ⟨@IsGenRickartStarRing.toIsGenWeaklyRickartStarRing R _ _ hR, ⟨u, hu⟩⟩
  · rw [isGenRickartStarRing_iff_exists_unity_and_rightAnnElem_eq]
    refine ⟨hu, fun x ↦ ?_⟩
    obtain ⟨e, he⟩ := @IsGenWeaklyRickartStarRing.exists_isGenRightProj R _ _ hW x
    rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
    exact ⟨n, e, hen.isStarProjection, hen.rightAnnElem_eq⟩

/-- For a unital $*$-ring $R$, `IsGenRickartStarRing R` and `IsGenWeaklyRickartStarRing R` are
equivalent. -/
theorem isGenRickartStarRing_iff_isGenWeaklyRickartStarRing (R : Type*) [Ring R] [StarRing R] :
    IsGenRickartStarRing R ↔ IsGenWeaklyRickartStarRing R := by
  rw [isGenRickartStarRing_iff_isGenWeaklyRickartStarRing_and_exists_unity]
  exact and_iff_left ⟨1, fun x ↦ ⟨one_mul x, mul_one x⟩⟩

end SubringsAndCharacterizations

/-! ### 6. Finitely Supported Complex Sequences (Non-Unital Example) -/

section FinSuppComplexSeqExample

/-- The non-unital $\mathbb{C}$-$*$-algebra of finitely supported complex sequences
$\mathbb{N} \to \mathbb{C}$ with componentwise operations and complex-conjugation involution. -/
def finSuppComplexSeq : NonUnitalStarSubalgebra ℂ (ℕ → ℂ) where
  carrier := {x : ℕ → ℂ | (Function.support x).Finite}
  mul_mem' {a b} ha _ := ha.subset fun i hi hai ↦ hi (by simp [hai])
  add_mem' {a b} ha hb := (ha.union hb).subset (Function.support_add a b)
  zero_mem' := by simp
  smul_mem' c {a} ha := ha.subset fun i hi hai ↦ hi (by simp [hai])
  star_mem' {a} ha := ha.subset fun i hi ↦ by
    simp only [Function.mem_support, Pi.star_apply, star_ne_zero] at hi ⊢; exact hi

/-- Definitional carrier of `finSuppComplexSeq`. -/
theorem coe_finSuppComplexSeq :
    (finSuppComplexSeq : Set (ℕ → ℂ)) = {x : ℕ → ℂ | (Function.support x).Finite} := rfl

/-- Membership characterization for `finSuppComplexSeq`. -/
@[simp, grind =] theorem mem_finSuppComplexSeq_iff {x : ℕ → ℂ} :
    x ∈ finSuppComplexSeq ↔ (Function.support x).Finite := Iff.rfl

/-- Tail-vanishing characterization of `finSuppComplexSeq`: $x \in \mathrm{finSuppComplexSeq}$ if
and only if there exists $m \in \mathbb{N}$ such that $x_k = 0$ for all $k > m$. -/
theorem mem_finSuppComplexSeq_iff_exists_bound {x : ℕ → ℂ} :
    x ∈ finSuppComplexSeq ↔ ∃ m : ℕ, ∀ k : ℕ, m < k → x k = 0 := by
  rw [mem_finSuppComplexSeq_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · classical
    refine ⟨hx.toFinset.sup id, fun k hk ↦ ?_⟩
    by_contra hne
    exact not_le_of_gt hk (Finset.le_sup (f := id) (hx.mem_toFinset.mpr hne))
  · refine (Set.finite_Iic m).subset fun k hk ↦ ?_
    rw [Set.mem_Iic]
    by_contra hle
    exact hk (hm k (lt_of_not_ge hle))

/-- Coordinate pulse sequence $\delta_k \cdot c$ in `finSuppComplexSeq`. -/
noncomputable def finSuppSingle (k : ℕ) (c : ℂ) : finSuppComplexSeq :=
  ⟨Pi.single (M := fun _ : ℕ ↦ ℂ) k c, by
    rw [mem_finSuppComplexSeq_iff]
    refine (Set.finite_singleton k).subset fun i hi ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hne
    exact hi (by simp [hne])⟩

/-- Coordinate evaluation of `finSuppSingle`. -/
@[simp, grind =] theorem finSuppSingle_apply (k : ℕ) (c : ℂ) (i : ℕ) :
    (finSuppSingle k c : ℕ → ℂ) i = Pi.single (M := fun _ : ℕ ↦ ℂ) k c i := rfl

/-- An element of `finSuppComplexSeq` is a $*$-projection if and only if each coordinate equals
$0$ or $1$. -/
theorem isStarProjection_finSuppComplexSeq_iff (e : finSuppComplexSeq) :
    IsStarProjection e ↔ ∀ i : ℕ, (e : ℕ → ℂ) i = 0 ∨ (e : ℕ → ℂ) i = 1 := by
  rw [isStarProjection_subtype_iff, isStarProjection_iff']
  refine ⟨fun ⟨hidem, _⟩ i ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have hi : (e : ℕ → ℂ) i * (e : ℕ → ℂ) i = (e : ℕ → ℂ) i := congrFun hidem i
    have hsub : (e : ℕ → ℂ) i * ((e : ℕ → ℂ) i - 1) = 0 := by rw [mul_sub, mul_one, hi, sub_self]
    exact (mul_eq_zero.mp hsub).imp id sub_eq_zero.mp
  · ext i; rcases h i with hi | hi <;> simp [hi]
  · ext i; rcases h i with hi | hi <;> simp [hi]

/-- `finSuppComplexSeq` is a weakly Rickart $*$-ring via the support indicator projection. -/
instance instIsWeaklyRickartStarRingFinSuppComplexSeq :
    IsWeaklyRickartStarRing finSuppComplexSeq where
  exists_isRightProj x := by
    classical
    let eFun : ℕ → ℂ := fun i ↦ if (x : ℕ → ℂ) i = 0 then 0 else 1
    have he_mem : eFun ∈ finSuppComplexSeq := by
      rw [mem_finSuppComplexSeq_iff]
      refine x.2.subset fun i hi ↦ ?_
      simp only [eFun, Function.mem_support] at hi ⊢
      intro hxi; simp [hxi] at hi
    let e : finSuppComplexSeq := ⟨eFun, he_mem⟩
    refine ⟨e, isRightProj_iff.mpr ⟨?_, ?_, fun y hy ↦ ?_⟩⟩
    · rw [isStarProjection_finSuppComplexSeq_iff]
      intro i; by_cases hxi : (x : ℕ → ℂ) i = 0 <;> simp [e, eFun, hxi]
    · ext i
      change (x : ℕ → ℂ) i * eFun i = (x : ℕ → ℂ) i
      by_cases hxi : (x : ℕ → ℂ) i = 0 <;> simp [eFun, hxi]
    · ext i
      change eFun i * (y : ℕ → ℂ) i = 0
      by_cases hxi : (x : ℕ → ℂ) i = 0
      · simp [eFun, hxi]
      · have hyi : (x : ℕ → ℂ) i * (y : ℕ → ℂ) i = 0 := congrFun (congrArg Subtype.val hy) i
        rcases mul_eq_zero.mp hyi with h0 | hy0
        · exact False.elim (hxi h0)
        · simp [eFun, hxi, hy0]

/-- `finSuppComplexSeq` is a generalized weakly Rickart $*$-ring. -/
instance instIsGenWeaklyRickartStarRingFinSuppComplexSeq :
    IsGenWeaklyRickartStarRing finSuppComplexSeq := inferInstance

/-- Direct annihilator obstruction on `finSuppComplexSeq`: for $x = \delta_1$, no positive power
$x^n$ has right annihilator generated on the left by any $e \in \mathrm{finSuppComplexSeq}$. -/
theorem rightAnnElem_ppow_single_ne_range_finSuppComplexSeq (n : ℕ+) (e : finSuppComplexSeq) :
    rightAnnElem (Semigroup.ppow (finSuppSingle 1 1) n) ≠ Set.range (e * ·) := by
  have hx_idem : IsIdempotentElem (finSuppSingle 1 1) := by
    change finSuppSingle 1 1 * finSuppSingle 1 1 = finSuppSingle 1 1
    ext i
    change (finSuppSingle 1 1 : ℕ → ℂ) i * (finSuppSingle 1 1 : ℕ → ℂ) i =
      (finSuppSingle 1 1 : ℕ → ℂ) i
    by_cases hi : i = 1 <;> simp [hi]
  rw [Semigroup.IsIdempotentElem.ppow_eq hx_idem n]
  intro hEq
  obtain ⟨m, hm⟩ := mem_finSuppComplexSeq_iff_exists_bound.mp e.2
  let k : ℕ := m + 2
  have hmk : m < k := by omega
  have hk1 : k ≠ 1 := by omega
  have hw_ann : finSuppSingle k 1 ∈ rightAnnElem (finSuppSingle 1 1) := by
    rw [mem_rightAnnElem_iff]
    ext i
    change (finSuppSingle 1 1 : ℕ → ℂ) i * (finSuppSingle k 1 : ℕ → ℂ) i = 0
    by_cases hi : i = 1
    · subst hi; simp [hk1]
    · simp [hi]
  rcases (hEq ▸ hw_ann : finSuppSingle k 1 ∈ Set.range (e * ·)) with ⟨z, hz⟩
  have hzk := congrFun (congrArg Subtype.val hz) k
  change (e : ℕ → ℂ) k * (z : ℕ → ℂ) k = (finSuppSingle k 1 : ℕ → ℂ) k at hzk
  rw [hm k hmk, zero_mul, finSuppSingle_apply, Pi.single_eq_same] at hzk
  exact zero_ne_one hzk

/-- `finSuppComplexSeq` has no multiplicative identity element. -/
theorem not_exists_unity_finSuppComplexSeq :
    ¬ ∃ u : finSuppComplexSeq, ∀ x : finSuppComplexSeq, u * x = x ∧ x * u = x := by
  rintro ⟨u, hu⟩
  obtain ⟨m, hm⟩ := mem_finSuppComplexSeq_iff_exists_bound.mp u.2
  have hmw := congrFun (congrArg Subtype.val (hu (finSuppSingle (m + 1) 1)).1) (m + 1)
  change (u : ℕ → ℂ) (m + 1) * (finSuppSingle (m + 1) 1 : ℕ → ℂ) (m + 1) =
    (finSuppSingle (m + 1) 1 : ℕ → ℂ) (m + 1) at hmw
  rw [hm (m + 1) (Nat.lt_succ_self m), zero_mul, finSuppSingle_apply, Pi.single_eq_same] at hmw
  exact zero_ne_one hmw

/-- `finSuppComplexSeq` is not a generalized Rickart $*$-ring. -/
theorem not_isGenRickartStarRing_finSuppComplexSeq :
    ¬ IsGenRickartStarRing finSuppComplexSeq := fun hR ↦
  let ⟨n, e, _, hEq⟩ :=
    @IsGenRickartStarRing.exists_ppow_rightAnnElem_eq finSuppComplexSeq _ _ hR (finSuppSingle 1 1)
  rightAnnElem_ppow_single_ne_range_finSuppComplexSeq n e hEq

end FinSuppComplexSeqExample

/-! ### 7. Center, Weakly Proper Involution, and Annihilator Characterization -/

section CenterAndWeaklyProper

/-- If $x \in Z(R)$ is central in a $*$-ring $R$ and $e$ is a generalized right projection of $x$,
then $e \in Z(R)$. -/
theorem IsGenRightProj.mem_center_of_mem_center {R : Type*} [NonUnitalRing R] [StarRing R]
    {x e : R} (hx : x ∈ Set.center R) (he : IsGenRightProj x e) :
    e ∈ Set.center R := by
  have hS : IsSelfAdjointSet (Set.univ : Set R) := isSelfAdjointSet_iff.mpr fun _ _ ↦ trivial
  have hx' : x ∈ commutant (Set.univ : Set R) := by rwa [commutant_univ]
  have he' := he.mem_commutant_of_isSelfAdjointSet hS hx'
  rwa [commutant_univ] at he'

/-- The center `NonUnitalStarSubalgebra.center ℤ R` of any generalized weakly Rickart $*$-ring $R$
is itself a generalized weakly Rickart $*$-ring. -/
instance instIsGenWeaklyRickartStarRingCenter {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsGenWeaklyRickartStarRing R] :
    IsGenWeaklyRickartStarRing (NonUnitalStarSubalgebra.center ℤ R) where
  exists_isGenRightProj x := by
    obtain ⟨e, he⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj (x : R)
    have he_center : e ∈ NonUnitalStarSubalgebra.center ℤ R := he.mem_center_of_mem_center x.2
    rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
    exact ⟨⟨e, he_center⟩, n,
      isGenRightProjAt_subtype_of_mem (NonUnitalStarSubalgebra.center ℤ R) he_center hen⟩

private lemma mul_ppow_eq_zero_of_mul_eq_zero {R : Type*} [SemigroupWithZero R] {a b : R}
    (hab : a * b = 0) (n : ℕ+) : a * Semigroup.ppow b n = 0 := by
  induction n using PNat.recOn with
  | one => simpa only [Semigroup.ppow_one] using hab
  | succ k ih => rw [Semigroup.ppow_succ, ← mul_assoc, ih, zero_mul]

/-- In a generalized weakly Rickart $*$-ring $R$, for every $x \in R$ there exists
$n \in \mathbb{N}_+$ such that $r(x^n) \cap (x^*)^n R = \{0\}$. -/
theorem IsGenWeaklyRickartStarRing.exists_ppow_rightAnnElem_inter_range_eq {R : Type*}
    [NonUnitalRing R] [StarRing R] [IsGenWeaklyRickartStarRing R] (x : R) :
    ∃ n : ℕ+,
      rightAnnElem (Semigroup.ppow x n) ∩ Set.range (Semigroup.ppow (star x) n * ·) = {0} := by
  obtain ⟨e, he⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj x
  rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
  refine ⟨n, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, mem_rightAnnElem_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxny, s, hs⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hey : e * y = 0 := hen.mul_eq_zero_of_ppow_mul hxny
    have hstar_abs : e * Semigroup.ppow (star x) n = Semigroup.ppow (star x) n := by
      rw [ppow_star]
      simpa only [star_mul, hen.isStarProjection.isSelfAdjoint.star_eq] using
        congrArg star hen.ppow_mul
    calc y = Semigroup.ppow (star x) n * s := hs.symm
      _ = (e * Semigroup.ppow (star x) n) * s := by rw [hstar_abs]
      _ = e * (Semigroup.ppow (star x) n * s) := mul_assoc _ _ _
      _ = e * y := by rw [hs]
      _ = 0 := hey
  · subst hy; exact ⟨mul_zero _, 0, mul_zero _⟩

/-- Every generalized weakly Rickart $*$-ring has a weakly proper involution. -/
instance IsGenWeaklyRickartStarRing.toIsWeaklyProperStar {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsGenWeaklyRickartStarRing R] : IsWeaklyProperStar R where
  exists_ppow_eq_zero_of_mul_star_self {x} hx := by
    obtain ⟨e, he⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj x
    rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
    have hxn_star : Semigroup.ppow x n * star x = 0 := by
      have h1 : star x ∈ rightAnnElem (Semigroup.ppow x 1) := by
        simpa only [Semigroup.ppow_one, mem_rightAnnElem_iff] using hx
      exact mem_rightAnnElem_iff.mp (rightAnnElem_ppow_mono one_le h1)
    have hxn_star_n : Semigroup.ppow x n * Semigroup.ppow (star x) n = 0 :=
      mul_ppow_eq_zero_of_mul_eq_zero hxn_star n
    have he_star_n : e * Semigroup.ppow (star x) n = 0 := hen.mul_eq_zero_of_ppow_mul hxn_star_n
    rw [ppow_star] at he_star_n
    have hxne0 : Semigroup.ppow x n * e = 0 := by
      simpa only [star_mul, star_star, hen.isStarProjection.isSelfAdjoint.star_eq, star_zero] using
        congrArg star he_star_n
    exact ⟨n, hen.ppow_mul.symm.trans hxne0⟩

/-- In a generalized Rickart $*$-ring $R$, for every $x \in R$ there exists $n \in \mathbb{N}_+$
with $r(x^n) \cap (x^*)^n R = \{0\}$. -/
theorem IsGenRickartStarRing.exists_ppow_rightAnnElem_inter_range_eq {R : Type*} [NonUnitalRing R]
    [StarRing R] [IsGenRickartStarRing R] (x : R) :
    ∃ n : ℕ+,
      rightAnnElem (Semigroup.ppow x n) ∩ Set.range (Semigroup.ppow (star x) n * ·) = {0} :=
  IsGenWeaklyRickartStarRing.exists_ppow_rightAnnElem_inter_range_eq x

/-- The involution on any generalized Rickart $*$-ring is weakly proper. -/
theorem IsGenRickartStarRing.isWeaklyProperStar (R : Type*) [NonUnitalRing R] [StarRing R]
    [IsGenRickartStarRing R] : IsWeaklyProperStar R := inferInstance

/-- Unconditional forward implication for generalized weakly Rickart $*$-rings: $*$ is weakly
proper and every $x \in R$ admits $n \in \mathbb{N}_+$ and a $*$-projection $e \in R$ with
$r(x^n) = r(e)$. -/
theorem IsGenWeaklyRickartStarRing.weaklyProper_and_exists_rightAnnElem_eq (R : Type*)
    [NonUnitalRing R] [StarRing R] [IsGenWeaklyRickartStarRing R] :
    IsWeaklyProperStar R ∧
      ∀ x : R, ∃ (n : ℕ+) (e : R),
        IsStarProjection e ∧ rightAnnElem (Semigroup.ppow x n) = rightAnnElem e := by
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨e, he⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj x
  rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
  exact ⟨n, e, hen.isStarProjection, hen.rightAnnElem_eq⟩

/-- Sharp repaired annihilator characterization of generalized weakly Rickart $*$-rings: under
trivial left ring annihilator $l(R) = \{0\}$, $R$ is a generalized weakly Rickart $*$-ring if and
only if $*$ is weakly proper and every $x \in R$ admits $n \in \mathbb{N}_+$ and a $*$-projection
$e \in R$ with $r(x^n) = r(e)$. -/
theorem isGenWeaklyRickartStarRing_iff_of_leftAnn_univ_eq_zero {R : Type*} [NonUnitalRing R]
    [StarRing R] (hAnn : leftAnn (Set.univ : Set R) = {0}) :
    IsGenWeaklyRickartStarRing R ↔
      IsWeaklyProperStar R ∧
        ∀ x : R, ∃ (n : ℕ+) (e : R),
          IsStarProjection e ∧ rightAnnElem (Semigroup.ppow x n) = rightAnnElem e := by
  refine ⟨fun hW ↦ @IsGenWeaklyRickartStarRing.weaklyProper_and_exists_rightAnnElem_eq R _ _ hW,
    fun ⟨_, hRight⟩ ↦ ⟨fun x ↦ ?_⟩⟩
  obtain ⟨n, e, he, hEq⟩ := hRight x
  have hxne : Semigroup.ppow x n * e = Semigroup.ppow x n := by
    have hmem : Semigroup.ppow x n * e - Semigroup.ppow x n ∈ leftAnn (Set.univ : Set R) := by
      rw [mem_leftAnn_iff]
      intro y _
      have hey : e * y - y ∈ rightAnnElem e := by
        rw [mem_rightAnnElem_iff, mul_sub, ← mul_assoc, he.isIdempotentElem.eq, sub_self]
      have hxny : Semigroup.ppow x n * (e * y - y) = 0 := by rwa [← mem_rightAnnElem_iff, hEq]
      rw [sub_mul, mul_assoc]
      simpa only [mul_sub] using hxny
    rwa [hAnn, Set.mem_singleton_iff, sub_eq_zero] at hmem
  refine ⟨e, n, isGenRightProjAt_iff.mpr ⟨he, hxne, fun y hy ↦ ?_⟩⟩
  exact mem_rightAnnElem_iff.mp (hEq ▸ mem_rightAnnElem_iff.mpr hy)

/-- Every unital $*$-ring satisfies $l(R) = \{0\}$. -/
theorem leftAnn_univ_eq_zero_of_ring (R : Type*) [Ring R] :
    leftAnn (Set.univ : Set R) = {0} := by
  ext z
  simp only [mem_leftAnn_iff, Set.mem_univ, forall_const, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by simpa only [mul_one] using h 1, fun hz ↦ by subst hz; exact zero_mul⟩

/-- Every $*$-ring with a proper involution satisfies $l(R) = \{0\}$. -/
theorem leftAnn_univ_eq_zero_of_isProperStar (R : Type*) [NonUnitalRing R] [StarRing R]
    [IsProperStar R] : leftAnn (Set.univ : Set R) = {0} := by
  ext z
  simp only [mem_leftAnn_iff, Set.mem_univ, forall_const, Set.mem_singleton_iff]
  exact ⟨fun h ↦ mul_star_self_eq_zero.mp (h (star z)),
    fun hz ↦ by subst hz; exact zero_mul⟩

/-- The non-unital sequence $*$-ring `finSuppComplexSeq` satisfies $l(R) = \{0\}$. -/
theorem leftAnn_univ_eq_zero_finSuppComplexSeq :
    leftAnn (Set.univ : Set finSuppComplexSeq) = {0} :=
  leftAnn_univ_eq_zero_of_isProperStar finSuppComplexSeq

end CenterAndWeaklyProper

/-! ### 8. Non-Unital Anti-Diagonal Matrix Subring Counterexample -/

section AntiDiagCounterexample

/-- The non-unital $*$-subring of `AntiDiagMatrix 3 ℤ` consisting of matrices vanishing in
column $0$ and row $2$ (supported on entries $(0,1), (0,2), (1,1), (1,2)$). -/
def antiDiagBlockSubring : NonUnitalStarSubalgebra ℤ (AntiDiagMatrix 3 ℤ) where
  carrier :=
    {M : AntiDiagMatrix 3 ℤ | (∀ i : Fin 3, M.toMat i 0 = 0) ∧ ∀ j : Fin 3, M.toMat 2 j = 0}
  mul_mem' {M N} hM hN :=
    ⟨fun i ↦ by
      change (M.toMat * N.toMat) i 0 = 0
      simp [Matrix.mul_apply, hN.1],
     fun j ↦ by
      change (M.toMat * N.toMat) 2 j = 0
      simp [Matrix.mul_apply, hM.2]⟩
  add_mem' {M N} hM hN :=
    ⟨fun i ↦ by change M.toMat i 0 + N.toMat i 0 = 0; rw [hM.1 i, hN.1 i, add_zero],
     fun j ↦ by change M.toMat 2 j + N.toMat 2 j = 0; rw [hM.2 j, hN.2 j, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' n {M} hM :=
    ⟨fun i ↦ by change n • M.toMat i 0 = 0; rw [hM.1 i, smul_zero],
     fun j ↦ by change n • M.toMat 2 j = 0; rw [hM.2 j, smul_zero]⟩
  star_mem' {M} hM :=
    ⟨fun i ↦ by
      rw [AntiDiagMatrix.toMat_star]; change star (M.toMat 2 i.rev) = 0
      rw [hM.2 i.rev, star_zero],
     fun j ↦ by
      rw [AntiDiagMatrix.toMat_star]; change star (M.toMat j.rev 0) = 0
      rw [hM.1 j.rev, star_zero]⟩

/-- Definitional carrier of `antiDiagBlockSubring`. -/
theorem coe_antiDiagBlockSubring :
    (antiDiagBlockSubring : Set (AntiDiagMatrix 3 ℤ)) =
      {M : AntiDiagMatrix 3 ℤ |
        (∀ i : Fin 3, M.toMat i 0 = 0) ∧ ∀ j : Fin 3, M.toMat 2 j = 0} := rfl

/-- Membership characterization for `antiDiagBlockSubring`. -/
@[simp, grind =] theorem mem_antiDiagBlockSubring_iff {M : AntiDiagMatrix 3 ℤ} :
    M ∈ antiDiagBlockSubring ↔
      (∀ i : Fin 3, M.toMat i 0 = 0) ∧ ∀ j : Fin 3, M.toMat 2 j = 0 := Iff.rfl

private lemma mul_toMat_apply_antiDiagBlockSubring (M N : antiDiagBlockSubring) (i j : Fin 3) :
    ((M * N : antiDiagBlockSubring) : AntiDiagMatrix 3 ℤ).toMat i j =
      (M : AntiDiagMatrix 3 ℤ).toMat i 1 * (N : AntiDiagMatrix 3 ℤ).toMat 1 j := by
  change ((M : AntiDiagMatrix 3 ℤ).toMat * (N : AntiDiagMatrix 3 ℤ).toMat) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_three, M.2.1 i, N.2.2 j, zero_mul, mul_zero, zero_add,
    add_zero]

/-- The involution on `antiDiagBlockSubring` is weakly proper ($M M^* = 0 \implies M^2 = 0$). -/
theorem isWeaklyProperStar_antiDiagBlockSubring : IsWeaklyProperStar antiDiagBlockSubring where
  exists_ppow_eq_zero_of_mul_star_self {M} hM := by
    have hcol1 : ∀ i : Fin 3, (M : AntiDiagMatrix 3 ℤ).toMat i 1 = 0 := fun i ↦ by
      have hentry :
          ((M * star M : antiDiagBlockSubring) : AntiDiagMatrix 3 ℤ).toMat i i.rev = 0 := by
        rw [hM]; rfl
      rw [mul_toMat_apply_antiDiagBlockSubring] at hentry
      have hst : ((star M : antiDiagBlockSubring) : AntiDiagMatrix 3 ℤ).toMat 1 i.rev =
          (M : AntiDiagMatrix 3 ℤ).toMat i 1 := by
        change (star (M : AntiDiagMatrix 3 ℤ)).toMat 1 i.rev = _
        rw [AntiDiagMatrix.toMat_star, Fin.rev_rev, star_trivial]
        rfl
      rw [hst] at hentry
      exact mul_self_eq_zero.mp hentry
    refine ⟨2, ?_⟩
    have h2 : (2 : ℕ+) = 1 + 1 := rfl
    rw [h2, Semigroup.ppow_succ, Semigroup.ppow_one]
    apply Subtype.ext
    ext i j
    rw [mul_toMat_apply_antiDiagBlockSubring, hcol1 i, zero_mul]
    rfl

/-- Every element $x \in \mathrm{antiDiagBlockSubring}$ satisfies $r(x^n) = r(e)$ (at $n = 1$)
for a $*$-projection $e \in \mathrm{antiDiagBlockSubring}$. -/
theorem exists_rightAnnElem_eq_antiDiagBlockSubring (x : antiDiagBlockSubring) :
    ∃ (n : ℕ+) (e : antiDiagBlockSubring),
      IsStarProjection e ∧ rightAnnElem (Semigroup.ppow x n) = rightAnnElem e := by
  by_cases hcol : ∀ i : Fin 3, (x : AntiDiagMatrix 3 ℤ).toMat i 1 = 0
  · refine ⟨1, 0, .zero _, ?_⟩
    rw [Semigroup.ppow_one, rightAnnElem_zero]
    ext y
    simp only [mem_rightAnnElem_iff, Set.mem_univ, iff_true]
    apply Subtype.ext; ext i j
    rw [mul_toMat_apply_antiDiagBlockSubring, hcol i, zero_mul]; rfl
  · push Not at hcol
    obtain ⟨i₀, hi₀⟩ := hcol
    let eMat : AntiDiagMatrix 3 ℤ :=
      AntiDiagMatrix.ofMat (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℤ))
    have he_mem : eMat ∈ antiDiagBlockSubring := by
      rw [mem_antiDiagBlockSubring_iff]
      exact ⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide⟩
    let e : antiDiagBlockSubring := ⟨eMat, he_mem⟩
    have he_proj : IsStarProjection e := by
      rw [isStarProjection_subtype_iff]
      change IsStarProjection eMat
      rw [isStarProjection_iff']
      refine ⟨?_, ?_⟩
      · ext i j
        change (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℤ) *
          Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℤ)) i j =
          Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℤ) i j
        simp
      · rw [AntiDiagMatrix.star_ofMat_single, star_one]; rfl
    refine ⟨1, e, he_proj, ?_⟩
    rw [Semigroup.ppow_one]
    ext y
    simp only [mem_rightAnnElem_iff]
    refine ⟨fun hxy ↦ ?_, fun hey ↦ ?_⟩
    · apply Subtype.ext; ext i j
      rw [mul_toMat_apply_antiDiagBlockSubring]
      have h0 : ((x * y : antiDiagBlockSubring) : AntiDiagMatrix 3 ℤ).toMat i₀ j = 0 := by
        rw [hxy]; rfl
      rw [mul_toMat_apply_antiDiagBlockSubring] at h0
      have hy1j : (y : AntiDiagMatrix 3 ℤ).toMat 1 j = 0 :=
        (mul_eq_zero.mp h0).resolve_left hi₀
      rw [hy1j, mul_zero]; rfl
    · apply Subtype.ext; ext i j
      rw [mul_toMat_apply_antiDiagBlockSubring]
      have h1j : ((e * y : antiDiagBlockSubring) : AntiDiagMatrix 3 ℤ).toMat 1 j = 0 := by
        rw [hey]; rfl
      rw [mul_toMat_apply_antiDiagBlockSubring] at h1j
      have he11 : (e : AntiDiagMatrix 3 ℤ).toMat 1 1 = 1 := rfl
      rw [he11, one_mul] at h1j
      rw [h1j, mul_zero]; rfl

/-- `antiDiagBlockSubring` is not a generalized weakly Rickart $*$-ring, even though its
involution is weakly proper and every element has $r(x^n) = r(e)$ for a $*$-projection $e$. -/
theorem not_isGenWeaklyRickartStarRing_antiDiagBlockSubring :
    IsWeaklyProperStar antiDiagBlockSubring ∧
      (∀ x : antiDiagBlockSubring, ∃ (n : ℕ+) (e : antiDiagBlockSubring),
        IsStarProjection e ∧ rightAnnElem (Semigroup.ppow x n) = rightAnnElem e) ∧
      ¬ IsGenWeaklyRickartStarRing antiDiagBlockSubring := by
  refine ⟨isWeaklyProperStar_antiDiagBlockSubring, exists_rightAnnElem_eq_antiDiagBlockSubring,
    fun hW ↦ ?_⟩
  let xMat : AntiDiagMatrix 3 ℤ :=
    AntiDiagMatrix.ofMat (Matrix.of fun i j : Fin 3 ↦
      if i = 1 ∧ j = 1 then 2 else if i = 1 ∧ j = 2 then 1 else 0)
  have hx_mem : xMat ∈ antiDiagBlockSubring := by
    rw [mem_antiDiagBlockSubring_iff]
    exact ⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide⟩
  let x : antiDiagBlockSubring := ⟨xMat, hx_mem⟩
  have hpow : ∀ n : ℕ+,
      ((Semigroup.ppow x n : antiDiagBlockSubring) : AntiDiagMatrix 3 ℤ).toMat 1 1 =
        (2 : ℤ) ^ (n : ℕ) ∧
      ((Semigroup.ppow x n : antiDiagBlockSubring) : AntiDiagMatrix 3 ℤ).toMat 1 2 =
        (2 : ℤ) ^ ((n : ℕ) - 1) := by
    intro n
    induction n using PNat.recOn with
    | one => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [Semigroup.ppow_succ, mul_toMat_apply_antiDiagBlockSubring, ih.1]
        have hx11 : (x : AntiDiagMatrix 3 ℤ).toMat 1 1 = 2 := rfl
        rw [hx11, PNat.add_coe, PNat.one_coe, pow_succ]
      · rw [Semigroup.ppow_succ, mul_toMat_apply_antiDiagBlockSubring, ih.1]
        have hx12 : (x : AntiDiagMatrix 3 ℤ).toMat 1 2 = 1 := rfl
        have hk_sub : ((k + 1 : ℕ+) : ℕ) - 1 = (k : ℕ) := by
          rw [PNat.add_coe, PNat.one_coe]; omega
        rw [hx12, mul_one, hk_sub]
  obtain ⟨e, he⟩ :=
    @IsGenWeaklyRickartStarRing.exists_isGenRightProj antiDiagBlockSubring _ _ hW x
  rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
  have h12 : ((Semigroup.ppow x n * e : antiDiagBlockSubring) : AntiDiagMatrix 3 ℤ).toMat 1 2 =
      ((Semigroup.ppow x n : antiDiagBlockSubring) : AntiDiagMatrix 3 ℤ).toMat 1 2 := by
    rw [hen.ppow_mul]
  rw [mul_toMat_apply_antiDiagBlockSubring, (hpow n).1, (hpow n).2] at h12
  have hpow_split : (2 : ℤ) ^ (n : ℕ) = (2 : ℤ) ^ ((n : ℕ) - 1) * 2 := by
    rw [← pow_succ]; congr 1; have := n.pos; omega
  rw [hpow_split, mul_assoc] at h12
  have hcancel : 2 * (e : AntiDiagMatrix 3 ℤ).toMat 1 2 = 1 :=
    mul_left_cancel₀ (pow_ne_zero ((n : ℕ) - 1) (by decide : (2 : ℤ) ≠ 0))
      (by simpa only [mul_one] using h12)
  omega

end AntiDiagCounterexample

/-! ### 9. Peirce Corner Rings and Commutants of Self-Adjoint Subsets -/

section CornerAndCommutant

/-- For any $*$-projection $e$ in a generalized weakly Rickart $*$-ring $R$, the Peirce corner
$*$-ring $e R e$ (`e.Corner`) is a generalized weakly Rickart $*$-ring. -/
instance StarProjection.instIsGenWeaklyRickartStarRingCorner {R : Type*} [NonUnitalRing R]
    [StarRing R] [IsGenWeaklyRickartStarRing R] (e : StarProjection R) :
    IsGenWeaklyRickartStarRing e.Corner where
  exists_isGenRightProj x := by
    obtain ⟨f, hf⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj (x : R)
    rcases isGenRightProj_iff.mp hf with ⟨n, hfn⟩
    have hxne : Semigroup.ppow (x : R) n * (e : R) = Semigroup.ppow (x : R) n := by
      have hmul1 : Semigroup.ppow x n * (1 : e.Corner) = Semigroup.ppow x n := mul_one _
      simpa only [StarProjection.val_mul_corner, StarProjection.val_ppow_corner,
        StarProjection.val_one_corner] using congrArg (fun z : e.Corner ↦ (z : R)) hmul1
    have hkill : Semigroup.ppow (x : R) n * ((e : R) - f) = 0 := by
      rw [mul_sub, hxne, hfn.ppow_mul, sub_self]
    have hf_sub : f * ((e : R) - f) = 0 := hfn.mul_eq_zero_of_ppow_mul hkill
    rw [mul_sub, hfn.isStarProjection.isIdempotentElem.eq, sub_eq_zero] at hf_sub
    have hfe : f * (e : R) = f := hf_sub
    have hef : (e : R) * f = f := by
      simpa only [star_mul, e.star_coe, hfn.isStarProjection.isSelfAdjoint.star_eq] using
        congrArg star hfe
    let fC : e.Corner :=
      ⟨f, (Subsemigroup.mem_corner_iff e.isStarProjection.isIdempotentElem).mpr ⟨hef, hfe⟩⟩
    refine ⟨fC, n, isGenRightProjAt_iff.mpr
      ⟨StarProjection.isStarProjection_corner_iff.mpr hfn.isStarProjection, ?_, fun y hy ↦ ?_⟩⟩
    · apply Subtype.ext
      rw [StarProjection.val_mul_corner, StarProjection.val_ppow_corner]
      exact hfn.ppow_mul
    · apply Subtype.ext
      rw [StarProjection.val_mul_corner, StarProjection.val_zero_corner]
      apply hfn.mul_eq_zero_of_ppow_mul
      have hyR : ((Semigroup.ppow x n * y : e.Corner) : R) = 0 :=
        congrArg (fun z : e.Corner ↦ (z : R)) hy
      rwa [StarProjection.val_mul_corner, StarProjection.val_ppow_corner] at hyR

/-- Since `e.Corner` is unital, the Peirce corner $e R e$ of any generalized weakly Rickart
$*$-ring is also a generalized Rickart $*$-ring. -/
instance StarProjection.instIsGenRickartStarRingCorner {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsGenWeaklyRickartStarRing R] (e : StarProjection R) :
    IsGenRickartStarRing e.Corner :=
  (isGenRickartStarRing_iff_isGenWeaklyRickartStarRing e.Corner).mpr inferInstance

/-- If $R$ is a generalized weakly Rickart $*$-ring and $S \subseteq R$ is a self-adjoint subset,
then the commutant $S'$ (`commutantStarSubring hS`) is a generalized weakly Rickart $*$-ring. -/
instance instIsGenWeaklyRickartStarRingCommutant {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsGenWeaklyRickartStarRing R] {S : Set R} (hS : IsSelfAdjointSet S) :
    IsGenWeaklyRickartStarRing (commutantStarSubring hS) where
  exists_isGenRightProj x := by
    obtain ⟨e, he⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj (x : R)
    have hx_mem : (x : R) ∈ commutant S := mem_commutantStarSubring_iff.mp x.2
    have he_mem : e ∈ commutantStarSubring hS :=
      mem_commutantStarSubring_iff.mpr (he.mem_commutant_of_isSelfAdjointSet hS hx_mem)
    rcases isGenRightProj_iff.mp he with ⟨n, hen⟩
    exact ⟨⟨e, he_mem⟩, n, isGenRightProjAt_subtype_of_mem (commutantStarSubring hS) he_mem hen⟩

end CornerAndCommutant

end Papers.arxiv_2508_20842
