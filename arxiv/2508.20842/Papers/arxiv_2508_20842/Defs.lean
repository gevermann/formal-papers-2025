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

public import PaperLib.GroupTheory.Semigroup.Monogenic
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Core Definitions and Projection Poset for Generalized Rickart $*$-Rings

This module establishes the foundational definitions, projection poset, generalized right and left
projections, $*$-ring hierarchy classes, anti-diagonal matrix involution, and projection equivalence
and comparability predicates for Anil Khairnar and Sanjay More, *"On Generalized Rickart $*$-rings"*
(`arXiv:2508.20842v1`), formalized in Lean under standard Lean axioms.

General (possibly non-unital) $*$-rings are modeled via `[NonUnitalRing R] [StarRing R]` so that
non-unital generalized weakly Rickart $*$-rings (such as finitely supported complex sequences and
unitification inputs) inhabit the classes natively and unitality of generalized Rickart $*$-rings is
completely non-vacuous; unital $*$-rings are modeled via `[Ring R] [StarRing R]`.

## Main declarations

* `Papers.arxiv_2508_20842.rightAnn`, `Papers.arxiv_2508_20842.leftAnn`,
  `Papers.arxiv_2508_20842.rightAnnElem`, `Papers.arxiv_2508_20842.leftAnnElem`,
  `Papers.arxiv_2508_20842.rightAnnElem_eq_range_one_sub_mul`,
  `Papers.arxiv_2508_20842.leftAnnElem_eq_range_mul_one_sub`,
  `Papers.arxiv_2508_20842.ppow_zero`, `Papers.arxiv_2508_20842.ppow_star`: right and left
  annihilators of subsets and elements, idempotent annihilator ranges, antitone laws, and
  involution duality.
* `Papers.arxiv_2508_20842.commutant`, `Papers.arxiv_2508_20842.bicommutant`,
  `Papers.arxiv_2508_20842.IsSelfAdjointSet`, `Papers.arxiv_2508_20842.commutantStarSubring`,
  `Papers.arxiv_2508_20842.isStarProjection_subtype_iff`,
  `Papers.arxiv_2508_20842.coe_ppow_subalgebra`,
  `Papers.arxiv_2508_20842.instCoeOutCorner`, `Papers.arxiv_2508_20842.instStarRingCorner`,
  `Papers.arxiv_2508_20842.val_star_corner`, `Papers.arxiv_2508_20842.val_one_corner`,
  `Papers.arxiv_2508_20842.val_ppow_corner`,
  `Papers.arxiv_2508_20842.isStarProjection_corner_iff`: commutants, bicommutants, $*$-subring
  structure on commutants of self-adjoint subsets, and the `StarRing` structure on Peirce corner
  rings `he.isIdempotentElem.Corner`.
* `Papers.arxiv_2508_20842.StarProjection`, `Papers.arxiv_2508_20842.StarProjection.Corner`,
  `Papers.arxiv_2508_20842.StarProjection.val_star_corner`,
  `Papers.arxiv_2508_20842.StarProjection.val_one_corner`,
  `Papers.arxiv_2508_20842.StarProjection.val_ppow_corner`,
  `Papers.arxiv_2508_20842.StarProjection.isStarProjection_corner_iff`,
  `Papers.arxiv_2508_20842.StarProjection.compl`, `Papers.arxiv_2508_20842.ProjLE`: bundled
  $*$-projections equipped with the absorption partial order
  `e ≤ f ↔ (e : R) = (e : R) * (f : R)`, order bounds `⊥` and `⊤`, orthocomplementation
  `e ↦ 1 - e`, De Morgan duality for `IsGLB`/`IsLUB`, and commuting meet/join formulas.
* `Papers.arxiv_2508_20842.IsGenRightProjAt`, `Papers.arxiv_2508_20842.IsGenRightProj`,
  `Papers.arxiv_2508_20842.IsGenLeftProjAt`, `Papers.arxiv_2508_20842.IsGenLeftProj`,
  `Papers.arxiv_2508_20842.IsRightProj`, `Papers.arxiv_2508_20842.IsLeftProj`: generalized
  right and left projections at fixed and existential positive semigroup exponents `n : ℕ+`, star
  duality, annihilator equalities, fixed-exponent minimality, uniqueness, and exponent antitonicity.
* `Papers.arxiv_2508_20842.IsBaerStarRing`, `Papers.arxiv_2508_20842.IsRickartStarRing`,
  `Papers.arxiv_2508_20842.IsWeaklyRickartStarRing`,
  `Papers.arxiv_2508_20842.IsGenRickartStarRing`,
  `Papers.arxiv_2508_20842.IsGenWeaklyRickartStarRing`,
  `Papers.arxiv_2508_20842.IsWeaklyProperStar`,
  `Papers.arxiv_2508_20842.ppow_mul_eq_zero_iff_of_isReduced`: $*$-ring classes, hierarchy
  instances (bridging to Mathlib's `IsProperStar`), reduced-ring collapse, and division/product
  instances.
* `Papers.arxiv_2508_20842.ProjEquiv`, `Papers.arxiv_2508_20842.ProjDominated`,
  `Papers.arxiv_2508_20842.HasParallelogramLaw`, `Papers.arxiv_2508_20842.InPositionPPrime`,
  `Papers.arxiv_2508_20842.IsCentralProjection`, `Papers.arxiv_2508_20842.AreVeryOrthogonal`,
  `Papers.arxiv_2508_20842.ArePartiallyComparable`,
  `Papers.arxiv_2508_20842.HasPartialComparability`,
  `Papers.arxiv_2508_20842.AreGenComparable`, `Papers.arxiv_2508_20842.HasGenComparability`,
  `Papers.arxiv_2508_20842.HasOrthogonalGC`, `Papers.arxiv_2508_20842.AntiDiagMatrix`:
  Murray–von Neumann projection equivalence, dominance, the parallelogram law, position $p'$, very
  orthogonality, partial comparability, generalized comparability, and anti-diagonal conjugate-
  transpose matrix rings.

## Source correspondence

* `OnGeneralizedRickartrings.tex` (`arXiv:2508.20842v1`):
  * Section 1, lines 53–80: Baer, Rickart, and weakly Rickart $*$-rings (`IsBaerStarRing`,
    `IsRickartStarRing`, `IsWeaklyRickartStarRing`, `IsRightProj`, `IsLeftProj`), reduced and
    abelian rings (`IsReduced`, `Ring.IsIdempotentCentral`), right and left annihilators
    (`rightAnn`, `leftAnn`, `rightAnnElem`, `leftAnnElem`), $*$-projections and projection order
    (`IsStarProjection`, `StarProjection`, `ProjLE`).
  * Section 1, lines 87–98: projection equivalence (`ProjEquiv`) and Berberian's equivalence
    properties (`ProjEquiv.refl`, `ProjEquiv.symm`, `ProjEquiv.trans`), parallelogram law
    (`HasParallelogramLaw`), partial comparability (`ArePartiallyComparable`,
    `HasPartialComparability`), dominance (`ProjDominated`), generalized comparability
    (`AreGenComparable`, `HasGenComparability`, `HasOrthogonalGC`), very orthogonality
    (`AreVeryOrthogonal`), and generalized Rickart $*$-rings (`IsGenRickartStarRing`).
  * Section 2, lines 117–124, 173–185, 242–246, 330, 379, 393: anti-diagonal matrix involution
    (`AntiDiagMatrix`), generalized right and left projections (`IsGenRightProjAt`,
    `IsGenRightProj`, `IsGenLeftProjAt`, `IsGenLeftProj`), generalized weakly Rickart $*$-rings
    (`IsGenWeaklyRickartStarRing`), commutant and bicommutant (`commutant`, `bicommutant`,
    `IsSelfAdjointSet`, `commutantStarSubring`), proper and weakly proper involutions
    (`IsProperStar`, `IsWeaklyProperStar`), and corner $*$-rings (`instStarRingCorner`,
    `val_star_corner`, `val_one_corner`, `val_ppow_corner`, `isStarProjection_corner_iff`).
  * Section 4, lines 566, 614–637: position $p'$ (`InPositionPPrime`) and comparability predicates.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_20842

/-! ### 1. Right and Left Annihilators and Positive Semigroup Power Duality -/

section Annihilators

/-- The right annihilator $r(S) = \{a \in R \mid \forall s \in S,\, s a = 0\}$. -/
def rightAnn {R : Type*} [MulZeroClass R] (S : Set R) : Set R := {a : R | ∀ s ∈ S, s * a = 0}
/-- The left annihilator $l(S) = \{a \in R \mid \forall s \in S,\, a s = 0\}$ of $S \subseteq R$. -/
def leftAnn {R : Type*} [MulZeroClass R] (S : Set R) : Set R := {a : R | ∀ s ∈ S, a * s = 0}
/-- The right annihilator $r(x) = r(\{x\})$ of a single element $x \in R$. -/
def rightAnnElem {R : Type*} [MulZeroClass R] (x : R) : Set R := rightAnn {x}
/-- The left annihilator $l(x) = l(\{x\})$ of a single element $x \in R$. -/
def leftAnnElem {R : Type*} [MulZeroClass R] (x : R) : Set R := leftAnn {x}

/-- Definitional unfolding of `rightAnn`. -/
theorem rightAnn_def {R : Type*} [MulZeroClass R] (S : Set R) :
    rightAnn S = {a : R | ∀ s ∈ S, s * a = 0} := rfl
/-- Definitional unfolding of `leftAnn`. -/
theorem leftAnn_def {R : Type*} [MulZeroClass R] (S : Set R) :
    leftAnn S = {a : R | ∀ s ∈ S, a * s = 0} := rfl
/-- Definitional unfolding of `rightAnnElem`. -/
theorem rightAnnElem_def {R : Type*} [MulZeroClass R] (x : R) : rightAnnElem x = rightAnn {x} := rfl
/-- Definitional unfolding of `leftAnnElem`. -/
theorem leftAnnElem_def {R : Type*} [MulZeroClass R] (x : R) : leftAnnElem x = leftAnn {x} := rfl
/-- The right annihilator of a singleton $\{x\}$ is `rightAnnElem x`. -/
theorem rightAnn_singleton {R : Type*} [MulZeroClass R] (x : R) :
    rightAnn ({x} : Set R) = rightAnnElem x := rfl
/-- The left annihilator of a singleton $\{x\}$ is `leftAnnElem x`. -/
theorem leftAnn_singleton {R : Type*} [MulZeroClass R] (x : R) :
    leftAnn ({x} : Set R) = leftAnnElem x := rfl

/-- Membership characterization for `rightAnn`. -/
@[simp, grind =] theorem mem_rightAnn_iff {R : Type*} [MulZeroClass R] {S : Set R} {a : R} :
    a ∈ rightAnn S ↔ ∀ s ∈ S, s * a = 0 := Iff.rfl
/-- Membership characterization for `leftAnn`. -/
@[simp, grind =] theorem mem_leftAnn_iff {R : Type*} [MulZeroClass R] {S : Set R} {a : R} :
    a ∈ leftAnn S ↔ ∀ s ∈ S, a * s = 0 := Iff.rfl
/-- Membership characterization for `rightAnnElem`. -/
@[simp, grind =] theorem mem_rightAnnElem_iff {R : Type*} [MulZeroClass R] {x a : R} :
    a ∈ rightAnnElem x ↔ x * a = 0 := by simp [rightAnnElem_def]
/-- Membership characterization for `leftAnnElem`. -/
@[simp, grind =] theorem mem_leftAnnElem_iff {R : Type*} [MulZeroClass R] {x a : R} :
    a ∈ leftAnnElem x ↔ a * x = 0 := by simp [leftAnnElem_def]

/-- Zero lies in every right annihilator. -/
theorem zero_mem_rightAnn {R : Type*} [MulZeroClass R] (S : Set R) :
    (0 : R) ∈ rightAnn S := fun _ _ ↦ mul_zero _
/-- Zero lies in every left annihilator. -/
theorem zero_mem_leftAnn {R : Type*} [MulZeroClass R] (S : Set R) :
    (0 : R) ∈ leftAnn S := fun _ _ ↦ zero_mul _
/-- Zero lies in the right annihilator of every element. -/
theorem zero_mem_rightAnnElem {R : Type*} [MulZeroClass R] (x : R) :
    (0 : R) ∈ rightAnnElem x := mem_rightAnnElem_iff.mpr (mul_zero x)
/-- Zero lies in the left annihilator of every element. -/
theorem zero_mem_leftAnnElem {R : Type*} [MulZeroClass R] (x : R) :
    (0 : R) ∈ leftAnnElem x := mem_leftAnnElem_iff.mpr (zero_mul x)
/-- The right annihilator of $0$ is the whole carrier. -/
@[simp] theorem rightAnnElem_zero {R : Type*} [MulZeroClass R] : rightAnnElem (0 : R) = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ mem_rightAnnElem_iff.mpr (zero_mul a)
/-- The left annihilator of $0$ is the whole carrier. -/
@[simp] theorem leftAnnElem_zero {R : Type*} [MulZeroClass R] : leftAnnElem (0 : R) = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ mem_leftAnnElem_iff.mpr (mul_zero a)
/-- The right annihilator of $1$ is $\{0\}$. -/
@[simp] theorem rightAnnElem_one {R : Type*} [MulZeroOneClass R] : rightAnnElem (1 : R) = {0} :=
  Set.ext fun _ ↦ by simp
/-- The left annihilator of $1$ is $\{0\}$. -/
@[simp] theorem leftAnnElem_one {R : Type*} [MulZeroOneClass R] : leftAnnElem (1 : R) = {0} :=
  Set.ext fun _ ↦ by simp

/-- Right annihilation reverses subset inclusion. -/
theorem rightAnn_antitone {R : Type*} [MulZeroClass R] : Antitone (rightAnn (R := R)) :=
  fun _ _ hST _ ha s hs ↦ ha s (hST hs)
/-- Left annihilation reverses subset inclusion. -/
theorem leftAnn_antitone {R : Type*} [MulZeroClass R] : Antitone (leftAnn (R := R)) :=
  fun _ _ hST _ ha s hs ↦ ha s (hST hs)
/-- Explicit subset form of `rightAnn_antitone`. -/
theorem rightAnn_subset_rightAnn {R : Type*} [MulZeroClass R] {S T : Set R} (h : S ⊆ T) :
    rightAnn T ⊆ rightAnn S := rightAnn_antitone h
/-- Explicit subset form of `leftAnn_antitone`. -/
theorem leftAnn_subset_leftAnn {R : Type*} [MulZeroClass R] {S T : Set R} (h : S ⊆ T) :
    leftAnn T ⊆ leftAnn S := leftAnn_antitone h

/-- In a unital ring, the right annihilator of an idempotent $e$ equals $(1 - e) R$. -/
theorem rightAnnElem_eq_range_one_sub_mul {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e) :
    rightAnnElem e = Set.range ((1 - e) * ·) := by
  ext y; simp only [mem_rightAnnElem_iff, Set.mem_range]
  exact ⟨fun h ↦ ⟨y, by rw [sub_mul, one_mul, h, sub_zero]⟩,
    by rintro ⟨z, rfl⟩; rw [← mul_assoc, he.mul_one_sub_self, zero_mul]⟩

/-- In a unital ring, the left annihilator of an idempotent $e$ equals $R (1 - e)$. -/
theorem leftAnnElem_eq_range_mul_one_sub {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e) :
    leftAnnElem e = Set.range (· * (1 - e)) := by
  ext y; simp only [mem_leftAnnElem_iff, Set.mem_range]
  exact ⟨fun h ↦ ⟨y, by rw [mul_sub, mul_one, h, sub_zero]⟩,
    by rintro ⟨z, rfl⟩; rw [mul_assoc, he.one_sub_mul_self, mul_zero]⟩

/-- Positive semigroup powers of $0$ vanish in any semigroup with zero. -/
@[scoped simp] theorem ppow_zero {R : Type*} [SemigroupWithZero R] (n : ℕ+) :
    Semigroup.ppow (0 : R) n = 0 := by
  induction n using PNat.recOn with
  | one => rfl
  | succ k ih => rw [Semigroup.ppow_succ, ih, zero_mul]

/-- Right annihilators of positive powers $x^m$ grow monotonically in the exponent $m$. -/
theorem rightAnnElem_ppow_mono {R : Type*} [SemigroupWithZero R] {x : R} {m n : ℕ+}
    (hmn : m ≤ n) : rightAnnElem (Semigroup.ppow x m) ⊆ rightAnnElem (Semigroup.ppow x n) := by
  intro y hy; rw [mem_rightAnnElem_iff] at hy ⊢
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact hy
  · have hlt_nat : (m : ℕ) < (n : ℕ) := hlt
    let k : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    have hkm : k + m = n := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    rw [← hkm, Semigroup.ppow_add, mul_assoc, hy, mul_zero]

/-- Left annihilators of positive powers $x^m$ grow monotonically in the exponent $m$. -/
theorem leftAnnElem_ppow_mono {R : Type*} [SemigroupWithZero R] {x : R} {m n : ℕ+}
    (hmn : m ≤ n) : leftAnnElem (Semigroup.ppow x m) ⊆ leftAnnElem (Semigroup.ppow x n) := by
  intro y hy; rw [mem_leftAnnElem_iff] at hy ⊢
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact hy
  · have hlt_nat : (m : ℕ) < (n : ℕ) := hlt
    let k : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    have hmk : m + k = n := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    rw [← hmk, Semigroup.ppow_add, ← mul_assoc, hy, zero_mul]

/-- Involution duality between `rightAnn S` and `leftAnn (star '' S)`. -/
theorem star_mem_leftAnn_iff {R : Type*} [NonUnitalRing R] [StarRing R] {S : Set R} {y : R} :
    star y ∈ leftAnn (star '' S) ↔ y ∈ rightAnn S := by
  simp only [mem_leftAnn_iff, Set.forall_mem_image, mem_rightAnn_iff, ← star_mul, star_eq_zero]
/-- Involution duality between `leftAnn S` and `rightAnn (star '' S)`. -/
theorem star_mem_rightAnn_iff {R : Type*} [NonUnitalRing R] [StarRing R] {S : Set R} {y : R} :
    star y ∈ rightAnn (star '' S) ↔ y ∈ leftAnn S := by
  simp only [mem_rightAnn_iff, Set.forall_mem_image, mem_leftAnn_iff, ← star_mul, star_eq_zero]
/-- Involution duality between `rightAnnElem x` and `leftAnnElem (star x)`. -/
theorem star_mem_leftAnnElem_iff {R : Type*} [NonUnitalRing R] [StarRing R] {x y : R} :
    star y ∈ leftAnnElem (star x) ↔ y ∈ rightAnnElem x := by
  rw [mem_leftAnnElem_iff, mem_rightAnnElem_iff, ← star_mul, star_eq_zero]
/-- Involution duality between `leftAnnElem x` and `rightAnnElem (star x)`. -/
theorem star_mem_rightAnnElem_iff {R : Type*} [NonUnitalRing R] [StarRing R] {x y : R} :
    star y ∈ rightAnnElem (star x) ↔ y ∈ leftAnnElem x := by
  rw [mem_rightAnnElem_iff, mem_leftAnnElem_iff, ← star_mul, star_eq_zero]

/-- Involution commutes with positive semigroup powers: $(x^*)^n = (x^n)^*$. -/
theorem ppow_star {R : Type*} [NonUnitalRing R] [StarRing R] (x : R) (n : ℕ+) :
    Semigroup.ppow (star x) n = star (Semigroup.ppow x n) := by
  induction n using PNat.recOn with
  | one => rfl
  | succ k ih =>
    have hcomm : x * Semigroup.ppow x k = Semigroup.ppow x k * x := by
      simpa only [Semigroup.ppow_one] using Semigroup.ppow_comm x 1 k
    rw [Semigroup.ppow_succ, ih, ← star_mul, hcomm, ← Semigroup.ppow_succ]

end Annihilators

/-! ### 2. Commutant, Bicommutant, Self-Adjoint Subsets, and Corner $*$-Rings -/

section CommutantAndCorner

/-- The commutant $S' = \{x \in R \mid \forall s \in S,\, x s = s x\}$ of $S \subseteq R$. -/
def commutant {R : Type*} [Mul R] (S : Set R) : Set R := Set.centralizer S
/-- The bicommutant $S'' = (S')'$ of a subset $S \subseteq R$. -/
def bicommutant {R : Type*} [Mul R] (S : Set R) : Set R := commutant (commutant S)
/-- Definitional unfolding of `commutant`. -/
theorem commutant_def {R : Type*} [Mul R] (S : Set R) : commutant S = Set.centralizer S := rfl
/-- Definitional unfolding of `bicommutant`. -/
theorem bicommutant_def {R : Type*} [Mul R] (S : Set R) :
    bicommutant S = commutant (commutant S) := rfl

/-- Membership characterization for `commutant`: $x \in S' \iff \forall s \in S,\, x s = s x$. -/
@[simp, grind =] theorem mem_commutant_iff {R : Type*} [Mul R] {S : Set R} {x : R} :
    x ∈ commutant S ↔ ∀ s ∈ S, x * s = s * x := by
  rw [commutant_def, Set.mem_centralizer_iff]; exact forall₂_congr fun _ _ ↦ eq_comm
/-- Membership characterization for `bicommutant`. -/
theorem mem_bicommutant_iff {R : Type*} [Mul R] {S : Set R} {x : R} :
    x ∈ bicommutant S ↔ ∀ y ∈ commutant S, x * y = y * x := mem_commutant_iff
/-- Zero belongs to every commutant. -/
theorem zero_mem_commutant {R : Type*} [MulZeroClass R] (S : Set R) :
    (0 : R) ∈ commutant S := mem_commutant_iff.mpr fun s _ ↦ by rw [zero_mul, mul_zero]
/-- Unity $1$ belongs to every commutant in a unital ring. -/
theorem one_mem_commutant {R : Type*} [Ring R] (S : Set R) : (1 : R) ∈ commutant S :=
  mem_commutant_iff.mpr fun s _ ↦ by rw [one_mul, mul_one]
/-- Taking the commutant reverses subset inclusion. -/
theorem commutant_antitone {R : Type*} [Mul R] : Antitone (commutant (R := R)) :=
  fun _ _ h ↦ Set.centralizer_subset h
/-- Every subset $S \subseteq R$ is contained in its bicommutant $S''$. -/
theorem subset_bicommutant {R : Type*} [Mul R] (S : Set R) : S ⊆ bicommutant S :=
  fun s hs ↦ mem_bicommutant_iff.mpr fun _ hy ↦ (mem_commutant_iff.mp hy s hs).symm
/-- Triple commutant collapse: $(S'')' = S'$. -/
@[simp] theorem commutant_bicommutant {R : Type*} [Mul R] (S : Set R) :
    commutant (bicommutant S) = commutant S :=
  le_antisymm (commutant_antitone (subset_bicommutant S)) (subset_bicommutant (commutant S))
/-- The commutant of `Set.univ` in a semigroup is `Set.center R`. -/
@[simp] theorem commutant_univ {R : Type*} [Semigroup R] :
    commutant (Set.univ : Set R) = Set.center R := Set.centralizer_univ R

/-- A subset $S \subseteq R$ is *self-adjoint* ($*$-closed) if $s \in S \implies s^* \in S$. -/
def IsSelfAdjointSet {R : Type*} [Star R] (S : Set R) : Prop := ∀ s ∈ S, star s ∈ S
/-- Definitional unfolding of `IsSelfAdjointSet`. -/
theorem isSelfAdjointSet_def {R : Type*} [Star R] (S : Set R) :
    IsSelfAdjointSet S = (∀ s ∈ S, star s ∈ S) := rfl
/-- Characterization of `IsSelfAdjointSet`. -/
@[simp, grind =] theorem isSelfAdjointSet_iff {R : Type*} [Star R] {S : Set R} :
    IsSelfAdjointSet S ↔ ∀ s ∈ S, star s ∈ S := Iff.rfl
/-- If $S$ is self-adjoint, then its commutant $S'$ is also self-adjoint. -/
theorem IsSelfAdjointSet.commutant {R : Type*} [Mul R] [StarMul R] {S : Set R}
    (hS : IsSelfAdjointSet S) : IsSelfAdjointSet (commutant S) :=
  fun _ hx ↦ Set.star_mem_centralizer' hS hx
/-- If $S$ is self-adjoint, then its bicommutant $S''$ is also self-adjoint. -/
theorem IsSelfAdjointSet.bicommutant {R : Type*} [Mul R] [StarMul R] {S : Set R}
    (hS : IsSelfAdjointSet S) : IsSelfAdjointSet (bicommutant S) := hS.commutant.commutant

/-- The commutant $S'$ of a self-adjoint subset $S$ of a $*$-ring $R$, bundled as a non-unital
$*$-subring (`NonUnitalStarSubalgebra ℤ R`). -/
def commutantStarSubring {R : Type*} [NonUnitalRing R] [StarRing R] {S : Set R}
    (hS : IsSelfAdjointSet S) : NonUnitalStarSubalgebra ℤ R where
  carrier := commutant S
  mul_mem' {a b} ha hb := mem_commutant_iff.mpr fun s hs ↦ by
    rw [mul_assoc, mem_commutant_iff.mp hb s hs, ← mul_assoc,
      mem_commutant_iff.mp ha s hs, mul_assoc]
  add_mem' {a b} ha hb := mem_commutant_iff.mpr fun s hs ↦ by
    rw [add_mul, mem_commutant_iff.mp ha s hs, mem_commutant_iff.mp hb s hs, mul_add]
  zero_mem' := zero_mem_commutant S
  smul_mem' n {a} ha := mem_commutant_iff.mpr fun s hs ↦ by
    rw [smul_mul_assoc, mem_commutant_iff.mp ha s hs, ← mul_smul_comm]
  star_mem' {_} ha := hS.commutant _ ha

/-- Underlying carrier of `commutantStarSubring`. -/
@[simp, norm_cast] theorem coe_commutantStarSubring {R : Type*} [NonUnitalRing R] [StarRing R]
    {S : Set R} (hS : IsSelfAdjointSet S) : (commutantStarSubring hS : Set R) = commutant S := rfl
/-- Membership in `commutantStarSubring hS` coincides with membership in `commutant S`. -/
@[simp, grind =] theorem mem_commutantStarSubring_iff {R : Type*} [NonUnitalRing R] [StarRing R]
    {S : Set R} {hS : IsSelfAdjointSet S} {x : R} :
    x ∈ commutantStarSubring hS ↔ x ∈ commutant S := Iff.rfl

/-- An element of a $*$-closed subsemigroup/subalgebra is a $*$-projection iff its coercion is. -/
@[scoped simp] theorem isStarProjection_subtype_iff {R S : Type*} [Mul R] [Star R] [SetLike S R]
    [MulMemClass S R] [StarMemClass S R] {B : S} {x : B} :
    IsStarProjection x ↔ IsStarProjection (x : R) := by
  rw [isStarProjection_iff', isStarProjection_iff', Subtype.ext_iff, Subtype.ext_iff,
    MulMemClass.coe_mul, StarMemClass.coe_star]

/-- Coercion from a `MulMemClass` commutes with `Semigroup.ppow`. -/
theorem coe_ppow_subalgebra {R S : Type*} [Semigroup R] [SetLike S R] [MulMemClass S R]
    {B : S} (x : B) (n : ℕ+) : ((Semigroup.ppow x n : B) : R) = Semigroup.ppow (x : R) n :=
  Semigroup.map_ppow ⟨Subtype.val, fun _ _ ↦ rfl⟩ x n

/-- Coercion from Mathlib's Peirce corner ring `idem.Corner` to the ambient type `R`. -/
scoped instance instCoeOutCorner {R : Type*} [Semigroup R] {e : R} (idem : IsIdempotentElem e) :
    CoeOut idem.Corner R where
  coe := Subtype.val

/-- For a $*$-projection $e$ in a $*$-ring $R$, the Peirce corner ring $e R e$
(`he.isIdempotentElem.Corner`) is a unital $*$-ring with identity $e$. -/
scoped instance instStarRingCorner {R : Type*} [NonUnitalRing R] [StarRing R] {e : R}
    (he : IsStarProjection e) : StarRing he.isIdempotentElem.Corner where
  star x := ⟨star (x : R), (Subsemigroup.mem_corner_iff he.isIdempotentElem).mpr <| by
    have hx := (Subsemigroup.mem_corner_iff he.isIdempotentElem).mp x.2
    refine ⟨?_, ?_⟩
    · calc e * star (x : R) = star e * star (x : R) := by rw [he.isSelfAdjoint.star_eq]
        _ = star ((x : R) * e) := (star_mul (x : R) e).symm
        _ = star (x : R) := by rw [hx.2]
    · calc star (x : R) * e = star (x : R) * star e := by rw [he.isSelfAdjoint.star_eq]
        _ = star (e * (x : R)) := (star_mul e (x : R)).symm
        _ = star (x : R) := by rw [hx.1]⟩
  star_involutive x := Subtype.ext (star_star (x : R))
  star_mul x y := Subtype.ext (star_mul (x : R) (y : R))
  star_add x y := Subtype.ext (star_add (x : R) (y : R))

/-- Underlying ambient element of `star x` in the corner $*$-ring $e R e$. -/
@[scoped simp] theorem val_star_corner {R : Type*} [NonUnitalRing R] [StarRing R] {e : R}
    (he : IsStarProjection e) (x : he.isIdempotentElem.Corner) :
    ((@star _ (instStarRingCorner he).toStar x : he.isIdempotentElem.Corner) : R) = star (x : R) :=
  rfl

/-- The multiplicative identity of the corner $*$-ring $e R e$ has ambient value $e$. -/
theorem val_one_corner {R : Type*} [NonUnitalRing R] [StarRing R] {e : R}
    (he : IsStarProjection e) : ((1 : he.isIdempotentElem.Corner) : R) = e := rfl

/-- Positive semigroup powers in the corner ring coerce to positive semigroup powers in $R$. -/
theorem val_ppow_corner {R : Type*} [NonUnitalRing R] [StarRing R] {e : R}
    (he : IsStarProjection e) (x : he.isIdempotentElem.Corner) (n : ℕ+) :
    ((Semigroup.ppow x n : he.isIdempotentElem.Corner) : R) = Semigroup.ppow (x : R) n :=
  Semigroup.map_ppow ⟨Subtype.val, fun _ _ ↦ rfl⟩ x n

/-- An element of the corner $*$-ring $e R e$ is a $*$-projection in $e R e$ iff its ambient value
is a $*$-projection in $R$. -/
@[scoped simp] theorem isStarProjection_corner_iff {R : Type*} [NonUnitalRing R] [StarRing R]
    {e : R} {he : IsStarProjection e} {x : he.isIdempotentElem.Corner} :
    @IsStarProjection _ _ (instStarRingCorner he).toStar x ↔ IsStarProjection (x : R) := by
  let _ : StarRing he.isIdempotentElem.Corner := instStarRingCorner he
  rw [isStarProjection_iff', isStarProjection_iff']
  exact ⟨fun ⟨hm, hs⟩ ↦ ⟨congrArg Subtype.val hm, congrArg Subtype.val hs⟩,
    fun ⟨hm, hs⟩ ↦ ⟨Subtype.ext hm, Subtype.ext hs⟩⟩

end CommutantAndCorner

/-! ### 3. Bundled Star Projections `StarProjection R` and the Projection Poset -/

/-- A bundled $*$-projection (self-adjoint idempotent) of $R$. -/
@[ext]
structure StarProjection (R : Type*) [Mul R] [Star R] where
  /-- Underlying element in $R$. -/
  val : R
  /-- Proof that `val` is a self-adjoint idempotent. -/
  isStarProjection : IsStarProjection val

/-- Coercion from `StarProjection R` to the ambient $*$-ring $R$. -/
instance instCoeOutStarProjection {R : Type*} [Mul R] [Star R] :
    CoeOut (StarProjection R) R where
  coe := StarProjection.val

/-- Unbundled absorption order predicate on $*$-projections: $e, f$ are projections with
$e = e f$. -/
def ProjLE {R : Type*} [Mul R] [Star R] (e f : R) : Prop :=
  IsStarProjection e ∧ IsStarProjection f ∧ e = e * f
/-- Definitional unfolding of `ProjLE`. -/
theorem projLE_def {R : Type*} [Mul R] [Star R] (e f : R) :
    ProjLE e f = (IsStarProjection e ∧ IsStarProjection f ∧ e = e * f) := rfl
/-- Characterization of `ProjLE`. -/
@[simp, grind =] theorem projLE_iff {R : Type*} [Mul R] [Star R] {e f : R} :
    ProjLE e f ↔ IsStarProjection e ∧ IsStarProjection f ∧ e = e * f := Iff.rfl

namespace StarProjection

section Basic
variable {R : Type*} [Mul R] [Star R]

/-- Coercion of an explicit `StarProjection` constructor. -/
@[simp] theorem coe_mk (e : R) (he : IsStarProjection e) :
    ((⟨e, he⟩ : StarProjection R) : R) = e := rfl
/-- Coercion `StarProjection.val` is injective. -/
theorem coe_injective : Function.Injective (StarProjection.val (R := R)) :=
  fun _ _ h ↦ StarProjection.ext h
/-- Equality of bundled $*$-projections via their ambient values. -/
@[simp] theorem coe_inj {e f : StarProjection R} : (e : R) = (f : R) ↔ e = f :=
  ⟨fun h ↦ StarProjection.ext h, congrArg StarProjection.val⟩
/-- Every bundled `StarProjection` coerces to an element satisfying `IsStarProjection`. -/
@[simp] theorem coe_isStarProjection (e : StarProjection R) : IsStarProjection (e : R) :=
  e.isStarProjection
/-- Idempotence $(e : R) * (e : R) = (e : R)$ of a bundled $*$-projection. -/
theorem mul_self (e : StarProjection R) : (e : R) * (e : R) = (e : R) :=
  e.isStarProjection.isIdempotentElem.eq
/-- Self-adjointness $\mathrm{star}(e) = e$ of a bundled $*$-projection. -/
@[simp] theorem star_coe (e : StarProjection R) : star (e : R) = (e : R) :=
  e.isStarProjection.isSelfAdjoint.star_eq
end Basic

section NonUnitalPoset
variable {R : Type*} [NonUnitalRing R] [StarRing R]

/-- Partial order on `StarProjection R` given by $e \le f \iff e = e f$. -/
instance instPartialOrder : PartialOrder (StarProjection R) where
  le e f := (e : R) = (e : R) * (f : R)
  le_refl e := e.mul_self.symm
  le_trans e f g hef hfg := by
    calc (e : R) = (e : R) * (f : R) := hef
      _ = (e : R) * ((f : R) * (g : R)) := by rw [← hfg]
      _ = ((e : R) * (f : R)) * (g : R) := (mul_assoc _ _ _).symm
      _ = (e : R) * (g : R) := by rw [← hef]
  le_antisymm e f hef hfe := by
    have hfe' : (e : R) = (f : R) * (e : R) := by
      simpa only [star_mul, e.star_coe, f.star_coe] using congrArg star hef
    exact StarProjection.ext (hfe'.trans hfe.symm)

/-- Definitional characterization of the projection order: $e \le f \iff e = e f$. -/
theorem le_def {e f : StarProjection R} : e ≤ f ↔ (e : R) = (e : R) * (f : R) := Iff.rfl
/-- Order comparison on explicitly constructed bundled projections. -/
@[simp, grind =] theorem mk_le_mk {e f : R} (he : IsStarProjection e) (hf : IsStarProjection f) :
    (⟨e, he⟩ : StarProjection R) ≤ ⟨f, hf⟩ ↔ e = e * f := Iff.rfl
/-- Bridge between unbundled `ProjLE` and bundled `≤` on `StarProjection R`. -/
theorem projLE_coe_iff {e f : StarProjection R} : ProjLE (e : R) (f : R) ↔ e ≤ f := by
  simp [le_def]

/-- Left-absorptive characterization of the projection order: $e \le f \iff e = f e$. -/
theorem le_iff_mul_left {e f : StarProjection R} : e ≤ f ↔ (e : R) = (f : R) * (e : R) := by
  rw [le_def]
  exact ⟨fun h ↦ by simpa only [star_mul, e.star_coe, f.star_coe] using congrArg star h,
    fun h ↦ by simpa only [star_mul, e.star_coe, f.star_coe] using congrArg star h⟩

/-- Comparable $*$-projections commute: if $e \le f$, then $e f = f e$. -/
theorem commute_of_le {e f : StarProjection R} (h : e ≤ f) : Commute (e : R) (f : R) := by
  change (e : R) * (f : R) = (f : R) * (e : R)
  exact (le_def.mp h).symm.trans (le_iff_mul_left.mp h)

/-- If $e \le f$ in `StarProjection R`, then $f - e$ is a $*$-projection in $R$. -/
theorem sub_isStarProjection_of_le {e f : StarProjection R} (h : e ≤ f) :
    IsStarProjection ((f : R) - (e : R)) :=
  e.isStarProjection.sub_of_mul_eq_left f.isStarProjection h.symm

/-- Bundled difference projection $f - e$ when $e \le f$. -/
def subOfLE {e f : StarProjection R} (h : e ≤ f) : StarProjection R :=
  ⟨(f : R) - (e : R), by exact sub_isStarProjection_of_le h⟩
/-- Ambient value of `StarProjection.subOfLE`. -/
@[simp] theorem coe_subOfLE {e f : StarProjection R} (h : e ≤ f) :
    ((subOfLE h : StarProjection R) : R) = (f : R) - (e : R) := rfl

/-- Least $*$-projection $\bot = 0$ in `StarProjection R`. -/
instance instOrderBot : OrderBot (StarProjection R) where
  bot := ⟨0, by exact IsStarProjection.zero R⟩
  bot_le e := (zero_mul (e : R)).symm
/-- Ambient value of $\bot \in \mathrm{StarProjection}(R)$. -/
@[simp] theorem coe_bot : ((⊥ : StarProjection R) : R) = 0 := rfl

/-- If two $*$-projections $e$ and $f$ commute, their product $e f$ is their greatest lower bound
$e \wedge f$ in `StarProjection R`. -/
theorem isGLB_of_commute {e f : StarProjection R} (h : Commute (e : R) (f : R)) :
    IsGLB {e, f} ⟨(e : R) * (f : R), e.isStarProjection.mul f.isStarProjection h⟩ := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_def]
    exact ⟨by rw [mul_assoc, ← h.eq, ← mul_assoc, e.mul_self], by rw [mul_assoc, f.mul_self]⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_def] at hk ⊢
    rw [coe_mk, ← mul_assoc, ← hk.1, ← hk.2]

/-- If two $*$-projections $e$ and $f$ commute, $e + f - e f$ is their least upper bound $e \vee f$
in `StarProjection R`. -/
theorem isLUB_of_commute {e f : StarProjection R} (h : Commute (e : R) (f : R)) :
    IsLUB {e, f}
      ⟨(e : R) + (f : R) - (e : R) * (f : R),
        e.isStarProjection.add_sub_mul_of_commute h f.isStarProjection⟩ := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_def]
    refine ⟨by rw [mul_sub, mul_add, e.mul_self, ← mul_assoc, e.mul_self, add_sub_cancel_right], ?_⟩
    rw [mul_sub, mul_add, f.mul_self, ← mul_assoc, h.symm.eq, mul_assoc, f.mul_self]
    abel
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_def] at hk ⊢
    rw [coe_mk, sub_mul, add_mul, ← hk.1, ← hk.2, mul_assoc, ← hk.2]

/-- The Peirce corner $*$-ring $e R e$ attached to a bundled `e : StarProjection R`, carrying
automatic `Ring` and `StarRing` instances. -/
def Corner (e : StarProjection R) : Type _ := e.isStarProjection.isIdempotentElem.Corner

/-- Coercion from `e.Corner` to the ambient $*$-ring $R$. -/
instance instCoeOutStarProjectionCorner (e : StarProjection R) : CoeOut e.Corner R where
  coe := Subtype.val

/-- Unital ring structure on `e.Corner` with multiplicative identity $e$. -/
instance instRingStarProjectionCorner (e : StarProjection R) : Ring e.Corner :=
  inferInstanceAs (Ring e.isStarProjection.isIdempotentElem.Corner)

/-- Involution $*$-ring structure on `e.Corner`. -/
instance instStarRingStarProjectionCorner (e : StarProjection R) : StarRing e.Corner :=
  instStarRingCorner e.isStarProjection

/-- Ambient value of `star x` in `e.Corner`. -/
@[simp] theorem val_star_corner (e : StarProjection R) (x : e.Corner) :
    ((star x : e.Corner) : R) = star (x : R) := rfl
/-- Ambient value of `1` in `e.Corner`. -/
@[simp] theorem val_one_corner (e : StarProjection R) : ((1 : e.Corner) : R) = (e : R) := rfl
/-- Ambient value of `x * y` in `e.Corner`. -/
@[simp] theorem val_mul_corner (e : StarProjection R) (x y : e.Corner) :
    ((x * y : e.Corner) : R) = (x : R) * (y : R) := rfl
/-- Ambient value of `0` in `e.Corner`. -/
@[simp] theorem val_zero_corner (e : StarProjection R) : ((0 : e.Corner) : R) = 0 := rfl
/-- Ambient value of `Semigroup.ppow x n` in `e.Corner`. -/
theorem val_ppow_corner (e : StarProjection R) (x : e.Corner) (n : ℕ+) :
    ((Semigroup.ppow x n : e.Corner) : R) = Semigroup.ppow (x : R) n :=
  Semigroup.map_ppow ⟨Subtype.val, fun _ _ ↦ rfl⟩ x n
/-- Characterization of `IsStarProjection` in `e.Corner`. -/
@[simp] theorem isStarProjection_corner_iff {e : StarProjection R} {x : e.Corner} :
    IsStarProjection x ↔ IsStarProjection (x : R) := by
  rw [isStarProjection_iff', isStarProjection_iff']
  exact ⟨fun ⟨hm, hs⟩ ↦ ⟨congrArg Subtype.val hm, congrArg Subtype.val hs⟩,
    fun ⟨hm, hs⟩ ↦ ⟨Subtype.ext hm, Subtype.ext hs⟩⟩
end NonUnitalPoset

section UnitalPoset
variable {R : Type*} [Ring R] [StarRing R]

/-- Greatest $*$-projection $\top = 1$ in `StarProjection R` for a unital $*$-ring $R$. -/
instance instOrderTop : OrderTop (StarProjection R) where
  top := ⟨1, by exact IsStarProjection.one R⟩
  le_top e := (mul_one (e : R)).symm
/-- Ambient value of $\top \in \mathrm{StarProjection}(R)$. -/
@[simp] theorem coe_top : ((⊤ : StarProjection R) : R) = 1 := rfl

/-- Orthocomplement $e \mapsto 1 - e$ on `StarProjection R`. -/
def compl (e : StarProjection R) : StarProjection R :=
  ⟨1 - (e : R), by exact e.isStarProjection.one_sub⟩
/-- Ambient value of `StarProjection.compl`. -/
@[simp] theorem coe_compl (e : StarProjection R) :
    ((e.compl : StarProjection R) : R) = 1 - (e : R) := rfl
/-- Orthocomplementation is involutive: $(1 - (1 - e)) = e$. -/
@[simp] theorem compl_compl (e : StarProjection R) : e.compl.compl = e :=
  StarProjection.ext (sub_sub_cancel 1 (e : R))
/-- The orthocomplement of $\bot = 0$ is $\top = 1$. -/
@[simp] theorem compl_bot : (⊥ : StarProjection R).compl = ⊤ := StarProjection.ext (sub_zero 1)
/-- The orthocomplement of $\top = 1$ is $\bot = 0$. -/
@[simp] theorem compl_top : (⊤ : StarProjection R).compl = ⊥ := StarProjection.ext (sub_self 1)

/-- Orthocomplementation reverses the projection partial order: $1 - f \le 1 - e \iff e \le f$. -/
@[simp] theorem compl_le_compl_iff {e f : StarProjection R} : f.compl ≤ e.compl ↔ e ≤ f := by
  rw [le_def, le_iff_mul_left, coe_compl, coe_compl]
  have hcalc : (1 - (f : R)) * (1 - (e : R)) - (1 - (f : R)) = (f : R) * (e : R) - (e : R) := by
    rw [mul_sub, mul_one, sub_mul, one_mul]; abel
  rw [← sub_eq_zero (a := 1 - (f : R)), ← neg_eq_zero, neg_sub, hcalc, sub_eq_zero, eq_comm]

/-- Order isomorphism between `StarProjection R` and its order dual via `e ↦ 1 - e`. -/
def complOrderIso : StarProjection R ≃o (StarProjection R)ᵒᵈ where
  toFun e := OrderDual.toDual e.compl
  invFun e := (OrderDual.ofDual e).compl
  left_inv e := e.compl_compl
  right_inv _ := by simp
  map_rel_iff' := compl_le_compl_iff

/-- De Morgan duality between `IsGLB` of complements and `IsLUB` for pairs of projections. -/
theorem isGLB_compl_iff_isLUB {e f m : StarProjection R} :
    IsGLB {e.compl, f.compl} m.compl ↔ IsLUB {e, f} m := by
  refine ⟨fun ⟨hlow, hmax⟩ ↦ ⟨?_, fun k hk ↦ ?_⟩, fun ⟨hup, hmin⟩ ↦ ⟨?_, fun k hk ↦ ?_⟩⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, compl_le_compl_iff] at hlow
    simpa only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] using hlow
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hk
    rw [← compl_le_compl_iff]
    refine hmax ?_
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨compl_le_compl_iff.mpr hk.1, compl_le_compl_iff.mpr hk.2⟩
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hup
    simpa only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, compl_le_compl_iff] using hup
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hk
    have hk' : m ≤ k.compl := hmin <| by
      simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨compl_le_compl_iff.mp (by simpa using hk.1),
        compl_le_compl_iff.mp (by simpa using hk.2)⟩
    simpa using compl_le_compl_iff.mpr hk'

/-- De Morgan duality between `IsLUB` of complements and `IsGLB` for pairs of projections. -/
theorem isLUB_compl_iff_isGLB {e f m : StarProjection R} :
    IsLUB {e.compl, f.compl} m.compl ↔ IsGLB {e, f} m := by
  simpa only [compl_compl] using
    (isGLB_compl_iff_isLUB (e := e.compl) (f := f.compl) (m := m.compl)).symm
end UnitalPoset

end StarProjection

/-! ### 4. Generalized Right/Left Projections and $*$-Ring Hierarchy Classes -/

section GenProjections
variable {R : Type*} [NonUnitalRing R] [StarRing R]

/-- `IsGenRightProjAt x n e` states that $e$ is the generalized right projection of $x$ at positive
exponent $n \in \mathbb{N}_+$: $e$ is a $*$-projection, $x^n e = x^n$, and
$\forall y \in R,\, x^n y = 0 \implies e y = 0$. -/
def IsGenRightProjAt (x : R) (n : ℕ+) (e : R) : Prop :=
  IsStarProjection e ∧ Semigroup.ppow x n * e = Semigroup.ppow x n ∧
    ∀ y : R, Semigroup.ppow x n * y = 0 → e * y = 0
/-- `IsGenRightProj x e` states that $e$ is a generalized right projection ($\mathrm{GRP}(x)$) of
$x$ for some $n \in \mathbb{N}_+$. -/
def IsGenRightProj (x e : R) : Prop := ∃ n : ℕ+, IsGenRightProjAt x n e
/-- `IsGenLeftProjAt x n f` states that $f$ is the generalized left projection of $x$ at positive
exponent $n \in \mathbb{N}_+$: $f$ is a $*$-projection, $f x^n = x^n$, and
$\forall y \in R,\, y x^n = 0 \implies y f = 0$. -/
def IsGenLeftProjAt (x : R) (n : ℕ+) (f : R) : Prop :=
  IsStarProjection f ∧ f * Semigroup.ppow x n = Semigroup.ppow x n ∧
    ∀ y : R, y * Semigroup.ppow x n = 0 → y * f = 0
/-- `IsGenLeftProj x f` states that $f$ is a generalized left projection ($\mathrm{GLP}(x)$) of $x$
for some $n \in \mathbb{N}_+$. -/
def IsGenLeftProj (x f : R) : Prop := ∃ n : ℕ+, IsGenLeftProjAt x n f
/-- `IsRightProj x e` states that $e$ is the right projection ($\mathrm{RP}(x)$) of $x$
($n = 1$). -/
def IsRightProj (x e : R) : Prop := IsGenRightProjAt x 1 e
/-- `IsLeftProj x f` states that $f$ is the left projection ($\mathrm{LP}(x)$) of $x$ ($n = 1$). -/
def IsLeftProj (x f : R) : Prop := IsGenLeftProjAt x 1 f

/-- Definitional unfolding of `IsGenRightProjAt`. -/
theorem isGenRightProjAt_def (x : R) (n : ℕ+) (e : R) :
    IsGenRightProjAt x n e = (IsStarProjection e ∧ Semigroup.ppow x n * e = Semigroup.ppow x n ∧
      ∀ y : R, Semigroup.ppow x n * y = 0 → e * y = 0) := rfl
/-- Definitional unfolding of `IsGenRightProj`. -/
theorem isGenRightProj_def (x e : R) : IsGenRightProj x e = (∃ n : ℕ+, IsGenRightProjAt x n e) :=
  rfl
/-- Definitional unfolding of `IsGenLeftProjAt`. -/
theorem isGenLeftProjAt_def (x : R) (n : ℕ+) (f : R) :
    IsGenLeftProjAt x n f = (IsStarProjection f ∧ f * Semigroup.ppow x n = Semigroup.ppow x n ∧
      ∀ y : R, y * Semigroup.ppow x n = 0 → y * f = 0) := rfl
/-- Definitional unfolding of `IsGenLeftProj`. -/
theorem isGenLeftProj_def (x f : R) : IsGenLeftProj x f = (∃ n : ℕ+, IsGenLeftProjAt x n f) := rfl
/-- Definitional unfolding of `IsRightProj`. -/
theorem isRightProj_def (x e : R) : IsRightProj x e = IsGenRightProjAt x 1 e := rfl
/-- Definitional unfolding of `IsLeftProj`. -/
theorem isLeftProj_def (x f : R) : IsLeftProj x f = IsGenLeftProjAt x 1 f := rfl

/-- Characterization of `IsGenRightProjAt`. -/
@[grind =] theorem isGenRightProjAt_iff {x e : R} {n : ℕ+} :
    IsGenRightProjAt x n e ↔ IsStarProjection e ∧ Semigroup.ppow x n * e = Semigroup.ppow x n ∧
      ∀ y : R, Semigroup.ppow x n * y = 0 → e * y = 0 := Iff.rfl
/-- Characterization of `IsGenRightProj`. -/
@[grind =] theorem isGenRightProj_iff {x e : R} :
    IsGenRightProj x e ↔ ∃ n : ℕ+, IsGenRightProjAt x n e := Iff.rfl
/-- Characterization of `IsGenLeftProjAt`. -/
@[grind =] theorem isGenLeftProjAt_iff {x f : R} {n : ℕ+} :
    IsGenLeftProjAt x n f ↔ IsStarProjection f ∧ f * Semigroup.ppow x n = Semigroup.ppow x n ∧
      ∀ y : R, y * Semigroup.ppow x n = 0 → y * f = 0 := Iff.rfl
/-- Characterization of `IsGenLeftProj`. -/
@[grind =] theorem isGenLeftProj_iff {x f : R} :
    IsGenLeftProj x f ↔ ∃ n : ℕ+, IsGenLeftProjAt x n f := Iff.rfl
/-- Characterization of `IsRightProj` directly in terms of $x$. -/
@[grind =] theorem isRightProj_iff {x e : R} :
    IsRightProj x e ↔ IsStarProjection e ∧ x * e = x ∧ ∀ y : R, x * y = 0 → e * y = 0 := by
  simp [isRightProj_def, isGenRightProjAt_def]
/-- Characterization of `IsLeftProj` directly in terms of $x$. -/
@[grind =] theorem isLeftProj_iff {x f : R} :
    IsLeftProj x f ↔ IsStarProjection f ∧ f * x = x ∧ ∀ y : R, y * x = 0 → y * f = 0 := by
  simp [isLeftProj_def, isGenLeftProjAt_def]

/-- Extract `IsStarProjection e` from `IsGenRightProjAt x n e`. -/
theorem IsGenRightProjAt.isStarProjection {x e : R} {n : ℕ+} (h : IsGenRightProjAt x n e) :
    IsStarProjection e := h.1
/-- Extract $x^n e = x^n$ from `IsGenRightProjAt x n e`. -/
theorem IsGenRightProjAt.ppow_mul {x e : R} {n : ℕ+} (h : IsGenRightProjAt x n e) :
    Semigroup.ppow x n * e = Semigroup.ppow x n := h.2.1
/-- Extract $x^n y = 0 \implies e y = 0$ from `IsGenRightProjAt x n e`. -/
theorem IsGenRightProjAt.mul_eq_zero_of_ppow_mul {x e y : R} {n : ℕ+}
    (h : IsGenRightProjAt x n e) (hy : Semigroup.ppow x n * y = 0) : e * y = 0 := h.2.2 y hy
/-- Equivalence $x^n y = 0 \iff e y = 0$ under `IsGenRightProjAt x n e`. -/
theorem IsGenRightProjAt.ppow_mul_eq_zero_iff {x e y : R} {n : ℕ+} (h : IsGenRightProjAt x n e) :
    Semigroup.ppow x n * y = 0 ↔ e * y = 0 :=
  ⟨h.mul_eq_zero_of_ppow_mul, fun hey ↦ by rw [← h.ppow_mul, mul_assoc, hey, mul_zero]⟩
/-- Forget the exponent from `IsGenRightProjAt` to `IsGenRightProj`. -/
theorem IsGenRightProjAt.isGenRightProj {x e : R} {n : ℕ+} (h : IsGenRightProjAt x n e) :
    IsGenRightProj x e := ⟨n, h⟩
/-- Extract `IsStarProjection e` from `IsGenRightProj x e`. -/
theorem IsGenRightProj.isStarProjection {x e : R} (h : IsGenRightProj x e) : IsStarProjection e :=
  let ⟨_, hn⟩ := h; hn.isStarProjection

/-- Extract `IsStarProjection f` from `IsGenLeftProjAt x n f`. -/
theorem IsGenLeftProjAt.isStarProjection {x f : R} {n : ℕ+} (h : IsGenLeftProjAt x n f) :
    IsStarProjection f := h.1
/-- Extract $f x^n = x^n$ from `IsGenLeftProjAt x n f`. -/
theorem IsGenLeftProjAt.mul_ppow {x f : R} {n : ℕ+} (h : IsGenLeftProjAt x n f) :
    f * Semigroup.ppow x n = Semigroup.ppow x n := h.2.1
/-- Extract $y x^n = 0 \implies y f = 0$ from `IsGenLeftProjAt x n f`. -/
theorem IsGenLeftProjAt.mul_eq_zero_of_mul_ppow {x f y : R} {n : ℕ+}
    (h : IsGenLeftProjAt x n f) (hy : y * Semigroup.ppow x n = 0) : y * f = 0 := h.2.2 y hy
/-- Equivalence $y x^n = 0 \iff y f = 0$ under `IsGenLeftProjAt x n f`. -/
theorem IsGenLeftProjAt.mul_ppow_eq_zero_iff {x f y : R} {n : ℕ+} (h : IsGenLeftProjAt x n f) :
    y * Semigroup.ppow x n = 0 ↔ y * f = 0 :=
  ⟨h.mul_eq_zero_of_mul_ppow, fun hyf ↦ by rw [← h.mul_ppow, ← mul_assoc, hyf, zero_mul]⟩
/-- Forget the exponent from `IsGenLeftProjAt` to `IsGenLeftProj`. -/
theorem IsGenLeftProjAt.isGenLeftProj {x f : R} {n : ℕ+} (h : IsGenLeftProjAt x n f) :
    IsGenLeftProj x f := ⟨n, h⟩
/-- Extract `IsStarProjection f` from `IsGenLeftProj x f`. -/
theorem IsGenLeftProj.isStarProjection {x f : R} (h : IsGenLeftProj x f) : IsStarProjection f :=
  let ⟨_, hn⟩ := h; hn.isStarProjection

/-- Star duality between generalized left projections of $x$ and generalized right projections of
$x^*$ at exponent $n$. -/
theorem isGenLeftProjAt_iff_isGenRightProjAt_star {x f : R} {n : ℕ+} :
    IsGenLeftProjAt x n f ↔ IsGenRightProjAt (star x) n f := by
  refine ⟨fun ⟨hf, hmul, hann⟩ ↦ ⟨hf, ?_, fun y hy ↦ ?_⟩,
    fun ⟨hf, hmul, hann⟩ ↦ ⟨hf, ?_, fun y hy ↦ ?_⟩⟩
  · rw [ppow_star, ← hf.isSelfAdjoint.star_eq, ← star_mul, hmul]
  · have hy' : star y * Semigroup.ppow x n = 0 := by
      rw [← star_eq_zero, star_mul, star_star, ← ppow_star]; exact hy
    simpa only [star_mul, star_star, hf.isSelfAdjoint.star_eq, star_zero] using
      congrArg star (hann (star y) hy')
  · rw [ppow_star] at hmul
    simpa only [star_mul, star_star, hf.isSelfAdjoint.star_eq] using congrArg star hmul
  · have hy' : Semigroup.ppow (star x) n * star y = 0 := by
      rw [ppow_star, ← star_mul, hy, star_zero]
    simpa only [star_mul, star_star, hf.isSelfAdjoint.star_eq, star_zero] using
      congrArg star (hann (star y) hy')

/-- Symmetric star duality from `IsGenRightProjAt x n e` to `IsGenLeftProjAt (star x) n e`. -/
theorem isGenRightProjAt_iff_isGenLeftProjAt_star {x e : R} {n : ℕ+} :
    IsGenRightProjAt x n e ↔ IsGenLeftProjAt (star x) n e := by
  rw [isGenLeftProjAt_iff_isGenRightProjAt_star, star_star]
/-- Star duality between `IsGenLeftProj x f` and `IsGenRightProj (star x) f`. -/
theorem isGenLeftProj_iff_isGenRightProj_star {x f : R} :
    IsGenLeftProj x f ↔ IsGenRightProj (star x) f :=
  exists_congr fun _ ↦ isGenLeftProjAt_iff_isGenRightProjAt_star
/-- Star duality between `IsGenRightProj x e` and `IsGenLeftProj (star x) e`. -/
theorem isGenRightProj_iff_isGenLeftProj_star {x e : R} :
    IsGenRightProj x e ↔ IsGenLeftProj (star x) e :=
  exists_congr fun _ ↦ isGenRightProjAt_iff_isGenLeftProjAt_star
/-- Star duality between `IsLeftProj x f` and `IsRightProj (star x) f`. -/
theorem isLeftProj_iff_isRightProj_star {x f : R} : IsLeftProj x f ↔ IsRightProj (star x) f :=
  isGenLeftProjAt_iff_isGenRightProjAt_star
/-- Star duality between `IsRightProj x e` and `IsLeftProj (star x) e`. -/
theorem isRightProj_iff_isLeftProj_star {x e : R} : IsRightProj x e ↔ IsLeftProj (star x) e :=
  isGenRightProjAt_iff_isGenLeftProjAt_star

/-- Under `IsGenRightProjAt x n e`, $r(x^n) = r(e)$. -/
theorem IsGenRightProjAt.rightAnnElem_eq {x e : R} {n : ℕ+} (h : IsGenRightProjAt x n e) :
    rightAnnElem (Semigroup.ppow x n) = rightAnnElem e :=
  Set.ext fun y ↦ by simp only [mem_rightAnnElem_iff, h.ppow_mul_eq_zero_iff]
/-- Under `IsGenLeftProjAt x n f`, $l(x^n) = l(f)$. -/
theorem IsGenLeftProjAt.leftAnnElem_eq {x f : R} {n : ℕ+} (h : IsGenLeftProjAt x n f) :
    leftAnnElem (Semigroup.ppow x n) = leftAnnElem f :=
  Set.ext fun y ↦ by simp only [mem_leftAnnElem_iff, h.mul_ppow_eq_zero_iff]

/-- Fixed-exponent minimality of `IsGenRightProjAt`: if $x^m f = x^m$ for some projection $f$ and
$m \le n$, then $e \le f$ in `StarProjection R`. -/
theorem IsGenRightProjAt.le_of_ppow_mul_eq {x e f : R} {m n : ℕ+} (he : IsGenRightProjAt x n e)
    (hf : IsStarProjection f) (hmn : m ≤ n) (hxf : Semigroup.ppow x m * f = Semigroup.ppow x m) :
    (⟨e, he.isStarProjection⟩ : StarProjection R) ≤ ⟨f, hf⟩ := by
  have hnf : Semigroup.ppow x n * f = Semigroup.ppow x n := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hxf
    · have hlt_nat : (m : ℕ) < (n : ℕ) := hlt
      let k : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
      have hkm : k + m = n := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
      rw [← hkm, Semigroup.ppow_add, mul_assoc, hxf]
  have hesub : e * (e - f) = 0 :=
    he.mul_eq_zero_of_ppow_mul (by rw [mul_sub, he.ppow_mul, hnf, sub_self])
  rw [StarProjection.mk_le_mk]
  rw [mul_sub, he.isStarProjection.isIdempotentElem.eq, sub_eq_zero] at hesub
  exact hesub

/-- Fixed-exponent minimality of `IsGenLeftProjAt`: if $g x^m = x^m$ for some projection $g$ and
$m \le n$, then $f \le g$ in `StarProjection R`. -/
theorem IsGenLeftProjAt.le_of_mul_ppow_eq {x f g : R} {m n : ℕ+} (hf : IsGenLeftProjAt x n f)
    (hg : IsStarProjection g) (hmn : m ≤ n) (hxg : g * Semigroup.ppow x m = Semigroup.ppow x m) :
    (⟨f, hf.isStarProjection⟩ : StarProjection R) ≤ ⟨g, hg⟩ := by
  rw [isGenLeftProjAt_iff_isGenRightProjAt_star] at hf
  refine hf.le_of_ppow_mul_eq hg hmn ?_
  rw [ppow_star, ← hg.isSelfAdjoint.star_eq, ← star_mul, hxg]

/-- Uniqueness of the generalized right projection of $x$ at a fixed exponent $n$. -/
theorem IsGenRightProjAt.unique {x e₁ e₂ : R} {n : ℕ+} (h₁ : IsGenRightProjAt x n e₁)
    (h₂ : IsGenRightProjAt x n e₂) : e₁ = e₂ :=
  congrArg StarProjection.val <| le_antisymm
    (h₁.le_of_ppow_mul_eq h₂.isStarProjection le_rfl h₂.ppow_mul)
    (h₂.le_of_ppow_mul_eq h₁.isStarProjection le_rfl h₁.ppow_mul)

/-- Uniqueness of the generalized left projection of $x$ at a fixed exponent $n$. -/
theorem IsGenLeftProjAt.unique {x f₁ f₂ : R} {n : ℕ+} (h₁ : IsGenLeftProjAt x n f₁)
    (h₂ : IsGenLeftProjAt x n f₂) : f₁ = f₂ :=
  congrArg StarProjection.val <| le_antisymm
    (h₁.le_of_mul_ppow_eq h₂.isStarProjection le_rfl h₂.mul_ppow)
    (h₂.le_of_mul_ppow_eq h₁.isStarProjection le_rfl h₁.mul_ppow)

/-- Uniqueness of `IsRightProj x e`. -/
theorem IsRightProj.unique {x e₁ e₂ : R} (h₁ : IsRightProj x e₁) (h₂ : IsRightProj x e₂) :
    e₁ = e₂ := IsGenRightProjAt.unique h₁ h₂
/-- Uniqueness of `IsLeftProj x f`. -/
theorem IsLeftProj.unique {x f₁ f₂ : R} (h₁ : IsLeftProj x f₁) (h₂ : IsLeftProj x f₂) :
    f₁ = f₂ := IsGenLeftProjAt.unique h₁ h₂

/-- Generalized right projections are antitone in the exponent: if $m \le n$, then $e_n \le e_m$. -/
theorem IsGenRightProjAt.antitone {x e_m e_n : R} {m n : ℕ+} (hm : IsGenRightProjAt x m e_m)
    (hn : IsGenRightProjAt x n e_n) (hmn : m ≤ n) :
    (⟨e_n, hn.isStarProjection⟩ : StarProjection R) ≤ ⟨e_m, hm.isStarProjection⟩ :=
  hn.le_of_ppow_mul_eq hm.isStarProjection hmn hm.ppow_mul
/-- Generalized left projections are antitone in the exponent: if $m \le n$, then $f_n \le f_m$. -/
theorem IsGenLeftProjAt.antitone {x f_m f_n : R} {m n : ℕ+} (hm : IsGenLeftProjAt x m f_m)
    (hn : IsGenLeftProjAt x n f_n) (hmn : m ≤ n) :
    (⟨f_n, hn.isStarProjection⟩ : StarProjection R) ≤ ⟨f_m, hm.isStarProjection⟩ :=
  hn.le_of_mul_ppow_eq hm.isStarProjection hmn hm.mul_ppow

/-- Every $*$-projection $e$ is its own right projection. -/
theorem IsStarProjection.isRightProj_self {e : R} (he : _root_.IsStarProjection e) :
    IsRightProj e e := isRightProj_iff.mpr ⟨he, he.isIdempotentElem.eq, fun _ h ↦ h⟩
/-- Every $*$-projection $e$ is its own left projection. -/
theorem IsStarProjection.isLeftProj_self {e : R} (he : _root_.IsStarProjection e) :
    IsLeftProj e e := isLeftProj_iff.mpr ⟨he, he.isIdempotentElem.eq, fun _ h ↦ h⟩

/-- Every $*$-projection $e$ is its own generalized right projection at every exponent $n$. -/
theorem IsStarProjection.isGenRightProjAt_self {e : R} (he : _root_.IsStarProjection e) (n : ℕ+) :
    IsGenRightProjAt e n e := by
  refine ⟨he, ?_, fun y hy ↦ ?_⟩
  · rw [Semigroup.IsIdempotentElem.ppow_eq he.isIdempotentElem n, he.isIdempotentElem.eq]
  · rwa [Semigroup.IsIdempotentElem.ppow_eq he.isIdempotentElem n] at hy

/-- Every $*$-projection $e$ is its own unique generalized right projection across all exponents. -/
theorem IsStarProjection.isGenRightProj_iff {e f : R} (he : _root_.IsStarProjection e) :
    IsGenRightProj e f ↔ f = e :=
  ⟨fun ⟨n, hn⟩ ↦ hn.unique (IsStarProjection.isGenRightProjAt_self he n),
    by rintro rfl; exact ⟨1, IsStarProjection.isRightProj_self he⟩⟩

/-- Every $*$-projection $e$ is its own unique generalized left projection across all exponents. -/
theorem IsStarProjection.isGenLeftProj_iff {e f : R} (he : _root_.IsStarProjection e) :
    IsGenLeftProj e f ↔ f = e := by
  rw [isGenLeftProj_iff_isGenRightProj_star, he.isSelfAdjoint.star_eq,
    IsStarProjection.isGenRightProj_iff he]

/-- Zero is its own right projection: $\mathrm{RP}(0) = 0$. -/
theorem isRightProj_zero : IsRightProj (0 : R) 0 := IsStarProjection.isRightProj_self (.zero R)
/-- Zero is its own left projection: $\mathrm{LP}(0) = 0$. -/
theorem isLeftProj_zero : IsLeftProj (0 : R) 0 := IsStarProjection.isLeftProj_self (.zero R)
/-- Zero is the unique generalized right projection of $0$. -/
@[simp] theorem isGenRightProj_zero_iff {e : R} : IsGenRightProj (0 : R) e ↔ e = 0 :=
  IsStarProjection.isGenRightProj_iff (.zero R)
/-- Zero is the unique generalized left projection of $0$. -/
@[simp] theorem isGenLeftProj_zero_iff {f : R} : IsGenLeftProj (0 : R) f ↔ f = 0 :=
  IsStarProjection.isGenLeftProj_iff (.zero R)
end GenProjections

section RingClasses

/-- A $*$-ring $R$ is a *Baer $*$-ring* if for every subset $S \subseteq R$ there is a
$*$-projection $g \in R$ such that $r(S) = g R$. -/
class IsBaerStarRing (R : Type*) [NonUnitalRing R] [StarRing R] : Prop where
  /-- Every right annihilator $r(S)$ is generated on the left by a $*$-projection $g$. -/
  exists_rightAnn_eq :
    ∀ S : Set R, ∃ g : R, IsStarProjection g ∧ rightAnn S = Set.range (g * ·)

/-- A $*$-ring $R$ is a *Rickart $*$-ring* if for every $x \in R$ there is a $*$-projection
$g \in R$ such that $r(x) = g R$. -/
class IsRickartStarRing (R : Type*) [NonUnitalRing R] [StarRing R] : Prop where
  /-- Every right annihilator $r(x)$ is generated on the left by a $*$-projection $g$. -/
  exists_rightAnnElem_eq :
    ∀ x : R, ∃ g : R, IsStarProjection g ∧ rightAnnElem x = Set.range (g * ·)

/-- Every Baer $*$-ring is a Rickart $*$-ring ($S = \{x\}$). -/
instance IsBaerStarRing.toIsRickartStarRing {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsBaerStarRing R] : IsRickartStarRing R where
  exists_rightAnnElem_eq x := IsBaerStarRing.exists_rightAnn_eq {x}

/-- A $*$-ring $R$ is a *weakly Rickart $*$-ring* if every element $x \in R$ possesses a right
projection $\mathrm{RP}(x)$. -/
class IsWeaklyRickartStarRing (R : Type*) [NonUnitalRing R] [StarRing R] : Prop where
  /-- Every element $x \in R$ admits a right projection $e$. -/
  exists_isRightProj : ∀ x : R, ∃ e : R, IsRightProj x e

/-- A $*$-ring $R$ is a *generalized Rickart $*$-ring* if for every $x \in R$ there exist
$n \in \mathbb{N}_+$ and a $*$-projection $g \in R$ such that $r(x^n) = g R$. -/
class IsGenRickartStarRing (R : Type*) [NonUnitalRing R] [StarRing R] : Prop where
  /-- Every element $x \in R$ has a positive power whose right annihilator equals $g R$ for some
  $*$-projection $g$. -/
  exists_ppow_rightAnnElem_eq :
    ∀ x : R, ∃ (n : ℕ+) (g : R),
      IsStarProjection g ∧ rightAnnElem (Semigroup.ppow x n) = Set.range (g * ·)

/-- A $*$-ring $R$ is a *generalized weakly Rickart $*$-ring* if every element $x \in R$ possesses
a generalized right projection $\mathrm{GRP}(x)$. -/
class IsGenWeaklyRickartStarRing (R : Type*) [NonUnitalRing R] [StarRing R] : Prop where
  /-- Every element $x \in R$ admits a generalized right projection $e$. -/
  exists_isGenRightProj : ∀ x : R, ∃ e : R, IsGenRightProj x e

/-- The involution $*$ on $R$ is *weakly proper* if $x x^* = 0 \implies x^n = 0$ for some
$n \in \mathbb{N}_+$. -/
class IsWeaklyProperStar (R : Type*) [NonUnitalRing R] [StarRing R] : Prop where
  /-- Vanishing of $x x^*$ forces some positive power $x^n$ to vanish. -/
  exists_ppow_eq_zero_of_mul_star_self :
    ∀ {x : R}, x * star x = 0 → ∃ n : ℕ+, Semigroup.ppow x n = 0

/-- Every Rickart $*$-ring is a generalized Rickart $*$-ring ($n = 1$). -/
instance IsRickartStarRing.toIsGenRickartStarRing {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsRickartStarRing R] : IsGenRickartStarRing R where
  exists_ppow_rightAnnElem_eq x :=
    let ⟨g, hg, hEq⟩ := IsRickartStarRing.exists_rightAnnElem_eq x
    ⟨1, g, hg, by simpa only [Semigroup.ppow_one] using hEq⟩

/-- Every weakly Rickart $*$-ring is a generalized weakly Rickart $*$-ring ($n = 1$). -/
instance IsWeaklyRickartStarRing.toIsGenWeaklyRickartStarRing {R : Type*} [NonUnitalRing R]
    [StarRing R] [IsWeaklyRickartStarRing R] : IsGenWeaklyRickartStarRing R where
  exists_isGenRightProj x :=
    let ⟨e, he⟩ := IsWeaklyRickartStarRing.exists_isRightProj x
    ⟨e, 1, he⟩

/-- Every weakly Rickart $*$-ring has a proper involution (`IsProperStar`). -/
scoped instance instIsProperStarOfIsWeaklyRickartStarRing {R : Type*} [NonUnitalRing R]
    [StarRing R] [IsWeaklyRickartStarRing R] : IsProperStar R where
  eq_zero_of_star_mul_self_eq_zero {x} hx := by
    obtain ⟨e, hrp⟩ := IsWeaklyRickartStarRing.exists_isRightProj (star x)
    obtain ⟨he, hxe, hann⟩ := isRightProj_iff.mp hrp
    have hex : e * x = 0 := hann x hx
    have hxe0 : star x * e = 0 := by
      simpa only [star_mul, he.isSelfAdjoint.star_eq, star_zero] using congrArg star hex
    exact star_eq_zero.mp (hxe.symm.trans hxe0)

/-- Every proper involution (`IsProperStar`) is weakly proper ($n = 1$). -/
instance instIsWeaklyProperStarOfIsProperStar {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsProperStar R] : IsWeaklyProperStar R where
  exists_ppow_eq_zero_of_mul_star_self hx := ⟨1, mul_star_self_eq_zero.mp hx⟩

/-- Symmetric form $x^* x = 0 \implies \exists n \in \mathbb{N}_+,\, x^n = 0$ for a weakly proper
involution. -/
theorem IsWeaklyProperStar.exists_ppow_eq_zero_of_star_mul_self {R : Type*} [NonUnitalRing R]
    [StarRing R] [IsWeaklyProperStar R] {x : R} (hx : star x * x = 0) :
    ∃ n : ℕ+, Semigroup.ppow x n = 0 := by
  obtain ⟨n, hn⟩ := IsWeaklyProperStar.exists_ppow_eq_zero_of_mul_star_self (x := star x)
    (by simpa [star_star] using hx)
  rw [ppow_star, star_eq_zero] at hn; exact ⟨n, hn⟩

/-- Every element in a generalized weakly Rickart $*$-ring possesses a generalized left projection
$\mathrm{GLP}(x) = \mathrm{GRP}(x^*)$. -/
theorem IsGenWeaklyRickartStarRing.exists_isGenLeftProj {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsGenWeaklyRickartStarRing R] (x : R) : ∃ f : R, IsGenLeftProj x f :=
  let ⟨f, hf⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj (star x)
  ⟨f, isGenLeftProj_iff_isGenRightProj_star.mpr hf⟩

/-- Every element in a weakly Rickart $*$-ring possesses a left projection $\mathrm{LP}(x)$. -/
theorem IsWeaklyRickartStarRing.exists_isLeftProj {R : Type*} [NonUnitalRing R] [StarRing R]
    [IsWeaklyRickartStarRing R] (x : R) : ∃ f : R, IsLeftProj x f :=
  let ⟨f, hf⟩ := IsWeaklyRickartStarRing.exists_isRightProj (star x)
  ⟨f, isLeftProj_iff_isRightProj_star.mpr hf⟩

/-- In a reduced monoid with zero, $x^n y = 0 \iff x y = 0$ for every $n \in \mathbb{N}_+$. -/
theorem ppow_mul_eq_zero_iff_of_isReduced {R : Type*} [MonoidWithZero R] [IsReduced R]
    {x y : R} (n : ℕ+) : Semigroup.ppow x n * y = 0 ↔ x * y = 0 := by
  have hstep : ∀ {z : R}, x * (x * z) = 0 → x * z = 0 := fun {z} h ↦ by
    have h1 : x * z * x = 0 := IsReduced.eq_zero _ ⟨2, by
      calc (x * z * x) ^ 2 = x * z * (x * (x * z)) * x := by rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [h, mul_zero, zero_mul]⟩
    exact IsReduced.eq_zero _ ⟨2, by rw [sq, ← mul_assoc, h1, zero_mul]⟩
  induction n using PNat.recOn generalizing y with
  | one => simp
  | succ k ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [Semigroup.ppow_succ, mul_assoc, h, mul_zero]⟩
    rw [Semigroup.ppow_succ, mul_assoc] at h
    exact hstep ((ih (y := x * y)).mp h)

/-- Every reduced generalized Rickart $*$-ring is a Rickart $*$-ring. -/
theorem IsGenRickartStarRing.isRickartStarRing_of_isReduced {R : Type*} [Ring R] [StarRing R]
    [IsReduced R] [IsGenRickartStarRing R] : IsRickartStarRing R where
  exists_rightAnnElem_eq x := by
    obtain ⟨n, g, hg, hEq⟩ := IsGenRickartStarRing.exists_ppow_rightAnnElem_eq x
    refine ⟨g, hg, (Set.ext fun y ↦ ?_).trans hEq⟩
    simp only [mem_rightAnnElem_iff, ppow_mul_eq_zero_iff_of_isReduced]

/-- Every division $*$-ring is a Rickart $*$-ring. -/
instance instIsRickartStarRingOfDivisionRing {K : Type*} [DivisionRing K] [StarRing K] :
    IsRickartStarRing K where
  exists_rightAnnElem_eq x := by
    by_cases hx : x = 0
    · subst hx; exact ⟨1, .one K, by ext y; simp⟩
    · exact ⟨0, .zero K, by ext y; simp [hx]⟩

/-- Every division $*$-ring is a weakly Rickart $*$-ring. -/
instance instIsWeaklyRickartStarRingOfDivisionRing {K : Type*} [DivisionRing K] [StarRing K] :
    IsWeaklyRickartStarRing K where
  exists_isRightProj x := by
    by_cases hx : x = 0
    · subst hx; exact ⟨0, isRightProj_zero⟩
    · refine ⟨1, isRightProj_iff.mpr ⟨.one K, mul_one x, fun y hy ↦ ?_⟩⟩
      rcases mul_eq_zero.mp hy with rfl | rfl
      · contradiction
      · exact mul_zero 1

/-- Binary products of Rickart $*$-rings are Rickart $*$-rings. -/
instance instIsRickartStarRingProd {R S : Type*} [NonUnitalRing R] [StarRing R]
    [NonUnitalRing S] [StarRing S] [IsRickartStarRing R] [IsRickartStarRing S] :
    IsRickartStarRing (R × S) where
  exists_rightAnnElem_eq x := by
    obtain ⟨g₁, hg₁, h₁⟩ := IsRickartStarRing.exists_rightAnnElem_eq x.1
    obtain ⟨g₂, hg₂, h₂⟩ := IsRickartStarRing.exists_rightAnnElem_eq x.2
    refine ⟨(g₁, g₂), ?_, ?_⟩
    · rw [isStarProjection_iff']
      exact ⟨Prod.ext hg₁.isIdempotentElem.eq hg₂.isIdempotentElem.eq,
        Prod.ext hg₁.isSelfAdjoint.star_eq hg₂.isSelfAdjoint.star_eq⟩
    · ext y
      simp only [mem_rightAnnElem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_zero,
        Prod.snd_zero, Set.mem_range, Prod.exists]
      have hy₁ := Set.ext_iff.mp h₁ y.1
      have hy₂ := Set.ext_iff.mp h₂ y.2
      simp only [mem_rightAnnElem_iff, Set.mem_range] at hy₁ hy₂
      rw [hy₁, hy₂]
      exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩, fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩

/-- Binary products of weakly Rickart $*$-rings are weakly Rickart $*$-rings. -/
instance instIsWeaklyRickartStarRingProd {R S : Type*} [NonUnitalRing R] [StarRing R]
    [NonUnitalRing S] [StarRing S] [IsWeaklyRickartStarRing R] [IsWeaklyRickartStarRing S] :
    IsWeaklyRickartStarRing (R × S) where
  exists_isRightProj x := by
    obtain ⟨e₁, he₁⟩ := IsWeaklyRickartStarRing.exists_isRightProj x.1
    obtain ⟨e₂, he₂⟩ := IsWeaklyRickartStarRing.exists_isRightProj x.2
    rw [isRightProj_iff] at he₁ he₂
    refine ⟨(e₁, e₂), isRightProj_iff.mpr ⟨?_, Prod.ext he₁.2.1 he₂.2.1, fun y hy ↦ ?_⟩⟩
    · rw [isStarProjection_iff']
      exact ⟨Prod.ext he₁.1.isIdempotentElem.eq he₂.1.isIdempotentElem.eq,
        Prod.ext he₁.1.isSelfAdjoint.star_eq he₂.1.isSelfAdjoint.star_eq⟩
    · exact Prod.ext (he₁.2.2 y.1 (congrArg Prod.fst hy)) (he₂.2.2 y.2 (congrArg Prod.snd hy))

end RingClasses

/-! ### 5. Projection Equivalence, Dominance, Parallelogram Law, Position $p'$, and Comparability -/

section EquivalenceAndDominance
variable {R : Type*} [NonUnitalRing R] [StarRing R]

/-- Murray–von Neumann $*$-equivalence $e \sim f$ of $*$-projections in $R$: $e$ and $f$ are
$*$-projections and there exists $w \in R$ with $w^* w = e$ and $w w^* = f$. -/
def ProjEquiv (e f : R) : Prop :=
  IsStarProjection e ∧ IsStarProjection f ∧ ∃ w : R, star w * w = e ∧ w * star w = f
/-- Definitional unfolding of `ProjEquiv`. -/
theorem projEquiv_def (e f : R) :
    ProjEquiv e f =
      (IsStarProjection e ∧ IsStarProjection f ∧ ∃ w : R, star w * w = e ∧ w * star w = f) := rfl
/-- Characterization of `ProjEquiv`. -/
@[grind =] theorem projEquiv_iff {e f : R} :
    ProjEquiv e f ↔
      IsStarProjection e ∧ IsStarProjection f ∧ ∃ w : R, star w * w = e ∧ w * star w = f := Iff.rfl

/-- Reflexivity of `ProjEquiv` on $*$-projections ($w = e$). -/
theorem ProjEquiv.refl {e : R} (he : IsStarProjection e) : ProjEquiv e e :=
  ⟨he, he, e, by rw [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq],
    by rw [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq]⟩

/-- Symmetry of `ProjEquiv` ($w \mapsto w^*$). -/
@[symm] theorem ProjEquiv.symm {e f : R} (h : ProjEquiv e f) : ProjEquiv f e := by
  obtain ⟨he, hf, w, hw1, hw2⟩ := h
  exact ⟨hf, he, star w, by rw [star_star, hw2], by rw [star_star, hw1]⟩
/-- Symmetry equivalence for `ProjEquiv`. -/
theorem projEquiv_comm {e f : R} : ProjEquiv e f ↔ ProjEquiv f e := ⟨ProjEquiv.symm, ProjEquiv.symm⟩

/-- Berberian's transitivity of `ProjEquiv` on $*$-projections ($w = v u$). -/
@[trans] theorem ProjEquiv.trans {e f g : R} (hef : ProjEquiv e f) (hfg : ProjEquiv f g) :
    ProjEquiv e g := by
  obtain ⟨he, _, u, hu1, hu2⟩ := hef; obtain ⟨_, hg, v, hv1, hv2⟩ := hfg
  refine ⟨he, hg, v * u, ?_, ?_⟩
  · calc star (v * u) * (v * u) = star u * (star v * v) * u := by
          rw [star_mul]; simp only [mul_assoc]
      _ = star u * (u * star u) * u := by rw [hv1, ← hu2]
      _ = (star u * u) * (star u * u) := by simp only [mul_assoc]
      _ = e := by rw [hu1, he.isIdempotentElem.eq]
  · calc (v * u) * star (v * u) = v * (u * star u) * star v := by
          rw [star_mul]; simp only [mul_assoc]
      _ = v * (star v * v) * star v := by rw [hu2, ← hv1]
      _ = (v * star v) * (v * star v) := by simp only [mul_assoc]
      _ = g := by rw [hv2, hg.isIdempotentElem.eq]

/-- Any $*$-projection equivalent to $0$ is itself $0$ ($e = e^2 = w^* (w w^*) w = 0$). -/
theorem ProjEquiv.eq_zero_of_right {e : R} (h : ProjEquiv e 0) : e = 0 := by
  obtain ⟨he, _, w, hw1, hw2⟩ := h
  calc e = e * e := he.isIdempotentElem.eq.symm
    _ = (star w * w) * (star w * w) := by rw [hw1]
    _ = star w * (w * star w) * w := by simp only [mul_assoc]
    _ = 0 := by rw [hw2, mul_zero, zero_mul]

/-- Any $*$-projection to which $0$ is equivalent is $0$. -/
theorem ProjEquiv.eq_zero_of_left {f : R} (h : ProjEquiv 0 f) : f = 0 := h.symm.eq_zero_of_right
/-- Equivalence with $0$ on the right holds if and only if $e = 0$. -/
@[simp] theorem projEquiv_zero_right_iff {e : R} : ProjEquiv e 0 ↔ e = 0 :=
  ⟨ProjEquiv.eq_zero_of_right, by rintro rfl; exact ProjEquiv.refl (.zero R)⟩
/-- Equivalence with $0$ on the left holds if and only if $f = 0$. -/
@[simp] theorem projEquiv_zero_left_iff {f : R} : ProjEquiv 0 f ↔ f = 0 :=
  ⟨ProjEquiv.eq_zero_of_left, by rintro rfl; exact ProjEquiv.refl (.zero R)⟩
/-- Equivalent projections vanish simultaneously. -/
theorem ProjEquiv.ne_zero_iff {e f : R} (h : ProjEquiv e f) : e ≠ 0 ↔ f ≠ 0 :=
  ⟨by rintro he rfl; exact he h.eq_zero_of_right, by rintro hf rfl; exact hf h.eq_zero_of_left⟩

/-- Projection dominance $e \lesssim f$: there exists a $*$-projection $g$ with $e \sim g$ and
$g = g f$. -/
def ProjDominated (e f : R) : Prop :=
  ∃ g : R, IsStarProjection g ∧ ProjEquiv e g ∧ g = g * f
/-- Definitional unfolding of `ProjDominated`. -/
theorem projDominated_def (e f : R) :
    ProjDominated e f = (∃ g : R, IsStarProjection g ∧ ProjEquiv e g ∧ g = g * f) := rfl
/-- Characterization of `ProjDominated`. -/
@[grind =] theorem projDominated_iff {e f : R} :
    ProjDominated e f ↔ ∃ g : R, IsStarProjection g ∧ ProjEquiv e g ∧ g = g * f := Iff.rfl
/-- Reflexivity of `ProjDominated` on $*$-projections. -/
theorem ProjDominated.refl {e : R} (he : IsStarProjection e) : ProjDominated e e :=
  ⟨e, he, ProjEquiv.refl he, he.isIdempotentElem.eq.symm⟩
/-- Equivalent $*$-projections dominate one another. -/
theorem ProjEquiv.projDominated {e f : R} (h : ProjEquiv e f) : ProjDominated e f :=
  ⟨f, h.2.1, h, h.2.1.isIdempotentElem.eq.symm⟩
/-- Dominance by $0$ forces $e = 0$. -/
@[simp] theorem projDominated_zero_right_iff {e : R} : ProjDominated e 0 ↔ e = 0 := by
  refine ⟨fun ⟨g, _, heg, hg0⟩ ↦ ?_, by rintro rfl; exact ProjDominated.refl (.zero R)⟩
  rw [mul_zero] at hg0; subst hg0; exact heg.eq_zero_of_right
end EquivalenceAndDominance

/-- A $*$-ring $R$ satisfies the *parallelogram law* if $e - (e \wedge f) \sim (e \vee f) - f$
for every pair of projections $e, f$ whose meet $e \wedge f$ and join $e \vee f$ exist in
`StarProjection R`. -/
def HasParallelogramLaw (R : Type*) [NonUnitalRing R] [StarRing R] : Prop :=
  ∀ e f m j : StarProjection R,
    IsGLB {e, f} m → IsLUB {e, f} j → ProjEquiv ((e : R) - (m : R)) ((j : R) - (f : R))
/-- Definitional unfolding of `HasParallelogramLaw`. -/
theorem hasParallelogramLaw_def (R : Type*) [NonUnitalRing R] [StarRing R] :
    HasParallelogramLaw R = (∀ e f m j : StarProjection R,
      IsGLB {e, f} m → IsLUB {e, f} j → ProjEquiv ((e : R) - (m : R)) ((j : R) - (f : R))) := rfl

section UnitalComparability
variable {R : Type*} [Ring R] [StarRing R]

/-- Every abelian (in particular, commutative) unital $*$-ring satisfies the parallelogram law. -/
theorem hasParallelogramLaw_of_isIdempotentCentral [Ring.IsIdempotentCentral R] :
    HasParallelogramLaw R := by
  intro e f m j hm hj
  have hcomm : Commute (e : R) (f : R) :=
    Ring.IsIdempotentCentral.commute_of_isIdempotentElem e.isStarProjection.isIdempotentElem (f : R)
  have hm_val : (m : R) = (e : R) * (f : R) :=
    congrArg StarProjection.val (hm.unique (StarProjection.isGLB_of_commute hcomm))
  have hj_val : (j : R) = (e : R) + (f : R) - (e : R) * (f : R) :=
    congrArg StarProjection.val (hj.unique (StarProjection.isLUB_of_commute hcomm))
  have hdiff : (j : R) - (f : R) = (e : R) - (m : R) := by rw [hm_val, hj_val]; abel
  rw [hdiff]
  exact ProjEquiv.refl (StarProjection.sub_isStarProjection_of_le (hm.1 (by simp)))

/-- Bundled $*$-projections $e$ and $f$ in a unital $*$-ring $R$ are in *position $p'$* if
$e \wedge (1 - f) = 0$ and $e \vee (1 - f) = 1$ in `StarProjection R`. -/
def InPositionPPrime (e f : StarProjection R) : Prop :=
  IsGLB {e, f.compl} ⊥ ∧ IsLUB {e, f.compl} ⊤
/-- Definitional unfolding of `InPositionPPrime`. -/
theorem inPositionPPrime_def (e f : StarProjection R) :
    InPositionPPrime e f = (IsGLB {e, f.compl} ⊥ ∧ IsLUB {e, f.compl} ⊤) := rfl
/-- Characterization of `InPositionPPrime`. -/
@[simp, grind =] theorem inPositionPPrime_iff {e f : StarProjection R} :
    InPositionPPrime e f ↔ IsGLB {e, f.compl} ⊥ ∧ IsLUB {e, f.compl} ⊤ := Iff.rfl

/-- An element $h \in R$ is a *central projection* if it is a $*$-projection in `Set.center R`. -/
def IsCentralProjection (h : R) : Prop := IsStarProjection h ∧ h ∈ Set.center R
/-- Definitional unfolding of `IsCentralProjection`. -/
theorem isCentralProjection_def (h : R) :
    IsCentralProjection h = (IsStarProjection h ∧ h ∈ Set.center R) := rfl
/-- Characterization of `IsCentralProjection`. -/
@[grind =] theorem isCentralProjection_iff {h : R} :
    IsCentralProjection h ↔ IsStarProjection h ∧ h ∈ Set.center R := Iff.rfl
/-- Every central projection is a $*$-projection. -/
theorem IsCentralProjection.isStarProjection {h : R} (hh : IsCentralProjection h) :
    IsStarProjection h := hh.1
/-- Every central projection commutes with every element of $R$. -/
theorem IsCentralProjection.commute {h : R} (hh : IsCentralProjection h) (x : R) :
    Commute h x := (Semigroup.mem_center_iff.mp hh.2 x).symm
/-- Explicit commutation identity $h x = x h$ for a central projection $h$. -/
theorem IsCentralProjection.mul_comm {h : R} (hh : IsCentralProjection h) (x : R) :
    h * x = x * h := (hh.commute x).eq
/-- Zero is a central projection. -/
theorem isCentralProjection_zero : IsCentralProjection (0 : R) :=
  ⟨.zero R, Subring.zero_mem (Subring.center R)⟩
/-- Unity $1$ is a central projection. -/
theorem isCentralProjection_one : IsCentralProjection (1 : R) :=
  ⟨.one R, Subring.one_mem (Subring.center R)⟩
/-- If $h$ is a central projection, then $1 - h$ is also a central projection. -/
theorem IsCentralProjection.one_sub {h : R} (hh : IsCentralProjection h) :
    IsCentralProjection (1 - h) :=
  ⟨hh.1.one_sub, Subring.sub_mem (Subring.center R) (Subring.one_mem _) hh.2⟩
/-- Multiplying any $*$-projection $e$ by a central projection $h$ yields a $*$-projection. -/
theorem IsCentralProjection.mul_isStarProjection {h e : R} (hh : IsCentralProjection h)
    (he : IsStarProjection e) : IsStarProjection (h * e) := hh.1.mul he (hh.commute e)
/-- The product of two central projections is a central projection. -/
theorem IsCentralProjection.mul {h k : R} (hh : IsCentralProjection h)
    (hk : IsCentralProjection k) : IsCentralProjection (h * k) :=
  ⟨hh.mul_isStarProjection hk.1, Subring.mul_mem (Subring.center R) hh.2 hk.2⟩

/-- $*$-projections $e$ and $f$ in $R$ are *very orthogonal* if there exists a central projection
$h \in R$ such that $h e = e$ and $h f = 0$. -/
def AreVeryOrthogonal (e f : R) : Prop :=
  IsStarProjection e ∧ IsStarProjection f ∧
    ∃ h : R, IsCentralProjection h ∧ h * e = e ∧ h * f = 0
/-- Definitional unfolding of `AreVeryOrthogonal`. -/
theorem areVeryOrthogonal_def (e f : R) :
    AreVeryOrthogonal e f = (IsStarProjection e ∧ IsStarProjection f ∧
      ∃ h : R, IsCentralProjection h ∧ h * e = e ∧ h * f = 0) := rfl
/-- Characterization of `AreVeryOrthogonal`. -/
@[grind =] theorem areVeryOrthogonal_iff {e f : R} :
    AreVeryOrthogonal e f ↔ IsStarProjection e ∧ IsStarProjection f ∧
      ∃ h : R, IsCentralProjection h ∧ h * e = e ∧ h * f = 0 := Iff.rfl
/-- Symmetry of `AreVeryOrthogonal` ($h \mapsto 1 - h$). -/
@[symm] theorem AreVeryOrthogonal.symm {e f : R} (hef : AreVeryOrthogonal e f) :
    AreVeryOrthogonal f e := by
  obtain ⟨he, hf, h, hh, hhe, hhf⟩ := hef
  exact ⟨hf, he, 1 - h, hh.one_sub, by rw [sub_mul, one_mul, hhf, sub_zero],
    by rw [sub_mul, one_mul, hhe, sub_self]⟩

/-- $*$-projections $e$ and $f$ in $R$ are *partially comparable* if there exist nonzero
$*$-projections $e_0 \le e$ and $f_0 \le f$ with $e_0 \sim f_0$. -/
def ArePartiallyComparable (e f : R) : Prop :=
  IsStarProjection e ∧ IsStarProjection f ∧
    ∃ e₀ f₀ : R, IsStarProjection e₀ ∧ IsStarProjection f₀ ∧ e₀ ≠ 0 ∧ f₀ ≠ 0 ∧
      e₀ = e₀ * e ∧ f₀ = f₀ * f ∧ ProjEquiv e₀ f₀
/-- Definitional unfolding of `ArePartiallyComparable`. -/
theorem arePartiallyComparable_def (e f : R) :
    ArePartiallyComparable e f = (IsStarProjection e ∧ IsStarProjection f ∧
      ∃ e₀ f₀ : R, IsStarProjection e₀ ∧ IsStarProjection f₀ ∧ e₀ ≠ 0 ∧ f₀ ≠ 0 ∧
        e₀ = e₀ * e ∧ f₀ = f₀ * f ∧ ProjEquiv e₀ f₀) := rfl
/-- Characterization of `ArePartiallyComparable`. -/
@[grind =] theorem arePartiallyComparable_iff {e f : R} :
    ArePartiallyComparable e f ↔ IsStarProjection e ∧ IsStarProjection f ∧
      ∃ e₀ f₀ : R, IsStarProjection e₀ ∧ IsStarProjection f₀ ∧ e₀ ≠ 0 ∧ f₀ ≠ 0 ∧
        e₀ = e₀ * e ∧ f₀ = f₀ * f ∧ ProjEquiv e₀ f₀ := Iff.rfl
/-- Symmetry of `ArePartiallyComparable`. -/
@[symm] theorem ArePartiallyComparable.symm {e f : R} (h : ArePartiallyComparable e f) :
    ArePartiallyComparable f e := by
  obtain ⟨he, hf, e₀, f₀, he₀, hf₀, he0, hf0, hle₁, hle₂, heq⟩ := h
  exact ⟨hf, he, f₀, e₀, hf₀, he₀, hf0, he0, hle₂, hle₁, heq.symm⟩

/-- $*$-projections $e$ and $f$ in $R$ are *generalized comparable* if there exists a central
projection $h \in R$ such that $h e \lesssim h f$ and $(1 - h) f \lesssim (1 - h) e$. -/
def AreGenComparable (e f : R) : Prop :=
  IsStarProjection e ∧ IsStarProjection f ∧
    ∃ h : R, IsCentralProjection h ∧
      ProjDominated (h * e) (h * f) ∧ ProjDominated ((1 - h) * f) ((1 - h) * e)
/-- Definitional unfolding of `AreGenComparable`. -/
theorem areGenComparable_def (e f : R) :
    AreGenComparable e f = (IsStarProjection e ∧ IsStarProjection f ∧
      ∃ h : R, IsCentralProjection h ∧
        ProjDominated (h * e) (h * f) ∧ ProjDominated ((1 - h) * f) ((1 - h) * e)) := rfl
/-- Characterization of `AreGenComparable`. -/
@[grind =] theorem areGenComparable_iff {e f : R} :
    AreGenComparable e f ↔ IsStarProjection e ∧ IsStarProjection f ∧
      ∃ h : R, IsCentralProjection h ∧
        ProjDominated (h * e) (h * f) ∧ ProjDominated ((1 - h) * f) ((1 - h) * e) := Iff.rfl
/-- Symmetry of `AreGenComparable` ($h \mapsto 1 - h$). -/
@[symm] theorem AreGenComparable.symm {e f : R} (hef : AreGenComparable e f) :
    AreGenComparable f e := by
  obtain ⟨he, hf, h, hh, h1, h2⟩ := hef
  exact ⟨hf, he, 1 - h, hh.one_sub, h2, by simpa only [sub_sub_cancel] using h1⟩
end UnitalComparability

/-- A unital $*$-ring $R$ has *partial comparability* ($\mathrm{PC}$) if whenever $e R f \neq 0$
for $*$-projections $e, f \in R$, $e$ and $f$ are partially comparable. -/
def HasPartialComparability (R : Type*) [Ring R] [StarRing R] : Prop :=
  ∀ e f : R, IsStarProjection e → IsStarProjection f →
    (∃ a : R, e * a * f ≠ 0) → ArePartiallyComparable e f
/-- Definitional unfolding of `HasPartialComparability`. -/
theorem hasPartialComparability_def (R : Type*) [Ring R] [StarRing R] :
    HasPartialComparability R = (∀ e f : R, IsStarProjection e → IsStarProjection f →
      (∃ a : R, e * a * f ≠ 0) → ArePartiallyComparable e f) := rfl

/-- A unital $*$-ring $R$ has *generalized comparability* ($\mathrm{GC}$) if every pair of
$*$-projections in $R$ is generalized comparable. -/
def HasGenComparability (R : Type*) [Ring R] [StarRing R] : Prop :=
  ∀ e f : R, IsStarProjection e → IsStarProjection f → AreGenComparable e f
/-- Definitional unfolding of `HasGenComparability`. -/
theorem hasGenComparability_def (R : Type*) [Ring R] [StarRing R] :
    HasGenComparability R =
      (∀ e f : R, IsStarProjection e → IsStarProjection f → AreGenComparable e f) := rfl

/-- A unital $*$-ring $R$ has *orthogonal generalized comparability* (orthogonal $\mathrm{GC}$) if
every pair of orthogonal $*$-projections ($e f = 0$) in $R$ is generalized comparable. -/
def HasOrthogonalGC (R : Type*) [Ring R] [StarRing R] : Prop :=
  ∀ e f : R, IsStarProjection e → IsStarProjection f → e * f = 0 → AreGenComparable e f
/-- Definitional unfolding of `HasOrthogonalGC`. -/
theorem hasOrthogonalGC_def (R : Type*) [Ring R] [StarRing R] :
    HasOrthogonalGC R =
      (∀ e f : R, IsStarProjection e → IsStarProjection f → e * f = 0 → AreGenComparable e f) :=
  rfl
/-- Generalized comparability implies orthogonal generalized comparability. -/
theorem HasGenComparability.hasOrthogonalGC {R : Type*} [Ring R] [StarRing R]
    (h : HasGenComparability R) : HasOrthogonalGC R :=
  fun e f he hf _ ↦ h e f he hf

/-! ### 7. Anti-Diagonal Conjugate-Transpose Matrix $*$-Ring `AntiDiagMatrix` -/

section AntiDiagMatrices

/-- $n \times n$ matrices over $R$ equipped with the anti-diagonal conjugate-transpose involution
$(M^*)_{i,j} = (M_{n-1-j,\,n-1-i})^*$. -/
def AntiDiagMatrix (n : ℕ) (R : Type*) : Type _ := Matrix (Fin n) (Fin n) R

/-- View an `AntiDiagMatrix n R` as an underlying `Matrix (Fin n) (Fin n) R`. -/
abbrev AntiDiagMatrix.toMat {n : ℕ} {R : Type*} (M : AntiDiagMatrix n R) :
    Matrix (Fin n) (Fin n) R := M

/-- Construct an `AntiDiagMatrix n R` from a `Matrix (Fin n) (Fin n) R`. -/
abbrev AntiDiagMatrix.ofMat {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) :
    AntiDiagMatrix n R := M

/-- Entrywise extensionality for `AntiDiagMatrix n R`. -/
@[ext] theorem AntiDiagMatrix.ext {n : ℕ} {R : Type*} {M N : AntiDiagMatrix n R}
    (h : ∀ i j : Fin n, M.toMat i j = N.toMat i j) : M = N := Matrix.ext h

/-- Unital ring structure on `AntiDiagMatrix n R` inherited from `Matrix (Fin n) (Fin n) R`. -/
instance instRingAntiDiagMatrix {n : ℕ} {R : Type*} [Ring R] : Ring (AntiDiagMatrix n R) :=
  inferInstanceAs (Ring (Matrix (Fin n) (Fin n) R))

/-- Nontriviality of `AntiDiagMatrix n R` when $n \ne 0$ and $R$ is nontrivial. -/
instance instNontrivialAntiDiagMatrix {n : ℕ} {R : Type*} [NeZero n] [Nontrivial R] :
    Nontrivial (AntiDiagMatrix n R) := inferInstanceAs (Nontrivial (Matrix (Fin n) (Fin n) R))

/-- Anti-diagonal conjugate-transpose `StarRing` structure on `AntiDiagMatrix n R`. -/
instance instStarRingAntiDiagMatrix {n : ℕ} {R : Type*} [Ring R] [StarRing R] :
    StarRing (AntiDiagMatrix n R) where
  star M := AntiDiagMatrix.ofMat (Matrix.of fun i j : Fin n ↦ star (M.toMat j.rev i.rev))
  star_involutive M := by ext i j; simp
  star_mul M N := by
    ext i j; change star ((M.toMat * N.toMat) j.rev i.rev) = ((Matrix.of fun a b : Fin n ↦
      star (N.toMat b.rev a.rev)) * (Matrix.of fun a b : Fin n ↦ star (M.toMat b.rev a.rev))) i j
    simp only [Matrix.mul_apply, star_sum, star_mul, Matrix.of_apply]
    exact (Equiv.sum_comp Fin.revPerm fun k ↦ star (N.toMat k i.rev) * star (M.toMat j.rev k)).symm
  star_add M N := by ext i j; exact star_add (M.toMat j.rev i.rev) (N.toMat j.rev i.rev)

/-- Entrywise formula for `star` on `AntiDiagMatrix n R`. -/
@[simp, grind =] theorem AntiDiagMatrix.toMat_star {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    (M : AntiDiagMatrix n R) (i j : Fin n) : (star M).toMat i j = star (M.toMat j.rev i.rev) := rfl

/-- `star` on a single-entry matrix in `AntiDiagMatrix n R`. -/
@[simp, grind =] theorem AntiDiagMatrix.star_ofMat_single {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    (a b : Fin n) (r : R) : star (AntiDiagMatrix.ofMat (Matrix.single a b r)) =
      AntiDiagMatrix.ofMat (Matrix.single b.rev a.rev (star r)) := by
  ext i j; rw [AntiDiagMatrix.toMat_star]
  change star (Matrix.single a b r j.rev i.rev) = Matrix.single b.rev a.rev (star r) i j
  by_cases h : i = b.rev ∧ j = a.rev
  · rcases h with ⟨rfl, rfl⟩; simp only [Fin.rev_rev, Matrix.single_apply_same]
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨ha, hb⟩ ↦ h ⟨by rw [hb, Fin.rev_rev],
      by rw [ha, Fin.rev_rev]⟩, star_zero, Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hb, ha⟩ ↦
      h ⟨hb.symm, ha.symm⟩]

/-- `star` preserves scalar diagonal matrices in `AntiDiagMatrix n R`. -/
@[grind =] theorem AntiDiagMatrix.star_ofMat_scalar {n : ℕ} {R : Type*} [Ring R]
    [StarRing R] (r : R) : star (AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) r)) =
      AntiDiagMatrix.ofMat (Matrix.scalar (Fin n) (star r)) := by
  ext i j; rw [AntiDiagMatrix.toMat_star]; by_cases hij : i = j
  · subst hij; simp
  · have hrev : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_injective h).symm
    simp [Matrix.scalar_apply, hij, hrev]

end AntiDiagMatrices

end Papers.arxiv_2508_20842
