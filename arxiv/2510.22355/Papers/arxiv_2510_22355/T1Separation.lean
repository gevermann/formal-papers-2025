module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Abuhlail, A. Alfaraj, "Lower Separation
   Axioms for X-top Lattices", arXiv:2510.22355 (v1, 2025-10-25),
   https://arxiv.org/abs/2510.22355. Original paper copyright (c) 2025 J. Abuhlail, A. Alfaraj,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import PaperLib.Order.CompleteLattice.XTop
public import PaperLib.RingTheory.Artinian.PiRegular
public import PaperLib.Topology.Separation.QuarterSeparation
public import Mathlib.RingTheory.KrullDimension.Zero

import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.RingTheory.KrullDimension.PID

/-!
# $X$-Top Lattices with the $T_1$ Separation Axiom and Stone Spectral Spaces

This module formalizes the bounded distributive lattice semiring example and anti-$T_2$
single-point sharpness check from Section 1 together with the first half of Section 2 of
J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`,
under standard Lean axioms:

1. **Bounded distributive lattices as idempotent commutative semirings and anti-$T_2$ sharpness**:
   `DistribLatticeSemiring L` endowing any bounded distributive lattice `(L, ⊔, ⊥, ⊓, ⊤)` with a
   `CommSemiring` and `Semiring.IsIdempotent` structure (`Nontrivial` when `[Nontrivial L]`), and
   `irreducibleSpace_and_not_antiT2Space_punit` showing a one-point space is irreducible without
   being anti-$T_2$.
2. **Excluded points and special point subsets on `Order.XTop X`**:
   the excluded infimum `excludedInf`, excluded points `IsExcluded` and `excludedPoints`,
   identifications of closed points with maximal elements and kerneled points with minimal
   elements, and `regularOpenPoints ⊆ isolatedPoints ⊆ minElems`.
3. **Zero-dimensionality, $T_1$/$T_2$ separation, and Stone spectral spaces**:
   Krull dimension bridges (`ringKrullDim_eq_krullDim_xTop`), equivalence of $T_1$, $R_0$, and
   Krull dimension at most `0` (equal to `0` when nonempty), equivalence of $T_2$, $R_1$, and
   zero-dimensionality plus quasi-Hausdorffness, and the ten-way Stone--spectral--$\pi$-regular
   characterization of zero-dimensional spectral `Order.XTop X` spaces (constructing an explicit
   Boolean ring on `TopologicalSpace.Clopens (Order.XTop X)` in the same universe).

## Main declarations

- `Papers.«arxiv-2510.22355».DistribLatticeSemiring`,
  `Papers.«arxiv-2510.22355».DistribLatticeSemiring.instCommSemiring`,
  `Papers.«arxiv-2510.22355».DistribLatticeSemiring.instIsIdempotent`,
  `Papers.«arxiv-2510.22355».irreducibleSpace_and_not_antiT2Space_punit`.
- `Papers.«arxiv-2510.22355».excludedInf`, `Papers.«arxiv-2510.22355».IsExcluded`,
  `Papers.«arxiv-2510.22355».excludedPoints`, `Papers.«arxiv-2510.22355».closedPoints_eq_maxElems`,
  `Papers.«arxiv-2510.22355».kerneledPoints_eq_minElems`,
  `Papers.«arxiv-2510.22355».regularOpenPoints_subset_isolatedPoints_and_minElems`.
- `Papers.«arxiv-2510.22355».ringKrullDim_eq_krullDim_xTop`,
  `Papers.«arxiv-2510.22355».spectralSpace_of_finite`,
  `Papers.«arxiv-2510.22355».t1Space_tfae`, `Papers.«arxiv-2510.22355».t1Space_nonempty_tfae`,
  `Papers.«arxiv-2510.22355».t2Space_tfae`, `Papers.«arxiv-2510.22355».t2Space_nonempty_tfae`,
  `Papers.«arxiv-2510.22355».isStoneSpace_tfae`,
  `Papers.«arxiv-2510.22355».isStoneSpace_nonempty_tfae`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 1 &
  Section 2, lines 539--540, 622--628, 664--997):
  - Example 1.6(3) (lines 539--540): `DistribLatticeSemiring`,
    `DistribLatticeSemiring.instCommSemiring`, `DistribLatticeSemiring.instIsIdempotent`.
  - Remark 1.8 (`\label{anti-hyper}`, lines 622--628): `irreducibleSpace_and_not_antiT2Space_punit`
    (alongside `TopologicalSpace.antiT2Space_iff_nontrivial_and_irreducibleSpace`).
  - Section 2 opening Puntos (lines 664--680): `ringKrullDim_eq_krullDim_xTop`,
    `krullDim_xTop_primeSet_int`, `krullDim_xTop_maxElems_int`.
  - Definition 2.1 (lines 682--713): `excludedInf`, `IsExcluded`, `excludedPoints`.
  - Lemma 2.2 (`\label{kerneled}`, lines 717--749): `isClosed_singleton_iff_mem_maxElems`,
    `isClosed_singleton_iff_isMax`, `closedPoints_eq_maxElems`, `kerPoint_eq_setOf_le`,
    `isKerneledPoint_iff_mem_minElems`, `isKerneledPoint_iff_isMin`, `kerneledPoints_eq_minElems`,
    `isolatedPoints_subset_minElems`, `regularOpenPoints_subset_isolatedPoints_and_minElems`.
  - Proposition 2.7 (`\label{dim-0}`, lines 798--848): `spectralSpace_of_finite`, `t1Space_tfae`,
    `t1Space_nonempty_tfae`, `t2Space_tfae`, `t2Space_nonempty_tfae` (together with
    `Order.XTop.instT0Space` and `Order.XTop.maxElems_eq_maxElems_radicalElems`).
  - Proposition 2.13 (`\label{abs-flat}`, lines 938--997): `isStoneSpace_tfae`,
    `isStoneSpace_nonempty_tfae`.

## Formalization notes

- In `arXiv:2510.22355v1` (lines 623--628), Remark 1.8 (`\label{anti-hyper}`) defines a space
  $X$ to be anti-$T_2$ when $|X| \ge 2$ and no two distinct points admit disjoint open
  neighborhoods, then
  states unconditionally that $X$ is anti-$T_2$ if and only if $X$ is irreducible (hyperconnected).
  A one-point space (`PUnit`) is irreducible (`IrreducibleSpace PUnit`) yet fails $|X| \ge 2$
  (`irreducibleSpace_and_not_antiT2Space_punit`); the sharp unconditional equivalence includes
  `Nontrivial X` (`TopologicalSpace.antiT2Space_iff_nontrivial_and_irreducibleSpace`).
-/

public section

namespace Papers.arxiv_2510_22355

open Order Order.XTop Set Topology TopologicalSpace
open scoped symmDiff

universe u

/-! ### 1. Bounded Distributive Lattice Semiring and Anti-$T_2$ One-Point Counterexample -/

/-- Type wrapper equipping a bounded distributive lattice `(L, ⊔, ⊥, ⊓, ⊤)` with its canonical
idempotent commutative semiring structure (`+ = ⊔`, `0 = ⊥`, `* = ⊓`, `1 = ⊤`). -/
@[ext]
structure DistribLatticeSemiring (L : Type*) where
  /-- Underlying element of the lattice `L`. -/
  ofLattice ::
  /-- Projection to the underlying lattice `L`. -/
  toLattice : L

namespace DistribLatticeSemiring

section Instances

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

/-- Zero element `⊥` of `DistribLatticeSemiring L`. -/
instance instZero : Zero (DistribLatticeSemiring L) := ⟨⟨⊥⟩⟩

/-- One element `⊤` of `DistribLatticeSemiring L`. -/
instance instOne : One (DistribLatticeSemiring L) := ⟨⟨⊤⟩⟩

/-- Addition `⊔` on `DistribLatticeSemiring L`. -/
instance instAdd : Add (DistribLatticeSemiring L) := ⟨fun a b ↦ ⟨a.toLattice ⊔ b.toLattice⟩⟩

/-- Multiplication `⊓` on `DistribLatticeSemiring L`. -/
instance instMul : Mul (DistribLatticeSemiring L) := ⟨fun a b ↦ ⟨a.toLattice ⊓ b.toLattice⟩⟩

@[simp] theorem toLattice_zero : (0 : DistribLatticeSemiring L).toLattice = ⊥ := by rfl
@[simp] theorem toLattice_one : (1 : DistribLatticeSemiring L).toLattice = ⊤ := by rfl
omit [BoundedOrder L] in
@[simp] theorem toLattice_add (a b : DistribLatticeSemiring L) :
    (a + b).toLattice = a.toLattice ⊔ b.toLattice := by rfl
omit [BoundedOrder L] in
@[simp] theorem toLattice_mul (a b : DistribLatticeSemiring L) :
    (a * b).toLattice = a.toLattice ⊓ b.toLattice := by rfl

/-- Every bounded distributive lattice `(L, ⊔, ⊥, ⊓, ⊤)` forms a commutative semiring. -/
instance instCommSemiring : CommSemiring (DistribLatticeSemiring L) where
  add_assoc a b c := DistribLatticeSemiring.ext (sup_assoc a.toLattice b.toLattice c.toLattice)
  zero_add a := DistribLatticeSemiring.ext (bot_sup_eq a.toLattice)
  add_zero a := DistribLatticeSemiring.ext (sup_bot_eq a.toLattice)
  add_comm a b := DistribLatticeSemiring.ext (sup_comm a.toLattice b.toLattice)
  nsmul := nsmulRec
  left_distrib a b c :=
    DistribLatticeSemiring.ext (inf_sup_left a.toLattice b.toLattice c.toLattice)
  right_distrib a b c :=
    DistribLatticeSemiring.ext (inf_sup_right a.toLattice b.toLattice c.toLattice)
  zero_mul a := DistribLatticeSemiring.ext (bot_inf_eq a.toLattice)
  mul_zero a := DistribLatticeSemiring.ext (inf_bot_eq a.toLattice)
  mul_assoc a b c := DistribLatticeSemiring.ext (inf_assoc a.toLattice b.toLattice c.toLattice)
  one_mul a := DistribLatticeSemiring.ext (top_inf_eq a.toLattice)
  mul_one a := DistribLatticeSemiring.ext (inf_top_eq a.toLattice)
  mul_comm a b := DistribLatticeSemiring.ext (inf_comm a.toLattice b.toLattice)

/-- Every bounded distributive lattice semiring is both additively and multiplicatively
idempotent. -/
instance instIsIdempotent : Semiring.IsIdempotent (DistribLatticeSemiring L) where
  add_idem a := DistribLatticeSemiring.ext (sup_idem a.toLattice)
  mul_idem a := DistribLatticeSemiring.ext (inf_idem a.toLattice)

/-- If `L` is nontrivial, `DistribLatticeSemiring L` satisfies `1 ≠ 0` (`Nontrivial`). -/
instance instNontrivial [Nontrivial L] : Nontrivial (DistribLatticeSemiring L) where
  exists_pair_ne := ⟨0, 1, fun h ↦ bot_ne_top (congrArg toLattice h)⟩

end Instances

end DistribLatticeSemiring

/-- `PUnit` is an irreducible (hyperconnected) topological space (`IrreducibleSpace PUnit`), yet is
not anti-$T_2$ because `|PUnit| = 1 < 2`. -/
theorem irreducibleSpace_and_not_antiT2Space_punit :
    IrreducibleSpace PUnit ∧ ¬ AntiT2Space PUnit := by
  refine ⟨{ toPreirreducibleSpace := ⟨subsingleton_univ.isPreirreducible⟩
            toNonempty := inferInstance }, fun h ↦ ?_⟩
  obtain ⟨x, y, hne⟩ := (antiT2Space_iff_nontrivial_and_irreducibleSpace.mp h).1.exists_pair_ne
  exact hne (Subsingleton.elim x y)

/-! ### 2. Excluded Points and Special Point Subsets on `Order.XTop X` -/

section ExcludedPoints

variable {L : Type*} [CompleteLattice L]

/-- The excluded infimum $E(x) = \bigwedge (X \setminus \{x\})$ of a point `x : Order.XTop X`. -/
def excludedInf (X : Set L) (x : XTop X) : L := sInf (X \ {x.val})

/-- A point `x : Order.XTop X` is *excluded* if $E(x) = \bigwedge D(x)$, i.e., its excluded
infimum coincides with the vanishing infimum of its basic open complement. -/
def IsExcluded (X : Set L) (x : XTop X) : Prop :=
  excludedInf X x = vanishingInf X (basicOpen X x.val)

/-- The subset $\mathcal{E}(X)$ of excluded points of `Order.XTop X`. -/
def excludedPoints (X : Set L) : Set (XTop X) := {x | IsExcluded X x}

theorem excludedInf_def (X : Set L) (x : XTop X) : excludedInf X x = sInf (X \ {x.val}) := by rfl

theorem isExcluded_def (X : Set L) (x : XTop X) :
    IsExcluded X x = (excludedInf X x = vanishingInf X (basicOpen X x.val)) := by rfl

@[simp, grind =] theorem isExcluded_iff {X : Set L} {x : XTop X} :
    IsExcluded X x ↔ excludedInf X x = vanishingInf X (basicOpen X x.val) := by rfl

theorem excludedPoints_def (X : Set L) : excludedPoints X = {x | IsExcluded X x} := by rfl

@[simp, grind =] theorem mem_excludedPoints_iff {X : Set L} {x : XTop X} :
    x ∈ excludedPoints X ↔ IsExcluded X x := by rfl

/-- For every `x : Order.XTop X`, `excludedInf X x` is bounded above by the vanishing infimum of
`basicOpen X x.val`. -/
theorem excludedInf_le_vanishingInf_basicOpen {X : Set L} (x : XTop X) :
    excludedInf X x ≤ vanishingInf X (basicOpen X x.val) := by
  rw [excludedInf_def, vanishingInf_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.mem, fun hEq ↦ mem_basicOpen_iff.mp hy hEq.symm.le⟩

/-- Every maximal element of `X` defines an excluded point of `Order.XTop X`. -/
theorem isExcluded_of_mem_maxElems {X : Set L} {x : XTop X} (hx : x.val ∈ maxElems X) :
    IsExcluded X x := by
  rw [isExcluded_iff]
  refine le_antisymm (excludedInf_le_vanishingInf_basicOpen x) ?_
  rw [excludedInf_def, vanishingInf_def]
  refine sInf_le_sInf fun y hy ↦ ⟨⟨y, hy.1⟩, ?_, rfl⟩
  rw [mem_basicOpen_iff]
  exact fun hxy ↦ hy.2 (hx.2 y hy.1 hxy)

end ExcludedPoints

section SpecialPoints

variable {L : Type*} [CompleteLattice L] {X : Set L} [IsXTop L X]

/-- In `Order.XTop X`, a singleton `{x}` is closed if and only if `x.val ∈ Order.maxElems X`. -/
theorem isClosed_singleton_iff_mem_maxElems {x : XTop X} :
    IsClosed ({x} : Set (XTop X)) ↔ x.val ∈ maxElems X := by
  rw [← closure_eq_iff_isClosed, closure_singleton_eq_variety, mem_maxElems_iff]
  refine ⟨fun h ↦ ⟨x.mem, fun y hyX hxy ↦ ?_⟩, fun ⟨_, hmax⟩ ↦ Subset.antisymm (fun y hy ↦ ?_) ?_⟩
  · have hy : (⟨y, hyX⟩ : XTop X) ∈ ({x} : Set (XTop X)) :=
      h ▸ (mem_variety_iff.mpr hxy)
    exact congrArg XTop.val (Set.mem_singleton_iff.mp hy)
  · exact Set.mem_singleton_iff.mpr (XTop.ext (hmax y.val y.mem (mem_variety_iff.mp hy)))
  · exact Set.singleton_subset_iff.mpr (mem_variety_iff.mpr le_rfl)

/-- In `Order.XTop X`, a singleton `{x}` is closed if and only if `x` is order-maximal (`IsMax`). -/
theorem isClosed_singleton_iff_isMax {x : XTop X} :
    IsClosed ({x} : Set (XTop X)) ↔ IsMax x := by
  rw [isClosed_singleton_iff_mem_maxElems, isMax_iff_val_mem_maxElems]

variable (X) in
/-- In an `X`-top lattice, `TopologicalSpace.closedPoints (Order.XTop X)` coincides with the points
coming from `Order.maxElems X`. -/
theorem closedPoints_eq_maxElems :
    closedPoints (XTop X) = {x : XTop X | x.val ∈ maxElems X} := by
  ext x; rw [mem_closedPoints_iff, Set.mem_ofPred_eq, isClosed_singleton_iff_mem_maxElems]

variable (X) in
/-- In an `X`-top lattice, `TopologicalSpace.closedPoints (Order.XTop X)` equals `{x | IsMax x}`. -/
theorem closedPoints_eq_setOf_isMax :
    closedPoints (XTop X) = {x : XTop X | IsMax x} := by
  ext x; rw [mem_closedPoints_iff, Set.mem_ofPred_eq, isClosed_singleton_iff_isMax]

/-- In `Order.XTop X`, the open kernel `TopologicalSpace.kerPoint x` equals the principal lower set
`{z : Order.XTop X | z ≤ x}`. -/
theorem kerPoint_eq_setOf_le (x : XTop X) :
    kerPoint x = {z : XTop X | z ≤ x} := by
  ext z; rw [mem_kerPoint_iff_specializes, Set.mem_ofPred_eq, specializes_iff_le]

/-- A point `x : Order.XTop X` is kerneled if and only if `x.val ∈ Order.minElems X`. -/
theorem isKerneledPoint_iff_mem_minElems {x : XTop X} :
    IsKerneledPoint x ↔ x.val ∈ minElems X := by
  rw [isKerneledPoint_iff_forall_specializes, ← isMin_iff_val_mem_minElems]
  refine ⟨fun h y hyx ↦ (h y ((specializes_iff_le y x).mpr hyx)).ge, fun h y hyx ↦ ?_⟩
  have hle := (specializes_iff_le y x).mp hyx
  exact le_antisymm hle (h hle)

/-- A point `x : Order.XTop X` is kerneled if and only if `x` is order-minimal (`IsMin`). -/
theorem isKerneledPoint_iff_isMin {x : XTop X} :
    IsKerneledPoint x ↔ IsMin x := by
  rw [isKerneledPoint_iff_mem_minElems, isMin_iff_val_mem_minElems]

variable (X) in
/-- In an `X`-top lattice, `TopologicalSpace.kerneledPoints (Order.XTop X)` coincides with the
points coming from `Order.minElems X`. -/
theorem kerneledPoints_eq_minElems :
    kerneledPoints (XTop X) = {x : XTop X | x.val ∈ minElems X} := by
  ext x; rw [mem_kerneledPoints_iff, Set.mem_ofPred_eq, isKerneledPoint_iff_mem_minElems]

variable (X) in
/-- In an `X`-top lattice, `TopologicalSpace.kerneledPoints (Order.XTop X)` equals
`{x | IsMin x}`. -/
theorem kerneledPoints_eq_setOf_isMin :
    kerneledPoints (XTop X) = {x : XTop X | IsMin x} := by
  ext x; rw [mem_kerneledPoints_iff, Set.mem_ofPred_eq, isKerneledPoint_iff_isMin]

variable (X) in
/-- Every isolated point of `Order.XTop X` belongs to `Order.minElems X`. -/
theorem isolatedPoints_subset_minElems :
    isolatedPoints (XTop X) ⊆ {x : XTop X | x.val ∈ minElems X} := by
  rw [← kerneledPoints_eq_minElems]
  exact isolatedPoints_subset_kerneledPoints

variable (X) in
/-- In `Order.XTop X`, regular-open points are isolated and isolated points are minimal. -/
theorem regularOpenPoints_subset_isolatedPoints_and_minElems :
    regularOpenPoints (XTop X) ⊆ isolatedPoints (XTop X) ∧
      isolatedPoints (XTop X) ⊆ {x : XTop X | x.val ∈ minElems X} :=
  ⟨regularOpenPoints_subset_isolatedPoints, isolatedPoints_subset_minElems X⟩

end SpecialPoints

/-! ### 3. Zero-Dimensionality, $T_1$/$T_2$ Separation, and Stone Spectral Spaces -/

/-- If `X` carries `Order.IsXTop`, `Order.maxElems X` inherits `Order.IsXTop`. -/
scoped instance isXTop_maxElems {L : Type*} [CompleteLattice L] (X : Set L) [IsXTop L X] :
    IsXTop L (maxElems X) :=
  IsXTop.of_subset (maxElems_subset X)

/-- If `X` carries `Order.IsXTop`, `Order.minElems X` inherits `Order.IsXTop`. -/
scoped instance isXTop_minElems {L : Type*} [CompleteLattice L] (X : Set L) [IsXTop L X] :
    IsXTop L (minElems X) :=
  IsXTop.of_subset (minElems_subset X)

/-- Over any commutative semiring `R`, `ringKrullDim R` coincides with the order Krull dimension of
`Order.XTop (Ideal.primeSet R)`. -/
theorem ringKrullDim_eq_krullDim_xTop (R : Type*) [CommSemiring R] :
    ringKrullDim R = Order.krullDim (XTop (Ideal.primeSet R)) :=
  Order.krullDim_eq_of_orderIso (PrimeSpectrum.orderIsoXTop R)

/-- For `R = ℤ`, the Krull dimension of `Order.XTop (Ideal.primeSet ℤ)` equals `1`. -/
theorem krullDim_xTop_primeSet_int :
    Order.krullDim (XTop (Ideal.primeSet ℤ)) = 1 := by
  rw [← ringKrullDim_eq_krullDim_xTop ℤ]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField

/-- For `R = ℤ`, the Krull dimension of `Order.XTop (Order.maxElems (Ideal.primeSet ℤ))` equals
`0`. -/
theorem krullDim_xTop_maxElems_int :
    Order.krullDim (XTop (maxElems (Ideal.primeSet ℤ))) = 0 := by
  have : Nonempty (XTop (maxElems (Ideal.primeSet ℤ))) :=
    ⟨⟨Ideal.span {(2 : ℤ)}, Order.span_two_mem_maxElems_primeSet_int⟩⟩
  refine le_antisymm ?_ Order.krullDim_nonneg
  rw [Order.krullDim_nonpos_iff_forall_isMax]
  intro x y hxy
  rw [XTop.le_iff] at hxy ⊢
  exact (x.mem.2 y.val y.mem.1 hxy).le

section DimZeroAndStone

variable {L : Type u} [CompleteLattice L]

/-- Every finite `X`-top lattice `Order.XTop X` is a spectral space. -/
theorem spectralSpace_of_finite {X : Set L} [IsXTop L X] (hX : X.Finite) :
    SpectralSpace (XTop X) := by
  have : Finite X := hX
  have : Finite (XTop X) := (orderIsoSubtype X).toEquiv.finite_iff.mpr this
  exact Finite.spectralSpace

/-- `Order.krullDim (Order.XTop X) ≤ 0` holds if and only if `X = Order.maxElems X`. -/
theorem krullDim_nonpos_iff_eq_maxElems {X : Set L} :
    Order.krullDim (XTop X) ≤ 0 ↔ X = maxElems X := by
  rw [Order.krullDim_nonpos_iff_forall_isMax]
  exact ⟨fun h ↦ Subset.antisymm (fun x hx ↦ isMax_iff_val_mem_maxElems.mp (h ⟨x, hx⟩))
    (maxElems_subset X), fun h x ↦ isMax_iff_val_mem_maxElems.mpr (h ▸ x.mem)⟩

/-- `Order.krullDim (Order.XTop X) ≤ 0` holds if and only if `Order.minElems X = X`. -/
theorem krullDim_nonpos_iff_minElems_eq {X : Set L} :
    Order.krullDim (XTop X) ≤ 0 ↔ minElems X = X := by
  rw [Order.krullDim_nonpos_iff_forall_isMin]
  exact ⟨fun h ↦ Subset.antisymm (minElems_subset X)
    (fun x hx ↦ isMin_iff_val_mem_minElems.mp (h ⟨x, hx⟩)),
    fun h x ↦ isMin_iff_val_mem_minElems.mpr (h.symm ▸ x.mem)⟩

/-- `Order.XTop X` is a $T_1$-space if and only if `Order.krullDim (Order.XTop X) ≤ 0`. -/
theorem t1Space_iff_krullDim_nonpos (X : Set L) [IsXTop L X] :
    T1Space (XTop X) ↔ Order.krullDim (XTop X) ≤ 0 := by
  rw [Order.krullDim_nonpos_iff_forall_isMax]
  exact ⟨fun h x ↦ isClosed_singleton_iff_isMax.mp (@isClosed_singleton _ _ h x),
    fun h ↦ ⟨fun x ↦ isClosed_singleton_iff_isMax.mpr (h x)⟩⟩

/-- Three-way characterization of $T_1$ separation on `Order.XTop X` via $R_0$ separation and
`Order.krullDim (Order.XTop X) ≤ 0`. -/
theorem t1Space_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [T1Space (XTop X), R0Space (XTop X), Order.krullDim (XTop X) ≤ 0] := by
  tfae_have 1 ↔ 2 := by
    rw [t1Space_iff_t0Space_and_r0Space]
    exact and_iff_right inferInstance
  tfae_have 1 ↔ 3 := t1Space_iff_krullDim_nonpos X
  tfae_finish

/-- On a nonempty `Order.XTop X` space, $T_1$, $R_0$, and `Order.krullDim (Order.XTop X) = 0` are
equivalent. -/
theorem t1Space_nonempty_tfae (X : Set L) [IsXTop L X] [Nonempty (XTop X)] :
    List.TFAE [T1Space (XTop X), R0Space (XTop X), Order.krullDim (XTop X) = 0] := by
  tfae_have 1 ↔ 2 := (t1Space_tfae X).out 1 2
  tfae_have 1 ↔ 3 := (t1Space_iff_krullDim_nonpos X).trans
    ⟨fun h ↦ le_antisymm h Order.krullDim_nonneg, fun h ↦ h.le⟩
  tfae_finish

/-- Three-way characterization of Hausdorff ($T_2$) separation on `Order.XTop X` via $R_1$
separation and `Order.krullDim (Order.XTop X) ≤ 0 ∧ QuasiHausdorffSpace (Order.XTop X)`. -/
theorem t2Space_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [T2Space (XTop X), R1Space (XTop X),
      Order.krullDim (XTop X) ≤ 0 ∧ QuasiHausdorffSpace (XTop X)] := by
  tfae_have 1 ↔ 2 := ⟨fun h ↦ @T2Space.r1Space _ _ h, fun _ ↦ inferInstance⟩
  tfae_have 1 ↔ 3 := by
    rw [t2Space_iff_t1Space_and_quasiHausdorffSpace, t1Space_iff_krullDim_nonpos]
  tfae_finish

/-- On a nonempty `Order.XTop X` space, $T_2$, $R_1$, and
`Order.krullDim (Order.XTop X) = 0 ∧ QuasiHausdorffSpace (Order.XTop X)` are equivalent. -/
theorem t2Space_nonempty_tfae (X : Set L) [IsXTop L X] [Nonempty (XTop X)] :
    List.TFAE [T2Space (XTop X), R1Space (XTop X),
      Order.krullDim (XTop X) = 0 ∧ QuasiHausdorffSpace (XTop X)] := by
  tfae_have 1 ↔ 2 := (t2Space_tfae X).out 1 2
  tfae_have 1 ↔ 3 := by
    rw [t2Space_iff_t1Space_and_quasiHausdorffSpace, (t1Space_nonempty_tfae X).out 1 3 rfl rfl]
  tfae_finish

end DimZeroAndStone

section StoneDualityBridge

private def clopenPointPrime {Y : Type u} [TopologicalSpace Y] (y : Y) :
    PrimeSpectrum (AsBoolRing (TopologicalSpace.Clopens Y)) where
  asIdeal :=
    { carrier := {r | y ∉ ((ofBoolRing r : TopologicalSpace.Clopens Y) : Set Y)}
      zero_mem' := fun h ↦ h
      add_mem' := fun {a b} ha hb hmem ↦ by
        rcases hmem with ⟨hya, _⟩ | ⟨hyb, _⟩
        · exact ha hya
        · exact hb hyb
      smul_mem' := fun _ {_} ha hmem ↦ ha hmem.2 }
  isPrime := ⟨fun htop ↦ by
    have h1 : y ∉ (Set.univ : Set Y) := (Ideal.eq_top_iff_one _).mp htop
    exact h1 (Set.mem_univ y), fun {a b} hab ↦ by
    by_contra! hboth
    exact hab ⟨not_not.mp hboth.1, not_not.mp hboth.2⟩⟩

private lemma booleanRing_krullDimLE_zero (R : Type*) [BooleanRing R] : Ring.KrullDimLE 0 R :=
  (CommRing.krullDimLE_zero_iff_isPiRegular R).mpr
    (Semiring.isPiRegular_iff.mpr fun a ↦ ⟨1, 1, le_rfl, by simpa using BooleanRing.mul_self a⟩)

private noncomputable def stoneSpaceHomeomorphPrimeSpectrum (Y : Type u) [TopologicalSpace Y]
    [IsStoneSpace Y] :
    Y ≃ₜ PrimeSpectrum (AsBoolRing (TopologicalSpace.Clopens Y)) := by
  let R := AsBoolRing (TopologicalSpace.Clopens Y)
  have : Ring.KrullDimLE 0 R := booleanRing_krullDimLE_zero R
  have hleR : Order.krullDim (XTop (Ideal.primeSet R)) ≤ 0 := by
    rw [← ringKrullDim_eq_krullDim_xTop R]
    exact Ring.krullDimLE_iff.mp inferInstance
  have : T1Space (XTop (Ideal.primeSet R)) :=
    (t1Space_iff_krullDim_nonpos (Ideal.primeSet R)).mpr hleR
  have : T1Space (PrimeSpectrum R) := (PrimeSpectrum.homeomorphXTop R).symm.t1Space
  have : T2Space (PrimeSpectrum R) := SpectralSpace.t2Space_of_t1Space
  have hzd := ZeroDimensionalSpace.separation_tfae Y
  have : T2Space Y := (hzd.out 4 6 rfl rfl).mp inferInstance
  have : TotallySeparatedSpace Y := (hzd.out 4 1 rfl rfl).mp inferInstance
  have hcont : Continuous (clopenPointPrime (Y := Y)) := by
    refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr ?_
    rintro _ ⟨r, rfl⟩
    have hpre : clopenPointPrime (Y := Y) ⁻¹' PrimeSpectrum.basicOpen r =
        ((ofBoolRing r : TopologicalSpace.Clopens Y) : Set Y) := by
      ext y
      change ¬ (y ∉ ((ofBoolRing r : TopologicalSpace.Clopens Y) : Set Y)) ↔
        y ∈ ((ofBoolRing r : TopologicalSpace.Clopens Y) : Set Y)
      exact not_not
    rw [hpre]
    exact (ofBoolRing r : TopologicalSpace.Clopens Y).isClopen.isOpen
  have hinj : Function.Injective (clopenPointPrime (Y := Y)) := by
    intro y₁ y₂ hEq
    by_contra hne
    obtain ⟨U, hUcl, hy₁U, hy₂U⟩ := exists_isClopen_of_totally_separated hne
    let r : R := toBoolRing ⟨U, hUcl⟩
    have hnot : r ∉ (clopenPointPrime y₁).asIdeal := fun h ↦ h hy₁U
    have hmem : r ∈ (clopenPointPrime y₂).asIdeal := show y₂ ∉ U from hy₂U
    exact hnot (hEq ▸ hmem)
  have hsurj : Function.Surjective (clopenPointPrime (Y := Y)) := by
    intro P
    let ι := {r : R // r ∉ P.asIdeal}
    have : Nonempty ι := ⟨⟨1, P.isPrime.one_notMem⟩⟩
    have hdir : Directed (· ≥ ·)
        (fun v : ι ↦ ((ofBoolRing v.1 : TopologicalSpace.Clopens Y) : Set Y)) := by
      rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
      exact ⟨⟨r₁ * r₂, P.isPrime.mul_notMem hr₁ hr₂⟩, Set.inter_subset_left,
        Set.inter_subset_right⟩
    have hne : ∀ v : ι, ((ofBoolRing v.1 : TopologicalSpace.Clopens Y) : Set Y).Nonempty := by
      rintro ⟨r, hr⟩
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      have hr0 : r = 0 := ofBoolRing.injective (TopologicalSpace.Clopens.ext hemp)
      exact hr (hr0 ▸ P.asIdeal.zero_mem)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun v : ι ↦ ((ofBoolRing v.1 : TopologicalSpace.Clopens Y) : Set Y)) hdir hne
      (fun v ↦ (ofBoolRing v.1 : TopologicalSpace.Clopens Y).isClopen.isClosed.isCompact)
      (fun v ↦ (ofBoolRing v.1 : TopologicalSpace.Clopens Y).isClopen.isClosed)
    refine ⟨y, PrimeSpectrum.ext ?_⟩
    have hle : (clopenPointPrime y).asIdeal ≤ P.asIdeal := fun r hr ↦ by
      by_contra hrP
      exact hr (Set.mem_iInter.mp hy ⟨r, hrP⟩)
    exact (clopenPointPrime y).isPrime.isMaximal'.eq_of_le P.isPrime.ne_top hle
  let e : Y ≃ PrimeSpectrum R := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  exact
    { toEquiv := e
      continuous_toFun := hcont
      continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e) hcont }

variable {L : Type u} [CompleteLattice L]

/-- **Ten-way characterization of Stone `Order.XTop X` spaces**: for any complete lattice `L` in
universe `u` and `X`-top subset `X : Set L`, Stone structure, spectral zero-dimensional / separation
conditions, and homeomorphism to `PrimeSpectrum R` of a zero-dimensional / reduced-VNR /
$\pi$-regular commutative (semi)ring `R : Type u` are all equivalent. -/
theorem isStoneSpace_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [IsStoneSpace (XTop X),
      SpectralSpace (XTop X) ∧ ZeroDimensionalSpace (XTop X),
      SpectralSpace (XTop X) ∧ TotallySeparatedSpace (XTop X),
      SpectralSpace (XTop X) ∧ T2Space (XTop X),
      SpectralSpace (XTop X) ∧ ∀ K : Set (XTop X), IsCompact K → IsClosed K,
      SpectralSpace (XTop X) ∧ T1Space (XTop X),
      SpectralSpace (XTop X) ∧ Order.krullDim (XTop X) ≤ 0,
      ∃ (R : Type u) (_ : CommSemiring R),
        Ring.KrullDimLE 0 R ∧ Nonempty (XTop X ≃ₜ PrimeSpectrum R),
      ∃ (R : Type u) (_ : CommRing R),
        Ring.IsVonNeumannRegular (R ⧸ nilradical R) ∧ Nonempty (XTop X ≃ₜ PrimeSpectrum R),
      ∃ (R : Type u) (_ : CommRing R),
        Semiring.IsPiRegular R ∧ Nonempty (XTop X ≃ₜ PrimeSpectrum R)] := by
  have hbase := isStoneSpace_spectral_tfae (XTop X)
  tfae_have 1 ↔ 2 := hbase.out 1 2
  tfae_have 2 ↔ 3 := hbase.out 2 3
  tfae_have 3 ↔ 4 := hbase.out 3 4
  tfae_have 4 ↔ 5 := hbase.out 4 5
  tfae_have 5 ↔ 6 := hbase.out 5 6
  tfae_have 6 ↔ 7 := and_congr_right' (t1Space_iff_krullDim_nonpos X)
  tfae_have 1 → 9 := fun h1 ↦ by
    have : IsStoneSpace (XTop X) := h1
    let R := AsBoolRing (TopologicalSpace.Clopens (XTop X))
    refine ⟨R, inferInstance, ?_, ⟨stoneSpaceHomeomorphPrimeSpectrum (XTop X)⟩⟩
    exact (CommRing.krullDimLE_zero_iff_isVonNeumannRegular_quotient_nilradical R).mp
      (booleanRing_krullDimLE_zero R)
  tfae_have 9 → 10 := fun ⟨R, hR, hvnr, he⟩ ↦
    ⟨R, hR, (@CommRing.isPiRegular_iff_isVonNeumannRegular_quotient_nilradical R hR).mpr hvnr, he⟩
  tfae_have 10 → 8 := fun ⟨R, hR, hpi, he⟩ ↦
    ⟨R, @CommRing.toCommSemiring R hR,
      (@CommRing.krullDimLE_zero_iff_isPiRegular R hR).mpr hpi, he⟩
  tfae_have 8 → 6 := by
    rintro ⟨R, hR, hdim, ⟨e⟩⟩
    let _ : CommSemiring R := hR
    have : CompactSpace (XTop X) := e.symm.compactSpace
    have hsp : SpectralSpace (XTop X) := e.isOpenEmbedding.spectralSpace
    have hle : Order.krullDim (XTop (Ideal.primeSet R)) ≤ 0 := by
      rw [← ringKrullDim_eq_krullDim_xTop R]
      exact Ring.krullDimLE_iff.mp hdim
    have : T1Space (XTop (Ideal.primeSet R)) :=
      (t1Space_iff_krullDim_nonpos (Ideal.primeSet R)).mpr hle
    have : T1Space (PrimeSpectrum R) := (PrimeSpectrum.homeomorphXTop R).symm.t1Space
    exact ⟨hsp, e.symm.t1Space⟩
  tfae_finish

/-- Nonempty specialization of `isStoneSpace_tfae`, with exact equalities
`Order.krullDim (Order.XTop X) = 0`, `ringKrullDim R = 0`, and `[Nontrivial R]`. -/
theorem isStoneSpace_nonempty_tfae (X : Set L) [IsXTop L X] [Nonempty (XTop X)] :
    List.TFAE [IsStoneSpace (XTop X),
      SpectralSpace (XTop X) ∧ ZeroDimensionalSpace (XTop X),
      SpectralSpace (XTop X) ∧ TotallySeparatedSpace (XTop X),
      SpectralSpace (XTop X) ∧ T2Space (XTop X),
      SpectralSpace (XTop X) ∧ ∀ K : Set (XTop X), IsCompact K → IsClosed K,
      SpectralSpace (XTop X) ∧ T1Space (XTop X),
      SpectralSpace (XTop X) ∧ Order.krullDim (XTop X) = 0,
      ∃ (R : Type u) (_ : CommSemiring R) (_ : Nontrivial R),
        ringKrullDim R = 0 ∧ Nonempty (XTop X ≃ₜ PrimeSpectrum R),
      ∃ (R : Type u) (_ : CommRing R) (_ : Nontrivial R),
        Ring.IsVonNeumannRegular (R ⧸ nilradical R) ∧ Nonempty (XTop X ≃ₜ PrimeSpectrum R),
      ∃ (R : Type u) (_ : CommRing R) (_ : Nontrivial R),
        Semiring.IsPiRegular R ∧ Nonempty (XTop X ≃ₜ PrimeSpectrum R)] := by
  have hmain := isStoneSpace_tfae X
  tfae_have 1 ↔ 2 := hmain.out 1 2
  tfae_have 2 ↔ 3 := hmain.out 2 3
  tfae_have 3 ↔ 4 := hmain.out 3 4
  tfae_have 4 ↔ 5 := hmain.out 4 5
  tfae_have 5 ↔ 6 := hmain.out 5 6
  tfae_have 6 ↔ 7 := and_congr_right' ((t1Space_nonempty_tfae X).out 1 3 rfl rfl)
  tfae_have 1 → 9 := fun h1 ↦ by
    obtain ⟨R, hR, hvnr, ⟨e⟩⟩ := (hmain.out 1 9 rfl rfl).mp h1
    let _ : CommRing R := hR
    have : Nonempty (PrimeSpectrum R) := Nonempty.map e inferInstance
    exact ⟨R, hR, PrimeSpectrum.nonempty_iff_nontrivial.mp this, hvnr, ⟨e⟩⟩
  tfae_have 9 → 10 := fun ⟨R, hR, hnt, hvnr, he⟩ ↦
    ⟨R, hR, hnt,
      (@CommRing.isPiRegular_iff_isVonNeumannRegular_quotient_nilradical R hR).mpr hvnr, he⟩
  tfae_have 10 → 8 := fun ⟨R, hR, hnt, hpi, he⟩ ↦ by
    let _ : CommRing R := hR
    have : Nontrivial R := hnt
    have hle : Ring.KrullDimLE 0 R := (CommRing.krullDimLE_zero_iff_isPiRegular R).mpr hpi
    exact ⟨R, inferInstance, hnt, ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hle, he⟩
  tfae_have 8 → 6 := by
    rintro ⟨R, hR, hnt, hdim0, he⟩
    let _ : CommSemiring R := hR
    have : Nontrivial R := hnt
    exact (hmain.out 8 6 rfl rfl).mp
      ⟨R, hR, ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim0, he⟩
  tfae_finish

end StoneDualityBridge

end Papers.arxiv_2510_22355
