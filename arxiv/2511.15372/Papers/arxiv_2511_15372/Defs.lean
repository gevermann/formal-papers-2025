module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Peter Sziklai, Zsuzsa
   Weiner, "A note on short minimal codes from subgeometries", arXiv:2511.15372,
   https://arxiv.org/abs/2511.15372v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.InformationTheory.Coding.MinimalCode
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import PaperLib.LinearAlgebra.Projectivization.Subspace

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Core Definitions for Short Minimal Codes from Subgeometries (`arXiv:2511.15372`)

This module defines the paper-specific algebraic and projective objects studied in Sam Adriaensen,
Peter Sziklai, and Zsuzsa Weiner, *"A note on short minimal codes from subgeometries"*
(`arXiv:2511.15372`):

1. **Product of intermediate subfields (`subfieldProduct`)**: inside a finite field extension
   `L / F` with `[L : F] = k * (k - 1)`, the subset
   $R = \mathbb{F}_{q^{k-1}} \cdot \mathbb{F}_{q^k} =
   \{x y \mid x \in \mathbb{F}_{q^{k-1}},\, y \in \mathbb{F}_{q^k}\}$
   and its nonzero multiplicative subgroup `subfieldProductUnits` ($R^* = R \setminus \{0\}$).
2. **`R`-independence (`IsSubfieldProductIndependent`)**: a family $\alpha_1, \dots, \alpha_m \in L$
   is $R$-independent if $\sum_{i=1}^m \rho_i \alpha_i = 0$ with all $\rho_i \in R$ implies
   $\rho_1 = \dots = \rho_m = 0$.
3. **Subgeometry union (`cosetSubgeometryUnion`)**: for $\alpha_1, \dots, \alpha_m \in L$, the union
   of the projective point sets in $\mathbb{P}_{\mathbb{F}_{q^{k-1}}}(L)$ spanned over
   $\mathbb{F}_{q^{k-1}}$ by elements of $\alpha_i R^*$.
4. **The projective point set $B(k, q)$ (`bSet`)**: the set of projective points in
   $\mathbb{P}_L(\mathrm{Fin}\,(k - 1) \to L)$ admitting a nonzero coordinate vector in $R^{k-1}$.
5. **Coordinate support weight (`pointWeight`) and secant lines (`IsSecantLine`)**: the number of
   nonzero coordinates of any homogeneous representative of a projective point in
   $\mathbb{P}_K(\mathrm{Fin}\,d \to K)$, and projective lines meeting a point set $B$ in strictly
   more than one point.

## Main declarations

* `Papers.arxiv_2511_15372.subfieldProduct`,
  `Papers.arxiv_2511_15372.subfieldProductUnits`,
  `Papers.arxiv_2511_15372.IsSubfieldProductIndependent`,
  `Papers.arxiv_2511_15372.cosetSubgeometryPointSet`,
  `Papers.arxiv_2511_15372.cosetSubgeometryUnion`,
  `Papers.arxiv_2511_15372.bSet`,
  `Papers.arxiv_2511_15372.pointWeight`,
  `Papers.arxiv_2511_15372.IsSecantLine`.

## Source correspondence

* `main.tex` (`arXiv:2511.15372`):
  * Definition (lines 142–145): `Projectivization.IsBlockingSet` and
    `Projectivization.IsStrongBlockingSet` (reused from `PaperLib`).
  * Result (lines 160–162):
    `Matrix.generatedBy_isMinimalCode_iff_projective_isStrongBlockingSet_cols` (reused from
    `PaperLib.InformationTheory.Coding.MinimalCode`).
  * Definition (lines 177–181): `Projectivization.IsSubgeometry` (reused from
    `PaperLib.LinearAlgebra.LinearSet.Basic`).
  * Equations (219–227): `subfieldProduct`, `subfieldProductUnits`, `cosetSubgeometryPointSet`,
    `cosetSubgeometryUnion`.
  * Definition (lines 229–231): `IsSubfieldProductIndependent`.
  * Definition (lines 270–272): `bSet`.
  * Definition (lines 295–296): `pointWeight`.
  * Definition (lines 315–318): `Projectivization.IsTangentLineTo` (reused from
    `PaperLib.LinearAlgebra.LinearSet.BlockingSet`) and `IsSecantLine`.

## Formalization Notes

None.
-/

@[expose] public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_15372

/-! ### 1. Subfield Product `R = F_{q^{k-1}} · F_{q^k}` and `R`-Independence -/

section SubfieldProduct

variable (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]

/-- The intermediate subfield of degree `k - 1` over `F` inside `L` (`F_{q^{k-1}}`), constructed as
`IntermediateField.frobeniusPow F L (k - 1)`. -/
noncomputable def subfieldLeft (k : ℕ) : IntermediateField F L :=
  IntermediateField.frobeniusPow F L (k - 1)

/-- Definitional unfolding of `subfieldLeft`. -/
theorem subfieldLeft_def (k : ℕ) :
    subfieldLeft F L k = IntermediateField.frobeniusPow F L (k - 1) := rfl

/-- The intermediate subfield of degree `k` over `F` inside `L` (`F_{q^k}`), constructed as
`IntermediateField.frobeniusPow F L k`. -/
noncomputable def subfieldRight (k : ℕ) : IntermediateField F L :=
  IntermediateField.frobeniusPow F L k

/-- Definitional unfolding of `subfieldRight`. -/
theorem subfieldRight_def (k : ℕ) :
    subfieldRight F L k = IntermediateField.frobeniusPow F L k := rfl

/-- The product set $R = \mathbb{F}_{q^{k-1}} \cdot \mathbb{F}_{q^k} \subseteq L$ of products
$x y$ with $x \in \mathbb{F}_{q^{k-1}}$ and $y \in \mathbb{F}_{q^k}$. -/
def subfieldProduct (k : ℕ) : Set L :=
  {z : L | ∃ x ∈ subfieldLeft F L k, ∃ y ∈ subfieldRight F L k, x * y = z}

/-- Definitional unfolding of `subfieldProduct`. -/
theorem subfieldProduct_def (k : ℕ) :
    subfieldProduct F L k =
      {z : L | ∃ x ∈ subfieldLeft F L k, ∃ y ∈ subfieldRight F L k, x * y = z} := rfl

/-- Membership criterion for `subfieldProduct`. -/
@[grind =]
theorem mem_subfieldProduct_iff {k : ℕ} {z : L} :
    z ∈ subfieldProduct F L k ↔
      ∃ x ∈ subfieldLeft F L k, ∃ y ∈ subfieldRight F L k, x * y = z := Iff.rfl

/-- `0` lies in `subfieldProduct F L k`. -/
@[simp]
theorem zero_mem_subfieldProduct (k : ℕ) : (0 : L) ∈ subfieldProduct F L k :=
  ⟨0, (subfieldLeft F L k).zero_mem, 0, (subfieldRight F L k).zero_mem, zero_mul 0⟩

/-- `1` lies in `subfieldProduct F L k`. -/
@[simp]
theorem one_mem_subfieldProduct (k : ℕ) : (1 : L) ∈ subfieldProduct F L k :=
  ⟨1, (subfieldLeft F L k).one_mem, 1, (subfieldRight F L k).one_mem, one_mul 1⟩

/-- Every element of `subfieldLeft F L k` lies in `subfieldProduct F L k`. -/
theorem mem_subfieldProduct_of_mem_left {k : ℕ} {x : L} (hx : x ∈ subfieldLeft F L k) :
    x ∈ subfieldProduct F L k :=
  ⟨x, hx, 1, (subfieldRight F L k).one_mem, mul_one x⟩

/-- Every element of `subfieldRight F L k` lies in `subfieldProduct F L k`. -/
theorem mem_subfieldProduct_of_mem_right {k : ℕ} {y : L} (hy : y ∈ subfieldRight F L k) :
    y ∈ subfieldProduct F L k :=
  ⟨1, (subfieldLeft F L k).one_mem, y, hy, one_mul y⟩

/-- `subfieldProduct F L k` is closed under multiplication. -/
theorem mul_mem_subfieldProduct {k : ℕ} {z₁ z₂ : L}
    (hz₁ : z₁ ∈ subfieldProduct F L k) (hz₂ : z₂ ∈ subfieldProduct F L k) :
    z₁ * z₂ ∈ subfieldProduct F L k := by
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := hz₁
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := hz₂
  refine ⟨x₁ * x₂, (subfieldLeft F L k).mul_mem hx₁ hx₂,
    y₁ * y₂, (subfieldRight F L k).mul_mem hy₁ hy₂, ?_⟩
  ring

/-- `subfieldProduct F L k` is closed under negation. -/
theorem neg_mem_subfieldProduct {k : ℕ} {z : L} (hz : z ∈ subfieldProduct F L k) :
    -z ∈ subfieldProduct F L k := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  exact ⟨-x, (subfieldLeft F L k).neg_mem hx, y, hy, neg_mul x y⟩

/-- `subfieldProduct F L k` is closed under multiplicative inverses. -/
theorem inv_mem_subfieldProduct {k : ℕ} {z : L} (hz : z ∈ subfieldProduct F L k) :
    z⁻¹ ∈ subfieldProduct F L k := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  refine ⟨x⁻¹, (subfieldLeft F L k).inv_mem hx, y⁻¹, (subfieldRight F L k).inv_mem hy, ?_⟩
  rw [mul_inv, mul_comm]

/-- The nonzero elements $R^* = R \setminus \{0\}$ of `subfieldProduct F L k` as a subgroup of
`Lˣ`. -/
def subfieldProductUnits (k : ℕ) : Subgroup Lˣ where
  carrier := {u : Lˣ | (u : L) ∈ subfieldProduct F L k}
  mul_mem' ha hb := mul_mem_subfieldProduct F L ha hb
  one_mem' := one_mem_subfieldProduct F L k
  inv_mem' {u} ha := by
    change ((u⁻¹ : Lˣ) : L) ∈ subfieldProduct F L k
    rw [Units.val_inv_eq_inv_val]
    exact inv_mem_subfieldProduct F L ha

/-- Membership in `subfieldProductUnits F L k`. -/
@[simp, grind =]
theorem mem_subfieldProductUnits_iff {k : ℕ} {u : Lˣ} :
    u ∈ subfieldProductUnits F L k ↔ (u : L) ∈ subfieldProduct F L k := Iff.rfl

/-- A family `α : ι → L` is *$R$-independent* (for `R = subfieldProduct F L k`) if the only
relation `∑ i, ρ i * α i = 0` with `∀ i, ρ i ∈ R` is `∀ i, ρ i = 0`. -/
def IsSubfieldProductIndependent (k : ℕ) {ι : Type*} [Fintype ι] (α : ι → L) : Prop :=
  ∀ ρ : ι → L, (∀ i, ρ i ∈ subfieldProduct F L k) →
    (∑ i, ρ i * α i = 0) → ∀ i, ρ i = 0

/-- Definitional unfolding of `IsSubfieldProductIndependent`. -/
theorem isSubfieldProductIndependent_def (k : ℕ) {ι : Type*} [Fintype ι] (α : ι → L) :
    IsSubfieldProductIndependent F L k α =
      (∀ ρ : ι → L, (∀ i, ρ i ∈ subfieldProduct F L k) →
        (∑ i, ρ i * α i = 0) → ∀ i, ρ i = 0) := rfl

end SubfieldProduct

/-! ### 2. Coset Subgeometries in `ℙ (subfieldLeft F L k) L` and Point Set `B(k, q)` -/

section SubgeometriesAndBSet

variable (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]

/-- The projective point set in `ℙ (subfieldLeft F L k) L` spanned over `subfieldLeft F L k` by
elements of the coset `α * R^*` (`R = subfieldProduct F L k`). -/
def cosetSubgeometryPointSet (k : ℕ) (α : L) : Set (ℙ (subfieldLeft F L k) L) :=
  {P : ℙ (subfieldLeft F L k) L |
    ∃ ρ ∈ subfieldProduct F L k, ρ ≠ 0 ∧
      ∃ h : ρ * α ≠ 0, mk (subfieldLeft F L k) (ρ * α) h = P}

/-- Membership criterion for `cosetSubgeometryPointSet`. -/
@[simp, grind =]
theorem mem_cosetSubgeometryPointSet_iff {k : ℕ} {α : L} {P : ℙ (subfieldLeft F L k) L} :
    P ∈ cosetSubgeometryPointSet F L k α ↔
      ∃ ρ ∈ subfieldProduct F L k, ρ ≠ 0 ∧
        ∃ h : ρ * α ≠ 0, mk (subfieldLeft F L k) (ρ * α) h = P := Iff.rfl

/-- The union of `cosetSubgeometryPointSet F L k (α i)` over `i : Fin (k - 1)`. -/
def cosetSubgeometryUnion (k : ℕ) (α : Fin (k - 1) → L) :
    Set (ℙ (subfieldLeft F L k) L) :=
  ⋃ i : Fin (k - 1), cosetSubgeometryPointSet F L k (α i)

/-- Membership criterion for `cosetSubgeometryUnion`. -/
@[simp, grind =]
theorem mem_cosetSubgeometryUnion_iff {k : ℕ} {α : Fin (k - 1) → L}
    {P : ℙ (subfieldLeft F L k) L} :
    P ∈ cosetSubgeometryUnion F L k α ↔
      ∃ i : Fin (k - 1), P ∈ cosetSubgeometryPointSet F L k (α i) :=
  Set.mem_iUnion

/-- The point set $B(k, q) \subseteq \mathbb{P}_L(\mathrm{Fin}\,(k - 1) \to L)$ consisting of
projective points having a nonzero homogeneous coordinate vector in $R^{k-1}$. -/
def bSet (k : ℕ) : Set (ℙ L (Fin (k - 1) → L)) :=
  {P : ℙ L (Fin (k - 1) → L) |
    ∃ v : Fin (k - 1) → L, (∀ i, v i ∈ subfieldProduct F L k) ∧
      ∃ hv : v ≠ 0, mk L v hv = P}

/-- Definitional unfolding of `bSet`. -/
theorem bSet_def (k : ℕ) :
    bSet F L k =
      {P : ℙ L (Fin (k - 1) → L) |
        ∃ v : Fin (k - 1) → L, (∀ i, v i ∈ subfieldProduct F L k) ∧
          ∃ hv : v ≠ 0, mk L v hv = P} := rfl

/-- Membership criterion for `bSet`. -/
@[simp, grind =]
theorem mem_bSet_iff {k : ℕ} {P : ℙ L (Fin (k - 1) → L)} :
    P ∈ bSet F L k ↔
      ∃ v : Fin (k - 1) → L, (∀ i, v i ∈ subfieldProduct F L k) ∧
        ∃ hv : v ≠ 0, mk L v hv = P := Iff.rfl

/-- A projective point `mk L v hv` belongs to `bSet F L k` iff some nonzero scalar multiple `c • v`
has all coordinates in `subfieldProduct F L k`. -/
theorem mk_mem_bSet_iff {k : ℕ} {v : Fin (k - 1) → L} (hv : v ≠ 0) :
    mk L v hv ∈ bSet F L k ↔
      ∃ c : L, c ≠ 0 ∧ ∀ i, c * v i ∈ subfieldProduct F L k := by
  refine ⟨fun ⟨w, hwR, hw0, hmk⟩ ↦ ?_, fun ⟨c, hc0, hcv⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (mk_eq_mk_iff L w v hw0 hv).mp hmk
    refine ⟨(c : L), c.ne_zero, fun i ↦ ?_⟩
    have hi : (c : L) * v i = w i := congrFun hc i
    rw [hi]
    exact hwR i
  · refine ⟨c • v, fun i ↦ hcv i, smul_ne_zero hc0 hv, ?_⟩
    exact (mk_eq_mk_iff L (c • v) v (smul_ne_zero hc0 hv) hv).mpr ⟨Units.mk0 c hc0, rfl⟩

end SubgeometriesAndBSet

/-! ### 3. Coordinate Support Weight of Projective Points and Secant Lines -/

section WeightAndSecants

variable {K : Type*} [Field K]

/-- The *weight* of a projective point `P : ℙ K (ι → K)` (for finite index type `ι`), defined as
the Hamming weight `(Finset.univ.filter fun i ↦ P.rep i ≠ 0).card` of any homogeneous
representative of `P`. -/
noncomputable def pointWeight {ι : Type*} [Fintype ι] (P : ℙ K (ι → K)) : ℕ := by
  classical exact (Finset.univ.filter fun i : ι ↦ P.rep i ≠ 0).card

/-- Definitional unfolding of `pointWeight`. -/
theorem pointWeight_def {ι : Type*} [Fintype ι] (P : ℙ K (ι → K)) :
    pointWeight P = (by classical exact (Finset.univ.filter fun i : ι ↦ P.rep i ≠ 0).card) := rfl

/-- Invariance of coordinate support under nonzero scalar multiplication, computing `pointWeight`
from any nonzero representative `v` of `P`. -/
theorem pointWeight_mk {ι : Type*} [Fintype ι] [DecidableEq K]
    (v : ι → K) (hv : v ≠ 0) :
    pointWeight (mk K v hv) = (Finset.univ.filter fun i : ι ↦ v i ≠ 0).card := by
  classical
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K v hv
  rw [pointWeight_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : (c : K) * v i = (mk K v hv).rep i := congrFun hc i
  rw [← hi]
  exact mul_ne_zero_iff_left c.ne_zero

/-- Every projective point `P : ℙ K (ι → K)` has positive weight `1 ≤ pointWeight P`. -/
theorem one_le_pointWeight {ι : Type*} [Fintype ι] (P : ℙ K (ι → K)) :
    1 ≤ pointWeight P := by
  classical
  have hne : P.rep ≠ 0 := P.rep_ne_zero
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Every projective point `P : ℙ K (ι → K)` has weight at most `Fintype.card ι`. -/
theorem pointWeight_le_card {ι : Type*} [Fintype ι] (P : ℙ K (ι → K)) :
    pointWeight P ≤ Fintype.card ι := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

/-- A projective line `L : Projectivization.Subspace K V` (`Module.finrank K L.submodule = 2`) is a
*secant line* to a point set `B : Set (ℙ K V)` if `1 < ((L : Set (ℙ K V)) ∩ B).ncard`. -/
def IsSecantLine {V : Type*} [AddCommGroup V] [Module K V]
    (L : Projectivization.Subspace K V) (B : Set (ℙ K V)) : Prop :=
  Module.finrank K L.submodule = 2 ∧ 1 < ((L : Set (ℙ K V)) ∩ B).ncard

/-- Definitional unfolding of `IsSecantLine`. -/
theorem isSecantLine_def {V : Type*} [AddCommGroup V] [Module K V]
    (L : Projectivization.Subspace K V) (B : Set (ℙ K V)) :
    IsSecantLine L B ↔
      Module.finrank K L.submodule = 2 ∧ 1 < ((L : Set (ℙ K V)) ∩ B).ncard := Iff.rfl

/-- Characterization of `IsSecantLine`. -/
@[simp, grind =]
theorem isSecantLine_iff {V : Type*} [AddCommGroup V] [Module K V]
    {L : Projectivization.Subspace K V} {B : Set (ℙ K V)} :
    IsSecantLine L B ↔
      Module.finrank K L.submodule = 2 ∧ 1 < ((L : Set (ℙ K V)) ∩ B).ncard := Iff.rfl

/-- Over a finite field `K` and finite-dimensional `V`, a projective line `L` containing a point
`p ∈ B` is either tangent to `B` at `p` or a secant line to `B`. -/
theorem isTangentLineAt_or_isSecantLine_of_mem [Finite K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {L : Projectivization.Subspace K V} {B : Set (ℙ K V)} {p : ℙ K V}
    (hL : Module.finrank K L.submodule = 2) (hpL : p ∈ L) (hpB : p ∈ B) :
    IsTangentLineAt L B p ∨ IsSecantLine L B := by
  have : Finite (ℙ K V) := by
    have : Finite V := Module.finite_of_finite K; infer_instance
  by_cases h1 : ((L : Set (ℙ K V)) ∩ B).ncard = 1
  · left
    refine ⟨hL, ?_⟩
    have hsub : ({p} : Set (ℙ K V)) ⊆ (L : Set (ℙ K V)) ∩ B :=
      Set.singleton_subset_iff.mpr ⟨hpL, hpB⟩
    exact (Set.eq_of_subset_of_ncard_le hsub (by simp [h1]) (Set.toFinite _)).symm
  · right
    have hpos : 0 < ((L : Set (ℙ K V)) ∩ B).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨p, hpL, hpB⟩
    exact ⟨hL, by omega⟩

end WeightAndSecants

end Papers.arxiv_2511_15372
