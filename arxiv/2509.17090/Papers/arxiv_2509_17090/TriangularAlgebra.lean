/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Jordan homomorphisms of
   triangular algebras over noncommutative algebras", arXiv:2509.17090 (v1),
   https://arxiv.org/abs/2509.17090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.Derivation.Bimodule

import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Triangular Matrix Algebras and Root Grading (`arXiv:2509.17090v1`, Sections 1–3)

Algebraic infrastructure for upper-triangular matrix algebras `T_n(R)` over an associative unital
`Φ`-algebra `R` on a finite linearly ordered index type `n`, supporting `arXiv:2509.17090v1`
(Oksana Bezushchak, *Jordan homomorphisms of triangular algebras over noncommutative algebras*).

## Main declarations

* `Papers.arxiv_2509_17090.upperTriangularSubalgebra`: `T_n(R) ≤ Matrix n n R`, bridged to
  `Matrix.upperTriangularSubring n R` via
  `Papers.arxiv_2509_17090.toSubring_upperTriangularSubalgebra`.
* `Papers.arxiv_2509_17090.triSingle`, `Papers.arxiv_2509_17090.diagIdem`: matrix units
  `e_{ij}(r)` (`i ≤ j`) and diagonal idempotents `e_i`, with multiplication, Peirce, and sum
  decompositions (`Papers.arxiv_2509_17090.sum_diagIdem_eq_one`,
  `Papers.arxiv_2509_17090.eq_sum_triSingle`).
* `Papers.arxiv_2509_17090.strictUpperIdeal`,
  `Papers.arxiv_2509_17090.strictUpperNonUnitalSubalgebra`: the strictly upper-triangular ideal
  and non-unital subalgebra `S_n(R)` (`Papers.arxiv_2509_17090.strictUpperIdeal_eq_sum_triSingle`,
  `Papers.arxiv_2509_17090.pow_card_eq_zero_of_mem_strictUpperIdeal`).
* `Papers.arxiv_2509_17090.diagPhiSubalgebra`, `Papers.arxiv_2509_17090.triZeroSubalgebra`,
  `Papers.arxiv_2509_17090.diagPartZeroAlgHom`: `\mathrm{Diag}(\Phi)`,
  `T_n^0(R) = \mathrm{Diag}(\Phi) \ltimes S_n(R)`, and the split retraction
  `T_n^0(R) →ₐ[Φ] \mathrm{Diag}(\Phi)` with kernel `S_n(R)`.
* `Papers.arxiv_2509_17090.TriZeroBimodule`: scoped `MulOpposite` bimodule instances making any
  `T_n(R)`-bimodule a `T_n^0(R)`-bimodule compatible with `TauCeti.BimoduleDerivation` and
  `TrivSqZeroExt`.
* `Papers.arxiv_2509_17090.rootWeight`, `Papers.arxiv_2509_17090.diagSubalgebra`,
  `Papers.arxiv_2509_17090.peircePiece`, `Papers.arxiv_2509_17090.rootPiece`: the
  `\Gamma = \bigoplus_{i \in n} \mathbb{Z}\omega_i` grading of `T_n(R)` (`DirectSum.IsInternal`,
  `SetLike.GradedMonoid`, `RootGrading`).
* `Papers.arxiv_2509_17090.diagEntryAlgHom`, `Papers.arxiv_2509_17090.topLeftAlgHom`: diagonal
  projections `T_n(R) →ₐ[Φ] R`.

## Source correspondence

* `Jordan_hom_triangular_alg.tex`:
  * Section 1 (lines 100–135, 185–214): `T_n(R)`, `S_n(R)`, `\mathrm{Diag}(\Phi)`, `T_n^0(R)`,
    `diagPartZeroAlgHom`, `TriZeroBimodule`, `bimoduleDerivationRestrictTriZero`.
  * Section 2 (lines 259–272, 454): `e_i` (`diagIdem`), `e_{ij}(r)` (`triSingle`), `\Gamma` and
    `\Delta` (`rootWeight`), `diagSubalgebra`, `peircePiece`, `rootPiece`.
  * Section 3 Remark (lines 498–506): projection `p : T_n(R) \to R` (`topLeftAlgHom`,
    `diagEntryAlgHom`).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2509_17090

open Matrix

/-! ### 1. The upper-triangular subalgebra `T_n(R)` -/
section UpperTriangularSubalgebra

/-- The `Φ`-subalgebra `T_n(R)` of upper-triangular matrices in `Matrix n n R`. -/
def upperTriangularSubalgebra (Φ n R : Type*) [CommSemiring Φ] [Fintype n] [LinearOrder n]
    [Semiring R] [Algebra Φ R] : Subalgebra Φ (Matrix n n R) :=
  blockTriangularSubalgebra Φ R (id : n → n)

theorem upperTriangularSubalgebra_def (Φ n R : Type*) [CommSemiring Φ] [Fintype n]
    [LinearOrder n] [Semiring R] [Algebra Φ R] :
    (upperTriangularSubalgebra Φ n R : Set (Matrix n n R)) = {M | M.IsUpperTriangular} := rfl

section Semiring
variable {Φ n R : Type*} [CommSemiring Φ] [Fintype n] [LinearOrder n] [Semiring R] [Algebra Φ R]
@[simp, grind =] theorem mem_upperTriangularSubalgebra {M : Matrix n n R} :
    M ∈ upperTriangularSubalgebra Φ n R ↔ M.IsUpperTriangular := Iff.rfl
theorem toSubsemiring_upperTriangularSubalgebra :
    (upperTriangularSubalgebra Φ n R).toSubsemiring =
      blockTriangularSubsemiring R (id : n → n) := rfl
theorem single_mem_upperTriangularSubalgebra {i j : n} (hij : i ≤ j) (r : R) :
    single i j r ∈ upperTriangularSubalgebra Φ n R := blockTriangular_single hij r
theorem diagonal_mem_upperTriangularSubalgebra (d : n → R) :
    diagonal d ∈ upperTriangularSubalgebra Φ n R := blockTriangular_diagonal d
end Semiring

/-- Forgetting the `Φ`-algebra structure on `T_n(R)` recovers
`Matrix.upperTriangularSubring n R`. -/
theorem toSubring_upperTriangularSubalgebra {Φ n R : Type*} [CommRing Φ] [Fintype n]
    [LinearOrder n] [Ring R] [Algebra Φ R] :
    (upperTriangularSubalgebra Φ n R).toSubring = upperTriangularSubring n R := by
  ext M; rw [Subalgebra.mem_toSubring, mem_upperTriangularSubalgebra, mem_upperTriangularSubring]

end UpperTriangularSubalgebra

/-! ### 2. Matrix units `e_{ij}(r)` and diagonal idempotents `e_i` in `T_n(R)` -/
section TriSingleAndDiagIdem
section Semiring
variable (Φ : Type*) {n R : Type*} [CommSemiring Φ] [Fintype n] [LinearOrder n]
  [Semiring R] [Algebra Φ R]

/-- The upper-triangular matrix unit `e_{ij}(r)` in `T_n(R)` for `i ≤ j`. -/
def triSingle {i j : n} (hij : i ≤ j) (r : R) : upperTriangularSubalgebra Φ n R :=
  ⟨single i j r, single_mem_upperTriangularSubalgebra hij r⟩

theorem triSingle_def {i j : n} (hij : i ≤ j) (r : R) :
    triSingle Φ hij r = ⟨single i j r, single_mem_upperTriangularSubalgebra hij r⟩ := rfl

variable {Φ}
@[simp, grind =] theorem coe_triSingle {i j : n} (hij : i ≤ j) (r : R) :
    (triSingle Φ hij r : Matrix n n R) = single i j r := rfl
@[simp, grind =] theorem triSingle_apply {i j : n} (hij : i ≤ j) (r : R) (i' j' : n) :
    (triSingle Φ hij r : Matrix n n R) i' j' = if i = i' ∧ j = j' then r else 0 :=
  single_apply i j r i' j'

variable (Φ R)

/-- The `i`-th diagonal idempotent `e_i = e_{ii}(1)` in `T_n(R)`. -/
def diagIdem (i : n) : upperTriangularSubalgebra Φ n R := triSingle Φ (le_refl i) (1 : R)

theorem diagIdem_def (i : n) :
    diagIdem Φ R i = ⟨single i i (1 : R), single_mem_upperTriangularSubalgebra (le_refl i) 1⟩ := rfl
@[simp, grind =] theorem coe_diagIdem (i : n) :
    (diagIdem Φ R i : Matrix n n R) = single i i (1 : R) := rfl
@[simp, grind =] theorem diagIdem_apply (i i' j' : n) :
    (diagIdem Φ R i : Matrix n n R) i' j' = if i = i' ∧ i = j' then 1 else 0 :=
  single_apply i i 1 i' j'

variable {Φ R}
@[simp, grind =] theorem triSingle_zero {i j : n} (hij : i ≤ j) : triSingle Φ hij (0 : R) = 0 :=
  Subtype.ext (single_zero i j)
@[simp] theorem triSingle_add {i j : n} (hij : i ≤ j) (r₁ r₂ : R) :
    triSingle Φ hij (r₁ + r₂) = triSingle Φ hij r₁ + triSingle Φ hij r₂ :=
  Subtype.ext (single_add i j r₁ r₂)
@[simp] theorem triSingle_smul {i j : n} (hij : i ≤ j) (c : Φ) (r : R) :
    c • triSingle Φ hij r = triSingle Φ hij (c • r) :=
  Subtype.ext (by rw [Subalgebra.coe_smul, coe_triSingle, smul_single, coe_triSingle])
theorem triSingle_mul_triSingle_same {i j k : n} (hij : i ≤ j) (hjk : j ≤ k) (r₁ r₂ : R) :
    triSingle Φ hij r₁ * triSingle Φ hjk r₂ = triSingle Φ (hij.trans hjk) (r₁ * r₂) :=
  Subtype.ext (single_mul_single_same r₁ i j k r₂)
@[simp] theorem triSingle_mul_triSingle_of_ne {i j k l : n} (hij : i ≤ j) (hkl : k ≤ l)
    (hjk : j ≠ k) (r₁ r₂ : R) : triSingle Φ hij r₁ * triSingle Φ hkl r₂ = 0 :=
  Subtype.ext (single_mul_single_of_ne r₁ i j k hjk r₂)
@[simp] theorem diagIdem_mul_diagIdem_same (i : n) :
    diagIdem Φ R i * diagIdem Φ R i = diagIdem Φ R i := by
  simpa [diagIdem, one_mul] using
    triSingle_mul_triSingle_same (Φ := Φ) (le_refl i) (le_refl i) (1 : R) 1
@[simp] theorem diagIdem_mul_diagIdem_of_ne {i j : n} (hij : i ≠ j) :
    diagIdem Φ R i * diagIdem Φ R j = 0 :=
  triSingle_mul_triSingle_of_ne (le_refl i) (le_refl j) hij 1 1
@[simp] theorem diagIdem_mul_triSingle_same {i j : n} (hij : i ≤ j) (r : R) :
    diagIdem Φ R i * triSingle Φ hij r = triSingle Φ hij r := by
  simpa [diagIdem, one_mul] using triSingle_mul_triSingle_same (Φ := Φ) (le_refl i) hij (1 : R) r
@[simp] theorem triSingle_mul_diagIdem_same {i j : n} (hij : i ≤ j) (r : R) :
    triSingle Φ hij r * diagIdem Φ R j = triSingle Φ hij r := by
  simpa [diagIdem, mul_one] using triSingle_mul_triSingle_same (Φ := Φ) hij (le_refl j) r (1 : R)
@[simp] theorem diagIdem_mul_triSingle_of_ne {i k l : n} (hik : i ≠ k) (hkl : k ≤ l) (r : R) :
    diagIdem Φ R i * triSingle Φ hkl r = 0 :=
  triSingle_mul_triSingle_of_ne (le_refl i) hkl hik 1 r
@[simp] theorem triSingle_mul_diagIdem_of_ne {i j k : n} (hij : i ≤ j) (hjk : j ≠ k) (r : R) :
    triSingle Φ hij r * diagIdem Φ R k = 0 :=
  triSingle_mul_triSingle_of_ne hij (le_refl k) hjk r 1

private lemma coe_sum_tri {ι : Type*} (s : Finset ι)
    (f : ι → upperTriangularSubalgebra Φ n R) :
    ((∑ i ∈ s, f i : upperTriangularSubalgebra Φ n R) : Matrix n n R) =
      ∑ i ∈ s, (f i : Matrix n n R) :=
  map_sum (upperTriangularSubalgebra Φ n R).val f s

/-- The diagonal idempotents partition the identity in `T_n(R)`. -/
theorem sum_diagIdem_eq_one : (∑ i : n, diagIdem Φ R i : upperTriangularSubalgebra Φ n R) = 1 :=
  Subtype.ext <| by simpa [coe_sum_tri] using (sum_single_one (m := n) (α := R))

/-- Ambient-matrix Peirce projection `e_i M e_j = single i j (M_{ij})`. -/
theorem diagIdem_mul_coe_mul_diagIdem (M : upperTriangularSubalgebra Φ n R) (i j : n) :
    (diagIdem Φ R i : Matrix n n R) * M.1 * (diagIdem Φ R j : Matrix n n R) =
      single i j (M.1 i j) := by
  rw [coe_diagIdem, coe_diagIdem, single_mul_mul_single, one_mul, mul_one]

/-- Subalgebra Peirce projection `e_i M e_j = e_{ij}(M_{ij})` when `i ≤ j`. -/
theorem diagIdem_mul_mul_diagIdem_of_le (M : upperTriangularSubalgebra Φ n R) {i j : n}
    (hij : i ≤ j) : diagIdem Φ R i * M * diagIdem Φ R j = triSingle Φ hij (M.1 i j) :=
  Subtype.ext (diagIdem_mul_coe_mul_diagIdem M i j)

/-- Subalgebra Peirce projection `e_i M e_j = 0` when `j < i`. -/
theorem diagIdem_mul_mul_diagIdem_of_lt (M : upperTriangularSubalgebra Φ n R) {i j : n}
    (hji : j < i) : diagIdem Φ R i * M * diagIdem Φ R j = 0 := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, diagIdem_mul_coe_mul_diagIdem, M.2 hji, single_zero]
  rfl

/-- Every element of `T_n(R)` is the sum of its upper-triangular matrix units `e_{ij}(M_{ij})`. -/
theorem eq_sum_triSingle (M : upperTriangularSubalgebra Φ n R) :
    M = ∑ i : n, ∑ j : n, if h : i ≤ j then triSingle Φ h (M.1 i j) else 0 := by
  apply Subtype.ext; rw [coe_sum_tri]; conv_lhs => rw [matrix_eq_sum_single M.1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_sum_tri]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i ≤ j
  · simp [hij]
  · simp [hij, M.2 (lt_of_not_ge hij)]
end Semiring

section Ring
variable {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
@[simp] theorem triSingle_neg {i j : n} (hij : i ≤ j) (r : R) :
    triSingle Φ hij (-r) = -triSingle Φ hij r := Subtype.ext (single_neg i j r).symm
@[simp] theorem triSingle_sub {i j : n} (hij : i ≤ j) (r₁ r₂ : R) :
    triSingle Φ hij (r₁ - r₂) = triSingle Φ hij r₁ - triSingle Φ hij r₂ := by
  rw [sub_eq_add_neg, triSingle_add, triSingle_neg, sub_eq_add_neg]
end Ring
end TriSingleAndDiagIdem

/-! ### 3. The strictly upper-triangular ideal `S_n(R)` -/
section StrictUpperIdeal
section Semiring
variable (Φ n R : Type*) [CommSemiring Φ] [Fintype n] [LinearOrder n] [Semiring R] [Algebra Φ R]

/-- The non-unital `Φ`-subalgebra `S_n(R)` of strictly upper-triangular matrices in `T_n(R)`. -/
def strictUpperNonUnitalSubalgebra :
    NonUnitalSubalgebra Φ (upperTriangularSubalgebra Φ n R) where
  carrier := {M | M.1.IsStrictlyUpperTriangular}
  zero_mem' := isStrictlyUpperTriangular_zero
  add_mem' hA hB := hA.add hB
  mul_mem' hA hB := hA.mul hB
  smul_mem' c _ hM := hM.smul c

theorem strictUpperNonUnitalSubalgebra_def :
    (strictUpperNonUnitalSubalgebra Φ n R : Set (upperTriangularSubalgebra Φ n R)) =
      {M | M.1.IsStrictlyUpperTriangular} := rfl
variable {Φ n R}
@[simp, grind =] theorem mem_strictUpperNonUnitalSubalgebra {M : upperTriangularSubalgebra Φ n R} :
    M ∈ strictUpperNonUnitalSubalgebra Φ n R ↔ M.1.IsStrictlyUpperTriangular := Iff.rfl
theorem triSingle_mem_strictUpperNonUnitalSubalgebra {i j : n} (hij : i < j) (r : R) :
    triSingle Φ hij.le r ∈ strictUpperNonUnitalSubalgebra Φ n R :=
  isStrictlyBlockTriangular_single hij r
end Semiring

section Ring
variable (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
/-- The two-sided ideal `S_n(R)` of strictly upper-triangular matrices in `T_n(R)`. -/
def strictUpperIdeal : TwoSidedIdeal (upperTriangularSubalgebra Φ n R) :=
  TwoSidedIdeal.mk' {M | M.1.IsStrictlyUpperTriangular}
    isStrictlyUpperTriangular_zero (fun hA hB ↦ hA.add hB) (fun hA ↦ hA.neg)
    (fun {A _} hM ↦ hM.mul_left A.2) (fun {_ B} hM ↦ hM.mul_right B.2)

theorem strictUpperIdeal_def :
    (strictUpperIdeal Φ n R : Set (upperTriangularSubalgebra Φ n R)) =
      {M | M.1.IsStrictlyUpperTriangular} := by simp [strictUpperIdeal]

variable {Φ n R}
@[simp, grind =] theorem mem_strictUpperIdeal {M : upperTriangularSubalgebra Φ n R} :
    M ∈ strictUpperIdeal Φ n R ↔ M.1.IsStrictlyUpperTriangular := by simp [strictUpperIdeal]
theorem strictUpperIdeal_iff_diag_eq_zero {M : upperTriangularSubalgebra Φ n R} :
    M ∈ strictUpperIdeal Φ n R ↔ ∀ i : n, M.1 i i = 0 := by
  rw [mem_strictUpperIdeal, isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag,
    and_iff_right (mem_upperTriangularSubalgebra.mp M.2)]
theorem diag_apply_eq_zero_of_mem_strictUpperIdeal {M : upperTriangularSubalgebra Φ n R}
    (hM : M ∈ strictUpperIdeal Φ n R) (i : n) : M.1 i i = 0 :=
  (strictUpperIdeal_iff_diag_eq_zero.mp hM) i
theorem strictUpperIdeal_smul_mem (c : Φ) {M : upperTriangularSubalgebra Φ n R}
    (hM : M ∈ strictUpperIdeal Φ n R) : c • M ∈ strictUpperIdeal Φ n R :=
  mem_strictUpperIdeal.mpr ((mem_strictUpperIdeal.mp hM).smul c)
theorem coe_strictUpperIdeal_eq_nonUnitalSubalgebra :
    (strictUpperIdeal Φ n R : Set (upperTriangularSubalgebra Φ n R)) =
      strictUpperNonUnitalSubalgebra Φ n R := by ext M; simp
theorem triSingle_mem_strictUpperIdeal {i j : n} (hij : i < j) (r : R) :
    triSingle Φ hij.le r ∈ strictUpperIdeal Φ n R :=
  mem_strictUpperIdeal.mpr (isStrictlyBlockTriangular_single hij r)

/-- Every matrix in `S_n(R)` is a sum of strictly upper-triangular units `e_{ij}(M_{ij})`. -/
theorem strictUpperIdeal_eq_sum_triSingle {M : upperTriangularSubalgebra Φ n R}
    (hM : M ∈ strictUpperIdeal Φ n R) :
    M = ∑ i : n, ∑ j : n, if h : i < j then triSingle Φ h.le (M.1 i j) else 0 := by
  conv_lhs => rw [eq_sum_triSingle M]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp [hij, hij.le]
  · by_cases hle : i ≤ j
    · obtain rfl := le_antisymm hle (le_of_not_gt hij)
      simp [diag_apply_eq_zero_of_mem_strictUpperIdeal hM i]
    · simp [hij, hle]

/-- Every element of `S_n(R)` is nilpotent of index at most `Fintype.card n`. -/
theorem pow_card_eq_zero_of_mem_strictUpperIdeal {M : upperTriangularSubalgebra Φ n R}
    (hM : M ∈ strictUpperIdeal Φ n R) : M ^ Fintype.card n = 0 :=
  Subtype.ext (by simpa [Subalgebra.coe_pow] using (mem_strictUpperIdeal.mp hM).pow_card_eq_zero)
end Ring
end StrictUpperIdeal

/-! ### 4. The diagonal scalar subalgebra `\mathrm{Diag}(\Phi)` and `T_n^0(R)` -/
section DiagPhiAndTriZero
section Semiring
variable (Φ n R : Type*) [CommSemiring Φ] [Fintype n] [LinearOrder n] [Semiring R] [Algebra Φ R]
/-- The `Φ`-subalgebra `\mathrm{Diag}(\Phi)` of diagonal matrices in `T_n(R)` with diagonal
entries in the image of `algebraMap Φ R`. -/
def diagPhiSubalgebra : Subalgebra Φ (upperTriangularSubalgebra Φ n R) where
  carrier := {M | ∃ d : n → Φ, M.1 = diagonal (fun i ↦ algebraMap Φ R (d i))}
  mul_mem' := by rintro _ _ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩; exact ⟨fun i ↦ d₁ i * d₂ i, by
    simp [Subalgebra.coe_mul, h₁, h₂]⟩
  add_mem' := by rintro _ _ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩; exact ⟨fun i ↦ d₁ i + d₂ i, by
    simp [Subalgebra.coe_add, h₁, h₂]⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, by rw [Subalgebra.coe_algebraMap, algebraMap_eq_diagonal]; rfl⟩

theorem diagPhiSubalgebra_def :
    (diagPhiSubalgebra Φ n R : Set (upperTriangularSubalgebra Φ n R)) =
      {M | ∃ d : n → Φ, M.1 = diagonal (fun i ↦ algebraMap Φ R (d i))} := rfl

variable {Φ n R}
@[simp, grind =] theorem mem_diagPhiSubalgebra {M : upperTriangularSubalgebra Φ n R} :
    M ∈ diagPhiSubalgebra Φ n R ↔
      ∃ d : n → Φ, M.1 = diagonal (fun i ↦ algebraMap Φ R (d i)) := Iff.rfl

theorem diagIdem_mem_diagPhiSubalgebra (i : n) : diagIdem Φ R i ∈ diagPhiSubalgebra Φ n R := by
  classical
  refine ⟨Pi.single i (1 : Φ), ?_⟩
  rw [coe_diagIdem, ← diagonal_single]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]

/-- Every matrix in `\mathrm{Diag}(\Phi)` is a `Φ`-linear combination of `{e_i}`. -/
theorem diagPhiSubalgebra_eq_sum_diagIdem {M : upperTriangularSubalgebra Φ n R} {d : n → Φ}
    (hd : M.1 = diagonal (fun i ↦ algebraMap Φ R (d i))) : M = ∑ i : n, d i • diagIdem Φ R i := by
  apply Subtype.ext; rw [hd, coe_sum_tri]
  simp_rw [Subalgebra.coe_smul, coe_diagIdem, smul_single, Algebra.smul_def, mul_one,
    sum_single_eq_diagonal]

/-- `\mathrm{Diag}(\Phi)` is the `Φ`-linear span of `{e_i | i ∈ n}`. -/
theorem diagPhiSubalgebra_eq_span_diagIdem :
    (diagPhiSubalgebra Φ n R).toSubmodule = Submodule.span Φ (Set.range (diagIdem Φ R)) := by
  refine le_antisymm ?_
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact diagIdem_mem_diagPhiSubalgebra i))
  rintro M ⟨d, hd⟩; rw [diagPhiSubalgebra_eq_sum_diagIdem hd]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `\mathrm{Diag}(\Phi)` is the `Φ`-subalgebra generated by `{e_i | i ∈ n}`. -/
theorem diagPhiSubalgebra_eq_adjoin_diagIdem :
    diagPhiSubalgebra Φ n R = Algebra.adjoin Φ (Set.range (diagIdem Φ R)) := by
  refine le_antisymm ?_
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact diagIdem_mem_diagPhiSubalgebra i))
  rintro M ⟨d, hd⟩; rw [diagPhiSubalgebra_eq_sum_diagIdem hd]
  exact Subalgebra.sum_mem _ fun i _ ↦ SMulMemClass.smul_mem (d i) (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- `\mathrm{Diag}(\Phi)` is commutative. -/
theorem diagPhiSubalgebra_comm {x y : upperTriangularSubalgebra Φ n R}
    (hx : x ∈ diagPhiSubalgebra Φ n R) (hy : y ∈ diagPhiSubalgebra Φ n R) : x * y = y * x := by
  rcases hx with ⟨dx, hx⟩; rcases hy with ⟨dy, hy⟩
  exact Subtype.ext (by simp [Subalgebra.coe_mul, hx, hy, ← map_mul, mul_comm])

omit [Fintype n] in
/-- When `algebraMap Φ R` is injective, the diagonal coefficients `d : n → Φ` are unique. -/
theorem diagPhiSubalgebra_unique_diag (hinj : Function.Injective (algebraMap Φ R))
    {d₁ d₂ : n → Φ}
    (h : diagonal (fun i ↦ algebraMap Φ R (d₁ i)) = diagonal (fun i ↦ algebraMap Φ R (d₂ i))) :
    d₁ = d₂ :=
  funext fun i ↦ hinj (by simpa using (diagonal_eq_diagonal_iff.mp h) i)

variable (Φ n R)

/-- The `Φ`-subalgebra `T_n^0(R) = \mathrm{Diag}(\Phi) \ltimes S_n(R)` of upper-triangular
matrices whose diagonal entries lie in the image of `algebraMap Φ R`. -/
def triZeroSubalgebra : Subalgebra Φ (upperTriangularSubalgebra Φ n R) where
  carrier := {M | ∀ i : n, M.1 i i ∈ Set.range (algebraMap Φ R)}
  mul_mem' {A B} hA hB i := by
    rcases hA i with ⟨a, ha⟩; rcases hB i with ⟨b, hb⟩
    exact ⟨a * b, by
      rw [Subalgebra.coe_mul, mul_apply_diag_of_isUpperTriangular A.2 B.2 i, ← ha, ← hb, map_mul]⟩
  add_mem' {A B} hA hB i := by
    rcases hA i with ⟨a, ha⟩; rcases hB i with ⟨b, hb⟩
    exact ⟨a + b, by rw [Subalgebra.coe_add, Matrix.add_apply, ← ha, ← hb, map_add]⟩
  algebraMap_mem' r i := ⟨r, by simp [algebraMap_matrix_apply]⟩

theorem triZeroSubalgebra_def :
    (triZeroSubalgebra Φ n R : Set (upperTriangularSubalgebra Φ n R)) =
      {M | ∀ i : n, M.1 i i ∈ Set.range (algebraMap Φ R)} := rfl

variable {Φ n R}
@[simp, grind =] theorem mem_triZeroSubalgebra {M : upperTriangularSubalgebra Φ n R} :
    M ∈ triZeroSubalgebra Φ n R ↔ ∀ i : n, M.1 i i ∈ Set.range (algebraMap Φ R) := Iff.rfl
theorem diagPhiSubalgebra_le_triZeroSubalgebra :
    diagPhiSubalgebra Φ n R ≤ triZeroSubalgebra Φ n R := by
  rintro M ⟨d, hd⟩ i; exact ⟨d i, by rw [hd, diagonal_apply_eq]⟩
theorem strictUpperNonUnitalSubalgebra_le_triZeroSubalgebra :
    strictUpperNonUnitalSubalgebra Φ n R ≤ (triZeroSubalgebra Φ n R).toNonUnitalSubalgebra :=
  fun _ hM i ↦ ⟨0, by rw [map_zero, hM.diag_eq_zero i]⟩
theorem diagIdem_mem_triZeroSubalgebra (i : n) : diagIdem Φ R i ∈ triZeroSubalgebra Φ n R :=
  diagPhiSubalgebra_le_triZeroSubalgebra (diagIdem_mem_diagPhiSubalgebra i)
theorem triSingle_mem_triZeroSubalgebra_of_lt {i j : n} (hij : i < j) (r : R) :
    triSingle Φ hij.le r ∈ triZeroSubalgebra Φ n R :=
  strictUpperNonUnitalSubalgebra_le_triZeroSubalgebra
    (triSingle_mem_strictUpperNonUnitalSubalgebra hij r)

/-- Canonical `Φ`-algebra retraction `T_n^0(R) →ₐ[Φ] \mathrm{Diag}(\Phi)`. -/
def diagPartZeroAlgHom : triZeroSubalgebra Φ n R →ₐ[Φ] diagPhiSubalgebra Φ n R where
  toFun M := ⟨⟨diagonal (fun i ↦ M.1.1 i i), diagonal_mem_upperTriangularSubalgebra _⟩, by
    choose d hd using mem_triZeroSubalgebra.mp M.2; exact ⟨d, by simp [hd]⟩⟩
  map_one' := Subtype.ext <| Subtype.ext <| by simp [diagonal_one]
  map_mul' A B := Subtype.ext <| Subtype.ext <| by
    simp only [Subalgebra.coe_mul, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ mul_apply_diag_of_isUpperTriangular A.1.2 B.1.2 i)
  map_zero' := Subtype.ext <| Subtype.ext <| by simp
  map_add' A B := Subtype.ext <| Subtype.ext <| by simp [Subalgebra.coe_add, diagonal_add]
  commutes' c := Subtype.ext <| Subtype.ext <| by
    ext i j; simp [algebraMap_matrix_apply, diagonal_apply]

theorem diagPartZeroAlgHom_def (M : triZeroSubalgebra Φ n R) :
    ((diagPartZeroAlgHom M : diagPhiSubalgebra Φ n R) : upperTriangularSubalgebra Φ n R).1 =
      diagonal (fun i ↦ M.1.1 i i) := rfl
@[simp, grind =] theorem coe_diagPartZeroAlgHom_apply (M : triZeroSubalgebra Φ n R) :
    ((diagPartZeroAlgHom M : diagPhiSubalgebra Φ n R) : upperTriangularSubalgebra Φ n R).1 =
      diagonal (fun i ↦ M.1.1 i i) := rfl
theorem diagPartZeroAlgHom_idem {d : upperTriangularSubalgebra Φ n R}
    (hd : d ∈ diagPhiSubalgebra Φ n R) :
    diagPartZeroAlgHom ⟨d, diagPhiSubalgebra_le_triZeroSubalgebra hd⟩ = ⟨d, hd⟩ := by
  rcases hd with ⟨f, hf⟩; exact Subtype.ext <| Subtype.ext <| by simp [hf]
theorem diagPartZeroAlgHom_surjective :
    Function.Surjective (diagPartZeroAlgHom (Φ := Φ) (n := n) (R := R)) :=
  fun ⟨d, hd⟩ ↦ ⟨⟨d, diagPhiSubalgebra_le_triZeroSubalgebra hd⟩, diagPartZeroAlgHom_idem hd⟩

end Semiring

section Ring
variable {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

theorem strictUpperIdeal_subset_triZeroSubalgebra :
    (strictUpperIdeal Φ n R : Set (upperTriangularSubalgebra Φ n R)) ⊆ triZeroSubalgebra Φ n R :=
  fun _ hM ↦ strictUpperNonUnitalSubalgebra_le_triZeroSubalgebra (mem_strictUpperIdeal.mp hM)

/-- `\mathrm{Diag}(\Phi)` and `S_n(R)` intersect trivially inside `T_n(R)`. -/
theorem eq_zero_of_mem_diagPhiSubalgebra_of_mem_strictUpperIdeal
    {M : upperTriangularSubalgebra Φ n R} (hd : M ∈ diagPhiSubalgebra Φ n R)
    (hs : M ∈ strictUpperIdeal Φ n R) : M = 0 := by
  rcases hd with ⟨d, hd⟩; apply Subtype.ext; rw [hd]; ext i j
  by_cases hij : i = j
  · subst hij; simpa [hd] using diag_apply_eq_zero_of_mem_strictUpperIdeal hs i
  · simp [diagonal_apply_ne _ hij]

theorem sub_diagPartZeroAlgHom_mem_strictUpperIdeal (M : triZeroSubalgebra Φ n R) :
    (M : upperTriangularSubalgebra Φ n R) -
      ((diagPartZeroAlgHom M : diagPhiSubalgebra Φ n R) : upperTriangularSubalgebra Φ n R) ∈
        strictUpperIdeal Φ n R := by
  rw [strictUpperIdeal_iff_diag_eq_zero]; intro i; simp

@[grind =] theorem mem_ker_diagPartZeroAlgHom_iff {M : triZeroSubalgebra Φ n R} :
    M ∈ RingHom.ker (diagPartZeroAlgHom (Φ := Φ) (n := n) (R := R)) ↔
      (M : upperTriangularSubalgebra Φ n R) ∈ strictUpperIdeal Φ n R := by
  rw [RingHom.mem_ker, Subtype.ext_iff, Subtype.ext_iff, coe_diagPartZeroAlgHom_apply]
  simp only [ZeroMemClass.coe_zero, diagonal_eq_zero]
  rw [strictUpperIdeal_iff_diag_eq_zero, funext_iff]; rfl

/-- Semidirect decomposition `T_n^0(R) = \mathrm{Diag}(\Phi) \ltimes S_n(R)`. -/
theorem triZeroSubalgebra_eq_diagPhi_add_strictUpper {M : upperTriangularSubalgebra Φ n R} :
    M ∈ triZeroSubalgebra Φ n R ↔
      ∃ d ∈ diagPhiSubalgebra Φ n R, ∃ s ∈ strictUpperIdeal Φ n R, M = d + s := by
  refine ⟨fun hM ↦ ?_, fun ⟨d, hd, s, hs, heq⟩ ↦ heq ▸ (triZeroSubalgebra Φ n R).add_mem
    (diagPhiSubalgebra_le_triZeroSubalgebra hd) (strictUpperIdeal_subset_triZeroSubalgebra hs)⟩
  let M₀ : triZeroSubalgebra Φ n R := ⟨M, hM⟩
  let d : upperTriangularSubalgebra Φ n R := (diagPartZeroAlgHom M₀ : diagPhiSubalgebra Φ n R)
  exact ⟨d, (diagPartZeroAlgHom M₀).2, M - d, sub_diagPartZeroAlgHom_mem_strictUpperIdeal M₀,
    (add_sub_cancel d M).symm⟩

/-- Uniqueness of the semidirect decomposition `M = d + s` in `T_n^0(R)`. -/
theorem diagPhi_add_strictUpper_unique {d₁ d₂ s₁ s₂ : upperTriangularSubalgebra Φ n R}
    (hd₁ : d₁ ∈ diagPhiSubalgebra Φ n R) (hd₂ : d₂ ∈ diagPhiSubalgebra Φ n R)
    (hs₁ : s₁ ∈ strictUpperIdeal Φ n R) (hs₂ : s₂ ∈ strictUpperIdeal Φ n R)
    (heq : d₁ + s₁ = d₂ + s₂) : d₁ = d₂ ∧ s₁ = s₂ := by
  have hdiff : d₁ - d₂ = s₂ - s₁ := by
    rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, heq, add_comm s₂ d₂]
  have hd : d₁ = d₂ := sub_eq_zero.mp <| eq_zero_of_mem_diagPhiSubalgebra_of_mem_strictUpperIdeal
    ((diagPhiSubalgebra Φ n R).sub_mem hd₁ hd₂) (hdiff ▸ (strictUpperIdeal Φ n R).sub_mem hs₂ hs₁)
  subst hd; exact ⟨rfl, add_left_cancel heq⟩
end Ring

/-! #### Scoped bimodule instances for `T_n^0(R)` -/
namespace TriZeroBimodule
open MulOpposite

/-- Scoped right `(triZeroSubalgebra Φ n R)ᵐᵒᵖ`-module structure inherited from `T_n(R)`. -/
scoped instance instModuleMulOpposite {Φ n R M : Type*} [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] [AddCommGroup M] [Module (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ M] :
    Module (triZeroSubalgebra Φ n R)ᵐᵒᵖ M :=
  Module.compHom M (RingHom.op (triZeroSubalgebra Φ n R).val.toRingHom)

@[simp] theorem triZero_op_smul {Φ n R M : Type*} [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Algebra Φ R] [AddCommGroup M] [Module (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ M]
    (x : triZeroSubalgebra Φ n R) (m : M) :
    (op x : (triZeroSubalgebra Φ n R)ᵐᵒᵖ) • m =
      (op (x : upperTriangularSubalgebra Φ n R)) • m := rfl

section BimoduleCompat
variable {Φ n R M : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
  [AddCommGroup M] [Module Φ M] [Module (upperTriangularSubalgebra Φ n R) M]
  [Module (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ M]
  [SMulCommClass (upperTriangularSubalgebra Φ n R) (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ M]
  [IsScalarTower Φ (upperTriangularSubalgebra Φ n R) M]
  [IsScalarTower Φ (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ M]
/-- Bimodule compatibility for the scoped `T_n^0(R)` and `T_n^0(R)ᵐᵒᵖ` actions on `M`. -/
scoped instance instSMulCommClassMulOpposite :
    SMulCommClass (triZeroSubalgebra Φ n R) (triZeroSubalgebra Φ n R)ᵐᵒᵖ M where
  smul_comm x y m := by
    obtain ⟨y, rfl⟩ := op_surjective y
    rw [Subalgebra.smul_def, triZero_op_smul, triZero_op_smul, Subalgebra.smul_def]
    exact smul_comm (x : upperTriangularSubalgebra Φ n R)
      (op (y : upperTriangularSubalgebra Φ n R)) m
/-- Scalar-tower compatibility between `Φ` and the scoped `T_n^0(R)ᵐᵒᵖ` action on `M`. -/
scoped instance instIsScalarTowerMulOpposite :
    IsScalarTower Φ (triZeroSubalgebra Φ n R)ᵐᵒᵖ M where
  smul_assoc c y m := by
    obtain ⟨y, rfl⟩ := op_surjective y
    have hc : c • (op y : (triZeroSubalgebra Φ n R)ᵐᵒᵖ) = op (c • y) := rfl
    rw [hc, triZero_op_smul, triZero_op_smul, Subalgebra.coe_smul, op_smul, smul_assoc]
end BimoduleCompat

section DerivationRestrict
variable {Φ n R M : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
  [AddCommGroup M] [Module Φ M] [Module (upperTriangularSubalgebra Φ n R) M]
  [Module (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ M]
/-- Restricting a `T_n(R)`-bimodule derivation to `T_n^0(R)` yields a `TauCeti.BimoduleDerivation`
from `T_n^0(R)` into `M`. -/
def bimoduleDerivationRestrictTriZero
    (D : TauCeti.BimoduleDerivation Φ (upperTriangularSubalgebra Φ n R) M) :
    TauCeti.BimoduleDerivation Φ (triZeroSubalgebra Φ n R) M where
  toLinearMap := D.toLinearMap.comp (triZeroSubalgebra Φ n R).val.toLinearMap
  map_one_eq_zero' := by simp [D.map_one_eq_zero]
  leibniz' a b := by
    change D ((a : upperTriangularSubalgebra Φ n R) * b) = _
    rw [D.leibniz, ← Subalgebra.smul_def, ← triZero_op_smul]; rfl
@[simp, grind =] theorem bimoduleDerivationRestrictTriZero_apply
    (D : TauCeti.BimoduleDerivation Φ (upperTriangularSubalgebra Φ n R) M)
    (a : triZeroSubalgebra Φ n R) : bimoduleDerivationRestrictTriZero D a = D a := rfl
end DerivationRestrict
end TriZeroBimodule
end DiagPhiAndTriZero

/-! ### 5. Root weights, `Diag(R)`, Peirce pieces, and the `\Gamma`-grading of `T_n(R)` -/
section PeirceAndRootGrading
section RootWeight
variable {n : Type*} [DecidableEq n]
/-- Root weight `\omega_i - \omega_j` in `\Gamma = n \to \mathbb{Z}`. -/
def rootWeight (i j : n) : n → ℤ := Pi.single i (1 : ℤ) - Pi.single j 1

theorem rootWeight_def (i j : n) : rootWeight i j = Pi.single i (1 : ℤ) - Pi.single j 1 := rfl
@[simp, grind =] theorem rootWeight_self (i : n) : rootWeight i i = 0 := by simp [rootWeight]
theorem rootWeight_add (i j k : n) : rootWeight i j + rootWeight j k = rootWeight i k := by
  simp only [rootWeight]; abel
theorem rootWeight_neg (i j : n) : -rootWeight i j = rootWeight j i := by
  simp only [rootWeight]; abel
theorem rootWeight_apply (i j k : n) :
    rootWeight i j k = (if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0) := by
  simp [rootWeight, Pi.single_apply]
@[simp, grind =] theorem rootWeight_eq_zero_iff {i j : n} : rootWeight i j = 0 ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact rootWeight_self i⟩
  by_contra hne; have hi := congr_fun h i; simp [rootWeight_apply, hne] at hi

/-- Distinct ordered pairs `(i, j)` with `i ≠ j` have distinct root weights. -/
theorem rootWeight_inj_of_ne {i j i' j' : n} (hij : i ≠ j) (h : rootWeight i j = rootWeight i' j') :
    i = i' ∧ j = j' := by
  have hi := congr_fun h i; have hj := congr_fun h j
  simp only [rootWeight_apply, ite_true, hij, hij.symm, ite_false, sub_zero, zero_sub] at hi hj
  split_ifs at hi hj <;> first | exact ⟨‹_›, ‹_›⟩ | omega

/-- Equality characterization for two root weights `\omega_i - \omega_j`. -/
theorem rootWeight_eq_iff {i j i' j' : n} :
    rootWeight i j = rootWeight i' j' ↔ (i = j ∧ i' = j') ∨ (i = i' ∧ j = j') := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  by_cases hij : i = j
  · subst hij; rw [rootWeight_self, eq_comm, rootWeight_eq_zero_iff] at h; exact Or.inl ⟨rfl, h⟩
  · exact Or.inr (rootWeight_inj_of_ne hij h)

end RootWeight

section Semiring
variable (Φ n R : Type*) [CommSemiring Φ] [Fintype n] [LinearOrder n] [Semiring R] [Algebra Φ R]

private def entryZeroSubmodule (i j : n) : Submodule Φ (upperTriangularSubalgebra Φ n R) where
  carrier := {M | M.1 i j = 0}
  zero_mem' := rfl
  add_mem' {a b} (ha : a.1 i j = 0) (hb : b.1 i j = 0) := by
    change (a + b).1 i j = 0; rw [Subalgebra.coe_add, Matrix.add_apply, ha, hb, add_zero]
  smul_mem' c {a} (ha : a.1 i j = 0) := by
    change (c • a).1 i j = 0; rw [Subalgebra.coe_smul, Matrix.smul_apply, ha, smul_zero]

/-- The `Φ`-subalgebra `A_0 = \mathrm{Diag}(R)` of diagonal matrices inside `T_n(R)`. -/
def diagSubalgebra : Subalgebra Φ (upperTriangularSubalgebra Φ n R) where
  carrier := {M | ∀ i j : n, i ≠ j → M.1 i j = 0}
  mul_mem' {A B} hA hB i j hij := by
    rw [Subalgebra.coe_mul, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; rw [hB i j hij, mul_zero]
    · rw [hA i k hik, zero_mul]
  add_mem' {A B} hA hB i j hij := by
    rw [Subalgebra.coe_add, Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  algebraMap_mem' r i j hij := by simp [algebraMap_matrix_apply, hij]

theorem diagSubalgebra_def :
    (diagSubalgebra Φ n R : Set (upperTriangularSubalgebra Φ n R)) =
      {M | ∀ i j : n, i ≠ j → M.1 i j = 0} := rfl

variable {Φ n R}
@[simp, grind =] theorem mem_diagSubalgebra {M : upperTriangularSubalgebra Φ n R} :
    M ∈ diagSubalgebra Φ n R ↔ ∀ i j : n, i ≠ j → M.1 i j = 0 := Iff.rfl
theorem diagPhiSubalgebra_le_diagSubalgebra : diagPhiSubalgebra Φ n R ≤ diagSubalgebra Φ n R := by
  rintro M ⟨d, hd⟩ i j hij; rw [hd, diagonal_apply_ne _ hij]
theorem diagonal_mem_diagSubalgebra (d : n → R) :
    (⟨diagonal d, diagonal_mem_upperTriangularSubalgebra d⟩ :
      upperTriangularSubalgebra Φ n R) ∈ diagSubalgebra Φ n R :=
  fun _ _ hij ↦ diagonal_apply_ne d hij
theorem triSingle_diag_mem_diagSubalgebra (i : n) (r : R) :
    triSingle Φ (le_refl i) r ∈ diagSubalgebra Φ n R :=
  fun a b hab ↦ single_apply_of_ne i i r a b fun ⟨hai, hbi⟩ ↦ hab (hai.symm.trans hbi)
theorem diagSubalgebra_eq_sum_triSingle {M : upperTriangularSubalgebra Φ n R}
    (hM : M ∈ diagSubalgebra Φ n R) : M = ∑ i : n, triSingle Φ (le_refl i) (M.1 i i) := by
  apply Subtype.ext; rw [coe_sum_tri]; ext a b; rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab; rw [Finset.sum_eq_single a] <;> simp +contextual
  · rw [hM a b hab, Finset.sum_eq_zero]
    intro i _; exact single_apply_of_ne i i (M.1 i i) a b fun ⟨hai, hbi⟩ ↦ hab (hai.symm.trans hbi)

variable (Φ n R)

/-- The `(i, j)` Peirce component `e_i T_n(R) e_j` as a `Φ`-submodule of `T_n(R)`. -/
def peircePiece (i j : n) : Submodule Φ (upperTriangularSubalgebra Φ n R) where
  carrier := {M | ∀ a b : n, (a ≠ i ∨ b ≠ j) → M.1 a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB a b hab := by
    rw [Subalgebra.coe_add, Matrix.add_apply, hA a b hab, hB a b hab, add_zero]
  smul_mem' c M hM a b hab := by
    rw [Subalgebra.coe_smul, Matrix.smul_apply, hM a b hab, smul_zero]

theorem peircePiece_def (i j : n) :
    (peircePiece Φ n R i j : Set (upperTriangularSubalgebra Φ n R)) =
      {M | ∀ a b : n, (a ≠ i ∨ b ≠ j) → M.1 a b = 0} := rfl

variable {Φ n R}
@[simp, grind =] theorem mem_peircePiece {i j : n} {M : upperTriangularSubalgebra Φ n R} :
    M ∈ peircePiece Φ n R i j ↔ ∀ a b : n, (a ≠ i ∨ b ≠ j) → M.1 a b = 0 := Iff.rfl
theorem triSingle_mem_peircePiece {i j : n} (hij : i ≤ j) (r : R) :
    triSingle Φ hij r ∈ peircePiece Φ n R i j :=
  fun a b hab ↦ single_apply_of_ne i j r a b (by tauto)

/-- Characterization of `peircePiece Φ n R i j` via `e_i M e_j = M`. -/
theorem mem_peircePiece_iff_diagIdem {i j : n} {M : upperTriangularSubalgebra Φ n R} :
    M ∈ peircePiece Φ n R i j ↔ diagIdem Φ R i * M * diagIdem Φ R j = M := by
  refine ⟨fun hM ↦ Subtype.ext ?_, fun hM a b hab ↦ ?_⟩
  · rw [Subalgebra.coe_mul, Subalgebra.coe_mul, diagIdem_mul_coe_mul_diagIdem]; ext a b
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [single_apply_of_ne i j (M.1 i j) a b h, hM a b (by tauto)]
  · rw [← hM, Subalgebra.coe_mul, Subalgebra.coe_mul, diagIdem_mul_coe_mul_diagIdem]
    exact single_apply_of_ne i j (M.1 i j) a b (by tauto)

/-- When `i ≤ j`, `peircePiece Φ n R i j` consists of the matrix units `e_{ij}(r)`. -/
theorem peircePiece_of_le {i j : n} (hij : i ≤ j) {M : upperTriangularSubalgebra Φ n R} :
    M ∈ peircePiece Φ n R i j ↔ ∃ r : R, M = triSingle Φ hij r := by
  refine ⟨fun hM ↦ ⟨M.1 i j, ?_⟩, fun ⟨r, hr⟩ ↦ hr ▸ triSingle_mem_peircePiece hij r⟩
  have hm := mem_peircePiece_iff_diagIdem.mp hM
  rw [diagIdem_mul_mul_diagIdem_of_le M hij] at hm; exact hm.symm

/-- When `j < i`, `peircePiece Φ n R i j` is trivial (`⊥`). -/
theorem peircePiece_of_gt {i j : n} (hji : j < i) : peircePiece Φ n R i j = ⊥ := by
  rw [eq_bot_iff]; intro M hM
  rw [Submodule.mem_bot, ← mem_peircePiece_iff_diagIdem.mp hM,
    diagIdem_mul_mul_diagIdem_of_lt M hji]

/-- Peirce multiplication compatibility: `(e_i A e_j)(e_j A e_k) ⊆ e_i A e_k`. -/
theorem peircePiece_mul_le {i j k : n} {x y : upperTriangularSubalgebra Φ n R}
    (hx : x ∈ peircePiece Φ n R i j) (hy : y ∈ peircePiece Φ n R j k) :
    x * y ∈ peircePiece Φ n R i k := by
  intro a b hab; rw [Subalgebra.coe_mul, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l = j
  · subst hl; rcases hab with ha | hb
    · rw [hx a l (Or.inl ha), zero_mul]
    · rw [hy l b (Or.inr hb), mul_zero]
  · rw [hx a l (Or.inr hl), zero_mul]

/-- Orthogonal Peirce pieces vanish under multiplication when inner indices disagree. -/
theorem peircePiece_mul_eq_zero_of_ne {i j j' k : n} (hjj' : j ≠ j')
    {x y : upperTriangularSubalgebra Φ n R} (hx : x ∈ peircePiece Φ n R i j)
    (hy : y ∈ peircePiece Φ n R j' k) : x * y = 0 := by
  apply Subtype.ext; ext a b
  rw [Subalgebra.coe_mul, Matrix.mul_apply, Subalgebra.coe_zero, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hlj : l = j
  · subst hlj; rw [hy l b (Or.inl hjj'), mul_zero]
  · rw [hx a l (Or.inr hlj), zero_mul]

/-- The Peirce submodules span `T_n(R)`. -/
theorem iSup_peircePiece_eq_top : (⨆ p : n × n, peircePiece Φ n R p.1 p.2) = ⊤ := by
  rw [eq_top_iff]; intro M _; rw [eq_sum_triSingle M]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  split_ifs with hij
  · exact le_iSup (fun p : n × n ↦ peircePiece Φ n R p.1 p.2) (i, j)
      (triSingle_mem_peircePiece hij (M.1 i j))
  · exact Submodule.zero_mem _

/-- The Peirce submodules are independent in `T_n(R)`. -/
theorem iSupIndep_peircePiece : iSupIndep (fun p : n × n ↦ peircePiece Φ n R p.1 p.2) := by
  rw [iSupIndep_def]; intro p; rw [Submodule.disjoint_def]; intro x hx hy
  have hle : (⨆ (q : n × n) (_ : q ≠ p), peircePiece Φ n R q.1 q.2) ≤
      entryZeroSubmodule Φ n R p.1 p.2 := by
    refine iSup₂_le fun q hqp M hM ↦ hM p.1 p.2 ?_
    rw [ne_eq, Prod.ext_iff, not_and_or] at hqp; exact hqp.imp Ne.symm Ne.symm
  apply Subtype.ext; ext a b
  by_cases hab : a = p.1 ∧ b = p.2
  · rcases hab with ⟨rfl, rfl⟩; exact hle hy
  · rw [not_and_or] at hab; exact hx a b hab

variable (Φ n R)

/-- The `\Gamma`-graded component `A_\alpha` of `T_n(R)` for `\alpha \in \Gamma = n \to \mathbb{Z}`:
`A_0 = \mathrm{Diag}(R)`, `A_{\omega_i - \omega_j} = e_i T_n(R) e_j` (`i < j`), and `⊥`
elsewhere. -/
def rootPiece (α : n → ℤ) : Submodule Φ (upperTriangularSubalgebra Φ n R) :=
  ⨆ (p : n × n) (_ : rootWeight p.1 p.2 = α), peircePiece Φ n R p.1 p.2

theorem rootPiece_def (α : n → ℤ) :
    rootPiece Φ n R α =
      ⨆ (p : n × n) (_ : rootWeight p.1 p.2 = α), peircePiece Φ n R p.1 p.2 := rfl

variable {Φ n R}
@[simp, grind =] theorem mem_rootPiece {α : n → ℤ} {M : upperTriangularSubalgebra Φ n R} :
    M ∈ rootPiece Φ n R α ↔ ∀ i j : n, rootWeight i j ≠ α → M.1 i j = 0 := by
  refine ⟨fun hM i j hij ↦ ?_, fun hM ↦ ?_⟩
  · have hle : rootPiece Φ n R α ≤ entryZeroSubmodule Φ n R i j := by
      refine iSup₂_le fun p hp ↦ fun N hN ↦ hN i j ?_
      by_contra hcon; rw [not_or, not_not, not_not] at hcon; exact hij (hcon.1 ▸ hcon.2 ▸ hp)
    exact hle hM
  · rw [eq_sum_triSingle M]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    split_ifs with hij
    · by_cases hw : rootWeight i j = α
      · exact Submodule.mem_iSup_of_mem (i, j)
          (Submodule.mem_iSup_of_mem hw (triSingle_mem_peircePiece hij (M.1 i j)))
      · rw [hM i j hw, triSingle_zero]; exact Submodule.zero_mem _
    · exact Submodule.zero_mem _

theorem peircePiece_le_rootPiece (i j : n) :
    peircePiece Φ n R i j ≤ rootPiece Φ n R (rootWeight i j) :=
  fun _ hM ↦ Submodule.mem_iSup_of_mem (i, j) (Submodule.mem_iSup_of_mem rfl hM)

/-- The degree-`0` piece `A_0` of the root grading is `diagSubalgebra Φ n R`. -/
theorem rootPiece_zero_eq_diagSubalgebra :
    rootPiece Φ n R 0 = (diagSubalgebra Φ n R).toSubmodule := by
  ext M; simp [mem_rootPiece, mem_diagSubalgebra, rootWeight_eq_zero_iff]

/-- For `i ≠ j`, the `(\omega_i - \omega_j)`-piece is `peircePiece Φ n R i j`. -/
theorem rootPiece_rootWeight_of_ne {i j : n} (hij : i ≠ j) :
    rootPiece Φ n R (rootWeight i j) = peircePiece Φ n R i j := by
  ext M; simp only [mem_rootPiece, mem_peircePiece, ne_eq, rootWeight_eq_iff]
  refine ⟨fun h a b hab ↦ h a b ?_, fun h a b hab ↦ h a b (by tauto)⟩
  rintro (⟨rfl, heq⟩ | ⟨rfl, rfl⟩)
  · exact hij heq
  · exact hab.elim (· rfl) (· rfl)

namespace RootGrading
/-- Scoped multiplicative grading instance `SetLike.GradedMonoid (rootPiece Φ n R)`. -/
scoped instance instGradedMonoidRootPiece : SetLike.GradedMonoid (rootPiece Φ n R) where
  one_mem := by
    rw [rootPiece_zero_eq_diagSubalgebra, Subalgebra.mem_toSubmodule]
    exact (diagSubalgebra Φ n R).one_mem
  mul_mem {α β x y} hx hy := by
    rw [mem_rootPiece] at hx hy ⊢; intro i k hik
    rw [Subalgebra.coe_mul, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h1 : rootWeight i l = α
    · exact (hy l k fun h2 ↦ hik (by rw [← rootWeight_add i l k, h1, h2])).symm ▸ mul_zero _
    · rw [hx i l h1, zero_mul]
end RootGrading

/-- The root-graded components span `T_n(R)`. -/
theorem iSup_rootPiece_eq_top : (⨆ α : n → ℤ, rootPiece Φ n R α) = ⊤ := by
  rw [eq_top_iff, ← iSup_peircePiece_eq_top]
  exact iSup_le fun p ↦ (peircePiece_le_rootPiece p.1 p.2).trans (le_iSup _ (rootWeight p.1 p.2))

/-- The root-graded components are independent in `T_n(R)`. -/
theorem iSupIndep_rootPiece : iSupIndep (rootPiece Φ n R) := by
  rw [iSupIndep_def]; intro α; rw [Submodule.disjoint_def]; intro x hx hy
  apply Subtype.ext; ext i j
  by_cases hw : rootWeight i j = α
  · exact (iSup₂_le fun β hβα M hM ↦ (mem_rootPiece.mp hM) i j (hw.symm ▸ hβα.symm) :
      (⨆ (β : n → ℤ) (_ : β ≠ α), rootPiece Φ n R β) ≤ entryZeroSubmodule Φ n R i j) hy
  · exact (mem_rootPiece.mp hx) i j hw
end Semiring

section Ring
variable {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
theorem mem_diagSubalgebra_iff_mem_diagonalSubring {M : upperTriangularSubalgebra Φ n R} :
    M ∈ diagSubalgebra Φ n R ↔ M.1 ∈ diagonalSubring n R := by
  rw [mem_diagSubalgebra, mem_diagonalSubring]
/-- Internal direct-sum decomposition `T_n(R) ≃ \bigoplus_{(i, j)} e_i T_n(R) e_j`. -/
theorem directSum_isInternal_peircePiece :
    DirectSum.IsInternal (fun p : n × n ↦ peircePiece Φ n R p.1 p.2) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    iSupIndep_peircePiece iSup_peircePiece_eq_top
/-- Internal direct-sum decomposition `T_n(R) ≃ \bigoplus_{\alpha \in \Gamma} A_\alpha`. -/
theorem directSum_isInternal_rootPiece : DirectSum.IsInternal (rootPiece Φ n R) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    iSupIndep_rootPiece iSup_rootPiece_eq_top
namespace RootGrading
/-- Scoped decomposition instance for `rootPiece Φ n R`. -/
noncomputable scoped instance instDecompositionRootPiece :
    DirectSum.Decomposition (rootPiece Φ n R) :=
  directSum_isInternal_rootPiece.chooseDecomposition
/-- Scoped `GradedAlgebra` instance for `T_n(R)` under `rootPiece Φ n R`. -/
noncomputable scoped instance instGradedAlgebraRootPiece : GradedAlgebra (rootPiece Φ n R) where
  toGradedMonoid := instGradedMonoidRootPiece
  toDecomposition := instDecompositionRootPiece
end RootGrading
end Ring
end PeirceAndRootGrading

/-! ### 6. Corner and diagonal entry projections `T_n(R) →ₐ[Φ] R` (Section 3 Remark) -/
section CornerProjection
section Semiring
variable (Φ : Type*) {n : Type*} (R : Type*) [CommSemiring Φ] [Fintype n] [LinearOrder n]
  [Semiring R] [Algebra Φ R]
/-- Projection onto the `(i, i)` diagonal entry `M ↦ M_{ii}` as `T_n(R) →ₐ[Φ] R`. -/
def diagEntryAlgHom (i : n) : upperTriangularSubalgebra Φ n R →ₐ[Φ] R where
  toFun M := M.1 i i
  map_one' := Matrix.one_apply_eq i
  map_mul' A B := mul_apply_diag_of_isUpperTriangular A.2 B.2 i
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by simp [algebraMap_matrix_apply]

theorem diagEntryAlgHom_def (i : n) (M : upperTriangularSubalgebra Φ n R) :
    diagEntryAlgHom Φ R i M = M.1 i i := rfl
@[simp, grind =] theorem diagEntryAlgHom_apply (i : n) (M : upperTriangularSubalgebra Φ n R) :
    diagEntryAlgHom Φ R i M = M.1 i i := rfl
theorem diagEntryAlgHom_surjective (i : n) : Function.Surjective (diagEntryAlgHom Φ R i) :=
  fun r ↦ ⟨triSingle Φ (le_refl i) r, by simp⟩
@[grind =] theorem diagEntryAlgHom_triSingle_same (i : n) (r : R) :
    diagEntryAlgHom Φ R i (triSingle Φ (le_refl i) r) = r := by simp
theorem diagEntryAlgHom_triSingle_of_ne {i a b : n} (hab : a ≤ b) (h : a ≠ i ∨ b ≠ i) (r : R) :
    diagEntryAlgHom Φ R i (triSingle Φ hab r) = 0 := by
  rw [diagEntryAlgHom_apply, coe_triSingle]; exact single_apply_of_ne a b r i i (by tauto)

variable (n)

/-- The top-left corner projection `p : T_n(R) →ₐ[Φ] R`, sending `M ↦ M_{⊥, ⊥}`. -/
def topLeftAlgHom [OrderBot n] : upperTriangularSubalgebra Φ n R →ₐ[Φ] R :=
  diagEntryAlgHom Φ R (⊥ : n)

theorem topLeftAlgHom_def [OrderBot n] (M : upperTriangularSubalgebra Φ n R) :
    topLeftAlgHom Φ n R M = M.1 ⊥ ⊥ := rfl
@[simp, grind =] theorem topLeftAlgHom_apply [OrderBot n] (M : upperTriangularSubalgebra Φ n R) :
    topLeftAlgHom Φ n R M = M.1 ⊥ ⊥ := rfl
theorem topLeftAlgHom_surjective [OrderBot n] : Function.Surjective (topLeftAlgHom Φ n R) :=
  diagEntryAlgHom_surjective Φ R ⊥
@[grind =] theorem topLeftAlgHom_triSingle_bot [OrderBot n] (r : R) :
    topLeftAlgHom Φ n R (triSingle Φ (le_refl (⊥ : n)) r) = r :=
  diagEntryAlgHom_triSingle_same Φ R ⊥ r

end Semiring

section Ring
variable {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

theorem diagEntryAlgHom_eq_zero_of_mem_strictUpperIdeal (i : n)
    {M : upperTriangularSubalgebra Φ n R} (hM : M ∈ strictUpperIdeal Φ n R) :
    diagEntryAlgHom Φ R i M = 0 := diag_apply_eq_zero_of_mem_strictUpperIdeal hM i

/-- The intersection of the two-sided kernels of all diagonal projections equals `S_n(R)`. -/
theorem iInf_twoSidedKer_diagEntryAlgHom :
    (⨅ i : n, TwoSidedIdeal.ker (diagEntryAlgHom Φ R i)) = strictUpperIdeal Φ n R := by
  ext M; rw [TwoSidedIdeal.mem_iInf]
  simp only [TwoSidedIdeal.mem_ker, diagEntryAlgHom_apply]
  exact strictUpperIdeal_iff_diag_eq_zero.symm
end Ring
end CornerProjection

/-! ### 7. Nontrivial and non-commutative witnesses -/
section Witnesses

private lemma exists_lt_of_nontrivial {n : Type*} [LinearOrder n] [Nontrivial n] :
    ∃ i j : n, i < j := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne n
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h⟩
  · exact ⟨b, a, h⟩

/-- When `2 ≤ Fintype.card n` and `R` is nontrivial, `S_n(R)` is nonzero (`≠ ⊥`). -/
theorem strictUpperIdeal_ne_bot {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n]
    [Ring R] [Nontrivial R] [Algebra Φ R] (hcard : 2 ≤ Fintype.card n) :
    strictUpperIdeal Φ n R ≠ ⊥ := by
  have hn : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_lt_of_nontrivial (n := n)
  intro hbot
  have hmem : triSingle Φ hij.le (1 : R) ∈ (⊥ : TwoSidedIdeal (upperTriangularSubalgebra Φ n R)) :=
    hbot ▸ triSingle_mem_strictUpperIdeal hij (1 : R)
  rw [TwoSidedIdeal.mem_bot] at hmem
  have hij_eq := congr_fun (congr_fun (congrArg Subtype.val hmem) i) j; simp at hij_eq

/-- When `n` is nonempty and `R` is nontrivial, `S_n(R)` is proper (`≠ ⊤`). -/
theorem strictUpperIdeal_ne_top {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n]
    [Nonempty n] [Ring R] [Nontrivial R] [Algebra Φ R] :
    strictUpperIdeal Φ n R ≠ ⊤ := by
  obtain ⟨i⟩ := ‹Nonempty n›; intro htop
  have h1 : (1 : upperTriangularSubalgebra Φ n R) ∈ strictUpperIdeal Φ n R :=
    htop ▸ TwoSidedIdeal.mem_top _
  have h0 := diag_apply_eq_zero_of_mem_strictUpperIdeal h1 i; simp at h0

/-- When `2 ≤ Fintype.card n` and `R` is nontrivial, `\mathrm{Diag}(\Phi) < T_n^0(R)`. -/
theorem diagPhiSubalgebra_lt_triZeroSubalgebra {Φ n R : Type*} [CommRing Φ] [Fintype n]
    [LinearOrder n] [Ring R] [Nontrivial R] [Algebra Φ R] (hcard : 2 ≤ Fintype.card n) :
    diagPhiSubalgebra Φ n R < triZeroSubalgebra Φ n R := by
  have hn : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_lt_of_nontrivial (n := n)
  refine lt_of_le_of_ne diagPhiSubalgebra_le_triZeroSubalgebra fun heq ↦ ?_
  have hmem : triSingle Φ hij.le (1 : R) ∈ diagPhiSubalgebra Φ n R :=
    heq ▸ triSingle_mem_triZeroSubalgebra_of_lt hij (1 : R)
  rcases hmem with ⟨d, hd⟩
  have hij_eq := congr_fun (congr_fun hd i) j
  rw [coe_triSingle, single_apply_same, diagonal_apply_ne _ hij.ne] at hij_eq
  exact one_ne_zero hij_eq

/-- Noncommutative witness: for `Φ = ℤ`, `n = Fin 2`, and `R = Matrix (Fin 2) (Fin 2) ℤ`,
`R` is noncommutative, `\mathrm{Diag}(\mathbb{Z}) < T_2^0(R) < T_2(R)`, `S_2(R) ≠ ⊥`, and
`S_2(R) ≠ ⊤`. -/
theorem noncomm_fin_two_matrix_int_witness :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A) ∧
      diagPhiSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) <
        triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ∧
      triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) < ⊤ ∧
      strictUpperIdeal ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ≠ ⊥ ∧
      strictUpperIdeal ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ≠ ⊤ := by
  refine ⟨⟨single 0 1 1, single 1 0 1, fun h ↦ ?_⟩,
    diagPhiSubalgebra_lt_triZeroSubalgebra (by decide : 2 ≤ Fintype.card (Fin 2)), ?_,
    strictUpperIdeal_ne_bot (by decide : 2 ≤ Fintype.card (Fin 2)), strictUpperIdeal_ne_top⟩
  · have h00 := congr_fun (congr_fun h 0) 0; simp at h00
  · refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    let x : upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) :=
      triSingle ℤ (le_refl (0 : Fin 2)) (single 0 1 (1 : ℤ))
    have hx : x ∈ triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) :=
      htop ▸ Algebra.mem_top
    rcases hx 0 with ⟨c, hc⟩
    have h01 := congr_fun (congr_fun hc 0) 1
    simp [x, algebraMap_matrix_apply] at h01

section BimoduleCheck
open scoped TriZeroBimodule

example {Φ n R M : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
    [AddCommGroup M] [Module Φ M] [Module (upperTriangularSubalgebra Φ n R) M]
    [Module (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ M]
    [SMulCommClass (upperTriangularSubalgebra Φ n R) (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ M]
    [IsScalarTower Φ (upperTriangularSubalgebra Φ n R) M]
    [IsScalarTower Φ (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ M] :
    Nonempty (TauCeti.BimoduleDerivation Φ (triZeroSubalgebra Φ n R) M) ∧
      Nonempty (Ring (TrivSqZeroExt (upperTriangularSubalgebra Φ n R) M)) ∧
      Nonempty (Ring (TrivSqZeroExt (triZeroSubalgebra Φ n R) M)) :=
  ⟨⟨{ toLinearMap := 0, map_one_eq_zero' := rfl, leibniz' := fun _ _ ↦ by simp }⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩⟩

example :
    IsScalarTower ℤ (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))ᵐᵒᵖ
      (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)) ∧
    Nonempty (Ring (TrivSqZeroExt (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))
      (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)))) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

end BimoduleCheck
end Witnesses
end Papers.arxiv_2509_17090
