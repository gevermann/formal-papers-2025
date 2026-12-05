module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Hays Whitlatch, "Counting
   Cholesky factorizations of the zero matrix over $\mathbb{F}_2$", arXiv:2512.12496,
   https://arxiv.org/abs/2512.12496. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sigma
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Cholesky Roots over $\mathbb{F}_2$ and Equinumerosity by Rank

This module formalizes Section 2 of *Counting Cholesky factorizations of the zero matrix over
$\mathbb{F}_2$* (`arXiv:2512.12496`) by Hays Whitlatch and Joshua Cooper in Lean with standard
axioms:
- Complex zero Cholesky uniqueness: over $\mathbb{C}$, $L L^* = 0$ implies $L = 0$, so the complex
  zero matrix has $0$ as its unique lower-triangular and upper-triangular Cholesky root.
- Cholesky roots and factorizations over commutative rings: `IsCholeskyRoot`,
  `HasCholeskyFactorization`, equivalence with the lower-triangular formulation $L L^T = M$,
  symmetry of factorizable matrices, and the finite set `choleskyRootFinset` over $\mathbb{F}_2$.
- Canonical finite sets over $\mathbb{F}_2$: $\mathcal{U}_n(r)$, $\mathcal{A}_n(r)$,
  $\mathcal{A}_n$, $\mathcal{B}_n(r)$, $\mathcal{B}_n$, $\mathcal{C}_n(r)$, and $\mathcal{C}_n$,
  their rank-sum decompositions, and Sylvester rank bounds forcing vanishing for $2r > n$.
- The involutive bijection $X \mapsto X + I_n$ between $\mathcal{B}_n$ and $\mathcal{A}_n$,
  yielding $|\mathcal{A}_n| = |\mathcal{B}_n|$.
- The principal-border block recurrence for $|\mathcal{B}_n(r)|$ and $|\mathcal{C}_n(r)|$, proving
  both equal the recursive sequence `zeroRootRankCount n r` and therefore $|\mathcal{B}_n(r)| =
  |\mathcal{C}_n(r)|$ and $|\mathcal{B}_n| = |\mathcal{C}_n|$ for all $n, r \in \mathbb{N}$,
  together with concrete benchmark evaluations at $n = 1$ and $n = 4$.

## Main declarations

- `eq_zero_of_mul_conjTranspose_eq_zero_complex`, `unique_complex_choleskyRoot_zero`: uniqueness of
  the zero Cholesky factorization over $\mathbb{C}$.
- `IsCholeskyRoot`, `HasCholeskyFactorization`,
  `hasCholeskyFactorization_iff_exists_lowerTriangular`, `IsCholeskyRoot.isSymm`,
  `choleskyRootFinset`: general Cholesky root and factorization definitions and finite-field API.
- `upperTriFinset`, `upperTriRankFinset`, `upperInvolutionRankFinset`, `upperInvolutionFinset`,
  `upperSqZeroRankFinset`, `upperSqZeroFinset`, `choleskyZeroRankFinset`, `choleskyZeroFinset`:
  canonical $\mathbb{F}_2$ matrix `Finset`s, membership equivalences, disjoint-union cardinality
  decompositions, and Sylvester rank vanishing.
- `add_one_sq_zmod_two`, `upperSqZeroEquivInvolution`,
  `card_upperInvolutionFinset_eq_card_upperSqZeroFinset`: involution $X \mapsto X + I_n$ and
  equinumerosity $|\mathcal{A}_n| = |\mathcal{B}_n|$.
- `zeroRootRankCount`, `card_upperSqZeroRankFinset_succ_succ`,
  `card_upperSqZeroRankFinset_eq_zeroRootRankCount`, `card_choleskyZeroRankFinset_succ_succ`,
  `card_choleskyZeroRankFinset_eq_zeroRootRankCount`,
  `card_upperSqZeroRankFinset_eq_card_choleskyZeroRankFinset`,
  `card_upperSqZeroFinset_eq_card_choleskyZeroFinset`: block-border recurrences and equinumerosity
  $|\mathcal{B}_n(r)| = |\mathcal{C}_n(r)|$.

## Source correspondence

- `main.tex`, Section 2 (`Cholesky Roots over \mathbb{F}_2`,
  lines 216–310):
  - Complex zero uniqueness (lines 225–229): `eq_zero_of_mul_conjTranspose_eq_zero_complex`,
    `unique_complex_choleskyRoot_zero`.
  - Definition `\label{roots}` (lines 233–235): `IsCholeskyRoot`, `HasCholeskyFactorization`,
    `hasCholeskyFactorization_iff_exists_lowerTriangular`, `IsCholeskyRoot.isSymm`,
    `choleskyRootFinset`.
  - Matrix families $\mathcal{U}_n(r), \mathcal{A}_n(r), \mathcal{A}_n, \mathcal{B}_n(r),
    \mathcal{B}_n, \mathcal{C}_n(r), \mathcal{C}_n$ (lines 240–249): `upperTriFinset`,
    `upperTriRankFinset`, `upperInvolutionRankFinset`, `upperInvolutionFinset`,
    `upperSqZeroRankFinset`, `upperSqZeroFinset`, `choleskyZeroRankFinset`, `choleskyZeroFinset`.
  - Observation `\label{obs:AandB}` (lines 250–255): `add_one_sq_zmod_two`,
    `upperSqZeroEquivInvolution`, `card_upperInvolutionFinset_eq_card_upperSqZeroFinset`.
  - Theorem `\label{thm:BandC}` (lines 257–310): `zeroRootRankCount`,
    `card_upperSqZeroRankFinset_succ_succ`, `card_upperSqZeroRankFinset_eq_zeroRootRankCount`,
    `card_choleskyZeroRankFinset_succ_succ`, `card_choleskyZeroRankFinset_eq_zeroRootRankCount`,
    `card_upperSqZeroRankFinset_eq_card_choleskyZeroRankFinset`,
    `card_upperSqZeroFinset_eq_card_choleskyZeroFinset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_12496

open Matrix

section ComplexUniqueness

/-- Over $\mathbb{C}$, if $L L^* = 0$ then $L = 0$, obtained by inspecting the diagonal entries
$(L L^*)_{i,i} = \sum_k |L_{i,k}|^2 = 0$. -/
theorem eq_zero_of_mul_conjTranspose_eq_zero_complex {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (h : L * Lᴴ = 0) : L = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  have hii : Complex.reAddGroupHom ((L * Lᴴ) i i) = 0 := by simp [h]
  rw [Matrix.mul_apply, map_sum] at hii
  have hterm : ∀ k : Fin n,
      Complex.reAddGroupHom (L i k * Lᴴ k i) = Complex.normSq (L i k) := fun k ↦ by
    rw [Complex.coe_reAddGroupHom, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re]
  simp_rw [hterm] at hii
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Complex.normSq_nonneg (L i k))] at hii
  exact Complex.normSq_eq_zero.mp (hii j (Finset.mem_univ j))

/-- Over $\mathbb{C}$, if $U^* U = 0$ then $U = 0$. -/
theorem eq_zero_of_conjTranspose_mul_eq_zero_complex {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (h : Uᴴ * U = 0) : U = 0 := by
  have h1 : Uᴴ * (Uᴴ)ᴴ = 0 := by simpa [Matrix.conjTranspose_conjTranspose] using h
  exact Matrix.conjTranspose_eq_zero.mp (eq_zero_of_mul_conjTranspose_eq_zero_complex h1)

/-- Over $\mathbb{C}$, the zero matrix has $0$ as its unique lower-triangular Cholesky factor
($L L^* = 0$) and its unique upper-triangular Cholesky root ($U^* U = 0$). -/
theorem unique_complex_choleskyRoot_zero {n : ℕ} :
    (∀ L : Matrix (Fin n) (Fin n) ℂ, L.IsLowerTriangular ∧ L * Lᴴ = 0 ↔ L = 0) ∧
      (∀ U : Matrix (Fin n) (Fin n) ℂ, U.IsUpperTriangular ∧ Uᴴ * U = 0 ↔ U = 0) := by
  refine ⟨fun L ↦ ⟨fun h ↦ eq_zero_of_mul_conjTranspose_eq_zero_complex h.2, ?_⟩,
    fun U ↦ ⟨fun h ↦ eq_zero_of_conjTranspose_mul_eq_zero_complex h.2, ?_⟩⟩
  · rintro rfl
    exact ⟨Matrix.blockTriangular_zero, by simp⟩
  · rintro rfl
    exact ⟨Matrix.blockTriangular_zero, by simp⟩

end ComplexUniqueness

section CholeskyRootDefs

variable {n : ℕ} {R : Type*} [CommRing R]

/-- An upper-triangular matrix $U$ over a commutative ring $R$ is a Cholesky root of $M$ when
$U^T U = M$. -/
def IsCholeskyRoot (M U : Matrix (Fin n) (Fin n) R) : Prop :=
  U.IsUpperTriangular ∧ Uᵀ * U = M

/-- Definitional unfolding of `IsCholeskyRoot`. -/
theorem isCholeskyRoot_def (M U : Matrix (Fin n) (Fin n) R) :
    IsCholeskyRoot M U ↔ U.IsUpperTriangular ∧ Uᵀ * U = M := Iff.rfl

/-- Characterization of `IsCholeskyRoot` in terms of upper triangularity and $U^T U = M$. -/
@[simp, grind =]
theorem isCholeskyRoot_iff {M U : Matrix (Fin n) (Fin n) R} :
    IsCholeskyRoot M U ↔ U.IsUpperTriangular ∧ Uᵀ * U = M := Iff.rfl

/-- A matrix $M$ over a commutative ring $R$ has a Cholesky factorization if it admits an
upper-triangular Cholesky root $U$ with $U^T U = M$. -/
def HasCholeskyFactorization (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) R, IsCholeskyRoot M U

/-- Definitional unfolding of `HasCholeskyFactorization`. -/
theorem hasCholeskyFactorization_def (M : Matrix (Fin n) (Fin n) R) :
    HasCholeskyFactorization M ↔ ∃ U : Matrix (Fin n) (Fin n) R, IsCholeskyRoot M U := Iff.rfl

/-- Characterization of `HasCholeskyFactorization` via existence of a Cholesky root. -/
@[simp, grind =]
theorem hasCholeskyFactorization_iff {M : Matrix (Fin n) (Fin n) R} :
    HasCholeskyFactorization M ↔ ∃ U : Matrix (Fin n) (Fin n) R, U.IsUpperTriangular ∧ Uᵀ * U = M :=
  Iff.rfl

/-- Existence of an upper-triangular Cholesky root $U$ ($U^T U = M$) is equivalent to existence of
a lower-triangular factor $L$ ($L L^T = M$), via $L = U^T$. -/
theorem hasCholeskyFactorization_iff_exists_lowerTriangular (M : Matrix (Fin n) (Fin n) R) :
    HasCholeskyFactorization M ↔
      ∃ L : Matrix (Fin n) (Fin n) R, L.IsLowerTriangular ∧ L * Lᵀ = M := by
  constructor
  · rintro ⟨U, hU, hmul⟩
    refine ⟨Uᵀ, fun i j hij ↦ hU hij, ?_⟩
    simpa [Matrix.transpose_transpose] using hmul
  · rintro ⟨L, hL, hmul⟩
    refine ⟨Lᵀ, fun i j hij ↦ hL hij, ?_⟩
    simpa [Matrix.transpose_transpose] using hmul

/-- Any matrix admitting a Cholesky root is symmetric. -/
theorem IsCholeskyRoot.isSymm {M U : Matrix (Fin n) (Fin n) R} (h : IsCholeskyRoot M U) :
    M.IsSymm := by
  rw [← h.2, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Any matrix admitting a Cholesky factorization is symmetric. -/
theorem HasCholeskyFactorization.isSymm {M : Matrix (Fin n) (Fin n) R}
    (h : HasCholeskyFactorization M) : M.IsSymm := by
  obtain ⟨U, hU⟩ := h
  exact hU.isSymm

/-- The finite set of all Cholesky roots of $M$ over $\mathbb{F}_2$. -/
noncomputable def choleskyRootFinset (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := by
  classical
  exact Finset.univ.filter fun U ↦ IsCholeskyRoot M U

/-- Definitional unfolding of `choleskyRootFinset`. -/
theorem choleskyRootFinset_def (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    choleskyRootFinset n M =
      @Finset.filter _ (fun U ↦ IsCholeskyRoot M U) (Classical.decPred _) Finset.univ := by
  classical
  ext U
  simp [choleskyRootFinset]

/-- Membership in `choleskyRootFinset` characterizes Cholesky roots of $M$ over
$\mathbb{F}_2$. -/
@[simp, grind =]
theorem mem_choleskyRootFinset {n : ℕ} {M U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ choleskyRootFinset n M ↔ U.IsUpperTriangular ∧ Uᵀ * U = M := by
  classical
  simp [choleskyRootFinset]

/-- Membership in `choleskyRootFinset` stated in terms of `IsCholeskyRoot`. -/
theorem mem_choleskyRootFinset_iff_isCholeskyRoot {n : ℕ}
    {M U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ choleskyRootFinset n M ↔ IsCholeskyRoot M U :=
  mem_choleskyRootFinset

end CholeskyRootDefs

section CanonicalFinsets

/-- The finite set of all $n \times n$ upper-triangular matrices over $\mathbb{F}_2$. -/
noncomputable def upperTriFinset (n : ℕ) : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := by
  classical
  exact Finset.univ.filter fun U ↦ U.IsUpperTriangular

/-- Definitional unfolding of `upperTriFinset`. -/
theorem upperTriFinset_def (n : ℕ) :
    upperTriFinset n =
      @Finset.filter _ (fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦ U.IsUpperTriangular)
        (Classical.decPred _) Finset.univ := by
  classical
  ext U
  simp [upperTriFinset]

/-- Membership in `upperTriFinset`. -/
@[simp, grind =]
theorem mem_upperTriFinset {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ upperTriFinset n ↔ U.IsUpperTriangular := by
  classical
  simp [upperTriFinset]

/-- The finite set $\mathcal{U}_n(r)$ of $n \times n$ upper-triangular matrices of rank $r$ over
$\mathbb{F}_2$. -/
noncomputable def upperTriRankFinset (n r : ℕ) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := by
  classical
  exact Finset.univ.filter fun U ↦ U.IsUpperTriangular ∧ U.rank = r

/-- Definitional unfolding of `upperTriRankFinset`. -/
theorem upperTriRankFinset_def (n r : ℕ) :
    upperTriRankFinset n r =
      @Finset.filter _
        (fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦ U.IsUpperTriangular ∧ U.rank = r)
        (Classical.decPred _) Finset.univ := by
  classical
  ext U
  simp [upperTriRankFinset]

/-- Membership in $\mathcal{U}_n(r)$. -/
@[simp, grind =]
theorem mem_upperTriRankFinset {n r : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ upperTriRankFinset n r ↔ U.IsUpperTriangular ∧ U.rank = r := by
  classical
  simp [upperTriRankFinset]

/-- The finite set $\mathcal{A}_n(r)$ of $n \times n$ upper-triangular involutions of rank $r$
over $\mathbb{F}_2$. -/
noncomputable def upperInvolutionRankFinset (n r : ℕ) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := by
  classical
  exact (upperTriRankFinset n r).filter fun U ↦ U ^ 2 = 1

/-- Definitional unfolding of `upperInvolutionRankFinset`. -/
theorem upperInvolutionRankFinset_def (n r : ℕ) :
    upperInvolutionRankFinset n r =
      @Finset.filter _ (fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦ U ^ 2 = 1)
        (Classical.decPred _) (upperTriRankFinset n r) := by
  classical
  ext U
  simp [upperInvolutionRankFinset]

/-- Membership in $\mathcal{A}_n(r)$. -/
@[simp, grind =]
theorem mem_upperInvolutionRankFinset {n r : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ upperInvolutionRankFinset n r ↔ U.IsUpperTriangular ∧ U.rank = r ∧ U ^ 2 = 1 := by
  classical
  simp [upperInvolutionRankFinset, and_assoc]

/-- The finite set $\mathcal{A}_n = \bigcup_{0 \le r \le n} \mathcal{A}_n(r)$ of $n \times n$
upper-triangular involutions over $\mathbb{F}_2$. -/
noncomputable def upperInvolutionFinset (n : ℕ) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  (Finset.range (n + 1)).biUnion (upperInvolutionRankFinset n)

/-- Definitional unfolding of `upperInvolutionFinset`. -/
theorem upperInvolutionFinset_def (n : ℕ) :
    upperInvolutionFinset n = (Finset.range (n + 1)).biUnion (upperInvolutionRankFinset n) := by
  rw [upperInvolutionFinset]

/-- Membership in $\mathcal{A}_n$. -/
@[simp, grind =]
theorem mem_upperInvolutionFinset {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ upperInvolutionFinset n ↔ U.IsUpperTriangular ∧ U ^ 2 = 1 := by
  simp only [upperInvolutionFinset, Finset.mem_biUnion, Finset.mem_range,
    mem_upperInvolutionRankFinset]
  refine ⟨fun ⟨_, _, htri, _, hsq⟩ ↦ ⟨htri, hsq⟩, fun ⟨htri, hsq⟩ ↦ ?_⟩
  exact ⟨U.rank, Nat.lt_succ_of_le (Matrix.rank_le_width U), htri, rfl, hsq⟩

/-- The finite set $\mathcal{B}_n(r)$ of $n \times n$ upper-triangular square roots of zero of
rank $r$ over $\mathbb{F}_2$. -/
noncomputable def upperSqZeroRankFinset (n r : ℕ) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := by
  classical
  exact (upperTriRankFinset n r).filter fun U ↦ U ^ 2 = 0

/-- Definitional unfolding of `upperSqZeroRankFinset`. -/
theorem upperSqZeroRankFinset_def (n r : ℕ) :
    upperSqZeroRankFinset n r =
      @Finset.filter _ (fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦ U ^ 2 = 0)
        (Classical.decPred _) (upperTriRankFinset n r) := by
  classical
  ext U
  simp [upperSqZeroRankFinset]

/-- Membership in $\mathcal{B}_n(r)$. -/
@[simp, grind =]
theorem mem_upperSqZeroRankFinset {n r : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ upperSqZeroRankFinset n r ↔ U.IsUpperTriangular ∧ U.rank = r ∧ U ^ 2 = 0 := by
  classical
  simp [upperSqZeroRankFinset, and_assoc]

/-- The finite set $\mathcal{B}_n = \bigcup_{0 \le r \le n} \mathcal{B}_n(r)$ of $n \times n$
upper-triangular square roots of zero over $\mathbb{F}_2$. -/
noncomputable def upperSqZeroFinset (n : ℕ) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  (Finset.range (n + 1)).biUnion (upperSqZeroRankFinset n)

/-- Definitional unfolding of `upperSqZeroFinset`. -/
theorem upperSqZeroFinset_def (n : ℕ) :
    upperSqZeroFinset n = (Finset.range (n + 1)).biUnion (upperSqZeroRankFinset n) := by
  rw [upperSqZeroFinset]

/-- Membership in $\mathcal{B}_n$. -/
@[simp, grind =]
theorem mem_upperSqZeroFinset {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ upperSqZeroFinset n ↔ U.IsUpperTriangular ∧ U ^ 2 = 0 := by
  simp only [upperSqZeroFinset, Finset.mem_biUnion, Finset.mem_range, mem_upperSqZeroRankFinset]
  refine ⟨fun ⟨_, _, htri, _, hsq⟩ ↦ ⟨htri, hsq⟩, fun ⟨htri, hsq⟩ ↦ ?_⟩
  exact ⟨U.rank, Nat.lt_succ_of_le (Matrix.rank_le_width U), htri, rfl, hsq⟩

/-- The finite set $\mathcal{C}_n(r)$ of $n \times n$ Cholesky roots of the zero matrix of rank
$r$ over $\mathbb{F}_2$. -/
noncomputable def choleskyZeroRankFinset (n r : ℕ) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := by
  classical
  exact (upperTriRankFinset n r).filter fun U ↦ Uᵀ * U = 0

/-- Definitional unfolding of `choleskyZeroRankFinset`. -/
theorem choleskyZeroRankFinset_def (n r : ℕ) :
    choleskyZeroRankFinset n r =
      @Finset.filter _ (fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦ Uᵀ * U = 0)
        (Classical.decPred _) (upperTriRankFinset n r) := by
  classical
  ext U
  simp [choleskyZeroRankFinset]

/-- Membership in $\mathcal{C}_n(r)$. -/
@[simp, grind =]
theorem mem_choleskyZeroRankFinset {n r : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ choleskyZeroRankFinset n r ↔ U.IsUpperTriangular ∧ U.rank = r ∧ Uᵀ * U = 0 := by
  classical
  simp [choleskyZeroRankFinset, and_assoc]

/-- The finite set $\mathcal{C}_n = \bigcup_{0 \le r \le n} \mathcal{C}_n(r)$ of $n \times n$
Cholesky roots of the zero matrix over $\mathbb{F}_2$. -/
noncomputable def choleskyZeroFinset (n : ℕ) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  (Finset.range (n + 1)).biUnion (choleskyZeroRankFinset n)

/-- Definitional unfolding of `choleskyZeroFinset`. -/
theorem choleskyZeroFinset_def (n : ℕ) :
    choleskyZeroFinset n = (Finset.range (n + 1)).biUnion (choleskyZeroRankFinset n) := by
  rw [choleskyZeroFinset]

/-- Membership in $\mathcal{C}_n$. -/
@[simp, grind =]
theorem mem_choleskyZeroFinset {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ choleskyZeroFinset n ↔ U.IsUpperTriangular ∧ Uᵀ * U = 0 := by
  simp only [choleskyZeroFinset, Finset.mem_biUnion, Finset.mem_range, mem_choleskyZeroRankFinset]
  refine ⟨fun ⟨_, _, htri, _, hmul⟩ ↦ ⟨htri, hmul⟩, fun ⟨htri, hmul⟩ ↦ ?_⟩
  exact ⟨U.rank, Nat.lt_succ_of_le (Matrix.rank_le_width U), htri, rfl, hmul⟩

/-- Membership in $\mathcal{C}_n$ is equivalent to being a Cholesky root of $0$. -/
theorem mem_choleskyZeroFinset_iff_isCholeskyRoot {n : ℕ}
    {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    U ∈ choleskyZeroFinset n ↔ IsCholeskyRoot 0 U :=
  mem_choleskyZeroFinset

/-- $\mathcal{C}_n$ equals the finite set of Cholesky roots of the zero matrix. -/
theorem choleskyZeroFinset_eq_choleskyRootFinset (n : ℕ) :
    choleskyZeroFinset n = choleskyRootFinset n 0 := by
  ext U
  simp

private lemma pairwiseDisjoint_rank_finset {n : ℕ}
    (F : ℕ → Finset (Matrix (Fin n) (Fin n) (ZMod 2)))
    (hF : ∀ r U, U ∈ F r → U.rank = r) :
    (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint F := by
  intro r₁ _ r₂ _ hne
  refine Finset.disjoint_left.mpr fun U h₁ h₂ ↦ ?_
  exact hne ((hF r₁ U h₁).symm.trans (hF r₂ U h₂))

/-- Partition decomposition $|\mathcal{B}_n| = \sum_{r=0}^n |\mathcal{B}_n(r)|$. -/
theorem card_upperSqZeroFinset_eq_sum (n : ℕ) :
    (upperSqZeroFinset n).card =
      ∑ r ∈ Finset.range (n + 1), (upperSqZeroRankFinset n r).card := by
  rw [upperSqZeroFinset, Finset.card_biUnion]
  exact pairwiseDisjoint_rank_finset _ fun r U hU ↦ (mem_upperSqZeroRankFinset.mp hU).2.1

/-- Partition decomposition $|\mathcal{C}_n| = \sum_{r=0}^n |\mathcal{C}_n(r)|$. -/
theorem card_choleskyZeroFinset_eq_sum (n : ℕ) :
    (choleskyZeroFinset n).card =
      ∑ r ∈ Finset.range (n + 1), (choleskyZeroRankFinset n r).card := by
  rw [choleskyZeroFinset, Finset.card_biUnion]
  exact pairwiseDisjoint_rank_finset _ fun r U hU ↦ (mem_choleskyZeroRankFinset.mp hU).2.1

/-- Partition decomposition $|\mathcal{A}_n| = \sum_{r=0}^n |\mathcal{A}_n(r)|$. -/
theorem card_upperInvolutionFinset_eq_sum (n : ℕ) :
    (upperInvolutionFinset n).card =
      ∑ r ∈ Finset.range (n + 1), (upperInvolutionRankFinset n r).card := by
  rw [upperInvolutionFinset, Finset.card_biUnion]
  exact pairwiseDisjoint_rank_finset _ fun r U hU ↦ (mem_upperInvolutionRankFinset.mp hU).2.1

/-- By Sylvester's rank inequality, $U^2 = 0$ implies $2 \mathrm{rank}(U) \le n$, so
$\mathcal{B}_n(r) = \emptyset$ whenever $2r > n$. -/
theorem upperSqZeroRankFinset_eq_empty_of_lt {n r : ℕ} (hr : n < 2 * r) :
    upperSqZeroRankFinset n r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro U hU
  rcases mem_upperSqZeroRankFinset.mp hU with ⟨_, hrank, hsq⟩
  have hmul : U * U = 0 := by simpa [sq] using hsq
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
  rw [Fintype.card_fin, hrank] at hle
  omega

/-- By Sylvester's rank inequality and $\mathrm{rank}(U^T) = \mathrm{rank}(U)$,
$U^T U = 0$ implies $2 \mathrm{rank}(U) \le n$, so $\mathcal{C}_n(r) = \emptyset$ whenever
$2r > n$. -/
theorem choleskyZeroRankFinset_eq_empty_of_lt {n r : ℕ} (hr : n < 2 * r) :
    choleskyZeroRankFinset n r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro U hU
  rcases mem_choleskyZeroRankFinset.mp hU with ⟨_, hrank, hmul⟩
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
  rw [Matrix.rank_transpose, Fintype.card_fin, hrank] at hle
  omega

/-- For $n \ge 1$, no full-rank $n \times n$ upper-triangular matrix squares to zero:
$\mathcal{B}_n(n) = \emptyset$. -/
theorem upperSqZeroRankFinset_self_eq_empty {n : ℕ} (hn : 1 ≤ n) :
    upperSqZeroRankFinset n n = ∅ :=
  upperSqZeroRankFinset_eq_empty_of_lt (by omega)

/-- For $n \ge 1$, no full-rank $n \times n$ upper-triangular matrix satisfies $U^T U = 0$:
$\mathcal{C}_n(n) = \emptyset$. -/
theorem choleskyZeroRankFinset_self_eq_empty {n : ℕ} (hn : 1 ≤ n) :
    choleskyZeroRankFinset n n = ∅ :=
  choleskyZeroRankFinset_eq_empty_of_lt (by omega)

end CanonicalFinsets

section InvolutionEquinumerosity

private lemma add_self_eq_zero_zmod_two {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    X + X = 0 := by
  ext i j
  change X i j + X i j = 0
  have h : (2 : ZMod 2) = 0 := rfl
  calc
    X i j + X i j = 2 * X i j := (two_mul _).symm
    _ = 0 := by rw [h, zero_mul]

/-- Over $\mathbb{F}_2$, $(X + I_n)^2 = X^2 + I_n$ for every $n \times n$ matrix $X$. -/
theorem add_one_sq_zmod_two {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (X + 1) ^ 2 = X ^ 2 + 1 := by
  calc
    (X + 1) ^ 2 = (X + 1) * (X + 1) := sq (X + 1)
    _ = X * X + (X + X) + 1 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul]
      abel
    _ = X ^ 2 + 1 := by rw [add_self_eq_zero_zmod_two X, add_zero, sq]

private lemma add_one_add_one_zmod_two {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    X + 1 + 1 = X := by
  rw [add_assoc, add_self_eq_zero_zmod_two (1 : Matrix (Fin n) (Fin n) (ZMod 2)), add_zero]

private lemma add_one_sq_eq_one_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (X + 1) ^ 2 = 1 ↔ X ^ 2 = 0 := by
  rw [add_one_sq_zmod_two]
  exact add_eq_right

private lemma isUpperTriangular_add_one_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (X + 1).IsUpperTriangular ↔ X.IsUpperTriangular :=
  (Matrix.blockTriangular_one (R := ZMod 2) (m := Fin n)).add_iff_left

/-- Explicit involutive bijection $X \mapsto X + I_n$ from $\mathcal{B}_n$ onto $\mathcal{A}_n$. -/
noncomputable def upperSqZeroEquivInvolution (n : ℕ) :
    upperSqZeroFinset n ≃ upperInvolutionFinset n where
  toFun X :=
    ⟨X.1 + 1, mem_upperInvolutionFinset.mpr
      ⟨(isUpperTriangular_add_one_iff X.1).mpr (mem_upperSqZeroFinset.mp X.2).1,
        (add_one_sq_eq_one_iff X.1).mpr (mem_upperSqZeroFinset.mp X.2).2⟩⟩
  invFun Y :=
    ⟨Y.1 + 1, mem_upperSqZeroFinset.mpr
      ⟨(isUpperTriangular_add_one_iff Y.1).mpr (mem_upperInvolutionFinset.mp Y.2).1, by
        have hY : (Y.1 + 1 + 1) ^ 2 = 1 := by
          rw [add_one_add_one_zmod_two]
          exact (mem_upperInvolutionFinset.mp Y.2).2
        exact (add_one_sq_eq_one_iff (Y.1 + 1)).mp hY⟩⟩
  left_inv X := Subtype.ext (add_one_add_one_zmod_two X.1)
  right_inv Y := Subtype.ext (add_one_add_one_zmod_two Y.1)

/-- The map $X \mapsto X + I_n$ establishes $|\mathcal{A}_n| = |\mathcal{B}_n|$ for all
$n \in \mathbb{N}$. -/
theorem card_upperInvolutionFinset_eq_card_upperSqZeroFinset (n : ℕ) :
    (upperInvolutionFinset n).card = (upperSqZeroFinset n).card := by
  rw [← Fintype.card_coe (upperInvolutionFinset n), ← Fintype.card_coe (upperSqZeroFinset n)]
  exact Fintype.card_congr (upperSqZeroEquivInvolution n).symm

end InvolutionEquinumerosity

section BorderBlockDecomposition

variable {R : Type*}

private def leadingBlock {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  M.submatrix Fin.castSucc Fin.castSucc

private def lastColInit {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun i ↦ M i.castSucc (Fin.last n)

private def lastDiag {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : R :=
  M (Fin.last n) (Fin.last n)

@[simp]
private lemma leadingBlock_zero [Zero R] {n : ℕ} :
    leadingBlock (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 0 := by
  ext i j
  simp [leadingBlock]

@[simp]
private lemma lastColInit_zero [Zero R] {n : ℕ} :
    lastColInit (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 0 := by
  ext i
  simp [lastColInit]

@[simp]
private lemma lastDiag_zero [Zero R] {n : ℕ} :
    lastDiag (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 0 := by
  simp [lastDiag]

private def borderUpper [Zero R] {n : ℕ} (M' : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (b : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (M' i) (v i)) (Fin.snoc 0 b))

@[simp]
private lemma borderUpper_castSucc_castSucc [Zero R] {n : ℕ} (M' : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (b : R) (i j : Fin n) :
    borderUpper M' v b i.castSucc j.castSucc = M' i j := by
  simp [borderUpper]

@[simp]
private lemma borderUpper_castSucc_last [Zero R] {n : ℕ} (M' : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (b : R) (i : Fin n) :
    borderUpper M' v b i.castSucc (Fin.last n) = v i := by
  simp [borderUpper]

@[simp]
private lemma borderUpper_last_castSucc [Zero R] {n : ℕ} (M' : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (b : R) (j : Fin n) :
    borderUpper M' v b (Fin.last n) j.castSucc = 0 := by
  simp [borderUpper]

@[simp]
private lemma borderUpper_last_last [Zero R] {n : ℕ} (M' : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (b : R) :
    borderUpper M' v b (Fin.last n) (Fin.last n) = b := by
  simp [borderUpper]

@[simp]
private lemma leadingBlock_borderUpper [Zero R] {n : ℕ} (M' : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (b : R) : leadingBlock (borderUpper M' v b) = M' := by
  ext i j
  simp [leadingBlock]

@[simp]
private lemma lastColInit_borderUpper [Zero R] {n : ℕ} (M' : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (b : R) : lastColInit (borderUpper M' v b) = v := by
  ext i
  simp [lastColInit]

@[simp]
private lemma lastDiag_borderUpper [Zero R] {n : ℕ} (M' : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (b : R) : lastDiag (borderUpper M' v b) = b := by
  simp [lastDiag]

private lemma borderUpper_eq_self_of_isUpperTriangular [Zero R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsUpperTriangular) :
    borderUpper (leadingBlock M) (lastColInit M) (lastDiag M) = M := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [lastDiag]
    | cast j =>
      rw [borderUpper_last_castSucc]
      exact (hM (Fin.castSucc_lt_last j)).symm
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [lastColInit]
    | cast j => simp [leadingBlock]

private lemma isUpperTriangular_borderUpper_iff [Zero R] {n : ℕ}
    (M' : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (b : R) :
    (borderUpper M' v b).IsUpperTriangular ↔ M'.IsUpperTriangular := by
  constructor
  · intro h i j hij
    rw [← borderUpper_castSucc_castSucc M' v b i j]
    exact h (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · intro h i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast j => simp
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast j =>
        rw [borderUpper_castSucc_castSucc]
        exact h (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma borderUpper_sq [CommRing R] {n : ℕ} (B' : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (b : R) :
    borderUpper B' v b ^ 2 = borderUpper (B' ^ 2) (B' *ᵥ v + b • v) (b ^ 2) := by
  rw [sq, sq, sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [borderUpper_castSucc_castSucc, borderUpper_castSucc_last,
        borderUpper_last_last, Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul, mul_comm (v i) b]
    | cast j =>
      simp [Matrix.mul_apply]

private lemma borderUpper_sq_eq_zero_iff_zmod_two {n : ℕ}
    (B' : Matrix (Fin n) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) (b : ZMod 2) :
    borderUpper B' v b ^ 2 = 0 ↔ B' ^ 2 = 0 ∧ B' *ᵥ v = 0 ∧ b = 0 := by
  rw [borderUpper_sq]
  constructor
  · intro h
    have h11 : B' ^ 2 = 0 := by
      have := congrArg leadingBlock h
      simpa using this
    have h22 : b ^ 2 = 0 := by
      have := congrArg lastDiag h
      simpa using this
    have hb : b = 0 := sq_eq_zero_iff.mp h22
    have h12 : B' *ᵥ v = 0 := by
      have := congrArg lastColInit h
      simpa [hb] using this
    exact ⟨h11, h12, hb⟩
  · rintro ⟨h11, h12, rfl⟩
    simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [h11, h12]

private lemma transpose_borderUpper_mul_self [CommRing R] {n : ℕ}
    (C' : Matrix (Fin n) (Fin n) R) (w : Fin n → R) (c : R) :
    (borderUpper C' w c)ᵀ * borderUpper C' w c =
      Matrix.of (Fin.snoc (fun i ↦ Fin.snoc ((C'ᵀ * C') i) ((C'ᵀ *ᵥ w) i))
        (Fin.snoc (w ᵥ* C') (w ⬝ᵥ w + c ^ 2))) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [dotProduct, sq]
    | cast j => simp [Matrix.vecMul, dotProduct]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.mulVec, dotProduct]
    | cast j => simp [Matrix.mul_apply]

private lemma zmod_two_sq (c : ZMod 2) : c ^ 2 = c := by
  revert c
  decide

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  revert a b
  decide

private lemma transpose_borderUpper_mul_self_eq_zero_iff_zmod_two {n : ℕ}
    (C' : Matrix (Fin n) (Fin n) (ZMod 2)) (w : Fin n → ZMod 2) (c : ZMod 2) :
    (borderUpper C' w c)ᵀ * borderUpper C' w c = 0 ↔
      C'ᵀ * C' = 0 ∧ C'ᵀ *ᵥ w = 0 ∧ c = w ⬝ᵥ w := by
  rw [transpose_borderUpper_mul_self]
  constructor
  · intro h
    have h11 : C'ᵀ * C' = 0 := by
      ext i j
      simpa using congrFun (congrFun h i.castSucc) j.castSucc
    have h12 : C'ᵀ *ᵥ w = 0 := by
      ext i
      simpa using congrFun (congrFun h i.castSucc) (Fin.last n)
    have h22 : w ⬝ᵥ w + c ^ 2 = 0 := by
      simpa using congrFun (congrFun h (Fin.last n)) (Fin.last n)
    rw [zmod_two_sq, zmod_two_add_eq_zero_iff] at h22
    exact ⟨h11, h12, h22⟩
  · rintro ⟨h11, h12, rfl⟩
    have h21 : w ᵥ* C' = 0 := by
      rw [← Matrix.mulVec_transpose]
      exact h12
    have h22 : w ⬝ᵥ w + (w ⬝ᵥ w) ^ 2 = 0 := by
      rw [zmod_two_sq, zmod_two_add_eq_zero_iff]
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa using h22
      | cast j => simp [h21]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [h12]
      | cast j => simp [h11]

private def snocZeroLinearMap (K : Type*) [Semiring K] (n : ℕ) :
    (Fin n → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun u := Fin.snoc u 0
  map_add' u v := by
    ext i
    induction i using Fin.lastCases <;> simp
  map_smul' a u := by
    ext i
    induction i using Fin.lastCases <;> simp

private lemma snocZeroLinearMap_injective (K : Type*) [Semiring K] (n : ℕ) :
    Function.Injective (snocZeroLinearMap K n) := by
  intro u v huv
  ext i
  simpa [snocZeroLinearMap] using congrFun huv i.castSucc

private lemma borderUpper_col_castSucc {K : Type*} [Zero K] {n : ℕ}
    (M' : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (b : K) (j : Fin n) :
    (borderUpper M' v b).col j.castSucc = Fin.snoc (M'.col j) 0 := by
  ext i
  induction i using Fin.lastCases <;> simp [Matrix.col_apply]

private lemma borderUpper_col_last {K : Type*} [Zero K] {n : ℕ}
    (M' : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (b : K) :
    (borderUpper M' v b).col (Fin.last n) = Fin.snoc v b := by
  ext i
  induction i using Fin.lastCases <;> simp [Matrix.col_apply]

private lemma range_borderUpper_mulVecLin {K : Type*} [Field K] {n : ℕ}
    (M' : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (b : K) :
    LinearMap.range (borderUpper M' v b).mulVecLin =
      Submodule.map (snocZeroLinearMap K n) (LinearMap.range M'.mulVecLin) ⊔
        K ∙ Fin.snoc v b := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Submodule.map_span]
  have hrange :
      Set.range (borderUpper M' v b).col =
        insert (Fin.snoc v b) (snocZeroLinearMap K n '' Set.range M'.col) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last => exact Or.inl (borderUpper_col_last M' v b)
      | cast j =>
        exact Or.inr ⟨M'.col j, ⟨j, rfl⟩, (borderUpper_col_castSucc M' v b j).symm⟩
    · rintro (rfl | ⟨y, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨Fin.last n, borderUpper_col_last M' v b⟩
      · exact ⟨j.castSucc, borderUpper_col_castSucc M' v b j⟩
  rw [hrange, Submodule.span_insert, sup_comm]

private lemma mem_map_snocZeroLinearMap_iff {K : Type*} [Field K] {n : ℕ}
    (S : Submodule K (Fin n → K)) (v : Fin n → K) (b : K) :
    Fin.snoc v b ∈ Submodule.map (snocZeroLinearMap K n) S ↔ b = 0 ∧ v ∈ S := by
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    have hb : 0 = b := by simpa [snocZeroLinearMap] using congrFun hu_eq (Fin.last n)
    have hv : u = v := by
      ext i
      simpa [snocZeroLinearMap] using congrFun hu_eq i.castSucc
    exact ⟨hb.symm, hv ▸ hu⟩
  · rintro ⟨rfl, hv⟩
    exact ⟨v, hv, rfl⟩

private lemma rank_borderUpper_eq_of_mem {K : Type*} [Field K] {n : ℕ}
    (M' : Matrix (Fin n) (Fin n) K) {v : Fin n → K}
    (hv : v ∈ LinearMap.range M'.mulVecLin) :
    (borderUpper M' v 0).rank = M'.rank := by
  rw [Matrix.rank, Matrix.rank, range_borderUpper_mulVecLin]
  have hmem : Fin.snoc v (0 : K) ∈
      Submodule.map (snocZeroLinearMap K n) (LinearMap.range M'.mulVecLin) :=
    (mem_map_snocZeroLinearMap_iff _ v 0).mpr ⟨rfl, hv⟩
  rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))]
  exact (Submodule.equivMapOfInjective (snocZeroLinearMap K n)
    (snocZeroLinearMap_injective K n) (LinearMap.range M'.mulVecLin)).symm.finrank_eq

private lemma rank_borderUpper_eq_succ_of_not_and {K : Type*} [Field K] {n : ℕ}
    (M' : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (b : K)
    (hnot : ¬ (b = 0 ∧ v ∈ LinearMap.range M'.mulVecLin)) :
    (borderUpper M' v b).rank = M'.rank + 1 := by
  rw [Matrix.rank, Matrix.rank, range_borderUpper_mulVecLin]
  have hnotmem : Fin.snoc v b ∉
      Submodule.map (snocZeroLinearMap K n) (LinearMap.range M'.mulVecLin) :=
    fun h ↦ hnot ((mem_map_snocZeroLinearMap_iff _ v b).mp h)
  rw [Submodule.finrank_sup_span_singleton hnotmem]
  have heq : Module.finrank K
      (Submodule.map (snocZeroLinearMap K n) (LinearMap.range M'.mulVecLin)) =
      Module.finrank K (LinearMap.range M'.mulVecLin) :=
    (Submodule.equivMapOfInjective (snocZeroLinearMap K n)
      (snocZeroLinearMap_injective K n) (LinearMap.range M'.mulVecLin)).symm.finrank_eq
  rw [heq]

private lemma card_filter_mem_submodule {n : ℕ} (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ S)] :
    (Finset.univ.filter (· ∈ S)).card = 2 ^ Module.finrank (ZMod 2) S := by
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := S), ZMod.card]

private lemma card_filter_mem_and_notMem_submodule {n : ℕ}
    {S K : Submodule (ZMod 2) (Fin n → ZMod 2)} (hSK : S ≤ K)
    [DecidablePred (fun v : Fin n → ZMod 2 ↦ v ∈ K ∧ v ∉ S)] :
    (Finset.univ.filter (fun v : Fin n → ZMod 2 ↦ v ∈ K ∧ v ∉ S)).card =
      2 ^ Module.finrank (ZMod 2) K - 2 ^ Module.finrank (ZMod 2) S := by
  classical
  rw [Finset.filter_congr_decidable]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (· ∈ K)) (p := (· ∈ S))
  have h1 : (Finset.univ.filter (· ∈ K)).filter (· ∈ S) = Finset.univ.filter (· ∈ S) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hv ↦ hSK hv
  have h2 : (Finset.univ.filter (· ∈ K)).filter (· ∉ S) =
      Finset.univ.filter (fun v : Fin n → ZMod 2 ↦ v ∈ K ∧ v ∉ S) := by
    ext v
    simp [Finset.mem_filter]
  rw [h1, h2, card_filter_mem_submodule S, card_filter_mem_submodule K] at hsplit
  omega

private lemma range_mulVecLin_le_ker_of_mul_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 0) :
    LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hAB, Matrix.mulVecLin_zero]

private lemma dotProduct_self_eq_zero_of_mem_range {R : Type*} [CommRing R] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) R} (hC : Cᵀ * C = 0) {w : Fin n → R}
    (hw : w ∈ LinearMap.range C.mulVecLin) : w ⬝ᵥ w = 0 := by
  obtain ⟨u, rfl⟩ := hw
  rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hC, Matrix.zero_mulVec, zero_dotProduct]

private lemma finrank_ker_mulVecLin_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = n - A.rank := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  change A.rank + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = n at h
  omega

private lemma eq_zero_of_rank_eq_zero {R : Type*} [Field R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (h : A.rank = 0) : A = 0 := by
  have hbot : LinearMap.range A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp h
  ext i j
  have hcol : A.col j ∈ LinearMap.range A.mulVecLin :=
    ⟨Pi.single j 1, by simp⟩
  rw [hbot, Submodule.mem_bot] at hcol
  simpa [Matrix.col_apply] using congrFun hcol i

end BorderBlockDecomposition

section CountingAndTheorem1

/-- Recursive count of $n \times n$ upper-triangular square roots of zero (and Cholesky roots of
zero) of rank $r$ over $\mathbb{F}_2$. -/
@[expose] def zeroRootRankCount : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, r + 1 =>
    2 ^ (r + 1) * zeroRootRankCount n (r + 1) + (2 ^ (n - r) - 2 ^ r) * zeroRootRankCount n r

/-- Base equation `zeroRootRankCount 0 0 = 1`. -/
@[simp]
theorem zeroRootRankCount_zero_zero : zeroRootRankCount 0 0 = 1 := rfl

/-- Base equation `zeroRootRankCount 0 (r + 1) = 0`. -/
@[simp]
theorem zeroRootRankCount_zero_succ (r : ℕ) : zeroRootRankCount 0 (r + 1) = 0 := rfl

/-- Rank-zero equation `zeroRootRankCount (n + 1) 0 = 1`. -/
@[simp]
theorem zeroRootRankCount_succ_zero (n : ℕ) : zeroRootRankCount (n + 1) 0 = 1 := rfl

/-- Recursive step for `zeroRootRankCount (n + 1) (r + 1)`. -/
@[simp]
theorem zeroRootRankCount_succ_succ (n r : ℕ) :
    zeroRootRankCount (n + 1) (r + 1) =
      2 ^ (r + 1) * zeroRootRankCount n (r + 1) + (2 ^ (n - r) - 2 ^ r) * zeroRootRankCount n r :=
  rfl

/-- For every $n \in \mathbb{N}$, $\mathcal{B}_n(0) = \{0\}$. -/
theorem upperSqZeroRankFinset_zero (n : ℕ) : upperSqZeroRankFinset n 0 = {0} := by
  ext U
  simp only [mem_upperSqZeroRankFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hrank, _⟩
    exact eq_zero_of_rank_eq_zero hrank
  · rintro rfl
    exact ⟨Matrix.blockTriangular_zero, Matrix.rank_zero, by simp⟩

/-- For every $n \in \mathbb{N}$, $\mathcal{C}_n(0) = \{0\}$. -/
theorem choleskyZeroRankFinset_zero (n : ℕ) : choleskyZeroRankFinset n 0 = {0} := by
  ext U
  simp only [mem_choleskyZeroRankFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hrank, _⟩
    exact eq_zero_of_rank_eq_zero hrank
  · rintro rfl
    exact ⟨Matrix.blockTriangular_zero, Matrix.rank_zero, by simp⟩

/-- Base case for $n = 1$: $\mathcal{B}_1 = \{0\}$. -/
theorem upperSqZeroFinset_one : upperSqZeroFinset 1 = {0} := by
  ext U
  simp only [mem_upperSqZeroFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hsq⟩
    have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero (by simpa [sq] using hsq)
    rw [Fintype.card_fin] at hle
    exact eq_zero_of_rank_eq_zero (by omega)
  · rintro rfl
    exact ⟨Matrix.blockTriangular_zero, by simp⟩

/-- Base case for $n = 1$: $\mathcal{C}_1 = \{0\}$. -/
theorem choleskyZeroFinset_one : choleskyZeroFinset 1 = {0} := by
  ext U
  simp only [mem_choleskyZeroFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hmul⟩
    have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
    rw [Matrix.rank_transpose, Fintype.card_fin] at hle
    exact eq_zero_of_rank_eq_zero (by omega)
  · rintro rfl
    exact ⟨Matrix.blockTriangular_zero, by simp⟩

/-- Block-border recurrence for $|\mathcal{B}_{n+1}(r+1)|$ over $\mathbb{F}_2$. -/
theorem card_upperSqZeroRankFinset_succ_succ (n r : ℕ) :
    (upperSqZeroRankFinset (n + 1) (r + 1)).card =
      2 ^ (r + 1) * (upperSqZeroRankFinset n (r + 1)).card +
        (2 ^ (n - r) - 2 ^ r) * (upperSqZeroRankFinset n r).card := by
  classical
  let p : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) → Prop :=
    fun B ↦ lastColInit B ∈ LinearMap.range (leadingBlock B).mulVecLin
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := upperSqZeroRankFinset (n + 1) (r + 1)) (p := p)
  let s1 := (upperSqZeroRankFinset n (r + 1)).sigma fun B' ↦
    Finset.univ.filter (· ∈ LinearMap.range B'.mulVecLin)
  let s2 := (upperSqZeroRankFinset n r).sigma fun B' ↦
    Finset.univ.filter (fun v : Fin n → ZMod 2 ↦
      v ∈ LinearMap.ker B'.mulVecLin ∧ v ∉ LinearMap.range B'.mulVecLin)
  have hbij1 : ((upperSqZeroRankFinset (n + 1) (r + 1)).filter p).card = s1.card := by
    refine Finset.card_bij' (fun B _ ↦ ⟨leadingBlock B, lastColInit B⟩)
      (fun x _ ↦ borderUpper x.1 x.2 0) ?_ ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBmem, hv⟩
      rcases mem_upperSqZeroRankFinset.mp hBmem with ⟨hBtri, hBrank, hBsq⟩
      have hBeq := borderUpper_eq_self_of_isUpperTriangular hBtri
      have hB'tri := (isUpperTriangular_borderUpper_iff _ _ _).mp (hBeq.symm ▸ hBtri)
      rcases (borderUpper_sq_eq_zero_iff_zmod_two
        (leadingBlock B) (lastColInit B) (lastDiag B)).mp (hBeq.symm ▸ hBsq) with
        ⟨hB'sq, _, hbd⟩
      rw [hbd] at hBeq
      have hB'rank : (leadingBlock B).rank = r + 1 := by
        have hrk := rank_borderUpper_eq_of_mem (leadingBlock B) hv
        rw [hBeq, hBrank] at hrk
        exact hrk.symm
      exact Finset.mem_sigma.mpr
        ⟨mem_upperSqZeroRankFinset.mpr ⟨hB'tri, hB'rank, hB'sq⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · rintro ⟨B', v⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hB', hv⟩
      rcases mem_upperSqZeroRankFinset.mp hB' with ⟨hB'tri, hB'rank, hB'sq⟩
      rw [Finset.mem_filter] at hv
      have hker : B' *ᵥ v = 0 :=
        range_mulVecLin_le_ker_of_mul_eq_zero (by simpa [sq] using hB'sq) hv.2
      refine Finset.mem_filter.mpr ⟨mem_upperSqZeroRankFinset.mpr
        ⟨(isUpperTriangular_borderUpper_iff _ _ _).mpr hB'tri, ?_,
          (borderUpper_sq_eq_zero_iff_zmod_two B' v 0).mpr ⟨hB'sq, hker, rfl⟩⟩, ?_⟩
      · rw [rank_borderUpper_eq_of_mem B' hv.2, hB'rank]
      · simpa [p] using hv.2
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBmem, _⟩
      rcases mem_upperSqZeroRankFinset.mp hBmem with ⟨hBtri, _, hBsq⟩
      have hBeq := borderUpper_eq_self_of_isUpperTriangular hBtri
      have hbd := ((borderUpper_sq_eq_zero_iff_zmod_two
        (leadingBlock B) (lastColInit B) (lastDiag B)).mp (hBeq.symm ▸ hBsq)).2.2
      simpa [hbd] using hBeq
    · rintro ⟨B', v⟩ _
      ext <;> simp
  have hbij2 : ((upperSqZeroRankFinset (n + 1) (r + 1)).filter fun B ↦ ¬ p B).card = s2.card := by
    refine Finset.card_bij' (fun B _ ↦ ⟨leadingBlock B, lastColInit B⟩)
      (fun x _ ↦ borderUpper x.1 x.2 0) ?_ ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBmem, hv⟩
      rcases mem_upperSqZeroRankFinset.mp hBmem with ⟨hBtri, hBrank, hBsq⟩
      have hBeq := borderUpper_eq_self_of_isUpperTriangular hBtri
      have hB'tri := (isUpperTriangular_borderUpper_iff _ _ _).mp (hBeq.symm ▸ hBtri)
      rcases (borderUpper_sq_eq_zero_iff_zmod_two
        (leadingBlock B) (lastColInit B) (lastDiag B)).mp (hBeq.symm ▸ hBsq) with
        ⟨hB'sq, hB'v, hbd⟩
      rw [hbd] at hBeq
      have hB'rank : (leadingBlock B).rank = r := by
        have hrk := rank_borderUpper_eq_succ_of_not_and (leadingBlock B) (lastColInit B) 0
          (fun h ↦ hv h.2)
        rw [hBeq, hBrank] at hrk
        omega
      exact Finset.mem_sigma.mpr
        ⟨mem_upperSqZeroRankFinset.mpr ⟨hB'tri, hB'rank, hB'sq⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'v, hv⟩⟩
    · rintro ⟨B', v⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hB', hv⟩
      rcases mem_upperSqZeroRankFinset.mp hB' with ⟨hB'tri, hB'rank, hB'sq⟩
      rw [Finset.mem_filter] at hv
      refine Finset.mem_filter.mpr ⟨mem_upperSqZeroRankFinset.mpr
        ⟨(isUpperTriangular_borderUpper_iff _ _ _).mpr hB'tri, ?_,
          (borderUpper_sq_eq_zero_iff_zmod_two B' v 0).mpr ⟨hB'sq, hv.2.1, rfl⟩⟩, ?_⟩
      · rw [rank_borderUpper_eq_succ_of_not_and B' v 0 (fun h ↦ hv.2.2 h.2), hB'rank]
      · simpa [p] using hv.2.2
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBmem, _⟩
      rcases mem_upperSqZeroRankFinset.mp hBmem with ⟨hBtri, _, hBsq⟩
      have hBeq := borderUpper_eq_self_of_isUpperTriangular hBtri
      have hbd := ((borderUpper_sq_eq_zero_iff_zmod_two
        (leadingBlock B) (lastColInit B) (lastDiag B)).mp (hBeq.symm ▸ hBsq)).2.2
      simpa [hbd] using hBeq
    · rintro ⟨B', v⟩ _
      ext <;> simp
  have hs1 : s1.card = 2 ^ (r + 1) * (upperSqZeroRankFinset n (r + 1)).card := by
    rw [Finset.card_sigma]
    calc
      ∑ B' ∈ upperSqZeroRankFinset n (r + 1),
          (Finset.univ.filter (· ∈ LinearMap.range B'.mulVecLin)).card
        = ∑ _B' ∈ upperSqZeroRankFinset n (r + 1), 2 ^ (r + 1) := by
          refine Finset.sum_congr rfl fun B' hB' ↦ ?_
          rw [card_filter_mem_submodule, ← Matrix.rank,
            (mem_upperSqZeroRankFinset.mp hB').2.1]
      _ = 2 ^ (r + 1) * (upperSqZeroRankFinset n (r + 1)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hs2 : s2.card = (2 ^ (n - r) - 2 ^ r) * (upperSqZeroRankFinset n r).card := by
    rw [Finset.card_sigma]
    calc
      ∑ B' ∈ upperSqZeroRankFinset n r,
          (Finset.univ.filter (fun v : Fin n → ZMod 2 ↦
            v ∈ LinearMap.ker B'.mulVecLin ∧ v ∉ LinearMap.range B'.mulVecLin)).card
        = ∑ _B' ∈ upperSqZeroRankFinset n r, (2 ^ (n - r) - 2 ^ r) := by
          refine Finset.sum_congr rfl fun B' hB' ↦ ?_
          rcases mem_upperSqZeroRankFinset.mp hB' with ⟨_, hrank, hsq⟩
          have hle : LinearMap.range B'.mulVecLin ≤ LinearMap.ker B'.mulVecLin :=
            range_mulVecLin_le_ker_of_mul_eq_zero (by simpa [sq] using hsq)
          rw [card_filter_mem_and_notMem_submodule hle, finrank_ker_mulVecLin_eq, ← Matrix.rank,
            hrank]
      _ = (2 ^ (n - r) - 2 ^ r) * (upperSqZeroRankFinset n r).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsplit, hbij1, hbij2, hs1, hs2]

/-- Exact formula $|\mathcal{B}_n(r)| = \text{zeroRootRankCount}(n, r)$ for all
$n, r \in \mathbb{N}$. -/
theorem card_upperSqZeroRankFinset_eq_zeroRootRankCount (n r : ℕ) :
    (upperSqZeroRankFinset n r).card = zeroRootRankCount n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => rw [upperSqZeroRankFinset_zero, Finset.card_singleton, zeroRootRankCount_zero_zero]
    | succ r =>
      rw [upperSqZeroRankFinset_eq_empty_of_lt (by omega), Finset.card_empty,
        zeroRootRankCount_zero_succ]
  | succ n ih =>
    cases r with
    | zero => rw [upperSqZeroRankFinset_zero, Finset.card_singleton, zeroRootRankCount_succ_zero]
    | succ r =>
      rw [card_upperSqZeroRankFinset_succ_succ, ih (r + 1), ih r, zeroRootRankCount_succ_succ]

/-- Block-border recurrence for $|\mathcal{C}_{n+1}(r+1)|$ over $\mathbb{F}_2$. -/
theorem card_choleskyZeroRankFinset_succ_succ (n r : ℕ) :
    (choleskyZeroRankFinset (n + 1) (r + 1)).card =
      2 ^ (r + 1) * (choleskyZeroRankFinset n (r + 1)).card +
        (2 ^ (n - r) - 2 ^ r) * (choleskyZeroRankFinset n r).card := by
  classical
  let p : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) → Prop :=
    fun C ↦ lastColInit C ∈ LinearMap.range (leadingBlock C).mulVecLin
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := choleskyZeroRankFinset (n + 1) (r + 1)) (p := p)
  let s1 := (choleskyZeroRankFinset n (r + 1)).sigma fun C' ↦
    Finset.univ.filter (· ∈ LinearMap.range C'.mulVecLin)
  let s2 := (choleskyZeroRankFinset n r).sigma fun C' ↦
    Finset.univ.filter (fun w : Fin n → ZMod 2 ↦
      w ∈ LinearMap.ker C'ᵀ.mulVecLin ∧ w ∉ LinearMap.range C'.mulVecLin)
  have hbij1 : ((choleskyZeroRankFinset (n + 1) (r + 1)).filter p).card = s1.card := by
    refine Finset.card_bij' (fun C _ ↦ ⟨leadingBlock C, lastColInit C⟩)
      (fun x _ ↦ borderUpper x.1 x.2 (x.2 ⬝ᵥ x.2)) ?_ ?_ ?_ ?_
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCmem, hw⟩
      rcases mem_choleskyZeroRankFinset.mp hCmem with ⟨hCtri, hCrank, hCmul⟩
      have hCeq := borderUpper_eq_self_of_isUpperTriangular hCtri
      have hC'tri := (isUpperTriangular_borderUpper_iff _ _ _).mp (hCeq.symm ▸ hCtri)
      rcases (transpose_borderUpper_mul_self_eq_zero_iff_zmod_two
        (leadingBlock C) (lastColInit C) (lastDiag C)).mp (hCeq.symm ▸ hCmul) with
        ⟨hC'mul, _, hcd⟩
      have hc0 : lastDiag C = 0 := hcd.trans (dotProduct_self_eq_zero_of_mem_range hC'mul hw)
      rw [hc0] at hCeq
      have hC'rank : (leadingBlock C).rank = r + 1 := by
        have hrk := rank_borderUpper_eq_of_mem (leadingBlock C) hw
        rw [hCeq, hCrank] at hrk
        exact hrk.symm
      exact Finset.mem_sigma.mpr
        ⟨mem_choleskyZeroRankFinset.mpr ⟨hC'tri, hC'rank, hC'mul⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    · rintro ⟨C', w⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hC', hw⟩
      rcases mem_choleskyZeroRankFinset.mp hC' with ⟨hC'tri, hC'rank, hC'mul⟩
      rw [Finset.mem_filter] at hw
      have hker : C'ᵀ *ᵥ w = 0 := range_mulVecLin_le_ker_of_mul_eq_zero hC'mul hw.2
      have hdot : w ⬝ᵥ w = 0 := dotProduct_self_eq_zero_of_mem_range hC'mul hw.2
      refine Finset.mem_filter.mpr ⟨mem_choleskyZeroRankFinset.mpr
        ⟨(isUpperTriangular_borderUpper_iff _ _ _).mpr hC'tri, ?_,
          (transpose_borderUpper_mul_self_eq_zero_iff_zmod_two C' w (w ⬝ᵥ w)).mpr
            ⟨hC'mul, hker, rfl⟩⟩, ?_⟩
      · rw [hdot, rank_borderUpper_eq_of_mem C' hw.2, hC'rank]
      · simpa [p] using hw.2
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCmem, _⟩
      rcases mem_choleskyZeroRankFinset.mp hCmem with ⟨hCtri, _, hCmul⟩
      have hCeq := borderUpper_eq_self_of_isUpperTriangular hCtri
      have hcd := ((transpose_borderUpper_mul_self_eq_zero_iff_zmod_two
        (leadingBlock C) (lastColInit C) (lastDiag C)).mp (hCeq.symm ▸ hCmul)).2.2
      simpa [← hcd] using hCeq
    · rintro ⟨C', w⟩ _
      ext <;> simp
  have hbij2 : ((choleskyZeroRankFinset (n + 1) (r + 1)).filter fun C ↦ ¬ p C).card = s2.card := by
    refine Finset.card_bij' (fun C _ ↦ ⟨leadingBlock C, lastColInit C⟩)
      (fun x _ ↦ borderUpper x.1 x.2 (x.2 ⬝ᵥ x.2)) ?_ ?_ ?_ ?_
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCmem, hw⟩
      rcases mem_choleskyZeroRankFinset.mp hCmem with ⟨hCtri, hCrank, hCmul⟩
      have hCeq := borderUpper_eq_self_of_isUpperTriangular hCtri
      have hC'tri := (isUpperTriangular_borderUpper_iff _ _ _).mp (hCeq.symm ▸ hCtri)
      rcases (transpose_borderUpper_mul_self_eq_zero_iff_zmod_two
        (leadingBlock C) (lastColInit C) (lastDiag C)).mp (hCeq.symm ▸ hCmul) with
        ⟨hC'mul, hC'w, _⟩
      have hC'rank : (leadingBlock C).rank = r := by
        have hrk := rank_borderUpper_eq_succ_of_not_and (leadingBlock C) (lastColInit C)
          (lastDiag C) (fun h ↦ hw h.2)
        rw [hCeq, hCrank] at hrk
        omega
      exact Finset.mem_sigma.mpr
        ⟨mem_choleskyZeroRankFinset.mpr ⟨hC'tri, hC'rank, hC'mul⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'w, hw⟩⟩
    · rintro ⟨C', w⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hC', hw⟩
      rcases mem_choleskyZeroRankFinset.mp hC' with ⟨hC'tri, hC'rank, hC'mul⟩
      rw [Finset.mem_filter] at hw
      refine Finset.mem_filter.mpr ⟨mem_choleskyZeroRankFinset.mpr
        ⟨(isUpperTriangular_borderUpper_iff _ _ _).mpr hC'tri, ?_,
          (transpose_borderUpper_mul_self_eq_zero_iff_zmod_two C' w (w ⬝ᵥ w)).mpr
            ⟨hC'mul, hw.2.1, rfl⟩⟩, ?_⟩
      · rw [rank_borderUpper_eq_succ_of_not_and C' w (w ⬝ᵥ w) (fun h ↦ hw.2.2 h.2), hC'rank]
      · simpa [p] using hw.2.2
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCmem, _⟩
      rcases mem_choleskyZeroRankFinset.mp hCmem with ⟨hCtri, _, hCmul⟩
      have hCeq := borderUpper_eq_self_of_isUpperTriangular hCtri
      have hcd := ((transpose_borderUpper_mul_self_eq_zero_iff_zmod_two
        (leadingBlock C) (lastColInit C) (lastDiag C)).mp (hCeq.symm ▸ hCmul)).2.2
      simpa [← hcd] using hCeq
    · rintro ⟨C', w⟩ _
      ext <;> simp
  have hs1 : s1.card = 2 ^ (r + 1) * (choleskyZeroRankFinset n (r + 1)).card := by
    rw [Finset.card_sigma]
    calc
      ∑ C' ∈ choleskyZeroRankFinset n (r + 1),
          (Finset.univ.filter (· ∈ LinearMap.range C'.mulVecLin)).card
        = ∑ _C' ∈ choleskyZeroRankFinset n (r + 1), 2 ^ (r + 1) := by
          refine Finset.sum_congr rfl fun C' hC' ↦ ?_
          rw [card_filter_mem_submodule, ← Matrix.rank,
            (mem_choleskyZeroRankFinset.mp hC').2.1]
      _ = 2 ^ (r + 1) * (choleskyZeroRankFinset n (r + 1)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hs2 : s2.card = (2 ^ (n - r) - 2 ^ r) * (choleskyZeroRankFinset n r).card := by
    rw [Finset.card_sigma]
    calc
      ∑ C' ∈ choleskyZeroRankFinset n r,
          (Finset.univ.filter (fun w : Fin n → ZMod 2 ↦
            w ∈ LinearMap.ker C'ᵀ.mulVecLin ∧ w ∉ LinearMap.range C'.mulVecLin)).card
        = ∑ _C' ∈ choleskyZeroRankFinset n r, (2 ^ (n - r) - 2 ^ r) := by
          refine Finset.sum_congr rfl fun C' hC' ↦ ?_
          rcases mem_choleskyZeroRankFinset.mp hC' with ⟨_, hrank, hmul⟩
          have hle : LinearMap.range C'.mulVecLin ≤ LinearMap.ker C'ᵀ.mulVecLin :=
            range_mulVecLin_le_ker_of_mul_eq_zero hmul
          rw [card_filter_mem_and_notMem_submodule hle, finrank_ker_mulVecLin_eq,
            Matrix.rank_transpose, ← Matrix.rank, hrank]
      _ = (2 ^ (n - r) - 2 ^ r) * (choleskyZeroRankFinset n r).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsplit, hbij1, hbij2, hs1, hs2]

/-- Exact formula $|\mathcal{C}_n(r)| = \text{zeroRootRankCount}(n, r)$ for all
$n, r \in \mathbb{N}$. -/
theorem card_choleskyZeroRankFinset_eq_zeroRootRankCount (n r : ℕ) :
    (choleskyZeroRankFinset n r).card = zeroRootRankCount n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => rw [choleskyZeroRankFinset_zero, Finset.card_singleton, zeroRootRankCount_zero_zero]
    | succ r =>
      rw [choleskyZeroRankFinset_eq_empty_of_lt (by omega), Finset.card_empty,
        zeroRootRankCount_zero_succ]
  | succ n ih =>
    cases r with
    | zero => rw [choleskyZeroRankFinset_zero, Finset.card_singleton, zeroRootRankCount_succ_zero]
    | succ r =>
      rw [card_choleskyZeroRankFinset_succ_succ, ih (r + 1), ih r, zeroRootRankCount_succ_succ]

/-- For every $n, r \in \mathbb{N}$, the number of $n \times n$ upper-triangular square roots of
zero of rank $r$ over $\mathbb{F}_2$ equals the number of $n \times n$ Cholesky roots of the zero
matrix of rank $r$ over $\mathbb{F}_2$: $|\mathcal{B}_n(r)| = |\mathcal{C}_n(r)|$. -/
theorem card_upperSqZeroRankFinset_eq_card_choleskyZeroRankFinset (n r : ℕ) :
    (upperSqZeroRankFinset n r).card = (choleskyZeroRankFinset n r).card := by
  rw [card_upperSqZeroRankFinset_eq_zeroRootRankCount,
    card_choleskyZeroRankFinset_eq_zeroRootRankCount]

/-- For every $n \in \mathbb{N}$, $|\mathcal{B}_n| = |\mathcal{C}_n|$. -/
theorem card_upperSqZeroFinset_eq_card_choleskyZeroFinset (n : ℕ) :
    (upperSqZeroFinset n).card = (choleskyZeroFinset n).card := by
  rw [card_upperSqZeroFinset_eq_sum, card_choleskyZeroFinset_eq_sum]
  exact Finset.sum_congr rfl fun r _ ↦ card_upperSqZeroRankFinset_eq_card_choleskyZeroRankFinset n r

/-- Combined equinumerosity $|\mathcal{A}_n| = |\mathcal{B}_n| = |\mathcal{C}_n|$ for all
$n \in \mathbb{N}$. -/
theorem card_upperInvolutionFinset_eq_card_choleskyZeroFinset (n : ℕ) :
    (upperInvolutionFinset n).card = (choleskyZeroFinset n).card :=
  (card_upperInvolutionFinset_eq_card_upperSqZeroFinset n).trans
    (card_upperSqZeroFinset_eq_card_choleskyZeroFinset n)

end CountingAndTheorem1

section Benchmarks

/-- Concrete benchmark evaluation: $|\mathcal{B}_4(2)| = 10$. -/
theorem card_upperSqZeroRankFinset_four_two : (upperSqZeroRankFinset 4 2).card = 10 := by
  rw [card_upperSqZeroRankFinset_eq_zeroRootRankCount]
  decide

/-- Concrete benchmark evaluation: $|\mathcal{C}_4(2)| = 10$. -/
theorem card_choleskyZeroRankFinset_four_two : (choleskyZeroRankFinset 4 2).card = 10 := by
  rw [card_choleskyZeroRankFinset_eq_zeroRootRankCount]
  decide

/-- Concrete benchmark evaluation: $|\mathcal{B}_4| = 28$. -/
theorem card_upperSqZeroFinset_four : (upperSqZeroFinset 4).card = 28 := by
  rw [card_upperSqZeroFinset_eq_sum]
  simp_rw [card_upperSqZeroRankFinset_eq_zeroRootRankCount]
  decide

/-- Concrete benchmark evaluation: $|\mathcal{C}_4| = 28$. -/
theorem card_choleskyZeroFinset_four : (choleskyZeroFinset 4).card = 28 := by
  rw [← card_upperSqZeroFinset_eq_card_choleskyZeroFinset]
  exact card_upperSqZeroFinset_four

/-- Concrete benchmark evaluation: $|\mathcal{A}_4| = 28$. -/
theorem card_upperInvolutionFinset_four : (upperInvolutionFinset 4).card = 28 := by
  rw [card_upperInvolutionFinset_eq_card_upperSqZeroFinset]
  exact card_upperSqZeroFinset_four

end Benchmarks

end Papers.arxiv_2512_12496
