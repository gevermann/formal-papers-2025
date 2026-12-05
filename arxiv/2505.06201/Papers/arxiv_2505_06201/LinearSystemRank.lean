module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear System Rank and Rouché–Capelli Theorem

This module formalizes the augmented matrix $(A \mid B)$ and the Rouché–Capelli rank theorem for
non-homogeneous linear systems $A X = B$ over fields and finite fields, together with kernel
translation equivalences and linear-system uniqueness criteria used in the time-domain and
frequency-domain decoding methods of `arXiv:2505.06201v1` (Section 5).

## Main declarations

* `Papers.arxiv_2505_06201.augmentedMatrix`: the augmented matrix $(A \mid B)$ of a coefficient
  matrix `A : Matrix m n F` and right-hand side vector `B : m → F`, defined as
  `Matrix.fromCols A (fun i _ ↦ B i) : Matrix m (n ⊕ Unit) F`.
* `Papers.arxiv_2505_06201.range_mulVecLin_augmentedMatrix`: the column space of
  `(augmentedMatrix A B)` is `LinearMap.range A.mulVecLin ⊔ Submodule.span F {B}`.
* `Papers.arxiv_2505_06201.rank_le_rank_augmentedMatrix`: the rank inequality
  `A.rank ≤ (augmentedMatrix A B).rank`.
* `Papers.arxiv_2505_06201.rank_eq_rank_augmentedMatrix_iff_mem_range` and
  `Papers.arxiv_2505_06201.rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq`: consistency of
  `A *ᵥ X = B` is equivalent to `A.rank = (augmentedMatrix A B).rank`.
* `Papers.arxiv_2505_06201.rank_eq_card_iff_mulVecLin_injective`: `A.rank = Fintype.card n` if
  and only if `A.mulVecLin` is injective.
* `Papers.arxiv_2505_06201.rankThm_unique` and `Papers.arxiv_2505_06201.rankThm_unique_iff`:
  Rouché–Capelli unique-solution theorem when `A.rank = (augmentedMatrix A B).rank` and
  `A.rank = Fintype.card n`.
* `Papers.arxiv_2505_06201.kerEquivSolutions`: translation by a particular solution $X_0$ yields
  an equivalence `LinearMap.ker A.mulVecLin ≃ {X : n → F // A *ᵥ X = B}`.
* `Papers.arxiv_2505_06201.rankThm_card_solutions`,
  `Papers.arxiv_2505_06201.rankThm_card_solutions_of_lt`,
  `Papers.arxiv_2505_06201.rankThm_finset_card_solutions`, and
  `Papers.arxiv_2505_06201.rankThm_finset_card_solutions_of_lt`: over a finite field $F$, a
  consistent system $A X = B$ in $t = \mathrm{card}(n)$ unknowns has
  $|F|^{t - \mathrm{rank}(A)}$ solutions under standard Lean axioms.
* `Papers.arxiv_2505_06201.rankThm_exists_ne_solutions_of_lt`: if
  `A.rank = (augmentedMatrix A B).rank` and `A.rank < Fintype.card n`, there exist two distinct
  solutions $X_1 \neq X_2$ of $A X = B$.
* `Papers.arxiv_2505_06201.rankThm_inconsistent` and
  `Papers.arxiv_2505_06201.rankThm_inconsistent_iff`: if `A.rank ≠ (augmentedMatrix A B).rank`,
  the system $A X = B$ has no solution.
* `Papers.arxiv_2505_06201.existsUnique_mulVec_eq_of_injective_of_exists`,
  `Papers.arxiv_2505_06201.rank_eq_and_existsUnique_of_exists_of_unique`, and
  `Papers.arxiv_2505_06201.rank_eq_and_existsUnique_of_injective_map`: linear-system uniqueness
  criteria used in Method II and Method III.

## Source correspondence

* `\label{RankThm}` (Theorem 14, lines 1134–1141):
  * Part (1) (line 1137): `Papers.arxiv_2505_06201.rankThm_unique`,
    `Papers.arxiv_2505_06201.rankThm_unique_iff`.
  * Part (2) (line 1138): `Papers.arxiv_2505_06201.rankThm_card_solutions_of_lt`,
    `Papers.arxiv_2505_06201.rankThm_finset_card_solutions_of_lt`,
    `Papers.arxiv_2505_06201.rankThm_card_solutions`,
    `Papers.arxiv_2505_06201.rankThm_finset_card_solutions`,
    `Papers.arxiv_2505_06201.rankThm_exists_ne_solutions_of_lt`.
  * Part (3) (line 1139): `Papers.arxiv_2505_06201.rankThm_inconsistent`,
    `Papers.arxiv_2505_06201.rankThm_inconsistent_iff`.
* `\label{NonHomoTD}` (Theorem 15 proof infrastructure, lines 1199–1226) and Theorem 16 (lines
  1322–1327): `Papers.arxiv_2505_06201.existsUnique_mulVec_eq_of_injective_of_exists`,
  `Papers.arxiv_2505_06201.rank_eq_and_existsUnique_of_exists_of_unique`,
  `Papers.arxiv_2505_06201.rank_eq_and_existsUnique_of_injective_map`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06201

open Matrix

/-! ### Augmented matrix $(A \mid B)$ -/

section AugmentedMatrix

variable {m n F : Type*}

/-- The augmented matrix $(A \mid B) \in F^{m \times (n \oplus 1)}$ obtained by appending the
right-hand side column vector `B : m → F` to the coefficient matrix `A : Matrix m n F`. -/
def augmentedMatrix (A : Matrix m n F) (B : m → F) : Matrix m (n ⊕ Unit) F :=
  Matrix.fromCols A (fun i _ ↦ B i)

theorem augmentedMatrix_def (A : Matrix m n F) (B : m → F) :
    augmentedMatrix A B = Matrix.fromCols A (fun i _ ↦ B i) := by
  rfl

@[simp, grind =]
theorem augmentedMatrix_inl (A : Matrix m n F) (B : m → F) (i : m) (j : n) :
    augmentedMatrix A B i (Sum.inl j) = A i j := by
  rfl

@[simp, grind =]
theorem augmentedMatrix_inr (A : Matrix m n F) (B : m → F) (i : m) (u : Unit) :
    augmentedMatrix A B i (Sum.inr u) = B i := by
  rfl

end AugmentedMatrix

section MulVec

variable {m n F : Type*} [CommSemiring F] [Fintype n]

@[simp, grind =]
theorem augmentedMatrix_mulVec_sumElim (A : Matrix m n F) (B : m → F) (X : n → F)
    (c : Unit → F) :
    augmentedMatrix A B *ᵥ Sum.elim X c = A *ᵥ X + c () • B := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Multiplying the augmented matrix $(A \mid B)$ by a block vector `Y : n ⊕ Unit → F` yields
`A *ᵥ (Y ∘ Sum.inl) + Y (Sum.inr ()) • B`. -/
theorem augmentedMatrix_mulVec (A : Matrix m n F) (B : m → F) (Y : n ⊕ Unit → F) :
    augmentedMatrix A B *ᵥ Y = A *ᵥ (Y ∘ Sum.inl) + Y (Sum.inr ()) • B := by
  simpa using augmentedMatrix_mulVec_sumElim A B (Y ∘ Sum.inl) (Y ∘ Sum.inr)

end MulVec

/-! ### Column space and rank of the augmented matrix -/

section Range

variable {m n F : Type*} [CommSemiring F] [Fintype n]

/-- The range (column space) of `(augmentedMatrix A B).mulVecLin` is the supremum of the column
space `LinearMap.range A.mulVecLin` and the line `Submodule.span F {B}`. -/
theorem range_mulVecLin_augmentedMatrix (A : Matrix m n F) (B : m → F) :
    LinearMap.range (augmentedMatrix A B).mulVecLin =
      LinearMap.range A.mulVecLin ⊔ Submodule.span F {B} := by
  ext y
  rw [Submodule.mem_sup, LinearMap.mem_range]
  constructor
  · rintro ⟨Y, rfl⟩
    refine ⟨A *ᵥ (Y ∘ Sum.inl), ⟨Y ∘ Sum.inl, rfl⟩, Y (Sum.inr ()) • B,
      Submodule.mem_span_singleton.mpr ⟨Y (Sum.inr ()), rfl⟩, ?_⟩
    exact (augmentedMatrix_mulVec A B Y).symm
  · rintro ⟨u, ⟨X, rfl⟩, v, hv, rfl⟩
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨Sum.elim X (fun _ ↦ c), ?_⟩
    exact augmentedMatrix_mulVec_sumElim A B X (fun _ ↦ c)

/-- The column space of `A` is contained in the column space of `(augmentedMatrix A B)`. -/
theorem range_mulVecLin_le_range_mulVecLin_augmentedMatrix (A : Matrix m n F) (B : m → F) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range (augmentedMatrix A B).mulVecLin := by
  rw [range_mulVecLin_augmentedMatrix]
  exact le_sup_left

end Range

section RankOverField

variable {m n F : Type*} [Field F] [Fintype n]

/-- Appending a column vector `B` to `A` does not decrease the matrix rank:
$\mathrm{rank}(A) \le \mathrm{rank}(A \mid B)$. -/
theorem rank_le_rank_augmentedMatrix (A : Matrix m n F) (B : m → F) :
    A.rank ≤ (augmentedMatrix A B).rank := by
  rw [Matrix.rank, Matrix.rank]
  exact Submodule.finrank_mono (range_mulVecLin_le_range_mulVecLin_augmentedMatrix A B)

/-- The rank of `A` equals the rank of `(augmentedMatrix A B)` if and only if `B` lies in the
column space `LinearMap.range A.mulVecLin`. -/
theorem rank_eq_rank_augmentedMatrix_iff_mem_range (A : Matrix m n F) (B : m → F) :
    A.rank = (augmentedMatrix A B).rank ↔ B ∈ LinearMap.range A.mulVecLin := by
  constructor
  · intro h
    have hEq : LinearMap.range A.mulVecLin =
        LinearMap.range (augmentedMatrix A B).mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq
        (range_mulVecLin_le_range_mulVecLin_augmentedMatrix A B) h
    rw [hEq, range_mulVecLin_augmentedMatrix]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self B)
  · intro hB
    have hle : Submodule.span F {B} ≤ LinearMap.range A.mulVecLin := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hB
    rw [Matrix.rank, Matrix.rank, range_mulVecLin_augmentedMatrix, sup_eq_left.mpr hle]

/-- Rouché–Capelli consistency theorem: $\mathrm{rank}(A) = \mathrm{rank}(A \mid B)$ if and only if
the linear system $A X = B$ has at least one solution $X \in F^n$. -/
theorem rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq (A : Matrix m n F) (B : m → F) :
    A.rank = (augmentedMatrix A B).rank ↔ ∃ X : n → F, A *ᵥ X = B := by
  rw [rank_eq_rank_augmentedMatrix_iff_mem_range, LinearMap.mem_range]
  rfl

/-! ### Rouché–Capelli Part (3): Inconsistent systems -/

/-- If $\mathrm{rank}(A) \neq \mathrm{rank}(A \mid B)$, then the linear system $A X = B$ is
inconsistent (has no solution in $F^n$). -/
theorem rankThm_inconsistent {A : Matrix m n F} {B : m → F}
    (h : A.rank ≠ (augmentedMatrix A B).rank) :
    ¬ ∃ X : n → F, A *ᵥ X = B := by
  rwa [← rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq]

/-- The linear system $A X = B$ has no solution if and only if
$\mathrm{rank}(A) \neq \mathrm{rank}(A \mid B)$. -/
theorem rankThm_inconsistent_iff (A : Matrix m n F) (B : m → F) :
    A.rank ≠ (augmentedMatrix A B).rank ↔ ¬ ∃ X : n → F, A *ᵥ X = B :=
  (rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).not

/-! ### Kernel dimension and Rouché–Capelli Part (1): Unique solution -/

/-- By rank-nullity, the dimension of the null space $\ker(A)$ is
$\mathrm{card}(n) - \mathrm{rank}(A)$. -/
theorem finrank_ker_mulVecLin (A : Matrix m n F) :
    Module.finrank F (LinearMap.ker A.mulVecLin) = Fintype.card n - A.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, ← Matrix.rank] at h
  omega

/-- A matrix `A : Matrix m n F` over a field has full column rank $\mathrm{rank}(A) = |n|$ if and
only if its linear map `A.mulVecLin` is injective. -/
theorem rank_eq_card_iff_mulVecLin_injective (A : Matrix m n F) :
    A.rank = Fintype.card n ↔ Function.Injective A.mulVecLin := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, ← Matrix.rank] at h
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- Rouché–Capelli Part (1): if $\mathrm{rank}(A) = \mathrm{rank}(A \mid B)$ and
$\mathrm{rank}(A) = |n|$, then the linear system $A X = B$ has a unique solution $X \in F^n$. -/
theorem rankThm_unique {A : Matrix m n F} {B : m → F}
    (hAB : A.rank = (augmentedMatrix A B).rank) (hA : A.rank = Fintype.card n) :
    ∃! X : n → F, A *ᵥ X = B := by
  obtain ⟨X₀, hX₀⟩ := (rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).mp hAB
  have hinj : Function.Injective A.mulVecLin :=
    (rank_eq_card_iff_mulVecLin_injective A).mp hA
  refine ⟨X₀, hX₀, fun X hX ↦ hinj ?_⟩
  simpa [Matrix.mulVecLin_apply, hX₀] using hX

/-- The linear system $A X = B$ has a unique solution if and only if
$\mathrm{rank}(A) = \mathrm{rank}(A \mid B)$ and $\mathrm{rank}(A) = |n|$. -/
theorem rankThm_unique_iff (A : Matrix m n F) (B : m → F) :
    (A.rank = (augmentedMatrix A B).rank ∧ A.rank = Fintype.card n) ↔
      ∃! X : n → F, A *ᵥ X = B := by
  constructor
  · rintro ⟨hAB, hA⟩
    exact rankThm_unique hAB hA
  · rintro ⟨X₀, hX₀, huniq⟩
    refine ⟨(rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).mpr ⟨X₀, hX₀⟩, ?_⟩
    rw [rank_eq_card_iff_mulVecLin_injective, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro K hK
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hK
    have hXK : A *ᵥ (X₀ + K) = B := by
      rw [Matrix.mulVec_add, hX₀, hK, add_zero]
    have hEq : X₀ + K = X₀ := huniq (X₀ + K) hXK
    exact add_left_cancel (hEq.trans (add_zero X₀).symm)

/-- If `A.mulVecLin` is injective and $A X = B$ has at least one solution, then
$\mathrm{rank}(A) = \mathrm{rank}(A \mid B) = |n|$ and the solution is unique. -/
theorem existsUnique_mulVec_eq_of_injective_of_exists {A : Matrix m n F} {B : m → F}
    (hinj : Function.Injective A.mulVecLin) (hex : ∃ X : n → F, A *ᵥ X = B) :
    A.rank = (augmentedMatrix A B).rank ∧ A.rank = Fintype.card n ∧
      ∃! X : n → F, A *ᵥ X = B := by
  have hAB : A.rank = (augmentedMatrix A B).rank :=
    (rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).mpr hex
  have hA : A.rank = Fintype.card n :=
    (rank_eq_card_iff_mulVecLin_injective A).mpr hinj
  exact ⟨hAB, hA, rankThm_unique hAB hA⟩

end RankOverField

/-! ### Kernel translation equivalence and Rouché–Capelli Part (2): Solution count -/

section KerEquivSolutions

variable {m n F : Type*} [CommRing F] [Fintype n]

/-- Given a particular solution `X₀` of `A *ᵥ X₀ = B`, translation by `X₀` defines a bijection
between the null space `LinearMap.ker A.mulVecLin` and the solution set
`{X : n → F // A *ᵥ X = B}`. -/
def kerEquivSolutions {A : Matrix m n F} {B : m → F} {X₀ : n → F} (hX₀ : A *ᵥ X₀ = B) :
    LinearMap.ker A.mulVecLin ≃ {X : n → F // A *ᵥ X = B} where
  toFun K := ⟨X₀ + K.1, by
    have hK : A *ᵥ K.1 = 0 := LinearMap.mem_ker.mp K.2
    rw [Matrix.mulVec_add, hX₀, hK, add_zero]⟩
  invFun X := ⟨X.1 - X₀, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, X.2, hX₀, sub_self]⟩
  left_inv K := by
    ext i
    simp
  right_inv X := by
    ext i
    simp

theorem kerEquivSolutions_def {A : Matrix m n F} {B : m → F} {X₀ : n → F} (hX₀ : A *ᵥ X₀ = B) :
    kerEquivSolutions hX₀ =
      { toFun := fun K ↦ ⟨X₀ + K.1, by
          have hK : A *ᵥ K.1 = 0 := LinearMap.mem_ker.mp K.2
          rw [Matrix.mulVec_add, hX₀, hK, add_zero]⟩
        invFun := fun X ↦ ⟨X.1 - X₀, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, X.2, hX₀, sub_self]⟩
        left_inv := fun K ↦ by ext i; simp
        right_inv := fun X ↦ by ext i; simp } := by
  rfl

@[simp, grind =]
theorem kerEquivSolutions_apply_coe {A : Matrix m n F} {B : m → F} {X₀ : n → F}
    (hX₀ : A *ᵥ X₀ = B) (K : LinearMap.ker A.mulVecLin) :
    (kerEquivSolutions hX₀ K : n → F) = X₀ + K.1 := by
  rfl

@[simp, grind =]
theorem kerEquivSolutions_symm_apply_coe {A : Matrix m n F} {B : m → F} {X₀ : n → F}
    (hX₀ : A *ᵥ X₀ = B) (X : {X : n → F // A *ᵥ X = B}) :
    ((kerEquivSolutions hX₀).symm X : n → F) = X.1 - X₀ := by
  rfl

end KerEquivSolutions

section MultipleSolutions

variable {m n F : Type*} [Field F] [Fintype n]

/-- When $\mathrm{rank}(A) = \mathrm{rank}(A \mid B) < |n|$, the system $A X = B$ has at least two
distinct solutions $X_1 \neq X_2$ in $F^n$. -/
theorem rankThm_exists_ne_solutions_of_lt {A : Matrix m n F} {B : m → F}
    (hAB : A.rank = (augmentedMatrix A B).rank) (hlt : A.rank < Fintype.card n) :
    ∃ X₁ X₂ : n → F, X₁ ≠ X₂ ∧ A *ᵥ X₁ = B ∧ A *ᵥ X₂ = B := by
  obtain ⟨X₀, hX₀⟩ := (rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).mp hAB
  have hker_pos : 0 < Module.finrank F (LinearMap.ker A.mulVecLin) := by
    rw [finrank_ker_mulVecLin]
    exact Nat.sub_pos_of_lt hlt
  have hker_ne_bot : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨K, hKmem, hKne⟩ := (Submodule.ne_bot_iff _).mp hker_ne_bot
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hKmem
  refine ⟨X₀, X₀ + K, ?_, hX₀, ?_⟩
  · intro hEq
    apply hKne
    exact add_left_cancel (hEq.symm.trans (add_zero X₀).symm)
  · rw [Matrix.mulVec_add, hX₀, hKmem, add_zero]

/-- If $A X = B$ has at least one solution and any two solutions of $A X = B$ are equal, then
$\mathrm{rank}(A) = \mathrm{rank}(A \mid B) = |n|$ and the system has a unique solution. -/
theorem rank_eq_and_existsUnique_of_exists_of_unique {A : Matrix m n F} {B : m → F}
    (hex : ∃ X : n → F, A *ᵥ X = B)
    (huniq : ∀ X₁ X₂ : n → F, A *ᵥ X₁ = B → A *ᵥ X₂ = B → X₁ = X₂) :
    A.rank = (augmentedMatrix A B).rank ∧ A.rank = Fintype.card n ∧
      ∃! X : n → F, A *ᵥ X = B := by
  have hAB : A.rank = (augmentedMatrix A B).rank :=
    (rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).mpr hex
  have hA : A.rank = Fintype.card n := by
    refine le_antisymm (Matrix.rank_le_card_width A) ?_
    by_contra! hlt
    obtain ⟨X₁, X₂, hne, hX₁, hX₂⟩ := rankThm_exists_ne_solutions_of_lt hAB hlt
    exact hne (huniq X₁ X₂ hX₁ hX₂)
  exact ⟨hAB, hA, rankThm_unique hAB hA⟩

/-- If $A X = B$ has at least one solution and an injective map `embed : (n → F) → E` takes equal
values on all solutions of $A X = B$, then $\mathrm{rank}(A) = \mathrm{rank}(A \mid B) = |n|$ and
the system has a unique solution. -/
theorem rank_eq_and_existsUnique_of_injective_map {E : Type*} {A : Matrix m n F} {B : m → F}
    {embed : (n → F) → E} (hinj : Function.Injective embed) (hex : ∃ X : n → F, A *ᵥ X = B)
    (heq : ∀ X₁ X₂ : n → F, A *ᵥ X₁ = B → A *ᵥ X₂ = B → embed X₁ = embed X₂) :
    A.rank = (augmentedMatrix A B).rank ∧ A.rank = Fintype.card n ∧
      ∃! X : n → F, A *ᵥ X = B :=
  rank_eq_and_existsUnique_of_exists_of_unique hex fun X₁ X₂ h₁ h₂ ↦ hinj (heq X₁ X₂ h₁ h₂)

end MultipleSolutions

section FiniteFieldSolutions

variable {m n F : Type*} [Field F] [Fintype F] [Fintype n]

/-- Over a finite field $F$, any consistent linear system $A X = B$ (satisfying
$\mathrm{rank}(A) = \mathrm{rank}(A \mid B)$) has exactly $|F|^{|n| - \mathrm{rank}(A)}$
solutions in $F^n$. -/
theorem rankThm_card_solutions {A : Matrix m n F} {B : m → F}
    (hAB : A.rank = (augmentedMatrix A B).rank) :
    Nat.card {X : n → F // A *ᵥ X = B} = (Fintype.card F) ^ (Fintype.card n - A.rank) := by
  obtain ⟨X₀, hX₀⟩ := (rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).mp hAB
  rw [Nat.card_congr (kerEquivSolutions hX₀).symm, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_eq_fintype_card, finrank_ker_mulVecLin]

/-- Rouché–Capelli Part (2): over a finite field $F$, if
$\mathrm{rank}(A) = \mathrm{rank}(A \mid B) < |n|$, then the linear system $A X = B$ has
$|F|^{|n| - \mathrm{rank}(A)}$ solutions in $F^n$. -/
theorem rankThm_card_solutions_of_lt {A : Matrix m n F} {B : m → F}
    (hAB : A.rank = (augmentedMatrix A B).rank) (hlt : A.rank < Fintype.card n) :
    Nat.card {X : n → F // A *ᵥ X = B} = (Fintype.card F) ^ (Fintype.card n - A.rank) := by
  obtain ⟨X₀, hX₀⟩ := (rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).mp hAB
  have hsub : A.rank + (Fintype.card n - A.rank) = Fintype.card n := Nat.add_sub_of_le hlt.le
  have hker : Module.finrank F (LinearMap.ker A.mulVecLin) = Fintype.card n - A.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, ← Matrix.rank, ← hsub] at h
    exact Nat.add_left_cancel h
  rw [Nat.card_congr (kerEquivSolutions hX₀).symm, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_eq_fintype_card, hker]

/-- Over a finite field $F$, the `Finset` of solutions `{X : n → F | A *ᵥ X = B}` of a consistent
linear system $A X = B$ has cardinality $|F|^{|n| - \mathrm{rank}(A)}$. -/
theorem rankThm_finset_card_solutions [Fintype m] [DecidableEq n] [DecidableEq F]
    {A : Matrix m n F} {B : m → F} (hAB : A.rank = (augmentedMatrix A B).rank) :
    (Finset.univ.filter fun X : n → F ↦ A *ᵥ X = B).card =
      (Fintype.card F) ^ (Fintype.card n - A.rank) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, rankThm_card_solutions hAB]

/-- Rouché–Capelli Part (2) (`Finset.card` formulation): over a finite field $F$, if
$\mathrm{rank}(A) = \mathrm{rank}(A \mid B) < |n|$, then the `Finset` of solutions of $A X = B$ has
cardinality $|F|^{|n| - \mathrm{rank}(A)}$. -/
theorem rankThm_finset_card_solutions_of_lt [Fintype m] [DecidableEq n] [DecidableEq F]
    {A : Matrix m n F} {B : m → F}
    (hAB : A.rank = (augmentedMatrix A B).rank) (hlt : A.rank < Fintype.card n) :
    (Finset.univ.filter fun X : n → F ↦ A *ᵥ X = B).card =
      (Fintype.card F) ^ (Fintype.card n - A.rank) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, rankThm_card_solutions_of_lt hAB hlt]

end FiniteFieldSolutions

end Papers.arxiv_2505_06201
end
