module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamolidin K. Abdurakhmanov, "The
   Combinatorial Rank of Subsets: Metric Density in Finite Hamming Spaces", arXiv:2506.13081
   (v1), https://arxiv.org/abs/2506.13081v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CombinatorialRank

/-!
# Section 2: Preliminaries, Faces, Combinatorial Rank, and Hamming Isometry

This module formalizes Section 2 of Jamolidin K. Abdurakhmanov,
*The Combinatorial Rank of Subsets: Metric Density in Finite Hamming Spaces*, `arXiv:2506.13081v1`:

- The ambient Hamming space $E_q^n$ (`Fin n → Fin q`) equipped with the Hamming distance $d_H$.
- Coordinate $k$-dimensional faces `Face n q` and their exact count
  $\binom{n}{k} q^{n - k}$ (`card_face_dim`, `ncard_setOf_isFaceOfDim`).
- Definition 2.1: combinatorial rank `rank A` ($R(A)$), proved equivalent
  both to the minimum dimension of a face containing $A$ (`rank_eq_sInf_faceDim`) and to the number
  of non-constant columns in the row matrix $M_A$ (`rank_eq_nonConstantCols_rowMatrix`).
- Remark 2.2: comparison between linear dimension $\dim L$ and combinatorial rank $R(L)$ for
  linear subspaces (`linearSubspace_finrank_le_rank`,
  `linearSubspace_rank_le_sub_one_of_hyperplane`, and concrete separation witness
  `remark_subspace_rank_ne_finrank`).
- Hamming isometry `IsIsometric` between subsets of $E_q^n$ and Example 2.3 exhibiting two
  isometric $4$-element subsets of $E_2^4$ with combinatorial ranks $3$ and $4$
  (`isIsometric_exampleIsoA_exampleIsoB`, `rank_exampleIsoA`, `rank_exampleIsoB`).
- Pairwise Hamming distance sum `distanceSum A` ($D_A$) and its isometry invariance
  (`IsIsometric.distanceSum_eq`).

## Source correspondence

* `main.tex` (`arXiv:2506.13081v1`, Section 2 `\label{sec:prelim}`):
  - Faces and face counting: `Face`, `card_face_dim`, `ncard_setOf_isFaceOfDim`.
  - `\label{def:rank}`: `rank`, `rank_eq_sInf_faceDim`, `rank_eq_nonConstantCols_rowMatrix`.
  - Remark 2.2: `linearSubspace_finrank_le_rank`,
    `linearSubspace_rank_le_sub_one_of_hyperplane`, `remark_subspace_rank_ne_finrank`.
  - Isometry and Example 2.3: `IsIsometric`, `exampleIsoA`, `exampleIsoB`,
    `exampleIsoA_pairwise_dist`, `exampleIsoB_pairwise_dist`,
    `isIsometric_exampleIsoA_exampleIsoB`, `rank_exampleIsoA`, `rank_exampleIsoB`,
    `rank_exampleIsoA_ne_exampleIsoB`.
  - Distance sum: `distanceSum`, `orderedDistanceSum`,
    `two_mul_distanceSum_eq_orderedDistanceSum`, `IsIsometric.distanceSum_eq`.

## Formalization Notes

See `README.md#formalization-notes` for the unordered- vs. ordered-pair summation convention
in $D_A$.
-/

public section

namespace Papers.arxiv_2506_13081

open Finset Function

/-- The finite alphabet $E_q = \{0, 1, \dots, q - 1\}$ modeled canonically as `Fin q`. -/
abbrev EqSpace (q : ℕ) : Type :=
  Fin q

/-- The finite $n$-dimensional Hamming space $E_q^n$ modeled canonically as `Fin n → Fin q`. -/
abbrev HammingSpace (n q : ℕ) : Type :=
  Fin n → Fin q

/-- Hamming distance $d_H(x, y) = |\{i : x_i \neq y_i\}|$ on `Fin n → Fin q`. -/
abbrev hammingDistance {n q : ℕ} (x y : Fin n → Fin q) : ℕ :=
  hammingDist x y

/-- A coordinate face of $E_q^n$, where `freeCoords` varies freely and the remaining coordinates
are fixed. -/
abbrev Face (n q : ℕ) : Type :=
  TauCeti.CoordinateFace (Fin n) (Fin q)

/-- The number of $k$-dimensional coordinate faces of $E_q^n$ is $\binom{n}{k} q^{n - k}$. -/
theorem card_face_dim (n q k : ℕ) :
    Fintype.card {F : Face n q // F.dim = k} = Nat.choose n k * q ^ (n - k) := by
  simpa using TauCeti.CoordinateFace.card_coordinateFace_dim (ι := Fin n) (α := Fin q) k

/-- When $q \ge 2$, the family of $k$-dimensional face subsets of $E_q^n$ has exact cardinality
$\binom{n}{k} q^{n - k}$. -/
theorem ncard_setOf_isFaceOfDim {n q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    {S : Set (Fin n → Fin q) | TauCeti.IsCoordinateFaceOfDim k S}.ncard =
      Nat.choose n k * q ^ (n - k) := by
  have hq' : 2 ≤ Fintype.card (Fin q) := by simpa using hq
  simpa using TauCeti.ncard_setOf_isCoordinateFaceOfDim (ι := Fin n) (α := Fin q) hq' k

/-- The combinatorial rank $R(A)$ of a subset $A \subseteq E_q^n$, defined as the number of
non-constant columns of $A$. -/
def rank {n q : ℕ} (A : Finset (Fin n → Fin q)) : ℕ :=
  TauCeti.combinatorialRank A

/-- Definitional expansion of `Papers.arxiv_2506_13081.rank`. -/
theorem rank_def {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    rank A = TauCeti.combinatorialRank A := (rfl)

/-- For $q \ge 1$, `rank A` equals the dimension of the smallest coordinate face of $E_q^n$
containing $A$. -/
theorem rank_eq_sInf_faceDim {n q : ℕ} (hq : 1 ≤ q) (A : Finset (Fin n → Fin q)) :
    rank A = sInf {k | ∃ F : Face n q, F.dim = k ∧ (A : Set (Fin n → Fin q)) ⊆ F} := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [rank_def]
  exact TauCeti.combinatorialRank_eq_sInf_faceDim A

/-- `rank A` equals the number of non-constant columns in the matrix $M_A$ whose rows are the
vectors of $A$ under any row enumeration `e : Fin A.card ≃ A`. -/
theorem rank_eq_nonConstantCols_rowMatrix {n q : ℕ} (A : Finset (Fin n → Fin q))
    (e : Fin A.card ≃ A) :
    rank A =
      (Finset.univ.filter fun i : Fin n ↦
        ∃ r₁ r₂ : Fin A.card, TauCeti.rowMatrix A e r₁ i ≠ TauCeti.rowMatrix A e r₂ i).card := by
  rw [rank_def]
  exact TauCeti.combinatorialRank_eq_card_nonConstantCols_rowMatrix A e

/-- For any linear subspace $L$ of $F^n$ over a finite field $F$, $\dim_F L \le R(L)$. -/
theorem linearSubspace_finrank_le_rank {n : ℕ} {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (L : Submodule F (Fin n → F)) :
    Module.finrank F L ≤
      TauCeti.combinatorialRank (L : Set (Fin n → F)).toFinite.toFinset :=
  TauCeti.LinearCode.finrank_le_combinatorialRank L

/-- If a linear subspace $L$ of $F^n$ over a finite field $F$ is contained in a coordinate
hyperplane $\{x : x_i = 0\}$, then $R(L) \le n - 1$. -/
theorem linearSubspace_rank_le_sub_one_of_hyperplane {n : ℕ} {F : Type*} [Field F] [Finite F]
    [DecidableEq F] (L : Submodule F (Fin n → F)) {i : Fin n} (hi : ∀ x ∈ L, x i = 0) :
    TauCeti.combinatorialRank (L : Set (Fin n → F)).toFinite.toFinset ≤ n - 1 := by
  simpa using TauCeti.LinearCode.combinatorialRank_le_sub_one_of_coord_eq_zero L hi

/-- Explicit $1$-dimensional subspace of $\mathbb{F}_2^3$ contained in the hyperplane
$\{x : x_2 = 0\}$. -/
def remarkSubspace : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  Submodule.span (ZMod 2) {![1, 1, 0]}

/-- Definitional expansion of `Papers.arxiv_2506_13081.remarkSubspace`. -/
theorem remarkSubspace_def : remarkSubspace = Submodule.span (ZMod 2) {![1, 1, 0]} := (rfl)

/-- Concrete separation witness: `remarkSubspace` has dimension $1$, lies in $\{x : x_2 = 0\}$,
has combinatorial rank $2 \le 3 - 1$, and satisfies $R(L) \neq \dim L$. -/
theorem remark_subspace_rank_ne_finrank :
    Module.finrank (ZMod 2) remarkSubspace = 1 ∧
      (∀ x ∈ remarkSubspace, x 2 = 0) ∧
      TauCeti.combinatorialRank (remarkSubspace : Set (Fin 3 → ZMod 2)).toFinite.toFinset = 2 ∧
      TauCeti.combinatorialRank (remarkSubspace : Set (Fin 3 → ZMod 2)).toFinite.toFinset ≤ 3 - 1 ∧
      TauCeti.combinatorialRank (remarkSubspace : Set (Fin 3 → ZMod 2)).toFinite.toFinset ≠
        Module.finrank (ZMod 2) remarkSubspace := by
  have hne : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
  have hdim : Module.finrank (ZMod 2) remarkSubspace = 1 := by
    rw [remarkSubspace]
    exact finrank_span_singleton hne
  have hhyp : ∀ x ∈ remarkSubspace, x 2 = 0 := by
    intro x hx
    rw [remarkSubspace, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    simp
  have hrank :
      TauCeti.combinatorialRank (remarkSubspace : Set (Fin 3 → ZMod 2)).toFinite.toFinset = 2 := by
    have hset : (remarkSubspace : Set (Fin 3 → ZMod 2)).toFinite.toFinset =
        {![0, 0, 0], ![1, 1, 0]} := by
      ext x
      rw [Set.Finite.mem_toFinset, SetLike.mem_coe, remarkSubspace, Submodule.mem_span_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        fin_cases c
        · left
          ext i
          fin_cases i <;> rfl
        · right
          ext i
          fin_cases i <;> rfl
      · rintro (rfl | rfl)
        · exact ⟨0, by ext i; fin_cases i <;> rfl⟩
        · exact ⟨1, by ext i; fin_cases i <;> rfl⟩
    rw [hset, TauCeti.combinatorialRank_eq_card_filter]
    decide
  refine ⟨hdim, hhyp, hrank, ?_, ?_⟩ <;> omega

/-- Two subsets $A, B \subseteq E_q^n$ are isometric if there exists a distance-preserving
bijection $\phi : A \to B$. -/
def IsIsometric {n q : ℕ} (A B : Finset (Fin n → Fin q)) : Prop :=
  TauCeti.IsHammingIsometric A B

/-- Definitional expansion of `Papers.arxiv_2506_13081.IsIsometric`. -/
theorem isIsometric_def {n q : ℕ} (A B : Finset (Fin n → Fin q)) :
    IsIsometric A B = TauCeti.IsHammingIsometric A B := (rfl)

/-- Characterization of `Papers.arxiv_2506_13081.IsIsometric`. -/
@[simp, grind =]
theorem isIsometric_iff {n q : ℕ} (A B : Finset (Fin n → Fin q)) :
    IsIsometric A B ↔
      ∃ φ : A ≃ B, ∀ x y : A,
        hammingDistance (φ x : Fin n → Fin q) (φ y : Fin n → Fin q) =
          hammingDistance (x : Fin n → Fin q) y :=
  TauCeti.isHammingIsometric_iff A B

/-- `IsIsometric` is reflexive. -/
theorem isIsometric_refl {n q : ℕ} (A : Finset (Fin n → Fin q)) : IsIsometric A A :=
  TauCeti.isHammingIsometric_refl A

/-- `IsIsometric` is symmetric. -/
theorem isIsometric_symm {n q : ℕ} {A B : Finset (Fin n → Fin q)} (h : IsIsometric A B) :
    IsIsometric B A :=
  TauCeti.isHammingIsometric_symm h

/-- `IsIsometric` is transitive. -/
theorem isIsometric_trans {n q : ℕ} {A B C : Finset (Fin n → Fin q)}
    (hAB : IsIsometric A B) (hBC : IsIsometric B C) : IsIsometric A C :=
  TauCeti.isHammingIsometric_trans hAB hBC

/-- Helper constructing a Hamming isometry between two finite subsets indexed by `Fin m`. -/
private lemma isIsometric_of_fin_indexing {n q m : ℕ}
    {A B : Finset (Fin n → Fin q)} (vA : Fin m → (Fin n → Fin q))
    (vB : Fin m → (Fin n → Fin q)) (hvA_mem : ∀ k, vA k ∈ A) (hvB_mem : ∀ k, vB k ∈ B)
    (hvA_inj : Function.Injective vA) (hvB_inj : Function.Injective vB)
    (hvA_surj : ∀ x ∈ A, ∃ k, vA k = x) (hvB_surj : ∀ y ∈ B, ∃ k, vB k = y)
    (hdist : ∀ j k, hammingDistance (vB j) (vB k) = hammingDistance (vA j) (vA k)) :
    IsIsometric A B := by
  classical
  let eA : Fin m ≃ A :=
    { toFun := fun k ↦ ⟨vA k, hvA_mem k⟩
      invFun := fun x ↦ Classical.choose (hvA_surj x.1 x.2)
      left_inv := fun k ↦ hvA_inj (Classical.choose_spec (hvA_surj (vA k) (hvA_mem k)))
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (hvA_surj x.1 x.2)) }
  let eB : Fin m ≃ B :=
    { toFun := fun k ↦ ⟨vB k, hvB_mem k⟩
      invFun := fun y ↦ Classical.choose (hvB_surj y.1 y.2)
      left_inv := fun k ↦ hvB_inj (Classical.choose_spec (hvB_surj (vB k) (hvB_mem k)))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hvB_surj y.1 y.2)) }
  rw [isIsometric_iff]
  refine ⟨eA.symm.trans eB, fun x y ↦ ?_⟩
  have hx : vA (eA.symm x) = x.1 := Classical.choose_spec (hvA_surj x.1 x.2)
  have hy : vA (eA.symm y) = y.1 := Classical.choose_spec (hvA_surj y.1 y.2)
  change hammingDistance (vB (eA.symm x)) (vB (eA.symm y)) = hammingDistance x.1 y.1
  rw [hdist (eA.symm x) (eA.symm y), hx, hy]

/-- Explicit $4$-element subset $A = \{(0,0,0,0), (0,0,1,1), (0,1,0,1), (0,1,1,0)\} \subseteq E_2^4$
of pairwise distance $2$ and combinatorial rank $3$. -/
def exampleIsoA : Finset (Fin 4 → Fin 2) :=
  {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]}

/-- Definitional expansion of `Papers.arxiv_2506_13081.exampleIsoA`. -/
theorem exampleIsoA_def :
    exampleIsoA = {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]} := (rfl)

/-- Explicit $4$-element subset $B = \{(0,0,0,0), (0,0,1,1), (0,1,0,1), (1,0,0,1)\} \subseteq E_2^4$
of pairwise distance $2$ and combinatorial rank $4$. -/
def exampleIsoB : Finset (Fin 4 → Fin 2) :=
  {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![1, 0, 0, 1]}

/-- Definitional expansion of `Papers.arxiv_2506_13081.exampleIsoB`. -/
theorem exampleIsoB_def :
    exampleIsoB = {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![1, 0, 0, 1]} := (rfl)

/-- All distinct pairs of elements in `exampleIsoA` have Hamming distance $2$. -/
theorem exampleIsoA_pairwise_dist :
    ∀ x ∈ exampleIsoA, ∀ y ∈ exampleIsoA, x ≠ y → hammingDistance x y = 2 := by
  decide

/-- All distinct pairs of elements in `exampleIsoB` have Hamming distance $2$. -/
theorem exampleIsoB_pairwise_dist :
    ∀ x ∈ exampleIsoB, ∀ y ∈ exampleIsoB, x ≠ y → hammingDistance x y = 2 := by
  decide

/-- `exampleIsoA` and `exampleIsoB` are Hamming-isometric. -/
theorem isIsometric_exampleIsoA_exampleIsoB : IsIsometric exampleIsoA exampleIsoB :=
  isIsometric_of_fin_indexing
    ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]]
    ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![1, 0, 0, 1]]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The combinatorial rank of `exampleIsoA` is $3$. -/
theorem rank_exampleIsoA : rank exampleIsoA = 3 := by
  rw [rank_def, TauCeti.combinatorialRank_eq_card_filter]
  decide

/-- The combinatorial rank of `exampleIsoB` is $4$. -/
theorem rank_exampleIsoB : rank exampleIsoB = 4 := by
  rw [rank_def, TauCeti.combinatorialRank_eq_card_filter]
  decide

/-- `exampleIsoA` and `exampleIsoB` are isometric yet have unequal combinatorial ranks, showing
that combinatorial rank is not invariant under isometry. -/
theorem rank_exampleIsoA_ne_exampleIsoB : rank exampleIsoA ≠ rank exampleIsoB := by
  rw [rank_exampleIsoA, rank_exampleIsoB]
  omega

/-- The unordered pairwise Hamming distance sum $D_A = \sum_{\{x, y\} \subseteq A} d_H(x, y)$
of a subset $A \subseteq E_q^n$. -/
def distanceSum {n q : ℕ} (A : Finset (Fin n → Fin q)) : ℕ :=
  TauCeti.pairwiseHammingDistSum A

/-- Definitional expansion of `Papers.arxiv_2506_13081.distanceSum`. -/
theorem distanceSum_def {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    distanceSum A = TauCeti.pairwiseHammingDistSum A := (rfl)

/-- The ordered pairwise Hamming distance sum $\sum_{x \in A} \sum_{y \in A} d_H(x, y)$ of a
subset $A \subseteq E_q^n$. -/
def orderedDistanceSum {n q : ℕ} (A : Finset (Fin n → Fin q)) : ℕ :=
  TauCeti.orderedHammingDistSum A

/-- Definitional expansion of `Papers.arxiv_2506_13081.orderedDistanceSum`. -/
theorem orderedDistanceSum_def {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    orderedDistanceSum A = TauCeti.orderedHammingDistSum A := (rfl)

/-- `orderedDistanceSum A` equals the sum of Hamming distances over all ordered pairs of distinct
elements `(x, y) ∈ A.offDiag` (matching $\sum_{x, y \in A, x \neq y} d_H(x, y)$). -/
theorem orderedDistanceSum_eq_sum_offDiag {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    orderedDistanceSum A = ∑ p ∈ A.offDiag, hammingDistance p.1 p.2 := by
  rw [orderedDistanceSum_def, TauCeti.orderedHammingDistSum_def, ← Finset.sum_product']
  symm
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
  · intro p hp hnot
    have heq : p.1 = p.2 := by
      by_contra hne
      exact hnot (Finset.mem_offDiag.mpr
        ⟨(Finset.mem_product.mp hp).1, (Finset.mem_product.mp hp).2, hne⟩)
    rw [heq]
    exact hammingDist_self p.2

/-- Twice `distanceSum A` equals `orderedDistanceSum A`. -/
theorem two_mul_distanceSum_eq_orderedDistanceSum {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    2 * distanceSum A = orderedDistanceSum A := by
  rw [distanceSum_def, orderedDistanceSum_def, TauCeti.orderedHammingDistSum_def]
  exact TauCeti.two_mul_pairwiseHammingDistSum A

/-- Isometric subsets have equal cardinalities. -/
theorem IsIsometric.card_eq {n q : ℕ} {A B : Finset (Fin n → Fin q)}
    (h : IsIsometric A B) : A.card = B.card :=
  TauCeti.IsHammingIsometric.card_eq h

/-- Isometric subsets have equal pairwise Hamming distance sums. -/
theorem IsIsometric.distanceSum_eq {n q : ℕ} {A B : Finset (Fin n → Fin q)}
    (h : IsIsometric A B) : distanceSum A = distanceSum B := by
  rw [distanceSum_def, distanceSum_def]
  exact TauCeti.IsHammingIsometric.pairwiseHammingDistSum_eq h

end Papers.arxiv_2506_13081

end
