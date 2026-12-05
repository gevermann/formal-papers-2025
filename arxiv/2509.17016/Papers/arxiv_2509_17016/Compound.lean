module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Bar-Shalom, Alexander Ovseevich,
   Michael Margaliot, "Guardian maps for continuous-time systems: A Lie-algebraic approach",
   arXiv:2509.17016, https://arxiv.org/abs/2509.17016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.List.Lex
public import Papers.arxiv_2509_17016.Guardian
public import Papers.arxiv_2509_17016.LieDifferentiation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Lexicographic Multiplicative and Additive Compound Matrices

This module formalizes the lexicographically ordered $k$-multiplicative compound matrix
$A^{(k)}$ and $k$-additive compound matrix $A^{[k]}$ from Bar-Shalom, Ovseevich, and
Margaliot, *Guardian maps for continuous-time systems: A Lie-algebraic approach*
(`arXiv:2509.17016`), together with their Cauchy–Binet functoriality, Schur spectral theorems,
Lie-group / Lie-algebra differentiation, explicit $k = 2$ entry formula, and verification that
$A \mapsto A^{[2]}$ is a guardian representation.

## Main declarations

* `LexSubseq`, `lexSubseqOrderIsoFin`, `lexSubseqPair`: lexicographically ordered `k`-subsets
  of `Fin n`, order-isomorphic to `Fin (n.choose k)`, with explicit `k = 2` pair constructor.
* `lexMultCompoundIdx`, `lexMultCompound`: the lexicographic `k`-multiplicative compound matrix
  `A^{(k)}`, proved equal to `Matrix.compound k A` up to `compoundPermEquiv`.
* `lexMultCompound_one`, `lexMultCompound_mul`, `lexMultCompound_transpose`,
  `lexMultCompound_smul`, `lexMultCompound_self`, `lexMultCompound_k_one`,
  `lexMultCompound_diagonal`, `lexMultCompound_two_fin_two_three`: algebraic identities and the
  `2 × 3` illustrative example.
* `isUpperTriangular_lexMultCompound`, `charpoly_lexMultCompound_eq_prod`,
  `exists_charpoly_lexMultCompound_real`, `exists_roots_charpoly_lexMultCompound_real`:
  preservation of upper triangularity and the multiplicative Schur spectral theorem.
* `detDerivAtOne`, `lexAddCompoundFormula`, `lexAddCompoundIdx`, `lexAddCompound`,
  `lexAddCompoundC`: the `k`-additive compound matrix `A^{[k]}`, its `HasDerivAt`
  characterization, and closed-form entrywise formula.
* `lexAddCompoundIdx_two_apply`, `lexAddCompound_two_apply`: the explicit four-term formula for
  entries of `A^{[2]}`.
* `lexAddCompound_k_one`, `lexAddCompound_self`, `lexAddCompound_add`, `lexAddCompound_smul`,
  `lexAddCompoundLinearMap`, `hasDerivAt_lexMultCompound_exp`, `multCompoundGroupRep`,
  `lexAddCompound_isLieAlgebraRep`: linearity, exponential derivative, Lie-group representation,
  and Lie-algebra representation properties of `A^{[k]}`.
* `exists_charpoly_lexAddCompound_real`, `exists_roots_charpoly_lexAddCompound_real`: the
  additive Schur spectral theorem for `A^{[k]}`.
* `det_lexAddCompound_two_isWeakGuardianMap`, `lexAddCompound_two_isGuardianRep`: `A ↦ A^{[2]}`
  is a guardian representation, accompanied by `Fin 2` and `Fin 3` witnesses.

## Source correspondence

- `Definition \ref{def:MC}` (lines 581–657): `LexSubseq`, `lexMultCompound`,
  `lexMultCompound_two_fin_two_three`, `lexMultCompound_k_one`, `lexMultCompound_self`,
  `lexMultCompound_transpose`, `lexMultCompound_diagonal`, `lexMultCompound_one`,
  `lexMultCompound_mul` (`\eqref{eq:cbin}`), `exists_charpoly_lexMultCompound_real`.
- `Definition \ref{def:AC}` (lines 666–698): `lexAddCompound`, `lexAddCompound_k_one`,
  `lexAddCompound_self`, `lexAddCompound_add`, `exists_charpoly_lexAddCompound_real`.
- `Proposition \ref{prop:2comp}` and `\eqref{eq:defadd}` (lines 955–977):
  `hasDerivAt_lexMultCompound_exp`, `multCompoundGroupRep`, `lexAddCompound_isLieAlgebraRep`,
  `det_lexAddCompound_two_isWeakGuardianMap`, `lexAddCompound_two_isGuardianRep`.
- Lines 1244–1267 (within proof of `Proposition \ref{prop:new}`): `lexSubseqPair_lt_iff`,
  `lexAddCompoundIdx_two_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17016

open Filter Polynomial Topology
open scoped Matrix

/-! ### 1. Lexicographically ordered `k`-subsets of `Fin n` -/

section LexSubseq

/-- A strictly increasing `k`-element subsequence of `Fin n`, ordered lexicographically. -/
@[ext]
structure LexSubseq (n k : ℕ) where
  /-- The strictly increasing order embedding `Fin k ↪o Fin n`. -/
  toOrderEmb : Fin k ↪o Fin n

/-- Equivalence between `LexSubseq n k` and order embeddings `Fin k ↪o Fin n`. -/
@[expose] def lexSubseqEquivOrderEmb (n k : ℕ) : LexSubseq n k ≃ (Fin k ↪o Fin n) where
  toFun := LexSubseq.toOrderEmb
  invFun := LexSubseq.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `LexSubseq n k` and `k`-element subsets `Set.powersetCard (Fin n) k`. -/
@[expose] noncomputable def lexSubseqEquivPowersetCard (n k : ℕ) :
    LexSubseq n k ≃ Set.powersetCard (Fin n) k :=
  (lexSubseqEquivOrderEmb n k).trans Set.powersetCard.ofFinEmbEquiv

noncomputable instance (n k : ℕ) : Fintype (LexSubseq n k) :=
  Fintype.ofEquiv (Set.powersetCard (Fin n) k) (lexSubseqEquivPowersetCard n k).symm

/-- The cardinality of `LexSubseq n k` is `n.choose k`. -/
@[simp]
theorem card_lexSubseq (n k : ℕ) : Fintype.card (LexSubseq n k) = n.choose k := by
  rw [Fintype.card_congr (lexSubseqEquivPowersetCard n k)]
  exact (Fintype.card_congr (Set.powersetCard.finChooseEquiv n k)).trans (Fintype.card_fin _)

/-- Mapping `α : LexSubseq n k` to the list `List.ofFn α.toOrderEmb` is injective. -/
theorem lexSubseq_toList_injective (n k : ℕ) :
    Function.Injective (fun α : LexSubseq n k ↦ List.ofFn α.toOrderEmb) := by
  intro α β h
  exact LexSubseq.ext (DFunLike.coe_injective (List.ofFn_injective h))

/-- Lexicographical linear order on `LexSubseq n k`, induced by `List.Lex (· < ·)` on
`List.ofFn α.toOrderEmb`. -/
instance (n k : ℕ) : LinearOrder (LexSubseq n k) :=
  LinearOrder.lift' (fun α : LexSubseq n k ↦ List.ofFn α.toOrderEmb)
    (lexSubseq_toList_injective n k)

private theorem list_lex_ofFn_iff {n : ℕ} :
    ∀ {k : ℕ} (f g : Fin k → Fin n),
      List.Lex (· < ·) (List.ofFn f) (List.ofFn g) ↔
        ∃ p : Fin k, (∀ q : Fin k, q < p → f q = g q) ∧ f p < g p
  | 0, f, g => by
    simp only [List.ofFn_zero]
    constructor
    · intro h; cases h
    · rintro ⟨p, _⟩; exact Fin.elim0 p
  | k + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ]
    constructor
    · intro h
      rcases lt_trichotomy (f 0) (g 0) with h0 | h0 | h0
      · exact ⟨0, fun q hq ↦ absurd hq (Fin.not_lt_zero q), h0⟩
      · rw [h0] at h
        have htail := List.lex_cons_iff.mp h
        obtain ⟨p, hp_eq, hp_lt⟩ := (list_lex_ofFn_iff (f ∘ Fin.succ) (g ∘ Fin.succ)).mp htail
        refine ⟨p.succ, fun q hq ↦ ?_, hp_lt⟩
        cases q using Fin.cases with
        | zero => exact h0
        | succ q' => exact hp_eq q' (Fin.succ_lt_succ_iff.mp hq)
      · exact absurd (List.head_le_of_lt h) (not_le_of_gt h0)
    · rintro ⟨p, hp_eq, hp_lt⟩
      cases p using Fin.cases with
      | zero => exact List.Lex.rel hp_lt
      | succ p' =>
        have h0 : f 0 = g 0 := hp_eq 0 (Fin.succ_pos p')
        rw [h0]
        refine List.Lex.cons ((list_lex_ofFn_iff (f ∘ Fin.succ) (g ∘ Fin.succ)).mpr ?_)
        exact ⟨p', fun q hq ↦ hp_eq q.succ (Fin.succ_lt_succ_iff.mpr hq), hp_lt⟩

/-- Characterization of the strict lexicographic order on `LexSubseq n k` via `List.Lex`. -/
theorem lexSubseq_lt_iff_lex {n k : ℕ} (α β : LexSubseq n k) :
    α < β ↔ List.Lex (· < ·) (List.ofFn α.toOrderEmb) (List.ofFn β.toOrderEmb) :=
  Iff.rfl

/-- Characterization of `α < β` in `LexSubseq n k` by the first index where `α` and `β` differ. -/
theorem lexSubseq_lt_iff_exists {n k : ℕ} (α β : LexSubseq n k) :
    α < β ↔
      ∃ p : Fin k, (∀ q : Fin k, q < p → α.toOrderEmb q = β.toOrderEmb q) ∧
        α.toOrderEmb p < β.toOrderEmb p :=
  (lexSubseq_lt_iff_lex α β).trans (list_lex_ofFn_iff α.toOrderEmb β.toOrderEmb)

/-- Order isomorphism between `LexSubseq n k` and `Fin (n.choose k)`. -/
@[expose] noncomputable def lexSubseqOrderIsoFin (n k : ℕ) : LexSubseq n k ≃o Fin (n.choose k) :=
  (Fintype.orderIsoFinOfCardEq (LexSubseq n k) (card_lexSubseq n k)).symm

/-- Order isomorphism between `LexSubseq n 1` and `Fin n`. -/
@[expose] def lexSubseqOneOrderIso (n : ℕ) : LexSubseq n 1 ≃o Fin n where
  toFun α := α.toOrderEmb 0
  invFun i := ⟨OrderEmbedding.ofStrictMono (fun _ ↦ i) fun a b hab ↦ by
    have : a = 0 := Fin.eq_zero a
    have : b = 0 := Fin.eq_zero b
    subst a b; exact absurd hab (lt_irrefl _)⟩
  left_inv α := by
    ext p
    have hp : p = 0 := Fin.eq_zero p
    subst hp
    rfl
  right_inv _ := rfl
  map_rel_iff' {α β} := by
    change α.toOrderEmb 0 ≤ β.toOrderEmb 0 ↔
      List.ofFn α.toOrderEmb ≤ List.ofFn β.toOrderEmb
    have hα : List.ofFn α.toOrderEmb = [α.toOrderEmb 0] := List.ofFn_succ
    have hβ : List.ofFn β.toOrderEmb = [β.toOrderEmb 0] := List.ofFn_succ
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hα, hβ]
    change α.toOrderEmb 0 < β.toOrderEmb 0 ∨ α.toOrderEmb 0 = β.toOrderEmb 0 ↔
      List.Lex (· < ·) [α.toOrderEmb 0] [β.toOrderEmb 0] ∨
        [α.toOrderEmb 0] = [β.toOrderEmb 0]
    simp

/-- The unique full subsequence `Fin n ↪o Fin n` in `LexSubseq n n`. -/
@[expose] def lexSubseqSelf (n : ℕ) : LexSubseq n n :=
  ⟨RelEmbedding.refl (· ≤ ·)⟩

instance (n : ℕ) : Unique (LexSubseq n n) where
  default := lexSubseqSelf n
  uniq α := by
    have hcard : Fintype.card (LexSubseq n n) = 1 := by rw [card_lexSubseq, Nat.choose_self]
    have hsub : Subsingleton (LexSubseq n n) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact Subsingleton.elim α (lexSubseqSelf n)

/-- Canonical `k = 2` constructor from an ordered pair `i < j` in `Fin n`. -/
@[expose] def lexSubseqPair {n : ℕ} {i j : Fin n} (hij : i < j) : LexSubseq n 2 where
  toOrderEmb := OrderEmbedding.ofStrictMono (fun p : Fin 2 ↦ if p = 0 then i else j) (by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · exact hij
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _))

/-- Evaluating `lexSubseqPair hij` at `0` returns `i`. -/
@[simp]
theorem lexSubseqPair_apply_zero {n : ℕ} {i j : Fin n} (hij : i < j) :
    (lexSubseqPair hij).toOrderEmb 0 = i := rfl

/-- Evaluating `lexSubseqPair hij` at `1` returns `j`. -/
@[simp]
theorem lexSubseqPair_apply_one {n : ℕ} {i j : Fin n} (hij : i < j) :
    (lexSubseqPair hij).toOrderEmb 1 = j := rfl

/-- Equality of `lexSubseqPair` values holds iff both endpoints agree. -/
@[simp]
theorem lexSubseqPair_eq_iff {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) :
    lexSubseqPair h₁ = lexSubseqPair h₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    exact ⟨congrArg (fun α ↦ α.toOrderEmb 0) h, congrArg (fun α ↦ α.toOrderEmb 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every element of `LexSubseq n 2` arises from `lexSubseqPair`. -/
theorem eq_lexSubseqPair {n : ℕ} (α : LexSubseq n 2) :
    α = lexSubseqPair (α.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)) := by
  ext p
  fin_cases p <;> rfl

/-- Exact lexicographic order characterization for `k = 2` pairs. -/
theorem lexSubseqPair_lt_iff {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) :
    lexSubseqPair h₁ < lexSubseqPair h₂ ↔ i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂) := by
  rw [lexSubseq_lt_iff_exists]
  constructor
  · rintro ⟨p, hp_eq, hp_lt⟩
    fin_cases p
    · exact Or.inl hp_lt
    · exact Or.inr ⟨hp_eq 0 (by decide), hp_lt⟩
  · rintro (hi | ⟨rfl, hj⟩)
    · exact ⟨0, fun q hq ↦ absurd hq (Fin.not_lt_zero q), hi⟩
    · refine ⟨1, fun q hq ↦ ?_, hj⟩
      have hq0 : q = 0 := Fin.ext (by omega)
      subst hq0
      rfl

end LexSubseq

/-! ### 2. Lexicographic `k`-multiplicative compound matrix and Schur spectral theorem -/

section MultCompound

/-- The `k`-multiplicative compound of `A : Matrix (Fin m) (Fin n) R`, indexed directly by
`LexSubseq m k` and `LexSubseq n k`. -/
@[expose] def lexMultCompoundIdx {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Matrix (LexSubseq m k) (LexSubseq n k) R :=
  fun α β ↦ (A.submatrix α.toOrderEmb β.toOrderEmb).det

/-- Definitional unfolding of `lexMultCompoundIdx`. -/
theorem lexMultCompoundIdx_def {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    lexMultCompoundIdx k A = fun α β ↦ (A.submatrix α.toOrderEmb β.toOrderEmb).det := rfl

/-- Entry formula for `lexMultCompoundIdx`. -/
@[simp, grind =]
theorem lexMultCompoundIdx_apply {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (α : LexSubseq m k) (β : LexSubseq n k) :
    lexMultCompoundIdx k A α β = (A.submatrix α.toOrderEmb β.toOrderEmb).det := rfl

/-- The lexicographically ordered `k`-multiplicative compound matrix `A^{(k)}` of dimension
`m.choose k × n.choose k`. -/
@[expose] noncomputable def lexMultCompound {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m.choose k)) (Fin (n.choose k)) R :=
  Matrix.reindex (lexSubseqOrderIsoFin m k).toEquiv (lexSubseqOrderIsoFin n k).toEquiv
    (lexMultCompoundIdx k A)

/-- Definitional unfolding of `lexMultCompound`. -/
theorem lexMultCompound_def {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    lexMultCompound k A =
      Matrix.reindex (lexSubseqOrderIsoFin m k).toEquiv (lexSubseqOrderIsoFin n k).toEquiv
        (lexMultCompoundIdx k A) := rfl

/-- Entry formula for `lexMultCompound`. -/
@[simp, grind =]
theorem lexMultCompound_apply {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (r : Fin (m.choose k)) (c : Fin (n.choose k)) :
    lexMultCompound k A r c =
      (A.submatrix ((lexSubseqOrderIsoFin m k).symm r).toOrderEmb
        ((lexSubseqOrderIsoFin n k).symm c).toOrderEmb).det := rfl

/-- Index permutation intertwining the lexicographical enumeration of `k`-subsets with
`Set.powersetCard.finChooseEquiv`. -/
noncomputable def compoundPermEquiv (m k : ℕ) : Fin (m.choose k) ≃ Fin (m.choose k) :=
  (lexSubseqOrderIsoFin m k).toEquiv.symm.trans
    ((lexSubseqEquivPowersetCard m k).trans (Set.powersetCard.finChooseEquiv m k))

/-- `lexMultCompound k A` agrees with `Matrix.compound k A` up to reindexing by
`compoundPermEquiv`. -/
theorem lexMultCompound_eq_reindex_compound {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    lexMultCompound k A =
      (Matrix.compound k A).reindex (compoundPermEquiv m k).symm (compoundPermEquiv n k).symm := by
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_symm,
    Matrix.compound_apply, lexMultCompound_apply]
  have hL : Set.powersetCard.ofFinEmbEquiv.symm
      ((Set.powersetCard.finChooseEquiv m k).symm (compoundPermEquiv m k r)) =
      ((lexSubseqOrderIsoFin m k).symm r).toOrderEmb := by
    simp [compoundPermEquiv, lexSubseqEquivPowersetCard, lexSubseqEquivOrderEmb]
  have hR : Set.powersetCard.ofFinEmbEquiv.symm
      ((Set.powersetCard.finChooseEquiv n k).symm (compoundPermEquiv n k c)) =
      ((lexSubseqOrderIsoFin n k).symm c).toOrderEmb := by
    simp [compoundPermEquiv, lexSubseqEquivPowersetCard, lexSubseqEquivOrderEmb]
  rw [hL, hR]

/-- `Matrix.compound k A` agrees with `lexMultCompound k A` up to reindexing by
`compoundPermEquiv`. -/
theorem compound_eq_reindex_lexMultCompound {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    Matrix.compound k A =
      (lexMultCompound k A).reindex (compoundPermEquiv m k) (compoundPermEquiv n k) := by
  rw [lexMultCompound_eq_reindex_compound]
  ext r c
  simp [Matrix.reindex_apply]

/-- The `k`-multiplicative compound of the identity matrix is the identity matrix. -/
@[simp]
theorem lexMultCompound_one {R : Type*} [CommRing R] (k m : ℕ) :
    lexMultCompound k (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [lexMultCompound_eq_reindex_compound, Matrix.compound_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

/-- **Cauchy–Binet theorem for `lexMultCompound`:** `(A * B)^{(k)} = A^{(k)} * B^{(k)}`. -/
theorem lexMultCompound_mul {R : Type*} [CommRing R] (k : ℕ) {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    lexMultCompound k (A * B) = lexMultCompound k A * lexMultCompound k B := by
  rw [lexMultCompound_eq_reindex_compound, lexMultCompound_eq_reindex_compound,
    lexMultCompound_eq_reindex_compound, Matrix.compound_mul]
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  exact (Matrix.submatrix_mul_equiv (Matrix.compound k A) (Matrix.compound k B)
    (compoundPermEquiv l k) (compoundPermEquiv m k) (compoundPermEquiv n k)).symm

/-- `lexMultCompound` commutes with matrix transposition. -/
@[simp]
theorem lexMultCompound_transpose {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    lexMultCompound k Aᵀ = (lexMultCompound k A)ᵀ := by
  rw [lexMultCompound_eq_reindex_compound, Matrix.compound_transpose,
    lexMultCompound_eq_reindex_compound]
  ext r c
  simp [Matrix.reindex_apply]

/-- Scaling `A` by `c` scales `lexMultCompound k A` by `c ^ k`. -/
theorem lexMultCompound_smul {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (c : R) (A : Matrix (Fin m) (Fin n) R) :
    lexMultCompound k (c • A) = (c ^ k) • lexMultCompound k A := by
  rw [lexMultCompound_eq_reindex_compound, Matrix.compound_smul,
    lexMultCompound_eq_reindex_compound]
  ext r c'
  simp [Matrix.reindex_apply]

/-- In top degree `m`, `lexMultCompound m A = A.det • 1`. -/
theorem lexMultCompound_self {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    lexMultCompound m A = A.det • 1 := by
  rw [lexMultCompound_eq_reindex_compound, Matrix.compound_self]
  ext r c
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- `lexMultCompoundIdx` of the identity matrix is the identity matrix. -/
@[simp]
theorem lexMultCompoundIdx_one {R : Type*} [CommRing R] (k m : ℕ) :
    lexMultCompoundIdx k (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  have h : lexMultCompoundIdx k (1 : Matrix (Fin m) (Fin m) R) =
      (lexMultCompound k (1 : Matrix (Fin m) (Fin m) R)).reindex
        (lexSubseqOrderIsoFin m k).toEquiv.symm (lexSubseqOrderIsoFin m k).toEquiv.symm := by
    ext α β
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, lexMultCompound_apply]
    simp only [Equiv.symm_symm, OrderIso.coe_toEquiv, OrderIso.symm_apply_apply]
    rfl
  rw [h, lexMultCompound_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- Multiplicativity of `lexMultCompoundIdx` under matrix multiplication. -/
theorem lexMultCompoundIdx_mul {R : Type*} [CommRing R] (k : ℕ) {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    lexMultCompoundIdx k (A * B) = lexMultCompoundIdx k A * lexMultCompoundIdx k B := by
  have h : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) R),
      lexMultCompoundIdx k M = (lexMultCompound k M).reindex
        (lexSubseqOrderIsoFin p k).toEquiv.symm (lexSubseqOrderIsoFin q k).toEquiv.symm := by
    intro p q M
    ext α β
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, lexMultCompound_apply]
    simp only [Equiv.symm_symm, OrderIso.coe_toEquiv, OrderIso.symm_apply_apply]
    rfl
  rw [h (A * B), h A, h B, lexMultCompound_mul]
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  exact (Matrix.submatrix_mul_equiv (lexMultCompound k A) (lexMultCompound k B)
    (lexSubseqOrderIsoFin l k).toEquiv (lexSubseqOrderIsoFin m k).toEquiv
    (lexSubseqOrderIsoFin n k).toEquiv).symm

/-- Transposition equivariance of `lexMultCompoundIdx`. -/
@[simp]
theorem lexMultCompoundIdx_transpose {R : Type*} [CommRing R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    lexMultCompoundIdx k Aᵀ = (lexMultCompoundIdx k A)ᵀ := by
  ext α β
  rw [lexMultCompoundIdx_apply, Matrix.transpose_apply, lexMultCompoundIdx_apply,
    ← Matrix.transpose_submatrix, Matrix.det_transpose]

/-- Applying a ring homomorphism entrywise commutes with `lexMultCompoundIdx`. -/
theorem lexMultCompoundIdx_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    (lexMultCompoundIdx k A).map f = lexMultCompoundIdx k (A.map f) := by
  ext α β
  simp only [Matrix.map_apply, lexMultCompoundIdx_apply, RingHom.map_det]
  rfl

/-- Applying a ring homomorphism entrywise commutes with `lexMultCompound`. -/
theorem lexMultCompound_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    (lexMultCompound k A).map f = lexMultCompound k (A.map f) := by
  ext r c
  simp only [Matrix.map_apply, lexMultCompound_apply, RingHom.map_det]
  rfl

private def finCongrOrderIso {m n : ℕ} (h : m = n) : Fin m ≃o Fin n where
  toEquiv := finCongr h
  map_rel_iff' := Iff.rfl

private theorem lexSubseqOrderIsoFin_one_eq (n : ℕ) :
    (lexSubseqOrderIsoFin n 1).trans (finCongrOrderIso (Nat.choose_one_right n)) =
      lexSubseqOneOrderIso n :=
  Subsingleton.elim _ _

/-- In degree `k = 1`, `lexMultCompound 1 A` equals `A` under
`finCongr (Nat.choose_one_right _)`. -/
theorem lexMultCompound_k_one {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    (lexMultCompound 1 A).reindex (finCongr (Nat.choose_one_right m))
      (finCongr (Nat.choose_one_right n)) = A := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, lexMultCompound_apply]
  have hm : (lexSubseqOrderIsoFin m 1).symm ((finCongr (Nat.choose_one_right m)).symm i) =
      (lexSubseqOneOrderIso m).symm i :=
    congrArg (fun e : LexSubseq m 1 ≃o Fin m ↦ e.symm i) (lexSubseqOrderIsoFin_one_eq m)
  have hn : (lexSubseqOrderIsoFin n 1).symm ((finCongr (Nat.choose_one_right n)).symm j) =
      (lexSubseqOneOrderIso n).symm j :=
    congrArg (fun e : LexSubseq n 1 ≃o Fin n ↦ e.symm j) (lexSubseqOrderIsoFin_one_eq n)
  rw [hm, hn, Matrix.det_fin_one]
  rfl

/-- If `T` is upper triangular, then `lexMultCompoundIdx k T` is upper triangular. -/
theorem isUpperTriangular_lexMultCompoundIdx {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (lexMultCompoundIdx k T).IsUpperTriangular := by
  intro α β hβα
  change β < α at hβα
  obtain ⟨p₀, _, hp₀⟩ := (lexSubseq_lt_iff_exists β α).mp hβα
  rw [lexMultCompoundIdx_apply, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have h_exists : ∃ j : Fin k, j ≤ p₀ ∧ p₀ ≤ σ j := by
    by_contra hnone
    push Not at hnone
    have hp₀_lt : p₀.val < k := p₀.isLt
    let liftJ : Fin (p₀.val + 1) → Fin k := fun j ↦ ⟨j.val, by have := j.isLt; omega⟩
    let f : Fin (p₀.val + 1) → Fin p₀.val := fun j ↦
      ⟨(σ (liftJ j)).val, by
        have hj_le : liftJ j ≤ p₀ :=
          Fin.le_def.mpr (by change j.val ≤ p₀.val; have := j.isLt; omega)
        exact Fin.lt_def.mp (hnone (liftJ j) hj_le)⟩
    have hf : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      have h1 : (σ (liftJ x)).val = (σ (liftJ y)).val :=
        congrArg (Fin.val : Fin p₀.val → ℕ) hxy
      have h2 : liftJ x = liftJ y := σ.injective (Fin.ext h1)
      dsimp only [liftJ] at h2
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h2)
    have hcard := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨j, hj_le, hp₀_le⟩ := h_exists
  have hlt : β.toOrderEmb j < α.toOrderEmb (σ j) :=
    (β.toOrderEmb.monotone hj_le).trans_lt (hp₀.trans_le (α.toOrderEmb.monotone hp₀_le))
  have hzero : (T.submatrix α.toOrderEmb β.toOrderEmb) (σ j) j = 0 := hT hlt
  have hprod : ∏ i : Fin k, (T.submatrix α.toOrderEmb β.toOrderEmb) (σ i) i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero
  rw [hprod, smul_zero]

/-- Diagonal entries of `lexMultCompoundIdx k T` when `T` is upper triangular. -/
theorem lexMultCompoundIdx_diag_of_isUpperTriangular {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) (α : LexSubseq n k) :
    lexMultCompoundIdx k T α α = ∏ p : Fin k, T (α.toOrderEmb p) (α.toOrderEmb p) := by
  rw [lexMultCompoundIdx_apply]
  have hsub : (T.submatrix α.toOrderEmb α.toOrderEmb).IsUpperTriangular :=
    fun i j hij ↦ hT (α.toOrderEmb.strictMono hij)
  exact Matrix.det_of_isUpperTriangular hsub

/-- If `T` is upper triangular, then `lexMultCompound k T` is upper triangular. -/
theorem isUpperTriangular_lexMultCompound {R : Type*} [CommRing R] (k : ℕ) {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (lexMultCompound k T).IsUpperTriangular := by
  intro r c hcr
  change c < r at hcr
  rw [lexMultCompound_apply]
  exact isUpperTriangular_lexMultCompoundIdx k hT ((lexSubseqOrderIsoFin n k).symm.strictMono hcr)

/-- `lexMultCompoundIdx k` of a diagonal matrix is diagonal. -/
theorem lexMultCompoundIdx_diagonal {R : Type*} [CommRing R] (k : ℕ) {n : ℕ} (d : Fin n → R) :
    lexMultCompoundIdx k (Matrix.diagonal d) =
      Matrix.diagonal (fun α : LexSubseq n k ↦ ∏ p : Fin k, d (α.toOrderEmb p)) := by
  have htri : (Matrix.diagonal d).IsUpperTriangular := fun i j hji ↦
    Matrix.diagonal_apply_ne d hji.ne'
  have htriT : (Matrix.diagonal d)ᵀ.IsUpperTriangular := by
    simpa only [Matrix.diagonal_transpose] using htri
  ext α β
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · rw [Matrix.diagonal_apply_ne _ hlt.ne]
    have hlt' : lexMultCompoundIdx k (Matrix.diagonal d)ᵀ β α = 0 :=
      isUpperTriangular_lexMultCompoundIdx k htriT hlt
    rw [lexMultCompoundIdx_transpose, Matrix.transpose_apply] at hlt'
    exact hlt'
  · rw [Matrix.diagonal_apply_eq, lexMultCompoundIdx_diag_of_isUpperTriangular k htri α]
    simp [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hgt.ne', isUpperTriangular_lexMultCompoundIdx k htri hgt]

/-- `lexMultCompound k` of a diagonal matrix is diagonal with products of diagonal entries. -/
theorem lexMultCompound_diagonal {R : Type*} [CommRing R] (k : ℕ) {n : ℕ} (d : Fin n → R) :
    lexMultCompound k (Matrix.diagonal d) =
      Matrix.diagonal (fun r : Fin (n.choose k) ↦
        ∏ p : Fin k, d (((lexSubseqOrderIsoFin n k).symm r).toOrderEmb p)) := by
  ext r c
  change lexMultCompoundIdx k (Matrix.diagonal d) ((lexSubseqOrderIsoFin n k).symm r)
      ((lexSubseqOrderIsoFin n k).symm c) = _
  rw [lexMultCompoundIdx_diagonal]
  simp only [Matrix.diagonal_apply, (lexSubseqOrderIsoFin n k).symm.injective.eq_iff]

/-- Concrete `2 × 3` multiplicative compound example from the source paper: `lexMultCompound 2 A`
is the `1 × 3` row vector of the three `2 × 2` minors in lexicographical column order. -/
theorem lexMultCompound_two_fin_two_three {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 3) R) :
    lexMultCompound 2 A (⟨0, by decide⟩ : Fin (Nat.choose 2 2))
        (⟨0, by decide⟩ : Fin (Nat.choose 3 2)) =
        A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧
      lexMultCompound 2 A (⟨0, by decide⟩ : Fin (Nat.choose 2 2))
          (⟨1, by decide⟩ : Fin (Nat.choose 3 2)) =
        A 0 0 * A 1 2 - A 0 2 * A 1 0 ∧
      lexMultCompound 2 A (⟨0, by decide⟩ : Fin (Nat.choose 2 2))
          (⟨2, by decide⟩ : Fin (Nat.choose 3 2)) =
        A 0 1 * A 1 2 - A 0 2 * A 1 1 := by
  let e2 := lexSubseqOrderIsoFin 2 2
  let e3 := lexSubseqOrderIsoFin 3 2
  let β0 : LexSubseq 2 2 := lexSubseqPair (by decide : (0 : Fin 2) < 1)
  have hβ0 : e2.symm ⟨0, by decide⟩ = β0 := Subsingleton.elim _ _
  let α0 : LexSubseq 3 2 := lexSubseqPair (by decide : (0 : Fin 3) < 1)
  let α1 : LexSubseq 3 2 := lexSubseqPair (by decide : (0 : Fin 3) < 2)
  let α2 : LexSubseq 3 2 := lexSubseqPair (by decide : (1 : Fin 3) < 2)
  have he01 : (e3 α0).val < (e3 α1).val :=
    Fin.lt_def.mp (e3.strictMono ((lexSubseqPair_lt_iff _ _).mpr (Or.inr ⟨rfl, by decide⟩)))
  have he12 : (e3 α1).val < (e3 α2).val :=
    Fin.lt_def.mp (e3.strictMono ((lexSubseqPair_lt_iff _ _).mpr (Or.inl (by decide))))
  have hlt2 : (e3 α2).val < 3 := (e3 α2).isLt
  have hcs0 : e3.symm ⟨0, by decide⟩ = α0 := by
    rw [← show e3 α0 = ⟨0, by decide⟩ from Fin.ext (by change (e3 α0).val = 0; omega),
      e3.symm_apply_apply]
  have hcs1 : e3.symm ⟨1, by decide⟩ = α1 := by
    rw [← show e3 α1 = ⟨1, by decide⟩ from Fin.ext (by change (e3 α1).val = 1; omega),
      e3.symm_apply_apply]
  have hcs2 : e3.symm ⟨2, by decide⟩ = α2 := by
    rw [← show e3 α2 = ⟨2, by decide⟩ from Fin.ext (by change (e3 α2).val = 2; omega),
      e3.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · change (A.submatrix (e2.symm ⟨0, by decide⟩).toOrderEmb
      (e3.symm ⟨0, by decide⟩).toOrderEmb).det = _
    rw [hβ0, hcs0, Matrix.det_fin_two]; rfl
  · change (A.submatrix (e2.symm ⟨0, by decide⟩).toOrderEmb
      (e3.symm ⟨1, by decide⟩).toOrderEmb).det = _
    rw [hβ0, hcs1, Matrix.det_fin_two]; rfl
  · change (A.submatrix (e2.symm ⟨0, by decide⟩).toOrderEmb
      (e3.symm ⟨2, by decide⟩).toOrderEmb).det = _
    rw [hβ0, hcs2, Matrix.det_fin_two]; rfl

/-- Multiplicative spectral characteristic polynomial formula from a Schur unitary
triangularization `T = star U * A * U`. -/
theorem charpoly_lexMultCompound_eq_prod_of_mem_unitaryGroup {R : Type*} [CommRing R] [StarRing R]
    (k : ℕ) {n : ℕ} {A U : Matrix (Fin n) (Fin n) R}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) R)
    (hT : (star U * A * U).IsUpperTriangular) :
    (lexMultCompound k A).charpoly =
      ∏ α : LexSubseq n k,
        (X - C (∏ p : Fin k, (star U * A * U) (α.toOrderEmb p) (α.toOrderEmb p))) := by
  have hconj : lexMultCompound k (star U * A * U) =
      lexMultCompound k (star U) * lexMultCompound k A * lexMultCompound k U := by
    rw [lexMultCompound_mul, lexMultCompound_mul]
  have hU_mul : lexMultCompound k U * lexMultCompound k (star U) = 1 := by
    rw [← lexMultCompound_mul, Unitary.mul_star_self_of_mem hU, lexMultCompound_one]
  have hchar : (lexMultCompound k (star U * A * U)).charpoly = (lexMultCompound k A).charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  rw [← hchar, Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_lexMultCompound k hT)]
  refine Fintype.prod_equiv (lexSubseqOrderIsoFin n k).symm.toEquiv _ _ fun r ↦ ?_
  change X - C (lexMultCompoundIdx k (star U * A * U) ((lexSubseqOrderIsoFin n k).symm r)
      ((lexSubseqOrderIsoFin n k).symm r)) = _
  rw [lexMultCompoundIdx_diag_of_isUpperTriangular k hT]
  rfl

/-- **Multiplicative spectral property (complex):** every complex `n × n` matrix `A` admits an
eigenvalue enumeration `lam : Fin n → ℂ` such that `(lexMultCompound k A).charpoly` factors over
the `k`-fold products `∏ p, lam (α.toOrderEmb p)`. -/
theorem charpoly_lexMultCompound_eq_prod {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ lam : Fin n → ℂ,
      A.charpoly.roots = Finset.univ.val.map lam ∧
      (lexMultCompound k A).charpoly =
        ∏ α : LexSubseq n k, (X - C (∏ p : Fin k, lam (α.toOrderEmb p))) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  refine ⟨fun i ↦ (star U * A * U) i i,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    charpoly_lexMultCompound_eq_prod_of_mem_unitaryGroup k hU hT⟩

/-- **Multiplicative spectral property (real, characteristic polynomial):** for every real `n × n`
matrix `A`, there is an eigenvalue enumeration `lam : Fin n → ℂ` of `A` such that
`(lexMultCompound k A).charpoly.map (algebraMap ℝ ℂ)` factors into linear factors at
`∏ p, lam (α.toOrderEmb p)`. -/
theorem exists_charpoly_lexMultCompound_real {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ lam : Fin n → ℂ,
      (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam ∧
      (lexMultCompound k A).charpoly.map (algebraMap ℝ ℂ) =
        ∏ α : LexSubseq n k, (X - C (∏ p : Fin k, lam (α.toOrderEmb p))) := by
  obtain ⟨lam, hroots, hchar⟩ := charpoly_lexMultCompound_eq_prod k (A.map (algebraMap ℝ ℂ))
  refine ⟨lam, ?_, ?_⟩
  · rw [← Matrix.charpoly_map]
    exact hroots
  · rw [← Matrix.charpoly_map, lexMultCompound_map]
    exact hchar

/-- **Multiplicative spectral property (real, roots):** the complex eigenvalues of
`lexMultCompound k A` counted with multiplicity are `∏ p : Fin k, lam (α.toOrderEmb p)`. -/
theorem exists_roots_charpoly_lexMultCompound_real {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ lam : Fin n → ℂ,
      (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam ∧
      ((lexMultCompound k A).charpoly.map (algebraMap ℝ ℂ)).roots =
        Finset.univ.val.map fun α : LexSubseq n k ↦ ∏ p : Fin k, lam (α.toOrderEmb p) := by
  obtain ⟨lam, hroots, hchar⟩ := exists_charpoly_lexMultCompound_real k A
  refine ⟨lam, hroots, ?_⟩
  rw [hchar]
  have hprod : (∏ α : LexSubseq n k, (X - C (∏ p : Fin k, lam (α.toOrderEmb p)))) =
      ((Finset.univ.val.map fun α : LexSubseq n k ↦
        ∏ p : Fin k, lam (α.toOrderEmb p)).map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

end MultCompound

/-! ### 3. Entrywise calculus and lexicographic `k`-additive compound matrix -/

section EntrywiseCalculus

private theorem matrix_sum_single_eq_field {𝕜 : Type*} [Semiring 𝕜]
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (A : Matrix p q 𝕜) :
    ∑ i : p, ∑ j : q, A i j • Matrix.single i j (1 : 𝕜) = A := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ b) h)]
  simp

private theorem matrix_hasDerivAt_of_entrywise {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p q : Type*} [Finite p] [Finite q] {f : 𝕜 → Matrix p q 𝕜} {f' : Matrix p q 𝕜} {t₀ : 𝕜}
    (h : ∀ i : p, ∀ j : q, HasDerivAt (fun t ↦ f t i j) (f' i j) t₀) :
    HasDerivAt f f' t₀ := by
  have := Fintype.ofFinite p
  have := Fintype.ofFinite q
  classical
  rw [hasDerivAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleOTVS ?_
  have hterm : ∀ i : p, ∀ j : q,
      (fun x : 𝕜 ↦ (f x i j - f t₀ i j - (x - t₀) * f' i j) • Matrix.single i j (1 : 𝕜))
        =o[𝕜; 𝓝 t₀] (fun x : 𝕜 ↦ x - t₀) := by
    intro i j
    let s : 𝕜 →L[𝕜] Matrix p q 𝕜 :=
      ContinuousLinearMap.toSpanSingleton 𝕜 (Matrix.single i j (1 : 𝕜))
    have hs := s.isBigOTVS_comp.trans_isLittleOTVS (h i j).hasFDerivAt.isLittleOTVS
    simpa [s, Function.comp_def, smul_eq_mul] using hs
  have hsum := Asymptotics.IsLittleOTVS.sum (s := (Finset.univ : Finset p)) fun i _ ↦
    Asymptotics.IsLittleOTVS.sum (s := (Finset.univ : Finset q)) fun j _ ↦ hterm i j
  refine hsum.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_apply]
  have hL : (∑ i : p, ∑ j : q,
      (f x i j - f t₀ i j - (x - t₀) * f' i j) • Matrix.single i j (1 : 𝕜)) =
      ∑ i : p, ∑ j : q, (f x - f t₀ - (x - t₀) • f') i j • Matrix.single i j (1 : 𝕜) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hL, matrix_sum_single_eq_field]
  simp

private theorem matrix_hasDerivAt_entrywise {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p q : Type*} {f : 𝕜 → Matrix p q 𝕜} {f' : Matrix p q 𝕜} {t₀ : 𝕜}
    (h : HasDerivAt f f' t₀) (i : p) (j : q) :
    HasDerivAt (fun t ↦ f t i j) (f' i j) t₀ := by
  let e : Matrix p q 𝕜 →L[𝕜] 𝕜 :=
    ⟨Matrix.entryLinearMap 𝕜 𝕜 i j, continuous_id.matrix_elem i j⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleOTVS ?_
  have he := e.isBigOTVS_comp.trans_isLittleOTVS h.hasFDerivAt.isLittleOTVS
  refine he.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp [e, Function.comp_def]
  simp [smul_eq_mul]
  rfl

private theorem matrix_hasDerivAt_unique {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p q : Type*} {f : 𝕜 → Matrix p q 𝕜} {M₁ M₂ : Matrix p q 𝕜} {t₀ : 𝕜}
    (h1 : HasDerivAt f M₁ t₀) (h2 : HasDerivAt f M₂ t₀) : M₁ = M₂ := by
  ext i j
  exact (matrix_hasDerivAt_entrywise h1 i j).unique (matrix_hasDerivAt_entrywise h2 i j)

private theorem matrix_deriv_eq_of_hasDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p q : Type*} {f : 𝕜 → Matrix p q 𝕜} {f' : Matrix p q 𝕜} {t₀ : 𝕜}
    (h : HasDerivAt f f' t₀) : deriv f t₀ = f' := by
  have hdiff : DifferentiableAt 𝕜 f t₀ := h.hasFDerivAt.differentiableAt
  have h1 : HasDerivAt f (deriv f t₀) t₀ := by
    rw [deriv, ← fderivWithin_univ, hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ]
    rw [fderivWithin_def]
    split_ifs with h0 h1
    · convert h0 using 1
      exact ContinuousLinearMap.ext_ring (by simp)
    · convert Classical.choose_spec h1 using 1
      exact ContinuousLinearMap.ext_ring (by simp)
    · exact absurd (differentiableWithinAt_univ.mpr hdiff) h1
  exact matrix_hasDerivAt_unique h1 h

section OperatorHelpers

open scoped Matrix.Norms.Operator

private noncomputable def entryCLMReal {p q : Type*} [Fintype p] [Fintype q] (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).mkContinuous 1 fun A ↦ by
    simpa using Matrix.norm_apply_le_linfty_opNorm A i j

private theorem hasDerivAt_exp_smul_zero_entrywise {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i j) (A i j) 0 := by
  have h : HasDerivAt (fun u : ℝ ↦ entryCLMReal i j (NormedSpace.exp (u • A)))
      (entryCLMReal i j (NormedSpace.exp ((0 : ℝ) • A) * A)) 0 :=
    (entryCLMReal i j).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const A 0)
  have h' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i j)
      ((NormedSpace.exp ((0 : ℝ) • A) * A) i j) 0 := by
    convert h using 1 <;> rfl
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h'

end OperatorHelpers

end EntrywiseCalculus

section AddCompound

/-- Explicit directional derivative of `M ↦ M.det` at `B` in direction `C`. -/
@[expose] def detDerivAtOne {R : Type*} [CommRing R] {k : ℕ}
    (B C : Matrix (Fin k) (Fin k) R) : R :=
  ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
    ∑ p : Fin k, (∏ q ∈ Finset.univ.erase p, B (σ q) q) * C (σ p) p

private theorem hasDerivAt_det_of_entrywise {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k : ℕ}
    {M : 𝕜 → Matrix (Fin k) (Fin k) 𝕜} {B C : Matrix (Fin k) (Fin k) 𝕜} {t₀ : 𝕜}
    (h0 : M t₀ = B)
    (hM : ∀ i j : Fin k, HasDerivAt (fun t ↦ M t i j) (C i j) t₀) :
    HasDerivAt (fun t ↦ (M t).det) (detDerivAtOne B C) t₀ := by
  have hdet : (fun t : 𝕜 ↦ (M t).det) =
      fun t : 𝕜 ↦ ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
        ∏ p : Fin k, M t (σ p) p := by
    funext t
    exact Matrix.det_apply (M t)
  rw [hdet]
  refine HasDerivAt.fun_sum fun σ _ ↦ ?_
  refine HasDerivAt.const_smul (Equiv.Perm.sign σ : ℤ) ?_
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin k)))
    (f := fun p t ↦ M t (σ p) p) (f' := fun p ↦ C (σ p) p) (fun p _ ↦ hM (σ p) p)
  convert hprod using 2 with p
  simp only [h0, smul_eq_mul]

/-- Algebraic minor-cofactor formula for the `k`-additive compound indexed by `LexSubseq n k`. -/
@[expose] def lexAddCompoundFormula {R : Type*} [CommRing R] (k n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (LexSubseq n k) (LexSubseq n k) R :=
  fun α β ↦
    detDerivAtOne ((1 : Matrix (Fin n) (Fin n) R).submatrix α.toOrderEmb β.toOrderEmb)
      (A.submatrix α.toOrderEmb β.toOrderEmb)

/-- The `k`-additive compound of `A : Matrix (Fin n) (Fin n) ℝ`, indexed by `LexSubseq n k`. -/
@[expose] noncomputable def lexAddCompoundIdx (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (LexSubseq n k) (LexSubseq n k) ℝ :=
  deriv (fun ε : ℝ ↦ lexMultCompoundIdx k (1 + ε • A)) 0

/-- The lexicographically ordered `k`-additive compound matrix `A^{[k]}` of dimension
`n.choose k × n.choose k`. -/
@[expose] noncomputable def lexAddCompound (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ :=
  deriv (fun ε : ℝ ↦ lexMultCompound k (1 + ε • A)) 0

/-- Complex `k`-additive compound matrix `A^{[k]}` for `A : Matrix (Fin n) (Fin n) ℂ`. -/
@[expose] noncomputable def lexAddCompoundC (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℂ :=
  deriv (fun ε : ℂ ↦ lexMultCompound k (1 + ε • A)) 0

private theorem hasDerivAt_lexMultCompoundIdx_one_add_gen {𝕜 : Type*} [RCLike 𝕜]
    (k n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun ε : 𝕜 ↦ lexMultCompoundIdx k (1 + ε • A))
      (lexAddCompoundFormula k n A) 0 := by
  refine matrix_hasDerivAt_of_entrywise fun α β ↦ ?_
  let M : 𝕜 → Matrix (Fin k) (Fin k) 𝕜 :=
    fun ε ↦ (1 + ε • A).submatrix α.toOrderEmb β.toOrderEmb
  change HasDerivAt (fun ε : 𝕜 ↦ (M ε).det) (lexAddCompoundFormula k n A α β) 0
  refine hasDerivAt_det_of_entrywise (by simp [M]) fun i j ↦ ?_
  have h1 : HasDerivAt (fun ε : 𝕜 ↦ (1 : Matrix (Fin n) (Fin n) 𝕜) (α.toOrderEmb i)
      (β.toOrderEmb j) + ε * A (α.toOrderEmb i) (β.toOrderEmb j))
      (A (α.toOrderEmb i) (β.toOrderEmb j)) 0 := by
    have hmul : HasDerivAt (fun ε : 𝕜 ↦ ε * A (α.toOrderEmb i) (β.toOrderEmb j))
        (1 * A (α.toOrderEmb i) (β.toOrderEmb j)) 0 :=
      (hasDerivAt_id (0 : 𝕜)).mul_const _
    simpa only [one_mul] using
      hmul.const_add ((1 : Matrix (Fin n) (Fin n) 𝕜) (α.toOrderEmb i) (β.toOrderEmb j))
  simpa only [M, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h1

private theorem hasDerivAt_lexMultCompound_one_add_gen {𝕜 : Type*} [RCLike 𝕜]
    (k n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun ε : 𝕜 ↦ lexMultCompound k (1 + ε • A))
      ((lexAddCompoundFormula k n A).reindex (lexSubseqOrderIsoFin n k).toEquiv
        (lexSubseqOrderIsoFin n k).toEquiv) 0 := by
  refine matrix_hasDerivAt_of_entrywise fun r c ↦ ?_
  exact matrix_hasDerivAt_entrywise (hasDerivAt_lexMultCompoundIdx_one_add_gen k n A)
    ((lexSubseqOrderIsoFin n k).symm r) ((lexSubseqOrderIsoFin n k).symm c)

/-- `lexAddCompoundIdx k n A` equals the algebraic minor-cofactor formula
`lexAddCompoundFormula k n A`. -/
theorem lexAddCompoundIdx_eq_formula (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lexAddCompoundIdx k n A = lexAddCompoundFormula k n A :=
  matrix_deriv_eq_of_hasDerivAt (hasDerivAt_lexMultCompoundIdx_one_add_gen k n A)

/-- Explicit entrywise formula for `lexAddCompoundIdx k n A`. -/
@[simp, grind =]
theorem lexAddCompoundIdx_apply (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (α β : LexSubseq n k) :
    lexAddCompoundIdx k n A α β =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
        ∑ p : Fin k,
          (∏ q ∈ Finset.univ.erase p,
            (if α.toOrderEmb (σ q) = β.toOrderEmb q then (1 : ℝ) else 0)) *
            A (α.toOrderEmb (σ p)) (β.toOrderEmb p) := by
  rw [lexAddCompoundIdx_eq_formula]
  simp [lexAddCompoundFormula, detDerivAtOne, Matrix.one_apply]

/-- Derivative characterization of `lexAddCompoundIdx` at `ε = 0`. -/
theorem hasDerivAt_lexMultCompoundIdx_one_add (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ lexMultCompoundIdx k (1 + ε • A)) (lexAddCompoundIdx k n A) 0 := by
  rw [lexAddCompoundIdx_eq_formula]
  exact hasDerivAt_lexMultCompoundIdx_one_add_gen k n A

/-- `lexAddCompound k n A` is the `lexSubseqOrderIsoFin`-reindexing of `lexAddCompoundIdx k n A`. -/
theorem lexAddCompound_eq_reindex_idx (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lexAddCompound k n A =
      (lexAddCompoundIdx k n A).reindex (lexSubseqOrderIsoFin n k).toEquiv
        (lexSubseqOrderIsoFin n k).toEquiv := by
  rw [lexAddCompound, lexAddCompoundIdx_eq_formula]
  exact matrix_deriv_eq_of_hasDerivAt (hasDerivAt_lexMultCompound_one_add_gen k n A)

/-- Entrywise evaluation of `lexAddCompound k n A`. -/
@[simp, grind =]
theorem lexAddCompound_apply (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin (n.choose k)) :
    lexAddCompound k n A r c =
      lexAddCompoundIdx k n A ((lexSubseqOrderIsoFin n k).symm r)
        ((lexSubseqOrderIsoFin n k).symm c) := by
  rw [lexAddCompound_eq_reindex_idx]
  rfl

/-- Derivative characterization of `lexAddCompound` at `ε = 0`. -/
theorem hasDerivAt_lexMultCompound_one_add (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ lexMultCompound k (1 + ε • A)) (lexAddCompound k n A) 0 := by
  rw [lexAddCompound_eq_reindex_idx, lexAddCompoundIdx_eq_formula]
  exact hasDerivAt_lexMultCompound_one_add_gen k n A

/-- `lexAddCompoundC k n A` is the `lexSubseqOrderIsoFin`-reindexing of
`lexAddCompoundFormula k n A`. -/
theorem lexAddCompoundC_eq_reindex_formula (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    lexAddCompoundC k n A =
      (lexAddCompoundFormula k n A).reindex (lexSubseqOrderIsoFin n k).toEquiv
        (lexSubseqOrderIsoFin n k).toEquiv :=
  matrix_deriv_eq_of_hasDerivAt (hasDerivAt_lexMultCompound_one_add_gen k n A)

/-- Derivative characterization of `lexAddCompoundC` at `ε = 0`. -/
theorem hasDerivAt_lexMultCompoundC_one_add (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun ε : ℂ ↦ lexMultCompound k (1 + ε • A)) (lexAddCompoundC k n A) 0 := by
  rw [lexAddCompoundC_eq_reindex_formula]
  exact hasDerivAt_lexMultCompound_one_add_gen k n A

private theorem lexAddCompoundFormula_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (lexAddCompoundFormula k n A).map f = lexAddCompoundFormula k n (A.map f) := by
  ext α β
  simp only [Matrix.map_apply, lexAddCompoundFormula, detDerivAtOne, Matrix.submatrix_apply,
    Matrix.one_apply, map_sum, map_zsmul, map_mul, map_prod]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
  congr 1
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  split_ifs <;> simp

/-- Casting a real matrix `A` to `ℂ` commutes with taking the `k`-additive compound. -/
theorem lexAddCompound_map_complex (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (lexAddCompound k n A).map (algebraMap ℝ ℂ) =
      lexAddCompoundC k n (A.map (algebraMap ℝ ℂ)) := by
  rw [lexAddCompound_eq_reindex_idx, lexAddCompoundIdx_eq_formula,
    lexAddCompoundC_eq_reindex_formula, ← lexAddCompoundFormula_map]
  rfl

/-- Exact four-term entry formula for the `2`-additive compound `lexAddCompoundIdx 2 n A`
indexed by strictly increasing pairs `(i₁, i₂)` and `(j₁, j₂)`. -/
theorem lexAddCompoundIdx_two_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    lexAddCompoundIdx 2 n A (lexSubseqPair hi) (lexSubseqPair hj) =
      (if i₁ = j₁ then A i₂ j₂ else 0) + (if i₂ = j₂ then A i₁ j₁ else 0) -
        (if i₁ = j₂ then A i₂ j₁ else 0) - (if i₂ = j₁ then A i₁ j₂ else 0) := by
  have h1 := matrix_hasDerivAt_entrywise (hasDerivAt_lexMultCompoundIdx_one_add 2 n A)
    (lexSubseqPair hi) (lexSubseqPair hj)
  have hdet :
      (fun ε : ℝ ↦ lexMultCompoundIdx 2 (1 + ε • A) (lexSubseqPair hi) (lexSubseqPair hj)) =
      fun ε : ℝ ↦
        ((if i₁ = j₁ then (1 : ℝ) else 0) + ε * A i₁ j₁) *
          ((if i₂ = j₂ then (1 : ℝ) else 0) + ε * A i₂ j₂) -
        ((if i₁ = j₂ then (1 : ℝ) else 0) + ε * A i₁ j₂) *
          ((if i₂ = j₁ then (1 : ℝ) else 0) + ε * A i₂ j₁) := by
    funext ε
    rw [lexMultCompoundIdx_apply, Matrix.det_fin_two]
    simp [Matrix.one_apply]
  have h2 :
      HasDerivAt
        (fun ε : ℝ ↦ lexMultCompoundIdx 2 (1 + ε • A) (lexSubseqPair hi) (lexSubseqPair hj))
        ((if i₁ = j₁ then A i₂ j₂ else 0) + (if i₂ = j₂ then A i₁ j₁ else 0) -
          (if i₁ = j₂ then A i₂ j₁ else 0) - (if i₂ = j₁ then A i₁ j₂ else 0)) 0 := by
    rw [hdet]
    let d (a b : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have hmul :=
      ((d (if i₁ = j₁ then 1 else 0) (A i₁ j₁)).mul
        (d (if i₂ = j₂ then 1 else 0) (A i₂ j₂))).sub
      ((d (if i₁ = j₂ then 1 else 0) (A i₁ j₂)).mul
        (d (if i₂ = j₁ then 1 else 0) (A i₂ j₁)))
    convert hmul using 1
    split_ifs <;> ring
  exact h1.unique h2

/-- Explicit four-term entry formula for `lexAddCompound 2 n A` at indices corresponding to
ordered pairs `i₁ < i₂` and `j₁ < j₂`. -/
theorem lexAddCompound_two_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    lexAddCompound 2 n A (lexSubseqOrderIsoFin n 2 (lexSubseqPair hi))
        (lexSubseqOrderIsoFin n 2 (lexSubseqPair hj)) =
      (if i₁ = j₁ then A i₂ j₂ else 0) + (if i₂ = j₂ then A i₁ j₁ else 0) -
        (if i₁ = j₂ then A i₂ j₁ else 0) - (if i₂ = j₁ then A i₁ j₂ else 0) := by
  rw [lexAddCompound_apply, (lexSubseqOrderIsoFin n 2).symm_apply_apply,
    (lexSubseqOrderIsoFin n 2).symm_apply_apply]
  exact lexAddCompoundIdx_two_apply A hi hj

/-- In degree `k = 1`, `lexAddCompound 1 n A` equals `A` under
`finCongr (Nat.choose_one_right n)`. -/
theorem lexAddCompound_k_one (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (lexAddCompound 1 n A).reindex (finCongr (Nat.choose_one_right n))
      (finCongr (Nat.choose_one_right n)) = A := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ (lexMultCompound 1 (1 + ε • A)).reindex
      (finCongr (Nat.choose_one_right n)) (finCongr (Nat.choose_one_right n)))
      ((lexAddCompound 1 n A).reindex (finCongr (Nat.choose_one_right n))
        (finCongr (Nat.choose_one_right n))) 0 :=
    matrix_hasDerivAt_of_entrywise fun i j ↦
      matrix_hasDerivAt_entrywise (hasDerivAt_lexMultCompound_one_add 1 n A) _ _
  have h2 : HasDerivAt (fun ε : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + ε • A) A 0 := by
    refine matrix_hasDerivAt_of_entrywise fun i j ↦ ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A i j)).const_add
      ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
  have hfun : (fun ε : ℝ ↦ (lexMultCompound 1 (1 + ε • A)).reindex
      (finCongr (Nat.choose_one_right n)) (finCongr (Nat.choose_one_right n))) =
      fun ε : ℝ ↦ 1 + ε • A := funext fun ε ↦ lexMultCompound_k_one (1 + ε • A)
  rw [hfun] at h1
  exact matrix_hasDerivAt_unique h1 h2

/-- In top degree `k = n`, `lexAddCompound n n A = A.trace • 1`. -/
theorem lexAddCompound_self (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lexAddCompound n n A = A.trace • 1 := by
  ext r c
  have hrc : r = c := (finCongr (Nat.choose_self n)).injective (Subsingleton.elim _ _)
  subst hrc
  rw [lexAddCompound_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    lexAddCompoundIdx_apply]
  have hsub : (lexSubseqOrderIsoFin n n).symm r = lexSubseqSelf n := Subsingleton.elim _ _
  rw [hsub]
  have hσ_only : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
      (∑ p : Fin n,
        (∏ q ∈ Finset.univ.erase p,
          (if (lexSubseqSelf n).toOrderEmb (σ q) = (lexSubseqSelf n).toOrderEmb q
           then (1 : ℝ) else 0)) *
        A ((lexSubseqSelf n).toOrderEmb (σ p)) ((lexSubseqSelf n).toOrderEmb p)) = 0 := by
    intro σ hσ
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : ∃ q : Fin n, q ≠ p ∧ σ q ≠ q := by
      by_contra hall
      push Not at hall
      apply hσ
      refine Equiv.ext fun x ↦ ?_
      change σ x = x
      by_cases hxp : x = p
      · subst hxp
        by_contra hsx
        exact hsx (σ.injective (hall (σ x) hsx))
      · exact hall x hxp
    obtain ⟨q, hqp, hsq⟩ := hne
    have hprod : ∏ q' ∈ Finset.univ.erase p,
        (if (lexSubseqSelf n).toOrderEmb (σ q') = (lexSubseqSelf n).toOrderEmb q'
         then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩) (by
        simp [lexSubseqSelf, RelEmbedding.refl_apply, hsq])
    rw [hprod, zero_mul]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [lexSubseqSelf, RelEmbedding.refl_apply, Matrix.trace]
  · intro σ _ hσ
    rw [hσ_only σ hσ, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ 1) h

/-- `lexAddCompound` commutes with matrix transposition. -/
theorem lexAddCompound_transpose (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lexAddCompound k n Aᵀ = (lexAddCompound k n A)ᵀ := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ (lexMultCompound k (1 + ε • A))ᵀ)
      (lexAddCompound k n A)ᵀ 0 :=
    matrix_hasDerivAt_of_entrywise fun r c ↦
      matrix_hasDerivAt_entrywise (hasDerivAt_lexMultCompound_one_add k n A) c r
  have hfun : (fun ε : ℝ ↦ (lexMultCompound k (1 + ε • A))ᵀ) =
      fun ε : ℝ ↦ lexMultCompound k (1 + ε • Aᵀ) := by
    funext ε
    rw [← lexMultCompound_transpose, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul]
  rw [hfun] at h1
  exact matrix_hasDerivAt_unique (hasDerivAt_lexMultCompound_one_add k n Aᵀ) h1

/-- Additivity of `lexAddCompound`: `(A + B)^{[k]} = A^{[k]} + B^{[k]}`. -/
theorem lexAddCompound_add (k n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    lexAddCompound k n (A + B) = lexAddCompound k n A + lexAddCompound k n B := by
  ext r c
  simp only [lexAddCompound_apply, Matrix.add_apply, lexAddCompoundIdx_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
  ring

/-- Homogeneity of `lexAddCompound`: `(c • A)^{[k]} = c • A^{[k]}`. -/
theorem lexAddCompound_smul (k n : ℕ) (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lexAddCompound k n (c • A) = c • lexAddCompound k n A := by
  ext r c'
  simp only [lexAddCompound_apply, Matrix.smul_apply, smul_eq_mul, lexAddCompoundIdx_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- The `k`-additive compound `A ↦ A^{[k]}` bundled as an `ℝ`-linear map
`Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ`. -/
@[expose] noncomputable def lexAddCompoundLinearMap (k n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ where
  toFun := lexAddCompound k n
  map_add' := by exact lexAddCompound_add k n
  map_smul' := by exact lexAddCompound_smul k n

/-- Definitional unfolding of `lexAddCompoundLinearMap`. -/
theorem lexAddCompoundLinearMap_def (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lexAddCompoundLinearMap k n A = lexAddCompound k n A := rfl

/-- Evaluation of `lexAddCompoundLinearMap`. -/
@[simp, grind =]
theorem lexAddCompoundLinearMap_apply (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lexAddCompoundLinearMap k n A = lexAddCompound k n A := rfl

/-- Exponential derivative identity: `(d/dt)|_{t=0} (exp (t • A))^{(k)} = A^{[k]}`. -/
theorem hasDerivAt_lexMultCompound_exp (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ lexMultCompound k (NormedSpace.exp (t • A)))
      (lexAddCompound k n A) 0 := by
  rw [lexAddCompound_eq_reindex_idx, lexAddCompoundIdx_eq_formula]
  refine matrix_hasDerivAt_of_entrywise fun r c ↦ ?_
  let α := (lexSubseqOrderIsoFin n k).symm r
  let β := (lexSubseqOrderIsoFin n k).symm c
  change HasDerivAt
    (fun t : ℝ ↦ ((NormedSpace.exp (t • A)).submatrix α.toOrderEmb β.toOrderEmb).det)
    (lexAddCompoundFormula k n A α β) 0
  refine hasDerivAt_det_of_entrywise ?_ fun i j ↦ ?_
  · ext i j; simp [zero_smul, NormedSpace.exp_zero]
  · exact hasDerivAt_exp_smul_zero_entrywise A (α.toOrderEmb i) (β.toOrderEmb j)

/-- The `k`-multiplicative compound group representation `GL (Fin n) ℝ →* GL (Fin (n.choose k)) ℝ`
defined by `g ↦ g^{(k)}`. -/
@[expose] noncomputable def multCompoundGroupRep (k n : ℕ) :
    GL (Fin n) ℝ →* GL (Fin (n.choose k)) ℝ where
  toFun g :=
    { val := lexMultCompound k (g : Matrix (Fin n) (Fin n) ℝ)
      inv := lexMultCompound k ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      val_inv := by
        rw [← lexMultCompound_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one, lexMultCompound_one]
      inv_val := by
        rw [← lexMultCompound_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one, lexMultCompound_one] }
  map_one' := Units.ext (lexMultCompound_one k n)
  map_mul' g h := Units.ext (by simp [lexMultCompound_mul])

/-- The underlying matrix of `multCompoundGroupRep k n g` is `lexMultCompound k g`. -/
@[simp, grind =]
theorem multCompoundGroupRep_apply_val (k n : ℕ) (g : GL (Fin n) ℝ) :
    ((multCompoundGroupRep k n g : GL (Fin (n.choose k)) ℝ) :
      Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ) =
      lexMultCompound k (g : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- The `k`-multiplicative compound group representation `multCompoundGroupRep k n` is
continuous. -/
theorem multCompoundGroupRep_continuous (k n : ℕ) : Continuous (multCompoundGroupRep k n) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · refine continuous_matrix fun r c ↦ ?_
    change Continuous fun g : GL (Fin n) ℝ ↦
      lexMultCompound k (g : Matrix (Fin n) (Fin n) ℝ) r c
    simp only [lexMultCompound_apply, Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul
      (continuous_finsetProd _ fun p _ ↦ Units.continuous_val.matrix_elem _ _) _
  · refine continuous_matrix fun r c ↦ ?_
    change Continuous fun g : GL (Fin n) ℝ ↦
      lexMultCompound k ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) r c
    simp only [lexMultCompound_apply, Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul
      (continuous_finsetProd _ fun p _ ↦ Units.continuous_coe_inv.matrix_elem _ _) _

/-- Differentiating `multCompoundGroupRep k n` yields `lexAddCompound k n`. -/
theorem lieRepOfGroupRep_multCompoundGroupRep (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lieRepOfGroupRep (multCompoundGroupRep k n) (multCompoundGroupRep_continuous k n) A =
      lexAddCompound k n A := by
  refine lieRepOfGroupRep_eq_of_hasDerivAt _ _ ?_
  simpa only [multCompoundGroupRep_apply_val, expGL_val] using
    hasDerivAt_lexMultCompound_exp k n A

/-- For every `k` and `n`, `lexAddCompoundLinearMap k n` is a Lie algebra representation
`Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ`. -/
theorem lexAddCompound_isLieAlgebraRep (k n : ℕ) :
    IsLieAlgebraRep (lexAddCompoundLinearMap k n) := by
  rw [isLieAlgebraRep_iff]
  intro A B
  simp only [lexAddCompoundLinearMap_apply, ← lieRepOfGroupRep_multCompoundGroupRep k n]
  exact lieRepOfGroupRep_map_lie (multCompoundGroupRep k n)
    (multCompoundGroupRep_continuous k n) A B

/-! ### 4. Additive spectral theorem -/

private theorem lexAddCompoundC_conj_unitary (k n : ℕ) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    lexAddCompoundC k n (star U * A * U) =
      lexMultCompound k (star U) * lexAddCompoundC k n A * lexMultCompound k U := by
  have h1 := hasDerivAt_lexMultCompoundC_one_add k n (star U * A * U)
  have hconj_fun :
      (fun ε : ℂ ↦ lexMultCompound k
        ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • (star U * A * U))) =
      fun ε : ℂ ↦ lexMultCompound k (star U) *
        lexMultCompound k ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • A) *
        lexMultCompound k U := by
    funext ε
    have hm : (1 : Matrix (Fin n) (Fin n) ℂ) + ε • (star U * A * U) =
        star U * ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • A) * U := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Unitary.star_mul_self_of_mem hU,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hm, lexMultCompound_mul, lexMultCompound_mul]
  have h2 : HasDerivAt
      (fun ε : ℂ ↦ lexMultCompound k (star U) *
        lexMultCompound k ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • A) * lexMultCompound k U)
      (lexMultCompound k (star U) * lexAddCompoundC k n A * lexMultCompound k U) 0 := by
    have hA := hasDerivAt_lexMultCompoundC_one_add k n A
    refine matrix_hasDerivAt_of_entrywise fun r c ↦ ?_
    have hent : (fun ε : ℂ ↦ (lexMultCompound k (star U) *
        lexMultCompound k ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • A) * lexMultCompound k U) r c) =
        fun ε : ℂ ↦ ∑ a, ∑ b, lexMultCompound k (star U) r a *
          lexMultCompound k ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • A) a b *
          lexMultCompound k U b c := by
      funext ε; simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    rw [hent]
    have hsum : HasDerivAt
        (fun ε : ℂ ↦ ∑ a, ∑ b, lexMultCompound k (star U) r a *
          lexMultCompound k ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • A) a b *
          lexMultCompound k U b c)
        (∑ a, ∑ b, lexMultCompound k (star U) r a * lexAddCompoundC k n A a b *
          lexMultCompound k U b c) 0 :=
      HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
        ((matrix_hasDerivAt_entrywise hA a b).const_mul _).mul_const _
    convert hsum using 1
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  rw [hconj_fun] at h1
  exact matrix_hasDerivAt_unique h1 h2

private theorem isUpperTriangular_lexAddCompoundFormula (k n : ℕ)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) :
    (lexAddCompoundFormula k n T).IsUpperTriangular := by
  intro α β hβα
  change β < α at hβα
  have h0 : (fun ε : ℂ ↦ lexMultCompoundIdx k ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • T) α β) =
      fun _ ↦ 0 := by
    funext ε
    have htri : ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • T).IsUpperTriangular :=
      Matrix.blockTriangular_one.add fun _ _ h ↦ by simp [hT h]
    exact isUpperTriangular_lexMultCompoundIdx k htri hβα
  have h1 := matrix_hasDerivAt_entrywise (hasDerivAt_lexMultCompoundIdx_one_add_gen k n T) α β
  rw [h0] at h1
  exact h1.unique (hasDerivAt_const 0 0)

private theorem lexAddCompoundFormula_diag_of_isUpperTriangular (k n : ℕ)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) (α : LexSubseq n k) :
    lexAddCompoundFormula k n T α α = ∑ p : Fin k, T (α.toOrderEmb p) (α.toOrderEmb p) := by
  have h1 := matrix_hasDerivAt_entrywise (hasDerivAt_lexMultCompoundIdx_one_add_gen k n T) α α
  have hdiag : (fun ε : ℂ ↦ lexMultCompoundIdx k ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • T) α α) =
      fun ε : ℂ ↦ ∏ p : Fin k, (1 + ε * T (α.toOrderEmb p) (α.toOrderEmb p)) := by
    funext ε
    have htri : ((1 : Matrix (Fin n) (Fin n) ℂ) + ε • T).IsUpperTriangular :=
      Matrix.blockTriangular_one.add fun _ _ h ↦ by simp [hT h]
    rw [lexMultCompoundIdx_diag_of_isUpperTriangular k htri α]
    simp
  have h2 : HasDerivAt
      (fun ε : ℂ ↦ ∏ p : Fin k, (1 + ε * T (α.toOrderEmb p) (α.toOrderEmb p)))
      (∑ p : Fin k, T (α.toOrderEmb p) (α.toOrderEmb p)) 0 := by
    have hp := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin k)))
      (f := fun p ε ↦ (1 : ℂ) + ε * T (α.toOrderEmb p) (α.toOrderEmb p))
      (f' := fun p ↦ T (α.toOrderEmb p) (α.toOrderEmb p)) fun p _ ↦ by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const _).const_add (1 : ℂ)
    convert hp using 1
    simp [smul_eq_mul]
  rw [hdiag] at h1
  exact h1.unique h2

/-- Characteristic polynomial of `lexAddCompoundC k n A` from a Schur unitary triangularization
`T = star U * A * U`. -/
theorem charpoly_lexAddCompoundC_eq_prod_of_mem_unitaryGroup (k n : ℕ)
    {A U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A * U).IsUpperTriangular) :
    (lexAddCompoundC k n A).charpoly =
      ∏ α : LexSubseq n k,
        (X - C (∑ p : Fin k, (star U * A * U) (α.toOrderEmb p) (α.toOrderEmb p))) := by
  have hU_mul : lexMultCompound k U * lexMultCompound k (star U) = 1 := by
    rw [← lexMultCompound_mul, Unitary.mul_star_self_of_mem hU, lexMultCompound_one]
  have hchar : (lexAddCompoundC k n (star U * A * U)).charpoly =
      (lexAddCompoundC k n A).charpoly := by
    rw [lexAddCompoundC_conj_unitary k n hU A, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      hU_mul, Matrix.one_mul]
  have htri : (lexAddCompoundC k n (star U * A * U)).IsUpperTriangular := by
    rw [lexAddCompoundC_eq_reindex_formula]
    intro r c hcr
    change c < r at hcr
    exact isUpperTriangular_lexAddCompoundFormula k n hT
      ((lexSubseqOrderIsoFin n k).symm.strictMono hcr)
  rw [← hchar, Matrix.charpoly_of_isUpperTriangular _ htri]
  refine Fintype.prod_equiv (lexSubseqOrderIsoFin n k).symm.toEquiv _ _ fun r ↦ ?_
  rw [lexAddCompoundC_eq_reindex_formula]
  change X - C (lexAddCompoundFormula k n (star U * A * U) ((lexSubseqOrderIsoFin n k).symm r)
      ((lexSubseqOrderIsoFin n k).symm r)) = _
  rw [lexAddCompoundFormula_diag_of_isUpperTriangular k n hT]
  rfl

/-- **Additive spectral property (complex):** every complex `n × n` matrix `A` admits an
eigenvalue enumeration `lam : Fin n → ℂ` such that `(lexAddCompoundC k n A).charpoly` factors over
the `k`-fold sums `∑ p, lam (α.toOrderEmb p)`. -/
theorem charpoly_lexAddCompoundC_eq_prod {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ lam : Fin n → ℂ,
      A.charpoly.roots = Finset.univ.val.map lam ∧
      (lexAddCompoundC k n A).charpoly =
        ∏ α : LexSubseq n k, (X - C (∑ p : Fin k, lam (α.toOrderEmb p))) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  refine ⟨fun i ↦ (star U * A * U) i i,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    charpoly_lexAddCompoundC_eq_prod_of_mem_unitaryGroup k n hU hT⟩

/-- **Additive spectral property (real, characteristic polynomial):** for every real `n × n`
matrix `A`, there is an eigenvalue enumeration `lam : Fin n → ℂ` of `A` such that
`(lexAddCompound k n A).charpoly.map (algebraMap ℝ ℂ)` factors into linear factors at
`∑ p, lam (α.toOrderEmb p)`. -/
theorem exists_charpoly_lexAddCompound_real {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ lam : Fin n → ℂ,
      (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam ∧
      (lexAddCompound k n A).charpoly.map (algebraMap ℝ ℂ) =
        ∏ α : LexSubseq n k, (X - C (∑ p : Fin k, lam (α.toOrderEmb p))) := by
  obtain ⟨lam, hroots, hchar⟩ := charpoly_lexAddCompoundC_eq_prod k (A.map (algebraMap ℝ ℂ))
  refine ⟨lam, ?_, ?_⟩
  · rw [← Matrix.charpoly_map]
    exact hroots
  · rw [← Matrix.charpoly_map, lexAddCompound_map_complex]
    exact hchar

/-- **Additive spectral property (real, roots):** the complex eigenvalues of `lexAddCompound k n A`
counted with multiplicity are `∑ p : Fin k, lam (α.toOrderEmb p)`. -/
theorem exists_roots_charpoly_lexAddCompound_real {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ lam : Fin n → ℂ,
      (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam ∧
      ((lexAddCompound k n A).charpoly.map (algebraMap ℝ ℂ)).roots =
        Finset.univ.val.map fun α : LexSubseq n k ↦ ∑ p : Fin k, lam (α.toOrderEmb p) := by
  obtain ⟨lam, hroots, hchar⟩ := exists_charpoly_lexAddCompound_real k A
  refine ⟨lam, hroots, ?_⟩
  rw [hchar]
  have hprod : (∏ α : LexSubseq n k, (X - C (∑ p : Fin k, lam (α.toOrderEmb p)))) =
      ((Finset.univ.val.map fun α : LexSubseq n k ↦
        ∑ p : Fin k, lam (α.toOrderEmb p)).map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

end AddCompound

/-! ### 5. `Proposition \ref{prop:2comp}`: `A ↦ A^{[2]}` is a guardian representation -/

section Prop2Comp

private lemma aeval_zero_charpoly_iff_det_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    aeval (0 : ℂ) M.charpoly = 0 ↔ M.det = 0 := by
  have h0 : aeval (0 : ℂ) M.charpoly = algebraMap ℝ ℂ (M.charpoly.eval 0) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  rw [h0, FaithfulSMul.algebraMap_eq_zero_iff, Matrix.eval_charpoly]
  have hneg : Matrix.scalar (Fin m) (0 : ℝ) - M = -M := by ext i j; simp
  rw [hneg, Matrix.det_neg, Fintype.card_fin, mul_eq_zero]
  simp

private lemma mem_roots_charpoly_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hroots : (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam) (z : ℂ) :
    aeval z A.charpoly = 0 ↔ ∃ i : Fin n, lam i = z := by
  have hne : (A.charpoly.map (algebraMap ℝ ℂ)) ≠ 0 :=
    ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero
  rw [← Polynomial.eval_map_algebraMap, ← Polynomial.IsRoot.def, ← Polynomial.mem_roots hne,
    hroots, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_univ, true_and]

private lemma det_lexAddCompound_two_eq_zero_iff_of_lam {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℂ)
    (hchar : (lexAddCompound 2 n A).charpoly.map (algebraMap ℝ ℂ) =
      ∏ α : LexSubseq n 2, (X - C (∑ p : Fin 2, lam (α.toOrderEmb p)))) :
    (lexAddCompound 2 n A).det = 0 ↔
      ∃ α : LexSubseq n 2, lam (α.toOrderEmb 0) + lam (α.toOrderEmb 1) = 0 := by
  rw [← aeval_zero_charpoly_iff_det_zero, ← Polynomial.eval_map_algebraMap, hchar,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, neg_eq_zero, Fin.sum_univ_two]

/-- Determinant vanishing criterion for the second additive compound `lexAddCompound 2 n A`. -/
theorem det_lexAddCompound_two_eq_zero_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (lexAddCompound 2 n A).det = 0 ↔
      ∃ α : LexSubseq n 2, ∃ lam : Fin n → ℂ,
        (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam ∧
        lam (α.toOrderEmb 0) + lam (α.toOrderEmb 1) = 0 := by
  obtain ⟨lam, hroots, hchar⟩ := exists_charpoly_lexAddCompound_real 2 A
  rw [det_lexAddCompound_two_eq_zero_iff_of_lam A lam hchar]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, lam, hroots, hα⟩
  · rintro ⟨α, lam', hroots', hα'⟩
    have hmult : Finset.univ.val.map lam = Finset.univ.val.map lam' := hroots.symm.trans hroots'
    have hne : α.toOrderEmb 0 ≠ α.toOrderEmb 1 :=
      (α.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)).ne
    have hfib (z : ℂ) :
        Fintype.card { i : Fin n // lam' i = z } = Fintype.card { i : Fin n // lam i = z } := by
      have h1 := Multiset.count_map lam' Finset.univ.val z
      have h2 := Multiset.count_map lam Finset.univ.val z
      rw [← hmult, h2] at h1
      simpa [Fintype.card_subtype, Finset.card, Finset.filter_val, eq_comm] using h1
    let e : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fun z ↦ Fintype.equivOfCardEq (hfib z)
    have he (i : Fin n) : lam (e i) = lam' i := Equiv.ofFiberEquiv_map _ i
    rcases lt_or_gt_of_ne (fun h ↦ hne (e.injective h)) with hlt | hgt
    · exact ⟨lexSubseqPair hlt, by simp [he, hα']⟩
    · exact ⟨lexSubseqPair hgt, by simp [he, add_comm, hα']⟩

/-- The determinant of `lexAddCompound 2 n` is a weak guardian map for Hurwitz stability. -/
theorem det_lexAddCompound_two_isWeakGuardianMap (n : ℕ) :
    IsWeakGuardianMap (fun A ↦ (lexAddCompound 2 n A).det) := by
  rw [isWeakGuardianMap_iff]
  refine ⟨fun A hA hdet ↦ ?_, fun A ⟨β, hβne, hβroot⟩ ↦ ?_⟩
  · obtain ⟨lam, hroots, hchar⟩ := exists_charpoly_lexAddCompound_real 2 A
    obtain ⟨α, hα⟩ := (det_lexAddCompound_two_eq_zero_iff_of_lam A lam hchar).mp hdet
    rw [Matrix.isHurwitzStable_iff] at hA
    have hre0 := hA _ ((mem_roots_charpoly_iff A lam hroots _).mpr ⟨α.toOrderEmb 0, rfl⟩)
    have hre1 := hA _ ((mem_roots_charpoly_iff A lam hroots _).mpr ⟨α.toOrderEmb 1, rfl⟩)
    have hre := congrArg Complex.re hα
    rw [Complex.add_re, Complex.zero_re] at hre
    linarith
  · obtain ⟨lam, hroots, hchar⟩ := exists_charpoly_lexAddCompound_real 2 A
    rw [det_lexAddCompound_two_eq_zero_iff_of_lam A lam hchar]
    let z : ℂ := Complex.I * (β : ℂ)
    have hconj_root : aeval (star z) A.charpoly = 0 := by
      change aeval (starRingEnd ℂ z) A.charpoly = 0
      rw [Polynomial.aeval_conj, hβroot, map_zero]
    obtain ⟨i₀, hi₀⟩ := (mem_roots_charpoly_iff A lam hroots z).mp hβroot
    obtain ⟨i₁, hi₁⟩ := (mem_roots_charpoly_iff A lam hroots (star z)).mp hconj_root
    have hne : i₀ ≠ i₁ := by
      intro heq
      rw [heq, hi₁] at hi₀
      have him := congrArg Complex.im hi₀
      simp [z] at him
      exact hβne (by linarith)
    have hsum_zero : z + star z = 0 := Complex.ext (by simp [z]) (by simp [z])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨lexSubseqPair hlt, by simpa [hi₀, hi₁] using hsum_zero⟩
    · exact ⟨lexSubseqPair hgt, by simpa [hi₀, hi₁, add_comm] using hsum_zero⟩

/-- The second additive compound `A ↦ A^{[2]}` is a guardian representation. -/
theorem lexAddCompound_two_isGuardianRep (n : ℕ) :
    IsGuardianRep (lexAddCompoundLinearMap 2 n) :=
  IsGuardianRep.of_weak (lexAddCompound_isLieAlgebraRep 2 n)
    (det_lexAddCompound_two_isWeakGuardianMap n)

/-! ### 6. Concrete `Fin 2` and `Fin 3` witnesses -/

/-- For `n = 2`, the `1 × 1` matrix `lexAddCompound 2 2 A` has unique entry `A 0 0 + A 1 1`
(matching `A.trace • 1`). -/
theorem lexAddCompound_two_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    lexAddCompound 2 2 A (⟨0, by decide⟩ : Fin (Nat.choose 2 2))
      (⟨0, by decide⟩ : Fin (Nat.choose 2 2)) = A 0 0 + A 1 1 := by
  rw [lexAddCompound_self]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- The determinant of `lexAddCompound 2 2 hurwitzWitness2` is nonzero (`-2 ≠ 0`). -/
theorem det_lexAddCompound_two_hurwitzWitness2_ne_zero :
    (lexAddCompound 2 2 hurwitzWitness2).det ≠ 0 :=
  (isWeakGuardianMap_iff.mp (det_lexAddCompound_two_isWeakGuardianMap 2)).1 hurwitzWitness2
    hurwitzWitness2_isHurwitzStable

/-- The determinant of `lexAddCompound 2 2 imagWitness2` vanishes. -/
theorem det_lexAddCompound_two_imagWitness2_eq_zero :
    (lexAddCompound 2 2 imagWitness2).det = 0 :=
  (isWeakGuardianMap_iff.mp (det_lexAddCompound_two_isWeakGuardianMap 2)).2 imagWitness2
    ⟨1, one_ne_zero, by simpa using aeval_I_charpoly_imagWitness2⟩

/-- The determinant of `lexAddCompound 2 3 hurwitzWitness3` is nonzero. -/
theorem det_lexAddCompound_two_hurwitzWitness3_ne_zero :
    (lexAddCompound 2 3 hurwitzWitness3).det ≠ 0 :=
  (isWeakGuardianMap_iff.mp (det_lexAddCompound_two_isWeakGuardianMap 3)).1 hurwitzWitness3
    hurwitzWitness3_isHurwitzStable

/-- The determinant of `lexAddCompound 2 3 imagWitness3` vanishes. -/
theorem det_lexAddCompound_two_imagWitness3_eq_zero :
    (lexAddCompound 2 3 imagWitness3).det = 0 :=
  (isWeakGuardianMap_iff.mp (det_lexAddCompound_two_isWeakGuardianMap 3)).2 imagWitness3
    ⟨1, one_ne_zero, by simpa using aeval_I_charpoly_imagWitness3⟩

/-- Non-vacuity witness bundling `IsGuardianRep (lexAddCompoundLinearMap 2 n)` together with the
concrete `Fin 2` and `Fin 3` Hurwitz and purely-imaginary-eigenvalue witnesses. -/
theorem lexAddCompound_two_witnesses :
    IsGuardianRep (lexAddCompoundLinearMap 2 2) ∧
      IsGuardianRep (lexAddCompoundLinearMap 2 3) ∧
      (lexAddCompound 2 2 hurwitzWitness2).det ≠ 0 ∧
      (lexAddCompound 2 2 imagWitness2).det = 0 ∧
      (lexAddCompound 2 3 hurwitzWitness3).det ≠ 0 ∧
      (lexAddCompound 2 3 imagWitness3).det = 0 :=
  ⟨lexAddCompound_two_isGuardianRep 2,
    lexAddCompound_two_isGuardianRep 3,
    det_lexAddCompound_two_hurwitzWitness2_ne_zero,
    det_lexAddCompound_two_imagWitness2_eq_zero,
    det_lexAddCompound_two_hurwitzWitness3_ne_zero,
    det_lexAddCompound_two_imagWitness3_eq_zero⟩

end Prop2Comp

end Papers.arxiv_2509_17016
