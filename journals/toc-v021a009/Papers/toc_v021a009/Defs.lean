module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Prefix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Free
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Complexity of Linear Operators

This module formalizes Section 2 of Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear
Operators*, Theory of Computing, Vol. 21, Article 9, 2025, `doi:10.4086/toc.2025.v021a009`):

- `0/1`-matrices (`Matrix (Fin m) (Fin n) Bool`), their zero counts, row words in
  `FreeSemigroup (Fin n)`, and linear operators `Ax` over arbitrary semigroups `(S, *)` (§2.1–2.2);
- Contiguous ranges `Range n` and maximal range decompositions `rowRanges` of matrix rows (§2.2);
- Binary semigroup circuits built directly on `Cslib.Circuits.Circuit` (`BinSemigroupCircuit`),
  together with a direct bridge to `Cslib.Circuits.Prefix.prefixSignature` (§2.3);
- General fan-in acyclic DAG circuits (`SemigroupDAGCircuit`) with wire-count size, binary
  conversion (`toBinaryCircuit`, factor `≤ 2` wire overhead), regularity (`IsRegularFor`), and
  **Observation 2.1** (`SemigroupDAGCircuit.reverse_regular`: reversing all wires of a regular
  circuit computing `A` over a commutative semigroup produces a regular circuit computing `Aᵀ`
  without increasing wire count).
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

/-! ## Section 2.1–2.2: Matrices, Linear Operators, and Ranges -/

/-- A `0/1`-matrix has no all-zero rows (Footnote 1 of Section 1.1: summation over an empty
row is undefined in an arbitrary semigroup without identity). -/
@[expose] def HasNonemptyRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ i : Fin m, ∃ j : Fin n, A i j = true

/-- Number of zeroes (`false` entries) in a `0/1`-matrix `A`. -/
def zeroCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ A p.1 p.2 = false).card

/-- Number of ones (`true` entries) in a `0/1`-matrix `A`. -/
def oneCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ A p.1 p.2 = true).card

/-- Number of zeroes in row `i` of a `0/1`-matrix `A`. -/
def rowZeroCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j ↦ A i j = false).card

/-- Number of ones in row `i` of a `0/1`-matrix `A`. -/
def rowOneCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j ↦ A i j = true).card

theorem rowZeroCount_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowZeroCount A i = ((Finset.univ : Finset (Fin n)).filter fun j ↦ A i j = false).card := by
  simp only [rowZeroCount]

theorem rowOneCount_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowOneCount A i = ((Finset.univ : Finset (Fin n)).filter fun j ↦ A i j = true).card := by
  simp only [rowOneCount]

theorem zeroCount_eq_sum_rowZeroCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    zeroCount A = ∑ i : Fin m, rowZeroCount A i := by
  classical
  simp only [zeroCount, rowZeroCount, Finset.card_filter, Fintype.sum_prod_type]

theorem oneCount_eq_sum_rowOneCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    oneCount A = ∑ i : Fin m, rowOneCount A i := by
  classical
  simp only [oneCount, rowOneCount, Finset.card_filter, Fintype.sum_prod_type]

theorem rowZeroCount_add_rowOneCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowZeroCount A i + rowOneCount A i = n := by
  classical
  have hdisj :
      Disjoint ((Finset.univ : Finset (Fin n)).filter fun j ↦ A i j = false)
        ((Finset.univ : Finset (Fin n)).filter fun j ↦ A i j = true) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    rw [h1] at h2
    cases h2
  have hunion :
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ A i j = false) ∪
        ((Finset.univ : Finset (Fin n)).filter fun j ↦ A i j = true) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases A i j <;> simp
  rw [rowZeroCount, rowOneCount, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
    Fintype.card_fin]

theorem zeroCount_add_oneCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    zeroCount A + oneCount A = m * n := by
  rw [zeroCount_eq_sum_rowZeroCount, oneCount_eq_sum_rowOneCount, ← Finset.sum_add_distrib]
  simp only [rowZeroCount_add_rowOneCount, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Fold a nonempty list of elements into a word in `FreeSemigroup α`. -/
def freeSemigroupOfList {α : Type*} : (l : List α) → l ≠ [] → FreeSemigroup α
  | [], h => absurd rfl h
  | a :: l, _ => ⟨a, l⟩

theorem freeSemigroupOfList_cons_nil {α : Type*} (a : α) :
    freeSemigroupOfList [a] (List.cons_ne_nil a []) = FreeSemigroup.of a := by
  simp [freeSemigroupOfList, FreeSemigroup.of]

theorem freeSemigroupOfList_cons {α : Type*} (a : α) (t : List α) :
    freeSemigroupOfList (a :: t) (List.cons_ne_nil a t) = ⟨a, t⟩ := by
  simp only [freeSemigroupOfList]

theorem freeSemigroupOfList_append {α : Type*} (l₁ l₂ : List α) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    freeSemigroupOfList (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) =
      freeSemigroupOfList l₁ h₁ * freeSemigroupOfList l₂ h₂ := by
  cases l₁ with
  | nil => exact absurd rfl h₁
  | cons a t₁ =>
    cases l₂ with
    | nil => exact absurd rfl h₂
    | cons b t₂ =>
      apply FreeSemigroup.ext
      · rfl
      · rfl

/-- The ordered list of column indices where row `i` of `A` has entry `true`. -/
def rowTrueList {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : List (Fin n) :=
  (List.finRange n).filter fun j ↦ A i j

theorem mem_rowTrueList {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    j ∈ rowTrueList A i ↔ A i j = true := by
  simp [rowTrueList]

theorem rowTrueList_ne_nil {m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool} {i : Fin m}
    (hi : ∃ j, A i j = true) : rowTrueList A i ≠ [] := by
  obtain ⟨j, hj⟩ := hi
  exact List.ne_nil_of_mem ((mem_rowTrueList A i j).2 hj)

theorem rowTrueList_nodup {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    (rowTrueList A i).Nodup :=
  (List.nodup_finRange n).filter _

theorem length_rowTrueList {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    (rowTrueList A i).length = rowOneCount A i := by
  rw [← List.toFinset_card_of_nodup (rowTrueList_nodup A i), rowOneCount_eq]
  congr 1
  ext j
  simp [mem_rowTrueList]

theorem rowTrueList_pairwise_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    (rowTrueList A i).Pairwise (· < ·) := by
  have hfin : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa [List.getElem_finRange] using hab
  exact hfin.filter _

/-- The formal word `x_{j₁} * ⋯ * x_{j_r}` (in increasing index order) for row `i` of `A`. -/
def rowWord {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    (hi : ∃ j, A i j = true) : FreeSemigroup (Fin n) :=
  freeSemigroupOfList (rowTrueList A i) (rowTrueList_ne_nil hi)

/-- The linear operator `A x` over an arbitrary semigroup `(S, *)` (Equation (1.1)). -/
def linearOp {S : Type*} [Semigroup S] {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) (x : Fin n → S) (i : Fin m) : S :=
  FreeSemigroup.lift x (rowWord A i (hA i))

/-- Evaluate a nonempty list of semigroup elements by left-associated multiplication. -/
def listProd {S : Type*} [Semigroup S] : (l : List S) → l ≠ [] → S
  | [], h => absurd rfl h
  | [a], _ => a
  | a :: b :: t, _ => a * listProd (b :: t) (List.cons_ne_nil b t)

theorem listProd_singleton {S : Type*} [Semigroup S] (a : S) :
    listProd [a] (List.cons_ne_nil a []) = a := by
  simp only [listProd]

theorem listProd_cons_cons {S : Type*} [Semigroup S] (a b : S) (t : List S) :
    listProd (a :: b :: t) (List.cons_ne_nil a _) =
      a * listProd (b :: t) (List.cons_ne_nil b t) := by
  simp only [listProd]

theorem linearOp_apply {S : Type*} [Semigroup S] {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) (x : Fin n → S) (i : Fin m) :
    linearOp A hA x i = FreeSemigroup.lift x (rowWord A i (hA i)) := by
  simp only [linearOp]

theorem rowWord_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    (hi : ∃ j, A i j = true) :
    rowWord A i hi = freeSemigroupOfList (rowTrueList A i) (rowTrueList_ne_nil hi) := by
  simp only [rowWord]

theorem listProd_append {S : Type*} [Semigroup S] (l₁ l₂ : List S) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    listProd (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) =
      listProd l₁ h₁ * listProd l₂ h₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a t₁ ih =>
    cases t₁ with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons b t₂ => rfl
    | cons b t₁' =>
      have hsub := ih (List.cons_ne_nil b t₁')
      change a * listProd ((b :: t₁') ++ l₂) _ = (a * listProd (b :: t₁') _) * listProd l₂ h₂
      rw [hsub, mul_assoc]

theorem lift_freeSemigroupOfList {α S : Type*} [Semigroup S] (x : α → S) (l : List α)
    (hl : l ≠ []) :
    FreeSemigroup.lift x (freeSemigroupOfList l hl) =
      listProd (l.map x) (by simpa using hl) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      rw [freeSemigroupOfList_cons_nil, FreeSemigroup.lift_of]
      rfl
    | cons b t' =>
      have hsplit : freeSemigroupOfList (a :: b :: t') (List.cons_ne_nil a _) =
          FreeSemigroup.of a * freeSemigroupOfList (b :: t') (List.cons_ne_nil b t') := by
        apply FreeSemigroup.ext <;> rfl
      rw [hsplit, map_mul, FreeSemigroup.lift_of, ih (List.cons_ne_nil b t')]
      rfl

theorem listProd_perm_comm {S : Type*} [CommSemigroup S] {l₁ l₂ : List S}
    (hperm : l₁.Perm l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    listProd l₁ h₁ = listProd l₂ h₂ := by
  induction hperm with
  | nil => exact absurd rfl h₁
  | cons a hp ih =>
    rename_i t₁ t₂
    cases t₁ with
    | nil =>
      have ht₂ : t₂ = [] := hp.nil_eq.symm
      subst ht₂
      rfl
    | cons b t₁' =>
      have ht₂ : t₂ ≠ [] := fun h ↦ by
        subst h
        exact List.cons_ne_nil b t₁' hp.symm.nil_eq.symm
      cases t₂ with
      | nil => exact absurd rfl ht₂
      | cons c t₂' =>
        change a * listProd (b :: t₁') _ = a * listProd (c :: t₂') _
        rw [ih (List.cons_ne_nil b t₁') (List.cons_ne_nil c t₂')]
  | swap a b t =>
    cases t with
    | nil => exact mul_comm b a
    | cons c t' =>
      change b * (a * listProd (c :: t') _) = a * (b * listProd (c :: t') _)
      rw [← mul_assoc, ← mul_assoc, mul_comm b a]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    rename_i l_mid _
    have hmid : l_mid ≠ [] := fun h ↦ by
      subst h
      exact h₁ hp₁.symm.nil_eq.symm
    exact (ih₁ h₁ hmid).trans (ih₂ hmid h₂)

/-- Over a commutative semigroup, permuting the columns of `A` and the input vector `x`
together leaves `linearOp` invariant. -/
theorem linearOp_permute_cols {S : Type*} [CommSemigroup S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) (σ : Equiv.Perm (Fin n))
    (x : Fin n → S) :
    linearOp (A.submatrix id σ)
        (fun i ↦ let ⟨j, hj⟩ := hA i; ⟨σ.symm j, by simpa using hj⟩) (x ∘ σ) =
      linearOp A hA x := by
  funext i
  simp only [linearOp, rowWord, lift_freeSemigroupOfList]
  have hperm_idx :
      ((rowTrueList (A.submatrix id σ) i).map σ).Perm (rowTrueList A i) := by
    have hnd1 : ((rowTrueList (A.submatrix id σ) i).map σ).Nodup :=
      (rowTrueList_nodup _ i).map σ.injective
    have hnd2 : (rowTrueList A i).Nodup := rowTrueList_nodup A i
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro j
    simp only [List.mem_map, mem_rowTrueList, Matrix.submatrix_apply, id_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hj
      exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩
  have hperm_val :
      ((rowTrueList (A.submatrix id σ) i).map (x ∘ σ)).Perm ((rowTrueList A i).map x) := by
    rw [← List.map_map]
    exact hperm_idx.map x
  exact listProd_perm_comm hperm_val _ _

/-- A contiguous nonempty range `[left, right]` inside `Fin n` (Section 2.2). -/
@[ext]
structure Range (n : ℕ) where
  /-- Left endpoint of the range. -/
  left : Fin n
  /-- Right endpoint of the range. -/
  right : Fin n
  /-- Ordering invariant `left ≤ right`. -/
  le : left ≤ right
  deriving DecidableEq

namespace Range

/-- Number of elements in the range `[q.left, q.right]`. -/
def length {n : ℕ} (q : Range n) : ℕ :=
  q.right.val - q.left.val + 1

theorem length_pos {n : ℕ} (q : Range n) : 0 < q.length :=
  Nat.succ_pos _

/-- List of indices in `q` in strictly increasing order. -/
def toList {n : ℕ} (q : Range n) : List (Fin n) :=
  (List.finRange n).filter fun j ↦ q.left ≤ j ∧ j ≤ q.right

theorem mem_toList {n : ℕ} (q : Range n) (j : Fin n) :
    j ∈ q.toList ↔ q.left ≤ j ∧ j ≤ q.right := by
  simp [toList]

theorem toList_ne_nil {n : ℕ} (q : Range n) : q.toList ≠ [] :=
  List.ne_nil_of_mem ((mem_toList q q.left).2 ⟨le_refl _, q.le⟩)

/-- The formal word `x_{q.left} * ⋯ * x_{q.right}` in `FreeSemigroup (Fin n)`. -/
def word {n : ℕ} (q : Range n) : FreeSemigroup (Fin n) :=
  freeSemigroupOfList q.toList q.toList_ne_nil

/-- Evaluate a range query `q` on a vector `x : Fin n → S` over any semigroup `S`. -/
def eval {S : Type*} [Semigroup S] {n : ℕ} (x : Fin n → S) (q : Range n) : S :=
  FreeSemigroup.lift x q.word

/-- Singleton range `[j, j]`. -/
@[expose] def singleton {n : ℕ} (j : Fin n) : Range n :=
  ⟨j, j, le_refl j⟩

theorem singleton_left {n : ℕ} (j : Fin n) : (singleton j).left = j := rfl

theorem singleton_right {n : ℕ} (j : Fin n) : (singleton j).right = j := rfl

theorem eval_eq {S : Type*} [Semigroup S] {n : ℕ} (x : Fin n → S) (q : Range n) :
    q.eval x = FreeSemigroup.lift x q.word := by
  simp only [eval]

theorem length_eq {n : ℕ} (q : Range n) : q.length = q.right.val - q.left.val + 1 := by
  simp only [length]

theorem toList_eq {n : ℕ} (q : Range n) :
    q.toList = (List.finRange n).filter fun j ↦ q.left ≤ j ∧ j ≤ q.right := by
  simp only [toList]

theorem length_toList {n : ℕ} (q : Range n) : q.toList.length = q.length := by
  have hnd : q.toList.Nodup := by
    rw [toList_eq]; exact (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd, length_eq]
  have hbij : q.toList.toFinset.card = (Finset.Icc q.left.val q.right.val).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      rw [List.mem_toFinset, mem_toList] at hj
      exact Finset.mem_Icc.mpr ⟨hj.1, hj.2⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hlt : k < n := lt_of_le_of_lt hk.2 q.right.isLt
      exact ⟨⟨k, hlt⟩, by rw [List.mem_toFinset, mem_toList]; exact ⟨hk.1, hk.2⟩, rfl⟩
  rw [hbij, Nat.card_Icc]
  have := q.le
  omega

theorem word_eq {n : ℕ} (q : Range n) : q.word = freeSemigroupOfList q.toList q.toList_ne_nil := by
  simp only [word]

private theorem list_eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], l₂, hp, _, _ => hp.nil_eq
  | a :: t₁, [], hp, _, _ => absurd hp.symm.nil_eq (List.cons_ne_nil a t₁).symm
  | a :: t₁, b :: t₂, hp, h₁, h₂ => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      have ha : a ∈ b :: t₂ := hp.subset List.mem_cons_self
      have hb : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd (lt_trans (h₁.1 b hb') (h₂.1 a ha')) (lt_irrefl a)
    subst hab
    rw [list_eq_of_perm_of_pairwise_lt (hp.cons_inv) h₁.2 h₂.2]

theorem eval_singleton {S : Type*} [Semigroup S] {n : ℕ} (x : Fin n → S) (j : Fin n) :
    (singleton j).eval x = x j := by
  have hlist : (singleton j).toList = [j] := by
    have hnd : (singleton j).toList.Nodup := (List.nodup_finRange n).filter _
    have hmem : ∀ k : Fin n, k ∈ (singleton j).toList ↔ k ∈ [j] := by
      intro k
      simp only [mem_toList, singleton, List.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_refl _, le_refl _⟩⟩
    exact List.Perm.eq_singleton ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton j)).2 hmem)
  have hword : (singleton j).word = FreeSemigroup.of j := by
    rw [word]
    have haux : ∀ (l : List (Fin n)) (hl : l ≠ []), l = [j] →
        freeSemigroupOfList l hl = FreeSemigroup.of j := by
      rintro _ _ rfl
      exact freeSemigroupOfList_cons_nil j
    exact haux _ _ hlist
  rw [eval, hword, FreeSemigroup.lift_of]

/-- Adjacent ranges `[l, m]` and `[m + 1, r]` combine to `[l, r]`. -/
theorem word_append_adjacent {n : ℕ} (q₁ q₂ q : Range n)
    (hl : q.left = q₁.left) (hr : q.right = q₂.right)
    (hadj : q₁.right.val + 1 = q₂.left.val) :
    q₁.word * q₂.word = q.word := by
  have hlist : q₁.toList ++ q₂.toList = q.toList := by
    have hsub1 : ∀ j ∈ q₁.toList, j.val ≤ q₁.right.val := fun j hj ↦ (mem_toList q₁ j).1 hj |>.2
    have hsub2 : ∀ j ∈ q₂.toList, q₂.left.val ≤ j.val := fun j hj ↦ (mem_toList q₂ j).1 hj |>.1
    have hpw : (q₁.toList ++ q₂.toList).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      have hfin : (List.finRange n).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simpa [List.getElem_finRange] using hab
      refine ⟨hfin.filter _, hfin.filter _, fun a ha b hb ↦ ?_⟩
      have ha' := hsub1 a ha
      have hb' := hsub2 b hb
      change a.val < b.val
      omega
    have hpwq : q.toList.Pairwise (· < ·) := by
      have hfin : (List.finRange n).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simpa [List.getElem_finRange] using hab
      exact hfin.filter _
    have hperm : (q₁.toList ++ q₂.toList).Perm q.toList := by
      rw [List.perm_ext_iff_of_nodup (hpw.imp ne_of_lt) (hpwq.imp ne_of_lt)]
      intro j
      simp only [List.mem_append, mem_toList, Fin.le_def, hl, hr]
      have h1 := q₁.le
      have h2 := q₂.le
      change (q₁.left.val ≤ j.val ∧ j.val ≤ q₁.right.val) ∨
        (q₂.left.val ≤ j.val ∧ j.val ≤ q₂.right.val) ↔
        q₁.left.val ≤ j.val ∧ j.val ≤ q₂.right.val
      omega
    exact list_eq_of_perm_of_pairwise_lt hperm hpw hpwq
  rw [word, word, word, ← freeSemigroupOfList_append]
  congr 1

theorem eval_append_adjacent {S : Type*} [Semigroup S] {n : ℕ} (x : Fin n → S)
    (q₁ q₂ q : Range n) (hl : q.left = q₁.left) (hr : q.right = q₂.right)
    (hadj : q₁.right.val + 1 = q₂.left.val) :
    q₁.eval x * q₂.eval x = q.eval x := by
  rw [eval, eval, eval, ← map_mul, word_append_adjacent q₁ q₂ q hl hr hadj]

end Range

/-! ### Maximal contiguous ranges of ones in a Boolean row -/

/-- Helper scanning `j = k, k+1, ..., n-1` to extract maximal contiguous `true` ranges in `f`. -/
def scanRowRangesAux {n : ℕ} (f : Fin n → Bool) :
    (k : ℕ) → Option (Fin n × Fin n) → List (Range n)
  | 0, none => []
  | 0, some (l, r) => if h : l ≤ r then [⟨l, r, h⟩] else []
  | k + 1, cur =>
    let idx := n - (k + 1)
    if hlt : idx < n then
      let j : Fin n := ⟨idx, hlt⟩
      if f j then
        match cur with
        | none => scanRowRangesAux f k (some (j, j))
        | some (l, _) => scanRowRangesAux f k (some (l, j))
      else
        match cur with
        | none => scanRowRangesAux f k none
        | some (l, r) =>
          (if h : l ≤ r then [⟨l, r, h⟩] else []) ++ scanRowRangesAux f k none
    else
      match cur with
      | none => []
      | some (l, r) => if h : l ≤ r then [⟨l, r, h⟩] else []

/-- Maximal contiguous ranges of `true` entries in a Boolean row `f : Fin n → Bool`. -/
def rowRangesOfFun {n : ℕ} (f : Fin n → Bool) : List (Range n) :=
  scanRowRangesAux f n none

/-- Maximal contiguous ranges of ones in row `i` of a `0/1`-matrix `A`. -/
def rowRanges {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : List (Range n) :=
  rowRangesOfFun (A i)

private theorem scanRowRangesAux_flatten_spec {n : ℕ} (f : Fin n → Bool) :
    ∀ (k : ℕ), k ≤ n → ∀ (cur : Option (Fin n × Fin n)),
      (∀ l r, cur = some (l, r) →
        l ≤ r ∧ r.val + 1 = n - k ∧ ∀ j : Fin n, l ≤ j → j ≤ r → f j = true) →
      (scanRowRangesAux f k cur).flatMap Range.toList =
        (match cur with
         | none => []
         | some (l, r) => (List.finRange n).filter fun j ↦ l ≤ j ∧ j ≤ r) ++
        ((List.finRange n).filter fun j ↦ n - k ≤ j.val ∧ f j = true) := by
  intro k
  induction k with
  | zero =>
    intro hk cur hcur
    have hsub : n - 0 = n := Nat.sub_zero n
    have hempty : ((List.finRange n).filter fun j : Fin n ↦ n - 0 ≤ j.val ∧ f j = true) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j _ h
      rw [decide_eq_true_eq] at h
      have hj := j.isLt
      omega
    rw [hempty, List.append_nil]
    cases cur with
    | none => simp [scanRowRangesAux]
    | some p =>
      rcases p with ⟨l, r⟩
      obtain ⟨hle, -, -⟩ := hcur l r rfl
      simp [scanRowRangesAux, hle, Range.toList]
  | succ k ih =>
    intro hk cur hcur
    have hlt : n - (k + 1) < n := by omega
    have hstep : n - k = n - (k + 1) + 1 := by omega
    let j₀ : Fin n := ⟨n - (k + 1), hlt⟩
    have hj₀ : j₀.val = n - (k + 1) := rfl
    have htail_split :
        ((List.finRange n).filter fun j : Fin n ↦ n - (k + 1) ≤ j.val ∧ f j = true) =
          (if f j₀ then [j₀] else []) ++
            ((List.finRange n).filter fun j : Fin n ↦ n - k ≤ j.val ∧ f j = true) := by
      have hfin : (List.finRange n).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simpa [List.getElem_finRange] using hab
      have hpwL :
          ((List.finRange n).filter fun j : Fin n ↦ n - (k + 1) ≤ j.val ∧ f j = true).Pairwise
            (· < ·) :=
        hfin.filter _
      have hpwR :
          ((if f j₀ then [j₀] else []) ++
            ((List.finRange n).filter fun j : Fin n ↦ n - k ≤ j.val ∧ f j = true)).Pairwise
            (· < ·) := by
        split_ifs
        · rw [List.singleton_append, List.pairwise_cons]
          refine ⟨fun a ha ↦ ?_, hfin.filter _⟩
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
          change j₀.val < a.val
          omega
        · exact hfin.filter _
      have hperm :
          ((List.finRange n).filter fun j : Fin n ↦ n - (k + 1) ≤ j.val ∧ f j = true).Perm
            ((if f j₀ then [j₀] else []) ++
              ((List.finRange n).filter fun j : Fin n ↦ n - k ≤ j.val ∧ f j = true)) := by
        rw [List.perm_ext_iff_of_nodup (hpwL.imp ne_of_lt) (hpwR.imp ne_of_lt)]
        intro a
        simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_append, decide_eq_true_eq]
        by_cases hfj : f j₀ = true
        · simp only [hfj, ↓reduceIte, List.mem_singleton]
          constructor
          · rintro ⟨hle, hfa⟩
            by_cases heq : a = j₀
            · exact Or.inl heq
            · right
              refine ⟨?_, hfa⟩
              have hne : a.val ≠ n - (k + 1) := fun h ↦ heq (Fin.ext h)
              omega
          · rintro (rfl | ⟨hle, hfa⟩)
            · exact ⟨le_refl _, hfj⟩
            · exact ⟨by omega, hfa⟩
        · have hfj' : f j₀ = false := Bool.eq_false_iff.mpr hfj
          simp only [hfj', Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_or]
          constructor
          · rintro ⟨hle, hfa⟩
            refine ⟨?_, hfa⟩
            have hne : a.val ≠ n - (k + 1) := by
              intro h
              have : a = j₀ := Fin.ext h
              rw [this, hfj'] at hfa
              cases hfa
            omega
          · rintro ⟨hle, hfa⟩
            exact ⟨by omega, hfa⟩
      exact Range.list_eq_of_perm_of_pairwise_lt hperm hpwL hpwR
    simp only [scanRowRangesAux, hlt, ↓reduceDIte]
    by_cases hfj : f j₀ = true
    · have hfj_raw : f ⟨n - (k + 1), hlt⟩ = true := hfj
      simp only [hfj_raw, ↓reduceIte]
      cases cur with
      | none =>
        rw [ih (by omega) (some (j₀, j₀))]
        · have hsingle :
              ((List.finRange n).filter fun j : Fin n ↦ j₀ ≤ j ∧ j ≤ j₀) = [j₀] := by
            have hnd := (List.nodup_finRange n).filter (fun j : Fin n ↦ j₀ ≤ j ∧ j ≤ j₀)
            exact List.Perm.eq_singleton ((List.perm_ext_iff_of_nodup hnd
              (List.nodup_singleton j₀)).2 fun a ↦ by
                simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_singleton,
                  decide_eq_true_eq]
                exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_refl _, le_refl _⟩⟩)
          dsimp only
          rw [hsingle, htail_split]
          simp [hfj]
        · intro l r h
          cases h
          exact ⟨le_refl _, by omega, fun j h1 h2 ↦ by
            have : j = j₀ := le_antisymm h2 h1
            simpa [this] using hfj⟩
      | some p =>
        rcases p with ⟨l, r⟩
        obtain ⟨hle, hrend, htrue⟩ := hcur l r rfl
        have hle' : l ≤ j₀ := by
          change l.val ≤ n - (k + 1)
          have := hle
          change l.val ≤ r.val at this
          omega
        rw [ih (by omega) (some (l, j₀))]
        · have hgrow :
              ((List.finRange n).filter fun j : Fin n ↦ l ≤ j ∧ j ≤ j₀) =
                ((List.finRange n).filter fun j : Fin n ↦ l ≤ j ∧ j ≤ r) ++ [j₀] := by
            have hfin : (List.finRange n).Pairwise (· < ·) := by
              rw [List.pairwise_iff_getElem]
              intro a b ha hb hab
              simpa [List.getElem_finRange] using hab
            have hpw1 := hfin.filter (fun j : Fin n ↦ l ≤ j ∧ j ≤ j₀)
            have hpw2 :
                (((List.finRange n).filter fun j : Fin n ↦ l ≤ j ∧ j ≤ r) ++ [j₀]).Pairwise
                  (· < ·) := by
              rw [List.pairwise_append]
              refine ⟨hfin.filter _, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
              simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_singleton,
                decide_eq_true_eq] at ha hb
              subst hb
              change a.val < n - (k + 1)
              have := ha.2
              change a.val ≤ r.val at this
              omega
            have hperm :
                ((List.finRange n).filter fun j : Fin n ↦ l ≤ j ∧ j ≤ j₀).Perm
                  (((List.finRange n).filter fun j : Fin n ↦ l ≤ j ∧ j ≤ r) ++ [j₀]) := by
              rw [List.perm_ext_iff_of_nodup (hpw1.imp ne_of_lt) (hpw2.imp ne_of_lt)]
              intro a
              simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_append,
                List.mem_singleton, decide_eq_true_eq, Fin.le_def]
              constructor
              · rintro ⟨h1, h2⟩
                by_cases heq : a.val = n - (k + 1)
                · exact Or.inr (Fin.ext heq)
                · exact Or.inl ⟨h1, by omega⟩
              · rintro (⟨h1, h2⟩ | rfl)
                · exact ⟨h1, by omega⟩
                · exact ⟨hle', le_refl _⟩
            exact Range.list_eq_of_perm_of_pairwise_lt hperm hpw1 hpw2
          dsimp only
          rw [hgrow, htail_split]
          simp [hfj, List.append_assoc]
        · intro l' r' h
          cases h
          refine ⟨hle', by omega, fun j h1 h2 ↦ ?_⟩
          by_cases heq : j = j₀
          · simpa [heq] using hfj
          · apply htrue j h1
            change j.val ≤ r.val
            have hne : j.val ≠ n - (k + 1) := fun h ↦ heq (Fin.ext h)
            have h2' : j.val ≤ n - (k + 1) := h2
            omega
    · have hfj' : f j₀ = false := Bool.eq_false_iff.mpr hfj
      have hfj'_raw : f ⟨n - (k + 1), hlt⟩ = false := hfj'
      simp only [hfj'_raw, Bool.false_eq_true, ↓reduceIte]
      cases cur with
      | none =>
        rw [ih (by omega) none (fun _ _ h ↦ by cases h), htail_split]
        simp [hfj']
      | some p =>
        rcases p with ⟨l, r⟩
        obtain ⟨hle, -, -⟩ := hcur l r rfl
        rw [List.flatMap_append, ih (by omega) none (fun _ _ h ↦ by cases h), htail_split]
        simp [hle, hfj', Range.toList]

theorem rowRanges_flatMap_toList {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    (rowRanges A i).flatMap Range.toList = rowTrueList A i := by
  have h := scanRowRangesAux_flatten_spec (A i) n (le_refl n) none (fun _ _ h ↦ by cases h)
  simpa [rowRanges, rowRangesOfFun, rowTrueList] using h

private theorem scanRowRangesAux_mem_spec {n : ℕ} (f : Fin n → Bool) :
    ∀ (k : ℕ), k ≤ n → ∀ (cur : Option (Fin n × Fin n)),
      (cur = none → ∀ h : 0 < n - k, f ⟨n - k - 1, by omega⟩ = false) →
      (∀ l r, cur = some (l, r) →
        l ≤ r ∧ r.val + 1 = n - k ∧
        (∀ j : Fin n, l ≤ j → j ≤ r → f j = true) ∧
        (∀ h : 0 < l.val, f ⟨l.val - 1, by omega⟩ = false)) →
      ∀ q ∈ scanRowRangesAux f k cur,
        (∀ j : Fin n, q.left ≤ j → j ≤ q.right → f j = true) ∧
        (∀ h : 0 < q.left.val, f ⟨q.left.val - 1, by omega⟩ = false) ∧
        (∀ h : q.right.val + 1 < n, f ⟨q.right.val + 1, h⟩ = false) := by
  intro k
  induction k with
  | zero =>
    intro _ cur _ hcur q hq
    cases cur with
    | none => simp [scanRowRangesAux] at hq
    | some p =>
      rcases p with ⟨l, r⟩
      obtain ⟨hle, hr, htrue, hleft⟩ := hcur l r rfl
      simp only [scanRowRangesAux, hle, ↓reduceDIte, List.mem_singleton] at hq
      subst hq
      exact ⟨htrue, hleft, fun hlt ↦ by dsimp only at hlt; omega⟩
  | succ k ih =>
    intro hk cur hnone hcur q hq
    have hlt : n - (k + 1) < n := by omega
    let j₀ : Fin n := ⟨n - (k + 1), hlt⟩
    simp only [scanRowRangesAux, hlt, ↓reduceDIte] at hq
    by_cases hfj : f j₀ = true
    · have hfj_raw : f ⟨n - (k + 1), hlt⟩ = true := hfj
      simp only [hfj_raw, ↓reduceIte] at hq
      cases cur with
      | none =>
        refine ih (by omega) (some (j₀, j₀)) (by intro h; cases h) ?_ q hq
        intro l r heq
        injection heq with hp
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        refine ⟨le_refl _, by change n - (k + 1) + 1 = n - k; omega, fun j h1 h2 ↦ ?_,
          fun h0 ↦ hnone rfl h0⟩
        have hj : j = j₀ := le_antisymm h2 h1
        subst hj; exact hfj
      | some p =>
        rcases p with ⟨l, r⟩
        obtain ⟨hle, hr, htrue, hleft⟩ := hcur l r rfl
        refine ih (by omega) (some (l, j₀)) (by intro h; cases h) ?_ q hq
        intro l' r' heq
        injection heq with hp
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        have hle' : l ≤ j₀ := by
          change l.val ≤ n - (k + 1); change l.val ≤ r.val at hle; omega
        refine ⟨hle', by change n - (k + 1) + 1 = n - k; omega, fun j h1 h2 ↦ ?_, hleft⟩
        by_cases hj : j = j₀
        · subst hj; exact hfj
        · have hjr : j ≤ r := by
            change j.val ≤ r.val
            change j.val ≤ n - (k + 1) at h2
            have hne : j.val ≠ n - (k + 1) := fun h ↦ hj (Fin.ext h)
            omega
          exact htrue j h1 hjr
    · have hfj' : f j₀ = false := Bool.eq_false_iff.mpr hfj
      have hfj'_raw : f ⟨n - (k + 1), hlt⟩ = false := hfj'
      simp only [hfj'_raw, Bool.false_eq_true, ↓reduceIte] at hq
      have hnone' : ∀ (_ : (none : Option (Fin n × Fin n)) = none) (h : 0 < n - k),
          f ⟨n - k - 1, by omega⟩ = false := by
        intro _ _
        have heq : (⟨n - k - 1, by omega⟩ : Fin n) = j₀ := Fin.ext (by dsimp only [j₀]; omega)
        rw [heq]; exact hfj'
      cases cur with
      | none =>
        exact ih (by omega) none hnone' (by intro _ _ h; cases h) q hq
      | some p =>
        rcases p with ⟨l, r⟩
        obtain ⟨hle, hr, htrue, hleft⟩ := hcur l r rfl
        simp only [hle, ↓reduceDIte, List.singleton_append, List.mem_cons] at hq
        rcases hq with rfl | hq
        · refine ⟨htrue, hleft, fun hrlt ↦ ?_⟩
          have heq : (⟨r.val + 1, hrlt⟩ : Fin n) = j₀ := Fin.ext (by dsimp only [j₀]; omega)
          rw [heq]; exact hfj'
        · exact ih (by omega) none hnone' (by intro _ _ h; cases h) q hq

/-- Every maximal contiguous range `q ∈ rowRanges A i` consists solely of `true` entries and is
immediately flanked by `false` entries whenever it does not touch columns `0` or `n - 1`. -/
theorem mem_rowRanges_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    {q : Range n} (hq : q ∈ rowRanges A i) :
    (∀ j : Fin n, q.left ≤ j → j ≤ q.right → A i j = true) ∧
    (∀ h : 0 < q.left.val, A i ⟨q.left.val - 1, by omega⟩ = false) ∧
    (∀ h : q.right.val + 1 < n, A i ⟨q.right.val + 1, h⟩ = false) :=
  scanRowRangesAux_mem_spec (A i) n (le_refl n) none
    (fun _ h ↦ by omega) (fun _ _ h ↦ by cases h) q hq

theorem rowRanges_ne_nil {m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool} {i : Fin m}
    (hi : ∃ j, A i j = true) : rowRanges A i ≠ [] := by
  intro hempty
  have h := rowRanges_flatMap_toList A i
  rw [hempty, List.flatMap_nil] at h
  exact rowTrueList_ne_nil hi h.symm

/-- Multiplying the formal words of `rowRanges A i` in order yields `rowWord A i`. -/
theorem listProd_rowRanges_word {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    (hi : ∃ j, A i j = true) :
    listProd ((rowRanges A i).map Range.word) (by simpa using rowRanges_ne_nil hi) =
      rowWord A i hi := by
  have hgen :
      ∀ (rs : List (Range n)) (hrs : rs ≠ []),
        listProd (rs.map Range.word) (by simpa using hrs) =
          freeSemigroupOfList (rs.flatMap Range.toList)
            (by
              cases rs with
              | nil => exact absurd rfl hrs
              | cons q t =>
                simp only [List.flatMap_cons]
                exact List.append_ne_nil_of_left_ne_nil q.toList_ne_nil _) := by
    intro rs
    induction rs with
    | nil => intro h; exact absurd rfl h
    | cons q t ih =>
      intro _
      cases t with
      | nil =>
        simp [listProd, Range.word]
      | cons q' t' =>
        change q.word * listProd ((q' :: t').map Range.word) _ =
          freeSemigroupOfList (q.toList ++ (q' :: t').flatMap Range.toList) _
        rw [ih (List.cons_ne_nil q' t'), Range.word, ← freeSemigroupOfList_append]
  rw [hgen (rowRanges A i) (rowRanges_ne_nil hi)]
  simp only [rowWord]
  congr 1
  exact rowRanges_flatMap_toList A i

/-- Multiplying the evaluated ranges of row `i` in order yields `linearOp A hA x i`. -/
theorem listProd_rowRanges_eval {S : Type*} [Semigroup S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) (x : Fin n → S) (i : Fin m) :
    listProd ((rowRanges A i).map (Range.eval x)) (by simpa using rowRanges_ne_nil (hA i)) =
      linearOp A hA x i := by
  have hmap : ∀ (rs : List (Range n)) (hrs : rs ≠ []),
      FreeSemigroup.lift x (listProd (rs.map Range.word) (by simpa using hrs)) =
        listProd (rs.map (Range.eval x)) (by simpa using hrs) := by
    intro rs
    induction rs with
    | nil => intro h; exact absurd rfl h
    | cons q t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons q' t' =>
        change FreeSemigroup.lift x (q.word * listProd ((q' :: t').map Range.word) _) =
          q.eval x * listProd ((q' :: t').map (Range.eval x)) _
        rw [map_mul, ih (List.cons_ne_nil q' t')]
        rfl
  rw [← hmap (rowRanges A i) (rowRanges_ne_nil (hA i)), listProd_rowRanges_word A i (hA i)]
  rfl

private theorem scanRowRangesAux_length_le {n : ℕ} (f : Fin n → Bool) :
    ∀ (k : ℕ), k ≤ n → ∀ (cur : Option (Fin n × Fin n)),
      (scanRowRangesAux f k cur).length ≤
        ((Finset.univ : Finset (Fin n)).filter fun j ↦ n - k ≤ j.val ∧ f j = false).card + 1 := by
  intro k
  induction k with
  | zero =>
    intro hk cur
    cases cur with
    | none => simp [scanRowRangesAux]
    | some p =>
      rcases p with ⟨l, r⟩
      simp only [scanRowRangesAux]
      split_ifs <;> simp
  | succ k ih =>
    intro hk cur
    have hlt : n - (k + 1) < n := by omega
    have hstep : n - k = n - (k + 1) + 1 := by omega
    let j₀ : Fin n := ⟨n - (k + 1), hlt⟩
    have hj₀ : j₀.val = n - (k + 1) := rfl
    simp only [scanRowRangesAux, hlt, ↓reduceDIte]
    have hcard_sub :
        ((Finset.univ : Finset (Fin n)).filter fun j ↦ n - k ≤ j.val ∧ f j = false).card ≤
          ((Finset.univ : Finset (Fin n)).filter
            fun j ↦ n - (k + 1) ≤ j.val ∧ f j = false).card := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨by omega, hj.2⟩
    by_cases hfj : f j₀ = true
    · have hfj_raw : f ⟨n - (k + 1), hlt⟩ = true := hfj
      simp only [hfj_raw, ↓reduceIte]
      cases cur with
      | none => exact (ih (by omega) _).trans (Nat.add_le_add_right hcard_sub 1)
      | some p => exact (ih (by omega) _).trans (Nat.add_le_add_right hcard_sub 1)
    · have hfj' : f j₀ = false := Bool.eq_false_iff.mpr hfj
      have hfj'_raw : f ⟨n - (k + 1), hlt⟩ = false := hfj'
      simp only [hfj'_raw, Bool.false_eq_true, ↓reduceIte]
      have hcard_strict :
          ((Finset.univ : Finset (Fin n)).filter fun j ↦ n - k ≤ j.val ∧ f j = false).card + 1 ≤
            ((Finset.univ : Finset (Fin n)).filter
              fun j ↦ n - (k + 1) ≤ j.val ∧ f j = false).card := by
        have hmem : j₀ ∈ (Finset.univ : Finset (Fin n)).filter
            fun j ↦ n - (k + 1) ≤ j.val ∧ f j = false :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hfj'⟩
        have hnot : j₀ ∉ (Finset.univ : Finset (Fin n)).filter
            fun j ↦ n - k ≤ j.val ∧ f j = false := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro h
          omega
        have hsub :
            insert j₀ ((Finset.univ : Finset (Fin n)).filter
              fun j ↦ n - k ≤ j.val ∧ f j = false) ⊆
            (Finset.univ : Finset (Fin n)).filter
              fun j ↦ n - (k + 1) ≤ j.val ∧ f j = false := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact hmem
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
            exact ⟨by omega, hj'.2⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hnot] at hc
      cases cur with
      | none => exact (ih (by omega) none).trans (by omega)
      | some p =>
        rcases p with ⟨l, r⟩
        have hlen : ((if h : l ≤ r then [⟨l, r, h⟩] else []) : List (Range n)).length ≤ 1 := by
          split_ifs <;> simp
        have hih := ih (by omega) none
        simp only [List.length_append]
        omega

/-- Each row `i` splits into at most `rowZeroCount A i + 1` maximal contiguous ranges of ones. -/
theorem length_rowRanges_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    (rowRanges A i).length ≤ rowZeroCount A i + 1 := by
  have h := scanRowRangesAux_length_le (A i) n (le_refl n) none
  simpa [rowRanges, rowRangesOfFun, rowZeroCount] using h

/-- Total number of maximal contiguous ranges across all `m` rows is at most `zeroCount A + m`. -/
theorem sum_length_rowRanges_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    (∑ i : Fin m, (rowRanges A i).length) ≤ zeroCount A + m := by
  calc
    ∑ i : Fin m, (rowRanges A i).length
        ≤ ∑ i : Fin m, (rowZeroCount A i + 1) :=
      Finset.sum_le_sum fun i _ ↦ length_rowRanges_le A i
    _ = (∑ i : Fin m, rowZeroCount A i) + ∑ _ : Fin m, 1 := Finset.sum_add_distrib
    _ = zeroCount A + m := by
      rw [zeroCount_eq_sum_rowZeroCount, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]

/-- Every range returned by `rowRanges A i` consists exclusively of `true` entries in row `i`. -/
theorem rowRanges_all_true {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    {q : Range n} (hq : q ∈ rowRanges A i) {j : Fin n} (hj₁ : q.left ≤ j) (hj₂ : j ≤ q.right) :
    A i j = true := by
  have hmem : j ∈ (rowRanges A i).flatMap Range.toList :=
    List.mem_flatMap.mpr ⟨q, hq, (Range.mem_toList q j).2 ⟨hj₁, hj₂⟩⟩
  rw [rowRanges_flatMap_toList] at hmem
  exact (mem_rowTrueList A i j).1 hmem

/-! ## Section 2.3: Binary Semigroup Circuits (via `Cslib.Circuits.Circuit`) -/

/-- Pure binary semigroup operation signature: a single binary operation `mul`. -/
inductive SemigroupBinOp : Type
  | mul : SemigroupBinOp
  deriving DecidableEq, Repr

/-- Arity of `SemigroupBinOp`: always `2`. -/
abbrev SemigroupBinOp.arity : SemigroupBinOp → ℕ
  | .mul => 2

/-- Circuit signature for binary semigroup circuits (`Cslib.Circuits.Signature`). -/
abbrev semigroupBinarySig : Signature where
  Op := SemigroupBinOp
  Arity := SemigroupBinOp.arity

/-- A binary semigroup circuit with `n` inputs and `m` outputs (`Cslib.Circuits.Circuit`). -/
abbrev BinSemigroupCircuit (n m : ℕ) : Type :=
  Circuit semigroupBinarySig n m

/-- Interpretation of `semigroupBinarySig` in any semigroup `(S, *)`. -/
@[expose] def binSemigroupInterp (S : Type*) [Semigroup S] :
    Interpretation semigroupBinarySig S
  | .mul, args => args 0 * args 1

theorem binSemigroupInterp_mul (S : Type*) [Semigroup S] (args : Fin 2 → S) :
    binSemigroupInterp S .mul args = args 0 * args 1 := rfl

/-- Embed any `BinSemigroupCircuit` directly into `Cslib.Circuits.Prefix.prefixSignature`. -/
def BinSemigroupCircuit.toPrefixCircuit {n m : ℕ} (c : BinSemigroupCircuit n m) :
    Circuit Cslib.Circuits.Prefix.prefixSignature n m where
  size := c.size
  program := mapProg c.program
  outputs := c.outputs
where
  mapLine {k : ℕ} (l : Line semigroupBinarySig n k) :
      Line Cslib.Circuits.Prefix.prefixSignature n k :=
    match l with
    | ⟨.mul, wires⟩ => ⟨.mul, wires⟩
  mapProg {k : ℕ} : Program semigroupBinarySig n k →
      Program Cslib.Circuits.Prefix.prefixSignature n k
    | .empty => .empty
    | .gate p l => .gate (mapProg p) (mapLine l)

theorem BinSemigroupCircuit.eval_toPrefixCircuit {S : Type*} [Semigroup S] {n m : ℕ}
    (c : BinSemigroupCircuit n m) (x : Fin n → S) :
    c.toPrefixCircuit.eval (Cslib.Circuits.Prefix.semigroupInterp S) x =
      c.eval (binSemigroupInterp S) x := by
  have htrace : ∀ {k : ℕ} (p : Program semigroupBinarySig n k) (w : Wire n k),
      (toPrefixCircuit.mapProg p).trace (Cslib.Circuits.Prefix.semigroupInterp S) x w =
        p.trace (binSemigroupInterp S) x w := by
    intro k p
    induction p with
    | empty =>
      intro w
      cases w with
      | input i => rfl
      | gate g => exact g.elim0
    | gate p l ih =>
      intro w
      cases l with
      | mk op wires =>
        cases op
        cases w with
        | input i => rfl
        | gate g =>
          refine Fin.lastCases ?_ ?_ g
          · simp only [toPrefixCircuit.mapProg, toPrefixCircuit.mapLine, Program.trace_gate_last]
            change (toPrefixCircuit.mapProg p).trace (Cslib.Circuits.Prefix.semigroupInterp S) x
                (wires 0) *
              (toPrefixCircuit.mapProg p).trace (Cslib.Circuits.Prefix.semigroupInterp S) x
                (wires 1) =
              p.trace (binSemigroupInterp S) x (wires 0) *
                p.trace (binSemigroupInterp S) x (wires 1)
            rw [ih (wires 0), ih (wires 1)]
          · intro g'
            have h1 := Program.trace_gate_castSucc (toPrefixCircuit.mapProg p)
              (toPrefixCircuit.mapLine ⟨.mul, wires⟩)
              (Cslib.Circuits.Prefix.semigroupInterp S) x (.gate g')
            have h2 := Program.trace_gate_castSucc p ⟨.mul, wires⟩
              (binSemigroupInterp S) x (.gate g')
            exact h1.trans ((ih (.gate g')).trans h2.symm)
  funext i
  exact htrace c.program (c.outputs i)

/-- A binary semigroup circuit computes `A x` over `(S, *)` iff `Cslib.Circuits.Circuit.Computes`
holds for `linearOp A hA`. -/
@[expose] def BinSemigroupCircuit.ComputesMatrix {S : Type*} [Semigroup S] {m n : ℕ}
    (c : BinSemigroupCircuit n m) (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) :
    Prop :=
  c.Computes (binSemigroupInterp S) (linearOp A hA)

/-- A binary semigroup circuit computes a family of ranges `qs : Fin m → Range n` over `S`. -/
@[expose] def BinSemigroupCircuit.ComputesRanges {S : Type*} [Semigroup S] {m n : ℕ}
    (c : BinSemigroupCircuit n m) (qs : Fin m → Range n) : Prop :=
  c.Computes (binSemigroupInterp S) fun x i ↦ (qs i).eval x

/-- Evaluating a `BinSemigroupCircuit` commutes with semigroup homomorphisms. -/
theorem BinSemigroupCircuit.map_eval {S T : Type*} [Semigroup S] [Semigroup T] {n m : ℕ}
    (c : BinSemigroupCircuit n m) (f : S →ₙ* T) (x : Fin n → S) :
    f ∘ c.eval (binSemigroupInterp S) x = c.eval (binSemigroupInterp T) (f ∘ x) :=
  Circuit.map_eval c
    { map := f
      homomorphic := fun
        | .mul, args => by simp [binSemigroupInterp, map_mul] }
    x

/-- Universal correctness of a binary circuit over all semigroups is equivalent to correctness on
the free semigroup `FreeSemigroup (Fin n)`. -/
theorem BinSemigroupCircuit.computesMatrix_of_freeSemigroup {m n : ℕ}
    {c : BinSemigroupCircuit n m} {A : Matrix (Fin m) (Fin n) Bool} {hA : HasNonemptyRows A}
    (hfree : c.eval (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of =
      fun i ↦ rowWord A i (hA i))
    (S : Type*) [Semigroup S] :
    c.ComputesMatrix (S := S) A hA := by
  intro x
  have hmap := c.map_eval (FreeSemigroup.lift x) FreeSemigroup.of
  have hlift : (FreeSemigroup.lift x : FreeSemigroup (Fin n) → S) ∘ FreeSemigroup.of = x :=
    funext (FreeSemigroup.lift_of x)
  rw [hlift, hfree] at hmap
  exact hmap.symm

/-- Universal correctness over all commutative semigroups is equivalent to correctness on
any commutative semigroup where every output agrees on formal variables. -/
theorem BinSemigroupCircuit.computesRanges_of_freeSemigroup {m n : ℕ}
    {c : BinSemigroupCircuit n m} {qs : Fin m → Range n}
    (hfree : c.eval (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of =
      fun i ↦ (qs i).word)
    (S : Type*) [Semigroup S] :
    c.ComputesRanges (S := S) qs := by
  intro x
  have hmap := c.map_eval (FreeSemigroup.lift x) FreeSemigroup.of
  have hlift : (FreeSemigroup.lift x : FreeSemigroup (Fin n) → S) ∘ FreeSemigroup.of = x :=
    funext (FreeSemigroup.lift_of x)
  rw [hlift, hfree] at hmap
  exact hmap.symm

/-! ## Section 2.3: General Fan-In DAG Circuits, Binary Conversion, and Observation 2.1 -/

/-- General fan-in acyclic semigroup circuit with `n` input gates (in-degree `0`), `numInternal`
topologically ordered internal gates (in-degree `≥ 1`), and `m` output gates (out-degree `0`,
in-degree `≥ 1`), matching Section 2.3 of the paper. -/
@[ext]
structure SemigroupDAGCircuit (n m : ℕ) where
  /-- Number of internal (non-input, non-output) gates. -/
  numInternal : ℕ
  /-- Ordered incoming wires for each internal gate `g`, reading only inputs or earlier gates. -/
  gateInputs : (g : Fin numInternal) → List (Fin n ⊕ Fin g.val)
  /-- Every internal gate has positive in-degree. -/
  gateInputs_ne_nil : ∀ g, gateInputs g ≠ []
  /-- Ordered incoming wires for each output gate `i` (out-degree `0`). -/
  outInputs : Fin m → List (Fin n ⊕ Fin numInternal)
  /-- Every output gate has positive in-degree. -/
  outInputs_ne_nil : ∀ i, outInputs i ≠ []

namespace SemigroupDAGCircuit

/-- Size of a DAG circuit: total number of directed wires (edges), as in Section 2.3. -/
def wireSize {n m : ℕ} (C : SemigroupDAGCircuit n m) : ℕ :=
  (∑ g : Fin C.numInternal, (C.gateInputs g).length) +
    (∑ i : Fin m, (C.outInputs i).length)

theorem wireSize_eq {n m : ℕ} (C : SemigroupDAGCircuit n m) :
    C.wireSize =
      (∑ g : Fin C.numInternal, (C.gateInputs g).length) +
        (∑ i : Fin m, (C.outInputs i).length) := by
  simp only [wireSize]

/-- A DAG circuit is *binary* if every internal and output gate has fan-in at most `2`. -/
@[expose] def IsBinary {n m : ℕ} (C : SemigroupDAGCircuit n m) : Prop :=
  (∀ g : Fin C.numInternal, (C.gateInputs g).length ≤ 2) ∧
    (∀ i : Fin m, (C.outInputs i).length ≤ 2)

/-- Value computed at internal gate `k` (`k < C.numInternal`) on input vector `x : Fin n → S`. -/
def evalInternal {S : Type*} [Semigroup S] {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (x : Fin n → S) : (k : ℕ) → k < C.numInternal → S
  | k, hk =>
    let g : Fin C.numInternal := ⟨k, hk⟩
    let vals : List S := (C.gateInputs g).map fun w ↦
      match w with
      | .inl j => x j
      | .inr p => evalInternal C x p.val (lt_trans p.isLt hk)
    listProd vals (by simpa [vals] using C.gateInputs_ne_nil g)

theorem evalInternal_eq {S : Type*} [Semigroup S] {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (x : Fin n → S) (k : ℕ) (hk : k < C.numInternal) :
    C.evalInternal x k hk =
      listProd ((C.gateInputs ⟨k, hk⟩).map fun w ↦
        match w with
        | .inl j => x j
        | .inr p => C.evalInternal x p.val (lt_trans p.isLt hk))
        (by simpa using C.gateInputs_ne_nil ⟨k, hk⟩) := by
  rw [evalInternal]
  congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  cases w <;> rfl

/-- Value computed at a wire `Fin n ⊕ Fin C.numInternal`. -/
def evalWire {S : Type*} [Semigroup S] {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (x : Fin n → S) : Fin n ⊕ Fin C.numInternal → S
  | .inl j => x j
  | .inr g => C.evalInternal x g.val g.isLt

@[simp] theorem evalWire_inl {S : Type*} [Semigroup S] {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (x : Fin n → S) (j : Fin n) :
    C.evalWire x (.inl j) = x j := by
  simp only [evalWire]

@[simp] theorem evalWire_inr {S : Type*} [Semigroup S] {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (x : Fin n → S) (g : Fin C.numInternal) :
    C.evalWire x (.inr g) = C.evalInternal x g.val g.isLt := by
  simp only [evalWire]

/-- Value computed at output gate `i : Fin m` on input vector `x : Fin n → S`. -/
def eval {S : Type*} [Semigroup S] {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (x : Fin n → S) (i : Fin m) : S :=
  listProd ((C.outInputs i).map (C.evalWire x)) (by simpa using C.outInputs_ne_nil i)

theorem eval_eq {S : Type*} [Semigroup S] {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (x : Fin n → S) (i : Fin m) :
    C.eval x i =
      listProd ((C.outInputs i).map (C.evalWire x)) (by simpa using C.outInputs_ne_nil i) := by
  simp only [eval]

/-- `C` computes the linear operator `A x` over `(S, *)`. -/
@[expose] def ComputesMatrix {S : Type*} [Semigroup S] {m n : ℕ} (C : SemigroupDAGCircuit n m)
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) : Prop :=
  ∀ x : Fin n → S, C.eval x = linearOp A hA x

/-- `C` computes a family of range queries `qs : Fin m → Range n` over `(S, *)`. -/
@[expose] def ComputesRanges {S : Type*} [Semigroup S] {m n : ℕ} (C : SemigroupDAGCircuit n m)
    (qs : Fin m → Range n) : Prop :=
  ∀ x : Fin n → S, C.eval x = fun i ↦ (qs i).eval x

/-- Number of directed paths from input `j` to internal gate `k` (`k < C.numInternal`). -/
def internalPathCount {n m : ℕ} (C : SemigroupDAGCircuit n m) (j : Fin n) :
    (k : ℕ) → k < C.numInternal → ℕ
  | k, hk =>
    let g : Fin C.numInternal := ⟨k, hk⟩
    ((C.gateInputs g).map fun w ↦
      match w with
      | .inl j' => if j' = j then 1 else 0
      | .inr p => internalPathCount C j p.val (lt_trans p.isLt hk)).sum

theorem internalPathCount_eq {n m : ℕ} (C : SemigroupDAGCircuit n m) (j : Fin n)
    (k : ℕ) (hk : k < C.numInternal) :
    C.internalPathCount j k hk =
      ((C.gateInputs ⟨k, hk⟩).map fun w ↦
        match w with
        | .inl j' => if j' = j then 1 else 0
        | .inr p => C.internalPathCount j p.val (lt_trans p.isLt hk)).sum := by
  rw [internalPathCount]
  congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  cases w <;> rfl

/-- Number of directed paths from input `j` to wire `w : Fin n ⊕ Fin C.numInternal`. -/
def wirePathCount {n m : ℕ} (C : SemigroupDAGCircuit n m) (j : Fin n) :
    Fin n ⊕ Fin C.numInternal → ℕ
  | .inl j' => if j' = j then 1 else 0
  | .inr g => C.internalPathCount j g.val g.isLt

@[simp] theorem wirePathCount_inl {n m : ℕ} (C : SemigroupDAGCircuit n m) (j j' : Fin n) :
    C.wirePathCount j (.inl j') = if j' = j then 1 else 0 := by
  simp only [wirePathCount]

@[simp] theorem wirePathCount_inr {n m : ℕ} (C : SemigroupDAGCircuit n m) (j : Fin n)
    (g : Fin C.numInternal) :
    C.wirePathCount j (.inr g) = C.internalPathCount j g.val g.isLt := by
  simp only [wirePathCount]

/-- Number of directed paths from input `j` to output `i`. -/
def outPathCount {n m : ℕ} (C : SemigroupDAGCircuit n m) (i : Fin m) (j : Fin n) : ℕ :=
  ((C.outInputs i).map (C.wirePathCount j)).sum

theorem outPathCount_eq {n m : ℕ} (C : SemigroupDAGCircuit n m) (i : Fin m) (j : Fin n) :
    C.outPathCount i j = ((C.outInputs i).map (C.wirePathCount j)).sum := by
  simp only [outPathCount]

/-- `C` is *regular* for `A` (Section 2.3): for every `(i, j)`, there is `1` directed path from
input `j` to output `i` if `A i j = true`, and `0` directed paths if `A i j = false`. -/
@[expose] def IsRegularFor {m n : ℕ} (C : SemigroupDAGCircuit n m)
    (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ (i : Fin m) (j : Fin n), C.outPathCount i j = if A i j then 1 else 0


end SemigroupDAGCircuit

end Papers.toc_v021a009
