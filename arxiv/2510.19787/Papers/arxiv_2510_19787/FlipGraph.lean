module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Isaac Wood, "Exploring the
   Meta Flip Graph for Matrix Multiplication", arXiv:2510.19787,
   https://arxiv.org/abs/2510.19787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2510_19787.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Fixed-Format Flip Graph for Matrix Multiplication Schemes

This module formalizes the flip graph for a fixed matrix multiplication format `(n, m, p)` over an
arbitrary commutative ring `R` (`main.tex:84-112`, `173-187`, `389-394`), with its three elementary
edge families:

* **flip** (`FlipStep`): rank-preserving transformation adding `c` times one factor and subtracting
  `c` times the dual factor on two terms sharing the third factor (`main.tex:89-90`, `389-394`);
* **reduction** (`ReductionStep`): rank-decreasing (`r + 1 ↦ r`) transformation deleting a zero term
  or merging two terms sharing two factors (`main.tex:91-92`);
* **plus** (`PlusStep`): rank-increasing (`r ↦ r + 1`) transformation via zero-term insertion,
  factor splitting, or Arai et al.'s three-term plus identity (`main.tex:93-94`).

## Main definitions

* `Papers.arxiv_2510_19787.Scheme.flipLeft`, `flipRight`, `flipOut`: elementary flip
  transformations in all three orientations.
* `Papers.arxiv_2510_19787.Scheme.deleteTerm`, `mergeOut`, `mergeRight`, `mergeLeft`:
  elementary reduction transformations.
* `Papers.arxiv_2510_19787.Scheme.appendTerm`, `splitLeft`, `splitRight`, `splitOut`,
  `plusArai`: elementary plus transformations.
* `Papers.arxiv_2510_19787.FlipEdge`, `FlipReachable`, `FlipWalk`: the fixed-format flip graph,
  its reachability relation, and explicit walks tracking flip/reduction/plus edge counts.

## Main results

* `Papers.arxiv_2510_19787.flip_scalar_unique_zmod2`: over `ZMod 2`, every nonzero flip scalar is
  uniquely `1` (`main.tex:391-394`).
* `Papers.arxiv_2510_19787.FlipWalk.rank_balance`, `FlipWalk.rank_lt_iff`: along any flip-graph
  walk, `E₂.rank + w.numReductions = E₁.rank + w.numPlus`, so rank drops iff reductions exceed plus
  steps (`main.tex:180-182`).
-/

public section

namespace Papers.arxiv_2510_19787

open Cslib

namespace Scheme

section FlipMoves

variable {R : Type*} [CommRing R] {n m p r : ℕ}

/-- Flip two terms `i`, `j` sharing the left factor (`S.left i = S.left j`): replace `right i` by
`right i + c • right j` and `out j` by `out j - c • out i` (`main.tex:89-90`, `389-390`). -/
@[expose, simps]
def flipLeft (S : Scheme R n m p r) (i j : Fin r) (c : R) : Scheme R n m p r where
  left := S.left
  right l := if l = i then S.right i + c • S.right j else S.right l
  out l := if l = j then S.out j - c • S.out i else S.out l

/-- Flip two terms `i`, `j` sharing the right factor (`S.right i = S.right j`). -/
@[expose, simps]
def flipRight (S : Scheme R n m p r) (i j : Fin r) (c : R) : Scheme R n m p r where
  left l := if l = i then S.left i + c • S.left j else S.left l
  right := S.right
  out l := if l = j then S.out j - c • S.out i else S.out l

/-- Flip two terms `i`, `j` sharing the output factor (`S.out i = S.out j`). -/
@[expose, simps]
def flipOut (S : Scheme R n m p r) (i j : Fin r) (c : R) : Scheme R n m p r where
  left l := if l = i then S.left i + c • S.left j else S.left l
  right l := if l = j then S.right j - c • S.right i else S.right l
  out := S.out

private lemma sum_pair_eq {α : Type*} [AddCommGroup α] {r : ℕ} (f g : Fin r → α)
    {i j : Fin r} (hij : i ≠ j)
    (hother : ∀ l, l ≠ i → l ≠ j → f l = g l)
    (hpair : f i + f j = g i + g j) :
    ∑ l : Fin r, f l = ∑ l : Fin r, g l := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h3 := Finset.add_sum_erase (Finset.univ.erase i) f hj_mem
  have h4 := Finset.add_sum_erase (Finset.univ.erase i) g hj_mem
  have hrest :
      ∑ x ∈ (Finset.univ.erase i).erase j, f x = ∑ x ∈ (Finset.univ.erase i).erase j, g x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_erase.mp hx
    have hx'' := Finset.mem_erase.mp hx'.2
    exact hother x hx''.1 hx'.1
  rw [← h1, ← h2, ← h3, ← h4, ← add_assoc, ← add_assoc, hpair, hrest]

/-- A left-shared flip preserves the realized tensor identically. -/
theorem tensor_flipLeft (S : Scheme R n m p r) {i j : Fin r} (hij : i ≠ j)
    (heq : S.left i = S.left j) (c : R) :
    (S.flipLeft i j c).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, flipLeft_left, flipLeft_right, flipLeft_out]
  refine sum_pair_eq _ _ hij (fun l hli hlj ↦ by simp [hli, hlj]) ?_
  have hU : S.left i a₁ a₂ = S.left j a₁ a₂ := congrFun (congrFun heq a₁) a₂
  simp only [↓reduceIte, hij, hij.symm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, hU]
  ring

/-- A right-shared flip preserves the realized tensor identically. -/
theorem tensor_flipRight (S : Scheme R n m p r) {i j : Fin r} (hij : i ≠ j)
    (heq : S.right i = S.right j) (c : R) :
    (S.flipRight i j c).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, flipRight_left, flipRight_right, flipRight_out]
  refine sum_pair_eq _ _ hij (fun l hli hlj ↦ by simp [hli, hlj]) ?_
  have hV : S.right i b₁ b₂ = S.right j b₁ b₂ := congrFun (congrFun heq b₁) b₂
  simp only [↓reduceIte, hij, hij.symm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, hV]
  ring

/-- An output-shared flip preserves the realized tensor identically. -/
theorem tensor_flipOut (S : Scheme R n m p r) {i j : Fin r} (hij : i ≠ j)
    (heq : S.out i = S.out j) (c : R) :
    (S.flipOut i j c).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, flipOut_left, flipOut_right, flipOut_out]
  refine sum_pair_eq _ _ hij (fun l hli hlj ↦ by simp [hli, hlj]) ?_
  have hW : S.out i c₁ c₂ = S.out j c₁ c₂ := congrFun (congrFun heq c₁) c₂
  simp only [↓reduceIte, hij, hij.symm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, hW]
  ring

/-- Left-shared flip preserves scheme validity. -/
theorem isValid_flipLeft {S : Scheme R n m p r} (h : S.IsValid) {i j : Fin r} (hij : i ≠ j)
    (heq : S.left i = S.left j) (c : R) : (S.flipLeft i j c).IsValid :=
  isValid_of_tensor_eq (tensor_flipLeft S hij heq c) h

/-- Right-shared flip preserves scheme validity. -/
theorem isValid_flipRight {S : Scheme R n m p r} (h : S.IsValid) {i j : Fin r} (hij : i ≠ j)
    (heq : S.right i = S.right j) (c : R) : (S.flipRight i j c).IsValid :=
  isValid_of_tensor_eq (tensor_flipRight S hij heq c) h

/-- Output-shared flip preserves scheme validity. -/
theorem isValid_flipOut {S : Scheme R n m p r} (h : S.IsValid) {i j : Fin r} (hij : i ≠ j)
    (heq : S.out i = S.out j) (c : R) : (S.flipOut i j c).IsValid :=
  isValid_of_tensor_eq (tensor_flipOut S hij heq c) h

/-- Negating the flip scalar inverts `flipLeft`. -/
theorem flipLeft_neg (S : Scheme R n m p r) {i j : Fin r} (hij : i ≠ j) (c : R) :
    (S.flipLeft i j c).flipLeft i j (-c) = S := by
  ext l a b
  · rfl
  · simp only [flipLeft_right]
    by_cases hli : l = i
    · subst hli
      simp [hij.symm, neg_smul]
    · simp [hli]
  · simp only [flipLeft_out]
    by_cases hlj : l = j
    · subst hlj
      simp [hij, neg_smul]
    · simp [hlj]

/-- Negating the flip scalar inverts `flipRight`. -/
theorem flipRight_neg (S : Scheme R n m p r) {i j : Fin r} (hij : i ≠ j) (c : R) :
    (S.flipRight i j c).flipRight i j (-c) = S := by
  ext l a b
  · simp only [flipRight_left]
    by_cases hli : l = i
    · subst hli
      simp [hij.symm, neg_smul]
    · simp [hli]
  · rfl
  · simp only [flipRight_out]
    by_cases hlj : l = j
    · subst hlj
      simp [hij, neg_smul]
    · simp [hlj]

/-- Negating the flip scalar inverts `flipOut`. -/
theorem flipOut_neg (S : Scheme R n m p r) {i j : Fin r} (hij : i ≠ j) (c : R) :
    (S.flipOut i j c).flipOut i j (-c) = S := by
  ext l a b
  · simp only [flipOut_left]
    by_cases hli : l = i
    · subst hli
      simp [hij.symm, neg_smul]
    · simp [hli]
  · simp only [flipOut_right]
    by_cases hlj : l = j
    · subst hlj
      simp [hij, neg_smul]
    · simp [hlj]
  · rfl

/-- A flip with scalar `0` leaves the scheme unchanged (`main.tex:393-394`). -/
@[simp]
theorem flipLeft_zero (S : Scheme R n m p r) (i j : Fin r) : S.flipLeft i j 0 = S := by
  ext l a b <;> simp only [flipLeft_left, flipLeft_right, flipLeft_out, zero_smul, add_zero,
    sub_zero] <;> split_ifs with h <;> simp [h]

/-- A right-shared flip with scalar `0` leaves the scheme unchanged. -/
@[simp]
theorem flipRight_zero (S : Scheme R n m p r) (i j : Fin r) : S.flipRight i j 0 = S := by
  ext l a b <;> simp only [flipRight_left, flipRight_right, flipRight_out, zero_smul, add_zero,
    sub_zero] <;> split_ifs with h <;> simp [h]

/-- An output-shared flip with scalar `0` leaves the scheme unchanged. -/
@[simp]
theorem flipOut_zero (S : Scheme R n m p r) (i j : Fin r) : S.flipOut i j 0 = S := by
  ext l a b <;> simp only [flipOut_left, flipOut_right, flipOut_out, zero_smul, add_zero,
    sub_zero] <;> split_ifs with h <;> simp [h]

end FlipMoves

section ReductionMoves

variable {R : Type*} [CommRing R] {n m p r : ℕ}

/-- Delete the `k`-th rank-1 term of a scheme, reducing rank from `r + 1` to `r`. -/
@[expose, simps]
def deleteTerm (S : Scheme R n m p (r + 1)) (k : Fin (r + 1)) : Scheme R n m p r where
  left l := S.left (k.succAbove l)
  right l := S.right (k.succAbove l)
  out l := S.out (k.succAbove l)

/-- Deleting a term with a zero factor preserves the realized tensor (`main.tex:91-92`). -/
theorem tensor_deleteTerm_of_zero (S : Scheme R n m p (r + 1)) (k : Fin (r + 1))
    (hz : S.left k = 0 ∨ S.right k = 0 ∨ S.out k = 0) :
    (S.deleteTerm k).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, deleteTerm_left, deleteTerm_right, deleteTerm_out]
  rw [Fin.sum_univ_succAbove _ k]
  have hterm : S.left k a₁ a₂ * S.right k b₁ b₂ * S.out k c₁ c₂ = 0 := by
    rcases hz with h | h | h <;> simp [h]
  rw [hterm, zero_add]

/-- Update the `i`-th output factor of a scheme. -/
@[expose, simps]
def setOut (S : Scheme R n m p r) (i : Fin r) (W : Matrix (Fin n) (Fin p) R) :
    Scheme R n m p r where
  left := S.left
  right := S.right
  out l := if l = i then W else S.out l

/-- Update the `i`-th right factor of a scheme. -/
@[expose, simps]
def setRight (S : Scheme R n m p r) (i : Fin r) (V : Matrix (Fin m) (Fin p) R) :
    Scheme R n m p r where
  left := S.left
  right l := if l = i then V else S.right l
  out := S.out

/-- Update the `i`-th left factor of a scheme. -/
@[expose, simps]
def setLeft (S : Scheme R n m p r) (i : Fin r) (U : Matrix (Fin n) (Fin m) R) :
    Scheme R n m p r where
  left l := if l = i then U else S.left l
  right := S.right
  out := S.out

/-- Merge term `j` into term `i` when both share `left` and `right`, adding their `out` factors
and deleting index `j` (`main.tex:91-92`). -/
@[expose]
def mergeOut (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) : Scheme R n m p r :=
  (S.setOut i (S.out i + S.out j)).deleteTerm j

/-- Structural equation for `mergeOut`. -/
theorem mergeOut_eq (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) :
    S.mergeOut i j = (S.setOut i (S.out i + S.out j)).deleteTerm j := by
  rfl

@[simp]
theorem mergeOut_left (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) (l : Fin r) :
    (S.mergeOut i j).left l = S.left (j.succAbove l) := by
  rfl

@[simp]
theorem mergeOut_right (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) (l : Fin r) :
    (S.mergeOut i j).right l = S.right (j.succAbove l) := by
  rfl

@[simp]
theorem mergeOut_out (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) (l : Fin r) :
    (S.mergeOut i j).out l =
      if j.succAbove l = i then S.out i + S.out j else S.out (j.succAbove l) := by
  rfl

/-- Merge term `j` into term `i` when both share `left` and `out`, adding their `right` factors
and deleting index `j`. -/
@[expose]
def mergeRight (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) : Scheme R n m p r :=
  (S.setRight i (S.right i + S.right j)).deleteTerm j

/-- Structural equation for `mergeRight`. -/
theorem mergeRight_eq (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) :
    S.mergeRight i j = (S.setRight i (S.right i + S.right j)).deleteTerm j := by
  rfl

@[simp]
theorem mergeRight_left (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) (l : Fin r) :
    (S.mergeRight i j).left l = S.left (j.succAbove l) := by
  rfl

@[simp]
theorem mergeRight_right (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) (l : Fin r) :
    (S.mergeRight i j).right l =
      if j.succAbove l = i then S.right i + S.right j else S.right (j.succAbove l) := by
  rfl

@[simp]
theorem mergeRight_out (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) (l : Fin r) :
    (S.mergeRight i j).out l = S.out (j.succAbove l) := by
  rfl

/-- Merge term `j` into term `i` when both share `right` and `out`, adding their `left` factors
and deleting index `j`. -/
@[expose]
def mergeLeft (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) : Scheme R n m p r :=
  (S.setLeft i (S.left i + S.left j)).deleteTerm j

/-- Structural equation for `mergeLeft`. -/
theorem mergeLeft_eq (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) :
    S.mergeLeft i j = (S.setLeft i (S.left i + S.left j)).deleteTerm j := by
  rfl

@[simp]
theorem mergeLeft_left (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) (l : Fin r) :
    (S.mergeLeft i j).left l =
      if j.succAbove l = i then S.left i + S.left j else S.left (j.succAbove l) := by
  rfl

@[simp]
theorem mergeLeft_right (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) (l : Fin r) :
    (S.mergeLeft i j).right l = S.right (j.succAbove l) := by
  rfl

@[simp]
theorem mergeLeft_out (S : Scheme R n m p (r + 1)) (i j : Fin (r + 1)) (l : Fin r) :
    (S.mergeLeft i j).out l = S.out (j.succAbove l) := by
  rfl

private lemma sum_merge_aux {α : Type*} [AddCommGroup α] {r : ℕ}
    (f g : Fin (r + 1) → α) {i j : Fin (r + 1)} (hij : i ≠ j)
    (hother : ∀ l, l ≠ i → l ≠ j → f l = g l)
    (hmerge : f i = g i + g j) :
    ∑ l : Fin r, f (j.succAbove l) = ∑ l : Fin (r + 1), g l := by
  rw [Fin.sum_univ_succAbove g j]
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
  have h1 := Finset.add_sum_erase Finset.univ (fun l : Fin r ↦ f (j.succAbove l))
    (Finset.mem_univ i')
  have h2 := Finset.add_sum_erase Finset.univ (fun l : Fin r ↦ g (j.succAbove l))
    (Finset.mem_univ i')
  have hrest :
      ∑ x ∈ Finset.univ.erase i', f (j.succAbove x) =
      ∑ x ∈ Finset.univ.erase i', g (j.succAbove x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxi : j.succAbove x ≠ i := by
      rw [← hi']
      exact (Fin.succAbove_right_injective).ne (Finset.mem_erase.mp hx).1
    exact hother (j.succAbove x) hxi (Fin.succAbove_ne j x)
  rw [← h1, ← h2, hi', hmerge, hrest]
  abel

/-- Merging two terms with equal `left` and `right` preserves the realized tensor. -/
theorem tensor_mergeOut (S : Scheme R n m p (r + 1)) {i j : Fin (r + 1)} (hij : i ≠ j)
    (hU : S.left i = S.left j) (hV : S.right i = S.right j) :
    (S.mergeOut i j).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, mergeOut, deleteTerm_left, deleteTerm_right, deleteTerm_out,
    setOut_left, setOut_right, setOut_out]
  refine sum_merge_aux
    (fun l ↦
      S.left l a₁ a₂ * S.right l b₁ b₂ * (if l = i then S.out i + S.out j else S.out l) c₁ c₂)
    (fun l ↦ S.left l a₁ a₂ * S.right l b₁ b₂ * S.out l c₁ c₂)
    hij (fun l hli _ ↦ by simp [hli]) ?_
  have hU' : S.left i a₁ a₂ = S.left j a₁ a₂ := congrFun (congrFun hU a₁) a₂
  have hV' : S.right i b₁ b₂ = S.right j b₁ b₂ := congrFun (congrFun hV b₁) b₂
  simp only [↓reduceIte, Matrix.add_apply, hU', hV']
  ring

/-- Merging two terms with equal `left` and `out` preserves the realized tensor. -/
theorem tensor_mergeRight (S : Scheme R n m p (r + 1)) {i j : Fin (r + 1)} (hij : i ≠ j)
    (hU : S.left i = S.left j) (hW : S.out i = S.out j) :
    (S.mergeRight i j).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, mergeRight, deleteTerm_left, deleteTerm_right, deleteTerm_out,
    setRight_left, setRight_right, setRight_out]
  refine sum_merge_aux
    (fun l ↦ S.left l a₁ a₂ * (if l = i then S.right i + S.right j else S.right l) b₁ b₂ *
      S.out l c₁ c₂)
    (fun l ↦ S.left l a₁ a₂ * S.right l b₁ b₂ * S.out l c₁ c₂)
    hij (fun l hli _ ↦ by simp [hli]) ?_
  have hU' : S.left i a₁ a₂ = S.left j a₁ a₂ := congrFun (congrFun hU a₁) a₂
  have hW' : S.out i c₁ c₂ = S.out j c₁ c₂ := congrFun (congrFun hW c₁) c₂
  simp only [↓reduceIte, Matrix.add_apply, hU', hW']
  ring

/-- Merging two terms with equal `right` and `out` preserves the realized tensor. -/
theorem tensor_mergeLeft (S : Scheme R n m p (r + 1)) {i j : Fin (r + 1)} (hij : i ≠ j)
    (hV : S.right i = S.right j) (hW : S.out i = S.out j) :
    (S.mergeLeft i j).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, mergeLeft, deleteTerm_left, deleteTerm_right, deleteTerm_out,
    setLeft_left, setLeft_right, setLeft_out]
  refine sum_merge_aux
    (fun l ↦ (if l = i then S.left i + S.left j else S.left l) a₁ a₂ * S.right l b₁ b₂ *
      S.out l c₁ c₂)
    (fun l ↦ S.left l a₁ a₂ * S.right l b₁ b₂ * S.out l c₁ c₂)
    hij (fun l hli _ ↦ by simp [hli]) ?_
  have hV' : S.right i b₁ b₂ = S.right j b₁ b₂ := congrFun (congrFun hV b₁) b₂
  have hW' : S.out i c₁ c₂ = S.out j c₁ c₂ := congrFun (congrFun hW c₁) c₂
  simp only [↓reduceIte, Matrix.add_apply, hV', hW']
  ring

end ReductionMoves

section PlusMoves

variable {R : Type*} [CommRing R] {n m p r : ℕ}

/-- Append a rank-1 term `(U, V, W)` at index `Fin.last r`, increasing rank from `r` to `r + 1`. -/
@[expose, simps]
def appendTerm (S : Scheme R n m p r) (U : Matrix (Fin n) (Fin m) R)
    (V : Matrix (Fin m) (Fin p) R) (W : Matrix (Fin n) (Fin p) R) : Scheme R n m p (r + 1) where
  left := Fin.snoc S.left U
  right := Fin.snoc S.right V
  out := Fin.snoc S.out W

/-- Appending a term with at least one zero factor preserves the realized tensor. -/
theorem tensor_appendTerm_of_zero (S : Scheme R n m p r) (U : Matrix (Fin n) (Fin m) R)
    (V : Matrix (Fin m) (Fin p) R) (W : Matrix (Fin n) (Fin p) R)
    (hz : U = 0 ∨ V = 0 ∨ W = 0) :
    (S.appendTerm U V W).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, appendTerm_left, appendTerm_right, appendTerm_out]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hterm : U a₁ a₂ * V b₁ b₂ * W c₁ c₂ = 0 := by
    rcases hz with h | h | h <;> simp [h]
  rw [hterm, add_zero]

/-- Split the `i`-th left factor as `(S.left i - X) + X`, appending `(X, S.right i, S.out i)`. -/
@[expose]
def splitLeft (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin m) R) :
    Scheme R n m p (r + 1) :=
  (S.setLeft i (S.left i - X)).appendTerm X (S.right i) (S.out i)

/-- Structural equation for `splitLeft`. -/
theorem splitLeft_eq (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin m) R) :
    S.splitLeft i X = (S.setLeft i (S.left i - X)).appendTerm X (S.right i) (S.out i) := by
  rfl

@[simp]
theorem splitLeft_left (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin m) R) :
    (S.splitLeft i X).left = Fin.snoc (fun l ↦ if l = i then S.left i - X else S.left l) X := by
  rfl

@[simp]
theorem splitLeft_right (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin m) R) :
    (S.splitLeft i X).right = Fin.snoc S.right (S.right i) := by
  rfl

@[simp]
theorem splitLeft_out (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin m) R) :
    (S.splitLeft i X).out = Fin.snoc S.out (S.out i) := by
  rfl

/-- Split the `i`-th right factor as `(S.right i - X) + X`, appending `(S.left i, X, S.out i)`. -/
@[expose]
def splitRight (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin m) (Fin p) R) :
    Scheme R n m p (r + 1) :=
  (S.setRight i (S.right i - X)).appendTerm (S.left i) X (S.out i)

/-- Structural equation for `splitRight`. -/
theorem splitRight_eq (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin m) (Fin p) R) :
    S.splitRight i X = (S.setRight i (S.right i - X)).appendTerm (S.left i) X (S.out i) := by
  rfl

@[simp]
theorem splitRight_left (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin m) (Fin p) R) :
    (S.splitRight i X).left = Fin.snoc S.left (S.left i) := by
  rfl

@[simp]
theorem splitRight_right (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin m) (Fin p) R) :
    (S.splitRight i X).right =
      Fin.snoc (fun l ↦ if l = i then S.right i - X else S.right l) X := by
  rfl

@[simp]
theorem splitRight_out (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin m) (Fin p) R) :
    (S.splitRight i X).out = Fin.snoc S.out (S.out i) := by
  rfl

/-- Split the `i`-th output factor as `(S.out i - X) + X`, appending `(S.left i, S.right i, X)`. -/
@[expose]
def splitOut (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin p) R) :
    Scheme R n m p (r + 1) :=
  (S.setOut i (S.out i - X)).appendTerm (S.left i) (S.right i) X

/-- Structural equation for `splitOut`. -/
theorem splitOut_eq (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin p) R) :
    S.splitOut i X = (S.setOut i (S.out i - X)).appendTerm (S.left i) (S.right i) X := by
  rfl

@[simp]
theorem splitOut_left (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin p) R) :
    (S.splitOut i X).left = Fin.snoc S.left (S.left i) := by
  rfl

@[simp]
theorem splitOut_right (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin p) R) :
    (S.splitOut i X).right = Fin.snoc S.right (S.right i) := by
  rfl

@[simp]
theorem splitOut_out (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin p) R) :
    (S.splitOut i X).out = Fin.snoc (fun l ↦ if l = i then S.out i - X else S.out l) X := by
  rfl

private lemma sum_split_aux {α : Type*} [AddCommGroup α] {r : ℕ}
    (f g : Fin r → α) (t : α) (i : Fin r)
    (hother : ∀ l, l ≠ i → f l = g l)
    (hsplit : f i + t = g i) :
    (∑ l : Fin r, f l) + t = ∑ l : Fin r, g l := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  have hrest : ∑ x ∈ Finset.univ.erase i, f x = ∑ x ∈ Finset.univ.erase i, g x :=
    Finset.sum_congr rfl fun x hx ↦ hother x (Finset.mem_erase.mp hx).1
  rw [← h1, ← h2, hrest]
  calc (f i + ∑ x ∈ Finset.univ.erase i, g x) + t
      = (f i + t) + ∑ x ∈ Finset.univ.erase i, g x := by abel
    _ = g i + ∑ x ∈ Finset.univ.erase i, g x := by rw [hsplit]

/-- Splitting a left factor preserves the realized tensor. -/
theorem tensor_splitLeft (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin m) R) :
    (S.splitLeft i X).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, splitLeft, appendTerm_left, appendTerm_right, appendTerm_out]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, setLeft_left, setLeft_right, setLeft_out]
  refine sum_split_aux _ _ _ i (fun l hli ↦ by simp [hli]) ?_
  simp only [↓reduceIte, Matrix.sub_apply]
  ring

/-- Splitting a right factor preserves the realized tensor. -/
theorem tensor_splitRight (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin m) (Fin p) R) :
    (S.splitRight i X).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, splitRight, appendTerm_left, appendTerm_right, appendTerm_out]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, setRight_left, setRight_right, setRight_out]
  refine sum_split_aux _ _ _ i (fun l hli ↦ by simp [hli]) ?_
  simp only [↓reduceIte, Matrix.sub_apply]
  ring

/-- Splitting an output factor preserves the realized tensor. -/
theorem tensor_splitOut (S : Scheme R n m p r) (i : Fin r) (X : Matrix (Fin n) (Fin p) R) :
    (S.splitOut i X).tensor = S.tensor := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [tensor_apply, splitOut, appendTerm_left, appendTerm_right, appendTerm_out]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, setOut_left, setOut_right, setOut_out]
  refine sum_split_aux _ _ _ i (fun l hli ↦ by simp [hli]) ?_
  simp only [↓reduceIte, Matrix.sub_apply]
  ring

/-- Arai et al.'s (2024) plus transformation (`main.tex:93-94`) on distinct terms `i ≠ j`,
rewriting `Uᵢ ⊗ Vᵢ ⊗ Wᵢ + Uⱼ ⊗ Vⱼ ⊗ Wⱼ` as
`Uᵢ ⊗ Vᵢ ⊗ (Wᵢ - Wⱼ) + (Uᵢ + Uⱼ) ⊗ Vⱼ ⊗ Wⱼ + Uᵢ ⊗ (Vᵢ - Vⱼ) ⊗ Wⱼ`. -/
@[expose]
def plusArai (S : Scheme R n m p r) (i j : Fin r) : Scheme R n m p (r + 1) :=
  ((S.splitOut i (S.out j)).flipOut j.castSucc (Fin.last r) 1)

/-- Structural equation for `plusArai`. -/
theorem plusArai_eq (S : Scheme R n m p r) (i j : Fin r) :
    S.plusArai i j = (S.splitOut i (S.out j)).flipOut j.castSucc (Fin.last r) 1 := by
  rfl

/-- Arai et al.'s plus transformation preserves the realized tensor identically over every
commutative ring `R` (`main.tex:93-94`). -/
theorem tensor_plusArai (S : Scheme R n m p r) {i j : Fin r} (hij : i ≠ j) :
    (S.plusArai i j).tensor = S.tensor := by
  unfold plusArai
  have hne : j.castSucc ≠ Fin.last r := Fin.castSucc_ne_last j
  have heq :
      (S.splitOut i (S.out j)).out j.castSucc = (S.splitOut i (S.out j)).out (Fin.last r) := by
    simp only [splitOut, appendTerm_out, Fin.snoc_castSucc, Fin.snoc_last, setOut_out]
    simp [hij.symm]
  rw [tensor_flipOut _ hne heq 1, tensor_splitOut]

/-- Elementary single-entry matrix `E_{a, b}` with `1` at `(a, b)` and `0` elsewhere. -/
@[expose]
def elemMat {p q : ℕ} (a : Fin p) (b : Fin q) : Matrix (Fin p) (Fin q) R :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else 0

@[simp]
theorem elemMat_apply {p q : ℕ} (a i : Fin p) (b j : Fin q) :
    elemMat (R := R) a b i j = if i = a ∧ j = b then 1 else 0 := by
  rfl

end PlusMoves

end Scheme

section FlipGraphDefs

variable {R : Type*} [CommRing R] {n m p : ℕ}

/-- Single flip edge between two exact schemes of the same format `(n, m, p)` (`main.tex:89-90`). -/
inductive FlipStep : ExactScheme R n m p → ExactScheme R n m p → Prop where
  /-- Flip along a shared left factor. -/
  | left {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid) {i j : Fin r} (hij : i ≠ j)
      (heq : S.left i = S.left j) (c : R) :
      FlipStep ⟨r, S, hS⟩ ⟨r, S.flipLeft i j c, S.isValid_flipLeft hS hij heq c⟩
  /-- Flip along a shared right factor. -/
  | right {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid) {i j : Fin r} (hij : i ≠ j)
      (heq : S.right i = S.right j) (c : R) :
      FlipStep ⟨r, S, hS⟩ ⟨r, S.flipRight i j c, S.isValid_flipRight hS hij heq c⟩
  /-- Flip along a shared output factor. -/
  | out {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid) {i j : Fin r} (hij : i ≠ j)
      (heq : S.out i = S.out j) (c : R) :
      FlipStep ⟨r, S, hS⟩ ⟨r, S.flipOut i j c, S.isValid_flipOut hS hij heq c⟩

/-- Single reduction edge decreasing rank by `1` (`main.tex:91-92`). -/
inductive ReductionStep : ExactScheme R n m p → ExactScheme R n m p → Prop where
  /-- Delete a term having a zero factor. -/
  | zero {r : ℕ} (S : Scheme R n m p (r + 1)) (hS : S.IsValid) (k : Fin (r + 1))
      (hz : S.left k = 0 ∨ S.right k = 0 ∨ S.out k = 0) :
      ReductionStep ⟨r + 1, S, hS⟩
        ⟨r, S.deleteTerm k, Scheme.isValid_of_tensor_eq (S.tensor_deleteTerm_of_zero k hz) hS⟩
  /-- Merge two terms sharing left and right factors. -/
  | mergeOut {r : ℕ} (S : Scheme R n m p (r + 1)) (hS : S.IsValid) {i j : Fin (r + 1)}
      (hij : i ≠ j) (hU : S.left i = S.left j) (hV : S.right i = S.right j) :
      ReductionStep ⟨r + 1, S, hS⟩
        ⟨r, S.mergeOut i j, Scheme.isValid_of_tensor_eq (S.tensor_mergeOut hij hU hV) hS⟩
  /-- Merge two terms sharing left and output factors. -/
  | mergeRight {r : ℕ} (S : Scheme R n m p (r + 1)) (hS : S.IsValid) {i j : Fin (r + 1)}
      (hij : i ≠ j) (hU : S.left i = S.left j) (hW : S.out i = S.out j) :
      ReductionStep ⟨r + 1, S, hS⟩
        ⟨r, S.mergeRight i j, Scheme.isValid_of_tensor_eq (S.tensor_mergeRight hij hU hW) hS⟩
  /-- Merge two terms sharing right and output factors. -/
  | mergeLeft {r : ℕ} (S : Scheme R n m p (r + 1)) (hS : S.IsValid) {i j : Fin (r + 1)}
      (hij : i ≠ j) (hV : S.right i = S.right j) (hW : S.out i = S.out j) :
      ReductionStep ⟨r + 1, S, hS⟩
        ⟨r, S.mergeLeft i j, Scheme.isValid_of_tensor_eq (S.tensor_mergeLeft hij hV hW) hS⟩

/-- Single plus edge increasing rank by `1` (`main.tex:93-94`). -/
inductive PlusStep : ExactScheme R n m p → ExactScheme R n m p → Prop where
  /-- Append a term with a zero factor. -/
  | zero {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid)
      (U : Matrix (Fin n) (Fin m) R) (V : Matrix (Fin m) (Fin p) R)
      (W : Matrix (Fin n) (Fin p) R) (hz : U = 0 ∨ V = 0 ∨ W = 0) :
      PlusStep ⟨r, S, hS⟩
        ⟨r + 1, S.appendTerm U V W,
          Scheme.isValid_of_tensor_eq (S.tensor_appendTerm_of_zero U V W hz) hS⟩
  /-- Split a left factor into two summands. -/
  | splitLeft {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid) (i : Fin r)
      (X : Matrix (Fin n) (Fin m) R) :
      PlusStep ⟨r, S, hS⟩
        ⟨r + 1, S.splitLeft i X, Scheme.isValid_of_tensor_eq (S.tensor_splitLeft i X) hS⟩
  /-- Split a right factor into two summands. -/
  | splitRight {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid) (i : Fin r)
      (X : Matrix (Fin m) (Fin p) R) :
      PlusStep ⟨r, S, hS⟩
        ⟨r + 1, S.splitRight i X, Scheme.isValid_of_tensor_eq (S.tensor_splitRight i X) hS⟩
  /-- Split an output factor into two summands. -/
  | splitOut {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid) (i : Fin r)
      (X : Matrix (Fin n) (Fin p) R) :
      PlusStep ⟨r, S, hS⟩
        ⟨r + 1, S.splitOut i X, Scheme.isValid_of_tensor_eq (S.tensor_splitOut i X) hS⟩
  /-- Arai et al.'s three-term plus transformation (`main.tex:93-94`). -/
  | arai {r : ℕ} (S : Scheme R n m p r) (hS : S.IsValid) {i j : Fin r} (hij : i ≠ j) :
      PlusStep ⟨r, S, hS⟩
        ⟨r + 1, S.plusArai i j, Scheme.isValid_of_tensor_eq (S.tensor_plusArai hij) hS⟩

/-- Every flip edge preserves rank (`main.tex:89-90`). -/
theorem FlipStep.rank_eq {E₁ E₂ : ExactScheme R n m p} (h : FlipStep E₁ E₂) :
    E₂.rank = E₁.rank := by
  cases h <;> rfl

/-- Every flip edge is reversible (`FlipStep` is symmetric). -/
theorem FlipStep.symm {E₁ E₂ : ExactScheme R n m p} (h : FlipStep E₁ E₂) :
    FlipStep E₂ E₁ := by
  cases h with
  | left S hS hij heq c =>
    have hinv := FlipStep.left (S.flipLeft _ _ c) (S.isValid_flipLeft hS hij heq c) hij heq (-c)
    simpa [Scheme.flipLeft_neg S hij c] using hinv
  | right S hS hij heq c =>
    have hinv := FlipStep.right (S.flipRight _ _ c) (S.isValid_flipRight hS hij heq c) hij heq (-c)
    simpa [Scheme.flipRight_neg S hij c] using hinv
  | out S hS hij heq c =>
    have hinv := FlipStep.out (S.flipOut _ _ c) (S.isValid_flipOut hS hij heq c) hij heq (-c)
    simpa [Scheme.flipOut_neg S hij c] using hinv

/-- Every reduction edge decreases rank by `1` (`main.tex:91-92`). -/
theorem ReductionStep.rank_eq {E₁ E₂ : ExactScheme R n m p} (h : ReductionStep E₁ E₂) :
    E₁.rank = E₂.rank + 1 := by
  cases h <;> rfl

/-- Every plus edge increases rank by `1` (`main.tex:93-94`). -/
theorem PlusStep.rank_eq {E₁ E₂ : ExactScheme R n m p} (h : PlusStep E₁ E₂) :
    E₂.rank = E₁.rank + 1 := by
  cases h <;> rfl

/-- An edge of the fixed-format flip graph (`main.tex:84-94`): flip, reduction, or plus. -/
inductive FlipEdge : ExactScheme R n m p → ExactScheme R n m p → Prop where
  /-- A rank-preserving flip edge. -/
  | flip {E₁ E₂ : ExactScheme R n m p} : FlipStep E₁ E₂ → FlipEdge E₁ E₂
  /-- A rank-decreasing reduction edge. -/
  | reduction {E₁ E₂ : ExactScheme R n m p} : ReductionStep E₁ E₂ → FlipEdge E₁ E₂
  /-- A rank-increasing plus edge. -/
  | plus {E₁ E₂ : ExactScheme R n m p} : PlusStep E₁ E₂ → FlipEdge E₁ E₂

/-- Reachability in the fixed-format flip graph. -/
def FlipReachable (E₁ E₂ : ExactScheme R n m p) : Prop :=
  Relation.ReflTransGen FlipEdge E₁ E₂

/-- Reachability in the fixed-format flip graph is reflexive. -/
theorem FlipReachable.refl (E : ExactScheme R n m p) : FlipReachable E E :=
  Relation.ReflTransGen.refl

/-- A single flip-graph edge implies reachability. -/
theorem FlipReachable.single {E₁ E₂ : ExactScheme R n m p} (h : FlipEdge E₁ E₂) :
    FlipReachable E₁ E₂ :=
  Relation.ReflTransGen.single h

/-- Prepending a flip-graph edge preserves reachability. -/
theorem FlipReachable.head {E₁ E₂ E₃ : ExactScheme R n m p}
    (h₁ : FlipEdge E₁ E₂) (h₂ : FlipReachable E₂ E₃) : FlipReachable E₁ E₃ :=
  Relation.ReflTransGen.head h₁ h₂

/-- Appending a flip-graph edge preserves reachability. -/
theorem FlipReachable.tail {E₁ E₂ E₃ : ExactScheme R n m p}
    (h₁ : FlipReachable E₁ E₂) (h₂ : FlipEdge E₂ E₃) : FlipReachable E₁ E₃ :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Reachability in the fixed-format flip graph is transitive. -/
theorem FlipReachable.trans {E₁ E₂ E₃ : ExactScheme R n m p}
    (h₁ : FlipReachable E₁ E₂) (h₂ : FlipReachable E₂ E₃) : FlipReachable E₁ E₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Induction principle for reachability in the fixed-format flip graph. -/
theorem FlipReachable.ind {E₁ : ExactScheme R n m p} {P : ExactScheme R n m p → Prop}
    (hrefl : P E₁)
    (htail : ∀ {E₂ E₃ : ExactScheme R n m p}, FlipReachable E₁ E₂ → FlipEdge E₂ E₃ → P E₂ → P E₃)
    {E₂ : ExactScheme R n m p} (h : FlipReachable E₁ E₂) : P E₂ :=
  Relation.ReflTransGen.rec hrefl (fun h12 h23 ih ↦ htail h12 h23 ih) h

/-- If every single flip-graph edge can be reversed by a flip-graph path, then reachability is
symmetric. -/
theorem FlipReachable.symm_of_edge
    (hrev : ∀ A B : ExactScheme R n m p, FlipEdge A B → FlipReachable B A)
    {E₁ E₂ : ExactScheme R n m p} (h : FlipReachable E₁ E₂) : FlipReachable E₂ E₁ := by
  induction h with
  | refl => exact FlipReachable.refl _
  | tail _ hstep ih => exact (hrev _ _ hstep).trans ih

/-- Over `ZMod 2`, there is only one nonzero scalar `1` for flips (`main.tex:391-394`). -/
theorem flip_scalar_unique_zmod2 (c : ZMod 2) (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

/-- Explicit walks in the flip graph carrying the kind of each edge (`flip`, `reduction`, `plus`)
so that edge counts and net rank changes can be tracked (`main.tex:175-182`). -/
inductive FlipWalk : ExactScheme R n m p → ExactScheme R n m p → Type _ where
  /-- Empty walk of length `0`. -/
  | nil (E : ExactScheme R n m p) : FlipWalk E E
  /-- Prepend a flip edge. -/
  | consFlip {E₁ E₂ E₃ : ExactScheme R n m p} : FlipStep E₁ E₂ → FlipWalk E₂ E₃ → FlipWalk E₁ E₃
  /-- Prepend a reduction edge. -/
  | consRed {E₁ E₂ E₃ : ExactScheme R n m p} :
      ReductionStep E₁ E₂ → FlipWalk E₂ E₃ → FlipWalk E₁ E₃
  /-- Prepend a plus edge. -/
  | consPlus {E₁ E₂ E₃ : ExactScheme R n m p} : PlusStep E₁ E₂ → FlipWalk E₂ E₃ → FlipWalk E₁ E₃

namespace FlipWalk

/-- Total number of edges in a walk. -/
@[expose]
def length {E₁ E₂ : ExactScheme R n m p} : FlipWalk E₁ E₂ → ℕ
  | .nil _ => 0
  | .consFlip _ w => w.length + 1
  | .consRed _ w => w.length + 1
  | .consPlus _ w => w.length + 1

/-- Number of flip edges in a walk. -/
@[expose]
def numFlips {E₁ E₂ : ExactScheme R n m p} : FlipWalk E₁ E₂ → ℕ
  | .nil _ => 0
  | .consFlip _ w => w.numFlips + 1
  | .consRed _ w => w.numFlips
  | .consPlus _ w => w.numFlips

/-- Number of reduction edges in a walk. -/
@[expose]
def numReductions {E₁ E₂ : ExactScheme R n m p} : FlipWalk E₁ E₂ → ℕ
  | .nil _ => 0
  | .consFlip _ w => w.numReductions
  | .consRed _ w => w.numReductions + 1
  | .consPlus _ w => w.numReductions

/-- Number of plus edges in a walk. -/
@[expose]
def numPlus {E₁ E₂ : ExactScheme R n m p} : FlipWalk E₁ E₂ → ℕ
  | .nil _ => 0
  | .consFlip _ w => w.numPlus
  | .consRed _ w => w.numPlus
  | .consPlus _ w => w.numPlus + 1

@[simp]
theorem length_nil (E : ExactScheme R n m p) : (FlipWalk.nil E).length = 0 := by rfl

@[simp]
theorem length_consFlip {E₁ E₂ E₃ : ExactScheme R n m p} (h : FlipStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consFlip h w).length = w.length + 1 := by rfl

@[simp]
theorem length_consRed {E₁ E₂ E₃ : ExactScheme R n m p} (h : ReductionStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consRed h w).length = w.length + 1 := by rfl

@[simp]
theorem length_consPlus {E₁ E₂ E₃ : ExactScheme R n m p} (h : PlusStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consPlus h w).length = w.length + 1 := by rfl

@[simp]
theorem numFlips_nil (E : ExactScheme R n m p) : (FlipWalk.nil E).numFlips = 0 := by rfl

@[simp]
theorem numFlips_consFlip {E₁ E₂ E₃ : ExactScheme R n m p} (h : FlipStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consFlip h w).numFlips = w.numFlips + 1 := by rfl

@[simp]
theorem numFlips_consRed {E₁ E₂ E₃ : ExactScheme R n m p} (h : ReductionStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consRed h w).numFlips = w.numFlips := by rfl

@[simp]
theorem numFlips_consPlus {E₁ E₂ E₃ : ExactScheme R n m p} (h : PlusStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consPlus h w).numFlips = w.numFlips := by rfl

@[simp]
theorem numReductions_nil (E : ExactScheme R n m p) : (FlipWalk.nil E).numReductions = 0 := by rfl

@[simp]
theorem numReductions_consFlip {E₁ E₂ E₃ : ExactScheme R n m p} (h : FlipStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consFlip h w).numReductions = w.numReductions := by rfl

@[simp]
theorem numReductions_consRed {E₁ E₂ E₃ : ExactScheme R n m p} (h : ReductionStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consRed h w).numReductions = w.numReductions + 1 := by rfl

@[simp]
theorem numReductions_consPlus {E₁ E₂ E₃ : ExactScheme R n m p} (h : PlusStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consPlus h w).numReductions = w.numReductions := by rfl

@[simp]
theorem numPlus_nil (E : ExactScheme R n m p) : (FlipWalk.nil E).numPlus = 0 := by rfl

@[simp]
theorem numPlus_consFlip {E₁ E₂ E₃ : ExactScheme R n m p} (h : FlipStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consFlip h w).numPlus = w.numPlus := by rfl

@[simp]
theorem numPlus_consRed {E₁ E₂ E₃ : ExactScheme R n m p} (h : ReductionStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consRed h w).numPlus = w.numPlus := by rfl

@[simp]
theorem numPlus_consPlus {E₁ E₂ E₃ : ExactScheme R n m p} (h : PlusStep E₁ E₂)
    (w : FlipWalk E₂ E₃) : (FlipWalk.consPlus h w).numPlus = w.numPlus + 1 := by rfl

/-- The edge counts sum to the total walk length. -/
theorem length_eq_sum {E₁ E₂ : ExactScheme R n m p} (w : FlipWalk E₁ E₂) :
    w.length = w.numFlips + w.numReductions + w.numPlus := by
  induction w with
  | nil _ => rfl
  | consFlip _ _ ih => simp only [length, numFlips, numReductions, numPlus] at ih ⊢; omega
  | consRed _ _ ih => simp only [length, numFlips, numReductions, numPlus] at ih ⊢; omega
  | consPlus _ _ ih => simp only [length, numFlips, numReductions, numPlus] at ih ⊢; omega

/-- Rank balance equation along any flip-graph walk (`main.tex:180-182`):
`E₂.rank + numReductions = E₁.rank + numPlus`. -/
theorem rank_balance {E₁ E₂ : ExactScheme R n m p} (w : FlipWalk E₁ E₂) :
    E₂.rank + w.numReductions = E₁.rank + w.numPlus := by
  induction w with
  | nil _ => rfl
  | consFlip h _ ih =>
    have hr := h.rank_eq
    simp only [numReductions, numPlus] at ih ⊢
    omega
  | consRed h _ ih =>
    have hr := h.rank_eq
    simp only [numReductions, numPlus] at ih ⊢
    omega
  | consPlus h _ ih =>
    have hr := h.rank_eq
    simp only [numReductions, numPlus] at ih ⊢
    omega

/-- A flip-graph walk reaches a strictly lower rank if and only if the number of reduction steps
exceeds the number of plus steps (`main.tex:180-182`). -/
theorem rank_lt_iff {E₁ E₂ : ExactScheme R n m p} (w : FlipWalk E₁ E₂) :
    E₂.rank < E₁.rank ↔ w.numPlus < w.numReductions := by
  have hb := w.rank_balance
  omega

/-- Every explicit walk witnesses `FlipReachable`. -/
theorem toReachable {E₁ E₂ : ExactScheme R n m p} (w : FlipWalk E₁ E₂) :
    FlipReachable E₁ E₂ := by
  induction w with
  | nil _ => exact FlipReachable.refl _
  | consFlip h _ ih => exact FlipReachable.head (FlipEdge.flip h) ih
  | consRed h _ ih => exact FlipReachable.head (FlipEdge.reduction h) ih
  | consPlus h _ ih => exact FlipReachable.head (FlipEdge.plus h) ih

end FlipWalk

end FlipGraphDefs

end Papers.arxiv_2510_19787
