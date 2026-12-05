module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Words, Adjacency Statistics, and Generating Functions

This module defines $k$-ary words, adjacency difference statistics, polynomial distributions, and
ordinary generating functions from `main.tex` (`arXiv:2504.03013`),
together with Lemma 2.1, the Remark at the end of Section 2, Lemma 2.2, and the Section 5
recurrences for absolute adjacency differences.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped PowerSeries

/-! ## Words and adjacency statistics -/

/-- A $k$-ary word of length $n$, represented as a function `Fin n → Fin k`. -/
abbrev Word (k n : ℕ) : Type := Fin n → Fin k

/-- Number of indices $i$ with $w_{i+1} = w_i + s$ in a word $w$. -/
def ascDiffCount (s : ℕ) {k n : ℕ} (w : Word k n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - 1) ↦
    (w ⟨i.1 + 1, by omega⟩ : ℕ) = (w ⟨i.1, by omega⟩ : ℕ) + s)).card

theorem ascDiffCount_def (s : ℕ) {k n : ℕ} (w : Word k n) :
    ascDiffCount s w =
      (Finset.univ.filter (fun i : Fin (n - 1) ↦
        (w ⟨i.1 + 1, by omega⟩ : ℕ) = (w ⟨i.1, by omega⟩ : ℕ) + s)).card :=
  (rfl)

@[simp]
theorem ascDiffCount_zero (s : ℕ) {k : ℕ} (w : Word k 0) : ascDiffCount s w = 0 := by
  simp [ascDiffCount]

@[simp]
theorem ascDiffCount_one (s : ℕ) {k : ℕ} (w : Word k 1) : ascDiffCount s w = 0 := by
  simp [ascDiffCount]

theorem ascDiffCount_eq_zero_of_le {s k n : ℕ} (hk : k ≤ s) (w : Word k n) :
    ascDiffCount s w = 0 := by
  rw [ascDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have h1 : (w ⟨i.1 + 1, by omega⟩ : ℕ) < k := (w _).isLt
  omega

/-- Number of indices $i$ with $|w_{i+1} - w_i| = s$ in a word $w$. -/
def absDiffCount (s : ℕ) {k n : ℕ} (w : Word k n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - 1) ↦
    Int.natAbs (((w ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
      ((w ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s)).card

theorem absDiffCount_def (s : ℕ) {k n : ℕ} (w : Word k n) :
    absDiffCount s w =
      (Finset.univ.filter (fun i : Fin (n - 1) ↦
        Int.natAbs (((w ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
          ((w ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s)).card :=
  (rfl)

@[simp]
theorem absDiffCount_zero (s : ℕ) {k : ℕ} (w : Word k 0) : absDiffCount s w = 0 := by
  simp [absDiffCount]

@[simp]
theorem absDiffCount_one (s : ℕ) {k : ℕ} (w : Word k 1) : absDiffCount s w = 0 := by
  simp [absDiffCount]

/-- Number of indices $i$ with $w_{i+r} = w_i + s$ in a word $w$. -/
def stepAscDiffCount (r s : ℕ) {k n : ℕ} (w : Word k n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - r) ↦
    (w ⟨i.1 + r, by omega⟩ : ℕ) = (w ⟨i.1, by omega⟩ : ℕ) + s)).card

theorem stepAscDiffCount_def (r s : ℕ) {k n : ℕ} (w : Word k n) :
    stepAscDiffCount r s w =
      (Finset.univ.filter (fun i : Fin (n - r) ↦
        (w ⟨i.1 + r, by omega⟩ : ℕ) = (w ⟨i.1, by omega⟩ : ℕ) + s)).card :=
  (rfl)

@[simp]
theorem stepAscDiffCount_one (s : ℕ) {k n : ℕ} (w : Word k n) :
    stepAscDiffCount 1 s w = ascDiffCount s w :=
  (rfl)

theorem stepAscDiffCount_of_le {r s k n : ℕ} (h : n ≤ r) (w : Word k n) :
    stepAscDiffCount r s w = 0 := by
  rw [stepAscDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact absurd i.isLt (by omega)

/-- Number of indices $i$ with $|w_{i+r} - w_i| = s$ in a word $w$. -/
def stepAbsDiffCount (r s : ℕ) {k n : ℕ} (w : Word k n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - r) ↦
    Int.natAbs (((w ⟨i.1 + r, by omega⟩ : ℕ) : ℤ) -
      ((w ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s)).card

theorem stepAbsDiffCount_def (r s : ℕ) {k n : ℕ} (w : Word k n) :
    stepAbsDiffCount r s w =
      (Finset.univ.filter (fun i : Fin (n - r) ↦
        Int.natAbs (((w ⟨i.1 + r, by omega⟩ : ℕ) : ℤ) -
          ((w ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s)).card :=
  (rfl)

@[simp]
theorem stepAbsDiffCount_one (s : ℕ) {k n : ℕ} (w : Word k n) :
    stepAbsDiffCount 1 s w = absDiffCount s w :=
  (rfl)

theorem stepAbsDiffCount_of_le {r s k n : ℕ} (h : n ≤ r) (w : Word k n) :
    stepAbsDiffCount r s w = 0 := by
  rw [stepAbsDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact absurd i.isLt (by omega)

/-- Number of levels $w_i = w_{i+1}$ in a word $w$. -/
def levCount {k n : ℕ} (w : Word k n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - 1) ↦
    (w ⟨i.1, by omega⟩ : ℕ) = (w ⟨i.1 + 1, by omega⟩ : ℕ))).card

theorem levCount_def {k n : ℕ} (w : Word k n) :
    levCount w =
      (Finset.univ.filter (fun i : Fin (n - 1) ↦
        (w ⟨i.1, by omega⟩ : ℕ) = (w ⟨i.1 + 1, by omega⟩ : ℕ))).card :=
  (rfl)

@[simp]
theorem levCount_zero {k : ℕ} (w : Word k 0) : levCount w = 0 := by
  simp [levCount]

@[simp]
theorem levCount_one {k : ℕ} (w : Word k 1) : levCount w = 0 := by
  simp [levCount]

/-- Number of ascents $w_i < w_{i+1}$ in a word $w$. -/
def ascCount {k n : ℕ} (w : Word k n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - 1) ↦
    (w ⟨i.1, by omega⟩ : ℕ) < (w ⟨i.1 + 1, by omega⟩ : ℕ))).card

theorem ascCount_def {k n : ℕ} (w : Word k n) :
    ascCount w =
      (Finset.univ.filter (fun i : Fin (n - 1) ↦
        (w ⟨i.1, by omega⟩ : ℕ) < (w ⟨i.1 + 1, by omega⟩ : ℕ))).card :=
  (rfl)

@[simp]
theorem ascCount_zero {k : ℕ} (w : Word k 0) : ascCount w = 0 := by
  simp [ascCount]

@[simp]
theorem ascCount_one {k : ℕ} (w : Word k 1) : ascCount w = 0 := by
  simp [ascCount]

/-- Number of descents $w_i > w_{i+1}$ in a word $w$. -/
def desCount {k n : ℕ} (w : Word k n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - 1) ↦
    (w ⟨i.1 + 1, by omega⟩ : ℕ) < (w ⟨i.1, by omega⟩ : ℕ))).card

theorem desCount_def {k n : ℕ} (w : Word k n) :
    desCount w =
      (Finset.univ.filter (fun i : Fin (n - 1) ↦
        (w ⟨i.1 + 1, by omega⟩ : ℕ) < (w ⟨i.1, by omega⟩ : ℕ))).card :=
  (rfl)

@[simp]
theorem desCount_zero {k : ℕ} (w : Word k 0) : desCount w = 0 := by
  simp [desCount]

@[simp]
theorem desCount_one {k : ℕ} (w : Word k 1) : desCount w = 0 := by
  simp [desCount]

theorem levCount_add_ascCount_add_desCount {k n : ℕ} (hn : 1 ≤ n) (w : Word k n) :
    levCount w + ascCount w + desCount w = n - 1 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let s1 := Finset.univ.filter fun i : Fin (m + 1 - 1) ↦
    (w ⟨i.1, by omega⟩ : ℕ) = (w ⟨i.1 + 1, by omega⟩ : ℕ)
  let s2 := Finset.univ.filter fun i : Fin (m + 1 - 1) ↦
    (w ⟨i.1, by omega⟩ : ℕ) < (w ⟨i.1 + 1, by omega⟩ : ℕ)
  let s3 := Finset.univ.filter fun i : Fin (m + 1 - 1) ↦
    (w ⟨i.1 + 1, by omega⟩ : ℕ) < (w ⟨i.1, by omega⟩ : ℕ)
  have h12 : Disjoint s1 s2 :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have h123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]
    intro i hi h3
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at hi h3
    rcases hi with h1 | h2 <;> omega
  have hunion : (s1 ∪ s2) ∪ s3 = Finset.univ := by
    ext i
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  rw [levCount_def, ascCount_def, desCount_def]
  change s1.card + s2.card + s3.card = m + 1 - 1
  rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h123,
    hunion, Finset.card_fin]

private theorem snoc_castSucc_val {k n : ℕ} (w : Word k (n + 1)) (a : Fin k)
    (j : ℕ) (hj : j < n + 1) (hj2 : j < n + 2) :
    Fin.snoc (α := fun _ ↦ Fin k) w a ⟨j, hj2⟩ = w ⟨j, hj⟩ := by
  rw [show (⟨j, hj2⟩ : Fin (n + 2)) = Fin.castSucc ⟨j, hj⟩ from rfl, Fin.snoc_castSucc]

private theorem snoc_last_val {k n : ℕ} (w : Word k (n + 1)) (a : Fin k)
    (hn : n + 1 < n + 2) :
    Fin.snoc (α := fun _ ↦ Fin k) w a ⟨n + 1, hn⟩ = a := by
  rw [show (⟨n + 1, hn⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl, Fin.snoc_last]

private theorem card_filter_snoc_aux {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin (n + 1 + 1 - 1) ↦ P ⟨i.1, by omega⟩)).card =
      (Finset.univ.filter (fun i : Fin n ↦ P i.castSucc)).card +
        if P (Fin.last n) then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter]
  calc
    ∑ i : Fin (n + 1 + 1 - 1), (if P ⟨i.1, by omega⟩ then 1 else 0)
        = ∑ i : Fin (n + 1), (if P i then 1 else 0) :=
          Fintype.sum_equiv (finCongr (Nat.add_sub_cancel (n + 1) 1)) _ _ (fun _ ↦ rfl)
    _ = (∑ i : Fin n, if P i.castSucc then 1 else 0) + if P (Fin.last n) then 1 else 0 :=
          Fin.sum_univ_castSucc _

private theorem snoc_adj_count {k n : ℕ} (w : Word k (n + 1)) (a : Fin k)
    (R : Fin k → Fin k → Prop) [DecidableRel R] :
    (Finset.univ.filter (fun i : Fin (n + 1 + 1 - 1) ↦
      R (Fin.snoc (α := fun _ ↦ Fin k) w a ⟨i.1, by omega⟩)
        (Fin.snoc (α := fun _ ↦ Fin k) w a ⟨i.1 + 1, by omega⟩))).card =
      (Finset.univ.filter (fun i : Fin (n + 1 - 1) ↦
        R (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))).card +
        if R (w (Fin.last n)) a then 1 else 0 := by
  let P : Fin (n + 1) → Prop := fun i ↦
    R (Fin.snoc (α := fun _ ↦ Fin k) w a ⟨i.1, by omega⟩)
      (Fin.snoc (α := fun _ ↦ Fin k) w a ⟨i.1 + 1, by omega⟩)
  change (Finset.univ.filter (fun i : Fin (n + 1 + 1 - 1) ↦ P ⟨i.1, by omega⟩)).card = _
  rw [card_filter_snoc_aux P]
  congr 1
  · congr 1
    ext i
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
      snoc_castSucc_val w a i.1 (by omega), snoc_castSucc_val w a (i.1 + 1) (by omega)]
  · simp only [P, Fin.val_last, snoc_castSucc_val w a n (by omega), snoc_last_val w a]
    rfl

theorem ascDiffCount_snoc (s : ℕ) {k n : ℕ} (w : Word k (n + 1)) (a : Fin k) :
    ascDiffCount s (Fin.snoc w a) =
      ascDiffCount s w + if (a : ℕ) = (w (Fin.last n) : ℕ) + s then 1 else 0 := by
  classical
  simpa [ascDiffCount_def] using
    snoc_adj_count w a (fun x y : Fin k ↦ (y : ℕ) = (x : ℕ) + s)

theorem absDiffCount_snoc (s : ℕ) {k n : ℕ} (w : Word k (n + 1)) (a : Fin k) :
    absDiffCount s (Fin.snoc w a) =
      absDiffCount s w +
        if Int.natAbs (((a : ℕ) : ℤ) - ((w (Fin.last n) : ℕ) : ℤ)) = s then 1 else 0 := by
  classical
  simpa [absDiffCount_def] using
    snoc_adj_count w a (fun x y : Fin k ↦ Int.natAbs (((y : ℕ) : ℤ) - ((x : ℕ) : ℤ)) = s)

theorem levCount_snoc {k n : ℕ} (w : Word k (n + 1)) (a : Fin k) :
    levCount (Fin.snoc w a) =
      levCount w + if (w (Fin.last n) : ℕ) = (a : ℕ) then 1 else 0 := by
  classical
  simpa [levCount_def] using snoc_adj_count w a (fun x y : Fin k ↦ (x : ℕ) = (y : ℕ))

theorem ascCount_snoc {k n : ℕ} (w : Word k (n + 1)) (a : Fin k) :
    ascCount (Fin.snoc w a) =
      ascCount w + if (w (Fin.last n) : ℕ) < (a : ℕ) then 1 else 0 := by
  classical
  simpa [ascCount_def] using snoc_adj_count w a (fun x y : Fin k ↦ (x : ℕ) < (y : ℕ))

theorem desCount_snoc {k n : ℕ} (w : Word k (n + 1)) (a : Fin k) :
    desCount (Fin.snoc w a) =
      desCount w + if (a : ℕ) < (w (Fin.last n) : ℕ) then 1 else 0 := by
  classical
  simpa [desCount_def] using snoc_adj_count w a (fun x y : Fin k ↦ (y : ℕ) < (x : ℕ))

/-! ## Distributions and generating functions -/

/-- Distribution polynomial $a_n^{(k,s)}(q)$ for $a(a+s)$ occurrences on $k$-ary words. -/
def wordAscPoly (R : Type*) [CommSemiring R] (k s n : ℕ) (q : R) : R :=
  ∑ w : Word k n, q ^ ascDiffCount s w

theorem wordAscPoly_def (R : Type*) [CommSemiring R] (k s n : ℕ) (q : R) :
    wordAscPoly R k s n q = ∑ w : Word k n, q ^ ascDiffCount s w :=
  (rfl)

@[simp]
theorem wordAscPoly_zero (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) :
    wordAscPoly R k s 0 q = 1 := by
  rw [wordAscPoly_def]
  simp [Word]

@[simp]
theorem wordAscPoly_one (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) :
    wordAscPoly R k s 1 q = k := by
  rw [wordAscPoly_def]
  simp only [ascDiffCount_one, pow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, pow_one, nsmul_eq_mul, mul_one]

theorem wordAscPoly_eq_pow_of_le (R : Type*) [CommSemiring R] {k s : ℕ} (hk : k ≤ s)
    (n : ℕ) (q : R) :
    wordAscPoly R k s n q = (k : R) ^ n := by
  rw [wordAscPoly_def]
  simp [ascDiffCount_eq_zero_of_le hk]

/-- Distribution polynomial $a_{n,i}^{(k,s)}(q)$ restricted to words ending in $i$. -/
def wordAscEndPoly (R : Type*) [CommSemiring R] (k s n : ℕ) (i : Fin k) (q : R) : R :=
  if h : 0 < n then
    ∑ w ∈ Finset.univ.filter (fun w : Word k n ↦ w ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ = i),
      q ^ ascDiffCount s w
  else 0

theorem wordAscEndPoly_def (R : Type*) [CommSemiring R] (k s n : ℕ) (i : Fin k) (q : R) :
    wordAscEndPoly R k s n i q =
      if h : 0 < n then
        ∑ w ∈ Finset.univ.filter
          (fun w : Word k n ↦ w ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ = i), q ^ ascDiffCount s w
      else 0 :=
  (rfl)

theorem wordAscEndPoly_succ (R : Type*) [CommSemiring R] (k s n : ℕ) (i : Fin k) (q : R) :
    wordAscEndPoly R k s (n + 1) i q =
      ∑ w ∈ Finset.univ.filter (fun w : Word k (n + 1) ↦ w (Fin.last n) = i),
        q ^ ascDiffCount s w := by
  rw [wordAscEndPoly_def]
  split_ifs with h
  · rfl
  · exact absurd (Nat.succ_pos n) h

@[simp]
theorem wordAscEndPoly_zero (R : Type*) [CommSemiring R] (k s : ℕ) (i : Fin k) (q : R) :
    wordAscEndPoly R k s 0 i q = 0 := by
  rw [wordAscEndPoly_def]
  split_ifs
  · omega
  · rfl

private theorem sum_word_last_eq {R : Type*} [AddCommMonoid R] {k m : ℕ}
    (i : Fin k) (f : Word k (m + 1) → R) :
    (∑ w ∈ Finset.univ.filter (fun w : Word k (m + 1) ↦ w (Fin.last m) = i), f w) =
      ∑ u : Word k m, f (Fin.snoc u i) := by
  refine (Finset.sum_bij (fun u _ ↦ Fin.snoc u i) ?_ ?_ ?_ ?_).symm
  · intro u _
    simp
  · intro u₁ _ u₂ _ h
    funext j
    simpa using congrFun h j.castSucc
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨Fin.init w, Finset.mem_univ _, ?_⟩
    rw [← hw, Fin.snoc_init_self]
  · intro _ _
    rfl

@[simp]
theorem wordAscEndPoly_one (R : Type*) [CommSemiring R] (k s : ℕ) (i : Fin k) (q : R) :
    wordAscEndPoly R k s 1 i q = 1 := by
  rw [wordAscEndPoly_succ, sum_word_last_eq]
  simp [Word]

theorem sum_wordAscEndPoly (R : Type*) [CommSemiring R] (k s n : ℕ) (q : R) :
    ∑ i : Fin k, wordAscEndPoly R k s (n + 1) i q = wordAscPoly R k s (n + 1) q := by
  simp_rw [wordAscEndPoly_succ]
  rw [wordAscPoly_def, ← Finset.sum_fiberwise_of_maps_to (g := fun w : Word k (n + 1) ↦
    w (Fin.last n)) (fun _ _ ↦ Finset.mem_univ _)]

/-- Distribution polynomial $b_n^{(k,s)}(q)$ for $a(a \pm s)$ occurrences on $k$-ary words. -/
def wordAbsPoly (R : Type*) [CommSemiring R] (k s n : ℕ) (q : R) : R :=
  ∑ w : Word k n, q ^ absDiffCount s w

theorem wordAbsPoly_def (R : Type*) [CommSemiring R] (k s n : ℕ) (q : R) :
    wordAbsPoly R k s n q = ∑ w : Word k n, q ^ absDiffCount s w :=
  (rfl)

@[simp]
theorem wordAbsPoly_zero (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) :
    wordAbsPoly R k s 0 q = 1 := by
  rw [wordAbsPoly_def]
  simp [Word]

@[simp]
theorem wordAbsPoly_one (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) :
    wordAbsPoly R k s 1 q = k := by
  rw [wordAbsPoly_def]
  simp only [absDiffCount_one, pow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, pow_one, nsmul_eq_mul, mul_one]

/-- Distribution polynomial $b_{n,i}^{(k,s)}(q)$ restricted to words ending in $i$. -/
def wordAbsEndPoly (R : Type*) [CommSemiring R] (k s n : ℕ) (i : Fin k) (q : R) : R :=
  if h : 0 < n then
    ∑ w ∈ Finset.univ.filter (fun w : Word k n ↦ w ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ = i),
      q ^ absDiffCount s w
  else 0

theorem wordAbsEndPoly_def (R : Type*) [CommSemiring R] (k s n : ℕ) (i : Fin k) (q : R) :
    wordAbsEndPoly R k s n i q =
      if h : 0 < n then
        ∑ w ∈ Finset.univ.filter
          (fun w : Word k n ↦ w ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ = i), q ^ absDiffCount s w
      else 0 :=
  (rfl)

theorem wordAbsEndPoly_succ (R : Type*) [CommSemiring R] (k s n : ℕ) (i : Fin k) (q : R) :
    wordAbsEndPoly R k s (n + 1) i q =
      ∑ w ∈ Finset.univ.filter (fun w : Word k (n + 1) ↦ w (Fin.last n) = i),
        q ^ absDiffCount s w := by
  rw [wordAbsEndPoly_def]
  split_ifs with h
  · rfl
  · exact absurd (Nat.succ_pos n) h

@[simp]
theorem wordAbsEndPoly_zero (R : Type*) [CommSemiring R] (k s : ℕ) (i : Fin k) (q : R) :
    wordAbsEndPoly R k s 0 i q = 0 := by
  rw [wordAbsEndPoly_def]
  split_ifs
  · omega
  · rfl

@[simp]
theorem wordAbsEndPoly_one (R : Type*) [CommSemiring R] (k s : ℕ) (i : Fin k) (q : R) :
    wordAbsEndPoly R k s 1 i q = 1 := by
  rw [wordAbsEndPoly_succ, sum_word_last_eq]
  simp [Word]

theorem sum_wordAbsEndPoly (R : Type*) [CommSemiring R] (k s n : ℕ) (q : R) :
    ∑ i : Fin k, wordAbsEndPoly R k s (n + 1) i q = wordAbsPoly R k s (n + 1) q := by
  simp_rw [wordAbsEndPoly_succ]
  rw [wordAbsPoly_def, ← Finset.sum_fiberwise_of_maps_to (g := fun w : Word k (n + 1) ↦
    w (Fin.last n)) (fun _ _ ↦ Finset.mem_univ _)]

/-- Ordinary generating function $A(x) = \sum_{n \ge 0} a_n x^n$. -/
def wordAscGenFun (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) : R⟦X⟧ :=
  PowerSeries.mk (wordAscPoly R k s · q)

theorem wordAscGenFun_def (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) :
    wordAscGenFun R k s q = PowerSeries.mk (wordAscPoly R k s · q) :=
  (rfl)

@[simp]
theorem coeff_wordAscGenFun (R : Type*) [CommSemiring R] (k s n : ℕ) (q : R) :
    PowerSeries.coeff n (wordAscGenFun R k s q) = wordAscPoly R k s n q := by
  rw [wordAscGenFun_def, PowerSeries.coeff_mk]

/-- Ordinary generating function $A_i(x) = \sum_{n \ge 1} a_{n,i} x^n$. -/
def wordAscEndGenFun (R : Type*) [CommSemiring R] (k s : ℕ) (i : Fin k) (q : R) : R⟦X⟧ :=
  PowerSeries.mk (wordAscEndPoly R k s · i q)

theorem wordAscEndGenFun_def (R : Type*) [CommSemiring R] (k s : ℕ) (i : Fin k) (q : R) :
    wordAscEndGenFun R k s i q = PowerSeries.mk (wordAscEndPoly R k s · i q) :=
  (rfl)

@[simp]
theorem coeff_wordAscEndGenFun (R : Type*) [CommSemiring R] (k s n : ℕ) (i : Fin k) (q : R) :
    PowerSeries.coeff n (wordAscEndGenFun R k s i q) = wordAscEndPoly R k s n i q := by
  rw [wordAscEndGenFun_def, PowerSeries.coeff_mk]

/-- Ordinary generating function $B(x) = \sum_{n \ge 0} b_n x^n$. -/
def wordAbsGenFun (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) : R⟦X⟧ :=
  PowerSeries.mk (wordAbsPoly R k s · q)

theorem wordAbsGenFun_def (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) :
    wordAbsGenFun R k s q = PowerSeries.mk (wordAbsPoly R k s · q) :=
  (rfl)

@[simp]
theorem coeff_wordAbsGenFun (R : Type*) [CommSemiring R] (k s n : ℕ) (q : R) :
    PowerSeries.coeff n (wordAbsGenFun R k s q) = wordAbsPoly R k s n q := by
  rw [wordAbsGenFun_def, PowerSeries.coeff_mk]

/-- Ordinary generating function $B_i(x) = \sum_{n \ge 1} b_{n,i} x^n$. -/
def wordAbsEndGenFun (R : Type*) [CommSemiring R] (k s : ℕ) (i : Fin k) (q : R) : R⟦X⟧ :=
  PowerSeries.mk (wordAbsEndPoly R k s · i q)

theorem wordAbsEndGenFun_def (R : Type*) [CommSemiring R] (k s : ℕ) (i : Fin k) (q : R) :
    wordAbsEndGenFun R k s i q = PowerSeries.mk (wordAbsEndPoly R k s · i q) :=
  (rfl)

@[simp]
theorem coeff_wordAbsEndGenFun (R : Type*) [CommSemiring R] (k s n : ℕ) (i : Fin k) (q : R) :
    PowerSeries.coeff n (wordAbsEndGenFun R k s i q) = wordAbsEndPoly R k s n i q := by
  rw [wordAbsEndGenFun_def, PowerSeries.coeff_mk]

theorem wordAscGenFun_eq_one_add_sum (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) :
    wordAscGenFun R k s q = 1 + ∑ i : Fin k, wordAscEndGenFun R k s i q := by
  ext n
  cases n with
  | zero =>
    simp only [coeff_wordAscGenFun, wordAscPoly_zero, map_add, map_sum, PowerSeries.coeff_one,
      ↓reduceIte, coeff_wordAscEndGenFun, wordAscEndPoly_zero, Finset.sum_const_zero, add_zero]
  | succ m =>
    simp only [coeff_wordAscGenFun, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero,
      ↓reduceIte, map_sum, coeff_wordAscEndGenFun, zero_add]
    exact (sum_wordAscEndPoly R k s m q).symm

theorem wordAbsGenFun_eq_one_add_sum (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) :
    wordAbsGenFun R k s q = 1 + ∑ i : Fin k, wordAbsEndGenFun R k s i q := by
  ext n
  cases n with
  | zero =>
    simp only [coeff_wordAbsGenFun, wordAbsPoly_zero, map_add, map_sum, PowerSeries.coeff_one,
      ↓reduceIte, coeff_wordAbsEndGenFun, wordAbsEndPoly_zero, Finset.sum_const_zero, add_zero]
  | succ m =>
    simp only [coeff_wordAbsGenFun, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero,
      ↓reduceIte, map_sum, coeff_wordAbsEndGenFun, zero_add]
    exact (sum_wordAbsEndPoly R k s m q).symm

/-! ### Section 2 Remark: $r$-step adjacency differences -/

private def finStepEquiv (r d t : ℕ) (hr : 1 ≤ r) (ht : t < r) :
    Fin (d * r + t) ≃ Σ j : Fin r, Fin (if j.1 < t then d + 1 else d) where
  toFun idx :=
    ⟨⟨idx.1 % r, Nat.mod_lt _ hr⟩, ⟨idx.1 / r, by
      have hdiv : idx.1 / r * r + idx.1 % r = idx.1 := Nat.div_add_mod' idx.1 r
      have hidx : idx.1 < d * r + t := idx.isLt
      dsimp
      split_ifs with h
      · have hmul : (d + 1) * r = d * r + r := by rw [Nat.add_mul, one_mul]
        have hlt : idx.1 / r * r < (d + 1) * r := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt
      · have hlt : idx.1 / r * r < d * r := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt⟩⟩
  invFun p :=
    ⟨p.2.1 * r + p.1.1, by
      rcases p with ⟨⟨j, hj⟩, ⟨q, hq⟩⟩
      dsimp at hq ⊢
      split_ifs at hq with h
      · have : q ≤ d := Nat.lt_succ_iff.mp hq
        nlinarith
      · have : q + 1 ≤ d := hq
        nlinarith⟩
  left_inv idx := by
    ext
    exact Nat.div_add_mod' idx.1 r
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨q, hq⟩⟩
    dsimp only
    have hf : (⟨(q * r + j) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨j, hj⟩ := by
      ext
      simp [Nat.mod_eq_of_lt hj]
    refine Sigma.ext hf ((Fin.heq_ext_iff (by simp [Nat.mod_eq_of_lt hj])).mpr ?_)
    dsimp
    rw [Nat.add_comm (q * r) j, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hj, zero_add]

private def finStepDiffEquiv (r d t : ℕ) (hr : 1 ≤ r) (ht : t < r) :
    Fin ((d * r + t) - r) ≃ Σ j : Fin r, Fin ((if j.1 < t then d + 1 else d) - 1) where
  toFun idx :=
    ⟨⟨idx.1 % r, Nat.mod_lt _ hr⟩, ⟨idx.1 / r, by
      have hdiv : idx.1 / r * r + idx.1 % r = idx.1 := Nat.div_add_mod' idx.1 r
      have hidx : idx.1 + r < d * r + t := by omega
      dsimp
      split_ifs with h
      · rw [Nat.add_sub_cancel]
        have hlt : idx.1 / r * r < d * r := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt
      · have hmul : (idx.1 / r + 1) * r = idx.1 / r * r + r := by rw [Nat.add_mul, one_mul]
        have hlt : (idx.1 / r + 1) * r < d * r := by omega
        have hlt' : idx.1 / r + 1 < d := Nat.lt_of_mul_lt_mul_right hlt
        omega⟩⟩
  invFun p :=
    ⟨p.2.1 * r + p.1.1, by
      rcases p with ⟨⟨j, hj⟩, ⟨q, hq⟩⟩
      dsimp at hq ⊢
      split_ifs at hq with h
      · rw [Nat.add_sub_cancel] at hq
        have hlt : q * r + j + r < d * r + t := by nlinarith
        omega
      · have hlt : q + 1 < d := by omega
        have hlt' : q * r + j + r < d * r + t := by nlinarith
        omega⟩
  left_inv idx := by
    ext
    exact Nat.div_add_mod' idx.1 r
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨q, hq⟩⟩
    dsimp only
    have hf : (⟨(q * r + j) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨j, hj⟩ := by
      ext
      simp [Nat.mod_eq_of_lt hj]
    refine Sigma.ext hf ((Fin.heq_ext_iff (by simp [Nat.mod_eq_of_lt hj])).mpr ?_)
    dsimp
    rw [Nat.add_comm (q * r) j, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hj, zero_add]

private def wordStepEquiv (k r d t : ℕ) (hr : 1 ≤ r) (ht : t < r) :
    Word k (d * r + t) ≃ ∀ j : Fin r, Word k (if j.1 < t then d + 1 else d) :=
  (Equiv.piCongrLeft (fun _ ↦ Fin k) (finStepEquiv r d t hr ht)).trans
    (Equiv.piCurry (fun _ _ ↦ Fin k))

private theorem wordStepEquiv_apply (k r d t : ℕ) (hr : 1 ≤ r) (ht : t < r)
    (w : Word k (d * r + t)) (j : Fin r) (i : Fin (if j.1 < t then d + 1 else d)) :
    wordStepEquiv k r d t hr ht w j i = w ((finStepEquiv r d t hr ht).symm ⟨j, i⟩) := by
  dsimp [wordStepEquiv, Sigma.curry]
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

private theorem stepPredCount_eq_sum (k r d t : ℕ) (hr : 1 ≤ r) (ht : t < r)
    (P : Fin k → Fin k → Prop) [DecidableRel P] (w : Word k (d * r + t)) :
    (Finset.univ.filter (fun i : Fin ((d * r + t) - r) ↦
        P (w ⟨i.1, by omega⟩) (w ⟨i.1 + r, by omega⟩))).card =
      ∑ j : Fin r,
        (Finset.univ.filter (fun i : Fin ((if j.1 < t then d + 1 else d) - 1) ↦
          P (wordStepEquiv k r d t hr ht w j ⟨i.1, by omega⟩)
            (wordStepEquiv k r d t hr ht w j ⟨i.1 + 1, by omega⟩))).card := by
  simp_rw [Finset.card_filter, Finset.sum_sigma']
  refine Fintype.sum_equiv (finStepDiffEquiv r d t hr ht) _ _ (fun idx ↦ ?_)
  let p := finStepDiffEquiv r d t hr ht idx
  have hp1 : p.1.1 = idx.1 % r := rfl
  have hp2 : p.2.1 = idx.1 / r := rfl
  have hwL :
      wordStepEquiv k r d t hr ht w p.1 ⟨p.2.1, by omega⟩ = w ⟨idx.1, by omega⟩ := by
    rw [wordStepEquiv_apply]
    congr 1
    ext
    dsimp [finStepEquiv]
    rw [hp2, hp1]
    exact Nat.div_add_mod' idx.1 r
  have hwR :
      wordStepEquiv k r d t hr ht w p.1 ⟨p.2.1 + 1, by omega⟩ = w ⟨idx.1 + r, by omega⟩ := by
    rw [wordStepEquiv_apply]
    congr 1
    ext
    dsimp [finStepEquiv]
    rw [hp2, hp1, Nat.add_mul, one_mul]
    have := Nat.div_add_mod' idx.1 r
    omega
  change (if P (w ⟨idx.1, _⟩) (w ⟨idx.1 + r, _⟩) then 1 else 0) =
    if P (wordStepEquiv k r d t hr ht w p.1 ⟨p.2.1, _⟩)
      (wordStepEquiv k r d t hr ht w p.1 ⟨p.2.1 + 1, _⟩) then 1 else 0
  rw [hwL, hwR]

private theorem wordStepStatPoly_eq (R : Type*) [CommSemiring R] (k r d t : ℕ)
    (hr : 1 ≤ r) (ht : t < r) (P : Fin k → Fin k → Prop) [DecidableRel P] (q : R) :
    (∑ w : Word k (d * r + t),
      q ^ (Finset.univ.filter (fun i : Fin ((d * r + t) - r) ↦
        P (w ⟨i.1, by omega⟩) (w ⟨i.1 + r, by omega⟩))).card) =
      (∑ w : Word k (d + 1),
        q ^ (Finset.univ.filter (fun i : Fin (d + 1 - 1) ↦
          P (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))).card) ^ t *
      (∑ w : Word k d,
        q ^ (Finset.univ.filter (fun i : Fin (d - 1) ↦
          P (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))).card) ^ (r - t) := by
  let stat : ∀ m : ℕ, Word k m → ℕ := fun m u ↦
    (Finset.univ.filter (fun i : Fin (m - 1) ↦
      P (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩))).card
  let poly : ℕ → R := fun m ↦ ∑ u : Word k m, q ^ stat m u
  have hstep1 :
      (∑ w : Word k (d * r + t),
        q ^ (Finset.univ.filter (fun i : Fin ((d * r + t) - r) ↦
          P (w ⟨i.1, by omega⟩) (w ⟨i.1 + r, by omega⟩))).card) =
        ∑ f : (∀ j : Fin r, Word k (if j.1 < t then d + 1 else d)),
          ∏ j : Fin r, q ^ stat (if j.1 < t then d + 1 else d) (f j) := by
    calc
      ∑ w : Word k (d * r + t),
          q ^ (Finset.univ.filter (fun i : Fin ((d * r + t) - r) ↦
            P (w ⟨i.1, by omega⟩) (w ⟨i.1 + r, by omega⟩))).card
          = ∑ w : Word k (d * r + t),
              q ^ ∑ j : Fin r,
                stat (if j.1 < t then d + 1 else d) (wordStepEquiv k r d t hr ht w j) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [stepPredCount_eq_sum]
      _ = ∑ f : (∀ j : Fin r, Word k (if j.1 < t then d + 1 else d)),
            ∏ j : Fin r, q ^ stat (if j.1 < t then d + 1 else d) (f j) := by
          refine Fintype.sum_equiv (wordStepEquiv k r d t hr ht) _ _ (fun w ↦ ?_)
          rw [Finset.prod_pow_eq_pow_sum]
  have hstep2 :
      (∑ f : (∀ j : Fin r, Word k (if j.1 < t then d + 1 else d)),
        ∏ j : Fin r, q ^ stat (if j.1 < t then d + 1 else d) (f j)) =
      ∏ j : Fin r, poly (if j.1 < t then d + 1 else d) := by
    exact (Fintype.prod_sum (fun (j : Fin r) (u : Word k (if j.1 < t then d + 1 else d)) ↦
      q ^ stat (if j.1 < t then d + 1 else d) u)).symm
  rw [hstep1, hstep2]
  have hsplit : (Finset.univ : Finset (Fin r)) =
      (Finset.univ.filter fun j : Fin r ↦ j.1 < t) ∪
        (Finset.univ.filter fun j : Fin r ↦ ¬ j.1 < t) :=
    (Finset.filter_union_filter_not_eq (fun j : Fin r ↦ j.1 < t) Finset.univ).symm
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin r ↦ j.1 < t)
      (Finset.univ.filter fun j : Fin r ↦ ¬ j.1 < t) :=
    Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h
  have hc1 : (Finset.univ.filter fun j : Fin r ↦ j.1 < t).card = t := by
    have hb : Finset.univ.filter (fun j : Fin r ↦ j.1 < t) =
        Finset.image (Fin.castLE ht.le) Finset.univ := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hlt ↦ ⟨⟨j, hlt⟩, rfl⟩, fun ⟨⟨a, ha⟩, heq⟩ ↦ heq ▸ ha⟩
    rw [hb, Finset.card_image_of_injective _ (Fin.castLE_injective ht.le), Finset.card_fin]
  have hc2 : (Finset.univ.filter fun j : Fin r ↦ ¬ j.1 < t).card = r - t := by
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin r))) (fun j : Fin r ↦ j.1 < t)
    rw [hc1, Finset.card_fin] at hc
    omega
  conv_lhs => rw [hsplit]
  rw [Finset.prod_union hdisj]
  have hp1 : (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < t),
      poly (if j.1 < t then d + 1 else d)) = poly (d + 1) ^ t := by
    calc
      (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < t),
          poly (if j.1 < t then d + 1 else d))
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < t), poly (d + 1) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      _ = poly (d + 1) ^ t := by rw [Finset.prod_const, hc1]
  have hp2 : (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ j.1 < t),
      poly (if j.1 < t then d + 1 else d)) = poly d ^ (r - t) := by
    calc
      (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ j.1 < t),
          poly (if j.1 < t then d + 1 else d))
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ j.1 < t), poly d := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      _ = poly d ^ (r - t) := by rw [Finset.prod_const, hc2]
  rw [hp1, hp2]

/-- Section 2 Remark: $r$-step adjacency difference distribution factors into $r$ words. -/
theorem wordStepAscPoly_eq (R : Type*) [CommSemiring R] (k r s d t n : ℕ)
    (hr : 1 ≤ r) (ht : t < r) (hn : n = d * r + t) (q : R) :
    ∑ w : Word k n, q ^ stepAscDiffCount r s w =
      wordAscPoly R k s (d + 1) q ^ t * wordAscPoly R k s d q ^ (r - t) := by
  subst hn
  simpa only [stepAscDiffCount_def, wordAscPoly_def, ascDiffCount_def] using
    wordStepStatPoly_eq R k r d t hr ht (fun a b : Fin k ↦ (b : ℕ) = (a : ℕ) + s) q

/-- Section 2 Remark: $r$-step absolute adjacency difference distribution factors into $r$ words. -/
theorem wordStepAbsPoly_eq (R : Type*) [CommSemiring R] (k r s d t n : ℕ)
    (hr : 1 ≤ r) (ht : t < r) (hn : n = d * r + t) (q : R) :
    ∑ w : Word k n, q ^ stepAbsDiffCount r s w =
      wordAbsPoly R k s (d + 1) q ^ t * wordAbsPoly R k s d q ^ (r - t) := by
  subst hn
  simpa only [stepAbsDiffCount_def, wordAbsPoly_def, absDiffCount_def] using
    wordStepStatPoly_eq R k r d t hr ht
      (fun a b : Fin k ↦ Int.natAbs ((b.1 : ℤ) - (a.1 : ℤ)) = s) q

/-! ## Recurrences: Lemma 2.1 and Section 5 -/

/-- Lemma 2.1 (`\eqref{aneq1}`): $a_{n+1,i} = a_n$ for $1 \le i \le s$ (0-indexed `i.1 < s`). -/
theorem wordAscEndPoly_succ_lt {R : Type*} [CommSemiring R] {k s n : ℕ}
    (hn : 1 ≤ n) {i : Fin k} (hi : i.1 < s) (q : R) :
    wordAscEndPoly R k s (n + 1) i q = wordAscPoly R k s n q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [wordAscEndPoly_succ, sum_word_last_eq, wordAscPoly_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ascDiffCount_snoc, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]

/-- Lemma 2.1 (`\eqref{aneq2}`): $a_{n+1,i} = a_n + (q - 1) a_{n,i-s}$ for `s ≤ i.1`. -/
theorem wordAscEndPoly_succ_ge {R : Type*} [CommRing R] {k s n : ℕ}
    (hn : 1 ≤ n) {i : Fin k} (hi : s ≤ i.1) (q : R) :
    wordAscEndPoly R k s (n + 1) i q =
      wordAscPoly R k s n q +
        (q - 1) * wordAscEndPoly R k s n ⟨i.1 - s, by omega⟩ q := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let j : Fin k := ⟨i.1 - s, by omega⟩
  rw [wordAscEndPoly_succ, sum_word_last_eq]
  have hsum :
      (∑ u : Word k (m + 1), q ^ ascDiffCount s (Fin.snoc u i)) =
        ∑ u : Word k (m + 1),
          (q ^ ascDiffCount s u +
            if u (Fin.last m) = j then (q - 1) * q ^ ascDiffCount s u else 0) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcond : ((i : ℕ) = (u (Fin.last m) : ℕ) + s) ↔ u (Fin.last m) = j := by
      simp [j, Fin.ext_iff]
      omega
    rw [ascDiffCount_snoc, ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    by_cases h : u (Fin.last m) = j
    · simp [h, pow_succ']
      ring
    · simp [h]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum, ← wordAscPoly_def, ← wordAscEndPoly_succ]

private theorem wordAbsEndPoly_succ_general {R : Type*} [CommRing R] {k s n : ℕ}
    (hs : 1 ≤ s) (hn : 1 ≤ n) (i : Fin k) (q : R) :
    wordAbsEndPoly R k s (n + 1) i q =
      wordAbsPoly R k s n q +
        (q - 1) *
          ((if h1 : s ≤ i.1 then wordAbsEndPoly R k s n ⟨i.1 - s, by omega⟩ q else 0) +
           (if h2 : i.1 + s < k then wordAbsEndPoly R k s n ⟨i.1 + s, h2⟩ q else 0)) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [wordAbsEndPoly_succ, sum_word_last_eq]
  let P : Word k (m + 1) → Prop :=
    fun u ↦ Int.natAbs (((i : ℕ) : ℤ) - ((u (Fin.last m) : ℕ) : ℤ)) = s
  have hsum :
      (∑ u : Word k (m + 1), q ^ absDiffCount s (Fin.snoc u i)) =
        ∑ u : Word k (m + 1),
          (q ^ absDiffCount s u + if P u then (q - 1) * q ^ absDiffCount s u else 0) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [absDiffCount_snoc]
    by_cases hP : P u
    · simp only [P] at hP
      rw [ite_eq_left_iff.mpr (fun hnP ↦ absurd hP hnP),
        ite_eq_left_iff.mpr (fun hnP ↦ absurd hP hnP), pow_succ']
      ring
    · simp only [P] at hP
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hP),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hP), add_zero, add_zero]
  rw [hsum, Finset.sum_add_distrib, ← wordAbsPoly_def]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  congr 1
  have hP_iff : ∀ u : Word k (m + 1), P u ↔
      (∃ _ : s ≤ i.1, u (Fin.last m) = ⟨i.1 - s, by omega⟩) ∨
      (∃ h2 : i.1 + s < k, u (Fin.last m) = ⟨i.1 + s, h2⟩) := by
    intro u
    simp only [P, Fin.ext_iff]
    constructor
    · intro h
      have h1 : ((i : ℕ) : ℤ) - ((u (Fin.last m) : ℕ) : ℤ) = (s : ℤ) ∨
          ((u (Fin.last m) : ℕ) : ℤ) - ((i : ℕ) : ℤ) = (s : ℤ) := by
        rcases Int.natAbs_eq_iff.mp h with hpos | hneg <;> omega
      rcases h1 with hpos | hneg
      · exact Or.inl ⟨by omega, by omega⟩
      · have hlt : (u (Fin.last m) : ℕ) < k := (u _).isLt
        exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨h1, heq⟩ | ⟨h2, heq⟩) <;> rw [heq] <;> omega
  by_cases h1 : s ≤ i.1 <;> by_cases h2 : i.1 + s < k
  · have hfilt : Finset.univ.filter P =
        Finset.univ.filter (fun u : Word k (m + 1) ↦ u (Fin.last m) = ⟨i.1 - s, by omega⟩) ∪
          Finset.univ.filter (fun u : Word k (m + 1) ↦ u (Fin.last m) = ⟨i.1 + s, h2⟩) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hP_iff u]
      exact ⟨fun h ↦ h.elim (fun ⟨_, ha⟩ ↦ Or.inl ha) (fun ⟨_, hb⟩ ↦ Or.inr hb),
             fun h ↦ h.elim (fun ha ↦ Or.inl ⟨h1, ha⟩) (fun hb ↦ Or.inr ⟨h2, hb⟩)⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun u : Word k (m + 1) ↦ u (Fin.last m) = ⟨i.1 - s, by omega⟩)
        (Finset.univ.filter fun u : Word k (m + 1) ↦ u (Fin.last m) = ⟨i.1 + s, h2⟩) := by
      rw [Finset.disjoint_filter]
      intro u _ ha hb
      have : i.1 - s = i.1 + s := congrArg Fin.val (ha.symm.trans hb)
      omega
    rw [hfilt, Finset.sum_union hdisj]
    simp only [Nat.succ_eq_add_one, wordAbsEndPoly_succ]
    split_ifs; simp
  · have hfilt : Finset.univ.filter P =
        Finset.univ.filter (fun u : Word k (m + 1) ↦ u (Fin.last m) = ⟨i.1 - s, by omega⟩) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP_iff u]
      exact ⟨fun h ↦ h.elim (fun ⟨_, ha⟩ ↦ ha) (fun ⟨h2', _⟩ ↦ absurd h2' h2),
             fun ha ↦ Or.inl ⟨h1, ha⟩⟩
    rw [hfilt]
    simp only [Nat.succ_eq_add_one, wordAbsEndPoly_succ]
    split_ifs; simp
  · have hfilt : Finset.univ.filter P =
        Finset.univ.filter (fun u : Word k (m + 1) ↦ u (Fin.last m) = ⟨i.1 + s, h2⟩) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP_iff u]
      exact ⟨fun h ↦ h.elim (fun ⟨h1', _⟩ ↦ absurd h1' h1) (fun ⟨_, hb⟩ ↦ hb),
             fun hb ↦ Or.inr ⟨h2, hb⟩⟩
    rw [hfilt]
    simp only [Nat.succ_eq_add_one, wordAbsEndPoly_succ]
    split_ifs; simp
  · have hfilt : Finset.univ.filter P = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _
      rw [hP_iff u]
      rintro (⟨h1', _⟩ | ⟨h2', _⟩)
      · exact h1 h1'
      · exact h2 h2'
    rw [hfilt, Finset.sum_empty]
    split_ifs; simp

/-- Section 5 (`\eqref{bneq1}`): $b_{n+1,i} = b_n + (q - 1) b_{n,i+s}$ when $s+1 \le k \le 2s$
and $1 \le i \le k - s$. -/
theorem wordAbsEndPoly_succ_le_two_mul_lo {R : Type*} [CommRing R] {k s n : ℕ}
    (hs : 1 ≤ s) (hk2 : k ≤ 2 * s) (hn : 1 ≤ n)
    {i : Fin k} (hi : i.1 + s < k) (q : R) :
    wordAbsEndPoly R k s (n + 1) i q =
      wordAbsPoly R k s n q + (q - 1) * wordAbsEndPoly R k s n ⟨i.1 + s, hi⟩ q := by
  rw [wordAbsEndPoly_succ_general hs hn i q]
  split_ifs <;> first | omega | simp

/-- Section 5 (`\eqref{bneq2}`): $b_{n+1,i} = b_n$ when $s+1 \le k \le 2s$ and
$k - s + 1 \le i \le s$. -/
theorem wordAbsEndPoly_succ_le_two_mul_mid {R : Type*} [CommRing R] {k s n : ℕ}
    (hs : 1 ≤ s) (hn : 1 ≤ n) {i : Fin k} (hi1 : k ≤ i.1 + s) (hi2 : i.1 < s) (q : R) :
    wordAbsEndPoly R k s (n + 1) i q = wordAbsPoly R k s n q := by
  rw [wordAbsEndPoly_succ_general hs hn i q]
  split_ifs <;> first | omega | simp

/-- Section 5 (`\eqref{bneq3}`): $b_{n+1,i} = b_n + (q - 1) b_{n,i-s}$ when $s+1 \le k \le 2s$
and $s + 1 \le i \le k$. -/
theorem wordAbsEndPoly_succ_le_two_mul_hi {R : Type*} [CommRing R] {k s n : ℕ}
    (hs : 1 ≤ s) (hk2 : k ≤ 2 * s) (hn : 1 ≤ n) {i : Fin k} (hi : s ≤ i.1) (q : R) :
    wordAbsEndPoly R k s (n + 1) i q =
      wordAbsPoly R k s n q + (q - 1) * wordAbsEndPoly R k s n ⟨i.1 - s, by omega⟩ q := by
  rw [wordAbsEndPoly_succ_general hs hn i q]
  split_ifs <;> first | omega | simp

/-- Section 5 (`\eqref{bn'eq1}`): $b_{n+1,i} = b_n + (q - 1) b_{n,i+s}$ when $k \ge 2s + 1$
and $1 \le i \le s$. -/
theorem wordAbsEndPoly_succ_ge_two_mul_lo {R : Type*} [CommRing R] {k s n : ℕ}
    (hs : 1 ≤ s) (hk : 2 * s + 1 ≤ k) (hn : 1 ≤ n) {i : Fin k} (hi : i.1 < s) (q : R) :
    wordAbsEndPoly R k s (n + 1) i q =
      wordAbsPoly R k s n q + (q - 1) * wordAbsEndPoly R k s n ⟨i.1 + s, by omega⟩ q := by
  rw [wordAbsEndPoly_succ_general hs hn i q]
  split_ifs <;> first | omega | simp

/-- Section 5 (`\eqref{bn'eq2}`): $b_{n+1,i} = b_n + (q - 1)(b_{n,i-s} + b_{n,i+s})$ when
$k \ge 2s + 1$ and $s + 1 \le i \le k - s$. -/
theorem wordAbsEndPoly_succ_ge_two_mul_mid {R : Type*} [CommRing R] {k s n : ℕ}
    (hs : 1 ≤ s) (hn : 1 ≤ n) {i : Fin k} (hi1 : s ≤ i.1) (hi2 : i.1 + s < k) (q : R) :
    wordAbsEndPoly R k s (n + 1) i q =
      wordAbsPoly R k s n q +
        (q - 1) *
          (wordAbsEndPoly R k s n ⟨i.1 - s, by omega⟩ q +
            wordAbsEndPoly R k s n ⟨i.1 + s, hi2⟩ q) := by
  rw [wordAbsEndPoly_succ_general hs hn i q]
  split_ifs; simp

/-- Section 5 (`\eqref{bn'eq3}`): $b_{n+1,i} = b_n + (q - 1) b_{n,i-s}$ when $k \ge 2s + 1$
and $k - s + 1 \le i \le k$. -/
theorem wordAbsEndPoly_succ_ge_two_mul_hi {R : Type*} [CommRing R] {k s n : ℕ}
    (hs : 1 ≤ s) (hk : 2 * s + 1 ≤ k) (hn : 1 ≤ n) {i : Fin k} (hi : k ≤ i.1 + s) (q : R) :
    wordAbsEndPoly R k s (n + 1) i q =
      wordAbsPoly R k s n q + (q - 1) * wordAbsEndPoly R k s n ⟨i.1 - s, by omega⟩ q := by
  rw [wordAbsEndPoly_succ_general hs hn i q]
  split_ifs <;> first | omega | simp

/-! ## Auxiliary matrix $\mathbf{C}_m$ and Lemma 2.2 -/

/-- The $m \times m$ matrix $\mathbf{C}_m$ with $c_{i,i+1} = 1$ and $c_{i,i-s+1} = z$ for
$s \le i \le m$. -/
def matC (R : Type*) [CommRing R] (m s : ℕ) (z : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then 1
    else if s ≤ i.1 + 1 ∧ j.1 + s = i.1 + 1 then z
    else 0

theorem matC_def (R : Type*) [CommRing R] (m s : ℕ) (z : R) :
    matC R m s z =
      Matrix.of fun i j ↦
        if j.1 = i.1 + 1 then 1
        else if s ≤ i.1 + 1 ∧ j.1 + s = i.1 + 1 then z
        else 0 :=
  (rfl)

@[simp]
theorem matC_apply (R : Type*) [CommRing R] (m s : ℕ) (z : R) (i j : Fin m) :
    matC R m s z i j =
      if j.1 = i.1 + 1 then 1
      else if s ≤ i.1 + 1 ∧ j.1 + s = i.1 + 1 then z
      else 0 :=
  (rfl)

private theorem det_apply_row {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, M i (σ i) := by
  rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  exact (Equiv.prod_comp σ (fun i ↦ M (σ⁻¹ i) i)).symm.trans
    (Finset.prod_congr rfl fun i _ ↦ by simp)

private theorem perm_matC_support {m s : ℕ} (hs : 1 ≤ s) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ x : Fin m, (σ x).1 = x.1 + 1 ∨ (s ≤ x.1 + 1 ∧ (σ x).1 + s = x.1 + 1)) :
    ∀ i : ℕ, ∀ hi : i < m,
      ((i + 1) % s = 0 → (σ ⟨i, hi⟩).1 = i + 1 - s) ∧
      ((i + 1) % s ≠ 0 → i + 1 < m ∧ (σ ⟨i, hi⟩).1 = i + 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    let q := i / s
    let r := i % s
    have hqr : q * s + r = i := Nat.div_add_mod' i s
    have hr : r < s := Nat.mod_lt i hs
    have hx₀ : q * s < m := by omega
    obtain ⟨y, hy⟩ := σ.surjective ⟨q * s, hx₀⟩
    have hyval : (σ y).1 = q * s := congrArg Fin.val hy
    have hy_step2 : y.1 = q * s + s - 1 := by
      rcases hσ y with h1 | ⟨h2a, h2b⟩
      · have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at h1 hyval; omega
        have hqpos : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have hqs_le : s ≤ q * s := by nlinarith
        have hylt : y.1 < i := by omega
        have hymod : (y.1 + 1) % s = 0 := by
          rw [← h1, hyval]
          exact Nat.mul_mod_left q s
        have hyih := (ih y.1 hylt (by omega)).1 hymod
        have hy_eq : (⟨y.1, y.isLt⟩ : Fin m) = y := Fin.ext rfl
        rw [hy_eq, hyval] at hyih
        omega
      · omega
    have hqs_lt : q * s + s - 1 < m := by
      rw [← hy_step2]
      exact y.isLt
    have hmod_iff : (i + 1) % s = 0 ↔ r + 1 = s := by
      have : i + 1 = q * s + (r + 1) := by omega
      rw [this, Nat.mul_add_mod']
      constructor
      · intro h0
        by_contra hne
        have hlt : r + 1 < s := by omega
        rw [Nat.mod_eq_of_lt hlt] at h0
        omega
      · intro heq
        rw [heq, Nat.mod_self]
    constructor
    · intro hmod
      have hrs : r + 1 = s := hmod_iff.mp hmod
      have hival : i = y.1 := by
        calc
          i = q * s + r := hqr.symm
          _ = q * s + s - 1 := by omega
          _ = y.1 := hy_step2.symm
      have hieq : (⟨i, hi⟩ : Fin m) = y := Fin.ext hival
      rw [hieq, hyval]
      omega
    · intro hmod
      have hne : r + 1 ≠ s := mt hmod_iff.mpr hmod
      have hrs : r + 1 < s := by omega
      have hilt : i + 1 < m := by omega
      refine ⟨hilt, ?_⟩
      rcases hσ ⟨i, hi⟩ with h1 | ⟨h2a, h2b⟩
      · exact h1
      · exfalso
        dsimp at h2a h2b
        have hq0 : q ≠ 0 := fun h0 ↦ by
          have : i = r := by rw [← hqr, h0, zero_mul, zero_add]
          omega
        have hqpos : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have hqs_le : s ≤ q * s := by nlinarith
        have his : s ≤ i := by omega
        let j := i - s
        have hjlt : j < i := by omega
        have hjmod : (j + 1) % s ≠ 0 := by
          have hsub : (q - 1) * s + s = q * s := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hqs_le]
          have hj_eq : j + 1 = (q - 1) * s + (r + 1) := by omega
          rw [hj_eq, Nat.mul_add_mod', Nat.mod_eq_of_lt hrs]
          omega
        have hjih := (ih j hjlt (by omega)).2 hjmod
        have hσeq : σ ⟨j, by omega⟩ = σ ⟨i, hi⟩ := by
          ext
          rw [hjih.2]
          omega
        have : j = i := congrArg Fin.val (σ.injective hσeq)
        omega

private def blockRotatePerm (m s : ℕ) (hs : 1 ≤ s) (hm_mod : m % s = 0) :
    Equiv.Perm (Fin m) where
  toFun x :=
    ⟨if (x.1 + 1) % s = 0 then x.1 + 1 - s else x.1 + 1, by
      split_ifs with h
      · omega
      · by_contra hge
        have heq : x.1 + 1 = m := by omega
        rw [← heq] at hm_mod
        exact h hm_mod⟩
  invFun y :=
    ⟨if y.1 % s = 0 then y.1 + s - 1 else y.1 - 1, by
      split_ifs with h
      · have hq : y.1 / s * s = y.1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
        have hm' : m / s * s = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm_mod)
        have hdiv : y.1 / s + 1 ≤ m / s := by nlinarith [y.isLt]
        have hmul : (y.1 / s + 1) * s ≤ m / s * s := Nat.mul_le_mul_right s hdiv
        rw [Nat.add_mul, one_mul, hq, hm'] at hmul
        omega
      · omega⟩
  left_inv x := by
    ext
    dsimp
    by_cases h1 : (x.1 + 1) % s = 0
    · have hsle : s ≤ x.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero h1)
      have hx1 : (x.1 + 1) / s * s = x.1 + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h1)
      have hpos : 1 ≤ (x.1 + 1) / s := Nat.div_pos hsle hs
      have hmul : s ≤ (x.1 + 1) / s * s := by nlinarith
      have hsub : ((x.1 + 1) / s - 1) * s + s = (x.1 + 1) / s * s := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hmul]
      have hmod : (x.1 + 1 - s) % s = 0 := by
        have hx_eq : x.1 + 1 - s = ((x.1 + 1) / s - 1) * s := by omega
        rw [hx_eq, Nat.mul_mod_left]
      simp only [h1, ↓reduceIte, hmod]
      omega
    · simp only [h1, ↓reduceIte]
      omega
  right_inv y := by
    ext
    dsimp
    by_cases h1 : y.1 % s = 0
    · have hy1 : y.1 / s * s = y.1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h1)
      have hmod : (y.1 + s - 1 + 1) % s = 0 := by
        have hy_eq : y.1 + s - 1 + 1 = (y.1 / s + 1) * s := by
          rw [Nat.add_mul, one_mul, hy1]
          omega
        rw [hy_eq, Nat.mul_mod_left]
      simp only [h1, ↓reduceIte, hmod]
      omega
    · have hpos : 0 < y.1 := Nat.pos_of_ne_zero fun h0 ↦ h1 (by simp [h0])
      have hmod : ¬ (y.1 - 1 + 1) % s = 0 := by
        rwa [Nat.sub_add_cancel hpos]
      simp only [h1, ↓reduceIte, hmod]
      omega

private theorem card_mod_succ_eq_zero (m s : ℕ) (hs : 1 ≤ s) (hm_mod : m % s = 0) :
    (Finset.univ.filter (fun j : Fin m ↦ (j.1 + 1) % s = 0)).card = m / s := by
  have hm' : m / s * s = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm_mod)
  rw [← Finset.card_fin (m / s)]
  refine Finset.card_bij (fun (j : Fin m) hj ↦ (⟨(j.1 + 1) / s - 1, ?_⟩ : Fin (m / s))) ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj1 : (j.1 + 1) / s * s = j.1 + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hj)
    have hpos : 1 ≤ (j.1 + 1) / s :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero hj)) hs
    have hle : (j.1 + 1) / s ≤ m / s := by nlinarith [j.isLt]
    omega
  · intro _ _
    exact Finset.mem_univ _
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha1 : (a.1 + 1) / s * s = a.1 + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)
    have hb1 : (b.1 + 1) / s * s = b.1 + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb)
    have ha_pos : 1 ≤ (a.1 + 1) / s :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero ha)) hs
    have hb_pos : 1 ≤ (b.1 + 1) / s :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero hb)) hs
    have hval : (a.1 + 1) / s - 1 = (b.1 + 1) / s - 1 := congrArg Fin.val hab
    have hdiv : (a.1 + 1) / s = (b.1 + 1) / s := by omega
    ext
    nlinarith
  · intro q _
    have hmul : (q.1 + 1) * s ≤ m / s * s := Nat.mul_le_mul_right s q.isLt
    rw [Nat.add_mul, one_mul, hm'] at hmul
    refine ⟨⟨q.1 * s + s - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : q.1 * s + s - 1 + 1 = (q.1 + 1) * s := by
        rw [Nat.add_mul, one_mul]
        omega
      rw [h1, Nat.mul_mod_left]
    · ext
      have h1 : q.1 * s + s - 1 + 1 = (q.1 + 1) * s := by
        rw [Nat.add_mul, one_mul]
        omega
      dsimp
      rw [h1, Nat.mul_div_cancel _ hs, Nat.add_sub_cancel]

private theorem sign_blockRotatePerm (m s : ℕ) (hs : 1 ≤ s) (hm_mod : m % s = 0) :
    Equiv.Perm.sign (blockRotatePerm m s hs hm_mod) = (-1 : ℤˣ) ^ (m - m / s) := by
  let σ := blockRotatePerm m s hs hm_mod
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hinner : ∀ j : Fin m,
      (∏ i ∈ Finset.Iio j, (if σ i < σ j then (1 : ℤˣ) else -1)) =
        if (j.1 + 1) % s = 0 then (-1 : ℤˣ) ^ (s - 1) else 1 := by
    intro j
    by_cases hj : (j.1 + 1) % s = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      have hsle : s ≤ j.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero hj)
      have hσj : (σ j).1 = j.1 + 1 - s := by simp [σ, blockRotatePerm, hj]
      have hsplit : Finset.Iio j =
          (Finset.Iio j).filter (fun i : Fin m ↦ j.1 + 1 - s ≤ i.1) ∪
            (Finset.Iio j).filter (fun i : Fin m ↦ ¬ (j.1 + 1 - s ≤ i.1)) :=
        (Finset.filter_union_filter_not_eq (fun i : Fin m ↦ j.1 + 1 - s ≤ i.1)
          (Finset.Iio j)).symm
      have hdisj : Disjoint
          ((Finset.Iio j).filter (fun i : Fin m ↦ j.1 + 1 - s ≤ i.1))
          ((Finset.Iio j).filter (fun i : Fin m ↦ ¬ (j.1 + 1 - s ≤ i.1))) :=
        Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h
      rw [hsplit, Finset.prod_union hdisj]
      have hp1 :
          (∏ i ∈ (Finset.Iio j).filter (fun i : Fin m ↦ j.1 + 1 - s ≤ i.1),
            if σ i < σ j then (1 : ℤˣ) else -1) = (-1 : ℤˣ) ^ (s - 1) := by
        have hc : ((Finset.Iio j).filter (fun i : Fin m ↦ j.1 + 1 - s ≤ i.1)).card = s - 1 := by
          calc
            ((Finset.Iio j).filter (fun i : Fin m ↦ j.1 + 1 - s ≤ i.1)).card
                = (Finset.Ico (j.1 + 1 - s) j.1).card := by
                  refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
                  · intro i hi
                    simp only [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def] at hi
                    exact Finset.mem_Ico.mpr ⟨hi.2, hi.1⟩
                  · intro a _ b _ hab
                    exact Fin.ext hab
                  · intro t ht
                    rw [Finset.mem_Ico] at ht
                    exact ⟨⟨t, lt_trans ht.2 j.isLt⟩, by
                      simp only [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def]
                      exact ⟨ht.2, ht.1⟩, rfl⟩
            _ = s - 1 := by
                  rw [Nat.card_Ico]
                  omega
        have hprod1 :
            (∏ i ∈ (Finset.Iio j).filter (fun i : Fin m ↦ j.1 + 1 - s ≤ i.1),
              if σ i < σ j then (1 : ℤˣ) else -1) =
            ∏ _i ∈ (Finset.Iio j).filter (fun i : Fin m ↦ j.1 + 1 - s ≤ i.1), (-1 : ℤˣ) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def] at hi
          have himod : (i.1 + 1) % s ≠ 0 := by
            intro h0
            have hi1 : (i.1 + 1) / s * s = i.1 + 1 :=
              Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)
            have hj1 : (j.1 + 1) / s * s = j.1 + 1 :=
              Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hj)
            have hltq : (i.1 + 1) / s + 1 ≤ (j.1 + 1) / s := by nlinarith [hi.1]
            have hmul : ((i.1 + 1) / s + 1) * s ≤ (j.1 + 1) / s * s :=
              Nat.mul_le_mul_right s hltq
            rw [Nat.add_mul, one_mul, hi1, hj1] at hmul
            omega
          have hσi : (σ i).1 = i.1 + 1 := by simp [σ, blockRotatePerm, himod]
          rw [ite_eq_right_iff.mpr (fun hlt ↦ by rw [Fin.lt_def, hσi, hσj] at hlt; omega)]
        rw [hprod1, Finset.prod_const, hc]
      have hp2 :
          (∏ i ∈ (Finset.Iio j).filter (fun i : Fin m ↦ ¬ (j.1 + 1 - s ≤ i.1)),
            if σ i < σ j then (1 : ℤˣ) else -1) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def, not_le] at hi
        refine ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ?_))
        rw [Fin.lt_def, hσj]
        by_cases himod : (i.1 + 1) % s = 0
        · have hσi : (σ i).1 = i.1 + 1 - s := by simp [σ, blockRotatePerm, himod]
          omega
        · have hσi : (σ i).1 = i.1 + 1 := by simp [σ, blockRotatePerm, himod]
          have hne : i.1 + 1 ≠ j.1 + 1 - s := by
            intro heq
            have hj1 : (j.1 + 1) / s * s = j.1 + 1 :=
              Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hj)
            have hpos : 1 ≤ (j.1 + 1) / s :=
              Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero hj)) hs
            have hj_eq : j.1 + 1 - s = ((j.1 + 1) / s - 1) * s := by
              rw [Nat.sub_mul, one_mul, hj1]
            have hmod0 : (j.1 + 1 - s) % s = 0 := by rw [hj_eq, Nat.mul_mod_left]
            exact himod (heq ▸ hmod0)
          omega
      rw [hp1, hp2, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      have hσj : (σ j).1 = j.1 + 1 := by simp [σ, blockRotatePerm, hj]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp only [Finset.mem_Iio, Fin.lt_def] at hi
      refine ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ?_))
      rw [Fin.lt_def, hσj]
      by_cases himod : (i.1 + 1) % s = 0
      · have hσi : (σ i).1 = i.1 + 1 - s := by simp [σ, blockRotatePerm, himod]
        omega
      · have hσi : (σ i).1 = i.1 + 1 := by simp [σ, blockRotatePerm, himod]
        omega
  have houter :
      (∏ j : Fin m, ∏ i ∈ Finset.Iio j, (if σ i < σ j then (1 : ℤˣ) else -1)) =
        ∏ j : Fin m, if (j.1 + 1) % s = 0 then (-1 : ℤˣ) ^ (s - 1) else 1 :=
    Finset.prod_congr rfl fun j _ ↦ hinner j
  rw [houter]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ (j.1 + 1) % s = 0)]
  have hones :
      (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ ((j.1 + 1) % s = 0)),
        if (j.1 + 1) % s = 0 then (-1 : ℤˣ) ^ (s - 1) else 1) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hj)
  rw [hones, mul_one]
  have hprod :
      (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j.1 + 1) % s = 0),
        if (j.1 + 1) % s = 0 then (-1 : ℤˣ) ^ (s - 1) else 1) =
      ((-1 : ℤˣ) ^ (s - 1)) ^ (m / s) := by
    calc
      (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j.1 + 1) % s = 0),
          if (j.1 + 1) % s = 0 then (-1 : ℤˣ) ^ (s - 1) else 1)
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin m ↦ (j.1 + 1) % s = 0),
              (-1 : ℤˣ) ^ (s - 1) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ite_eq_left_iff.mpr (fun h ↦ absurd hj h)
      _ = ((-1 : ℤˣ) ^ (s - 1)) ^ (m / s) := by
            rw [Finset.prod_const, card_mod_succ_eq_zero m s hs hm_mod]
  rw [hprod, ← pow_mul]
  congr 1
  have hm' : m / s * s = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm_mod)
  calc
    (s - 1) * (m / s) = (m / s) * s - (m / s) := by
      rw [mul_comm, Nat.mul_sub_left_distrib, mul_one]
    _ = m - m / s := by rw [hm']

/-- Lemma 2.2 (`\label{lem2}`, `\eqref{lem2e1}`): determinant of $\mathbf{C}_m$. -/
theorem det_matC {R : Type*} [CommRing R] {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (z : R) :
    (matC R m s z).det =
      if m % s = 0 then (-1 : R) ^ (m - m / s) * z ^ (m / s) else 0 := by
  rw [det_apply_row]
  have hσ_only : ∀ σ : Equiv.Perm (Fin m),
      (∏ i : Fin m, matC R m s z i (σ i) ≠ 0) →
      m % s = 0 ∧
        ∀ i : ℕ, ∀ hi : i < m,
          ((i + 1) % s = 0 → (σ ⟨i, hi⟩).1 = i + 1 - s) ∧
          ((i + 1) % s ≠ 0 → i + 1 < m ∧ (σ ⟨i, hi⟩).1 = i + 1) := by
    intro σ hprod
    have hmem : ∀ x : Fin m,
        (σ x).1 = x.1 + 1 ∨ (s ≤ x.1 + 1 ∧ (σ x).1 + s = x.1 + 1) := by
      intro x
      by_contra hnot
      obtain ⟨h1, h2⟩ := not_or.mp hnot
      apply hprod
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [matC_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    have hsup := perm_matC_support hs σ hmem
    have hm_mod : m % s = 0 := by
      by_contra hne
      have hstep := (hsup (m - 1) (by omega)).2 (by
        have : m - 1 + 1 = m := by omega
        rw [this]
        exact hne)
      omega
    exact ⟨hm_mod, hsup⟩
  split_ifs with hm_mod
  · let σ₀ := blockRotatePerm m s hs hm_mod
    rw [Finset.sum_eq_single σ₀]
    · have hsign : ((Equiv.Perm.sign σ₀ : ℤ) : R) = (-1 : R) ^ (m - m / s) := by
        rw [sign_blockRotatePerm m s hs hm_mod]
        simp
      have hprod : (∏ i : Fin m, matC R m s z i (σ₀ i)) = z ^ (m / s) := by
        have hentry : ∀ i : Fin m, matC R m s z i (σ₀ i) =
            if (i.1 + 1) % s = 0 then z else 1 := by
          intro i
          rw [matC_apply]
          by_cases himod : (i.1 + 1) % s = 0
          · have hσi : (σ₀ i).1 = i.1 + 1 - s := by simp [σ₀, blockRotatePerm, himod]
            have hsle : s ≤ i.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero himod)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd himod h),
              ite_eq_right_iff.mpr (fun h ↦ by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hsle, by omega⟩ h)]
          · have hσi : (σ₀ i).1 = i.1 + 1 := by simp [σ₀, blockRotatePerm, himod]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h himod),
              ite_eq_left_iff.mpr (fun h ↦ absurd hσi h)]
        simp_rw [hentry]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin m ↦ (i.1 + 1) % s = 0)]
        have hones : (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ ((i.1 + 1) % s = 0)),
            if (i.1 + 1) % s = 0 then z else 1) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ite_eq_right_iff.mpr (fun h ↦ absurd h hi)
        rw [hones, mul_one]
        calc
          (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i.1 + 1) % s = 0),
              if (i.1 + 1) % s = 0 then z else 1)
              = ∏ _i ∈ Finset.univ.filter (fun i : Fin m ↦ (i.1 + 1) % s = 0), z := by
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ite_eq_left_iff.mpr (fun h ↦ absurd hi h)
          _ = z ^ (m / s) := by
                rw [Finset.prod_const, card_mod_succ_eq_zero m s hs hm_mod]
      rw [Units.smul_def, zsmul_eq_mul, hsign, hprod]
    · intro σ _ hne
      by_contra hnz
      have h0 : ∏ i : Fin m, matC R m s z i (σ i) ≠ 0 := by
        intro hz
        apply hnz
        rw [hz, smul_zero]
      obtain ⟨_, hsup⟩ := hσ_only σ h0
      apply hne
      ext i
      by_cases himod : (i.1 + 1) % s = 0
      · have h1 := (hsup i.1 i.isLt).1 himod
        simpa [σ₀, blockRotatePerm, himod] using h1
      · have h2 := (hsup i.1 i.isLt).2 himod
        simpa [σ₀, blockRotatePerm, himod] using h2.2
    · intro hmem
      exact absurd (Finset.mem_univ σ₀) hmem
  · refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hz : ∏ i : Fin m, matC R m s z i (σ i) = 0 := by
      by_contra h0
      exact hm_mod (hσ_only σ h0).1
    rw [hz, smul_zero]

end Papers.arxiv_2504_03013
