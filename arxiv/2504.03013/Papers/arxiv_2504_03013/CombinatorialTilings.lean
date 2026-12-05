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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2504_03013.AvoidanceCases
public import Papers.arxiv_2504_03013.WordDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Combinatorial Proof of Corollary 3.4 via Greedy Overlining and Tilings (Section 6)

This module formalizes the combinatorial proof of Corollary 3.4 from
Section 6 of `main.tex` (`arXiv:2504.03013`):
- the sets $\mathcal{J}_n'$ (`Avoids13NoLev`) and $\mathcal{J}_n''$ (`Avoids13NoLevStart2`),
  the $2 \leftrightarrow 3$ swap-before-first-$1$ bijection (`swap23BeforeFirst1Equiv`), and the
  strip-leading-$1$ bijection (`stripLeading1Equiv`);
- square-and-domino tilings $\mathcal{F}_n$ (`SquareDominoTiling`) of cardinality $F_{n+1}$;
- the explicit right-to-left greedy overlining bijection
  `avoids13NoLevStart2EquivTiling : Avoids13NoLevStart2 n ≃ SquareDominoTiling n`;
- the combinatorial deduction of $|\mathcal{J}_n'| = F_{n+3}$ (`card_avoids13_no_lev_comb`) and
  the no-ascent count $\binom{n+2}{2}$ via weakly decreasing $3$-ary words
  (`card_avoids13_no_asc_comb`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

/-! ## Helper characterizations of `Avoids13`, `levCount = 0`, and `ascCount = 0` -/

private theorem avoids13_iff_forall {n : ℕ} (w : Word 3 n) :
    Avoids13 w ↔ ∀ i : Fin (n - 1),
      ¬ (w ⟨i.1, by omega⟩ = 0 ∧ w ⟨i.1 + 1, by omega⟩ = 2) := by
  rw [avoids13_def, ascDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i ⟨h0, h2⟩
    apply h (Finset.mem_univ i)
    simp [h0, h2]
  · intro h i _ heq
    apply h i
    have hlt1 : (w ⟨i.1, by omega⟩ : ℕ) < 3 := (w _).isLt
    have hlt2 : (w ⟨i.1 + 1, by omega⟩ : ℕ) < 3 := (w _).isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem levCount_eq_zero_iff {k n : ℕ} (w : Word k n) :
    levCount w = 0 ↔ ∀ i : Fin (n - 1), w ⟨i.1, by omega⟩ ≠ w ⟨i.1 + 1, by omega⟩ := by
  rw [levCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i heq
    exact h (Finset.mem_univ i) (congrArg Fin.val heq)
  · intro h i _ heq
    exact h i (Fin.ext heq)

private theorem ascCount_eq_zero_iff {k n : ℕ} (w : Word k n) :
    ascCount w = 0 ↔ ∀ i : Fin (n - 1), (w ⟨i.1 + 1, by omega⟩ : ℕ) ≤ (w ⟨i.1, by omega⟩ : ℕ) := by
  rw [ascCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i
    have hnot := h (Finset.mem_univ i)
    omega
  · intro h i _ hlt
    have := h i
    omega

/-! ## Words in $\mathcal{J}_n$ with no levels: $\mathcal{J}_n'$ and $\mathcal{J}_n''$ -/

/-- The set $\mathcal{J}_n'$ of $3$-ary words of length $n$ avoiding 1-3 and having no levels. -/
abbrev Avoids13NoLev (n : ℕ) : Type :=
  { w : Word 3 n // Avoids13 w ∧ levCount w = 0 }

/-- The set $\mathcal{J}_n''$ of members of $\mathcal{J}_n'$ starting with letter `2`
(0-indexed `1 : Fin 3`). -/
abbrev Avoids13NoLevStart2 (n : ℕ) : Type :=
  { w : Avoids13NoLev n // ∃ h : 0 < n, w.1 ⟨0, h⟩ = 1 }

/-- Members of $\mathcal{J}_n'$ starting with letter `1` (0-indexed `0 : Fin 3`). -/
abbrev Avoids13NoLevStart1 (n : ℕ) : Type :=
  { w : Avoids13NoLev n // ∃ h : 0 < n, w.1 ⟨0, h⟩ = 0 }

/-- Members of $\mathcal{J}_n'$ starting with letter `3` (0-indexed `2 : Fin 3`). -/
abbrev Avoids13NoLevStart3 (n : ℕ) : Type :=
  { w : Avoids13NoLev n // ∃ h : 0 < n, w.1 ⟨0, h⟩ = 2 }

private def firstZeroPos {n : ℕ} (w : Word 3 n) : ℕ :=
  let S := Finset.univ.filter fun i : Fin n ↦ w i = 0
  if h : S.Nonempty then (S.min' h).1 else n

private theorem val_ne_zero_of_lt_firstZeroPos {n : ℕ} (w : Word 3 n) {i : Fin n}
    (hi : i.1 < firstZeroPos w) : w i ≠ 0 := by
  dsimp only [firstZeroPos] at hi
  set S := Finset.univ.filter fun j : Fin n ↦ w j = 0
  split_ifs at hi with h
  · intro h0
    have hle := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
    exact not_lt_of_ge hle hi
  · intro h0
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩⟩

private theorem val_at_firstZeroPos {n : ℕ} (w : Word 3 n) (h : firstZeroPos w < n) :
    w ⟨firstZeroPos w, h⟩ = 0 := by
  dsimp only [firstZeroPos] at h ⊢
  set S := Finset.univ.filter fun j : Fin n ↦ w j = 0
  split_ifs at h ⊢ with hne
  · exact (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  · exact absurd h (lt_irrefl n)

private def swap12 : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 1

private theorem swap12_involutive : Function.Involutive swap12 := by
  intro x; fin_cases x <;> rfl

private theorem swap12_eq_zero_iff (x : Fin 3) : swap12 x = 0 ↔ x = 0 := by
  fin_cases x <;> decide

private def swap23BeforeFirst1Word {n : ℕ} (w : Word 3 n) : Word 3 n :=
  fun i ↦ if i.1 < firstZeroPos w then swap12 (w i) else w i

private theorem firstZeroPos_swap23BeforeFirst1Word {n : ℕ} (w : Word 3 n) :
    firstZeroPos (swap23BeforeFirst1Word w) = firstZeroPos w := by
  have hS :
      (Finset.univ.filter fun i : Fin n ↦ swap23BeforeFirst1Word w i = 0) =
      (Finset.univ.filter fun i : Fin n ↦ w i = 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [swap23BeforeFirst1Word]
    split_ifs
    · exact swap12_eq_zero_iff (w i)
    · rfl
  simp only [firstZeroPos, hS]

private theorem swap23BeforeFirst1Word_involutive {n : ℕ} (w : Word 3 n) :
    swap23BeforeFirst1Word (swap23BeforeFirst1Word w) = w := by
  funext i
  simp only [swap23BeforeFirst1Word, firstZeroPos_swap23BeforeFirst1Word]
  split_ifs
  · exact swap12_involutive (w i)
  · rfl

private theorem avoids13_swap23BeforeFirst1Word {n : ℕ} {w : Word 3 n} (hw : Avoids13 w) :
    Avoids13 (swap23BeforeFirst1Word w) := by
  rw [avoids13_iff_forall] at hw ⊢
  intro i ⟨h0, h2⟩
  dsimp only [swap23BeforeFirst1Word] at h0 h2
  by_cases hi : i.1 < firstZeroPos w
  · simp only [hi, ↓reduceIte] at h0
    have hw0 : w ⟨i.1, by omega⟩ = 0 := (swap12_eq_zero_iff _).mp h0
    exact val_ne_zero_of_lt_firstZeroPos w hi hw0
  · have hi1 : ¬ (i.1 + 1 < firstZeroPos w) := by omega
    simp only [hi, hi1, ↓reduceIte] at h0 h2
    exact hw i ⟨h0, h2⟩

private theorem levCount_swap23BeforeFirst1Word {n : ℕ} {w : Word 3 n} (hw : levCount w = 0) :
    levCount (swap23BeforeFirst1Word w) = 0 := by
  rw [levCount_eq_zero_iff] at hw ⊢
  intro i heq
  dsimp only [swap23BeforeFirst1Word] at heq
  by_cases hi1 : i.1 + 1 < firstZeroPos w
  · have hi : i.1 < firstZeroPos w := by omega
    simp only [hi, hi1, ↓reduceIte] at heq
    exact hw i (swap12_involutive.injective heq)
  · by_cases hi : i.1 < firstZeroPos w
    · simp only [hi, hi1, ↓reduceIte] at heq
      have hfp : i.1 + 1 = firstZeroPos w := by omega
      have hlt : firstZeroPos w < n := by omega
      have hz : w ⟨i.1 + 1, by omega⟩ = 0 := by
        have hidx : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨firstZeroPos w, hlt⟩ := Fin.ext hfp
        rw [hidx]
        exact val_at_firstZeroPos w hlt
      rw [hz] at heq
      exact val_ne_zero_of_lt_firstZeroPos w hi ((swap12_eq_zero_iff _).mp heq)
    · simp only [hi, hi1, ↓reduceIte] at heq
      exact hw i heq

/-- Section 6 bijection between members of $\mathcal{J}_n'$ starting with `2` and those starting
with `3`, obtained by swapping `2 ↔ 3` (0-indexed `1 ↔ 2`) strictly before the first `1`
(0-indexed `0`). -/
def swap23BeforeFirst1Equiv (n : ℕ) : Avoids13NoLevStart2 n ≃ Avoids13NoLevStart3 n where
  toFun w :=
    ⟨⟨swap23BeforeFirst1Word w.1.1,
      avoids13_swap23BeforeFirst1Word w.1.2.1,
      levCount_swap23BeforeFirst1Word w.1.2.2⟩, by
      obtain ⟨hpos, hw0⟩ := w.2
      refine ⟨hpos, ?_⟩
      have hfp : 0 < firstZeroPos w.1.1 := by
        by_contra hle
        have h0 : firstZeroPos w.1.1 = 0 := by omega
        have hz := val_at_firstZeroPos w.1.1 (by omega)
        have hidx : (⟨firstZeroPos w.1.1, by omega⟩ : Fin n) = ⟨0, hpos⟩ := Fin.ext h0
        rw [hidx, hw0] at hz
        cases hz
      simp [swap23BeforeFirst1Word, hfp, hw0, swap12]⟩
  invFun w :=
    ⟨⟨swap23BeforeFirst1Word w.1.1,
      avoids13_swap23BeforeFirst1Word w.1.2.1,
      levCount_swap23BeforeFirst1Word w.1.2.2⟩, by
      obtain ⟨hpos, hw0⟩ := w.2
      refine ⟨hpos, ?_⟩
      have hfp : 0 < firstZeroPos w.1.1 := by
        by_contra hle
        have h0 : firstZeroPos w.1.1 = 0 := by omega
        have hz := val_at_firstZeroPos w.1.1 (by omega)
        have hidx : (⟨firstZeroPos w.1.1, by omega⟩ : Fin n) = ⟨0, hpos⟩ := Fin.ext h0
        rw [hidx, hw0] at hz
        cases hz
      simp [swap23BeforeFirst1Word, hfp, hw0, swap12]⟩
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext
    exact swap23BeforeFirst1Word_involutive w.1.1
  right_inv w := by
    apply Subtype.ext; apply Subtype.ext
    exact swap23BeforeFirst1Word_involutive w.1.1

/-- Section 6 bijection between members of $\mathcal{J}_n'$ starting with `1` (0-indexed `0`) and
$\mathcal{J}_{n-1}''$ for $n \ge 2$, obtained by deleting the leading `1`. -/
def stripLeading1Equiv (n : ℕ) (hn : 2 ≤ n) :
    Avoids13NoLevStart1 n ≃ Avoids13NoLevStart2 (n - 1) where
  toFun w :=
    ⟨⟨fun i ↦ w.1.1 ⟨i.1 + 1, by omega⟩, by
      refine ⟨?_, ?_⟩
      · rw [avoids13_iff_forall]
        intro i ⟨h0, h2⟩
        have hw := (avoids13_iff_forall w.1.1).mp w.1.2.1 ⟨i.1 + 1, by have := i.isLt; omega⟩
        exact hw ⟨h0, h2⟩
      · rw [levCount_eq_zero_iff]
        intro i heq
        exact (levCount_eq_zero_iff w.1.1).mp w.1.2.2 ⟨i.1 + 1, by have := i.isLt; omega⟩ heq⟩, by
      refine ⟨by omega, ?_⟩
      obtain ⟨_, hw0⟩ := w.2
      have hne0 : w.1.1 ⟨1, by omega⟩ ≠ 0 := by
        intro h1
        exact (levCount_eq_zero_iff w.1.1).mp w.1.2.2 ⟨0, by omega⟩ (hw0.trans h1.symm)
      have hne2 : w.1.1 ⟨1, by omega⟩ ≠ 2 := by
        intro h1
        exact (avoids13_iff_forall w.1.1).mp w.1.2.1 ⟨0, by omega⟩ ⟨hw0, h1⟩
      have hlt : (w.1.1 ⟨1, by omega⟩ : ℕ) < 3 := (w.1.1 _).isLt
      have h0' : (w.1.1 ⟨1, by omega⟩ : ℕ) ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have h2' : (w.1.1 ⟨1, by omega⟩ : ℕ) ≠ 2 := fun h ↦ hne2 (Fin.ext h)
      exact Fin.ext (by change (w.1.1 ⟨1, by omega⟩ : ℕ) = 1; omega)⟩
  invFun v :=
    ⟨⟨fun i ↦ if h : i.1 = 0 then 0 else v.1.1 ⟨i.1 - 1, by omega⟩, by
      obtain ⟨_, hv0⟩ := v.2
      refine ⟨?_, ?_⟩
      · rw [avoids13_iff_forall]
        intro i ⟨h0, h2⟩
        by_cases hi : i.1 = 0
        · have hi1 : ¬ (i.1 + 1 = 0) := by omega
          simp only [hi1, ↓reduceDIte] at h2
          have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := by
            ext; simp only; omega
          rw [hidx, hv0] at h2
          cases h2
        · have hi1 : ¬ (i.1 + 1 = 0) := by omega
          simp only [hi, hi1, ↓reduceDIte] at h0 h2
          have hv := (avoids13_iff_forall v.1.1).mp v.1.2.1 ⟨i.1 - 1, by have := i.isLt; omega⟩
          have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n - 1)) = ⟨i.1 + 1 - 1, by omega⟩ := by
            ext; simp only; omega
          rw [hidx] at hv
          exact hv ⟨h0, h2⟩
      · rw [levCount_eq_zero_iff]
        intro i heq
        by_cases hi : i.1 = 0
        · simp [hi, hv0] at heq
        · have hi1 : ¬ (i.1 + 1 = 0) := by omega
          simp only [hi, hi1, ↓reduceDIte] at heq
          have hv := (levCount_eq_zero_iff v.1.1).mp v.1.2.2 ⟨i.1 - 1, by have := i.isLt; omega⟩
          have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n - 1)) = ⟨i.1 + 1 - 1, by omega⟩ := by
            ext; simp only; omega
          rw [hidx] at hv
          exact hv heq⟩, ⟨by omega, by simp⟩⟩
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext
    funext i
    dsimp only
    split_ifs with hi
    · obtain ⟨_, hw0⟩ := w.2
      have hidx : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hidx, hw0]
    · have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := by ext; simp only; omega
      rw [hidx]
  right_inv v := by
    apply Subtype.ext; apply Subtype.ext
    funext i
    simp

/-- Partition of $\mathcal{J}_n'$ by first letter (`1`, `2`, `3`): for $n \ge 2$,
$|\mathcal{J}_n'| = 2 |\mathcal{J}_n''| + |\mathcal{J}_{n-1}''|$. -/
theorem card_avoids13NoLev_eq_two_mul_add {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Avoids13NoLev n) =
      2 * Fintype.card (Avoids13NoLevStart2 n) + Fintype.card (Avoids13NoLevStart2 (n - 1)) := by
  have hpos : 0 < n := by omega
  have hpart : Fintype.card (Avoids13NoLev n) =
      Fintype.card (Avoids13NoLevStart1 n) +
      Fintype.card (Avoids13NoLevStart2 n) +
      Fintype.card (Avoids13NoLevStart3 n) := by
    have heq : Avoids13NoLev n ≃
        (Avoids13NoLevStart1 n ⊕ Avoids13NoLevStart2 n) ⊕ Avoids13NoLevStart3 n :=
      { toFun := fun w ↦
          if h0 : w.1 ⟨0, hpos⟩ = 0 then Sum.inl (Sum.inl ⟨w, hpos, h0⟩)
          else if h1 : w.1 ⟨0, hpos⟩ = 1 then Sum.inl (Sum.inr ⟨w, hpos, h1⟩)
          else Sum.inr ⟨w, hpos, by
            have hlt : (w.1 ⟨0, hpos⟩ : ℕ) < 3 := (w.1 _).isLt
            have h0' : (w.1 ⟨0, hpos⟩ : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext h)
            have h1' : (w.1 ⟨0, hpos⟩ : ℕ) ≠ 1 := fun h ↦ h1 (Fin.ext h)
            exact Fin.ext (by omega)⟩
        invFun := fun s ↦
          match s with
          | Sum.inl (Sum.inl w) => w.1
          | Sum.inl (Sum.inr w) => w.1
          | Sum.inr w => w.1
        left_inv := fun w ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with (⟨w, _, h0⟩ | ⟨w, _, h1⟩) | ⟨w, _, h2⟩
          · simp [h0]
          · simp [h1]
          · simp [h2] }
    rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_sum]
  rw [hpart, Fintype.card_congr (stripLeading1Equiv n hn),
    ← Fintype.card_congr (swap23BeforeFirst1Equiv n)]
  omega

/-! ## Square-and-domino tilings $\mathcal{F}_n$ and right-to-left greedy overlining bijection -/

/-- Total length of a list of tiles (`false` = square of length 1, `true` = domino of length 2). -/
def tilingLength (l : List Bool) : ℕ :=
  (l.map fun b ↦ if b then 2 else 1).sum

@[simp]
theorem tilingLength_nil : tilingLength [] = 0 := by
  simp [tilingLength]

@[simp]
theorem tilingLength_cons (b : Bool) (l : List Bool) :
    tilingLength (b :: l) = (if b then 2 else 1) + tilingLength l := by
  simp [tilingLength]

@[simp]
theorem tilingLength_append (l₁ l₂ : List Bool) :
    tilingLength (l₁ ++ l₂) = tilingLength l₁ + tilingLength l₂ := by
  simp [tilingLength]

@[simp]
theorem tilingLength_reverse (l : List Bool) :
    tilingLength l.reverse = tilingLength l := by
  induction l with
  | nil => simp
  | cons b t ih => simp [ih, Nat.add_comm]

/-- The set $\mathcal{F}_n$ of square-and-domino tilings of a $1 \times n$ board
(`false` = square, `true` = domino). -/
abbrev SquareDominoTiling (n : ℕ) : Type :=
  { l : List Bool // tilingLength l = n }

/-- Exhaustive duplicate-free list of all square-and-domino tilings of length `n`. -/
def allTilings : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false]]
  | n + 2 => (allTilings (n + 1)).map (false :: ·) ++ (allTilings n).map (true :: ·)

theorem mem_allTilings_iff : ∀ (n : ℕ) (l : List Bool),
    l ∈ allTilings n ↔ tilingLength l = n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro l
    cases l with
    | nil => simp [allTilings]
    | cons b t =>
      cases b <;> simp [allTilings]
  | one =>
    intro l
    cases l with
    | nil => simp [allTilings]
    | cons b t =>
      cases b with
      | false =>
        cases t with
        | nil => simp [allTilings]
        | cons b' t' =>
          cases b' <;> simp [allTilings]
      | true =>
        simp [allTilings]
        omega
  | more m ih0 ih1 =>
    intro l
    cases l with
    | nil => simp [allTilings]
    | cons b t =>
      cases b with
      | false =>
        simp only [allTilings, List.mem_append, List.mem_map, List.cons.injEq, true_and,
          reduceCtorEq, false_and, exists_eq_right, ih1 t, tilingLength_cons, Bool.false_eq_true,
          ↓reduceIte]
        constructor
        · rintro (h | ⟨_, _, h⟩)
          · omega
          · exact h.elim
        · intro h; left; omega
      | true =>
        simp only [allTilings, List.mem_append, List.mem_map, List.cons.injEq, reduceCtorEq,
          false_and, true_and, exists_eq_right, ih0 t, tilingLength_cons, ↓reduceIte]
        constructor
        · rintro (⟨_, _, h⟩ | h)
          · exact h.elim
          · omega
        · intro h; right; omega

private theorem nodup_allTilings : ∀ n : ℕ, (allTilings n).Nodup := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [allTilings]
  | one => simp [allTilings]
  | more m ih0 ih1 =>
    rw [allTilings, List.nodup_append]
    refine ⟨ih1.map (fun _ _ h ↦ (List.cons.inj h).2),
      ih0.map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    simp

private theorem length_allTilings : ∀ n : ℕ, (allTilings n).length = Nat.fib (n + 1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih0 ih1 =>
    simp only [allTilings, List.length_append, List.length_map, ih1, ih0,
      show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two]
    omega

instance (n : ℕ) : Fintype (SquareDominoTiling n) where
  elems := ((allTilings n).pmap (fun l h ↦ ⟨l, (mem_allTilings_iff n l).mp h⟩)
    (fun _ h ↦ h)).toFinset
  complete x := by
    simp only [List.mem_toFinset, List.mem_pmap]
    exact ⟨x.1, (mem_allTilings_iff n x.1).mpr x.2, rfl⟩

/-- Classical tiling interpretation of Fibonacci numbers: $|\mathcal{F}_n| = F_{n+1}$. -/
theorem card_squareDominoTiling (n : ℕ) :
    Fintype.card (SquareDominoTiling n) = Nat.fib (n + 1) := by
  have hnodup :
      ((allTilings n).pmap (fun l h ↦ (⟨l, (mem_allTilings_iff n l).mp h⟩ : SquareDominoTiling n))
        (fun _ h ↦ h)).Nodup :=
    List.Nodup.pmap (fun _ _ _ _ h ↦ congrArg Subtype.val h) (nodup_allTilings n)
  change ((allTilings n).pmap
    (fun l h ↦ (⟨l, (mem_allTilings_iff n l).mp h⟩ : SquareDominoTiling n))
    (fun _ h ↦ h)).toFinset.card = Nat.fib (n + 1)
  rw [List.toFinset_card_of_nodup hnodup, List.length_pmap, length_allTilings]

/-- Right-to-left greedy overlining scanner applied to a reversed $3$-ary word: matches disjoint
occurrences of `2-1` (0-indexed `1-0`) and `3-2` (0-indexed `2-1`) as dominoes (`true`), and
unmatched letters as squares (`false`). -/
def greedyScanRev : List (Fin 3) → List Bool
  | [] => []
  | [_] => [false]
  | a :: b :: rest =>
    if (b = 1 ∧ a = 0) ∨ (b = 2 ∧ a = 1) then
      true :: greedyScanRev rest
    else
      false :: greedyScanRev (b :: rest)

/-- Right-to-left greedy overlining map from $3$-ary word lists to square-and-domino tilings. -/
def greedyOverline (l : List (Fin 3)) : List Bool :=
  (greedyScanRev l.reverse).reverse

private theorem tilingLength_greedyScanRev (l : List (Fin 3)) :
    tilingLength (greedyScanRev l) = l.length := by
  induction l using greedyScanRev.induct with
  | case1 => simp [greedyScanRev]
  | case2 _ => simp [greedyScanRev]
  | case3 a b rest h ih =>
    simp [greedyScanRev, h, ih]
    omega
  | case4 a b rest h ih =>
    simp [greedyScanRev, h, ih]
    omega

private theorem tilingLength_greedyOverline (l : List (Fin 3)) :
    tilingLength (greedyOverline l) = l.length := by
  rw [greedyOverline, tilingLength_reverse, tilingLength_greedyScanRev, List.length_reverse]

private def nextSquareLetter : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def extendWordList (acc : List (Fin 3)) (b : Bool) : List (Fin 3) :=
  match acc.getLast? with
  | none => if b then [1, 0] else [1]
  | some a =>
    if b then acc ++ (if a = 1 then [2, 1] else [1, 0])
    else acc ++ [nextSquareLetter a]

/-- Inverse of `greedyOverline`: reconstruct a word list in $\mathcal{J}_n''$ from a
square-and-domino tiling in $\mathcal{F}_n$. -/
def wordListOfTiling (t : List Bool) : List (Fin 3) :=
  t.foldl extendWordList []

private def ValidJ2List (l : List (Fin 3)) : Prop :=
  l.head? = some 1 ∧
  ∀ i : ℕ, ∀ h : i + 1 < l.length,
    l[i] ≠ l[i + 1] ∧ ¬ (l[i] = 0 ∧ l[i + 1] = 2)

private theorem validJ2List_append_one {l : List (Fin 3)} {a x : Fin 3}
    (hl : ValidJ2List l) (hlast : l.getLast? = some a)
    (hne : a ≠ x) (h13 : ¬ (a = 0 ∧ x = 2)) :
    ValidJ2List (l ++ [x]) := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  refine ⟨?_, fun i hi ↦ ?_⟩
  · cases ys with
    | nil => simpa using hl.1
    | cons c cs => simpa using hl.1
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i + 1 < (ys ++ [a]).length
    · have hi' : i < (ys ++ [a]).length := by omega
      rw [List.getElem_append_left hi', List.getElem_append_left hilt]
      exact hl.2 i hilt
    · have hieq : i = ys.length := by simp at hi hilt; omega
      subst hieq
      have h1 : ((ys ++ [a]) ++ [x])[ys.length]'(by simp) = a := by
        rw [List.getElem_append_left (by simp)]; simp
      have h2 : ((ys ++ [a]) ++ [x])[ys.length + 1]'(by simp) = x := by
        rw [List.getElem_append_right (by simp)]
        simp
      rw [h1, h2]
      exact ⟨hne, h13⟩

private theorem extendWordList_preserves {l : List (Fin 3)} (hl : l = [] ∨ ValidJ2List l)
    (b : Bool) :
    ValidJ2List (extendWordList l b) ∧
    (extendWordList l b).length = l.length + (if b then 2 else 1) ∧
    greedyScanRev (extendWordList l b).reverse = b :: greedyScanRev l.reverse := by
  rcases hl with rfl | hl
  · cases b with
    | false =>
      refine ⟨⟨rfl, fun i hi ↦ by simp [extendWordList] at hi⟩, by simp [extendWordList], by
        simp [extendWordList, greedyScanRev]⟩
    | true =>
      refine ⟨⟨rfl, fun i hi ↦ ?_⟩, by simp [extendWordList], by
        simp [extendWordList, greedyScanRev]⟩
      simp only [extendWordList, List.getLast?_nil, ↓reduceIte, List.length_cons,
        List.length_nil] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0
      simp
  · have hne : l ≠ [] := by intro h; simp [ValidJ2List, h] at hl
    obtain ⟨a, ha⟩ : ∃ a, l.getLast? = some a := Option.ne_none_iff_exists'.mp (by simp [hne])
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp ha
    cases b with
    | false =>
      have hval : ValidJ2List (l ++ [nextSquareLetter a]) :=
        validJ2List_append_one hl ha
          (by fin_cases a <;> decide) (by fin_cases a <;> decide)
      refine ⟨by simpa [extendWordList, ha] using hval,
        by simp [extendWordList, ha], ?_⟩
      simp only [extendWordList, ha, Bool.false_eq_true, ↓reduceIte, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      rw [hys, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      have hnot : ¬ ((a = 1 ∧ nextSquareLetter a = 0) ∨ (a = 2 ∧ nextSquareLetter a = 1)) := by
        fin_cases a <;> decide
      simp [greedyScanRev, hnot]
    | true =>
      by_cases ha1 : a = 1
      · subst ha1
        have hstep1 : ValidJ2List (l ++ [2]) :=
          validJ2List_append_one hl ha (by decide) (by decide)
        have hstep2 : ValidJ2List ((l ++ [2]) ++ [1]) :=
          validJ2List_append_one (a := 2) hstep1 (by simp) (by decide) (by decide)
        refine ⟨by simpa [extendWordList, ha, List.append_assoc] using hstep2,
          by simp [extendWordList, ha], ?_⟩
        simp [extendWordList, ha, greedyScanRev]
      · have hstep1 : ValidJ2List (l ++ [1]) :=
          validJ2List_append_one hl ha ha1 (fun h ↦ absurd h.2 (by decide))
        have hstep2 : ValidJ2List ((l ++ [1]) ++ [0]) :=
          validJ2List_append_one (a := 1) hstep1 (by simp) (by decide) (by decide)
        refine ⟨by simpa [extendWordList, ha, ha1, List.append_assoc] using hstep2,
          by simp [extendWordList, ha, ha1], ?_⟩
        simp [extendWordList, ha, ha1, greedyScanRev]

private theorem wordListOfTiling_props (t : List Bool) (ht : t ≠ []) :
    ValidJ2List (wordListOfTiling t) ∧
    (wordListOfTiling t).length = tilingLength t ∧
    greedyOverline (wordListOfTiling t) = t := by
  have hmain : ∀ l : List Bool,
      (l = [] ∨ ValidJ2List (wordListOfTiling l)) ∧
      (wordListOfTiling l).length = tilingLength l ∧
      greedyScanRev (wordListOfTiling l).reverse = l.reverse := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp [wordListOfTiling, greedyScanRev]
    | append_singleton xs b ih =>
      have hxs : wordListOfTiling xs = [] ∨ ValidJ2List (wordListOfTiling xs) := by
        rcases ih.1 with rfl | hv
        · exact Or.inl rfl
        · exact Or.inr hv
      have hext := extendWordList_preserves hxs b
      have hfold : wordListOfTiling (xs ++ [b]) = extendWordList (wordListOfTiling xs) b := by
        simp [wordListOfTiling]
      rw [hfold]
      refine ⟨Or.inr hext.1, ?_, ?_⟩
      · rw [hext.2.1, ih.2.1, tilingLength_append, tilingLength_cons, tilingLength_nil, add_zero]
      · rw [hext.2.2, ih.2.2, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append]
  have hm := hmain t
  refine ⟨hm.1.resolve_left ht, hm.2.1, ?_⟩
  rw [greedyOverline, hm.2.2, List.reverse_reverse]

private theorem validJ2List_prefix {l₁ l₂ : List (Fin 3)} (h : ValidJ2List (l₁ ++ l₂))
    (hne : l₁ ≠ []) : ValidJ2List l₁ := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · cases l₁ with
    | nil => exact absurd rfl hne
    | cons c cs => simpa using h.1
  · have hi' : i + 1 < (l₁ ++ l₂).length := by simp; omega
    have hstep := h.2 i hi'
    rwa [List.getElem_append_left (by omega), List.getElem_append_left hi] at hstep

private theorem wordListOfTiling_greedyOverline :
    ∀ n : ℕ, ∀ l : List (Fin 3), l.length = n → ValidJ2List l →
      wordListOfTiling (greedyOverline l) = l := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro l hlen hval
    cases m with
    | zero =>
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero hlen
      simp [ValidJ2List, hl0] at hval
    | succ r =>
      cases r with
      | zero =>
        cases l with
        | nil => simp at hlen
        | cons a t =>
          cases t with
          | nil =>
            have ha : a = 1 := Option.some.inj hval.1
            subst ha
            decide
          | cons _ _ => simp at hlen
      | succ s =>
        obtain ⟨pref, b, a, hdecomp⟩ : ∃ (pref : List (Fin 3)) (b a : Fin 3),
            l = pref ++ [b, a] := by
          match hrev : l.reverse with
          | [] =>
            have := congrArg List.length hrev; simp [hlen] at this
          | [_] =>
            have := congrArg List.length hrev; simp [hlen] at this
          | a :: b :: rest =>
            refine ⟨rest.reverse, b, a, ?_⟩
            have := congrArg List.reverse hrev
            simpa [List.append_assoc] using this
        subst hdecomp
        have hrev : (pref ++ [b, a]).reverse = a :: b :: pref.reverse := by simp
        have hadj := hval.2 pref.length (by simp)
        have hget1 : (pref ++ [b, a])[pref.length]'(by simp) = b := by
          rw [List.getElem_append_right (le_refl _)]; simp
        have hget2 : (pref ++ [b, a])[pref.length + 1]'(by simp) = a := by
          rw [List.getElem_append_right (by omega)]
          have : pref.length + 1 - pref.length = 1 := by omega
          simp [this]
        rw [hget1, hget2] at hadj
        by_cases hdom : (b = 1 ∧ a = 0) ∨ (b = 2 ∧ a = 1)
        · have hgo : greedyOverline (pref ++ [b, a]) = greedyOverline pref ++ [true] := by
            simp [greedyOverline, hrev, greedyScanRev, hdom]
          rw [hgo, wordListOfTiling, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change extendWordList (wordListOfTiling (greedyOverline pref)) true = pref ++ [b, a]
          cases pref with
          | nil =>
            simp only [List.nil_append, ValidJ2List, List.head?_cons, Option.some.injEq] at hval
            have hb : b = 1 := hval.1
            have ha : a = 0 := by rcases hdom with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
            subst hb; subst ha
            rfl
          | cons c cs =>
            have hpval : ValidJ2List (c :: cs) :=
              validJ2List_prefix hval (List.cons_ne_nil c cs)
            have hplen : (c :: cs).length < s + 2 := by
              have hlen' : (c :: cs).length + 2 = s + 2 := by simpa using hlen
              omega
            rw [ih (c :: cs).length hplen (c :: cs) rfl hpval]
            obtain ⟨x, hx⟩ : ∃ x, (c :: cs).getLast? = some x :=
              Option.ne_none_iff_exists'.mp (by simp)
            obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hx
            have hxb := hval.2 ys.length (by rw [hys]; simp)
            have hgx : ((c :: cs) ++ [b, a])[ys.length]'(by rw [hys]; simp) = x := by
              simp [hys]
            have hgb : ((c :: cs) ++ [b, a])[ys.length + 1]'(by rw [hys]; simp) = b := by
              simp [hys]
            rw [hgx, hgb] at hxb
            simp only [extendWordList, hx, ↓reduceIte]
            rcases hdom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hx1 : x ≠ 1 := hxb.1
              simp [hx1]
            · have hx1 : x = 1 := by
                have hlt : x.1 < 3 := x.isLt
                have hne0 : x ≠ 0 := fun h ↦ hxb.2 ⟨h, rfl⟩
                have hne2 : x ≠ 2 := hxb.1
                have h0' : x.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
                have h2' : x.1 ≠ 2 := fun h ↦ hne2 (Fin.ext h)
                exact Fin.ext (by omega)
              simp [hx1]
        · have hgo : greedyOverline (pref ++ [b, a]) =
              greedyOverline (pref ++ [b]) ++ [false] := by
            simp [greedyOverline, hrev, greedyScanRev, hdom]
          rw [hgo, wordListOfTiling, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change extendWordList (wordListOfTiling (greedyOverline (pref ++ [b]))) false =
            pref ++ [b, a]
          have hpb_val : ValidJ2List (pref ++ [b]) :=
            validJ2List_prefix (by simpa [List.append_assoc] using hval) (by simp)
          have hpb_len : (pref ++ [b]).length < s + 2 := by
            have hlen' : pref.length + 2 = s + 2 := by simpa using hlen
            simp; omega
          rw [ih (pref ++ [b]).length hpb_len (pref ++ [b]) rfl hpb_val]
          have ha_eq : a = nextSquareLetter b := by
            fin_cases b <;> fin_cases a <;> simp_all [nextSquareLetter]
          simp [extendWordList, ha_eq, List.append_assoc]

private theorem validJ2List_ofFn_iff {n : ℕ} (hn : 1 ≤ n) (w : Word 3 n) :
    ValidJ2List (List.ofFn w) ↔ (Avoids13 w ∧ levCount w = 0) ∧ w ⟨0, by omega⟩ = 1 := by
  rw [avoids13_iff_forall, levCount_eq_zero_iff]
  constructor
  · intro ⟨hhead, hadj⟩
    have hw0 : w ⟨0, by omega⟩ = 1 := by
      have h0 : (List.ofFn w).head? = some (w ⟨0, by omega⟩) := by
        cases n with
        | zero => omega
        | succ m => simp [List.ofFn_succ]
      rw [h0] at hhead
      exact Option.some.inj hhead
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, hw0⟩
    · have hi : i.1 + 1 < (List.ofFn w).length := by simp; omega
      simpa using (hadj i.1 hi).2
    · have hi : i.1 + 1 < (List.ofFn w).length := by simp; omega
      simpa using (hadj i.1 hi).1
  · rintro ⟨⟨h13, hlev⟩, hw0⟩
    refine ⟨?_, fun i hi ↦ ?_⟩
    · cases n with
      | zero => omega
      | succ m => simpa [List.ofFn_succ] using hw0
    · simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      exact ⟨hlev ⟨i, by omega⟩, h13 ⟨i, by omega⟩⟩

/-- Explicit right-to-left greedy overlining bijection (Section 6, Proof of Corollary 3.4):
$\mathcal{J}_n'' \simeq \mathcal{F}_n$ for all $n \ge 1$. -/
def avoids13NoLevStart2EquivTiling (n : ℕ) (hn : 1 ≤ n) :
    Avoids13NoLevStart2 n ≃ SquareDominoTiling n where
  toFun w := ⟨greedyOverline (List.ofFn w.1.1), by
    rw [tilingLength_greedyOverline, List.length_ofFn]⟩
  invFun t :=
    have ht_ne : t.1 ≠ [] := by intro h; have ht2 := t.2; rw [h] at ht2; simp at ht2; omega
    have hprops := wordListOfTiling_props t.1 ht_ne
    have hlen : (wordListOfTiling t.1).length = n := hprops.2.1.trans t.2
    let w : Word 3 n := fun i ↦ (wordListOfTiling t.1)[i.1]'(by omega)
    have hofFn : List.ofFn w = wordListOfTiling t.1 := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi _; simp [w]
    have hv := (validJ2List_ofFn_iff hn w).mp (by rw [hofFn]; exact hprops.1)
    ⟨⟨w, hv.1⟩, by omega, hv.2⟩
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext
    funext i
    dsimp only
    obtain ⟨_, hw0⟩ := w.2
    have hval : ValidJ2List (List.ofFn w.1.1) :=
      (validJ2List_ofFn_iff hn w.1.1).mpr ⟨w.1.2, hw0⟩
    have hrec := wordListOfTiling_greedyOverline n (List.ofFn w.1.1) (List.length_ofFn) hval
    have hget := congrArg (fun l : List (Fin 3) ↦ l[i.1]?) hrec
    have h1 : (wordListOfTiling (greedyOverline (List.ofFn w.1.1)))[i.1]? =
        some ((wordListOfTiling (greedyOverline (List.ofFn w.1.1)))[i.1]'(by
          rw [hrec, List.length_ofFn]; exact i.isLt)) :=
      List.getElem?_eq_getElem _
    have h2 : (List.ofFn w.1.1)[i.1]? = some (w.1.1 i) := by
      rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
    rw [h1, h2] at hget
    exact Option.some.inj hget
  right_inv t := by
    apply Subtype.ext
    dsimp only
    have ht_ne : t.1 ≠ [] := by intro h; have ht2 := t.2; rw [h] at ht2; simp at ht2; omega
    have hprops := wordListOfTiling_props t.1 ht_ne
    have hlen : (wordListOfTiling t.1).length = n := hprops.2.1.trans t.2
    have hofFn : List.ofFn (fun i : Fin n ↦ (wordListOfTiling t.1)[i.1]'(by omega)) =
        wordListOfTiling t.1 := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi _; simp
    rw [hofFn]
    exact hprops.2.2

/-- Combinatorial proof of Corollary 3.4, first part: $|\mathcal{J}_n'| = F_{n+3}$ for $n \ge 1$. -/
theorem card_avoids13_no_lev_comb {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ levCount w = 0)).card =
      Nat.fib (n + 3) := by
  rw [← Fintype.card_subtype]
  match n with
  | 0 => omega
  | 1 =>
    have hcard : Fintype.card (Avoids13NoLev 1) = 3 := by
      rw [Fintype.card_subtype]
      have hall : (Finset.univ.filter fun w : Word 3 1 ↦ Avoids13 w ∧ levCount w = 0) =
          Finset.univ := by
        rw [Finset.filter_true_of_mem]
        intro w _
        exact ⟨by rw [avoids13_def]; exact ascDiffCount_one 2 w, levCount_one w⟩
      rw [hall, Finset.card_univ]
      change Fintype.card (Fin 1 → Fin 3) = 3
      simp
    rw [hcard]
    decide
  | m + 2 =>
    rw [card_avoids13NoLev_eq_two_mul_add (by omega),
      show m + 2 - 1 = m + 1 by omega,
      Fintype.card_congr (avoids13NoLevStart2EquivTiling (m + 2) (by omega)),
      Fintype.card_congr (avoids13NoLevStart2EquivTiling (m + 1) (by omega)),
      card_squareDominoTiling, card_squareDominoTiling]
    have h1 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    have h2 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
    rw [show m + 2 + 3 = m + 5 by omega, show m + 2 + 1 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega]
    omega

/-! ## Words in $\mathcal{J}_n$ with no ascents: weakly decreasing $3$-ary words -/

private theorem avoids13_no_asc_iff_antitone {n : ℕ} (w : Word 3 n) :
    (Avoids13 w ∧ ascCount w = 0) ↔ Antitone w := by
  constructor
  · rintro ⟨_, hasc⟩ i j hij
    have hij' : i.1 ≤ j.1 := hij
    have hstep := (ascCount_eq_zero_iff w).mp hasc
    have hind : ∀ d : ℕ, ∀ (hi : i.1 + d < n),
        (w ⟨i.1 + d, hi⟩ : ℕ) ≤ (w i : ℕ) := by
      intro d
      induction d with
      | zero => intro hi; exact le_refl _
      | succ r ih =>
        intro hi
        exact le_trans (hstep ⟨i.1 + r, by omega⟩) (ih (by omega))
    have hval := hind (j.1 - i.1) (by omega)
    have hidx : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j := Fin.ext (by simp only; omega)
    rw [hidx] at hval
    exact hval
  · intro hant
    refine ⟨?_, ?_⟩
    · rw [avoids13_iff_forall]
      intro i ⟨h0, h2⟩
      have hle : w ⟨i.1 + 1, by omega⟩ ≤ w ⟨i.1, by omega⟩ := hant (by simp [Fin.le_def])
      rw [h0, h2] at hle
      exact absurd hle (by decide)
    · rw [ascCount_eq_zero_iff]
      intro i
      exact hant (by simp [Fin.le_def])

private theorem card_filter_lt_fin (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
  conv_rhs => rw [← Finset.card_fin k]
  refine (Finset.card_bij (fun (t : Fin k) _ ↦ (⟨t.1, by have := t.isLt; omega⟩ : Fin n))
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)).symm

private theorem card_filter_le_fin (n k : ℕ) (hk : k < n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ k).card = k + 1 := by
  have h : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ k) =
      Finset.univ.filter fun j : Fin n ↦ j.1 < k + 1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h, card_filter_lt_fin n (k + 1) (by omega)]

/-- Combinatorial proof of Corollary 3.4, second part: members of $\mathcal{J}_n$ with no ascents
are precisely the weakly decreasing $3$-ary words of length $n$, enumerated by $\binom{n+2}{2}$
via the stars-and-bars bijection with $2$-element subsets of $\mathrm{Fin}(n+2)$. -/
theorem card_avoids13_no_asc_comb (n : ℕ) :
    (Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ ascCount w = 0)).card =
      (n + 2).choose 2 := by
  have hpow : (Finset.powersetCard 2 (Finset.univ : Finset (Fin (n + 2)))).card =
      (n + 2).choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  let c2 (w : Word 3 n) : ℕ := (Finset.univ.filter fun i : Fin n ↦ w i = 2).card
  let c1 (w : Word 3 n) : ℕ := (Finset.univ.filter fun i : Fin n ↦ w i = 1).card
  have hc_le : ∀ w : Word 3 n, c2 w + c1 w ≤ n := by
    intro w
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ w i = 2)
        (Finset.univ.filter fun i : Fin n ↦ w i = 1) :=
      Finset.disjoint_filter.mpr fun _ _ h2 h1 ↦ by rw [h2] at h1; cases h1
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hant_char : ∀ w : Word 3 n, Antitone w → ∀ i : Fin n,
      w i = if i.1 < c2 w then 2 else if i.1 < c2 w + c1 w then 1 else 0 := by
    intro w hant i
    have hS2 : (Finset.univ.filter fun j : Fin n ↦ w j = 2) =
        Finset.univ.filter fun j : Fin n ↦ j.1 < c2 w := by
      have hdown : ∀ a b : Fin n, a ≤ b → w b = 2 → w a = 2 := by
        intro a b hab hb
        have hle := hant hab
        rw [hb] at hle
        have hlt : (w a : ℕ) < 3 := (w a).isLt
        exact Fin.ext (by change 2 ≤ (w a : ℕ) at hle; omega)
      by_contra hne
      have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ w j = 2).card =
          (Finset.univ.filter fun j : Fin n ↦ j.1 < c2 w).card := by
        rw [card_filter_lt_fin n (c2 w) (by have := hc_le w; omega)]
      have hnot_sub : ¬ ((Finset.univ.filter fun j : Fin n ↦ w j = 2) ⊆
          Finset.univ.filter fun j : Fin n ↦ j.1 < c2 w) := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨j, hj2, hjnot⟩ := hnot_sub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj2 hjnot
      have hsub2 : (Finset.univ.filter fun a : Fin n ↦ a.1 ≤ j.1) ⊆
          Finset.univ.filter fun a : Fin n ↦ w a = 2 := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact hdown a j ha hj2
      have hcard_le : j.1 + 1 ≤ c2 w := by
        rw [← card_filter_le_fin n j.1 j.isLt]
        exact Finset.card_le_card hsub2
      omega
    have hS12 : (Finset.univ.filter fun j : Fin n ↦ 1 ≤ (w j : ℕ)) =
        Finset.univ.filter fun j : Fin n ↦ j.1 < c2 w + c1 w := by
      have hcard12 : (Finset.univ.filter fun j : Fin n ↦ 1 ≤ (w j : ℕ)).card = c2 w + c1 w := by
        have hdisj : Disjoint
            (Finset.univ.filter fun j : Fin n ↦ w j = 2)
            (Finset.univ.filter fun j : Fin n ↦ w j = 1) :=
          Finset.disjoint_filter.mpr fun _ _ h2 h1 ↦ by rw [h2] at h1; cases h1
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        have hlt : (w j : ℕ) < 3 := (w j).isLt
        constructor
        · intro h1
          by_cases h2 : (w j : ℕ) = 2
          · exact Or.inl (Fin.ext h2)
          · exact Or.inr (Fin.ext (by omega))
        · rintro (h | h) <;> simp [h]
      have hdown : ∀ a b : Fin n, a ≤ b → 1 ≤ (w b : ℕ) → 1 ≤ (w a : ℕ) := by
        intro a b hab hb
        exact le_trans hb (hant hab)
      by_contra hne
      have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ 1 ≤ (w j : ℕ)).card =
          (Finset.univ.filter fun j : Fin n ↦ j.1 < c2 w + c1 w).card := by
        rw [hcard12, card_filter_lt_fin n (c2 w + c1 w) (hc_le w)]
      have hnot_sub : ¬ ((Finset.univ.filter fun j : Fin n ↦ 1 ≤ (w j : ℕ)) ⊆
          Finset.univ.filter fun j : Fin n ↦ j.1 < c2 w + c1 w) := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨j, hj1, hjnot⟩ := hnot_sub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj1 hjnot
      have hsub2 : (Finset.univ.filter fun a : Fin n ↦ a.1 ≤ j.1) ⊆
          Finset.univ.filter fun a : Fin n ↦ 1 ≤ (w a : ℕ) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact hdown a j ha hj1
      have hcard_le : j.1 + 1 ≤ c2 w + c1 w := by
        rw [← card_filter_le_fin n j.1 j.isLt, ← hcard12]
        exact Finset.card_le_card hsub2
      omega
    have hmem2 : w i = 2 ↔ i.1 < c2 w := by
      have := Finset.ext_iff.mp hS2 i
      simpa using this
    have hmem12 : 1 ≤ (w i : ℕ) ↔ i.1 < c2 w + c1 w := by
      have := Finset.ext_iff.mp hS12 i
      simpa using this
    split_ifs with h1 h2
    · exact hmem2.mpr h1
    · have hge1 := hmem12.mpr h2
      have hne2 : w i ≠ 2 := fun h ↦ h1 (hmem2.mp h)
      have hlt : (w i : ℕ) < 3 := (w i).isLt
      have hne2' : (w i : ℕ) ≠ 2 := fun h ↦ hne2 (Fin.ext h)
      exact Fin.ext (by omega)
    · have hlt1 : ¬ 1 ≤ (w i : ℕ) := fun h ↦ h2 (hmem12.mp h)
      exact Fin.ext (by omega)
  refine Finset.card_bij
    (fun w _ ↦ ({⟨c2 w, by have := hc_le w; omega⟩,
                 ⟨c2 w + c1 w + 1, by have := hc_le w; omega⟩} : Finset (Fin (n + 2))))
    ?_ ?_ ?_
  · intro w _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_pair]
    intro heq
    have := congrArg Fin.val heq
    simp only at this
    omega
  · intro w₁ hw₁ w₂ hw₂ heq
    have hant1 := (avoids13_no_asc_iff_antitone w₁).mp (Finset.mem_filter.mp hw₁).2
    have hant2 := (avoids13_no_asc_iff_antitone w₂).mp (Finset.mem_filter.mp hw₂).2
    have hpair : c2 w₁ = c2 w₂ ∧ c2 w₁ + c1 w₁ = c2 w₂ + c1 w₂ := by
      have hmem1 : (⟨c2 w₁, by have := hc_le w₁; omega⟩ : Fin (n + 2)) ∈
          ({⟨c2 w₂, by have := hc_le w₂; omega⟩,
            ⟨c2 w₂ + c1 w₂ + 1, by have := hc_le w₂; omega⟩} : Finset (Fin (n + 2))) := by
        rw [← heq]; simp
      have hmem2 : (⟨c2 w₁ + c1 w₁ + 1, by have := hc_le w₁; omega⟩ : Fin (n + 2)) ∈
          ({⟨c2 w₂, by have := hc_le w₂; omega⟩,
            ⟨c2 w₂ + c1 w₂ + 1, by have := hc_le w₂; omega⟩} : Finset (Fin (n + 2))) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem1 hmem2
      omega
    funext i
    rw [hant_char w₁ hant1 i, hant_char w₂ hant2 i, hpair.2, hpair.1]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
    have hlt_or : a < b ∨ b < a := lt_or_gt_of_ne hab
    suffices hord : ∀ x y : Fin (n + 2), x < y →
        ∃ w ∈ Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ ascCount w = 0),
          ({⟨c2 w, by have := hc_le w; omega⟩,
            ⟨c2 w + c1 w + 1, by have := hc_le w; omega⟩} : Finset (Fin (n + 2))) = {x, y} by
      rcases hlt_or with hlt | hgt
      · obtain ⟨w, hw, heq⟩ := hord a b hlt
        exact ⟨w, hw, heq⟩
      · obtain ⟨w, hw, heq⟩ := hord b a hgt
        exact ⟨w, hw, heq.trans (Finset.pair_comm b a)⟩
    intro a b hlt
    let w : Word 3 n := fun i ↦ if i.1 < a.1 then 2 else if i.1 < b.1 - 1 then 1 else 0
    have hant : Antitone w := by
      intro i j hij
      dsimp only [w]
      have hij' : i.1 ≤ j.1 := hij
      split_ifs <;> first | exact le_refl _ | decide | omega
    have hc2 : c2 w = a.1 := by
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ w i = 2) =
          Finset.univ.filter fun i : Fin n ↦ i.1 < a.1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
        split_ifs with h1 h2 <;> simp [h1]
      change (Finset.univ.filter fun i : Fin n ↦ w i = 2).card = a.1
      rw [hfilt, card_filter_lt_fin n a.1 (by omega)]
    have hc1 : c1 w = b.1 - 1 - a.1 := by
      have hb_le : b.1 - 1 ≤ n := by omega
      change (Finset.univ.filter fun i : Fin n ↦ w i = 1).card = b.1 - 1 - a.1
      conv_rhs => rw [← Finset.card_fin (b.1 - 1 - a.1)]
      refine (Finset.card_bij (fun (t : Fin (b.1 - 1 - a.1)) _ ↦
          (⟨a.1 + t.1, by have := t.isLt; omega⟩ : Fin n))
        (fun t _ ↦ by
          have ht := t.isLt
          have h1 : ¬ (a.1 + t.1 < a.1) := by omega
          have h2 : a.1 + t.1 < b.1 - 1 := by omega
          simp [w, h1, h2])
        (fun _ _ _ _ h ↦ by have := Fin.mk.inj h; ext; omega)
        (fun i hi ↦ ?_)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hi
      have hbounds : a.1 ≤ i.1 ∧ i.1 < b.1 - 1 := by
        by_contra hnot
        split_ifs at hi <;> omega
      exact ⟨⟨i.1 - a.1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (avoids13_no_asc_iff_antitone w).mpr hant⟩,
      ?_⟩
    have ha_eq : (⟨c2 w, by have := hc_le w; omega⟩ : Fin (n + 2)) = a := Fin.ext hc2
    have hb_eq : (⟨c2 w + c1 w + 1, by have := hc_le w; omega⟩ : Fin (n + 2)) = b :=
      Fin.ext (by simp only; omega)
    rw [ha_eq, hb_eq]

end Papers.arxiv_2504_03013
