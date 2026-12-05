module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matjaž Konvalinka, T. Kyle Petersen, "The
   Eulerian numbers can D.I.E", arXiv:2511.19076, https://arxiv.org/abs/2511.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# D.I.E. Sign-Reversing Involutions, Permutation Descents, and Eulerian Numbers

Foundational definitions and identities for Konvalinka and Petersen, *The Eulerian numbers can
D.I.E.* (`arXiv:2511.19076`, Introduction):
- The Describe–Involution–Exception (D.I.E.) sign-reversing involution principle for integer-valued
  signed sums over finite types (`die_sum_eq_fixed`, `die_sum_neg_one_pow_eq_fixed`).
- Permutation descent sets (`descents`), descent counts (`des`), and Eulerian numbers
  $\langle \begin{smallmatrix} n \\ k \end{smallmatrix} \rangle$ (`eulerianNumber`), together
  with boundary values, total sum $n!$, small table values, and the Stirling–factorial recurrence
  `stirlingSecond_succ_succ_mul_factorial`.

## Main declarations

- `Papers.«arxiv-2511.19076».die_sum_eq_fixed`,
  `Papers.«arxiv-2511.19076».die_sum_neg_one_pow_eq_fixed`: general D.I.E. sign-reversing
  involution lemmas over finite types.
- `Papers.«arxiv-2511.19076».posLeft`, `Papers.«arxiv-2511.19076».posRight`,
  `Papers.«arxiv-2511.19076».descents`, `Papers.«arxiv-2511.19076».des`,
  `Papers.«arxiv-2511.19076».eulerianNumber`: permutation descents and Eulerian numbers.
- `Papers.«arxiv-2511.19076».sum_eulerianNumber_eq_factorial`,
  `Papers.«arxiv-2511.19076».stirlingSecond_succ_succ_mul_factorial`: row-sum and
  Stirling–factorial identities.

## Source correspondence

Compiled source `EulerianDIE_arxiv.tex` (`arXiv:2511.19076`):
- Introduction (lines 61–81, Table `tab:Eul`): `descents`, `des`, `eulerianNumber`,
  `die_sum_eq_fixed`, `die_sum_neg_one_pow_eq_fixed`, `eulerianNumber_three_zero`,
  `eulerianNumber_three_one`, `eulerianNumber_three_two`, `eulerianNumber_five_two`.
- Section 2.4 (`\eqref{eq:fiDelta}`, lines 839–843): `stirlingSecond_succ_succ_mul_factorial`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19076

open scoped Finset

/-! ### 1. The D.I.E. (Describe–Involution–Exception) Sign-Reversing Involution Principle -/

section DIE

/-- **D.I.E. (Describe–Involution–Exception) Principle**: if `ι : α → α` is an involution on a
finite type `α` that negates `w : α → ℤ` on every non-fixed element (`ι x ≠ x → w (ι x) = -w x`),
then the sum of `w` over `α` reduces to the sum over the fixed-point exceptions `{x | ι x = x}`. -/
theorem die_sum_eq_fixed {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℤ) (ι : α → α)
    (hinv : Function.Involutive ι) (hneg : ∀ x : α, ι x ≠ x → w (ι x) = -w x) :
    ∑ x : α, w x = ∑ x ∈ Finset.univ.filter (fun x ↦ ι x = x), w x := by
  let fixSet : Finset α := Finset.univ.filter (fun x ↦ ι x = x)
  let moveSet : Finset α := Finset.univ.filter (fun x ↦ ¬ ι x = x)
  have hsplit : ∑ x : α, w x = ∑ x ∈ fixSet, w x + ∑ x ∈ moveSet, w x := by
    simpa [fixSet, moveSet] using
      (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x ↦ ι x = x) w).symm
  have hmove_bij : ∑ x ∈ moveSet, w x = ∑ x ∈ moveSet, w (ι x) := by
    refine Finset.sum_bij (fun x _ ↦ ι x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [moveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun hfix ↦ hx (hfix.symm.trans (hinv x))
    · intro x₁ _ x₂ _ h
      exact hinv.injective h
    · intro y hy
      refine ⟨ι y, ?_, hinv y⟩
      simp only [moveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact fun hfix ↦ hy (hfix.symm.trans (hinv y))
    · intro a _
      exact congrArg w (hinv a).symm
  have hmove_neg : ∑ x ∈ moveSet, w (ι x) = -∑ x ∈ moveSet, w x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxne : ι x ≠ x := (Finset.mem_filter.mp hx).2
    exact hneg x hxne
  have hmove_zero : ∑ x ∈ moveSet, w x = 0 := by
    linarith [hmove_bij, hmove_neg]
  rw [hsplit, hmove_zero, add_zero]

/-- Parity form of the D.I.E. principle: if `ι : α → α` is an involution on a finite type `α` that
flips the parity of `sgn : α → ℕ` on every non-fixed element, then
`∑ x : α, (-1 : ℤ) ^ sgn x = ∑ x ∈ Finset.univ.filter (fun x ↦ ι x = x), (-1 : ℤ) ^ sgn x`. -/
theorem die_sum_neg_one_pow_eq_fixed {α : Type*} [Fintype α] [DecidableEq α] (sgn : α → ℕ)
    (ι : α → α) (hinv : Function.Involutive ι)
    (hpar : ∀ x : α, ι x ≠ x → sgn (ι x) % 2 ≠ sgn x % 2) :
    ∑ x : α, (-1 : ℤ) ^ sgn x =
      ∑ x ∈ Finset.univ.filter (fun x ↦ ι x = x), (-1 : ℤ) ^ sgn x := by
  refine die_sum_eq_fixed (fun x ↦ (-1 : ℤ) ^ sgn x) ι hinv fun x hx ↦ ?_
  have hp := hpar x hx
  rcases Nat.mod_two_eq_zero_or_one (sgn x) with h0 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (sgn (ι x)) with h0' | h1'
  · omega
  · rw [neg_one_pow_eq_pow_mod_two (sgn (ι x)), neg_one_pow_eq_pow_mod_two (sgn x), h0, h1']
    norm_num
  · rw [neg_one_pow_eq_pow_mod_two (sgn (ι x)), neg_one_pow_eq_pow_mod_two (sgn x), h1, h0']
    norm_num
  · omega

end DIE

/-! ### 2. Permutation Descents and Eulerian Numbers -/

section Eulerian

/-- Left position `i` in `Fin n` corresponding to adjacent gap `i : Fin (n - 1)`. -/
def posLeft {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i, by omega⟩

/-- Right position `i + 1` in `Fin n` corresponding to adjacent gap `i : Fin (n - 1)`. -/
def posRight {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i + 1, by omega⟩

@[simp, grind =]
theorem val_posLeft {n : ℕ} (i : Fin (n - 1)) : (posLeft i : ℕ) = i :=
  rfl

@[simp, grind =]
theorem val_posRight {n : ℕ} (i : Fin (n - 1)) : (posRight i : ℕ) = i + 1 :=
  rfl

/-- The set of descent positions `{i : Fin (n - 1) | π(i) > π(i + 1)}` of a permutation
`π : Equiv.Perm (Fin n)` written in one-line notation `π(0), π(1), ..., π(n - 1)`. -/
def descents {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i : Fin (n - 1) ↦ π (posRight i) < π (posLeft i)

/-- Definitional equation for `descents`. -/
theorem descents_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    descents π = Finset.univ.filter fun i : Fin (n - 1) ↦ π (posRight i) < π (posLeft i) :=
  rfl

/-- Membership characterization for `descents π`. -/
@[simp, grind =]
theorem mem_descents_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin (n - 1)} :
    i ∈ descents π ↔ π (posRight i) < π (posLeft i) := by
  simp [descents_def]

/-- The descent count $\mathrm{des}(\pi) = |\{i : \pi(i) > \pi(i + 1)\}|$ of a permutation
`π : Equiv.Perm (Fin n)`. -/
def des {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (descents π).card

/-- Definitional equation for `des`. -/
theorem des_def {n : ℕ} (π : Equiv.Perm (Fin n)) : des π = (descents π).card :=
  rfl

/-- The Eulerian number $\langle \begin{smallmatrix} n \\ k \end{smallmatrix} \rangle$, counting
permutations of `Fin n` with exactly `k` descents. -/
def eulerianNumber (n k : ℕ) : ℕ :=
  #{π : Equiv.Perm (Fin n) | des π = k}

/-- Definitional equation for `eulerianNumber`. -/
theorem eulerianNumber_def (n k : ℕ) :
    eulerianNumber n k = #{π : Equiv.Perm (Fin n) | des π = k} :=
  rfl

/-- Boundary evaluation $\langle \begin{smallmatrix} 0 \\ 0 \end{smallmatrix} \rangle = 1$. -/
@[simp, grind =]
theorem eulerianNumber_zero_zero : eulerianNumber 0 0 = 1 := by
  decide

/-- Boundary vanishing $\langle \begin{smallmatrix} 0 \\ k + 1 \end{smallmatrix} \rangle = 0$. -/
@[simp, grind =]
theorem eulerianNumber_zero_succ (k : ℕ) : eulerianNumber 0 (k + 1) = 0 := by
  rw [eulerianNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _
  have h0 : des π = 0 := by simp [des_def, descents_def]
  omega

/-- Every permutation of `Fin n` with `0 < n` has strictly fewer than `n` descents. -/
theorem des_lt_of_pos {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) : des π < n := by
  calc
    des π = (descents π).card := rfl
    _ ≤ Fintype.card (Fin (n - 1)) := Finset.card_le_univ _
    _ = n - 1 := Fintype.card_fin _
    _ < n := by omega

/-- For `0 < n ≤ k`, the Eulerian number $\langle \begin{smallmatrix} n \\ k \end{smallmatrix}
\rangle$ vanishes. -/
theorem eulerianNumber_eq_zero_of_pos_of_ge {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) :
    eulerianNumber n k = 0 := by
  rw [eulerianNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _
  have hlt := des_lt_of_pos hn π
  omega

/-- Row-sum identity $\sum_{k = 0}^n \langle \begin{smallmatrix} n \\ k \end{smallmatrix} \rangle
= n!$ for the Eulerian numbers. -/
theorem sum_eulerianNumber_eq_factorial (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), eulerianNumber n k = n.factorial := by
  simp_rw [eulerianNumber_def]
  rw [← Finset.card_biUnion]
  · have huniv :
        (Finset.range (n + 1)).biUnion (fun k ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          des π = k) = Finset.univ := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      refine ⟨des π, ?_, rfl⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [des_def, descents_def]
      · exact Nat.lt_succ_of_lt (des_lt_of_pos hn π)
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · intro i _ j _ hij
    exact Finset.disjoint_filter.mpr fun _ _ hi hj ↦ hij (hi.symm.trans hj)

/-- Table `tab:Eul` check: $\langle \begin{smallmatrix} 3 \\ 0 \end{smallmatrix} \rangle = 1$. -/
theorem eulerianNumber_three_zero : eulerianNumber 3 0 = 1 := by
  decide

/-- Table `tab:Eul` check: $\langle \begin{smallmatrix} 3 \\ 1 \end{smallmatrix} \rangle = 4$. -/
theorem eulerianNumber_three_one : eulerianNumber 3 1 = 4 := by
  decide

/-- Table `tab:Eul` check: $\langle \begin{smallmatrix} 3 \\ 2 \end{smallmatrix} \rangle = 1$. -/
theorem eulerianNumber_three_two : eulerianNumber 3 2 = 1 := by
  decide

/-- Table `tab:Eul` and introduction example check:
$\langle \begin{smallmatrix} 5 \\ 2 \end{smallmatrix} \rangle = 66$. -/
theorem eulerianNumber_five_two : eulerianNumber 5 2 = 66 := by
  decide

end Eulerian

/-! ### 3. Stirling–Factorial Recurrence Identity -/

section StirlingFactorial

/-- Ordered Stirling recurrence
$i!\,\genfrac{\{}{\}}{0pt}{}{n + 1}{i + 1} = \genfrac{\{}{\}}{0pt}{}{n}{i + 1}(i + 1)! +
\genfrac{\{}{\}}{0pt}{}{n}{i} i!$ used in Equation `\eqref{eq:fiDelta}`. -/
theorem stirlingSecond_succ_succ_mul_factorial (n i : ℕ) :
    i.factorial * Nat.stirlingSecond (n + 1) (i + 1) =
      Nat.stirlingSecond n (i + 1) * (i + 1).factorial +
        Nat.stirlingSecond n i * i.factorial := by
  rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ i]
  ring

end StirlingFactorial

end Papers.arxiv_2511_19076
