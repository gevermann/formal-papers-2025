module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "A note on the
   distribution of the sum of lengths of the initial longest increasing sequences in cycles of
   random permutations", arXiv:2509.26129, https://arxiv.org/abs/2509.26129. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.IncreasingSubsequence.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Initial Longest Increasing Sequences for Lists and Permutations

This module formalizes the combinatorial definitions and characterizations for the initial longest
increasing sequence (ILIS) $l(\sigma)$ of lists and permutations on `Fin n`, and relates
`ilisPerm σ` to the canonical longest increasing subsequence length `Equiv.Perm.lis σ`
($L_n(\sigma)$).

## Main declarations

- `Papers.arxiv_2509_26129.ilisList`: length of the initial strictly increasing prefix of a list.
- `Papers.arxiv_2509_26129.ilisPerm`: initial longest increasing sequence length $l(\sigma)$.
- `Papers.arxiv_2509_26129.ilisPerm_le_lis`: comparison $l(\sigma) \le L_n(\sigma)$ with
  `Equiv.Perm.lis`.

## Source correspondence

Section 1 of `IIS_rand_perm.tex` (`arXiv:2509.26129v1`):
- Definitions of $l(\sigma)$, $L_n(\sigma)$, and `\label{perm}`.

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2509_26129

/-! ### Initial longest increasing sequence and longest increasing subsequence -/

section ListAndPermIlis

variable {α : Type*} [LinearOrder α]

/-- Length of the initial longest increasing sequence (ILIS) of a list `l` in a linear order:
the length of the maximal strictly increasing prefix of `l` (or `0` when `l = []`). -/
def ilisList : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => if a < b then 1 + ilisList (b :: t) else 1

@[simp]
theorem ilisList_nil : ilisList ([] : List α) = 0 := by rfl

@[simp]
theorem ilisList_singleton (a : α) : ilisList [a] = 1 := by rfl

@[simp]
theorem ilisList_cons_cons (a b : α) (t : List α) :
    ilisList (a :: b :: t) = if a < b then 1 + ilisList (b :: t) else 1 := by rfl

/-- Any nonempty list has positive ILIS length. -/
theorem ilisList_pos {l : List α} (hl : l ≠ []) : 0 < ilisList l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a t =>
    cases t with
    | nil => simp
    | cons b u =>
      simp only [ilisList_cons_cons]
      split_ifs <;> omega

/-- The ILIS length of any list is at most its length. -/
theorem ilisList_le_length (l : List α) : ilisList l ≤ l.length := by
  match l with
  | [] => simp
  | [_] => simp
  | _ :: b :: t =>
    have ih := ilisList_le_length (b :: t)
    simp only [ilisList_cons_cons, List.length_cons] at ih ⊢
    split_ifs <;> omega

/-- Mapping a list through a strictly monotone function preserves its ILIS length. -/
theorem ilisList_map_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (l : List α) : ilisList (l.map f) = ilisList l := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: t =>
    have ih := ilisList_map_strictMono hf (b :: t)
    simp only [List.map_cons, ilisList_cons_cons, hf.lt_iff_lt] at ih ⊢
    split_ifs <;> simp [ih]

/-- For `1 ≤ m ≤ l.length`, `m ≤ ilisList l` if and only if every adjacent pair among the first `m`
entries is strictly increasing. -/
theorem le_ilisList_iff (l : List α) {m : ℕ} (hm1 : 1 ≤ m) (hml : m ≤ l.length) :
    m ≤ ilisList l ↔
      ∀ i : ℕ, (hi : i + 1 < m) → l[i]'(by omega) < l[i + 1]'(by omega) := by
  induction m generalizing l with
  | zero => omega
  | succ m ih =>
    cases l with
    | nil => simp at hml
    | cons a t =>
      cases m with
      | zero =>
        refine ⟨fun _ i hi ↦ by omega, fun _ ↦ ?_⟩
        exact Nat.succ_le_of_lt (ilisList_pos (List.cons_ne_nil a t))
      | succ m =>
        cases t with
        | nil =>
          simp only [List.length_singleton] at hml
          omega
        | cons b u =>
          have hml' : m + 1 ≤ (b :: u).length := by
            simp only [List.length_cons] at hml ⊢
            omega
          have ih' := ih (b :: u) (by omega) hml'
          simp only [ilisList_cons_cons]
          constructor
          · intro hle i hi
            have hab : a < b := by
              by_contra hnot
              rw [ite_eq_right hnot] at hle
              omega
            rw [ite_eq_left hab] at hle
            cases i with
            | zero => exact hab
            | succ k =>
              exact (ih'.mp (by omega)) k (by omega)
          · intro hinc
            have hab : a < b := hinc 0 (by omega)
            rw [ite_eq_left hab]
            have htail : m + 1 ≤ ilisList (b :: u) :=
              ih'.mpr fun i hi ↦ hinc (i + 1) (by omega)
            omega

/-- Characterization of `ilisList l = m`: either `m = l.length` with the entire list strictly
increasing, or `1 ≤ m < l.length` with strictly increasing prefix of length `m` and a descent
`¬ l[m - 1] < l[m]` at position `m`. -/
theorem ilisList_eq_iff {l : List α} {m : ℕ} (hm1 : 1 ≤ m) (hml : m ≤ l.length) :
    ilisList l = m ↔
      (∀ i : ℕ, (hi : i + 1 < m) → l[i]'(by omega) < l[i + 1]'(by omega)) ∧
        ((hlt : m < l.length) → ¬ l[m - 1]'(by omega) < l[m]'hlt) := by
  have hle_iff := le_ilisList_iff l hm1 hml
  constructor
  · rintro rfl
    refine ⟨hle_iff.mp le_rfl, fun hlt hinc ↦ ?_⟩
    have hm1_le : ilisList l + 1 ≤ l.length := hlt
    have hsucc : ilisList l + 1 ≤ ilisList l :=
      (le_ilisList_iff l (by omega) hm1_le).mpr fun i hi ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
        · exact hle_iff.mp le_rfl i hi'
        · have heq : i = ilisList l - 1 := by omega
          subst heq
          simpa [Nat.sub_add_cancel hm1] using hinc
    omega
  · rintro ⟨hpref, hstop⟩
    have hge : m ≤ ilisList l := hle_iff.mpr hpref
    rcases lt_or_eq_of_le hge with hgt | heq
    · exfalso
      have hlt : m < l.length := lt_of_lt_of_le hgt (ilisList_le_length l)
      have hall := (le_ilisList_iff l (by omega) (ilisList_le_length l)).mp le_rfl
      have hstep := hall (m - 1) (by omega)
      simp only [Nat.sub_add_cancel hm1] at hstep
      exact hstop hlt hstep
    · exact heq.symm

end ListAndPermIlis

section PermStatistics

/-- Length of the initial longest increasing sequence $l(\sigma)$ of a permutation
$\sigma \in S_n$. -/
def ilisPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ilisList (List.ofFn σ)

/-- Unfolding formula for `ilisPerm`. -/
theorem ilisPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ilisPerm σ = ilisList (List.ofFn σ) := by
  rfl

@[simp]
theorem ilisPerm_zero (σ : Equiv.Perm (Fin 0)) : ilisPerm σ = 0 := by
  simp [ilisPerm_def]

/-- Every permutation on `Fin n` with `0 < n` has positive ILIS length. -/
theorem ilisPerm_pos {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : 0 < ilisPerm σ := by
  rw [ilisPerm_def]
  apply ilisList_pos
  simp [hn.ne']

/-- The ILIS length of any permutation in `Equiv.Perm (Fin n)` is at most `n`. -/
theorem ilisPerm_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : ilisPerm σ ≤ n := by
  rw [ilisPerm_def]
  simpa [List.length_ofFn] using ilisList_le_length (List.ofFn σ)

/-- For `1 ≤ m ≤ n`, `m ≤ ilisPerm σ` holds if and only if the first `m` entries of `σ` are
strictly increasing. -/
theorem le_ilisPerm_iff {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    m ≤ ilisPerm σ ↔ StrictMono (fun i : Fin m ↦ σ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) := by
  rw [ilisPerm_def, le_ilisList_iff (List.ofFn σ) hm1 (by simpa [List.length_ofFn] using hmn)]
  constructor
  · intro h i j hij
    have hind : ∀ d : ℕ, (hd : i.1 + d < m) →
        σ ⟨i.1, by omega⟩ < σ ⟨i.1 + d, by omega⟩ ∨ d = 0 := by
      intro d hd
      induction d with
      | zero => exact Or.inr rfl
      | succ d ih =>
        rcases ih (by omega) with hlt | rfl
        · left
          have hstep := h (i.1 + d) hd
          simp only [List.getElem_ofFn] at hstep
          exact hlt.trans hstep
        · left
          have hstep := h i.1 hd
          simpa only [List.getElem_ofFn] using hstep
    obtain ⟨d, hdpos, hd⟩ : ∃ d : ℕ, 0 < d ∧ j.1 = i.1 + d :=
      ⟨j.1 - i.1, Nat.sub_pos_of_lt hij, by omega⟩
    have hj : (⟨i.1 + d, by omega⟩ : Fin n) = ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ := by
      ext; exact hd.symm
    rcases hind d (by omega) with hlt | hd0
    · simpa [hj] using hlt
    · omega
  · intro hmono i hi
    simp only [List.getElem_ofFn]
    exact hmono (by simp : (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩)

/-- A permutation $\sigma \in S_n$ ($n \ge 1$) has $l(\sigma) = n$ if and only if
$\sigma = \mathrm{id}$. -/
theorem ilisPerm_eq_self_iff {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    ilisPerm σ = n ↔ σ = 1 := by
  constructor
  · intro heq
    have hle : n ≤ ilisPerm σ := heq.ge
    have hmono : StrictMono σ := by
      have h := (le_ilisPerm_iff hn le_rfl σ).mp hle
      intro i j hij
      exact h hij
    have hlt : ∀ x : Fin n, x.1 ≤ (σ x).1 := fun x ↦ by
      induction hx : x.1 using Nat.strong_induction_on generalizing x with
      | ind k ih =>
        by_cases hk : k = 0
        · omega
        · have hk1 : k - 1 < n := by omega
          have hprev := ih (k - 1) (by omega) ⟨k - 1, hk1⟩ rfl
          have hstep : (σ ⟨k - 1, hk1⟩).1 < (σ x).1 := hmono (by simp [Fin.lt_def, hx]; omega)
          omega
    ext i
    rw [Equiv.Perm.one_apply]
    by_contra hne
    have hsum : ∑ x : Fin n, (σ x).1 = ∑ x : Fin n, x.1 :=
      Equiv.sum_comp σ (fun x : Fin n ↦ x.1)
    have hstrict : ∑ x : Fin n, x.1 < ∑ x : Fin n, (σ x).1 := by
      apply Finset.sum_lt_sum (fun x _ ↦ hlt x)
      refine ⟨i, Finset.mem_univ i, ?_⟩
      exact lt_of_le_of_ne (hlt i) (fun heq' ↦ hne heq'.symm)
    omega
  · rintro rfl
    apply le_antisymm (ilisPerm_le 1)
    exact (le_ilisPerm_iff hn le_rfl 1).mpr fun i j hij ↦ hij

/-- The initial longest increasing sequence length $l(\sigma)$ is bounded above by the longest
increasing subsequence length $L_n(\sigma)$ (`Equiv.Perm.lis σ`). -/
theorem ilisPerm_le_lis {n : ℕ} (σ : Equiv.Perm (Fin n)) : ilisPerm σ ≤ σ.lis := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Equiv.Perm.le_lis_iff_exists_strictMono]
    have hpos := ilisPerm_pos hn σ
    have hle := ilisPerm_le σ
    have hmono := (le_ilisPerm_iff hpos hle σ).mp le_rfl
    refine ⟨fun i : Fin (ilisPerm σ) ↦ ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
      fun a b hab ↦ hab, hmono⟩

end PermStatistics

end Papers.arxiv_2509_26129
