module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2503_22043.EasyPieces

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate

/-!
# Words with Separated Ones and the Linear Degree-Splitting System

This module formalizes the general separated-ones theory in Section 3.2 ("Words with separated
ones") of `Shuffle_Squares_final.tex` under standard Lean axioms:
words $W = \mathtt{0}^{a_0}\mathtt{1}\mathtt{0}^{a_1}\mathtt{1}\cdots\mathtt{1}\mathtt{0}^{a_{2m}}$
with all $\mathtt{1}$'s separated (`sepOnesWord`), perfect twins with alternating $\mathtt{1}$'s
(`HasAlternatingOnesTwins`), the linear degree-splitting structure (`SepOnesDegreeSplit`), the
equivalence between alternating-ones shuffle squares and integer degree splits (Proposition 4
`\label{only1}` and Remark 2 `\label{zero}`), the $m = 1$ boundary characterizations, Example 8
(`\label{a=0}`), and the explicit $m = 2$ `max`/`min` system (`\eqref{maxmin}`). Corollaries 1 and 2
(including the boundary counterexamples and sharp repair for Corollary 1, Examples 9–11, and
Remark 3) are formalized in `Papers/arxiv-2503.22043/SeparatedOnesCorollaries.lean`.

## Main declarations

- `sepOnesWord`, `sepOnesOnePos`, `HasAlternatingOnesTwins`, `SepOnesDegreeSplit`,
  `sepOnesTwinWord`: words $0^{a_0}10^{a_1}1\cdots 10^{a_{2m}}$ ($a_i \ge 0$), positions of the
  $\mathtt{1}$'s, alternating-ones perfect twins, and the linear degree-splitting equations.
- `sepOnesDegreeSplit_iff_half_equations`,
  `hasAlternatingOnesTwins_iff_nonempty_sepOnesDegreeSplit`, `sepOnesDegreeSplit_subword`:
  equivalence with the half-sum equations, characterization of alternating-ones perfect twins, and
  explicit twin subword formula.
- `isShuffleSquare_sepOnesWord_one_iff`, `isShuffleSquare_sepOnesWord_one_of_pos_iff`,
  `isShuffleSquare_one_zero_two_iff`, `isShuffleSquare_zero_one_two_iff`,
  `not_isShuffleSquare_one_zero_one`: complete $m = 1$ characterizations.
- `exampleAZeroSplit`, `example_aZero_hasAlternatingOnesTwins`, `example_aZero_twinWord`:
  explicit $a_i = 0$ benchmark word with $10$ ones ($m = 5$).
- `hasAlternatingOnesTwins_two_iff`: explicit $m = 2$ `max`/`min` and parity characterization.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 3.2, lines 805–816 (Equation `\eqref{word}`, $m = 1$ boundary cases):
    `sepOnesWord`, `isShuffleSquare_sepOnesWord_one_iff`,
    `isShuffleSquare_sepOnesWord_one_of_pos_iff`,
    `isShuffleSquare_one_zero_two_iff`, `isShuffleSquare_zero_one_two_iff`,
    `not_isShuffleSquare_one_zero_one`.
  - Section 3.2, lines 817–945 (Equation `\eqref{syseq}`, Proposition 4 `\label{only1}`,
    Remark 2 `\label{zero}`): `SepOnesDegreeSplit`, `sepOnesDegreeSplit_iff_half_equations`,
    `hasAlternatingOnesTwins_iff_nonempty_sepOnesDegreeSplit`, `sepOnesDegreeSplit_subword`.
  - Section 3.2, lines 946–961 (Example 8 `\label{a=0}`):
    `exampleAZeroSplit`, `example_aZero_hasAlternatingOnesTwins`, `example_aZero_twinWord`.
  - Section 3.2, lines 965–978 ($m = 2$ system and Equation `\eqref{maxmin}`):
    `hasAlternatingOnesTwins_two_iff`.

## Formalization notes

None in Proposition 4, Remark 2, or Example 8 (see
`Papers/arxiv-2503.22043/SeparatedOnesCorollaries.lean` and `README.md#formalization-notes` for
Section 3.2, Corollary 1).
-/

public section

open scoped Graph Sym2

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Words with separated ones and alternating-ones twins -/

/-- Binary word $0^{a_0} 1 0^{a_1} 1 \cdots 1 0^{a_k}$ built from `a : Fin (k + 1) → ℕ`. -/
@[expose] def sepOnesWord : ∀ {k : ℕ}, (Fin (k + 1) → ℕ) → List Bool
  | 0, a => List.replicate (a 0) false
  | k + 1, a => List.replicate (a 0) false ++ [true] ++
      sepOnesWord (fun i : Fin (k + 1) ↦ a i.succ)

/-- `sepOnesWord` on `k = 0` is `0^{a 0}`. -/
@[simp, grind =]
theorem sepOnesWord_zero (a : Fin 1 → ℕ) :
    sepOnesWord a = List.replicate (a 0) false := rfl

/-- Recurrence for `sepOnesWord` on `k + 1` blocks. -/
theorem sepOnesWord_succ {k : ℕ} (a : Fin (k + 2) → ℕ) :
    sepOnesWord a = List.replicate (a 0) false ++ [true] ++
      sepOnesWord (fun i : Fin (k + 1) ↦ a i.succ) := rfl

/-- `ofFn` characterization of `sepOnesWord`. -/
theorem sepOnesWord_def {k : ℕ} (a : Fin (k + 1) → ℕ) :
    sepOnesWord a = List.replicate (a 0) false ++
      (List.ofFn fun i : Fin k ↦ [true] ++ List.replicate (a i.succ) false).flatten := by
  induction k with
  | zero => simp [sepOnesWord_zero]
  | succ k ih =>
    rw [sepOnesWord_succ, ih, List.ofFn_succ, List.flatten_cons]
    simp [List.append_assoc]

/-- Length of `sepOnesWord a`. -/
@[simp, grind =]
theorem length_sepOnesWord {k : ℕ} (a : Fin (k + 1) → ℕ) :
    (sepOnesWord a).length = k + ∑ i : Fin (k + 1), a i := by
  induction k with
  | zero => simp [sepOnesWord_zero]
  | succ k ih =>
    rw [sepOnesWord_succ, List.length_append, List.length_append, List.length_replicate,
      List.length_singleton, ih]
    rw [Fin.sum_univ_succ (n := k + 1)]
    omega

/-- Count of `true` in `sepOnesWord a` equals `k`. -/
@[simp, grind =]
theorem count_true_sepOnesWord {k : ℕ} (a : Fin (k + 1) → ℕ) :
    (sepOnesWord a).count true = k := by
  induction k with
  | zero => simp [sepOnesWord_zero, List.count_replicate]
  | succ k ih =>
    rw [sepOnesWord_succ, List.count_append, List.count_append, List.count_replicate, ih]
    simp; omega

/-- Count of `false` in `sepOnesWord a` equals `∑ i, a i`. -/
@[simp, grind =]
theorem count_false_sepOnesWord {k : ℕ} (a : Fin (k + 1) → ℕ) :
    (sepOnesWord a).count false = ∑ i : Fin (k + 1), a i := by
  induction k with
  | zero => simp [sepOnesWord_zero]
  | succ k ih =>
    rw [sepOnesWord_succ, List.count_append, List.count_append, List.count_replicate, ih]
    rw [Fin.sum_univ_succ (n := k + 1)]
    simp

/-- A word `sepOnesWord a` is even if and only if `k` and `∑ i, a i` are both even. -/
theorem isEvenWord_sepOnesWord_iff {k : ℕ} (a : Fin (k + 1) → ℕ) :
    IsEvenWord (sepOnesWord a) ↔ Even k ∧ Even (∑ i : Fin (k + 1), a i) := by
  rw [isEvenWord_bool_iff, count_true_sepOnesWord, count_false_sepOnesWord]

/-- Index (as `ℕ`) of the `i`-th `1` in `sepOnesWord a`. -/
@[expose] def sepOnesOneNat : ∀ {k : ℕ}, (Fin (k + 1) → ℕ) → Fin k → ℕ
  | 0, _, i => Fin.elim0 i
  | _ + 1, a, i => Fin.cases (a 0) (fun i' ↦ a 0 + 1 + sepOnesOneNat (fun j ↦ a j.succ) i') i

/-- `sepOnesOneNat a i` lies strictly within `(sepOnesWord a).length`. -/
theorem sepOnesOneNat_lt {k : ℕ} (a : Fin (k + 1) → ℕ) (i : Fin k) :
    sepOnesOneNat a i < (sepOnesWord a).length := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp [sepOnesOneNat, sepOnesWord_succ]
    · simp only [sepOnesOneNat, Fin.cases_succ]
      rw [sepOnesWord_succ, List.length_append, List.length_append, List.length_replicate,
        List.length_singleton]
      have h := ih (fun j ↦ a j.succ) i'
      omega

/-- Position in `Fin (sepOnesWord a).length` of the `i`-th `1` in `sepOnesWord a`. -/
@[expose] def sepOnesOnePos {k : ℕ} (a : Fin (k + 1) → ℕ) (i : Fin k) :
    Fin (sepOnesWord a).length :=
  ⟨sepOnesOneNat a i, sepOnesOneNat_lt a i⟩

/-- Position of the initial `1` in `sepOnesWord a`. -/
@[simp, grind =]
theorem sepOnesOnePos_zero {k : ℕ} (a : Fin (k + 2) → ℕ) :
    (sepOnesOnePos a 0).1 = a 0 := rfl

/-- Shift formula for the `(i + 1)`-st `1` in `sepOnesWord a`. -/
@[simp, grind =]
theorem sepOnesOnePos_succ {k : ℕ} (a : Fin (k + 2) → ℕ) (i : Fin k) :
    (sepOnesOnePos a i.succ).1 =
      a 0 + 1 + (sepOnesOnePos (fun j : Fin (k + 1) ↦ a j.succ) i).1 := rfl

/-- Perfect twins $(I, J)$ in `sepOnesWord a` (with $k = 2m$) have alternating $\mathtt{1}$'s if
the even-indexed $\mathtt{1}$'s lie in $I$ and the odd-indexed $\mathtt{1}$'s lie in $J$. -/
def HasAlternatingOnesTwins {m : ℕ} (a : Fin (2 * m + 1) → ℕ) : Prop :=
  ∃ I J : Finset (Fin (sepOnesWord a).length),
    IsPerfectTwins (sepOnesWord a) I J ∧
      ∀ i : Fin (2 * m),
        if i.1 % 2 = 0 then sepOnesOnePos a i ∈ I else sepOnesOnePos a i ∈ J

theorem hasAlternatingOnesTwins_def {m : ℕ} (a : Fin (2 * m + 1) → ℕ) :
    HasAlternatingOnesTwins a ↔
      ∃ I J : Finset (Fin (sepOnesWord a).length),
        IsPerfectTwins (sepOnesWord a) I J ∧
          ∀ i : Fin (2 * m),
            if i.1 % 2 = 0 then sepOnesOnePos a i ∈ I else sepOnesOnePos a i ∈ J := by rfl

theorem HasAlternatingOnesTwins.isShuffleSquare {m : ℕ} {a : Fin (2 * m + 1) → ℕ}
    (h : HasAlternatingOnesTwins a) : IsShuffleSquare (sepOnesWord a) := by
  rcases h with ⟨I, J, hperf, _⟩
  rw [isShuffleSquare_iff]
  exact ⟨I, J, hperf⟩

/-- Degree split `(r, l)` of the $\mathtt{0}$-blocks of `sepOnesWord a` into right-twin and
left-twin counts: $r_i + \ell_i = a_i$, $r_0 = \ell_0 + \ell_1$,
$r_{2i-1} + r_{2i} = \ell_{2i} + \ell_{2i+1}$ ($1 \le i \le m - 1$), and
$r_{2m-1} + r_{2m} = \ell_{2m}$. -/
@[ext]
structure SepOnesDegreeSplit (m : ℕ) (a : Fin (2 * m + 1) → ℕ) where
  /-- Number $r_i$ of $\mathtt{0}$'s in the $i$-th zero-block assigned to the first twin. -/
  r : Fin (2 * m + 1) → ℕ
  /-- Number $\ell_i$ of $\mathtt{0}$'s in the $i$-th zero-block assigned to the second twin. -/
  l : Fin (2 * m + 1) → ℕ
  /-- Capacity partition $r_i + \ell_i = a_i$ on each zero-block. -/
  r_add_l : ∀ i : Fin (2 * m + 1), r i + l i = a i
  /-- Initial zero-block balance $r_0 = \ell_0 + \ell_1$ when $m \ge 1$. -/
  zero_eq : ∀ _ : 1 ≤ m, r 0 = l 0 + l ⟨1, by omega⟩
  /-- Interior zero-block balances $r_{2i+1} + r_{2i+2} = \ell_{2i+2} + \ell_{2i+3}$. -/
  mid_eq : ∀ i : Fin (m - 1),
    r ⟨2 * i.1 + 1, by omega⟩ + r ⟨2 * i.1 + 2, by omega⟩ =
      l ⟨2 * i.1 + 2, by omega⟩ + l ⟨2 * i.1 + 3, by omega⟩
  /-- Final zero-block balance $r_{2m-1} + r_{2m} = \ell_{2m}$ when $m \ge 1$. -/
  last_eq : ∀ _ : 1 ≤ m, r ⟨2 * m - 1, by omega⟩ + r ⟨2 * m, by omega⟩ = l ⟨2 * m, by omega⟩

theorem SepOnesDegreeSplit.r_le {m : ℕ} {a : Fin (2 * m + 1) → ℕ} (S : SepOnesDegreeSplit m a)
    (i : Fin (2 * m + 1)) : S.r i ≤ a i := by
  have := S.r_add_l i; omega

theorem SepOnesDegreeSplit.l_le {m : ℕ} {a : Fin (2 * m + 1) → ℕ} (S : SepOnesDegreeSplit m a)
    (i : Fin (2 * m + 1)) : S.l i ≤ a i := by
  have := S.r_add_l i; omega

/-- Target twin subword associated with a `SepOnesDegreeSplit` `(r, l)` on `sepOnesWord a`:
$0^{r_0} 1 0^{r_1 + r_2} 1 \cdots 1 0^{r_{2m-1} + r_{2m}}$. -/
def sepOnesTwinWord {m : ℕ} {a : Fin (2 * m + 1) → ℕ}
    (S : SepOnesDegreeSplit m a) : List Bool :=
  sepOnesWord (fun i : Fin (m + 1) ↦
    if _ : i.1 = 0 then S.r 0
    else S.r ⟨2 * i.1 - 1, by omega⟩ + S.r ⟨2 * i.1, by omega⟩)

theorem sepOnesTwinWord_def {m : ℕ} {a : Fin (2 * m + 1) → ℕ}
    (S : SepOnesDegreeSplit m a) :
    sepOnesTwinWord S =
      sepOnesWord (fun i : Fin (m + 1) ↦
        if _ : i.1 = 0 then S.r 0
        else S.r ⟨2 * i.1 - 1, by omega⟩ + S.r ⟨2 * i.1, by omega⟩) := by rfl

/-- Equivalence between `SepOnesDegreeSplit` constraints and the half-sum equations for $r_{2i}$. -/
theorem sepOnesDegreeSplit_iff_half_equations {m : ℕ} (hm : 2 ≤ m) (a : Fin (2 * m + 1) → ℕ)
    (r : Fin (2 * m + 1) → ℕ) :
    (∃ S : SepOnesDegreeSplit m a, S.r = r) ↔
      (∀ i : Fin (2 * m + 1), r i ≤ a i) ∧
      2 * r 0 = a 0 + a ⟨1, by omega⟩ - r ⟨1, by omega⟩ ∧
      r ⟨1, by omega⟩ ≤ a 0 + a ⟨1, by omega⟩ ∧
      (∀ i : Fin (m - 1),
        2 * r ⟨2 * i.1 + 2, by omega⟩ =
          a ⟨2 * i.1 + 2, by omega⟩ + a ⟨2 * i.1 + 3, by omega⟩ -
            r ⟨2 * i.1 + 1, by omega⟩ - r ⟨2 * i.1 + 3, by omega⟩ ∧
        r ⟨2 * i.1 + 1, by omega⟩ + r ⟨2 * i.1 + 3, by omega⟩ ≤
          a ⟨2 * i.1 + 2, by omega⟩ + a ⟨2 * i.1 + 3, by omega⟩) ∧
      2 * r ⟨2 * m, by omega⟩ = a ⟨2 * m, by omega⟩ - r ⟨2 * m - 1, by omega⟩ ∧
      r ⟨2 * m - 1, by omega⟩ ≤ a ⟨2 * m, by omega⟩ := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨S.r_le, ?_, ?_, fun i ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · have h0 := S.r_add_l 0; have h1 := S.r_add_l ⟨1, by omega⟩
      have hz := S.zero_eq (by omega); omega
    · have h0 := S.r_add_l 0; have h1 := S.r_add_l ⟨1, by omega⟩
      have hz := S.zero_eq (by omega); omega
    · have h2 := S.r_add_l ⟨2 * i.1 + 2, by omega⟩
      have h3 := S.r_add_l ⟨2 * i.1 + 3, by omega⟩
      have hm_eq := S.mid_eq i; omega
    · have h2 := S.r_add_l ⟨2 * i.1 + 2, by omega⟩
      have h3 := S.r_add_l ⟨2 * i.1 + 3, by omega⟩
      have hm_eq := S.mid_eq i; omega
    · have hlast := S.r_add_l ⟨2 * m, by omega⟩; have hl_eq := S.last_eq (by omega); omega
    · have hlast := S.r_add_l ⟨2 * m, by omega⟩; have hl_eq := S.last_eq (by omega); omega
  · rintro ⟨hle, hz, hzle, hmid, hl, hlle⟩
    refine ⟨⟨r, fun i ↦ a i - r i, fun i ↦ by have := hle i; omega, ?_, fun i ↦ ?_, ?_⟩, rfl⟩
    · intro _; have := hle 0; have := hle ⟨1, by omega⟩; omega
    · have h2 := hle ⟨2 * i.1 + 2, by omega⟩
      have h3 := hle ⟨2 * i.1 + 3, by omega⟩
      have := (hmid i).1; have := (hmid i).2; omega
    · intro _; have := hle ⟨2 * m, by omega⟩; omega

/-! ### Recursive subword splitting on `sepOnesWord` -/

private def leftSlice' {α : Type*} (u v : List α) (S : Finset (Fin (u ++ v).length)) :
    Finset (Fin u.length) :=
  Finset.univ.filter fun i ↦ (⟨i.1, by simp; omega⟩ : Fin (u ++ v).length) ∈ S

private def rightSlice' {α : Type*} (u v : List α) (S : Finset (Fin (u ++ v).length)) :
    Finset (Fin v.length) :=
  Finset.univ.filter fun i ↦ (⟨u.length + i.1, by simp⟩ : Fin (u ++ v).length) ∈ S

private theorem mem_leftSlice' {α : Type*} {u v : List α} {S : Finset (Fin (u ++ v).length)}
    {i : Fin u.length} :
    i ∈ leftSlice' u v S ↔ (⟨i.1, by simp; omega⟩ : Fin (u ++ v).length) ∈ S := by
  simp [leftSlice']

private theorem mem_rightSlice' {α : Type*} {u v : List α} {S : Finset (Fin (u ++ v).length)}
    {i : Fin v.length} :
    i ∈ rightSlice' u v S ↔ (⟨u.length + i.1, by simp⟩ : Fin (u ++ v).length) ∈ S := by
  simp [rightSlice']

private theorem subword_append_split' {α : Type*} (u v : List α)
    (S : Finset (Fin (u ++ v).length)) :
    subword (u ++ v) S = subword u (leftSlice' u v S) ++ subword v (rightSlice' u v S) := by
  rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange,
    subword_eq_map_filter_finRange]
  let eL : Fin u.length ↪ Fin (u ++ v).length :=
    ⟨fun i ↦ ⟨i.1, by simp; omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eR : Fin v.length ↪ Fin (u ++ v).length :=
    ⟨fun i ↦ ⟨u.length + i.1, by simp⟩,
      fun _ _ h ↦ Fin.ext (by have hv : u.length + _ = u.length + _ := congrArg Fin.val h; omega)⟩
  have hfr : List.finRange (u ++ v).length =
      (List.finRange u.length).map eL ++ (List.finRange v.length).map eR := by
    refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
    rw [List.getElem_finRange]
    by_cases hku : k < u.length
    · rw [List.getElem_append_left (by simp [hku])]; ext
      simp only [List.getElem_map, List.getElem_finRange, eL]
      rfl
    · rw [List.getElem_append_right (by simp; omega)]; ext
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, eR]
      change k = u.length + (k - u.length); omega
  rw [hfr, List.filter_append, List.map_append, List.filter_map, List.filter_map]
  congr 1
  · rw [List.map_map, List.filter_congr fun i _ ↦ by
      change decide (eL i ∈ S) = decide (i ∈ leftSlice' u v S)
      exact decide_eq_decide.mpr mem_leftSlice'.symm]
    exact List.map_congr_left fun i _ ↦ List.getElem_append_left i.2
  · rw [List.map_map, List.filter_congr fun i _ ↦ by
      change decide (eR i ∈ S) = decide (i ∈ rightSlice' u v S)
      exact decide_eq_decide.mpr mem_rightSlice'.symm]
    refine List.map_congr_left fun i _ ↦ ?_
    change (u ++ v)[u.length + i.1] = v[i.1]
    rw [List.getElem_append_right (by omega)]; congr 1; omega

private theorem subword_replicate' {α : Type*} (n : ℕ) (x : α)
    (A : Finset (Fin (List.replicate n x).length)) :
    subword (List.replicate n x) A = List.replicate A.card x := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_subword, List.getElem_replicate, List.getElem_replicate]

private theorem subword_cast' {α : Type*} {w₁ w₂ : List α} (hw : w₁ = w₂)
    (S : Finset (Fin w₁.length)) :
    subword w₁ S =
      subword w₂ (S.map (Fin.castOrderIso (congrArg List.length hw)).toEquiv.toEmbedding) := by
  subst hw
  have hid : S.map (Fin.castOrderIso rfl).toEquiv.toEmbedding = S := by ext x; simp
  rw [hid]

/-- `sepOnesWord` is injective on zero-block length vectors `Fin (k + 1) → ℕ`. -/
theorem sepOnesWord_inj : ∀ {k : ℕ} {b₁ b₂ : Fin (k + 1) → ℕ},
    sepOnesWord b₁ = sepOnesWord b₂ → b₁ = b₂ := by
  intro k
  induction k with
  | zero =>
    intro b₁ b₂ h
    rw [sepOnesWord_zero, sepOnesWord_zero] at h
    have hlen := congrArg List.length h
    simp only [List.length_replicate] at hlen
    ext i; fin_cases i; exact hlen
  | succ k ih =>
    intro b₁ b₂ h
    rw [sepOnesWord_succ, sepOnesWord_succ, List.append_assoc, List.append_assoc] at h
    have hb0 : b₁ 0 = b₂ 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hq := congrArg (fun l : List Bool ↦ l[b₁ 0]?) h
        rw [List.getElem?_append_right (by simp)] at hq
        simp only [List.length_replicate, Nat.sub_self, List.singleton_append,
          List.getElem?_cons_zero] at hq
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hq
        have hif : (if b₁ 0 < b₂ 0 then some false else none) = some false :=
          ite_eq_left_iff.mpr fun h0 ↦ absurd hlt h0
        rw [hif] at hq
        cases Option.some.inj hq
      · have hq := congrArg (fun l : List Bool ↦ l[b₂ 0]?) h
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
          List.getElem?_append_right (by simp)] at hq
        simp only [List.length_replicate, Nat.sub_self, List.singleton_append,
          List.getElem?_cons_zero] at hq
        have hif : (if b₂ 0 < b₁ 0 then some false else none) = some false :=
          ite_eq_left_iff.mpr fun h0 ↦ absurd hgt h0
        rw [hif] at hq
        cases Option.some.inj hq
    rw [hb0] at h
    have htail : sepOnesWord (fun i : Fin (k + 1) ↦ b₁ i.succ) =
        sepOnesWord (fun i : Fin (k + 1) ↦ b₂ i.succ) :=
      List.append_cancel_left (List.append_cancel_left h)
    have ih' := ih htail
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact hb0
    · exact congrFun ih' i'

private theorem subword_append_exact {α : Type*} {u v : List α}
    (Iu : Finset (Fin u.length)) (Iv : Finset (Fin v.length)) :
    let eL : Fin u.length ↪ Fin (u ++ v).length :=
      ⟨fun i ↦ ⟨i.1, by simp; omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let eR : Fin v.length ↪ Fin (u ++ v).length :=
      ⟨fun i ↦ ⟨u.length + i.1, by simp⟩,
        fun _ _ h ↦ Fin.ext (by have hv : u.length + _ = u.length + _ := congrArg Fin.val h; omega)⟩
    subword (u ++ v) (Iu.map eL ∪ Iv.map eR) = subword u Iu ++ subword v Iv := by
  intro eL eR
  rw [subword_append_split']
  have hL : leftSlice' u v (Iu.map eL ∪ Iv.map eR) = Iu := by
    ext i
    simp only [mem_leftSlice', Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨j, hj, hjeq⟩ | ⟨j, _, hjeq⟩)
      · have hval : (eL j).1 = i.1 := congrArg Fin.val hjeq
        change j.1 = i.1 at hval
        obtain rfl : j = i := Fin.ext hval; exact hj
      · have hval : (eR j).1 = i.1 := congrArg Fin.val hjeq
        change u.length + j.1 = i.1 at hval
        have := i.2; omega
    · intro hi; exact Or.inl ⟨i, hi, Fin.ext rfl⟩
  have hR : rightSlice' u v (Iu.map eL ∪ Iv.map eR) = Iv := by
    ext i
    simp only [mem_rightSlice', Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨j, _, hjeq⟩ | ⟨j, hj, hjeq⟩)
      · have hval : (eL j).1 = u.length + i.1 := congrArg Fin.val hjeq
        change j.1 = u.length + i.1 at hval
        have := j.2; omega
      · have hval : (eR j).1 = u.length + i.1 := congrArg Fin.val hjeq
        change u.length + j.1 = u.length + i.1 at hval
        obtain rfl : j = i := Fin.ext (by omega); exact hj
    · intro hi; exact Or.inr ⟨i, hi, Fin.ext rfl⟩
  rw [hL, hR]

private theorem replicate_split_sets (n r : ℕ) (hr : r ≤ n) :
    let w := List.replicate n false
    let I : Finset (Fin w.length) := Finset.univ.filter fun i ↦ i.1 < r
    let J : Finset (Fin w.length) := Finset.univ.filter fun i ↦ r ≤ i.1
    Disjoint I J ∧ I ∪ J = Finset.univ ∧
      subword w I = List.replicate r false ∧ subword w J = List.replicate (n - r) false := by
  intro w I J
  refine ⟨Finset.disjoint_left.mpr fun i hi hj ↦ ?_,
    by
      ext i
      simp only [I, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega,
    ?_, ?_⟩
  · simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
  · rw [subword_replicate']
    congr 1
    symm; rw [← Fintype.card_fin r, ← Finset.card_univ]
    exact Finset.card_bij (fun k _ ↦ (⟨k.1, by simp [w]; omega⟩ : Fin w.length))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ by
        have hlt : i.1 < r := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  · rw [subword_replicate']
    congr 1
    symm; rw [← Fintype.card_fin (n - r), ← Finset.card_univ]
    exact Finset.card_bij (fun k _ ↦ (⟨r + k.1, by simp [w]; omega⟩ : Fin w.length))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r k.1⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun i hi ↦ by
        have hlt : i.1 < n := by simpa [w] using i.2
        have hge : r ≤ i.1 := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1 - r, by omega⟩, Finset.mem_univ _,
          Fin.ext (show r + (i.1 - r) = i.1 by omega)⟩)

private theorem pair_split_append_disj {α : Type*} (u v : List α)
    (Iu Ju : Finset (Fin u.length)) (Iv Jv : Finset (Fin v.length))
    (hdu : Disjoint Iu Ju) (hu : Iu ∪ Ju = Finset.univ)
    (hdv : Disjoint Iv Jv) (hv : Iv ∪ Jv = Finset.univ) :
    let eL : Fin u.length ↪ Fin (u ++ v).length :=
      ⟨fun i ↦ ⟨i.1, by simp; omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let eR : Fin v.length ↪ Fin (u ++ v).length :=
      ⟨fun i ↦ ⟨u.length + i.1, by simp⟩,
        fun _ _ h ↦ Fin.ext (by
          have hv' : u.length + _ = u.length + _ := congrArg Fin.val h; omega)⟩
    let I := Iu.map eL ∪ Iv.map eR
    let J := Ju.map eL ∪ Jv.map eR
    Disjoint I J ∧ I ∪ J = Finset.univ ∧
      subword (u ++ v) I = subword u Iu ++ subword v Iv ∧
      subword (u ++ v) J = subword u Ju ++ subword v Jv := by
  intro eL eR I J
  have hLR_disj : ∀ (A : Finset (Fin u.length)) (B : Finset (Fin v.length)),
      Disjoint (A.map eL) (B.map eR) := fun A B ↦
    Finset.disjoint_left.mpr fun p hpA hpB ↦ by
      simp only [Finset.mem_map] at hpA hpB
      obtain ⟨a, _, ha⟩ := hpA; obtain ⟨b, _, hb⟩ := hpB
      have hval := congrArg Fin.val (ha.trans hb.symm)
      change a.1 = u.length + b.1 at hval
      have := a.2; omega
  have hdisj : Disjoint I J := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact Finset.disjoint_map eL |>.mpr hdu
    · exact hLR_disj Iu Jv
    · exact (hLR_disj Ju Iv).symm
    · exact Finset.disjoint_map eR |>.mpr hdv
  have huniv : I ∪ J = Finset.univ := by
    ext p; simp only [I, J, Finset.mem_union, Finset.mem_map, Finset.mem_univ, iff_true]
    by_cases hp : p.1 < u.length
    · let q : Fin u.length := ⟨p.1, hp⟩
      have hq : q ∈ Iu ∪ Ju := hu ▸ Finset.mem_univ q
      rcases Finset.mem_union.mp hq with hqI | hqJ
      · exact Or.inl (Or.inl ⟨q, hqI, Fin.ext rfl⟩)
      · exact Or.inr (Or.inl ⟨q, hqJ, Fin.ext rfl⟩)
    · have hp' : p.1 - u.length < v.length := by have := p.2; simp at this; omega
      let q : Fin v.length := ⟨p.1 - u.length, hp'⟩
      have hq : q ∈ Iv ∪ Jv := hv ▸ Finset.mem_univ q
      rcases Finset.mem_union.mp hq with hqI | hqJ
      · exact Or.inl (Or.inr ⟨q, hqI, Fin.ext (by change u.length + (p.1 - u.length) = p.1; omega)⟩)
      · exact Or.inr (Or.inr ⟨q, hqJ, Fin.ext (by change u.length + (p.1 - u.length) = p.1; omega)⟩)
  exact ⟨hdisj, huniv, subword_append_exact Iu Iv, subword_append_exact Ju Jv⟩

/-- Structural partition of `sepOnesWord a` into `(I, J)` from arbitrary `r, l : Fin (k + 1) → ℕ`
with `r i + l i = a i` and an indicator `chooseOne : Fin k → Bool` placing the `i`-th `1` in `I`
when `chooseOne i = true` and in `J` when `chooseOne i = false`. -/
theorem sepOnesWord_exists_partition :
    ∀ (k : ℕ) (a : Fin (k + 1) → ℕ) (r l : Fin (k + 1) → ℕ),
      (∀ i, r i + l i = a i) →
      (chooseOne : Fin k → Bool) →
      ∃ I J : Finset (Fin (sepOnesWord a).length),
        Disjoint I J ∧ I ∪ J = Finset.univ ∧
        (∀ i : Fin k, if chooseOne i then sepOnesOnePos a i ∈ I else sepOnesOnePos a i ∈ J) ∧
        subword (sepOnesWord a) I =
          List.replicate (r 0) false ++
            (List.ofFn fun i : Fin k ↦
              (if chooseOne i then [true] else []) ++ List.replicate (r i.succ) false).flatten ∧
        subword (sepOnesWord a) J =
          List.replicate (l 0) false ++
            (List.ofFn fun i : Fin k ↦
              (if chooseOne i then [] else [true]) ++ List.replicate (l i.succ) false).flatten := by
  intro k
  induction k with
  | zero =>
    intro a r l hrl _
    have hr0 : r 0 ≤ a 0 := by have := hrl 0; omega
    have hl0 : l 0 = a 0 - r 0 := by have := hrl 0; omega
    obtain ⟨hdisj, huniv, hsubI, hsubJ⟩ := replicate_split_sets (a 0) (r 0) hr0
    refine ⟨_, _, hdisj, huniv, fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · simpa [sepOnesWord_zero] using hsubI
    · simpa [sepOnesWord_zero, hl0] using hsubJ
  | succ k ih =>
    intro a r l hrl chooseOne
    let a' : Fin (k + 1) → ℕ := fun i ↦ a i.succ
    let r' : Fin (k + 1) → ℕ := fun i ↦ r i.succ
    let l' : Fin (k + 1) → ℕ := fun i ↦ l i.succ
    let choose' : Fin k → Bool := fun i ↦ chooseOne i.succ
    obtain ⟨I_tail, J_tail, hd_tail, hu_tail, ho_tail, hsI_tail, hsJ_tail⟩ :=
      ih a' r' l' (fun i ↦ hrl i.succ) choose'
    have hr0 : r 0 ≤ a 0 := by have := hrl 0; omega
    have hl0 : l 0 = a 0 - r 0 := by have := hrl 0; omega
    let sp0 := replicate_split_sets (a 0) (r 0) hr0
    let w0 := List.replicate (a 0) false
    let I0 : Finset (Fin w0.length) := Finset.univ.filter fun i ↦ i.1 < r 0
    let J0 : Finset (Fin w0.length) := Finset.univ.filter fun i ↦ r 0 ≤ i.1
    let I_one : Finset (Fin ([true] : List Bool).length) :=
      if chooseOne 0 then Finset.univ else ∅
    let J_one : Finset (Fin ([true] : List Bool).length) :=
      if chooseOne 0 then ∅ else Finset.univ
    have hd_one : Disjoint I_one J_one := by cases h : chooseOne 0 <;> simp [I_one, J_one, h]
    have hu_one : I_one ∪ J_one = Finset.univ := by cases h : chooseOne 0 <;> simp [I_one, J_one, h]
    have hsI_one : subword [true] I_one = if chooseOne 0 then [true] else [] := by
      cases h : chooseOne 0
      · simp only [h, Bool.false_eq_true, ↓reduceIte, I_one]; exact subword_empty [true]
      · simp only [h, ↓reduceIte, I_one]; exact subword_univ [true]
    have hsJ_one : subword [true] J_one = if chooseOne 0 then [] else [true] := by
      cases h : chooseOne 0
      · simp only [h, Bool.false_eq_true, ↓reduceIte, J_one]; exact subword_univ [true]
      · simp only [h, ↓reduceIte, J_one]; exact subword_empty [true]
    let eL1 : Fin ([true] : List Bool).length ↪ Fin ([true] ++ sepOnesWord a').length :=
      ⟨fun i ↦ ⟨i.1, by simp only [List.length_append, List.length_singleton]; omega⟩,
        fun _ _ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; exact h)⟩
    let eR1 : Fin (sepOnesWord a').length ↪ Fin ([true] ++ sepOnesWord a').length :=
      ⟨fun i ↦ ⟨1 + i.1, by
        simp only [List.length_append, List.length_singleton]; have := i.2; omega⟩,
        fun _ _ h ↦ Fin.ext (by have hv : 1 + _ = 1 + _ := congrArg Fin.val h; omega)⟩
    let p1 := pair_split_append_disj [true] (sepOnesWord a') I_one J_one I_tail J_tail
      hd_one hu_one hd_tail hu_tail
    let I_mid := I_one.map eL1 ∪ I_tail.map eR1
    let J_mid := J_one.map eL1 ∪ J_tail.map eR1
    let eL2 : Fin w0.length ↪ Fin (w0 ++ ([true] ++ sepOnesWord a')).length :=
      ⟨fun i ↦ ⟨i.1, by simp only [List.length_append]; have := i.2; omega⟩,
        fun _ _ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; exact h)⟩
    let eR2 : Fin ([true] ++ sepOnesWord a').length ↪
        Fin (w0 ++ ([true] ++ sepOnesWord a')).length :=
      ⟨fun i ↦ ⟨w0.length + i.1, by
        have hlt : i.1 < ([true] ++ sepOnesWord a').length := i.2
        have hlen : (w0 ++ ([true] ++ sepOnesWord a')).length =
            w0.length + ([true] ++ sepOnesWord a').length := List.length_append
        omega⟩,
        fun _ _ h ↦ Fin.ext (by
          have hv : w0.length + _ = w0.length + _ := congrArg Fin.val h; omega)⟩
    let p2 := pair_split_append_disj w0 ([true] ++ sepOnesWord a') I0 J0 I_mid J_mid
      sp0.1 sp0.2.1 p1.1 p1.2.1
    let I_raw := I0.map eL2 ∪ I_mid.map eR2
    let J_raw := J0.map eL2 ∪ J_mid.map eR2
    have hw : sepOnesWord a = w0 ++ ([true] ++ sepOnesWord a') := by
      rw [sepOnesWord_succ, List.append_assoc]
    let iso : Fin (w0 ++ ([true] ++ sepOnesWord a')).length ≃o Fin (sepOnesWord a).length :=
      Fin.castOrderIso (congrArg List.length hw.symm)
    let I := I_raw.map iso.toEquiv.toEmbedding
    let J := J_raw.map iso.toEquiv.toEmbedding
    have hdisj : Disjoint I J := Finset.disjoint_map _ |>.mpr p2.1
    have huniv : I ∪ J = Finset.univ := by
      rw [← Finset.map_union, p2.2.1]
      ext x; simp only [Finset.mem_map, Finset.mem_univ, RelIso.coe_fn_toEquiv,
        Equiv.toEmbedding_apply, true_and, iff_true]
      exact ⟨iso.symm x, iso.apply_symm_apply x⟩
    have hones : ∀ i : Fin (k + 1),
        if chooseOne i then sepOnesOnePos a i ∈ I else sepOnesOnePos a i ∈ J := by
      intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · have hpos : sepOnesOnePos a 0 = iso (eR2 (eL1 ⟨0, by simp⟩)) := by
          ext; simp [sepOnesOnePos_zero, iso, eR2, eL1, w0]
        cases h : chooseOne 0
        · simp only [Bool.false_eq_true, ↓reduceIte, hpos]
          refine Finset.mem_map.mpr ⟨eR2 (eL1 ⟨0, by simp⟩), ?_, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_,
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, by simp [J_one, h], rfl⟩), rfl⟩)
        · simp only [↓reduceIte, hpos]
          refine Finset.mem_map.mpr ⟨eR2 (eL1 ⟨0, by simp⟩), ?_, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_,
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, by simp [I_one, h], rfl⟩), rfl⟩)
      · have hpos : sepOnesOnePos a i'.succ = iso (eR2 (eR1 (sepOnesOnePos a' i'))) := by
          ext
          change (sepOnesOnePos a i'.succ).1 =
            w0.length + (1 + (sepOnesOnePos a' i').1)
          rw [sepOnesOnePos_succ]
          simp [w0, a', Nat.add_assoc]
        have ho := ho_tail i'
        change if chooseOne i'.succ then sepOnesOnePos a' i' ∈ I_tail
          else sepOnesOnePos a' i' ∈ J_tail at ho
        cases h : chooseOne i'.succ
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at ho ⊢
          rw [hpos]; refine Finset.mem_map.mpr ⟨eR2 (eR1 (sepOnesOnePos a' i')), ?_, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_,
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, ho, rfl⟩), rfl⟩)
        · simp only [h, ↓reduceIte] at ho ⊢
          rw [hpos]; refine Finset.mem_map.mpr ⟨eR2 (eR1 (sepOnesOnePos a' i')), ?_, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_,
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, ho, rfl⟩), rfl⟩)
    have hsubI_cast : subword (sepOnesWord a) I =
        subword (w0 ++ ([true] ++ sepOnesWord a')) I_raw := by
      rw [subword_cast' hw I]
      congr 1; ext x; simp only [I, Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
        have hval : y.1 = x.1 := by simpa [iso] using congrArg Fin.val hyx
        have hval' : z.1 = y.1 := by simpa [iso] using congrArg Fin.val hzy
        obtain rfl : z = x := Fin.ext (hval'.trans hval); exact hz
      · intro hx; exact ⟨iso x, ⟨x, hx, rfl⟩, by ext; simp [iso]⟩
    have hsubJ_cast : subword (sepOnesWord a) J =
        subword (w0 ++ ([true] ++ sepOnesWord a')) J_raw := by
      rw [subword_cast' hw J]
      congr 1; ext x; simp only [J, Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
        have hval : y.1 = x.1 := by simpa [iso] using congrArg Fin.val hyx
        have hval' : z.1 = y.1 := by simpa [iso] using congrArg Fin.val hzy
        obtain rfl : z = x := Fin.ext (hval'.trans hval); exact hz
      · intro hx; exact ⟨iso x, ⟨x, hx, rfl⟩, by ext; simp [iso]⟩
    refine ⟨I, J, hdisj, huniv, hones, ?_, ?_⟩
    · rw [hsubI_cast, show subword (w0 ++ ([true] ++ sepOnesWord a')) I_raw =
          subword w0 I0 ++ subword ([true] ++ sepOnesWord a') I_mid from p2.2.2.1,
        show subword ([true] ++ sepOnesWord a') I_mid =
          subword [true] I_one ++ subword (sepOnesWord a') I_tail from p1.2.2.1,
        sp0.2.2.1, hsI_one, hsI_tail]
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [r', choose', List.append_assoc]
    · rw [hsubJ_cast, show subword (w0 ++ ([true] ++ sepOnesWord a')) J_raw =
          subword w0 J0 ++ subword ([true] ++ sepOnesWord a') J_mid from p2.2.2.2,
        show subword ([true] ++ sepOnesWord a') J_mid =
          subword [true] J_one ++ subword (sepOnesWord a') J_tail from p1.2.2.2,
        sp0.2.2.2, hl0, hsJ_one, hsJ_tail]
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [l', choose', List.append_assoc]

private theorem sepOnes_even_subword_eq (m : ℕ) (r : Fin (2 * m + 1) → ℕ) :
    List.replicate (r 0) false ++
      (List.ofFn fun i : Fin (2 * m) ↦
        (if decide (i.1 % 2 = 0) then [true] else []) ++ List.replicate (r i.succ) false).flatten =
    sepOnesWord (fun i : Fin (m + 1) ↦
      if _ : i.1 = 0 then r 0 else r ⟨2 * i.1 - 1, by omega⟩ + r ⟨2 * i.1, by omega⟩) := by
  induction m with
  | zero => simp [sepOnesWord_zero]
  | succ m ih =>
    let r' : Fin (2 * m + 1) → ℕ := fun k ↦ r ⟨k.1 + 2, by omega⟩
    have ih' := ih r'
    have hsplit : (List.ofFn fun i : Fin (2 * (m + 1)) ↦
        (if decide (i.1 % 2 = 0) then [true] else []) ++ List.replicate (r i.succ) false) =
        [[true] ++ List.replicate (r ⟨1, by omega⟩) false,
         [] ++ List.replicate (r ⟨2, by omega⟩) false] ++
        (List.ofFn fun i : Fin (2 * m) ↦
          (if decide (i.1 % 2 = 0) then [true] else []) ++ List.replicate (r' i.succ) false) := by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.val_zero, Nat.zero_mod, decide_true, ↓reduceIte, Fin.val_succ, zero_add]
      rw [List.cons_append, List.cons_append, List.nil_append]
      refine congrArg (_ :: ·) (congrArg₂ List.cons ?_ ?_)
      · have h2 : (Fin.succ 0 : Fin (2 * (m + 1))).succ = ⟨2, by omega⟩ := by ext; simp
        change [] ++ List.replicate (r ((Fin.succ 0 : Fin (2 * (m + 1))).succ)) false =
          [] ++ List.replicate (r ⟨2, by omega⟩) false
        rw [h2]
      · refine congrArg List.ofFn (funext fun i ↦ ?_)
        have hdec : decide ((i.1 + 1 + 1) % 2 = 0) = decide (i.1 % 2 = 0) :=
          congrArg (fun x ↦ decide (x = 0)) (by omega)
        refine congrArg₂ (· ++ ·) (by simp only [hdec])
          (congrArg (List.replicate · false) rfl)
    rw [hsplit, List.flatten_append, List.flatten_cons, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    simp only [List.nil_append]
    rw [sepOnesWord_succ, List.append_assoc, List.append_assoc, List.append_assoc]
    congr 1; congr 1
    rcases m with _ | m
    · simp only [List.ofFn_zero, List.flatten_nil, List.append_nil,
        sepOnesWord_zero, ← List.replicate_add]
      rfl
    · have ih'' := congrArg (List.replicate (r ⟨1, by omega⟩) false ++ ·) ih'
      simp only [sepOnesWord_succ, ← List.append_assoc, ← List.replicate_add, r'] at ih''
      rw [← List.append_assoc, ← List.replicate_add]
      refine ih''.trans ?_
      rw [sepOnesWord_succ]
      refine congrArg ((List.replicate _ false ++ [true]) ++ ·)
        (congrArg sepOnesWord (funext fun i ↦ ?_))
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      refine congrArg₂ (· + ·) (congrArg r ?_) (congrArg r ?_) <;> (ext; dsimp; omega)

private theorem sepOnes_odd_subword_eq (m : ℕ) (l : Fin (2 * m + 1) → ℕ) :
    List.replicate (l 0) false ++
      (List.ofFn fun i : Fin (2 * m) ↦
        (if decide (i.1 % 2 = 0) then [] else [true]) ++ List.replicate (l i.succ) false).flatten =
    sepOnesWord (fun i : Fin (m + 1) ↦
      if _ : i.1 = m then l ⟨2 * m, by omega⟩
      else l ⟨2 * i.1, by omega⟩ + l ⟨2 * i.1 + 1, by omega⟩) := by
  induction m with
  | zero => simp [sepOnesWord_zero]
  | succ m ih =>
    let l' : Fin (2 * m + 1) → ℕ := fun k ↦ l ⟨k.1 + 2, by omega⟩
    have ih' := ih l'
    have hsplit : (List.ofFn fun i : Fin (2 * (m + 1)) ↦
        (if decide (i.1 % 2 = 0) then [] else [true]) ++ List.replicate (l i.succ) false) =
        [[] ++ List.replicate (l ⟨1, by omega⟩) false,
         [true] ++ List.replicate (l ⟨2, by omega⟩) false] ++
        (List.ofFn fun i : Fin (2 * m) ↦
          (if decide (i.1 % 2 = 0) then [] else [true]) ++ List.replicate (l' i.succ) false) := by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.val_zero, Nat.zero_mod, decide_true, ↓reduceIte, Fin.val_succ, zero_add]
      rw [List.cons_append, List.cons_append, List.nil_append]
      refine congrArg (_ :: ·) (congrArg₂ List.cons ?_ ?_)
      · have h2 : (Fin.succ 0 : Fin (2 * (m + 1))).succ = ⟨2, by omega⟩ := by ext; simp
        change [true] ++ List.replicate (l ((Fin.succ 0 : Fin (2 * (m + 1))).succ)) false =
          [true] ++ List.replicate (l ⟨2, by omega⟩) false
        rw [h2]
      · refine congrArg List.ofFn (funext fun i ↦ ?_)
        have hdec : decide ((i.1 + 1 + 1) % 2 = 0) = decide (i.1 % 2 = 0) :=
          congrArg (fun x ↦ decide (x = 0)) (by omega)
        refine congrArg₂ (· ++ ·) (by simp only [hdec])
          (congrArg (List.replicate · false) rfl)
    rw [hsplit, List.flatten_append, List.flatten_cons, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    simp only [List.nil_append]
    have hl'0 : l' 0 = l ⟨2, by omega⟩ := rfl
    have hrew : List.replicate (l 0) false ++
        (List.replicate (l ⟨1, by omega⟩) false ++
          ([true] ++ List.replicate (l ⟨2, by omega⟩) false) ++
          (List.ofFn fun i : Fin (2 * m) ↦
            (if decide (i.1 % 2 = 0) then [] else [true]) ++
              List.replicate (l' i.succ) false).flatten) =
        List.replicate (l 0 + l ⟨1, by omega⟩) false ++
          ([true] ++ (List.replicate (l' 0) false ++
            (List.ofFn fun i : Fin (2 * m) ↦
              (if decide (i.1 % 2 = 0) then [] else [true]) ++
                List.replicate (l' i.succ) false).flatten)) := by
      rw [hl'0]
      simp only [List.append_assoc, List.replicate_add]
    rw [hrew, ih', sepOnesWord_succ, List.append_assoc]
    refine congrArg (_ ++ ·) (congrArg ([true] ++ ·) (congrArg sepOnesWord (funext fun i ↦ ?_)))
    rcases eq_or_ne i.1 m with hi | hi
    · simp only [hi, ↓reduceDIte, Fin.val_succ, l']; congr 1
    · simp only [hi, ↓reduceDIte, Fin.val_succ, show i.1 + 1 ≠ m + 1 by omega, l']
      refine congrArg₂ (· + ·) (congrArg l ?_) (congrArg l ?_) <;> (ext; dsimp; omega)

/-- Extraction of block counts `r, l` and exact subword representations for any partition `(I, J)`
of `sepOnesWord a` satisfying `chooseOne`. -/
theorem sepOnesWord_extract_partition :
    ∀ (k : ℕ) (a : Fin (k + 1) → ℕ)
      (I J : Finset (Fin (sepOnesWord a).length)),
      Disjoint I J → I ∪ J = Finset.univ →
      (chooseOne : Fin k → Bool) →
      (∀ i : Fin k, if chooseOne i then sepOnesOnePos a i ∈ I else sepOnesOnePos a i ∈ J) →
      ∃ r l : Fin (k + 1) → ℕ,
        (∀ i, r i + l i = a i) ∧
        subword (sepOnesWord a) I =
          List.replicate (r 0) false ++
            (List.ofFn fun i : Fin k ↦
              (if chooseOne i then [true] else []) ++ List.replicate (r i.succ) false).flatten ∧
        subword (sepOnesWord a) J =
          List.replicate (l 0) false ++
            (List.ofFn fun i : Fin k ↦
              (if chooseOne i then [] else [true]) ++ List.replicate (l i.succ) false).flatten := by
  intro k
  induction k with
  | zero =>
    intro a I J hdisj huniv _ _
    let e := Fin.castOrderIso (congrArg List.length (sepOnesWord_zero a))
    let I0 := I.map e.toEquiv.toEmbedding
    let J0 := J.map e.toEquiv.toEmbedding
    have hd0 : Disjoint I0 J0 := Finset.disjoint_map _ |>.mpr hdisj
    have hu0 : I0 ∪ J0 = Finset.univ := by
      rw [← Finset.map_union, huniv]; ext x
      simp only [Finset.mem_map, Finset.mem_univ, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply,
        true_and, iff_true]
      exact ⟨e.symm x, e.apply_symm_apply x⟩
    have hcard : I0.card + J0.card = a 0 := by
      rw [← Finset.card_union_of_disjoint hd0, hu0, Finset.card_univ, Fintype.card_fin,
        List.length_replicate]
    refine ⟨fun _ ↦ I0.card, fun _ ↦ J0.card, fun i ↦ by fin_cases i; exact hcard, ?_, ?_⟩
    · simp only [List.ofFn_zero, List.flatten_nil, List.append_nil]
      rw [subword_cast' (sepOnesWord_zero a) I, subword_replicate']
    · simp only [List.ofFn_zero, List.flatten_nil, List.append_nil]
      rw [subword_cast' (sepOnesWord_zero a) J, subword_replicate']
  | succ k ih =>
    intro a I J hdisj huniv chooseOne hones
    let w0 := List.replicate (a 0) false
    let a' : Fin (k + 1) → ℕ := fun i ↦ a i.succ
    let w_mid := [true] ++ sepOnesWord a'
    have hw : sepOnesWord a = w0 ++ w_mid := by
      rw [sepOnesWord_succ, List.append_assoc]
    let e := Fin.castOrderIso (congrArg List.length hw)
    let I_all := I.map e.toEquiv.toEmbedding
    let J_all := J.map e.toEquiv.toEmbedding
    let I0 := leftSlice' w0 w_mid I_all
    let J0 := leftSlice' w0 w_mid J_all
    let I_mid := rightSlice' w0 w_mid I_all
    let J_mid := rightSlice' w0 w_mid J_all
    let I_one := leftSlice' [true] (sepOnesWord a') I_mid
    let J_one := leftSlice' [true] (sepOnesWord a') J_mid
    let I_tail := rightSlice' [true] (sepOnesWord a') I_mid
    let J_tail := rightSlice' [true] (sepOnesWord a') J_mid
    have hd_all : Disjoint I_all J_all := Finset.disjoint_map _ |>.mpr hdisj
    have hu_all : I_all ∪ J_all = Finset.univ := by
      rw [← Finset.map_union, huniv]; ext x
      simp only [Finset.mem_map, Finset.mem_univ, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply,
        true_and, iff_true]
      exact ⟨e.symm x, e.apply_symm_apply x⟩
    have hd0 : Disjoint I0 J0 := Finset.disjoint_left.mpr fun i hi hj ↦ by
      rw [mem_leftSlice'] at hi hj; exact Finset.disjoint_left.mp hd_all hi hj
    have hu0 : I0 ∪ J0 = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rw [mem_leftSlice', mem_leftSlice', ← Finset.mem_union, hu_all]; exact Finset.mem_univ _
    have hcard0 : I0.card + J0.card = a 0 := by
      rw [← Finset.card_union_of_disjoint hd0, hu0, Finset.card_univ, Fintype.card_fin,
        List.length_replicate]
    have hd_tail : Disjoint I_tail J_tail := Finset.disjoint_left.mpr fun i hi hj ↦ by
      simp only [I_tail, J_tail, I_mid, J_mid, mem_rightSlice'] at hi hj
      exact Finset.disjoint_left.mp hd_all hi hj
    have hu_tail : I_tail ∪ J_tail = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      simp only [I_tail, J_tail, I_mid, J_mid, mem_rightSlice']
      rw [← Finset.mem_union, hu_all]; exact Finset.mem_univ _
    have ho_tail : ∀ i : Fin k,
        if chooseOne i.succ then sepOnesOnePos a' i ∈ I_tail else sepOnesOnePos a' i ∈ J_tail := by
      intro i
      have ho := hones i.succ
      have hpos : e (sepOnesOnePos a i.succ) =
          ⟨w0.length + (1 + (sepOnesOnePos a' i).1), by
            have hlt : (sepOnesOnePos a' i).1 < (sepOnesWord a').length :=
              (sepOnesOnePos a' i).2
            change w0.length + (1 + (sepOnesOnePos a' i).1) < (w0 ++ w_mid).length
            simp only [w_mid, List.length_append, List.length_singleton]; omega⟩ := by
        ext
        change (sepOnesOnePos a i.succ).1 = w0.length + (1 + (sepOnesOnePos a' i).1)
        rw [sepOnesOnePos_succ]
        simp [w0, a', Nat.add_assoc]
      cases h : chooseOne i.succ <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, I_tail, J_tail, mem_rightSlice',
          I_mid, J_mid, I_all, J_all, Finset.mem_map, RelIso.coe_fn_toEquiv,
          Equiv.toEmbedding_apply] at ho ⊢
      · exact ⟨sepOnesOnePos a i.succ, ho, by rw [hpos]; rfl⟩
      · exact ⟨sepOnesOnePos a i.succ, ho, by rw [hpos]; rfl⟩
    obtain ⟨r', l', hrl', hsI_tail, hsJ_tail⟩ :=
      ih a' I_tail J_tail hd_tail hu_tail (fun i ↦ chooseOne i.succ) ho_tail
    have hI_one : subword [true] I_one = if chooseOne 0 then [true] else [] := by
      have ho0 := hones 0
      have hpos : e (sepOnesOnePos a 0) =
          ⟨w0.length + 0, by simp [w0, w_mid]⟩ := by
        ext; simp [e, w0, sepOnesOnePos_zero]
      cases h : chooseOne 0
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ho0 ⊢
        have hnot : (⟨0, by decide⟩ : Fin ([true] : List Bool).length) ∉ I_one := by
          intro hmem
          simp only [I_one, I_mid, I_all, mem_leftSlice', mem_rightSlice', Finset.mem_map,
            RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply] at hmem
          obtain ⟨q, hq, hqe⟩ := hmem
          have hqeq : q = sepOnesOnePos a 0 := by
            apply e.injective; ext; simpa [hpos] using congrArg Fin.val hqe
          subst hqeq; exact Finset.disjoint_left.mp hdisj hq ho0
        have heq : I_one = ∅ := Finset.ext fun x ↦ by
          have hx0 : x = ⟨0, by decide⟩ := Fin.ext (Fin.val_eq_zero x)
          subst hx0; simpa using hnot
        rw [heq, subword_empty]
      · simp only [h, ↓reduceIte] at ho0 ⊢
        have hmem : (⟨0, by decide⟩ : Fin ([true] : List Bool).length) ∈ I_one := by
          simp only [I_one, I_mid, I_all, mem_leftSlice', mem_rightSlice', Finset.mem_map,
            RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply]
          exact ⟨sepOnesOnePos a 0, ho0, by rw [hpos]⟩
        have heq : I_one = Finset.univ := Finset.ext fun x ↦ by
          have hx0 : x = ⟨0, by decide⟩ := Fin.ext (Fin.val_eq_zero x)
          subst hx0; simpa using hmem
        rw [heq, subword_univ]
    have hJ_one : subword [true] J_one = if chooseOne 0 then [] else [true] := by
      have ho0 := hones 0
      have hpos : e (sepOnesOnePos a 0) =
          ⟨w0.length + 0, by simp [w0, w_mid]⟩ := by
        ext; simp [e, w0, sepOnesOnePos_zero]
      cases h : chooseOne 0
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at ho0 ⊢
        have hmem : (⟨0, by decide⟩ : Fin ([true] : List Bool).length) ∈ J_one := by
          simp only [J_one, J_mid, J_all, mem_leftSlice', mem_rightSlice', Finset.mem_map,
            RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply]
          exact ⟨sepOnesOnePos a 0, ho0, by rw [hpos]⟩
        have heq : J_one = Finset.univ := Finset.ext fun x ↦ by
          have hx0 : x = ⟨0, by decide⟩ := Fin.ext (Fin.val_eq_zero x)
          subst hx0; simpa using hmem
        rw [heq, subword_univ]
      · simp only [h, ↓reduceIte] at ho0 ⊢
        have hnot : (⟨0, by decide⟩ : Fin ([true] : List Bool).length) ∉ J_one := by
          intro hmem
          simp only [J_one, J_mid, J_all, mem_leftSlice', mem_rightSlice', Finset.mem_map,
            RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply] at hmem
          obtain ⟨q, hq, hqe⟩ := hmem
          have hqeq : q = sepOnesOnePos a 0 := by
            apply e.injective; ext; simpa [hpos] using congrArg Fin.val hqe
          subst hqeq; exact Finset.disjoint_right.mp hdisj hq ho0
        have heq : J_one = ∅ := Finset.ext fun x ↦ by
          have hx0 : x = ⟨0, by decide⟩ := Fin.ext (Fin.val_eq_zero x)
          subst hx0; simpa using hnot
        rw [heq, subword_empty]
    let r : Fin (k + 2) → ℕ := Fin.cases I0.card r'
    let l : Fin (k + 2) → ℕ := Fin.cases J0.card l'
    refine ⟨r, l, fun i ↦ ?_, ?_, ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact hcard0
      · exact hrl' i'
    · rw [subword_cast' hw I, subword_append_split' w0 w_mid I_all,
        subword_append_split' [true] (sepOnesWord a') I_mid]
      change subword w0 I0 ++ (subword [true] I_one ++ subword (sepOnesWord a') I_tail) = _
      rw [subword_replicate', hI_one, hsI_tail]
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [r, Fin.cases_zero, Fin.cases_succ, List.append_assoc]
    · rw [subword_cast' hw J, subword_append_split' w0 w_mid J_all,
        subword_append_split' [true] (sepOnesWord a') J_mid]
      change subword w0 J0 ++ (subword [true] J_one ++ subword (sepOnesWord a') J_tail) = _
      rw [subword_replicate', hJ_one, hsJ_tail]
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [l, Fin.cases_zero, Fin.cases_succ, List.append_assoc]

private theorem sepOnesDegreeSplit_exists_perfectTwins {m : ℕ} (hm : 1 ≤ m)
    {a : Fin (2 * m + 1) → ℕ} (S : SepOnesDegreeSplit m a) :
    ∃ I J : Finset (Fin (sepOnesWord a).length),
      IsPerfectTwins (sepOnesWord a) I J ∧
        (∀ i : Fin (2 * m),
          if i.1 % 2 = 0 then sepOnesOnePos a i ∈ I else sepOnesOnePos a i ∈ J) ∧
        subword (sepOnesWord a) I = sepOnesTwinWord S := by
  obtain ⟨I, J, hdisj, huniv, hones, hsI, hsJ⟩ :=
    sepOnesWord_exists_partition (2 * m) a S.r S.l S.r_add_l (fun i ↦ decide (i.1 % 2 = 0))
  have hsI_eq : subword (sepOnesWord a) I = sepOnesTwinWord S := by
    rw [hsI, sepOnes_even_subword_eq, sepOnesTwinWord_def]
  have hsJ_eq : subword (sepOnesWord a) J = sepOnesTwinWord S := by
    rw [hsJ, sepOnes_odd_subword_eq, sepOnesTwinWord_def]
    congr 1; ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rcases m with _ | m
      · omega
      · simp only [Fin.val_zero, show (0 : ℕ) ≠ m + 1 by omega, ↓reduceDIte]
        exact (S.zero_eq (by omega)).symm
    · rcases eq_or_ne i'.1 (m - 1) with hi' | hi'
      · have hm1 : i'.1 + 1 = m := by omega
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        have hdif' : (if h : i'.1 + 1 = m then S.l ⟨2 * m, by omega⟩
            else S.l ⟨2 * (i'.1 + 1), by omega⟩ + S.l ⟨2 * (i'.1 + 1) + 1, by omega⟩) =
            S.l ⟨2 * m, by omega⟩ := by simp [hm1]
        rw [hdif']
        have h1 : (⟨2 * m - 1, by omega⟩ : Fin (2 * m + 1)) =
            ⟨2 * (i'.1 + 1) - 1, by omega⟩ := by ext; dsimp; omega
        have h2 : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) =
            ⟨2 * (i'.1 + 1), by omega⟩ := by ext; dsimp; omega
        rw [← h1, ← h2]
        exact (S.last_eq hm).symm
      · have hne_m : i'.1 + 1 ≠ m := by omega
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        have hdif' : (if h : i'.1 + 1 = m then S.l ⟨2 * m, by omega⟩
            else S.l ⟨2 * (i'.1 + 1), by omega⟩ + S.l ⟨2 * (i'.1 + 1) + 1, by omega⟩) =
            S.l ⟨2 * (i'.1 + 1), by omega⟩ + S.l ⟨2 * (i'.1 + 1) + 1, by omega⟩ := by
          simp [hne_m]
        rw [hdif']
        have hmid_i := S.mid_eq ⟨i'.1, by omega⟩
        have h1 : (⟨2 * (i'.1 + 1) - 1, by omega⟩ : Fin (2 * m + 1)) =
            ⟨2 * i'.1 + 1, by omega⟩ := by ext; dsimp; omega
        have h2 : (⟨2 * (i'.1 + 1), by omega⟩ : Fin (2 * m + 1)) =
            ⟨2 * i'.1 + 2, by omega⟩ := by ext; dsimp; omega
        have h4 : (⟨2 * (i'.1 + 1) + 1, by omega⟩ : Fin (2 * m + 1)) =
            ⟨2 * i'.1 + 3, by omega⟩ := by ext; dsimp; omega
        rw [h1, h2, h4]
        exact hmid_i.symm
  have hones' : ∀ i : Fin (2 * m),
      if i.1 % 2 = 0 then sepOnesOnePos a i ∈ I else sepOnesOnePos a i ∈ J := fun i ↦ by
    simpa only [decide_eq_true_eq] using hones i
  refine ⟨I, J, isPerfectTwins_iff_union_eq_univ.mpr ⟨?_, huniv⟩, hones', hsI_eq⟩
  rw [isTwins_iff]
  exact ⟨hdisj, hsI_eq.trans hsJ_eq.symm⟩

/-- **Alternating-Ones Shuffle Square Degree-Split Characterization**: an even binary word
$W = \mathtt{0}^{a_0} \mathtt{1} \mathtt{0}^{a_1} \mathtt{1} \cdots \mathtt{1} \mathtt{0}^{a_{2m}}$
($m \ge 1$, $a_i \ge 0$) has perfect twins with alternating $\mathtt{1}$'s if and only if
`SepOnesDegreeSplit m a` is inhabited. -/
theorem hasAlternatingOnesTwins_iff_nonempty_sepOnesDegreeSplit {m : ℕ} (hm : 1 ≤ m)
    (a : Fin (2 * m + 1) → ℕ) :
    HasAlternatingOnesTwins a ↔ Nonempty (SepOnesDegreeSplit m a) := by
  constructor
  · rintro ⟨I, J, hperf, hones⟩
    rw [isPerfectTwins_iff_union_eq_univ, isTwins_iff] at hperf
    obtain ⟨⟨hdisj, hsub⟩, huniv⟩ := hperf
    have hones' : ∀ i : Fin (2 * m),
        if decide (i.1 % 2 = 0) then sepOnesOnePos a i ∈ I else sepOnesOnePos a i ∈ J := fun i ↦ by
      simpa only [decide_eq_true_eq] using hones i
    obtain ⟨r, l, hrl, hsI, hsJ⟩ :=
      sepOnesWord_extract_partition (2 * m) a I J hdisj huniv (fun i ↦ decide (i.1 % 2 = 0)) hones'
    rw [sepOnes_even_subword_eq] at hsI
    rw [sepOnes_odd_subword_eq] at hsJ
    have hfun := sepOnesWord_inj (hsI.symm.trans (hsub.trans hsJ))
    refine ⟨⟨r, l, hrl, ?_, fun i ↦ ?_, ?_⟩⟩
    · intro _; have h0 := congrFun hfun 0
      simpa [show (0 : ℕ) ≠ m by omega] using h0
    · have hi := congrFun hfun ⟨i.1 + 1, by omega⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        show i.1 + 1 ≠ m by omega] at hi
      have h1 : (⟨2 * (i.1 + 1) - 1, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * i.1 + 1, by omega⟩ := by ext; simp; omega
      have h2 : (⟨2 * (i.1 + 1), by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * i.1 + 2, by omega⟩ := by ext; simp; omega
      have h3 : (⟨2 * (i.1 + 1) + 1, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * i.1 + 3, by omega⟩ := by ext; simp; omega
      rw [h1, h2, h3] at hi
      exact hi
    · intro _; have hlast := congrFun hfun ⟨m, by omega⟩
      simp only [Nat.ne_of_gt hm, ↓reduceDIte] at hlast
      exact hlast
  · rintro ⟨S⟩
    obtain ⟨I, J, hperf, hones, _⟩ := sepOnesDegreeSplit_exists_perfectTwins hm S
    exact ⟨I, J, hperf, hones⟩

/-- When `S : SepOnesDegreeSplit m a` ($m \ge 1$), `sepOnesWord a` admits perfect twins with
alternating $\mathtt{1}$'s whose twin subword is `sepOnesTwinWord S`. -/
theorem sepOnesDegreeSplit_subword {m : ℕ} (hm : 1 ≤ m) {a : Fin (2 * m + 1) → ℕ}
    (S : SepOnesDegreeSplit m a) :
    ∃ I J : Finset (Fin (sepOnesWord a).length),
      IsPerfectTwins (sepOnesWord a) I J ∧
        subword (sepOnesWord a) I = sepOnesTwinWord S ∧
        (∀ i : Fin (2 * m),
          if i.1 % 2 = 0 then sepOnesOnePos a i ∈ I else sepOnesOnePos a i ∈ J) := by
  obtain ⟨I, J, hperf, hones, hsub⟩ := sepOnesDegreeSplit_exists_perfectTwins hm S
  exact ⟨I, J, hperf, hsub, hones⟩

/-! ### Specializations to $m = 1$, $a_i = 0$ benchmark, and $m = 2$ -/

private theorem isPerfectTwins_symm {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsPerfectTwins w I J) : IsPerfectTwins w J I := by
  rw [isPerfectTwins_iff_union_eq_univ, isTwins_iff] at h ⊢
  exact ⟨⟨h.1.1.symm, h.1.2.symm⟩, Finset.union_comm I J ▸ h.2⟩

/-- For two separated $\mathtt{1}$'s ($m = 1$), `sepOnesWord ![a₀, a₁, a₂]` is a shuffle square if
and only if it admits perfect twins with alternating $\mathtt{1}$'s. -/
theorem isShuffleSquare_sepOnesWord_one_iff_hasAlternatingOnesTwins (a₀ a₁ a₂ : ℕ) :
    IsShuffleSquare (sepOnesWord ![a₀, a₁, a₂]) ↔
      HasAlternatingOnesTwins (m := 1) ![a₀, a₁, a₂] := by
  refine ⟨?_, HasAlternatingOnesTwins.isShuffleSquare⟩
  intro hss
  rw [isShuffleSquare_iff] at hss
  obtain ⟨I, J, hperf⟩ := hss
  have hperf' := hperf
  rw [isPerfectTwins_iff_union_eq_univ, isTwins_iff] at hperf'
  obtain ⟨⟨hdisj, hsub⟩, huniv⟩ := hperf'
  let c : Fin 2 → Bool := fun i ↦ decide (sepOnesOnePos ![a₀, a₁, a₂] i ∈ I)
  have hc : ∀ i : Fin 2,
      if c i then sepOnesOnePos ![a₀, a₁, a₂] i ∈ I else sepOnesOnePos ![a₀, a₁, a₂] i ∈ J := by
    intro i
    by_cases hi : sepOnesOnePos ![a₀, a₁, a₂] i ∈ I
    · simp [c, hi]
    · simp only [c, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmem : sepOnesOnePos ![a₀, a₁, a₂] i ∈ I ∪ J := huniv ▸ Finset.mem_univ _
      exact (Finset.mem_union.mp hmem).resolve_left hi
  obtain ⟨r, l, _, hsI, hsJ⟩ :=
    sepOnesWord_extract_partition 2 ![a₀, a₁, a₂] I J hdisj huniv c hc
  have hcnt : (subword (sepOnesWord ![a₀, a₁, a₂]) I).count true =
      (subword (sepOnesWord ![a₀, a₁, a₂]) J).count true := congrArg (List.count true) hsub
  rw [hsI, hsJ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero] at hcnt
  have hfin1 : (Fin.succ 0 : Fin 2) = 1 := rfl
  rw [hfin1] at hcnt
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append,
    List.count_replicate] at hcnt
  have hc0 := hc 0
  have hc1 := hc 1
  cases h0 : c 0 <;> cases h1 : c 1 <;> simp only [h0, h1] at hcnt hc0 hc1
  · simp at hcnt
  · refine ⟨J, I, isPerfectTwins_symm hperf, fun i ↦ ?_⟩
    fin_cases i <;> simp_all
  · refine ⟨I, J, hperf, fun i ↦ ?_⟩
    fin_cases i <;> simp_all
  · simp at hcnt

/-- Complete shuffle-square characterization for
$W = \mathtt{0}^{a_0}\mathtt{10}^{a_1}\mathtt{10}^{a_2}$ ($a_0, a_1, a_2 \ge 0$). -/
theorem isShuffleSquare_sepOnesWord_one_iff (a₀ a₁ a₂ : ℕ) :
    IsShuffleSquare (sepOnesWord ![a₀, a₁, a₂]) ↔
      Even (a₀ + a₁ + a₂) ∧ a₁ ≤ a₀ + a₂ ∧ (a₁ = 0 → Even a₂) := by
  rw [isShuffleSquare_sepOnesWord_one_iff_hasAlternatingOnesTwins,
    hasAlternatingOnesTwins_iff_nonempty_sepOnesDegreeSplit (m := 1) (by decide)]
  constructor
  · rintro ⟨S⟩
    have h0 := S.r_add_l 0
    have h1 := S.r_add_l 1
    have h2 := S.r_add_l 2
    have hz := S.zero_eq (by decide)
    have hl := S.last_eq (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    change S.r 0 = S.l 0 + S.l 1 at hz
    change S.r 1 + S.r 2 = S.l 2 at hl
    refine ⟨⟨S.l 0 + S.l 1 + S.r 1 + S.r 2, by omega⟩, by omega,
      fun ha1 ↦ ⟨S.r 2, by omega⟩⟩
  · rintro ⟨⟨k, hk⟩, hle, hz0⟩
    by_cases hpar : (a₁ - a₀) % 2 = a₂ % 2
    · let r₁ := a₁ - a₀
      let r : Fin 3 → ℕ := ![(a₀ + a₁ - r₁) / 2, r₁, (a₂ - r₁) / 2]
      refine ⟨⟨r, fun i ↦ ![a₀, a₁, a₂] i - r i, fun i ↦ ?_, fun _ ↦ ?_,
        fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩⟩
      · fin_cases i <;> simp [r, r₁] <;> omega
      · simp [r, r₁]; omega
      · change r 1 + r 2 = _
        simp [r, r₁]; omega
    · have ha1_pos : 0 < a₁ := by
        by_contra h0
        have ha1z : a₁ = 0 := by omega
        obtain ⟨m₂, hm₂⟩ := hz0 ha1z
        omega
      let r₁ := a₁ - a₀ + 1
      let r : Fin 3 → ℕ := ![(a₀ + a₁ - r₁) / 2, r₁, (a₂ - r₁) / 2]
      refine ⟨⟨r, fun i ↦ ![a₀, a₁, a₂] i - r i, fun i ↦ ?_, fun _ ↦ ?_,
        fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩⟩
      · fin_cases i <;> simp [r, r₁] <;> omega
      · simp [r, r₁]; omega
      · change r 1 + r 2 = _
        simp [r, r₁]; omega

/-- For $a_1 \ge 1$, $W = \mathtt{0}^{a_0}\mathtt{1}\mathtt{0}^{a_1}\mathtt{1}\mathtt{0}^{a_2}$ is
a shuffle square if and only if $a_0 + a_1 + a_2$ is even and $a_1 \le a_0 + a_2$. -/
theorem isShuffleSquare_sepOnesWord_one_of_pos_iff {a₀ a₁ a₂ : ℕ} (ha₁ : 0 < a₁) :
    IsShuffleSquare (sepOnesWord ![a₀, a₁, a₂]) ↔ Even (a₀ + a₁ + a₂) ∧ a₁ ≤ a₀ + a₂ := by
  rw [isShuffleSquare_sepOnesWord_one_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun h0 ↦ absurd h0 ha₁.ne'⟩⟩

/-- Boundary case $a_0 = 0$: $\mathtt{1}\mathtt{0}^{a_1}\mathtt{1}\mathtt{0}^{a_2}$ is a shuffle
square if and only if $a_1 + a_2$ is even and $a_1 \le a_2$. -/
theorem isShuffleSquare_one_zero_two_iff (a₁ a₂ : ℕ) :
    IsShuffleSquare (sepOnesWord ![0, a₁, a₂]) ↔ Even (a₁ + a₂) ∧ a₁ ≤ a₂ := by
  rw [isShuffleSquare_sepOnesWord_one_iff]
  simp only [zero_add]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun ha1 ↦ ?_⟩⟩
  simpa [ha1] using h1

/-- Boundary case $a_2 = 0$: $\mathtt{0}^{a_0}\mathtt{1}\mathtt{0}^{a_1}\mathtt{1}$ ($a_1 \ge 1$) is
a shuffle square if and only if $a_0 + a_1$ is even and $a_1 \le a_0$. -/
theorem isShuffleSquare_zero_one_two_iff {a₀ a₁ : ℕ} (ha₁ : 0 < a₁) :
    IsShuffleSquare (sepOnesWord ![a₀, a₁, 0]) ↔ Even (a₀ + a₁) ∧ a₁ ≤ a₀ := by
  simpa using isShuffleSquare_sepOnesWord_one_of_pos_iff (a₀ := a₀) (a₂ := 0) ha₁

/-- Boundary case $a_0 = a_2 = 0$: $\mathtt{1}\mathtt{0}^{a_1}\mathtt{1}$ is never a shuffle square
for $a_1 \ge 1$. -/
theorem not_isShuffleSquare_one_zero_one {a₁ : ℕ} (ha₁ : 0 < a₁) :
    ¬ IsShuffleSquare (sepOnesWord ![0, a₁, 0]) := by
  rw [isShuffleSquare_one_zero_two_iff]
  omega

/-- Zero-block parameters for the $10$-ones word
$W = \mathtt{10}^5\mathtt{10}^3\mathtt{10}^4\mathtt{1110}^6\mathtt{1110}^4\mathtt{10}^4$. -/
def exampleAZeroParams : Fin 11 → ℕ := ![0, 5, 3, 4, 0, 0, 6, 0, 0, 4, 4]

/-- Right-degree vector solving the linear degree-splitting equations for `exampleAZeroParams`. -/
def exampleAZeroRight : Fin 11 → ℕ := ![0, 5, 1, 0, 0, 0, 3, 0, 0, 4, 0]

/-- Explicit `SepOnesDegreeSplit 5` witness for `exampleAZeroParams`. -/
def exampleAZeroSplit : SepOnesDegreeSplit 5 exampleAZeroParams where
  r := exampleAZeroRight
  l := fun i ↦ exampleAZeroParams i - exampleAZeroRight i
  r_add_l i := by fin_cases i <;> rfl
  zero_eq _ := rfl
  mid_eq i := by fin_cases i <;> rfl
  last_eq _ := rfl

/-- `sepOnesWord exampleAZeroParams` is a shuffle square with alternating $\mathtt{1}$'s. -/
theorem example_aZero_hasAlternatingOnesTwins :
    HasAlternatingOnesTwins (m := 5) exampleAZeroParams :=
  (hasAlternatingOnesTwins_iff_nonempty_sepOnesDegreeSplit (m := 5) (by decide)
    exampleAZeroParams).mpr ⟨exampleAZeroSplit⟩

/-- The alternating-ones twin subword for `exampleAZeroSplit` is
$\mathtt{10}^6\mathtt{110}^3\mathtt{110}^4$. -/
theorem example_aZero_twinWord :
    sepOnesTwinWord exampleAZeroSplit = sepOnesWord ![0, 6, 0, 3, 0, 4] := by
  rw [sepOnesTwinWord_def]
  refine congrArg sepOnesWord (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Explicit `max`/`min` and parity characterization of alternating-ones perfect twins for $m = 2$,
i.e., $W = \mathtt{0}^{a_0}\mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$. -/
theorem hasAlternatingOnesTwins_two_iff (a₀ a₁ a₂ a₃ a₄ : ℕ) :
    HasAlternatingOnesTwins (m := 2) ![a₀, a₁, a₂, a₃, a₄] ↔
      Even (a₀ + a₁ + a₂ + a₃ + a₄) ∧
      ∃ r₁ r₃ : ℕ,
        max (0 : ℤ) ((a₁ : ℤ) - a₀) ≤ r₁ ∧ (r₁ : ℤ) ≤ a₁ ∧
        (r₁ : ℤ) % 2 = ((a₁ : ℤ) + a₀) % 2 ∧
        max (0 : ℤ) ((a₃ : ℤ) - a₂ - r₁) ≤ r₃ ∧
        (r₃ : ℤ) ≤ min ((a₃ : ℤ) + a₂ - r₁) (min (a₃ : ℤ) (a₄ : ℤ)) ∧
        (r₃ : ℤ) % 2 = ((a₃ : ℤ) + a₂ - r₁) % 2 := by
  rw [hasAlternatingOnesTwins_iff_nonempty_sepOnesDegreeSplit (by decide)]
  constructor
  · rintro ⟨S⟩
    have h0 := S.r_add_l 0
    have h1 := S.r_add_l 1
    have h2 := S.r_add_l 2
    have h3 := S.r_add_l 3
    have h4 := S.r_add_l 4
    have hz := S.zero_eq (by decide)
    have hm := S.mid_eq ⟨0, by decide⟩
    have hl := S.last_eq (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
    change S.r 0 = S.l 0 + S.l 1 at hz
    change S.r 1 + S.r 2 = S.l 2 + S.l 3 at hm
    change S.r 3 + S.r 4 = S.l 4 at hl
    refine ⟨⟨S.l 0 + S.l 1 + S.r 1 + S.r 2 + S.r 3 + S.r 4, by omega⟩, S.r 1, S.r 3,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [max_le_iff]; omega
    · omega
    · omega
    · simp only [max_le_iff]; omega
    · simp only [le_min_iff]; omega
    · omega
  · rintro ⟨⟨k, hk⟩, r₁, r₃, hr1_lo, hr1_hi, hr1_mod, hr3_lo, hr3_hi, hr3_mod⟩
    simp only [max_le_iff] at hr1_lo hr3_lo
    simp only [le_min_iff] at hr3_hi
    let r : Fin 5 → ℕ :=
      ![(a₀ + a₁ - r₁) / 2, r₁, (a₂ + a₃ - r₁ - r₃) / 2, r₃, (a₄ - r₃) / 2]
    refine ⟨⟨r, fun i ↦ ![a₀, a₁, a₂, a₃, a₄] i - r i, fun i ↦ ?_, fun _ ↦ ?_,
      fun i ↦ ?_, fun _ ↦ ?_⟩⟩
    · fin_cases i <;> simp [r] <;> omega
    · change r 0 = (a₀ - r 0) + (a₁ - r 1)
      simp [r]; omega
    · fin_cases i
      change r 1 + r 2 = (a₂ - r 2) + (a₃ - r 3)
      simp [r]; omega
    · change r 3 + r 4 = a₄ - r 4
      simp [r]; omega

end Papers.arxiv_2503_22043
