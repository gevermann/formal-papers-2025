module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Azim Shaikh, Amitabha Tripathi, "On
   the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II", arXiv:2507.00495
   (arXiv:2507.00495v1), https://arxiv.org/abs/2507.00495v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Intervals
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2507_00495.Preliminaries

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Greedy Algorithm and Apéry Element Formulas for Even-Stepped Fibonacci Subsequences

Formalization of Section 3.2 of Shaikh and Tripathi, *On the Frobenius Problem for Some
Generalized Fibonacci Subsequences -- II* (`arXiv:2507.00495v1`), under standard Lean axioms.

## Main declarations

- `greedyDesc`, `greedyAlgo`, `fibWeight`, `greedyFibCoeff`: descending greedy algorithm on weight
  lists, even-stepped Fibonacci weights `F_{i * d} / F_d`, and greedy coefficients.
- `greedyFibCoeff_eq_greedyAlgo`, `greedyFibCoeff_top`, `greedyFibCoeff_rec`,
  `sum_greedyFibCoeff_mul_fibWeight`, `greedyFibCoeff_trunc`, `greedyFibCoeff_eq_of_lt`:
  equivalence with `greedyAlgo`, recursive equations, representation identity, truncation
  invariance, and prefix-bound uniqueness.
- `greedyFibRank`, `subseqAperyElem`, `greedyFibRank_eq_iff`, `subseqAperyElem_one`,
  `subseqAperyElem_two`: greedy rank `k` and candidate Apéry element `s(x)`.
- `greedyFibCoeff_le_lucas_sub_one`, `exists_lt_lucas_sub_two_of_eq_lucas_sub_one`,
  `not_exists_consecutive_eq_lucas_sub_one`, `greedyFibCoeff_fibWeight_succ`,
  `greedyFibCoeff_fibWeight_succ_sub_one`, `greedyFibCoeff_fibWeight_succ_sub_one_eq_sub`,
  `subseqAperyElem_fibWeight_succ_sub_one_int`:
  coefficient upper bounds, gap property, and greedy decompositions of `F_{(k+1)d}/F_d` and `- 1`.
- `greedyFibCoeff_le_and_one_le_top`, `genFib_le_subseqAperyElem`, `subseqAperyElem_lt_genFib`,
  `subseqAperyElem_modEq`, `subseqAperyElem_eq_sub_div_int`, `subseqAperyElem_eq_sub_div`:
  `d`-representation and floor formula.

## Source correspondence

`Ryan.tex` (`arXiv:2507.00495v1`), Section 3.2
(`\label{greedy_subsection}`, part 1): `\label{greedy_algo}` (`greedyDesc`, `greedyAlgo`),
`\label{ess}` (`fibWeight`, `greedyFibCoeff`, `greedyFibRank`, `subseqAperyElem`),
`\label{greedy_algo_for_X}` (`greedyFibCoeff_le_lucas_sub_one`,
`exists_lt_lucas_sub_two_of_eq_lucas_sub_one`, `not_exists_consecutive_eq_lucas_sub_one`),
`\label{greedy_algo_for_F_kd}` (`greedyFibCoeff_fibWeight_succ*`), and `\label{d-representation}`
(`subseqAperyElem_lt_genFib`, `subseqAperyElem_eq_sub_div_int`, `subseqAperyElem_eq_sub_div`,
`subseqAperyElem_modEq`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_00495

section GreedyAlgorithm

private lemma three_le_lucas_of_two_le {d : ℕ} (hd : 2 ≤ d) : 3 ≤ Nat.lucas d := by
  have h := Nat.lucas_strictMonoOn.monotoneOn (by simp : (2 : ℕ) ∈ Set.Ici 1)
    (by simp [Set.mem_Ici]; omega : d ∈ Set.Ici 1) hd
  rwa [Nat.lucas_two] at h

private lemma icc_insert_top {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) :
    Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma icc_insert_succ {a k : ℕ} (hak : a ≤ k + 1) :
    Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
  simpa [Nat.add_sub_cancel] using icc_insert_top hak (by omega)

private lemma top_not_mem_icc (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : b ∉ Finset.Icc a (b - 1) := by
  simp only [Finset.mem_Icc]; omega

private lemma icc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b - 1 ≤ c) (hb : 1 ≤ b) :
    Finset.Icc a c = Finset.Icc a (b - 1) ∪ Finset.Icc b c := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega

private lemma icc_split_succ (a j k : ℕ) (haj : a ≤ j + 1) (hjk : j ≤ k) :
    Finset.Icc a k = Finset.Icc a j ∪ Finset.Icc (j + 1) k := by
  simpa [Nat.add_sub_cancel] using icc_split haj (by omega : j + 1 - 1 ≤ k) (by omega)

private lemma icc_disjoint (a : ℕ) {b : ℕ} (hb : 1 ≤ b) (c : ℕ) :
    Disjoint (Finset.Icc a (b - 1)) (Finset.Icc b c) := by
  rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega

private lemma icc_disjoint_succ (a j k : ℕ) :
    Disjoint (Finset.Icc a j) (Finset.Icc (j + 1) k) := by
  simpa [Nat.add_sub_cancel] using icc_disjoint a (by omega : 1 ≤ j + 1) k

/-- Descending greedy algorithm: given a weight list `[c_n, ..., c_1]` and a target `C`, produces
the list of greedy quotients `[x_n^*, ..., x_1^*]` by `q := C / c_n` and recursing on
`C - q * c_n`. -/
def greedyDesc : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w :: ws, C =>
    let q := C / w
    q :: greedyDesc ws (C - q * w)

/-- Explicit recursive characterization of `greedyDesc`. -/
theorem greedyDesc_def (ws : List ℕ) (C : ℕ) :
    greedyDesc ws C = match ws with
      | [] => []
      | w :: t => (C / w) :: greedyDesc t (C - (C / w) * w) := by
  cases ws <;> rfl

/-- `greedyDesc [] C = []`. -/
@[simp, grind =]
theorem greedyDesc_nil (C : ℕ) : greedyDesc [] C = [] := rfl

/-- Step equation for `greedyDesc`. -/
@[simp, grind =]
theorem greedyDesc_cons (w : ℕ) (ws : List ℕ) (C : ℕ) :
    greedyDesc (w :: ws) C = (C / w) :: greedyDesc ws (C - (C / w) * w) := rfl

/-- Length preservation for `greedyDesc`. -/
@[simp]
theorem greedyDesc_length (ws : List ℕ) (C : ℕ) : (greedyDesc ws C).length = ws.length := by
  induction ws generalizing C with
  | nil => rfl
  | cons w ws ih => simp [ih]

/-- Weighted sum of `greedyDesc` is at most `C`. -/
theorem greedyDesc_sum_zipWith_le (ws : List ℕ) (C : ℕ) :
    (List.zipWith (· * ·) ws (greedyDesc ws C)).sum ≤ C := by
  induction ws generalizing C with
  | nil => simp
  | cons w ws ih =>
    simp only [greedyDesc_cons, List.zipWith_cons_cons, List.sum_cons]
    have hmul := Nat.div_mul_le_self C w; have hle := ih (C - (C / w) * w)
    rw [mul_comm w (C / w)]; omega

/-- Splitting property of `greedyDesc` across list concatenation. -/
theorem greedyDesc_append (a b : List ℕ) (C : ℕ) :
    greedyDesc (a ++ b) C =
      greedyDesc a C ++ greedyDesc b (C - (List.zipWith (· * ·) a (greedyDesc a C)).sum) := by
  induction a generalizing C with
  | nil => simp
  | cons w as ih =>
    simp only [List.cons_append, greedyDesc_cons, List.zipWith_cons_cons, List.sum_cons]
    congr 1; rw [ih (C - (C / w) * w), Nat.sub_sub]; congr 2; rw [mul_comm w (C / w), add_comm]

/-- When the descending weight list ends in `1`, the greedy representation sum equals `C`. -/
theorem greedyDesc_sum_zipWith_eq (ws : List ℕ) (C : ℕ) (h1 : ws.getLast? = some 1) :
    (List.zipWith (· * ·) ws (greedyDesc ws C)).sum = C := by
  induction ws generalizing C with
  | nil => simp at h1
  | cons w ws ih =>
    cases ws with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at h1; subst h1; simp
    | cons u us =>
      rw [greedyDesc_cons, List.zipWith_cons_cons, List.sum_cons,
        ih (C - (C / w) * w) (by simpa [List.getLast?_cons_cons] using h1), mul_comm w (C / w)]
      have hmul := Nat.div_mul_le_self C w; omega

/-- The greedy algorithm `Greedy(c_1, ..., c_n; C)` on weights `c = [c_1, ..., c_n]`. -/
def greedyAlgo (c : List ℕ) (C : ℕ) : List ℕ :=
  (greedyDesc c.reverse C).reverse

/-- Explicit definition of `greedyAlgo`. -/
theorem greedyAlgo_def (c : List ℕ) (C : ℕ) :
    greedyAlgo c C = (greedyDesc c.reverse C).reverse := rfl

/-- `greedyAlgo [] C = []`. -/
@[simp, grind =]
theorem greedyAlgo_nil (C : ℕ) : greedyAlgo [] C = [] := rfl

/-- Length preservation for `greedyAlgo`. -/
@[simp]
theorem greedyAlgo_length (c : List ℕ) (C : ℕ) : (greedyAlgo c C).length = c.length := by
  simp [greedyAlgo]

/-- Splitting property of `greedyAlgo` across list concatenation. -/
theorem greedyAlgo_append (a b : List ℕ) (C : ℕ) :
    greedyAlgo (a ++ b) C =
      greedyAlgo a (C - (List.zipWith (· * ·) b (greedyAlgo b C)).sum) ++ greedyAlgo b C := by
  have hrev : List.zipWith (· * ·) b.reverse (greedyDesc b.reverse C) =
      (List.zipWith (· * ·) b (greedyDesc b.reverse C).reverse).reverse := by
    rw [List.reverse_zipWith (by simp), List.reverse_reverse]
  simp only [greedyAlgo, List.reverse_append, greedyDesc_append, hrev, List.sum_reverse]

/-- Appending one highest weight `w` to `greedyAlgo`. -/
theorem greedyAlgo_append_singleton (a : List ℕ) (w C : ℕ) :
    greedyAlgo (a ++ [w]) C = greedyAlgo a (C - (C / w) * w) ++ [C / w] := by
  have h := greedyAlgo_append a [w] C
  have hb : greedyAlgo [w] C = [C / w] := by simp [greedyAlgo]
  rw [hb] at h; simpa [mul_comm w (C / w)] using h

/-- When a nonempty weight list starts with `1`, the greedy sum equals `C`. -/
theorem greedyAlgo_sum_zipWith_eq (c : List ℕ) (C : ℕ) (h1 : c.head? = some 1) :
    (List.zipWith (· * ·) c (greedyAlgo c C)).sum = C := by
  have h := greedyDesc_sum_zipWith_eq c.reverse C (by simpa [List.getLast?_reverse] using h1)
  have hrev : List.zipWith (· * ·) c.reverse (greedyDesc c.reverse C) =
      (List.zipWith (· * ·) c (greedyDesc c.reverse C).reverse).reverse := by
    rw [List.reverse_zipWith (by simp), List.reverse_reverse]
  rwa [hrev, List.sum_reverse] at h

/-- Even-stepped Fibonacci weight `fibWeight d i = F_{i * d} / F_d`. -/
def fibWeight (d i : ℕ) : ℕ := Nat.fib (i * d) / Nat.fib d

/-- Explicit definition of `fibWeight`. -/
theorem fibWeight_def (d i : ℕ) : fibWeight d i = Nat.fib (i * d) / Nat.fib d := rfl

/-- `fibWeight d 0 = 0`. -/
@[simp, grind =]
theorem fibWeight_zero (d : ℕ) : fibWeight d 0 = 0 := by simp [fibWeight]

/-- `fibWeight d 1 = 1` for `1 ≤ d`. -/
@[simp, grind =]
theorem fibWeight_one {d : ℕ} (hd : 1 ≤ d) : fibWeight d 1 = 1 := by
  simp [fibWeight, Nat.div_self (Nat.fib_pos.mpr hd)]

/-- `fibWeight d 2 = Nat.lucas d` for `1 ≤ d`. -/
@[simp, grind =]
theorem fibWeight_two {d : ℕ} (hd : 1 ≤ d) : fibWeight d 2 = Nat.lucas d := fib_two_mul_div_fib hd

/-- Rewriting `F_d * fibWeight d i = F_{i * d}`. -/
theorem fib_mul_fibWeight (d i : ℕ) : Nat.fib d * fibWeight d i = Nat.fib (i * d) :=
  Nat.mul_div_cancel' (fib_dvd_fib_mul d i)

/-- Positivity of `fibWeight d i` for `1 ≤ d` and `1 ≤ i`. -/
theorem fibWeight_pos {d i : ℕ} (hd : 1 ≤ d) (hi : 1 ≤ i) : 0 < fibWeight d i :=
  Nat.pos_of_mul_pos_left (by rw [fib_mul_fibWeight]; exact Nat.fib_pos.mpr (Nat.mul_pos hi hd))

/-- `fibWeight d` is monotone in `i` for every `d`. -/
theorem fibWeight_mono (d : ℕ) : Monotone (fibWeight d) := fun _ _ hij ↦
  Nat.div_le_div_right (Nat.fib_mono (Nat.mul_le_mul_right d hij))

/-- Strict monotonicity of `fibWeight d` for `2 ≤ d`. -/
theorem fibWeight_strictMono {d : ℕ} (hd : 2 ≤ d) : StrictMono (fibWeight d) :=
  fib_even_mul_div_strictMono hd

/-- Strict inequality for `fibWeight d` when `2 ≤ d` and `i < j`. -/
theorem fibWeight_lt {d i j : ℕ} (hd : 2 ≤ d) (hij : i < j) : fibWeight d i < fibWeight d j :=
  fibWeight_strictMono hd hij

/-- Doubling lower bound `2 * fibWeight d k < fibWeight d (k + 1)` for `2 ≤ d`, even `d`, `1 ≤ k`.
-/
theorem two_mul_fibWeight_lt {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 1 ≤ k) :
    2 * fibWeight d k < fibWeight d (k + 1) :=
  two_mul_fib_even_mul_div_lt hd hd_even hk

/-- Lucas recurrence for `fibWeight` when `2 ≤ d`, `Even d`, `2 ≤ k`:
`fibWeight d k + fibWeight d (k - 2) = L_d * fibWeight d (k - 1)`. -/
theorem fibWeight_add_sub_two {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 2 ≤ k) :
    fibWeight d k + fibWeight d (k - 2) = Nat.lucas d * fibWeight d (k - 1) := by
  have hfd : 0 < Nat.fib d := Nat.fib_pos.mpr (by omega)
  apply Nat.eq_of_mul_eq_mul_left hfd
  have h := fib_mul_eq_lucas_mul_sub hd hd_even hk
  rwa [mul_add, fib_mul_fibWeight d k, fib_mul_fibWeight d (k - 2),
    mul_left_comm, fib_mul_fibWeight d (k - 1)]

/-- Consecutive floor quotient `fibWeight d k / fibWeight d (k - 1) = L_d - 1` for `3 ≤ k`,
`2 ≤ d`, and `Even d`. -/
theorem fibWeight_div_fibWeight {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 3 ≤ k) :
    fibWeight d k / fibWeight d (k - 1) = Nat.lucas d - 1 := by
  have hfd : 0 < Nat.fib d := Nat.fib_pos.mpr (by omega)
  rw [← Nat.mul_div_mul_left _ _ hfd, fib_mul_fibWeight d k, fib_mul_fibWeight d (k - 1)]
  exact fib_mul_div_fib_mul_eq hd hd_even hk

private lemma fibWeight_diff_le {d i j : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hi : 1 ≤ i)
    (hij : i ≤ j) :
    fibWeight d i - fibWeight d (i - 1) ≤ fibWeight d j - fibWeight d (j - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hij
  induction m with
  | zero => simp
  | succ m ih =>
    have hL3 := three_le_lucas_of_two_le hd
    have hrec := fibWeight_add_sub_two (d := d) (k := m + i + 1) hd hd_even (by omega)
    rw [show m + i + 1 - 2 = m + i - 1 by omega, show m + i + 1 - 1 = m + i from rfl] at hrec
    have hge := Nat.mul_le_mul_right (fibWeight d (m + i)) (by omega : 2 ≤ Nat.lucas d)
    have hstep : fibWeight d (m + i) - fibWeight d (m + i - 1) ≤
        fibWeight d (m + i + 1) - fibWeight d (m + i) := by omega
    rw [show m + 1 + i = (m + i) + 1 by omega, show (m + i) + 1 - 1 = m + i from rfl]
    exact le_trans (ih (by omega)) hstep

/-- Telescoping sum identity for `fibWeight`:
`(L_d - 2) * ∑_{i=t}^k fibWeight d i = (fibWeight d (k+1) - fibWeight d k) -
  (fibWeight d t - fibWeight d (t-1))`. -/
theorem lucas_sub_two_mul_sum_fibWeight {t k d : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.lucas d - 2) * (∑ i ∈ Finset.Icc t k, fibWeight d i) =
      (fibWeight d (k + 1) - fibWeight d k) - (fibWeight d t - fibWeight d (t - 1)) := by
  have hfd : 0 < Nat.fib d := Nat.fib_pos.mpr (by omega)
  apply Nat.eq_of_mul_eq_mul_left hfd
  have h := lucas_sub_two_mul_sum_fib ht htk hd hd_even
  have hsum : Nat.fib d * ∑ i ∈ Finset.Icc t k, fibWeight d i =
      ∑ i ∈ Finset.Icc t k, Nat.fib (i * d) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ fib_mul_fibWeight d i
  have hle1 := fibWeight_mono d (by omega : k ≤ k + 1)
  have hle2 := fibWeight_mono d (by omega : t - 1 ≤ t)
  have hle3 : fibWeight d t - fibWeight d (t - 1) ≤ fibWeight d (k + 1) - fibWeight d k := by
    simpa [Nat.add_sub_cancel] using fibWeight_diff_le hd hd_even ht (by omega : t ≤ k + 1)
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, fib_mul_fibWeight d (k + 1),
    fib_mul_fibWeight d k, fib_mul_fibWeight d t, fib_mul_fibWeight d (t - 1), ← h,
    mul_left_comm, hsum]

/-- Particular case `t = 1` of `lucas_sub_two_mul_sum_fibWeight`:
`(L_d - 2) * ∑_{i=1}^k fibWeight d i = fibWeight d (k + 1) - fibWeight d k - 1`. -/
theorem lucas_sub_two_mul_sum_fibWeight_one {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hd_even : Even d) :
    (Nat.lucas d - 2) * (∑ i ∈ Finset.Icc 1 k, fibWeight d i) =
      (fibWeight d (k + 1) - fibWeight d k) - 1 := by
  simpa [fibWeight_one (by omega : 1 ≤ d)] using
    lucas_sub_two_mul_sum_fibWeight (t := 1) (k := k) (d := d) le_rfl hk hd hd_even

/-- The `i`-th coefficient (1-indexed for `1 ≤ i ≤ k`, and `0` otherwise) produced by
`Greedy(1, F_{2d}/F_d, ..., F_{kd}/F_d; x)`. -/
def greedyFibCoeff (d k x i : ℕ) : ℕ :=
  if i = 0 then 0
  else (greedyAlgo ((List.Ico 1 (k + 1)).map (fibWeight d)) x).getD (i - 1) 0

/-- Explicit definition of `greedyFibCoeff`. -/
theorem greedyFibCoeff_def (d k x i : ℕ) :
    greedyFibCoeff d k x i =
      if i = 0 then 0
      else (greedyAlgo ((List.Ico 1 (k + 1)).map (fibWeight d)) x).getD (i - 1) 0 := rfl

/-- `greedyFibCoeff d k x 0 = 0`. -/
@[simp, grind =]
theorem greedyFibCoeff_zero_right (d k x : ℕ) : greedyFibCoeff d k x 0 = 0 := rfl

/-- `greedyFibCoeff d 0 x i = 0`. -/
@[simp, grind =]
theorem greedyFibCoeff_zero_len (d x i : ℕ) : greedyFibCoeff d 0 x i = 0 := by simp [greedyFibCoeff]

/-- `greedyFibCoeff d k x i = 0` whenever `k < i`. -/
theorem greedyFibCoeff_of_lt {d k x i : ℕ} (hi : k < i) : greedyFibCoeff d k x i = 0 := by
  rw [greedyFibCoeff]; split_ifs
  · rfl
  · rw [List.getD_eq_default]; simp; omega

/-- Inductive step relating `greedyFibCoeff` at length `k + 1` to length `k`. -/
theorem greedyFibCoeff_succ (d k x i : ℕ) :
    greedyFibCoeff d (k + 1) x i =
      if i = k + 1 then x / fibWeight d (k + 1)
      else greedyFibCoeff d k (x - (x / fibWeight d (k + 1)) * fibWeight d (k + 1)) i := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  have halgo : greedyAlgo ((List.Ico 1 (k + 2)).map (fibWeight d)) x =
      greedyAlgo ((List.Ico 1 (k + 1)).map (fibWeight d))
        (x - (x / fibWeight d (k + 1)) * fibWeight d (k + 1)) ++ [x / fibWeight d (k + 1)] := by
    rw [List.Ico.succ_top (by omega : 1 ≤ k + 1), List.map_append, List.map_singleton,
      greedyAlgo_append_singleton]
  set l := greedyAlgo ((List.Ico 1 (k + 1)).map (fibWeight d))
    (x - (x / fibWeight d (k + 1)) * fibWeight d (k + 1))
  have hlen : l.length = k := by simp [l]
  by_cases hk1 : i = k + 1
  · rw [greedyFibCoeff, hk1]
    simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, show k + 1 + 1 = k + 2 from rfl, halgo,
      List.getD_eq_getElem?_getD, Nat.add_sub_cancel]
    rw [← hlen, List.getElem?_append_right (le_refl l.length), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  · rw [greedyFibCoeff]; simp only [hi0, hk1, ↓reduceIte, show k + 1 + 1 = k + 2 from rfl, halgo]
    rcases lt_or_gt_of_ne hk1 with hilt | higt
    · rw [greedyFibCoeff]; simp only [hi0, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : i - 1 < l.length)]; rfl
    · rw [greedyFibCoeff_of_lt (by omega : k < i), List.getD_eq_default]; simp [hlen]; omega

/-- Exact list correspondence between `greedyFibCoeff` and `greedyAlgo`. -/
theorem greedyFibCoeff_eq_greedyAlgo (d k x : ℕ) :
    (List.Ico 1 (k + 1)).map (greedyFibCoeff d k x) =
      greedyAlgo ((List.Ico 1 (k + 1)).map (fibWeight d)) x := by
  have hlen : (greedyAlgo ((List.Ico 1 (k + 1)).map (fibWeight d)) x).length = k := by simp
  refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 ↦ ?_
  have hmem : (List.Ico 1 (k + 1))[idx]'(by simp [show idx < k by simpa using h1]) = 1 + idx := by
    simp [List.Ico, List.getElem_range']
  rw [List.getElem_map, hmem, greedyFibCoeff]; split_ifs with h0
  · omega
  · simp only [List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem h2, Option.getD_some]

/-- Indexing `greedyAlgo` at `i - 1` equals `greedyFibCoeff d k x i` for `1 ≤ i ≤ k`. -/
theorem greedyFibCoeff_eq_getElem {d k x i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    greedyFibCoeff d k x i =
      (greedyAlgo ((List.Ico 1 (k + 1)).map (fibWeight d)) x)[i - 1]'(by simp; omega) := by
  rw [greedyFibCoeff]; simp only [show i ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some]

/-- Top-index equation of `greedyFibCoeff`: `greedyFibCoeff d k x k = x / fibWeight d k` for
`1 ≤ k`. -/
theorem greedyFibCoeff_top {d k x : ℕ} (hk : 1 ≤ k) :
    greedyFibCoeff d k x k = x / fibWeight d k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [greedyFibCoeff_succ]; simp

/-- `greedyFibCoeff d k 0 i = 0` for all `d, k, i`. -/
@[simp, grind =]
theorem greedyFibCoeff_zero_target (d k i : ℕ) : greedyFibCoeff d k 0 i = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [greedyFibCoeff_succ, Nat.zero_div, zero_mul, Nat.sub_zero]; split_ifs <;> simp [ih]

/-- Exact sum identity for `greedyFibCoeff` (`1 ≤ d`, `1 ≤ k`):
`∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i * fibWeight d i = x`. -/
theorem sum_greedyFibCoeff_mul_fibWeight {d k x : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i * fibWeight d i = x := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hk0 | hkpos
    · have hk0' : k = 0 := by omega
      subst hk0'; simp [greedyFibCoeff_top le_rfl, fibWeight_one hd]
    · rw [icc_insert_succ (by omega : 1 ≤ k + 1), Finset.sum_insert (by simp),
        greedyFibCoeff_top (by omega)]
      have hsub : ∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d (k + 1) x i * fibWeight d i =
          ∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k
            (x - (x / fibWeight d (k + 1)) * fibWeight d (k + 1)) i * fibWeight d i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hlt : i < k + 1 := by simp only [Finset.mem_Icc] at hi; omega
          rw [greedyFibCoeff_succ]; split_ifs with heq <;> [omega; rfl]
      rw [hsub, ih hkpos]
      have hle := Nat.div_mul_le_self x (fibWeight d (k + 1)); omega

/-- Recursive characterization of `greedyFibCoeff` (`1 ≤ j ≤ k`):
`greedyFibCoeff d k x j = (x - ∑ i ∈ Finset.Icc (j + 1) k,
  greedyFibCoeff d k x i * fibWeight d i) / fibWeight d j`. -/
theorem greedyFibCoeff_rec {d k x j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    greedyFibCoeff d k x j =
      (x - ∑ i ∈ Finset.Icc (j + 1) k, greedyFibCoeff d k x i * fibWeight d i) /
        fibWeight d j := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.sub_zero, greedyFibCoeff_top hj1]
    · have hjk' : j ≤ k := Nat.le_of_lt_succ hlt
      rw [greedyFibCoeff_succ]; split_ifs with heq
      · omega
      · rw [icc_insert_succ (by omega : j + 1 ≤ k + 1), Finset.sum_insert (by simp),
          greedyFibCoeff_top (by omega)]
        have hcongr : ∑ i ∈ Finset.Icc (j + 1) k, greedyFibCoeff d (k + 1) x i * fibWeight d i =
            ∑ i ∈ Finset.Icc (j + 1) k, greedyFibCoeff d k
              (x - (x / fibWeight d (k + 1)) * fibWeight d (k + 1)) i * fibWeight d i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hilt : i < k + 1 := by simp only [Finset.mem_Icc] at hi; omega
            rw [greedyFibCoeff_succ]; split_ifs with heq' <;> [omega; rfl]
        rw [hcongr, ← Nat.sub_sub]; exact ih hjk'

/-- Remainder-sum form of `greedyFibCoeff_rec`:
`x - ∑ i ∈ Finset.Icc (j + 1) k, greedyFibCoeff d k x i * fibWeight d i =
  ∑ i ∈ Finset.Icc 1 j, greedyFibCoeff d k x i * fibWeight d i`. -/
theorem sub_sum_greedyFibCoeff_eq_prefix {d k x j : ℕ} (hd : 1 ≤ d) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    x - ∑ i ∈ Finset.Icc (j + 1) k, greedyFibCoeff d k x i * fibWeight d i =
      ∑ i ∈ Finset.Icc 1 j, greedyFibCoeff d k x i * fibWeight d i := by
  have htot := sum_greedyFibCoeff_mul_fibWeight (d := d) (k := k) (x := x) hd (le_trans hj1 hjk)
  rw [icc_split_succ 1 j k (by omega) hjk, Finset.sum_union (icc_disjoint_succ 1 j k)] at htot
  omega

/-- Every greedy prefix sum `∑_{i=1}^{j-1} λ_i fibWeight d i` is strictly less than
`fibWeight d j` when `1 ≤ d` and `1 ≤ j ≤ k`. -/
theorem sum_greedyFibCoeff_prefix_lt {d k x j : ℕ} (hd : 1 ≤ d) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∑ i ∈ Finset.Icc 1 (j - 1), greedyFibCoeff d k x i * fibWeight d i < fibWeight d j := by
  have hwj := fibWeight_pos hd hj1
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp [hwj]
  · have hrem := sub_sum_greedyFibCoeff_eq_prefix (d := d) (k := k) (x := x) (j := j) hd hj1 hjk
    have hrec := greedyFibCoeff_rec (d := d) (k := k) (x := x) hj1 hjk
    rw [icc_insert_top hj1 (by omega), Finset.sum_insert (top_not_mem_icc 1 (by omega))] at hrem
    set S := x - ∑ i ∈ Finset.Icc (j + 1) k, greedyFibCoeff d k x i * fibWeight d i
    have hdm := Nat.div_add_mod S (fibWeight d j)
    rw [mul_comm (fibWeight d j), ← hrec] at hdm
    have hmod := Nat.mod_lt S hwj; omega

/-- Truncation invariance across all indices: if `x < fibWeight d (k + 1)` and `k ≤ K`, then
`greedyFibCoeff d K x i = greedyFibCoeff d k x i`. -/
theorem greedyFibCoeff_trunc {d k K x i : ℕ} (hx : x < fibWeight d (k + 1)) (hk : k ≤ K) :
    greedyFibCoeff d K x i = greedyFibCoeff d k x i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt := lt_of_lt_of_le hx (fibWeight_mono d (by omega : k + 1 ≤ m + k + 1))
    rw [show m + 1 + k = (m + k) + 1 by omega, greedyFibCoeff_succ, Nat.div_eq_of_lt hlt,
      zero_mul, Nat.sub_zero]
    split_ifs with hi
    · subst hi; symm; exact greedyFibCoeff_of_lt (by omega)
    · exact ih (by omega)

/-- Truncation invariance: for `k < i`, `greedyFibCoeff d K x i = 0` whenever
`x < fibWeight d (k + 1)`. -/
theorem greedyFibCoeff_trunc_gt {d k K x i : ℕ} (hx : x < fibWeight d (k + 1)) (hk : k ≤ K)
    (hi : k < i) : greedyFibCoeff d K x i = 0 := by
  rw [greedyFibCoeff_trunc hx hk, greedyFibCoeff_of_lt hi]

/-- Prefix-bound uniqueness criterion for `greedyFibCoeff`: if `c` represents `x` in weights
`fibWeight d 1, ..., fibWeight d k` and every prefix sum `∑_{i=1}^{j-1} c i * fibWeight d i` is
strictly below `fibWeight d j`, then `greedyFibCoeff d k x i = c i` for all `1 ≤ i ≤ k`. -/
theorem greedyFibCoeff_eq_of_lt {d k x : ℕ} {c : ℕ → ℕ} (hd : 1 ≤ d)
    (hsum : ∑ i ∈ Finset.Icc 1 k, c i * fibWeight d i = x)
    (hlt : ∀ j ∈ Finset.Icc 1 k,
      ∑ i ∈ Finset.Icc 1 (j - 1), c i * fibWeight d i < fibWeight d j) :
    ∀ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i = c i := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    set rem := ∑ i ∈ Finset.Icc 1 k, c i * fibWeight d i
    have hx : rem + c (k + 1) * fibWeight d (k + 1) = x := by
      rwa [icc_insert_succ (by omega : 1 ≤ k + 1), Finset.sum_insert (by simp), add_comm] at hsum
    have hrem_lt : rem < fibWeight d (k + 1) := by
      simpa [rem] using hlt (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hdiv : x / fibWeight d (k + 1) = c (k + 1) := by
      rw [← hx, Nat.add_mul_div_right _ _ (fibWeight_pos hd (by omega)),
        Nat.div_eq_of_lt hrem_lt, zero_add]
    intro i hi; simp only [Finset.mem_Icc] at hi
    rw [greedyFibCoeff_succ, hdiv, show x - c (k + 1) * fibWeight d (k + 1) = rem by
      rw [← hx, Nat.add_sub_cancel]]
    split_ifs with hik
    · rw [hik]
    · refine ih rfl (fun j hj ↦ hlt j ?_) i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
      simp only [Finset.mem_Icc] at hj ⊢; omega

end GreedyAlgorithm

section SubsequenceAperyElem

/-- The greedy Fibonacci rank `k` of a positive integer `x` with respect to step `d`: for `x ≥ 1`
and `d ≥ 2`, the unique `k ≥ 1` satisfying `fibWeight d k ≤ x < fibWeight d (k + 1)` (and `0` if
`x = 0`). -/
noncomputable def greedyFibRank (d x : ℕ) : ℕ :=
  if x = 0 then 0 else sInf {k : ℕ | 1 ≤ k ∧ x < fibWeight d (k + 1)}

/-- Explicit definition of `greedyFibRank`. -/
theorem greedyFibRank_def (d x : ℕ) :
    greedyFibRank d x =
      if x = 0 then 0 else sInf {k : ℕ | 1 ≤ k ∧ x < fibWeight d (k + 1)} := rfl

/-- `greedyFibRank d 0 = 0`. -/
@[simp, grind =]
theorem greedyFibRank_zero (d : ℕ) : greedyFibRank d 0 = 0 := rfl

private lemma id_le_fibWeight {d : ℕ} (hd : 2 ≤ d) : ∀ k : ℕ, k ≤ fibWeight d k
  | 0 => Nat.zero_le _
  | k + 1 => by
    have ih := id_le_fibWeight hd k
    have hlt := fibWeight_lt hd (Nat.lt_succ_self k)
    rw [Nat.succ_eq_add_one] at hlt; omega

/-- Characterization of `greedyFibRank d x = k` for `2 ≤ d` and `1 ≤ x`:
`greedyFibRank d x = k ↔ 1 ≤ k ∧ fibWeight d k ≤ x ∧ x < fibWeight d (k + 1)`. -/
theorem greedyFibRank_eq_iff {d x k : ℕ} (hd : 2 ≤ d) (hx : 1 ≤ x) :
    greedyFibRank d x = k ↔ 1 ≤ k ∧ fibWeight d k ≤ x ∧ x < fibWeight d (k + 1) := by
  set S : Set ℕ := {m : ℕ | 1 ≤ m ∧ x < fibWeight d (m + 1)}
  have hS_ne : S.Nonempty := ⟨x, hx, by have := id_le_fibWeight hd (x + 1); omega⟩
  rw [greedyFibRank, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hmem : sInf S ∈ S := Nat.sInf_mem hS_ne
  set m := sInf S
  refine ⟨?_, fun ⟨hk1, hlow, hhi⟩ ↦ le_antisymm (Nat.sInf_le (s := S) ⟨hk1, hhi⟩) ?_⟩
  · rintro rfl; refine ⟨hmem.1, ?_, hmem.2⟩
    rcases eq_or_lt_of_le hmem.1 with h1 | h2
    · rw [← h1, fibWeight_one (by omega)]; exact hx
    · have hnot : m - 1 ∉ S := fun h ↦ by have := Nat.sInf_le h; change m ≤ m - 1 at this; omega
      simp only [S, Set.mem_ofPred_eq, not_and, not_lt] at hnot
      have hle := hnot (by omega); rwa [Nat.sub_add_cancel hmem.1] at hle
  · by_contra! hlt
    exact absurd hmem.2 (not_lt_of_ge (le_trans (fibWeight_mono d (hlt : m + 1 ≤ k)) hlow))

/-- For `2 ≤ d` and `1 ≤ x`, `1 ≤ greedyFibRank d x`. -/
theorem greedyFibRank_pos {d x : ℕ} (hd : 2 ≤ d) (hx : 1 ≤ x) : 1 ≤ greedyFibRank d x :=
  ((greedyFibRank_eq_iff hd hx).mp rfl).1

/-- For `2 ≤ d` and `1 ≤ x`, `fibWeight d (greedyFibRank d x) ≤ x`. -/
theorem fibWeight_greedyFibRank_le {d x : ℕ} (hd : 2 ≤ d) (hx : 1 ≤ x) :
    fibWeight d (greedyFibRank d x) ≤ x :=
  ((greedyFibRank_eq_iff hd hx).mp rfl).2.1

/-- For `2 ≤ d` and `1 ≤ x`, `x < fibWeight d (greedyFibRank d x + 1)`. -/
theorem lt_fibWeight_greedyFibRank_succ {d x : ℕ} (hd : 2 ≤ d) (hx : 1 ≤ x) :
    x < fibWeight d (greedyFibRank d x + 1) :=
  ((greedyFibRank_eq_iff hd hx).mp rfl).2.2

/-- The candidate Apéry element `s(x)` associated with `x` and `genFib a b`:
`s(x) = ∑_{i=1}^k λ_i * V_{n + i * d}` where `k = greedyFibRank d x` and `λ_i` are the greedy
coefficients of `x` (with `s(0) = 0`). -/
noncomputable def subseqAperyElem (a b n d x : ℕ) : ℕ :=
  if x = 0 then 0
  else ∑ i ∈ Finset.Icc 1 (greedyFibRank d x),
    greedyFibCoeff d (greedyFibRank d x) x i * genFib a b (n + i * d)

/-- Explicit definition of `subseqAperyElem`. -/
theorem subseqAperyElem_def (a b n d x : ℕ) :
    subseqAperyElem a b n d x =
      if x = 0 then 0
      else ∑ i ∈ Finset.Icc 1 (greedyFibRank d x),
        greedyFibCoeff d (greedyFibRank d x) x i * genFib a b (n + i * d) := rfl

/-- `subseqAperyElem a b n d 0 = 0`. -/
@[simp, grind =]
theorem subseqAperyElem_zero (a b n d : ℕ) : subseqAperyElem a b n d 0 = 0 := rfl

/-- Explicit summation form of `subseqAperyElem` for `1 ≤ x`. -/
theorem subseqAperyElem_eq_sum {a b n d x : ℕ} (hx : 1 ≤ x) :
    subseqAperyElem a b n d x =
      ∑ i ∈ Finset.Icc 1 (greedyFibRank d x),
        greedyFibCoeff d (greedyFibRank d x) x i * genFib a b (n + i * d) := by
  rw [subseqAperyElem]; split_ifs with h <;> [omega; rfl]

/-- Truncated summation form of `subseqAperyElem` at any `K ≥ greedyFibRank d x`. -/
theorem subseqAperyElem_eq_sum_of_le {a b n d x K : ℕ} (hd : 2 ≤ d) (hK : greedyFibRank d x ≤ K) :
    subseqAperyElem a b n d x =
      ∑ i ∈ Finset.Icc 1 K, greedyFibCoeff d K x i * genFib a b (n + i * d) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [subseqAperyElem_zero]; symm
    exact Finset.sum_eq_zero fun i _ ↦ by rw [greedyFibCoeff_zero_target, zero_mul]
  · rw [subseqAperyElem_eq_sum hx]
    have hlt := lt_fibWeight_greedyFibRank_succ hd hx
    conv_rhs =>
      rw [icc_split_succ 1 (greedyFibRank d x) K (by omega) hK,
        Finset.sum_union (icc_disjoint_succ 1 (greedyFibRank d x) K)]
    have hzero : ∑ i ∈ Finset.Icc (greedyFibRank d x + 1) K,
        greedyFibCoeff d K x i * genFib a b (n + i * d) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi; rw [greedyFibCoeff_trunc_gt hlt hK (by omega), zero_mul]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [greedyFibCoeff_trunc hlt hK]

/-- `subseqAperyElem a b n d 1 = genFib a b (n + d)` for `2 ≤ d`. -/
theorem subseqAperyElem_one {a b n d : ℕ} (hd : 2 ≤ d) :
    subseqAperyElem a b n d 1 = genFib a b (n + d) := by
  have hL := three_le_lucas_of_two_le hd
  have hrank : greedyFibRank d 1 = 1 := (greedyFibRank_eq_iff hd le_rfl).mpr
    ⟨le_rfl, by rw [fibWeight_one (by omega)],
      by rw [show 1 + 1 = 2 from rfl, fibWeight_two (by omega)]; omega⟩
  rw [subseqAperyElem_eq_sum le_rfl, hrank, Finset.Icc_self, Finset.sum_singleton,
    greedyFibCoeff_top le_rfl, fibWeight_one (by omega), Nat.div_one, one_mul, one_mul]

/-- `subseqAperyElem a b n d 2 = 2 * genFib a b (n + d)` for `2 ≤ d`. -/
theorem subseqAperyElem_two {a b n d : ℕ} (hd : 2 ≤ d) :
    subseqAperyElem a b n d 2 = 2 * genFib a b (n + d) := by
  have hL := three_le_lucas_of_two_le hd
  have hrank : greedyFibRank d 2 = 1 := (greedyFibRank_eq_iff hd (by omega)).mpr
    ⟨le_rfl, by rw [fibWeight_one (by omega)]; omega,
      by rw [show 1 + 1 = 2 from rfl, fibWeight_two (by omega)]; omega⟩
  rw [subseqAperyElem_eq_sum (by omega), hrank, Finset.Icc_self, Finset.sum_singleton,
    greedyFibCoeff_top le_rfl, fibWeight_one (by omega), Nat.div_one, one_mul]

end SubsequenceAperyElem

section GreedyCoeffBounds

/-- Every non-top greedy coefficient `λ_i` (`1 ≤ i < k`) satisfies `λ_i ≤ L_d - 1` when `d ≥ 2`
is even (`1 ≤ i < k` implies `1 < k`). -/
theorem greedyFibCoeff_le_lucas_sub_one {d x k i : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hi1 : 1 ≤ i) (hik : i < k) :
    greedyFibCoeff d k x i ≤ Nat.lucas d - 1 := by
  have hrec := greedyFibCoeff_rec (d := d) (k := k) (x := x) hi1 hik.le
  have hrem := sub_sum_greedyFibCoeff_eq_prefix (d := d) (k := k) (x := x) (j := i)
    (by omega : 1 ≤ d) hi1 hik.le
  have hlt : ∑ t ∈ Finset.Icc 1 i, greedyFibCoeff d k x t * fibWeight d t <
      fibWeight d (i + 1) := by
    simpa [Nat.add_sub_cancel] using sum_greedyFibCoeff_prefix_lt (d := d) (k := k) (x := x)
      (j := i + 1) (by omega : 1 ≤ d) (by omega) hik
  rw [hrec, hrem]
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · rw [fibWeight_one (by omega), Nat.div_one]
    rw [show 1 + 1 = 2 from rfl, fibWeight_two (by omega)] at hlt; omega
  · have hdiv : fibWeight d (i + 1) / fibWeight d i = Nat.lucas d - 1 := by
      simpa [Nat.add_sub_cancel] using fibWeight_div_fibWeight hd hd_even (by omega : 3 ≤ i + 1)
    exact le_trans (Nat.div_le_div_right hlt.le) hdiv.le

private lemma exists_lt_lucas_sub_two_of_sum_lt {d x k i j : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hi1 : 1 ≤ i) (hij : i < j)
    (hsum_lt : ∑ t ∈ Finset.Icc 1 j, greedyFibCoeff d k x t * fibWeight d t <
      fibWeight d (j + 1))
    (hli : greedyFibCoeff d k x i = Nat.lucas d - 1)
    (hlj : greedyFibCoeff d k x j = Nat.lucas d - 1) :
    ∃ t, i < t ∧ t < j ∧ greedyFibCoeff d k x t < Nat.lucas d - 2 := by
  by_contra hno; push Not at hno
  have hL3 := three_le_lucas_of_two_le hd
  have hsum_ge1 := Finset.sum_le_sum_of_subset
    (f := fun t ↦ greedyFibCoeff d k x t * fibWeight d t)
    (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega : Finset.Icc i j ⊆ Finset.Icc 1 j)
  have hsplit : Finset.Icc i j = insert i (insert j (Finset.Icc (i + 1) (j - 1))) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hi_not : i ∉ insert j (Finset.Icc (i + 1) (j - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hj_not : j ∉ Finset.Icc (i + 1) (j - 1) := by simp only [Finset.mem_Icc]; omega
  have hsum_ge2 : (Nat.lucas d - 2) * ∑ t ∈ Finset.Icc i j, fibWeight d t +
      fibWeight d i + fibWeight d j ≤
      ∑ t ∈ Finset.Icc i j, greedyFibCoeff d k x t * fibWeight d t := by
    rw [hsplit, Finset.sum_insert hi_not, Finset.sum_insert hj_not, Finset.sum_insert hi_not,
      Finset.sum_insert hj_not, mul_add, mul_add, hli, hlj,
      show Nat.lucas d - 1 = (Nat.lucas d - 2) + 1 by omega, add_mul, one_mul, add_mul, one_mul]
    have hmid : (Nat.lucas d - 2) * ∑ t ∈ Finset.Icc (i + 1) (j - 1), fibWeight d t ≤
        ∑ t ∈ Finset.Icc (i + 1) (j - 1), greedyFibCoeff d k x t * fibWeight d t := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      simp only [Finset.mem_Icc] at ht; exact Nat.mul_le_mul_right _ (hno t (by omega) (by omega))
    omega
  have htel := lucas_sub_two_mul_sum_fibWeight (t := i) (k := j) (d := d) hi1 hij.le hd hd_even
  have hle1 := fibWeight_mono d (by omega : i - 1 ≤ i)
  have hle2 := fibWeight_mono d (by omega : j ≤ j + 1)
  have hle3 : fibWeight d i - fibWeight d (i - 1) ≤ fibWeight d (j + 1) - fibWeight d j := by
    simpa [Nat.add_sub_cancel] using fibWeight_diff_le hd hd_even hi1 (by omega : i ≤ j + 1)
  omega

/-- Between any two coefficients `λ_i = λ_j = L_d - 1` with `1 ≤ i < j < k`, there exists an
index `i < t < j` with `λ_t < L_d - 2`. -/
theorem exists_lt_lucas_sub_two_of_eq_lucas_sub_one {d x k i j : ℕ} (hd : 2 ≤ d)
    (hd_even : Even d) (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k)
    (hli : greedyFibCoeff d k x i = Nat.lucas d - 1)
    (hlj : greedyFibCoeff d k x j = Nat.lucas d - 1) :
    ∃ t, i < t ∧ t < j ∧ greedyFibCoeff d k x t < Nat.lucas d - 2 := by
  have hlt := sum_greedyFibCoeff_prefix_lt (d := d) (k := k) (x := x) (j := j + 1)
    (by omega) (by omega) hjk
  rw [Nat.add_sub_cancel] at hlt
  exact exists_lt_lucas_sub_two_of_sum_lt hd hd_even hi1 hij hlt hli hlj

/-- No two consecutive non-top greedy coefficients can both equal `L_d - 1`. -/
theorem not_exists_consecutive_eq_lucas_sub_one {d x k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) :
    ¬ ∃ i, 1 ≤ i ∧ i + 1 < k ∧
      greedyFibCoeff d k x i = Nat.lucas d - 1 ∧
      greedyFibCoeff d k x (i + 1) = Nat.lucas d - 1 := by
  rintro ⟨i, hi1, hik, h1, h2⟩
  obtain ⟨t, _⟩ := exists_lt_lucas_sub_two_of_eq_lucas_sub_one hd hd_even hi1
    (Nat.lt_succ_self i) hik h1 h2
  omega

private lemma sum_const_lucas_sub_two {d m : ℕ} {c : ℕ → ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hc : ∀ t ∈ Finset.Icc 1 m, c t = Nat.lucas d - 2) :
    ∑ t ∈ Finset.Icc 1 m, c t * fibWeight d t =
      if m = 0 then 0 else fibWeight d (m + 1) - fibWeight d m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne'),
      Finset.sum_congr rfl fun t ht ↦ by rw [hc t ht], ← Finset.mul_sum]
    exact lucas_sub_two_mul_sum_fibWeight_one hm hd hd_even

private lemma prefix_lt_const_lucas_sub_two {d m j : ℕ} {c : ℕ → ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hj1 : 1 ≤ j) (hj : j ≤ m + 1) (hc : ∀ t ∈ Finset.Icc 1 m, c t = Nat.lucas d - 2) :
    ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j := by
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp [fibWeight_pos (by omega : 1 ≤ d) le_rfl]
  · have hsub : ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t =
        fibWeight d j - fibWeight d (j - 1) - 1 := by
      have h := sum_const_lucas_sub_two (m := j - 1) hd hd_even
        (fun t ht ↦ hc t (by simp only [Finset.mem_Icc] at ht ⊢; exact ⟨ht.1, by omega⟩))
      rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), Nat.sub_add_cancel hj1] at h; exact h
    have hle := fibWeight_mono d (by omega : j - 1 ≤ j)
    have hpos := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ j - 1); omega

private lemma fibWeight_succ_tot_eq {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 1 < k) :
    (Nat.lucas d - 1) * fibWeight d k + (Nat.lucas d - 2) * ∑ t ∈ Finset.Icc 1 (k - 1),
      fibWeight d t = fibWeight d (k + 1) - 1 := by
  have hL3 := three_le_lucas_of_two_le hd
  have htel := lucas_sub_two_mul_sum_fibWeight_one (k := k - 1) (d := d) (by omega) hd hd_even
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at htel
  have hlt_w := fibWeight_lt hd (by omega : k - 1 < k)
  have hrec := fibWeight_add_sub_two (d := d) (k := k + 1) hd hd_even (by omega)
  rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k from rfl] at hrec
  have hmul : Nat.lucas d * fibWeight d k = (Nat.lucas d - 1) * fibWeight d k + fibWeight d k := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.lucas d), add_mul, one_mul]
  have hlt_w1 := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ k + 1)
  have h1w : 1 ≤ fibWeight d k - fibWeight d (k - 1) := by omega
  zify [hlt_w.le, h1w, hlt_w1, show 1 ≤ Nat.lucas d by omega] at hrec hmul htel ⊢; linarith

/-- Greedy coefficients of `fibWeight d (k + 1)` with weights up to `k` (`k > 1`, even `d ≥ 2`):
`λ_1 = λ_k = L_d - 1` and `λ_i = L_d - 2` for `2 ≤ i ≤ k - 1`. -/
theorem greedyFibCoeff_fibWeight_succ {d k i : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 1 < k)
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    greedyFibCoeff d k (fibWeight d (k + 1)) i =
      if i = 1 ∨ i = k then Nat.lucas d - 1 else Nat.lucas d - 2 := by
  let c : ℕ → ℕ := fun t ↦ if t = 1 ∨ t = k then Nat.lucas d - 1 else Nat.lucas d - 2
  have hL3 := three_le_lucas_of_two_le hd
  have hpref_sum : ∀ m, 2 ≤ m → m ≤ k →
      ∑ t ∈ Finset.Icc 1 (m - 1), c t * fibWeight d t =
        fibWeight d m - fibWeight d (m - 1) := fun m hm2 hmk ↦ by
    have hmem : 1 ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hc' := sum_const_lucas_sub_two (d := d) (m := m - 1) (c := fun _ ↦ Nat.lucas d - 2)
      hd hd_even fun _ _ ↦ rfl
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.sub_add_cancel (by omega : 1 ≤ m)] at hc'
    have hd1 : ∑ t ∈ (Finset.Icc 1 (m - 1)).erase 1, c t * fibWeight d t =
        ∑ t ∈ (Finset.Icc 1 (m - 1)).erase 1, (Nat.lucas d - 2) * fibWeight d t :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [Finset.mem_erase, Finset.mem_Icc] at ht; simp [c, ht.1, show t ≠ k by omega]
    rw [← Finset.add_sum_erase _ _ hmem, hd1]
    rw [← Finset.add_sum_erase _ _ hmem] at hc'
    simp only [c, true_or, ↓reduceIte, fibWeight_one (by omega : 1 ≤ d), mul_one] at hc' ⊢
    have hle := fibWeight_mono d (by omega : m - 1 ≤ m)
    have hpos := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ m - 1); omega
  have hpref : ∀ j ∈ Finset.Icc 1 k,
      ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j := fun j hj ↦ by
    simp only [Finset.mem_Icc] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hj2
    · simp [fibWeight_pos (by omega : 1 ≤ d) le_rfl]
    · rw [hpref_sum j hj2 hj.2]
      have hpos := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ j - 1)
      have hle := fibWeight_mono d (by omega : j - 1 ≤ j); omega
  have htot : ∑ t ∈ Finset.Icc 1 k, c t * fibWeight d t = fibWeight d (k + 1) := by
    rw [icc_insert_top (by omega : 1 ≤ k) (by omega),
      Finset.sum_insert (top_not_mem_icc 1 (by omega)), hpref_sum k hk le_rfl,
      show c k = Nat.lucas d - 1 by simp [c]]
    have hrec := fibWeight_add_sub_two (d := d) (k := k + 1) hd hd_even (by omega)
    rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k from rfl] at hrec
    have hmul : Nat.lucas d * fibWeight d k =
        (Nat.lucas d - 1) * fibWeight d k + fibWeight d k := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.lucas d), add_mul, one_mul]
    have hle := (fibWeight_lt hd (by omega : k - 1 < k)).le; omega
  exact greedyFibCoeff_eq_of_lt (by omega : 1 ≤ d) htot hpref i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)

/-- Greedy coefficients of `fibWeight d (k + 1) - 1` (`k > 1`, even `d ≥ 2`):
`λ_k = L_d - 1` and `λ_i = L_d - 2` for `1 ≤ i ≤ k - 1`. -/
theorem greedyFibCoeff_fibWeight_succ_sub_one {d k i : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hk : 1 < k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    greedyFibCoeff d k (fibWeight d (k + 1) - 1) i =
      if i = k then Nat.lucas d - 1 else Nat.lucas d - 2 := by
  let c : ℕ → ℕ := fun t ↦ if t = k then Nat.lucas d - 1 else Nat.lucas d - 2
  have hc : ∀ t ∈ Finset.Icc 1 (k - 1), c t = Nat.lucas d - 2 := fun t ht ↦ by
    simp only [Finset.mem_Icc] at ht; simp [c, show t ≠ k by omega]
  have hpref : ∀ j ∈ Finset.Icc 1 k,
      ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j := fun j hj ↦ by
    simp only [Finset.mem_Icc] at hj
    exact prefix_lt_const_lucas_sub_two hd hd_even hj.1 (by omega) hc
  have htot : ∑ t ∈ Finset.Icc 1 k, c t * fibWeight d t = fibWeight d (k + 1) - 1 := by
    rw [icc_insert_top (by omega : 1 ≤ k) (by omega),
      Finset.sum_insert (top_not_mem_icc 1 (by omega)), show c k = Nat.lucas d - 1 by simp [c],
      Finset.sum_congr rfl fun t ht ↦ by rw [hc t ht], ← Finset.mul_sum]
    exact fibWeight_succ_tot_eq hd hd_even hk
  exact greedyFibCoeff_eq_of_lt (by omega : 1 ≤ d) htot hpref i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)

/-- Relation between greedy coefficients of `fibWeight d (k + 1) - 1` and `fibWeight d (k + 1)`
(`k > 1`, even `d ≥ 2`, `1 ≤ i ≤ k`): subtracting `1` decrements `λ_1` by `1` and leaves
`λ_2, ..., λ_k` unchanged. -/
theorem greedyFibCoeff_fibWeight_succ_sub_one_eq_sub {d k i : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hk : 1 < k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    greedyFibCoeff d k (fibWeight d (k + 1) - 1) i =
      if i = 1 then greedyFibCoeff d k (fibWeight d (k + 1)) 1 - 1
      else greedyFibCoeff d k (fibWeight d (k + 1)) i := by
  have hL3 := three_le_lucas_of_two_le hd
  rw [greedyFibCoeff_fibWeight_succ_sub_one hd hd_even hk hi1 hik,
    greedyFibCoeff_fibWeight_succ hd hd_even hk le_rfl (by omega),
    greedyFibCoeff_fibWeight_succ hd hd_even hk hi1 hik]
  split_ifs <;> omega

/-- The greedy Fibonacci rank of `fibWeight d (k + 1) - 1` is `k` when `2 ≤ d`, `Even d`, `1 < k`.
-/
theorem greedyFibRank_fibWeight_succ_sub_one {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hk : 1 < k) :
    greedyFibRank d (fibWeight d (k + 1) - 1) = k := by
  have h2 := two_mul_fibWeight_lt hd hd_even (by omega : 1 ≤ k)
  have hw_pos := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ k)
  exact (greedyFibRank_eq_iff hd (by omega)).mpr ⟨by omega, by omega, by omega⟩

private lemma sum_const_lucas_sub_two_genFib_int {a b n d m : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) :
    ((Nat.lucas d : ℤ) - 2) * ∑ i ∈ Finset.Icc 1 m, (genFib a b (n + i * d) : ℤ) =
      if m = 0 then 0
      else (genFib a b (n + (m + 1) * d) : ℤ) - genFib a b (n + m * d) -
        (genFib a b (n + d) - genFib a b n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne')]
    exact lucas_sub_two_mul_sum_genFib_one_int hn hm hd hd_even

/-- Signed `ℤ` formula for `subseqAperyElem` at `F_{(k + 1) * d} / F_d - 1` (`1 ≤ n`, `1 < k`,
even `d ≥ 2`): `s(F_{(k+1)d}/F_d - 1) = V_{n + (k+1)d} - V_{n+d} + V_n`. -/
theorem subseqAperyElem_fibWeight_succ_sub_one_int {a b n d k : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hk : 1 < k) :
    (subseqAperyElem a b n d (fibWeight d (k + 1) - 1) : ℤ) =
      genFib a b (n + (k + 1) * d) - genFib a b (n + d) + genFib a b n := by
  have h2 := two_mul_fibWeight_lt hd hd_even (by omega : 1 ≤ k)
  have hw_pos := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ k)
  have hL3 := three_le_lucas_of_two_le hd
  rw [subseqAperyElem_eq_sum (by omega), greedyFibRank_fibWeight_succ_sub_one hd hd_even hk,
    icc_insert_top (by omega : 1 ≤ k) (by omega),
    Finset.sum_insert (top_not_mem_icc 1 (by omega)),
    greedyFibCoeff_fibWeight_succ_sub_one hd hd_even hk (by omega) le_rfl]
  simp only [↓reduceIte]
  have htail : ∑ i ∈ Finset.Icc 1 (k - 1),
      greedyFibCoeff d k (fibWeight d (k + 1) - 1) i * genFib a b (n + i * d) =
      (Nat.lucas d - 2) * ∑ i ∈ Finset.Icc 1 (k - 1), genFib a b (n + i * d) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    rw [greedyFibCoeff_fibWeight_succ_sub_one hd hd_even hk hi.1 (by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [htail]
  have htel := sum_const_lucas_sub_two_genFib_int (a := a) (b := b) (m := k - 1) hn hd hd_even
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.sub_add_cancel (by omega : 1 ≤ k)] at htel
  have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn (by omega : 1 ≤ k) hd hd_even
  push_cast [show 2 ≤ Nat.lucas d by omega, show 1 ≤ Nat.lucas d by omega]
  zify at hrec; linarith

/-- Cleared-subtraction `ℕ` form of `subseqAperyElem_fibWeight_succ_sub_one_int`:
`s(F_{(k+1)d}/F_d - 1) + V_{n+d} = V_{n+(k+1)d} + V_n`. -/
theorem subseqAperyElem_fibWeight_succ_sub_one_add {a b n d k : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hk : 1 < k) :
    subseqAperyElem a b n d (fibWeight d (k + 1) - 1) + genFib a b (n + d) =
      genFib a b (n + (k + 1) * d) + genFib a b n := by
  have hz := subseqAperyElem_fibWeight_succ_sub_one_int (a := a) (b := b) hn hd hd_even hk
  zify; linarith

end GreedyCoeffBounds

section DRepresentation

private lemma u_tel {L : ℤ} {u : ℕ → ℤ}
    (hu_rec : ∀ j, 1 ≤ j → u (j + 1) + u (j - 1) = L * u j)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (L - 2) * ∑ i ∈ Finset.Icc a b, u i = (u (b + 1) - u b) - (u a - u (a - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hab
  induction m with
  | zero => rw [zero_add, Finset.Icc_self, Finset.sum_singleton]; have h := hu_rec a ha; linarith
  | succ m ih =>
    rw [icc_insert_top (by omega : a ≤ m + 1 + a) (by omega), show m + 1 + a - 1 = m + a by omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      mul_add, ih (by omega), show m + 1 + a = m + a + 1 by omega]
    have h := hu_rec (m + a + 1) (by omega); rw [Nat.add_sub_cancel] at h; linarith

private lemma sum_lucas_bound_of_gap {L : ℤ} (hL : 3 ≤ L) {u : ℕ → ℤ}
    (hu0 : u 0 < u 1) (hu_pos : ∀ j, 1 ≤ j → 0 < u j)
    (hu_rec : ∀ j, 1 ≤ j → u (j + 1) + u (j - 1) = L * u j)
    {M : ℕ} (hM : 1 ≤ M) {c : ℕ → ℤ} (hc_le : ∀ i ∈ Finset.Icc 1 M, c i ≤ L - 1)
    (hgap : c M = L - 1 → ∀ i ∈ Finset.Icc 1 (M - 1), c i = L - 1 →
      ∃ t, i < t ∧ t < M ∧ c t ≤ L - 3) :
    ∑ i ∈ Finset.Icc 1 M, c i * u i < u (M + 1) := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · rw [Finset.Icc_self, Finset.sum_singleton]
    have h1 := mul_le_mul_of_nonneg_right
      (hc_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)) (hu_pos 1 le_rfl).le
    have hrec := hu_rec 1 le_rfl; linarith
  · have hL2 : 0 < L - 2 := by omega
    by_cases hle_top : c M ≤ L - 2
    · have hsum_le : ∑ i ∈ Finset.Icc 1 M, c i * u i ≤
          (L - 1) * ∑ i ∈ Finset.Icc 1 (M - 1), u i + (L - 2) * u M := by
        rw [icc_insert_top hM hM, Finset.sum_insert (top_not_mem_icc 1 hM), add_comm,
          Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_)
          (mul_le_mul_of_nonneg_right hle_top (hu_pos M hM).le)
        simp only [Finset.mem_Icc] at hi
        exact mul_le_mul_of_nonneg_right
          (hc_le i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)) (hu_pos i hi.1).le
      have htel := u_tel hu_rec le_rfl (by omega : 1 ≤ M - 1)
      rw [Nat.sub_add_cancel hM, Nat.sub_self] at htel
      have hrec := hu_rec M hM
      have h1 := mul_le_mul_of_nonneg_left hsum_le hL2.le
      have h3 := mul_nonneg (by omega : 0 ≤ L - 3) (hu_pos M hM).le
      have h4 := mul_pos (by omega : 0 < L - 1) (by omega : 0 < u 1 - u 0)
      have hM1 := hu_pos (M - 1) (by omega)
      exact lt_of_mul_lt_mul_left (by nlinarith) hL2.le
    · have heq_top : c M = L - 1 := by
        have := hc_le M (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩); omega
      let S := (Finset.Icc 1 (M - 1)).filter fun i ↦ c i ≠ L - 2
      by_cases hS : S.Nonempty
      · set r := S.max' hS
        have hr_mem : r ∈ S := Finset.max'_mem S hS
        have hr_icc : r ∈ Finset.Icc 1 (M - 1) := (Finset.mem_filter.mp hr_mem).1
        have hr_ne : c r ≠ L - 2 := (Finset.mem_filter.mp hr_mem).2
        simp only [Finset.mem_Icc] at hr_icc
        have hgt : ∀ i ∈ Finset.Icc (r + 1) (M - 1), c i = L - 2 := fun i hi ↦ by
          simp only [Finset.mem_Icc] at hi; by_contra hne
          have := Finset.le_max' S i
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, hne⟩); omega
        have hcr : c r ≤ L - 3 := by
          have := hc_le r (Finset.mem_Icc.mpr ⟨hr_icc.1, by omega⟩); by_contra! hge
          obtain ⟨t, _, _, hlt⟩ := hgap heq_top r (Finset.mem_Icc.mpr hr_icc) (by omega)
          have := hgt t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
        have htail_le : ∑ i ∈ Finset.Icc r M, c i * u i ≤
            (L - 2) * ∑ i ∈ Finset.Icc r M, u i + u M - u r := by
          have hsp : Finset.Icc r M = insert r (insert M (Finset.Icc (r + 1) (M - 1))) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hr_not : r ∉ insert M (Finset.Icc (r + 1) (M - 1)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hM_not : M ∉ Finset.Icc (r + 1) (M - 1) := by simp only [Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert hr_not, Finset.sum_insert hM_not,
            Finset.sum_insert hr_not, Finset.sum_insert hM_not, mul_add, mul_add, heq_top,
            show ∑ i ∈ Finset.Icc (r + 1) (M - 1), c i * u i =
              (L - 2) * ∑ i ∈ Finset.Icc (r + 1) (M - 1), u i by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hgt i hi]]
          have hcr_le := mul_le_mul_of_nonneg_right hcr (hu_pos r hr_icc.1).le; linarith
        have htel_rk := u_tel hu_rec hr_icc.1 (by omega : r ≤ M)
        rcases eq_or_lt_of_le hr_icc.1 with hr1 | hr2
        · rw [← hr1] at htail_le htel_rk; rw [Nat.sub_self] at htel_rk
          have hu1 := hu_pos 1 le_rfl; linarith
        · have hpref_le : ∑ i ∈ Finset.Icc 1 (r - 1), c i * u i ≤
              (L - 1) * ∑ i ∈ Finset.Icc 1 (r - 1), u i := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
            simp only [Finset.mem_Icc] at hi
            exact mul_le_mul_of_nonneg_right
              (hc_le i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)) (hu_pos i hi.1).le
          have htel_pref := u_tel hu_rec le_rfl (by omega : 1 ≤ r - 1)
          rw [Nat.sub_add_cancel hr_icc.1, Nat.sub_self] at htel_pref
          have h1 := mul_le_mul_of_nonneg_left (add_le_add hpref_le htail_le) hL2.le
          have h3 := mul_nonneg (by omega : 0 ≤ L - 3) (hu_pos r hr_icc.1).le
          have h4 := mul_pos (by omega : 0 < L - 1) (by omega : 0 < u 1 - u 0)
          have hur1 := hu_pos (r - 1) (by omega)
          rw [icc_split (by omega : 1 ≤ r) (by omega : r - 1 ≤ M) hr_icc.1,
            Finset.sum_union (icc_disjoint 1 hr_icc.1 M)]
          exact lt_of_mul_lt_mul_left (by nlinarith) hL2.le
      · have hsum_eq : ∑ i ∈ Finset.Icc 1 M, c i * u i =
            (L - 2) * ∑ i ∈ Finset.Icc 1 M, u i + u M := by
          rw [icc_insert_top hM hM, Finset.sum_insert (top_not_mem_icc 1 hM),
            Finset.sum_insert (top_not_mem_icc 1 hM), mul_add, heq_top,
            show ∑ i ∈ Finset.Icc 1 (M - 1), c i * u i =
              (L - 2) * ∑ i ∈ Finset.Icc 1 (M - 1), u i by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
                  have hci : c i = L - 2 := by
                    by_contra hne; exact hS ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
                  rw [hci]]
          ring
        have htel := u_tel hu_rec le_rfl hM; rw [Nat.sub_self] at htel; linarith

/-- For `2 ≤ d`, `Even d`, `1 ≤ x`, and `k = greedyFibRank d x`, every greedy coefficient satisfies
`0 ≤ λ_i ≤ L_d - 1` (`1 ≤ i ≤ k`), and the top coefficient satisfies `1 ≤ λ_k`. -/
theorem greedyFibCoeff_le_and_one_le_top {d x : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hx : 1 ≤ x) :
    (∀ i ∈ Finset.Icc 1 (greedyFibRank d x),
        greedyFibCoeff d (greedyFibRank d x) x i ≤ Nat.lucas d - 1) ∧
      1 ≤ greedyFibCoeff d (greedyFibRank d x) x (greedyFibRank d x) := by
  let k := greedyFibRank d x
  have hk1 : 1 ≤ k := greedyFibRank_pos hd hx
  have hlow : fibWeight d k ≤ x := fibWeight_greedyFibRank_le hd hx
  have hhi : x < fibWeight d (k + 1) := lt_fibWeight_greedyFibRank_succ hd hx
  have htop_le : greedyFibCoeff d k x k ≤ Nat.lucas d - 1 := by
    rw [greedyFibCoeff_top hk1]
    rcases eq_or_lt_of_le hk1 with h1 | hk2
    · rw [← h1, fibWeight_one (by omega), Nat.div_one]
      rw [← h1, show 1 + 1 = 2 from rfl, fibWeight_two (by omega)] at hhi; omega
    · have hdiv := fibWeight_div_fibWeight hd hd_even (by omega : 3 ≤ k + 1)
      rw [Nat.add_sub_cancel] at hdiv; exact le_trans (Nat.div_le_div_right hhi.le) hdiv.le
  refine ⟨fun i hi ↦ ?_,
    by rw [greedyFibCoeff_top hk1]; exact Nat.div_pos hlow (fibWeight_pos (by omega) hk1)⟩
  simp only [Finset.mem_Icc] at hi
  rcases eq_or_lt_of_le hi.2 with rfl | hik
  · exact htop_le
  · exact greedyFibCoeff_le_lucas_sub_one hd hd_even hi.1 hik

/-- Lower bound `V_{n + k * d} ≤ s(x)` for `k = greedyFibRank d x`. -/
theorem genFib_le_subseqAperyElem {a b n d x : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hx : 1 ≤ x) :
    genFib a b (n + greedyFibRank d x * d) ≤ subseqAperyElem a b n d x := by
  have hk1 := greedyFibRank_pos hd hx
  have htop := (greedyFibCoeff_le_and_one_le_top hd hd_even hx).2
  rw [subseqAperyElem_eq_sum hx]
  exact le_trans (Nat.le_mul_of_pos_left _ htop)
    (Finset.single_le_sum (f := fun i ↦ greedyFibCoeff d _ x i * genFib a b (n + i * d))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩))

/-- Upper bound `s(x) < V_{n + (k + 1) * d}` for `k = greedyFibRank d x` (`0 < a, 0 < b, 1 ≤ n`).
-/
theorem subseqAperyElem_lt_genFib {a b n d x : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hd_even : Even d) (hx : 1 ≤ x) :
    subseqAperyElem a b n d x < genFib a b (n + (greedyFibRank d x + 1) * d) := by
  let k := greedyFibRank d x
  have hk1 : 1 ≤ k := greedyFibRank_pos hd hx
  have hL3 := three_le_lucas_of_two_le hd
  have hbounds : (∀ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i ≤ Nat.lucas d - 1) ∧
      1 ≤ greedyFibCoeff d k x k := greedyFibCoeff_le_and_one_le_top hd hd_even hx
  let u : ℕ → ℤ := fun j ↦ genFib a b (n + j * d)
  let c : ℕ → ℤ := fun i ↦ greedyFibCoeff d k x i
  have hlt := sum_lucas_bound_of_gap (u := u) (c := c) (by omega : (3 : ℤ) ≤ Nat.lucas d)
    (by simpa [u] using Int.ofNat_lt.mpr (genFib_lt_add_even ha hb hn hd))
    (fun j hj ↦ by dsimp [u]; exact_mod_cast genFib_pos ha hb (by omega))
    (fun j hj ↦ by
      dsimp [u]; exact_mod_cast genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn hj hd hd_even)
    hk1 (fun i hi ↦ by
      have := hbounds.1 i hi; dsimp [c]; zify [show 1 ≤ Nat.lucas d by omega] at this; exact this)
    (fun htop i hi hci ↦ by
      simp only [Finset.mem_Icc] at hi
      have hsum_lt : ∑ t ∈ Finset.Icc 1 k, greedyFibCoeff d k x t * fibWeight d t <
          fibWeight d (k + 1) := by
        rw [sum_greedyFibCoeff_mul_fibWeight (by omega) hk1]
        exact lt_fibWeight_greedyFibRank_succ hd hx
      obtain ⟨t, h1, h2, hlt⟩ := exists_lt_lucas_sub_two_of_sum_lt hd hd_even hi.1
        (by omega : i < k) hsum_lt (by dsimp [c] at hci; omega) (by dsimp [c] at htop; omega)
      refine ⟨t, h1, h2, ?_⟩
      dsimp [c]; zify [show 3 ≤ Nat.lucas d by omega] at hlt; omega)
  rw [subseqAperyElem_eq_sum hx]; dsimp [c, u] at hlt; exact_mod_cast hlt

private lemma fib_mul_sub_fib_mul_eq {d k i : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (Nat.fib ((k - 1) * d) : ℤ) * Nat.fib (i * d) -
      (Nat.fib (k * d) : ℤ) * Nat.fib ((i - 1) * d) =
      (Nat.fib d : ℤ) * Nat.fib ((k - i) * d) := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2; · simp [Nat.fib_zero]; ring
  rcases eq_or_lt_of_le hik with rfl | hlt; · simp [Nat.fib_zero]; ring
  have h := fib_mul_genFib_sub (a := 1) (b := 1) (m := (k - i) * d) (n := (i - 1) * d)
    (d := d) (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  simp only [genFib_one_one] at h
  rw [show (k - i) * d + (i - 1) * d + d = k * d by
      rw [show (k - i) * d + (i - 1) * d + d = ((k - i) + ((i - 1) + 1)) * d by ring,
        Nat.sub_add_cancel hi1, Nat.sub_add_cancel hik],
    show (i - 1) * d + d = i * d by
      rw [show (i - 1) * d + d = ((i - 1) + 1) * d by ring, Nat.sub_add_cancel hi1],
    show (k - i) * d + (i - 1) * d = (k - 1) * d by
      rw [show (k - i) * d + (i - 1) * d = ((k - i) + (i - 1)) * d by ring,
        show k - i + (i - 1) = k - 1 by omega]] at h
  have hodd : Odd ((i - 1) * d - 1) := by
    obtain ⟨m, hm⟩ := hd_even; refine ⟨(i - 1) * m - 1, ?_⟩
    have hpos := Nat.mul_pos (by omega : 0 < i - 1) (by omega : 0 < m)
    rw [hm, show (i - 1) * (m + m) = 2 * ((i - 1) * m) by ring]; omega
  rw [hodd.neg_one_pow, neg_one_mul] at h; linarith

private lemma fib_diff_weighted {d k x : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hsum_x : ∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i * fibWeight d i = x) :
    (Nat.fib ((k - 1) * d) : ℤ) * x -
        ((∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i * fibWeight d (i - 1) : ℕ) : ℤ) *
          Nat.fib (k * d) =
      ∑ i ∈ Finset.Icc 1 k, (greedyFibCoeff d k x i : ℤ) * Nat.fib ((k - i) * d) := by
  have hfd_pos : (0 : ℤ) < Nat.fib d := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  apply mul_left_cancel₀ hfd_pos.ne'
  have h1 : (Nat.fib d : ℤ) * x =
      ∑ i ∈ Finset.Icc 1 k, (greedyFibCoeff d k x i : ℤ) * Nat.fib (i * d) := by
    have hxz := congrArg (Nat.cast (R := ℤ)) hsum_x; push_cast at hxz; rw [← hxz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (greedyFibCoeff d k x i : ℤ) *
      (by exact_mod_cast fib_mul_fibWeight d i : (Nat.fib d : ℤ) * fibWeight d i = Nat.fib (i * d))
  have h2 : ((∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i * fibWeight d (i - 1) : ℕ) : ℤ) *
      (Nat.fib d : ℤ) =
      ∑ i ∈ Finset.Icc 1 k, (greedyFibCoeff d k x i : ℤ) * Nat.fib ((i - 1) * d) := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (greedyFibCoeff d k x i : ℤ) *
      (by exact_mod_cast fib_mul_fibWeight d (i - 1) :
        (Nat.fib d : ℤ) * fibWeight d (i - 1) = Nat.fib ((i - 1) * d))
  rw [mul_sub, mul_left_comm (Nat.fib d : ℤ) (Nat.fib ((k - 1) * d) : ℤ), h1,
    mul_left_comm (Nat.fib d : ℤ) _ (Nat.fib (k * d) : ℤ), ← mul_assoc, h2,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_Icc] at hi
  linear_combination (greedyFibCoeff d k x i : ℤ) * fib_mul_sub_fib_mul_eq hd hd_even hi.1 hi.2

/-- Explicit floor-quotient formula for `subseqAperyElem` in `ℤ` (`1 ≤ n`, even `d ≥ 2`, `1 ≤ x`):
`s(x) = V_{n + d} * x - ⌊ F_{(k - 1) * d} * x / F_{k * d} ⌋ * V_n` for `k = greedyFibRank d x`. -/
theorem subseqAperyElem_eq_sub_div_int {a b n d x : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hx : 1 ≤ x) :
    (subseqAperyElem a b n d x : ℤ) =
      (genFib a b (n + d) : ℤ) * x -
        ((Nat.fib ((greedyFibRank d x - 1) * d) * x /
          Nat.fib (greedyFibRank d x * d) : ℕ) : ℤ) * genFib a b n := by
  let k := greedyFibRank d x
  have hk1 : 1 ≤ k := greedyFibRank_pos hd hx
  have hsum_x : ∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i * fibWeight d i = x :=
    sum_greedyFibCoeff_mul_fibWeight (d := d) (k := k) (x := x) (by omega) hk1
  have hs_sum : (subseqAperyElem a b n d x : ℤ) =
      (genFib a b (n + d) : ℤ) * x -
        ((∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i * fibWeight d (i - 1) : ℕ) : ℤ) *
          genFib a b n := by
    rw [subseqAperyElem_eq_sum hx]; push_cast
    change ∑ i ∈ Finset.Icc 1 k, (greedyFibCoeff d k x i : ℤ) * genFib a b (n + i * d) = _
    rw [Finset.sum_congr rfl fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        rw [show (genFib a b (n + i * d) : ℤ) = (fibWeight d i : ℤ) * genFib a b (n + d) -
          (fibWeight d (i - 1) : ℤ) * genFib a b n by
          simpa [fibWeight] using genFib_add_mul_eq_div (a := a) (b := b) hn hi.1 hd hd_even]]
    have hxz : (∑ i ∈ Finset.Icc 1 k, (greedyFibCoeff d k x i : ℤ) * fibWeight d i) =
        (x : ℤ) := by exact_mod_cast hsum_x
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp only [← mul_assoc, ← Finset.sum_mul, hxz, mul_comm (x : ℤ)]
  rw [hs_sum]; congr 2; norm_cast
  set L := ∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i * fibWeight d (i - 1)
  have hFkd_pos := Nat.fib_pos.mpr (Nat.mul_pos hk1 (by omega : 0 < d))
  have hdiff_id := fib_diff_weighted hd hd_even hsum_x
  have hbound : ∑ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i * Nat.fib ((k - i) * d) <
      Nat.fib (k * d) := by
    rcases eq_or_lt_of_le hk1 with h1 | hk2
    · rw [← h1, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, zero_mul, Nat.fib_zero,
        mul_zero, one_mul]; exact Nat.fib_pos.mpr (by omega)
    · rw [icc_insert_top hk1 hk1, Finset.sum_insert (top_not_mem_icc 1 hk1), Nat.sub_self,
        zero_mul, Nat.fib_zero, mul_zero, zero_add]
      have hL3 := three_le_lucas_of_two_le hd
      have hbounds : (∀ i ∈ Finset.Icc 1 k, greedyFibCoeff d k x i ≤ Nat.lucas d - 1) ∧
          1 ≤ greedyFibCoeff d k x k := greedyFibCoeff_le_and_one_le_top hd hd_even hx
      let u : ℕ → ℤ := fun j ↦ Nat.fib (j * d)
      let c : ℕ → ℤ := fun i ↦ greedyFibCoeff d k x (k - i)
      have hu_rec : ∀ j, 1 ≤ j → u (j + 1) + u (j - 1) = (Nat.lucas d : ℤ) * u j := fun j hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hj2
        · simp only [u, Nat.sub_self, zero_mul, Nat.fib_zero, one_mul,
            show (1 + 1) * d = 2 * d from rfl, Nat.fib_two_mul_eq_fib_mul_lucas]; push_cast; ring
        · dsimp [u]; have h := fib_mul_eq_lucas_mul_sub hd hd_even (k := j + 1) (by omega)
          rw [show j + 1 - 2 = j - 1 by omega, show j + 1 - 1 = j from rfl] at h; exact_mod_cast h
      have hlt_u := sum_lucas_bound_of_gap (u := u) (c := c) (by omega : (3 : ℤ) ≤ Nat.lucas d)
        (by simp only [u, zero_mul, Nat.fib_zero, one_mul]
            exact_mod_cast Nat.fib_pos.mpr (by omega))
        (fun j hj ↦ by dsimp [u]; exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos hj (by omega)))
        hu_rec (by omega : 1 ≤ k - 1)
        (fun i hi ↦ by
          simp only [Finset.mem_Icc] at hi
          have := hbounds.1 (k - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          dsimp [c]; zify [show 1 ≤ Nat.lucas d by omega] at this; exact this)
        (fun htop i hi hci ↦ by
          simp only [Finset.mem_Icc] at hi
          have hl1 : greedyFibCoeff d k x 1 = Nat.lucas d - 1 := by
            dsimp [c] at htop; rw [Nat.sub_sub_self hk1] at htop; omega
          have hki : greedyFibCoeff d k x (k - i) = Nat.lucas d - 1 := by dsimp [c] at hci; omega
          obtain ⟨m, hm1, hm2, hlt⟩ := exists_lt_lucas_sub_two_of_eq_lucas_sub_one hd
            hd_even le_rfl (by omega : 1 < k - i) (by omega : k - i < k) hl1 hki
          refine ⟨k - m, by omega, by omega, ?_⟩
          dsimp [c]; rw [Nat.sub_sub_self (by omega : m ≤ k)]
          zify [show 3 ≤ Nat.lucas d by omega] at hlt; omega)
      have hreidx : (∑ i ∈ Finset.Icc 1 (k - 1),
          (greedyFibCoeff d k x i : ℤ) * Nat.fib ((k - i) * d)) =
          ∑ j ∈ Finset.Icc 1 (k - 1), c j * u j :=
        Finset.sum_bij (fun i _ ↦ k - i)
          (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
          (fun j hj ↦ ⟨k - j, Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hj; omega,
            by simp only [Finset.mem_Icc] at hj; omega⟩,
            by simp only [Finset.mem_Icc] at hj; omega⟩)
          fun i hi ↦ by
            simp only [Finset.mem_Icc] at hi; simp [c, u, Nat.sub_sub_self (by omega : i ≤ k)]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hlt_u; dsimp [u] at hlt_u
      exact_mod_cast (hreidx ▸ hlt_u)
  have hdiff_nn : 0 ≤ (Nat.fib ((k - 1) * d) : ℤ) * x - (L : ℤ) * Nat.fib (k * d) := by
    rw [hdiff_id]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlt_rem : (Nat.fib ((k - 1) * d) : ℤ) * x - (L : ℤ) * Nat.fib (k * d) < Nat.fib (k * d) := by
    rw [hdiff_id]; exact_mod_cast hbound
  have hnat_div : Nat.fib ((k - 1) * d) * x - L * Nat.fib (k * d) < Nat.fib (k * d) := by omega
  symm; rw [show Nat.fib ((k - 1) * d) * x =
      (Nat.fib ((k - 1) * d) * x - L * Nat.fib (k * d)) + L * Nat.fib (k * d) by omega,
    Nat.add_mul_div_right _ _ hFkd_pos, Nat.div_eq_of_lt hnat_div, zero_add]

/-- Natural-number floor-quotient formula for `subseqAperyElem` (`1 ≤ n`, even `d ≥ 2`, `1 ≤ x`):
`s(x) = V_{n + d} * x - (F_{(k - 1) * d} * x / F_{k * d}) * V_n` for `k = greedyFibRank d x`,
together with `⌊ F_{(k - 1) * d} * x / F_{k * d} ⌋ * V_n ≤ V_{n + d} * x` ensuring non-truncating
subtraction. -/
theorem subseqAperyElem_eq_sub_div {a b n d x : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hx : 1 ≤ x) :
    (Nat.fib ((greedyFibRank d x - 1) * d) * x / Nat.fib (greedyFibRank d x * d)) *
        genFib a b n ≤ genFib a b (n + d) * x ∧
      subseqAperyElem a b n d x =
        genFib a b (n + d) * x -
          (Nat.fib ((greedyFibRank d x - 1) * d) * x /
            Nat.fib (greedyFibRank d x * d)) * genFib a b n := by
  have hz := subseqAperyElem_eq_sub_div_int (a := a) (b := b) hn hd hd_even hx
  have hnn : (0 : ℤ) ≤ subseqAperyElem a b n d x := Nat.cast_nonneg _
  omega

/-- Congruence `s(x) ≡ V_{n + d} * x [MOD V_n]` for `1 ≤ n`, even `d ≥ 2`, and `1 ≤ x`. -/
theorem subseqAperyElem_modEq {a b n d x : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d)
    (hx : 1 ≤ x) :
    subseqAperyElem a b n d x ≡ genFib a b (n + d) * x [MOD genFib a b n] := by
  rw [Nat.modEq_iff_dvd]
  have h := subseqAperyElem_eq_sub_div_int (a := a) (b := b) hn hd hd_even hx
  refine ⟨((Nat.fib ((greedyFibRank d x - 1) * d) * x /
      Nat.fib (greedyFibRank d x * d) : ℕ) : ℤ), ?_⟩
  rw [Int.natCast_mul]; linarith

end DRepresentation

end Papers.arxiv_2507_00495

