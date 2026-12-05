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

public import Papers.arxiv_2503_22043.GraphicCharacterization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Fin

/-!
# Deletion Distance to Shuffle Squares and Odd-Run Words

This module formalizes Section 5 ("Deletion distance to shuffle squares") of
`Shuffle_Squares_final.tex` under standard Lean axioms.

## Main declarations

- `binaryRunSpec`, `wordOfRunLengths`, `oddRunLengths`, `oddRunWord`, `length_oddRunWord`:
  alternating binary words $W(n_1, \dots, n_r)$ and consecutive odd-run words
  $O_{m, r} = W(m, m - 2, \dots, m - 2r + 2)$ of length $r(m - r + 1)$.
- `min_length_le_deletionDist_wordOfRunLengths`, `two_le_deletionDist_oddRunWord`: lower bound
  $g(W(n_1, \dots, n_r)) \ge \min\{r, \delta\}$ for strictly decreasing odd run lengths with minimum
  consecutive gap at least $\delta$, and its specialization $g(O_{m, r}) \ge 2$ for $r \ge 2$.
- `oddRunMultiplicity`, `deletionDist_oddRunWord_le_mod_add_sixteen`, `deletionDist_oddRunWord_le`,
  `two_mul_maxTwinLen_oddRunWord_ge`, `deletionDist_oddRunWord_fortySeven_twentyFour_le`: uniform
  upper bound $g(O_{m, r}) \le 23$ for all odd $m \ge 2r - 1$ (and $g(O_{m, r}) \le (r \bmod 8) +
  16$ for $r \ge 8$, $g(O_{m, r}) \le r$ for $r < 8$), together with $g(O_{47, 24}) \le 16$.
- `not_isShuffleSquare_wordOfRunLengths_of_odd_head_decreasing`, `not_isShuffleSquare_oddRunWord`,
  `not_isShuffleSquare_eightRunDecreasingExample`, `not_isShuffleSquare_fiveRunDecreasingExample`:
  sufficient non-shuffle-square criterion when $n_1$ is odd and $n_2 > \cdots > n_r$, implying that
  $O_{m, r}$ ($r \ge 1$) and the even benchmark words $1 0^9 1^7 0^5 1^4 0^3 1^2 0$ and
  $1^{11} 0^8 1^6 0^4 1^3$ are not shuffle squares.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 5 (lines 1681–2060): `wordOfRunLengths`, `oddRunWord`, `length_oddRunWord`,
    `min_length_le_deletionDist_wordOfRunLengths` (`\label{g}`), `two_le_deletionDist_oddRunWord`,
    `deletionDist_oddRunWord_le` (Proposition 6, `\label{close}`, implementing the intertwined
    ordered nest-free multigraph construction from Figures 19 and 20),
    `deletionDist_oddRunWord_fortySeven_twentyFour_le` ($O_{47, 24}$),
    `not_isShuffleSquare_wordOfRunLengths_of_odd_head_decreasing` (Claim 1, `\label{cl}`),
    `not_isShuffleSquare_oddRunWord`, and both decreasing-tail benchmark words.
-/

@[expose] public section

open scoped Graph Sym2

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Binary run-length words $W(n_1, \dots, n_r)$ and odd-run words $O_{m, r}$ -/

/-- Alternating binary run specification whose $i$-th block uses `true` for even $i$ and `false`
for odd $i$, with length `ns[i]`. -/
def binaryRunSpec (ns : List ℕ) : List (Bool × ℕ) :=
  List.ofFn fun i : Fin ns.length ↦ (decide (i.1 % 2 = 0), ns[i.1])

/-- Unfolding characterization of `binaryRunSpec`. -/
theorem binaryRunSpec_def (ns : List ℕ) :
    binaryRunSpec ns = List.ofFn fun i : Fin ns.length ↦ (decide (i.1 % 2 = 0), ns[i.1]) := rfl

/-- Length of `binaryRunSpec ns`. -/
@[simp, grind =]
theorem length_binaryRunSpec (ns : List ℕ) : (binaryRunSpec ns).length = ns.length := by
  simp [binaryRunSpec]

/-- Indexing into `binaryRunSpec ns`. -/
theorem getElem_binaryRunSpec (ns : List ℕ) (i : ℕ) (hi : i < (binaryRunSpec ns).length) :
    (binaryRunSpec ns)[i] =
      (decide (i % 2 = 0), ns[i]'(by simpa [length_binaryRunSpec] using hi)) := by
  simp only [binaryRunSpec, List.getElem_ofFn]

/-- When every entry of `ns` is at least $1$, `binaryRunSpec ns` is a valid run specification. -/
theorem isRunSpec_binaryRunSpec {ns : List ℕ} (hpos : ∀ n ∈ ns, 1 ≤ n) :
    IsRunSpec (binaryRunSpec ns) := by
  rw [isRunSpec_iff]
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [binaryRunSpec_def, List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp; exact hpos ns[i.1] (List.getElem_mem i.2)
  · rw [List.isChain_iff_getElem]; intro i hi
    rw [getElem_binaryRunSpec, getElem_binaryRunSpec]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [Nat.add_mod, h]

/-- Binary word $W(n_1, \dots, n_r)$ whose alternating runs (starting with `true`) have lengths
given by `ns`. -/
def wordOfRunLengths (ns : List ℕ) : List Bool := wordOfRuns (binaryRunSpec ns)

/-- Unfolding characterization of `wordOfRunLengths`. -/
theorem wordOfRunLengths_def (ns : List ℕ) :
    wordOfRunLengths ns = wordOfRuns (binaryRunSpec ns) := rfl

/-- `wordOfRunLengths` on the empty list is the empty word. -/
@[simp, grind =]
theorem wordOfRunLengths_nil : wordOfRunLengths [] = [] := by
  rw [wordOfRunLengths_def, binaryRunSpec_def]; simp [wordOfRuns_nil]

/-- Length of `wordOfRunLengths ns` equals `ns.sum`. -/
@[simp, grind =]
theorem length_wordOfRunLengths (ns : List ℕ) : (wordOfRunLengths ns).length = ns.sum := by
  rw [wordOfRunLengths_def, length_wordOfRuns]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_map, getElem_binaryRunSpec]

/-- Number of runs of `wordOfRunLengths ns` when all entries are positive. -/
@[simp, grind =]
theorem length_runs_wordOfRunLengths {ns : List ℕ} (hpos : ∀ n ∈ ns, 1 ≤ n) :
    (runs (wordOfRunLengths ns)).length = ns.length := by
  rw [wordOfRunLengths_def, length_runs_wordOfRuns (isRunSpec_binaryRunSpec hpos),
    length_binaryRunSpec]

/-- Length of the `i`-th run of `wordOfRunLengths ns`. -/
theorem runLen_wordOfRunLengths {ns : List ℕ} (hpos : ∀ n ∈ ns, 1 ≤ n)
    (i : Fin (runs (wordOfRunLengths ns)).length) :
    runLen (wordOfRunLengths ns) i =
      ns[i.1]'(by rw [← length_runs_wordOfRunLengths hpos]; exact i.2) := by
  exact (runLen_wordOfRuns (isRunSpec_binaryRunSpec hpos) i).trans
    (by simp only [getElem_binaryRunSpec])

/-- Letter of the `i`-th run of `wordOfRunLengths ns`. -/
theorem runLetter_wordOfRunLengths {ns : List ℕ} (hpos : ∀ n ∈ ns, 1 ≤ n)
    (i : Fin (runs (wordOfRunLengths ns)).length) :
    runLetter (wordOfRunLengths ns) i = decide (i.1 % 2 = 0) := by
  exact (runLetter_wordOfRuns (isRunSpec_binaryRunSpec hpos) i).trans
    (by simp only [getElem_binaryRunSpec])

/-- Run-length list $[m, m - 2, \dots, m - 2(r - 1)]$ of $O_{m, r}$. -/
def oddRunLengths (m r : ℕ) : List ℕ := List.ofFn fun i : Fin r ↦ m - 2 * i.1

/-- Unfolding characterization of `oddRunLengths`. -/
theorem oddRunLengths_def (m r : ℕ) :
    oddRunLengths m r = List.ofFn fun i : Fin r ↦ m - 2 * i.1 := rfl

/-- Length of `oddRunLengths m r`. -/
@[simp, grind =] theorem length_oddRunLengths (m r : ℕ) : (oddRunLengths m r).length = r := by
  simp [oddRunLengths]

/-- Indexing into `oddRunLengths m r`. -/
theorem getElem_oddRunLengths (m r i : ℕ) (hi : i < (oddRunLengths m r).length) :
    (oddRunLengths m r)[i] = m - 2 * i := by
  simp only [oddRunLengths, List.getElem_ofFn]

/-- Consecutive decreasing odd-run binary word $O_{m, r} = W(m, m - 2, \dots, m - 2r + 2)$. -/
def oddRunWord (m r : ℕ) : List Bool := wordOfRunLengths (oddRunLengths m r)

/-- Unfolding characterization of `oddRunWord`. -/
theorem oddRunWord_def (m r : ℕ) : oddRunWord m r = wordOfRunLengths (oddRunLengths m r) := rfl

@[simp, grind =] theorem oddRunWord_zero (m : ℕ) : oddRunWord m 0 = [] := by
  rw [oddRunWord_def, oddRunLengths_def]; simp

theorem one_le_of_mem_oddRunLengths {m r : ℕ} (hm : 2 * r - 1 ≤ m) :
    ∀ n ∈ oddRunLengths m r, 1 ≤ n := by
  intro n hn; rw [oddRunLengths_def, List.mem_ofFn] at hn
  obtain ⟨i, rfl⟩ := hn; have := i.2; omega

/-- Exact length formula $|O_{m, r}| = r (m - r + 1)$ for $2r - 1 \le m$. -/
theorem length_oddRunWord {m r : ℕ} (hm : 2 * r - 1 ≤ m) :
    (oddRunWord m r).length = r * (m - r + 1) := by
  rw [oddRunWord_def, length_wordOfRunLengths, oddRunLengths_def]
  induction r with
  | zero => simp
  | succ r ih =>
    have hfn : (List.ofFn fun i : Fin (r + 1) ↦ m - 2 * i.1) =
        (List.ofFn fun i : Fin r ↦ m - 2 * i.1) ++ [m - 2 * r] := by
      refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
      by_cases hjr : j < r
      · rw [List.getElem_append_left (by simpa using hjr)]
        simp only [List.getElem_ofFn]
      · have hjeq : j = r := by simp at hj₁; omega
        subst hjeq
        rw [List.getElem_append_right (by simp)]
        simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_singleton]
    rw [hfn, List.sum_append, List.sum_singleton, ih (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, m = 2 * r + 1 + d := ⟨m - (2 * r + 1), by omega⟩
    rw [show 2 * r + 1 + d - r + 1 = r + 2 + d by omega,
      show 2 * r + 1 + d - 2 * r = 1 + d by omega,
      show 2 * r + 1 + d - (r + 1) + 1 = r + 1 + d by omega]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

/-! ### Uniform deletion-distance bound $g(O_{m, r}) \le 23$ and benchmark $O_{47, 24}$ -/

/-- Upper-triangular multiplicity table on `Fin r` witnessing $g(O_{m, r}) \le (r \bmod 8) + 16 \le
23$: the first $q = r \bmod 8$ runs carry $(n_i - 1) / 2$ loops each, and the remaining $8k$ runs
carry the intertwined length-$3$ red and blue path blocks of capacities $n_j$ and $8$. -/
def oddRunMultiplicity (m r : ℕ) (i j : Fin r) : ℕ :=
  let q := r % 8
  (if i.1 < q ∧ i = j then (m - 2 * i.1 - 1) / 2 else 0) +
  (if q ≤ i.1 ∧ (i.1 - q) % 8 = 0 ∧ j.1 = i.1 + 2 then 8 else 0) +
  (if q ≤ i.1 ∧ (i.1 - q) % 8 < 4 ∧ j.1 = i.1 + 4 then m - 2 * j.1 else 0) +
  (if q ≤ i.1 ∧ (i.1 - q) % 8 = 3 ∧ j.1 = i.1 + 6 then 8 else 0)

theorem oddRunMultiplicity_def (m r : ℕ) (i j : Fin r) :
    oddRunMultiplicity m r i j =
      let q := r % 8
      (if i.1 < q ∧ i = j then (m - 2 * i.1 - 1) / 2 else 0) +
      (if q ≤ i.1 ∧ (i.1 - q) % 8 = 0 ∧ j.1 = i.1 + 2 then 8 else 0) +
      (if q ≤ i.1 ∧ (i.1 - q) % 8 < 4 ∧ j.1 = i.1 + 4 then m - 2 * j.1 else 0) +
      (if q ≤ i.1 ∧ (i.1 - q) % 8 = 3 ∧ j.1 = i.1 + 6 then 8 else 0) := rfl

private theorem oddRunMultiplicity_same_parity {m r : ℕ} {i j : Fin r}
    (hpos : 0 < oddRunMultiplicity m r i j) : i.1 % 2 = j.1 % 2 := by
  rw [oddRunMultiplicity_def] at hpos; dsimp only at hpos
  split_ifs at hpos <;> omega

private theorem isNestFree_oddRunMultiplicity (m r : ℕ) :
    IsNestFree (multigraphOfWeight r (oddRunMultiplicity m r)) := by
  rw [isNestFree_multigraphOfWeight_iff]
  intro i₁ j₁ i₂ j₂ _ _ hμ₁ hμ₂ ⟨hlt_i, hlt_j⟩
  change i₁.1 < i₂.1 at hlt_i; change j₂.1 < j₁.1 at hlt_j
  rw [oddRunMultiplicity_def] at hμ₁ hμ₂; dsimp only at hμ₁ hμ₂
  split_ifs at hμ₁ <;> split_ifs at hμ₂ <;> omega

private theorem sum_fin_eq_single {r : ℕ} (f : Fin r → ℕ) (k : Fin r)
    (hz : ∀ x : Fin r, x ≠ k → f x = 0) : ∑ x : Fin r, f x = f k :=
  Finset.sum_eq_single k (fun x _ hxk ↦ hz x hxk) (fun hk ↦ (hk (Finset.mem_univ k)).elim)

private theorem sum_fin_add_shift {r : ℕ} (P : Prop) [Decidable P] (d : ℕ) (i : Fin r)
    (v : Fin r → ℕ) :
    (∑ j : Fin r, if i ≤ j then (if P ∧ j.1 = i.1 + d then v j else 0) else 0) =
      if h : P ∧ i.1 + d < r then v ⟨i.1 + d, h.2⟩ else 0 := by
  by_cases h : P ∧ i.1 + d < r
  · let k : Fin r := ⟨i.1 + d, h.2⟩
    rw [sum_fin_eq_single _ k]
    · have hik : i ≤ k := by change i.1 ≤ i.1 + d; omega
      simp [hik, h.1, h.2, k]
    · intro x hxk; have hne : x.1 ≠ i.1 + d := fun heq ↦ hxk (Fin.ext heq)
      split_ifs with hle hpx
      · exact absurd hpx.2 hne
      · rfl
      · rfl
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro x _; split_ifs with hle hp
      · exact absurd ⟨hp.1, hp.2 ▸ x.2⟩ h
      · rfl
      · rfl

private theorem sum_fin_sub_shift {r : ℕ} (P : Fin r → Prop) [DecidablePred P] (d : ℕ)
    (j : Fin r) (v : ℕ) :
    (∑ i : Fin r, if i ≤ j then (if P i ∧ j.1 = i.1 + d then v else 0) else 0) =
      if _h : d ≤ j.1 ∧ P ⟨j.1 - d, by omega⟩ then v else 0 := by
  by_cases h : d ≤ j.1 ∧ P ⟨j.1 - d, by omega⟩
  · let k : Fin r := ⟨j.1 - d, by omega⟩
    rw [sum_fin_eq_single _ k]
    · have hkj : k ≤ j := by change j.1 - d ≤ j.1; omega
      have hjd : j.1 = k.1 + d := by dsimp [k]; omega
      simp [hkj, hjd]
    · intro x hxk
      split_ifs with hxj hpx
      · exact absurd (Fin.ext (by dsimp [k]; omega)) hxk
      · rfl
      · rfl
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro x _; split_ifs with hxj hpx
      · have hx_val : x.1 = j.1 - d := by have := hpx.2; omega
        have hx_eq : x = ⟨j.1 - d, by omega⟩ := Fin.ext hx_val
        exact absurd ⟨by have := hpx.2; omega, hx_eq ▸ hpx.1⟩ h
      · rfl
      · rfl

private theorem degree_oddRunMultiplicity {m r : ℕ} (hodd : Odd m) (hm : 2 * r - 1 ≤ m)
    (i : Fin r) :
    (multigraphOfWeight r (oddRunMultiplicity m r)).degree i =
      if i.1 < r % 8 then m - 2 * i.1 - 1
      else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8
      else m - 2 * i.1 := by
  let q := r % 8
  have hdiv : q + 8 * (r / 8) = r := by omega
  have hR_eq : ∀ j : Fin r, (if i ≤ j then oddRunMultiplicity m r i j else 0) =
      (if i ≤ j then (if i.1 < q ∧ j.1 = i.1 + 0 then (m - 2 * i.1 - 1) / 2 else 0) else 0) +
      (if i ≤ j then (if (q ≤ i.1 ∧ (i.1 - q) % 8 = 0) ∧ j.1 = i.1 + 2 then 8 else 0) else 0) +
      (if i ≤ j then
        (if (q ≤ i.1 ∧ (i.1 - q) % 8 < 4) ∧ j.1 = i.1 + 4 then m - 2 * j.1 else 0) else 0) +
      (if i ≤ j then
        (if (q ≤ i.1 ∧ (i.1 - q) % 8 = 3) ∧ j.1 = i.1 + 6 then 8 else 0) else 0) := by
    intro j
    have hij_eq : i = j ↔ j.1 = i.1 + 0 := ⟨fun h ↦ by subst h; simp, fun h ↦ Fin.ext (by omega)⟩
    rw [oddRunMultiplicity_def]; dsimp only [q]; simp only [hij_eq, and_assoc]; split_ifs <;> omega
  have hL_eq : ∀ x : Fin r, (if x ≤ i then oddRunMultiplicity m r x i else 0) =
      (if x ≤ i then (if x.1 < q ∧ i.1 = x.1 + 0 then (m - 2 * x.1 - 1) / 2 else 0) else 0) +
      (if x ≤ i then (if (q ≤ x.1 ∧ (x.1 - q) % 8 = 0) ∧ i.1 = x.1 + 2 then 8 else 0) else 0) +
      (if x ≤ i then
        (if (q ≤ x.1 ∧ (x.1 - q) % 8 < 4) ∧ i.1 = x.1 + 4 then m - 2 * i.1 else 0) else 0) +
      (if x ≤ i then
        (if (q ≤ x.1 ∧ (x.1 - q) % 8 = 3) ∧ i.1 = x.1 + 6 then 8 else 0) else 0) := by
    intro x
    have hxi_eq : x = i ↔ i.1 = x.1 + 0 := ⟨fun h ↦ by subst h; simp, fun h ↦ Fin.ext (by omega)⟩
    rw [oddRunMultiplicity_def]; dsimp only [q]; simp only [hxi_eq, and_assoc]; split_ifs <;> omega
  have ht0 : (∑ x : Fin r, if x ≤ i then
      (if x.1 < q ∧ i.1 = x.1 + 0 then (m - 2 * x.1 - 1) / 2 else 0) else 0) =
      if i.1 < q then (m - 2 * i.1 - 1) / 2 else 0 := by
    by_cases hiq : i.1 < q
    · rw [sum_fin_eq_single _ i]; · simp [hiq]
      · intro x hxi; split_ifs with h1 h2; · exact absurd (Fin.ext (by omega)) hxi
        · rfl
        · rfl
    · rw [Finset.sum_eq_zero]; · simp [hiq]
      · intro x _; split_ifs with h1 h2; · exact absurd (by omega : i.1 < q) hiq
        · rfl
        · rfl
  rw [degree_multigraphOfWeight]
  simp_rw [hR_eq, hL_eq, Finset.sum_add_distrib]
  rw [sum_fin_add_shift (i.1 < q) 0 i _, sum_fin_add_shift (q ≤ i.1 ∧ (i.1 - q) % 8 = 0) 2 i _,
    sum_fin_add_shift (q ≤ i.1 ∧ (i.1 - q) % 8 < 4) 4 i _,
    sum_fin_add_shift (q ≤ i.1 ∧ (i.1 - q) % 8 = 3) 6 i _, ht0,
    sum_fin_sub_shift (fun x : Fin r ↦ q ≤ x.1 ∧ (x.1 - q) % 8 = 0) 2 i 8,
    sum_fin_sub_shift (fun x : Fin r ↦ q ≤ x.1 ∧ (x.1 - q) % 8 < 4) 4 i (m - 2 * i.1),
    sum_fin_sub_shift (fun x : Fin r ↦ q ≤ x.1 ∧ (x.1 - q) % 8 = 3) 6 i 8]
  have hi_lt := i.2
  by_cases hiq : i.1 < q
  · have ha : (if h : i.1 < q ∧ i.1 + 0 < r then (m - 2 * i.1 - 1) / 2 else 0) =
        (m - 2 * i.1 - 1) / 2 := by split_ifs <;> omega
    have hb : (if h : (q ≤ i.1 ∧ (i.1 - q) % 8 = 0) ∧ i.1 + 2 < r then 8 else 0) = 0 := by
      split_ifs <;> omega
    have hc : (if h : (q ≤ i.1 ∧ (i.1 - q) % 8 < 4) ∧ i.1 + 4 < r then
        m - 2 * (i.1 + 4) else 0) = 0 := by split_ifs <;> omega
    have hd : (if h : (q ≤ i.1 ∧ (i.1 - q) % 8 = 3) ∧ i.1 + 6 < r then 8 else 0) = 0 := by
      split_ifs <;> omega
    have he : (if h : 2 ≤ i.1 ∧ q ≤ i.1 - 2 ∧ (i.1 - 2 - q) % 8 = 0 then 8 else 0) = 0 := by
      split_ifs <;> omega
    have hf : (if h : 4 ≤ i.1 ∧ q ≤ i.1 - 4 ∧ (i.1 - 4 - q) % 8 < 4 then m - 2 * i.1 else 0) =
        0 := by split_ifs <;> omega
    have hg : (if h : 6 ≤ i.1 ∧ q ≤ i.1 - 6 ∧ (i.1 - 6 - q) % 8 = 3 then 8 else 0) = 0 := by
      split_ifs <;> omega
    have h0' : (if i.1 < q then (m - 2 * i.1 - 1) / 2 else 0) = (m - 2 * i.1 - 1) / 2 := by
      split_ifs; omega
    have hrhs : (if i.1 < r % 8 then m - 2 * i.1 - 1
        else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8 else m - 2 * i.1) =
        m - 2 * i.1 - 1 := by split_ifs <;> omega
    rw [ha, hb, hc, hd, h0', he, hf, hg, hrhs]
    obtain ⟨k, rfl⟩ := hodd; omega
  · have hiq_le : q ≤ i.1 := by omega
    let s := i.1 - q
    have hlt8 : s % 8 < 8 := Nat.mod_lt s (by decide)
    have h0 : (if h : i.1 < q ∧ i.1 + 0 < r then (m - 2 * i.1 - 1) / 2 else 0) = 0 := by
      split_ifs <;> omega
    have h0' : (if i.1 < q then (m - 2 * i.1 - 1) / 2 else 0) = 0 := by split_ifs; omega
    rw [h0, h0', Nat.zero_add, Nat.zero_add]
    have hmod_cases : s % 8 = 0 ∨ s % 8 = 1 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨
        s % 8 = 4 ∨ s % 8 = 5 ∨ s % 8 = 6 ∨ s % 8 = 7 := by omega
    rcases hmod_cases with hs | hs | hs | hs | hs | hs | hs | hs
    · have ha : (if h : (q ≤ i.1 ∧ s % 8 = 0) ∧ i.1 + 2 < r then 8 else 0) = 8 := by
        split_ifs <;> omega
      have hb : (if h : (q ≤ i.1 ∧ s % 8 < 4) ∧ i.1 + 4 < r then m - 2 * (i.1 + 4) else 0) =
          m - 2 * (i.1 + 4) := by split_ifs <;> omega
      have hc : (if h : (q ≤ i.1 ∧ s % 8 = 3) ∧ i.1 + 6 < r then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hd : (if h : 2 ≤ i.1 ∧ q ≤ i.1 - 2 ∧ (i.1 - 2 - q) % 8 = 0 then 8 else 0) = 0 := by
        split_ifs <;> omega
      have he : (if h : 4 ≤ i.1 ∧ q ≤ i.1 - 4 ∧ (i.1 - 4 - q) % 8 < 4 then m - 2 * i.1 else 0) =
          0 := by split_ifs <;> omega
      have hf : (if h : 6 ≤ i.1 ∧ q ≤ i.1 - 6 ∧ (i.1 - 6 - q) % 8 = 3 then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hrhs : (if i.1 < r % 8 then m - 2 * i.1 - 1
          else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8 else m - 2 * i.1) =
          m - 2 * i.1 := by split_ifs <;> omega
      dsimp only [s] at ha hb hc; rw [ha, hb, hc, hd, he, hf, hrhs]; omega
    · have ha : (if h : (q ≤ i.1 ∧ s % 8 = 0) ∧ i.1 + 2 < r then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hb : (if h : (q ≤ i.1 ∧ s % 8 < 4) ∧ i.1 + 4 < r then m - 2 * (i.1 + 4) else 0) =
          m - 2 * (i.1 + 4) := by split_ifs <;> omega
      have hc : (if h : (q ≤ i.1 ∧ s % 8 = 3) ∧ i.1 + 6 < r then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hd : (if h : 2 ≤ i.1 ∧ q ≤ i.1 - 2 ∧ (i.1 - 2 - q) % 8 = 0 then 8 else 0) = 0 := by
        split_ifs <;> omega
      have he : (if h : 4 ≤ i.1 ∧ q ≤ i.1 - 4 ∧ (i.1 - 4 - q) % 8 < 4 then m - 2 * i.1 else 0) =
          0 := by split_ifs <;> omega
      dsimp only [s] at ha hb hc; rw [ha, hb, hc, hd, he]
      by_cases hs6 : 6 ≤ s
      · have hf : (if h : 6 ≤ i.1 ∧ q ≤ i.1 - 6 ∧ (i.1 - 6 - q) % 8 = 3 then 8 else 0) = 8 := by
          split_ifs <;> omega
        have hrhs : (if i.1 < r % 8 then m - 2 * i.1 - 1
            else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8 else m - 2 * i.1) =
            m - 2 * i.1 := by split_ifs <;> omega
        rw [hf, hrhs]; omega
      · have hf : (if h : 6 ≤ i.1 ∧ q ≤ i.1 - 6 ∧ (i.1 - 6 - q) % 8 = 3 then 8 else 0) = 0 := by
          split_ifs <;> omega
        have hrhs : (if i.1 < r % 8 then m - 2 * i.1 - 1
            else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8 else m - 2 * i.1) =
            m - 2 * i.1 - 8 := by split_ifs <;> omega
        rw [hf, hrhs]; omega
    · have ha : (if h : (q ≤ i.1 ∧ s % 8 = 0) ∧ i.1 + 2 < r then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hb : (if h : (q ≤ i.1 ∧ s % 8 < 4) ∧ i.1 + 4 < r then m - 2 * (i.1 + 4) else 0) =
          m - 2 * (i.1 + 4) := by split_ifs <;> omega
      have hc : (if h : (q ≤ i.1 ∧ s % 8 = 3) ∧ i.1 + 6 < r then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hd : (if h : 2 ≤ i.1 ∧ q ≤ i.1 - 2 ∧ (i.1 - 2 - q) % 8 = 0 then 8 else 0) = 8 := by
        split_ifs <;> omega
      have he : (if h : 4 ≤ i.1 ∧ q ≤ i.1 - 4 ∧ (i.1 - 4 - q) % 8 < 4 then m - 2 * i.1 else 0) =
          0 := by split_ifs <;> omega
      have hf : (if h : 6 ≤ i.1 ∧ q ≤ i.1 - 6 ∧ (i.1 - 6 - q) % 8 = 3 then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hrhs : (if i.1 < r % 8 then m - 2 * i.1 - 1
          else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8 else m - 2 * i.1) =
          m - 2 * i.1 := by split_ifs <;> omega
      dsimp only [s] at ha hb hc; rw [ha, hb, hc, hd, he, hf, hrhs]; omega
    · have ha : (if h : (q ≤ i.1 ∧ s % 8 = 0) ∧ i.1 + 2 < r then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hb : (if h : (q ≤ i.1 ∧ s % 8 < 4) ∧ i.1 + 4 < r then m - 2 * (i.1 + 4) else 0) =
          m - 2 * (i.1 + 4) := by split_ifs <;> omega
      have hd : (if h : 2 ≤ i.1 ∧ q ≤ i.1 - 2 ∧ (i.1 - 2 - q) % 8 = 0 then 8 else 0) = 0 := by
        split_ifs <;> omega
      have he : (if h : 4 ≤ i.1 ∧ q ≤ i.1 - 4 ∧ (i.1 - 4 - q) % 8 < 4 then m - 2 * i.1 else 0) =
          0 := by split_ifs <;> omega
      have hf : (if h : 6 ≤ i.1 ∧ q ≤ i.1 - 6 ∧ (i.1 - 6 - q) % 8 = 3 then 8 else 0) = 0 := by
        split_ifs <;> omega
      dsimp only [s] at ha hb; rw [ha, hb, hd, he, hf]
      by_cases hi6 : i.1 + 6 < r
      · have hc : (if h : (q ≤ i.1 ∧ (i.1 - q) % 8 = 3) ∧ i.1 + 6 < r then 8 else 0) = 8 := by
          split_ifs <;> omega
        have hrhs : (if i.1 < r % 8 then m - 2 * i.1 - 1
            else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8 else m - 2 * i.1) =
            m - 2 * i.1 := by split_ifs <;> omega
        rw [hc, hrhs]; omega
      · have hc : (if h : (q ≤ i.1 ∧ (i.1 - q) % 8 = 3) ∧ i.1 + 6 < r then 8 else 0) = 0 := by
          split_ifs <;> omega
        have hrhs : (if i.1 < r % 8 then m - 2 * i.1 - 1
            else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8 else m - 2 * i.1) =
            m - 2 * i.1 - 8 := by split_ifs <;> omega
        rw [hc, hrhs]; omega
    all_goals
      have ha : (if h : (q ≤ i.1 ∧ s % 8 = 0) ∧ i.1 + 2 < r then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hb : (if h : (q ≤ i.1 ∧ s % 8 < 4) ∧ i.1 + 4 < r then m - 2 * (i.1 + 4) else 0) =
          0 := by split_ifs <;> omega
      have hc : (if h : (q ≤ i.1 ∧ s % 8 = 3) ∧ i.1 + 6 < r then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hd : (if h : 2 ≤ i.1 ∧ q ≤ i.1 - 2 ∧ (i.1 - 2 - q) % 8 = 0 then 8 else 0) = 0 := by
        split_ifs <;> omega
      have he : (if h : 4 ≤ i.1 ∧ q ≤ i.1 - 4 ∧ (i.1 - 4 - q) % 8 < 4 then m - 2 * i.1 else 0) =
          m - 2 * i.1 := by split_ifs <;> omega
      have hf : (if h : 6 ≤ i.1 ∧ q ≤ i.1 - 6 ∧ (i.1 - 6 - q) % 8 = 3 then 8 else 0) = 0 := by
        split_ifs <;> omega
      have hrhs : (if i.1 < r % 8 then m - 2 * i.1 - 1
          else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8 else m - 2 * i.1) =
          m - 2 * i.1 := by split_ifs <;> omega
      dsimp only [s] at ha hb hc; rw [ha, hb, hc, hd, he, hf, hrhs]; omega

/-- Exact parameterized deletion-distance bound $g(O_{m, r}) \le (r \bmod 8) + 16$ (and $\le r$ for
$r < 8$) for every odd $m \ge 2r - 1$. -/
theorem deletionDist_oddRunWord_le_mod_add_sixteen {m r : ℕ} (hodd : Odd m)
    (hm : 2 * r - 1 ≤ m) :
    shuffleDeletionDist (oddRunWord m r) ≤ (if r < 8 then r else r % 8 + 16) := by
  let us := binaryRunSpec (oddRunLengths m r)
  have hus : IsRunSpec us := isRunSpec_binaryRunSpec (one_le_of_mem_oddRunLengths hm)
  have hlen_us : us.length = r := by simp [us]
  let μ : Fin us.length → Fin us.length → ℕ := fun i j ↦
    oddRunMultiplicity m r (Fin.cast hlen_us i) (Fin.cast hlen_us j)
  have hG_deg : ∀ i : Fin us.length, (multigraphOfWeight us.length μ).degree i =
      (multigraphOfWeight r (oddRunMultiplicity m r)).degree (Fin.cast hlen_us i) := fun i ↦ by
    rw [degree_multigraphOfWeight, degree_multigraphOfWeight]
    congr 1
    · exact Fintype.sum_equiv (Fin.castOrderIso hlen_us).toEquiv _ _ fun j ↦ by simp [μ]
    · exact Fintype.sum_equiv (Fin.castOrderIso hlen_us).toEquiv _ _ fun j ↦ by simp [μ]
  have hLet : ∀ ⦃e i j⦄, (multigraphOfWeight us.length μ).IsLink e i j →
      (us[i.1]).1 = (us[j.1]).1 := by
    rintro ⟨a, b, k⟩ i j hlink
    obtain ⟨hab, hk, hsym⟩ := multigraphOfWeight_isLink.mp hlink
    have hpar := oddRunMultiplicity_same_parity (Nat.zero_lt_of_lt hk)
    change a.1 % 2 = b.1 % 2 at hpar
    rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [us, getElem_binaryRunSpec, decide_eq_decide]; omega
    · simp only [us, getElem_binaryRunSpec, decide_eq_decide]; omega
  have hCap : ∀ i : Fin us.length, (multigraphOfWeight us.length μ).degree i ≤ (us[i.1]).2 := by
    intro i; rw [hG_deg i, degree_oddRunMultiplicity hodd hm]
    have hi_lt : i.1 < r := hlen_us ▸ i.2
    simp only [us, getElem_binaryRunSpec, getElem_oddRunLengths]
    change (if i.1 < r % 8 then m - 2 * i.1 - 1
      else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then m - 2 * i.1 - 8 else m - 2 * i.1) ≤ m - 2 * i.1
    split_ifs <;> omega
  have hNF : IsNestFree (multigraphOfWeight us.length μ) := by
    rw [isNestFree_multigraphOfWeight_iff]
    intro i₁ j₁ i₂ j₂ h₁ h₂ hμ₁ hμ₂
    exact (isNestFree_multigraphOfWeight_iff r (oddRunMultiplicity m r)).mp
      (isNestFree_oddRunMultiplicity m r)
      (Fin.cast hlen_us i₁) (Fin.cast hlen_us j₁) (Fin.cast hlen_us i₂) (Fin.cast hlen_us j₂)
      h₁ h₂ hμ₁ hμ₂
  have hdel := (deletionDist_wordOfRuns_le_of_graph hus (multigraphOfWeight us.length μ)
    (finite_edgeSet_multigraphOfWeight _ _) hLet hCap hNF).2
  change shuffleDeletionDist (oddRunWord m r) ≤ _ at hdel
  have hsum_eq : (∑ i : Fin us.length, ((us[i.1]).2 - (multigraphOfWeight us.length μ).degree i)) =
      ∑ i : Fin r, ((m - 2 * i.1) - (multigraphOfWeight r (oddRunMultiplicity m r)).degree i) :=
    Fintype.sum_equiv (Fin.castOrderIso hlen_us).toEquiv _ _ fun i ↦ by
      rw [hG_deg i]; simp only [us, getElem_binaryRunSpec, getElem_oddRunLengths]; rfl
  rw [hsum_eq] at hdel
  refine hdel.trans ?_
  have hterm : ∀ i : Fin r,
      (m - 2 * i.1) - (multigraphOfWeight r (oddRunMultiplicity m r)).degree i =
        if i.1 < r % 8 then 1 else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then 8 else 0 := by
    intro i; rw [degree_oddRunMultiplicity hodd hm i]
    have hi_lt := i.2; have hdiv : r % 8 + 8 * (r / 8) = r := by omega
    split_ifs with h1 h2
    · omega
    · rcases h2 with h2a | h2b <;> omega
    · omega
  simp_rw [hterm]
  by_cases hr8 : r < 8
  · simp [hr8, Nat.mod_eq_of_lt hr8]
  · simp only [hr8, ↓reduceIte]
    have hdiv : r % 8 + 8 * (r / 8) = r := by omega
    let A : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.1 < r % 8
    let u₁ : Fin r := ⟨r % 8 + 1, by omega⟩
    let u₂ : Fin r := ⟨r - 5, by omega⟩
    calc
      (∑ i : Fin r, if i.1 < r % 8 then 1
          else if i.1 = r % 8 + 1 ∨ i.1 + 5 = r then 8 else 0)
        ≤ ∑ i : Fin r, ((if i ∈ A then 1 else 0) + (if i = u₁ then 8 else 0) +
            (if i = u₂ then 8 else 0)) := Finset.sum_le_sum fun i _ ↦ by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all [Fin.ext_iff, u₁, u₂]; omega
      _ = A.card + 8 + 8 := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp [A]
      _ = r % 8 + 16 := by
          have hA : A.card = r % 8 := by
            symm; rw [← Fintype.card_fin (r % 8), ← Finset.card_univ]
            refine Finset.card_bij (fun k _ ↦ (⟨k.1, by omega⟩ : Fin r))
              (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; exact this))
              (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          rw [hA]

/-- **Uniform Deletion-Distance Bound for $O_{m, r}$**: $g(O_{m, r}) \le 23$ for every odd
$m \ge 2r - 1$. -/
theorem deletionDist_oddRunWord_le {m r : ℕ} (hodd : Odd m) (hm : 2 * r - 1 ≤ m) :
    shuffleDeletionDist (oddRunWord m r) ≤ 23 := by
  have h := deletionDist_oddRunWord_le_mod_add_sixteen hodd hm
  have hmod : r % 8 < 8 := Nat.mod_lt r (by decide)
  split_ifs at h <;> omega

theorem two_mul_maxTwinLen_oddRunWord_ge {m r : ℕ} (hodd : Odd m) (hm : 2 * r - 1 ≤ m) :
    (oddRunWord m r).length - 23 ≤ 2 * maxTwinLen (oddRunWord m r) := by
  have h := deletionDist_oddRunWord_le hodd hm; rw [shuffleDeletionDist_def] at h; omega

/-- Concrete benchmark $O_{47, 24}$: $|O_{47, 24}| = 576 = 24^2$ and $g(O_{47, 24}) \le 16$. -/
theorem deletionDist_oddRunWord_fortySeven_twentyFour_le :
    (oddRunWord 47 24).length = 576 ∧ shuffleDeletionDist (oddRunWord 47 24) ≤ 16 := by
  refine ⟨by rw [length_oddRunWord (by omega)], ?_⟩
  have h := deletionDist_oddRunWord_le_mod_add_sixteen (m := 47) (r := 24) ⟨23, by omega⟩ (by omega)
  simpa using h

/-! ### Non-shuffle-square criterion for odd initial run and decreasing tail -/

private theorem gt_of_tail_isChain_gt {ns : List ℕ} (hdec : ns.tail.IsChain (· > ·))
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hj : j < ns.length) : ns[j] < ns[i] := by
  cases ns with
  | nil => simp at hj
  | cons n₀ tail =>
    simp only [List.tail_cons] at hdec
    have hpw := List.isChain_iff_pairwise.mp hdec
    rw [List.pairwise_iff_getElem] at hpw
    have hi' : i - 1 < tail.length := by simp at hj; omega
    have hj' : j - 1 < tail.length := by simp at hj; omega
    have hstep := hpw (i - 1) (j - 1) hi' hj' (by omega)
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
    exact hstep

/-- **Odd-Head Decreasing-Tail Non-Shuffle-Square Criterion**: if `ns` is nonempty with positive
entries, odd initial run length $n_1$, and strictly decreasing tail $n_2 > n_3 > \cdots > n_r$,
then $W(n_1, \dots, n_r)$ is not a shuffle square. -/
theorem not_isShuffleSquare_wordOfRunLengths_of_odd_head_decreasing {ns : List ℕ}
    (hne : ns ≠ []) (hpos : ∀ n ∈ ns, 1 ≤ n) (hodd : Odd (ns.head hne))
    (hdec : ns.tail.IsChain (· > ·)) :
    ¬ IsShuffleSquare (wordOfRunLengths ns) := by
  intro hss
  let us := binaryRunSpec ns
  have hus : IsRunSpec us := isRunSpec_binaryRunSpec hpos
  obtain ⟨μ, hLet, hDeg, hNF⟩ :=
    (isShuffleSquare_wordOfRuns_iff_exists_multigraphOfWeight hus).mp hss
  let r := ns.length
  have hr_pos : 0 < r := List.length_pos_iff_ne_nil.mpr hne
  have hus_len : us.length = r := length_binaryRunSpec ns
  let ν : Fin r → Fin r → ℕ := fun i j ↦ μ (Fin.cast hus_len.symm i) (Fin.cast hus_len.symm j)
  have hν_par : ∀ i j : Fin r, i ≤ j → 0 < ν i j → i.1 % 2 = j.1 % 2 := fun i j hij hν_pos ↦ by
    have h1 := hLet (Fin.cast hus_len.symm i) (Fin.cast hus_len.symm j) hij hν_pos
    simp only [us, getElem_binaryRunSpec, Fin.val_cast, decide_eq_decide] at h1
    rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> omega
  have hν_nf : ∀ i₁ j₁ i₂ j₂ : Fin r, i₁ ≤ j₁ → i₂ ≤ j₂ → 0 < ν i₁ j₁ → 0 < ν i₂ j₂ →
      ¬ (i₁ < i₂ ∧ j₂ < j₁) := fun i₁ j₁ i₂ j₂ h₁ h₂ hp₁ hp₂ ↦
    (isNestFree_multigraphOfWeight_iff us.length μ).mp hNF
      (Fin.cast hus_len.symm i₁) (Fin.cast hus_len.symm j₁)
      (Fin.cast hus_len.symm i₂) (Fin.cast hus_len.symm j₂) h₁ h₂ hp₁ hp₂
  let R : Fin r → ℕ := fun i ↦ ∑ j : Fin r, if i ≤ j then ν i j else 0
  let L : Fin r → ℕ := fun i ↦ ∑ k : Fin r, if k ≤ i then ν k i else 0
  have hRL_eq : ∀ i : Fin r, R i + L i = ns[i.1] := fun i ↦ by
    have hd := hDeg (Fin.cast hus_len.symm i)
    rw [degree_multigraphOfWeight] at hd
    have hR : R i = ∑ j : Fin us.length,
        if Fin.cast hus_len.symm i ≤ j then μ (Fin.cast hus_len.symm i) j else 0 :=
      Fintype.sum_equiv (Fin.castOrderIso hus_len.symm).toEquiv _ _ fun j ↦ by simp [ν]
    have hL : L i = ∑ j : Fin us.length,
        if j ≤ Fin.cast hus_len.symm i then μ j (Fin.cast hus_len.symm i) else 0 :=
      Fintype.sum_equiv (Fin.castOrderIso hus_len.symm).toEquiv _ _ fun j ↦ by simp [ν]
    rw [hR, hL, hd]
    simp only [us, getElem_binaryRunSpec, Fin.val_cast]
  let u₀ : Fin r := ⟨0, hr_pos⟩
  obtain ⟨v₀, hv₀_gt, hv₀_pos⟩ : ∃ v : Fin r, u₀ < v ∧ 0 < ν u₀ v := by
    by_contra hall0; push Not at hall0
    have hR0 : R u₀ = ν u₀ u₀ := sum_fin_eq_single _ u₀ fun j hj ↦ by
      have hlt : u₀ < j := lt_of_le_of_ne (show u₀ ≤ j from Nat.zero_le j.1) hj.symm
      simp [hlt.le, Nat.eq_zero_of_le_zero (hall0 j hlt)]
    have hL0 : L u₀ = ν u₀ u₀ := sum_fin_eq_single _ u₀ fun k hk ↦ by
      have hnot : ¬ k ≤ u₀ := fun hle ↦ hk (le_antisymm hle (Nat.zero_le k.1))
      simp [hnot]
    have h0_eq : ns[0] = 2 * ν u₀ u₀ := by
      have hRL0 : R u₀ + L u₀ = ns[0] := hRL_eq u₀
      rw [hR0, hL0] at hRL0
      omega
    rw [List.head_eq_getElem_zero hne, h0_eq] at hodd
    obtain ⟨m, hm⟩ := hodd; omega
  have hv₀_par : 0 = v₀.1 % 2 := hν_par u₀ v₀ hv₀_gt.le hv₀_pos
  have hv₀_ge2 : 2 ≤ v₀.1 := by change 0 < v₀.1 at hv₀_gt; omega
  let u₁ : Fin r := ⟨1, by have := v₀.2; omega⟩
  have hL1 : L u₁ = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk
    · by_contra hpos_k; have hpos' : 0 < ν k u₁ := Nat.pos_of_ne_zero hpos_k
      change k.1 ≤ 1 at hk
      rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
      · have hpar := hν_par k u₁ hk hpos'
        have hu1 : u₁.1 = 1 := rfl
        omega
      · have hkeq : k = u₁ := Fin.ext hk1
        rw [hkeq] at hpos'
        exact hν_nf u₀ v₀ u₁ u₁ hv₀_gt.le le_rfl hv₀_pos hpos'
          ⟨by change 0 < 1; omega, by change 1 < v₀.1; omega⟩
    · rfl
  let S : Finset (Fin r) := Finset.univ.filter fun x : Fin r ↦ L x = 0
  have hu₁_S : u₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hL1⟩
  let h : Fin r := S.max' ⟨u₁, hu₁_S⟩
  have hLh : L h = 0 := (Finset.mem_filter.mp (S.max'_mem ⟨u₁, hu₁_S⟩)).2
  have hh_ge1 : 1 ≤ h.1 := S.le_max' u₁ hu₁_S
  have hRh : R h = ns[h.1] := by have := hRL_eq h; omega
  have hν_hh : ν h h = 0 := by
    have hle : ν h h ≤ L h := by
      simpa using Finset.single_le_sum (f := fun k : Fin r ↦ if k ≤ h then ν k h else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
    omega
  obtain ⟨a, ha_gt, ha_pos⟩ : ∃ i : Fin r, h < i ∧ 0 < ν h i := by
    by_contra hall; push Not at hall
    have hR0 : R h = 0 := Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hhj
      · rcases eq_or_lt_of_le hhj with rfl | hlt
        · exact hν_hh
        · exact Nat.eq_zero_of_le_zero (hall j hlt)
      · rfl
    have hpos_h : 1 ≤ ns[h.1] := hpos ns[h.1] (List.getElem_mem h.2); omega
  obtain ⟨b, hb_gt, hba, hb_pos⟩ : ∃ b : Fin r, h < b ∧ b ≠ a ∧ 0 < ν h b := by
    by_contra huniq; push Not at huniq
    have hRa : R h = ν h a := by
      dsimp [R]; rw [sum_fin_eq_single (fun j ↦ if h ≤ j then ν h j else 0) a]
      · simp [ha_gt.le]
      · intro j hja; split_ifs with hhj
        · rcases eq_or_lt_of_le hhj with rfl | hlt
          · exact hν_hh
          · exact Nat.eq_zero_of_le_zero (huniq j hlt hja)
        · rfl
    have hν_le_La : ν h a ≤ L a := by
      have hle := Finset.single_le_sum (f := fun k : Fin r ↦ if k ≤ a then ν k a else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
      simpa [ha_gt.le] using hle
    have hLa_le : L a ≤ ns[a.1] := by have := hRL_eq a; omega
    have hgt_ns : ns[a.1] < ns[h.1] :=
      gt_of_tail_isChain_gt hdec hh_ge1 (show h.1 < a.1 from ha_gt) a.2
    omega
  obtain ⟨i, j, hhi, hij, hi_pos, hj_pos⟩ :
      ∃ i j : Fin r, h < i ∧ i < j ∧ 0 < ν h i ∧ 0 < ν h j := by
    rcases lt_or_gt_of_ne hba with hlt | hgt
    · exact ⟨b, a, hb_gt, hlt, hb_pos, ha_pos⟩
    · exact ⟨a, b, ha_gt, hgt, ha_pos, hb_pos⟩
  have hpar_hi : h.1 % 2 = i.1 % 2 := hν_par h i hhi.le hi_pos
  have hpar_hj : h.1 % 2 = j.1 % 2 := hν_par h j (hhi.trans hij).le hj_pos
  let m : Fin r := ⟨i.1 + 1, by have := j.2; change i.1 < j.1 at hij; omega⟩
  have hLm : L m = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with hxm
    · by_contra hx_nz; have hx_pos : 0 < ν x m := Nat.pos_of_ne_zero hx_nz
      have hpar_xm : x.1 % 2 = (i.1 + 1) % 2 := hν_par x m hxm hx_pos
      have hxh : x ≠ h := fun heq ↦ by subst heq; omega
      rcases lt_or_gt_of_ne hxh with hlt | hgt
      · exact hν_nf x m h i hxm hhi.le hx_pos hi_pos ⟨hlt, by change i.1 < i.1 + 1; omega⟩
      · exact hν_nf h j x m (hhi.trans hij).le hxm hj_pos hx_pos
          ⟨hgt, by change i.1 + 1 < j.1; omega⟩
    · rfl
  have hm_le_h : m ≤ h := S.le_max' m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hLm⟩)
  change i.1 + 1 ≤ h.1 at hm_le_h; change h.1 < i.1 at hhi; omega

/-- Every nonempty consecutive odd-run word $O_{m, r}$ ($r \ge 1$, odd $m \ge 2r - 1$) is not a
shuffle square. -/
theorem not_isShuffleSquare_oddRunWord {m r : ℕ} (hr : 1 ≤ r) (hodd : Odd m)
    (hm : 2 * r - 1 ≤ m) :
    ¬ IsShuffleSquare (oddRunWord m r) := by
  rw [oddRunWord_def]
  have hne : oddRunLengths m r ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_oddRunLengths]; omega)
  refine not_isShuffleSquare_wordOfRunLengths_of_odd_head_decreasing hne
    (one_le_of_mem_oddRunLengths hm) ?_ ?_
  · rw [List.head_eq_getElem_zero hne, getElem_oddRunLengths]; simpa using hodd
  · rw [List.isChain_iff_getElem]; intro i hi
    have htail_len : (oddRunLengths m r).tail.length = r - 1 := by simp
    have hg1 := List.getElem_tail (l := oddRunLengths m r) (i := i) (by omega)
    have hg2 := List.getElem_tail (l := oddRunLengths m r) (i := i + 1) hi
    rw [hg1, hg2, getElem_oddRunLengths, getElem_oddRunLengths]; omega

theorem not_isShuffleSquare_eightRunDecreasingExample :
    IsEvenWord (wordOfRunLengths [1, 9, 7, 5, 4, 3, 2, 1]) ∧
      ¬ IsShuffleSquare (wordOfRunLengths [1, 9, 7, 5, 4, 3, 2, 1]) :=
  ⟨by rw [isEvenWord_bool_iff, wordOfRunLengths_def, wordOfRuns_def, binaryRunSpec_def]; decide,
   not_isShuffleSquare_wordOfRunLengths_of_odd_head_decreasing (by decide) (by decide)
     ⟨0, rfl⟩ (by decide)⟩

theorem not_isShuffleSquare_fiveRunDecreasingExample :
    IsEvenWord (wordOfRunLengths [11, 8, 6, 4, 3]) ∧
      ¬ IsShuffleSquare (wordOfRunLengths [11, 8, 6, 4, 3]) :=
  ⟨by rw [isEvenWord_bool_iff, wordOfRunLengths_def, wordOfRuns_def, binaryRunSpec_def]; decide,
   not_isShuffleSquare_wordOfRunLengths_of_odd_head_decreasing (by decide) (by decide)
     ⟨5, rfl⟩ (by decide)⟩

/-! ### Deletion-distance lower bound $g(W(n_1, \dots, n_r)) \ge \min\{r, \delta\}$ -/

private theorem le_of_isChain_gt {ns : List ℕ} (hdec : ns.IsChain (· > ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < ns.length) : ns[j] ≤ ns[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hdec) i j
      (lt_trans hlt hj) hj hlt).le

/-- **Decreasing Odd-Run Deletion-Distance Lower Bound**: if $n_1 > n_2 > \cdots > n_r$ are odd
integers with consecutive gaps $n_i - n_{i+1} \ge \delta$, then
$g(W(n_1, \dots, n_r)) \ge \min\{r, \delta\}$. -/
theorem min_length_le_deletionDist_wordOfRunLengths {ns : List ℕ} {δ : ℕ}
    (hodd : ∀ n ∈ ns, Odd n) (hdec : ns.IsChain (· > ·))
    (hgap : ∀ i (hi : i + 1 < ns.length), δ + ns[i + 1] ≤ ns[i]) :
    min ns.length δ ≤ shuffleDeletionDist (wordOfRunLengths ns) := by
  classical
  have hpos : ∀ n ∈ ns, 1 ≤ n := fun n hn ↦ by obtain ⟨k, rfl⟩ := hodd n hn; omega
  let w := wordOfRunLengths ns
  let r := ns.length
  have hrl : (runs w).length = r := length_runs_wordOfRunLengths hpos
  obtain ⟨I, J, _, hG₀, _, hdef⟩ := exists_isTwinsRunGraph_deletionDist_eq w
  obtain ⟨hM, hdeg_eq⟩ := hG₀.multigraphOfWeight_edgeMultiplicity
  obtain ⟨_, hG₀_let, hG₀_deg, _⟩ := (isTwinsRunGraph_def _ _).mp hG₀
  obtain ⟨_, hM_let, _, hM_nf⟩ := (isTwinsRunGraph_def _ _).mp hM
  let μ := edgeMultiplicity (twinsRunGraph w I J)
  let ν : Fin r → Fin r → ℕ := fun i j ↦ μ (Fin.cast hrl.symm i) (Fin.cast hrl.symm j)
  have hν_par : ∀ i j : Fin r, i ≤ j → 0 < ν i j → i.1 % 2 = j.1 % 2 := fun i j hij hν ↦ by
    have hlink : (multigraphOfWeight (runs w).length μ).IsLink
        (Fin.cast hrl.symm i, Fin.cast hrl.symm j, 0)
        (Fin.cast hrl.symm i) (Fin.cast hrl.symm j) :=
      multigraphOfWeight_isLink.mpr ⟨hij, hν, rfl⟩
    have hlet := hM_let hlink
    rw [runLetter_wordOfRunLengths hpos, runLetter_wordOfRunLengths hpos] at hlet
    simp only [Fin.val_cast, decide_eq_decide] at hlet
    rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> omega
  have hν_nf : ∀ i₁ j₁ i₂ j₂ : Fin r, i₁ ≤ j₁ → i₂ ≤ j₂ → 0 < ν i₁ j₁ → 0 < ν i₂ j₂ →
      ¬ (i₁ < i₂ ∧ j₂ < j₁) := fun i₁ j₁ i₂ j₂ h₁ h₂ hp₁ hp₂ ↦
    (isNestFree_multigraphOfWeight_iff (runs w).length μ).mp hM_nf
      (Fin.cast hrl.symm i₁) (Fin.cast hrl.symm j₁)
      (Fin.cast hrl.symm i₂) (Fin.cast hrl.symm j₂) h₁ h₂ hp₁ hp₂
  let R : Fin r → ℕ := fun i ↦ ∑ j : Fin r, if i ≤ j then ν i j else 0
  let L : Fin r → ℕ := fun i ↦ ∑ k : Fin r, if k ≤ i then ν k i else 0
  have hRL_deg : ∀ i : Fin r,
      R i + L i = (twinsRunGraph w I J).degree (Fin.cast hrl.symm i) := fun i ↦ by
    rw [← hdeg_eq (Fin.cast hrl.symm i), degree_multigraphOfWeight]
    have hR : R i = ∑ j : Fin (runs w).length,
        if Fin.cast hrl.symm i ≤ j then μ (Fin.cast hrl.symm i) j else 0 :=
      Fintype.sum_equiv (Fin.castOrderIso hrl.symm).toEquiv _ _ fun j ↦ by simp [ν]
    have hL : L i = ∑ j : Fin (runs w).length,
        if j ≤ Fin.cast hrl.symm i then μ j (Fin.cast hrl.symm i) else 0 :=
      Fintype.sum_equiv (Fin.castOrderIso hrl.symm).toEquiv _ _ fun j ↦ by simp [ν]
    rw [hR, hL]
  have hRL_le : ∀ i : Fin r, R i + L i ≤ ns[i.1] := fun i ↦ by
    have hc := hG₀_deg (Fin.cast hrl.symm i)
    rw [← hRL_deg i, runLen_wordOfRunLengths hpos] at hc
    exact hc
  have hdel_eq : shuffleDeletionDist w = ∑ i : Fin r, (ns[i.1] - (R i + L i)) := by
    rw [← hdef]
    refine Fintype.sum_equiv (Fin.castOrderIso hrl).toEquiv _ _ fun u ↦ ?_
    have hi : Fin.cast hrl.symm (Fin.cast hrl u) = u := by ext; rfl
    have hd := hRL_deg (Fin.cast hrl u)
    rw [hi] at hd
    rw [runLen_wordOfRunLengths hpos u, ← hd]
    rfl
  let S : Finset (Fin r) :=
    Finset.univ.filter fun x : Fin r ↦ L x = 0 ∧ ∃ p q : Fin r, p < x ∧ x < q ∧ 0 < ν p q
  by_cases hS : S.Nonempty
  · let h : Fin r := S.max' hS
    have hh_mem : h ∈ S := S.max'_mem hS
    obtain ⟨hLh, p₀, q₀, hp₀, hq₀, hν₀⟩ := (Finset.mem_filter.mp hh_mem).2
    have hh_lt : h.1 + 1 < r := by have := q₀.2; change h.1 < q₀.1 at hq₀; omega
    have hν_hh : ν h h = 0 := by
      have hle : ν h h ≤ L h := by
        simpa using Finset.single_le_sum (f := fun k : Fin r ↦ if k ≤ h then ν k h else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
      omega
    have huniq : ∀ i j : Fin r, h < i → i < j → 0 < ν h i → 0 < ν h j → False := by
      intro i j hhi hij hi_pos hj_pos
      have hpar_hi : h.1 % 2 = i.1 % 2 := hν_par h i hhi.le hi_pos
      have hpar_hj : h.1 % 2 = j.1 % 2 := hν_par h j (hhi.trans hij).le hj_pos
      let m : Fin r := ⟨i.1 + 1, by have := j.2; change i.1 < j.1 at hij; omega⟩
      have hLm : L m = 0 := Finset.sum_eq_zero fun x _ ↦ by
        split_ifs with hxm
        · by_contra hx_nz; have hx_pos : 0 < ν x m := Nat.pos_of_ne_zero hx_nz
          have hpar_xm : x.1 % 2 = (i.1 + 1) % 2 := hν_par x m hxm hx_pos
          have hxh : x ≠ h := fun heq ↦ by subst heq; omega
          rcases lt_or_gt_of_ne hxh with hlt | hgt
          · exact hν_nf x m h i hxm hhi.le hx_pos hi_pos ⟨hlt, by change i.1 < i.1 + 1; omega⟩
          · exact hν_nf h j x m (hhi.trans hij).le hxm hj_pos hx_pos
              ⟨hgt, by change i.1 + 1 < j.1; omega⟩
        · rfl
      have hmS : m ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, hLm, h, j, by change h.1 < i.1 + 1; change h.1 < i.1 at hhi; omega,
          by change i.1 + 1 < j.1; change i.1 < j.1 at hij; omega, hj_pos⟩
      have hm_le_h : m ≤ h := S.le_max' m hmS
      change i.1 + 1 ≤ h.1 at hm_le_h; change h.1 < i.1 at hhi; omega
    have hRh_le : R h ≤ ns[h.1 + 1] := by
      by_cases hex : ∃ a : Fin r, h < a ∧ 0 < ν h a
      · obtain ⟨a, ha_gt, ha_pos⟩ := hex
        have hRa : R h = ν h a := by
          dsimp [R]; rw [sum_fin_eq_single (fun j ↦ if h ≤ j then ν h j else 0) a]
          · simp [ha_gt.le]
          · intro j hja; split_ifs with hhj
            · rcases eq_or_lt_of_le hhj with rfl | hlt
              · exact hν_hh
              · by_contra hj_nz; have hj_pos := Nat.pos_of_ne_zero hj_nz
                rcases lt_or_gt_of_ne hja with h1 | h2
                · exact huniq j a hlt h1 hj_pos ha_pos
                · exact huniq a j ha_gt h2 ha_pos hj_pos
            · rfl
        have hν_le_La : ν h a ≤ L a := by
          simpa [ha_gt.le] using Finset.single_le_sum
            (f := fun k : Fin r ↦ if k ≤ a then ν k a else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
        have hLa_le : L a ≤ ns[a.1] := (Nat.le_add_left _ _).trans (hRL_le a)
        have ha_ns : ns[a.1] ≤ ns[h.1 + 1] :=
          le_of_isChain_gt hdec (by change h.1 < a.1 at ha_gt; omega) a.2
        omega
      · push Not at hex
        have hR0 : R h = 0 := Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with hhj
          · rcases eq_or_lt_of_le hhj with rfl | hlt
            · exact hν_hh
            · exact Nat.eq_zero_of_le_zero (hex j hlt)
          · rfl
        omega
    have hsingle : ns[h.1] - (R h + L h) ≤ shuffleDeletionDist w := by
      rw [hdel_eq]
      exact Finset.single_le_sum (f := fun i : Fin r ↦ ns[i.1] - (R i + L i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
    have hg := hgap h.1 hh_lt
    have hw_del : shuffleDeletionDist w = shuffleDeletionDist (wordOfRunLengths ns) := rfl
    rw [← hw_del]
    exact (min_le_right r δ).trans (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hall_loop : ∀ p q : Fin r, p < q → ν p q = 0 := by
      by_contra hnot; push Not at hnot
      let P : Finset (Fin r) := Finset.univ.filter fun p : Fin r ↦ ∃ q : Fin r, p < q ∧ 0 < ν p q
      obtain ⟨p₀, q₀, hpq₀, hν₀⟩ := hnot
      have hP_ne : P.Nonempty :=
        ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, q₀, hpq₀, Nat.pos_of_ne_zero hν₀⟩⟩
      let p : Fin r := P.min' hP_ne
      have hp_mem : p ∈ P := P.min'_mem hP_ne
      obtain ⟨q, hpq, hνpq⟩ := (Finset.mem_filter.mp hp_mem).2
      have hpar_pq : p.1 % 2 = q.1 % 2 := hν_par p q hpq.le hνpq
      let x : Fin r := ⟨p.1 + 1, by have := q.2; change p.1 < q.1 at hpq; omega⟩
      have hx_val : x.1 = p.1 + 1 := rfl
      have hLx : L x = 0 := Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with hkx
        · by_contra hk_nz; have hk_pos := Nat.pos_of_ne_zero hk_nz
          change k.1 ≤ p.1 + 1 at hkx
          rcases lt_trichotomy k.1 p.1 with hlt | heq | hgt
          · have hkP : k ∈ P := Finset.mem_filter.mpr
              ⟨Finset.mem_univ k, x, by change k.1 < p.1 + 1; omega, hk_pos⟩
            have hp_le_k : p ≤ k := P.min'_le k hkP
            change p.1 ≤ k.1 at hp_le_k; omega
          · have hpar_kx := hν_par k x hkx hk_pos
            change k.1 % 2 = (p.1 + 1) % 2 at hpar_kx; omega
          · have hkx_eq : k = x := Fin.ext (by omega)
            rw [hkx_eq] at hk_pos
            exact hν_nf p q x x hpq.le le_rfl hνpq hk_pos
              ⟨by change p.1 < p.1 + 1; omega,
                by change p.1 + 1 < q.1; change p.1 < q.1 at hpq; omega⟩
        · rfl
      have hxS : x ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hLx, p, q, by change p.1 < p.1 + 1; omega,
          by change p.1 + 1 < q.1; change p.1 < q.1 at hpq; omega, hνpq⟩
      rw [hS] at hxS; exact Finset.notMem_empty x hxS
    have hone_le : ∀ i : Fin r, 1 ≤ ns[i.1] - (R i + L i) := fun i ↦ by
      have hRi : R i = ν i i := by
        dsimp [R]; rw [sum_fin_eq_single (fun j ↦ if i ≤ j then ν i j else 0) i]
        · simp
        · intro j hji; split_ifs with hij
          · exact hall_loop i j (lt_of_le_of_ne hij hji.symm)
          · rfl
      have hLi : L i = ν i i := by
        dsimp [L]; rw [sum_fin_eq_single (fun k ↦ if k ≤ i then ν k i else 0) i]
        · simp
        · intro k hki; split_ifs with hki_le
          · exact hall_loop k i (lt_of_le_of_ne hki_le hki)
          · rfl
      have hle := hRL_le i
      obtain ⟨k, hk⟩ := hodd ns[i.1] (List.getElem_mem i.2)
      omega
    have hr_le : r ≤ shuffleDeletionDist w := by
      rw [hdel_eq]
      calc
        r = ∑ _ : Fin r, 1 := by simp [r]
        _ ≤ ∑ i : Fin r, (ns[i.1] - (R i + L i)) := Finset.sum_le_sum fun i _ ↦ hone_le i
    exact (min_le_left r δ).trans hr_le

/-- For $r \ge 2$ and odd $m \ge 2r - 1$, the consecutive odd-run word $O_{m, r}$ satisfies
$g(O_{m, r}) \ge 2$. -/
theorem two_le_deletionDist_oddRunWord {m r : ℕ} (hr : 2 ≤ r) (hodd : Odd m)
    (hm : 2 * r - 1 ≤ m) :
    2 ≤ shuffleDeletionDist (oddRunWord m r) := by
  rw [oddRunWord_def]
  have h := min_length_le_deletionDist_wordOfRunLengths (ns := oddRunLengths m r) (δ := 2)
    (fun n hn ↦ by
      rw [oddRunLengths_def, List.mem_ofFn] at hn
      obtain ⟨i, rfl⟩ := hn
      obtain ⟨k, rfl⟩ := hodd
      exact ⟨k - i.1, by have := i.2; omega⟩)
    (by
      rw [List.isChain_iff_getElem]; intro i hi
      rw [getElem_oddRunLengths, getElem_oddRunLengths]
      rw [length_oddRunLengths] at hi; omega)
    (fun i hi ↦ by
      rw [getElem_oddRunLengths, getElem_oddRunLengths]
      rw [length_oddRunLengths] at hi; omega)
  rw [length_oddRunLengths] at h
  exact (le_min hr le_rfl).trans h

end Papers.arxiv_2503_22043
