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
public import Papers.arxiv_2503_22043.WordsWithSeparatedOnes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate

/-!
# Four-Ones Shuffle Squares, Leading-One Rotations, and Short Zero-Runs

This module completes the formalization of Section 3.2 ("Words with separated ones") of
`Shuffle_Squares_final.tex` under standard Lean axioms, proving:
- the complete characterization of consecutive-ones and alternating-ones perfect twins in four-ones
  even binary words $W = \mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$,
  together with the sharp repaired equivalence for Corollary 1 (`\label{m=2,a_0=0}`), the original
  equivalence under $a_3 \ge 1$ or $a_4$ even, and compiling counterexamples on genuine carriers for
  the boundary case $a_3 = 0$ with $a_4$ odd;
- the four-ones benchmarks from Section 3.2: all four solution families and uniqueness for
  $W = \mathtt{10}^3\mathtt{10}^9\mathtt{10}^{11}\mathtt{10}^7$ (Example 9 `\label{4a}`) and
  simultaneous alternating-ones and consecutive-ones perfect twins in
  $W = \mathtt{10}^1\mathtt{10}^3\mathtt{10}^2\mathtt{10}^4$ (Example 10);
- the cyclic rotation theorem preserving leading $\mathtt{1}$ for positive $a_1, a_2, a_3, a_4$
  (Remark 3 `\label{Inter}`) and the $\mathtt{10}^{16}\mathtt{10}^9\mathtt{10}^4\mathtt{10}^5$
  benchmark (Example 11);
- Corollary 2 (`\label{1and2}`): every even binary word with all $\mathtt{1}$-runs of length $1$
  and all $\mathtt{0}$-runs of length at most $2$, except $\mathtt{1001}$, is a shuffle square.

## Main declarations

- `HasConsecutiveOnesTwins`, `hasConsecutiveOnesTwins_iff`,
  `hasAlternatingOnesTwins_one_zero_four_iff`: exact characterizations of consecutive-ones and
  alternating-ones perfect twins in
  $\mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$.
- `isShuffleSquare_one_zero_four_repaired_iff`,
  `isShuffleSquare_one_zero_four_iff_of_pos_or_even`, `cor_one_counterexample_one`,
  `cor_one_counterexample_two`, `consecutive_twins_strict_ineq_witness`: sharp repaired four-ones
  characterization, original equivalence when $a_3 \ge 1$ or $a_4$ is even, and boundary witnesses.
- `exampleFourASplit`, `example_fourA_solutions_exhaustive`, `example_dualType`: four-ones
  benchmarks.
- `exists_oneZeroRotation_isShuffleSquare`, `example_rotation16`: cyclic rotations preserving
  leading $\mathtt{1}$.
- `hasAlternatingOnesTwins_of_runs_one_two`, `isShuffleSquare_of_one_eq_one_zero_le_two`,
  `isShuffleSquare_iff_ne_abba_of_one_eq_one_zero_le_two`: shuffle squares among even binary words
  with $\mathtt{1}$-runs of length $1$ and $\mathtt{0}$-runs of length at most $2$.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 3.2, lines 980–993 (Corollary 1 `\label{m=2,a_0=0}` and Equation `\eqref{2cond}`):
    `HasConsecutiveOnesTwins`, `hasConsecutiveOnesTwins_iff`,
    `hasAlternatingOnesTwins_one_zero_four_iff`, `isShuffleSquare_one_zero_four_repaired_iff`,
    `isShuffleSquare_one_zero_four_iff_of_pos_or_even`, `cor_one_counterexample_one`,
    `cor_one_counterexample_two`, `consecutive_twins_strict_ineq_witness`.
  - Section 3.2, lines 997–1155 (Example 9 `\label{4a}`, Fig. 12, Example 10):
    `exampleFourASplit`, `example_fourA_twinWord`, `example_fourA_solutions_exhaustive`,
    `example_fourA_not_consecutive`, `example_dualType`.
  - Section 3.2, lines 1157–1204 (Remark 3 `\label{Inter}`, Fig. 13, Example 11):
    `exists_oneZeroRotation_isShuffleSquare`, `example_rotation16`.
  - Section 3.2, lines 1213–1237 (Corollary 2 `\label{1and2}`):
    `hasAlternatingOnesTwins_of_runs_one_two`, `isShuffleSquare_of_one_eq_one_zero_le_two`,
    `isShuffleSquare_iff_ne_abba_of_one_eq_one_zero_le_two`.

## Formalization notes

- In Section 3.2, Corollary 1 (`\label{m=2,a_0=0}`, lines 982–992 of `arXiv:2503.22043`), the
  statement that an even binary word
  $W = \mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$ with
  $a_1, a_3, a_4 \ge 0$ and $a_2 \ge 1$ is a shuffle square if and only if
  $a_3 + a_2 - a_1 \ge 0$ and $a_4 \ge a_3 - a_2 - a_1$ omits a boundary parity condition when
  $a_3 = 0$ and $a_4$ is odd:
  1. In line 992 of the proof, the strict inequality
     $\max(0, a_3 - a_2 - a_1) < \min(a_3 + a_2 - a_1, a_3, a_4)$ becomes equality $0 = 0$ when
     $a_3 = 0$, leaving $r_3 = 0$ as the unique integer in the interval; when $a_4$ is odd
     (equivalently $a_3 + a_2 - a_1$ is odd), no alternating-ones solution exists
     (`cor_one_counterexample_one` for $(a_1, a_2, a_3, a_4) = (1, 2, 0, 3)$, i.e.
     $W = \mathtt{1010011000}$, and `cor_one_counterexample_two` for $(0, 3, 0, 1)$, i.e.
     $W = \mathtt{11000110}$).
  2. In line 988 of the proof, perfect twins in which the first twin takes the first two
     $\mathtt{1}$'s and the second twin takes the last two $\mathtt{1}$'s exist if and only if
     $a_1 \le a_3$ and $a_2 + a_3 \le a_1 + a_4$ (`hasConsecutiveOnesTwins_iff`, allowing
     $(a_1 + a_4 - a_2 - a_3)/2$ loops at the final $\mathtt{0}$-run) rather than
     $a_2 + a_3 = a_1 + a_4$; when $a_3 = 0$ and $a_4$ is odd, this yields shuffle squares precisely
     when $a_1 = 0$ and $a_2 \le a_4$ (`consecutive_twins_strict_ineq_witness` for $(0, 1, 0, 3)$,
     $W = \mathtt{11011000}$).
  The sharp repaired equivalence for all $a_1, a_3, a_4 \ge 0$ and $a_2 \ge 1$ is proved in
  `isShuffleSquare_one_zero_four_repaired_iff`, and the original two-inequality equivalence holds
  whenever $a_3 \ge 1$ or $a_4$ is even (`isShuffleSquare_one_zero_four_iff_of_pos_or_even`).
-/

public section

open scoped Graph Sym2

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Consecutive-ones and alternating-ones twins in four-ones words -/

private theorem isPerfectTwins_symm' {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsPerfectTwins w I J) : IsPerfectTwins w J I := by
  rw [isPerfectTwins_iff_union_eq_univ, isTwins_iff] at h ⊢
  exact ⟨⟨h.1.1.symm, h.1.2.symm⟩, Finset.union_comm I J ▸ h.2⟩

/-- Perfect twins $(I, J)$ in
$W = \mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$
(`sepOnesWord ![0, a₁, a₂, a₃, a₄]`) assigning the first two $\mathtt{1}$'s to $I$ and the last two
$\mathtt{1}$'s to $J$. -/
def HasConsecutiveOnesTwins (a₁ a₂ a₃ a₄ : ℕ) : Prop :=
  let p : Fin 5 → ℕ := ![0, a₁, a₂, a₃, a₄]
  ∃ I J : Finset (Fin (sepOnesWord p).length),
    IsPerfectTwins (sepOnesWord p) I J ∧
      sepOnesOnePos p 0 ∈ I ∧ sepOnesOnePos p 1 ∈ I ∧
      sepOnesOnePos p 2 ∈ J ∧ sepOnesOnePos p 3 ∈ J

theorem hasConsecutiveOnesTwins_def (a₁ a₂ a₃ a₄ : ℕ) :
    HasConsecutiveOnesTwins a₁ a₂ a₃ a₄ ↔
      let p : Fin 5 → ℕ := ![0, a₁, a₂, a₃, a₄]
      ∃ I J : Finset (Fin (sepOnesWord p).length),
        IsPerfectTwins (sepOnesWord p) I J ∧
          sepOnesOnePos p 0 ∈ I ∧ sepOnesOnePos p 1 ∈ I ∧
          sepOnesOnePos p 2 ∈ J ∧ sepOnesOnePos p 3 ∈ J := by rfl

theorem HasConsecutiveOnesTwins.isShuffleSquare {a₁ a₂ a₃ a₄ : ℕ}
    (h : HasConsecutiveOnesTwins a₁ a₂ a₃ a₄) :
    IsShuffleSquare (sepOnesWord ![0, a₁, a₂, a₃, a₄]) := by
  rcases h with ⟨I, J, hperf, _⟩
  rw [isShuffleSquare_iff]
  exact ⟨I, J, hperf⟩

private theorem ofFn_four_bool_flatten_consec_I (r : Fin 5 → ℕ) :
    List.replicate (r 0) false ++
      (List.ofFn fun i : Fin 4 ↦
        (if (![true, true, false, false] : Fin 4 → Bool) i then [true] else []) ++
          List.replicate (r i.succ) false).flatten =
      sepOnesWord ![r 0, r 1, r 2 + r 3 + r 4] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  change List.replicate (r 0) false ++
      (([true] ++ List.replicate (r 1) false) ::
       ([true] ++ List.replicate (r 2) false) ::
       ([] ++ List.replicate (r 3) false) ::
       ([] ++ List.replicate (r 4) false) :: []).flatten =
    sepOnesWord ![r 0, r 1, r 2 + r 3 + r 4]
  rw [sepOnesWord_succ, sepOnesWord_succ, sepOnesWord_zero]
  simp only [Matrix.cons_val_zero, List.flatten_cons, List.flatten_nil, List.nil_append,
    List.append_nil, List.append_assoc, ← List.replicate_add, ← Nat.add_assoc]
  rfl

private theorem replicate_append_assoc {α : Type*} (m n : ℕ) (x : α) (rest : List α) :
    List.replicate m x ++ (List.replicate n x ++ rest) = List.replicate (m + n) x ++ rest := by
  rw [← List.append_assoc, List.replicate_add]

private theorem ofFn_four_bool_flatten_consec_J (l : Fin 5 → ℕ) :
    List.replicate (l 0) false ++
      (List.ofFn fun i : Fin 4 ↦
        (if (![true, true, false, false] : Fin 4 → Bool) i then [] else [true]) ++
          List.replicate (l i.succ) false).flatten =
      sepOnesWord ![l 0 + l 1 + l 2, l 3, l 4] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  change List.replicate (l 0) false ++
      (([] ++ List.replicate (l 1) false) ::
       ([] ++ List.replicate (l 2) false) ::
       ([true] ++ List.replicate (l 3) false) ::
       ([true] ++ List.replicate (l 4) false) :: []).flatten =
    sepOnesWord ![l 0 + l 1 + l 2, l 3, l 4]
  rw [sepOnesWord_succ, sepOnesWord_succ, sepOnesWord_zero]
  simp only [Matrix.cons_val_zero, List.flatten_cons, List.flatten_nil, List.nil_append,
    List.append_nil, List.append_assoc, replicate_append_assoc, ← Nat.add_assoc]
  rfl

private theorem ofFn_four_bool_flatten_outer_I (r : Fin 5 → ℕ) :
    List.replicate (r 0) false ++
      (List.ofFn fun i : Fin 4 ↦
        (if (![true, false, false, true] : Fin 4 → Bool) i then [true] else []) ++
          List.replicate (r i.succ) false).flatten =
      sepOnesWord ![r 0, r 1 + r 2 + r 3, r 4] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  change List.replicate (r 0) false ++
      (([true] ++ List.replicate (r 1) false) ::
       ([] ++ List.replicate (r 2) false) ::
       ([] ++ List.replicate (r 3) false) ::
       ([true] ++ List.replicate (r 4) false) :: []).flatten =
    sepOnesWord ![r 0, r 1 + r 2 + r 3, r 4]
  rw [sepOnesWord_succ, sepOnesWord_succ, sepOnesWord_zero]
  simp only [Matrix.cons_val_zero, List.flatten_cons, List.flatten_nil, List.nil_append,
    List.append_nil, List.append_assoc, replicate_append_assoc, ← Nat.add_assoc]
  rfl

private theorem ofFn_four_bool_flatten_outer_J (l : Fin 5 → ℕ) :
    List.replicate (l 0) false ++
      (List.ofFn fun i : Fin 4 ↦
        (if (![true, false, false, true] : Fin 4 → Bool) i then [] else [true]) ++
          List.replicate (l i.succ) false).flatten =
      sepOnesWord ![l 0 + l 1, l 2, l 3 + l 4] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  change List.replicate (l 0) false ++
      (([] ++ List.replicate (l 1) false) ::
       ([true] ++ List.replicate (l 2) false) ::
       ([true] ++ List.replicate (l 3) false) ::
       ([] ++ List.replicate (l 4) false) :: []).flatten =
    sepOnesWord ![l 0 + l 1, l 2, l 3 + l 4]
  rw [sepOnesWord_succ, sepOnesWord_succ, sepOnesWord_zero]
  simp only [Matrix.cons_val_zero, List.flatten_cons, List.flatten_nil, List.nil_append,
    List.append_nil, List.append_assoc, ← List.replicate_add, replicate_append_assoc]
  rfl

/-- Exact characterization of consecutive-ones perfect twins in
$\mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$: they exist if and only if
$a_1 + a_2 + a_3 + a_4$ is even, $a_1 \le a_3$, and $a_2 + a_3 \le a_1 + a_4$. -/
theorem hasConsecutiveOnesTwins_iff (a₁ a₂ a₃ a₄ : ℕ) :
    HasConsecutiveOnesTwins a₁ a₂ a₃ a₄ ↔
      Even (a₁ + a₂ + a₃ + a₄) ∧ a₁ ≤ a₃ ∧ a₂ + a₃ ≤ a₁ + a₄ := by
  let p : Fin 5 → ℕ := ![0, a₁, a₂, a₃, a₄]
  constructor
  · rintro ⟨I, J, hperf, hp0, hp1, hp2, hp3⟩
    rw [isPerfectTwins_iff_union_eq_univ, isTwins_iff] at hperf
    obtain ⟨⟨hdisj, hsub⟩, huniv⟩ := hperf
    have hones : ∀ i : Fin 4,
        if (![true, true, false, false] : Fin 4 → Bool) i then sepOnesOnePos p i ∈ I
        else sepOnesOnePos p i ∈ J := fun i ↦ by
      fin_cases i <;> simp_all [p]
    obtain ⟨r, l, hrl, hsI, hsJ⟩ :=
      sepOnesWord_extract_partition 4 p I J hdisj huniv ![true, true, false, false] hones
    rw [ofFn_four_bool_flatten_consec_I] at hsI
    rw [ofFn_four_bool_flatten_consec_J] at hsJ
    have hfun := sepOnesWord_inj (hsI.symm.trans (hsub.trans hsJ))
    have heq0 : r 0 = l 0 + l 1 + l 2 := congrFun hfun 0
    have heq1 : r 1 = l 3 := congrFun hfun 1
    have heq2 : r 2 + r 3 + r 4 = l 4 := congrFun hfun 2
    have hr0 := hrl 0; have hr1 := hrl 1; have hr2 := hrl 2
    have hr3 := hrl 3; have hr4 := hrl 4
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hr0 hr1 hr2 hr3 hr4
    exact ⟨⟨a₂ + a₃ + r 4, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨k, hk⟩, ha13, hsum⟩
    let r : Fin 5 → ℕ := ![0, a₁, a₂, a₃ - a₁, (a₁ + a₄ - a₂ - a₃) / 2]
    let l : Fin 5 → ℕ := fun i ↦ p i - r i
    have hrl : ∀ i : Fin 5, r i + l i = p i := fun i ↦ by
      fin_cases i <;> simp [p, r, l]; omega
    obtain ⟨I, J, hdisj, huniv, hones, hsI, hsJ⟩ :=
      sepOnesWord_exists_partition 4 p r l hrl ![true, true, false, false]
    rw [ofFn_four_bool_flatten_consec_I] at hsI
    rw [ofFn_four_bool_flatten_consec_J] at hsJ
    have hsub : subword (sepOnesWord p) I = subword (sepOnesWord p) J := by
      rw [hsI, hsJ]
      refine congrArg sepOnesWord (funext fun i ↦ ?_)
      fin_cases i <;> simp [p, r, l] <;> omega
    have hperf : IsPerfectTwins (sepOnesWord p) I J := by
      rw [isPerfectTwins_iff_union_eq_univ, isTwins_iff]
      exact ⟨⟨hdisj, hsub⟩, huniv⟩
    have ho0 := hones 0; have ho1 := hones 1; have ho2 := hones 2; have ho3 := hones 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ho0 ho1 ho2 ho3
    exact ⟨I, J, hperf, ho0, ho1, ho2, ho3⟩

/-- Alternating-ones characterization for
$W = \mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$ ($a_2 \ge 1$):
alternating-ones perfect twins exist if and only if $a_1 + a_2 + a_3 + a_4$ is even,
$a_1 \le a_2 + a_3$, $a_3 \le a_1 + a_2 + a_4$, and ($a_3 = 0 \to a_4$ is even). -/
theorem hasAlternatingOnesTwins_one_zero_four_iff {a₁ a₂ a₃ a₄ : ℕ} (ha₂ : 1 ≤ a₂) :
    HasAlternatingOnesTwins (m := 2) ![0, a₁, a₂, a₃, a₄] ↔
      Even (a₁ + a₂ + a₃ + a₄) ∧ a₁ ≤ a₂ + a₃ ∧ a₃ ≤ a₁ + a₂ + a₄ ∧
        (a₃ = 0 → Even a₄) := by
  rw [hasAlternatingOnesTwins_two_iff 0 a₁ a₂ a₃ a₄]
  simp only [zero_add]
  constructor
  · rintro ⟨⟨k, hk⟩, r₁, r₃, hr1_lo, hr1_hi, _, hr3_lo, hr3_hi, hr3_mod⟩
    simp only [max_le_iff, le_min_iff] at hr1_lo hr3_lo hr3_hi
    have hr1_eq : r₁ = a₁ := by omega
    subst hr1_eq
    refine ⟨⟨k, hk⟩, by omega, by omega, fun ha3 ↦ ?_⟩
    subst ha3
    exact ⟨r₃ / 2 + (a₄ - r₃) / 2, by omega⟩
  · rintro ⟨⟨k, hk⟩, hle1, hle2, hzero⟩
    refine ⟨⟨k, hk⟩, a₁, ?_⟩
    by_cases hpar : (a₃ - (a₁ + a₂)) % 2 = a₄ % 2
    · refine ⟨a₃ - (a₁ + a₂), ?_, le_rfl, ?_, ?_, ?_, ?_⟩
      · simp only [max_le_iff]; omega
      · omega
      · simp only [max_le_iff]; omega
      · simp only [le_min_iff]; omega
      · omega
    · have ha3_pos : 0 < a₃ := by
        by_contra h0
        have ha3z : a₃ = 0 := by omega
        obtain ⟨m₄, hm₄⟩ := hzero ha3z
        omega
      refine ⟨a₃ - (a₁ + a₂) + 1, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
      · simp only [max_le_iff]; omega
      · omega
      · simp only [max_le_iff]; omega
      · simp only [le_min_iff]; omega
      · omega

/-- **Sharp Four-Ones Shuffle Square Characterization**: for $a_1, a_3, a_4 \ge 0$ and $a_2 \ge 1$
with $a_1 + a_2 + a_3 + a_4$ even, the word
$W = \mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$ is a shuffle square if
and only if $a_1 \le a_2 + a_3$, $a_3 \le a_1 + a_2 + a_4$, and whenever $a_3 = 0$ and $a_4$ is
odd, $a_1 = 0$ and $a_2 \le a_4$. -/
theorem isShuffleSquare_one_zero_four_repaired_iff {a₁ a₂ a₃ a₄ : ℕ} (ha₂ : 1 ≤ a₂)
    (heven : Even (a₁ + a₂ + a₃ + a₄)) :
    IsShuffleSquare (sepOnesWord ![0, a₁, a₂, a₃, a₄]) ↔
      a₁ ≤ a₂ + a₃ ∧ a₃ ≤ a₁ + a₂ + a₄ ∧ (a₃ = 0 → Odd a₄ → a₁ = 0 ∧ a₂ ≤ a₄) := by
  let p : Fin 5 → ℕ := ![0, a₁, a₂, a₃, a₄]
  constructor
  · intro hss
    rw [isShuffleSquare_iff] at hss
    obtain ⟨I₀, J₀, hperf₀⟩ := hss
    have hex : ∃ I J : Finset (Fin (sepOnesWord p).length),
        IsPerfectTwins (sepOnesWord p) I J ∧ sepOnesOnePos p 0 ∈ I := by
      by_cases h0 : sepOnesOnePos p 0 ∈ I₀
      · exact ⟨I₀, J₀, hperf₀, h0⟩
      · have hperf₀' := hperf₀
        rw [isPerfectTwins_iff_union_eq_univ] at hperf₀'
        have hmem : sepOnesOnePos p 0 ∈ I₀ ∪ J₀ := hperf₀'.2 ▸ Finset.mem_univ _
        exact ⟨J₀, I₀, isPerfectTwins_symm' hperf₀, (Finset.mem_union.mp hmem).resolve_left h0⟩
    obtain ⟨I, J, hperf, hp0⟩ := hex
    have hperf' := hperf
    rw [isPerfectTwins_iff_union_eq_univ, isTwins_iff] at hperf'
    obtain ⟨⟨hdisj, hsub⟩, huniv⟩ := hperf'
    let c : Fin 4 → Bool := fun i ↦ decide (sepOnesOnePos p i ∈ I)
    have hc : ∀ i : Fin 4,
        if c i then sepOnesOnePos p i ∈ I else sepOnesOnePos p i ∈ J := by
      intro i
      by_cases hi : sepOnesOnePos p i ∈ I
      · simp [c, hi]
      · simp only [c, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hmem : sepOnesOnePos p i ∈ I ∪ J := huniv ▸ Finset.mem_univ _
        exact (Finset.mem_union.mp hmem).resolve_left hi
    obtain ⟨r, l, hrl, hsI, hsJ⟩ := sepOnesWord_extract_partition 4 p I J hdisj huniv c hc
    have hcnt : (subword (sepOnesWord p) I).count true =
        (subword (sepOnesWord p) J).count true := congrArg (List.count true) hsub
    rw [hsI, hsJ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hcnt
    change List.count true
        (List.replicate (r 0) false ++
          [((if c 0 then [true] else []) ++ List.replicate (r 1) false),
           ((if c 1 then [true] else []) ++ List.replicate (r 2) false),
           ((if c 2 then [true] else []) ++ List.replicate (r 3) false),
           ((if c 3 then [true] else []) ++ List.replicate (r 4) false)].flatten) =
      List.count true
        (List.replicate (l 0) false ++
          [((if c 0 then [] else [true]) ++ List.replicate (l 1) false),
           ((if c 1 then [] else [true]) ++ List.replicate (l 2) false),
           ((if c 2 then [] else [true]) ++ List.replicate (l 3) false),
           ((if c 3 then [] else [true]) ++ List.replicate (l 4) false)].flatten) at hcnt
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append,
      List.count_replicate] at hcnt
    have hc0 : c 0 = true := by simp [c, hp0]
    have ho1 := hc 1; have ho2 := hc 2; have ho3 := hc 3
    cases h1 : c 1 <;> cases h2 : c 2 <;> cases h3 : c 3 <;>
      simp only [hc0, h1, h2, h3] at hcnt ho1 ho2 ho3
    · simp at hcnt
    · have hc_eq : c = ![true, false, false, true] := by
        ext i; fin_cases i <;> simp [hc0, h1, h2, h3]
      rw [hc_eq, ofFn_four_bool_flatten_outer_I] at hsI
      rw [hc_eq, ofFn_four_bool_flatten_outer_J] at hsJ
      have hfun := sepOnesWord_inj (hsI.symm.trans (hsub.trans hsJ))
      have heq0 : r 0 = l 0 + l 1 := congrFun hfun 0
      have heq1 : r 1 + r 2 + r 3 = l 2 := congrFun hfun 1
      have heq2 : r 4 = l 3 + l 4 := congrFun hfun 2
      have hr0 := hrl 0; have hr1 := hrl 1; have hr2 := hrl 2
      have hr3 := hrl 3; have hr4 := hrl 4
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        at hr0 hr1 hr2 hr3 hr4
      refine ⟨by omega, by omega, fun ha3 ⟨m₄, hm₄⟩ ↦ by omega⟩
    · have halt : HasAlternatingOnesTwins (m := 2) p := by
        rw [hasAlternatingOnesTwins_def]
        refine ⟨I, J, hperf, fun i ↦ ?_⟩
        fin_cases i <;> simp_all
      obtain ⟨_, hle1, hle2, hzero⟩ := (hasAlternatingOnesTwins_one_zero_four_iff ha₂).mp halt
      refine ⟨hle1, hle2, fun ha3 hodd ↦ ?_⟩
      obtain ⟨m₁, hm₁⟩ := hzero ha3
      obtain ⟨m₂, hm₂⟩ := hodd
      omega
    · simp at hcnt
    · have hcon : HasConsecutiveOnesTwins a₁ a₂ a₃ a₄ := ⟨I, J, hperf, hp0, ho1, ho2, ho3⟩
      obtain ⟨_, ha13, hsum⟩ := (hasConsecutiveOnesTwins_iff a₁ a₂ a₃ a₄).mp hcon
      exact ⟨by omega, by omega, fun ha3 _ ↦ ⟨by omega, by omega⟩⟩
    · simp at hcnt
    · simp at hcnt
    · simp at hcnt
  · rintro ⟨hle1, hle2, hbdry⟩
    by_cases hcase : a₃ = 0 ∧ Odd a₄
    · obtain ⟨ha3, hodd⟩ := hcase
      obtain ⟨ha1, ha24⟩ := hbdry ha3 hodd
      exact HasConsecutiveOnesTwins.isShuffleSquare
        ((hasConsecutiveOnesTwins_iff a₁ a₂ a₃ a₄).mpr ⟨heven, by omega, by omega⟩)
    · have hzero : a₃ = 0 → Even a₄ := fun ha3 ↦ by
        rw [← Nat.not_odd_iff_even]
        exact fun hodd ↦ hcase ⟨ha3, hodd⟩
      exact HasAlternatingOnesTwins.isShuffleSquare
        ((hasAlternatingOnesTwins_one_zero_four_iff ha₂).mpr ⟨heven, hle1, hle2, hzero⟩)

/-- **Four-Ones Shuffle Square Characterization under $a_3 \ge 1$ or $a_4$ Even**: when $a_2 \ge 1$,
$a_1 + a_2 + a_3 + a_4$ is even, and either $a_3 \ge 1$ or $a_4$ is even,
$W = \mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$ is a shuffle square if
and only if $a_1 \le a_2 + a_3$ and $a_3 \le a_1 + a_2 + a_4$. -/
theorem isShuffleSquare_one_zero_four_iff_of_pos_or_even {a₁ a₂ a₃ a₄ : ℕ} (ha₂ : 1 ≤ a₂)
    (heven : Even (a₁ + a₂ + a₃ + a₄)) (hcond : 0 < a₃ ∨ Even a₄) :
    IsShuffleSquare (sepOnesWord ![0, a₁, a₂, a₃, a₄]) ↔
      a₁ ≤ a₂ + a₃ ∧ a₃ ≤ a₁ + a₂ + a₄ := by
  rw [isShuffleSquare_one_zero_four_repaired_iff ha₂ heven]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun ha3 hodd ↦ ?_⟩⟩
  rcases hcond with hpos | ⟨m₁, hm₁⟩
  · omega
  · obtain ⟨m₂, hm₂⟩ := hodd; omega

/-- First boundary counterexample to the unguarded four-ones equivalence:
for $(a_1, a_2, a_3, a_4) = (1, 2, 0, 3)$, $W = \mathtt{1010011000}$ is an even binary word with
$a_2 \ge 1$, $a_3 + a_2 - a_1 = 1 \ge 0$, and $a_4 = 3 \ge -3 = a_3 - a_2 - a_1$, yet $W$ is not a
shuffle square. -/
theorem cor_one_counterexample_one :
    let w := sepOnesWord ![0, 1, 2, 0, 3]
    IsEvenWord w ∧ (1 ≤ (2 : ℕ)) ∧ ((0 : ℤ) + 2 - 1 ≥ 0) ∧ ((3 : ℤ) ≥ 0 - 2 - 1) ∧
      ¬ IsShuffleSquare w := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · rw [isEvenWord_sepOnesWord_iff]
    exact ⟨⟨2, rfl⟩, ⟨3, by decide⟩⟩
  · rw [isShuffleSquare_one_zero_four_repaired_iff (by decide) ⟨3, by decide⟩]
    rintro ⟨_, _, h⟩
    have := h rfl ⟨1, rfl⟩
    omega

/-- Second boundary counterexample to the unguarded four-ones equivalence:
for $(a_1, a_2, a_3, a_4) = (0, 3, 0, 1)$, $W = \mathtt{11000110}$ is an even binary word with
$a_2 \ge 1$, $a_3 + a_2 - a_1 = 3 \ge 0$, and $a_4 = 1 \ge -3 = a_3 - a_2 - a_1$, yet $W$ is not a
shuffle square. -/
theorem cor_one_counterexample_two :
    let w := sepOnesWord ![0, 0, 3, 0, 1]
    IsEvenWord w ∧ (1 ≤ (3 : ℕ)) ∧ ((0 : ℤ) + 3 - 0 ≥ 0) ∧ ((1 : ℤ) ≥ 0 - 3 - 0) ∧
      ¬ IsShuffleSquare w := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · rw [isEvenWord_sepOnesWord_iff]
    exact ⟨⟨2, rfl⟩, ⟨2, by decide⟩⟩
  · rw [isShuffleSquare_one_zero_four_repaired_iff (by decide) ⟨2, by decide⟩]
    rintro ⟨_, _, h⟩
    have := h rfl ⟨0, rfl⟩
    omega

/-- Boundary witness for $(a_1, a_2, a_3, a_4) = (0, 1, 0, 3)$ ($W = \mathtt{11011000}$):
$a_2 + a_3 = 1 < 3 = a_1 + a_4$, $W$ has no alternating-ones perfect twins, yet $W$ is a shuffle
square via consecutive-ones perfect twins. -/
theorem consecutive_twins_strict_ineq_witness :
    HasConsecutiveOnesTwins 0 1 0 3 ∧
      ¬ HasAlternatingOnesTwins (m := 2) ![0, 0, 1, 0, 3] ∧
      IsShuffleSquare (sepOnesWord ![0, 0, 1, 0, 3]) := by
  have hcon : HasConsecutiveOnesTwins 0 1 0 3 :=
    (hasConsecutiveOnesTwins_iff 0 1 0 3).mpr ⟨⟨2, rfl⟩, by decide, by decide⟩
  refine ⟨hcon, ?_, hcon.isShuffleSquare⟩
  rw [hasAlternatingOnesTwins_one_zero_four_iff (by decide)]
  rintro ⟨_, _, _, hzero⟩
  obtain ⟨m, hm⟩ := hzero rfl
  omega

/-! ### Four-ones benchmarks -/

/-- Right-degree family indexed by `k : Fin 4` (`r₃ = 2 * k + 1`) for
$W = \mathtt{10}^3\mathtt{10}^9\mathtt{10}^{11}\mathtt{10}^7$. -/
def exampleFourARight (k : Fin 4) : Fin 5 → ℕ :=
  ![0, 3, 8 - k.1, 2 * k.1 + 1, 3 - k.1]

/-- The four `SepOnesDegreeSplit 2` solutions for
$W = \mathtt{10}^3\mathtt{10}^9\mathtt{10}^{11}\mathtt{10}^7$. -/
def exampleFourASplit (k : Fin 4) : SepOnesDegreeSplit 2 ![0, 3, 9, 11, 7] where
  r := exampleFourARight k
  l := fun i ↦ (![0, 3, 9, 11, 7] : Fin 5 → ℕ) i - exampleFourARight k i
  r_add_l i := by fin_cases k <;> fin_cases i <;> rfl
  zero_eq _ := by fin_cases k <;> rfl
  mid_eq i := by fin_cases i; fin_cases k <;> rfl
  last_eq _ := by fin_cases k <;> rfl

/-- Twin subword of the `k`-th solution for
$W = \mathtt{10}^3\mathtt{10}^9\mathtt{10}^{11}\mathtt{10}^7$ is
$\mathtt{10}^{11 - k}\mathtt{10}^{4 + k}$. -/
theorem example_fourA_twinWord (k : Fin 4) :
    sepOnesTwinWord (exampleFourASplit k) = sepOnesWord ![0, 11 - k.1, 4 + k.1] := by
  rw [sepOnesTwinWord_def]
  refine congrArg sepOnesWord (funext fun i ↦ ?_)
  fin_cases k <;> fin_cases i <;> rfl

/-- Exhaustiveness of the four `SepOnesDegreeSplit 2` solutions on
$W = \mathtt{10}^3\mathtt{10}^9\mathtt{10}^{11}\mathtt{10}^7$. -/
theorem example_fourA_solutions_exhaustive (S : SepOnesDegreeSplit 2 ![0, 3, 9, 11, 7]) :
    ∃ k : Fin 4, S.r = exampleFourARight k := by
  have h0 := S.r_add_l 0; have h1 := S.r_add_l 1; have h2 := S.r_add_l 2
  have h3 := S.r_add_l 3; have h4 := S.r_add_l 4
  have hz := S.zero_eq (by decide)
  have hm := S.mid_eq ⟨0, by decide⟩
  have hl := S.last_eq (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  change S.r 0 = S.l 0 + S.l 1 at hz
  change S.r 1 + S.r 2 = S.l 2 + S.l 3 at hm
  change S.r 3 + S.r 4 = S.l 4 at hl
  have hk_lt : S.r 3 / 2 < 4 := by omega
  refine ⟨⟨S.r 3 / 2, hk_lt⟩, ?_⟩
  ext i
  fin_cases i <;> simp [exampleFourARight] <;> omega

/-- $\mathtt{10}^3\mathtt{10}^9\mathtt{10}^{11}\mathtt{10}^7$ admits no consecutive-ones perfect
twins (since $9 + 11 > 3 + 7$). -/
theorem example_fourA_not_consecutive : ¬ HasConsecutiveOnesTwins 3 9 11 7 := by
  rw [hasConsecutiveOnesTwins_iff]
  omega

/-- Dual-type benchmark $W = \mathtt{10}^1\mathtt{10}^3\mathtt{10}^2\mathtt{10}^4$: admits both
alternating-ones perfect twins and consecutive-ones perfect twins. -/
theorem example_dualType :
    HasAlternatingOnesTwins (m := 2) ![0, 1, 3, 2, 4] ∧ HasConsecutiveOnesTwins 1 3 2 4 := by
  refine ⟨?_, ?_⟩
  · rw [hasAlternatingOnesTwins_one_zero_four_iff (by decide)]
    exact ⟨⟨5, by decide⟩, by decide, by decide, fun h ↦ by omega⟩
  · rw [hasConsecutiveOnesTwins_iff]
    exact ⟨⟨5, by decide⟩, by decide, by decide⟩

/-! ### Cyclic rotations preserving leading `1` -/

private theorem rotate_append_exact {α : Type*} (u v : List α) :
    (u ++ v).rotate u.length = v ++ u := by
  rw [List.rotate_eq_drop_append_take (by simp)]
  simp

private theorem sepOnesWord_four_eq_blocks (a₁ a₂ a₃ a₄ : ℕ) :
    sepOnesWord ![0, a₁, a₂, a₃, a₄] =
      ([true] ++ List.replicate a₁ false) ++
      ([true] ++ List.replicate a₂ false) ++
      ([true] ++ List.replicate a₃ false) ++
      ([true] ++ List.replicate a₄ false) := by
  rw [sepOnesWord_succ, sepOnesWord_succ, sepOnesWord_succ, sepOnesWord_succ, sepOnesWord_zero]
  simp [List.append_assoc]

/-- **Leading-One Cyclic Rotation Theorem**: for every $a : \mathrm{Fin}\, 4 \to \mathbb{N}$ with
all $a_i \ge 1$ and $a_0 + a_1 + a_2 + a_3$ even, there exists a cyclic shift
$k \in \mathrm{Fin}\, 4$ such that
$\mathtt{10}^{a_k}\mathtt{10}^{a_{k+1}}\mathtt{10}^{a_{k+2}}\mathtt{10}^{a_{k+3}}$ is a shuffle
square, and hence some cyclic rotation of
$\mathtt{10}^{a_0}\mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}$ starting with $\mathtt{1}$
is a shuffle square. -/
theorem exists_oneZeroRotation_isShuffleSquare (a : Fin 4 → ℕ)
    (hpos : ∀ i : Fin 4, 1 ≤ a i)
    (heven : Even (a 0 + a 1 + a 2 + a 3)) :
    (∃ k : Fin 4,
      IsShuffleSquare (sepOnesWord ![0, a k, a (k + 1), a (k + 2), a (k + 3)])) ∧
    (∃ n : ℕ,
      ((sepOnesWord ![0, a 0, a 1, a 2, a 3]).rotate n).head? = some true ∧
      IsShuffleSquare ((sepOnesWord ![0, a 0, a 1, a 2, a 3]).rotate n)) := by
  obtain ⟨i_max, _, himax⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  let k : Fin 4 := i_max - 1
  have hk_add1 : k + 1 = i_max := sub_add_cancel i_max 1
  have hb1 : a k ≤ a (k + 1) := by rw [hk_add1]; exact himax k (Finset.mem_univ k)
  have hb3 : a (k + 2) ≤ a (k + 1) := by
    rw [hk_add1]; exact himax (k + 2) (Finset.mem_univ (k + 2))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 4, k = k₀ := ⟨k, rfl⟩
  have hb1' : a k₀ ≤ a (k₀ + 1) := hk₀ ▸ hb1
  have hb3' : a (k₀ + 2) ≤ a (k₀ + 1) := hk₀ ▸ hb3
  have hev_k : Even (a k₀ + a (k₀ + 1) + a (k₀ + 2) + a (k₀ + 3)) := by
    obtain ⟨m, hm⟩ := heven
    rcases k₀ with ⟨_ | _ | _ | _ | kv, hkv⟩
    · exact ⟨m, hm⟩
    · change Even (a 1 + a 2 + a 3 + a 0); exact ⟨m, by omega⟩
    · change Even (a 2 + a 3 + a 0 + a 1); exact ⟨m, by omega⟩
    · change Even (a 3 + a 0 + a 1 + a 2); exact ⟨m, by omega⟩
    · omega
  have hss_k : IsShuffleSquare (sepOnesWord ![0, a k₀, a (k₀ + 1), a (k₀ + 2), a (k₀ + 3)]) := by
    rw [isShuffleSquare_one_zero_four_iff_of_pos_or_even (hpos (k₀ + 1)) hev_k
      (Or.inl (hpos (k₀ + 2)))]
    omega
  refine ⟨⟨k₀, hss_k⟩, ?_⟩
  let b (j : Fin 4) : List Bool := [true] ++ List.replicate (a j) false
  have hhead : ∀ j₁ j₂ j₃ j₄ : Fin 4,
      (sepOnesWord ![0, a j₁, a j₂, a j₃, a j₄]).head? = some true := fun j₁ j₂ j₃ j₄ ↦ by
    rw [sepOnesWord_four_eq_blocks]
    simp
  fin_cases k₀
  · refine ⟨0, ?_, ?_⟩
    · rw [List.rotate_zero]; exact hhead 0 1 2 3
    · rw [List.rotate_zero]; exact hss_k
  · refine ⟨(b 0).length, ?_, ?_⟩
    · have hrot : (sepOnesWord ![0, a 0, a 1, a 2, a 3]).rotate (b 0).length =
          sepOnesWord ![0, a 1, a 2, a 3, a 0] := by
        rw [sepOnesWord_four_eq_blocks, sepOnesWord_four_eq_blocks]
        change (b 0 ++ b 1 ++ b 2 ++ b 3).rotate (b 0).length = b 1 ++ b 2 ++ b 3 ++ b 0
        rw [show b 0 ++ b 1 ++ b 2 ++ b 3 = b 0 ++ (b 1 ++ b 2 ++ b 3) by simp [List.append_assoc],
          rotate_append_exact]
      rw [hrot]; exact hhead 1 2 3 0
    · have hrot : (sepOnesWord ![0, a 0, a 1, a 2, a 3]).rotate (b 0).length =
          sepOnesWord ![0, a 1, a 2, a 3, a 0] := by
        rw [sepOnesWord_four_eq_blocks, sepOnesWord_four_eq_blocks]
        change (b 0 ++ b 1 ++ b 2 ++ b 3).rotate (b 0).length = b 1 ++ b 2 ++ b 3 ++ b 0
        rw [show b 0 ++ b 1 ++ b 2 ++ b 3 = b 0 ++ (b 1 ++ b 2 ++ b 3) by simp [List.append_assoc],
          rotate_append_exact]
      rw [hrot]; exact hss_k
  · refine ⟨(b 0 ++ b 1).length, ?_, ?_⟩
    · have hrot : (sepOnesWord ![0, a 0, a 1, a 2, a 3]).rotate (b 0 ++ b 1).length =
          sepOnesWord ![0, a 2, a 3, a 0, a 1] := by
        rw [sepOnesWord_four_eq_blocks, sepOnesWord_four_eq_blocks]
        change (b 0 ++ b 1 ++ b 2 ++ b 3).rotate (b 0 ++ b 1).length = b 2 ++ b 3 ++ b 0 ++ b 1
        rw [show b 0 ++ b 1 ++ b 2 ++ b 3 = (b 0 ++ b 1) ++ (b 2 ++ b 3) by
          simp [List.append_assoc], rotate_append_exact, List.append_assoc]
        simp [List.append_assoc]
      rw [hrot]; exact hhead 2 3 0 1
    · have hrot : (sepOnesWord ![0, a 0, a 1, a 2, a 3]).rotate (b 0 ++ b 1).length =
          sepOnesWord ![0, a 2, a 3, a 0, a 1] := by
        rw [sepOnesWord_four_eq_blocks, sepOnesWord_four_eq_blocks]
        change (b 0 ++ b 1 ++ b 2 ++ b 3).rotate (b 0 ++ b 1).length = b 2 ++ b 3 ++ b 0 ++ b 1
        rw [show b 0 ++ b 1 ++ b 2 ++ b 3 = (b 0 ++ b 1) ++ (b 2 ++ b 3) by
          simp [List.append_assoc], rotate_append_exact]
        simp [List.append_assoc]
      rw [hrot]; exact hss_k
  · refine ⟨(b 0 ++ b 1 ++ b 2).length, ?_, ?_⟩
    · have hrot : (sepOnesWord ![0, a 0, a 1, a 2, a 3]).rotate (b 0 ++ b 1 ++ b 2).length =
          sepOnesWord ![0, a 3, a 0, a 1, a 2] := by
        rw [sepOnesWord_four_eq_blocks, sepOnesWord_four_eq_blocks]
        change (b 0 ++ b 1 ++ b 2 ++ b 3).rotate (b 0 ++ b 1 ++ b 2).length =
          b 3 ++ b 0 ++ b 1 ++ b 2
        rw [rotate_append_exact]
        simp [List.append_assoc]
      rw [hrot]; exact hhead 3 0 1 2
    · have hrot : (sepOnesWord ![0, a 0, a 1, a 2, a 3]).rotate (b 0 ++ b 1 ++ b 2).length =
          sepOnesWord ![0, a 3, a 0, a 1, a 2] := by
        rw [sepOnesWord_four_eq_blocks, sepOnesWord_four_eq_blocks]
        change (b 0 ++ b 1 ++ b 2 ++ b 3).rotate (b 0 ++ b 1 ++ b 2).length =
          b 3 ++ b 0 ++ b 1 ++ b 2
        rw [rotate_append_exact]
        simp [List.append_assoc]
      rw [hrot]; exact hss_k

/-- Rotation benchmark: $\mathtt{10}^{16}\mathtt{10}^9\mathtt{10}^4\mathtt{10}^5$ is not a shuffle
square ($16 > 9 + 4$), while its leading-$\mathtt{1}$ cyclic rotation
$\mathtt{10}^5\mathtt{10}^{16}\mathtt{10}^9\mathtt{10}^4$ (by $32$ positions) is a shuffle
square. -/
theorem example_rotation16 :
    ¬ IsShuffleSquare (sepOnesWord ![0, 16, 9, 4, 5]) ∧
      (sepOnesWord ![0, 16, 9, 4, 5]).rotate 32 = sepOnesWord ![0, 5, 16, 9, 4] ∧
      IsShuffleSquare (sepOnesWord ![0, 5, 16, 9, 4]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isShuffleSquare_one_zero_four_iff_of_pos_or_even (by decide) ⟨17, by decide⟩
      (Or.inl (by decide))]
    omega
  · decide
  · rw [isShuffleSquare_one_zero_four_iff_of_pos_or_even (by decide) ⟨17, by decide⟩
      (Or.inl (by decide))]
    decide

/-! ### Even binary words with `1`-runs of length $1$ and `0`-runs of length at most $2$ -/

private def oddRSeq : ∀ {m : ℕ}, (Fin (2 * m + 1) → ℕ) → (j : ℕ) → j < m → ℕ
  | _, a, 0, hm =>
      if a 0 = 0 then a ⟨1, by omega⟩ else a 0 + a ⟨1, by omega⟩ - 2
  | m, a, j + 1, hm =>
      let prev := oddRSeq a j (by omega)
      (a ⟨2 * j + 2, by omega⟩ + a ⟨2 * j + 3, by omega⟩ - prev) % 2

private theorem oddRSeq_zero {m : ℕ} (a : Fin (2 * m + 1) → ℕ) (hm : 0 < m) :
    oddRSeq a 0 hm = if a 0 = 0 then a ⟨1, by omega⟩ else a 0 + a ⟨1, by omega⟩ - 2 := rfl

private theorem oddRSeq_succ {m : ℕ} (a : Fin (2 * m + 1) → ℕ) (j : ℕ) (hm : j + 1 < m) :
    oddRSeq a (j + 1) hm =
      (a ⟨2 * j + 2, by omega⟩ + a ⟨2 * j + 3, by omega⟩ - oddRSeq a j (by omega)) % 2 := rfl

private theorem oddRSeq_bounds {m : ℕ} (a : Fin (2 * m + 1) → ℕ)
    (ha0 : a 0 ≤ 2)
    (hmid : ∀ i : Fin (2 * m - 1),
      1 ≤ a ⟨i.1 + 1, by omega⟩ ∧ a ⟨i.1 + 1, by omega⟩ ≤ 2) :
    ∀ (j : ℕ) (hj : j < m),
      oddRSeq a j hj ≤ a ⟨2 * j + 1, by omega⟩ ∧ oddRSeq a j hj ≤ 2 ∧
      (1 ≤ j → oddRSeq a j hj ≤ 1) := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [oddRSeq_zero]
    have h1 := hmid ⟨0, by omega⟩
    simp only [zero_add] at h1
    have h1eq : (⟨2 * 0 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨1, by omega⟩ := rfl
    rw [h1eq]
    refine ⟨?_, ?_, fun h ↦ by omega⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
  | succ j ih =>
    intro hj
    rw [oddRSeq_succ]
    have h3 := hmid ⟨2 * j + 2, by omega⟩
    have hmod_le :
        (a ⟨2 * j + 2, by omega⟩ + a ⟨2 * j + 3, by omega⟩ - oddRSeq a j (by omega)) % 2 ≤ 1 := by
      omega
    have ha3_eq : (⟨(2 * j + 2) + 1, by omega⟩ : Fin (2 * m + 1)) =
        ⟨2 * (j + 1) + 1, by omega⟩ := by ext; dsimp; omega
    rw [ha3_eq] at h3
    exact ⟨by omega, by omega, fun _ ↦ hmod_le⟩

private def prefixSum {n : ℕ} (a : Fin n → ℕ) : (k : ℕ) → k ≤ n → ℕ
  | 0, _ => 0
  | k + 1, hk => prefixSum a k (by omega) + a ⟨k, hk⟩

private theorem prefixSum_congr {n : ℕ} (a : Fin n → ℕ) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) :
    prefixSum a k₁ hk₁ = prefixSum a k₂ hk₂ := by
  subst h; rfl

private theorem prefixSum_full {n : ℕ} (a : Fin n → ℕ) :
    prefixSum a n le_rfl = ∑ i : Fin n, a i := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hpre : prefixSum a (n + 1) le_rfl =
        prefixSum (fun i : Fin n ↦ a i.castSucc) n le_rfl + a (Fin.last n) := by
      have hcongr : ∀ (k : ℕ) (hk : k ≤ n),
          prefixSum a k (by omega) = prefixSum (fun i : Fin n ↦ a i.castSucc) k hk := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          simp only [prefixSum, ihk (by omega)]
          rfl
      simp only [prefixSum, hcongr n le_rfl, Fin.last]
    rw [hpre, ih]

private theorem oddRSeq_parity {m : ℕ} (a : Fin (2 * m + 1) → ℕ)
    (ha0 : a 0 ≤ 2)
    (hmid : ∀ i : Fin (2 * m - 1),
      1 ≤ a ⟨i.1 + 1, by omega⟩ ∧ a ⟨i.1 + 1, by omega⟩ ≤ 2) :
    ∀ (j : ℕ) (hj : j < m),
      (prefixSum a (2 * j + 2) (by omega) + oddRSeq a j hj) % 2 = 0 := by
  intro j
  induction j with
  | zero =>
    intro hj
    simp only [prefixSum, oddRSeq_zero]
    have h1 := hmid ⟨0, by omega⟩
    simp only [zero_add] at h1
    have h0eq : (⟨0, by omega⟩ : Fin (2 * m + 1)) = 0 := rfl
    rw [h0eq]
    split_ifs <;> omega
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hb := (oddRSeq_bounds a ha0 hmid j (by omega)).2.1
    have h2 := hmid ⟨2 * j + 1, by omega⟩
    have h3 := hmid ⟨2 * j + 2, by omega⟩
    have h2eq : (⟨(2 * j + 1) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j + 2, by omega⟩ := rfl
    have h3eq : (⟨(2 * j + 2) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j + 3, by omega⟩ := rfl
    rw [h2eq] at h2; rw [h3eq] at h3
    have hstep : prefixSum a (2 * (j + 1) + 2) (by omega) =
        prefixSum a (2 * j + 2) (by omega) + a ⟨2 * j + 2, by omega⟩ +
          a ⟨2 * j + 3, by omega⟩ := by
      rw [prefixSum_congr a (show 2 * (j + 1) + 2 = ((2 * j + 2) + 1) + 1 by omega)
        (by omega) (by omega)]
      simp only [prefixSum, Nat.add_assoc]
    rw [hstep, oddRSeq_succ]
    omega

/-- Every separated-ones even binary word with $m \ge 1$, endpoint zero-blocks of length at most
$2$, interior zero-blocks of length $1$ or $2$, and $W \ne \mathtt{1001}$ admits perfect twins with
alternating $\mathtt{1}$'s. -/
theorem hasAlternatingOnesTwins_of_runs_one_two {m : ℕ} (hm : 1 ≤ m)
    (a : Fin (2 * m + 1) → ℕ)
    (ha0 : a 0 ≤ 2)
    (ham : a ⟨2 * m, by omega⟩ ≤ 2)
    (hmid : ∀ i : Fin (2 * m - 1),
      1 ≤ a ⟨i.1 + 1, by omega⟩ ∧ a ⟨i.1 + 1, by omega⟩ ≤ 2)
    (heven : Even (∑ i : Fin (2 * m + 1), a i))
    (hne : sepOnesWord a ≠ [true, false, false, true]) :
    HasAlternatingOnesTwins a := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have ha_eq : a = ![a 0, a 1, a 2] := by
      ext i; fin_cases i <;> rfl
    have h1 := hmid ⟨0, by decide⟩
    simp only [zero_add] at h1
    have h1' : 1 ≤ a 1 ∧ a 1 ≤ 2 := h1
    have ham' : a 2 ≤ 2 := ham
    have hsum : ∑ i : Fin 3, a i = a 0 + a 1 + a 2 := by
      rw [Fin.sum_univ_three]
    rw [hsum] at heven
    obtain ⟨k, hk⟩ := heven
    have hle : a 1 ≤ a 0 + a 2 := by
      by_contra hgt
      have hvals : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 0 := by omega
      apply hne
      rw [ha_eq, hvals.1, hvals.2.1, hvals.2.2]
      decide
    have hss : IsShuffleSquare (sepOnesWord ![a 0, a 1, a 2]) :=
      (isShuffleSquare_sepOnesWord_one_of_pos_iff h1'.1).mpr ⟨⟨k, hk⟩, hle⟩
    have halt := (isShuffleSquare_sepOnesWord_one_iff_hasAlternatingOnesTwins (a 0) (a 1) (a 2)).mp
      hss
    simpa [← ha_eq] using halt
  · have hm_ge2 : 2 ≤ m := hm2
    rw [hasAlternatingOnesTwins_iff_nonempty_sepOnesDegreeSplit hm]
    let r : Fin (2 * m + 1) → ℕ := fun idx ↦
      if h0 : idx.1 = 0 then (if a 0 = 0 then 0 else 1)
      else if hlast : idx.1 = 2 * m then
        (a ⟨2 * m, by omega⟩ - oddRSeq a (m - 1) (by omega)) / 2
      else if idx.1 % 2 = 1 then
        oddRSeq a (idx.1 / 2) (by omega)
      else
        let j := idx.1 / 2 - 1
        (a ⟨2 * j + 2, by omega⟩ + a ⟨2 * j + 3, by omega⟩ -
          oddRSeq a j (by omega) - oddRSeq a (j + 1) (by omega)) / 2
    suffices hex : ∃ S : SepOnesDegreeSplit m a, S.r = r from let ⟨S, _⟩ := hex; ⟨S⟩
    rw [sepOnesDegreeSplit_iff_half_equations hm_ge2 a r]
    have hr_odd : ∀ (j : ℕ) (hj : j < m),
        r ⟨2 * j + 1, by omega⟩ = oddRSeq a j hj := by
      intro j hj
      simp only [r, show 2 * j + 1 ≠ 0 by omega, ↓reduceDIte,
        show 2 * j + 1 ≠ 2 * m by omega, show (2 * j + 1) % 2 = 1 by omega, ↓reduceIte]
      congr 1; omega
    have hr0_val : r 0 = if a 0 = 0 then 0 else 1 := by simp [r]
    have hr_last_val : r ⟨2 * m, by omega⟩ =
        (a ⟨2 * m, by omega⟩ - oddRSeq a (m - 1) (by omega)) / 2 := by
      simp [r, show 2 * m ≠ 0 by omega]
    have hr_even : ∀ (j : ℕ) (hj : j + 1 < m),
        r ⟨2 * j + 2, by omega⟩ =
          (a ⟨2 * j + 2, by omega⟩ + a ⟨2 * j + 3, by omega⟩ -
            oddRSeq a j (by omega) - oddRSeq a (j + 1) hj) / 2 := by
      intro j hj
      simp only [r, show 2 * j + 2 ≠ 0 by omega, ↓reduceDIte,
        show 2 * j + 2 ≠ 2 * m by omega, show ¬ ((2 * j + 2) % 2 = 1) by omega, ↓reduceIte]
      have hj_eq : (2 * j + 2) / 2 - 1 = j := by omega
      simp only [hj_eq]
    have hlast_par : (a ⟨2 * m, by omega⟩ + oddRSeq a (m - 1) (by omega)) % 2 = 0 := by
      have hpar_m := oddRSeq_parity a ha0 hmid (m - 1) (by omega)
      have hfull := prefixSum_full a
      obtain ⟨k_ev, hk_ev⟩ := heven
      rw [← hfull] at hk_ev
      have hlast_step : prefixSum a (2 * m + 1) le_rfl =
          prefixSum a (2 * (m - 1) + 2) (by omega) + a ⟨2 * m, by omega⟩ := by
        change prefixSum a (2 * m) (by omega) + a ⟨2 * m, by omega⟩ = _
        rw [prefixSum_congr a (show 2 * m = 2 * (m - 1) + 2 by omega) (by omega) (by omega)]
      rw [hlast_step] at hk_ev
      omega
    have hlast_le1 : oddRSeq a (m - 1) (by omega) ≤ 1 :=
      (oddRSeq_bounds a ha0 hmid (m - 1) (by omega)).2.2 (by omega)
    refine ⟨?_, ?_, ?_, fun i ↦ ?_, ?_, ?_⟩
    · intro idx
      by_cases h0 : idx.1 = 0
      · have hidx0 : idx = 0 := Fin.ext h0
        rw [hidx0, hr0_val]; split_ifs <;> omega
      · by_cases hlast : idx.1 = 2 * m
        · have hidxl : idx = ⟨2 * m, by omega⟩ := Fin.ext hlast
          rw [hidxl, hr_last_val]; omega
        · by_cases hodd : idx.1 % 2 = 1
          · let j := idx.1 / 2
            have hj : j < m := by omega
            have hidx_eq : idx = ⟨2 * j + 1, by omega⟩ := by ext; dsimp [j]; omega
            rw [hidx_eq, hr_odd j hj]
            exact (oddRSeq_bounds a ha0 hmid j hj).1
          · let j := idx.1 / 2 - 1
            have hj : j + 1 < m := by omega
            have hidx_eq : idx = ⟨2 * j + 2, by omega⟩ := by ext; dsimp [j]; omega
            rw [hidx_eq, hr_even j hj, oddRSeq_succ]
            have hb := (oddRSeq_bounds a ha0 hmid j (by omega)).2.1
            have h2 := hmid ⟨2 * j + 1, by omega⟩
            have h3 := hmid ⟨2 * j + 2, by omega⟩
            have h2eq : (⟨(2 * j + 1) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j + 2, by omega⟩ :=
              rfl
            have h3eq : (⟨(2 * j + 2) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j + 3, by omega⟩ :=
              rfl
            rw [h2eq] at h2; rw [h3eq] at h3
            omega
    · have h1eq : (⟨1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * 0 + 1, by omega⟩ := rfl
      rw [hr0_val, h1eq, hr_odd 0 (by omega), oddRSeq_zero, ← h1eq]
      have h1 := hmid ⟨0, by omega⟩
      simp only [zero_add] at h1
      split_ifs <;> omega
    · have h1eq : (⟨1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * 0 + 1, by omega⟩ := rfl
      rw [h1eq, hr_odd 0 (by omega), oddRSeq_zero, ← h1eq]
      have h1 := hmid ⟨0, by omega⟩
      simp only [zero_add] at h1
      split_ifs <;> omega
    · have hj : i.1 + 1 < m := by omega
      have h_odd2 : (⟨2 * i.1 + 3, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * (i.1 + 1) + 1, by omega⟩ := by ext; dsimp; omega
      rw [hr_even i.1 hj, hr_odd i.1 (by omega), h_odd2, hr_odd (i.1 + 1) hj, oddRSeq_succ,
        ← h_odd2]
      have hb := (oddRSeq_bounds a ha0 hmid i.1 (by omega)).2.1
      have h2 := hmid ⟨2 * i.1 + 1, by omega⟩
      have h3 := hmid ⟨2 * i.1 + 2, by omega⟩
      have h2eq : (⟨(2 * i.1 + 1) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.1 + 2, by omega⟩ := rfl
      have h3eq : (⟨(2 * i.1 + 2) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.1 + 3, by omega⟩ := rfl
      rw [h2eq] at h2; rw [h3eq] at h3
      exact ⟨by omega, by omega⟩
    · have hm_idx : (⟨2 * m - 1, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * (m - 1) + 1, by omega⟩ := by ext; dsimp; omega
      rw [hr_last_val, hm_idx, hr_odd (m - 1) (by omega)]
      omega
    · have hm_idx : (⟨2 * m - 1, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * (m - 1) + 1, by omega⟩ := by ext; dsimp; omega
      rw [hm_idx, hr_odd (m - 1) (by omega)]
      omega

private theorem sepOnesWord_head_of_a0_zero {k : ℕ} (a : Fin (k + 2) → ℕ) (ha0 : a 0 = 0) :
    (sepOnesWord a).head? = some true := by
  rw [sepOnesWord_succ, ha0]
  simp

private theorem sepOnesWord_a0_pos_of_head_false {k : ℕ} (a : Fin (k + 1) → ℕ)
    (hhd : (sepOnesWord a).head? = some false) : 1 ≤ a 0 := by
  by_contra h0
  have ha0 : a 0 = 0 := by omega
  rcases k with _ | k'
  · rw [sepOnesWord_zero, ha0] at hhd; simp at hhd
  · rw [sepOnesWord_head_of_a0_zero a ha0] at hhd; simp at hhd

private theorem sepOnesWord_a0_eq_zero_of_head_true {k : ℕ} (a : Fin (k + 1) → ℕ)
    (hhd : (sepOnesWord a).head? = some true) : a 0 = 0 := by
  by_contra h0
  obtain ⟨t, ht⟩ : ∃ t, a 0 = t + 1 := ⟨a 0 - 1, by omega⟩
  rcases k with _ | k'
  · rw [sepOnesWord_zero, ht, List.replicate_succ] at hhd; simp at hhd
  · rw [sepOnesWord_succ, ht, List.replicate_succ] at hhd; simp at hhd

private theorem flatten_eq_sepOnesWord_of_runs_one_two :
    ∀ (N : ℕ) (us : List (List Bool)),
      us.length ≤ N →
      (∀ u ∈ us, u = [true] ∨ u = [false] ∨ u = [false, false]) →
      us.IsChain (fun u₁ u₂ ↦ u₁.head? ≠ u₂.head?) →
      ∃ (k : ℕ) (a : Fin (k + 1) → ℕ),
        us.flatten = sepOnesWord a ∧
        a 0 ≤ 2 ∧ a ⟨k, by omega⟩ ≤ 2 ∧
        ∀ i : Fin (k - 1), 1 ≤ a ⟨i.1 + 1, by omega⟩ ∧ a ⟨i.1 + 1, by omega⟩ ≤ 2 := by
  intro N
  induction N with
  | zero =>
    intro us hlen _ _
    have hus : us = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hus
    exact ⟨0, ![0], by simp, by decide, by decide, fun i ↦ Fin.elim0 i⟩
  | succ N ih =>
    intro us hlen hmem hchain
    rcases us with _ | ⟨u, rest⟩
    · exact ⟨0, ![0], by simp, by decide, by decide, fun i ↦ Fin.elim0 i⟩
    · rcases rest with _ | ⟨v, rest'⟩
      · rcases hmem u (List.mem_cons_self ..) with rfl | rfl | rfl
        · exact ⟨1, ![0, 0], by simp [sepOnesWord_succ, sepOnesWord_zero],
            by decide, by decide, fun i ↦ Fin.elim0 i⟩
        · exact ⟨0, ![1], by simp [sepOnesWord_zero],
            by decide, by decide, fun i ↦ Fin.elim0 i⟩
        · exact ⟨0, ![2], by simp [sepOnesWord_zero],
            by decide, by decide, fun i ↦ Fin.elim0 i⟩
      · have hchain' : (v :: rest').IsChain (fun u₁ u₂ ↦ u₁.head? ≠ u₂.head?) :=
          List.IsChain.tail hchain
        have hneq_uv : u.head? ≠ v.head? := by
          rw [List.isChain_cons_cons] at hchain; exact hchain.1
        have hmem_tail : ∀ x ∈ v :: rest', x = [true] ∨ x = [false] ∨ x = [false, false] :=
          fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
        obtain ⟨k', a', hflat', ha'0, ha'k, hmid'⟩ :=
          ih (v :: rest') (by simp only [List.length_cons] at hlen ⊢; omega) hmem_tail hchain'
        rcases hmem u (List.mem_cons_self ..) with rfl | hu_f1 | hu_f2
        · have hv_false : v = [false] ∨ v = [false, false] := by
            rcases hmem_tail v (List.mem_cons_self ..) with rfl | h1 | h2
            · simp at hneq_uv
            · exact Or.inl h1
            · exact Or.inr h2
          have hhd_f : (sepOnesWord a').head? = some false := by
            rw [← hflat']
            rcases hv_false with rfl | rfl <;> rfl
          have ha'0_pos : 1 ≤ a' 0 := sepOnesWord_a0_pos_of_head_false a' hhd_f
          let a : Fin (k' + 2) → ℕ := Fin.cases 0 a'
          refine ⟨k' + 1, a, ?_, by simp [a], ?_, fun i ↦ ?_⟩
          · rw [List.flatten_cons, hflat', sepOnesWord_succ]
            simp [a]
          · have hlast : (⟨k' + 1, by omega⟩ : Fin (k' + 2)) =
                (⟨k', by omega⟩ : Fin (k' + 1)).succ := rfl
            rw [hlast]; simpa [a] using ha'k
          · rcases eq_or_ne i.1 0 with hi0 | hi0
            · have hidx1 : (⟨i.1 + 1, by omega⟩ : Fin (k' + 2)) = (0 : Fin (k' + 1)).succ := by
                ext; simp [hi0]
              rw [hidx1]
              simp only [a, Fin.cases_succ]
              exact ⟨ha'0_pos, ha'0⟩
            · have hidx : (⟨i.1 + 1, by omega⟩ : Fin (k' + 2)) =
                  (⟨(i.1 - 1) + 1, by omega⟩ : Fin (k' + 1)).succ := by
                ext; dsimp; omega
              rw [hidx]
              simpa [a] using hmid' ⟨i.1 - 1, by omega⟩
        · subst hu_f1
          have hv_true : v = [true] := by
            rcases hmem_tail v (List.mem_cons_self ..) with h1 | rfl | rfl
            · exact h1
            · simp at hneq_uv
            · simp at hneq_uv
          have hhd_t : (sepOnesWord a').head? = some true := by
            rw [← hflat', hv_true]; rfl
          have ha'0_z : a' 0 = 0 := sepOnesWord_a0_eq_zero_of_head_true a' hhd_t
          have hk'_pos : 1 ≤ k' := by
            rcases k' with _ | k''
            · rw [sepOnesWord_zero, ha'0_z] at hhd_t; simp at hhd_t
            · omega
          obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
          let a : Fin (k'' + 2) → ℕ := Fin.cases 1 (fun j ↦ a' j.succ)
          refine ⟨k'' + 1, a, ?_, by simp [a], ?_, fun i ↦ ?_⟩
          · rw [List.flatten_cons, hflat', sepOnesWord_succ a', ha'0_z, sepOnesWord_succ a]
            simp [a]
          · have hlast : (⟨k'' + 1, by omega⟩ : Fin (k'' + 2)) =
                (⟨k'', by omega⟩ : Fin (k'' + 1)).succ := rfl
            rw [hlast]; simpa [a] using ha'k
          · have hidx : (⟨i.1 + 1, by omega⟩ : Fin (k'' + 2)) =
                (⟨i.1, by omega⟩ : Fin (k'' + 1)).succ := rfl
            rw [hidx]; simpa [a] using hmid' i
        · subst hu_f2
          have hv_true : v = [true] := by
            rcases hmem_tail v (List.mem_cons_self ..) with h1 | rfl | rfl
            · exact h1
            · simp at hneq_uv
            · simp at hneq_uv
          have hhd_t : (sepOnesWord a').head? = some true := by
            rw [← hflat', hv_true]; rfl
          have ha'0_z : a' 0 = 0 := sepOnesWord_a0_eq_zero_of_head_true a' hhd_t
          have hk'_pos : 1 ≤ k' := by
            rcases k' with _ | k''
            · rw [sepOnesWord_zero, ha'0_z] at hhd_t; simp at hhd_t
            · omega
          obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
          let a : Fin (k'' + 2) → ℕ := Fin.cases 2 (fun j ↦ a' j.succ)
          refine ⟨k'' + 1, a, ?_, by simp [a], ?_, fun i ↦ ?_⟩
          · rw [List.flatten_cons, hflat', sepOnesWord_succ a', ha'0_z, sepOnesWord_succ a]
            simp [a]
          · have hlast : (⟨k'' + 1, by omega⟩ : Fin (k'' + 2)) =
                (⟨k'', by omega⟩ : Fin (k'' + 1)).succ := rfl
            rw [hlast]; simpa [a] using ha'k
          · have hidx : (⟨i.1 + 1, by omega⟩ : Fin (k'' + 2)) =
                (⟨i.1, by omega⟩ : Fin (k'' + 1)).succ := rfl
            rw [hidx]; simpa [a] using hmid' i

/-- **Shuffle Squares with `1`-Runs of Length $1$ and `0`-Runs of Length at Most $2$**: every even
binary word in which all $\mathtt{1}$-runs have length $1$ and all $\mathtt{0}$-runs have length at
most $2$, except $\mathtt{1001}$, is a shuffle square. -/
theorem isShuffleSquare_of_one_eq_one_zero_le_two {w : List Bool}
    (heven : IsEvenWord w)
    (hone : ∀ u ∈ runs w, u.head? = some true → u.length = 1)
    (hzero : ∀ u ∈ runs w, u.head? = some false → u.length ≤ 2)
    (hne : w ≠ [true, false, false, true]) :
    IsShuffleSquare w := by
  have hmem : ∀ u ∈ runs w, u = [true] ∨ u = [false] ∨ u = [false, false] := by
    intro u hu
    obtain ⟨b, r, hr1, rfl⟩ := exists_replicate_of_mem_runs hu
    cases b
    · have hr2 : r ≤ 2 := by
        simpa using hzero (List.replicate r false) hu
          (by obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩; rfl)
      have hrc : r = 1 ∨ r = 2 := by omega
      rcases hrc with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · have hr1' : r = 1 := by
        simpa using hone (List.replicate r true) hu
          (by obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩; rfl)
      subst hr1'; exact Or.inl rfl
  obtain ⟨k, a, hflat, ha0, hak, hmid⟩ :=
    flatten_eq_sepOnesWord_of_runs_one_two (runs w).length (runs w) le_rfl hmem (isChain_runs w)
  rw [flatten_runs] at hflat
  subst hflat
  obtain ⟨⟨m, hm_eq⟩, hev_sum⟩ := (isEvenWord_sepOnesWord_iff a).mp heven
  have hk_ev : k = 2 * m := by omega
  subst hk_ev
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · rw [sepOnesWord_zero]
    rw [Fin.sum_univ_one] at hev_sum
    obtain ⟨t, ht⟩ := hev_sum
    have ha0_cases : a 0 = 0 ∨ a 0 = 2 := by omega
    rcases ha0_cases with ha0_z | ha0_2
    · rw [ha0_z]; exact isShuffleSquare_nil
    · rw [ha0_2]
      exact IsSquareWord.isShuffleSquare ((isSquareWord_iff _).mpr ⟨[false], by decide, rfl⟩)
  · exact (hasAlternatingOnesTwins_of_runs_one_two hm_pos a ha0 hak hmid hev_sum
      hne).isShuffleSquare

/-- **Complete Characterization for `1`-Runs of Length $1$ and `0`-Runs of Length at Most $2$**: an
even binary word with all $\mathtt{1}$-runs of length $1$ and all $\mathtt{0}$-runs of length at
most $2$ is a shuffle square if and only if it is not equal to $\mathtt{1001}$. -/
theorem isShuffleSquare_iff_ne_abba_of_one_eq_one_zero_le_two {w : List Bool}
    (heven : IsEvenWord w)
    (hone : ∀ u ∈ runs w, u.head? = some true → u.length = 1)
    (hzero : ∀ u ∈ runs w, u.head? = some false → u.length ≤ 2) :
    IsShuffleSquare w ↔ w ≠ [true, false, false, true] := by
  refine ⟨fun hss hw ↦ ?_, isShuffleSquare_of_one_eq_one_zero_le_two heven hone hzero⟩
  subst hw
  have h1001 : ([true, false, false, true] : List Bool) = sepOnesWord ![0, 2, 0] := rfl
  rw [h1001] at hss
  exact not_isShuffleSquare_one_zero_one (by decide) hss

end Papers.arxiv_2503_22043
