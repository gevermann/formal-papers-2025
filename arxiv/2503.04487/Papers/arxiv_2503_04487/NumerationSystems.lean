module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savinien Kreczman, Sébastien Labbé, Manon
   Stipulanti, "Positionality of Dumont--Thomas numeration systems for integers",
   arXiv:2503.04487, https://arxiv.org/abs/2503.04487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_04487/README.md.
-/
public import Papers.arxiv_2503_04487.Preliminaries
public import Mathlib.Data.List.Shortlex

import Mathlib.Tactic.FinCases

/-!
# Positional and Dumont–Thomas Numeration Systems over `ℕ` and `ℤ`

This module formalizes positional numeration systems over `ℕ` and `ℤ` (including the
non-positional `1* 2*` abstract numeration system and the two's complement system), the
concatenation and top-block API for admissible sequences, the Dumont–Thomas decomposition theorems
for right-infinite and left-infinite periodic points (both for `r = 0` and general residues
`r < p`), the Dumont–Thomas numeration systems `dtRepNat`, `dtRepInt`, and `dtRepIntZero`, and the
Tribonacci and silver-mean benchmark examples, all proved under standard Lean axioms following
Kreczman, Labbé, and Stipulanti (`arXiv:2503.04487`).

## Main declarations

* **Positional numeration systems**: `evalPosNat`, `evalPosInt`, `IsPositionalNat`,
  `IsPositionalInt`, `oneStarTwoStarRep`, `not_isPositionalNat_oneStarTwoStarRep`,
  `evalTwosComplement`, `repTwosComplement`, `isPositionalInt_repTwosComplement`.
* **Admissible sequence concatenation and top blocks**: `isLetterAdmissible_append`,
  `admissibleEval_append`, `admissibleDigits_append`, `admissibleTopBlock`,
  `admissibleTopConcat`, `admissibleTopConcat_one`.
* **Dumont–Thomas decomposition for periodic points**:
  `existsUnique_letterAdmissible_rightPeriodic_modEq`,
  `existsUnique_letterAdmissible_rightPeriodic`,
  `existsUnique_letterAdmissible_leftPeriodic_modEq`,
  `existsUnique_letterAdmissible_leftPeriodic`.
* **Dumont–Thomas numeration systems and benchmarks**: `maxSubstDigit`, `dtRepNat`,
  `dtRepNat_injective`, `dtRepNat_tribonacci_table`, `dtRepRightSeq`, `dtRepLeftSeq`,
  `dtRepInt`, `dtRepIntZero`, `dtRepInt_zero_eq_dtRepIntZero`, `dtRepInt_injective`,
  `silverMeanPosSubst`, `silverMeanNonPosSubst`, `not_isPositionalInt_silverMeanNonPos`.

## Source correspondence

Corresponds to `paper-long.tex`:
* `\label{sec: intro}` (lines 126–133): `oneStarTwoStarRep`,
  `oneStarTwoStarRep_strictMono_shortlex`, `not_isPositionalNat_oneStarTwoStarRep`.
* `\label{sec:prelim}` (lines 219–235): `evalPosNat`, `evalPosInt`, `IsPositionalNat`,
  `IsPositionalInt`, `evalTwosComplement`, `repTwosComplement`,
  `isPositionalInt_repTwosComplement`.
* `\label{sec:DT for N and Z}`: `\label{def: DTNS for N}` (`dtRepNat`),
  `\label{tab:DTNS-for-Trib-table}` (`dtRepNat_tribonacci_table`),
  `\label{thm: unique admin for right infinite periodic}`
  (`existsUnique_letterAdmissible_rightPeriodic`),
  `\label{thm: unique admin for left infinite periodic}`
  (`existsUnique_letterAdmissible_leftPeriodic`), `\label{def: DTNS for Z}` (`dtRepIntZero`),
  `\label{tab:DTNS silver mean}` (`silverMeanPosSubst`, `silverMeanNonPosSubst`,
  `not_isPositionalInt_silverMeanNonPos`).
* `\label{sec:DT for N and Z with various residues}`:
  `\label{thm: unique admin for right infinite periodic len r}`
  (`existsUnique_letterAdmissible_rightPeriodic_modEq`),
  `\label{thm: unique admin for left infinite periodic len r}`
  (`existsUnique_letterAdmissible_leftPeriodic_modEq`),
  `\label{def: DTNS for Z equiv r mod p}` (`dtRepInt`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04487

/-! ### 1. Positional Numeration Systems over `ℕ` and `ℤ` -/

section Positional

/-- Positional evaluation of a digit word `w = [w_{k-1}, ..., w_0]` over `ℕ` with weight
sequence `U : ℕ → ℕ`, computing `∑_{i=0}^{k-1} w_i * U i`. -/
def evalPosNat (U : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: w => d * U w.length + evalPosNat U w

/-- Definitional unfolding of `evalPosNat`. -/
theorem evalPosNat_def (U : ℕ → ℕ) (w : List ℕ) :
    evalPosNat U w = match w with
      | [] => 0
      | d :: w' => d * U w'.length + evalPosNat U w' := by cases w <;> rfl

/-- Positional evaluation of the empty word over `ℕ` is `0`. -/
@[simp, grind =] theorem evalPosNat_nil (U : ℕ → ℕ) : evalPosNat U [] = 0 := rfl

/-- Positional evaluation of `d :: w` adds `d * U w.length` to `evalPosNat U w`. -/
@[simp, grind =] theorem evalPosNat_cons (U : ℕ → ℕ) (d : ℕ) (w : List ℕ) :
    evalPosNat U (d :: w) = d * U w.length + evalPosNat U w := rfl

/-- Positional evaluation of a concatenation `u ++ v` shifts weights on `u` by `v.length`. -/
@[simp] theorem evalPosNat_append (U : ℕ → ℕ) (u v : List ℕ) :
    evalPosNat U (u ++ v) = evalPosNat (fun i ↦ U (i + v.length)) u + evalPosNat U v := by
  induction u with
  | nil => simp
  | cons d u ih => simp only [List.cons_append, evalPosNat_cons, List.length_append, ih]; omega

/-- Positional evaluation of a word of `k` zeros is `0`. -/
@[simp] theorem evalPosNat_replicate_zero (U : ℕ → ℕ) (k : ℕ) :
    evalPosNat U (List.replicate k 0) = 0 := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

/-- Positional evaluation over `ℕ` expressed as a `Fin w.length` sum from least to most
significant digit. -/
theorem evalPosNat_eq_sum (U : ℕ → ℕ) (w : List ℕ) :
    evalPosNat U w = ∑ i : Fin w.length, w[w.length - 1 - i.1] * U i.1 := by
  induction w with
  | nil => simp
  | cons d u ih =>
    simp only [evalPosNat_cons, List.length_cons, ih]
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel,
      Nat.sub_self, List.getElem_cons_zero]
    rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    rw [List.getElem_cons]; split_ifs with h0
    · have := i.isLt; omega
    · congr 1; have := i.isLt; omega

/-- Positional evaluation of a digit word `w = [w_{k-1}, ..., w_0]` over `ℤ` with weight
sequences `U V : ℕ → ℕ`, computing `∑_{i=0}^{k-2} w_i * U i - w_{k-1} * V (k - 1)` (and `0` on
`[]`). -/
def evalPosInt (U V : ℕ → ℕ) : List ℕ → ℤ
  | [] => 0
  | d :: w => (evalPosNat U w : ℤ) - (d : ℤ) * (V w.length : ℤ)

/-- Definitional unfolding of `evalPosInt`. -/
theorem evalPosInt_def (U V : ℕ → ℕ) (w : List ℕ) :
    evalPosInt U V w = match w with
      | [] => 0
      | d :: w' => (evalPosNat U w' : ℤ) - (d : ℤ) * (V w'.length : ℤ) := by cases w <;> rfl

/-- Positional evaluation of the empty word over `ℤ` is `0`. -/
@[simp, grind =] theorem evalPosInt_nil (U V : ℕ → ℕ) : evalPosInt U V [] = 0 := rfl

/-- Positional evaluation of `d :: w` over `ℤ` equals `(evalPosNat U w : ℤ) - d * V w.length`. -/
@[simp, grind =] theorem evalPosInt_cons (U V : ℕ → ℕ) (d : ℕ) (w : List ℕ) :
    evalPosInt U V (d :: w) = (evalPosNat U w : ℤ) - (d : ℤ) * (V w.length : ℤ) := rfl

/-- A leading `0` digit yields the nonnegative positional evaluation of the tail. -/
theorem evalPosInt_zero_cons (U V : ℕ → ℕ) (w : List ℕ) :
    evalPosInt U V (0 :: w) = (evalPosNat U w : ℤ) := by simp

/-- A leading `1` digit subtracts `V w.length` from the positional evaluation of the tail. -/
theorem evalPosInt_one_cons (U V : ℕ → ℕ) (w : List ℕ) :
    evalPosInt U V (1 :: w) = (evalPosNat U w : ℤ) - (V w.length : ℤ) := by simp

/-- Positional evaluation of a nonempty word `w` over `ℤ` as a sum over lower positions minus the
leading term `w[0] * V (w.length - 1)`. -/
theorem evalPosInt_eq_sum_sub (U V : ℕ → ℕ) (w : List ℕ) (hw : 1 ≤ w.length) :
    evalPosInt U V w =
      (∑ i : Fin (w.length - 1), (w[w.length - 1 - i.1] : ℤ) * (U i.1 : ℤ)) -
        (w[0] : ℤ) * (V (w.length - 1) : ℤ) := by
  cases w with
  | nil => simp at hw
  | cons d u =>
    simp only [evalPosInt_cons, List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero,
      evalPosNat_eq_sum, Nat.cast_sum, Nat.cast_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
    rw [List.getElem_cons]; split_ifs with h0
    · have := i.isLt; omega
    · congr 1; have := i.isLt; omega

/-- A representation map `rep : ℕ → List ℕ` is positional over `ℕ` if its digits are bounded and
there exists a weight sequence `U : ℕ → ℕ` with `evalPosNat U (rep n) = n` for all `n : ℕ`. -/
def IsPositionalNat (rep : ℕ → List ℕ) : Prop :=
  (∃ c : ℕ, ∀ n : ℕ, ∀ d ∈ rep n, d ≤ c) ∧ ∃ U : ℕ → ℕ, ∀ n : ℕ, evalPosNat U (rep n) = n

/-- Definitional unfolding of `IsPositionalNat`. -/
theorem isPositionalNat_def (rep : ℕ → List ℕ) :
    IsPositionalNat rep =
      ((∃ c : ℕ, ∀ n : ℕ, ∀ d ∈ rep n, d ≤ c) ∧
        ∃ U : ℕ → ℕ, ∀ n : ℕ, evalPosNat U (rep n) = n) := rfl

/-- Equivalence characterizing `IsPositionalNat`. -/
@[simp, grind =] theorem isPositionalNat_iff {rep : ℕ → List ℕ} :
    IsPositionalNat rep ↔
      (∃ c : ℕ, ∀ n : ℕ, ∀ d ∈ rep n, d ≤ c) ∧
        ∃ U : ℕ → ℕ, ∀ n : ℕ, evalPosNat U (rep n) = n := Iff.rfl

/-- A representation map `rep : ℤ → List ℕ` is positional over `ℤ` if its digits are bounded and
there exist weight sequences `U V : ℕ → ℕ` with `evalPosInt U V (rep n) = n` for all `n : ℤ`. -/
def IsPositionalInt (rep : ℤ → List ℕ) : Prop :=
  (∃ c : ℕ, ∀ n : ℤ, ∀ d ∈ rep n, d ≤ c) ∧ ∃ U V : ℕ → ℕ, ∀ n : ℤ, evalPosInt U V (rep n) = n

/-- Definitional unfolding of `IsPositionalInt`. -/
theorem isPositionalInt_def (rep : ℤ → List ℕ) :
    IsPositionalInt rep =
      ((∃ c : ℕ, ∀ n : ℤ, ∀ d ∈ rep n, d ≤ c) ∧
        ∃ U V : ℕ → ℕ, ∀ n : ℤ, evalPosInt U V (rep n) = n) := rfl

/-- Equivalence characterizing `IsPositionalInt`. -/
@[simp, grind =] theorem isPositionalInt_iff {rep : ℤ → List ℕ} :
    IsPositionalInt rep ↔
      (∃ c : ℕ, ∀ n : ℤ, ∀ d ∈ rep n, d ≤ c) ∧
        ∃ U V : ℕ → ℕ, ∀ n : ℤ, evalPosInt U V (rep n) = n := Iff.rfl

private lemma tri_succ (k : ℕ) : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide)]

/-- Every `n : ℕ` lies strictly below the triangular number `(m + 1) * (m + 2) / 2` for `m = n`. -/
theorem exists_tri_gt (n : ℕ) : ∃ m : ℕ, n < (m + 1) * (m + 2) / 2 := by
  refine ⟨n, ?_⟩; have h : 2 * n + 1 < (n + 1) * (n + 2) := by nlinarith
  omega

/-- Genealogical enumeration `ℕ → List ℕ` of the language `1* 2*` over `{1, 2}`:
`[], [1], [2], [1, 1], [1, 2], [2, 2], [1, 1, 1], ...`. -/
noncomputable def oneStarTwoStarRep (n : ℕ) : List ℕ :=
  let k := Nat.find (exists_tri_gt n)
  let r := n - k * (k + 1) / 2
  List.replicate (k - r) 1 ++ List.replicate r 2

private lemma find_tri_eq {k r : ℕ} (hr : r ≤ k)
    (hex : ∃ m : ℕ, k * (k + 1) / 2 + r < (m + 1) * (m + 2) / 2) :
    Nat.find hex = k := by
  refine (Nat.find_eq_iff hex).2 ⟨by rw [← tri_succ]; omega, fun j hj ↦ ?_⟩
  have hmul : (j + 1) * (j + 2) ≤ k * (k + 1) := Nat.mul_le_mul (show j + 1 ≤ k from hj) (by omega)
  have hdiv : (j + 1) * (j + 2) / 2 ≤ k * (k + 1) / 2 := Nat.div_le_div_right (c := 2) hmul
  omega

/-- Closed form of `oneStarTwoStarRep` at index `k * (k + 1) / 2 + r` for `r ≤ k`. -/
theorem oneStarTwoStarRep_eq (k r : ℕ) (hr : r ≤ k) :
    oneStarTwoStarRep (k * (k + 1) / 2 + r) = List.replicate (k - r) 1 ++ List.replicate r 2 := by
  dsimp only [oneStarTwoStarRep]; rw [find_tri_eq hr, Nat.add_sub_cancel_left]

/-- Benchmark values of `oneStarTwoStarRep` at `0`, `3`, and `5`. -/
theorem oneStarTwoStarRep_values :
    oneStarTwoStarRep 0 = [] ∧ oneStarTwoStarRep 3 = [1, 1] ∧ oneStarTwoStarRep 5 = [2, 2] :=
  ⟨by simpa using oneStarTwoStarRep_eq 0 0 le_rfl,
   by simpa using oneStarTwoStarRep_eq 2 0 (by decide),
   by simpa using oneStarTwoStarRep_eq 2 2 le_rfl⟩

private lemma exists_tri_decomp (n : ℕ) : ∃ k r : ℕ, r ≤ k ∧ n = k * (k + 1) / 2 + r := by
  let k := Nat.find (exists_tri_gt n)
  have hlt : n < (k + 1) * (k + 2) / 2 := Nat.find_spec (exists_tri_gt n)
  have hle : k * (k + 1) / 2 ≤ n := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hmin : ¬ n < (k - 1 + 1) * (k - 1 + 2) / 2 :=
        Nat.find_min (exists_tri_gt n) (show k - 1 < k by omega)
      have hsucc : k - 1 + 2 = k + 1 := by omega
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hsucc] at hmin; omega
  refine ⟨k, n - k * (k + 1) / 2, ?_, (Nat.add_sub_of_le hle).symm⟩
  rw [← tri_succ] at hlt; omega

/-- Every value of `oneStarTwoStarRep` has the form `List.replicate a 1 ++ List.replicate b 2`, and
every such word appears in its range. -/
theorem range_oneStarTwoStarRep :
    Set.range oneStarTwoStarRep =
      {w : List ℕ | ∃ a b : ℕ, w = List.replicate a 1 ++ List.replicate b 2} := by
  ext w; refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩; obtain ⟨k, r, hr, rfl⟩ := exists_tri_decomp n
    exact ⟨k - r, r, oneStarTwoStarRep_eq k r hr⟩
  · rintro ⟨a, b, rfl⟩; refine ⟨(a + b) * (a + b + 1) / 2 + b, ?_⟩
    rw [oneStarTwoStarRep_eq (a + b) b (Nat.le_add_left b a), Nat.add_sub_cancel]

private lemma lex_replicate_one_two {k r₁ r₂ : ℕ} (hr₁ : r₁ ≤ k) (hr₂ : r₂ ≤ k) (hlt : r₁ < r₂) :
    List.Lex (· < ·) (List.replicate (k - r₁) 1 ++ List.replicate r₁ 2)
      (List.replicate (k - r₂) 1 ++ List.replicate r₂ 2) := by
  rw [show k - r₁ = (k - r₂) + (r₂ - r₁) by omega, List.replicate_add, List.append_assoc]
  refine List.Lex.append_left (· < ·) ?_ _
  rw [← Nat.sub_add_cancel (by omega : 0 < r₂ - r₁), List.replicate_succ,
    ← Nat.sub_add_cancel (by omega : 0 < r₂), List.replicate_succ]
  exact List.Lex.rel (by decide)

/-- The enumeration `oneStarTwoStarRep` is strictly monotone in shortlex (genealogical) order. -/
theorem oneStarTwoStarRep_strictMono_shortlex :
    ∀ ⦃m n : ℕ⦄, m < n → List.Shortlex (· < ·) (oneStarTwoStarRep m) (oneStarTwoStarRep n) := by
  intro m n hmn
  obtain ⟨k₁, r₁, hr₁, rfl⟩ := exists_tri_decomp m
  obtain ⟨k₂, r₂, hr₂, rfl⟩ := exists_tri_decomp n
  rw [oneStarTwoStarRep_eq k₁ r₁ hr₁, oneStarTwoStarRep_eq k₂ r₂ hr₂]
  have hk₁₂ : k₁ ≤ k₂ := by
    by_contra hgt
    have hmul : (k₂ + 1) * (k₂ + 2) ≤ k₁ * (k₁ + 1) :=
      Nat.mul_le_mul (show k₂ + 1 ≤ k₁ by omega) (by omega)
    have hdiv := Nat.div_le_div_right (c := 2) hmul
    rw [← tri_succ] at hdiv; omega
  rcases lt_or_eq_of_le hk₁₂ with hk_lt | rfl
  · exact List.Shortlex.of_length_lt (by simp; omega)
  · exact List.Shortlex.of_lex (by simp; omega) (lex_replicate_one_two hr₁ hr₂ (by omega))

/-- The genealogical numeration system for `1* 2*` is not positional over `ℕ`. -/
theorem not_isPositionalNat_oneStarTwoStarRep : ¬ IsPositionalNat oneStarTwoStarRep := by
  rintro ⟨_, U, hU⟩; have h3 := hU 3; have h5 := hU 5
  rcases oneStarTwoStarRep_values with ⟨_, heq3, heq5⟩
  rw [heq3] at h3; rw [heq5] at h5
  simp only [evalPosNat_cons, evalPosNat_nil, List.length_singleton, List.length_nil] at h3 h5
  omega

/-- Two's complement evaluation over `ℤ` using weights `U_i = V_i = 2^i`. -/
def evalTwosComplement (w : List ℕ) : ℤ := evalPosInt (2 ^ ·) (2 ^ ·) w

/-- Definitional unfolding of `evalTwosComplement`. -/
theorem evalTwosComplement_def (w : List ℕ) :
    evalTwosComplement w = evalPosInt (2 ^ ·) (2 ^ ·) w := rfl

/-- Leading sign-extension `0 :: 0 :: w` does not change two's complement evaluation. -/
@[simp] theorem evalTwosComplement_zero_zero_cons (w : List ℕ) :
    evalTwosComplement (0 :: 0 :: w) = evalTwosComplement (0 :: w) := by simp [evalTwosComplement]

/-- Leading sign-extension `1 :: 1 :: w` does not change two's complement evaluation. -/
@[simp] theorem evalTwosComplement_one_one_cons (w : List ℕ) :
    evalTwosComplement (1 :: 1 :: w) = evalTwosComplement (1 :: w) := by
  simp only [evalTwosComplement, evalPosInt_one_cons, evalPosNat_cons, List.length_cons,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, one_mul, pow_succ']
  ring

private lemma evalPosNat_mul_left (c : ℕ) (U : ℕ → ℕ) (w : List ℕ) :
    evalPosNat (fun i ↦ c * U i) w = c * evalPosNat U w := by
  induction w with | nil => simp | cons x xs ih => simp only [evalPosNat_cons, ih]; ring

private lemma evalPosNat_two_mul (w : List ℕ) :
    evalPosNat (fun i ↦ 2 ^ (i + 1)) w = 2 * evalPosNat (2 ^ ·) w := by
  rw [show (fun i ↦ 2 ^ (i + 1)) = (fun i ↦ 2 * 2 ^ i) from funext fun i ↦ by rw [pow_succ']]
  exact evalPosNat_mul_left 2 (2 ^ ·) w

private lemma evalTwosComplement_append_singleton (w : List ℕ) (hw : w ≠ []) (b : ℕ) :
    evalTwosComplement (w ++ [b]) = 2 * evalTwosComplement w + (b : ℤ) := by
  cases w with
  | nil => contradiction
  | cons d u =>
    simp only [evalTwosComplement, List.cons_append, evalPosInt_cons, evalPosNat_append,
      evalPosNat_cons, evalPosNat_nil, List.length_append, List.length_singleton, add_zero,
      List.length_nil, pow_zero, mul_one, evalPosNat_two_mul]
    push_cast; rw [pow_succ']; ring

/-- Canonical two's complement representation of an integer `n : ℤ` with no redundant leading `00`
or `11` pairs (`0 ↦ []`, `-1 ↦ [1]`, `1 ↦ [0, 1]`, etc.). -/
def repTwosComplement (n : ℤ) : List ℕ :=
  if n = 0 then [] else if n = 1 then [0, 1] else if n = -1 then [1]
  else repTwosComplement (n / 2) ++ [(n % 2).natAbs]
termination_by n.natAbs
decreasing_by omega

private lemma repTwosComplement_zero : repTwosComplement 0 = [] := by rw [repTwosComplement]; simp
private lemma repTwosComplement_one : repTwosComplement 1 = [0, 1] := by
  rw [repTwosComplement]; simp
private lemma repTwosComplement_neg_one : repTwosComplement (-1) = [1] := by
  rw [repTwosComplement]; simp
private lemma repTwosComplement_step {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (hm1 : n ≠ -1) :
    repTwosComplement n = repTwosComplement (n / 2) ++ [(n % 2).natAbs] := by
  conv_lhs => rw [repTwosComplement]; simp [h0, h1, hm1]

private lemma repTwosComplement_ne_nil {n : ℤ} (hn : n ≠ 0) : repTwosComplement n ≠ [] := by
  by_cases h1 : n = 1
  · subst h1; simp [repTwosComplement_one]
  · by_cases hm1 : n = -1
    · subst hm1; simp [repTwosComplement_neg_one]
    · rw [repTwosComplement_step hn h1 hm1]; exact List.append_ne_nil_of_right_ne_nil _ (by simp)

/-- Benchmark values of `repTwosComplement` on `-4 ≤ n ≤ 4`. -/
theorem repTwosComplement_values :
    repTwosComplement (-4) = [1, 0, 0] ∧ repTwosComplement (-3) = [1, 0, 1] ∧
    repTwosComplement (-2) = [1, 0] ∧ repTwosComplement (-1) = [1] ∧
    repTwosComplement 0 = [] ∧ repTwosComplement 1 = [0, 1] ∧
    repTwosComplement 2 = [0, 1, 0] ∧ repTwosComplement 3 = [0, 1, 1] ∧
    repTwosComplement 4 = [0, 1, 0, 0] := by
  have hm2 : repTwosComplement (-2) = [1, 0] := by
    rw [repTwosComplement_step (by decide) (by decide) (by decide)]
    norm_num [repTwosComplement_neg_one]
  have h2 : repTwosComplement 2 = [0, 1, 0] := by
    rw [repTwosComplement_step (by decide) (by decide) (by decide)]
    norm_num [repTwosComplement_one]
  refine ⟨?_, ?_, hm2, repTwosComplement_neg_one, repTwosComplement_zero,
    repTwosComplement_one, h2, ?_, ?_⟩ <;>
  · rw [repTwosComplement_step (by decide) (by decide) (by decide)]
    norm_num [hm2, h2, repTwosComplement_one]

/-- Every digit in `repTwosComplement n` is at most `1`. -/
theorem repTwosComplement_digit_le_one (n : ℤ) : ∀ d ∈ repTwosComplement n, d ≤ 1 := by
  by_cases h0 : n = 0
  · subst h0; simp [repTwosComplement_zero]
  · by_cases h1 : n = 1
    · subst h1; intro d hd; rw [repTwosComplement_one] at hd; simp at hd; omega
    · by_cases hm1 : n = -1
      · subst hm1; intro d hd; rw [repTwosComplement_neg_one] at hd; simp at hd; omega
      · intro d hd; rw [repTwosComplement_step h0 h1 hm1] at hd
        rcases List.mem_append.1 hd with hd₁ | hd₂
        · exact repTwosComplement_digit_le_one (n / 2) d hd₁
        · simp only [List.mem_singleton] at hd₂; omega
termination_by n.natAbs
decreasing_by omega

/-- Two's complement evaluation is a left inverse to `repTwosComplement`. -/
theorem evalTwosComplement_repTwosComplement (n : ℤ) :
    evalTwosComplement (repTwosComplement n) = n := by
  by_cases h0 : n = 0
  · subst h0; rw [repTwosComplement_zero]; rfl
  · by_cases h1 : n = 1
    · subst h1; rw [repTwosComplement_one]; decide
    · by_cases hm1 : n = -1
      · subst hm1; rw [repTwosComplement_neg_one]; decide
      · rw [repTwosComplement_step h0 h1 hm1,
          evalTwosComplement_append_singleton _ (repTwosComplement_ne_nil (by omega)),
          evalTwosComplement_repTwosComplement (n / 2), Int.natCast_natAbs,
          abs_of_nonneg (by omega : 0 ≤ n % 2)]
        omega
termination_by n.natAbs
decreasing_by omega

/-- The two's complement numeration system is positional over `ℤ`. -/
theorem isPositionalInt_repTwosComplement : IsPositionalInt repTwosComplement :=
  ⟨⟨1, repTwosComplement_digit_le_one⟩, (2 ^ ·), (2 ^ ·), evalTwosComplement_repTwosComplement⟩

end Positional

/-! ### 2. Admissible Sequence Concatenation and Top-`p` Block API -/

section AdmissibleBlocks

variable {A : Type*}

/-- The starting letter of a concatenation `bot ++ top` is the starting letter of `bot` starting
from the starting letter of `top`. -/
@[simp, grind =] theorem admissibleHeadLetter_append (a : A) (bot top : List (List A × A)) :
    admissibleHeadLetter a (bot ++ top) =
      admissibleHeadLetter (admissibleHeadLetter a top) bot := by cases bot <;> rfl

/-- Concatenation `bot ++ top` is `a`-admissible if and only if `top` is `a`-admissible and
`bot` is `admissibleHeadLetter a top`-admissible. -/
theorem isLetterAdmissible_append (μ : WordMorphism A) (a : A) (bot top : List (List A × A)) :
    IsLetterAdmissible μ a (bot ++ top) ↔
      IsLetterAdmissible μ a top ∧ IsLetterAdmissible μ (admissibleHeadLetter a top) bot := by
  induction bot with
  | nil => simp
  | cons p rest ih =>
    simp only [List.cons_append, isLetterAdmissible_cons, admissibleHeadLetter_append, ih]; tauto

/-- Evaluation of `bot ++ top` expands `admissibleEval μ top` by `μ^{bot.length}` followed by
`admissibleEval μ bot`. -/
theorem admissibleEval_append (μ : WordMorphism A) (bot top : List (List A × A)) :
    admissibleEval μ (bot ++ top) =
      (μ.pow bot.length).expand (admissibleEval μ top) ++ admissibleEval μ bot := by
  induction bot with
  | nil => simp [WordMorphism.pow_zero]
  | cons p rest ih =>
    simp only [List.cons_append, admissibleEval_cons, ih, WordMorphism.expand_append,
      List.length_cons, μ.pow_succ, WordMorphism.expand_comp, List.append_assoc]

/-- Edge-label digit list of `bot ++ top` is `admissibleDigits top ++ admissibleDigits bot`. -/
@[grind =] theorem admissibleDigits_append (bot top : List (List A × A)) :
    admissibleDigits (bot ++ top) = admissibleDigits top ++ admissibleDigits bot := by
  induction bot with | nil => simp | cons p rest ih => simp [ih]

/-- The top `p` entries `[(m_{k-p}, a_{k-p}), ..., (m_{k-1}, a_{k-1})]` of an admissible
sequence `seq`. -/
def admissibleTopBlock (p : ℕ) (seq : List (List A × A)) : List (List A × A) :=
  seq.drop (seq.length - p)

/-- Definitional unfolding of `admissibleTopBlock`. -/
theorem admissibleTopBlock_def (p : ℕ) (seq : List (List A × A)) :
    admissibleTopBlock p seq = seq.drop (seq.length - p) := rfl

/-- Splitting `seq` into its bottom prefix and its top block of up to `p` entries. -/
theorem take_append_admissibleTopBlock (p : ℕ) (seq : List (List A × A)) :
    seq.take (seq.length - p) ++ admissibleTopBlock p seq = seq :=
  List.take_append_drop (seq.length - p) seq

/-- The length of `admissibleTopBlock p seq` is `min p seq.length`. -/
@[simp, grind =] theorem length_admissibleTopBlock (p : ℕ) (seq : List (List A × A)) :
    (admissibleTopBlock p seq).length = min p seq.length := by
  simp only [admissibleTopBlock, List.length_drop]; omega

/-- When `p ≤ seq.length`, `admissibleTopBlock p seq` has length `p`. -/
theorem length_admissibleTopBlock_of_le {p : ℕ} {seq : List (List A × A)} (hp : p ≤ seq.length) :
    (admissibleTopBlock p seq).length = p := by simp [hp]

/-- When `top.length = p`, the top-`p` block of `bot ++ top` is `top`. -/
@[simp] theorem admissibleTopBlock_append_of_length_eq {p : ℕ} (bot top : List (List A × A))
    (htop : top.length = p) : admissibleTopBlock p (bot ++ top) = top := by
  simp only [admissibleTopBlock, List.length_append, htop, Nat.add_sub_cancel]
  exact List.drop_left' rfl

/-- Concatenation `m_{k-1} m_{k-2} ⋯ m_{k-p}` of the prefix words in the top-`p` block of
`seq`. -/
def admissibleTopConcat (p : ℕ) (seq : List (List A × A)) : List A :=
  ((admissibleTopBlock p seq).reverse).flatMap Prod.fst

/-- Definitional unfolding of `admissibleTopConcat`. -/
theorem admissibleTopConcat_def (p : ℕ) (seq : List (List A × A)) :
    admissibleTopConcat p seq = ((admissibleTopBlock p seq).reverse).flatMap Prod.fst := rfl

/-- `admissibleTopConcat p seq` is empty if and only if every prefix word in the top-`p` block
is empty. -/
theorem admissibleTopConcat_eq_nil_iff (p : ℕ) (seq : List (List A × A)) :
    admissibleTopConcat p seq = [] ↔ ∀ x ∈ admissibleTopBlock p seq, x.1 = [] := by
  simp only [admissibleTopConcat, List.flatMap_eq_nil_iff, List.mem_reverse]

/-- When `p = 1`, `admissibleTopConcat 1 seq` equals `admissibleTopWord seq`. -/
@[simp, grind =] theorem admissibleTopConcat_one (seq : List (List A × A)) :
    admissibleTopConcat 1 seq = admissibleTopWord seq := by
  cases seq using List.reverseRecOn with
  | nil => rfl
  | append_singleton init p =>
    rw [admissibleTopConcat, admissibleTopBlock_append_of_length_eq (p := 1) init [p] rfl,
      admissibleTopWord_append_singleton]; simp

/-- Two `a`-admissible sequences with the same `admissibleDigits` are identical. -/
theorem IsLetterAdmissible.eq_of_admissibleDigits_eq {μ : WordMorphism A} {a : A}
    {seq₁ seq₂ : List (List A × A)} (h₁ : IsLetterAdmissible μ a seq₁)
    (h₂ : IsLetterAdmissible μ a seq₂) (hdig : admissibleDigits seq₁ = admissibleDigits seq₂) :
    seq₁ = seq₂ := by
  induction seq₁ using List.reverseRecOn generalizing a seq₂ with
  | nil => cases seq₂ with | nil => rfl | cons _ _ => simp at hdig
  | append_singleton init₁ p₁ ih =>
    cases seq₂ using List.reverseRecOn with
    | nil => simp at hdig
    | append_singleton init₂ p₂ =>
      obtain ⟨m₁, b₁⟩ := p₁; obtain ⟨m₂, b₂⟩ := p₂
      rw [isLetterAdmissible_append_singleton] at h₁ h₂
      obtain ⟨hpref₁, hinit₁⟩ := h₁; obtain ⟨hpref₂, hinit₂⟩ := h₂
      simp only [admissibleDigits_append_singleton, List.cons.injEq] at hdig
      obtain ⟨hlen_m, hdig_init⟩ := hdig
      have hm_eq : m₁ = m₂ := by
        have hm1 : (μ.mapLetter a).take m₁.length = m₁ := by
          rcases hpref₁ with ⟨s₁, hs₁⟩
          rw [← hs₁, List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length]
        have hm2 : (μ.mapLetter a).take m₁.length = m₂ := by
          rcases hpref₂ with ⟨s₂, hs₂⟩
          rw [← hs₂, List.append_assoc, hlen_m, List.take_append_of_le_length le_rfl,
            List.take_length]
        exact hm1.symm.trans hm2
      have hb_eq : b₁ = b₂ := by
        have hg1 := hpref₁.getElem (by simp : m₁.length < (m₁ ++ [b₁]).length)
        have hg2 := hpref₂.getElem (by simp [hlen_m] : m₁.length < (m₂ ++ [b₂]).length)
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hg1
        rw [List.getElem_append_right (by omega)] at hg2
        simp only [List.getElem_singleton] at hg2; exact hg1.trans hg2.symm
      subst hm_eq hb_eq; rw [ih hinit₁ hinit₂ hdig_init]

private lemma IsNonerasing.admissibleEval_eq_nil_iff {μ : WordMorphism A} (hμ : IsNonerasing μ)
    (seq : List (List A × A)) : admissibleEval μ seq = [] ↔ ∀ x ∈ seq, x.1 = [] := by
  induction seq with
  | nil => simp
  | cons p rest ih =>
    simp only [admissibleEval_cons, List.append_eq_nil_iff, List.mem_cons, forall_eq_or_imp]
    refine ⟨fun ⟨hexp, hp⟩ ↦ ⟨hp, ih.1 (by_contra fun hne ↦ hμ.expand_ne_nil hne hexp)⟩,
      fun ⟨hp, hrest⟩ ↦ by rw [ih.2 hrest, WordMorphism.expand_nil, hp]; exact ⟨rfl, rfl⟩⟩

end AdmissibleBlocks

/-! ### 3. Dumont–Thomas Decomposition Theorems for Periodic Points -/

section PeriodicDecomposition

variable {A : Type*}

private lemma exists_right_unitPad {μ : WordMorphism A} (hμ : IsSubstitution μ) {a : A}
    {p : ℕ} (hsing : [a] <+: μ.iterWord a p) :
    ∃ pad : List (List A × A),
      pad.length = p ∧ IsLetterAdmissible μ a pad ∧ admissibleEval μ pad = [] ∧
        admissibleHeadLetter a pad = a := by
  have hne : ([] : List A) ≠ μ.iterWord a p := fun h ↦ by
    have := hμ.isNonerasing.length_iterWord_pos a p; rw [← h] at this; simp at this
  obtain ⟨pad, ⟨hlen, hadm, heval⟩, _⟩ :=
    hμ.existsUnique_letterAdmissible_of_properPrefix p a List.nil_prefix hne
  have hhead : admissibleHeadLetter a pad = a := by
    have hpr := admissibleEval_append_singleton_prefix_iterWord μ a pad hadm
    rw [heval, hlen, List.nil_append] at hpr
    have h1 := hpr.getElem (by simp : 0 < [admissibleHeadLetter a pad].length)
    have h2 := hsing.getElem (by simp : 0 < [a].length)
    simp only [List.getElem_singleton] at h1 h2; exact h1.trans h2.symm
  exact ⟨pad, hlen, hadm, heval, hhead⟩

private lemma replicate_flatten_rightPad {μ : WordMorphism A} {a : A} {p : ℕ}
    {pad : List (List A × A)} (hlen : pad.length = p) (hadm : IsLetterAdmissible μ a pad)
    (heval : admissibleEval μ pad = []) (hhead : admissibleHeadLetter a pad = a) (m : ℕ) :
    (List.replicate m pad).flatten.length = m * p ∧
      IsLetterAdmissible μ a (List.replicate m pad).flatten ∧
      admissibleEval μ (List.replicate m pad).flatten = [] ∧
      admissibleHeadLetter a (List.replicate m pad).flatten = a := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih_len, ih_adm, ih_eval, ih_head⟩ := ih
    rw [List.replicate_succ, List.flatten_cons]
    exact ⟨by simp [ih_len, hlen, Nat.succ_mul, Nat.add_comm],
      by rw [isLetterAdmissible_append, ih_head]; exact ⟨ih_adm, hadm⟩,
      by rw [admissibleEval_append, ih_eval, WordMorphism.expand_nil, List.nil_append, heval],
      by rw [admissibleHeadLetter_append, ih_head, hhead]⟩

private lemma exists_left_unitSuff {μ : WordMorphism A} (hμ : IsSubstitution μ) {b : A}
    {p : ℕ} (hsuff : [b] <:+ μ.iterWord b p) :
    ∃ pad : List (List A × A),
      pad.length = p ∧ IsLetterAdmissible μ b pad ∧
        admissibleEval μ pad ++ [admissibleHeadLetter b pad] = μ.iterWord b p ∧
        admissibleHeadLetter b pad = b := by
  obtain ⟨pref, hpref_eq⟩ := hsuff
  have hne : pref ≠ μ.iterWord b p := fun h ↦ by
    have := congrArg List.length hpref_eq; rw [h] at this; simp at this
  obtain ⟨pad, ⟨hlen, hadm, heval⟩, _⟩ :=
    hμ.existsUnique_letterAdmissible_of_properPrefix p b ⟨[b], hpref_eq⟩ hne
  have hhead : admissibleHeadLetter b pad = b := by
    have hpr := admissibleEval_append_singleton_prefix_iterWord μ b pad hadm
    rw [heval, hlen, ← hpref_eq] at hpr
    have hg := hpr.getElem (by simp : pref.length < (pref ++ [admissibleHeadLetter b pad]).length)
    simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] using hg
  exact ⟨pad, hlen, hadm, by rw [heval, hhead, hpref_eq], hhead⟩

private lemma replicate_flatten_leftSuff {μ : WordMorphism A} {b : A} {p : ℕ}
    {pad : List (List A × A)} (hlen : pad.length = p) (hadm : IsLetterAdmissible μ b pad)
    (heval : admissibleEval μ pad ++ [b] = μ.iterWord b p) (hhead : admissibleHeadLetter b pad = b)
    (m : ℕ) :
    (List.replicate m pad).flatten.length = m * p ∧
      IsLetterAdmissible μ b (List.replicate m pad).flatten ∧
      admissibleEval μ (List.replicate m pad).flatten ++ [b] = μ.iterWord b (m * p) ∧
      admissibleHeadLetter b (List.replicate m pad).flatten = b := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih_len, ih_adm, ih_eval, ih_head⟩ := ih
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    refine ⟨by simp [ih_len, hlen, Nat.succ_mul],
      by rw [isLetterAdmissible_append, hhead]; exact ⟨hadm, ih_adm⟩, ?_,
      by rw [admissibleHeadLetter_append, hhead, ih_head]⟩
    rw [admissibleEval_append, ih_len, List.append_assoc, ih_eval]
    nth_rw 1 [WordMorphism.iterWord_def]
    rw [← WordMorphism.expand_append, heval, ← iterWord_add, ← Nat.succ_mul]

private lemma add_le_of_lt_of_mod_eq {a b p : ℕ} (hab : a < b) (hmod : a % p = b % p) :
    a + p ≤ b := by
  have ha := Nat.div_add_mod a p; have hb := Nat.div_add_mod b p
  have hdiv : a / p < b / p := by nlinarith
  have hle : p * (a / p + 1) ≤ p * (b / p) := Nat.mul_le_mul_left p hdiv
  rw [Nat.mul_add, Nat.mul_one] at hle; omega

private lemma exists_modEq_iterWord_ge {μ : WordMorphism A} (hne : IsNonerasing μ) {c : A}
    (hc : IsGrowingLetter μ c) {p r : ℕ} (hp : 1 ≤ p) (hr : r < p) (M : ℕ) :
    ∃ k : ℕ, k ≡ r [MOD p] ∧ M ≤ (μ.iterWord c k).length ∧
      (p ≤ k → (μ.iterWord c (k - p)).length < M) := by
  by_cases hM0 : M ≤ (μ.iterWord c r).length
  · exact ⟨r, rfl, hM0, fun hpk ↦ absurd hpk (by omega)⟩
  · have hex : ∃ ℓ : ℕ, M ≤ (μ.iterWord c (ℓ * p + r)).length := by
      obtain ⟨N, hN⟩ := hc.exists_ge M
      exact ⟨N, hN.trans (hne.mono_length_iterWord c
        ((Nat.le_mul_of_pos_right N hp).trans (Nat.le_add_right _ _)))⟩
    let ℓ := Nat.find hex
    have hℓ_ge : M ≤ (μ.iterWord c (ℓ * p + r)).length := Nat.find_spec hex
    have hℓ_pos : 1 ≤ ℓ := by
      by_contra h0
      have h0' : ℓ = 0 := by omega
      rw [h0', Nat.zero_mul, Nat.zero_add] at hℓ_ge; exact hM0 hℓ_ge
    have hℓ_prev : (μ.iterWord c ((ℓ - 1) * p + r)).length < M :=
      lt_of_not_ge (Nat.find_min hex (by omega : ℓ - 1 < ℓ))
    refine ⟨ℓ * p + r, by simp [Nat.ModEq], hℓ_ge, fun _ ↦ ?_⟩
    have hmul : ℓ * p = (ℓ - 1) * p + p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hℓ_pos]
    rwa [show ℓ * p + r - p = (ℓ - 1) * p + r by rw [hmul]; omega]

/-- Dumont–Thomas unique numeration representation modulo `p` for prefixes of right-infinite
periodic points: given a substitution `μ`, a right-infinite periodic point `u` of period `p` with
growing seed `u 0 = a`, a residue `r < p`, and `n : ℕ`, there exists a unique `a`-admissible
sequence `seq` of length `≡ r [MOD p]` whose top `p` prefix words are not all empty when
`p ≤ seq.length` and whose evaluation equals `(μ^r(u))_{[0, n-1]}`. -/
theorem existsUnique_letterAdmissible_rightPeriodic_modEq
    {μ : WordMorphism A} (hμ : IsSubstitution μ) {a : A}
    (ha : IsGrowingLetter μ a) {p : ℕ} {u : ℕ → A} (hu : IsRightPeriodicPt μ p u)
    (hu0 : u 0 = a) {r : ℕ} (hr : r < p) (n : ℕ) :
    ∃! seq : List (List A × A),
      seq.length ≡ r [MOD p] ∧
        IsLetterAdmissible μ a seq ∧
          (p ≤ seq.length → admissibleTopConcat p seq ≠ []) ∧
            List.infPrefix ((expandRightInf μ)^[r] u) n = admissibleEval μ seq := by
  have hne := hμ.isNonerasing
  have hsing : [a] <+: μ.iterWord a p := hu.singleton_prefix_iterWord hne hu0
  have hinf_k : ∀ k : ℕ, k ≡ r [MOD p] →
      List.infPrefix ((expandRightInf μ)^[r] u) (μ.iterWord a k).length = μ.iterWord a k :=
    fun k hkr ↦ hu.infPrefix_iterWord_of_modEq hne hu0 hkr
  obtain ⟨k, hkr, hk_ge, hk_prev⟩ := exists_modEq_iterWord_ge hne ha hu.1 hr (n + 1)
  have hk_lt : n < (μ.iterWord a k).length := by omega
  have hm_pref : List.infPrefix ((expandRightInf μ)^[r] u) n <+: μ.iterWord a k :=
    hinf_k k hkr ▸ List.infPrefix_prefix_of_le hk_lt.le
  have hm_ne : List.infPrefix ((expandRightInf μ)^[r] u) n ≠ μ.iterWord a k := fun h ↦ by
    have := congrArg List.length h; simp only [List.length_infPrefix] at this; omega
  obtain ⟨seq, ⟨hlen_seq, hadm_seq, heval_seq⟩, huniq_seq⟩ :=
    hμ.existsUnique_letterAdmissible_of_properPrefix k a hm_pref hm_ne
  have htop_nz : p ≤ seq.length → admissibleTopConcat p seq ≠ [] := by
    intro hpk hnil; rw [hlen_seq] at hpk
    let bot := seq.take (seq.length - p); let top := admissibleTopBlock p seq
    have hsplit : bot ++ top = seq := take_append_admissibleTopBlock p seq
    obtain ⟨hadm_top, hadm_bot⟩ := (isLetterAdmissible_append μ a bot top).1 (hsplit ▸ hadm_seq)
    have htop_len : top.length = p := length_admissibleTopBlock_of_le (hlen_seq.symm ▸ hpk)
    have heval_top : admissibleEval μ top = [] :=
      (hne.admissibleEval_eq_nil_iff top).2 ((admissibleTopConcat_eq_nil_iff p seq).1 hnil)
    have hhead_top : admissibleHeadLetter a top = a := by
      have hpr := admissibleEval_append_singleton_prefix_iterWord μ a top hadm_top
      rw [heval_top, htop_len, List.nil_append] at hpr
      have h1 := hpr.getElem (by simp : 0 < [admissibleHeadLetter a top].length)
      have h2 := hsing.getElem (by simp : 0 < [a].length)
      simp only [List.getElem_singleton] at h1 h2; exact h1.trans h2.symm
    rw [hhead_top] at hadm_bot
    have heval_bot : admissibleEval μ bot = List.infPrefix ((expandRightInf μ)^[r] u) n := by
      have he := congrArg (admissibleEval μ) hsplit
      rw [admissibleEval_append, heval_top, WordMorphism.expand_nil, List.nil_append] at he
      exact he.trans heval_seq
    have hlt_bot := admissibleEval_length_lt_iterWord μ a hadm_bot
    rw [heval_bot, show bot.length = k - p by simp [bot, hlen_seq],
      List.length_infPrefix] at hlt_bot
    have := hk_prev hpk; omega
  refine ⟨seq, ⟨hlen_seq.symm ▸ hkr, hadm_seq, htop_nz, heval_seq.symm⟩, ?_⟩
  intro seq' ⟨hkr', hadm', htop', heval'⟩
  have hmod_eq : seq'.length % p = k % p :=
    (hkr' : seq'.length % p = r % p).trans (hkr : k % p = r % p).symm
  rcases lt_trichotomy seq'.length k with hlt' | heq' | hgt'
  · exfalso; have hstep := add_le_of_lt_of_mod_eq hlt' hmod_eq
    have hlt_eval := admissibleEval_length_lt_iterWord μ a hadm'
    have hmono : (μ.iterWord a seq'.length).length ≤ (μ.iterWord a (k - p)).length :=
      hne.mono_length_iterWord a (by omega)
    have hlen' := congrArg List.length heval'; simp only [List.length_infPrefix] at hlen'
    have := hk_prev (by omega); omega
  · exact huniq_seq seq' ⟨heq', hadm', heval'.symm⟩
  · exfalso; have hstep := add_le_of_lt_of_mod_eq hgt' hmod_eq.symm
    have hdiv : p ∣ seq'.length - k := Int.natCast_dvd_natCast.1 (by
      simpa [Int.natCast_sub hgt'.le] using
        Nat.modEq_iff_dvd.1 (by rw [Nat.ModEq, hmod_eq] : k ≡ seq'.length [MOD p]))
    obtain ⟨m, hm⟩ := hdiv
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.mul_zero] at hm; omega
    obtain ⟨pad, hpad_len, hpad_adm, hpad_eval, hpad_head⟩ := exists_right_unitPad hμ hsing
    obtain ⟨hfp_len, hfp_adm, hfp_eval, hfp_head⟩ :=
      replicate_flatten_rightPad hpad_len hpad_adm hpad_eval hpad_head m
    have hlen_full : (seq ++ (List.replicate m pad).flatten).length = seq'.length := by
      rw [List.length_append, hlen_seq, hfp_len]; rw [Nat.mul_comm] at hm; omega
    have hadm_full : IsLetterAdmissible μ a (seq ++ (List.replicate m pad).flatten) := by
      rw [isLetterAdmissible_append, hfp_head]; exact ⟨hfp_adm, hadm_seq⟩
    have heval_full : admissibleEval μ (seq ++ (List.replicate m pad).flatten) =
        List.infPrefix ((expandRightInf μ)^[r] u) n := by
      rw [admissibleEval_append, hfp_eval, WordMorphism.expand_nil, List.nil_append, heval_seq]
    have hk'_lt : n < (μ.iterWord a seq'.length).length :=
      lt_of_lt_of_le hk_lt (hne.mono_length_iterWord a hgt'.le)
    have hm_ne' : List.infPrefix ((expandRightInf μ)^[r] u) n ≠ μ.iterWord a seq'.length :=
      fun h ↦ by have := congrArg List.length h; simp only [List.length_infPrefix] at this; omega
    obtain ⟨_, _, huniq'⟩ := hμ.existsUnique_letterAdmissible_of_properPrefix seq'.length a
      (hinf_k seq'.length hkr' ▸ List.infPrefix_prefix_of_le hk'_lt.le) hm_ne'
    have heq_full : seq' = seq ++ (List.replicate m pad).flatten :=
      (huniq' seq' ⟨rfl, hadm', heval'.symm⟩).trans
        (huniq' _ ⟨hlen_full, hadm_full, heval_full⟩).symm
    have htop_block_eq : admissibleTopBlock p (seq ++ (List.replicate m pad).flatten) = pad := by
      rw [show m = (m - 1) + 1 by omega, List.replicate_succ', List.flatten_append,
        List.flatten_singleton, ← List.append_assoc]
      exact admissibleTopBlock_append_of_length_eq _ pad hpad_len
    have htop_nil : admissibleTopConcat p seq' = [] := by
      rw [heq_full, admissibleTopConcat_eq_nil_iff, htop_block_eq]
      exact (hne.admissibleEval_eq_nil_iff pad).1 hpad_eval
    exact htop' (by omega) htop_nil

/-- Dumont–Thomas unique numeration representation for prefixes of right-infinite periodic
points (`r = 0`, `1 ≤ n`). -/
theorem existsUnique_letterAdmissible_rightPeriodic
    {μ : WordMorphism A} (hμ : IsSubstitution μ) {a : A}
    (ha : IsGrowingLetter μ a) {p : ℕ} {u : ℕ → A} (hu : IsRightPeriodicPt μ p u)
    (hu0 : u 0 = a) {n : ℕ} (hn : 1 ≤ n) :
    ∃! seq : List (List A × A),
      p ∣ seq.length ∧ p ≤ seq.length ∧ IsLetterAdmissible μ a seq ∧
        admissibleTopConcat p seq ≠ [] ∧ List.infPrefix u n = admissibleEval μ seq := by
  obtain ⟨seq, ⟨hmod, hadm, htop, heval⟩, huniq⟩ :=
    existsUnique_letterAdmissible_rightPeriodic_modEq hμ ha hu hu0 hu.1 n
  simp only [Function.iterate_zero_apply] at heval huniq
  have hdvd : p ∣ seq.length := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
  have hne_nil : seq ≠ [] := fun h ↦ by
    rw [h, admissibleEval_nil] at heval
    have := congrArg List.length heval; simp only [List.length_infPrefix, List.length_nil] at this
    omega
  have hp_le : p ≤ seq.length := Nat.le_of_dvd (List.length_pos_of_ne_nil hne_nil) hdvd
  refine ⟨seq, ⟨hdvd, hp_le, hadm, htop hp_le, heval⟩, ?_⟩
  intro seq' ⟨hdvd', _, hadm', htop', heval'⟩
  exact huniq seq' ⟨Nat.modEq_zero_iff_dvd.2 hdvd', hadm', fun _ ↦ htop', heval'⟩

/-- Dumont–Thomas unique numeration representation modulo `p` for left-infinite periodic
points: given a substitution `μ`, a left-infinite periodic point `u` of period `p` with growing
seed `u(-1) = b`, a residue `r < p`, and `n ≤ -1`, there exists a unique `b`-admissible
sequence `seq` of length `≡ r [MOD p]` satisfying the non-full-image condition when
`p ≤ seq.length` and matching the left interval `[-|μ^k(b)|, n - 1]` of
`(expandLeftInf μ)^[r] u`. -/
theorem existsUnique_letterAdmissible_leftPeriodic_modEq
    {μ : WordMorphism A} (hμ : IsSubstitution μ) {b : A}
    (hb : IsGrowingLetter μ b) {p : ℕ} {u : LeftInfWord A}
    (hu : IsLeftPeriodicPt μ p u) (hub : u ⟨-1, by omega⟩ = b)
    {r : ℕ} (hr : r < p) {n : ℤ} (hn : n ≤ -1) :
    ∃! seq : List (List A × A),
      seq.length ≡ r [MOD p] ∧
        IsLetterAdmissible μ b seq ∧
          (p ≤ seq.length →
            admissibleEval μ (admissibleTopBlock p seq) ++
              [admissibleHeadLetter b (admissibleTopBlock p seq)] ≠ μ.iterWord b p) ∧
            ∃ _hbound : -((μ.iterWord b seq.length).length : ℤ) ≤ n,
              leftInterval ((expandLeftInf μ)^[r] u)
                (-((μ.iterWord b seq.length).length : ℤ)) (n - 1) (by omega) =
                  admissibleEval μ seq := by
  have hne := hμ.isNonerasing
  have hsuff : [b] <:+ μ.iterWord b p := hu.singleton_suffix_iterWord hne hub
  have hsuff_k : ∀ k : ℕ, k ≡ r [MOD p] →
      leftSuffix ((expandLeftInf μ)^[r] u) (μ.iterWord b k).length = μ.iterWord b k :=
    fun k hkr ↦ hu.leftSuffix_iterWord_of_modEq hne hub hkr
  obtain ⟨k, hkr, hk_ge, hk_prev⟩ := exists_modEq_iterWord_ge hne hb hu.1 hr (-n).toNat
  have hk_bound : -((μ.iterWord b k).length : ℤ) ≤ n := by omega
  let vr := (expandLeftInf μ)^[r] u
  let m := leftInterval vr (-((μ.iterWord b k).length : ℤ)) (n - 1) (by omega)
  have hm_take : m = (μ.iterWord b k).take (((μ.iterWord b k).length : ℤ) + n).toNat := by
    dsimp only [m, vr]
    rw [leftInterval_neg_eq_take_leftSuffix vr (μ.iterWord b k).length hn hk_bound, hsuff_k k hkr]
  have hm_len : m.length = (((μ.iterWord b k).length : ℤ) + n).toNat :=
    length_leftInterval_neg vr (μ.iterWord b k).length hn hk_bound
  have hm_ne : m ≠ μ.iterWord b k := fun h ↦ by
    have := congrArg List.length h; rw [hm_len] at this; omega
  obtain ⟨seq, ⟨hlen_seq, hadm_seq, heval_seq⟩, huniq_seq⟩ :=
    hμ.existsUnique_letterAdmissible_of_properPrefix k b (hm_take ▸ List.take_prefix _ _) hm_ne
  have htop_neq : p ≤ seq.length →
      admissibleEval μ (admissibleTopBlock p seq) ++
        [admissibleHeadLetter b (admissibleTopBlock p seq)] ≠ μ.iterWord b p := by
    intro hpk heq_full; rw [hlen_seq] at hpk
    let bot := seq.take (seq.length - p); let top := admissibleTopBlock p seq
    have hsplit : bot ++ top = seq := take_append_admissibleTopBlock p seq
    have hhead_top : admissibleHeadLetter b top = b := by
      have hlast1 := congrArg List.getLast? heq_full; rw [List.getLast?_concat] at hlast1
      obtain ⟨pref, hpref⟩ := hsuff
      exact Option.some.inj (hlast1.trans (by rw [← hpref, List.getLast?_concat]))
    have heval_exp : (μ.pow (k - p)).expand (admissibleEval μ top) ++ μ.iterWord b (k - p) =
        μ.iterWord b k := by
      have hpow := congrArg (μ.pow (k - p)).expand heq_full
      rw [WordMorphism.expand_append, WordMorphism.expand_singleton,
        ← WordMorphism.iterWord_eq_mapLetter_pow, hhead_top] at hpow
      change (μ.pow (k - p)).expand (admissibleEval μ top) ++ μ.iterWord b (k - p) =
        (μ.pow (k - p)).expand (μ.iterWord b p) at hpow
      rwa [← iterWord_add, Nat.sub_add_cancel hpk] at hpow
    have hlen_exp : ((μ.pow (k - p)).expand (admissibleEval μ top)).length =
        (μ.iterWord b k).length - (μ.iterWord b (k - p)).length := by
      have := congrArg List.length heval_exp; rw [List.length_append] at this; omega
    have hm_ge : (μ.iterWord b k).length - (μ.iterWord b (k - p)).length ≤ m.length := by
      have he := congrArg (List.length ∘ admissibleEval μ) hsplit
      simp only [Function.comp_apply] at he
      rw [admissibleEval_append, show bot.length = k - p by simp [bot, hlen_seq],
        List.length_append, heval_seq] at he
      rw [← he, hlen_exp]; omega
    have := hk_prev hpk; omega
  refine ⟨seq, ⟨hlen_seq.symm ▸ hkr, hadm_seq, htop_neq, hlen_seq.symm ▸ hk_bound,
    by simpa only [hlen_seq] using heval_seq.symm⟩, ?_⟩
  intro seq' ⟨hkr', hadm', htop', hbound', heval'⟩
  have hmod_eq : seq'.length % p = k % p :=
    (hkr' : seq'.length % p = r % p).trans (hkr : k % p = r % p).symm
  rcases lt_trichotomy seq'.length k with hlt' | heq' | hgt'
  · exfalso; have hstep := add_le_of_lt_of_mod_eq hlt' hmod_eq
    have hmono : (μ.iterWord b seq'.length).length ≤ (μ.iterWord b (k - p)).length :=
      hne.mono_length_iterWord b (by omega)
    have := hk_prev (by omega); omega
  · exact huniq_seq seq' ⟨heq', hadm', heval'.symm.trans (by congr 2; rw [heq'])⟩
  · exfalso; have hstep := add_le_of_lt_of_mod_eq hgt' hmod_eq.symm
    have hdiv : p ∣ seq'.length - k := Int.natCast_dvd_natCast.1 (by
      simpa [Int.natCast_sub hgt'.le] using
        Nat.modEq_iff_dvd.1 (by rw [Nat.ModEq, hmod_eq] : k ≡ seq'.length [MOD p]))
    obtain ⟨m₀, hm₀⟩ := hdiv
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra h0
      have hm₀0 : m₀ = 0 := by omega
      rw [hm₀0, Nat.mul_zero] at hm₀; omega
    obtain ⟨pad, hpad_len, hpad_adm, hpad_eval, hpad_head⟩ := exists_left_unitSuff hμ hsuff
    have hpad_eval' : admissibleEval μ pad ++ [b] = μ.iterWord b p := by
      calc admissibleEval μ pad ++ [b]
          = admissibleEval μ pad ++ [admissibleHeadLetter b pad] := by rw [hpad_head]
        _ = μ.iterWord b p := hpad_eval
    obtain ⟨hfp_len, hfp_adm, hfp_eval, hfp_head⟩ :=
      replicate_flatten_leftSuff hpad_len hpad_adm hpad_eval' hpad_head m₀
    have hlen_full : (seq ++ (List.replicate m₀ pad).flatten).length = seq'.length := by
      rw [List.length_append, hlen_seq, hfp_len]; rw [Nat.mul_comm] at hm₀; omega
    have hadm_full : IsLetterAdmissible μ b (seq ++ (List.replicate m₀ pad).flatten) := by
      rw [isLetterAdmissible_append, hfp_head]; exact ⟨hfp_adm, hadm_seq⟩
    have hiter_split : (μ.pow k).expand (admissibleEval μ (List.replicate m₀ pad).flatten) ++
        μ.iterWord b k = μ.iterWord b seq'.length := by
      have h1 := congrArg (μ.pow k).expand hfp_eval
      rw [WordMorphism.expand_append, WordMorphism.expand_singleton,
        ← WordMorphism.iterWord_eq_mapLetter_pow] at h1
      change (μ.pow k).expand _ ++ μ.iterWord b k = (μ.pow k).expand (μ.iterWord b (m₀ * p)) at h1
      rwa [← iterWord_add, show k + m₀ * p = seq'.length by rw [Nat.mul_comm] at hm₀; omega] at h1
    have htake_full : (μ.iterWord b seq'.length).take
        (((μ.iterWord b seq'.length).length : ℤ) + n).toNat =
        admissibleEval μ (seq ++ (List.replicate m₀ pad).flatten) := by
      have hlen_w : ((μ.pow k).expand (admissibleEval μ (List.replicate m₀ pad).flatten)).length =
          (μ.iterWord b seq'.length).length - (μ.iterWord b k).length := by
        have := congrArg List.length hiter_split; rw [List.length_append] at this; omega
      have hle_len : (μ.iterWord b k).length ≤ (μ.iterWord b seq'.length).length :=
        hne.mono_length_iterWord b hgt'.le
      have htake_split :
          ((μ.pow k).expand (admissibleEval μ (List.replicate m₀ pad).flatten)).length + m.length =
            (((μ.iterWord b seq'.length).length : ℤ) + n).toNat := by rw [hlen_w, hm_len]; omega
      rw [← htake_split, ← hiter_split, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, hm_len, ← hm_take, admissibleEval_append, hlen_seq, heval_seq]
    have hk'_bound : -((μ.iterWord b seq'.length).length : ℤ) ≤ n := by
      have hle : (μ.iterWord b k).length ≤ (μ.iterWord b seq'.length).length :=
        hne.mono_length_iterWord b hgt'.le
      omega
    have heval_full : admissibleEval μ (seq ++ (List.replicate m₀ pad).flatten) =
        leftInterval vr (-((μ.iterWord b seq'.length).length : ℤ)) (n - 1) (by omega) := by
      rw [leftInterval_neg_eq_take_leftSuffix vr _ hn hk'_bound, hsuff_k seq'.length hkr',
        htake_full]
    have hm_ne' : leftInterval vr (-((μ.iterWord b seq'.length).length : ℤ)) (n - 1) (by omega) ≠
        μ.iterWord b seq'.length := fun h ↦ by
      have := congrArg List.length h
      rw [length_leftInterval_neg vr (μ.iterWord b seq'.length).length hn hbound'] at this; omega
    obtain ⟨_, _, huniq'⟩ := hμ.existsUnique_letterAdmissible_of_properPrefix seq'.length b
      (by rw [← heval_full, ← htake_full]; exact List.take_prefix _ _) hm_ne'
    have heq_full : seq' = seq ++ (List.replicate m₀ pad).flatten :=
      (huniq' seq' ⟨rfl, hadm', heval'.symm⟩).trans
        (huniq' _ ⟨hlen_full, hadm_full, heval_full⟩).symm
    have htop_block_eq : admissibleTopBlock p (seq ++ (List.replicate m₀ pad).flatten) = pad := by
      rw [show m₀ = (m₀ - 1) + 1 by omega, List.replicate_succ', List.flatten_append,
        List.flatten_singleton, ← List.append_assoc]
      exact admissibleTopBlock_append_of_length_eq _ pad hpad_len
    apply htop' (by omega); rw [heq_full, htop_block_eq, hpad_head]; exact hpad_eval'

/-- Dumont–Thomas unique numeration representation for left-infinite periodic points (`r = 0`,
`n ≤ -2`). -/
theorem existsUnique_letterAdmissible_leftPeriodic
    {μ : WordMorphism A} (hμ : IsSubstitution μ) {b : A}
    (hb : IsGrowingLetter μ b) {p : ℕ} {u : LeftInfWord A}
    (hu : IsLeftPeriodicPt μ p u) (hub : u ⟨-1, by omega⟩ = b)
    {n : ℤ} (hn : n ≤ -2) :
    ∃! seq : List (List A × A),
      p ∣ seq.length ∧ p ≤ seq.length ∧ IsLetterAdmissible μ b seq ∧
        (admissibleEval μ (admissibleTopBlock p seq) ++
          [admissibleHeadLetter b (admissibleTopBlock p seq)] ≠ μ.iterWord b p) ∧
        ∃ _hbound : -((μ.iterWord b seq.length).length : ℤ) ≤ n,
          leftInterval u (-((μ.iterWord b seq.length).length : ℤ)) (n - 1) (by omega) =
            admissibleEval μ seq := by
  obtain ⟨seq, ⟨hmod, hadm, htop, hbound, heval⟩, huniq⟩ :=
    existsUnique_letterAdmissible_leftPeriodic_modEq hμ hb hu hub hu.1 (by omega : n ≤ -1)
  simp only [Function.iterate_zero_apply] at hbound heval huniq
  have hdvd : p ∣ seq.length := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
  have hne_nil : seq ≠ [] := fun h ↦ by
    have := hbound
    rw [h, List.length_nil, WordMorphism.iterWord_zero, List.length_singleton] at this
    omega
  have hp_le : p ≤ seq.length := Nat.le_of_dvd (List.length_pos_of_ne_nil hne_nil) hdvd
  refine ⟨seq, ⟨hdvd, hp_le, hadm, htop hp_le, hbound, heval⟩, ?_⟩
  intro seq' ⟨hdvd', _, hadm', htop', hbound', heval'⟩
  exact huniq seq' ⟨Nat.modEq_zero_iff_dvd.2 hdvd', hadm', fun _ ↦ htop', hbound', heval'⟩

end PeriodicDecomposition

/-! ### 4. Dumont–Thomas Numeration Systems over `ℕ` and `ℤ` -/

section DumontThomasSystems

/-- Maximum digit `c = max_{b ∈ A} |μ(b)| - 1` of the Dumont–Thomas alphabet `{0, ..., c}` for
a substitution `μ`. -/
noncomputable def maxSubstDigit {A : Type*} (μ : WordMorphism A)
    (hμ : IsSubstitution μ) : ℕ :=
  let _ : Finite A := hμ.finite
  let _ : Fintype A := Fintype.ofFinite A
  Finset.univ.sup fun b : A ↦ (μ.mapLetter b).length - 1

/-- Definitional unfolding of `maxSubstDigit`. -/
theorem maxSubstDigit_def {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ) :
    maxSubstDigit μ hμ =
      let _ : Finite A := hμ.finite
      let _ : Fintype A := Fintype.ofFinite A
      Finset.univ.sup fun b : A ↦ (μ.mapLetter b).length - 1 := rfl

/-- Every letter image length minus one is bounded above by `maxSubstDigit`. -/
theorem le_maxSubstDigit {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    (d : A) : (μ.mapLetter d).length - 1 ≤ maxSubstDigit μ hμ := by
  classical
  let _ : Finite A := hμ.finite
  let _ : Fintype A := Fintype.ofFinite A
  simpa only [maxSubstDigit] using Finset.le_sup (f := fun b : A ↦ (μ.mapLetter b).length - 1)
    (Finset.mem_univ d)

/-- The supremum `maxSubstDigit μ hμ` is attained at some letter of `A`. -/
theorem exists_eq_maxSubstDigit {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) : ∃ d : A, (μ.mapLetter d).length - 1 = maxSubstDigit μ hμ := by
  classical
  obtain ⟨a₀, _⟩ := hμ.exists_isGrowingLetter
  let _ : Nonempty A := ⟨a₀⟩
  let _ : Finite A := hμ.finite
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun b : A ↦ (μ.mapLetter b).length - 1)
  exact ⟨d, hd.symm⟩

/-- Every substitution admits a letter whose image has length at least `2`, so
`1 ≤ maxSubstDigit μ hμ`. -/
theorem one_le_maxSubstDigit {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) : 1 ≤ maxSubstDigit μ hμ := by
  obtain ⟨a, ha⟩ := hμ.exists_isGrowingLetter; by_contra hlt
  have heq : ∀ b : A, (μ.mapLetter b).length = 1 := fun b ↦
    le_antisymm (by have := le_maxSubstDigit hμ b; omega)
      (List.length_pos_of_ne_nil (hμ.isNonerasing b))
  have hlen : ∀ k : ℕ, (μ.iterWord a k).length = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 ih
      rw [WordMorphism.iterWord_succ, hc, WordMorphism.expand_singleton, heq c]
  obtain ⟨k, hk⟩ := ha.exists_gt 1; rw [hlen k] at hk; omega

private lemma IsLetterAdmissible.admissibleDigits_le {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} {seq : List (List A × A)} (hseq : IsLetterAdmissible μ a seq) :
    ∀ d ∈ admissibleDigits seq, d ≤ maxSubstDigit μ hμ := by
  induction seq with
  | nil => simp
  | cons p rest ih =>
    rw [isLetterAdmissible_cons] at hseq
    simp only [admissibleDigits_cons, List.mem_append, List.mem_singleton]
    rintro d (hd | rfl)
    · exact ih hseq.2 d hd
    · have hlen := hseq.1.length_le; simp only [List.length_append, List.length_singleton] at hlen
      exact le_trans (by omega) (le_maxSubstDigit hμ (admissibleHeadLetter a rest))

/-- The Dumont–Thomas representation map `ℕ → List ℕ` associated with a substitution `μ`,
growing letter `a`, and right-infinite fixed point `u` with `u 0 = a`. -/
noncomputable def dtRepNat {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ) (a : A)
    (ha : IsGrowingLetter μ a) (u : ℕ → A) (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) (n : ℕ) :
    List ℕ :=
  if hn : n = 0 then [] else admissibleDigits (Classical.choose
    (existsUnique_letterAdmissible_fixedPoint_prefix hμ ha hu hu0 (by omega : 1 ≤ n)))

/-- In the Dumont–Thomas numeration system over `ℕ`, `0` is represented by `[]`. -/
@[simp] theorem dtRepNat_zero {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ) (a : A)
    (ha : IsGrowingLetter μ a) (u : ℕ → A) (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) :
    dtRepNat μ hμ a ha u hu hu0 0 = [] := by simp [dtRepNat]

/-- Characterization of `dtRepNat` for `n ≥ 1` via its unique `a`-admissible sequence. -/
theorem dtRepNat_eq_admissibleDigits {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ seq : List (List A × A),
      IsLetterAdmissible μ a seq ∧ admissibleTopWord seq ≠ [] ∧
        List.infPrefix u n = admissibleEval μ seq ∧
        (∀ seq' : List (List A × A), IsLetterAdmissible μ a seq' →
          admissibleTopWord seq' ≠ [] → List.infPrefix u n = admissibleEval μ seq' →
          seq' = seq) ∧
        dtRepNat μ hμ a ha u hu hu0 n = admissibleDigits seq := by
  have hex := existsUnique_letterAdmissible_fixedPoint_prefix hμ ha hu hu0 hn
  exact ⟨Classical.choose hex, (Classical.choose_spec hex).1.1,
    (Classical.choose_spec hex).1.2.1, (Classical.choose_spec hex).1.2.2,
    fun seq' h1 h2 h3 ↦ (Classical.choose_spec hex).2 seq' ⟨h1, h2, h3⟩,
    by simp [dtRepNat, show n ≠ 0 by omega]⟩

/-- `dtRepNat` coincides for all `n : ℕ` with the `p = 1, r = 0` periodic decomposition. -/
theorem dtRepNat_eq_modEq_one {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    (n : ℕ) :
    dtRepNat μ hμ a ha u hu hu0 n = admissibleDigits (Classical.choose
      (existsUnique_letterAdmissible_rightPeriodic_modEq hμ ha
        (isRightFixedPt_iff_isRightPeriodicPt_one.1 hu) hu0 zero_lt_one n)) := by
  have hex := existsUnique_letterAdmissible_rightPeriodic_modEq hμ ha
    (isRightFixedPt_iff_isRightPeriodicPt_one.1 hu) hu0 zero_lt_one n
  by_cases hn : n = 0
  · subst hn
    have hnil : ([] : List (List A × A)) = Classical.choose hex :=
      (Classical.choose_spec hex).2 [] ⟨by simp [Nat.ModEq], by simp, fun h ↦ by simp at h, by simp⟩
    rw [dtRepNat_zero, ← hnil, admissibleDigits_nil]
  · obtain ⟨seq, hadm, htop, heval, _, hrep⟩ := dtRepNat_eq_admissibleDigits hμ ha hu hu0
      (by omega : 1 ≤ n)
    have heq : seq = Classical.choose hex := (Classical.choose_spec hex).2 seq
      ⟨by simp [Nat.ModEq, Nat.mod_one], hadm, fun _ ↦ by rw [admissibleTopConcat_one]; exact htop,
        by simpa using heval⟩
    rw [hrep, heq]

/-- Every digit in `dtRepNat ... n` is at most `maxSubstDigit μ hμ`. -/
theorem dtRepNat_digit_le {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    (n : ℕ) : ∀ d ∈ dtRepNat μ hμ a ha u hu hu0 n, d ≤ maxSubstDigit μ hμ := by
  by_cases hn : n = 0
  · subst hn; simp
  · obtain ⟨seq, hadm, _, _, _, hrep⟩ := dtRepNat_eq_admissibleDigits hμ ha hu hu0
      (by omega : 1 ≤ n)
    rw [hrep]; exact hadm.admissibleDigits_le hμ

/-- The Dumont–Thomas representation map `dtRepNat` over `ℕ` is injective. -/
theorem dtRepNat_injective {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) :
    Function.Injective (dtRepNat μ hμ a ha u hu hu0) := by
  intro n₁ n₂ heq
  by_cases h1 : n₁ = 0
  · subst h1; by_contra h2
    obtain ⟨seq₂, _, htop₂, _, _, hrep₂⟩ := dtRepNat_eq_admissibleDigits hμ ha hu hu0
      (by omega : 1 ≤ n₂)
    rw [dtRepNat_zero, hrep₂] at heq
    have hlen : seq₂.length = 0 := by simpa using (congrArg List.length heq).symm
    exact htop₂ (by rw [List.length_eq_zero_iff.1 hlen, admissibleTopWord_nil])
  · by_cases h2 : n₂ = 0
    · subst h2
      obtain ⟨seq₁, _, htop₁, _, _, hrep₁⟩ := dtRepNat_eq_admissibleDigits hμ ha hu hu0
        (by omega : 1 ≤ n₁)
      rw [dtRepNat_zero, hrep₁] at heq
      have hlen : seq₁.length = 0 := by simpa using congrArg List.length heq
      exact absurd (by rw [List.length_eq_zero_iff.1 hlen, admissibleTopWord_nil]) htop₁
    · obtain ⟨seq₁, hadm₁, _, heval₁, _, hrep₁⟩ := dtRepNat_eq_admissibleDigits hμ ha hu hu0
        (by omega : 1 ≤ n₁)
      obtain ⟨seq₂, hadm₂, _, heval₂, _, hrep₂⟩ := dtRepNat_eq_admissibleDigits hμ ha hu hu0
        (by omega : 1 ≤ n₂)
      rw [hrep₁, hrep₂] at heq; have hseq := hadm₁.eq_of_admissibleDigits_eq hadm₂ heq
      have hinf : List.infPrefix u n₁ = List.infPrefix u n₂ := by
        calc List.infPrefix u n₁ = admissibleEval μ seq₁ := heval₁
          _ = admissibleEval μ seq₂ := by rw [hseq]
          _ = List.infPrefix u n₂ := heval₂.symm
      simpa only [List.length_infPrefix] using congrArg List.length hinf

private lemma tribonacci_table_entry {n : ℕ} (hn : 1 ≤ n) (hn6 : n ≤ 6)
    (seq : List (List (Fin 3) × Fin 3)) (hadm : IsLetterAdmissible tribonacciSubst 0 seq)
    (htop : admissibleTopWord seq ≠ [])
    (heval : (tribonacciSubst.iterWord 0 3).take n = admissibleEval tribonacciSubst seq) :
    dtRepNat tribonacciSubst isSubstitution_tribonacciSubst 0 isGrowingLetter_tribonacciSubst_zero
      tribonacciFixedPoint isRightFixedPt_tribonacciFixedPoint tribonacciFixedPoint_zero n =
      admissibleDigits seq := by
  have hpref7 := tribonacciSubst.infPrefix_fixedPoint_iterWord isProlongable_tribonacciSubst_zero 3
  have hlen7 : (tribonacciSubst.iterWord 0 3).length = 7 := by decide
  have hinf : List.infPrefix tribonacciFixedPoint n = admissibleEval tribonacciSubst seq := by
    have ht := congrArg (List.take n) hpref7
    rw [List.infPrefix_take, Nat.min_eq_left (by omega)] at ht; exact ht.trans heval
  obtain ⟨_, _, _, _, huniq, hrep⟩ := dtRepNat_eq_admissibleDigits
    isSubstitution_tribonacciSubst isGrowingLetter_tribonacciSubst_zero
    isRightFixedPt_tribonacciFixedPoint tribonacciFixedPoint_zero hn
  rw [hrep, huniq seq hadm htop hinf]

/-- Benchmark values of the Tribonacci Dumont–Thomas numeration system for `n = 0..6`. -/
theorem dtRepNat_tribonacci_table :
    let rep := dtRepNat tribonacciSubst isSubstitution_tribonacciSubst 0
      isGrowingLetter_tribonacciSubst_zero tribonacciFixedPoint
      isRightFixedPt_tribonacciFixedPoint tribonacciFixedPoint_zero
    rep 0 = [] ∧ rep 1 = [1] ∧ rep 2 = [1, 0] ∧ rep 3 = [1, 1] ∧
      rep 4 = [1, 0, 0] ∧ rep 5 = [1, 0, 1] ∧ rep 6 = [1, 1, 0] := by
  refine ⟨dtRepNat_zero _ _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using tribonacci_table_entry (by decide) (by decide)
      [([0], 1)] (by simp) (by decide) (by decide)
  · simpa using tribonacci_table_entry (by decide) (by decide)
      [([], 0), ([0], 1)] (by simp) (by decide) (by decide)
  · simpa using tribonacci_table_entry (by decide) (by decide)
      [([0], 2), ([0], 1)] (by simp) (by decide) (by decide)
  · simpa using tribonacci_table_entry (by decide) (by decide)
      [([], 0), ([], 0), ([0], 1)] (by simp) (by decide) (by decide)
  · simpa using tribonacci_table_entry (by decide) (by decide)
      [([0], 1), ([], 0), ([0], 1)] (by simp) (by decide) (by decide)
  · simpa using tribonacci_table_entry (by decide) (by decide)
      [([], 0), ([0], 2), ([0], 1)] (by simp) (by decide) (by decide)

/-- Unique `a`-admissible sequence representing a nonnegative integer `n : ℕ` modulo `p` for
`(u, r)`. -/
noncomputable def dtRepRightSeq {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (b a : A) (p : ℕ) (u : ℤ → A) (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) (r : ℕ) (hr : r < p) (n : ℕ) : List (List A × A) :=
  Classical.choose (existsUnique_letterAdmissible_rightPeriodic_modEq hμ hseed.2.2.2
    (isTwoSidedPeriodicPt_iff_halves.1 hu).2 hseed.2.1 hr n)

/-- Specification of `dtRepRightSeq`. -/
theorem dtRepRightSeq_spec {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) (n : ℕ) :
    let seq := dtRepRightSeq μ hμ b a p u hu hseed r hr n
    seq.length ≡ r [MOD p] ∧ IsLetterAdmissible μ a seq ∧
      (p ≤ seq.length → admissibleTopConcat p seq ≠ []) ∧
      List.infPrefix ((expandRightInf μ)^[r] (rightHalf u)) n = admissibleEval μ seq :=
  (Classical.choose_spec (existsUnique_letterAdmissible_rightPeriodic_modEq hμ hseed.2.2.2
    (isTwoSidedPeriodicPt_iff_halves.1 hu).2 hseed.2.1 hr n)).1

/-- Uniqueness of `dtRepRightSeq`. -/
theorem dtRepRightSeq_unique {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) {n : ℕ} {seq : List (List A × A)}
    (h1 : seq.length ≡ r [MOD p]) (h2 : IsLetterAdmissible μ a seq)
    (h3 : p ≤ seq.length → admissibleTopConcat p seq ≠ [])
    (h4 : List.infPrefix ((expandRightInf μ)^[r] (rightHalf u)) n = admissibleEval μ seq) :
    seq = dtRepRightSeq μ hμ b a p u hu hseed r hr n :=
  (Classical.choose_spec (existsUnique_letterAdmissible_rightPeriodic_modEq hμ hseed.2.2.2
    (isTwoSidedPeriodicPt_iff_halves.1 hu).2 hseed.2.1 hr n)).2 seq ⟨h1, h2, h3, h4⟩

/-- Unique `b`-admissible sequence representing a negative integer `n ≤ -1` modulo `p` for
`(u, r)`. -/
noncomputable def dtRepLeftSeq {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (b a : A) (p : ℕ) (u : ℤ → A) (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) (r : ℕ) (hr : r < p) {n : ℤ} (hn : n ≤ -1) :
    List (List A × A) :=
  Classical.choose (existsUnique_letterAdmissible_leftPeriodic_modEq hμ hseed.2.2.1
    (isTwoSidedPeriodicPt_iff_halves.1 hu).1 hseed.1 hr hn)

/-- Specification of `dtRepLeftSeq`. -/
theorem dtRepLeftSeq_spec {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) {n : ℤ} (hn : n ≤ -1) :
    let seq := dtRepLeftSeq μ hμ b a p u hu hseed r hr hn
    seq.length ≡ r [MOD p] ∧ IsLetterAdmissible μ b seq ∧
      (p ≤ seq.length → admissibleEval μ (admissibleTopBlock p seq) ++
          [admissibleHeadLetter b (admissibleTopBlock p seq)] ≠ μ.iterWord b p) ∧
      ∃ _hbound : -((μ.iterWord b seq.length).length : ℤ) ≤ n,
        leftInterval ((expandLeftInf μ)^[r] (leftHalf u))
          (-((μ.iterWord b seq.length).length : ℤ)) (n - 1) (by omega) = admissibleEval μ seq :=
  (Classical.choose_spec (existsUnique_letterAdmissible_leftPeriodic_modEq hμ hseed.2.2.1
    (isTwoSidedPeriodicPt_iff_halves.1 hu).1 hseed.1 hr hn)).1

/-- Uniqueness of `dtRepLeftSeq`. -/
theorem dtRepLeftSeq_unique {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) {n : ℤ} (hn : n ≤ -1)
    {seq : List (List A × A)} (h1 : seq.length ≡ r [MOD p]) (h2 : IsLetterAdmissible μ b seq)
    (h3 : p ≤ seq.length → admissibleEval μ (admissibleTopBlock p seq) ++
        [admissibleHeadLetter b (admissibleTopBlock p seq)] ≠ μ.iterWord b p)
    (h4 : ∃ _hbound : -((μ.iterWord b seq.length).length : ℤ) ≤ n,
      leftInterval ((expandLeftInf μ)^[r] (leftHalf u))
        (-((μ.iterWord b seq.length).length : ℤ)) (n - 1) (by omega) = admissibleEval μ seq) :
    seq = dtRepLeftSeq μ hμ b a p u hu hseed r hr hn :=
  (Classical.choose_spec (existsUnique_letterAdmissible_leftPeriodic_modEq hμ hseed.2.2.1
    (isTwoSidedPeriodicPt_iff_halves.1 hu).1 hseed.1 hr hn)).2 seq ⟨h1, h2, h3, h4⟩

/-- The Dumont–Thomas complement numeration system `ℤ → List ℕ` associated with a two-sided
periodic point `u` of period `p`, growing seed `b|a`, and residue `r < p`. -/
noncomputable def dtRepInt {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (b a : A) (p : ℕ) (u : ℤ → A) (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) (r : ℕ) (hr : r < p) (n : ℤ) : List ℕ :=
  if hn : 0 ≤ n then 0 :: admissibleDigits (dtRepRightSeq μ hμ b a p u hu hseed r hr n.toNat)
  else 1 :: admissibleDigits (dtRepLeftSeq μ hμ b a p u hu hseed r hr (n := n) (by omega))

/-- Unfolding of `dtRepInt` on `0 ≤ n`. -/
theorem dtRepInt_nonneg {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (b a : A) (p : ℕ) (u : ℤ → A) (hu : IsTwoSidedPeriodicPt μ p u) (hseed : IsGrowingSeed μ u b a)
    (r : ℕ) (hr : r < p) {n : ℤ} (hn : 0 ≤ n) :
    dtRepInt μ hμ b a p u hu hseed r hr n =
      0 :: admissibleDigits (dtRepRightSeq μ hμ b a p u hu hseed r hr n.toNat) := by
  simp [dtRepInt, hn]

/-- Unfolding of `dtRepInt` on `n < 0`. -/
theorem dtRepInt_neg {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (b a : A) (p : ℕ) (u : ℤ → A) (hu : IsTwoSidedPeriodicPt μ p u) (hseed : IsGrowingSeed μ u b a)
    (r : ℕ) (hr : r < p) {n : ℤ} (hn : n < 0) : dtRepInt μ hμ b a p u hu hseed r hr n =
      1 :: admissibleDigits (dtRepLeftSeq μ hμ b a p u hu hseed r hr (n := n) (by omega)) := by
  simp [dtRepInt, show ¬ (0 ≤ n) by omega]

/-- The original `r = 0` Dumont–Thomas complement numeration system defined piecewise on `n ≥ 1`,
`n = 0`, `n = -1`, and `n ≤ -2`. -/
noncomputable def dtRepIntZero {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (b a : A) (p : ℕ) (u : ℤ → A) (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) (n : ℤ) : List ℕ :=
  if hn1 : 1 ≤ n then
    0 :: admissibleDigits (Classical.choose (existsUnique_letterAdmissible_rightPeriodic hμ
      hseed.2.2.2 (isTwoSidedPeriodicPt_iff_halves.1 hu).2 hseed.2.1 (by omega : 1 ≤ n.toNat)))
  else if hn0 : n = 0 then [0] else if hnm1 : n = -1 then [1]
  else 1 :: admissibleDigits (Classical.choose (existsUnique_letterAdmissible_leftPeriodic hμ
    hseed.2.2.1 (isTwoSidedPeriodicPt_iff_halves.1 hu).1 hseed.1 (by omega : n ≤ -2)))

/-- `dtRepInt` at `r = 0` coincides for all `n : ℤ` with `dtRepIntZero`. -/
theorem dtRepInt_zero_eq_dtRepIntZero {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (b a : A) (p : ℕ) (u : ℤ → A) (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) (n : ℤ) :
    dtRepInt μ hμ b a p u hu hseed 0 hu.1 n = dtRepIntZero μ hμ b a p u hu hseed n := by
  by_cases hn1 : 1 ≤ n
  · rw [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ (by omega)]; simp only [dtRepIntZero, hn1, ↓reduceDIte]
    obtain ⟨hdvd, _, hadm, htop, heval⟩ := (Classical.choose_spec
      (existsUnique_letterAdmissible_rightPeriodic hμ hseed.2.2.2
        (isTwoSidedPeriodicPt_iff_halves.1 hu).2 hseed.2.1 (by omega : 1 ≤ n.toNat))).1
    rw [dtRepRightSeq_unique hμ hu hseed hu.1 (Nat.modEq_zero_iff_dvd.2 hdvd) hadm
      (fun _ ↦ htop) (by simpa using heval)]
  · by_cases hn0 : n = 0
    · subst hn0; rw [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ le_rfl]
      simp only [dtRepIntZero, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceDIte, Int.toNat_zero]
      have hnil : ([] : List (List A × A)) = dtRepRightSeq μ hμ b a p u hu hseed 0 hu.1 0 :=
        dtRepRightSeq_unique hμ hu hseed hu.1 (by simp [Nat.ModEq]) (by simp)
          (fun h ↦ by have := hu.1; simp at h; omega) (by simp)
      rw [← hnil, admissibleDigits_nil]
    · by_cases hnm1 : n = -1
      · subst hnm1; rw [dtRepInt_neg _ _ _ _ _ _ _ _ _ _ (by omega)]
        simp only [dtRepIntZero, show ¬ ((1 : ℤ) ≤ -1) by omega, show (-1 : ℤ) ≠ 0 by omega,
          ↓reduceDIte]
        have hlen0 := length_leftInterval_neg (leftHalf u) 1 (n := -1) le_rfl (by simp)
        have hnil : ([] : List (List A × A)) = dtRepLeftSeq μ hμ b a p u hu hseed 0 hu.1 le_rfl :=
          dtRepLeftSeq_unique hμ hu hseed hu.1 le_rfl (by simp [Nat.ModEq]) (by simp)
            (fun h ↦ by have := hu.1; simp at h; omega)
            ⟨by simp, by
              simp only [Function.iterate_zero_apply, List.length_nil, WordMorphism.iterWord_zero,
                List.length_singleton, admissibleEval_nil]
              rw [← List.length_eq_zero_iff]; simpa using hlen0⟩
        rw [← hnil, admissibleDigits_nil]
      · rw [dtRepInt_neg _ _ _ _ _ _ _ _ _ _ (by omega)]
        simp only [dtRepIntZero, hn1, hn0, hnm1, ↓reduceDIte]
        obtain ⟨hdvd, _, hadm, htop, hbound, heval⟩ := (Classical.choose_spec
          (existsUnique_letterAdmissible_leftPeriodic hμ hseed.2.2.1
            (isTwoSidedPeriodicPt_iff_halves.1 hu).1 hseed.1 (by omega : n ≤ -2))).1
        rw [dtRepLeftSeq_unique hμ hu hseed hu.1 (by omega : n ≤ -1)
          (Nat.modEq_zero_iff_dvd.2 hdvd) hadm (fun _ ↦ htop) ⟨hbound, by simpa using heval⟩]

/-- `dtRepInt ... n` starts with `0` if and only if `0 ≤ n`. -/
theorem dtRepInt_head_zero_iff {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (b a : A) (p : ℕ) (u : ℤ → A) (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) (r : ℕ) (hr : r < p) (n : ℤ) :
    (dtRepInt μ hμ b a p u hu hseed r hr n).head? = some 0 ↔ 0 ≤ n := by
  by_cases hn : 0 ≤ n
  · simp [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ hn, hn]
  · simp [dtRepInt_neg _ _ _ _ _ _ _ _ _ _ (by omega : n < 0), hn]

/-- Every digit in `dtRepInt ... n` is at most `maxSubstDigit μ hμ`. -/
theorem dtRepInt_digit_le {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) (n : ℤ) :
    ∀ d ∈ dtRepInt μ hμ b a p u hu hseed r hr n, d ≤ maxSubstDigit μ hμ := by
  have hone := one_le_maxSubstDigit hμ
  by_cases hn : 0 ≤ n
  · rw [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ hn]; simp only [List.mem_cons]; rintro d (rfl | hd)
    · omega
    · exact (dtRepRightSeq_spec hμ hu hseed hr n.toNat).2.1.admissibleDigits_le hμ d hd
  · rw [dtRepInt_neg _ _ _ _ _ _ _ _ _ _ (by omega : n < 0)]
    simp only [List.mem_cons]; rintro d (rfl | hd)
    · exact hone
    · exact (dtRepLeftSeq_spec hμ hu hseed hr (by omega : n ≤ -1)).2.1.admissibleDigits_le hμ d hd

/-- Every representation in `dtRepInt` has length `≡ r + 1 [MOD p]`. -/
theorem dtRepInt_length_modEq {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) (n : ℤ) :
    (dtRepInt μ hμ b a p u hu hseed r hr n).length ≡ r + 1 [MOD p] := by
  by_cases hn : 0 ≤ n
  · rw [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ hn, List.length_cons, length_admissibleDigits]
    exact (dtRepRightSeq_spec hμ hu hseed hr n.toNat).1.add_right 1
  · rw [dtRepInt_neg _ _ _ _ _ _ _ _ _ _ (by omega : n < 0), List.length_cons,
      length_admissibleDigits]
    exact (dtRepLeftSeq_spec hμ hu hseed hr (by omega : n ≤ -1)).1.add_right 1

/-- The Dumont–Thomas representation map `dtRepInt` over `ℤ` is injective. -/
theorem dtRepInt_injective {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) :
    Function.Injective (dtRepInt μ hμ b a p u hu hseed r hr) := by
  intro n₁ n₂ heq
  have hsign : 0 ≤ n₁ ↔ 0 ≤ n₂ := by
    rw [← dtRepInt_head_zero_iff μ hμ b a p u hu hseed r hr n₁,
      ← dtRepInt_head_zero_iff μ hμ b a p u hu hseed r hr n₂, heq]
  by_cases hn₁ : 0 ≤ n₁
  · have hn₂ : 0 ≤ n₂ := hsign.1 hn₁
    rw [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ hn₁, dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ hn₂] at heq
    have hseq := (dtRepRightSeq_spec hμ hu hseed hr n₁.toNat).2.1.eq_of_admissibleDigits_eq
      (dtRepRightSeq_spec hμ hu hseed hr n₂.toNat).2.1 (List.cons.inj heq).2
    have hinf : List.infPrefix ((expandRightInf μ)^[r] (rightHalf u)) n₁.toNat =
        List.infPrefix ((expandRightInf μ)^[r] (rightHalf u)) n₂.toNat := by
      calc List.infPrefix ((expandRightInf μ)^[r] (rightHalf u)) n₁.toNat
          = admissibleEval μ (dtRepRightSeq μ hμ b a p u hu hseed r hr n₁.toNat) :=
            (dtRepRightSeq_spec hμ hu hseed hr n₁.toNat).2.2.2
        _ = admissibleEval μ (dtRepRightSeq μ hμ b a p u hu hseed r hr n₂.toNat) :=
            congrArg (admissibleEval μ) hseq
        _ = List.infPrefix ((expandRightInf μ)^[r] (rightHalf u)) n₂.toNat :=
            (dtRepRightSeq_spec hμ hu hseed hr n₂.toNat).2.2.2.symm
    have hlen := congrArg List.length hinf; simp only [List.length_infPrefix] at hlen; omega
  · have hn₂ : n₂ < 0 := by have := hsign.not; omega
    rw [dtRepInt_neg _ _ _ _ _ _ _ _ _ _ (by omega : n₁ < 0),
      dtRepInt_neg _ _ _ _ _ _ _ _ _ _ hn₂] at heq
    have hseq := (dtRepLeftSeq_spec hμ hu hseed hr (by omega : n₁ ≤ -1)).2.1
      |>.eq_of_admissibleDigits_eq
        (dtRepLeftSeq_spec hμ hu hseed hr (by omega : n₂ ≤ -1)).2.1 (List.cons.inj heq).2
    obtain ⟨hb₁, hev₁⟩ := (dtRepLeftSeq_spec hμ hu hseed hr (by omega : n₁ ≤ -1)).2.2.2
    obtain ⟨hb₂, hev₂⟩ := (dtRepLeftSeq_spec hμ hu hseed hr (by omega : n₂ ≤ -1)).2.2.2
    rw [hseq] at hb₁ hev₁
    have hlen := congrArg List.length (hev₁.trans hev₂.symm)
    rw [length_leftInterval_neg _ _ (by omega) hb₁,
      length_leftInterval_neg _ _ (by omega) hb₂] at hlen
    have hlen_z := congrArg (fun k : ℕ ↦ (k : ℤ)) hlen
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hlen_z; omega

/-- Existence of a two-sided `p`-periodic point with growing seed `b | a`. -/
theorem exists_twoSidedPeriodicPt {A : Type*} {μ : WordMorphism A} (hne : IsNonerasing μ)
    {b a : A} (hb : IsGrowingLetter μ b) (ha : IsGrowingLetter μ a) {p : ℕ} (hp : 1 ≤ p)
    (hsuff : [b] <:+ μ.iterWord b p) (hpref : [a] <+: μ.iterWord a p) :
    ∃ u : ℤ → A, IsTwoSidedPeriodicPt μ p u ∧ IsGrowingSeed μ u b a := by
  obtain ⟨uL, huL, hub⟩ := hne.exists_isLeftPeriodicPt hb hp hsuff
  obtain ⟨uR, huR, hua⟩ := hne.exists_isRightPeriodicPt ha hp hpref
  refine ⟨ofHalves uL uR, isTwoSidedPeriodicPt_iff_halves.2
    ⟨by simpa using huL, by simpa using huR⟩, ?_, ?_, hb, ha⟩
  · change leftHalf (ofHalves uL uR) ⟨-1, by omega⟩ = b; rwa [leftHalf_ofHalves]
  · change rightHalf (ofHalves uL uR) 0 = a; rwa [rightHalf_ofHalves]

private lemma isGrowingLetter_fin2_zero {μ : WordMorphism (Fin 2)} (hne : IsNonerasing μ)
    {c d : Fin 2} (h0 : μ.mapLetter 0 = [0, c, d]) : IsGrowingLetter μ 0 := by
  refine hne.isGrowingLetter_iff.2 fun N ↦ ⟨N, ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : μ.iterWord 0 (N + 1) = μ.iterWord 0 N ++ μ.iterWord c N ++ μ.iterWord d N := by
      rw [iterWord_add, WordMorphism.iterWord_one, h0]
      simp [WordMorphism.expand_cons, ← WordMorphism.iterWord_eq_mapLetter_pow, List.append_assoc]
    have h1 := hne.length_iterWord_pos c N; have h2 := hne.length_iterWord_pos d N
    rw [hsplit, List.length_append, List.length_append]; omega

/-- Silver mean positional substitution `μ : 0 ↦ 001, 1 ↦ 0` (`a ↦ aab, b ↦ a`). -/
def silverMeanPosSubst : WordMorphism (Fin 2) := ⟨fun | 0 => [0, 0, 1] | 1 => [0]⟩
private lemma isNonerasing_silverMeanPosSubst : IsNonerasing silverMeanPosSubst := by
  intro a; fin_cases a <;> decide
/-- `silverMeanPosSubst` is primitive (`k = 2`). -/
theorem isPrimitiveMorph_silverMeanPosSubst : IsPrimitiveMorph silverMeanPosSubst := by
  refine ⟨2, fun a b ↦ ?_⟩; fin_cases a <;> fin_cases b <;> decide
/-- `silverMeanPosSubst` is a substitution. -/
theorem isSubstitution_silverMeanPosSubst : IsSubstitution silverMeanPosSubst :=
  ⟨inferInstance, isNonerasing_silverMeanPosSubst, 0,
    isGrowingLetter_fin2_zero isNonerasing_silverMeanPosSubst rfl⟩
/-- Existence of a two-sided periodic point of period `2` and seed `1 | 0` for
`silverMeanPosSubst`. -/
theorem exists_silverMeanPosPoint : ∃ u : ℤ → Fin 2,
    IsTwoSidedPeriodicPt silverMeanPosSubst 2 u ∧ IsGrowingSeed silverMeanPosSubst u 1 0 :=
  exists_twoSidedPeriodicPt isNonerasing_silverMeanPosSubst
    (isSubstitution_silverMeanPosSubst.isGrowingLetter_of_isPrimitiveMorph
      isPrimitiveMorph_silverMeanPosSubst 1)
    (isGrowingLetter_fin2_zero isNonerasing_silverMeanPosSubst rfl)
    (by decide : 1 ≤ 2) (by decide : [1] <:+ silverMeanPosSubst.iterWord 1 2)
    (by decide : [0] <+: silverMeanPosSubst.iterWord 0 2)
/-- Two-sided periodic point `u` of `silverMeanPosSubst` with period `2` and seed `1 | 0`. -/
noncomputable def silverMeanPosPoint : ℤ → Fin 2 := Classical.choose exists_silverMeanPosPoint
/-- `silverMeanPosPoint` is two-sided periodic of period `2` with growing seed `1 | 0`. -/
theorem isTwoSidedPeriodicPt_silverMeanPosPoint :
    IsTwoSidedPeriodicPt silverMeanPosSubst 2 silverMeanPosPoint ∧
      IsGrowingSeed silverMeanPosSubst silverMeanPosPoint 1 0 :=
  Classical.choose_spec exists_silverMeanPosPoint

/-- Silver mean non-positional substitution `ρ : 0 ↦ 011, 1 ↦ 01` (`a ↦ abb, b ↦ ab`). -/
def silverMeanNonPosSubst : WordMorphism (Fin 2) := ⟨fun | 0 => [0, 1, 1] | 1 => [0, 1]⟩
private lemma isNonerasing_silverMeanNonPosSubst : IsNonerasing silverMeanNonPosSubst := by
  intro a; fin_cases a <;> decide
/-- `silverMeanNonPosSubst` is primitive (`k = 1`). -/
theorem isPrimitiveMorph_silverMeanNonPosSubst : IsPrimitiveMorph silverMeanNonPosSubst := by
  refine ⟨1, fun a b ↦ ?_⟩; fin_cases a <;> fin_cases b <;> decide
/-- `silverMeanNonPosSubst` is a substitution. -/
theorem isSubstitution_silverMeanNonPosSubst : IsSubstitution silverMeanNonPosSubst :=
  ⟨inferInstance, isNonerasing_silverMeanNonPosSubst, 0,
    isGrowingLetter_fin2_zero isNonerasing_silverMeanNonPosSubst rfl⟩
/-- Existence of a two-sided fixed point of seed `1 | 0` for `silverMeanNonPosSubst`. -/
theorem exists_silverMeanNonPosPoint : ∃ u : ℤ → Fin 2,
    IsTwoSidedPeriodicPt silverMeanNonPosSubst 1 u ∧ IsGrowingSeed silverMeanNonPosSubst u 1 0 :=
  exists_twoSidedPeriodicPt isNonerasing_silverMeanNonPosSubst
    (isSubstitution_silverMeanNonPosSubst.isGrowingLetter_of_isPrimitiveMorph
      isPrimitiveMorph_silverMeanNonPosSubst 1)
    (isGrowingLetter_fin2_zero isNonerasing_silverMeanNonPosSubst rfl)
    le_rfl (by decide : [1] <:+ silverMeanNonPosSubst.iterWord 1 1)
    (by decide : [0] <+: silverMeanNonPosSubst.iterWord 0 1)
/-- Two-sided fixed point `v` of `silverMeanNonPosSubst` with period `1` and seed `1 | 0`. -/
noncomputable def silverMeanNonPosPoint : ℤ → Fin 2 := Classical.choose exists_silverMeanNonPosPoint
/-- `silverMeanNonPosPoint` is two-sided periodic of period `1` with growing seed `1 | 0`. -/
theorem isTwoSidedPeriodicPt_silverMeanNonPosPoint :
    IsTwoSidedPeriodicPt silverMeanNonPosSubst 1 silverMeanNonPosPoint ∧
      IsGrowingSeed silverMeanNonPosSubst silverMeanNonPosPoint 1 0 :=
  Classical.choose_spec exists_silverMeanNonPosPoint
private lemma silverMeanNonPos_entry {k : ℕ} (hk : k ≤ 7) (seq : List (List (Fin 2) × Fin 2))
    (hadm : IsLetterAdmissible silverMeanNonPosSubst 0 seq) (htop : admissibleTopConcat 1 seq ≠ [])
    (heval : (silverMeanNonPosSubst.iterWord 0 2).take k =
      admissibleEval silverMeanNonPosSubst seq) :
    dtRepInt silverMeanNonPosSubst isSubstitution_silverMeanNonPosSubst 1 0 1 silverMeanNonPosPoint
      isTwoSidedPeriodicPt_silverMeanNonPosPoint.1 isTwoSidedPeriodicPt_silverMeanNonPosPoint.2
      0 zero_lt_one k = 0 :: admissibleDigits seq := by
  have huR := (isTwoSidedPeriodicPt_iff_halves.1 isTwoSidedPeriodicPt_silverMeanNonPosPoint.1).2
  have hu0 : rightHalf silverMeanNonPosPoint 0 = 0 :=
    isTwoSidedPeriodicPt_silverMeanNonPosPoint.2.2.1
  have hinf2 := huR.infPrefix_iterWord_of_modEq isNonerasing_silverMeanNonPosSubst hu0
    (by simp [Nat.ModEq] : 2 ≡ 0 [MOD 1])
  have hlen2 : (silverMeanNonPosSubst.iterWord 0 2).length = 7 := by decide
  have ht := congrArg (List.take k) hinf2
  rw [List.infPrefix_take, Nat.min_eq_left (by omega)] at ht
  have heq := dtRepRightSeq_unique isSubstitution_silverMeanNonPosSubst
    isTwoSidedPeriodicPt_silverMeanNonPosPoint.1 isTwoSidedPeriodicPt_silverMeanNonPosPoint.2
    zero_lt_one (by simp [Nat.ModEq, Nat.mod_one]) hadm (fun _ ↦ htop) (ht.trans heval)
  rw [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ (Int.natCast_nonneg k), Int.toNat_natCast, ← heq]
/-- Concrete representations of `3` and `5` in the `r = 0` Dumont–Thomas system for
`silverMeanNonPosSubst` and `silverMeanNonPosPoint`. -/
theorem dtRepInt_silverMeanNonPos_three_five :
    let rep := dtRepInt silverMeanNonPosSubst isSubstitution_silverMeanNonPosSubst 1 0 1
      silverMeanNonPosPoint isTwoSidedPeriodicPt_silverMeanNonPosPoint.1
      isTwoSidedPeriodicPt_silverMeanNonPosPoint.2 0 zero_lt_one
    rep 3 = [0, 1, 0] ∧ rep 5 = [0, 2, 0] :=
  ⟨silverMeanNonPos_entry (by decide) [([], 0), ([0], 1)]
      (by simp [silverMeanNonPosSubst]) (by decide) (by decide),
   silverMeanNonPos_entry (by decide) [([], 0), ([0, 1], 1)]
      (by simp [silverMeanNonPosSubst]) (by decide) (by decide)⟩
/-- The `r = 0` Dumont–Thomas complement numeration system for `ρ : a ↦ abb, b ↦ ab` is not
positional over `ℤ`. -/
theorem not_isPositionalInt_silverMeanNonPos :
    ¬ IsPositionalInt (dtRepInt silverMeanNonPosSubst isSubstitution_silverMeanNonPosSubst 1 0 1
      silverMeanNonPosPoint isTwoSidedPeriodicPt_silverMeanNonPosPoint.1
      isTwoSidedPeriodicPt_silverMeanNonPosPoint.2 0 zero_lt_one) := by
  rintro ⟨_, U, V, hUV⟩; have h3 := hUV 3; have h5 := hUV 5
  rcases dtRepInt_silverMeanNonPos_three_five with ⟨heq3, heq5⟩
  rw [heq3] at h3; rw [heq5] at h5
  simp only [evalPosInt_zero_cons, evalPosNat_cons, evalPosNat_nil, List.length_singleton,
    List.length_nil] at h3 h5; omega
end DumontThomasSystems
end Papers.arxiv_2503_04487
