module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.FineGrained
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Parameterized Quantum Closest String Problems

This module defines the string-selection problems, distance metrics, parameterized complexity
classes, and quantum query/time complexity interfaces used in Josh Cudby and Sergii Strelchuk,
*Parameterized quantum algorithms for closest string problems* (`arXiv:2510.15529`,
Section 3, `main.tex:179-294`).

## Main definitions

* `Papers.arxiv_2510_15529.levenshteinDist`: Levenshtein edit distance via
  `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`.
* `Papers.arxiv_2510_15529.WeightedEditCost`, `Papers.arxiv_2510_15529.weightedEditDist`:
  metric-weighted edit distance over `Option α` (alphabet extended with a gap symbol).
* `Papers.arxiv_2510_15529.IsClosestString`, `Papers.arxiv_2510_15529.IsHammingClosestString`,
  `Papers.arxiv_2510_15529.IsLevenshteinClosestString`: Closest String Problem (Problem 1,
  `main.tex:249-251`).
* `Papers.arxiv_2510_15529.IsContiguousSubstring`, `Papers.arxiv_2510_15529.IsClosestSubstring`,
  `Papers.arxiv_2510_15529.IsHammingClosestSubstring`: Closest Substring Problem (Problem 2,
  `main.tex:264-266`).
* `Papers.arxiv_2510_15529.IsHammingRemotestString`: Remotest String Problem (`main.tex:424-425`)
  and binary CSP/RSP equivalence (`binary_csp_iff_rsp`).
* `Papers.arxiv_2510_15529.InFPT`, `Papers.arxiv_2510_15529.InXP`: parameterized complexity
  classes (`main.tex:229-239`).
* `Papers.arxiv_2510_15529.QuantumSearchProtocol`,
  `Papers.arxiv_2510_15529.DecidableInQuantumTimeO`: quantum query/search and uniform quantum
  circuit time-complexity models built directly on `Cslib.Quantum` and `Turing.MultiTapeTM`.
-/

public section

namespace Papers.arxiv_2510_15529

open Cslib.Algorithms.Lean.EditDistance Cslib.Quantum Turing.MultiTapeTM

/-! ### Strings, Substrings, and Distance Metrics (Section 3.1) -/

/-- The Levenshtein edit distance `d_L(x, y)` between two strings over an alphabet `α`
(`main.tex:223`), defined directly via `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`. -/
@[expose] def levenshteinDist {α : Type*} [DecidableEq α] (x y : List α) : ℕ :=
  editDist Costs.unit x y

/-- `levenshteinDist` of any string with itself is `0`. -/
theorem levenshteinDist_self {α : Type*} [DecidableEq α] (x : List α) :
    levenshteinDist x x = 0 := by
  induction x with
  | nil => exact editDist_nil_nil Costs.unit
  | cons a xs ih =>
    have hle : levenshteinDist (a :: xs) (a :: xs) ≤ 0 := by
      calc levenshteinDist (a :: xs) (a :: xs)
          ≤ (Costs.unit : Costs α).sub a a + levenshteinDist xs xs :=
            editDist_cons_cons_le Costs.unit a a xs xs
        _ = 0 := by rw [Costs.unit_sub_self, ih]
    exact Nat.eq_zero_of_le_zero hle

/-- `levenshteinDist` from the empty string equals string length. -/
theorem levenshteinDist_nil_left {α : Type*} [DecidableEq α] (y : List α) :
    levenshteinDist [] y = y.length := by
  rw [levenshteinDist, editDist_nil_left]
  induction y with
  | nil => simp
  | cons b ys ih => simp [Costs.unit_ins, ih]; omega

/-- `levenshteinDist` to the empty string equals string length. -/
theorem levenshteinDist_nil_right {α : Type*} [DecidableEq α] (x : List α) :
    levenshteinDist x [] = x.length := by
  rw [levenshteinDist, editDist_nil_right]
  induction x with
  | nil => simp
  | cons a xs ih => simp [Costs.unit_del, ih]; omega

/-- `levenshteinDist` is bounded above by the sum of string lengths. -/
theorem levenshteinDist_le_add_length {α : Type*} [DecidableEq α] (x y : List α) :
    levenshteinDist x y ≤ x.length + y.length :=
  editDist_unit_le_add x y

/-- `levenshteinDist` satisfies the recursive cons-cons equation. -/
theorem levenshteinDist_cons_cons {α : Type*} [DecidableEq α] (a b : α) (x y : List α) :
    levenshteinDist (a :: x) (b :: y) =
      min ((if a = b then 0 else 1) + levenshteinDist x y)
        (min (1 + levenshteinDist x (b :: y)) (1 + levenshteinDist (a :: x) y)) := by
  simp only [levenshteinDist, editDist_cons_cons, Costs.unit_sub, Costs.unit_del, Costs.unit_ins]

/-- A real-valued metric cost function `δ : Σ' × Σ' → ℝ≥0` on the extended alphabet
`Σ' = Option α` (where `none` is the gap symbol `-`, `main.tex:219, 224-227`). -/
@[ext] structure WeightedEditCost (α : Type*) where
  /-- Cost of transforming one extended symbol into another. -/
  cost : Option α → Option α → ℝ
  /-- Costs are non-negative. -/
  nonneg : ∀ a b, 0 ≤ cost a b
  /-- Zero cost iff symbols are equal. -/
  eq_zero_iff : ∀ a b, cost a b = 0 ↔ a = b
  /-- Symmetry of symbol costs. -/
  symm : ∀ a b, cost a b = cost b a
  /-- Triangle inequality on `Option α`. -/
  triangle : ∀ a b c, cost a c ≤ cost a b + cost b c

/-- Real-valued cost of an edit operation under a `WeightedEditCost`. -/
def WeightedEditCost.opCost {α : Type*} (δ : WeightedEditCost α) : EditOp α → ℝ
  | .del a => δ.cost (some a) none
  | .ins b => δ.cost none (some b)
  | .sub a b => δ.cost (some a) (some b)

/-- Real-valued cost of an edit script under a `WeightedEditCost`. -/
def WeightedEditCost.scriptCost {α : Type*} (δ : WeightedEditCost α) (s : EditScript α) : ℝ :=
  (s.map δ.opCost).sum

/-- `scriptCost` is always non-negative. -/
theorem WeightedEditCost.scriptCost_nonneg {α : Type*} (δ : WeightedEditCost α)
    (s : EditScript α) : 0 ≤ δ.scriptCost s := by
  unfold scriptCost
  refine List.sum_nonneg ?_
  intro r hr
  obtain ⟨op, -, rfl⟩ := List.mem_map.mp hr
  cases op with
  | del a => exact δ.nonneg (some a) none
  | ins b => exact δ.nonneg none (some b)
  | sub a b => exact δ.nonneg (some a) (some b)

/-- Weighted edit distance `d_δ(x, y)` defined as the infimum of `δ.scriptCost s` over all edit
scripts transforming `x` into `y` (`main.tex:224-227`). -/
noncomputable def weightedEditDist {α : Type*} (δ : WeightedEditCost α) (x y : List α) : ℝ :=
  sInf {r : ℝ | ∃ s : EditScript α, s.src = x ∧ s.tgt = y ∧ δ.scriptCost s = r}

/-- Every pair of strings admits an edit script (delete all of `x`, then insert all of `y`). -/
theorem exists_editScript {α : Type*} (x y : List α) :
    ∃ s : EditScript α, s.src = x ∧ s.tgt = y := by
  refine ⟨x.map EditOp.del ++ y.map EditOp.ins, ?_, ?_⟩
  · rw [EditScript.src_append]
    have hx : EditScript.src (x.map EditOp.del) = x := by
      induction x with
      | nil => exact EditScript.src_nil
      | cons a xs ih => simp [EditScript.src_cons, EditOp.src, ih]
    have hy : EditScript.src (y.map EditOp.ins) = [] := by
      induction y with
      | nil => exact EditScript.src_nil
      | cons b ys ih => simp [EditScript.src_cons, EditOp.src, ih]
    simp [hx, hy]
  · rw [EditScript.tgt_append]
    have hx : EditScript.tgt (x.map EditOp.del) = [] := by
      induction x with
      | nil => exact EditScript.tgt_nil
      | cons a xs ih => simp [EditScript.tgt_cons, EditOp.tgt, ih]
    have hy : EditScript.tgt (y.map EditOp.ins) = y := by
      induction y with
      | nil => exact EditScript.tgt_nil
      | cons b ys ih => simp [EditScript.tgt_cons, EditOp.tgt, ih]
    simp [hx, hy]

/-- `weightedEditDist` is always non-negative. -/
theorem weightedEditDist_nonneg {α : Type*} (δ : WeightedEditCost α) (x y : List α) :
    0 ≤ weightedEditDist δ x y := by
  unfold weightedEditDist
  apply Real.sInf_nonneg
  rintro r ⟨s, -, -, rfl⟩
  exact δ.scriptCost_nonneg s

/-- A contiguous substring of `t` of length `L` starting at position `pos` (`main.tex:220`). -/
def substringAt {α : Type*} {n L : ℕ} (t : Fin n → α) (pos : ℕ) (h : pos + L ≤ n) :
    Fin L → α :=
  fun i => t ⟨pos + i.1, by omega⟩

/-- Coordinate evaluation of `substringAt`. -/
theorem substringAt_apply {α : Type*} {n L : ℕ} (t : Fin n → α) (pos : ℕ) (h : pos + L ≤ n)
    (i : Fin L) : substringAt t pos h i = t ⟨pos + i.1, by omega⟩ := by
  rfl

/-- Predicate stating that `w : Fin L → α` is a length-`L` contiguous substring of `t : Fin n → α`
(`main.tex:220, 265-268`). -/
def IsFixedLenSubstring {α : Type*} {n L : ℕ} (w : Fin L → α) (t : Fin n → α) : Prop :=
  ∃ (pos : ℕ) (h : pos + L ≤ n), w = substringAt t pos h

/-- Characterization of `IsFixedLenSubstring`. -/
theorem isFixedLenSubstring_iff {α : Type*} {n L : ℕ} {w : Fin L → α} {t : Fin n → α} :
    IsFixedLenSubstring w t ↔ ∃ (pos : ℕ) (h : pos + L ≤ n), w = substringAt t pos h :=
  Iff.rfl

/-- Predicate stating that `w : List α` is a contiguous substring (infix) of `t : List α`. -/
def IsContiguousSubstring {α : Type*} (w t : List α) : Prop :=
  w <:+: t

/-- Characterization of `IsContiguousSubstring`. -/
theorem isContiguousSubstring_iff {α : Type*} {w t : List α} :
    IsContiguousSubstring w t ↔ w <:+: t :=
  Iff.rfl

/-! ### String Selection Problems (Section 3.3, Problems 1 and 2) -/

/-- **Problem 1: Closest String Problem (CSP)** under a general real-valued distance metric
`dist : List α → List α → ℝ` (`main.tex:249-251`). Given `k` strings `s_1, ..., s_k` of length
at most `n` and threshold `d`, `s` is a closest string if `dist s (inputs i) ≤ d` for all `i`. -/
def IsClosestString {α : Type*} {k : ℕ} (dist : List α → List α → ℝ)
    (inputs : Fin k → List α) (d : ℝ) (s : List α) : Prop :=
  ∀ i : Fin k, dist s (inputs i) ≤ d

/-- Characterization of `IsClosestString`. -/
theorem isClosestString_iff {α : Type*} {k : ℕ} {dist : List α → List α → ℝ}
    {inputs : Fin k → List α} {d : ℝ} {s : List α} :
    IsClosestString dist inputs d s ↔ ∀ i : Fin k, dist s (inputs i) ≤ d :=
  Iff.rfl

/-- Solvability of a general CSP instance. -/
def HasClosestString {α : Type*} {k : ℕ} (dist : List α → List α → ℝ)
    (inputs : Fin k → List α) (d : ℝ) : Prop :=
  ∃ s : List α, IsClosestString dist inputs d s

/-- Characterization of `HasClosestString`. -/
theorem hasClosestString_iff {α : Type*} {k : ℕ} {dist : List α → List α → ℝ}
    {inputs : Fin k → List α} {d : ℝ} :
    HasClosestString dist inputs d ↔ ∃ s : List α, IsClosestString dist inputs d s :=
  Iff.rfl

/-- **Closest String Problem under Hamming distance** (`main.tex:249-254`): all strings have equal
length `n`, and `s : Fin n → α` satisfies `hammingDist s (inputs i) ≤ d` for all `i : Fin k`. -/
def IsHammingClosestString {α : Type*} [DecidableEq α] {k n : ℕ}
    (inputs : Fin k → Fin n → α) (d : ℕ) (s : Fin n → α) : Prop :=
  ∀ i : Fin k, hammingDist s (inputs i) ≤ d

/-- Characterization of `IsHammingClosestString`. -/
theorem isHammingClosestString_iff {α : Type*} [DecidableEq α] {k n : ℕ}
    {inputs : Fin k → Fin n → α} {d : ℕ} {s : Fin n → α} :
    IsHammingClosestString inputs d s ↔ ∀ i : Fin k, hammingDist s (inputs i) ≤ d :=
  Iff.rfl

/-- Decidability of `IsHammingClosestString`. -/
instance instDecidableIsHammingClosestString {α : Type*} [DecidableEq α] {k n : ℕ}
    (inputs : Fin k → Fin n → α) (d : ℕ) (s : Fin n → α) :
    Decidable (IsHammingClosestString inputs d s) :=
  decidable_of_iff _ isHammingClosestString_iff.symm

/-- Solvability of a Hamming CSP instance. -/
def HasHammingClosestString {α : Type*} [DecidableEq α] {k n : ℕ}
    (inputs : Fin k → Fin n → α) (d : ℕ) : Prop :=
  ∃ s : Fin n → α, IsHammingClosestString inputs d s

/-- Characterization of `HasHammingClosestString`. -/
theorem hasHammingClosestString_iff {α : Type*} [DecidableEq α] {k n : ℕ}
    {inputs : Fin k → Fin n → α} {d : ℕ} :
    HasHammingClosestString inputs d ↔ ∃ s : Fin n → α, IsHammingClosestString inputs d s :=
  Iff.rfl

/-- **Closest String Problem under Levenshtein distance** (`main.tex:249-251, 608-615`). -/
def IsLevenshteinClosestString {α : Type*} [DecidableEq α] {k : ℕ}
    (inputs : Fin k → List α) (d : ℕ) (s : List α) : Prop :=
  ∀ i : Fin k, levenshteinDist s (inputs i) ≤ d

/-- Characterization of `IsLevenshteinClosestString`. -/
theorem isLevenshteinClosestString_iff {α : Type*} [DecidableEq α] {k : ℕ}
    {inputs : Fin k → List α} {d : ℕ} {s : List α} :
    IsLevenshteinClosestString inputs d s ↔ ∀ i : Fin k, levenshteinDist s (inputs i) ≤ d :=
  Iff.rfl

/-- Solvability of a Levenshtein CSP instance. -/
def HasLevenshteinClosestString {α : Type*} [DecidableEq α] {k : ℕ}
    (inputs : Fin k → List α) (d : ℕ) : Prop :=
  ∃ s : List α, IsLevenshteinClosestString inputs d s

/-- Characterization of `HasLevenshteinClosestString`. -/
theorem hasLevenshteinClosestString_iff {α : Type*} [DecidableEq α] {k : ℕ}
    {inputs : Fin k → List α} {d : ℕ} :
    HasLevenshteinClosestString inputs d ↔ ∃ s : List α, IsLevenshteinClosestString inputs d s :=
  Iff.rfl

/-- **Problem 2: Closest Substring Problem (CSSP)** under a general metric (`main.tex:264-266`):
`s` has length `L` and for every input `inputs i`, there is a contiguous substring `w` of
`inputs i` with `dist s w ≤ d`. -/
def IsClosestSubstring {α : Type*} {k : ℕ} (dist : List α → List α → ℝ)
    (inputs : Fin k → List α) (L : ℕ) (d : ℝ) (s : List α) : Prop :=
  s.length = L ∧ ∀ i : Fin k, ∃ w : List α, IsContiguousSubstring w (inputs i) ∧ dist s w ≤ d

/-- **Closest Substring Problem under Hamming distance** (`main.tex:264-268, 618-655`):
given `k` strings of length `n`, target length `L`, and threshold `d`, `s : Fin L → α` is a
solution if every `inputs i` has a length-`L` contiguous substring `w` with
`hammingDist s w ≤ d`. -/
def IsHammingClosestSubstring {α : Type*} [DecidableEq α] {k n L : ℕ}
    (inputs : Fin k → Fin n → α) (d : ℕ) (s : Fin L → α) : Prop :=
  ∀ i : Fin k, ∃ w : Fin L → α, IsFixedLenSubstring w (inputs i) ∧ hammingDist s w ≤ d

/-- Characterization of `IsHammingClosestSubstring`. -/
theorem isHammingClosestSubstring_iff {α : Type*} [DecidableEq α] {k n L : ℕ}
    {inputs : Fin k → Fin n → α} {d : ℕ} {s : Fin L → α} :
    IsHammingClosestSubstring inputs d s ↔
      ∀ i : Fin k, ∃ w : Fin L → α, IsFixedLenSubstring w (inputs i) ∧ hammingDist s w ≤ d :=
  Iff.rfl

/-- Solvability of a Hamming CSSP instance with target substring length `L`. -/
def HasHammingClosestSubstring {α : Type*} [DecidableEq α] {k n : ℕ}
    (inputs : Fin k → Fin n → α) (L d : ℕ) : Prop :=
  ∃ s : Fin L → α, IsHammingClosestSubstring inputs d s

/-- Characterization of `HasHammingClosestSubstring`. -/
theorem hasHammingClosestSubstring_iff {α : Type*} [DecidableEq α] {k n L : ℕ}
    {inputs : Fin k → Fin n → α} {d : ℕ} :
    HasHammingClosestSubstring inputs L d ↔
      ∃ s : Fin L → α, IsHammingClosestSubstring inputs d s :=
  Iff.rfl

/-- CSP is the `L = n` special case of CSSP under Hamming distance (`main.tex:267`). -/
theorem isHammingClosestSubstring_eq_closestString {α : Type*} [DecidableEq α] {k n : ℕ}
    (inputs : Fin k → Fin n → α) (d : ℕ) (s : Fin n → α) :
    IsHammingClosestSubstring inputs d s ↔ IsHammingClosestString inputs d s := by
  constructor
  · intro h i
    obtain ⟨w, ⟨pos, hpos, rfl⟩, hdist⟩ := h i
    have hpos0 : pos = 0 := by omega
    subst hpos0
    have hw : substringAt (inputs i) 0 hpos = inputs i := by
      funext j
      simp [substringAt]
    rwa [hw] at hdist
  · intro h i
    refine ⟨inputs i, ⟨0, by omega, ?_⟩, h i⟩
    funext j
    simp [substringAt]

/-! ### Remotest String Problem and Binary Equivalence (Section 4.1, `main.tex:424-425`) -/

/-- **Remotest String Problem (RSP)** under Hamming distance (`main.tex:424`): find `s : Fin n → α`
at Hamming distance at least `r` from every input string. -/
def IsHammingRemotestString {α : Type*} [DecidableEq α] {k n : ℕ}
    (inputs : Fin k → Fin n → α) (r : ℕ) (s : Fin n → α) : Prop :=
  ∀ i : Fin k, r ≤ hammingDist s (inputs i)

/-- Characterization of `IsHammingRemotestString`. -/
theorem isHammingRemotestString_iff {α : Type*} [DecidableEq α] {k n : ℕ}
    {inputs : Fin k → Fin n → α} {r : ℕ} {s : Fin n → α} :
    IsHammingRemotestString inputs r s ↔ ∀ i : Fin k, r ≤ hammingDist s (inputs i) :=
  Iff.rfl

/-- Solvability of a Hamming RSP instance. -/
def HasHammingRemotestString {α : Type*} [DecidableEq α] {k n : ℕ}
    (inputs : Fin k → Fin n → α) (r : ℕ) : Prop :=
  ∃ s : Fin n → α, IsHammingRemotestString inputs r s

/-- Characterization of `HasHammingRemotestString`. -/
theorem hasHammingRemotestString_iff {α : Type*} [DecidableEq α] {k n : ℕ}
    {inputs : Fin k → Fin n → α} {r : ℕ} :
    HasHammingRemotestString inputs r ↔ ∃ s : Fin n → α, IsHammingRemotestString inputs r s :=
  Iff.rfl

/-- Bitwise complement of a binary string `x : Fin n → Bool`. -/
def flipBits {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  fun j => !(x j)

/-- Coordinate evaluation of `flipBits`. -/
theorem flipBits_apply {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    flipBits x j = !(x j) := by
  rfl

/-- Hamming distance to the bitwise complement equals `n - hammingDist s x`. -/
theorem hammingDist_flipBits_right {n : ℕ} (s x : Fin n → Bool) :
    hammingDist s (flipBits x) = n - hammingDist s x := by
  have hsum : hammingDist s (flipBits x) + hammingDist s x = n := by
    simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib]
    have hbool : ∀ a b : Bool,
        (if a ≠ !b then (1 : ℕ) else 0) + (if a ≠ b then 1 else 0) = 1 := by decide
    have hpt : ∑ j : Fin n,
        ((if s j ≠ flipBits x j then (1 : ℕ) else 0) + (if s j ≠ x j then 1 else 0)) =
        ∑ _j : Fin n, (1 : ℕ) :=
      Finset.sum_congr rfl fun j _ => hbool (s j) (x j)
    rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- For binary alphabets, the Closest String Problem with threshold `d ≤ n` is equivalent to the
Remotest String Problem on bit-flipped inputs with threshold `n - d` (`main.tex:425`). -/
theorem binary_csp_iff_rsp {k n : ℕ} (inputs : Fin k → Fin n → Bool) {d : ℕ} (hd : d ≤ n)
    (s : Fin n → Bool) :
    IsHammingClosestString inputs d s ↔
      IsHammingRemotestString (fun i => flipBits (inputs i)) (n - d) s := by
  constructor
  · intro h i
    rw [hammingDist_flipBits_right]
    have hi := h i
    omega
  · intro h i
    have hi := h i
    rw [hammingDist_flipBits_right] at hi
    have hle : hammingDist s (inputs i) ≤ n := by
      simpa using (hammingDist_le_card_fintype (x := s) (y := inputs i))
    omega

/-- Solvability equivalence between binary CSP and bit-flipped binary RSP (`main.tex:425`). -/
theorem hasHammingClosestString_iff_rsp {k n : ℕ} (inputs : Fin k → Fin n → Bool)
    {d : ℕ} (hd : d ≤ n) :
    HasHammingClosestString inputs d ↔
      HasHammingRemotestString (fun i => flipBits (inputs i)) (n - d) := by
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, (binary_csp_iff_rsp inputs hd s).mp hs⟩
  · rintro ⟨s, hs⟩; exact ⟨s, (binary_csp_iff_rsp inputs hd s).mpr hs⟩

/-! ### Parameterized Complexity Classes (Section 3.2, `main.tex:229-239`) -/

/-- A runtime function `T(n, k)` lies in `FPT` with respect to parameter `k` if there exist
constants `C, c` and a function `f : ℕ → ℝ` with `T n k ≤ C * (n + 1)^c * f k`
(`main.tex:235-236`). -/
def InFPT (T : ℕ → ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (c : ℕ) (f : ℕ → ℝ), 0 < C ∧ (∀ k, 0 ≤ f k) ∧
    ∀ n k, T n k ≤ C * ((n + 1 : ℝ) ^ c) * f k

/-- A runtime function `T(n, k)` lies in `XP` with respect to parameter `k` if there exist
functions `g : ℕ → ℕ` and `f : ℕ → ℝ` with `T n k ≤ (n + 1)^(g k) * f k`
(`main.tex:237-238`). -/
def InXP (T : ℕ → ℕ → ℝ) : Prop :=
  ∃ (g : ℕ → ℕ) (f : ℕ → ℝ), (∀ k, 0 ≤ f k) ∧
    ∀ n k, T n k ≤ ((n + 1 : ℝ) ^ (g k)) * f k

/-- `FPT ⊆ XP` (`main.tex:238`). -/
theorem inFPT_subset_inXP {T : ℕ → ℕ → ℝ} (h : InFPT T) : InXP T := by
  obtain ⟨C, c, f, hC, hf, hT⟩ := h
  refine ⟨fun _ => c, fun k => C * f k, fun k => mul_nonneg hC.le (hf k), fun n k => ?_⟩
  calc T n k ≤ C * ((n + 1 : ℝ) ^ c) * f k := hT n k
    _ = ((n + 1 : ℝ) ^ c) * (C * f k) := by ring

/-! ### Asymptotic `O` and `Õ` Runtime Predicates -/

/-- Polylogarithmic-factor upper bound `f x = Õ(g x)`: there exist constants `C > 0` and `p : ℕ`
such that `f x ≤ C * g x * (Real.log (g x + 2) + 1) ^ p`. -/
def IsBigOTilde {ι : Type*} (f g : ι → ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ x, f x ≤ C * g x * (Real.log (g x + 2) + 1) ^ p

/-- Characterization of `IsBigOTilde`. -/
theorem isBigOTilde_iff {ι : Type*} {f g : ι → ℝ} :
    IsBigOTilde f g ↔
      ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ x, f x ≤ C * g x * (Real.log (g x + 2) + 1) ^ p :=
  Iff.rfl

/-- Constant-factor upper bound `f x = O(g x)`. -/
def IsBigO {ι : Type*} (f g : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, f x ≤ C * g x

/-- Characterization of `IsBigO`. -/
theorem isBigO_iff {ι : Type*} {f g : ι → ℝ} :
    IsBigO f g ↔ ∃ C : ℝ, 0 < C ∧ ∀ x, f x ≤ C * g x :=
  Iff.rfl

/-- Every `O(g)` bound is also an `Õ(g)` bound. -/
theorem IsBigO.toBigOTilde {ι : Type*} {f g : ι → ℝ} (h : IsBigO f g) : IsBigOTilde f g := by
  obtain ⟨C, hC, hfg⟩ := h
  refine ⟨C, 0, hC, fun x => ?_⟩
  simpa using hfg x

/-! ### Quantum Query & Uniform Quantum Circuit Time Models (Section 3.4) -/

/-- A single quantum query run on `N` items with workspace `W` (`Cslib.Quantum.State N W`):
an initial unit state `ψ₀`, a sequence of `T` query-independent isometries `U`, and query count
`T`. Executing on oracle `x : Fin N → Bool` produces `Cslib.Quantum.run U ψ₀ x T`, whose index
register is measured via the Born rule `Cslib.Quantum.regProb`. -/
structure QuantumQueryRun (N : ℕ) (W : Type) [Fintype W] where
  /-- Number of oracle queries made by this run. -/
  queries : ℕ
  /-- Initial quantum state in `State N W`. -/
  init : State N W
  /-- The initial state has unit norm. -/
  norm_init : ‖init‖ = 1
  /-- Query-independent unitary/isometric transitions between oracle calls. -/
  step : ℕ → State N W →ₗᵢ[ℂ] State N W

/-- Final quantum state of a `QuantumQueryRun` on Boolean oracle `x : Fin N → Bool`. -/
noncomputable def QuantumQueryRun.finalState {N : ℕ} {W : Type} [Fintype W]
    (R : QuantumQueryRun N W) (x : Fin N → Bool) : State N W :=
  Cslib.Quantum.run R.step R.init x R.queries

/-- Equation characterizing `QuantumQueryRun.finalState`. -/
theorem QuantumQueryRun.finalState_eq {N : ℕ} {W : Type} [Fintype W]
    (R : QuantumQueryRun N W) (x : Fin N → Bool) :
    R.finalState x = Cslib.Quantum.run R.step R.init x R.queries := by
  rfl

/-- The final state of a `QuantumQueryRun` has unit norm. -/
theorem QuantumQueryRun.norm_finalState {N : ℕ} {W : Type} [Fintype W]
    (R : QuantumQueryRun N W) (x : Fin N → Bool) : ‖R.finalState x‖ = 1 := by
  rw [finalState, norm_run, R.norm_init]

/-- Born-rule probability that a `QuantumQueryRun` measures a marked index (`x i = true`). -/
noncomputable def QuantumQueryRun.markedProb {N : ℕ} {W : Type} [Fintype W]
    (R : QuantumQueryRun N W) (x : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, if x i then regProb (R.finalState x) i else 0

/-- Equation characterizing `QuantumQueryRun.markedProb`. -/
theorem QuantumQueryRun.markedProb_eq {N : ℕ} {W : Type} [Fintype W]
    (R : QuantumQueryRun N W) (x : Fin N → Bool) :
    R.markedProb x = ∑ i : Fin N, if x i then regProb (R.finalState x) i else 0 := by
  rfl

/-- `markedProb` is always in `[0, 1]`. -/
theorem QuantumQueryRun.markedProb_nonneg {N : ℕ} {W : Type} [Fintype W]
    (R : QuantumQueryRun N W) (x : Fin N → Bool) : 0 ≤ R.markedProb x := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · rw [← norm_sq_proj]; positivity
  · exact le_rfl

/-- `markedProb` is at most `1`. -/
theorem QuantumQueryRun.markedProb_le_one {N : ℕ} {W : Type} [Fintype W]
    (R : QuantumQueryRun N W) (x : Fin N → Bool) : R.markedProb x ≤ 1 := by
  calc R.markedProb x
      ≤ ∑ i : Fin N, regProb (R.finalState x) i := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact le_rfl
        · rw [← norm_sq_proj]; positivity
    _ = ‖R.finalState x‖ ^ 2 := sum_regProb _
    _ = 1 := by rw [R.norm_finalState, one_pow]

/-- A randomized quantum query search protocol on `N` items: a finite list of independent
`QuantumQueryRun` trials whose total query budget is `queryBudget` and whose combined success
probability (via independent repetition with classical oracle verification) is
`1 - ∏ (1 - p_r)`. -/
structure QuantumSearchProtocol (N : ℕ) (W : Type) [Fintype W] where
  /-- Sequence of independent quantum query trials (each followed by 1 verification query). -/
  trials : List (QuantumQueryRun N W)
  /-- Worst-case total query budget (sum of trial queries plus verification queries). -/
  queryBudget : ℕ
  /-- The sum of queries across all trials fits inside `queryBudget`. -/
  budget_spec : (trials.map fun r => r.queries + 1).sum ≤ queryBudget

/-- Failure probability of a `QuantumSearchProtocol` on oracle `x` (probability that none of the
independent verified trials returns a marked index). -/
noncomputable def QuantumSearchProtocol.failProb {N : ℕ} {W : Type} [Fintype W]
    (P : QuantumSearchProtocol N W) (x : Fin N → Bool) : ℝ :=
  (P.trials.map fun r => 1 - r.markedProb x).prod

/-- Equation characterizing `QuantumSearchProtocol.failProb`. -/
theorem QuantumSearchProtocol.failProb_eq {N : ℕ} {W : Type} [Fintype W]
    (P : QuantumSearchProtocol N W) (x : Fin N → Bool) :
    P.failProb x = (P.trials.map fun r => 1 - r.markedProb x).prod := by
  rfl

/-- Success probability of a `QuantumSearchProtocol` on oracle `x`. -/
noncomputable def QuantumSearchProtocol.successProb {N : ℕ} {W : Type} [Fintype W]
    (P : QuantumSearchProtocol N W) (x : Fin N → Bool) : ℝ :=
  1 - P.failProb x

/-- Equation characterizing `QuantumSearchProtocol.successProb`. -/
theorem QuantumSearchProtocol.successProb_eq {N : ℕ} {W : Type} [Fintype W]
    (P : QuantumSearchProtocol N W) (x : Fin N → Bool) :
    P.successProb x = 1 - P.failProb x := by
  rfl

/-- When no index is marked (`∀ i, x i = false`), a verified `QuantumSearchProtocol` has zero
false-positive probability (`successProb = 0`). -/
theorem QuantumSearchProtocol.successProb_of_all_false {N : ℕ} {W : Type} [Fintype W]
    (P : QuantumSearchProtocol N W) {x : Fin N → Bool} (hx : ∀ i, x i = false) :
    P.successProb x = 0 := by
  unfold successProb failProb
  have h1 : ∀ r ∈ P.trials, 1 - r.markedProb x = 1 := by
    intro r _
    have hm : r.markedProb x = 0 := by
      unfold QuantumQueryRun.markedProb
      simp [hx]
    linarith
  have hprod : (P.trials.map fun r => 1 - r.markedProb x).prod = 1 := by
    apply List.prod_eq_one
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    exact h1 r hr
  linarith

/-- **Time-bounded uniform quantum circuit decision class** `DecidableInQuantumTimeO A enc T`:
there is a multi-tape Turing machine running in time and space `O(T a)` that, on input `enc a`,
outputs a well-formed quantum circuit `(m, gs)` over `{H, NOT, CNOT, Toffoli}`
(`Cslib.Quantum.GateCode`) of width `m ≥ 1` and gate count `≤ c * T a + c` whose Born-rule
acceptance probability `Cslib.Quantum.acceptProb m gs []` is at least `2 / 3` when `a ∈ A` and
at most `1 / 3` when `a ∉ A`. This directly extends `Cslib.Complexity.BQTIME` and
`Cslib.Complexity.DecidableInTimeO` to exponential and parameterized time bounds `T : α → ℝ`. -/
def DecidableInQuantumTimeO {α : Type} (A : Set α) (enc : α ↪ List Bool) (T : α → ℝ) : Prop :=
  ∃ (desc : α → ℕ × List GateCode) (t : α → ℕ) (c : ℕ),
    ComputableInO desc enc (encPair encUnary (encList encGateCode)) t t ∧
    (∀ a, (t a : ℝ) ≤ c * T a + c) ∧
    (∀ a, 0 < (desc a).1) ∧
    (∀ a, ∀ g ∈ (desc a).2, GateCode.WellFormed (desc a).1 g) ∧
    (∀ a, ((desc a).2.length : ℝ) ≤ c * T a + c) ∧
    (∀ a, (a ∈ A → 2 / 3 ≤ acceptProb (desc a).1 (desc a).2 []) ∧
      (a ∉ A → acceptProb (desc a).1 (desc a).2 [] ≤ 1 / 3))

/-- Characterization of `DecidableInQuantumTimeO`. -/
theorem decidableInQuantumTimeO_iff {α : Type} {A : Set α} {enc : α ↪ List Bool} {T : α → ℝ} :
    DecidableInQuantumTimeO A enc T ↔
      ∃ (desc : α → ℕ × List GateCode) (t : α → ℕ) (c : ℕ),
        ComputableInO desc enc (encPair encUnary (encList encGateCode)) t t ∧
        (∀ a, (t a : ℝ) ≤ c * T a + c) ∧
        (∀ a, 0 < (desc a).1) ∧
        (∀ a, ∀ g ∈ (desc a).2, GateCode.WellFormed (desc a).1 g) ∧
        (∀ a, ((desc a).2.length : ℝ) ≤ c * T a + c) ∧
        (∀ a, (a ∈ A → 2 / 3 ≤ acceptProb (desc a).1 (desc a).2 []) ∧
          (a ∉ A → acceptProb (desc a).1 (desc a).2 [] ≤ 1 / 3)) :=
  Iff.rfl

/-- Monotonicity of `DecidableInQuantumTimeO` up to constant factors. -/
theorem DecidableInQuantumTimeO.mono {α : Type} {A : Set α} {enc : α ↪ List Bool}
    {T T' : α → ℝ} (h : DecidableInQuantumTimeO A enc T) (c : ℕ)
    (hT : ∀ a, T a ≤ c * T' a + c) (hT' : ∀ a, 0 ≤ T' a) :
    DecidableInQuantumTimeO A enc T' := by
  obtain ⟨desc, t, c₀, hcomp, ht, hpos, hwf, hlen, hacc⟩ := h
  refine ⟨desc, t, c₀ * c + c₀, hcomp, fun a => (ht a).trans ?_, hpos, hwf,
    fun a => (hlen a).trans ?_, hacc⟩ <;>
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left (hT a) (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀),
      mul_nonneg (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀) (hT' a)]

end Papers.arxiv_2510_15529
