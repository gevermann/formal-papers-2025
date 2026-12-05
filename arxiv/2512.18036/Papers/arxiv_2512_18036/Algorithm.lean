module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Weyers, N. V. Vinodchandran, "Fast
   Rational Search via Stern-Brocot Tree", arXiv:2512.18036 (v1),
   https://arxiv.org/abs/2512.18036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18036.SternBrocot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Oracle-Based Compressed Stern–Brocot Rational Search Algorithms 1 & 2

This module formalizes the comparison-query Algorithms 1 and 2 (`exponential_search`,
`binary_search`, `rational_search`, and early-termination `rational_search`) together with Claim 2
and exact termination, correctness, and query-count specifications from Section 3 and Section 3.2 of
Connor Weyers and N. V. Vinodchandran, *Fast Rational Search via Stern-Brocot Tree*
(`arXiv:2512.18036v1`).

## Main declarations

- `Papers.arxiv_2512_18036.ratOracle`, `Papers.arxiv_2512_18036.isStrictBefore`,
  `Papers.arxiv_2512_18036.BracketedAtStep`:
  comparison oracle $q \mapsto \mathrm{compare}\, q\, \alpha$, directional strict-precedence
  predicate, and step-bracketing invariant around `B.stepRat D x`.
- `Papers.arxiv_2512_18036.expSearchExp`, `Papers.arxiv_2512_18036.expSearchQueries`,
  `Papers.arxiv_2512_18036.binSearchQueries`, `Papers.arxiv_2512_18036.runExpSearchAux`,
  `Papers.arxiv_2512_18036.runExpSearch`, `Papers.arxiv_2512_18036.runExpSearch_spec`:
  dyadic exponent helpers and Algorithm 1 (`exponential_search`) parameterized solely by an oracle
  `cmp : ℚ → Ordering`, returning `(k, hitEq, q)` with $k = \lfloor \log_2 x \rfloor + 1$ and $k$
  comparison queries.
- `Papers.arxiv_2512_18036.runBinSearch`, `Papers.arxiv_2512_18036.runBinSearch_spec`,
  `Papers.arxiv_2512_18036.runBinSearchEarly`, `Papers.arxiv_2512_18036.runBinSearchEarly_spec`,
  `Papers.arxiv_2512_18036.runBinSearchEarly_of_ne`:
  standard and early-termination binary search on the dyadic interval $(2^{k-1} - 1, 2^k - 1]$.
- `Papers.arxiv_2512_18036.claim_two_expSearch_binSearch`,
  `Papers.arxiv_2512_18036.claim_two_expSearch_binSearchEarly`:
  Claim 2 for actual oracle execution of `runExpSearch` followed by
  `runBinSearch` (or `runBinSearchEarly`).
- `Papers.arxiv_2512_18036.runRationalSearchFrom`, `Papers.arxiv_2512_18036.runRationalSearch`,
  `Papers.arxiv_2512_18036.runRationalSearchEarlyFrom`,
  `Papers.arxiv_2512_18036.runRationalSearchEarly`,
  `Papers.arxiv_2512_18036.evalCompressedRat_append_mem_Ioo`,
  `Papers.arxiv_2512_18036.length_lt_segDen`, `Papers.arxiv_2512_18036.log_add_one_le_segDen`,
  `Papers.arxiv_2512_18036.runRationalSearch_evalCompressedRat`,
  `Papers.arxiv_2512_18036.runRationalSearchEarly_evalCompressedRat`,
  `Papers.arxiv_2512_18036.runRationalSearchEarly_evalCompressedRat_last_one`,
  `Papers.arxiv_2512_18036.runRationalSearch_of_mem_Ioo`,
  `Papers.arxiv_2512_18036.runRationalSearchEarly_of_mem_Ioo`:
  Algorithm 2 (`rational_search`) and its early-termination variant, bracket containment,
  denominator fuel bounds, and exact correctness and query-count theorems for all
  $\alpha \in (0, 1) \cap \mathbb{Q}$.

## Source correspondence

- Section 3 & Algorithm 1 (`algorithm.tex` lines 9–41):
  `ratOracle`, `isStrictBefore`, `BracketedAtStep`, `runExpSearchAux`, `runExpSearch`,
  `runExpSearch_spec`.
- Section 3 & Algorithm 2 (`algorithm.tex` lines 11–14, 43–67):
  `runBinSearch`, `runBinSearch_spec`, `runBinSearchEarly`, `runBinSearchEarly_spec`,
  `runRationalSearchFrom`, `runRationalSearch`, `runRationalSearchEarlyFrom`,
  `runRationalSearchEarly`, `runRationalSearch_evalCompressedRat`,
  `runRationalSearchEarly_evalCompressedRat`, `runRationalSearchEarly_evalCompressedRat_last_one`,
  `runRationalSearch_of_mem_Ioo`, `runRationalSearchEarly_of_mem_Ioo`.
- Section 3.2 Claim 2 (`algorithm.tex` lines 111–116):
  `claim_two_expSearch_binSearch`, `claim_two_expSearch_binSearchEarly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_18036

/-! ### Comparison Oracle and Directional Step Bracketing -/

/-- Three-way rational comparison oracle `q ↦ compare q α` hiding `α` behind `ℚ → Ordering`. -/
def ratOracle (α : ℚ) : ℚ → Ordering :=
  fun q ↦ compare q α

/-- Definitional formula for `ratOracle`. -/
theorem ratOracle_def (α q : ℚ) : ratOracle α q = compare q α := by
  rfl

/-- `ratOracle α q = .lt` if and only if `q < α`. -/
@[simp, grind =]
theorem ratOracle_lt_iff {α q : ℚ} : ratOracle α q = .lt ↔ q < α :=
  compare_lt_iff_lt

/-- `ratOracle α q = .eq` if and only if `q = α`. -/
@[simp, grind =]
theorem ratOracle_eq_iff {α q : ℚ} : ratOracle α q = .eq ↔ q = α :=
  compare_eq_iff_eq

/-- `ratOracle α q = .gt` if and only if `α < q`. -/
@[simp, grind =]
theorem ratOracle_gt_iff {α q : ℚ} : ratOracle α q = .gt ↔ α < q :=
  compare_gt_iff_gt

/-- Boolean equality test `(ratOracle α q == .eq)` coincides with `decide (q = α)`. -/
theorem ratOracle_beq_eq_decide (α q : ℚ) :
    (ratOracle α q == .eq) = decide (q = α) := by
  by_cases h : q = α
  · subst h
    simp
  · have hne : ratOracle α q ≠ .eq := fun heq ↦ h (ratOracle_eq_iff.mp heq)
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]

/-- Directional continuation predicate for exponential and binary search: when moving `.left`,
we continue while the queried fraction is strictly greater than `α` (`ord == .gt`); when moving
`.right`, we continue while the queried fraction is strictly less than `α` (`ord == .lt`). -/
def isStrictBefore (D : Direction) (ord : Ordering) : Bool :=
  match D with
  | .left => ord == .gt
  | .right => ord == .lt

/-- Definitional formula for `isStrictBefore`. -/
theorem isStrictBefore_def (D : Direction) (ord : Ordering) :
    isStrictBefore D ord = match D with | .left => ord == .gt | .right => ord == .lt := by
  rfl

@[simp, grind =]
theorem isStrictBefore_left (ord : Ordering) :
    isStrictBefore .left ord = (ord == .gt) := by
  rfl

@[simp, grind =]
theorem isStrictBefore_right (ord : Ordering) :
    isStrictBefore .right ord = (ord == .lt) := by
  rfl

/-- Bracketing invariant at segment length `x` along direction `D` from `B`:
`B.stepRat .left x ≤ α < B.stepRat .left (x - 1)` when `D = .left`, and
`B.stepRat .right (x - 1) < α ≤ B.stepRat .right x` when `D = .right`. -/
def BracketedAtStep (B : SBBracket) (D : Direction) (x : ℕ) (α : ℚ) : Prop :=
  match D with
  | .left => B.stepRat .left x ≤ α ∧ α < B.stepRat .left (x - 1)
  | .right => B.stepRat .right (x - 1) < α ∧ α ≤ B.stepRat .right x

/-- Definitional expansion of `BracketedAtStep`. -/
theorem bracketedAtStep_def (B : SBBracket) (D : Direction) (x : ℕ) (α : ℚ) :
    BracketedAtStep B D x α ↔
      match D with
      | .left => B.stepRat .left x ≤ α ∧ α < B.stepRat .left (x - 1)
      | .right => B.stepRat .right (x - 1) < α ∧ α ≤ B.stepRat .right x := by
  rfl

@[simp, grind =]
theorem bracketedAtStep_left_iff {B : SBBracket} {x : ℕ} {α : ℚ} :
    BracketedAtStep B .left x α ↔ B.stepRat .left x ≤ α ∧ α < B.stepRat .left (x - 1) := by
  rfl

@[simp, grind =]
theorem bracketedAtStep_right_iff {B : SBBracket} {x : ℕ} {α : ℚ} :
    BracketedAtStep B .right x α ↔ B.stepRat .right (x - 1) < α ∧ α ≤ B.stepRat .right x := by
  rfl

/-- Under `1 ≤ x` and `BracketedAtStep B D x α`, querying `B.stepRat D m` satisfies
`isStrictBefore D (ratOracle α (B.stepRat D m)) = true` if and only if `m < x`. -/
theorem isStrictBefore_ratOracle_iff {B : SBBracket} {D : Direction} {x m : ℕ} {α : ℚ}
    (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α) :
    isStrictBefore D (ratOracle α (B.stepRat D m)) = true ↔ m < x := by
  cases D
  · rw [bracketedAtStep_left_iff] at hbr
    rw [isStrictBefore_left, beq_iff_eq, ratOracle_gt_iff]
    constructor
    · intro hlt
      have hstep : B.stepRat .left x < B.stepRat .left m := lt_of_le_of_lt hbr.1 hlt
      exact B.stepRat_left_strictAnti.lt_iff_gt.mp hstep
    · intro hlt
      have hm : m ≤ x - 1 := by omega
      exact lt_of_lt_of_le hbr.2 (B.stepRat_left_strictAnti.antitone hm)
  · rw [bracketedAtStep_right_iff] at hbr
    rw [isStrictBefore_right, beq_iff_eq, ratOracle_lt_iff]
    constructor
    · intro hlt
      have hstep : B.stepRat .right m < B.stepRat .right x := lt_of_lt_of_le hlt hbr.2
      exact B.stepRat_right_strictMono.lt_iff_lt.mp hstep
    · intro hlt
      have hm : m ≤ x - 1 := by omega
      exact lt_of_le_of_lt (B.stepRat_right_strictMono.monotone hm) hbr.1

/-- If `1 ≤ x` and `BracketedAtStep B D x α`, then any step `m` with `B.stepRat D m = α` equals `x`.
-/
theorem eq_of_stepRat_eq_of_bracketedAtStep {B : SBBracket} {D : Direction} {x m : ℕ} {α : ℚ}
    (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α) (hm : B.stepRat D m = α) :
    m = x := by
  have hnot : ¬ m < x := by
    intro hlt
    have hbef := (isStrictBefore_ratOracle_iff hx hbr).mpr hlt
    cases D <;> simp [hm] at hbef
  have hle : x ≤ m := by omega
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · cases D
    · rw [bracketedAtStep_left_iff] at hbr
      have hstep : B.stepRat .left m < B.stepRat .left x := B.stepRat_left_strictAnti hlt
      linarith
    · rw [bracketedAtStep_right_iff] at hbr
      have hstep : B.stepRat .right x < B.stepRat .right m := B.stepRat_right_strictMono hlt
      linarith

/-- Self-bracketing at exact target step `α = B.stepRat D x` for `1 ≤ x`. -/
theorem bracketedAtStep_self (B : SBBracket) (D : Direction) {x : ℕ} (hx : 1 ≤ x) :
    BracketedAtStep B D x (B.stepRat D x) := by
  have hlt : x - 1 < x := by omega
  cases D
  · exact ⟨le_rfl, B.stepRat_left_strictAnti hlt⟩
  · exact ⟨B.stepRat_right_strictMono hlt, le_rfl⟩

/-- Any rational `α` strictly inside the child bracket `B.advanceSegment D x hx` satisfies
`BracketedAtStep B D x α` and `B.stepRat D x ≠ α`. -/
theorem bracketedAtStep_of_mem_Ioo_advanceSegment {B : SBBracket} {D : Direction} {x : ℕ}
    (hx : 1 ≤ x) {α : ℚ} (hl : (B.advanceSegment D x hx).leftRat < α)
    (hr : α < (B.advanceSegment D x hx).rightRat) :
    BracketedAtStep B D x α ∧ B.stepRat D x ≠ α := by
  cases D
  · rw [SBBracket.advanceSegment_left_leftRat] at hl
    rw [SBBracket.advanceSegment_left_rightRat] at hr
    exact ⟨⟨le_of_lt hl, hr⟩, ne_of_lt hl⟩
  · rw [SBBracket.advanceSegment_right_leftRat] at hl
    rw [SBBracket.advanceSegment_right_rightRat] at hr
    exact ⟨⟨hl, le_of_lt hr⟩, ne_of_gt hr⟩

/-! ### Dyadic Helpers and Algorithm 1 (`exponential_search`) -/

/-- Terminal exponent $k = \lfloor\log_2 x\rfloor + 1$ returned by exponential search when locating
a segment of length $x \ge 1$ in the dyadic interval $(2^{k-1} - 1, 2^k - 1]$. -/
def expSearchExp (x : ℕ) : ℕ :=
  Nat.log 2 x + 1

/-- Definitional formula for `expSearchExp`. -/
theorem expSearchExp_def (x : ℕ) : expSearchExp x = Nat.log 2 x + 1 := by
  rfl

/-- The exponential search index `expSearchExp x` is always at least `1`. -/
theorem one_le_expSearchExp (x : ℕ) : 1 ≤ expSearchExp x := by
  rw [expSearchExp_def]
  omega

/-- Dyadic bracketing property of `expSearchExp`: for $x \ge 1$, the exponent
$k = \mathrm{expSearchExp}\, x$ satisfies $2^{k-1} \le x \le 2^k - 1$. -/
theorem expSearchExp_spec {x : ℕ} (hx : 1 ≤ x) :
    2 ^ (expSearchExp x - 1) ≤ x ∧ x ≤ 2 ^ expSearchExp x - 1 := by
  rw [expSearchExp_def, Nat.add_sub_cancel]
  have hlow : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hhigh : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
  exact ⟨hlow, by omega⟩

/-- Strict lower and non-strict upper dyadic bounds $2^{k-1} - 1 < x \le 2^k - 1$ for exponential
search on a segment of length $x \ge 1$. -/
theorem expSearchExp_dyadic_mem {x : ℕ} (hx : 1 ≤ x) :
    2 ^ (expSearchExp x - 1) - 1 < x ∧ x ≤ 2 ^ expSearchExp x - 1 := by
  rcases expSearchExp_spec hx with ⟨hlow, hhigh⟩
  have hpos : 1 ≤ 2 ^ (expSearchExp x - 1) := Nat.one_le_two_pow
  exact ⟨by omega, hhigh⟩

/-- Repeated-mediant ordering of the exponential search dyadic bracket around `B.stepRat D x`. -/
theorem expSearch_stepRat_bracket (B : SBBracket) (D : Direction) {x : ℕ} (hx : 1 ≤ x) :
    match D with
    | .left =>
      B.stepRat .left (2 ^ expSearchExp x - 1) ≤ B.stepRat .left x ∧
        B.stepRat .left x < B.stepRat .left (2 ^ (expSearchExp x - 1) - 1)
    | .right =>
      B.stepRat .right (2 ^ (expSearchExp x - 1) - 1) < B.stepRat .right x ∧
        B.stepRat .right x ≤ B.stepRat .right (2 ^ expSearchExp x - 1) := by
  rcases expSearchExp_dyadic_mem hx with ⟨hlow, hhigh⟩
  cases D
  · exact ⟨B.stepRat_left_strictAnti.antitone hhigh, B.stepRat_left_strictAnti hlow⟩
  · exact ⟨B.stepRat_right_strictMono hlow, B.stepRat_right_strictMono.monotone hhigh⟩

/-- Number of comparison queries $\lfloor\log_2 x\rfloor + 1$ performed by exponential search. -/
def expSearchQueries (x : ℕ) : ℕ :=
  Nat.log 2 x + 1

/-- Definitional formula for `expSearchQueries`. -/
theorem expSearchQueries_def (x : ℕ) : expSearchQueries x = Nat.log 2 x + 1 := by
  rfl

/-- Number of comparison queries $\lfloor\log_2 x\rfloor$ performed by binary search on the dyadic
interval $(2^{k-1} - 1, 2^k - 1]$. -/
def binSearchQueries (x : ℕ) : ℕ :=
  Nat.log 2 x

/-- Definitional formula for `binSearchQueries`. -/
theorem binSearchQueries_def (x : ℕ) : binSearchQueries x = Nat.log 2 x := by
  rfl

/-- The dyadic binary-search interval $[2^{k-1} - 1, 2^k - 1]$ produced by exponential search has
width $2^{\mathrm{binSearchQueries}\, x}$. -/
theorem dyadicInterval_width (x : ℕ) :
    (2 ^ expSearchExp x - 1) - (2 ^ (expSearchExp x - 1) - 1) = 2 ^ binSearchQueries x := by
  rw [expSearchExp_def, binSearchQueries_def, Nat.add_sub_cancel, pow_succ]
  have hpos : 1 ≤ 2 ^ Nat.log 2 x := Nat.one_le_two_pow
  omega

/-- The sum of exponential search queries and binary search queries for a segment of length $x$
equals `queryCost x` ($2\lfloor\log_2 x\rfloor + 1$). -/
@[simp, grind =]
theorem expSearchQueries_add_binSearchQueries (x : ℕ) :
    expSearchQueries x + binSearchQueries x = queryCost x := by
  rw [expSearchQueries_def, binSearchQueries_def, queryCost_def]
  omega

/-- Recursive worker for Algorithm 1 (`exponential_search`): starting at exponent `i`, queries
`cmp (B.stepRat D (2 ^ i - 1))` while `isStrictBefore D ord` holds, returning
`some (k, hitEq, q)` with terminal exponent `k`, equality flag `hitEq`, and exact query count `q`.
-/
def runExpSearchAux (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (i : ℕ) :
    ℕ → Option (ℕ × Bool × ℕ)
  | 0 => none
  | fuel + 1 =>
    let ord := cmp (B.stepRat D (2 ^ i - 1))
    if isStrictBefore D ord then
      match runExpSearchAux cmp B D (i + 1) fuel with
      | none => none
      | some (k, hitEq, q) => some (k, hitEq, q + 1)
    else
      some (i, ord == .eq, 1)

/-- Definitional expansion of `runExpSearchAux`. -/
theorem runExpSearchAux_def (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (i fuel : ℕ) :
    runExpSearchAux cmp B D i fuel =
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        let ord := cmp (B.stepRat D (2 ^ i - 1))
        if isStrictBefore D ord then
          match runExpSearchAux cmp B D (i + 1) fuel' with
          | none => none
          | some (k, hitEq, q) => some (k, hitEq, q + 1)
        else
          some (i, ord == .eq, 1) := by
  cases fuel <;> rfl

@[simp, grind =]
theorem runExpSearchAux_zero (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (i : ℕ) :
    runExpSearchAux cmp B D i 0 = none := by
  rfl

theorem runExpSearchAux_succ (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (i fuel : ℕ) :
    runExpSearchAux cmp B D i (fuel + 1) =
      let ord := cmp (B.stepRat D (2 ^ i - 1))
      if isStrictBefore D ord then
        match runExpSearchAux cmp B D (i + 1) fuel with
        | none => none
        | some (k, hitEq, q) => some (k, hitEq, q + 1)
      else
        some (i, ord == .eq, 1) := by
  rfl

/-- Algorithm 1 (`exponential_search`): initializes `i := 1` and calls `runExpSearchAux`. -/
def runExpSearch (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (fuel : ℕ) :
    Option (ℕ × Bool × ℕ) :=
  runExpSearchAux cmp B D 1 fuel

/-- Definitional formula for `runExpSearch`. -/
theorem runExpSearch_def (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (fuel : ℕ) :
    runExpSearch cmp B D fuel = runExpSearchAux cmp B D 1 fuel := by
  rfl

private theorem runExpSearchAux_spec_aux {B : SBBracket} {D : Direction} {x : ℕ} {α : ℚ}
    (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α) :
    ∀ d i fuel, i + d = Nat.log 2 x + 1 → d + 1 ≤ fuel →
      runExpSearchAux (ratOracle α) B D i fuel =
        some (Nat.log 2 x + 1,
          decide (B.stepRat D (2 ^ (Nat.log 2 x + 1) - 1) = α), d + 1) := by
  intro d
  induction d with
  | zero =>
    intro i fuel hid hfuel
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    have hik : i = Nat.log 2 x + 1 := by omega
    subst hik
    rw [runExpSearchAux_succ]
    have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
    have hnot : ¬ 2 ^ (Nat.log 2 x + 1) - 1 < x := by omega
    have hbef : isStrictBefore D (ratOracle α (B.stepRat D (2 ^ (Nat.log 2 x + 1) - 1))) = false :=
      Bool.eq_false_iff.mpr (fun h ↦ hnot ((isStrictBefore_ratOracle_iff hx hbr).mp h))
    simp [hbef, ratOracle_beq_eq_decide]
  | succ d ih =>
    intro i fuel hid hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      rw [runExpSearchAux_succ]
      have hi_le : i ≤ Nat.log 2 x := by omega
      have hpow1 : 2 ^ i ≤ 2 ^ Nat.log 2 x := Nat.pow_le_pow_right (by decide) hi_le
      have hpow2 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
      have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      have hlt : 2 ^ i - 1 < x := by omega
      have hbef : isStrictBefore D (ratOracle α (B.stepRat D (2 ^ i - 1))) = true :=
        (isStrictBefore_ratOracle_iff hx hbr).mpr hlt
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hbef hn), ih (i + 1) fuel' (by omega) (by omega)]

/-- Exact specification of Algorithm 1 (`runExpSearch`): when `1 ≤ x`, `BracketedAtStep B D x α`,
and `Nat.log 2 x + 1 ≤ fuel`, `runExpSearch (ratOracle α) B D fuel` terminates with exponent
`Nat.log 2 x + 1`, exact equality flag at `2 ^ (Nat.log 2 x + 1) - 1`, and `Nat.log 2 x + 1`
comparison queries. -/
theorem runExpSearch_spec {B : SBBracket} {D : Direction} {x fuel : ℕ} {α : ℚ}
    (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α) (hfuel : Nat.log 2 x + 1 ≤ fuel) :
    runExpSearch (ratOracle α) B D fuel =
      some (Nat.log 2 x + 1,
        decide (B.stepRat D (2 ^ (Nat.log 2 x + 1) - 1) = α), Nat.log 2 x + 1) := by
  rw [runExpSearch_def]
  exact runExpSearchAux_spec_aux hx hbr (Nat.log 2 x) 1 fuel (by omega) (by omega)

/-! ### Binary Search (`binary_search`): Standard and Early-Termination -/

/-- Standard binary search on the dyadic interval `(lo, hi]` of width `2 ^ steps`, tracking whether
`cmp (B.stepRat D hi) == .eq` in `hiEq` so zero redundant boundary queries are performed. -/
def runBinSearch (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (lo hi : ℕ)
    (hiEq : Bool) : ℕ → ℕ × Bool × ℕ
  | 0 => (hi, hiEq, 0)
  | steps + 1 =>
    let mid := (lo + hi) / 2
    let ord := cmp (B.stepRat D mid)
    if isStrictBefore D ord then
      let (x, eq, q) := runBinSearch cmp B D mid hi hiEq steps
      (x, eq, q + 1)
    else
      let (x, eq, q) := runBinSearch cmp B D lo mid (ord == .eq) steps
      (x, eq, q + 1)

/-- Definitional expansion of `runBinSearch`. -/
theorem runBinSearch_def (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (lo hi : ℕ)
    (hiEq : Bool) (steps : ℕ) :
    runBinSearch cmp B D lo hi hiEq steps =
      match steps with
      | 0 => (hi, hiEq, 0)
      | steps' + 1 =>
        let mid := (lo + hi) / 2
        let ord := cmp (B.stepRat D mid)
        if isStrictBefore D ord then
          let (x, eq, q) := runBinSearch cmp B D mid hi hiEq steps'
          (x, eq, q + 1)
        else
          let (x, eq, q) := runBinSearch cmp B D lo mid (ord == .eq) steps'
          (x, eq, q + 1) := by
  cases steps <;> rfl

@[simp, grind =]
theorem runBinSearch_zero (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (lo hi : ℕ)
    (hiEq : Bool) :
    runBinSearch cmp B D lo hi hiEq 0 = (hi, hiEq, 0) := by
  rfl

theorem runBinSearch_succ (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (lo hi : ℕ)
    (hiEq : Bool) (steps : ℕ) :
    runBinSearch cmp B D lo hi hiEq (steps + 1) =
      let mid := (lo + hi) / 2
      let ord := cmp (B.stepRat D mid)
      if isStrictBefore D ord then
        let (x, eq, q) := runBinSearch cmp B D mid hi hiEq steps
        (x, eq, q + 1)
      else
        let (x, eq, q) := runBinSearch cmp B D lo mid (ord == .eq) steps
        (x, eq, q + 1) := by
  rfl

/-- Exact specification of standard binary search `runBinSearch`: when `1 ≤ x`,
`BracketedAtStep B D x α`, `lo < x ≤ hi`, `hi - lo = 2 ^ steps`, and
`hiEq = decide (B.stepRat D hi = α)`, `runBinSearch` returns
`(x, decide (B.stepRat D x = α), steps)`. -/
theorem runBinSearch_spec {B : SBBracket} {D : Direction} {x lo hi : ℕ} {hiEq : Bool}
    {steps : ℕ} {α : ℚ} (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α)
    (hlo : lo < x) (hhi : x ≤ hi) (hwidth : hi - lo = 2 ^ steps)
    (hhiEq : hiEq = decide (B.stepRat D hi = α)) :
    runBinSearch (ratOracle α) B D lo hi hiEq steps =
      (x, decide (B.stepRat D x = α), steps) := by
  induction steps generalizing lo hi hiEq with
  | zero =>
    have hxeq : hi = x := by
      rw [pow_zero] at hwidth
      omega
    subst hxeq
    simp [hhiEq]
  | succ steps ih =>
    rw [runBinSearch_succ]
    have hmid : (lo + hi) / 2 = lo + 2 ^ steps := by
      rw [pow_succ'] at hwidth
      omega
    set mid := (lo + hi) / 2
    by_cases hlt : mid < x
    · have hbef : isStrictBefore D (ratOracle α (B.stepRat D mid)) = true :=
        (isStrictBefore_ratOracle_iff hx hbr).mpr hlt
      have hwidth' : hi - mid = 2 ^ steps := by
        rw [pow_succ'] at hwidth
        omega
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hbef hn), ih hlt hhi hwidth' hhiEq]
    · have hbef : isStrictBefore D (ratOracle α (B.stepRat D mid)) = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hlt ((isStrictBefore_ratOracle_iff hx hbr).mp h))
      have hle : x ≤ mid := by omega
      have hwidth' : mid - lo = 2 ^ steps := by omega
      have hmidEq : (ratOracle α (B.stepRat D mid) == .eq) = decide (B.stepRat D mid = α) :=
        ratOracle_beq_eq_decide α (B.stepRat D mid)
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hbef ▸ hp) Bool.false_ne_true),
        ih hlo hle hwidth' hmidEq]

/-- Early-termination binary search on `(lo, hi]` of width `2 ^ steps`: stops immediately with
`(mid, true, 1)` whenever `cmp (B.stepRat D mid) == .eq`. -/
def runBinSearchEarly (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (lo hi : ℕ) :
    ℕ → ℕ × Bool × ℕ
  | 0 => (hi, false, 0)
  | steps + 1 =>
    let mid := (lo + hi) / 2
    let ord := cmp (B.stepRat D mid)
    if ord == .eq then
      (mid, true, 1)
    else if isStrictBefore D ord then
      let (x, eq, q) := runBinSearchEarly cmp B D mid hi steps
      (x, eq, q + 1)
    else
      let (x, eq, q) := runBinSearchEarly cmp B D lo mid steps
      (x, eq, q + 1)

/-- Definitional expansion of `runBinSearchEarly`. -/
theorem runBinSearchEarly_def (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (lo hi steps : ℕ) :
    runBinSearchEarly cmp B D lo hi steps =
      match steps with
      | 0 => (hi, false, 0)
      | steps' + 1 =>
        let mid := (lo + hi) / 2
        let ord := cmp (B.stepRat D mid)
        if ord == .eq then
          (mid, true, 1)
        else if isStrictBefore D ord then
          let (x, eq, q) := runBinSearchEarly cmp B D mid hi steps'
          (x, eq, q + 1)
        else
          let (x, eq, q) := runBinSearchEarly cmp B D lo mid steps'
          (x, eq, q + 1) := by
  cases steps <;> rfl

@[simp, grind =]
theorem runBinSearchEarly_zero (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction) (lo hi : ℕ) :
    runBinSearchEarly cmp B D lo hi 0 = (hi, false, 0) := by
  rfl

theorem runBinSearchEarly_succ (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (lo hi steps : ℕ) :
    runBinSearchEarly cmp B D lo hi (steps + 1) =
      let mid := (lo + hi) / 2
      let ord := cmp (B.stepRat D mid)
      if ord == .eq then
        (mid, true, 1)
      else if isStrictBefore D ord then
        let (x, eq, q) := runBinSearchEarly cmp B D mid hi steps
        (x, eq, q + 1)
      else
        let (x, eq, q) := runBinSearchEarly cmp B D lo mid steps
        (x, eq, q + 1) := by
  rfl

/-- Exact specification of early-termination binary search `runBinSearchEarly`: when `1 ≤ x`,
`BracketedAtStep B D x α`, `lo < x ≤ hi`, `hi - lo = 2 ^ steps`, and `B.stepRat D hi ≠ α`,
`runBinSearchEarly` returns `(x, decide (B.stepRat D x = α), q)` for some `q ≤ steps`. -/
theorem runBinSearchEarly_spec {B : SBBracket} {D : Direction} {x lo hi steps : ℕ} {α : ℚ}
    (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α) (hlo : lo < x) (hhi : x ≤ hi)
    (hwidth : hi - lo = 2 ^ steps) (hne : B.stepRat D hi ≠ α) :
    ∃ q, runBinSearchEarly (ratOracle α) B D lo hi steps =
      (x, decide (B.stepRat D x = α), q) ∧ q ≤ steps := by
  induction steps generalizing lo hi with
  | zero =>
    have hxeq : hi = x := by
      rw [pow_zero] at hwidth
      omega
    subst hxeq
    refine ⟨0, ?_, le_rfl⟩
    simp [hne]
  | succ steps ih =>
    rw [runBinSearchEarly_succ]
    have hmid : (lo + hi) / 2 = lo + 2 ^ steps := by
      rw [pow_succ'] at hwidth
      omega
    set mid := (lo + hi) / 2
    by_cases hmid_eq : B.stepRat D mid = α
    · have hmx : mid = x := eq_of_stepRat_eq_of_bracketedAtStep hx hbr hmid_eq
      subst hmx
      refine ⟨1, ?_, by omega⟩
      simp [hmid_eq]
    · have hbeq : (ratOracle α (B.stepRat D mid) == .eq) = false := by
        rw [ratOracle_beq_eq_decide, decide_eq_false hmid_eq]
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hbeq ▸ hp) Bool.false_ne_true)]
      by_cases hlt : mid < x
      · have hbef : isStrictBefore D (ratOracle α (B.stepRat D mid)) = true :=
          (isStrictBefore_ratOracle_iff hx hbr).mpr hlt
        have hwidth' : hi - mid = 2 ^ steps := by
          rw [pow_succ'] at hwidth
          omega
        rcases ih hlt hhi hwidth' hne with ⟨q, hrun, hq⟩
        refine ⟨q + 1, ?_, by omega⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hbef hn), hrun]
      · have hbef : isStrictBefore D (ratOracle α (B.stepRat D mid)) = false :=
          Bool.eq_false_iff.mpr (fun h ↦ hlt ((isStrictBefore_ratOracle_iff hx hbr).mp h))
        have hle : x ≤ mid := by omega
        have hwidth' : mid - lo = 2 ^ steps := by omega
        rcases ih hlo hle hwidth' hmid_eq with ⟨q, hrun, hq⟩
        refine ⟨q + 1, ?_, by omega⟩
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hbef ▸ hp) Bool.false_ne_true), hrun]

/-- When `B.stepRat D x ≠ α`, `runBinSearchEarly` performs the full `steps` queries and returns
`(x, false, steps)`. -/
theorem runBinSearchEarly_of_ne {B : SBBracket} {D : Direction} {x lo hi steps : ℕ} {α : ℚ}
    (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α) (hlo : lo < x) (hhi : x ≤ hi)
    (hwidth : hi - lo = 2 ^ steps) (hne_hi : B.stepRat D hi ≠ α)
    (hne_x : B.stepRat D x ≠ α) :
    runBinSearchEarly (ratOracle α) B D lo hi steps = (x, false, steps) := by
  induction steps generalizing lo hi with
  | zero =>
    have hxeq : hi = x := by
      rw [pow_zero] at hwidth
      omega
    subst hxeq
    simp
  | succ steps ih =>
    rw [runBinSearchEarly_succ]
    have hmid : (lo + hi) / 2 = lo + 2 ^ steps := by
      rw [pow_succ'] at hwidth
      omega
    set mid := (lo + hi) / 2
    have hmid_eq : B.stepRat D mid ≠ α := by
      intro heq
      have hmx : mid = x := eq_of_stepRat_eq_of_bracketedAtStep hx hbr heq
      exact hne_x (hmx ▸ heq)
    have hbeq : (ratOracle α (B.stepRat D mid) == .eq) = false := by
      rw [ratOracle_beq_eq_decide, decide_eq_false hmid_eq]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hbeq ▸ hp) Bool.false_ne_true)]
    by_cases hlt : mid < x
    · have hbef : isStrictBefore D (ratOracle α (B.stepRat D mid)) = true :=
        (isStrictBefore_ratOracle_iff hx hbr).mpr hlt
      have hwidth' : hi - mid = 2 ^ steps := by
        rw [pow_succ'] at hwidth
        omega
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hbef hn), ih hlt hhi hwidth' hne_hi]
    · have hbef : isStrictBefore D (ratOracle α (B.stepRat D mid)) = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hlt ((isStrictBefore_ratOracle_iff hx hbr).mp h))
      have hle : x ≤ mid := by omega
      have hwidth' : mid - lo = 2 ^ steps := by omega
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hbef ▸ hp) Bool.false_ne_true),
        ih hlo hle hwidth' hmid_eq]

/-! ### Claim 2 on Actual Oracle Execution -/

/-- **Claim 2**: for any segment length $x \ge 1$ bracketed by `B` along
`D`, running `runExpSearch` followed by `runBinSearch` returns `x`, exact equality flag
`decide (B.stepRat D x = α)`, and exact total queries `Nat.log 2 x + 1 + Nat.log 2 x = queryCost x`.
-/
theorem claim_two_expSearch_binSearch {B : SBBracket} {D : Direction} {x fuel : ℕ} {α : ℚ}
    (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α) (hfuel : Nat.log 2 x + 1 ≤ fuel) :
    (match runExpSearch (ratOracle α) B D fuel with
      | none => none
      | some (k, hitEq, qExp) =>
        let (x', eq, qBin) :=
          runBinSearch (ratOracle α) B D (2 ^ (k - 1) - 1) (2 ^ k - 1) hitEq (k - 1)
        some (x', eq, qExp + qBin)) =
      some (x, decide (B.stepRat D x = α), queryCost x) := by
  rw [runExpSearch_spec hx hbr hfuel]
  dsimp only
  have hdyad := expSearchExp_dyadic_mem hx
  have hwidth := dyadicInterval_width x
  rw [expSearchExp_def] at hdyad hwidth
  rw [binSearchQueries_def] at hwidth
  rw [Nat.add_sub_cancel] at hdyad hwidth ⊢
  rw [runBinSearch_spec hx hbr hdyad.1 hdyad.2 hwidth rfl]
  dsimp only
  rw [queryCost_def]
  ring_nf

/-- Early-termination version of Claim 2: running `runExpSearch` (stopping immediately if `hitEq` is
`true`) followed by `runBinSearchEarly` returns `x` and `decide (B.stepRat D x = α)` in at most
`queryCost x` queries, with exact equality `queryCost x` whenever `B.stepRat D x ≠ α` or `x = 1`.
-/
theorem claim_two_expSearch_binSearchEarly {B : SBBracket} {D : Direction} {x fuel : ℕ} {α : ℚ}
    (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α) (hfuel : Nat.log 2 x + 1 ≤ fuel) :
    ∃ q,
      (match runExpSearch (ratOracle α) B D fuel with
        | none => none
        | some (k, hitEq, qExp) =>
          if hitEq then
            some (2 ^ k - 1, true, qExp)
          else
            let (x', eq, qBin) :=
              runBinSearchEarly (ratOracle α) B D (2 ^ (k - 1) - 1) (2 ^ k - 1) (k - 1)
            some (x', eq, qExp + qBin)) =
        some (x, decide (B.stepRat D x = α), q) ∧
      q ≤ queryCost x ∧
      (B.stepRat D x ≠ α ∨ x = 1 → q = queryCost x) := by
  rw [runExpSearch_spec hx hbr hfuel]
  dsimp only
  set k := Nat.log 2 x + 1
  by_cases hhit : B.stepRat D (2 ^ k - 1) = α
  · have hkx : 2 ^ k - 1 = x := eq_of_stepRat_eq_of_bracketedAtStep hx hbr hhit
    have hxeq : B.stepRat D x = α := hkx ▸ hhit
    refine ⟨k, ?_, ?_, ?_⟩
    · simp [hkx, hxeq]
    · rw [queryCost_def]
      omega
    · rintro (hne | rfl)
      · exact absurd hxeq hne
      · simp [k]
  · have hdyad := expSearchExp_dyadic_mem hx
    have hwidth := dyadicInterval_width x
    rw [expSearchExp_def] at hdyad hwidth
    rw [binSearchQueries_def] at hwidth
    change 2 ^ (k - 1) - 1 < x ∧ x ≤ 2 ^ k - 1 at hdyad
    change (2 ^ k - 1) - (2 ^ (k - 1) - 1) = 2 ^ Nat.log 2 x at hwidth
    have hsub : k - 1 = Nat.log 2 x := Nat.add_sub_cancel _ 1
    rcases runBinSearchEarly_spec hx hbr hdyad.1 hdyad.2 (hsub ▸ hwidth) hhit with
      ⟨qBin, hrun, hqBin⟩
    rw [hsub] at hrun
    refine ⟨k + qBin, ?_, ?_, ?_⟩
    · rw [hsub]
      simp only [decide_eq_false hhit, Bool.false_eq_true, ↓reduceIte, hrun]
    · rw [queryCost_def]
      omega
    · rintro (hne | rfl)
      · have hrun_ne :=
          runBinSearchEarly_of_ne hx hbr hdyad.1 hdyad.2 (hsub ▸ hwidth) hhit hne
        rw [hsub] at hrun_ne
        have hq_eq : qBin = Nat.log 2 x := by
          have hpair := hrun.symm.trans hrun_ne
          exact (Prod.mk.inj (Prod.mk.inj hpair).2).2
        rw [queryCost_def, hq_eq]
        omega
      · have hk1 : k = 1 := by simp [k]
        have hq0 : qBin = 0 := by omega
        simp [hk1, hq0]

/-! ### Algorithm 2 (`rational_search`): Standard and Early-Termination -/

/-- Algorithm 2 (`rational_search`) starting from bracket `B` and direction `D` with segment fuel
`segFuel` and per-segment exponential-search fuel `expFuel`. -/
def runRationalSearchFrom (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (segFuel expFuel : ℕ) : Option (ℚ × ℕ) :=
  match segFuel with
  | 0 => none
  | segFuel' + 1 =>
    match runExpSearch cmp B D expFuel with
    | none => none
    | some (k, hitEq, qExp) =>
      let (x, isEq, qBin) :=
        runBinSearch cmp B D (2 ^ (k - 1) - 1) (2 ^ k - 1) hitEq (k - 1)
      if isEq then
        some (B.stepRat D x, qExp + qBin)
      else if hx : 1 ≤ x then
        match runRationalSearchFrom cmp (B.advanceSegment D x hx) D.flip segFuel' expFuel with
        | none => none
        | some (res, qRest) => some (res, qExp + qBin + qRest)
      else
        none

/-- Definitional expansion of `runRationalSearchFrom`. -/
theorem runRationalSearchFrom_def (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (segFuel expFuel : ℕ) :
    runRationalSearchFrom cmp B D segFuel expFuel =
      match segFuel with
      | 0 => none
      | segFuel' + 1 =>
        match runExpSearch cmp B D expFuel with
        | none => none
        | some (k, hitEq, qExp) =>
          let (x, isEq, qBin) :=
            runBinSearch cmp B D (2 ^ (k - 1) - 1) (2 ^ k - 1) hitEq (k - 1)
          if isEq then
            some (B.stepRat D x, qExp + qBin)
          else if hx : 1 ≤ x then
            match runRationalSearchFrom cmp (B.advanceSegment D x hx) D.flip segFuel' expFuel with
            | none => none
            | some (res, qRest) => some (res, qExp + qBin + qRest)
          else
            none := by
  cases segFuel <;> rfl

@[simp, grind =]
theorem runRationalSearchFrom_zero (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (expFuel : ℕ) :
    runRationalSearchFrom cmp B D 0 expFuel = none := by
  rfl

theorem runRationalSearchFrom_succ (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (segFuel expFuel : ℕ) :
    runRationalSearchFrom cmp B D (segFuel + 1) expFuel =
      match runExpSearch cmp B D expFuel with
      | none => none
      | some (k, hitEq, qExp) =>
        let (x, isEq, qBin) :=
          runBinSearch cmp B D (2 ^ (k - 1) - 1) (2 ^ k - 1) hitEq (k - 1)
        if isEq then
          some (B.stepRat D x, qExp + qBin)
        else if hx : 1 ≤ x then
          match runRationalSearchFrom cmp (B.advanceSegment D x hx) D.flip segFuel expFuel with
          | none => none
          | some (res, qRest) => some (res, qExp + qBin + qRest)
        else
          none := by
  rfl

/-- Top-level Algorithm 2 (`rational_search`) initialized at `(SBBracket.unit, Direction.left)`. -/
def runRationalSearch (cmp : ℚ → Ordering) (segFuel expFuel : ℕ) : Option (ℚ × ℕ) :=
  runRationalSearchFrom cmp SBBracket.unit .left segFuel expFuel

/-- Definitional formula for `runRationalSearch`. -/
theorem runRationalSearch_def (cmp : ℚ → Ordering) (segFuel expFuel : ℕ) :
    runRationalSearch cmp segFuel expFuel =
      runRationalSearchFrom cmp SBBracket.unit .left segFuel expFuel := by
  rfl

/-- Early-termination Algorithm 2 (`rational_search`) starting from bracket `B` and direction `D`:
stops immediately if `hitEq = true` after `runExpSearch`, otherwise invokes `runBinSearchEarly`. -/
def runRationalSearchEarlyFrom (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (segFuel expFuel : ℕ) : Option (ℚ × ℕ) :=
  match segFuel with
  | 0 => none
  | segFuel' + 1 =>
    match runExpSearch cmp B D expFuel with
    | none => none
    | some (k, hitEq, qExp) =>
      if hitEq then
        some (B.stepRat D (2 ^ k - 1), qExp)
      else
        let (x, isEq, qBin) :=
          runBinSearchEarly cmp B D (2 ^ (k - 1) - 1) (2 ^ k - 1) (k - 1)
        if isEq then
          some (B.stepRat D x, qExp + qBin)
        else if hx : 1 ≤ x then
          match
            runRationalSearchEarlyFrom cmp (B.advanceSegment D x hx) D.flip segFuel' expFuel
          with
          | none => none
          | some (res, qRest) => some (res, qExp + qBin + qRest)
        else
          none

/-- Definitional expansion of `runRationalSearchEarlyFrom`. -/
theorem runRationalSearchEarlyFrom_def (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (segFuel expFuel : ℕ) :
    runRationalSearchEarlyFrom cmp B D segFuel expFuel =
      match segFuel with
      | 0 => none
      | segFuel' + 1 =>
        match runExpSearch cmp B D expFuel with
        | none => none
        | some (k, hitEq, qExp) =>
          if hitEq then
            some (B.stepRat D (2 ^ k - 1), qExp)
          else
            let (x, isEq, qBin) :=
              runBinSearchEarly cmp B D (2 ^ (k - 1) - 1) (2 ^ k - 1) (k - 1)
            if isEq then
              some (B.stepRat D x, qExp + qBin)
            else if hx : 1 ≤ x then
              match
                runRationalSearchEarlyFrom cmp (B.advanceSegment D x hx) D.flip segFuel' expFuel
              with
              | none => none
              | some (res, qRest) => some (res, qExp + qBin + qRest)
            else
              none := by
  cases segFuel <;> rfl

@[simp, grind =]
theorem runRationalSearchEarlyFrom_zero (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (expFuel : ℕ) :
    runRationalSearchEarlyFrom cmp B D 0 expFuel = none := by
  rfl

theorem runRationalSearchEarlyFrom_succ (cmp : ℚ → Ordering) (B : SBBracket) (D : Direction)
    (segFuel expFuel : ℕ) :
    runRationalSearchEarlyFrom cmp B D (segFuel + 1) expFuel =
      match runExpSearch cmp B D expFuel with
      | none => none
      | some (k, hitEq, qExp) =>
        if hitEq then
          some (B.stepRat D (2 ^ k - 1), qExp)
        else
          let (x, isEq, qBin) :=
            runBinSearchEarly cmp B D (2 ^ (k - 1) - 1) (2 ^ k - 1) (k - 1)
          if isEq then
            some (B.stepRat D x, qExp + qBin)
          else if hx : 1 ≤ x then
            match
              runRationalSearchEarlyFrom cmp (B.advanceSegment D x hx) D.flip segFuel expFuel
            with
            | none => none
            | some (res, qRest) => some (res, qExp + qBin + qRest)
          else
            none := by
  rfl

/-- Top-level early-termination Algorithm 2 (`rational_search`) initialized at
`(SBBracket.unit, Direction.left)`. -/
def runRationalSearchEarly (cmp : ℚ → Ordering) (segFuel expFuel : ℕ) : Option (ℚ × ℕ) :=
  runRationalSearchEarlyFrom cmp SBBracket.unit .left segFuel expFuel

/-- Definitional formula for `runRationalSearchEarly`. -/
theorem runRationalSearchEarly_def (cmp : ℚ → Ordering) (segFuel expFuel : ℕ) :
    runRationalSearchEarly cmp segFuel expFuel =
      runRationalSearchEarlyFrom cmp SBBracket.unit .left segFuel expFuel := by
  rfl

/-! ### Bracket Containment and Fuel Sufficiency Lemmas -/

private theorem advanceSegment_sub_Icc (B : SBBracket) (D : Direction) {x : ℕ} (hx : 1 ≤ x) :
    B.leftRat ≤ (B.advanceSegment D x hx).leftRat ∧
      (B.advanceSegment D x hx).rightRat ≤ B.rightRat := by
  cases D
  · rw [SBBracket.advanceSegment_left_leftRat, SBBracket.advanceSegment_left_rightRat]
    refine ⟨le_of_lt (B.stepRat_left_mem_Ioo hx).1, ?_⟩
    simpa [SBBracket.stepRat_left_zero] using
      B.stepRat_left_strictAnti.antitone (Nat.zero_le (x - 1))
  · rw [SBBracket.advanceSegment_right_leftRat, SBBracket.advanceSegment_right_rightRat]
    refine ⟨?_, le_of_lt (B.stepRat_right_mem_Ioo hx).2⟩
    simpa [SBBracket.stepRat_right_zero] using
      B.stepRat_right_strictMono.monotone (Nat.zero_le (x - 1))

private theorem foldl_compressedStep_sub_Icc (B : SBBracket) (D : Direction) {ys : List ℕ}
    (hys : ValidCompressedPath ys) :
    B.leftRat ≤ (ys.foldl compressedStep (B, D)).1.leftRat ∧
      (ys.foldl compressedStep (B, D)).1.rightRat ≤ B.rightRat := by
  induction ys generalizing B D with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons y rest ih =>
    have hys' : ∀ z ∈ y :: rest, 1 ≤ z := validCompressedPath_iff.mp hys
    have hy : 1 ≤ y := hys' y List.mem_cons_self
    have hrest : ValidCompressedPath rest :=
      validCompressedPath_iff.mpr (fun z hz ↦ hys' z (List.mem_cons_of_mem y hz))
    rw [List.foldl_cons, compressedStep_of_one_le (B, D) hy]
    obtain ⟨hl₁, hr₁⟩ := advanceSegment_sub_Icc B D hy
    obtain ⟨hl₂, hr₂⟩ := ih (B.advanceSegment D y hy) D.flip hrest
    exact ⟨hl₁.trans hl₂, hr₂.trans hr₁⟩

/-- **Bracket containment**: for any valid compressed paths `xs` and `ys` with `ys ≠ []`,
`evalCompressedRat (xs ++ ys)` lies strictly inside `(B.leftRat, B.rightRat)` where
`(B, D) = traverseCompressed xs`. -/
theorem evalCompressedRat_append_mem_Ioo {xs ys : List ℕ} (_hxs : ValidCompressedPath xs)
    (hys : ValidCompressedPath ys) (hne : ys ≠ []) :
    (traverseCompressed xs).1.leftRat < evalCompressedRat (xs ++ ys) ∧
      evalCompressedRat (xs ++ ys) < (traverseCompressed xs).1.rightRat := by
  rcases ys.eq_nil_or_concat with rfl | ⟨init, y, rfl⟩
  · exact absurd rfl hne
  · rw [List.concat_eq_append] at hys ⊢
    have hys' : ∀ z ∈ init ++ [y], 1 ≤ z := validCompressedPath_iff.mp hys
    have hinit : ValidCompressedPath init :=
      validCompressedPath_iff.mpr (fun z hz ↦ hys' z (List.mem_append_left [y] hz))
    have hy : 1 ≤ y := hys' y (by simp)
    rw [← List.append_assoc, evalCompressedRat_concat (xs ++ init) hy]
    have htrav_app :
        traverseCompressed (xs ++ init) = init.foldl compressedStep (traverseCompressed xs) := by
      rw [traverseCompressed_def, traverseCompressed_def, List.foldl_append]
    have hsub :
        (traverseCompressed xs).1.leftRat ≤ (traverseCompressed (xs ++ init)).1.leftRat ∧
          (traverseCompressed (xs ++ init)).1.rightRat ≤ (traverseCompressed xs).1.rightRat := by
      rw [htrav_app]
      exact foldl_compressedStep_sub_Icc (traverseCompressed xs).1 (traverseCompressed xs).2 hinit
    rcases hstate : traverseCompressed (xs ++ init) with ⟨B', _ | _⟩
    · rw [hstate] at hsub
      dsimp only at hsub ⊢
      obtain ⟨hl, hr⟩ := B'.stepRat_left_mem_Ioo hy
      exact ⟨lt_of_le_of_lt hsub.1 hl, lt_of_lt_of_le hr hsub.2⟩
    · rw [hstate] at hsub
      dsimp only at hsub ⊢
      obtain ⟨hl, hr⟩ := B'.stepRat_right_mem_Ioo hy
      exact ⟨lt_of_le_of_lt hsub.1 hl, lt_of_lt_of_le hr hsub.2⟩

/-- For any valid compressed path `xs`, `xs.length < segDen xs`. -/
theorem length_lt_segDen {xs : List ℕ} (hxs : ValidCompressedPath xs) :
    xs.length < segDen xs := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton init x ih =>
    have hxs' : ∀ y ∈ init ++ [x], 1 ≤ y := validCompressedPath_iff.mp hxs
    have hinit : ValidCompressedPath init :=
      validCompressedPath_iff.mpr (fun y hy ↦ hxs' y (List.mem_append_left [x] hy))
    have hx : 1 ≤ x := hxs' x (by simp)
    have hih := ih hinit
    have hprev : 1 ≤ prevSegDen init := one_le_prevSegDen init
    have hmul : 0 < x * prevSegDen init := Nat.mul_pos hx hprev
    rw [List.length_append, List.length_singleton, segDen_concat]
    omega

private theorem mem_le_segDen {xs : List ℕ} (hxs : ValidCompressedPath xs) :
    ∀ x ∈ xs, x ≤ segDen xs := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton init y ih =>
    have hxs' : ∀ z ∈ init ++ [y], 1 ≤ z := validCompressedPath_iff.mp hxs
    have hinit : ValidCompressedPath init :=
      validCompressedPath_iff.mpr (fun z hz ↦ hxs' z (List.mem_append_left [y] hz))
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (ih hinit z hz).trans (segDen_le_segDen_concat init y)
    · rw [List.mem_singleton.mp hz, segDen_concat]
      have hprev : 1 ≤ prevSegDen init := one_le_prevSegDen init
      have hmul : y ≤ y * prevSegDen init := Nat.le_mul_of_pos_right y hprev
      omega

/-- For any valid compressed path `xs` and every `x ∈ xs`, `Nat.log 2 x + 1 ≤ segDen xs`. -/
theorem log_add_one_le_segDen {xs : List ℕ} (hxs : ValidCompressedPath xs) :
    ∀ x ∈ xs, Nat.log 2 x + 1 ≤ segDen xs := by
  intro x hx_mem
  have hx : 1 ≤ x := (validCompressedPath_iff.mp hxs) x hx_mem
  have hlog_lt : Nat.log 2 x < 2 ^ Nat.log 2 x := Nat.lt_two_pow_self
  have hpow_le : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hx_le : x ≤ segDen xs := mem_le_segDen hxs x hx_mem
  omega

/-! ### Correctness and Query-Count Theorems for Algorithm 2 -/

private theorem validCompressedPath_cons_iff {x : ℕ} {rest : List ℕ} :
    ValidCompressedPath (x :: rest) ↔ 1 ≤ x ∧ ValidCompressedPath rest := by
  simp only [validCompressedPath_iff, List.mem_cons, forall_eq_or_imp]

private theorem validCompressedPath_append_iff {xs ys : List ℕ} :
    ValidCompressedPath (xs ++ ys) ↔ ValidCompressedPath xs ∧ ValidCompressedPath ys := by
  simp only [validCompressedPath_iff, List.mem_append]
  aesop

/-- General suffix correctness for `runRationalSearchFrom` starting after a valid prefix `pref`. -/
theorem runRationalSearchFrom_spec {pref xs : List ℕ} {segFuel expFuel : ℕ}
    (hpref : ValidCompressedPath pref) (hxs : ValidCompressedPath xs) (hne : xs ≠ [])
    (hseg : xs.length ≤ segFuel) (hexp : ∀ x ∈ xs, Nat.log 2 x + 1 ≤ expFuel) :
    runRationalSearchFrom (ratOracle (evalCompressedRat (pref ++ xs)))
        (traverseCompressed pref).1 (traverseCompressed pref).2 segFuel expFuel =
      some (evalCompressedRat (pref ++ xs), pathQueryCost xs) := by
  induction xs generalizing pref segFuel with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    rcases validCompressedPath_cons_iff.mp hxs with ⟨hx, hrest⟩
    have h1_le : 1 ≤ segFuel := by
      simp only [List.length_cons] at hseg
      omega
    obtain ⟨segFuel', rfl⟩ := Nat.exists_eq_add_of_le' h1_le
    have hx_exp : Nat.log 2 x + 1 ≤ expFuel := hexp x List.mem_cons_self
    have hrest_exp : ∀ y ∈ rest, Nat.log 2 y + 1 ≤ expFuel :=
      fun y hy ↦ hexp y (List.mem_cons_of_mem x hy)
    rw [runRationalSearchFrom_succ]
    set α := evalCompressedRat (pref ++ x :: rest)
    set B := (traverseCompressed pref).1
    set D := (traverseCompressed pref).2
    have hdyad := expSearchExp_dyadic_mem hx
    have hwidth := dyadicInterval_width x
    rw [expSearchExp_def] at hdyad hwidth
    rw [binSearchQueries_def] at hwidth
    rcases eq_or_ne rest [] with rfl | hrest_ne
    · have hα : α = B.stepRat D x := evalCompressedRat_concat pref hx
      have hbr : BracketedAtStep B D x α := hα ▸ bracketedAtStep_self B D hx
      rw [runExpSearch_spec hx hbr hx_exp]
      dsimp only
      rw [Nat.add_sub_cancel] at hdyad hwidth ⊢
      rw [runBinSearch_spec hx hbr hdyad.1 hdyad.2 hwidth rfl]
      dsimp only
      have hcost : Nat.log 2 x + 1 + Nat.log 2 x = pathQueryCost [x] := by
        rw [pathQueryCost_singleton, queryCost_def]
        omega
      simp [← hα, hcost]
    · have hprefx : ValidCompressedPath (pref ++ [x]) :=
        validCompressedPath_append_iff.mpr
          ⟨hpref, validCompressedPath_cons_iff.mpr ⟨hx, by simp⟩⟩
      have hmem :
          (traverseCompressed (pref ++ [x])).1.leftRat < α ∧
            α < (traverseCompressed (pref ++ [x])).1.rightRat := by
        simpa [α, List.append_assoc] using
          evalCompressedRat_append_mem_Ioo hprefx hrest hrest_ne
      have htrav :
          traverseCompressed (pref ++ [x]) = (B.advanceSegment D x hx, D.flip) := by
        rw [traverseCompressed_concat, compressedStep_of_one_le _ hx]
      rw [htrav] at hmem
      obtain ⟨hbr, hne_x⟩ := bracketedAtStep_of_mem_Ioo_advanceSegment hx hmem.1 hmem.2
      rw [runExpSearch_spec hx hbr hx_exp]
      dsimp only
      rw [Nat.add_sub_cancel] at hdyad hwidth ⊢
      rw [runBinSearch_spec hx hbr hdyad.1 hdyad.2 hwidth rfl]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd ((decide_eq_false hne_x).symm.trans hp)
        Bool.false_ne_true)]
      split_ifs
      have hih := ih hprefx hrest hrest_ne (by simpa using hseg) hrest_exp
      rw [htrav, List.append_assoc, List.singleton_append] at hih
      rw [hih]
      dsimp only
      have hcost : Nat.log 2 x + 1 + Nat.log 2 x = queryCost x := by
        rw [queryCost_def]
        omega
      rw [hcost, pathQueryCost_cons]

private theorem runRationalSearchEarlyFrom_step_of_ne {B : SBBracket} {D : Direction}
    {x segFuel expFuel : ℕ} {α : ℚ} (hx : 1 ≤ x) (hbr : BracketedAtStep B D x α)
    (hx_exp : Nat.log 2 x + 1 ≤ expFuel) (hne_x : B.stepRat D x ≠ α) :
    runRationalSearchEarlyFrom (ratOracle α) B D (segFuel + 1) expFuel =
      match runRationalSearchEarlyFrom (ratOracle α) (B.advanceSegment D x hx) D.flip segFuel
        expFuel
      with
      | none => none
      | some (res, qRest) => some (res, queryCost x + qRest) := by
  rw [runRationalSearchEarlyFrom_succ, runExpSearch_spec hx hbr hx_exp]
  dsimp only
  set k := Nat.log 2 x + 1
  have hhit : B.stepRat D (2 ^ k - 1) ≠ α :=
    fun heq ↦ hne_x (eq_of_stepRat_eq_of_bracketedAtStep hx hbr heq ▸ heq)
  have hdyad := expSearchExp_dyadic_mem hx
  have hwidth := dyadicInterval_width x
  rw [expSearchExp_def] at hdyad hwidth
  rw [binSearchQueries_def] at hwidth
  change 2 ^ (k - 1) - 1 < x ∧ x ≤ 2 ^ k - 1 at hdyad
  change (2 ^ k - 1) - (2 ^ (k - 1) - 1) = 2 ^ Nat.log 2 x at hwidth
  have hsub : k - 1 = Nat.log 2 x := Nat.add_sub_cancel _ 1
  have hrun := runBinSearchEarly_of_ne hx hbr hdyad.1 hdyad.2 (hsub ▸ hwidth) hhit hne_x
  rw [hsub] at hrun
  rw [hsub]
  simp only [decide_eq_false hhit, Bool.false_eq_true, ↓reduceIte, hrun]
  split_ifs
  have hcost : k + Nat.log 2 x = queryCost x := by
    rw [queryCost_def]
    omega
  rw [hcost]
  rfl

/-- General suffix correctness for `runRationalSearchEarlyFrom` starting after a valid prefix
`pref`. -/
theorem runRationalSearchEarlyFrom_spec {pref xs : List ℕ} {segFuel expFuel : ℕ}
    (hpref : ValidCompressedPath pref) (hxs : ValidCompressedPath xs) (hne : xs ≠ [])
    (hseg : xs.length ≤ segFuel) (hexp : ∀ x ∈ xs, Nat.log 2 x + 1 ≤ expFuel) :
    ∃ q,
      runRationalSearchEarlyFrom (ratOracle (evalCompressedRat (pref ++ xs)))
          (traverseCompressed pref).1 (traverseCompressed pref).2 segFuel expFuel =
        some (evalCompressedRat (pref ++ xs), q) ∧
      q ≤ pathQueryCost xs := by
  induction xs generalizing pref segFuel with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    rcases validCompressedPath_cons_iff.mp hxs with ⟨hx, hrest⟩
    have h1_le : 1 ≤ segFuel := by
      simp only [List.length_cons] at hseg
      omega
    obtain ⟨segFuel', rfl⟩ := Nat.exists_eq_add_of_le' h1_le
    have hx_exp : Nat.log 2 x + 1 ≤ expFuel := hexp x List.mem_cons_self
    have hrest_exp : ∀ y ∈ rest, Nat.log 2 y + 1 ≤ expFuel :=
      fun y hy ↦ hexp y (List.mem_cons_of_mem x hy)
    set α := evalCompressedRat (pref ++ x :: rest)
    set B := (traverseCompressed pref).1
    set D := (traverseCompressed pref).2
    rcases eq_or_ne rest [] with rfl | hrest_ne
    · rw [runRationalSearchEarlyFrom_succ]
      have hα : α = B.stepRat D x := evalCompressedRat_concat pref hx
      have hbr : BracketedAtStep B D x α := hα ▸ bracketedAtStep_self B D hx
      rw [runExpSearch_spec hx hbr hx_exp]
      dsimp only
      set k := Nat.log 2 x + 1
      by_cases hhit : B.stepRat D (2 ^ k - 1) = α
      · have hkx : 2 ^ k - 1 = x := eq_of_stepRat_eq_of_bracketedAtStep hx hbr hhit
        refine ⟨k, ?_, ?_⟩
        · simp [hkx, ← hα]
        · rw [pathQueryCost_singleton, queryCost_def]
          omega
      · have hdyad := expSearchExp_dyadic_mem hx
        have hwidth := dyadicInterval_width x
        rw [expSearchExp_def] at hdyad hwidth
        rw [binSearchQueries_def] at hwidth
        change 2 ^ (k - 1) - 1 < x ∧ x ≤ 2 ^ k - 1 at hdyad
        change (2 ^ k - 1) - (2 ^ (k - 1) - 1) = 2 ^ Nat.log 2 x at hwidth
        have hsub : k - 1 = Nat.log 2 x := Nat.add_sub_cancel _ 1
        rcases runBinSearchEarly_spec hx hbr hdyad.1 hdyad.2 (hsub ▸ hwidth) hhit with
          ⟨qBin, hrun, hqBin⟩
        rw [hsub] at hrun
        rw [hsub]
        refine ⟨k + qBin, ?_, ?_⟩
        · simp only [decide_eq_false hhit, Bool.false_eq_true, ↓reduceIte, hrun, ← hα,
            decide_true]
        · rw [pathQueryCost_singleton, queryCost_def]
          omega
    · have hprefx : ValidCompressedPath (pref ++ [x]) :=
        validCompressedPath_append_iff.mpr
          ⟨hpref, validCompressedPath_cons_iff.mpr ⟨hx, by simp⟩⟩
      have hmem :
          (traverseCompressed (pref ++ [x])).1.leftRat < α ∧
            α < (traverseCompressed (pref ++ [x])).1.rightRat := by
        simpa [α, List.append_assoc] using
          evalCompressedRat_append_mem_Ioo hprefx hrest hrest_ne
      have htrav :
          traverseCompressed (pref ++ [x]) = (B.advanceSegment D x hx, D.flip) := by
        rw [traverseCompressed_concat, compressedStep_of_one_le _ hx]
      rw [htrav] at hmem
      obtain ⟨hbr, hne_x⟩ := bracketedAtStep_of_mem_Ioo_advanceSegment hx hmem.1 hmem.2
      rw [runRationalSearchEarlyFrom_step_of_ne hx hbr hx_exp hne_x]
      rcases ih hprefx hrest hrest_ne (by simpa using hseg) hrest_exp with ⟨qRest, hih, hqRest⟩
      rw [htrav, List.append_assoc, List.singleton_append] at hih
      rw [hih]
      dsimp only
      refine ⟨queryCost x + qRest, rfl, ?_⟩
      rw [pathQueryCost_cons]
      omega

/-- General suffix exact query count for `runRationalSearchEarlyFrom` when the remaining path ends
with a unit segment `[1]`. -/
theorem runRationalSearchEarlyFrom_last_one {pref init : List ℕ} {segFuel expFuel : ℕ}
    (hpref : ValidCompressedPath pref) (hinit : ValidCompressedPath init)
    (hseg : (init ++ [1]).length ≤ segFuel)
    (hexp : ∀ x ∈ init ++ [1], Nat.log 2 x + 1 ≤ expFuel) :
    runRationalSearchEarlyFrom (ratOracle (evalCompressedRat (pref ++ (init ++ [1]))))
        (traverseCompressed pref).1 (traverseCompressed pref).2 segFuel expFuel =
      some (evalCompressedRat (pref ++ (init ++ [1])), pathQueryCost (init ++ [1])) := by
  induction init generalizing pref segFuel with
  | nil =>
    have h1_le : 1 ≤ segFuel := by simpa using hseg
    obtain ⟨segFuel', rfl⟩ := Nat.exists_eq_add_of_le' h1_le
    have h1_exp : Nat.log 2 1 + 1 ≤ expFuel := hexp 1 (by simp)
    rw [List.nil_append, runRationalSearchEarlyFrom_succ]
    set B := (traverseCompressed pref).1
    set D := (traverseCompressed pref).2
    have hα : evalCompressedRat (pref ++ [1]) = B.stepRat D 1 :=
      evalCompressedRat_concat pref le_rfl
    have hbr : BracketedAtStep B D 1 (B.stepRat D 1) := bracketedAtStep_self B D le_rfl
    rw [hα, runExpSearch_spec le_rfl hbr h1_exp]
    simp
  | cons x rest ih =>
    rcases validCompressedPath_cons_iff.mp hinit with ⟨hx, hrest⟩
    have h1_le : 1 ≤ segFuel := by
      simp only [List.length_append, List.length_cons] at hseg
      omega
    obtain ⟨segFuel', rfl⟩ := Nat.exists_eq_add_of_le' h1_le
    have hx_exp : Nat.log 2 x + 1 ≤ expFuel := hexp x (by simp)
    have hrest_exp : ∀ y ∈ rest ++ [1], Nat.log 2 y + 1 ≤ expFuel :=
      fun y hy ↦ hexp y (by simp [hy])
    rw [List.cons_append]
    set α := evalCompressedRat (pref ++ x :: (rest ++ [1]))
    set B := (traverseCompressed pref).1
    set D := (traverseCompressed pref).2
    have hprefx : ValidCompressedPath (pref ++ [x]) :=
      validCompressedPath_append_iff.mpr
        ⟨hpref, validCompressedPath_cons_iff.mpr ⟨hx, by simp⟩⟩
    have hrest1 : ValidCompressedPath (rest ++ [1]) :=
      validCompressedPath_append_iff.mpr
        ⟨hrest, validCompressedPath_cons_iff.mpr ⟨le_rfl, by simp⟩⟩
    have hmem :
        (traverseCompressed (pref ++ [x])).1.leftRat < α ∧
          α < (traverseCompressed (pref ++ [x])).1.rightRat := by
      simpa [α, List.append_assoc] using
        evalCompressedRat_append_mem_Ioo hprefx hrest1
          (List.append_ne_nil_of_right_ne_nil rest (List.cons_ne_nil 1 []))
    have htrav :
        traverseCompressed (pref ++ [x]) = (B.advanceSegment D x hx, D.flip) := by
      rw [traverseCompressed_concat, compressedStep_of_one_le _ hx]
    rw [htrav] at hmem
    obtain ⟨hbr, hne_x⟩ := bracketedAtStep_of_mem_Ioo_advanceSegment hx hmem.1 hmem.2
    rw [runRationalSearchEarlyFrom_step_of_ne hx hbr hx_exp hne_x]
    have hseg_rest : (rest ++ [1]).length ≤ segFuel' := by
      simp only [List.length_append, List.length_cons] at hseg ⊢
      omega
    have hih := ih hprefx hrest hseg_rest hrest_exp
    rw [htrav, List.append_assoc, List.singleton_append] at hih
    rw [hih]
    dsimp only
    rw [pathQueryCost_cons]

/-- Exact correctness and query count of Algorithm 2 (`runRationalSearch`) on any nonempty valid
compressed path `xs`: outputs `evalCompressedRat xs` in exact `pathQueryCost xs` queries. -/
theorem runRationalSearch_evalCompressedRat {xs : List ℕ} {segFuel expFuel : ℕ}
    (hxs : ValidCompressedPath xs) (hne : xs ≠ []) (hseg : xs.length ≤ segFuel)
    (hexp : ∀ x ∈ xs, Nat.log 2 x + 1 ≤ expFuel) :
    runRationalSearch (ratOracle (evalCompressedRat xs)) segFuel expFuel =
      some (evalCompressedRat xs, pathQueryCost xs) := by
  rw [runRationalSearch_def]
  simpa using runRationalSearchFrom_spec (pref := []) (by simp) hxs hne hseg hexp

/-- Correctness and query-count upper bound of early-termination Algorithm 2
(`runRationalSearchEarly`) on any nonempty valid compressed path `xs`. -/
theorem runRationalSearchEarly_evalCompressedRat {xs : List ℕ} {segFuel expFuel : ℕ}
    (hxs : ValidCompressedPath xs) (hne : xs ≠ []) (hseg : xs.length ≤ segFuel)
    (hexp : ∀ x ∈ xs, Nat.log 2 x + 1 ≤ expFuel) :
    ∃ q,
      runRationalSearchEarly (ratOracle (evalCompressedRat xs)) segFuel expFuel =
        some (evalCompressedRat xs, q) ∧
      q ≤ pathQueryCost xs := by
  rw [runRationalSearchEarly_def]
  simpa using runRationalSearchEarlyFrom_spec (pref := []) (by simp) hxs hne hseg hexp

/-- Exact query count of early-termination Algorithm 2 (`runRationalSearchEarly`) on any valid
compressed path `init ++ [1]` ending with a unit segment `[1]`. -/
theorem runRationalSearchEarly_evalCompressedRat_last_one {init : List ℕ} {segFuel expFuel : ℕ}
    (hinit : ValidCompressedPath init) (hseg : (init ++ [1]).length ≤ segFuel)
    (hexp : ∀ x ∈ init ++ [1], Nat.log 2 x + 1 ≤ expFuel) :
    runRationalSearchEarly (ratOracle (evalCompressedRat (init ++ [1]))) segFuel expFuel =
      some (evalCompressedRat (init ++ [1]), pathQueryCost (init ++ [1])) := by
  rw [runRationalSearchEarly_def]
  simpa using runRationalSearchEarlyFrom_last_one (pref := []) (by simp) hinit hseg hexp

/-- **Full `(0, 1) ∩ ℚ` termination, correctness, and exact query count for Algorithm 2**: for every
rational `α` with `0 < α` and `α < 1`, and any `segFuel ≥ α.den`, `expFuel ≥ α.den`,
`runRationalSearch (ratOracle α) segFuel expFuel` outputs `α` using
`pathQueryCost (compressedPathOfRat α h0 h1)` comparison queries. -/
theorem runRationalSearch_of_mem_Ioo {α : ℚ} (h0 : 0 < α) (h1 : α < 1)
    {segFuel expFuel : ℕ} (hseg : α.den ≤ segFuel) (hexp : α.den ≤ expFuel) :
    runRationalSearch (ratOracle α) segFuel expFuel =
      some (α, pathQueryCost (compressedPathOfRat α h0 h1)) := by
  set xs := compressedPathOfRat α h0 h1
  have hxs : ValidCompressedPath xs := validCompressedPath_compressedPathOfRat h0 h1
  have hne : xs ≠ [] := compressedPathOfRat_ne_nil h0 h1
  have heval : evalCompressedRat xs = α := evalCompressedRat_compressedPathOfRat h0 h1
  have hden : segDen xs = α.den := segDen_compressedPathOfRat h0 h1
  have hseg' : xs.length ≤ segFuel := (le_of_lt (length_lt_segDen hxs)).trans (hden ▸ hseg)
  have hexp' : ∀ x ∈ xs, Nat.log 2 x + 1 ≤ expFuel :=
    fun x hx ↦ (log_add_one_le_segDen hxs x hx).trans (hden ▸ hexp)
  simpa [heval] using runRationalSearch_evalCompressedRat hxs hne hseg' hexp'

/-- **Full `(0, 1) ∩ ℚ` termination, correctness, and query bound for early-termination
Algorithm 2**: for every rational `α` with `0 < α` and `α < 1`, and any `segFuel ≥ α.den`,
`expFuel ≥ α.den`, `runRationalSearchEarly (ratOracle α) segFuel expFuel` outputs `α` using at most
`pathQueryCost (compressedPathOfRat α h0 h1)` comparison queries. -/
theorem runRationalSearchEarly_of_mem_Ioo {α : ℚ} (h0 : 0 < α) (h1 : α < 1)
    {segFuel expFuel : ℕ} (hseg : α.den ≤ segFuel) (hexp : α.den ≤ expFuel) :
    ∃ q,
      runRationalSearchEarly (ratOracle α) segFuel expFuel = some (α, q) ∧
      q ≤ pathQueryCost (compressedPathOfRat α h0 h1) := by
  set xs := compressedPathOfRat α h0 h1
  have hxs : ValidCompressedPath xs := validCompressedPath_compressedPathOfRat h0 h1
  have hne : xs ≠ [] := compressedPathOfRat_ne_nil h0 h1
  have heval : evalCompressedRat xs = α := evalCompressedRat_compressedPathOfRat h0 h1
  have hden : segDen xs = α.den := segDen_compressedPathOfRat h0 h1
  have hseg' : xs.length ≤ segFuel := (le_of_lt (length_lt_segDen hxs)).trans (hden ▸ hseg)
  have hexp' : ∀ x ∈ xs, Nat.log 2 x + 1 ≤ expFuel :=
    fun x hx ↦ (log_add_one_le_segDen hxs x hx).trans (hden ▸ hexp)
  simpa [heval] using runRationalSearchEarly_evalCompressedRat hxs hne hseg' hexp'

end Papers.arxiv_2512_18036
