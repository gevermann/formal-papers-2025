module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "The Best Two-Term
Underapproximation Using Numbers From Fibonacci-Type Sequences", arXiv:2501.14580 (v1),
https://arxiv.org/abs/2501.14580. Original paper copyright (c) 2025 Mark Shiliaev, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Definitions for Two-Term Greedy Underapproximations Using Fibonacci-Type Sequences

Core definitions, monotonicity and growth properties, canonical Fibonacci/Lucas instances,
threshold functions, and foundational well-definedness APIs for Mark Shiliaev, *The Best Two-Term
Underapproximation Using Numbers From Fibonacci-Type Sequences* (`arXiv:2501.14580v1`).

## Main declarations

- **General-subset greedy underapproximations (`Section 1`)**:
  - `Papers.arxiv_2501_14580.invFloor`: reciprocal floor function `G(θ) = ⌊1 / θ⌋`, with
    `invFloor_def`, `invFloor_pos`, and `invFloor_lt_iff`.
  - `Papers.arxiv_2501_14580.IsUnboundedPosNatSet`: unbounded subsets `A ⊆ ℕ` with positive
    elements, with `isUnboundedPosNatSet_iff`.
  - `Papers.arxiv_2501_14580.greedyStep`, `Papers.arxiv_2501_14580.greedySeq`: recursive
    greedy step and sequence over `A`, with `greedyStep_def`, `greedySeq_def`, `greedySeq_zero`,
    `greedySeq_succ`, `greedyStep_spec`, `sub_sum_greedySeq_pos`, `sum_greedySeq_lt`,
    `sum_greedySeq_le`, `greedySeq_mem`, `invFloor_lt_greedySeq`, `one_div_greedySeq_lt`, and
    `greedySeq_le`.
- **Fibonacci-type sequences (`Section 1` & `Section 4`)**:
  - `Papers.arxiv_2501_14580.fibTypeDiscr`, `Papers.arxiv_2501_14580.IsFibTypeSeq`:
    discriminant `χ = a_0^2 + a_1 a_0 - a_1^2` and defining conditions (a)–(c), with
    `fibTypeDiscr_def`, `isFibTypeSeq_iff`, `IsFibTypeSeq.pos`, `IsFibTypeSeq.one_le`,
    `IsFibTypeSeq.lt_succ`, `IsFibTypeSeq.strictMonoOn_Ici_one`, `IsFibTypeSeq.natCast_le`, and
    `IsFibTypeSeq.exists_one_div_lt`.
  - `Papers.arxiv_2501_14580.fibShiftSeq`, `Papers.arxiv_2501_14580.lucasShiftSeq`: canonical
    shifted Fibonacci (`F_{n+1}`) and Lucas (`L_{n+2}`) sequences, with `isFibTypeSeq_fibShiftSeq`
    and `isFibTypeSeq_lucasShiftSeq`, plus sharpness counterexamples `not_isFibTypeSeq_lucas` and
    `not_isFibTypeSeq_fib_add_two`.
- **Greedy two-term underapproximations (`Section 1` & `Section 3`)**:
  - `Papers.arxiv_2501_14580.greedyFirstIdx`, `Papers.arxiv_2501_14580.greedySecondIdx`,
    `Papers.arxiv_2501_14580.greedyTwoTerm`,
    `Papers.arxiv_2501_14580.twoTermUnderapproxSet`: compiled first and second greedy indices,
    greedy two-term underapproximation `𝒢(θ)`, and candidate set `𝒜(θ, 2)` allowing repeated
    indices (`1 ≤ m ≤ n`).
  - `Papers.arxiv_2501_14580.strictGreedySecondIdx`,
    `Papers.arxiv_2501_14580.strictGreedyTwoTerm`,
    `Papers.arxiv_2501_14580.strictTwoTermUnderapproxSet`: distinct-term variants (`1 ≤ m < n`),
    together with agreement lemmas when `2 ≤ greedyFirstIdx a θ` (and for all `θ ∈ (0, 1]` when
    `a 1 = 1`, in particular for `fibShiftSeq`).
- **Thresholds (`Section 1`)**:
  - `Papers.arxiv_2501_14580.xiThreshold`: threshold index `ξ(n)`, with `xiThreshold_mem_iff`,
    `remark_xiThreshold_zero_lt`, `isGreatest_xiThreshold`, `xiThreshold_spec_le`,
    `lt_of_xiThreshold_lt`, `xiThreshold_eq_iff`, and `two_le_xiThreshold`.
  - `Papers.arxiv_2501_14580.firstRepeatThreshold`: cutoff index for repeated-denominator
    comparison at `greedyFirstIdx a θ = 1` when `a 0 < a 1`, with `isGreatest_firstRepeatThreshold`
    and `four_le_firstRepeatThreshold`.

## Source correspondence

In `main.tex`:
- Section 1 (lines 204–207, general greedy step and sequence): `invFloor`,
  `IsUnboundedPosNatSet`, `greedyStep`, `greedySeq`.
- Section 1 (lines 214–220, Conditions (a)–(c) and strict monotonicity): `fibTypeDiscr`,
  `IsFibTypeSeq`, `IsFibTypeSeq.strictMonoOn_Ici_one`.
- Section 1 (lines 228–237, `g_1`, `g_2`, `𝒢`, `𝒜(θ, 2)`) and Section 3 (line 391,
  `ℓ_2 > ℓ_1`): `greedyFirstIdx`, `greedySecondIdx`, `greedyTwoTerm`, `twoTermUnderapproxSet`,
  `strictGreedySecondIdx`, `strictGreedyTwoTerm`, `strictTwoTermUnderapproxSet`.
- Section 1, Theorem `\ref{m1}` (`\label{e6}`, line 244) and Remark 1.2 (lines 249–258):
  `xiThreshold`, `remark_xiThreshold_zero_lt`, `isGreatest_xiThreshold`, `two_le_xiThreshold`.
- Section 4 (lines 407–408 and 437): `fibShiftSeq`, `isFibTypeSeq_fibShiftSeq`,
  `lucasShiftSeq`, `isFibTypeSeq_lucasShiftSeq`.

## Formalization Notes

Section 1 of the source defines `g_2(θ)` with `n ≥ g_1(θ)` and `𝒜(θ, 2)` with `1 ≤ m ≤ n`, whereas
the proof in Section 3 searches over distinct indices `ℓ_2 > ℓ_1 > g_1(θ)`. Both variants and
their equality criterion `2 ≤ greedyFirstIdx a θ` are formalized here alongside
`firstRepeatThreshold` for the `greedyFirstIdx a θ = 1`, `a 0 < a 1` repeated-denominator regime.
-/

public section

namespace Papers.arxiv_2501_14580

/-! ### General-subset greedy step and sequence -/

/-- Reciprocal floor function `G(θ) = ⌊1 / θ⌋₊`. -/
noncomputable def invFloor (θ : ℝ) : ℕ := ⌊1 / θ⌋₊

/-- Defining equation for `invFloor`. -/
theorem invFloor_def (θ : ℝ) : invFloor θ = ⌊1 / θ⌋₊ := by rfl

/-- On `(0, 1]`, the reciprocal floor `invFloor θ` is at least `1`. -/
theorem invFloor_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : 1 ≤ invFloor θ := by
  rw [invFloor_def, Nat.le_floor_iff (one_div_nonneg.mpr h0.le)]
  simpa using (one_le_div h0).mpr h1

/-- For `0 < θ` and `0 < a`, `invFloor θ < a` if and only if `(1 : ℝ) / a < θ`. -/
theorem invFloor_lt_iff {θ : ℝ} (hθ : 0 < θ) {a : ℕ} (ha : 0 < a) :
    invFloor θ < a ↔ (1 : ℝ) / a < θ := by
  have ha_real : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  rw [invFloor_def, Nat.floor_lt (one_div_nonneg.mpr hθ.le), div_lt_iff₀ hθ, div_lt_iff₀ ha_real,
    mul_comm]

/-- A subset `A ⊆ ℕ` consisting of positive integers (`1 ≤ a`) that is unbounded above. -/
def IsUnboundedPosNatSet (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a) ∧ ∀ N : ℕ, ∃ a ∈ A, N < a

/-- Characterization of `IsUnboundedPosNatSet`. -/
@[simp, grind =]
theorem isUnboundedPosNatSet_iff (A : Set ℕ) :
    IsUnboundedPosNatSet A ↔ (∀ a ∈ A, 1 ≤ a) ∧ ∀ N : ℕ, ∃ a ∈ A, N < a :=
  Iff.rfl

/-- Every element of an `IsUnboundedPosNatSet` is at least `1`. -/
theorem IsUnboundedPosNatSet.one_le {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {a : ℕ}
    (ha : a ∈ A) : 1 ≤ a :=
  hA.1 a ha

/-- Every element of an `IsUnboundedPosNatSet` is strictly positive. -/
theorem IsUnboundedPosNatSet.pos {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {a : ℕ}
    (ha : a ∈ A) : 0 < a :=
  hA.one_le ha

/-- An `IsUnboundedPosNatSet` contains an element strictly above any given natural number. -/
theorem IsUnboundedPosNatSet.exists_gt {A : Set ℕ} (hA : IsUnboundedPosNatSet A) (N : ℕ) :
    ∃ a ∈ A, N < a :=
  hA.2 N

/-- Single greedy step over `A`: the smallest `a ∈ A` with `invFloor r < a`. -/
noncomputable def greedyStep (A : Set ℕ) (r : ℝ) : ℕ :=
  sInf {a ∈ A | invFloor r < a}

/-- Defining equation for `greedyStep`. -/
theorem greedyStep_def (A : Set ℕ) (r : ℝ) :
    greedyStep A r = sInf {a ∈ A | invFloor r < a} :=
  by rfl

/-- Specification of `greedyStep A r` for an unbounded positive set `A` and `0 < r`. -/
theorem greedyStep_spec {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {r : ℝ} (hr : 0 < r) :
    greedyStep A r ∈ A ∧ invFloor r < greedyStep A r ∧ (1 : ℝ) / greedyStep A r < r ∧
      ∀ a ∈ A, invFloor r < a → greedyStep A r ≤ a := by
  let S : Set ℕ := {a ∈ A | invFloor r < a}
  have hne : S.Nonempty := hA.exists_gt (invFloor r)
  have hmem : greedyStep A r ∈ S := Nat.sInf_mem hne
  have haA : greedyStep A r ∈ A := hmem.1
  have hfloor : invFloor r < greedyStep A r := hmem.2
  have hpos : 0 < greedyStep A r := hA.pos haA
  refine ⟨haA, hfloor, (invFloor_lt_iff hr hpos).mp hfloor, ?_⟩
  intro a ha hfa
  exact Nat.sInf_le ⟨ha, hfa⟩

/-- `greedyStep A r` belongs to `A` when `A` is unbounded positive and `0 < r`. -/
theorem greedyStep_mem {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {r : ℝ} (hr : 0 < r) :
    greedyStep A r ∈ A :=
  (greedyStep_spec hA hr).1

/-- `1 ≤ greedyStep A r` when `A` is unbounded positive and `0 < r`. -/
theorem one_le_greedyStep {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {r : ℝ} (hr : 0 < r) :
    1 ≤ greedyStep A r :=
  hA.one_le (greedyStep_mem hA hr)

/-- `0 < greedyStep A r` when `A` is unbounded positive and `0 < r`. -/
theorem greedyStep_pos {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {r : ℝ} (hr : 0 < r) :
    0 < greedyStep A r :=
  one_le_greedyStep hA hr

/-- `invFloor r < greedyStep A r` when `A` is unbounded positive and `0 < r`. -/
theorem invFloor_lt_greedyStep {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {r : ℝ} (hr : 0 < r) :
    invFloor r < greedyStep A r :=
  (greedyStep_spec hA hr).2.1

/-- `(1 : ℝ) / greedyStep A r < r` when `A` is unbounded positive and `0 < r`. -/
theorem one_div_greedyStep_lt {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {r : ℝ} (hr : 0 < r) :
    (1 : ℝ) / greedyStep A r < r :=
  (greedyStep_spec hA hr).2.2.1

/-- Minimality of `greedyStep A r` among elements `a ∈ A` satisfying `invFloor r < a`. -/
theorem greedyStep_le {A : Set ℕ} {r : ℝ} {a : ℕ} (ha : a ∈ A) (hfa : invFloor r < a) :
    greedyStep A r ≤ a :=
  Nat.sInf_le ⟨ha, hfa⟩

/-- Zero-indexed greedy underapproximation sequence over `A` for target `θ`. -/
noncomputable def greedySeq (A : Set ℕ) (θ : ℝ) : ℕ → ℕ
  | 0 => greedyStep A θ
  | n + 1 =>
    greedyStep A (θ - ∑ m ∈ (Finset.range (n + 1)).attach, (1 : ℝ) / greedySeq A θ m.1)
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp m.2

/-- Base value of `greedySeq` at `0`: `greedySeq A θ 0 = greedyStep A θ`. -/
@[simp, grind =]
theorem greedySeq_zero (A : Set ℕ) (θ : ℝ) : greedySeq A θ 0 = greedyStep A θ := by
  rw [greedySeq]

/-- Recursive step of `greedySeq`:
`greedySeq A θ (n + 1) = greedyStep A (θ - ∑ m ∈ Finset.range (n + 1), 1 / greedySeq A θ m)`. -/
@[simp, grind =]
theorem greedySeq_succ (A : Set ℕ) (θ : ℝ) (n : ℕ) :
    greedySeq A θ (n + 1) =
      greedyStep A (θ - ∑ m ∈ Finset.range (n + 1), (1 : ℝ) / greedySeq A θ m) := by
  rw [greedySeq, Finset.sum_attach (Finset.range (n + 1)) (fun m ↦ (1 : ℝ) / greedySeq A θ m)]

/-- Explicit match characterization of `greedySeq`. -/
theorem greedySeq_def (A : Set ℕ) (θ : ℝ) (n : ℕ) :
    greedySeq A θ n = match n with
      | 0 => greedyStep A θ
      | k + 1 => greedyStep A (θ - ∑ m ∈ Finset.range (k + 1), (1 : ℝ) / greedySeq A θ m) := by
  cases n with
  | zero => simp
  | succ k => simp

/-- Uniform step equation for `greedySeq A θ n` at all `n : ℕ`. -/
theorem greedySeq_eq_greedyStep (A : Set ℕ) (θ : ℝ) (n : ℕ) :
    greedySeq A θ n =
      greedyStep A (θ - ∑ m ∈ Finset.range n, (1 : ℝ) / greedySeq A θ m) := by
  cases n with
  | zero => simp
  | succ k => simp

/-- At every step `n`, the remaining gap `θ - ∑ m < n, 1 / greedySeq A θ m` is positive. -/
theorem sub_sum_greedySeq_pos {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) : 0 < θ - ∑ m ∈ Finset.range n, (1 : ℝ) / greedySeq A θ m := by
  induction n with
  | zero => simpa using hθ
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, greedySeq_eq_greedyStep A θ n]
    have hlt := one_div_greedyStep_lt hA ih
    linarith

/-- Every finite partial sum of the greedy series strictly underapproximates `θ`. -/
theorem sum_greedySeq_lt {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) : ∑ m ∈ Finset.range n, (1 : ℝ) / greedySeq A θ m < θ :=
  sub_pos.mp (sub_sum_greedySeq_pos hA hθ n)

/-- Every finite partial sum of the greedy series underapproximates `θ` non-strictly. -/
theorem sum_greedySeq_le {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) : ∑ m ∈ Finset.range n, (1 : ℝ) / greedySeq A θ m ≤ θ :=
  (sum_greedySeq_lt hA hθ n).le

/-- Every term `greedySeq A θ n` belongs to `A`. -/
theorem greedySeq_mem {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) : greedySeq A θ n ∈ A := by
  rw [greedySeq_eq_greedyStep]
  exact greedyStep_mem hA (sub_sum_greedySeq_pos hA hθ n)

/-- Every term `greedySeq A θ n` is at least `1`. -/
theorem one_le_greedySeq {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) : 1 ≤ greedySeq A θ n :=
  hA.one_le (greedySeq_mem hA hθ n)

/-- Every term `greedySeq A θ n` is strictly positive. -/
theorem greedySeq_pos {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) : 0 < greedySeq A θ n :=
  one_le_greedySeq hA hθ n

/-- At step `n`, `invFloor` of the remaining gap is strictly less than `greedySeq A θ n`. -/
theorem invFloor_lt_greedySeq {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) :
    invFloor (θ - ∑ m ∈ Finset.range n, (1 : ℝ) / greedySeq A θ m) < greedySeq A θ n := by
  rw [greedySeq_eq_greedyStep]
  exact invFloor_lt_greedyStep hA (sub_sum_greedySeq_pos hA hθ n)

/-- At step `n`, `1 / greedySeq A θ n` is strictly less than the remaining gap. -/
theorem one_div_greedySeq_lt {A : Set ℕ} (hA : IsUnboundedPosNatSet A) {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) :
    (1 : ℝ) / greedySeq A θ n < θ - ∑ m ∈ Finset.range n, (1 : ℝ) / greedySeq A θ m := by
  rw [greedySeq_eq_greedyStep]
  exact one_div_greedyStep_lt hA (sub_sum_greedySeq_pos hA hθ n)

/-- Minimality of `greedySeq A θ n` among elements `b ∈ A` exceeding `invFloor` of the remaining
gap. -/
theorem greedySeq_le {A : Set ℕ} (θ : ℝ) (n : ℕ) {b : ℕ} (hbA : b ∈ A)
    (hb : invFloor (θ - ∑ m ∈ Finset.range n, (1 : ℝ) / greedySeq A θ m) < b) :
    greedySeq A θ n ≤ b := by
  rw [greedySeq_eq_greedyStep]
  exact greedyStep_le hbA hb

/-! ### Fibonacci-type sequences and canonical examples -/

/-- Discriminant `χ = a 0 ^ 2 + a 1 * a 0 - a 1 ^ 2` of a Fibonacci-type sequence. -/
def fibTypeDiscr (a : ℕ → ℤ) : ℤ :=
  a 0 ^ 2 + a 1 * a 0 - a 1 ^ 2

/-- Defining equation for `fibTypeDiscr`. -/
theorem fibTypeDiscr_def (a : ℕ → ℤ) :
    fibTypeDiscr a = a 0 ^ 2 + a 1 * a 0 - a 1 ^ 2 :=
  by rfl

/-- Predicate characterizing Fibonacci-type integer sequences `(a_n)_{n=0}^\infty`. -/
def IsFibTypeSeq (a : ℕ → ℤ) : Prop :=
  0 < a 0 ∧ 1 ≤ a 1 ∧ a 0 ≤ a 1 ∧ (∀ n, 2 ≤ n → a n = a (n - 1) + a (n - 2)) ∧
    0 < fibTypeDiscr a

/-- Characterization of `IsFibTypeSeq`. -/
@[simp, grind =]
theorem isFibTypeSeq_iff (a : ℕ → ℤ) :
    IsFibTypeSeq a ↔
      0 < a 0 ∧ 1 ≤ a 1 ∧ a 0 ≤ a 1 ∧ (∀ n, 2 ≤ n → a n = a (n - 1) + a (n - 2)) ∧
        0 < fibTypeDiscr a :=
  Iff.rfl

section FibTypeSeq

variable {a : ℕ → ℤ} (ha : IsFibTypeSeq a)

include ha

/-- Initial positivity `0 < a 0` for a Fibonacci-type sequence. -/
theorem IsFibTypeSeq.a0_pos : 0 < a 0 :=
  ha.1

/-- Lower bound `1 ≤ a 1` for a Fibonacci-type sequence. -/
theorem IsFibTypeSeq.one_le_a1 : 1 ≤ a 1 :=
  ha.2.1

/-- Initial ordering `a 0 ≤ a 1` for a Fibonacci-type sequence. -/
theorem IsFibTypeSeq.a0_le_a1 : a 0 ≤ a 1 :=
  ha.2.2.1

/-- Fibonacci recurrence for indices `2 ≤ n`. -/
theorem IsFibTypeSeq.rec_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n - 1) + a (n - 2) :=
  ha.2.2.2.1 n hn

/-- Two-step forward Fibonacci recurrence `a (n + 2) = a (n + 1) + a n`. -/
theorem IsFibTypeSeq.add_two (n : ℕ) : a (n + 2) = a (n + 1) + a n := by
  simpa using ha.rec_of_two_le (show 2 ≤ n + 2 by omega)

/-- Strict positivity `0 < fibTypeDiscr a` of the discriminant. -/
theorem IsFibTypeSeq.discr_pos : 0 < fibTypeDiscr a :=
  ha.2.2.2.2

/-- Every term `a n` of a Fibonacci-type sequence is strictly positive. -/
theorem IsFibTypeSeq.pos (n : ℕ) : 0 < a n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha.a0_pos
  | one => exact lt_of_lt_of_le zero_lt_one ha.one_le_a1
  | more n ih0 ih1 =>
    rw [ha.add_two]
    omega

/-- Every term `a n` of a Fibonacci-type sequence is at least `1`. -/
theorem IsFibTypeSeq.one_le (n : ℕ) : 1 ≤ a n :=
  ha.pos n

/-- Every term `a n` strictly increases from `n` to `n + 1` whenever `1 ≤ n`. -/
theorem IsFibTypeSeq.lt_succ {n : ℕ} (hn : 1 ≤ n) : a n < a (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 + 1 = k + 2 from rfl, ha.add_two]
  have hk := ha.pos k
  omega

/-- Every term `a n` satisfies `a n ≤ a (n + 1)` for all `n : ℕ`. -/
theorem IsFibTypeSeq.le_succ (n : ℕ) : a n ≤ a (n + 1) := by
  cases n with
  | zero => exact ha.a0_le_a1
  | succ k => exact (ha.lt_succ (by omega)).le

/-- A Fibonacci-type sequence is strictly increasing on `{n : ℕ | 1 ≤ n}`. -/
theorem IsFibTypeSeq.strictMonoOn_Ici_one : StrictMonoOn a (Set.Ici 1) := by
  have hsm : StrictMono fun k : ℕ ↦ a (k + 1) :=
    strictMono_nat_of_lt_succ fun k ↦ ha.lt_succ (by omega)
  intro m hm n hn hmn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hsm (by omega)

/-- A Fibonacci-type sequence is monotone on all of `ℕ`. -/
theorem IsFibTypeSeq.monotone : Monotone a :=
  monotone_nat_of_le_succ ha.le_succ

/-- Strict order preservation `a m < a n` for `1 ≤ m < n`. -/
theorem IsFibTypeSeq.lt_of_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : a m < a n :=
  ha.strictMonoOn_Ici_one hm (le_trans hm hmn.le) hmn

/-- Non-strict order preservation `a m ≤ a n` for `m ≤ n`. -/
theorem IsFibTypeSeq.le_of_le {m n : ℕ} (hmn : m ≤ n) : a m ≤ a n :=
  ha.monotone hmn

/-- Linear lower bound `(n : ℤ) ≤ a n` for all `1 ≤ n`. -/
theorem IsFibTypeSeq.natCast_le {n : ℕ} (hn : 1 ≤ n) : (n : ℤ) ≤ a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using ha.one_le_a1
  | succ k ih =>
    have hlt : a (k + 1) < a (k + 1 + 1) := ha.lt_succ (by omega)
    have ih' := ih (by omega)
    push_cast at ih' ⊢
    omega

/-- For every `0 < r` and lower bound `m : ℕ`, there exists `n ≥ m` with `1 / a n < r`. -/
theorem IsFibTypeSeq.exists_one_div_lt_of_le (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, m ≤ n ∧ (1 : ℝ) / a n < r := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  refine ⟨max m (k + 1), le_max_left _ _, ?_⟩
  have hn1 : 1 ≤ max m (k + 1) := le_trans (by omega : 1 ≤ k + 1) (le_max_right m (k + 1))
  have hcast : ((k + 1 : ℕ) : ℝ) ≤ (a (max m (k + 1)) : ℝ) := by
    exact_mod_cast le_trans (by exact_mod_cast le_max_right m (k + 1)) (ha.natCast_le hn1)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv : (1 : ℝ) / a (max m (k + 1)) ≤ 1 / ((k : ℝ) + 1) := by
    exact one_div_le_one_div_of_le hkpos (by simpa using hcast)
  exact lt_of_le_of_lt hdiv hk

/-- For every `0 < r` and lower bound `m : ℕ`, there exists `n > m` with `1 / a n < r`. -/
theorem IsFibTypeSeq.exists_one_div_lt_of_lt (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, m < n ∧ (1 : ℝ) / a n < r := by
  obtain ⟨n, hn, hlt⟩ := ha.exists_one_div_lt_of_le (m + 1) hr
  exact ⟨n, by omega, hlt⟩

/-- For every `0 < r`, there exists `n ≥ 1` with `1 / a n < r`. -/
theorem IsFibTypeSeq.exists_one_div_lt {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 1 ≤ n ∧ (1 : ℝ) / a n < r :=
  ha.exists_one_div_lt_of_le 1 hr

end FibTypeSeq

/-- Shifted Fibonacci sequence `n ↦ F_{n + 1}` in `ℤ`. -/
def fibShiftSeq (n : ℕ) : ℤ :=
  Nat.fib (n + 1)

/-- Evaluation lemma for `fibShiftSeq`. -/
@[simp, grind =]
theorem fibShiftSeq_apply (n : ℕ) : fibShiftSeq n = Nat.fib (n + 1) :=
  by rfl

/-- Discriminant of `fibShiftSeq`: `fibTypeDiscr fibShiftSeq = 1`. -/
theorem fibTypeDiscr_fibShiftSeq : fibTypeDiscr fibShiftSeq = 1 := by
  norm_num [fibTypeDiscr, fibShiftSeq]

/-- The shifted Fibonacci sequence `n ↦ F_{n + 1}` is a Fibonacci-type sequence. -/
theorem isFibTypeSeq_fibShiftSeq : IsFibTypeSeq fibShiftSeq := by
  refine ⟨by norm_num [fibShiftSeq], by norm_num [fibShiftSeq], by norm_num [fibShiftSeq],
    ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [fibShiftSeq]
    rw [show k + 2 - 1 + 1 = k + 2 by omega, show k + 2 - 2 + 1 = k + 1 by omega,
      show k + 2 + 1 = k + 1 + 2 by omega, add_comm (Nat.fib (k + 2) : ℤ)]
    exact_mod_cast Nat.fib_add_two (n := k + 1)
  · rw [fibTypeDiscr_fibShiftSeq]
    decide

/-- Shifted Lucas sequence `n ↦ L_{n + 2}` in `ℤ`. -/
def lucasShiftSeq (n : ℕ) : ℤ :=
  Nat.lucas (n + 2)

/-- Evaluation lemma for `lucasShiftSeq`. -/
@[simp, grind =]
theorem lucasShiftSeq_apply (n : ℕ) : lucasShiftSeq n = Nat.lucas (n + 2) :=
  by rfl

/-- Discriminant of `lucasShiftSeq`: `fibTypeDiscr lucasShiftSeq = 5`. -/
theorem fibTypeDiscr_lucasShiftSeq : fibTypeDiscr lucasShiftSeq = 5 := by
  norm_num [fibTypeDiscr, lucasShiftSeq, Nat.lucas_two, Nat.lucas_add_two]

/-- The shifted Lucas sequence `n ↦ L_{n + 2}` is a Fibonacci-type sequence. -/
theorem isFibTypeSeq_lucasShiftSeq : IsFibTypeSeq lucasShiftSeq := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [lucasShiftSeq, Nat.lucas_two]
  · norm_num [lucasShiftSeq, Nat.lucas_add_two, Nat.lucas_two]
  · norm_num [lucasShiftSeq, Nat.lucas_add_two, Nat.lucas_two]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [lucasShiftSeq]
    rw [show k + 2 - 1 + 2 = k + 3 by omega, show k + 2 - 2 + 2 = k + 2 by omega,
      show k + 2 + 2 = (k + 2) + 2 by omega, add_comm (Nat.lucas (k + 3) : ℤ)]
    exact_mod_cast Nat.lucas_add_two (k + 2)
  · rw [fibTypeDiscr_lucasShiftSeq]
    decide

/-- The unshifted Lucas sequence fails `a 0 ≤ a 1` (`L_0 = 2 > 1 = L_1`). -/
theorem not_isFibTypeSeq_lucas : ¬ IsFibTypeSeq (fun n ↦ (Nat.lucas n : ℤ)) := by
  intro h
  have hle := h.a0_le_a1
  norm_num [Nat.lucas_zero, Nat.lucas_one] at hle

/-- The sequence `n ↦ F_{n + 2}` satisfies Conditions (a) and (b) but fails the positive
discriminant condition (`χ = -1 ≤ 0`). -/
theorem not_isFibTypeSeq_fib_add_two : ¬ IsFibTypeSeq (fun n ↦ (Nat.fib (n + 2) : ℤ)) := by
  intro h
  have hdisc := h.discr_pos
  have hf3 : Nat.fib 3 = 2 := by decide
  norm_num [fibTypeDiscr, hf3] at hdisc

/-! ### Greedy two-term underapproximations: compiled and distinct-term variants -/

/-- First greedy index `g_1(θ)`: least `n ≥ 1` with `1 / a n < θ`. -/
noncomputable def greedyFirstIdx (a : ℕ → ℤ) (θ : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ (1 : ℝ) / a n < θ}

/-- Defining equation for `greedyFirstIdx`. -/
theorem greedyFirstIdx_def (a : ℕ → ℤ) (θ : ℝ) :
    greedyFirstIdx a θ = sInf {n : ℕ | 1 ≤ n ∧ (1 : ℝ) / a n < θ} :=
  by rfl

/-- Minimality property below `greedyFirstIdx`: for `1 ≤ m < g_1(θ)`, `θ ≤ 1 / a m`. -/
theorem le_one_div_of_lt_greedyFirstIdx {a : ℕ → ℤ} {θ : ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m < greedyFirstIdx a θ) : θ ≤ (1 : ℝ) / a m := by
  by_contra hlt
  push Not at hlt
  have hle : greedyFirstIdx a θ ≤ m := Nat.sInf_le ⟨hm1, hlt⟩
  omega

/-- Upper bound on `greedyFirstIdx`: if `1 ≤ n` and `1 / a n < θ`, then `g_1(θ) ≤ n`. -/
theorem greedyFirstIdx_le {a : ℕ → ℤ} {θ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hlt : (1 : ℝ) / a n < θ) : greedyFirstIdx a θ ≤ n :=
  Nat.sInf_le ⟨hn, hlt⟩

section GreedyFirst

variable {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {θ : ℝ} (hθ : 0 < θ)

include ha hθ

private theorem greedyFirstIdx_spec :
    1 ≤ greedyFirstIdx a θ ∧ (1 : ℝ) / a (greedyFirstIdx a θ) < θ :=
  Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ (1 : ℝ) / a n < θ}) (ha.exists_one_div_lt hθ)

/-- Lower bound `1 ≤ greedyFirstIdx a θ`. -/
theorem one_le_greedyFirstIdx : 1 ≤ greedyFirstIdx a θ :=
  (greedyFirstIdx_spec ha hθ).1

/-- Strict positivity `0 < greedyFirstIdx a θ`. -/
theorem greedyFirstIdx_pos : 0 < greedyFirstIdx a θ :=
  one_le_greedyFirstIdx ha hθ

/-- At `g_1(θ)`, `(1 : ℝ) / a (g_1(θ)) < θ`. -/
theorem one_div_greedyFirstIdx_lt : (1 : ℝ) / a (greedyFirstIdx a θ) < θ :=
  (greedyFirstIdx_spec ha hθ).2

/-- The first greedy remainder `θ - 1 / a (g_1(θ))` is strictly positive. -/
theorem sub_one_div_greedyFirstIdx_pos : 0 < θ - (1 : ℝ) / a (greedyFirstIdx a θ) :=
  sub_pos.mpr (one_div_greedyFirstIdx_lt ha hθ)

/-- Exact characterization of `greedyFirstIdx a θ = n`. -/
theorem greedyFirstIdx_eq_iff {n : ℕ} :
    greedyFirstIdx a θ = n ↔
      1 ≤ n ∧ (1 : ℝ) / a n < θ ∧ ∀ m, 1 ≤ m → m < n → θ ≤ (1 : ℝ) / a m := by
  constructor
  · rintro rfl
    exact ⟨one_le_greedyFirstIdx ha hθ, one_div_greedyFirstIdx_lt ha hθ,
      fun _ hm1 hm ↦ le_one_div_of_lt_greedyFirstIdx hm1 hm⟩
  · rintro ⟨hn1, hlt, hmin⟩
    apply le_antisymm (greedyFirstIdx_le hn1 hlt)
    by_contra hlt_idx
    push Not at hlt_idx
    have h1 := hmin (greedyFirstIdx a θ) (one_le_greedyFirstIdx ha hθ) hlt_idx
    have h2 := one_div_greedyFirstIdx_lt ha hθ
    linarith

/-- Characterization of `greedyFirstIdx a θ = 1`. -/
theorem greedyFirstIdx_eq_one_iff :
    greedyFirstIdx a θ = 1 ↔ (1 : ℝ) / a 1 < θ := by
  rw [greedyFirstIdx_eq_iff ha hθ]
  refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨le_rfl, h, fun m hm1 hm ↦ by omega⟩⟩

/-- Sufficient bracket condition for `greedyFirstIdx a θ = n` when `2 ≤ n`. -/
theorem greedyFirstIdx_eq_of_le_of_lt {n : ℕ} (hn : 2 ≤ n) (hle : θ ≤ (1 : ℝ) / a (n - 1))
    (hlt : (1 : ℝ) / a n < θ) : greedyFirstIdx a θ = n := by
  rw [greedyFirstIdx_eq_iff ha hθ]
  refine ⟨by omega, hlt, fun m hm1 hm ↦ ?_⟩
  have hmono : a m ≤ a (n - 1) := ha.le_of_le (by omega)
  have hmpos : (0 : ℝ) < a m := Int.cast_pos.mpr (ha.pos m)
  have hdiv : (1 : ℝ) / a (n - 1) ≤ (1 : ℝ) / a m :=
    one_div_le_one_div_of_le hmpos (by exact_mod_cast hmono)
  exact le_trans hle hdiv

end GreedyFirst

/-- Compiled second greedy index `g_2(θ)`: least `n ≥ g_1(θ)` with
`1 / a n < θ - 1 / a (g_1(θ))`. -/
noncomputable def greedySecondIdx (a : ℕ → ℤ) (θ : ℝ) : ℕ :=
  sInf {n : ℕ | greedyFirstIdx a θ ≤ n ∧ (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ)}

/-- Defining equation for `greedySecondIdx`. -/
theorem greedySecondIdx_def (a : ℕ → ℤ) (θ : ℝ) :
    greedySecondIdx a θ =
      sInf {n : ℕ |
        greedyFirstIdx a θ ≤ n ∧ (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ)} :=
  by rfl

/-- Compiled greedy two-term underapproximation `𝒢(θ) = 1 / a (g_1(θ)) + 1 / a (g_2(θ))`. -/
noncomputable def greedyTwoTerm (a : ℕ → ℤ) (θ : ℝ) : ℝ :=
  (1 : ℝ) / a (greedyFirstIdx a θ) + (1 : ℝ) / a (greedySecondIdx a θ)

/-- Defining equation for `greedyTwoTerm`. -/
theorem greedyTwoTerm_def (a : ℕ → ℤ) (θ : ℝ) :
    greedyTwoTerm a θ = (1 : ℝ) / a (greedyFirstIdx a θ) + (1 : ℝ) / a (greedySecondIdx a θ) :=
  by rfl

/-- Set `𝒜(θ, 2)` of all two-term underapproximations `1 / a m + 1 / a n < θ` with
`1 ≤ m ≤ n`. -/
def twoTermUnderapproxSet (a : ℕ → ℤ) (θ : ℝ) : Set ℝ :=
  {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ m ≤ n ∧ x = (1 : ℝ) / a m + (1 : ℝ) / a n ∧ x < θ}

/-- Defining equation for `twoTermUnderapproxSet`. -/
theorem twoTermUnderapproxSet_def (a : ℕ → ℤ) (θ : ℝ) :
    twoTermUnderapproxSet a θ =
      {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ m ≤ n ∧ x = (1 : ℝ) / a m + (1 : ℝ) / a n ∧ x < θ} :=
  by rfl

/-- Membership characterization for `twoTermUnderapproxSet`. -/
@[simp, grind =]
theorem mem_twoTermUnderapproxSet_iff {a : ℕ → ℤ} {θ x : ℝ} :
    x ∈ twoTermUnderapproxSet a θ ↔
      ∃ m n : ℕ, 1 ≤ m ∧ m ≤ n ∧ x = (1 : ℝ) / a m + (1 : ℝ) / a n ∧ x < θ :=
  Iff.rfl

/-- Minimality property below `greedySecondIdx`: for `g_1(θ) ≤ n < g_2(θ)`,
`θ - 1 / a (g_1(θ)) ≤ 1 / a n`. -/
theorem le_of_lt_greedySecondIdx {a : ℕ → ℤ} {θ : ℝ} {n : ℕ} (hn1 : greedyFirstIdx a θ ≤ n)
    (hn : n < greedySecondIdx a θ) :
    θ - (1 : ℝ) / a (greedyFirstIdx a θ) ≤ (1 : ℝ) / a n := by
  by_contra hlt
  push Not at hlt
  have hle : greedySecondIdx a θ ≤ n := Nat.sInf_le ⟨hn1, hlt⟩
  omega

/-- Upper bound on `greedySecondIdx`: if `g_1(θ) ≤ n` and `1 / a n < θ - 1 / a (g_1(θ))`, then
`g_2(θ) ≤ n`. -/
theorem greedySecondIdx_le {a : ℕ → ℤ} {θ : ℝ} {n : ℕ} (hn1 : greedyFirstIdx a θ ≤ n)
    (hlt : (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ)) :
    greedySecondIdx a θ ≤ n :=
  Nat.sInf_le ⟨hn1, hlt⟩

section GreedySecond

variable {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {θ : ℝ} (hθ : 0 < θ)

include ha hθ

private theorem greedySecondIdx_spec :
    greedyFirstIdx a θ ≤ greedySecondIdx a θ ∧
      (1 : ℝ) / a (greedySecondIdx a θ) < θ - (1 : ℝ) / a (greedyFirstIdx a θ) :=
  Nat.sInf_mem
    (s := {n : ℕ | greedyFirstIdx a θ ≤ n ∧ (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ)})
    (ha.exists_one_div_lt_of_le (greedyFirstIdx a θ) (sub_one_div_greedyFirstIdx_pos ha hθ))

/-- Order bound `greedyFirstIdx a θ ≤ greedySecondIdx a θ`. -/
theorem greedyFirstIdx_le_greedySecondIdx : greedyFirstIdx a θ ≤ greedySecondIdx a θ :=
  (greedySecondIdx_spec ha hθ).1

/-- Lower bound `1 ≤ greedySecondIdx a θ`. -/
theorem one_le_greedySecondIdx : 1 ≤ greedySecondIdx a θ :=
  le_trans (one_le_greedyFirstIdx ha hθ) (greedyFirstIdx_le_greedySecondIdx ha hθ)

/-- At `g_2(θ)`, `(1 : ℝ) / a (g_2(θ)) < θ - (1 : ℝ) / a (g_1(θ))`. -/
theorem one_div_greedySecondIdx_lt :
    (1 : ℝ) / a (greedySecondIdx a θ) < θ - (1 : ℝ) / a (greedyFirstIdx a θ) :=
  (greedySecondIdx_spec ha hθ).2

/-- `greedyTwoTerm a θ` strictly underapproximates `θ`. -/
theorem greedyTwoTerm_lt : greedyTwoTerm a θ < θ := by
  have h := one_div_greedySecondIdx_lt ha hθ
  rw [greedyTwoTerm_def]
  linarith

/-- Exact characterization of `greedySecondIdx a θ = n`. -/
theorem greedySecondIdx_eq_iff {n : ℕ} :
    greedySecondIdx a θ = n ↔
      greedyFirstIdx a θ ≤ n ∧ (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ) ∧
        ∀ m, greedyFirstIdx a θ ≤ m → m < n →
          θ - (1 : ℝ) / a (greedyFirstIdx a θ) ≤ (1 : ℝ) / a m := by
  constructor
  · rintro rfl
    exact ⟨greedyFirstIdx_le_greedySecondIdx ha hθ, one_div_greedySecondIdx_lt ha hθ,
      fun _ hm1 hm ↦ le_of_lt_greedySecondIdx hm1 hm⟩
  · rintro ⟨hn1, hlt, hmin⟩
    apply le_antisymm (greedySecondIdx_le hn1 hlt)
    by_contra hlt_idx
    push Not at hlt_idx
    have h1 := hmin (greedySecondIdx a θ) (greedyFirstIdx_le_greedySecondIdx ha hθ) hlt_idx
    have h2 := one_div_greedySecondIdx_lt ha hθ
    linarith

/-- `greedyTwoTerm a θ` belongs to the candidate set `twoTermUnderapproxSet a θ`. -/
theorem greedyTwoTerm_mem_twoTermUnderapproxSet :
    greedyTwoTerm a θ ∈ twoTermUnderapproxSet a θ :=
  ⟨greedyFirstIdx a θ, greedySecondIdx a θ, one_le_greedyFirstIdx ha hθ,
    greedyFirstIdx_le_greedySecondIdx ha hθ, rfl, greedyTwoTerm_lt ha hθ⟩

end GreedySecond

/-- Distinct-term second greedy index: least `n > g_1(θ)` with `1 / a n < θ - 1 / a (g_1(θ))`. -/
noncomputable def strictGreedySecondIdx (a : ℕ → ℤ) (θ : ℝ) : ℕ :=
  sInf {n : ℕ | greedyFirstIdx a θ < n ∧ (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ)}

/-- Defining equation for `strictGreedySecondIdx`. -/
theorem strictGreedySecondIdx_def (a : ℕ → ℤ) (θ : ℝ) :
    strictGreedySecondIdx a θ =
      sInf {n : ℕ |
        greedyFirstIdx a θ < n ∧ (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ)} :=
  by rfl

/-- Distinct-term greedy two-term underapproximation. -/
noncomputable def strictGreedyTwoTerm (a : ℕ → ℤ) (θ : ℝ) : ℝ :=
  (1 : ℝ) / a (greedyFirstIdx a θ) + (1 : ℝ) / a (strictGreedySecondIdx a θ)

/-- Defining equation for `strictGreedyTwoTerm`. -/
theorem strictGreedyTwoTerm_def (a : ℕ → ℤ) (θ : ℝ) :
    strictGreedyTwoTerm a θ =
      (1 : ℝ) / a (greedyFirstIdx a θ) + (1 : ℝ) / a (strictGreedySecondIdx a θ) :=
  by rfl

/-- Distinct-term candidate set of two-term underapproximations `1 / a m + 1 / a n < θ` with
`1 ≤ m < n`. -/
def strictTwoTermUnderapproxSet (a : ℕ → ℤ) (θ : ℝ) : Set ℝ :=
  {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ m < n ∧ x = (1 : ℝ) / a m + (1 : ℝ) / a n ∧ x < θ}

/-- Defining equation for `strictTwoTermUnderapproxSet`. -/
theorem strictTwoTermUnderapproxSet_def (a : ℕ → ℤ) (θ : ℝ) :
    strictTwoTermUnderapproxSet a θ =
      {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ m < n ∧ x = (1 : ℝ) / a m + (1 : ℝ) / a n ∧ x < θ} :=
  by rfl

/-- Membership characterization for `strictTwoTermUnderapproxSet`. -/
@[simp, grind =]
theorem mem_strictTwoTermUnderapproxSet_iff {a : ℕ → ℤ} {θ x : ℝ} :
    x ∈ strictTwoTermUnderapproxSet a θ ↔
      ∃ m n : ℕ, 1 ≤ m ∧ m < n ∧ x = (1 : ℝ) / a m + (1 : ℝ) / a n ∧ x < θ :=
  Iff.rfl

/-- Minimality property below `strictGreedySecondIdx`: for `g_1(θ) < n < strictGreedySecondIdx`,
`θ - 1 / a (g_1(θ)) ≤ 1 / a n`. -/
theorem le_of_lt_strictGreedySecondIdx {a : ℕ → ℤ} {θ : ℝ} {n : ℕ}
    (hn1 : greedyFirstIdx a θ < n) (hn : n < strictGreedySecondIdx a θ) :
    θ - (1 : ℝ) / a (greedyFirstIdx a θ) ≤ (1 : ℝ) / a n := by
  by_contra hlt
  push Not at hlt
  have hle : strictGreedySecondIdx a θ ≤ n := Nat.sInf_le ⟨hn1, hlt⟩
  omega

/-- Upper bound on `strictGreedySecondIdx`: if `g_1(θ) < n` and `1 / a n < θ - 1 / a (g_1(θ))`,
then `strictGreedySecondIdx a θ ≤ n`. -/
theorem strictGreedySecondIdx_le {a : ℕ → ℤ} {θ : ℝ} {n : ℕ}
    (hn1 : greedyFirstIdx a θ < n) (hlt : (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ)) :
    strictGreedySecondIdx a θ ≤ n :=
  Nat.sInf_le ⟨hn1, hlt⟩

/-- Every distinct-term two-term underapproximation belongs to `twoTermUnderapproxSet a θ`. -/
theorem strictTwoTermUnderapproxSet_subset_twoTermUnderapproxSet (a : ℕ → ℤ) (θ : ℝ) :
    strictTwoTermUnderapproxSet a θ ⊆ twoTermUnderapproxSet a θ := by
  rintro x ⟨m, n, hm, hmn, rfl, hlt⟩
  exact ⟨m, n, hm, hmn.le, rfl, hlt⟩

section StrictGreedySecond

variable {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {θ : ℝ} (hθ : 0 < θ)

include ha hθ

private theorem strictGreedySecondIdx_spec :
    greedyFirstIdx a θ < strictGreedySecondIdx a θ ∧
      (1 : ℝ) / a (strictGreedySecondIdx a θ) < θ - (1 : ℝ) / a (greedyFirstIdx a θ) :=
  Nat.sInf_mem
    (s := {n : ℕ | greedyFirstIdx a θ < n ∧ (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ)})
    (ha.exists_one_div_lt_of_lt (greedyFirstIdx a θ) (sub_one_div_greedyFirstIdx_pos ha hθ))

/-- Strict order bound `greedyFirstIdx a θ < strictGreedySecondIdx a θ`. -/
theorem greedyFirstIdx_lt_strictGreedySecondIdx :
    greedyFirstIdx a θ < strictGreedySecondIdx a θ :=
  (strictGreedySecondIdx_spec ha hθ).1

/-- Lower bound `2 ≤ strictGreedySecondIdx a θ`. -/
theorem two_le_strictGreedySecondIdx : 2 ≤ strictGreedySecondIdx a θ := by
  have h1 := one_le_greedyFirstIdx ha hθ
  have h2 := greedyFirstIdx_lt_strictGreedySecondIdx ha hθ
  omega

/-- At `strictGreedySecondIdx a θ`, `1 / a (strictGreedySecondIdx a θ) < θ - 1 / a (g_1(θ))`. -/
theorem one_div_strictGreedySecondIdx_lt :
    (1 : ℝ) / a (strictGreedySecondIdx a θ) < θ - (1 : ℝ) / a (greedyFirstIdx a θ) :=
  (strictGreedySecondIdx_spec ha hθ).2

/-- `strictGreedyTwoTerm a θ` strictly underapproximates `θ`. -/
theorem strictGreedyTwoTerm_lt : strictGreedyTwoTerm a θ < θ := by
  have h := one_div_strictGreedySecondIdx_lt ha hθ
  rw [strictGreedyTwoTerm_def]
  linarith

/-- Exact characterization of `strictGreedySecondIdx a θ = n`. -/
theorem strictGreedySecondIdx_eq_iff {n : ℕ} :
    strictGreedySecondIdx a θ = n ↔
      greedyFirstIdx a θ < n ∧ (1 : ℝ) / a n < θ - (1 : ℝ) / a (greedyFirstIdx a θ) ∧
        ∀ m, greedyFirstIdx a θ < m → m < n →
          θ - (1 : ℝ) / a (greedyFirstIdx a θ) ≤ (1 : ℝ) / a m := by
  constructor
  · rintro rfl
    exact ⟨greedyFirstIdx_lt_strictGreedySecondIdx ha hθ, one_div_strictGreedySecondIdx_lt ha hθ,
      fun _ hm1 hm ↦ le_of_lt_strictGreedySecondIdx hm1 hm⟩
  · rintro ⟨hn1, hlt, hmin⟩
    apply le_antisymm (strictGreedySecondIdx_le hn1 hlt)
    by_contra hlt_idx
    push Not at hlt_idx
    have h1 := hmin (strictGreedySecondIdx a θ)
      (greedyFirstIdx_lt_strictGreedySecondIdx ha hθ) hlt_idx
    have h2 := one_div_strictGreedySecondIdx_lt ha hθ
    linarith

/-- `strictGreedyTwoTerm a θ` belongs to `strictTwoTermUnderapproxSet a θ`. -/
theorem strictGreedyTwoTerm_mem_strictTwoTermUnderapproxSet :
    strictGreedyTwoTerm a θ ∈ strictTwoTermUnderapproxSet a θ :=
  ⟨greedyFirstIdx a θ, strictGreedySecondIdx a θ, one_le_greedyFirstIdx ha hθ,
    greedyFirstIdx_lt_strictGreedySecondIdx ha hθ, rfl, strictGreedyTwoTerm_lt ha hθ⟩

/-- Whenever `2 ≤ greedyFirstIdx a θ`, the compiled second greedy index strictly exceeds
`greedyFirstIdx a θ`. -/
theorem greedyFirstIdx_lt_greedySecondIdx_of_two_le (hk : 2 ≤ greedyFirstIdx a θ) :
    greedyFirstIdx a θ < greedySecondIdx a θ := by
  set k := greedyFirstIdx a θ
  have hle_le : greedyFirstIdx a θ ≤ greedySecondIdx a θ :=
    greedyFirstIdx_le_greedySecondIdx ha hθ
  refine lt_of_le_of_ne hle_le ?_
  intro heq
  have hθ_le : θ ≤ (1 : ℝ) / a (k - 1) :=
    le_one_div_of_lt_greedyFirstIdx (by omega) (by omega)
  have hrec : a k = a (k - 1) + a (k - 2) := ha.rec_of_two_le hk
  have hmono : a (k - 2) ≤ a (k - 1) := ha.le_of_le (by omega)
  have hak_le : a k ≤ 2 * a (k - 1) := by omega
  have hak_pos : (0 : ℝ) < a k := Int.cast_pos.mpr (ha.pos k)
  have hak1_pos : (0 : ℝ) < a (k - 1) := Int.cast_pos.mpr (ha.pos (k - 1))
  have hdiv_le : (1 : ℝ) / a (k - 1) ≤ (2 : ℝ) / a k := by
    rw [div_le_div_iff₀ hak1_pos hak_pos]
    exact_mod_cast (show 1 * a k ≤ 2 * a (k - 1) by omega)
  have htwo : (2 : ℝ) / a k = (1 : ℝ) / a k + (1 : ℝ) / a k := by ring
  have hlt_rem : (1 : ℝ) / a k < θ - (1 : ℝ) / a k := by
    simpa [k, heq] using one_div_greedySecondIdx_lt ha hθ
  linarith

/-- Whenever `2 ≤ greedyFirstIdx a θ`, `greedySecondIdx a θ = strictGreedySecondIdx a θ`. -/
theorem greedySecondIdx_eq_strictGreedySecondIdx (hk : 2 ≤ greedyFirstIdx a θ) :
    greedySecondIdx a θ = strictGreedySecondIdx a θ := by
  apply le_antisymm
  · exact greedySecondIdx_le (greedyFirstIdx_lt_strictGreedySecondIdx ha hθ).le
      (one_div_strictGreedySecondIdx_lt ha hθ)
  · exact strictGreedySecondIdx_le (greedyFirstIdx_lt_greedySecondIdx_of_two_le ha hθ hk)
      (one_div_greedySecondIdx_lt ha hθ)

/-- Whenever `2 ≤ greedyFirstIdx a θ`, `greedyTwoTerm a θ = strictGreedyTwoTerm a θ`. -/
theorem greedyTwoTerm_eq_strictGreedyTwoTerm (hk : 2 ≤ greedyFirstIdx a θ) :
    greedyTwoTerm a θ = strictGreedyTwoTerm a θ := by
  rw [greedyTwoTerm_def, strictGreedyTwoTerm_def,
    greedySecondIdx_eq_strictGreedySecondIdx ha hθ hk]

end StrictGreedySecond

/-- If `a 1 = 1` and `θ ∈ (0, 1]`, then `2 ≤ greedyFirstIdx a θ`. -/
theorem two_le_greedyFirstIdx_of_a1_eq_one {a : ℕ → ℤ} (ha : IsFibTypeSeq a) (ha1 : a 1 = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) : 2 ≤ greedyFirstIdx a θ := by
  have h1 : 1 ≤ greedyFirstIdx a θ := one_le_greedyFirstIdx ha hθ.1
  have hne : greedyFirstIdx a θ ≠ 1 := by
    intro heq
    have hlt := (greedyFirstIdx_eq_one_iff ha hθ.1).mp heq
    rw [ha1] at hlt
    norm_num at hlt
    linarith [hθ.2]
  omega

/-- If `a 1 = 1` and `θ ∈ (0, 1]`, then `greedyTwoTerm a θ = strictGreedyTwoTerm a θ`. -/
theorem greedyTwoTerm_eq_strictGreedyTwoTerm_of_a1_eq_one {a : ℕ → ℤ} (ha : IsFibTypeSeq a)
    (ha1 : a 1 = 1) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    greedyTwoTerm a θ = strictGreedyTwoTerm a θ :=
  greedyTwoTerm_eq_strictGreedyTwoTerm ha hθ.1 (two_le_greedyFirstIdx_of_a1_eq_one ha ha1 hθ)

/-- For the shifted Fibonacci sequence `fibShiftSeq`, `greedyTwoTerm` and `strictGreedyTwoTerm`
agree on all `θ ∈ (0, 1]`. -/
theorem greedyTwoTerm_fibShiftSeq_eq_strictGreedyTwoTerm {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    greedyTwoTerm fibShiftSeq θ = strictGreedyTwoTerm fibShiftSeq θ :=
  greedyTwoTerm_eq_strictGreedyTwoTerm_of_a1_eq_one isFibTypeSeq_fibShiftSeq
    (by norm_num [fibShiftSeq]) hθ

/-! ### Threshold functions `xiThreshold` and `firstRepeatThreshold` -/

/-- Threshold index `ξ(n)`: the largest nonnegative integer `k` satisfying
`a (2n+2) F_k + a (2n+3) F_{k+1} ≤ a (2n+2) a (2n+3) a (2n+4) / χ`. -/
noncomputable def xiThreshold (a : ℕ → ℤ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | (a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) ≤
    ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a}

/-- Defining equation for `xiThreshold`. -/
theorem xiThreshold_def (a : ℕ → ℤ) (n : ℕ) :
    xiThreshold a n =
      sSup {k : ℕ | (a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) ≤
        ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a} :=
  by rfl

private theorem le_fib_succ (k : ℕ) : k ≤ Nat.fib (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have h1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    have hadd : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    rw [show k + 1 + 1 = k + 2 from rfl] at ih1
    change k + 2 ≤ Nat.fib (k + 3)
    omega

private theorem xiExpr_strictMono {a : ℕ → ℤ} (ha : IsFibTypeSeq a) (n : ℕ) :
    StrictMono (fun k : ℕ ↦
      (a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have ha2 : (0 : ℝ) < a (2 * n + 2) := Int.cast_pos.mpr (ha.pos (2 * n + 2))
  have ha3 : (0 : ℝ) < a (2 * n + 3) := Int.cast_pos.mpr (ha.pos (2 * n + 3))
  cases k with
  | zero =>
    simp only [Nat.fib_zero, Nat.cast_zero, mul_zero, zero_add, Nat.fib_one, Nat.cast_one,
      mul_one]
    rw [show (0 : ℕ) + 1 + 1 = 2 from rfl, Nat.fib_two, Nat.cast_one, mul_one]
    linarith
  | succ k =>
    have hle : (Nat.fib (k + 1) : ℝ) ≤ Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_mono (by omega : k + 1 ≤ k + 2)
    have hlt : (Nat.fib (k + 2) : ℝ) < Nat.fib (k + 3) := by
      have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      have hadd : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      exact_mod_cast (show Nat.fib (k + 2) < Nat.fib (k + 3) by omega)
    rw [show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl]
    nlinarith

section XiThreshold

variable {a : ℕ → ℤ} (ha : IsFibTypeSeq a)

include ha

/-- Cleared-denominator integer equivalence for membership in the `xiThreshold` defining set. -/
theorem xiThreshold_mem_iff (n k : ℕ) :
    ((a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) ≤
      ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a) ↔
      (a (2 * n + 2) * Nat.fib k + a (2 * n + 3) * Nat.fib (k + 1)) * fibTypeDiscr a ≤
        a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) := by
  have hd : (0 : ℝ) < fibTypeDiscr a := Int.cast_pos.mpr ha.discr_pos
  rw [le_div_iff₀ hd]
  norm_cast

/-- Strict inequality at `k = 0` showing `xiThreshold a n` is well-defined over nonnegative
integers. -/
theorem remark_xiThreshold_zero_lt (n : ℕ) :
    (a (2 * n + 2) : ℝ) * Nat.fib 0 + (a (2 * n + 3) : ℝ) * Nat.fib 1 <
      ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a := by
  have hd : (0 : ℝ) < fibTypeDiscr a := Int.cast_pos.mpr ha.discr_pos
  rw [lt_div_iff₀ hd]
  norm_cast
  simp only [Nat.fib_zero, Nat.cast_zero, mul_zero, zero_add, Nat.fib_one, Nat.cast_one, mul_one]
  have ha0 : 0 < a 0 := ha.a0_pos
  have ha1 : 1 ≤ a 1 := ha.one_le_a1
  have ha01 : a 0 ≤ a 1 := ha.a0_le_a1
  have ha2_eq : a 2 = a 1 + a 0 := ha.add_two 0
  have ha3_eq : a 3 = 2 * a 1 + a 0 := by
    have h : a 3 = a 2 + a 1 := ha.add_two 1
    omega
  have h12 : a 1 < a 2 := ha.lt_succ (by omega)
  have h2n2 : a 2 ≤ a (2 * n + 2) := ha.le_of_le (by omega)
  have h2n4 : a 3 ≤ a (2 * n + 4) := ha.le_of_le (by omega)
  have ha3_pos : 0 < a (2 * n + 3) := ha.pos (2 * n + 3)
  have hprod_lt : a 1 * a 3 < a (2 * n + 2) * a (2 * n + 4) := by
    have ha3_small_pos : 0 < a 3 := ha.pos 3
    calc
      a 1 * a 3 < a (2 * n + 2) * a 3 := mul_lt_mul_of_pos_right (lt_of_lt_of_le h12 h2n2)
        ha3_small_pos
      _ ≤ a (2 * n + 2) * a (2 * n + 4) := mul_le_mul_of_nonneg_left h2n4
        (ha.pos (2 * n + 2)).le
  have hdisc_lt : fibTypeDiscr a < a 1 * a 3 := by
    rw [fibTypeDiscr_def, ha3_eq]
    nlinarith
  have hlt : fibTypeDiscr a < a (2 * n + 2) * a (2 * n + 4) := lt_trans hdisc_lt hprod_lt
  have hmul : a (2 * n + 3) * fibTypeDiscr a <
      a (2 * n + 3) * (a (2 * n + 2) * a (2 * n + 4)) :=
    mul_lt_mul_of_pos_left hlt ha3_pos
  linarith

/-- The defining set of `xiThreshold a n` is nonempty (it contains `0`). -/
theorem nonempty_xiThresholdSet (n : ℕ) :
    {k : ℕ | (a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) ≤
      ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a}.Nonempty :=
  ⟨0, (remark_xiThreshold_zero_lt ha n).le⟩

/-- The defining set of `xiThreshold a n` is bounded above. -/
theorem bddAbove_xiThresholdSet (n : ℕ) :
    BddAbove {k : ℕ |
      (a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) ≤
        ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a} := by
  refine ⟨(a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4)).toNat, fun k hk ↦ ?_⟩
  rw [Set.mem_ofPred_eq, xiThreshold_mem_iff ha n k] at hk
  have hfib : (k : ℤ) ≤ Nat.fib (k + 1) := Int.ofNat_le.mpr (le_fib_succ k)
  have ha2_nn : 0 ≤ a (2 * n + 2) * Nat.fib k :=
    mul_nonneg (ha.pos _).le (Nat.cast_nonneg _)
  have ha3_ge : 1 ≤ a (2 * n + 3) := ha.one_le _
  have hd_ge : 1 ≤ fibTypeDiscr a := ha.discr_pos
  have hk_le_sum : (k : ℤ) ≤ a (2 * n + 2) * Nat.fib k + a (2 * n + 3) * Nat.fib (k + 1) := by
    nlinarith
  have hk_le_prod : (k : ℤ) ≤ a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) := by
    nlinarith
  omega

/-- `xiThreshold a n` is the greatest element of its defining set. -/
theorem isGreatest_xiThreshold (n : ℕ) :
    IsGreatest {k : ℕ |
      (a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) ≤
        ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a}
      (xiThreshold a n) := by
  rw [xiThreshold_def]
  exact ⟨Nat.sSup_mem (nonempty_xiThresholdSet ha n) (bddAbove_xiThresholdSet ha n),
    fun k hk ↦ le_csSup (bddAbove_xiThresholdSet ha n) hk⟩

/-- `xiThreshold a n` satisfies the defining inequality. -/
theorem xiThreshold_spec_le (n : ℕ) :
    (a (2 * n + 2) : ℝ) * Nat.fib (xiThreshold a n) +
      (a (2 * n + 3) : ℝ) * Nat.fib (xiThreshold a n + 1) ≤
      ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a :=
  (isGreatest_xiThreshold ha n).1

/-- Any `k > xiThreshold a n` strictly exceeds the threshold upper bound. -/
theorem lt_of_xiThreshold_lt {n k : ℕ} (hk : xiThreshold a n < k) :
    ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a <
      (a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) := by
  by_contra hle
  push Not at hle
  have hmem := (isGreatest_xiThreshold ha n).2 hle
  omega

/-- Exact bracket characterization of `xiThreshold a n = k`. -/
theorem xiThreshold_eq_iff {n k : ℕ} :
    xiThreshold a n = k ↔
      ((a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) ≤
        ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a) ∧
      (((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a <
        (a (2 * n + 2) : ℝ) * Nat.fib (k + 1) + (a (2 * n + 3) : ℝ) * Nat.fib (k + 2)) := by
  constructor
  · rintro rfl
    exact ⟨xiThreshold_spec_le ha n, lt_of_xiThreshold_lt ha (Nat.lt_succ_self _)⟩
  · rintro ⟨hle, hgt⟩
    apply le_antisymm
    · by_contra hlt_k
      push Not at hlt_k
      have hsucc : k + 1 ≤ xiThreshold a n := hlt_k
      have hmono := (xiExpr_strictMono ha n).monotone hsucc
      have hspec := xiThreshold_spec_le ha n
      linarith
    · exact (isGreatest_xiThreshold ha n).2 hle

/-- Universal lower bound `2 ≤ xiThreshold a n`. -/
theorem two_le_xiThreshold (n : ℕ) : 2 ≤ xiThreshold a n := by
  refine (isGreatest_xiThreshold ha n).2 ?_
  rw [Set.mem_ofPred_eq, xiThreshold_mem_iff ha n 2]
  simp only [Nat.fib_two, Nat.cast_one, mul_one, show (2 : ℕ) + 1 = 3 from rfl,
    show Nat.fib 3 = 2 by decide, Nat.cast_ofNat]
  have ha0 : 0 < a 0 := ha.a0_pos
  have ha01 : a 0 ≤ a 1 := ha.a0_le_a1
  have ha2_ge : 2 * a 0 ≤ a (2 * n + 2) := by
    have h2 : a 2 = a 1 + a 0 := ha.add_two 0
    have hm : a 2 ≤ a (2 * n + 2) := ha.le_of_le (by omega)
    omega
  have ha3_ge : 3 * a 0 ≤ a (2 * n + 3) := by
    have h2 : a 2 = a 1 + a 0 := ha.add_two 0
    have h3 : a 3 = a 2 + a 1 := ha.add_two 1
    have hm : a 3 ≤ a (2 * n + 3) := ha.le_of_le (by omega)
    omega
  have ha4_eq : a (2 * n + 4) = a (2 * n + 3) + a (2 * n + 2) := by
    simpa [show 2 * n + 4 = (2 * n + 2) + 2 by omega] using ha.add_two (2 * n + 2)
  have h34 : a (2 * n + 3) ≤ a (2 * n + 4) := ha.le_succ (2 * n + 3)
  have ha4_pos : 0 < a (2 * n + 4) := ha.pos (2 * n + 4)
  have hlin_le : a (2 * n + 2) + a (2 * n + 3) * 2 ≤ 2 * a (2 * n + 4) := by omega
  have hdisc_le : 4 * fibTypeDiscr a ≤ 5 * a 0 ^ 2 := by
    rw [fibTypeDiscr_def]
    nlinarith [sq_nonneg (2 * a 1 - a 0)]
  have hd_pos : 0 < fibTypeDiscr a := ha.discr_pos
  have h4_lhs : 4 * ((a (2 * n + 2) + a (2 * n + 3) * 2) * fibTypeDiscr a) ≤
      10 * a 0 ^ 2 * a (2 * n + 4) := by
    nlinarith
  have h4_rhs : 24 * a 0 ^ 2 * a (2 * n + 4) ≤
      4 * (a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4)) := by
    have h23 : 6 * a 0 ^ 2 ≤ a (2 * n + 2) * a (2 * n + 3) := by nlinarith
    nlinarith
  nlinarith [sq_nonneg (a 0)]

end XiThreshold

/-- Cutoff index for comparing `(2 : ℝ) / a 2` against `(1 : ℝ) / a 1 + (1 : ℝ) / a m` when
`a 0 < a 1`. -/
noncomputable def firstRepeatThreshold (a : ℕ → ℤ) : ℕ :=
  sSup {m : ℕ | 2 ≤ m ∧ (2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a m}

/-- Defining equation for `firstRepeatThreshold`. -/
theorem firstRepeatThreshold_def (a : ℕ → ℤ) :
    firstRepeatThreshold a =
      sSup {m : ℕ | 2 ≤ m ∧ (2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a m} :=
  by rfl

/-- Cleared-denominator integer characterization for membership in the `firstRepeatThreshold`
defining set. -/
theorem firstRepeatThreshold_mem_iff {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {m : ℕ} :
    (2 ≤ m ∧ (2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a m) ↔
      2 ≤ m ∧ a m * (a 1 - a 0) ≤ a 1 * a 2 := by
  have ha1 : (0 : ℝ) < a 1 := Int.cast_pos.mpr (ha.pos 1)
  have ha2 : (0 : ℝ) < a 2 := Int.cast_pos.mpr (ha.pos 2)
  have ham : (0 : ℝ) < a m := Int.cast_pos.mpr (ha.pos m)
  have h2eq : a 2 = a 1 + a 0 := ha.add_two 0
  have hsub_iff : (2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a m ↔
      (a m : ℝ) * (a 1 - a 0) ≤ a 1 * a 2 := by
    have hid : (2 : ℝ) / a 2 - (1 : ℝ) / a 1 = ((a 1 : ℝ) - a 0) / (a 1 * a 2) := by
      have ha2_real : (a 2 : ℝ) = a 1 + a 0 := by exact_mod_cast h2eq
      field_simp [ha1.ne', ha2.ne']
      rw [ha2_real]
      ring
    rw [← sub_le_iff_le_add', hid, div_le_div_iff₀ (mul_pos ha1 ha2) ham]
    constructor <;> intro h <;> linarith
  rw [hsub_iff]
  norm_cast

/-- The defining set of `firstRepeatThreshold a` contains `4` and is hence nonempty. -/
theorem nonempty_firstRepeatThresholdSet {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    {m : ℕ | 2 ≤ m ∧ (2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a m}.Nonempty := by
  refine ⟨4, ?_⟩
  rw [Set.mem_ofPred_eq, firstRepeatThreshold_mem_iff ha]
  refine ⟨by decide, ?_⟩
  have h2 : a 2 = a 1 + a 0 := ha.add_two 0
  have h3 : a 3 = a 2 + a 1 := ha.add_two 1
  have h4 : a 4 = a 3 + a 2 := ha.add_two 2
  have hdiff : a 1 * a 2 - a 4 * (a 1 - a 0) = 2 * fibTypeDiscr a := by
    rw [fibTypeDiscr_def, h4, h3, h2]
    ring
  have hd : 0 < fibTypeDiscr a := ha.discr_pos
  linarith

section FirstRepeatThreshold

variable {a : ℕ → ℤ} (ha : IsFibTypeSeq a) (h01 : a 0 < a 1)

include ha h01

/-- The defining set of `firstRepeatThreshold a` is bounded above when `a 0 < a 1`. -/
theorem bddAbove_firstRepeatThresholdSet :
    BddAbove {m : ℕ | 2 ≤ m ∧ (2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a m} := by
  refine ⟨(a 1 * a 2).toNat, fun m hm ↦ ?_⟩
  rw [Set.mem_ofPred_eq, firstRepeatThreshold_mem_iff ha] at hm
  have hm_cast : (m : ℤ) ≤ a m := ha.natCast_le (by omega)
  have hdiff_ge : 1 ≤ a 1 - a 0 := by omega
  have hm_nn : 0 ≤ (m : ℤ) := Int.natCast_nonneg m
  have hm_le : (m : ℤ) ≤ a 1 * a 2 := by nlinarith
  omega

/-- `firstRepeatThreshold a` is the greatest element of its defining set when `a 0 < a 1`. -/
theorem isGreatest_firstRepeatThreshold :
    IsGreatest {m : ℕ | 2 ≤ m ∧ (2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a m}
      (firstRepeatThreshold a) := by
  rw [firstRepeatThreshold_def]
  exact ⟨Nat.sSup_mem (nonempty_firstRepeatThresholdSet ha)
      (bddAbove_firstRepeatThresholdSet ha h01),
    fun _ hm ↦ le_csSup (bddAbove_firstRepeatThresholdSet ha h01) hm⟩

/-- Lower bound `4 ≤ firstRepeatThreshold a` when `a 0 < a 1`. -/
theorem four_le_firstRepeatThreshold : 4 ≤ firstRepeatThreshold a := by
  refine (isGreatest_firstRepeatThreshold ha h01).2 ?_
  rw [Set.mem_ofPred_eq, firstRepeatThreshold_mem_iff ha]
  refine ⟨by decide, ?_⟩
  have h2 : a 2 = a 1 + a 0 := ha.add_two 0
  have h3 : a 3 = a 2 + a 1 := ha.add_two 1
  have h4 : a 4 = a 3 + a 2 := ha.add_two 2
  have hdiff : a 1 * a 2 - a 4 * (a 1 - a 0) = 2 * fibTypeDiscr a := by
    rw [fibTypeDiscr_def, h4, h3, h2]
    ring
  have hd : 0 < fibTypeDiscr a := ha.discr_pos
  linarith

/-- `firstRepeatThreshold a` satisfies `(2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a m`. -/
theorem firstRepeatThreshold_spec_le :
    (2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a (firstRepeatThreshold a) :=
  (isGreatest_firstRepeatThreshold ha h01).1.2

/-- For every `m > firstRepeatThreshold a`,
`(1 : ℝ) / a 1 + (1 : ℝ) / a m < (2 : ℝ) / a 2`. -/
theorem lt_of_firstRepeatThreshold_lt {m : ℕ} (hm : firstRepeatThreshold a < m) :
    (1 : ℝ) / a 1 + (1 : ℝ) / a m < (2 : ℝ) / a 2 := by
  by_contra hle
  push Not at hle
  have h4 := four_le_firstRepeatThreshold ha h01
  have hmem := (isGreatest_firstRepeatThreshold ha h01).2 ⟨by omega, hle⟩
  omega

/-- Exact bracket characterization of `firstRepeatThreshold a = m` when `a 0 < a 1`. -/
theorem firstRepeatThreshold_eq_iff {m : ℕ} :
    firstRepeatThreshold a = m ↔
      2 ≤ m ∧ (2 : ℝ) / a 2 ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a m ∧
        (1 : ℝ) / a 1 + (1 : ℝ) / a (m + 1) < (2 : ℝ) / a 2 := by
  constructor
  · rintro rfl
    exact ⟨(isGreatest_firstRepeatThreshold ha h01).1.1,
      firstRepeatThreshold_spec_le ha h01,
      lt_of_firstRepeatThreshold_lt ha h01 (Nat.lt_succ_self _)⟩
  · rintro ⟨hm2, hle, hlt⟩
    apply le_antisymm
    · by_contra hlt_m
      push Not at hlt_m
      have hsucc : m + 1 ≤ firstRepeatThreshold a := hlt_m
      have hmono : a (m + 1) ≤ a (firstRepeatThreshold a) := ha.le_of_le hsucc
      have hm1pos : (0 : ℝ) < a (m + 1) := Int.cast_pos.mpr (ha.pos (m + 1))
      have hdiv : (1 : ℝ) / a (firstRepeatThreshold a) ≤ (1 : ℝ) / a (m + 1) :=
        one_div_le_one_div_of_le hm1pos (by exact_mod_cast hmono)
      have hspec := firstRepeatThreshold_spec_le ha h01
      linarith
    · exact (isGreatest_firstRepeatThreshold ha h01).2 ⟨hm2, hle⟩

end FirstRepeatThreshold

end Papers.arxiv_2501_14580
