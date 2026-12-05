module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import PaperLib.Data.Nat.Zeckendorf
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Chung–Graham Expansions: Core Definitions and Expansion Rule

This module formalizes the core definitions and generalized expansion rule from Sections 1–2 of
Sungkon Chang, *"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`).

Coefficient sequences `ε` of non-negative integers with finite support are modeled as finitely
supported functions `ℕ →₀ ℕ`, using `0`-based indexing where `ε k` represents the `(k + 1)`-th
coefficient $\epsilon_{k+1}$ and `fibStepSeq d k = Nat.fib (2 + d * k)` represents
$H_{k+1} = F_{2 + d k}$, while `seqOrd ε ≥ 1` retains the `1`-based order convention
(`seqOrd 0 = 1`, and `max' support + 1` otherwise).

## Main declarations

* `seqOrd`: `1`-based order of a coefficient sequence, with `@[simp]`/`_def`/`_iff` API
  (`seqOrd_zero`, `one_le_seqOrd`, `seqOrd_pos`, `apply_eq_zero_of_seqOrd_le`,
  `apply_seqOrd_sub_one_ne_zero`, `seqOrd_le_iff`, `seqOrd_eq_iff`, `seqOrd_single`).
* `evalSeq`: linear evaluation `ε.sum fun k c ↦ c * G k` against a base sequence `G`,
  with `@[simp]`/`_def`/monotonicity/range-sum lemmas (`evalSeq_zero`, `evalSeq_single`,
  `evalSeq_add`, `evalSeq_eq_sum_range`, `evalSeq_eq_sum_range_seqOrd`, `evalSeq_mono_of_le`).
* `fibStepSeq`, `paramA`, `paramB`: equally-spaced Fibonacci base sequence $F_{2 + d k}$ and
  parameters $A = K_d - 1$, $B = F_{2 + d} - 1$ with strict monotonicity and comparison API
  (`paramA_le_paramB`, `paramA_lt_paramB`, `paramA_eq_paramB_iff`).
* `IsChungGraham`: generalized Chung–Graham rule for interval `d`, bounded-support criterion
  `isChungGraham_of_bounded`, and the concrete `d = 4` examples from Section 2.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`):
  * Section 1 (Definition 1.2) — `evalSeq`.
  * Section 2 (`\label{def:rule}`, order definition) —
    `seqOrd`, `fibStepSeq`, `paramA`, `paramB`, `IsChungGraham`, concrete `d = 4` examples.
  * Section 4.2 — `paramA_le_paramB`, `paramA_lt_paramB`,
    `paramA_eq_paramB_iff`.

## Formalization Notes

* None in this module (see `Classical.lean` for Rule 1.1 and `Blocks.lean` for Section 5).
-/

public section

namespace Papers.arxiv_2504_00314

/-! ### Order and evaluation of coefficient sequences -/

/-- The `1`-based order of a finitely supported coefficient sequence `ε : ℕ →₀ ℕ`: `1` if `ε = 0`,
and `max' ε.support + 1` otherwise. -/
def seqOrd (ε : ℕ →₀ ℕ) : ℕ :=
  if h : ε = 0 then 1
  else ε.support.max' (Finsupp.support_nonempty_iff.mpr h) + 1

/-- Explicit unfolding equation for `seqOrd`. -/
theorem seqOrd_def (ε : ℕ →₀ ℕ) :
    seqOrd ε =
      if h : ε = 0 then 1
      else ε.support.max' (Finsupp.support_nonempty_iff.mpr h) + 1 := by
  rfl

/-- Base case: the zero coefficient sequence has order `1`. -/
@[simp]
theorem seqOrd_zero : seqOrd 0 = 1 := by
  rw [seqOrd_def, dite_eq_left_of_eq_true (eq_true rfl)]

/-- Every coefficient sequence has order at least `1`. -/
theorem one_le_seqOrd (ε : ℕ →₀ ℕ) : 1 ≤ seqOrd ε := by
  rw [seqOrd_def]
  split_ifs <;> omega

/-- Every coefficient sequence has strictly positive order. -/
theorem seqOrd_pos (ε : ℕ →₀ ℕ) : 0 < seqOrd ε :=
  one_le_seqOrd ε

/-- Any coefficient at `0`-based index `k ≥ seqOrd ε` vanishes. -/
theorem apply_eq_zero_of_seqOrd_le {ε : ℕ →₀ ℕ} {k : ℕ} (hk : seqOrd ε ≤ k) : ε k = 0 := by
  rw [seqOrd_def] at hk
  split_ifs at hk with h0
  · simp [h0]
  · by_contra hne
    have hmem : k ∈ ε.support := Finsupp.mem_support_iff.mpr hne
    have hle : k ≤ ε.support.max' (Finsupp.support_nonempty_iff.mpr h0) :=
      Finset.le_max' _ _ hmem
    omega

/-- Any nonzero entry occurs at a `0`-based index strictly below `seqOrd ε`. -/
theorem lt_seqOrd_of_ne_zero {ε : ℕ →₀ ℕ} {k : ℕ} (hk : ε k ≠ 0) : k < seqOrd ε := by
  by_contra hge
  exact hk (apply_eq_zero_of_seqOrd_le (Nat.le_of_not_lt hge))

/-- The leading coefficient `ε (seqOrd ε - 1)` of a nonzero sequence `ε` is nonzero. -/
theorem apply_seqOrd_sub_one_ne_zero {ε : ℕ →₀ ℕ} (hε : ε ≠ 0) :
    ε (seqOrd ε - 1) ≠ 0 := by
  rw [seqOrd_def, dite_eq_right_of_eq_false (eq_false hε), Nat.add_sub_cancel]
  exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ (Finsupp.support_nonempty_iff.mpr hε))

/-- For `1 ≤ n`, `seqOrd ε ≤ n` if and only if all entries at indices `k ≥ n` vanish. -/
theorem seqOrd_le_iff {ε : ℕ →₀ ℕ} {n : ℕ} (hn : 1 ≤ n) :
    seqOrd ε ≤ n ↔ ∀ k, n ≤ k → ε k = 0 := by
  refine ⟨fun h k hk ↦ apply_eq_zero_of_seqOrd_le (h.trans hk), fun h ↦ ?_⟩
  rw [seqOrd_def]
  split_ifs with h0
  · exact hn
  · have hm : ε (ε.support.max' (Finsupp.support_nonempty_iff.mpr h0)) ≠ 0 :=
      Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
    by_contra hgt
    have hle : n ≤ ε.support.max' (Finsupp.support_nonempty_iff.mpr h0) := by omega
    exact hm (h _ hle)

/-- For `1 ≤ n` and `ε ≠ 0`, `seqOrd ε = n` if and only if `ε (n - 1) ≠ 0` and all entries
from `n` onward vanish. -/
theorem seqOrd_eq_iff {ε : ℕ →₀ ℕ} {n : ℕ} (hn : 1 ≤ n) (hε : ε ≠ 0) :
    seqOrd ε = n ↔ ε (n - 1) ≠ 0 ∧ ∀ k, n ≤ k → ε k = 0 := by
  constructor
  · rintro rfl
    exact ⟨apply_seqOrd_sub_one_ne_zero hε, fun k hk ↦ apply_eq_zero_of_seqOrd_le hk⟩
  · rintro ⟨hn1, hk⟩
    refine le_antisymm ((seqOrd_le_iff hn).mpr hk) ?_
    by_contra hlt
    exact hn1 (apply_eq_zero_of_seqOrd_le (by omega))

/-- `seqOrd ε = 1` if and only if all entries at indices `k ≥ 1` vanish. -/
theorem seqOrd_eq_one_iff {ε : ℕ →₀ ℕ} : seqOrd ε = 1 ↔ ∀ k, 1 ≤ k → ε k = 0 := by
  constructor
  · intro h k hk
    exact apply_eq_zero_of_seqOrd_le (h ▸ hk)
  · intro h
    exact le_antisymm ((seqOrd_le_iff le_rfl).mpr h) (one_le_seqOrd ε)

/-- The order of a nonzero singleton sequence `Finsupp.single k c` is `k + 1`. -/
theorem seqOrd_single {k c : ℕ} (hc : c ≠ 0) :
    seqOrd (Finsupp.single k c) = k + 1 := by
  have hne : Finsupp.single k c ≠ 0 := by
    intro h0
    exact hc (by simpa using congrArg (fun f : ℕ →₀ ℕ ↦ f k) h0)
  rw [seqOrd_eq_iff (Nat.le_add_left 1 k) hne]
  refine ⟨by simp [hc], fun j hj ↦ Finsupp.single_eq_of_ne (by omega)⟩

/-- The support of `ε` is contained in `Finset.range (seqOrd ε)`. -/
theorem support_subset_range_seqOrd (ε : ℕ →₀ ℕ) :
    ε.support ⊆ Finset.range (seqOrd ε) := by
  intro k hk
  exact Finset.mem_range.mpr (lt_seqOrd_of_ne_zero (Finsupp.mem_support_iff.mp hk))

/-- Pointwise inequality `ε ≤ τ` implies `seqOrd ε ≤ seqOrd τ`. -/
theorem seqOrd_mono_of_le {ε τ : ℕ →₀ ℕ} (hle : ∀ k, ε k ≤ τ k) :
    seqOrd ε ≤ seqOrd τ := by
  rw [seqOrd_le_iff (one_le_seqOrd τ)]
  intro k hk
  have hτ : τ k = 0 := apply_eq_zero_of_seqOrd_le hk
  have hle_k := hle k
  omega

/-- Filtering `ε` to indices below `N ≥ 1` gives a sequence of order at most `N`. -/
theorem seqOrd_filter_lt_le (ε : ℕ →₀ ℕ) {N : ℕ} (hN : 1 ≤ N) :
    seqOrd (ε.filter (· < N)) ≤ N := by
  rw [seqOrd_le_iff hN]
  intro k hk
  exact Finsupp.filter_apply_neg (· < N) ε (by omega)

/-- Adding a nonzero singleton at index `k ≥ seqOrd ε` yields order `k + 1`. -/
theorem seqOrd_add_single_of_le {ε : ℕ →₀ ℕ} {k c : ℕ} (hk : seqOrd ε ≤ k) (hc : c ≠ 0) :
    seqOrd (ε + Finsupp.single k c) = k + 1 := by
  have hne : ε + Finsupp.single k c ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : ℕ →₀ ℕ ↦ f k) h0
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hval
    omega
  rw [seqOrd_eq_iff (Nat.le_add_left 1 k) hne]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [Nat.add_sub_cancel, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · rw [Finsupp.add_apply, apply_eq_zero_of_seqOrd_le (hk.trans (by omega)),
      Finsupp.single_eq_of_ne (by omega)]
    rfl

/-- Linear evaluation `∑ k, ε k * G k` of a coefficient sequence `ε` against a base sequence
`G : ℕ → ℕ`. -/
def evalSeq (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) : ℕ :=
  ε.sum fun k c ↦ c * G k

/-- Explicit definition of `evalSeq`. -/
theorem evalSeq_def (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) :
    evalSeq G ε = ε.sum fun k c ↦ c * G k := by
  rfl

/-- Evaluating any base sequence on the zero coefficient sequence gives `0`. -/
@[simp]
theorem evalSeq_zero (G : ℕ → ℕ) : evalSeq G 0 = 0 := by
  rw [evalSeq_def, Finsupp.sum_zero_index]

/-- Evaluating on a singleton coefficient sequence `Finsupp.single k c` gives `c * G k`. -/
@[simp]
theorem evalSeq_single (G : ℕ → ℕ) (k c : ℕ) :
    evalSeq G (Finsupp.single k c) = c * G k := by
  rw [evalSeq_def, Finsupp.sum_single_index (zero_mul (G k))]

/-- Evaluation `evalSeq G` is additive in the coefficient sequence. -/
@[simp]
theorem evalSeq_add (G : ℕ → ℕ) (ε τ : ℕ →₀ ℕ) :
    evalSeq G (ε + τ) = evalSeq G ε + evalSeq G τ := by
  rw [evalSeq_def, evalSeq_def, evalSeq_def]
  exact Finsupp.sum_add_index' (fun k ↦ zero_mul (G k)) (fun k c₁ c₂ ↦ Nat.add_mul c₁ c₂ (G k))

/-- `evalSeq` commutes with finite sums of coefficient sequences. -/
theorem evalSeq_sum {ι : Type*} (G : ℕ → ℕ) (s : Finset ι) (f : ι → ℕ →₀ ℕ) :
    evalSeq G (∑ i ∈ s, f i) = ∑ i ∈ s, evalSeq G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, evalSeq_add, ih, Finset.sum_insert hi]

/-- Any sequence vanishing from `N` onward evaluates as a finite sum over `Finset.range N`. -/
theorem evalSeq_eq_sum_range (G : ℕ → ℕ) {ε : ℕ →₀ ℕ} {N : ℕ}
    (hN : ∀ k, N ≤ k → ε k = 0) :
    evalSeq G ε = ∑ k ∈ Finset.range N, ε k * G k := by
  rw [evalSeq_def]
  refine Finsupp.sum_of_support_subset ε ?_ _ fun k _ ↦ zero_mul (G k)
  intro k hk
  rw [Finset.mem_range]
  by_contra hge
  exact (Finsupp.mem_support_iff.mp hk) (hN k (Nat.le_of_not_lt hge))

/-- Every coefficient sequence evaluates as the finite sum over `Finset.range (seqOrd ε)`. -/
theorem evalSeq_eq_sum_range_seqOrd (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) :
    evalSeq G ε = ∑ k ∈ Finset.range (seqOrd ε), ε k * G k :=
  evalSeq_eq_sum_range G fun _ hk ↦ apply_eq_zero_of_seqOrd_le hk

/-- Evaluating `ε.filter (· < N)` against `G` equals the finite sum over `Finset.range N`. -/
theorem evalSeq_filter_lt (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) (N : ℕ) :
    evalSeq G (ε.filter (· < N)) = ∑ k ∈ Finset.range N, ε k * G k := by
  rw [evalSeq_eq_sum_range G (N := N) (fun k hk ↦ Finsupp.filter_apply_neg (· < N) ε (by omega))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Finsupp.filter_apply_pos (· < N) ε hk]

/-- Pointwise inequality `ε ≤ τ` implies monotonicity of `evalSeq G`. -/
theorem evalSeq_mono_of_le (G : ℕ → ℕ) {ε τ : ℕ →₀ ℕ} (hle : ∀ k, ε k ≤ τ k) :
    evalSeq G ε ≤ evalSeq G τ := by
  rw [evalSeq_eq_sum_range G
      (fun k hk ↦ apply_eq_zero_of_seqOrd_le ((le_max_left (seqOrd ε) (seqOrd τ)).trans hk)),
    evalSeq_eq_sum_range G
      (fun k hk ↦ apply_eq_zero_of_seqOrd_le ((le_max_right (seqOrd ε) (seqOrd τ)).trans hk))]
  exact Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right (G k) (hle k)

/-- Each single term `ε k * G k` is bounded above by `evalSeq G ε`. -/
theorem apply_mul_le_evalSeq (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) (k : ℕ) :
    ε k * G k ≤ evalSeq G ε := by
  by_cases hk : k ∈ ε.support
  · rw [evalSeq_def, Finsupp.sum]
    exact Finset.single_le_sum (f := fun i ↦ ε i * G i) (fun _ _ ↦ Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
    exact Nat.zero_le _

/-- When every term of `G` is positive, `evalSeq G ε = 0` if and only if `ε = 0`. -/
theorem evalSeq_eq_zero_iff {G : ℕ → ℕ} (hG : ∀ k, 0 < G k) {ε : ℕ →₀ ℕ} :
    evalSeq G ε = 0 ↔ ε = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  ext k
  by_contra hne
  have hle := apply_mul_le_evalSeq G ε k
  have hpos : 0 < ε k * G k := Nat.mul_pos (Nat.pos_of_ne_zero hne) (hG k)
  omega

/-- When every term of `G` is positive, `0 < evalSeq G ε` if and only if `ε ≠ 0`. -/
theorem evalSeq_pos_iff {G : ℕ → ℕ} (hG : ∀ k, 0 < G k) {ε : ℕ →₀ ℕ} :
    0 < evalSeq G ε ↔ ε ≠ 0 := by
  rw [pos_iff_ne_zero, ne_eq, evalSeq_eq_zero_iff hG]

/-! ### Base sequence `fibStepSeq`, parameters `paramA`, `paramB`, and `IsChungGraham` -/

/-- Base sequence $H_{k+1} = F_{2 + d k}$ with equally-spaced Fibonacci indices (`0`-based `k`). -/
def fibStepSeq (d k : ℕ) : ℕ :=
  Nat.fib (2 + d * k)

/-- Explicit definition of `fibStepSeq`. -/
theorem fibStepSeq_def (d k : ℕ) : fibStepSeq d k = Nat.fib (2 + d * k) := by
  rfl

/-- The initial term `fibStepSeq d 0` equals `1`. -/
@[simp]
theorem fibStepSeq_zero (d : ℕ) : fibStepSeq d 0 = 1 := by
  simp [fibStepSeq_def]

/-- The second term `fibStepSeq d 1` equals `Nat.fib (2 + d)`. -/
theorem fibStepSeq_one (d : ℕ) : fibStepSeq d 1 = Nat.fib (2 + d) := by
  simp [fibStepSeq_def]

/-- For `d = 2`, `fibStepSeq 2 k = Nat.fib (2 * (k + 1))`. -/
theorem fibStepSeq_two (k : ℕ) : fibStepSeq 2 k = Nat.fib (2 * (k + 1)) := by
  rw [fibStepSeq_def, show 2 + 2 * k = 2 * (k + 1) by ring]

/-- Every term of `fibStepSeq d` is strictly positive. -/
theorem fibStepSeq_pos (d k : ℕ) : 0 < fibStepSeq d k := by
  rw [fibStepSeq_def]
  exact Nat.fib_pos.mpr (by omega)

/-- `fibStepSeq d` is monotone for all `d : ℕ`. -/
theorem fibStepSeq_mono (d : ℕ) : Monotone (fibStepSeq d) := by
  intro i j hij
  rw [fibStepSeq_def, fibStepSeq_def]
  exact Nat.fib_mono (by nlinarith)

/-- For `0 < d`, `fibStepSeq d` is strictly monotone. -/
theorem fibStepSeq_strictMono {d : ℕ} (hd : 0 < d) : StrictMono (fibStepSeq d) := by
  intro i j hij
  rw [fibStepSeq_def, fibStepSeq_def, Nat.fib_lt_fib (by omega)]
  nlinarith

/-- Strict inequality characterization for `fibStepSeq d` when `0 < d`. -/
theorem fibStepSeq_lt_iff {d i j : ℕ} (hd : 0 < d) :
    fibStepSeq d i < fibStepSeq d j ↔ i < j :=
  (fibStepSeq_strictMono hd).lt_iff_lt

/-- Non-strict inequality characterization for `fibStepSeq d` when `0 < d`. -/
theorem fibStepSeq_le_iff {d i j : ℕ} (hd : 0 < d) :
    fibStepSeq d i ≤ fibStepSeq d j ↔ i ≤ j :=
  (fibStepSeq_strictMono hd).le_iff_le

/-- Upper bound parameter `A = K_d - 1 = Nat.lucas d - 1` for higher coordinates (`k ≥ 1`). -/
def paramA (d : ℕ) : ℕ :=
  Nat.lucas d - 1

/-- Upper bound parameter `B = F_{2 + d} - 1` for the initial coordinate (`k = 0`). -/
def paramB (d : ℕ) : ℕ :=
  Nat.fib (2 + d) - 1

/-- Explicit definition of `paramA`. -/
theorem paramA_def (d : ℕ) : paramA d = Nat.lucas d - 1 := by
  rfl

/-- Explicit definition of `paramB`. -/
theorem paramB_def (d : ℕ) : paramB d = Nat.fib (2 + d) - 1 := by
  rfl

/-- Value of `paramA` at `d = 2`. -/
theorem paramA_two : paramA 2 = 2 := by
  rw [paramA_def, Nat.lucas_two]

/-- Value of `paramB` at `d = 2`. -/
theorem paramB_two : paramB 2 = 2 := by
  rw [paramB_def]
  decide

/-- Value of `paramA` at `d = 4`. -/
theorem paramA_four : paramA 4 = 6 := by
  rw [paramA_def, Nat.lucas_add_two, Nat.lucas_add_two, Nat.lucas_add_two,
    Nat.lucas_zero, Nat.lucas_one, Nat.lucas_two]

/-- Value of `paramB` at `d = 4`. -/
theorem paramB_four : paramB 4 = 7 := by
  rw [paramB_def]
  decide

/-- For `2 ≤ d`, `2 ≤ paramA d`. -/
theorem two_le_paramA {d : ℕ} (hd : 2 ≤ d) : 2 ≤ paramA d := by
  rw [paramA_def]
  have hle : Nat.lucas 2 ≤ Nat.lucas d := by
    rcases eq_or_lt_of_le hd with rfl | hlt
    · exact le_rfl
    · exact (Nat.lucas_strictMonoOn (by simp) (by simp; omega) hlt).le
  have hl2 : Nat.lucas 2 = 3 := Nat.lucas_two
  omega

/-- For `2 ≤ d`, `2 ≤ paramB d`. -/
theorem two_le_paramB {d : ℕ} (hd : 2 ≤ d) : 2 ≤ paramB d := by
  rw [paramB_def]
  have hle : Nat.fib 4 ≤ Nat.fib (2 + d) := Nat.fib_mono (by omega)
  have hf4 : Nat.fib 4 = 3 := by decide
  omega

/-- For `2 ≤ d`, `1 ≤ paramA d`. -/
theorem one_le_paramA {d : ℕ} (hd : 2 ≤ d) : 1 ≤ paramA d :=
  le_trans one_le_two (two_le_paramA hd)

/-- For `1 ≤ d`, `1 ≤ paramB d`. -/
theorem one_le_paramB {d : ℕ} (hd : 1 ≤ d) : 1 ≤ paramB d := by
  rw [paramB_def]
  have hle : Nat.fib 3 ≤ Nat.fib (2 + d) := Nat.fib_mono (by omega)
  have hf3 : Nat.fib 3 = 2 := by decide
  omega

/-- For all `1 ≤ d`, `paramA d ≤ paramB d`. -/
theorem paramA_le_paramB {d : ℕ} (hd : 1 ≤ d) : paramA d ≤ paramB d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [paramA_def, paramB_def, Nat.lucas_succ_eq_fib_add_fib_add_two,
    show 2 + (n + 1) = n + 3 by omega]
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hle : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
  omega

/-- For `d = 1` or `3 ≤ d`, `paramA d < paramB d` strictly. -/
theorem paramA_lt_paramB {d : ℕ} (hd : d = 1 ∨ 3 ≤ d) : paramA d < paramB d := by
  rcases hd with rfl | h3
  · rw [paramA_def, paramB_def, Nat.lucas_one]
    decide
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
    rw [paramA_def, paramB_def, show n + 3 = (n + 2) + 1 by omega,
      Nat.lucas_succ_eq_fib_add_fib_add_two, show n + 2 + 2 = n + 4 by omega,
      show 2 + (n + 2 + 1) = n + 5 by omega]
    have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have h5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
    have hlt : Nat.fib (n + 2) < Nat.fib (n + 3) := Nat.fib_lt_fib_succ (by omega)
    have hpos5 : 1 ≤ Nat.fib (n + 5) := Nat.fib_pos.mpr (by omega)
    omega

/-- For `1 ≤ d`, equality `paramA d = paramB d` holds if and only if `d = 2`. -/
theorem paramA_eq_paramB_iff {d : ℕ} (hd : 1 ≤ d) : paramA d = paramB d ↔ d = 2 := by
  refine ⟨fun heq ↦ ?_, fun h2 ↦ h2 ▸ by rw [paramA_two, paramB_two]⟩
  by_contra hne
  have hd_cases : d = 1 ∨ 3 ≤ d := by omega
  exact (paramA_lt_paramB hd_cases).ne heq

/-- Relation `fibStepSeq d 1 = paramB d + 1`. -/
theorem fibStepSeq_one_eq_paramB_add_one (d : ℕ) : fibStepSeq d 1 = paramB d + 1 := by
  rw [fibStepSeq_one, paramB_def]
  have hpos : 1 ≤ Nat.fib (2 + d) := Nat.fib_pos.mpr (by omega)
  omega

/-- Relation `Nat.lucas d = paramA d + 1` for `1 ≤ d`. -/
theorem lucas_eq_paramA_add_one {d : ℕ} (hd : 1 ≤ d) : Nat.lucas d = paramA d + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [paramA_def, Nat.lucas_succ_eq_fib_add_fib_add_two]
  have hpos : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
  omega

/-- Generalized Chung–Graham rule of expansion for interval `d` in `0`-based indexing
(`ε k` corresponds to $\epsilon_{k+1}$):
(1) `ε 0 ≤ paramB d` and `ε k ≤ paramA d` for all `k ≥ 1`;
(2) if `ε m = paramA d` for some `m ≥ 1` and `ε k = paramA d - 1` for all `1 ≤ k < m`, then
`ε 0 < paramB d`;
(3) if `ε k = ε j = paramA d` for `1 ≤ k < j`, then some `k < c < j` has `ε c ≤ paramA d - 2`. -/
def IsChungGraham (d : ℕ) (ε : ℕ →₀ ℕ) : Prop :=
  (ε 0 ≤ paramB d ∧ ∀ k, 1 ≤ k → ε k ≤ paramA d) ∧
    (∀ m, 1 ≤ m → ε m = paramA d →
      (∀ k, 1 ≤ k → k < m → ε k = paramA d - 1) → ε 0 < paramB d) ∧
    (∀ k j, 1 ≤ k → k < j → ε k = paramA d → ε j = paramA d →
      ∃ c, k < c ∧ c < j ∧ ε c ≤ paramA d - 2)

/-- Unfolding equivalence for `IsChungGraham`. -/
theorem isChungGraham_iff {d : ℕ} {ε : ℕ →₀ ℕ} :
    IsChungGraham d ε ↔
      (ε 0 ≤ paramB d ∧ ∀ k, 1 ≤ k → ε k ≤ paramA d) ∧
        (∀ m, 1 ≤ m → ε m = paramA d →
          (∀ k, 1 ≤ k → k < m → ε k = paramA d - 1) → ε 0 < paramB d) ∧
        (∀ k j, 1 ≤ k → k < j → ε k = paramA d → ε j = paramA d →
          ∃ c, k < c ∧ c < j ∧ ε c ≤ paramA d - 2) :=
  Iff.rfl

/-- For `2 ≤ d`, the zero sequence satisfies `IsChungGraham d`. -/
@[simp]
theorem isChungGraham_zero {d : ℕ} (hd : 2 ≤ d) : IsChungGraham d 0 := by
  have hA : 2 ≤ paramA d := two_le_paramA hd
  rw [isChungGraham_iff]
  refine ⟨⟨Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩, fun _ _ hm _ ↦ ?_, fun _ _ _ _ hk _ ↦ ?_⟩
  · simp only [Finsupp.coe_zero, Pi.zero_apply] at hm
    omega
  · simp only [Finsupp.coe_zero, Pi.zero_apply] at hk
    omega

/-- In any sequence satisfying `IsChungGraham d`, the `0`-th entry is at most `paramB d`. -/
theorem IsChungGraham.apply_zero_le {d : ℕ} {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) :
    ε 0 ≤ paramB d :=
  hε.1.1

/-- In any sequence satisfying `IsChungGraham d`, every entry at index `k ≥ 1` is at most
`paramA d`. -/
theorem IsChungGraham.apply_le_paramA {d : ℕ} {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) {k : ℕ}
    (hk : 1 ≤ k) : ε k ≤ paramA d :=
  hε.1.2 k hk

/-- For `1 ≤ d`, every entry of a sequence satisfying `IsChungGraham d` is at most `paramB d`. -/
theorem IsChungGraham.apply_le_paramB {d : ℕ} (hd : 1 ≤ d) {ε : ℕ →₀ ℕ}
    (hε : IsChungGraham d ε) (k : ℕ) : ε k ≤ paramB d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hε.apply_zero_le
  · exact (hε.apply_le_paramA hk).trans (paramA_le_paramB hd)

/-- Bounded-support characterization of `IsChungGraham d`: when `ε k = 0` for all `k ≥ N` and
`2 ≤ d`, it suffices to verify the three rule conditions on indices strictly below `N`. -/
theorem isChungGraham_of_bounded {d N : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ}
    (hsupp : ∀ k, N ≤ k → ε k = 0)
    (h1 : ε 0 ≤ paramB d ∧ ∀ k, 1 ≤ k → k < N → ε k ≤ paramA d)
    (h2 : ∀ m, 1 ≤ m → m < N → ε m = paramA d →
      (∀ k, 1 ≤ k → k < m → ε k = paramA d - 1) → ε 0 < paramB d)
    (h3 : ∀ k j, 1 ≤ k → k < j → j < N →
      ε k = paramA d → ε j = paramA d → ∃ c, k < c ∧ c < j ∧ ε c ≤ paramA d - 2) :
    IsChungGraham d ε := by
  have hA : 2 ≤ paramA d := two_le_paramA hd
  rw [isChungGraham_iff]
  refine ⟨⟨h1.1, fun k hk ↦ ?_⟩, fun m hm1 hm hmid ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
  · by_cases hkN : k < N
    · exact h1.2 k hk hkN
    · rw [hsupp k (Nat.le_of_not_lt hkN)]
      exact Nat.zero_le _
  · by_cases hmN : m < N
    · exact h2 m hm1 hmN hm hmid
    · rw [hsupp m (Nat.le_of_not_lt hmN)] at hm
      omega
  · by_cases hjN : j < N
    · exact h3 k j hk1 hkj hjN hk hj
    · rw [hsupp j (Nat.le_of_not_lt hjN)] at hj
      omega

/-- Positive witness at `d = 4`: `(6, 5, 5, 5, 6, 0, 2, 5, 6)` satisfies `IsChungGraham 4`. -/
theorem example_isChungGraham_four_first :
    IsChungGraham 4
      (Finsupp.single 0 6 + Finsupp.single 1 5 + Finsupp.single 2 5 +
        Finsupp.single 3 5 + Finsupp.single 4 6 + Finsupp.single 6 2 +
        Finsupp.single 7 5 + Finsupp.single 8 6) := by
  refine isChungGraham_of_bounded (d := 4) (N := 9) (by decide) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  · refine ⟨by simp [paramB_four], fun k hk1 hk9 ↦ ?_⟩
    rw [paramA_four]; interval_cases k <;> simp
  · intro m hm1 hm9 hm _
    rw [paramA_four] at hm; rw [paramB_four]; interval_cases m <;> simp at hm <;> simp
  · intro k j hk1 hkj hj9 hk hj
    rw [paramA_four] at hk hj ⊢; have hk' : k < 9 := hkj.trans hj9
    have hk_cases : k = 4 ∨ k = 8 := by interval_cases k <;> simp_all
    have hj_cases : j = 4 ∨ j = 8 := by interval_cases j <;> simp_all
    rcases hk_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
    · omega
    · exact ⟨5, by omega, by omega, by simp⟩
    · omega
    · omega

/-- Positive witness at `d = 4`: `(7, 4, 5, 5, 6, 5, 5)` satisfies `IsChungGraham 4`. -/
theorem example_isChungGraham_four_second :
    IsChungGraham 4
      (Finsupp.single 0 7 + Finsupp.single 1 4 + Finsupp.single 2 5 +
        Finsupp.single 3 5 + Finsupp.single 4 6 + Finsupp.single 5 5 +
        Finsupp.single 6 5) := by
  refine isChungGraham_of_bounded (d := 4) (N := 7) (by decide) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  · refine ⟨by simp [paramB_four], fun k hk1 hk7 ↦ ?_⟩
    rw [paramA_four]; interval_cases k <;> simp
  · intro m hm1 hm7 hm hmid
    rw [paramA_four] at hm hmid
    have hm4 : m = 4 := by interval_cases m <;> simp_all
    subst hm4; have h1 := hmid 1 (by omega) (by omega); simp at h1
  · intro k j hk1 hkj hj7 hk hj
    rw [paramA_four] at hk hj; have hk' : k < 7 := hkj.trans hj7
    have hk4 : k = 4 := by interval_cases k <;> simp_all
    have hj4 : j = 4 := by interval_cases j <;> simp_all
    omega

/-- Positive witness at `d = 4`: `(6, 6, 3, 5, 5, 0, 4)` satisfies `IsChungGraham 4`. -/
theorem example_isChungGraham_four_third :
    IsChungGraham 4
      (Finsupp.single 0 6 + Finsupp.single 1 6 + Finsupp.single 2 3 +
        Finsupp.single 3 5 + Finsupp.single 4 5 + Finsupp.single 6 4) := by
  refine isChungGraham_of_bounded (d := 4) (N := 7) (by decide) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  · refine ⟨by simp [paramB_four], fun k hk1 hk7 ↦ ?_⟩
    rw [paramA_four]; interval_cases k <;> simp
  · intro m hm1 hm7 hm _
    rw [paramA_four] at hm; rw [paramB_four]
    interval_cases m <;> simp at hm; simp
  · intro k j hk1 hkj hj7 hk hj
    rw [paramA_four] at hk hj; have hk' : k < 7 := hkj.trans hj7
    have hk1' : k = 1 := by interval_cases k <;> simp_all
    have hj1' : j = 1 := by interval_cases j <;> simp_all
    omega

end Papers.arxiv_2504_00314

end
