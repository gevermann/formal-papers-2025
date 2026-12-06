module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atharv Pandey, Lakshmanan Kuppusamy,
   "Optimization of Base-n Radix Sort for Skewed Datasets", arXiv:2509.19021v1,
   https://arxiv.org/abs/2509.19021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2509_19021.Defs
import Cslib.Foundations.Data.Nat.Factorial
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2509_19021.Correctness

/-!
# Complexity Comparison and Crossover Analysis (BNRS vs Comparison Sorting)

Formalizes Section 3 (*Analysis of Non-Comparison and Comparison Sorting Algorithms*,
`main.tex:215-264`) and the comparison-sort decision-tree lower bound referenced in Section 1
(`main.tex:98`) of Pandey and Kuppusamy (`arXiv:2509.19021v1`):

- `ComparisonSortTree`, `SortsAllPerms`, `comparisonSort_factorial_le_two_pow_depth`, and
  `comparisonSort_real_lower_bound`: any comparison decision tree (`Cslib.DecisionTree`) sorting
  all permutations of `Fin n` has depth at least `⌈log₂(n!)⌉ ≥ n log₂ n - n / ln 2` (reusing
  `Cslib.Foundations.Data.Nat.Factorial.mul_log_sub_le_log_factorial`), complemented by a concrete
  optimal depth-3 sorting tree witness for `n = 3` and the `O(n ⌈log₂ n⌉)` upper bound from
  `Cslib.Algorithms.Lean.TimeM.mergeSort_time`.
- `bnrsTimeM_time_eq` and `bnrsTimeM_time_le_real`: exact pass count `R · n` and real bound
  `n (log_n k + 1)` for Base-$n$ Radix Sort.
- `bnrs_faster_than_comparison_iff`: exact equivalence
  `n log_n k < n log₂ n ↔ k < n ^ (log₂ n)` for real `n > 1`, `k > 0` (`main.tex:220-231`).
- `int64_max_crossover_le_iff` and `int64_max_crossover_lt_iff`: exact integer crossover
  `2 ^ 63 - 1 ≤ n ^ (log₂ n) ↔ 245 < n` (and strict `2 ^ 63 - 1 < n ^ (log₂ n) ↔ 245 < n`,
  `main.tex:233-263`), together with the unsigned 64-bit companion `uint64_max_crossover_le_iff`
  (`2 ^ 64 - 1 ≤ n ^ (log₂ n) ↔ 256 ≤ n`).
-/

public section

namespace Papers.arxiv_2509_19021

open Cslib
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

section ComparisonSortBounds

/-- A binary comparison decision tree on `n` elements (`Cslib.DecisionTree`) querying pairwise
comparisons `(i, j)` and outputting a permutation of `Fin n`. -/
abbrev ComparisonSortTree (n : ℕ) : Type :=
  DecisionTree (Fin n × Fin n) (Equiv.Perm (Fin n))

/-- The pairwise `≤`-oracle induced by a permutation `σ : Equiv.Perm (Fin n)`. -/
def permComparisonOracle {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun p => decide (σ p.1 ≤ σ p.2)

/-- A comparison decision tree sorts all permutations of `Fin n` if on every permutation input `σ`,
the output permutation `π` arranges `σ ∘ π` in non-decreasing order. -/
def SortsAllPerms {n : ℕ} (t : ComparisonSortTree n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j →
    σ (t.eval (permComparisonOracle σ) i) ≤ σ (t.eval (permComparisonOracle σ) j)

/-- Set of all leaf outputs appearing in a decision tree. -/
private def leafSet {ι β : Type*} [DecidableEq β] : DecisionTree ι β → Finset β
  | .leaf b => {b}
  | .node _ t₀ t₁ => leafSet t₀ ∪ leafSet t₁

private theorem eval_mem_leafSet {ι β : Type*} [DecidableEq β]
    (t : DecisionTree ι β) (x : ι → Bool) :
    t.eval x ∈ leafSet t := by
  induction t with
  | leaf b => simp [leafSet]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node, leafSet, Finset.mem_union]
    cases x i
    · exact Or.inl ih₀
    · exact Or.inr ih₁

private theorem card_leafSet_le_two_pow_depth {ι β : Type*} [DecidableEq β]
    (t : DecisionTree ι β) :
    (leafSet t).card ≤ 2 ^ t.depth := by
  induction t with
  | leaf b => simp [leafSet]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [leafSet, DecisionTree.depth_node]
    have h0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)
    have h1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _)
    calc (leafSet t₀ ∪ leafSet t₁).card
        ≤ (leafSet t₀).card + (leafSet t₁).card := Finset.card_union_le _ _
      _ ≤ 2 ^ t₀.depth + 2 ^ t₁.depth := Nat.add_le_add ih₀ ih₁
      _ ≤ 2 ^ max t₀.depth t₁.depth + 2 ^ max t₀.depth t₁.depth := Nat.add_le_add h0 h1
      _ = 2 ^ (max t₀.depth t₁.depth + 1) := by rw [pow_succ, mul_two]

private theorem perm_eq_one_of_monotone {n : ℕ} (π : Equiv.Perm (Fin n))
    (hmono : ∀ i j : Fin n, i ≤ j → π i ≤ π j) :
    π = 1 := by
  have hstrict : StrictMono π := fun i j hij =>
    lt_of_le_of_ne (hmono i j hij.le) fun heq => hij.ne (π.injective heq)
  have hinv : StrictMono π.symm := fun a b hab => by
    by_contra hle
    have hge : π.symm b ≤ π.symm a := not_lt.mp hle
    have : b ≤ a := by simpa using hmono (π.symm b) (π.symm a) hge
    exact not_lt_of_ge this hab
  ext i
  have h1 : i ≤ π i := hstrict.id_le i
  have h2 : π i ≤ i := by simpa using hinv.id_le (π i)
  exact congrArg Fin.val (le_antisymm h2 h1)

/-- If `t` sorts all permutations of `Fin n`, then on input `σ` it must output `σ⁻¹`. -/
theorem SortsAllPerms.eval_eq_inv {n : ℕ} {t : ComparisonSortTree n} (ht : SortsAllPerms t)
    (σ : Equiv.Perm (Fin n)) :
    t.eval (permComparisonOracle σ) = σ⁻¹ := by
  have hcomp : σ * t.eval (permComparisonOracle σ) = 1 := by
    apply perm_eq_one_of_monotone
    intro i j hij
    exact ht σ i j hij
  exact eq_inv_of_mul_eq_one_right hcomp

/-- Information-theoretic decision-tree lower bound (Section 1, `main.tex:98`; Section 3,
`main.tex:218`): any comparison sorting tree on `n` elements satisfies `n! ≤ 2 ^ depth`. -/
theorem comparisonSort_factorial_le_two_pow_depth {n : ℕ} {t : ComparisonSortTree n}
    (ht : SortsAllPerms t) :
    n.factorial ≤ 2 ^ t.depth := by
  classical
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))) ⊆ leafSet t := by
    intro π _
    have hev : t.eval (permComparisonOracle π⁻¹) = π := by
      simpa using ht.eval_eq_inv π⁻¹
    rw [← hev]
    exact eval_mem_leafSet t (permComparisonOracle π⁻¹)
  calc n.factorial
      = Fintype.card (Equiv.Perm (Fin n)) := by rw [Fintype.card_perm, Fintype.card_fin]
    _ = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := rfl
    _ ≤ (leafSet t).card := Finset.card_le_card hsub
    _ ≤ 2 ^ t.depth := card_leafSet_le_two_pow_depth t

/-- Ceiling-log₂ form of the comparison-sorting lower bound: `⌈log₂(n!)⌉ ≤ depth`. -/
theorem comparisonSort_clog_le_depth {n : ℕ} {t : ComparisonSortTree n} (ht : SortsAllPerms t) :
    Nat.clog 2 n.factorial ≤ t.depth :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (comparisonSort_factorial_le_two_pow_depth ht)

/-- Real `Ω(n log₂ n)` decision-tree lower bound for comparison-based sorting, derived via
`Cslib.Foundations.Data.Nat.Factorial.mul_log_sub_le_log_factorial`. -/
theorem comparisonSort_real_lower_bound {n : ℕ} {t : ComparisonSortTree n} (ht : SortsAllPerms t) :
    (n : ℝ) * Real.logb 2 n - (n : ℝ) / Real.log 2 ≤ (t.depth : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hpow_le : (n.factorial : ℝ) ≤ (2 : ℝ) ^ t.depth := by
    exact_mod_cast comparisonSort_factorial_le_two_pow_depth ht
  have hlog_le : Real.log (n.factorial : ℝ) ≤ (t.depth : ℝ) * Real.log 2 := by
    calc Real.log (n.factorial : ℝ)
        ≤ Real.log ((2 : ℝ) ^ t.depth) := Real.log_le_log hfac_pos hpow_le
      _ = (t.depth : ℝ) * Real.log 2 := Real.log_pow 2 t.depth
  have hstirl : (n : ℝ) * Real.log n - n ≤ (t.depth : ℝ) * Real.log 2 :=
    (Nat.mul_log_sub_le_log_factorial n).trans hlog_le
  have hdiv : ((n : ℝ) * Real.log n - n) / Real.log 2 ≤ (t.depth : ℝ) :=
    (div_le_iff₀ hlog2).mpr hstirl
  simpa only [sub_div, mul_div_assoc, Real.logb] using hdiv

/-- Concrete non-degenerate depth-3 optimal comparison decision tree sorting all `3! = 6`
permutations of `Fin 3`, witnessing joint non-vacuity of `SortsAllPerms`. -/
theorem exists_sortsAllPerms_three :
    ∃ t : ComparisonSortTree 3, SortsAllPerms t ∧ t.depth = 3 := by
  let p01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let p120 : Equiv.Perm (Fin 3) := p01 * p12
  let p201 : Equiv.Perm (Fin 3) := p12 * p01
  let t : ComparisonSortTree 3 :=
    .node (0, 1)
      (.node (0, 2)
        (.node (1, 2) (.leaf p02) (.leaf p120))
        (.leaf p01))
      (.node (1, 2)
        (.node (0, 2) (.leaf p201) (.leaf p12))
        (.leaf 1))
  refine ⟨t, ?_, rfl⟩
  intro σ i j hij
  revert σ i j hij
  decide

/-- Upper bound for `Cslib`'s verified comparison-based merge sort (`Cslib.Algorithms.Lean.TimeM`),
matching Section 3 item 1 (`O(n log₂ n)`, `main.tex:218`). -/
theorem mergeSort_time_le_two_mul_logb {α : Type} [LinearOrder α] (xs : List α)
    (hlen : 2 ≤ xs.length) :
    ((Cslib.Algorithms.Lean.TimeM.mergeSort xs).time : ℝ) ≤
      2 * (xs.length : ℝ) * Real.logb 2 xs.length := by
  have h1 : ((Cslib.Algorithms.Lean.TimeM.mergeSort xs).time : ℝ) ≤
      (xs.length : ℝ) * (Nat.clog 2 xs.length : ℝ) := by
    exact_mod_cast Cslib.Algorithms.Lean.TimeM.mergeSort_time xs
  have h2 : (Nat.clog 2 xs.length : ℝ) ≤ 2 * Real.logb 2 xs.length :=
    Nat.clog_le_two_mul_logb Nat.one_lt_two hlen
  calc ((Cslib.Algorithms.Lean.TimeM.mergeSort xs).time : ℝ)
      ≤ (xs.length : ℝ) * (Nat.clog 2 xs.length : ℝ) := h1
    _ ≤ (xs.length : ℝ) * (2 * Real.logb 2 xs.length) := by gcongr
    _ = 2 * (xs.length : ℝ) * Real.logb 2 xs.length := by ring

end ComparisonSortBounds

section BNRSComplexity

variable {α : Type*}

/-- Executing `r` rounds of `bnrsRounds` with positive base costs exactly `r * xs.length` element
passes. -/
theorem bnrsRounds_time_eq (key : α → ℕ) {base : ℕ} (hbase : 0 < base) (r : ℕ) (xs : List α) :
    (bnrsRounds key base r xs).time = r * xs.length := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [bnrsRounds_succ, time_bind, time_countingSortByDigitTimeM, ih,
      (bnrsRounds_perm key hbase r xs).length_eq]
    ring

/-- Exact element-pass cost of BNRS on any input of length `n ≥ 2`: `T_BNRS = R · n`
(Section 5, `main.tex:611`). -/
theorem bnrsTimeM_time_eq (key : α → ℕ) {xs : List α} (hlen : 2 ≤ xs.length) :
    (bnrsTimeM key xs).time = numRounds xs.length (listMax key xs) * xs.length := by
  rw [bnrsTimeM_of_two_le_length key hlen]
  exact bnrsRounds_time_eq key (by omega) _ xs

/-- The discrete round count `R = ⌊log_b k⌋ + 1` satisfies `R ≤ log_b k + 1` for `b ≥ 2`, `k ≥ 1`.
-/
theorem numRounds_le_real_logb_add_one {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    (numRounds b k : ℝ) ≤ Real.logb b k + 1 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpow : ((b : ℝ) ^ Nat.log b k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self b (by omega : k ≠ 0)
  have hlog : (Nat.log b k : ℝ) ≤ Real.logb b k := by
    have h := Real.logb_le_logb_of_le hb1 (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one hb1, mul_one] at h
  have hnr : numRounds b k = Nat.log b k + 1 := by
    have h1 := one_le_numRounds b k
    have h2 := numRounds_sub_one_eq_log b k
    omega
  rw [hnr, Nat.cast_add, Nat.cast_one]
  linarith

/-- Real complexity bound for BNRS: `T_BNRS ≤ n (log_n k + 1) = O(n log_n k)`
(Section 2, `main.tex:127-128`; Section 3 item 2, `main.tex:219`). -/
theorem bnrsTimeM_time_le_real (key : α → ℕ) {xs : List α} (hlen : 2 ≤ xs.length)
    (hk : 1 ≤ listMax key xs) :
    ((bnrsTimeM key xs).time : ℝ) ≤
      (xs.length : ℝ) * (Real.logb xs.length (listMax key xs) + 1) := by
  rw [bnrsTimeM_time_eq key hlen, Nat.cast_mul, mul_comm]
  have hr := numRounds_le_real_logb_add_one hlen hk
  gcongr

end BNRSComplexity

section CrossoverCondition

/-- Cancelling the positive factor `n` (`main.tex:220-221`):
`n · log_n k < n · log₂ n ↔ log_n k < log₂ n`. -/
theorem bnrs_complexity_lt_comparison_iff_logb {n k : ℝ} (hn : 0 < n) :
    n * Real.logb n k < n * Real.logb 2 n ↔ Real.logb n k < Real.logb 2 n :=
  mul_lt_mul_iff_right₀ hn

/-- Natural-logarithm step (`main.tex:222-224`): for `n > 1`,
`log_n k < log₂ n ↔ ln k < ln n · log₂ n`. -/
theorem logb_lt_logb_two_iff_log {n k : ℝ} (hn : 1 < n) :
    Real.logb n k < Real.logb 2 n ↔ Real.log k < Real.log n * Real.logb 2 n := by
  have hlogn : 0 < Real.log n := Real.log_pos hn
  rw [Real.logb, div_lt_iff₀ hlogn, mul_comm]

/-- Exponential crossover equivalence (`main.tex:225-231`): for `n > 1` and `k > 0`,
`log_n k < log₂ n ↔ k < n ^ (log₂ n)`. -/
theorem logb_lt_logb_two_iff_rpow {n k : ℝ} (hn : 1 < n) (hk : 0 < k) :
    Real.logb n k < Real.logb 2 n ↔ k < n ^ Real.logb 2 n := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  rw [logb_lt_logb_two_iff_log hn, ← Real.exp_lt_exp, Real.exp_log hk,
    Real.rpow_def_of_pos hn0]

/-- Section 3 item 3 main theorem (`main.tex:220-231`): for `n > 1` and `k > 0`,
`n · log_n k < n · log₂ n ↔ k < n ^ (log₂ n)`. -/
theorem bnrs_faster_than_comparison_iff {n k : ℝ} (hn : 1 < n) (hk : 0 < k) :
    n * Real.logb n k < n * Real.logb 2 n ↔ k < n ^ Real.logb 2 n :=
  (bnrs_complexity_lt_comparison_iff_logb (zero_lt_one.trans hn)).trans
    (logb_lt_logb_two_iff_rpow hn hk)

/-- Non-strict form of the Section 3 crossover inequality (`main.tex:244`):
for `n > 1` and `k > 0`, `n · log_n k ≤ n · log₂ n ↔ k ≤ n ^ (log₂ n)`. -/
theorem bnrs_le_comparison_iff {n k : ℝ} (hn : 1 < n) (hk : 0 < k) :
    n * Real.logb n k ≤ n * Real.logb 2 n ↔ k ≤ n ^ Real.logb 2 n := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hlogn : 0 < Real.log n := Real.log_pos hn
  rw [mul_le_mul_iff_right₀ hn0, Real.logb, div_le_iff₀ hlogn, mul_comm,
    ← Real.exp_le_exp, Real.exp_log hk, Real.rpow_def_of_pos hn0]

/-- Base-2 logarithm of the crossover function: `log₂ (x ^ log₂ x) = (log₂ x) ^ 2` for `x > 0`. -/
private theorem logb_two_rpow_logb_two {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (x ^ Real.logb 2 x) = (Real.logb 2 x) ^ 2 := by
  rw [Real.logb_rpow_eq_mul_logb_of_pos hx, sq]

/-- The crossover curve `x ↦ x ^ (log₂ x)` is strictly increasing on `[1, ∞)`. -/
private theorem rpow_logb_two_strictMono {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    x ^ Real.logb 2 x < y ^ Real.logb 2 y := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans hxy
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hlogx : 0 ≤ Real.logb 2 x := Real.logb_nonneg h12 hx
  have hloglt : Real.logb 2 x < Real.logb 2 y := Real.logb_lt_logb h12 hx0 hxy
  have hsq : (Real.logb 2 x) ^ 2 < (Real.logb 2 y) ^ 2 := by nlinarith
  have hlog_rpow : Real.logb 2 (x ^ Real.logb 2 x) < Real.logb 2 (y ^ Real.logb 2 y) := by
    rw [logb_two_rpow_logb_two hx0, logb_two_rpow_logb_two hy0]
    exact hsq
  by_contra hnot
  have hle : y ^ Real.logb 2 y ≤ x ^ Real.logb 2 x := not_lt.mp hnot
  exact not_lt_of_ge
    (Real.logb_le_logb_of_le h12 (Real.rpow_pos_of_pos hy0 _) hle) hlog_rpow

/-- Lower bound on `log₂ (2 ^ m - 1)` via Bernoulli's inequality: for `1 ≤ c` and `c * 2 < 2 ^ m`,
`m - 1 / c < log₂ (2 ^ m - 1)`. -/
private theorem logb_two_two_pow_sub_one_gt {m c : ℕ} (hc : 1 ≤ c) (hsmall : c * 2 < 2 ^ m) :
    (m : ℝ) - 1 / (c : ℝ) < Real.logb 2 ((2 : ℝ) ^ m - 1) := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsmall' : (c : ℝ) * 2 < (2 : ℝ) ^ m := by exact_mod_cast hsmall
  have h2m_gt1 : (1 : ℝ) < (2 : ℝ) ^ m := by linarith
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by linarith
  have hneg : -2 ≤ -(1 / (2 : ℝ) ^ m) := by
    have : 1 / (2 : ℝ) ^ m ≤ 1 := (div_le_one h2m_pos).mpr h2m_gt1.le
    linarith
  have hbern : 1 + (c : ℝ) * (-(1 / (2 : ℝ) ^ m)) ≤ (1 + -(1 / (2 : ℝ) ^ m)) ^ c :=
    one_add_mul_le_pow hneg c
  have hhalf : (1 : ℝ) / 2 < 1 + (c : ℝ) * (-(1 / (2 : ℝ) ^ m)) := by
    have hdiv : (c : ℝ) / (2 : ℝ) ^ m < 1 / 2 := by
      rw [div_lt_div_iff₀ h2m_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith [show (c : ℝ) * (-(1 / (2 : ℝ) ^ m)) = -((c : ℝ) / (2 : ℝ) ^ m) by ring]
  have hratio : 1 + -(1 / (2 : ℝ) ^ m) = ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m := by
    field_simp [h2m_pos.ne']
    ring
  have hpow_gt : (1 : ℝ) / 2 < (((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m) ^ c := by
    rw [← hratio]
    exact hhalf.trans_le hbern
  have hpow_mul : (2 : ℝ) ^ (m * c) / 2 < ((2 : ℝ) ^ m - 1) ^ c := by
    rw [div_pow, lt_div_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m) ^ c)] at hpow_gt
    rw [← pow_mul] at hpow_gt
    linarith
  have hlog_lt : Real.logb 2 ((2 : ℝ) ^ (m * c) / 2) < Real.logb 2 (((2 : ℝ) ^ m - 1) ^ c) :=
    Real.logb_lt_logb h12 (by positivity) hpow_mul
  rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow, Real.logb_self_eq_one h12,
    mul_one, Real.logb_pow] at hlog_lt
  have hcast : ((m * c : ℕ) : ℝ) = (m : ℝ) * (c : ℝ) := by push_cast; ring
  rw [hcast] at hlog_lt
  have hdiv_lt : ((m : ℝ) * (c : ℝ) - 1) / (c : ℝ) < Real.logb 2 ((2 : ℝ) ^ m - 1) :=
    (div_lt_iff₀ hc_pos).mpr (by linarith)
  have hsimp : ((m : ℝ) * (c : ℝ) - 1) / (c : ℝ) = (m : ℝ) - 1 / (c : ℝ) := by
    field_simp [hc_pos.ne']
  rwa [hsimp] at hdiv_lt

/-- At `n = 245`, the crossover curve stays strictly below the 64-bit signed integer maximum
`2 ^ 63 - 1`. -/
private theorem int64_max_crossover_245_lt :
    (245 : ℝ) ^ Real.logb 2 245 < (2 : ℝ) ^ 63 - 1 := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have h245_pow : ((245 : ℝ) ^ 79) < ((2 : ℝ) ^ 209) ^ 3 := by norm_num
  have hlog245 : Real.logb 2 245 < 627 / 79 := by
    have hlog_lt : Real.logb 2 ((245 : ℝ) ^ 79) < Real.logb 2 (((2 : ℝ) ^ 209) ^ 3) :=
      Real.logb_lt_logb h12 (by positivity) h245_pow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h12] at hlog_lt
    norm_num at hlog_lt
    linarith
  have hlog245_nonneg : 0 ≤ Real.logb 2 245 := Real.logb_nonneg h12 (by norm_num)
  have hsq_lt : (Real.logb 2 245) ^ 2 < (627 / 79 : ℝ) ^ 2 := by nlinarith
  have hbern : (63 : ℝ) - 1 / 128 < Real.logb 2 ((2 : ℝ) ^ 63 - 1) := by
    have hsmall : 128 * 2 < 2 ^ 63 := by norm_num
    simpa using logb_two_two_pow_sub_one_gt (m := 63) (c := 128) (by norm_num) hsmall
  have hnum : (627 / 79 : ℝ) ^ 2 < 63 - 1 / 128 := by norm_num
  have hlog_lt : Real.logb 2 ((245 : ℝ) ^ Real.logb 2 245) < Real.logb 2 ((2 : ℝ) ^ 63 - 1) := by
    rw [logb_two_rpow_logb_two (by norm_num)]
    exact (hsq_lt.trans hnum).trans hbern
  by_contra hnot
  have hle : (2 : ℝ) ^ 63 - 1 ≤ (245 : ℝ) ^ Real.logb 2 245 := not_lt.mp hnot
  exact not_lt_of_ge (Real.logb_le_logb_of_le h12 (by norm_num) hle) hlog_lt

/-- At `n = 246`, the crossover curve strictly exceeds `2 ^ 63` (and hence `2 ^ 63 - 1`). -/
private theorem int64_max_crossover_lt_246 :
    (2 : ℝ) ^ 63 - 1 < (246 : ℝ) ^ Real.logb 2 246 := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have h246_pow : (2 : ℝ) ^ 127 < (246 : ℝ) ^ 16 := by norm_num
  have hlog246 : (127 / 16 : ℝ) < Real.logb 2 246 := by
    have hlog_lt : Real.logb 2 ((2 : ℝ) ^ 127) < Real.logb 2 ((246 : ℝ) ^ 16) :=
      Real.logb_lt_logb h12 (by positivity) h246_pow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h12] at hlog_lt
    norm_num at hlog_lt
    linarith
  have hsq_gt : (63 : ℝ) < (Real.logb 2 246) ^ 2 := by nlinarith
  have hlog63 : Real.logb 2 ((2 : ℝ) ^ 63 - 1) < 63 := by
    have hlt : Real.logb 2 ((2 : ℝ) ^ 63 - 1) < Real.logb 2 ((2 : ℝ) ^ 63) :=
      Real.logb_lt_logb h12 (by norm_num) (by norm_num)
    simpa [Real.logb_pow, Real.logb_self_eq_one h12] using hlt
  have hlog_lt : Real.logb 2 ((2 : ℝ) ^ 63 - 1) < Real.logb 2 ((246 : ℝ) ^ Real.logb 2 246) := by
    rw [logb_two_rpow_logb_two (by norm_num)]
    linarith
  by_contra hnot
  have hle : (246 : ℝ) ^ Real.logb 2 246 ≤ (2 : ℝ) ^ 63 - 1 := not_lt.mp hnot
  exact not_lt_of_ge
    (Real.logb_le_logb_of_le h12 (Real.rpow_pos_of_pos (by norm_num) _) hle) hlog_lt

/-- Exact 64-bit signed integer crossover theorem (Section 3 item 4, `main.tex:244-262`):
for every natural number `n ≥ 1`, `2 ^ 63 - 1 ≤ n ^ (log₂ n) ↔ 245 < n`. -/
theorem int64_max_crossover_le_iff {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ 63 - 1 ≤ (n : ℝ) ^ Real.logb 2 n ↔ 245 < n := by
  constructor
  · intro hle
    by_contra hnot
    have hn245 : n ≤ 245 := not_lt.mp hnot
    have hmono : (n : ℝ) ^ Real.logb 2 n ≤ (245 : ℝ) ^ Real.logb 2 245 := by
      rcases hn245.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (rpow_logb_two_strictMono (by exact_mod_cast hn) (by exact_mod_cast hlt)).le
    linarith [int64_max_crossover_245_lt]
  · intro hgt
    have hn246 : 246 ≤ n := hgt
    have hmono : (246 : ℝ) ^ Real.logb 2 246 ≤ (n : ℝ) ^ Real.logb 2 n := by
      rcases hn246.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (rpow_logb_two_strictMono (by norm_num) (by exact_mod_cast hlt)).le
    linarith [int64_max_crossover_lt_246]

/-- Strict form of the 64-bit signed integer crossover theorem (`main.tex:244-262`):
for every natural number `n ≥ 1`, `2 ^ 63 - 1 < n ^ (log₂ n) ↔ 245 < n`. -/
theorem int64_max_crossover_lt_iff {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ 63 - 1 < (n : ℝ) ^ Real.logb 2 n ↔ 245 < n := by
  constructor
  · intro hlt
    exact (int64_max_crossover_le_iff hn).mp hlt.le
  · intro hgt
    have hn246 : 246 ≤ n := hgt
    have hmono : (246 : ℝ) ^ Real.logb 2 246 ≤ (n : ℝ) ^ Real.logb 2 n := by
      rcases hn246.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (rpow_logb_two_strictMono (by norm_num) (by exact_mod_cast hlt)).le
    exact int64_max_crossover_lt_246.trans_le hmono

/-- Companion threshold for the unsigned 64-bit integer maximum `2 ^ 64 - 1` (clarifying
`main.tex:242-245`, where the text refers to unsigned 64-bit integers while computing with
`2 ^ 63 - 1`): for `n ≥ 1`, `2 ^ 64 - 1 ≤ n ^ (log₂ n) ↔ 256 ≤ n`. -/
theorem uint64_max_crossover_le_iff {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ 64 - 1 ≤ (n : ℝ) ^ Real.logb 2 n ↔ 256 ≤ n := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have h255_lt : (255 : ℝ) ^ Real.logb 2 255 < (2 : ℝ) ^ 64 - 1 := by
    have hlog_ratio : Real.log ((255 : ℝ) / 256) ≤ (255 : ℝ) / 256 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hlog_div : Real.log ((255 : ℝ) / 256) = Real.log 255 - Real.log 256 :=
      Real.log_div (by norm_num) (by norm_num)
    have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      have : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos h12
    have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hlogb255 : Real.logb 2 255 ≤ 8 - 1 / 256 := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      nlinarith
    have hlogb255_nonneg : 0 ≤ Real.logb 2 255 := Real.logb_nonneg h12 (by norm_num)
    have hsq_le : (Real.logb 2 255) ^ 2 ≤ (8 - 1 / 256 : ℝ) ^ 2 := by nlinarith
    have hbern : (64 : ℝ) - 1 / 32 < Real.logb 2 ((2 : ℝ) ^ 64 - 1) := by
      have hsmall : 32 * 2 < 2 ^ 64 := by norm_num
      simpa using logb_two_two_pow_sub_one_gt (m := 64) (c := 32) (by norm_num) hsmall
    have hnum : (8 - 1 / 256 : ℝ) ^ 2 < 64 - 1 / 32 := by norm_num
    have hlog_lt : Real.logb 2 ((255 : ℝ) ^ Real.logb 2 255) < Real.logb 2 ((2 : ℝ) ^ 64 - 1) := by
      rw [logb_two_rpow_logb_two (by norm_num)]
      exact (hsq_le.trans_lt hnum).trans hbern
    by_contra hnot
    exact not_lt_of_ge (Real.logb_le_logb_of_le h12 (by norm_num) (not_lt.mp hnot)) hlog_lt
  have h256_gt : (2 : ℝ) ^ 64 - 1 < (256 : ℝ) ^ Real.logb 2 256 := by
    have hlog256 : Real.logb 2 (256 : ℝ) = 8 := by
      have : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one h12]
      norm_num
    rw [hlog256]
    norm_num
  constructor
  · intro hle
    by_contra hnot
    have hn255 : n ≤ 255 := by omega
    have hmono : (n : ℝ) ^ Real.logb 2 n ≤ (255 : ℝ) ^ Real.logb 2 255 := by
      rcases hn255.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (rpow_logb_two_strictMono (by exact_mod_cast hn) (by exact_mod_cast hlt)).le
    linarith
  · intro hge
    have hmono : (256 : ℝ) ^ Real.logb 2 256 ≤ (n : ℝ) ^ Real.logb 2 n := by
      rcases hge.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (rpow_logb_two_strictMono (by norm_num) (by exact_mod_cast hlt)).le
    linarith

end CrossoverCondition

end Papers.arxiv_2509_19021
