module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Log-Concavity and Log-Convexity of Restricted Infinite Products",
   arXiv:2509.11246, https://arxiv.org/abs/2509.11246v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11246.Basic
public import Papers.arxiv_2509_11246.Lemmata

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-!
# Quotient Classification ($Q_E(n)$) and Monotonicity of $M_E(n)$

Exact evaluations of the leading-product quotient $Q_E(n)$ across the six exceptional-set regimes
in Section 4 of the paper, together with the strict monotonicity theorems for $M_E$ and the
Section 4.5 counterexample (`maxSupportProduct_eq_pred_of_mem_two_four_five`), in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2509_11246.quotientQ_of_one_two_three_notMem` ($1, 2, 3 \notin E$, $n \ge 3$);
- `Papers.arxiv_2509_11246.quotientQ_four_of_one_two_five_notMem_three_mem` ($n = 4$) and
  `Papers.arxiv_2509_11246.quotientQ_of_one_two_five_notMem_three_mem` ($1, 2, 5 \notin E$,
  $3 \in E$, $n \ge 5$);
- `Papers.arxiv_2509_11246.quotientQ_of_three_five_mem` ($1, 2 \notin E$, $3, 5 \in E$,
  $n \ge 1$);
- `Papers.arxiv_2509_11246.quotientQ_three_of_one_three_five_notMem` ($n = 3$) and
  `Papers.arxiv_2509_11246.quotientQ_of_one_three_five_notMem` ($1, 3, 5 \notin E$,
  $2, 4 \in E$, $n \ge 4$);
- `Papers.arxiv_2509_11246.quotientQ_of_mem_two_four_five` ($1, 3 \notin E$, $2, 4, 5 \in E$,
  $n \ge 1$);
- `Papers.arxiv_2509_11246.quotientQ_of_succ_notMem` ($r \ge 3$, $1, r, r + 1 \notin E$,
  $2, \ldots, r - 1 \in E$, $n \ge r (r - 1) (3 r - 1) / 2 + 1$);
- `Papers.arxiv_2509_11246.maxSupportProduct_pred_lt_of_one_two_three`,
  `Papers.arxiv_2509_11246.maxSupportProduct_pred_lt_of_succ_notMem`, and
  `Papers.arxiv_2509_11246.maxSupportProduct_eq_pred_of_mem_two_four_five`.

## Source correspondence

Source file: `GHN14092025.tex`:
- Section 4, Subsections 4.1--4.6 (lines 908--1079): exact `quotientQ` formulas and boundary
  cases (`n = 4` in Section 4.2, `n = 3` in Section 4.4).
- Section 5, Remark (lines 1094--1101): strict monotonicity of $M_E$ and the Section 4.5
  counterexample.

## Formalization Notes

See `README.md#formalization-notes` (Section 4.2 at $n = 4$ gives $Q_E(4) = 8/5$ rather than
$2^5/5^2$, and Section 4.4 at $n = 3$ gives $Q_E(3) = 3$ rather than $3^2/5$; the main theorems
in Section 2 avoid these boundary values via $n \ge 5$ and $n \ge 4$).
-/

@[expose] public section

open Filter
open scoped Asymptotics BigOperators Finset Nat Topology

namespace Papers.arxiv_2509_11246

/-! ### 1. Arithmetic and combinatorial helpers -/

private lemma succ_rpow_lt_rpow_succ {r : ℕ} (hr : 3 ≤ r) :
    (r + 1 : ℕ) ^ r < r ^ (r + 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hexp1 : 1 + (1 : ℝ) / (r : ℝ) < Real.exp (1 / (r : ℝ)) := by
    rw [add_comm]; exact Real.add_one_lt_exp (by positivity)
  have hpow : (1 + (1 : ℝ) / (r : ℝ)) ^ r < (Real.exp (1 / (r : ℝ))) ^ r :=
    pow_lt_pow_left₀ hexp1 (by positivity) (by omega)
  have hexp2 : (Real.exp (1 / (r : ℝ))) ^ r = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hr_pos.ne']
  have hlt_r : (1 + (1 : ℝ) / (r : ℝ)) ^ r < (r : ℝ) := by
    have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [Real.exp_one_lt_d9]
  have hcast : ((r + 1 : ℕ) : ℝ) = (1 + (1 : ℝ) / (r : ℝ)) * (r : ℝ) := by
    push_cast; field_simp [hr_pos.ne']
  have hreal : ((r + 1 : ℕ) : ℝ) ^ r < (r : ℝ) ^ (r + 1) := by
    rw [hcast, mul_pow, pow_succ']
    exact mul_lt_mul_of_pos_right hlt_r (by positivity)
  exact_mod_cast hreal

private lemma succ_pow_pred_lt_pow_self {r : ℕ} (hr : 3 ≤ r) :
    (r + 1 : ℕ) ^ (r - 1) < r ^ r := by
  have h := succ_rpow_lt_rpow_succ hr
  have hmul : (r + 1) * (r + 1) ^ (r - 1) < (r + 1) * r ^ r := by
    calc (r + 1) * (r + 1) ^ (r - 1) = (r + 1) ^ ((r - 1) + 1) := (pow_succ' _ _).symm
      _ = (r + 1) ^ r := by rw [Nat.sub_add_cancel (by omega)]
      _ < r ^ (r + 1) := h
      _ = r * r ^ r := pow_succ' _ _
      _ < (r + 1) * r ^ r := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  exact Nat.lt_of_mul_lt_mul_left hmul

lemma real_succ_pow_lt_pow_succ {r : ℕ} (hr : 3 ≤ r) :
    ((r : ℝ) + 1) ^ r < (r : ℝ) ^ (r + 1) := by
  have h : ((r + 1 : ℕ) : ℝ) ^ r < (r : ℝ) ^ (r + 1) := by
    exact_mod_cast succ_rpow_lt_rpow_succ hr
  push_cast at h
  exact h

private lemma maxSupportProduct_two_of_two_mem {E : Set ℕ} (h1 : 1 ∉ E) (h2 : 2 ∈ E) :
    maxSupportProduct E 2 = 1 := by
  refine le_antisymm ?_ (one_le_maxSupportProduct h1 2)
  refine Finset.sup_le fun K hK ↦ ?_
  have hpos : K ∈ Combinatorics.posCompositions 2 := by
    rcases mem_supportCompositions_iff.mp hK with ⟨hsum, hS⟩
    exact Combinatorics.mem_posCompositions_iff.mpr ⟨fun m hm ↦ (hS m hm).1, hsum⟩
  rw [Combinatorics.posCompositions_two] at hpos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpos
  rcases hpos with rfl | rfl
  · exact absurd ((mem_supportCompositions_iff.mp hK).2 2 List.mem_cons_self).2 (not_not.mpr h2)
  · decide

lemma succ_notMem_threshold_even {r : ℕ} :
    2 ∣ r * (r - 1) * (3 * r - 1) := by
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (t + t - 1) * (3 * (t + t) - 1), by ring⟩
  · exact ⟨(2 * t + 1) * t * (3 * (2 * t + 1) - 1), by
      rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring⟩

lemma succ_notMem_threshold_ge_sq {r : ℕ} (hr : 3 ≤ r) :
    r * r ≤ r * (r - 1) * (3 * r - 1) / 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show t + 3 - 1 = t + 2 by omega, show 3 * (t + 3) - 1 = 3 * t + 8 by omega]
  have h : 2 * ((t + 3) * (t + 3)) ≤ (t + 3) * (t + 2) * (3 * t + 8) := by nlinarith
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)

private lemma succ_notMem_mod_zero_pred {r q : ℕ} (hr : 3 ≤ r) (hq : 1 ≤ q) :
    (r * q - 1) % r = r - 1 ∧
      ∀ qp, r * q - 1 = r * qp + (r - 1) → qp = q - 1 := by
  have h : r * q - 1 = r * (q - 1) + (r - 1) := by
    have hmul : r * q = r * (q - 1) + r := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, mul_add, mul_one]
    omega
  refine ⟨by rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)], fun qp hqp ↦ ?_⟩
  exact Nat.eq_of_mul_eq_mul_left (by omega) (by omega : r * qp = r * (q - 1))

private lemma div_add_mod_eq_unique {r qc qp j : ℕ} (hr : 0 < r)
    (h : r * qc + j = r * qp + j) : qp = qc :=
  (Nat.eq_of_mul_eq_mul_left hr (by omega : r * qc = r * qp)).symm

/-! ### 2. Section 4: Exact `quotientQ` evaluations -/

/-! #### §4.1: `1, 2, 3 ∉ E` -/

/-- Exact value of $Q_E(n)$ when $1, 2, 3 \notin E$ and $n \ge 3$ with $n \equiv 0 \pmod 3$:
$Q_E(n) = 9 / 8$. -/
theorem quotientQ_of_one_two_three_mod_zero {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) :
    quotientQ E n = 9 / 8 := by
  have hm1 : (n - 1) % 3 = 2 := by omega
  have hp1 : (n + 1) % 3 = 1 := by omega
  have hM_cur := maxSupportProduct_of_one_two_three_mod_zero h1 h2 h3 hmod
  have hM_prev := maxSupportProduct_of_one_two_three_mod_two h1 h2 h3 (by omega) hm1
  have hM_next := maxSupportProduct_of_one_two_three_mod_one h1 h2 h3 (by omega) hp1
  set k := (n - 3) / 3
  have hk0 : n / 3 = k + 1 := by omega
  have hk1 : (n - 1 - 2) / 3 = k := by omega
  have hk2 : (n + 1 - 4) / 3 = k := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk1, hk2, pow_succ']
  push_cast
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Exact value of $Q_E(n)$ when $1, 2, 3 \notin E$ and $n \ge 3$ with $n \equiv 1 \pmod 3$:
$Q_E(n) = 8 / 9$. -/
theorem quotientQ_of_one_two_three_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 1) :
    quotientQ E n = 8 / 9 := by
  have hm1 : (n - 1) % 3 = 0 := by omega
  have hp1 : (n + 1) % 3 = 2 := by omega
  have hM_cur := maxSupportProduct_of_one_two_three_mod_one h1 h2 h3 (by omega) hmod
  have hM_prev := maxSupportProduct_of_one_two_three_mod_zero h1 h2 h3 hm1
  have hM_next := maxSupportProduct_of_one_two_three_mod_two h1 h2 h3 (by omega) hp1
  set k := (n - 4) / 3
  have hk1 : (n - 1) / 3 = k + 1 := by omega
  have hk2 : (n + 1 - 2) / 3 = k + 1 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk1, hk2, pow_succ']
  push_cast
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Exact value of $Q_E(n)$ when $1, 2, 3 \notin E$ and $n \ge 3$ with $n \equiv 2 \pmod 3$:
$Q_E(n) = 1$. -/
theorem quotientQ_of_one_two_three_mod_two {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) :
    quotientQ E n = 1 := by
  have hm1 : (n - 1) % 3 = 1 := by omega
  have hp1 : (n + 1) % 3 = 0 := by omega
  have hM_cur := maxSupportProduct_of_one_two_three_mod_two h1 h2 h3 (by omega) hmod
  have hM_prev := maxSupportProduct_of_one_two_three_mod_one h1 h2 h3 (by omega) hm1
  have hM_next := maxSupportProduct_of_one_two_three_mod_zero h1 h2 h3 hp1
  set k := (n - 5) / 3
  have hk0 : (n - 2) / 3 = k + 1 := by omega
  have hk1 : (n - 1 - 4) / 3 = k := by omega
  have hk2 : (n + 1) / 3 = k + 2 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk1, hk2, pow_succ', pow_succ']
  push_cast
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Combined piecewise evaluation of $Q_E(n)$ for $1, 2, 3 \notin E$ and $n \ge 3$. -/
theorem quotientQ_of_one_two_three_notMem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hn : 3 ≤ n) :
    quotientQ E n =
      if n % 3 = 0 then 9 / 8 else if n % 3 = 1 then 8 / 9 else 1 := by
  have hlt3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hmod : n % 3
  · rw [ite_eq_left rfl]; exact quotientQ_of_one_two_three_mod_zero h1 h2 h3 hn hmod
  · rw [ite_eq_right (by omega), ite_eq_left rfl]
    exact quotientQ_of_one_two_three_mod_one h1 h2 h3 hn hmod
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact quotientQ_of_one_two_three_mod_two h1 h2 h3 hn hmod

/-! #### §4.2: `1, 2, 5 ∉ E` and `3 ∈ E` -/

/-- Exact boundary value at $n = 4$ when $1, 2, 5 \notin E$ and $3 \in E$: since $M_E(3) = 2$,
$M_E(4) = 4$, and $M_E(5) = 5$, we have $Q_E(4) = 8 / 5 > 1$ (rather than $32 / 25$). -/
theorem quotientQ_four_of_one_two_five_notMem_three_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) :
    quotientQ E 4 = 8 / 5 := by
  have hM3 : maxSupportProduct E 3 = 2 := maxSupportProduct_three_of_three_mem h1 h2 h3
  have hM4 : maxSupportProduct E 4 = 4 := by
    simpa using maxSupportProduct_of_one_two_five_notMem_three_mem_even h1 h2 h5 h3 (n := 4) rfl
  have hM5 : maxSupportProduct E 5 = 5 := by
    simpa using maxSupportProduct_of_one_two_five_notMem_three_mem_odd h1 h2 h5 h3
      (n := 5) (by decide) rfl
  rw [quotientQ_def, show (4 : ℕ) - 1 = 3 by rfl, show (4 : ℕ) + 1 = 5 by rfl, hM3, hM4, hM5]
  norm_num

/-- Exact value of $Q_E(n)$ when $1, 2, 5 \notin E$, $3 \in E$, and even $n \ge 5$ (i.e. $n \ge 6$):
$Q_E(n) = 32 / 25$. -/
theorem quotientQ_of_one_two_five_notMem_three_mem_even {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E)
    {n : ℕ} (hn : 5 ≤ n) (hmod : n % 2 = 0) :
    quotientQ E n = 32 / 25 := by
  have hm1 : (n - 1) % 2 = 1 := by omega
  have hp1 : (n + 1) % 2 = 1 := by omega
  have hM_cur := maxSupportProduct_of_one_two_five_notMem_three_mem_even h1 h2 h5 h3 hmod
  have hM_prev := maxSupportProduct_of_one_two_five_notMem_three_mem_odd h1 h2 h5 h3 (by omega) hm1
  have hM_next := maxSupportProduct_of_one_two_five_notMem_three_mem_odd h1 h2 h5 h3 (by omega) hp1
  set k := (n - 6) / 2
  have hk0 : n / 2 = k + 3 := by omega
  have hk1 : (n - 1 - 5) / 2 = k := by omega
  have hk2 : (n + 1 - 5) / 2 = k + 1 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk1, hk2, pow_add, pow_succ']
  push_cast
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Exact value of $Q_E(n)$ when $1, 2, 5 \notin E$, $3 \in E$, and odd $n \ge 5$:
$Q_E(n) = 25 / 32$. -/
theorem quotientQ_of_one_two_five_notMem_three_mem_odd {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E)
    {n : ℕ} (hn : 5 ≤ n) (hmod : n % 2 = 1) :
    quotientQ E n = 25 / 32 := by
  have hm1 : (n - 1) % 2 = 0 := by omega
  have hp1 : (n + 1) % 2 = 0 := by omega
  have hM_cur := maxSupportProduct_of_one_two_five_notMem_three_mem_odd h1 h2 h5 h3 (by omega) hmod
  have hM_prev := maxSupportProduct_of_one_two_five_notMem_three_mem_even h1 h2 h5 h3 hm1
  have hM_next := maxSupportProduct_of_one_two_five_notMem_three_mem_even h1 h2 h5 h3 hp1
  set k := (n - 5) / 2
  have hk1 : (n - 1) / 2 = k + 2 := by omega
  have hk2 : (n + 1) / 2 = k + 3 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk1, hk2, pow_add, pow_add]
  push_cast
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Combined piecewise evaluation of $Q_E(n)$ for $1, 2, 5 \notin E$, $3 \in E$, and $n \ge 5$. -/
theorem quotientQ_of_one_two_five_notMem_three_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hn : 5 ≤ n) :
    quotientQ E n = if n % 2 = 0 then 32 / 25 else 25 / 32 := by
  by_cases hmod : n % 2 = 0
  · rw [ite_eq_left hmod]
    exact quotientQ_of_one_two_five_notMem_three_mem_even h1 h2 h5 h3 hn hmod
  · rw [ite_eq_right hmod]
    exact quotientQ_of_one_two_five_notMem_three_mem_odd h1 h2 h5 h3 hn (by omega)

/-! #### §4.3: `1, 2 ∉ E` and `3, 5 ∈ E` -/

/-- Exact value of $Q_E(n)$ when $1, 2 \notin E$, $3, 5 \in E$, and even $n \ge 1$:
$Q_E(n) = 2$. -/
theorem quotientQ_of_three_five_mem_even {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} (hn : 1 ≤ n) (hmod : n % 2 = 0) :
    quotientQ E n = 2 := by
  have hM_cur := maxSupportProduct_eq_two_pow_of_three_five_mem h1 h2 h3 h5 n
  have hM_prev := maxSupportProduct_eq_two_pow_of_three_five_mem h1 h2 h3 h5 (n - 1)
  have hM_next := maxSupportProduct_eq_two_pow_of_three_five_mem h1 h2 h3 h5 (n + 1)
  set k := n / 2 - 1
  have hk0 : n / 2 = k + 1 := by omega
  have hk1 : (n - 1) / 2 = k := by omega
  have hk2 : (n + 1) / 2 = k + 1 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk1, hk2, pow_succ']
  push_cast
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Exact value of $Q_E(n)$ when $1, 2 \notin E$, $3, 5 \in E$, and odd $n \ge 1$:
$Q_E(n) = 1 / 2$. -/
theorem quotientQ_of_three_five_mem_odd {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} (hmod : n % 2 = 1) :
    quotientQ E n = 1 / 2 := by
  have hM_cur := maxSupportProduct_eq_two_pow_of_three_five_mem h1 h2 h3 h5 n
  have hM_prev := maxSupportProduct_eq_two_pow_of_three_five_mem h1 h2 h3 h5 (n - 1)
  have hM_next := maxSupportProduct_eq_two_pow_of_three_five_mem h1 h2 h3 h5 (n + 1)
  set k := (n - 1) / 2
  have hk0 : n / 2 = k := by omega
  have hk2 : (n + 1) / 2 = k + 1 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk2, pow_succ']
  push_cast
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Combined piecewise evaluation of $Q_E(n)$ for $1, 2 \notin E$, $3, 5 \in E$, and $n \ge 1$. -/
theorem quotientQ_of_three_five_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) (h5 : 5 ∈ E) {n : ℕ} (hn : 1 ≤ n) :
    quotientQ E n = if n % 2 = 0 then 2 else 1 / 2 := by
  by_cases hmod : n % 2 = 0
  · rw [ite_eq_left hmod]; exact quotientQ_of_three_five_mem_even h1 h2 h3 h5 hn hmod
  · rw [ite_eq_right hmod]; exact quotientQ_of_three_five_mem_odd h1 h2 h3 h5 (by omega)

/-! #### §4.4: `1, 3, 5 ∉ E` and `2, 4 ∈ E` -/

/-- Exact boundary value at $n = 3$ when $1, 3, 5 \notin E$ and $2, 4 \in E$: since $M_E(2) = 1$,
$M_E(3) = 3$, and $M_E(4) = 3$, we have $Q_E(3) = 3 > 1$ (rather than $9 / 5$). -/
theorem quotientQ_three_of_one_three_five_notMem {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) :
    quotientQ E 3 = 3 := by
  have hM2 : maxSupportProduct E 2 = 1 := maxSupportProduct_two_of_two_mem h1 h2
  have hM3 : maxSupportProduct E 3 = 3 := by
    simpa using maxSupportProduct_of_one_three_five_mod_three_zero h1 h3 h5 h2 h4 (n := 3) rfl
  have hM4 : maxSupportProduct E 4 = 3 := by
    simpa using maxSupportProduct_of_one_three_five_mod_three_one h1 h3 h5 h2 h4 (n := 4) rfl
  rw [quotientQ_def, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) + 1 = 4 by rfl, hM2, hM3, hM4]
  norm_num

/-- Exact value of $Q_E(n)$ when $1, 3, 5 \notin E$, $2, 4 \in E$, and $n \ge 4$ with
$n \equiv 0 \pmod 3$ (so $n \ge 6$): $Q_E(n) = 9 / 5$. -/
theorem quotientQ_of_one_three_five_mod_zero {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 0) :
    quotientQ E n = 9 / 5 := by
  have hm1 : (n - 1) % 3 = 2 := by omega
  have hp1 : (n + 1) % 3 = 1 := by omega
  have hM_cur := maxSupportProduct_of_one_three_five_mod_three_zero h1 h3 h5 h2 h4 hmod
  have hM_prev := maxSupportProduct_of_one_three_five_mod_three_two h1 h3 h5 h2 h4 (by omega) hm1
  have hM_next := maxSupportProduct_of_one_three_five_mod_three_one h1 h3 h5 h2 h4 hp1
  set k := (n - 6) / 3
  have hk0 : n / 3 = k + 2 := by omega
  have hk1 : (n - 1 - 5) / 3 = k := by omega
  have hk2 : (n + 1 - 1) / 3 = k + 2 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk1, hk2, pow_add]
  push_cast
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- Exact value of $Q_E(n)$ when $1, 3, 5 \notin E$, $2, 4 \in E$, and $n \ge 4$ with
$n \equiv 1 \pmod 3$: $Q_E(n) = 3 / 5$. -/
theorem quotientQ_of_one_three_five_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    quotientQ E n = 3 / 5 := by
  have hm1 : (n - 1) % 3 = 0 := by omega
  have hp1 : (n + 1) % 3 = 2 := by omega
  have hM_cur := maxSupportProduct_of_one_three_five_mod_three_one h1 h3 h5 h2 h4 hmod
  have hM_prev := maxSupportProduct_of_one_three_five_mod_three_zero h1 h3 h5 h2 h4 hm1
  have hM_next := maxSupportProduct_of_one_three_five_mod_three_two h1 h3 h5 h2 h4 (by omega) hp1
  set k := (n - 4) / 3
  have hk0 : (n - 1) / 3 = k + 1 := by omega
  have hk2 : (n + 1 - 5) / 3 = k := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk2, pow_succ']
  push_cast
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Exact value of $Q_E(n)$ when $1, 3, 5 \notin E$, $2, 4 \in E$, and $n \ge 4$ with
$n \equiv 2 \pmod 3$ (so $n \ge 5$): $Q_E(n) = 25 / 27$. -/
theorem quotientQ_of_one_three_five_mod_two {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 2) :
    quotientQ E n = 25 / 27 := by
  have hm1 : (n - 1) % 3 = 1 := by omega
  have hp1 : (n + 1) % 3 = 0 := by omega
  have hM_cur := maxSupportProduct_of_one_three_five_mod_three_two h1 h3 h5 h2 h4 (by omega) hmod
  have hM_prev := maxSupportProduct_of_one_three_five_mod_three_one h1 h3 h5 h2 h4 hm1
  have hM_next := maxSupportProduct_of_one_three_five_mod_three_zero h1 h3 h5 h2 h4 hp1
  set k := (n - 5) / 3
  have hk1 : (n - 1 - 1) / 3 = k + 1 := by omega
  have hk2 : (n + 1) / 3 = k + 2 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk1, hk2, pow_add, pow_succ']
  push_cast
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Combined piecewise evaluation of $Q_E(n)$ for $1, 3, 5 \notin E$, $2, 4 \in E$, and $n \ge 4$.
-/
theorem quotientQ_of_one_three_five_notMem {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) {n : ℕ} (hn : 4 ≤ n) :
    quotientQ E n =
      if n % 3 = 0 then 9 / 5 else if n % 3 = 1 then 3 / 5 else 25 / 27 := by
  have hlt3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hmod : n % 3
  · rw [ite_eq_left rfl]; exact quotientQ_of_one_three_five_mod_zero h1 h3 h5 h2 h4 hn hmod
  · rw [ite_eq_right (by omega), ite_eq_left rfl]
    exact quotientQ_of_one_three_five_mod_one h1 h3 h5 h2 h4 hn hmod
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact quotientQ_of_one_three_five_mod_two h1 h3 h5 h2 h4 hn hmod

/-! #### §4.5: `1, 3 ∉ E` and `2, 4, 5 ∈ E` -/

/-- Exact value of $Q_E(n)$ when $1, 3 \notin E$, $2, 4, 5 \in E$, and $n \ge 1$ with
$n \equiv 0 \pmod 3$: $Q_E(n) = 3$. -/
theorem quotientQ_of_mem_two_four_five_mod_zero {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 0) :
    quotientQ E n = 3 := by
  have hM_cur := maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 n
  have hM_prev := maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 (n - 1)
  have hM_next := maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 (n + 1)
  set k := n / 3 - 1
  have hk0 : n / 3 = k + 1 := by omega
  have hk1 : (n - 1) / 3 = k := by omega
  have hk2 : (n + 1) / 3 = k + 1 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk1, hk2, pow_succ']
  push_cast
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Exact value of $Q_E(n)$ when $1, 3 \notin E$, $2, 4, 5 \in E$, and $n \ge 1$ with
$n \equiv 1 \pmod 3$: $Q_E(n) = 1$. -/
theorem quotientQ_of_mem_two_four_five_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} (hmod : n % 3 = 1) :
    quotientQ E n = 1 := by
  have hM_cur := maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 n
  have hM_prev := maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 (n - 1)
  have hM_next := maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 (n + 1)
  set k := (n - 1) / 3
  have hk0 : n / 3 = k := by omega
  have hk2 : (n + 1) / 3 = k := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk2]
  push_cast
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- Exact value of $Q_E(n)$ when $1, 3 \notin E$, $2, 4, 5 \in E$, and $n \ge 1$ with
$n \equiv 2 \pmod 3$: $Q_E(n) = 1 / 3$. -/
theorem quotientQ_of_mem_two_four_five_mod_two {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} (hmod : n % 3 = 2) :
    quotientQ E n = 1 / 3 := by
  have hM_cur := maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 n
  have hM_prev := maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 (n - 1)
  have hM_next := maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 (n + 1)
  set k := (n - 2) / 3
  have hk0 : n / 3 = k := by omega
  have hk1 : (n - 1) / 3 = k := by omega
  have hk2 : (n + 1) / 3 = k + 1 := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hk0, hk1, hk2, pow_succ']
  push_cast
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

/-- Combined piecewise evaluation of $Q_E(n)$ for $1, 3 \notin E$, $2, 4, 5 \in E$, and $n \ge 1$.
-/
theorem quotientQ_of_mem_two_four_five {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) {n : ℕ} (hn : 1 ≤ n) :
    quotientQ E n = if n % 3 = 0 then 3 else if n % 3 = 1 then 1 else 1 / 3 := by
  have hlt3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hmod : n % 3
  · rw [ite_eq_left rfl]; exact quotientQ_of_mem_two_four_five_mod_zero h1 h3 h2 h4 h5 hn hmod
  · rw [ite_eq_right (by omega), ite_eq_left rfl]
    exact quotientQ_of_mem_two_four_five_mod_one h1 h3 h2 h4 h5 hmod
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact quotientQ_of_mem_two_four_five_mod_two h1 h3 h2 h4 h5 hmod

/-! #### §4.6: `r ≥ 3`, `1, r, r + 1 ∉ E`, and `2, ..., r - 1 ∈ E` -/

private lemma succ_notMem_mod_zero_eval {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : r * (r - 1) * (3 * r - 1) / 2 ≤ n) (hmod : n % r = 0) :
    maxSupportProduct E n = r ^ (n / r) := by
  rw [maxSupportProduct_eq_of_succ_notMem h1 hr hr1 hr_ge hgap hn, hmod, pow_zero, one_mul,
    zero_mul, Nat.sub_zero]

private lemma succ_notMem_mod_pos_eval {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : r * (r - 1) * (3 * r - 1) / 2 ≤ n) :
    ∃ q : ℕ, r ≤ q ∧ n = r * q + n % r ∧
      maxSupportProduct E n = (r + 1) ^ (n % r) * r ^ (q - n % r) := by
  have hsq : r * r ≤ n := (succ_notMem_threshold_ge_sq hr_ge).trans hn
  set q := n / r
  set j := n % r
  have hj_lt : j < r := Nat.mod_lt n (by omega)
  have hdiv : n = r * q + j := (Nat.div_add_mod n r).symm
  have hqr : r ≤ q := by nlinarith
  have hsub : n - j * (r + 1) = r * (q - j) := by
    have hj_le : j ≤ q := by omega
    calc n - j * (r + 1) = (r * q + j) - (j * r + j) := by rw [hdiv, mul_add, mul_one]
      _ = r * q - r * j := by rw [mul_comm j r]; omega
      _ = r * (q - j) := (Nat.mul_sub_left_distrib r q j).symm
  refine ⟨q, hqr, hdiv, ?_⟩
  rw [maxSupportProduct_eq_of_succ_notMem h1 hr hr1 hr_ge hgap hn, hsub,
    Nat.mul_div_right _ (by omega)]

/-- Exact value of $Q_E(n)$ when $r \ge 3$, $1, r, r + 1 \notin E$, $2, \ldots, r - 1 \in E$,
$n > r (r - 1) (3 r - 1) / 2$, and $n \equiv 0 \pmod r$:
$Q_E(n) = r^{r + 1} / (r + 1)^r > 1$. -/
theorem quotientQ_of_succ_notMem_mod_zero {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : r * (r - 1) * (3 * r - 1) / 2 + 1 ≤ n) (hmod : n % r = 0) :
    quotientQ E n = (r : ℝ) ^ (r + 1) / ((r : ℝ) + 1) ^ r := by
  have hn_sq : r * r + 1 ≤ n :=
    (Nat.add_le_add_right (succ_notMem_threshold_ge_sq hr_ge) 1).trans hn
  have hM_cur := succ_notMem_mod_zero_eval h1 hr hr1 hr_ge hgap (by omega) hmod
  obtain ⟨qp, _, hdivp, hM_prev⟩ :=
    succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := n - 1) (by omega)
  obtain ⟨qn, _, hdivn, hM_next⟩ :=
    succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := n + 1) (by omega)
  set q := n / r
  have hq : n = r * q := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
  have hqr : r ≤ q := by nlinarith
  obtain ⟨hmodp, hqp_fun⟩ := succ_notMem_mod_zero_pred hr_ge (q := q) (by omega)
  have hmodp' : (n - 1) % r = r - 1 := by rw [hq]; exact hmodp
  have hmodn : (n + 1) % r = 1 := by
    rw [Nat.add_mod, hmod, zero_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < r)]
  rw [hmodp'] at hdivp hM_prev
  rw [hmodn] at hdivn hM_next
  have hqp_eq : qp = q - 1 := hqp_fun qp (by rw [← hq]; exact hdivp)
  have hqn_eq : qn = q := by
    have hmul : r * qn = r * q := by linarith [hq, hdivn]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  set k := q - r
  have hkq : q = k + r := by omega
  have hk1 : qp - (r - 1) = k := by omega
  have hk2 : qn - 1 = k + (r - 1) := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hkq, hk1, hk2]
  have hpow_r1 : (r + 1) ^ r = (r + 1) ^ (r - 1) * (r + 1) ^ 1 := by
    rw [← pow_add, show r - 1 + 1 = r by omega]
  have hpow_r2 : r ^ ((k + r) * 2) = r ^ k * r ^ (k + (r - 1)) * r ^ (r + 1) := by
    rw [← pow_add, ← pow_add, show k + (k + (r - 1)) + (r + 1) = (k + r) * 2 by omega]
  have hnat :
      (r ^ (k + r)) ^ 2 * (r + 1) ^ r =
        r ^ (r + 1) * (((r + 1) ^ (r - 1) * r ^ k) * ((r + 1) ^ 1 * r ^ (k + (r - 1)))) := by
    rw [← pow_mul, hpow_r2, hpow_r1]; ring
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  exact_mod_cast hnat

/-- Exact value of $Q_E(n)$ when $r \ge 3$, $1, r, r + 1 \notin E$, $2, \ldots, r - 1 \in E$,
$n > r (r - 1) (3 r - 1) / 2$, and $n \equiv r - 1 \pmod r$:
$Q_E(n) = (r + 1)^r / r^{r + 1} < 1$. -/
theorem quotientQ_of_succ_notMem_mod_sub_one {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : r * (r - 1) * (3 * r - 1) / 2 + 1 ≤ n) (hmod : n % r = r - 1) :
    quotientQ E n = ((r : ℝ) + 1) ^ r / (r : ℝ) ^ (r + 1) := by
  have hn_sq : r * r + 1 ≤ n :=
    (Nat.add_le_add_right (succ_notMem_threshold_ge_sq hr_ge) 1).trans hn
  obtain ⟨qc, hqc, hdivc, hM_cur⟩ :=
    succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := n) (by omega)
  obtain ⟨qp, _, hdivp, hM_prev⟩ :=
    succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := n - 1) (by omega)
  have hmodn : (n + 1) % r = 0 := by
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < r),
      show r - 1 + 1 = r by omega, Nat.mod_self]
  have hM_next := succ_notMem_mod_zero_eval h1 hr hr1 hr_ge hgap (by omega) hmodn
  rw [hmod] at hdivc hM_cur
  have hsub_c : n - 1 = r * qc + (r - 2) := by omega
  have hmodp : (n - 1) % r = r - 2 := by
    rw [hsub_c, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmodp] at hdivp hM_prev
  have hqp_eq : qp = qc := div_add_mod_eq_unique (by omega) (hsub_c.symm.trans hdivp)
  have hqn_div : (n + 1) / r = qc + 1 := by
    have hadd : n + 1 = r * (qc + 1) := by rw [hdivc, mul_add, mul_one]; omega
    rw [hadd, Nat.mul_div_right _ (by omega)]
  set k := qc - (r - 1)
  have hkp : qp - (r - 2) = k + 1 := by omega
  have hkn : (n + 1) / r = k + r := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hkp, hkn]
  have hpow_1 : (r + 1) ^ ((r - 1) * 2) = (r + 1) ^ (r - 2) * (r + 1) ^ r := by
    rw [← pow_add, show r - 2 + r = (r - 1) * 2 by omega]
  have hpow_2 : r ^ (k * 2 + (r + 1)) = r ^ (k + 1) * r ^ (k + r) := by
    rw [← pow_add, show k + 1 + (k + r) = k * 2 + (r + 1) by omega]
  have hnat :
      ((r + 1) ^ (r - 1) * r ^ k) ^ 2 * r ^ (r + 1) =
        (r + 1) ^ r * (((r + 1) ^ (r - 2) * r ^ (k + 1)) * r ^ (k + r)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, hpow_1, hpow_2]; ring
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  exact_mod_cast hnat

/-- Exact value of $Q_E(n)$ when $r \ge 3$, $1, r, r + 1 \notin E$, $2, \ldots, r - 1 \in E$,
$n > r (r - 1) (3 r - 1) / 2$, and $1 \le n \bmod r \le r - 2$: $Q_E(n) = 1$. -/
theorem quotientQ_of_succ_notMem_mod_mid {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : r * (r - 1) * (3 * r - 1) / 2 + 1 ≤ n)
    (hlo : 1 ≤ n % r) (hhi : n % r ≤ r - 2) :
    quotientQ E n = 1 := by
  have hn_sq : r * r + 1 ≤ n :=
    (Nat.add_le_add_right (succ_notMem_threshold_ge_sq hr_ge) 1).trans hn
  obtain ⟨qc, hqc, hdivc, hM_cur⟩ :=
    succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := n) (by omega)
  obtain ⟨qp, _, hdivp, hM_prev⟩ :=
    succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := n - 1) (by omega)
  obtain ⟨qn, _, hdivn, hM_next⟩ :=
    succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := n + 1) (by omega)
  set j := n % r
  have hsub_p : n - 1 = r * qc + (j - 1) := by omega
  have hadd_n : n + 1 = r * qc + (j + 1) := by omega
  have hmodp : (n - 1) % r = j - 1 := by
    rw [hsub_p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hmodn : (n + 1) % r = j + 1 := by
    rw [hadd_n, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmodp] at hdivp hM_prev
  rw [hmodn] at hdivn hM_next
  have hqp_eq : qp = qc := div_add_mod_eq_unique (by omega) (hsub_p.symm.trans hdivp)
  have hqn_eq : qn = qc := div_add_mod_eq_unique (by omega) (hadd_n.symm.trans hdivn)
  set k := qc - (j + 1)
  have hkc : qc - j = k + 1 := by omega
  have hkp : qp - (j - 1) = k + 2 := by omega
  have hkn : qn - (j + 1) = k := by omega
  rw [quotientQ_def, hM_cur, hM_prev, hM_next, hkc, hkp, hkn]
  have hpow_1 : (r + 1) ^ (j * 2) = (r + 1) ^ (j - 1) * (r + 1) ^ (j + 1) := by
    rw [← pow_add, show j - 1 + (j + 1) = j * 2 by omega]
  have hpow_2 : r ^ ((k + 1) * 2) = r ^ (k + 2) * r ^ k := by
    rw [← pow_add, show k + 2 + k = (k + 1) * 2 by omega]
  have hnat :
      ((r + 1) ^ j * r ^ (k + 1)) ^ 2 =
        ((r + 1) ^ (j - 1) * r ^ (k + 2)) * ((r + 1) ^ (j + 1) * r ^ k) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, hpow_1, hpow_2]; ring
  rw [div_eq_one_iff_eq (by positivity)]
  exact_mod_cast hnat

/-- Combined piecewise evaluation of $Q_E(n)$ for $r \ge 3$, $1, r, r + 1 \notin E$,
$2, \ldots, r - 1 \in E$, and $n \ge r (r - 1) (3 r - 1) / 2 + 1$. -/
theorem quotientQ_of_succ_notMem {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : r * (r - 1) * (3 * r - 1) / 2 + 1 ≤ n) :
    quotientQ E n =
      if n % r = 0 then (r : ℝ) ^ (r + 1) / ((r : ℝ) + 1) ^ r
      else if n % r = r - 1 then ((r : ℝ) + 1) ^ r / (r : ℝ) ^ (r + 1)
      else 1 := by
  by_cases h0 : n % r = 0
  · rw [ite_eq_left h0]; exact quotientQ_of_succ_notMem_mod_zero h1 hr hr1 hr_ge hgap hn h0
  · rw [ite_eq_right h0]
    by_cases hr1' : n % r = r - 1
    · rw [ite_eq_left hr1']
      exact quotientQ_of_succ_notMem_mod_sub_one h1 hr hr1 hr_ge hgap hn hr1'
    · rw [ite_eq_right hr1']
      have hlt : n % r < r := Nat.mod_lt n (by omega)
      exact quotientQ_of_succ_notMem_mod_mid h1 hr hr1 hr_ge hgap hn (by omega) (by omega)

/-! ### 3. Section 5: Strict monotonicity of $M_E$ and Section 4.5 counterexample -/

/-- When $1, 2, 3 \notin E$, $M_E(m - 1) < M_E(m)$ for every $m \ge 2$ (sharp: $M_E(0) = M_E(1) =
1$). -/
theorem maxSupportProduct_pred_lt_of_one_two_three {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {m : ℕ} (hm : 2 ≤ m) :
    maxSupportProduct E (m - 1) < maxSupportProduct E m := by
  rw [maxSupportProduct_eq_maxPartProduct_of_one_two_three h1 h2 h3,
    maxSupportProduct_eq_maxPartProduct_of_one_two_three h1 h2 h3]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using
    Combinatorics.maxPartProduct_lt_succ (n := m - 1) (by omega)

/-- When $r \ge 3$, $1, r, r + 1 \notin E$, and $2, \ldots, r - 1 \in E$, we have
$M_E(m - 1) < M_E(m)$ for every $m \ge r (r - 1) (3 r - 1) / 2 + 1$. -/
theorem maxSupportProduct_pred_lt_of_succ_notMem {E : Set ℕ} {r m : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hm : r * (r - 1) * (3 * r - 1) / 2 + 1 ≤ m) :
    maxSupportProduct E (m - 1) < maxSupportProduct E m := by
  have hsq : r * r + 1 ≤ m :=
    (Nat.add_le_add_right (succ_notMem_threshold_ge_sq hr_ge) 1).trans hm
  by_cases hmod : m % r = 0
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hqr : r ≤ q := by nlinarith
    have hcur := succ_notMem_mod_zero_eval h1 hr hr1 hr_ge hgap (by omega)
      (by simp : (r * q) % r = 0)
    obtain ⟨qp, _, hdivp, hprev⟩ :=
      succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := r * q - 1) (by omega)
    obtain ⟨hmodp, hqp_fun⟩ := succ_notMem_mod_zero_pred hr_ge (q := q) (by omega)
    rw [hmodp] at hdivp hprev
    have hqp_eq : qp = q - 1 := hqp_fun qp hdivp
    have hsub : qp - (r - 1) = q - r := by omega
    have hsub_q : q = (q - r) + r := (Nat.sub_add_cancel hqr).symm
    rw [hprev, hsub, hcur, Nat.mul_div_right _ (by omega)]
    conv_rhs => rw [hsub_q, pow_add r (q - r) r, mul_comm (r ^ (q - r)) (r ^ r)]
    exact Nat.mul_lt_mul_of_pos_right (succ_pow_pred_lt_pow_self hr_ge) (Nat.pow_pos (by omega))
  · obtain ⟨qc, hqc, hdivc, hcur⟩ :=
      succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := m) (by omega)
    obtain ⟨qp, _, hdivp, hprev⟩ :=
      succ_notMem_mod_pos_eval h1 hr hr1 hr_ge hgap (n := m - 1) (by omega)
    set j := m % r
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hmod
    have hjr : j < r := Nat.mod_lt m (by omega)
    have hsub_p : m - 1 = r * qc + (j - 1) := by omega
    have hmodp : (m - 1) % r = j - 1 := by
      rw [hsub_p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmodp] at hdivp hprev
    have hqp_eq : qp = qc := div_add_mod_eq_unique (by omega) (hsub_p.symm.trans hdivp)
    have hpow_1 : (r + 1) ^ j = (r + 1) ^ (j - 1) * (r + 1) := by
      rw [← pow_succ, show j - 1 + 1 = j by omega]
    have hpow_2 : r ^ (qp - (j - 1)) = r ^ (qc - j) * r := by
      rw [← pow_succ, show qc - j + 1 = qp - (j - 1) by omega]
    rw [hprev, hcur, hpow_1, hpow_2]
    have hlt :
        (r + 1) ^ (j - 1) * r ^ (qc - j) * r < (r + 1) ^ (j - 1) * r ^ (qc - j) * (r + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self r)
        (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hlt

/-- Counterexample to strict monotonicity of $M_E$: when $1, 3 \notin E$ and $2, 4, 5 \in E$,
$M_E(n) = M_E(n - 1)$ whenever $n \ge 1$ and $n \not\equiv 0 \pmod 3$. -/
theorem maxSupportProduct_eq_pred_of_mem_two_four_five {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 ≠ 0) :
    maxSupportProduct E n = maxSupportProduct E (n - 1) := by
  rw [maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5,
    maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5,
    show n / 3 = (n - 1) / 3 by omega]

end Papers.arxiv_2509_11246
