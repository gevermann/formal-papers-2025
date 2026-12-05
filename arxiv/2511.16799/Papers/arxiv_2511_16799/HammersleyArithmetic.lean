module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Labeled histories and maximally probable labeled topologies with multifurcation",
   arXiv:2511.16799 (v1), https://arxiv.org/abs/2511.16799v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.LabeledHistory
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Hammersley–Grimmett Split Arithmetic and Labeled-History Monotonicity

This module develops the standalone dyadic arithmetic and binomial-recurrence theory underlying the
maximally probable strictly bifurcating unlabeled tree topology $U_n^*$ under standard Lean axioms.

## Main declarations

- `hammersleySplit_eq_of_mem_dyadic`, `hammersleySplit_eq_two_pow_iff`,
  `monotone_hammersleySplit`, `hammersleySplit_table`: dyadic interval characterization, universal
  power-of-two characterization, monotonicity, and explicit split table for $2 \le n \le 16$ of
  `PhylogeneticTree.hammersleySplit`.
- `hgMinProd`: the minimum internal-node degree-minus-one product $\prod_{v \in V^0(U_n^*)}
  (m(v) - 1)$ attained by the Hammersley–Grimmett split, together with the dyadic interval identity
  `hgMinProd_eq_of_mem_interval`, the strict optimality theorem `hgMinProd_lt_of_ne_split`, and the
  lower bound `hgMinProd_le_mul`.
- `hgHistoryCount`: the labeled-history count $N(U_n^*)$ of the maximally probable bifurcating
  unlabeled topology, satisfying `hgHistoryCount_mul_hgMinProd`, strict split optimality
  `hgHistoryCount_split_lt_of_ne_split`, and strict monotonicity `hgHistoryCount_lt_succ` and
  `strictMonoOn_hgHistoryCount` on $\{n \in \mathbb{N} \mid 3 \le n\}$.

## Source correspondence

Corresponds to Theorem 7 (`\label{thm: hammersley}`, Hammersley 1974 / Harding 1971) and
Proposition 8 of Emily H. Dickey and Noah A. Rosenberg, *Labeled
histories and maximally probable labeled topologies with multifurcation* (`arXiv:2511.16799v1`,
`mainForArxiv.tex`, lines 260–308). All declarations in this module rely solely on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open PhylogeneticTree

/-! ### 1. Dyadic Arithmetic of `PhylogeneticTree.hammersleySplit` -/

/-- Dyadic interval evaluation: for every $k \ge 0$ and $3 \cdot 2^k < n \le 3 \cdot 2^{k + 1}$,
`hammersleySplit n = 2 ^ (k + 1)`. -/
theorem hammersleySplit_eq_of_mem_dyadic {k n : ℕ} (hlo : 3 * 2 ^ k < n)
    (hhi : n ≤ 3 * 2 ^ (k + 1)) :
    hammersleySplit n = 2 ^ (k + 1) := by
  have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hn4 : 4 ≤ n := by omega
  rw [hammersleySplit_of_ge_four hn4]
  have h1 : 2 ^ k ≤ (n - 1) / 3 := by omega
  have h2 : (n - 1) / 3 < 2 ^ (k + 1) := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  rw [Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

/-- Universal dyadic characterization of `hammersleySplit`: for $n \ge 2$ and $j : \mathbb{N}$,
`hammersleySplit n = 2 ^ j` if and only if $3 \cdot 2^j < 2n$ and $n \le 3 \cdot 2^j$. -/
theorem hammersleySplit_eq_two_pow_iff {n j : ℕ} (hn : 2 ≤ n) :
    hammersleySplit n = 2 ^ j ↔ 3 * 2 ^ j < 2 * n ∧ n ≤ 3 * 2 ^ j := by
  rw [hammersleySplit_of_ge_two hn]
  constructor
  · intro hpow
    have hj : Nat.log 2 (2 * (n - 1) / 3) = j :=
      Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    subst hj
    rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
    · decide
    · have hne : 2 * (n - 1) / 3 ≠ 0 := by omega
      have hlo : 2 ^ Nat.log 2 (2 * (n - 1) / 3) ≤ 2 * (n - 1) / 3 :=
        Nat.pow_log_le_self 2 hne
      have hhi : 2 * (n - 1) / 3 < 2 ^ (Nat.log 2 (2 * (n - 1) / 3) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (2 * (n - 1) / 3)
      have hpow_succ :
          2 ^ (Nat.log 2 (2 * (n - 1) / 3) + 1) = 2 * 2 ^ Nat.log 2 (2 * (n - 1) / 3) := by
        ring
      omega
  · rintro ⟨hlo, hhi⟩
    congr 1
    rcases j with _ | j
    · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> decide
    · have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      have h1 : 2 ^ (j + 1) ≤ 2 * (n - 1) / 3 := by omega
      have h2 : 2 * (n - 1) / 3 < 2 ^ (j + 2) := by
        have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
        omega
      exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2

/-- Lower dyadic ratio bound `3 * hammersleySplit n < 2 * n` for $n \ge 2$. -/
theorem three_mul_hammersleySplit_lt_two_mul {n : ℕ} (hn : 2 ≤ n) :
    3 * hammersleySplit n < 2 * n := by
  have h := (hammersleySplit_eq_two_pow_iff hn).mp (hammersleySplit_of_ge_two hn)
  rw [← hammersleySplit_of_ge_two hn] at h
  exact h.1

/-- Upper dyadic ratio bound `n ≤ 3 * hammersleySplit n` for $n \ge 2$. -/
theorem le_three_mul_hammersleySplit {n : ℕ} (hn : 2 ≤ n) : n ≤ 3 * hammersleySplit n := by
  have h := (hammersleySplit_eq_two_pow_iff hn).mp (hammersleySplit_of_ge_two hn)
  rw [← hammersleySplit_of_ge_two hn] at h
  exact h.2

/-- `hammersleySplit n` is at least `1` whenever $n \ge 2$. -/
theorem one_le_hammersleySplit {n : ℕ} (hn : 2 ≤ n) : 1 ≤ hammersleySplit n :=
  hammersleySplit_pos_of_ge_two hn

/-- The complementary split size `n - hammersleySplit n` is strictly positive for $n \ge 2$. -/
theorem sub_hammersleySplit_pos_of_ge_two {n : ℕ} (hn : 2 ≤ n) : 0 < n - hammersleySplit n := by
  have h := hammersleySplit_lt_of_ge_two hn
  omega

/-- For $n \ge 3$, the complementary split size satisfies `2 ≤ n - hammersleySplit n`. -/
theorem two_le_sub_hammersleySplit {n : ℕ} (hn : 3 ≤ n) : 2 ≤ n - hammersleySplit n := by
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | hn4
  · simp
  · have h := three_mul_hammersleySplit_lt_two_mul (by omega : 2 ≤ n)
    have hge2 : 2 ≤ hammersleySplit n := by
      rw [hammersleySplit_of_ge_four hn4, pow_succ']
      have : 1 ≤ 2 ^ Nat.log 2 ((n - 1) / 3) := Nat.one_le_two_pow
      omega
    omega

/-- Monotonicity of `hammersleySplit` on all of `ℕ`. -/
theorem monotone_hammersleySplit : Monotone hammersleySplit := by
  intro m n hmn
  rcases (show n ≤ 1 ∨ 2 ≤ n by omega) with hn1 | hn2
  · have hm1 : m ≤ 1 := by omega
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;>
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
  · rcases (show m ≤ 1 ∨ 2 ≤ m by omega) with hm1 | hm2
    · have hm0 : hammersleySplit m = 0 := by
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp
      rw [hm0]
      exact Nat.zero_le _
    · rw [hammersleySplit_of_ge_two hm2, hammersleySplit_of_ge_two hn2]
      exact Nat.pow_le_pow_right (by decide) (Nat.log_mono_right (by omega))

/-- Explicit verification of `(hammersleySplit n, n - hammersleySplit n)` for $n = 2, \dots, 16$. -/
theorem hammersleySplit_table :
    (List.range' 2 15).map (fun n ↦ (hammersleySplit n, n - hammersleySplit n)) =
      [(1, 1), (1, 2), (2, 2), (2, 3), (2, 4),
       (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8),
       (8, 5), (8, 6), (8, 7), (8, 8)] := by
  simp only [hammersleySplit_def]
  decide

/-! ### 2. Minimum Internal-Degree Product `hgMinProd` and Strict Split Optimality -/

/-- Minimum product $\prod_{v \in V^0(U_n^*)} (m(v) - 1)$ over internal nodes of an $n$-leaf
strictly bifurcating tree, defined recursively along `hammersleySplit`. -/
def hgMinProd : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 =>
    (n + 2) * hgMinProd (hammersleySplit (n + 3)) * hgMinProd (n + 3 - hammersleySplit (n + 3))
termination_by n => n
decreasing_by
  · exact hammersleySplit_lt_of_ge_two (by omega)
  · have hpos : 0 < hammersleySplit (n + 3) := hammersleySplit_pos_of_ge_two (by omega)
    omega

/-- Evaluation of `hgMinProd` at `0`. -/
@[simp, grind =]
theorem hgMinProd_zero : hgMinProd 0 = 1 := by
  rw [hgMinProd]

/-- Evaluation of `hgMinProd` at `1`. -/
@[simp, grind =]
theorem hgMinProd_one : hgMinProd 1 = 1 := by
  rw [hgMinProd]

/-- Evaluation of `hgMinProd` at `2`. -/
@[simp, grind =]
theorem hgMinProd_two : hgMinProd 2 = 1 := by
  rw [hgMinProd]

/-- Recurrence equation for `hgMinProd (n + 3)`. -/
theorem hgMinProd_add_three (n : ℕ) :
    hgMinProd (n + 3) =
      (n + 2) * hgMinProd (hammersleySplit (n + 3)) *
        hgMinProd (n + 3 - hammersleySplit (n + 3)) := by
  rw [hgMinProd]

/-- Uniform recurrence equation for `hgMinProd n` for every $n \ge 2$. -/
theorem hgMinProd_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    hgMinProd n = (n - 1) * hgMinProd (hammersleySplit n) * hgMinProd (n - hammersleySplit n) := by
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simpa using hgMinProd_add_three k

/-- Strict positivity of `hgMinProd n` for every $n : \mathbb{N}$. -/
theorem hgMinProd_pos (n : ℕ) : 0 < hgMinProd n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | hn3
    · simp
    · simp
    · simp
    · rw [hgMinProd_of_ge_two (by omega)]
      have h1 : 0 < hgMinProd (hammersleySplit n) := ih _ (hammersleySplit_lt_of_ge_two (by omega))
      have h2 : 0 < hgMinProd (n - hammersleySplit n) := by
        have hpos : 0 < hammersleySplit n := hammersleySplit_pos_of_ge_two (by omega)
        exact ih _ (by omega)
      exact Nat.mul_pos (Nat.mul_pos (by omega) h1) h2

/-- Dyadic interval decomposition identity for `hgMinProd`: for every $k : \mathbb{N}$ with
$h = 2^k$ and every $m : \mathbb{N}$ satisfying $3h \le 2m$ and $m \le 3h$,
`hgMinProd m = (m - 1) * hgMinProd h * hgMinProd (m - h)` (covering both the open dyadic interval
where `hammersleySplit m = h` and the left endpoint $2m = 3h$ where `hammersleySplit m = h / 2` and
`m - hammersleySplit m = h`). -/
theorem hgMinProd_eq_of_mem_interval {k m : ℕ} (hlo : 3 * 2 ^ k ≤ 2 * m) (hhi : m ≤ 3 * 2 ^ k) :
    hgMinProd m = (m - 1) * hgMinProd (2 ^ k) * hgMinProd (m - 2 ^ k) := by
  have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm2 : 2 ≤ m := by omega
  rcases (show 3 * 2 ^ k < 2 * m ∨ 3 * 2 ^ k = 2 * m by omega) with hstrict | heq
  · have hsplit : hammersleySplit m = 2 ^ k :=
      (hammersleySplit_eq_two_pow_iff hm2).mpr ⟨hstrict, hhi⟩
    rw [hgMinProd_of_ge_two hm2, hsplit]
  · rcases k with _ | j
    · omega
    · have hp_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      have hm_eq : m = 3 * 2 ^ j := by omega
      have hsplit : hammersleySplit m = 2 ^ j :=
        (hammersleySplit_eq_two_pow_iff hm2).mpr ⟨by omega, by omega⟩
      have hsub1 : m - 2 ^ j = 2 ^ (j + 1) := by omega
      have hsub2 : m - 2 ^ (j + 1) = 2 ^ j := by omega
      rw [hgMinProd_of_ge_two hm2, hsplit, hsub1, hsub2]
      ring

private lemma hammersleySplit_four : hammersleySplit 4 = 2 := by rw [hammersleySplit_def]; decide
private lemma hammersleySplit_five : hammersleySplit 5 = 2 := by rw [hammersleySplit_def]; decide
private lemma hammersleySplit_six : hammersleySplit 6 = 2 := by rw [hammersleySplit_def]; decide
private lemma hammersleySplit_seven : hammersleySplit 7 = 4 := by rw [hammersleySplit_def]; decide
private lemma hammersleySplit_eight : hammersleySplit 8 = 4 := by rw [hammersleySplit_def]; decide

private lemma hgMinProd_three : hgMinProd 3 = 2 := by
  simpa using hgMinProd_add_three 0

private lemma hgMinProd_four : hgMinProd 4 = 3 := by
  simpa [hammersleySplit_four] using hgMinProd_add_three 1

private lemma hgMinProd_five : hgMinProd 5 = 8 := by
  simpa [hammersleySplit_five, hgMinProd_three] using hgMinProd_add_three 2

private lemma mul_lt_mul_of_lt_of_le_of_pos {A B C D : ℕ}
    (hAB : A < B) (hCD : C ≤ D) (hD : 0 < D) : A * C < B * D :=
  calc
    A * C ≤ A * D := Nat.mul_le_mul_left A hCD
    _ < B * D := Nat.mul_lt_mul_of_pos_right hAB hD

private lemma quad_strict_ineq {h a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h) (hsum : 2 * h + 1 ≤ a + b)
    (hside : (a < 2 * h ∧ b < 2 * h) ∨ (2 * h < a ∧ 2 * h < b)) :
    (2 * h - 1) * (a + b - 2 * h - 1) < (a - 1) * (b - 1) := by
  have h2h : 1 ≤ 2 * h := by omega
  have hr : 1 ≤ a + b - 2 * h := by omega
  have hsub : 2 * h ≤ a + b := by omega
  zify [ha, hb, h2h, hr, hsub]
  rcases hside with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · have h1 : (a : ℤ) < 2 * (h : ℤ) := by exact_mod_cast ha'
    have h2 : (b : ℤ) < 2 * (h : ℤ) := by exact_mod_cast hb'
    nlinarith
  · have h1 : 2 * (h : ℤ) < (a : ℤ) := by exact_mod_cast ha'
    have h2 : 2 * (h : ℤ) < (b : ℤ) := by exact_mod_cast hb'
    nlinarith

private lemma hgMinProd_lt_of_ne_split_le {n a b : ℕ}
    (hn : 3 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab_le : a ≤ b) (hsum : a + b = n)
    (hne : ¬ ((a = hammersleySplit n ∧ b = n - hammersleySplit n) ∨
      (a = n - hammersleySplit n ∧ b = hammersleySplit n)))
    (ih_le : ∀ {m x y : ℕ}, 2 ≤ m → m < n → 1 ≤ x → 1 ≤ y → x + y = m →
      hgMinProd m ≤ (m - 1) * hgMinProd x * hgMinProd y) :
    hgMinProd (hammersleySplit n) * hgMinProd (n - hammersleySplit n) <
      hgMinProd a * hgMinProd b := by
  rcases (show n ≤ 6 ∨ 7 ≤ n by omega) with hn6 | hn7
  · have ha3 : a ≤ 3 := by omega
    have hb_eq : b = n - a := by omega
    subst hb_eq
    interval_cases n <;> interval_cases a <;>
      simp_all [hammersleySplit_four, hammersleySplit_five, hammersleySplit_six, hgMinProd_three,
        hgMinProd_four, hgMinProd_five]
  · set k := Nat.log 2 ((n - 1) / 3)
    have hk1 : 1 ≤ k := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      omega
    set q := 2 ^ (k - 1)
    have hq_pos : 1 ≤ q := Nat.one_le_two_pow
    set h := 2 ^ k
    have hh_eq_2q : h = 2 * q := by
      have hk_eq : k = (k - 1) + 1 := by omega
      calc
        h = 2 ^ ((k - 1) + 1) := by rw [← hk_eq]
        _ = 2 * q := by ring
    have hh2 : 2 ≤ h := by omega
    have hsplit_n : hammersleySplit n = 2 * h := by
      rw [hammersleySplit_of_ge_four (by omega)]
      change 2 ^ (k + 1) = 2 * 2 ^ k
      ring
    have hn_lo : 3 * h < n := by
      have hle : 2 ^ k ≤ (n - 1) / 3 := Nat.pow_log_le_self 2 (by omega)
      omega
    have hn_hi : n ≤ 6 * h := by
      have hlt : (n - 1) / 3 < 2 ^ (k + 1) :=
        Nat.lt_pow_succ_log_self (by decide) ((n - 1) / 3)
      have hpow : 2 ^ (k + 1) = 2 * h := by ring
      omega
    set r := n - 2 * h
    have hr_lo : h < r := by omega
    have hr_hi : r ≤ 4 * h := by omega
    have ha_ne : a ≠ 2 * h := by
      intro ha_eq
      apply hne
      left
      omega
    have hb_ne : b ≠ 2 * h := by
      intro hb_eq
      apply hne
      right
      omega
    have hP2h_eq : hgMinProd (2 * h) = (2 * h - 1) * hgMinProd h * hgMinProd h := by
      have h2h_pow : 2 * h = 2 ^ (k + 1) := by ring
      have hsplit2h : hammersleySplit (2 * h) = h :=
        (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
      have hsub2h : 2 * h - h = h := by omega
      rw [hgMinProd_of_ge_two (by omega), hsplit2h, hsub2h]
    rw [hsplit_n, show n - 2 * h = r from rfl]
    -- Exhaustive 6-way arithmetic partition on `(a, b, r)`
    have hbranches :
        (a < 2 * h ∧ 3 * h < b) ∨
        (a < 2 * h ∧ 2 * h < b ∧ b ≤ 3 * h ∧ r ≤ 2 * h) ∨
        (a < 2 * h ∧ 2 * h < b ∧ b ≤ 3 * h ∧ 2 * h < r) ∨
        ((3 * h ≤ 2 * a ∧ b < 2 * h) ∨ (2 * h < a ∧ b ≤ 3 * h)) ∨
        (b < 2 * h ∧ 2 * a < 3 * h) ∨
        (2 * h < a ∧ a ≤ 3 * h ∧ 3 * h < b) := by
      omega
    rcases hbranches with hb1 | hb2 | hb3 | hb4 | hb5 | hb6
    · -- Branch 1: `a < 2 * h` and `3 * h < b`
      rcases hb1 with ⟨ha_lt, hb_gt⟩
      have hsplit_b : hammersleySplit b = 2 * h := by
        have h2h_pow : 2 * h = 2 ^ (k + 1) := by ring
        rw [h2h_pow]
        exact (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
      have hPb : hgMinProd b = (b - 1) * hgMinProd (2 * h) * hgMinProd (b - 2 * h) := by
        rw [hgMinProd_of_ge_two (by omega), hsplit_b]
      have hih_r : hgMinProd r ≤ (r - 1) * hgMinProd a * hgMinProd (b - 2 * h) :=
        ih_le (by omega) (by omega) ha (by omega) (by omega)
      have hpos : 0 < hgMinProd (2 * h) * hgMinProd a * hgMinProd (b - 2 * h) :=
        Nat.mul_pos (Nat.mul_pos (hgMinProd_pos _) (hgMinProd_pos _)) (hgMinProd_pos _)
      calc
        hgMinProd (2 * h) * hgMinProd r
            ≤ hgMinProd (2 * h) * ((r - 1) * hgMinProd a * hgMinProd (b - 2 * h)) :=
              Nat.mul_le_mul_left _ hih_r
        _ = (r - 1) * (hgMinProd (2 * h) * hgMinProd a * hgMinProd (b - 2 * h)) := by ring
        _ < (b - 1) * (hgMinProd (2 * h) * hgMinProd a * hgMinProd (b - 2 * h)) :=
              Nat.mul_lt_mul_of_pos_right (by omega) hpos
        _ = hgMinProd a * hgMinProd b := by rw [hPb]; ring
    · -- Branch 2: `a < 2 * h`, `2 * h < b ≤ 3 * h`, and `r ≤ 2 * h`
      rcases hb2 with ⟨ha_lt, hb_gt, hb_le, hr_le⟩
      have hPb : hgMinProd b = (b - 1) * hgMinProd h * hgMinProd (b - h) :=
        hgMinProd_eq_of_mem_interval (by omega) hb_le
      set M := n - h
      have hPM : hgMinProd M = (M - 1) * hgMinProd h * hgMinProd r := by
        have hM_eq : M - h = r := by omega
        rw [← hM_eq]
        exact hgMinProd_eq_of_mem_interval (by omega) (by omega)
      have hih_M : hgMinProd M ≤ (M - 1) * hgMinProd a * hgMinProd (b - h) :=
        ih_le (by omega) (by omega) ha (by omega) (by omega)
      have hcancel : hgMinProd h * hgMinProd r ≤ hgMinProd a * hgMinProd (b - h) := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < M - 1 by omega)
        calc
          (M - 1) * (hgMinProd h * hgMinProd r) = hgMinProd M := by rw [hPM]; ring
          _ ≤ (M - 1) * (hgMinProd a * hgMinProd (b - h)) := by
                simpa [Nat.mul_assoc] using hih_M
      have hlt1 : (2 * h - 1) * hgMinProd h < (b - 1) * hgMinProd h :=
        Nat.mul_lt_mul_of_pos_right (by omega) (hgMinProd_pos h)
      have hpos2 : 0 < hgMinProd a * hgMinProd (b - h) :=
        Nat.mul_pos (hgMinProd_pos _) (hgMinProd_pos _)
      calc
        hgMinProd (2 * h) * hgMinProd r
            = ((2 * h - 1) * hgMinProd h) * (hgMinProd h * hgMinProd r) := by
              rw [hP2h_eq]; ring
        _ < ((b - 1) * hgMinProd h) * (hgMinProd a * hgMinProd (b - h)) :=
              mul_lt_mul_of_lt_of_le_of_pos hlt1 hcancel hpos2
        _ = hgMinProd a * hgMinProd b := by rw [hPb]; ring
    · -- Branch 3: `a < 2 * h`, `2 * h < b ≤ 3 * h`, and `2 * h < r`
      rcases hb3 with ⟨ha_lt, hb_gt, hb_le, hr_gt⟩
      have hPb : hgMinProd b = (b - 1) * hgMinProd h * hgMinProd (b - h) :=
        hgMinProd_eq_of_mem_interval (by omega) hb_le
      have hPr : hgMinProd r = (r - 1) * hgMinProd h * hgMinProd (r - h) :=
        hgMinProd_eq_of_mem_interval (by omega) (by omega)
      set M := n - h
      have hsplit_M : hammersleySplit M = 2 * h := by
        have h2h_pow : 2 * h = 2 ^ (k + 1) := by ring
        rw [h2h_pow]
        exact (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
      have hPM : hgMinProd M = (M - 1) * hgMinProd (2 * h) * hgMinProd (r - h) := by
        have hsub : M - 2 * h = r - h := by omega
        rw [hgMinProd_of_ge_two (by omega), hsplit_M, hsub]
      have hih_M : hgMinProd M ≤ (M - 1) * hgMinProd a * hgMinProd (b - h) :=
        ih_le (by omega) (by omega) ha (by omega) (by omega)
      have hcancel : hgMinProd (2 * h) * hgMinProd (r - h) ≤ hgMinProd a * hgMinProd (b - h) := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < M - 1 by omega)
        calc
          (M - 1) * (hgMinProd (2 * h) * hgMinProd (r - h)) = hgMinProd M := by rw [hPM]; ring
          _ ≤ (M - 1) * (hgMinProd a * hgMinProd (b - h)) := by
                simpa [Nat.mul_assoc] using hih_M
      have hlt1 : (r - 1) * hgMinProd h < (b - 1) * hgMinProd h :=
        Nat.mul_lt_mul_of_pos_right (by omega) (hgMinProd_pos h)
      have hpos2 : 0 < hgMinProd a * hgMinProd (b - h) :=
        Nat.mul_pos (hgMinProd_pos _) (hgMinProd_pos _)
      calc
        hgMinProd (2 * h) * hgMinProd r
            = ((r - 1) * hgMinProd h) * (hgMinProd (2 * h) * hgMinProd (r - h)) := by
              rw [hPr]; ring
        _ < ((b - 1) * hgMinProd h) * (hgMinProd a * hgMinProd (b - h)) :=
              mul_lt_mul_of_lt_of_le_of_pos hlt1 hcancel hpos2
        _ = hgMinProd a * hgMinProd b := by rw [hPb]; ring
    · -- Branch 4: `(3 * h ≤ 2 * a ∧ b < 2 * h) ∨ (2 * h < a ∧ b ≤ 3 * h)`
      have hPa : hgMinProd a = (a - 1) * hgMinProd h * hgMinProd (a - h) :=
        hgMinProd_eq_of_mem_interval (by omega) (by omega)
      have hPb : hgMinProd b = (b - 1) * hgMinProd h * hgMinProd (b - h) :=
        hgMinProd_eq_of_mem_interval (by omega) (by omega)
      have hih_r : hgMinProd r ≤ (r - 1) * hgMinProd (a - h) * hgMinProd (b - h) :=
        ih_le (by omega) (by omega) (by omega) (by omega) (by omega)
      have hquad : (2 * h - 1) * (r - 1) < (a - 1) * (b - 1) := by
        rw [show r = a + b - 2 * h by omega]
        exact quad_strict_ineq ha hb (by omega) (by omega) (by omega)
      have hlt1 :
          (2 * h - 1) * (r - 1) * (hgMinProd h * hgMinProd h) <
            (a - 1) * (b - 1) * (hgMinProd h * hgMinProd h) :=
        Nat.mul_lt_mul_of_pos_right hquad (Nat.mul_pos (hgMinProd_pos h) (hgMinProd_pos h))
      have hpos2 : 0 < hgMinProd (a - h) * hgMinProd (b - h) :=
        Nat.mul_pos (hgMinProd_pos _) (hgMinProd_pos _)
      calc
        hgMinProd (2 * h) * hgMinProd r
            ≤ hgMinProd (2 * h) * ((r - 1) * hgMinProd (a - h) * hgMinProd (b - h)) :=
              Nat.mul_le_mul_left _ hih_r
        _ = ((2 * h - 1) * (r - 1) * (hgMinProd h * hgMinProd h)) *
              (hgMinProd (a - h) * hgMinProd (b - h)) := by
              rw [hP2h_eq]; ring
        _ < ((a - 1) * (b - 1) * (hgMinProd h * hgMinProd h)) *
              (hgMinProd (a - h) * hgMinProd (b - h)) :=
              Nat.mul_lt_mul_of_pos_right hlt1 hpos2
        _ = hgMinProd a * hgMinProd b := by rw [hPa, hPb]; ring
    · -- Branch 5: `b < 2 * h` and `2 * a < 3 * h`
      rcases hb5 with ⟨hb_lt, ha_lt⟩
      have hPa : hgMinProd a = (a - 1) * hgMinProd q * hgMinProd (a - q) :=
        hgMinProd_eq_of_mem_interval (by omega) (by omega)
      have hPr : hgMinProd r = (r - 1) * hgMinProd q * hgMinProd (r - q) :=
        hgMinProd_eq_of_mem_interval (by omega) (by omega)
      have hPb : hgMinProd b = (b - 1) * hgMinProd h * hgMinProd (b - h) :=
        hgMinProd_eq_of_mem_interval (by omega) (by omega)
      set M := n - 3 * q
      have hPM : hgMinProd M = (M - 1) * hgMinProd h * hgMinProd (r - q) := by
        have hsub : M - h = r - q := by omega
        rw [← hsub]
        exact hgMinProd_eq_of_mem_interval (by omega) (by omega)
      have hih_M : hgMinProd M ≤ (M - 1) * hgMinProd (a - q) * hgMinProd (b - h) :=
        ih_le (by omega) (by omega) (by omega) (by omega) (by omega)
      have hcancel : hgMinProd h * hgMinProd (r - q) ≤ hgMinProd (a - q) * hgMinProd (b - h) := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < M - 1 by omega)
        calc
          (M - 1) * (hgMinProd h * hgMinProd (r - q)) = hgMinProd M := by rw [hPM]; ring
          _ ≤ (M - 1) * (hgMinProd (a - q) * hgMinProd (b - h)) := by
                simpa [Nat.mul_assoc] using hih_M
      have hquad : (2 * h - 1) * (r - 1) < (a - 1) * (b - 1) := by
        rw [show r = a + b - 2 * h by omega]
        exact quad_strict_ineq ha hb (by omega) (by omega) (Or.inl ⟨by omega, hb_lt⟩)
      have hlt1 :
          (2 * h - 1) * (r - 1) * (hgMinProd h * hgMinProd q) <
            (a - 1) * (b - 1) * (hgMinProd h * hgMinProd q) :=
        Nat.mul_lt_mul_of_pos_right hquad (Nat.mul_pos (hgMinProd_pos h) (hgMinProd_pos q))
      have hpos2 : 0 < hgMinProd (a - q) * hgMinProd (b - h) :=
        Nat.mul_pos (hgMinProd_pos _) (hgMinProd_pos _)
      calc
        hgMinProd (2 * h) * hgMinProd r
            = ((2 * h - 1) * (r - 1) * (hgMinProd h * hgMinProd q)) *
                (hgMinProd h * hgMinProd (r - q)) := by
              rw [hP2h_eq, hPr]; ring
        _ < ((a - 1) * (b - 1) * (hgMinProd h * hgMinProd q)) *
              (hgMinProd (a - q) * hgMinProd (b - h)) :=
              mul_lt_mul_of_lt_of_le_of_pos hlt1 hcancel hpos2
        _ = hgMinProd a * hgMinProd b := by rw [hPa, hPb]; ring
    · -- Branch 6: `2 * h < a ≤ 3 * h` and `3 * h < b`
      rcases hb6 with ⟨ha_gt, ha_le, hb_gt⟩
      have hPa : hgMinProd a = (a - 1) * hgMinProd h * hgMinProd (a - h) :=
        hgMinProd_eq_of_mem_interval (by omega) ha_le
      have h2h_pow : 2 * h = 2 ^ (k + 1) := by ring
      have hPb : hgMinProd b = (b - 1) * hgMinProd (2 * h) * hgMinProd (b - 2 * h) := by
        rw [h2h_pow]
        exact hgMinProd_eq_of_mem_interval (by omega) (by omega)
      have hPr : hgMinProd r = (r - 1) * hgMinProd (2 * h) * hgMinProd (r - 2 * h) := by
        rw [h2h_pow]
        exact hgMinProd_eq_of_mem_interval (by omega) (by omega)
      set M := n - 3 * h
      have hPM : hgMinProd M = (M - 1) * hgMinProd h * hgMinProd (r - 2 * h) := by
        have hsub : M - h = r - 2 * h := by omega
        rw [← hsub]
        exact hgMinProd_eq_of_mem_interval (by omega) (by omega)
      have hih_M : hgMinProd M ≤ (M - 1) * hgMinProd (a - h) * hgMinProd (b - 2 * h) :=
        ih_le (by omega) (by omega) (by omega) (by omega) (by omega)
      have hcancel :
          hgMinProd h * hgMinProd (r - 2 * h) ≤ hgMinProd (a - h) * hgMinProd (b - 2 * h) := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < M - 1 by omega)
        calc
          (M - 1) * (hgMinProd h * hgMinProd (r - 2 * h)) = hgMinProd M := by rw [hPM]; ring
          _ ≤ (M - 1) * (hgMinProd (a - h) * hgMinProd (b - 2 * h)) := by
                simpa [Nat.mul_assoc] using hih_M
      have hquad : (2 * h - 1) * (r - 1) < (a - 1) * (b - 1) := by
        rw [show r = a + b - 2 * h by omega]
        exact quad_strict_ineq ha hb (by omega) (by omega) (Or.inr ⟨ha_gt, by omega⟩)
      have hlt1 :
          (2 * h - 1) * (r - 1) * (hgMinProd (2 * h) * hgMinProd h) <
            (a - 1) * (b - 1) * (hgMinProd (2 * h) * hgMinProd h) :=
        Nat.mul_lt_mul_of_pos_right hquad (Nat.mul_pos (hgMinProd_pos _) (hgMinProd_pos _))
      have hpos2 : 0 < hgMinProd (a - h) * hgMinProd (b - 2 * h) :=
        Nat.mul_pos (hgMinProd_pos _) (hgMinProd_pos _)
      calc
        hgMinProd (2 * h) * hgMinProd r
            = ((2 * h - 1) * hgMinProd h * hgMinProd h) *
                ((r - 1) * hgMinProd (2 * h) * hgMinProd (r - 2 * h)) :=
              congrArg₂ (· * ·) hP2h_eq hPr
        _ = ((2 * h - 1) * (r - 1) * (hgMinProd (2 * h) * hgMinProd h)) *
              (hgMinProd h * hgMinProd (r - 2 * h)) := by ring
        _ < ((a - 1) * (b - 1) * (hgMinProd (2 * h) * hgMinProd h)) *
              (hgMinProd (a - h) * hgMinProd (b - 2 * h)) :=
              mul_lt_mul_of_lt_of_le_of_pos hlt1 hcancel hpos2
        _ = hgMinProd a * hgMinProd b := by rw [hPa, hPb]; ring

/-- Core Hammersley–Grimmett strict optimality theorem: for every $n \ge 3$ and every root split
$a + b = n$ ($a, b \ge 1$) that differs from `(hammersleySplit n, n - hammersleySplit n)` up to
swapping the two children,
`hgMinProd (hammersleySplit n) * hgMinProd (n - hammersleySplit n) < hgMinProd a * hgMinProd b`. -/
theorem hgMinProd_lt_of_ne_split :
    ∀ {n a b : ℕ}, 3 ≤ n → 1 ≤ a → 1 ≤ b → a + b = n →
      ¬ ((a = hammersleySplit n ∧ b = n - hammersleySplit n) ∨
        (a = n - hammersleySplit n ∧ b = hammersleySplit n)) →
      hgMinProd (hammersleySplit n) * hgMinProd (n - hammersleySplit n) <
        hgMinProd a * hgMinProd b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn ha hb hsum hne
    have ih_le : ∀ {m x y : ℕ}, 2 ≤ m → m < n → 1 ≤ x → 1 ≤ y → x + y = m →
        hgMinProd m ≤ (m - 1) * hgMinProd x * hgMinProd y := by
      intro m x y hm2 hm_lt hx hy hxy
      rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
      · obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 1 := by omega
        simp
      · rw [hgMinProd_of_ge_two hm2]
        by_cases hsplit :
            (x = hammersleySplit m ∧ y = m - hammersleySplit m) ∨
              (x = m - hammersleySplit m ∧ y = hammersleySplit m)
        · rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact le_rfl
          · exact le_of_eq (by ring)
        · have hlt := ih m hm_lt hm3 hx hy hxy hsplit
          calc
            (m - 1) * hgMinProd (hammersleySplit m) * hgMinProd (m - hammersleySplit m)
                = (m - 1) *
                    (hgMinProd (hammersleySplit m) * hgMinProd (m - hammersleySplit m)) := by ring
            _ ≤ (m - 1) * (hgMinProd x * hgMinProd y) := Nat.mul_le_mul_left _ (le_of_lt hlt)
            _ = (m - 1) * hgMinProd x * hgMinProd y := by ring
    rcases le_or_gt a b with hab | hba
    · exact hgMinProd_lt_of_ne_split_le hn ha hb hab hsum hne ih_le
    · rw [mul_comm (hgMinProd a)]
      exact hgMinProd_lt_of_ne_split_le hn hb ha (le_of_lt hba) (by omega)
        (fun h ↦ hne (by omega)) ih_le

/-- Non-strict optimality lower bound for `hgMinProd`: for every $n \ge 2$ and every split
$a + b = n$ with $a, b \ge 1$, `hgMinProd n ≤ (n - 1) * hgMinProd a * hgMinProd b`. -/
theorem hgMinProd_le_mul {n a b : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = n) :
    hgMinProd n ≤ (n - 1) * hgMinProd a * hgMinProd b := by
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
  · obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
    simp
  · rw [hgMinProd_of_ge_two hn]
    by_cases hsplit :
        (a = hammersleySplit n ∧ b = n - hammersleySplit n) ∨
          (a = n - hammersleySplit n ∧ b = hammersleySplit n)
    · rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_rfl
      · exact le_of_eq (by ring)
    · have hlt := hgMinProd_lt_of_ne_split hn3 ha hb hsum hsplit
      calc
        (n - 1) * hgMinProd (hammersleySplit n) * hgMinProd (n - hammersleySplit n)
            = (n - 1) *
                (hgMinProd (hammersleySplit n) * hgMinProd (n - hammersleySplit n)) := by ring
        _ ≤ (n - 1) * (hgMinProd a * hgMinProd b) := Nat.mul_le_mul_left _ (le_of_lt hlt)
        _ = (n - 1) * hgMinProd a * hgMinProd b := by ring

/-! ### 3. Labeled-History Count `hgHistoryCount` and Strict Monotonicity -/

/-- Number of non-simultaneous labeled histories $N(U_n^*)$ of the maximally probable $n$-leaf
strictly bifurcating unlabeled topology $U_n^*$. -/
def hgHistoryCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 =>
    Nat.choose (n + 1) (hammersleySplit (n + 3) - 1) *
      hgHistoryCount (hammersleySplit (n + 3)) *
      hgHistoryCount (n + 3 - hammersleySplit (n + 3))
termination_by n => n
decreasing_by
  · exact hammersleySplit_lt_of_ge_two (by omega)
  · have hpos : 0 < hammersleySplit (n + 3) := hammersleySplit_pos_of_ge_two (by omega)
    omega

/-- Evaluation of `hgHistoryCount` at `0`. -/
@[simp, grind =]
theorem hgHistoryCount_zero : hgHistoryCount 0 = 1 := by
  rw [hgHistoryCount]

/-- Evaluation of `hgHistoryCount` at `1`. -/
@[simp, grind =]
theorem hgHistoryCount_one : hgHistoryCount 1 = 1 := by
  rw [hgHistoryCount]

/-- Evaluation of `hgHistoryCount` at `2`. -/
@[simp, grind =]
theorem hgHistoryCount_two : hgHistoryCount 2 = 1 := by
  rw [hgHistoryCount]

/-- Recurrence equation for `hgHistoryCount (n + 3)`. -/
theorem hgHistoryCount_add_three (n : ℕ) :
    hgHistoryCount (n + 3) =
      Nat.choose (n + 1) (hammersleySplit (n + 3) - 1) *
        hgHistoryCount (hammersleySplit (n + 3)) *
        hgHistoryCount (n + 3 - hammersleySplit (n + 3)) := by
  rw [hgHistoryCount]

/-- Uniform binomial recurrence for `hgHistoryCount n` for every $n \ge 2$. -/
theorem hgHistoryCount_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    hgHistoryCount n =
      Nat.choose (n - 2) (hammersleySplit n - 1) *
        hgHistoryCount (hammersleySplit n) *
        hgHistoryCount (n - hammersleySplit n) := by
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simpa using hgHistoryCount_add_three k

/-- Factorial duality `hgHistoryCount n * hgMinProd n = (n - 1)!` for every $n \ge 1$. -/
theorem hgHistoryCount_mul_hgMinProd {n : ℕ} (hn : 1 ≤ n) :
    hgHistoryCount n * hgMinProd n = (n - 1).factorial := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
    · simp
    · simp
    · set t := hammersleySplit n
      have ht1 : 1 ≤ t := one_le_hammersleySplit (by omega)
      have ht_lt : t < n := hammersleySplit_lt_of_ge_two (by omega)
      have hnt1 : 1 ≤ n - t := by omega
      have hnt_lt : n - t < n := by omega
      have ih1 : hgHistoryCount t * hgMinProd t = (t - 1).factorial := ih t ht_lt ht1
      have ih2 : hgHistoryCount (n - t) * hgMinProd (n - t) = (n - t - 1).factorial :=
        ih (n - t) hnt_lt hnt1
      have hchoose :
          Nat.choose (n - 2) (t - 1) * (t - 1).factorial * (n - t - 1).factorial =
            (n - 2).factorial := by
        have hsub : n - 2 - (t - 1) = n - t - 1 := by omega
        simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show t - 1 ≤ n - 2 by omega)
      rw [hgHistoryCount_of_ge_two (by omega), hgMinProd_of_ge_two (by omega)]
      change (Nat.choose (n - 2) (t - 1) * hgHistoryCount t * hgHistoryCount (n - t)) *
          ((n - 1) * hgMinProd t * hgMinProd (n - t)) = (n - 1).factorial
      calc
        (Nat.choose (n - 2) (t - 1) * hgHistoryCount t * hgHistoryCount (n - t)) *
            ((n - 1) * hgMinProd t * hgMinProd (n - t))
            = (n - 1) * (Nat.choose (n - 2) (t - 1) * (hgHistoryCount t * hgMinProd t) *
                (hgHistoryCount (n - t) * hgMinProd (n - t))) := by ring
        _ = (n - 1) *
              (Nat.choose (n - 2) (t - 1) * (t - 1).factorial * (n - t - 1).factorial) := by
              rw [ih1, ih2]
        _ = (n - 1) * (n - 2).factorial := by rw [hchoose]
        _ = (n - 1).factorial := by
              obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
              have hm2 : n - 2 = m := by omega
              rw [hm, hm2, Nat.factorial_succ]

/-- Strict positivity of `hgHistoryCount n` for every $n : \mathbb{N}$. -/
theorem hgHistoryCount_pos (n : ℕ) : 0 < hgHistoryCount n := by
  rcases (show n = 0 ∨ 1 ≤ n by omega) with rfl | hn1
  · simp
  · have hmul := hgHistoryCount_mul_hgMinProd hn1
    have hfac : 0 < (n - 1).factorial := Nat.factorial_pos _
    rw [← hmul] at hfac
    exact Nat.pos_of_mul_pos_right hfac

/-- Evaluation of `hgHistoryCount` at `3`. -/
@[simp, grind =]
theorem hgHistoryCount_three : hgHistoryCount 3 = 1 := by
  simpa using hgHistoryCount_add_three 0

/-- Evaluation of `hgHistoryCount` at `4`. -/
@[simp, grind =]
theorem hgHistoryCount_four : hgHistoryCount 4 = 2 := by
  simpa [hammersleySplit_four] using hgHistoryCount_add_three 1

/-- Evaluation of `hgHistoryCount` at `5`. -/
@[simp, grind =]
theorem hgHistoryCount_five : hgHistoryCount 5 = 3 := by
  simpa [hammersleySplit_five] using hgHistoryCount_add_three 2

/-- Evaluation of `hgHistoryCount` at `6`. -/
@[simp, grind =]
theorem hgHistoryCount_six : hgHistoryCount 6 = 8 := by
  simpa [hammersleySplit_six, hgHistoryCount_four] using hgHistoryCount_add_three 3

/-- Evaluation of `hgHistoryCount` at `7`. -/
@[simp, grind =]
theorem hgHistoryCount_seven : hgHistoryCount 7 = 20 := by
  have h := hgHistoryCount_add_three 4
  rw [show 4 + 3 = 7 from rfl, hammersleySplit_seven] at h
  norm_num [hgHistoryCount_four, hgHistoryCount_three] at h ⊢
  exact h

/-- Evaluation of `hgHistoryCount` at `8`. -/
@[simp, grind =]
theorem hgHistoryCount_eight : hgHistoryCount 8 = 80 := by
  have h := hgHistoryCount_add_three 5
  rw [show 5 + 3 = 8 from rfl, hammersleySplit_eight] at h
  norm_num [hgHistoryCount_four] at h ⊢
  exact h

/-- Base values of `hgHistoryCount n` for $n = 3, 4, 5, 6, 7, 8$:
`[1, 2, 3, 8, 20, 80]`. -/
theorem hgHistoryCount_base_values :
    hgHistoryCount 3 = 1 ∧
      hgHistoryCount 4 = 2 ∧
      hgHistoryCount 5 = 3 ∧
      hgHistoryCount 6 = 8 ∧
      hgHistoryCount 7 = 20 ∧
      hgHistoryCount 8 = 80 := by
  simp

private lemma split_history_mul_minProd {n a b : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsum : a + b = n) :
    (Nat.choose (n - 2) (a - 1) * hgHistoryCount a * hgHistoryCount b) *
        ((n - 1) * hgMinProd a * hgMinProd b) = (n - 1).factorial := by
  have ih1 := hgHistoryCount_mul_hgMinProd ha
  have ih2 := hgHistoryCount_mul_hgMinProd hb
  have hchoose :
      Nat.choose (n - 2) (a - 1) * (a - 1).factorial * (b - 1).factorial = (n - 2).factorial := by
    have hsub : n - 2 - (a - 1) = b - 1 := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ n - 2 by omega)
  calc
    (Nat.choose (n - 2) (a - 1) * hgHistoryCount a * hgHistoryCount b) *
        ((n - 1) * hgMinProd a * hgMinProd b)
        = (n - 1) * (Nat.choose (n - 2) (a - 1) * (hgHistoryCount a * hgMinProd a) *
            (hgHistoryCount b * hgMinProd b)) := by ring
    _ = (n - 1) * (Nat.choose (n - 2) (a - 1) * (a - 1).factorial * (b - 1).factorial) := by
          rw [ih1, ih2]
    _ = (n - 1) * (n - 2).factorial := by rw [hchoose]
    _ = (n - 1).factorial := by
          obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
          have hm2 : n - 2 = m := by omega
          rw [hm, hm2, Nat.factorial_succ]

/-- Every root split $a + b = n$ ($n \ge 2$, $a, b \ge 1$) yields at most `hgHistoryCount n`
labeled histories when its two child subtrees carry optimal counts. -/
theorem hgHistoryCount_split_le {n a b : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsum : a + b = n) :
    Nat.choose (n - 2) (a - 1) * hgHistoryCount a * hgHistoryCount b ≤ hgHistoryCount n := by
  have hid1 := split_history_mul_minProd hn ha hb hsum
  have hid2 := hgHistoryCount_mul_hgMinProd (show 1 ≤ n by omega)
  have hle := hgMinProd_le_mul hn ha hb hsum
  have hpos : 0 < hgMinProd n := hgMinProd_pos n
  by_contra hlt
  push Not at hlt
  have hstrict :
      hgHistoryCount n * hgMinProd n <
        (Nat.choose (n - 2) (a - 1) * hgHistoryCount a * hgHistoryCount b) *
          ((n - 1) * hgMinProd a * hgMinProd b) :=
    mul_lt_mul_of_lt_of_le_of_pos hlt hle
      (Nat.mul_pos (Nat.mul_pos (by omega) (hgMinProd_pos a)) (hgMinProd_pos b))
  omega

/-- Strict optimality of the Hammersley–Grimmett split directly for `hgHistoryCount`: for $n \ge 3$
and any split $a + b = n$ ($a, b \ge 1$) distinct from `(hammersleySplit n, n - hammersleySplit n)`
up to swapping,
`Nat.choose (n - 2) (a - 1) * hgHistoryCount a * hgHistoryCount b < hgHistoryCount n`. -/
theorem hgHistoryCount_split_lt_of_ne_split {n a b : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsum : a + b = n)
    (hne : ¬ ((a = hammersleySplit n ∧ b = n - hammersleySplit n) ∨
      (a = n - hammersleySplit n ∧ b = hammersleySplit n))) :
    Nat.choose (n - 2) (a - 1) * hgHistoryCount a * hgHistoryCount b < hgHistoryCount n := by
  have hid1 := split_history_mul_minProd (by omega) ha hb hsum
  have hid2 := hgHistoryCount_mul_hgMinProd (show 1 ≤ n by omega)
  have hlt_prod : hgMinProd n < (n - 1) * hgMinProd a * hgMinProd b := by
    rw [hgMinProd_of_ge_two (by omega)]
    have hlt := hgMinProd_lt_of_ne_split hn ha hb hsum hne
    calc
      (n - 1) * hgMinProd (hammersleySplit n) * hgMinProd (n - hammersleySplit n)
          = (n - 1) * (hgMinProd (hammersleySplit n) * hgMinProd (n - hammersleySplit n)) := by
            ring
      _ < (n - 1) * (hgMinProd a * hgMinProd b) :=
            Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ = (n - 1) * hgMinProd a * hgMinProd b := by ring
  by_contra hge
  push Not at hge
  have hpos_L : 0 < Nat.choose (n - 2) (a - 1) * hgHistoryCount a * hgHistoryCount b :=
    Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (hgHistoryCount_pos a))
      (hgHistoryCount_pos b)
  have hstrict :
      hgHistoryCount n * hgMinProd n <
        (Nat.choose (n - 2) (a - 1) * hgHistoryCount a * hgHistoryCount b) *
          ((n - 1) * hgMinProd a * hgMinProd b) := by
    calc
      hgHistoryCount n * hgMinProd n
          < hgHistoryCount n * ((n - 1) * hgMinProd a * hgMinProd b) :=
            Nat.mul_lt_mul_of_pos_left hlt_prod (hgHistoryCount_pos n)
      _ ≤ (Nat.choose (n - 2) (a - 1) * hgHistoryCount a * hgHistoryCount b) *
            ((n - 1) * hgMinProd a * hgMinProd b) :=
            Nat.mul_le_mul_right _ hge
  omega

/-- Stepwise strict monotonicity `hgHistoryCount n < hgHistoryCount (n + 1)` for every $n \ge 3$,
proved via the two-case dyadic binomial comparison
(`hammersleySplit (n + 1) = hammersleySplit n` versus the dyadic jump `n = 3 * 2 ^ ℓ` where
`hammersleySplit (n + 1) = 2 * hammersleySplit n`). -/
theorem hgHistoryCount_lt_succ {n : ℕ} (hn : 3 ≤ n) :
    hgHistoryCount n < hgHistoryCount (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n ≤ 7 ∨ 8 ≤ n by omega) with hn7 | hn8
    · interval_cases n <;> simp
    · set ℓ := Nat.log 2 (2 * (n - 1) / 3)
      have hℓ2 : 2 ≤ ℓ := by
        apply Nat.le_log_of_pow_le (by decide : 1 < 2)
        omega
      set p := 2 ^ ℓ
      have hp4 : 4 ≤ p :=
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ2
      have hsplit_n : hammersleySplit n = p := hammersleySplit_of_ge_two (by omega)
      have hbnd : 3 * p < 2 * n ∧ n ≤ 3 * p :=
        (hammersleySplit_eq_two_pow_iff (by omega)).mp hsplit_n
      rcases (show n < 3 * p ∨ n = 3 * p by omega) with hlt3p | heq3p
      · -- Case (i): `hammersleySplit (n + 1) = hammersleySplit n = p`
        have hsplit_succ : hammersleySplit (n + 1) = p :=
          (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
        have hchoose_lt : Nat.choose (n - 2) (p - 1) < Nat.choose (n - 1) (p - 1) := by
          have hn_eq : n - 1 = (n - 2) + 1 := by omega
          have hp_eq : p - 1 = (p - 2) + 1 := by omega
          rw [hn_eq, hp_eq, Nat.choose_succ_succ']
          have hpos_c : 0 < Nat.choose (n - 2) (p - 2) := Nat.choose_pos (by omega)
          omega
        have hsub_ge3 : 3 ≤ n - p := by omega
        have hih_sub : hgHistoryCount (n - p) < hgHistoryCount (n + 1 - p) := by
          have hsub_succ : n + 1 - p = (n - p) + 1 := by omega
          rw [hsub_succ]
          exact ih (n - p) (by omega) hsub_ge3
        rw [hgHistoryCount_of_ge_two (n := n) (by omega),
          hgHistoryCount_of_ge_two (n := n + 1) (by omega), hsplit_n, hsplit_succ]
        have hlt_left :
            Nat.choose (n - 2) (p - 1) * hgHistoryCount p <
              Nat.choose (n - 1) (p - 1) * hgHistoryCount p :=
          Nat.mul_lt_mul_of_pos_right hchoose_lt (hgHistoryCount_pos p)
        exact mul_lt_mul_of_lt_of_le_of_pos hlt_left (le_of_lt hih_sub)
          (hgHistoryCount_pos (n + 1 - p))
      · -- Case (ii): `n = 3 * p`, `hammersleySplit (n + 1) = 2 * p`, remainder `p + 1`
        have hsplit_succ : hammersleySplit (n + 1) = 2 * p := by
          have h2p : 2 * p = 2 ^ (ℓ + 1) := by ring
          rw [h2p]
          exact (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
        have hsub_n : n - p = 2 * p := by omega
        have hsub_succ : n + 1 - 2 * p = p + 1 := by omega
        have hbinom_id :
            (3 * p - 1) * Nat.choose (3 * p - 2) (p - 1) =
              p * Nat.choose (3 * p - 1) (2 * p - 1) := by
          have h1 :
              (3 * p - 1) * Nat.choose (3 * p - 2) (p - 1) =
                Nat.choose (3 * p - 1) p * p := by
            simpa [show 3 * p - 2 + 1 = 3 * p - 1 by omega, show p - 1 + 1 = p by omega] using
              Nat.add_one_mul_choose_eq (3 * p - 2) (p - 1)
          have h2 : Nat.choose (3 * p - 1) (2 * p - 1) = Nat.choose (3 * p - 1) p := by
            have hsym := Nat.choose_symm (show p ≤ 3 * p - 1 by omega)
            simpa [show 3 * p - 1 - p = 2 * p - 1 by omega] using hsym
          rw [h2, mul_comm p]
          exact h1
        have hih_p : hgHistoryCount p < hgHistoryCount (p + 1) :=
          ih p (by omega) (by omega)
        have hratio : p * hgHistoryCount p < (3 * p - 1) * hgHistoryCount (p + 1) :=
          mul_lt_mul_of_lt_of_le_of_pos (by omega) (le_of_lt hih_p) (hgHistoryCount_pos (p + 1))
        have hC_pos : 0 < Nat.choose (3 * p - 2) (p - 1) * hgHistoryCount (2 * p) :=
          Nat.mul_pos (Nat.choose_pos (by omega)) (hgHistoryCount_pos (2 * p))
        apply Nat.lt_of_mul_lt_mul_left (a := p)
        rw [hgHistoryCount_of_ge_two (n := n) (by omega),
          hgHistoryCount_of_ge_two (n := n + 1) (by omega),
          hsplit_n, hsplit_succ, hsub_n, hsub_succ]
        rw [show n - 2 = 3 * p - 2 by omega, show n + 1 - 2 = 3 * p - 1 by omega]
        calc
          p * (Nat.choose (3 * p - 2) (p - 1) * hgHistoryCount p * hgHistoryCount (2 * p))
              = (Nat.choose (3 * p - 2) (p - 1) * hgHistoryCount (2 * p)) *
                  (p * hgHistoryCount p) := by ring
          _ < (Nat.choose (3 * p - 2) (p - 1) * hgHistoryCount (2 * p)) *
                ((3 * p - 1) * hgHistoryCount (p + 1)) :=
                Nat.mul_lt_mul_of_pos_left hratio hC_pos
          _ = ((3 * p - 1) * Nat.choose (3 * p - 2) (p - 1)) *
                hgHistoryCount (2 * p) * hgHistoryCount (p + 1) := by ring
          _ = (p * Nat.choose (3 * p - 1) (2 * p - 1)) *
                hgHistoryCount (2 * p) * hgHistoryCount (p + 1) := by rw [hbinom_id]
          _ = p * (Nat.choose (3 * p - 1) (2 * p - 1) *
                hgHistoryCount (2 * p) * hgHistoryCount (p + 1)) := by ring

/-- Strict monotonicity of `hgHistoryCount` on $\{n \in \mathbb{N} \mid 3 \le n\}$. -/
theorem strictMonoOn_hgHistoryCount : StrictMonoOn hgHistoryCount (Set.Ici 3) := by
  intro a ha b hb hab
  have ha3 : 3 ≤ a := ha
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hb hab
  induction d with
  | zero => exact hgHistoryCount_lt_succ ha3
  | succ d ihd =>
    rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega]
    exact lt_trans ihd (hgHistoryCount_lt_succ (by omega))

end Papers.arxiv_2511_16799
