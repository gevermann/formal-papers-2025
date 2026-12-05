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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# First-Event Block Collections and Multinomial Weights (`Section 3.2.1`)

This module formalizes the combinatorial block-counting and multinomial weight identities needed
for Section 3.2.1 of Emily H. Dickey and Noah A. Rosenberg (`arXiv:2511.16799v1`), establishing:
- `validSimEventTuples`: valid first-event group-size multiplicity profiles `x : ℕ → ℕ`
  supported in `Finset.Icc 2 r` with `2 ≤ ∑ j ∈ Finset.Icc 2 r, j * x j ≤ n`.
- `simMultinomialDenom`, `simMultinomialWeight`, `simFallingChoose`: exact divisibility of the
  multinomial denominator into `n!` (`simMultinomialDenom_dvd_factorial`) and equivalence with the
  sequential falling-choose product formula (`simMultinomialWeight_eq_fallingChoose`).
- `IsValidBlockCollection`, `ValidBlockCollection`,
  `card_validBlockCollection_eq_simMultinomialWeight`: exact enumeration of pairwise-disjoint block
  collections in `Fin n` realizing a profile `x`.

All results rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

/-! ### 1. Event-Profile Tuples, Multinomial Weights, and Falling-Choose Products -/

private def extendZeroEmb (s : Finset ℕ) : (Π j ∈ s, ℕ) ↪ ℕ → ℕ where
  toFun f j := if hj : j ∈ s then f j hj else 0
  inj' f₁ f₂ h := by funext j hj; simpa [hj] using congrFun h j

private lemma extendZeroEmb_mem {s : Finset ℕ} (f : Π j ∈ s, ℕ) {j : ℕ} (hj : j ∈ s) :
    extendZeroEmb s f j = f j hj := by
  change (if h : j ∈ s then f j h else 0) = f j hj
  split_ifs
  rfl

private lemma extendZeroEmb_notMem {s : Finset ℕ} (f : Π j ∈ s, ℕ) {j : ℕ} (hj : j ∉ s) :
    extendZeroEmb s f j = 0 := by
  change (if h : j ∈ s then f j h else 0) = 0
  split_ifs
  rfl

/-- The finite set of valid first-event group-size multiplicity profiles `x : ℕ → ℕ` supported
in `Finset.Icc 2 r` with `2 ≤ ∑ j ∈ Finset.Icc 2 r, j * x j ≤ n`. -/
def validSimEventTuples (r n : ℕ) : Finset (ℕ → ℕ) :=
  (((Finset.Icc 2 r).pi fun _ ↦ Finset.range (n + 1)).map
    (extendZeroEmb (Finset.Icc 2 r))).filter
    fun x ↦ 2 ≤ ∑ j ∈ Finset.Icc 2 r, j * x j ∧ ∑ j ∈ Finset.Icc 2 r, j * x j ≤ n

/-- Membership characterization for `validSimEventTuples r n`. -/
@[simp, grind =]
theorem mem_validSimEventTuples_iff {r n : ℕ} {x : ℕ → ℕ} :
    x ∈ validSimEventTuples r n ↔
      (∀ j, j ∉ Finset.Icc 2 r → x j = 0) ∧
        2 ≤ ∑ j ∈ Finset.Icc 2 r, j * x j ∧ ∑ j ∈ Finset.Icc 2 r, j * x j ≤ n := by
  simp only [validSimEventTuples, Finset.mem_filter, Finset.mem_map, Finset.mem_pi,
    Finset.mem_range]
  refine ⟨fun ⟨⟨f, _, heq⟩, h2, hle⟩ ↦
    ⟨fun j hj ↦ heq ▸ extendZeroEmb_notMem f hj, h2, hle⟩, ?_⟩
  rintro ⟨hsupp, h2, hle⟩
  refine ⟨⟨fun j _ ↦ x j, fun j hj ↦ ?_, ?_⟩, h2, hle⟩
  · have hj2 := (Finset.mem_Icc.mp hj).1
    have ht := Finset.single_le_sum (f := fun k ↦ k * x k) (fun _ _ ↦ Nat.zero_le _) hj
    have hm := Nat.mul_le_mul_right (x j) hj2; dsimp only; omega
  · funext j; by_cases hj : j ∈ Finset.Icc 2 r
    · exact extendZeroEmb_mem _ hj
    · rw [extendZeroEmb_notMem _ hj, hsupp j hj]

/-- When `r < 2`, there are no valid first-event tuples. -/
theorem validSimEventTuples_eq_empty_of_lt_two {r n : ℕ} (hr : r < 2) :
    validSimEventTuples r n = ∅ := by
  ext x; simp [Finset.Icc_eq_empty (by omega : ¬ 2 ≤ r)]

/-- When `n < 2`, there are no valid first-event tuples. -/
theorem validSimEventTuples_eq_empty_of_lt_two_n {r n : ℕ} (hn : n < 2) :
    validSimEventTuples r n = ∅ := by
  ext x; simp only [mem_validSimEventTuples_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, h2, hle⟩; omega

/-- Arithmetic identity `∑ (j - 1) * x j + ∑ x j = ∑ j * x j` on `Finset.Icc 2 r`. -/
theorem sum_pred_mul_add_sum_eq (r : ℕ) (x : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j + ∑ j ∈ Finset.Icc 2 r, x j =
      ∑ j ∈ Finset.Icc 2 r, j * x j := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have := (Finset.mem_Icc.mp hj).1; rw [← add_one_mul, Nat.sub_add_cancel (by omega)]

/-- Every `x ∈ validSimEventTuples r n` reduces `n` to at least `1` and strictly less than `n`. -/
theorem sub_sum_pred_mul_bounds {r n : ℕ} {x : ℕ → ℕ} (hx : x ∈ validSimEventTuples r n) :
    1 ≤ ∑ j ∈ Finset.Icc 2 r, x j ∧
      1 ≤ ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j ∧
      1 ≤ n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j ∧
      n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j < n := by
  obtain ⟨_, h2, hle⟩ := mem_validSimEventTuples_iff.mp hx
  have hsum := sum_pred_mul_add_sum_eq r x
  have hle_sum : ∑ j ∈ Finset.Icc 2 r, x j ≤ ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j :=
    Finset.sum_le_sum fun j hj ↦
      Nat.le_mul_of_pos_left (x j) (by have := (Finset.mem_Icc.mp hj).1; omega)
  have hpos_x : 1 ≤ ∑ j ∈ Finset.Icc 2 r, x j := by
    by_contra h0
    have hsum0 : ∑ j ∈ Finset.Icc 2 r, j * x j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hx0 : x j ≤ 0 :=
        (Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) hj).trans (by omega)
      simp [Nat.eq_zero_of_le_zero hx0]
    omega
  omega

/-- Multinomial denominator for first-event profile `x` on `n` leaves and bound `r`. -/
def simMultinomialDenom (r n : ℕ) (x : ℕ → ℕ) : ℕ :=
  (∏ j ∈ Finset.Icc 2 r, j.factorial ^ x j * (x j).factorial) *
    (n - ∑ j ∈ Finset.Icc 2 r, j * x j).factorial

/-- Unfolded characterization of `simMultinomialDenom`. -/
theorem simMultinomialDenom_def (r n : ℕ) (x : ℕ → ℕ) :
    simMultinomialDenom r n x =
      (∏ j ∈ Finset.Icc 2 r, j.factorial ^ x j * (x j).factorial) *
        (n - ∑ j ∈ Finset.Icc 2 r, j * x j).factorial := by rfl

/-- `simMultinomialDenom r n x` is always positive. -/
theorem simMultinomialDenom_pos (r n : ℕ) (x : ℕ → ℕ) : 0 < simMultinomialDenom r n x :=
  Nat.mul_pos (Finset.prod_pos fun j _ ↦
    Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos j)) (Nat.factorial_pos (x j)))
    (Nat.factorial_pos _)

/-- Multinomial weight of coalescing first-event profile `x` on `n` leaves with bound `r`. -/
def simMultinomialWeight (r n : ℕ) (x : ℕ → ℕ) : ℕ :=
  n.factorial / simMultinomialDenom r n x

/-- Unfolded characterization of `simMultinomialWeight`. -/
theorem simMultinomialWeight_def (r n : ℕ) (x : ℕ → ℕ) :
    simMultinomialWeight r n x =
      n.factorial /
        ((∏ j ∈ Finset.Icc 2 r, j.factorial ^ x j * (x j).factorial) *
          (n - ∑ j ∈ Finset.Icc 2 r, j * x j).factorial) := by rfl

/-- Sequential falling-choose product formula matching lines 336–343 of `mainForArxiv.tex`. -/
def simFallingChoose (r n : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 2 r,
    (∏ i ∈ Finset.range (x j),
      (n - ∑ k ∈ Finset.Ico 2 j, k * x k - i * j).choose j) / (x j).factorial

/-- Unfolded characterization of `simFallingChoose`. -/
theorem simFallingChoose_def (r n : ℕ) (x : ℕ → ℕ) :
    simFallingChoose r n x =
      ∏ j ∈ Finset.Icc 2 r,
        (∏ i ∈ Finset.range (x j),
          (n - ∑ k ∈ Finset.Ico 2 j, k * x k - i * j).choose j) / (x j).factorial := by rfl

private lemma factorial_mul_pow_dvd_mul_factorial (m j : ℕ) (hj : 1 ≤ j) :
    m.factorial * j.factorial ^ m ∣ (m * j).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ m * j + j - 1)
    rw [show m * j + j - 1 - (j - 1) = m * j by omega] at hch
    have hfj : j * (j - 1).factorial = j.factorial := Nat.mul_factorial_pred (by omega)
    have hfmj : ((m + 1) * j).factorial = ((m + 1) * j) * (m * j + j - 1).factorial := by
      have heq : (m + 1) * j = (m * j + j - 1) + 1 := by
        have : (m + 1) * j = m * j + j := by ring
        omega
      conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
    have hmul : ((m + 1) * j).factorial =
        (m * j + j - 1).choose (j - 1) * ((m + 1) * j.factorial * (m * j).factorial) := by
      rw [hfmj, ← hch, ← hfj]; ring
    have hdvd : (m + 1) * j.factorial * (m * j).factorial ∣ ((m + 1) * j).factorial :=
      ⟨_, by rw [hmul]; ring⟩
    rw [Nat.factorial_succ, pow_succ,
      show (m + 1) * m.factorial * (j.factorial ^ m * j.factorial) =
        (m + 1) * j.factorial * (m.factorial * j.factorial ^ m) by ring]
    exact (mul_dvd_mul_left ((m + 1) * j.factorial) ih).trans hdvd

/-- Factorial telescoping identity for a single group size `j`. -/
theorem prod_choose_sub_mul_factorial_eq (M m j : ℕ) (hm : m * j ≤ M) :
    (∏ i ∈ Finset.range m, (M - i * j).choose j) * j.factorial ^ m * (M - m * j).factorial =
      M.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m * j ≤ M := le_trans (Nat.mul_le_mul_right j (Nat.le_succ m)) hm
    have hjle : j ≤ M - m * j := by rw [add_one_mul] at hm; omega
    have hstep := Nat.choose_mul_factorial_mul_factorial hjle
    rw [← show M - (m + 1) * j = M - m * j - j by rw [Nat.sub_sub, add_one_mul]] at hstep
    rw [Finset.prod_range_succ, pow_succ]
    calc _ = ((∏ i ∈ Finset.range m, (M - i * j).choose j) * j.factorial ^ m) *
        ((M - m * j).choose j * j.factorial * (M - (m + 1) * j).factorial) := by ring
      _ = (∏ i ∈ Finset.range m, (M - i * j).choose j) * j.factorial ^ m *
          (M - m * j).factorial := by rw [hstep]
      _ = M.factorial := ih hm'

/-- Divisibility of sequential falling-choose products by `m!`. -/
theorem factorial_dvd_prod_choose_sub (M m j : ℕ) (hj : 1 ≤ j) :
    m.factorial ∣ ∏ i ∈ Finset.range m, (M - i * j).choose j := by
  by_cases hm : m * j ≤ M
  · have h1 : m.factorial * j.factorial ^ m * (M - m * j).factorial ∣ M.factorial :=
      (mul_dvd_mul_right (factorial_mul_pow_dvd_mul_factorial m j hj) _).trans
        ⟨M.choose (m * j), by rw [← Nat.choose_mul_factorial_mul_factorial hm]; ring⟩
    rw [← prod_choose_sub_mul_factorial_eq M m j hm] at h1
    exact Nat.dvd_of_mul_dvd_mul_right
      (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos j)) (Nat.factorial_pos _))
      (by simpa [mul_assoc] using h1)
  · have hi0 : M / j < m := by
      by_contra hge
      have := (Nat.mul_le_mul_right j (by omega : m ≤ M / j)).trans (Nat.div_mul_le_self M j)
      omega
    have hlt : M - (M / j) * j < j := by
      have := Nat.mod_lt M (by omega : 0 < j)
      have := Nat.div_add_mod M j; rw [mul_comm j] at this; omega
    have hz : ∏ i ∈ Finset.range m, (M - i * j).choose j = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hi0) (Nat.choose_eq_zero_of_lt hlt)
    rw [hz]
    exact dvd_zero _

/-- Telescoping product identity for sequential falling-choose over `Finset.Ico 2 b`. -/
theorem fallingChoose_Ico_mul_eq (n : ℕ) (x : ℕ → ℕ) :
    ∀ b : ℕ, ∑ j ∈ Finset.Ico 2 b, j * x j ≤ n →
      (∏ j ∈ Finset.Ico 2 b,
        (∏ i ∈ Finset.range (x j),
          (n - ∑ k ∈ Finset.Ico 2 j, k * x k - i * j).choose j) / (x j).factorial) *
        (∏ j ∈ Finset.Ico 2 b, j.factorial ^ x j * (x j).factorial) *
          (n - ∑ j ∈ Finset.Ico 2 b, j * x j).factorial = n.factorial
  | 0, _ => by simp
  | b + 1, hle => by
    by_cases hb : 2 ≤ b
    · have hle_prev : ∑ j ∈ Finset.Ico 2 b, j * x j ≤ n := by
        rw [Finset.sum_Ico_succ_top hb] at hle; exact le_trans (Nat.le_add_right _ _) hle
      have hbx : x b * b ≤ n - ∑ k ∈ Finset.Ico 2 b, k * x k := by
        rw [Finset.sum_Ico_succ_top hb] at hle; rw [mul_comm]; omega
      set Q := ∏ i ∈ Finset.range (x b), (n - ∑ k ∈ Finset.Ico 2 b, k * x k - i * b).choose b
      have hdiv : (Q / (x b).factorial) * (x b).factorial = Q :=
        Nat.div_mul_cancel (factorial_dvd_prod_choose_sub _ _ _ (by omega))
      have hsingle := prod_choose_sub_mul_factorial_eq
        (n - ∑ k ∈ Finset.Ico 2 b, k * x k) (x b) b hbx
      have hsub : n - ∑ k ∈ Finset.Ico 2 b, k * x k - x b * b =
          n - ∑ j ∈ Finset.Ico 2 (b + 1), j * x j := by
        rw [Finset.sum_Ico_succ_top hb, Nat.sub_sub, mul_comm (x b) b]
      have hsingle' : (Q / (x b).factorial) * (b.factorial ^ x b * (x b).factorial) *
          (n - ∑ j ∈ Finset.Ico 2 (b + 1), j * x j).factorial =
          (n - ∑ k ∈ Finset.Ico 2 b, k * x k).factorial := by
        rw [← hsub, show (Q / (x b).factorial) * (b.factorial ^ x b * (x b).factorial) *
          (n - ∑ k ∈ Finset.Ico 2 b, k * x k - x b * b).factorial =
          ((Q / (x b).factorial) * (x b).factorial) * b.factorial ^ x b *
          (n - ∑ k ∈ Finset.Ico 2 b, k * x k - x b * b).factorial by ring, hdiv, hsingle]
      rw [Finset.prod_Ico_succ_top hb, Finset.prod_Ico_succ_top hb]
      calc _ = ((∏ j ∈ Finset.Ico 2 b,
              (∏ i ∈ Finset.range (x j),
                (n - ∑ k ∈ Finset.Ico 2 j, k * x k - i * j).choose j) / (x j).factorial) *
              (∏ j ∈ Finset.Ico 2 b, j.factorial ^ x j * (x j).factorial)) *
            ((Q / (x b).factorial) * (b.factorial ^ x b * (x b).factorial) *
              (n - ∑ j ∈ Finset.Ico 2 (b + 1), j * x j).factorial) := by ring
        _ = _ := by rw [hsingle', fallingChoose_Ico_mul_eq n x b hle_prev]
    · simp [Finset.Ico_eq_empty_of_le (by omega : b + 1 ≤ 2)]

private lemma ico_succ_right_eq_icc (r : ℕ) : Finset.Ico 2 (r + 1) = Finset.Icc 2 r := by
  ext k; simp

/-- Exact divisibility of the multinomial denominator into `n!` whenever
`∑ j ∈ Finset.Icc 2 r, j * x j ≤ n`. -/
theorem simMultinomialDenom_dvd_factorial_of_le {r n : ℕ} {x : ℕ → ℕ}
    (hle : ∑ j ∈ Finset.Icc 2 r, j * x j ≤ n) : simMultinomialDenom r n x ∣ n.factorial := by
  have heq := fallingChoose_Ico_mul_eq n x (r + 1) (by rwa [ico_succ_right_eq_icc])
  rw [ico_succ_right_eq_icc] at heq
  exact ⟨simFallingChoose r n x, by
    rw [simMultinomialDenom_def, simFallingChoose_def, mul_comm, ← mul_assoc]; exact heq.symm⟩

/-- Exact divisibility of the multinomial denominator into `n!`. -/
theorem simMultinomialDenom_dvd_factorial {r n : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ validSimEventTuples r n) : simMultinomialDenom r n x ∣ n.factorial :=
  simMultinomialDenom_dvd_factorial_of_le (mem_validSimEventTuples_iff.mp hx).2.2

/-- `simMultinomialWeight r n x` equals the falling-choose product formula whenever
`∑ j ∈ Finset.Icc 2 r, j * x j ≤ n`. -/
theorem simMultinomialWeight_eq_fallingChoose_of_le {r n : ℕ} {x : ℕ → ℕ}
    (hle : ∑ j ∈ Finset.Icc 2 r, j * x j ≤ n) :
    simMultinomialWeight r n x = simFallingChoose r n x := by
  have heq := fallingChoose_Ico_mul_eq n x (r + 1) (by rwa [ico_succ_right_eq_icc])
  rw [ico_succ_right_eq_icc, ← simFallingChoose_def, mul_assoc, ← simMultinomialDenom_def] at heq
  rw [simMultinomialWeight]
  exact (Nat.eq_div_of_mul_eq_left (simMultinomialDenom_pos r n x).ne' heq).symm

/-- `simMultinomialWeight r n x` equals the falling-choose product formula (lines 336–343). -/
theorem simMultinomialWeight_eq_fallingChoose {r n : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ validSimEventTuples r n) :
    simMultinomialWeight r n x = simFallingChoose r n x :=
  simMultinomialWeight_eq_fallingChoose_of_le (mem_validSimEventTuples_iff.mp hx).2.2

/-- Exact multiplication identity with zero truncation whenever
`∑ j ∈ Finset.Icc 2 r, j * x j ≤ n`. -/
theorem simMultinomialWeight_mul_denom_of_le {r n : ℕ} {x : ℕ → ℕ}
    (hle : ∑ j ∈ Finset.Icc 2 r, j * x j ≤ n) :
    simMultinomialWeight r n x * simMultinomialDenom r n x = n.factorial := by
  rw [simMultinomialWeight]; exact Nat.div_mul_cancel (simMultinomialDenom_dvd_factorial_of_le hle)

/-- Exact multiplication identity with zero truncation for `simMultinomialWeight r n x`. -/
theorem simMultinomialWeight_mul_denom {r n : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ validSimEventTuples r n) :
    simMultinomialWeight r n x * simMultinomialDenom r n x = n.factorial :=
  simMultinomialWeight_mul_denom_of_le (mem_validSimEventTuples_iff.mp hx).2.2

/-! ### 2. Pairwise-Disjoint Block Collections and Exact Multinomial Counting -/

/-- A collection `P` of pairwise-disjoint subsets of `Fin n` realizes group-size profile `x`
with sizes in `Finset.Icc 2 r`. -/
def IsValidBlockCollection (r n : ℕ) (x : ℕ → ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ P, 2 ≤ B.card ∧ B.card ≤ r) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    ∀ j ∈ Finset.Icc 2 r, (P.filter fun B ↦ B.card = j).card = x j

/-- Unfolded characterization of `IsValidBlockCollection`. -/
theorem isValidBlockCollection_iff {r n : ℕ} {x : ℕ → ℕ} {P : Finset (Finset (Fin n))} :
    IsValidBlockCollection r n x P ↔
      (∀ B ∈ P, 2 ≤ B.card ∧ B.card ≤ r) ∧
        (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
        ∀ j ∈ Finset.Icc 2 r, (P.filter fun B ↦ B.card = j).card = x j :=
  Iff.rfl

/-- Finite type of valid block collections of profile `x` inside `Fin n`. -/
abbrev ValidBlockCollection (r n : ℕ) (x : ℕ → ℕ) : Type :=
  {P : Finset (Finset (Fin n)) // IsValidBlockCollection r n x P}

/-- `Fintype` instance on `ValidBlockCollection r n x`. -/
noncomputable instance instFintypeValidBlockCollection (r n : ℕ) (x : ℕ → ℕ) :
    Fintype (ValidBlockCollection r n x) := by classical exact Subtype.fintype _

private lemma card_biUnion_of_s {n : ℕ} {s : Finset ℕ} {x : ℕ → ℕ} {P : Finset (Finset (Fin n))}
    (h1 : ∀ B ∈ P, B.card ∈ s) (h2 : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (h3 : ∀ j ∈ s, (P.filter fun B ↦ B.card = j).card = x j) :
    (P.biUnion id).card = ∑ j ∈ s, j * x j := by
  rw [Finset.card_biUnion (s := P) (t := id) h2]
  have hpart : P = s.biUnion (fun j ↦ P.filter fun B ↦ B.card = j) := by
    ext B; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hB ↦ ⟨B.card, h1 B hB, hB, rfl⟩, fun ⟨_, _, hB, _⟩ ↦ hB⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcongr : (∑ B ∈ P.filter fun B ↦ B.card = j, (id B).card) =
        ∑ _B ∈ P.filter fun B ↦ B.card = j, j :=
      Finset.sum_congr rfl fun B hB ↦ (Finset.mem_filter.mp hB).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, h3 j hj, mul_comm]
  · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro B h₁ h₂; simp only [Finset.mem_filter] at h₁ h₂; exact hne (h₁.2.symm.trans h₂.2)

/-- The union of blocks in a valid block collection of profile `x` has cardinality
`∑ j ∈ Finset.Icc 2 r, j * x j`. -/
theorem card_biUnion_of_validBlockCollection {r n : ℕ} {x : ℕ → ℕ}
    {P : Finset (Finset (Fin n))} (hP : IsValidBlockCollection r n x P) :
    (P.biUnion id).card = ∑ j ∈ Finset.Icc 2 r, j * x j := by
  rw [isValidBlockCollection_iff] at hP
  exact card_biUnion_of_s (fun B hB ↦ Finset.mem_Icc.mpr (hP.1 B hB)) hP.2.1 hP.2.2

/-- The number of blocks in a valid block collection of profile `x` equals
`∑ j ∈ Finset.Icc 2 r, x j`. -/
theorem card_of_validBlockCollection {r n : ℕ} {x : ℕ → ℕ}
    {P : Finset (Finset (Fin n))} (hP : IsValidBlockCollection r n x P) :
    P.card = ∑ j ∈ Finset.Icc 2 r, x j := by
  rw [isValidBlockCollection_iff] at hP
  have hpart : P = (Finset.Icc 2 r).biUnion (fun j ↦ P.filter fun B ↦ B.card = j) := by
    ext B; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun hB ↦ ⟨B.card, hP.1 B hB, hB, rfl⟩, fun ⟨_, _, hB, _⟩ ↦ hB⟩
  conv_lhs => rw [hpart]
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j hj ↦ hP.2.2 j hj
  · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro B h₁ h₂; simp only [Finset.mem_filter] at h₁ h₂; exact hne (h₁.2.symm.trans h₂.2)

private abbrev BlockStep (b m n : ℕ) (x : ℕ → ℕ) : Type :=
  {P : Finset (Finset (Fin n)) // (∀ B ∈ P, B.card ∈ Finset.Icc 2 b) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (∀ j ∈ Finset.Ico 2 b, (P.filter fun B ↦ B.card = j).card = x j) ∧
    (P.filter fun B ↦ B.card = b).card = m}

private noncomputable instance instFintypeBlockStep (b m n : ℕ) (x : ℕ → ℕ) :
    Fintype (BlockStep b m n x) := by classical exact Subtype.fintype _

private lemma card_sdiff_blockStep {b m n : ℕ} {x : ℕ → ℕ} (hb : 2 ≤ b) (P : BlockStep b m n x) :
    (Finset.univ \ P.1.biUnion id).card = n - ∑ j ∈ Finset.Ico 2 b, j * x j - m * b := by
  have hbi : (P.1.biUnion id).card = ∑ j ∈ Finset.Icc 2 b, j * (if j = b then m else x j) :=
    card_biUnion_of_s P.2.1 P.2.2.1 fun j hj ↦ by
      split_ifs with hjb
      · exact hjb ▸ P.2.2.2.2
      · exact P.2.2.2.1 j (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Icc.mp hj).1, lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hjb⟩)
  conv at hbi => rhs; rw [← ico_succ_right_eq_icc, Finset.sum_Ico_succ_top hb]
  simp only [↓reduceIte] at hbi
  have hcongr : (∑ k ∈ Finset.Ico 2 b, k * if k = b then m else x k) =
      ∑ k ∈ Finset.Ico 2 b, k * x k :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hne := (Finset.mem_Ico.mp hj).2.ne; simp [hne]
  rw [hcongr] at hbi
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    hbi, Nat.sub_sub, mul_comm b m]

private def blockStepSuccEquiv {b m n : ℕ} {x : ℕ → ℕ} (hb : 2 ≤ b) :
    (Σ P : BlockStep b (m + 1) n x, P.1.filter fun B ↦ B.card = b) ≃
      Σ P : BlockStep b m n x, (Finset.univ \ P.1.biUnion id).powersetCard b where
  toFun p :=
    let P := p.1; let B₀ := p.2.1
    have hmem := (Finset.mem_filter.mp p.2.2).1; have hc := (Finset.mem_filter.mp p.2.2).2
    have hsub : B₀ ⊆ Finset.univ \ (P.1.erase B₀).biUnion id := fun a ha ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ by
        obtain ⟨B', hB', ha'⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨hne, hB'P⟩ := Finset.mem_erase.mp hB'
        exact Finset.disjoint_left.mp (P.2.2.1 B₀ hmem B' hB'P hne.symm) ha ha'⟩
    ⟨⟨P.1.erase B₀, fun B hB ↦ P.2.1 B (Finset.mem_of_mem_erase hB),
      fun B₁ h₁ B₂ h₂ ↦ P.2.2.1 B₁ (Finset.mem_of_mem_erase h₁) B₂ (Finset.mem_of_mem_erase h₂),
      fun j hj ↦ by
        rw [← P.2.2.2.1 j hj]; congr 1; ext B; simp only [Finset.mem_filter, Finset.mem_erase]
        have hjb := (Finset.mem_Ico.mp hj).2.ne
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨fun h ↦ hjb (by rw [← h2, h, hc]), h1⟩, h2⟩⟩,
      by
        have hfeq : ((P.1.erase B₀).filter fun B ↦ B.card = b) =
            (P.1.filter fun B ↦ B.card = b).erase B₀ := by
          ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_of_mem p.2.2, P.2.2.2.2]; rfl⟩,
      ⟨B₀, Finset.mem_powersetCard.mpr ⟨hsub, hc⟩⟩⟩
  invFun q :=
    let P := q.1; let B₀ := q.2.1; have hpow := Finset.mem_powersetCard.mp q.2.2
    have hnot : B₀ ∉ P.1 := fun hm ↦ by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hpow.2]; omega : 0 < B₀.card)
      exact (Finset.mem_sdiff.mp (hpow.1 ha)).2 (Finset.mem_biUnion.mpr ⟨B₀, hm, ha⟩)
    ⟨⟨insert B₀ P.1, fun B hB ↦ (Finset.mem_insert.mp hB).elim
        (fun heq ↦ heq ▸ Finset.mem_Icc.mpr ⟨hpow.2 ▸ hb, hpow.2.le⟩) (P.2.1 B),
      fun B₁ h₁ B₂ h₂ hne ↦ by
        rcases Finset.mem_insert.mp h₁ with rfl | h₁P <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂P
        · exact absurd rfl hne
        · exact Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
            (Finset.mem_sdiff.mp (hpow.1 ha₁)).2 (Finset.mem_biUnion.mpr ⟨B₂, h₂P, ha₂⟩)
        · exact Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
            (Finset.mem_sdiff.mp (hpow.1 ha₂)).2 (Finset.mem_biUnion.mpr ⟨B₁, h₁P, ha₁⟩)
        · exact P.2.2.1 B₁ h₁P B₂ h₂P hne,
      fun j hj ↦ by
        rw [Finset.filter_insert]; split_ifs with hc
        · exact absurd (hpow.2.symm.trans hc) (Finset.mem_Ico.mp hj).2.ne'
        · exact P.2.2.2.1 j hj,
      by
        rw [Finset.filter_insert]; split_ifs with hc
        · rw [Finset.card_insert_of_notMem fun hm ↦ hnot (Finset.mem_filter.mp hm).1, P.2.2.2.2]
        · exact absurd hpow.2 hc⟩,
      ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hpow.2⟩⟩⟩
  left_inv := fun ⟨P, ⟨B₀, hB₀⟩⟩ ↦ by
    have hP : insert B₀ (P.1.erase B₀) = P.1 := Finset.insert_erase (Finset.mem_filter.mp hB₀).1
    exact Sigma.ext (Subtype.ext hP)
      ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hP])).mpr rfl)
  right_inv := fun ⟨P, ⟨B₀, hB₀⟩⟩ ↦ by
    have hpow := Finset.mem_powersetCard.mp hB₀
    have hnot : B₀ ∉ P.1 := fun hm ↦ by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hpow.2]; omega : 0 < B₀.card)
      exact (Finset.mem_sdiff.mp (hpow.1 ha)).2 (Finset.mem_biUnion.mpr ⟨B₀, hm, ha⟩)
    have hP : (insert B₀ P.1).erase B₀ = P.1 := Finset.erase_insert hnot
    exact Sigma.ext (Subtype.ext hP)
      ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hP])).mpr rfl)

private lemma card_blockStep {b n : ℕ} {x : ℕ → ℕ} (hb : 2 ≤ b) (m : ℕ) :
    m.factorial * Fintype.card (BlockStep b m n x) =
      (∏ i ∈ Finset.range m, (n - ∑ j ∈ Finset.Ico 2 b, j * x j - i * b).choose b) *
        Fintype.card (BlockStep b 0 n x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcard := Fintype.card_congr (blockStepSuccEquiv (n := n) (x := x) hb (m := m))
    rw [Fintype.card_sigma, Fintype.card_sigma] at hcard
    have hL : (∑ P : BlockStep b (m + 1) n x, Fintype.card (P.1.filter fun B ↦ B.card = b)) =
        (m + 1) * Fintype.card (BlockStep b (m + 1) n x) := by
      simp_rw [Fintype.card_coe, fun P : BlockStep b (m + 1) n x ↦ P.2.2.2.2,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hR : (∑ P : BlockStep b m n x,
          Fintype.card ((Finset.univ \ P.1.biUnion id).powersetCard b)) =
        (n - ∑ j ∈ Finset.Ico 2 b, j * x j - m * b).choose b *
          Fintype.card (BlockStep b m n x) := by
      simp_rw [Fintype.card_coe, Finset.card_powersetCard,
        fun P : BlockStep b m n x ↦ card_sdiff_blockStep hb P, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_comm]
    rw [hL, hR] at hcard
    rw [Nat.factorial_succ, mul_right_comm, hcard, mul_assoc, mul_comm _ m.factorial, ih,
      Finset.prod_range_succ]
    ring

private def validBlockSuccEquiv {b n : ℕ} {x : ℕ → ℕ} (hb : 2 ≤ b) :
    ValidBlockCollection b n x ≃ BlockStep b (x b) n x where
  toFun P :=
    have hP := isValidBlockCollection_iff.mp P.2
    ⟨P.1, fun B hB ↦ Finset.mem_Icc.mpr (hP.1 B hB), hP.2.1,
      fun j hj ↦ hP.2.2 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2.le⟩), hP.2.2 b (Finset.mem_Icc.mpr ⟨hb, le_rfl⟩)⟩
  invFun P :=
    ⟨P.1, isValidBlockCollection_iff.mpr ⟨fun B hB ↦ Finset.mem_Icc.mp (P.2.1 B hB), P.2.2.1,
      fun j hj ↦ (lt_or_eq_of_le (Finset.mem_Icc.mp hj).2).elim
        (fun hlt ↦ P.2.2.2.1 j (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hj).1, hlt⟩))
        (fun heq ↦ heq ▸ P.2.2.2.2)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def blockStepZeroEquivPred {b n : ℕ} {x : ℕ → ℕ} (hb : 2 ≤ b) :
    BlockStep b 0 n x ≃ ValidBlockCollection (b - 1) n x where
  toFun P := ⟨P.1, isValidBlockCollection_iff.mpr
    ⟨fun B hB ↦ by
      have h1 := Finset.mem_Icc.mp (P.2.1 B hB)
      have hzero := P.2.2.2.2
      have hne : B.card ≠ b := fun heq ↦ by
        have hpos : 0 < (P.1.filter fun B ↦ B.card = b).card :=
          Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, heq⟩⟩
        omega
      exact ⟨h1.1, by omega⟩,
    P.2.2.1, fun j hj ↦ P.2.2.2.1 j (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)⟩⟩
  invFun P :=
    have hP := isValidBlockCollection_iff.mp P.2
    ⟨P.1, fun B hB ↦ Finset.mem_Icc.mpr ⟨(hP.1 B hB).1, by have := (hP.1 B hB).2; omega⟩,
      hP.2.1, fun j hj ↦ hP.2.2 j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩),
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun B hB hc ↦ by
        have := (hP.1 B hB).2; omega)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_validBlockCollection_lt_two {b n : ℕ} {x : ℕ → ℕ} (hb : b < 2) :
    Fintype.card (ValidBlockCollection b n x) = simFallingChoose b n x := by
  have hIcc : Finset.Icc 2 b = ∅ := Finset.Icc_eq_empty (by omega)
  rw [simFallingChoose_def, hIcc, Finset.prod_empty, Fintype.card_eq_one_iff]
  refine ⟨⟨∅, isValidBlockCollection_iff.mpr
      ⟨by simp, by simp, fun j hj ↦ False.elim (by simp [hIcc] at hj)⟩⟩,
    fun P ↦ Subtype.ext (Finset.eq_empty_of_forall_notMem fun B hB ↦ by
      have := (isValidBlockCollection_iff.mp P.2).1 B hB; omega)⟩

private lemma card_validBlockCollection_eq_fallingChoose (n : ℕ) (x : ℕ → ℕ) :
    ∀ b : ℕ, Fintype.card (ValidBlockCollection b n x) = simFallingChoose b n x
  | 0 => card_validBlockCollection_lt_two (by omega)
  | 1 => card_validBlockCollection_lt_two (by omega)
  | b + 2 => by
    have hb : 2 ≤ b + 2 := by omega
    rw [Fintype.card_congr (validBlockSuccEquiv hb)]
    have hstep := card_blockStep (n := n) (x := x) hb (x (b + 2))
    rw [Fintype.card_congr (blockStepZeroEquivPred (n := n) (x := x) hb),
      show b + 2 - 1 = b + 1 from rfl,
      card_validBlockCollection_eq_fallingChoose n x (b + 1)] at hstep
    have hm := Nat.div_mul_cancel (factorial_dvd_prod_choose_sub
      (n - ∑ k ∈ Finset.Ico 2 (b + 2), k * x k) (x (b + 2)) (b + 2) (by omega))
    have hdiv : Fintype.card (BlockStep (b + 2) (x (b + 2)) n x) =
        ((∏ i ∈ Finset.range (x (b + 2)),
            (n - ∑ k ∈ Finset.Ico 2 (b + 2), k * x k - i * (b + 2)).choose (b + 2)) /
          (x (b + 2)).factorial) * Fintype.card (ValidBlockCollection (b + 1) n x) := by
      refine Nat.mul_left_cancel (Nat.factorial_pos (x (b + 2))) ?_
      rw [hstep, card_validBlockCollection_eq_fallingChoose n x (b + 1), ← mul_assoc,
        mul_comm ((x (b + 2)).factorial) (_ / _), hm]
    rw [hdiv, card_validBlockCollection_eq_fallingChoose n x (b + 1), simFallingChoose_def,
      simFallingChoose_def, ← ico_succ_right_eq_icc, ← ico_succ_right_eq_icc,
      Finset.prod_Ico_succ_top hb, mul_comm]

/-- Exact equality `Fintype.card (ValidBlockCollection r n x) = simMultinomialWeight r n x`
whenever `∑ j ∈ Finset.Icc 2 r, j * x j ≤ n`. -/
theorem card_validBlockCollection_eq_simMultinomialWeight_of_le {r n : ℕ} {x : ℕ → ℕ}
    (hle : ∑ j ∈ Finset.Icc 2 r, j * x j ≤ n) :
    Fintype.card (ValidBlockCollection r n x) = simMultinomialWeight r n x := by
  rw [card_validBlockCollection_eq_fallingChoose, simMultinomialWeight_eq_fallingChoose_of_le hle]

/-- Exact equality `Fintype.card (ValidBlockCollection r n x) = simMultinomialWeight r n x`. -/
theorem card_validBlockCollection_eq_simMultinomialWeight {r n : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ validSimEventTuples r n) :
    Fintype.card (ValidBlockCollection r n x) = simMultinomialWeight r n x :=
  card_validBlockCollection_eq_simMultinomialWeight_of_le (mem_validSimEventTuples_iff.mp hx).2.2

/-- Exact count of valid block collections of profile `x`:
`card (ValidBlockCollection r n x) * simMultinomialDenom r n x = n!`. -/
theorem card_validBlockCollection_mul_denom {r n : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ validSimEventTuples r n) :
    Fintype.card (ValidBlockCollection r n x) * simMultinomialDenom r n x = n.factorial := by
  rw [card_validBlockCollection_eq_simMultinomialWeight hx]
  exact simMultinomialWeight_mul_denom hx

end Papers.arxiv_2511_16799
