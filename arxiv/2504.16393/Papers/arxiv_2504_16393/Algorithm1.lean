module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Mundhra, "An Explicit and Efficient
   $O(n^2)$-Time Algorithm for Sorting Sumsets", arXiv:2504.16393,
   https://arxiv.org/abs/2504.16393. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Papers.arxiv_2504_16393.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: Correctness and Complexity Refutation (`arXiv:2504.16393`)

Formalizes Algorithm 1 (`alg:sumset-sort`, `main.tex:352-376`) both as an explicit state-transition
functional model (`sumsetSortRun`) and as a `Cslib.FreeM (Cslib.Query.LEQuery α)` comparison
program (`sumsetSortQuery`), proving exact agreement between the two models.

## Main definitions

* `Papers.arxiv_2504_16393.insertAt`, `scanForward`, `SumsetSortState`, `processRowPrefix`,
  `processRow`, `sumsetSortRows`, `sumsetSortRun`: exact model of Algorithm 1 (`alg:sumset-sort`).
* `Papers.arxiv_2504_16393.sumsetSortQuery`: `Cslib.FreeM (Cslib.Query.LEQuery α)` comparison
  model of Algorithm 1.
* `Papers.arxiv_2504_16393.badX` and `Papers.arxiv_2504_16393.badY`: strictly increasing real
  input family $x_i = i$, $y_j = n j$ witnessing $\Theta(n^3)$ advancing comparisons.

## Main results

* `ip_invariant_repaired`: sharp repair of Lemma `lem:ip-invariant-strong` (`main.tex:495-586`)
  together with counterexamples `not_ip_eq_first_gt_low` and `not_ip_succ_eq_first_gt_low` to the
  literal equality in part (ii).
* `cp_monotone_within_row` (`lem:forward-scan`, `main.tex:658-665`) and
  `scan_skip_at_most_once_per_row` (`lem:scan-bound`, `main.tex:667-674`).
* `sumsetSort_correct` (`thm:correctness`, `main.tex:628-649`), valid with duplicate elements
  (Remark, `main.tex:804-806`), plus worked example `sumsetSort_example_output` (§2.7).
* `sumsetSortRun_bad_advComps`: exact formula $2 T_{\mathrm{adv}}(X_n, Y_n) + 2 = n^3 + n$ for
  all $n \ge 1$.
* `not_sumsetSort_comparisons_le_two_sq` and `not_sumsetSortQuery_comparisons_le_two_sq`:
  refutations of Theorem `thm:comparison-complexity` (`main.tex:653-656`).
* `not_sumsetSort_comparisons_bigO_sq` and `not_sumsetSortQuery_comparisons_bigO_sq`:
  refutations of Corollary `amortizedTime` (`main.tex:784-787`).
-/

public section

namespace Papers.arxiv_2504_16393

open Cslib Cslib.Query

/-! ### List Insertion Helper -/

/-- Insert element `v` into list `z` at index `cp` (`main.tex:368`). -/
@[expose] def insertAt {α : Type*} (z : List α) (cp : ℕ) (v : α) : List α :=
  z.take cp ++ v :: z.drop cp

@[simp] theorem insertAt_length {α : Type*} (z : List α) (cp : ℕ) (v : α) :
    (insertAt z cp v).length = z.length + 1 := by
  simp only [insertAt, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- Inserting an element at any position yields a permutation of `v :: z`. -/
theorem insertAt_perm {α : Type*} (z : List α) (cp : ℕ) (v : α) :
    (insertAt z cp v).Perm (v :: z) := by
  unfold insertAt
  refine List.perm_middle.trans ?_
  rw [List.take_append_drop]

theorem insertAt_getElem_lt {α : Type*} (z : List α) {cp k : ℕ} (v : α)
    (hk : k < cp) (hkl : k < z.length) :
    (insertAt z cp v)[k]'(by simp; omega) = z[k] := by
  simp only [insertAt]
  have htake : k < (z.take cp).length := by simp; omega
  rw [List.getElem_append_left htake, List.getElem_take]

theorem insertAt_getElem_eq {α : Type*} (z : List α) {cp : ℕ} (v : α)
    (hcp : cp ≤ z.length) :
    (insertAt z cp v)[cp]'(by simp; omega) = v := by
  simp only [insertAt]
  have htake : (z.take cp).length = cp := List.length_take_of_le hcp
  rw [List.getElem_append_right (by omega)]
  simp [htake]

theorem insertAt_getElem_gt {α : Type*} (z : List α) {cp k : ℕ} (v : α)
    (hcp : cp ≤ z.length) (hgt : cp < k) (hkl : k < z.length + 1) :
    (insertAt z cp v)[k]'(by simp; omega) = z[k - 1]'(by omega) := by
  simp only [insertAt]
  have htake : (z.take cp).length = cp := List.length_take_of_le hcp
  rw [List.getElem_append_right (by omega)]
  have hsub : k - (z.take cp).length = (k - cp - 1) + 1 := by omega
  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
  congr 1
  omega

/-- Inserting `v` into a sorted list `z` at `cp` preserves sortedness when every element before
`cp` is `≤ v` and every element from `cp` onward is `≥ v`. -/
theorem insertAt_pairwise {α : Type*} [Preorder α] {z : List α} {cp : ℕ} {v : α}
    (hz : z.Pairwise (· ≤ ·)) (hcp : cp ≤ z.length)
    (hleft : ∀ (k : ℕ) (hk : k < z.length), k < cp → z[k] ≤ v)
    (hright : ∀ (k : ℕ) (hk : k < z.length), cp ≤ k → v ≤ z[k]) :
    (insertAt z cp v).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem] at hz ⊢
  intro i j hi hj hij
  have hi' : i < z.length + 1 := by simpa [insertAt_length] using hi
  have hj' : j < z.length + 1 := by simpa [insertAt_length] using hj
  by_cases hi_lt : i < cp
  · rw [insertAt_getElem_lt z v hi_lt (by omega)]
    by_cases hj_lt : j < cp
    · rw [insertAt_getElem_lt z v hj_lt (by omega)]
      exact hz i j (by omega) (by omega) hij
    · by_cases hj_eq : j = cp
      · subst hj_eq
        rw [insertAt_getElem_eq z v hcp]
        exact hleft i (by omega) hi_lt
      · rw [insertAt_getElem_gt z v hcp (by omega) hj']
        exact hz i (j - 1) (by omega) (by omega) (by omega)
  · by_cases hi_eq : i = cp
    · subst hi_eq
      rw [insertAt_getElem_eq z v hcp, insertAt_getElem_gt z v hcp hij hj']
      exact hright (j - 1) (by omega) (by omega)
    · rw [insertAt_getElem_gt z v hcp (by omega) hi',
          insertAt_getElem_gt z v hcp (by omega) hj']
      exact hz (i - 1) (j - 1) (by omega) (by omega) (by omega)

/-! ### Forward Scan and Algorithm 1 State Machine (`alg:sumset-sort`) -/

/-- Result of executing the inner `while` loop (`main.tex:365-367`): final scanning pointer `cp`,
number of advancing comparisons `advComps` (where `Z[cp] ≤ sum` held), and total key comparisons
`valueComps` evaluated inside the `while` guard. -/
@[ext] structure ScanResult where
  /-- Final scanning pointer index. -/
  cp : ℕ
  /-- Number of advancing comparisons (`Z[cp] ≤ sum` evaluated to true). -/
  advComps : ℕ
  /-- Total key comparisons `Z[cp] ≤ sum` evaluated in the `while` guard. -/
  valueComps : ℕ

/-- Structurally recursive fuel-bounded worker for the inner `while` loop (`main.tex:365-367`). -/
@[expose] def scanForwardAux {α : Type*} [LinearOrder α] :
    ℕ → List α → ℕ → α → ScanResult
  | 0, _, cp, _ => ⟨cp, 0, 0⟩
  | fuel + 1, z, cp, v =>
      if h : cp < z.length then
        if z[cp] ≤ v then
          let r := scanForwardAux fuel z (cp + 1) v
          ⟨r.cp, r.advComps + 1, r.valueComps + 1⟩
        else
          ⟨cp, 0, 1⟩
      else
        ⟨cp, 0, 0⟩

/-- The inner `while (cp < |Z| and Z[cp] ≤ v)` loop of Algorithm 1 (`main.tex:365-367`). -/
@[expose] def scanForward {α : Type*} [LinearOrder α] (z : List α) (cp : ℕ) (v : α) :
    ScanResult :=
  scanForwardAux (z.length - cp) z cp v

/-- Structurally recursive `Cslib.FreeM (LEQuery α)` worker for the inner `while` loop. -/
@[expose] def scanForwardQueryAux {α : Type} :
    ℕ → List α → ℕ → α → FreeM (LEQuery α) ℕ
  | 0, _, cp, _ => pure cp
  | fuel + 1, z, cp, v =>
      if h : cp < z.length then
        LEQuery.ask z[cp] v >>= fun b ↦
          if b then scanForwardQueryAux fuel z (cp + 1) v else pure cp
      else
        pure cp

/-- `Cslib.FreeM (LEQuery α)` realization of the inner `while` loop (`main.tex:365-367`),
issuing one `LEQuery.ask z[cp] v` query per key comparison. -/
@[expose] def scanForwardQuery {α : Type} (z : List α) (cp : ℕ) (v : α) :
    FreeM (LEQuery α) ℕ :=
  scanForwardQueryAux (z.length - cp) z cp v

/-- Exact one-step unfolding of `scanForward`. -/
theorem scanForward_unfold {α : Type*} [LinearOrder α] (z : List α) (cp : ℕ) (v : α) :
    scanForward z cp v =
      if h : cp < z.length then
        if z[cp] ≤ v then
          let r := scanForward z (cp + 1) v
          ⟨r.cp, r.advComps + 1, r.valueComps + 1⟩
        else
          ⟨cp, 0, 1⟩
      else
        ⟨cp, 0, 0⟩ := by
  unfold scanForward
  by_cases h : cp < z.length
  · have hsub : z.length - cp = (z.length - (cp + 1)) + 1 := by omega
    rw [hsub, scanForwardAux]
  · have hsub : z.length - cp = 0 := by omega
    rw [hsub, scanForwardAux]
    simp only [h, ↓reduceDIte]

private theorem scanForwardAux_cp_ge {α : Type*} [LinearOrder α]
    (fuel : ℕ) (z : List α) (cp : ℕ) (v : α) :
    cp ≤ (scanForwardAux fuel z cp v).cp := by
  induction fuel generalizing cp with
  | zero => exact le_rfl
  | succ fuel ih =>
      unfold scanForwardAux
      split_ifs
      · have := ih (cp + 1)
        dsimp only
        omega
      · exact le_rfl
      · exact le_rfl

theorem scanForward_cp_ge {α : Type*} [LinearOrder α] (z : List α) (cp : ℕ) (v : α) :
    cp ≤ (scanForward z cp v).cp :=
  scanForwardAux_cp_ge (z.length - cp) z cp v

private theorem scanForwardAux_cp_le {α : Type*} [LinearOrder α]
    (fuel : ℕ) (z : List α) (cp : ℕ) (v : α) (hcp : cp ≤ z.length) :
    (scanForwardAux fuel z cp v).cp ≤ z.length := by
  induction fuel generalizing cp with
  | zero => exact hcp
  | succ fuel ih =>
      unfold scanForwardAux
      split_ifs with h1 _
      · exact ih (cp + 1) h1
      · exact hcp
      · exact hcp

theorem scanForward_cp_le {α : Type*} [LinearOrder α] (z : List α) (cp : ℕ) (v : α)
    (hcp : cp ≤ z.length) :
    (scanForward z cp v).cp ≤ z.length :=
  scanForwardAux_cp_le (z.length - cp) z cp v hcp

private theorem scanForwardAux_advComps_eq {α : Type*} [LinearOrder α]
    (fuel : ℕ) (z : List α) (cp : ℕ) (v : α) :
    (scanForwardAux fuel z cp v).advComps = (scanForwardAux fuel z cp v).cp - cp := by
  induction fuel generalizing cp with
  | zero => simp [scanForwardAux]
  | succ fuel ih =>
      unfold scanForwardAux
      split_ifs
      · have h1 := ih (cp + 1)
        have h2 := scanForwardAux_cp_ge fuel z (cp + 1) v
        dsimp only
        omega
      · simp
      · simp

theorem scanForward_advComps_eq {α : Type*} [LinearOrder α] (z : List α) (cp : ℕ) (v : α) :
    (scanForward z cp v).advComps = (scanForward z cp v).cp - cp :=
  scanForwardAux_advComps_eq (z.length - cp) z cp v

private theorem scanForwardAux_advComps_le_valueComps {α : Type*} [LinearOrder α]
    (fuel : ℕ) (z : List α) (cp : ℕ) (v : α) :
    (scanForwardAux fuel z cp v).advComps ≤ (scanForwardAux fuel z cp v).valueComps := by
  induction fuel generalizing cp with
  | zero => simp [scanForwardAux]
  | succ fuel ih =>
      unfold scanForwardAux
      split_ifs
      · have := ih (cp + 1)
        dsimp only
        omega
      · simp
      · simp

theorem scanForward_advComps_le_valueComps {α : Type*} [LinearOrder α]
    (z : List α) (cp : ℕ) (v : α) :
    (scanForward z cp v).advComps ≤ (scanForward z cp v).valueComps :=
  scanForwardAux_advComps_le_valueComps (z.length - cp) z cp v

private theorem scanForwardAux_lt_le {α : Type*} [LinearOrder α]
    (fuel : ℕ) (z : List α) (cp : ℕ) (v : α)
    (hprev : ∀ (k : ℕ) (hk : k < z.length), k < cp → z[k] ≤ v) :
    ∀ (k : ℕ) (hk : k < z.length), k < (scanForwardAux fuel z cp v).cp → z[k] ≤ v := by
  induction fuel generalizing cp with
  | zero => exact hprev
  | succ fuel ih =>
      unfold scanForwardAux
      split_ifs with h1 h2
      · refine ih (cp + 1) ?_
        intro k hk hlt
        by_cases hkeq : k = cp
        · subst hkeq; exact h2
        · exact hprev k hk (by omega)
      · exact hprev
      · exact hprev

theorem scanForward_lt_le {α : Type*} [LinearOrder α] (z : List α) (cp : ℕ) (v : α)
    (hprev : ∀ (k : ℕ) (hk : k < z.length), k < cp → z[k] ≤ v) :
    ∀ (k : ℕ) (hk : k < z.length), k < (scanForward z cp v).cp → z[k] ≤ v :=
  scanForwardAux_lt_le (z.length - cp) z cp v hprev

private theorem scanForwardAux_stop_gt {α : Type*} [LinearOrder α]
    (fuel : ℕ) (z : List α) (cp : ℕ) (v : α) (hfuel : z.length - cp ≤ fuel)
    (hstop : (scanForwardAux fuel z cp v).cp < z.length) :
    v < z[(scanForwardAux fuel z cp v).cp]'hstop := by
  induction fuel generalizing cp with
  | zero =>
      simp only [scanForwardAux] at hstop
      omega
  | succ fuel ih =>
      unfold scanForwardAux at hstop ⊢
      split_ifs at hstop ⊢ with h1 h2
      · exact ih (cp + 1) (by omega) hstop
      · exact lt_of_not_ge h2
      · exact absurd hstop h1

theorem scanForward_stop_gt {α : Type*} [LinearOrder α] (z : List α) (cp : ℕ) (v : α)
    (hstop : (scanForward z cp v).cp < z.length) :
    v < z[(scanForward z cp v).cp]'hstop :=
  scanForwardAux_stop_gt (z.length - cp) z cp v le_rfl hstop

/-- When `z` is sorted and every element before `cp` is `≤ v`, `scanForward` lands at the exact
count of elements in `z` that are `≤ v`. -/
theorem scanForward_cp_eq_countP_le {α : Type*} [LinearOrder α] {z : List α} {cp : ℕ} {v : α}
    (hz : z.Pairwise (· ≤ ·)) (hcp : cp ≤ z.length)
    (hprev : ∀ (k : ℕ) (hk : k < z.length), k < cp → z[k] ≤ v) :
    (scanForward z cp v).cp = z.countP (fun a ↦ decide (a ≤ v)) := by
  set c := (scanForward z cp v).cp
  have hcle : c ≤ z.length := scanForward_cp_le z cp v hcp
  have hlt : ∀ (k : ℕ) (hk : k < z.length), k < c → z[k] ≤ v :=
    scanForward_lt_le z cp v hprev
  have hge : ∀ (k : ℕ) (hk : k < z.length), c ≤ k → v < z[k] := by
    intro k hk hck
    have hc_lt : c < z.length := lt_of_le_of_lt hck hk
    have hstop : v < z[c]'hc_lt := scanForward_stop_gt z cp v hc_lt
    by_cases hceq : c = k
    · subst hceq; exact hstop
    · rw [List.pairwise_iff_getElem] at hz
      exact lt_of_lt_of_le hstop (hz c k hc_lt hk (by omega))
  rw [← List.take_append_drop c z, List.countP_append]
  have h1 : (z.take c).countP (fun a ↦ decide (a ≤ v)) = (z.take c).length := by
    rw [List.countP_eq_length]
    intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    rw [List.getElem_take]
    rw [List.length_take] at hk
    exact decide_eq_true (hlt k (by omega) (by omega))
  have h2 : (z.drop c).countP (fun a ↦ decide (a ≤ v)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    rw [List.getElem_drop]
    rw [List.length_drop] at hk
    simp only [decide_eq_true_eq, not_le]
    exact hge (c + k) (by omega) (by omega)
  rw [h1, h2, List.length_take_of_le hcle, Nat.add_zero]

private theorem scanForwardQueryAux_eval_and_count {α : Type} [LinearOrder α]
    (fuel : ℕ) (z : List α) (cp : ℕ) (v : α) :
    (scanForwardQueryAux fuel z cp v).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
        (scanForwardAux fuel z cp v).cp ∧
      (scanForwardQueryAux fuel z cp v).countQueries
        (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
        (scanForwardAux fuel z cp v).valueComps := by
  induction fuel generalizing cp with
  | zero =>
      simp [scanForwardQueryAux, scanForwardAux]
  | succ fuel ih =>
      unfold scanForwardQueryAux scanForwardAux
      split_ifs with h1 h2
      · obtain ⟨ihe, ihc⟩ := ih (cp + 1)
        simp only [FreeM.eval_bind, LEQuery.eval_ask, LEQuery.oracleOf_le,
          decide_eq_true h2, ↓reduceIte, FreeM.countQueries_bind, FreeM.countQueries_lift]
        exact ⟨ihe, by omega⟩
      · simp only [FreeM.eval_bind, LEQuery.eval_ask, LEQuery.oracleOf_le,
          decide_eq_false h2, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure,
          FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure, and_self]
      · simp only [FreeM.eval_pure, FreeM.countQueries_pure, and_self]

/-- `scanForwardQuery` agrees with `scanForward` on both returned pointer and query count. -/
theorem scanForwardQuery_eval_and_count {α : Type} [LinearOrder α]
    (z : List α) (cp : ℕ) (v : α) :
    (scanForwardQuery z cp v).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
        (scanForward z cp v).cp ∧
      (scanForwardQuery z cp v).countQueries
        (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
        (scanForward z cp v).valueComps :=
  scanForwardQueryAux_eval_and_count (z.length - cp) z cp v

/-- Complete observable state of Algorithm 1 (`alg:sumset-sort`, `main.tex:352-376`). -/
@[ext] structure SumsetSortState (α : Type*) where
  /-- Current sorted list $Z$. -/
  z : List α
  /-- Insertion pointer $ip$. -/
  ip : ℕ
  /-- Scanning pointer $cp$. -/
  cp : ℕ
  /-- Cumulative advancing comparisons $T_{\mathrm{adv}}$ (`main.tex:698-699`). -/
  advComps : ℕ
  /-- Cumulative key comparisons `Z[cp] ≤ sum` evaluated in the `while` guard. -/
  valueComps : ℕ
  /-- Cumulative terminating checks $T_{\mathrm{term}}$ (one per insertion, `main.tex:700-701`). -/
  termComps : ℕ

/-- One inner-loop iteration (`main.tex:364-371`) for key `s = x_i + y_j`. -/
@[expose] def innerStep {α : Type*} [Add α] [LinearOrder α]
    (xi : α) (lowNext : Option α) (st : SumsetSortState α) (yj : α) :
    SumsetSortState α :=
  let s := xi + yj
  let r := scanForward st.z st.cp s
  let z' := insertAt st.z r.cp s
  let ip' := match lowNext with
    | some l => if s ≤ l then r.cp else st.ip
    | none => st.ip
  ⟨z', ip', r.cp, st.advComps + r.advComps, st.valueComps + r.valueComps, st.termComps + 1⟩

/-- Execute the first `k` inner iterations (`j = 0, ..., k - 1`) of row `i` (`main.tex:362-372`),
initializing `cp ← ip` at `k = 0`. -/
@[expose] def processRowPrefix {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (i : Fin n) (st : SumsetSortState α) :
    (k : ℕ) → k ≤ n → SumsetSortState α
  | 0, _ => { st with cp := st.ip }
  | k + 1, hk =>
      let prev := processRowPrefix x y i st k (Nat.le_of_succ_le hk)
      let lowNext : Option α :=
        if hi : i.val + 1 < n then some (x ⟨i.val + 1, hi⟩ + y ⟨0, by omega⟩) else none
      innerStep (x i) lowNext prev (y ⟨k, hk⟩)

/-- Execute all `n` inner iterations of row `i` (`main.tex:362-372`). -/
@[expose] def processRow {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (st : SumsetSortState α) (i : Fin n) : SumsetSortState α :=
  processRowPrefix x y i st n le_rfl

/-- Execute rows `0, ..., r - 1` of Algorithm 1 (`main.tex:358-373`), producing state $Z^{(r)}$,
$ip_r$, etc. -/
@[expose] def sumsetSortRows {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) : (r : ℕ) → r ≤ n → SumsetSortState α
  | 0, _ => ⟨[], 0, 0, 0, 0, 0⟩
  | r + 1, hr => processRow x y (sumsetSortRows x y r (Nat.le_of_succ_le hr)) ⟨r, hr⟩

/-- Full execution of Algorithm 1 (`alg:sumset-sort`, `main.tex:352-376`) on `x, y : Fin n → α`. -/
@[expose] def sumsetSortRun {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) : SumsetSortState α :=
  sumsetSortRows x y n le_rfl

/-! ### `Cslib.FreeM (LEQuery α)` Realization of Algorithm 1 -/

/-- Pointer-and-list state tracked inside the `Cslib.FreeM (LEQuery α)` realization. -/
@[ext] structure QueryState (α : Type) where
  /-- Current list $Z$. -/
  z : List α
  /-- Current insertion pointer $ip$. -/
  ip : ℕ
  /-- Current scanning pointer $cp$. -/
  cp : ℕ

/-- Inner step of Algorithm 1 in `FreeM (LEQuery α)`, counting only `while`-loop key comparisons
(leaving the `sum ≤ low[i+1]` guard uncharged, giving a lower bound on total comparisons). -/
@[expose] def innerStepQuery {α : Type} [Add α] [LinearOrder α]
    (xi : α) (lowNext : Option α) (st : QueryState α) (yj : α) :
    FreeM (LEQuery α) (QueryState α) := do
  let s := xi + yj
  let cp' ← scanForwardQuery st.z st.cp s
  let z' := insertAt st.z cp' s
  let ip' := match lowNext with
    | some l => if s ≤ l then cp' else st.ip
    | none => st.ip
  pure ⟨z', ip', cp'⟩

/-- First `k` inner iterations of row `i` in `FreeM (LEQuery α)`. -/
@[expose] def processRowPrefixQuery {α : Type} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (i : Fin n) (st : QueryState α) :
    (k : ℕ) → k ≤ n → FreeM (LEQuery α) (QueryState α)
  | 0, _ => pure { st with cp := st.ip }
  | k + 1, hk => do
      let prev ← processRowPrefixQuery x y i st k (Nat.le_of_succ_le hk)
      let lowNext : Option α :=
        if hi : i.val + 1 < n then some (x ⟨i.val + 1, hi⟩ + y ⟨0, by omega⟩) else none
      innerStepQuery (x i) lowNext prev (y ⟨k, hk⟩)

/-- First `r` rows of Algorithm 1 in `FreeM (LEQuery α)`. -/
@[expose] def sumsetSortRowsQuery {α : Type} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) : (r : ℕ) → r ≤ n → FreeM (LEQuery α) (QueryState α)
  | 0, _ => pure ⟨[], 0, 0⟩
  | r + 1, hr => do
      let st ← sumsetSortRowsQuery x y r (Nat.le_of_succ_le hr)
      processRowPrefixQuery x y ⟨r, hr⟩ st n le_rfl

/-- Full Algorithm 1 (`alg:sumset-sort`) as a `Cslib.FreeM (LEQuery α)` comparison program. -/
@[expose] def sumsetSortQuery {α : Type} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) : FreeM (LEQuery α) (List α) :=
  QueryState.z <$> sumsetSortRowsQuery x y n le_rfl

private theorem processRowPrefixQuery_agree {α : Type} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (i : Fin n) (st : SumsetSortState α) (k : ℕ) (hk : k ≤ n) :
    let q := processRowPrefixQuery x y i ⟨st.z, st.ip, st.cp⟩ k hk
    let res := processRowPrefix x y i st k hk
    q.eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) = ⟨res.z, res.ip, res.cp⟩ ∧
      q.countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) + st.valueComps =
        res.valueComps := by
  induction k with
  | zero =>
      simp [processRowPrefixQuery, processRowPrefix]
  | succ k ih =>
      obtain ⟨ihe, ihc⟩ := ih (Nat.le_of_succ_le hk)
      set prev := processRowPrefix x y i st k (Nat.le_of_succ_le hk)
      set s := x i + y ⟨k, hk⟩
      have hsf := scanForwardQuery_eval_and_count prev.z prev.cp s
      simp only [processRowPrefixQuery, processRowPrefix, innerStepQuery, innerStep,
        FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind, FreeM.countQueries_pure, ihe]
      refine ⟨?_, ?_⟩
      · simp only [hsf.1, s, prev]
        rfl
      · dsimp only [prev, s] at hsf ihc ⊢
        omega

private theorem sumsetSortRowsQuery_agree {α : Type} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (r : ℕ) (hr : r ≤ n) :
    let q := sumsetSortRowsQuery x y r hr
    let res := sumsetSortRows x y r hr
    q.eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) = ⟨res.z, res.ip, res.cp⟩ ∧
      q.countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) = res.valueComps := by
  induction r with
  | zero =>
      simp [sumsetSortRowsQuery, sumsetSortRows]
  | succ r ih =>
      obtain ⟨ihe, ihc⟩ := ih (Nat.le_of_succ_le hr)
      have hrow := processRowPrefixQuery_agree x y ⟨r, hr⟩
        (sumsetSortRows x y r (Nat.le_of_succ_le hr)) n le_rfl
      simp only [sumsetSortRowsQuery, sumsetSortRows, processRow,
        FreeM.eval_bind, FreeM.countQueries_bind, ihe]
      exact ⟨hrow.1, by omega⟩

/-- `sumsetSortQuery` evaluates to the exact output list of `sumsetSortRun` and performs
`valueComps` key comparisons inside the `while` loop. -/
theorem sumsetSortQuery_eval_and_count {α : Type} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) :
    (sumsetSortQuery x y).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
        (sumsetSortRun x y).z ∧
      (sumsetSortQuery x y).countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
        (sumsetSortRun x y).valueComps := by
  have h := sumsetSortRowsQuery_agree x y n le_rfl
  simp only [sumsetSortQuery, sumsetSortRun, FreeM.eval_map, FreeM.countQueries_map]
  exact ⟨congrArg QueryState.z h.1, h.2⟩

/-! ### Basic Accounting Lemmas for Algorithm 1 -/

private theorem processRowPrefix_advComps_le_valueComps {α : Type*} [Add α] [LinearOrder α]
    {n : ℕ} (x y : Fin n → α) (i : Fin n) (st : SumsetSortState α) (k : ℕ) (hk : k ≤ n)
    (hinit : st.advComps ≤ st.valueComps) :
    (processRowPrefix x y i st k hk).advComps ≤ (processRowPrefix x y i st k hk).valueComps := by
  induction k with
  | zero => exact hinit
  | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      have hsf := scanForward_advComps_le_valueComps
        (processRowPrefix x y i st k (Nat.le_of_succ_le hk)).z
        (processRowPrefix x y i st k (Nat.le_of_succ_le hk)).cp
        (x i + y ⟨k, hk⟩)
      simp only [processRowPrefix, innerStep]
      omega

/-- Advancing comparisons never exceed `while`-loop key comparisons. -/
theorem sumsetSortRun_advComps_le_valueComps {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) :
    (sumsetSortRun x y).advComps ≤ (sumsetSortRun x y).valueComps := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ n),
      (sumsetSortRows x y r hr).advComps ≤ (sumsetSortRows x y r hr).valueComps from h n le_rfl
  intro r hr
  induction r with
  | zero => simp [sumsetSortRows]
  | succ r ih =>
      exact processRowPrefix_advComps_le_valueComps x y ⟨r, hr⟩ _ n le_rfl (ih _)

private theorem processRowPrefix_termComps {α : Type*} [Add α] [LinearOrder α]
    {n : ℕ} (x y : Fin n → α) (i : Fin n) (st : SumsetSortState α) (k : ℕ) (hk : k ≤ n) :
    (processRowPrefix x y i st k hk).termComps = st.termComps + k := by
  induction k with
  | zero => simp [processRowPrefix]
  | succ k ih =>
      simp only [processRowPrefix, innerStep, ih (Nat.le_of_succ_le hk)]
      omega

/-- Algorithm 1 performs exactly $n^2$ insertions (hence `termComps = n * n`, `main.tex:769`). -/
theorem sumsetSortRun_termComps {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) :
    (sumsetSortRun x y).termComps = n * n := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ n), (sumsetSortRows x y r hr).termComps = r * n from h n le_rfl
  intro r hr
  induction r with
  | zero => simp [sumsetSortRows]
  | succ r ih =>
      simp only [sumsetSortRows, processRow, processRowPrefix_termComps, ih (Nat.le_of_succ_le hr)]
      ring

/-- Exact row-level advancing-comparison identity (`main.tex:711-712`):
during row `i`, `advComps` increases by `cp_{i, n} - ip_i`. -/
theorem processRowPrefix_advComps_eq {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (i : Fin n) (st : SumsetSortState α) (k : ℕ) (hk : k ≤ n) :
    (processRowPrefix x y i st k hk).advComps =
      st.advComps + ((processRowPrefix x y i st k hk).cp - st.ip) ∧
      st.ip ≤ (processRowPrefix x y i st k hk).cp := by
  induction k with
  | zero =>
      simp [processRowPrefix]
  | succ k ih =>
      obtain ⟨hadv, hge⟩ := ih (Nat.le_of_succ_le hk)
      have hsf_eq := scanForward_advComps_eq
        (processRowPrefix x y i st k (Nat.le_of_succ_le hk)).z
        (processRowPrefix x y i st k (Nat.le_of_succ_le hk)).cp
        (x i + y ⟨k, hk⟩)
      have hsf_ge := scanForward_cp_ge
        (processRowPrefix x y i st k (Nat.le_of_succ_le hk)).z
        (processRowPrefix x y i st k (Nat.le_of_succ_le hk)).cp
        (x i + y ⟨k, hk⟩)
      simp only [processRowPrefix, innerStep]
      exact ⟨by omega, by omega⟩

/-! ### Correctness and Repaired Insertion-Pointer Invariant (`lem:ip-invariant-strong`,
`lem:forward-scan`, `lem:scan-bound`, `thm:correctness`) -/

/-- Prefix of pairwise sums from rows $0, \dots, r - 1$. -/
@[expose] def rowPrefixSums {α : Type*} [Add α] {n : ℕ} (x y : Fin n → α) (r : ℕ) : List α :=
  ((List.finRange n).take r).flatMap fun i ↦ (List.finRange n).map fun j ↦ x i + y j

/-- Prefix of pairwise sums within row `i` for columns $0, \dots, k - 1$. -/
@[expose] def singleRowPrefixSums {α : Type*} [Add α] {n : ℕ}
    (x y : Fin n → α) (i : Fin n) (k : ℕ) : List α :=
  ((List.finRange n).take k).map fun j ↦ x i + y j

private theorem take_succ_finRange (n k : ℕ) (hk : k < n) :
    (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
  rw [List.take_succ_eq_append_getElem (by simp [hk])]
  simp

private theorem rowPrefixSums_zero {α : Type*} [Add α] {n : ℕ} (x y : Fin n → α) :
    rowPrefixSums x y 0 = [] := by
  simp [rowPrefixSums]

private theorem rowPrefixSums_succ {α : Type*} [Add α] {n : ℕ} (x y : Fin n → α)
    {r : ℕ} (hr : r < n) :
    rowPrefixSums x y (r + 1) =
      rowPrefixSums x y r ++ singleRowPrefixSums x y ⟨r, hr⟩ n := by
  simp only [rowPrefixSums, singleRowPrefixSums, take_succ_finRange n r hr,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.take_of_length_le (by simp : (List.finRange n).length ≤ n)]

private theorem rowPrefixSums_all {α : Type*} [Add α] {n : ℕ} (x y : Fin n → α) :
    rowPrefixSums x y n = allPairwiseSums x y :=
  allPairwiseSums_eq_take_flatMap x y

private theorem singleRowPrefixSums_succ {α : Type*} [Add α] {n : ℕ}
    (x y : Fin n → α) (i : Fin n) {k : ℕ} (hk : k < n) :
    singleRowPrefixSums x y i (k + 1) =
      singleRowPrefixSums x y i k ++ [x i + y ⟨k, hk⟩] := by
  simp [singleRowPrefixSums, take_succ_finRange n k hk]

/-- **Lemma (Forward-Only Scanning Within Each Row)** (`lem:forward-scan`, `main.tex:658-665`):
within any fixed row `i`, the scanning pointer `cp` is non-decreasing as `j` increases. -/
theorem cp_monotone_within_row {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (i : Fin n) (st : SumsetSortState α)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    (processRowPrefix x y i st k₁ (le_trans h12 hk₂)).cp ≤
      (processRowPrefix x y i st k₂ hk₂).cp := by
  induction k₂ with
  | zero =>
      have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero h12
      subst hk1; exact le_rfl
  | succ k₂ ih =>
      by_cases h : k₁ = k₂ + 1
      · subst h; exact le_rfl
      · have hle : k₁ ≤ k₂ := by omega
        have hstep : (processRowPrefix x y i st k₂ (Nat.le_of_succ_le hk₂)).cp ≤
            (processRowPrefix x y i st (k₂ + 1) hk₂).cp := by
          simp only [processRowPrefix, innerStep]
          exact scanForward_cp_ge _ _ _
        exact (ih hle (Nat.le_of_succ_le hk₂)).trans hstep

/-- Detailed per-step invariant maintained across the `k` insertions inside row `i`. -/
private theorem processRowPrefix_invariant {α : Type*} [Add α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] {n : ℕ} {x y : Fin n → α}
    (hx : Monotone x) (hy : Monotone y) (i : Fin n)
    (st : SumsetSortState α) (base : List α)
    (hsorted : st.z.Pairwise (· ≤ ·))
    (hperm : st.z.Perm base)
    (hip_le : st.ip ≤ st.z.length)
    (hip_bound : ∀ (p : ℕ) (hp : p < st.z.length), p < st.ip →
      st.z[p] ≤ x i + y ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)
    (k : ℕ) (hk : k ≤ n) :
    let res := processRowPrefix x y i st k hk
    res.z.Pairwise (· ≤ ·) ∧
    res.z.Perm (base ++ singleRowPrefixSums x y i k) ∧
    res.cp ≤ res.z.length ∧
    res.ip ≤ res.z.length ∧
    (∀ (p : ℕ) (hp : p < res.z.length), p < res.cp →
      ∀ (hklt : k < n), res.z[p] ≤ x i + y ⟨k, hklt⟩) ∧
    (∀ (hkpos : 0 < k),
      ∃ (hcp_lt : res.cp < res.z.length),
        res.z[res.cp]'hcp_lt = x i + y ⟨k - 1, by omega⟩) ∧
    (∀ (hi : i.val + 1 < n) (hkpos : 0 < k),
      res.ip < res.z.length ∧
      ∀ (p : ℕ) (hp : p < res.z.length), p ≤ res.ip →
        res.z[p] ≤ x ⟨i.val + 1, hi⟩ + y ⟨0, by omega⟩) := by
  induction k with
  | zero =>
      refine ⟨hsorted, by simpa [processRowPrefix, singleRowPrefixSums] using hperm,
        hip_le, hip_le, ?_, ?_, ?_⟩
      · intro p hp hlt _
        exact hip_bound p hp hlt
      · intro hpos; omega
      · intro _ hpos; omega
  | succ k ih =>
      obtain ⟨hsort_p, hperm_p, hcp_le_p, hip_le_p, hcp_lt_p, _, hip_next_p⟩ :=
        ih (Nat.le_of_succ_le hk)
      set prev := processRowPrefix x y i st k (Nat.le_of_succ_le hk)
      set s := x i + y ⟨k, hk⟩
      set r := scanForward prev.z prev.cp s
      set z' := insertAt prev.z r.cp s
      have hr_le : r.cp ≤ prev.z.length := scanForward_cp_le prev.z prev.cp s hcp_le_p
      have hprev_lt : ∀ (p : ℕ) (hp : p < prev.z.length), p < prev.cp → prev.z[p] ≤ s :=
        fun p hp hlt ↦ hcp_lt_p p hp hlt hk
      have hr_lt : ∀ (p : ℕ) (hp : p < prev.z.length), p < r.cp → prev.z[p] ≤ s :=
        scanForward_lt_le prev.z prev.cp s hprev_lt
      have hr_right : ∀ (p : ℕ) (hp : p < prev.z.length), r.cp ≤ p → s ≤ prev.z[p] := by
        intro p hp hge
        have hrc_lt : r.cp < prev.z.length := lt_of_le_of_lt hge hp
        have hstop : s < prev.z[r.cp]'hrc_lt := scanForward_stop_gt prev.z prev.cp s hrc_lt
        by_cases heq : r.cp = p
        · subst heq; exact le_of_lt hstop
        · rw [List.pairwise_iff_getElem] at hsort_p
          exact le_of_lt (lt_of_lt_of_le hstop (hsort_p r.cp p hrc_lt hp (by omega)))
      have hz'_sort : z'.Pairwise (· ≤ ·) :=
        insertAt_pairwise hsort_p hr_le hr_lt hr_right
      have hz'_perm : z'.Perm (base ++ singleRowPrefixSums x y i (k + 1)) := by
        rw [singleRowPrefixSums_succ x y i hk, ← List.append_assoc]
        refine (insertAt_perm prev.z r.cp s).trans ?_
        refine (List.Perm.cons s hperm_p).trans ?_
        exact (List.perm_append_singleton s _).symm
      have hz'_len : z'.length = prev.z.length + 1 := insertAt_length prev.z r.cp s
      have hcp_in : r.cp < z'.length := by omega
      have hz'_at_cp : z'[r.cp]'hcp_in = s := insertAt_getElem_eq prev.z s hr_le
      have hz'_le_cp : ∀ (p : ℕ) (hp : p < z'.length), p ≤ r.cp → z'[p] ≤ s := by
        intro p hp hple
        by_cases heq : p = r.cp
        · subst heq; rw [hz'_at_cp]
        · rw [insertAt_getElem_lt prev.z s (by omega) (by omega)]
          exact hr_lt p (by omega) (by omega)
      set lowNext : Option α :=
        if hi : i.val + 1 < n then some (x ⟨i.val + 1, hi⟩ + y ⟨0, by omega⟩) else none
      set ip' : ℕ := match lowNext with
        | some l => if s ≤ l then r.cp else prev.ip
        | none => prev.ip
      have hip'_le : ip' ≤ z'.length := by
        dsimp only [ip', lowNext]
        split_ifs <;> dsimp only
        · split_ifs <;> omega
        · omega
      have hip'_prop : ∀ (hi : i.val + 1 < n),
          ip' < z'.length ∧
          ∀ (p : ℕ) (hp : p < z'.length), p ≤ ip' →
            z'[p] ≤ x ⟨i.val + 1, hi⟩ + y ⟨0, by omega⟩ := by
        intro hi
        set l := x ⟨i.val + 1, hi⟩ + y ⟨0, by omega⟩
        have hip'_eq : ip' = if s ≤ l then r.cp else prev.ip := by
          simp only [ip', lowNext, hi, ↓reduceDIte, l]
        by_cases hsl : s ≤ l
        · rw [hip'_eq]
          simp only [hsl, ↓reduceIte]
          exact ⟨hcp_in, fun p hp hple ↦ (hz'_le_cp p hp hple).trans hsl⟩
        · rw [hip'_eq]
          simp only [hsl, ↓reduceIte]
          have hkpos : 0 < k := by
            by_contra hkz
            have hk0 : k = 0 := by omega
            subst hk0
            have hle0 : s ≤ l := add_le_add_left (hx (Nat.le_succ i.val)) (y ⟨0, by omega⟩)
            exact hsl hle0
          obtain ⟨hip_lt_p, hip_b_p⟩ := hip_next_p hi hkpos
          have hip_lt_rcp : prev.ip < r.cp := by
            by_contra hnotlt
            have hrcp_le : r.cp ≤ prev.ip := by omega
            have hs_le_zip : s ≤ prev.z[prev.ip]'hip_lt_p := hr_right prev.ip hip_lt_p hrcp_le
            have hzip_le_l : prev.z[prev.ip]'hip_lt_p ≤ l := hip_b_p prev.ip hip_lt_p le_rfl
            exact hsl (hs_le_zip.trans hzip_le_l)
          refine ⟨by omega, fun p hp hple ↦ ?_⟩
          rw [insertAt_getElem_lt prev.z s (by omega) (by omega)]
          exact hip_b_p p (by omega) hple
      have hres_eq : processRowPrefix x y i st (k + 1) hk =
          ⟨z', ip', r.cp, prev.advComps + r.advComps, prev.valueComps + r.valueComps,
            prev.termComps + 1⟩ := rfl
      rw [hres_eq]
      refine ⟨hz'_sort, hz'_perm, le_of_lt hcp_in, hip'_le, ?_, ?_, ?_⟩
      · intro p hp hlt hk1lt
        have hs_le : s ≤ x i + y ⟨k + 1, hk1lt⟩ :=
          add_le_add_right (hy (Nat.le_succ k)) (x i)
        exact (hz'_le_cp p hp (le_of_lt hlt)).trans hs_le
      · intro _
        exact ⟨hcp_in, hz'_at_cp⟩
      · intro hi _
        exact hip'_prop hi

/-- **Repaired Lemma (Insertion-Pointer Invariant)** (Case 1 sharp repair of
`lem:ip-invariant-strong`, `main.tex:495-586`):
for every $0 \le r \le n$, letting $Z^{(r)}$ and $ip_r$ be the list and insertion pointer after
processing rows $0, \dots, r - 1$:
1. $Z^{(r)}$ is sorted, is a permutation of $\{x_{i'} + y_j \mid 0 \le i' < r, 0 \le j < n\}$,
   and has length $r \cdot n$.
2. $ip_r \le |Z^{(r)}|$, every element at index $k < ip_r$ satisfies $Z^{(r)}[k] \le x_r + y_0$,
   and whenever $0 < r < n$, in fact $ip_r < |Z^{(r)}|$ and $Z^{(r)}[ip_r] \le x_r + y_0$.
3. During row $r$, the scanning pointer `cp` starts at `ip_r` and is non-decreasing. -/
theorem ip_invariant_repaired {α : Type*} [Add α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] {n : ℕ} {x y : Fin n → α}
    (hx : Monotone x) (hy : Monotone y) (r : ℕ) (hr : r ≤ n) :
    let st := sumsetSortRows x y r hr
    (st.z.Pairwise (· ≤ ·) ∧ st.z.Perm (rowPrefixSums x y r) ∧ st.z.length = r * n) ∧
    (st.ip ≤ st.z.length ∧
      ∀ (hrlt : r < n),
        (∀ (p : ℕ) (hp : p < st.z.length), p < st.ip →
          st.z[p] ≤ x ⟨r, hrlt⟩ + y ⟨0, by omega⟩) ∧
        (0 < r → ∃ (hip : st.ip < st.z.length),
          st.z[st.ip]'hip ≤ x ⟨r, hrlt⟩ + y ⟨0, by omega⟩)) ∧
    (∀ (hrlt : r < n) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ n),
      (processRowPrefix x y ⟨r, hrlt⟩ st k₁ (le_trans h12 hk₂)).cp ≤
        (processRowPrefix x y ⟨r, hrlt⟩ st k₂ hk₂).cp) := by
  induction r with
  | zero =>
      refine ⟨⟨by simp [sumsetSortRows], by simp [sumsetSortRows, rowPrefixSums_zero],
        by simp [sumsetSortRows]⟩, ?_, ?_⟩
      · refine ⟨by simp [sumsetSortRows], fun _ ↦ ⟨fun p hp hlt ↦ by simp [sumsetSortRows] at hlt,
          fun h0 ↦ by omega⟩⟩
      · intro hrlt k₁ k₂ h12 hk₂
        exact cp_monotone_within_row x y ⟨0, hrlt⟩ _ h12 hk₂
  | succ r ih =>
      obtain ⟨⟨hsort_r, hperm_r, hlen_r⟩, ⟨hip_le_r, hip_b_r⟩, _⟩ := ih (Nat.le_of_succ_le hr)
      have hn_pos : 0 < n := by omega
      have hrow := processRowPrefix_invariant hx hy ⟨r, hr⟩
        (sumsetSortRows x y r (Nat.le_of_succ_le hr))
        (rowPrefixSums x y r) hsort_r hperm_r hip_le_r (hip_b_r hr).1 n le_rfl
      obtain ⟨hsort_s, hperm_s, _, hip_le_s, _, _, hip_next_s⟩ := hrow
      have hperm_eq : (sumsetSortRows x y (r + 1) hr).z.Perm (rowPrefixSums x y (r + 1)) := by
        rw [rowPrefixSums_succ x y hr]
        exact hperm_s
      have hlen_s : (sumsetSortRows x y (r + 1) hr).z.length = (r + 1) * n := by
        have hlen_perm := hperm_s.length_eq
        have hsingle_len : (singleRowPrefixSums x y ⟨r, hr⟩ n).length = n := by
          simp [singleRowPrefixSums]
        have hbase_len : (rowPrefixSums x y r).length = r * n := by
          rw [← hperm_r.length_eq, hlen_r]
        simp only [sumsetSortRows, processRow, List.length_append, hsingle_len,
          hbase_len] at hlen_perm ⊢
        linarith
      refine ⟨⟨hsort_s, hperm_eq, hlen_s⟩, ⟨hip_le_s, ?_⟩, ?_⟩
      · intro hr1lt
        obtain ⟨hip_lt, hip_all⟩ := hip_next_s hr1lt hn_pos
        exact ⟨fun p hp hlt ↦ hip_all p hp (le_of_lt hlt),
          fun _ ↦ ⟨hip_lt, hip_all _ hip_lt le_rfl⟩⟩
      · intro hr1lt k₁ k₂ h12 hk₂
        exact cp_monotone_within_row x y ⟨r + 1, hr1lt⟩ _ h12 hk₂

/-- **Theorem (Correctness)** (`thm:correctness`, `main.tex:628-649`):
for any two non-decreasing sequences $X$ and $Y$ of length $n$ (including with repeated elements,
Remark `main.tex:804-806`), Algorithm 1 produces a sorted list containing all $n^2$ pairwise sums
$x_i + y_j$ with exact multiplicities. -/
theorem sumsetSort_correct {α : Type*} [Add α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] {n : ℕ} {x y : Fin n → α}
    (hx : Monotone x) (hy : Monotone y) :
    (sumsetSortRun x y).z.Pairwise (· ≤ ·) ∧
    (sumsetSortRun x y).z.Perm (allPairwiseSums x y) ∧
    (sumsetSortRun x y).z.length = n * n := by
  obtain ⟨⟨hsort, hperm, hlen⟩, _, _⟩ := ip_invariant_repaired hx hy n le_rfl
  rw [rowPrefixSums_all] at hperm
  exact ⟨hsort, hperm, hlen⟩

/-! ### Bound on Position Skips Within Each Row (`lem:scan-bound`, `main.tex:667-674`) -/

/-- The cursor in the original list $Z^{(i)}$ (before row `i` insertions) at the start of step `k`
of row `i`: at `k = 0` it is `ip_i`; after `k ≥ 1` insertions, `k - 1` newly inserted elements of
row `i` precede `z[cp] = s_{k-1}`, so the next unskipped element of $Z^{(i)}$ has original index
`cp - (k - 1)`. -/
@[expose] def origCursor {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (i : Fin n) (k : ℕ) (hk : k ≤ n) : ℕ :=
  let st := processRowPrefix x y i (sumsetSortRows x y i.val (Nat.le_of_lt i.isLt)) k hk
  if k = 0 then st.ip else st.cp - (k - 1)

/-- Original index `m` in $Z^{(i)}$ is passed over by `cp` during column step `j` of row `i`
iff `origCursor x y i j ≤ m < origCursor x y i (j + 1)`. -/
@[expose] def skippedAtStep {α : Type*} [Add α] [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (i : Fin n) (j : Fin n) (m : ℕ) : Prop :=
  origCursor x y i j.val (Nat.le_of_lt j.isLt) ≤ m ∧
    m < origCursor x y i (j.val + 1) j.isLt

/-- **Lemma (Bound on Position Skips)** (`lem:scan-bound`, `main.tex:667-674`):
within any fixed row `i`, the original-position cursor `origCursor` is non-decreasing across steps,
so each previously inserted element $m \in Z^{(i)}$ is skipped (passed over by `cp`) during at most
one column step `j` in row `i`. -/
theorem scan_skip_at_most_once_per_row {α : Type*} [Add α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] {n : ℕ} {x y : Fin n → α}
    (hx : Monotone x) (hy : Monotone y) (i : Fin n) :
    (∀ (k : ℕ) (hk : k + 1 ≤ n),
      origCursor x y i k (Nat.le_of_succ_le hk) ≤ origCursor x y i (k + 1) hk) ∧
    (∀ (m : ℕ) (j₁ j₂ : Fin n),
      skippedAtStep x y i j₁ m → skippedAtStep x y i j₂ m → j₁ = j₂) := by
  have hmono_step : ∀ (k : ℕ) (hk : k + 1 ≤ n),
      origCursor x y i k (Nat.le_of_succ_le hk) ≤ origCursor x y i (k + 1) hk := by
    intro k hk
    cases k with
    | zero =>
        simp only [origCursor, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, Nat.sub_zero]
        exact (processRowPrefix_advComps_eq x y i _ 1 hk).2
    | succ k =>
        simp only [origCursor, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        obtain ⟨⟨hsort_i, hperm_i, _⟩, ⟨hip_le_i, hip_b_i⟩, _⟩ :=
          ip_invariant_repaired hx hy i.val (Nat.le_of_lt i.isLt)
        have hinv := processRowPrefix_invariant hx hy i
          (sumsetSortRows x y i.val (Nat.le_of_lt i.isLt))
          (rowPrefixSums x y i.val) hsort_i hperm_i hip_le_i (hip_b_i i.isLt).1
          (k + 1) (Nat.le_of_succ_le hk)
        obtain ⟨_, _, _, _, _, hcp_at, _⟩ := hinv
        obtain ⟨hcp_lt, hcp_val⟩ := hcp_at (Nat.succ_pos k)
        set prev := processRowPrefix x y i (sumsetSortRows x y i.val (Nat.le_of_lt i.isLt))
          (k + 1) (Nat.le_of_succ_le hk)
        set s_next := x i + y ⟨k + 1, hk⟩
        have hle_s : prev.z[prev.cp]'hcp_lt ≤ s_next := by
          rw [hcp_val]
          exact add_le_add_right (hy (Nat.le_succ k)) (x i)
        have hstep_gt : prev.cp + 1 ≤ (scanForward prev.z prev.cp s_next).cp := by
          rw [scanForward_unfold]
          simp only [hcp_lt, ↓reduceDIte, hle_s, ↓reduceIte]
          exact scanForward_cp_ge prev.z (prev.cp + 1) s_next
        have hnext_cp : (processRowPrefix x y i (sumsetSortRows x y i.val (Nat.le_of_lt i.isLt))
            (k + 2) hk).cp = (scanForward prev.z prev.cp s_next).cp := rfl
        rw [hnext_cp]
        omega
  have hmono : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n),
      origCursor x y i a (le_trans hab hb) ≤ origCursor x y i b hb := by
    intro a b hab hb
    induction b with
    | zero =>
        have ha : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha; exact le_rfl
    | succ b ih =>
        by_cases h : a = b + 1
        · subst h; exact le_rfl
        · exact (ih (by omega) (Nat.le_of_succ_le hb)).trans (hmono_step b hb)
  refine ⟨hmono_step, fun m j₁ j₂ h₁ h₂ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle := hmono (Nat.succ_le_of_lt hlt) (Nat.le_of_lt j₂.isLt)
    exact not_lt_of_ge (hle.trans h₂.1) h₁.2
  · have hle := hmono (Nat.succ_le_of_lt hgt) (Nat.le_of_lt j₁.isLt)
    exact not_lt_of_ge (hle.trans h₁.1) h₂.2

/-! ### Worked Example (§2.7, `main.tex:984-1149`) and Formalization-Note Counterexamples -/

/-- **Worked Example** (§2.7, `main.tex:984-1149`):
Algorithm 1 on $X = [2, 4, 6]$ and $Y = [1, 3, 5]$ produces the sorted sumset
`[3, 5, 5, 7, 7, 7, 9, 9, 11]`. -/
theorem sumsetSort_example_output :
    (sumsetSortRun (![2, 4, 6] : Fin 3 → ℤ) ![1, 3, 5]).z =
      [3, 5, 5, 7, 7, 7, 9, 9, 11] := by
  decide

/-- Counterexample to the literal equality in Lemma `lem:ip-invariant-strong`(ii)
(`main.tex:508,514`): on strictly increasing $X = [0, 1]$ and $Y = [0, 2]$, after row $0$ we have
$Z^{(1)} = [0, 2]$, $\mathrm{low}[1] = 1$, and $ip_1 = 0$, so $Z^{(1)}[ip_1] = 0 \le 1$ (it is not
the first index exceeding $\mathrm{low}[1]$, which is $1$). -/
theorem not_ip_eq_first_gt_low :
    ∃ (n : ℕ) (x y : Fin n → ℝ) (r : ℕ) (hr : r < n),
      StrictMono x ∧ StrictMono y ∧
      ∃ (hip : (sumsetSortRows x y r (Nat.le_of_lt hr)).ip <
          (sumsetSortRows x y r (Nat.le_of_lt hr)).z.length),
        ¬ (x ⟨r, hr⟩ + y ⟨0, by omega⟩ <
          (sumsetSortRows x y r (Nat.le_of_lt hr)).z[(sumsetSortRows x y r
            (Nat.le_of_lt hr)).ip]'hip) := by
  let x : Fin 2 → ℝ := ![0, 1]
  let y : Fin 2 → ℝ := ![0, 2]
  have hx : StrictMono x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [x]
  have hy : StrictMono y := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [y]
  obtain ⟨_, ⟨_, hbound⟩, _⟩ := ip_invariant_repaired hx.monotone hy.monotone 1 (by omega)
  obtain ⟨hip, hle⟩ := (hbound (by omega)).2 (by omega)
  exact ⟨2, x, y, 1, by omega, hx, hy, hip, not_lt_of_ge hle⟩

/-- Stronger counterexample showing that even updating `ip ← cp + 1` fails the literal equality
$ip_i = \min\{k : Z^{(i)}[k] > \mathrm{low}[i]\}$ (`lem:ip-invariant-strong`(ii)): on
$X = [0, 2, 9]$ and $Y = [0, 5, 8]$, after row $1$ we have $Z^{(2)} = [0, 2, 5, 7, 8, 10]$,
$\mathrm{low}[2] = 9$, and $ip_2 = 3$, so even at $ip_2 + 1 = 4$ the entry $Z^{(2)}[4] = 8 < 9$
(an earlier-row sum lies strictly between the last qualifying row-1 sum $7$ and
$\mathrm{low}[2]$). -/
theorem not_ip_succ_eq_first_gt_low :
    let x : Fin 3 → ℤ := ![0, 2, 9]
    let y : Fin 3 → ℤ := ![0, 5, 8]
    let st := sumsetSortRows x y 2 (by omega)
    StrictMono x ∧ StrictMono y ∧
      st.z = [0, 2, 5, 7, 8, 10] ∧
      st.ip = 3 ∧
      st.z[st.ip + 1]'(by decide) < x ⟨2, by omega⟩ + y ⟨0, by omega⟩ := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- Counterexample to the prose claim in Corollary `cor:no_backtrack` (`main.tex:620-622`) that
`cp` never moves backward when transitioning from row $i$ to row $i + 1$: on the paper's own
example $X = [2, 4, 6]$, $Y = [1, 3, 5]$, `cp` ends row $0$ at index $2$ and resets to
`ip_1 = 1 < 2` at the start of row $1$. -/
theorem cp_resets_backward_between_rows :
    let x : Fin 3 → ℤ := ![2, 4, 6]
    let y : Fin 3 → ℤ := ![1, 3, 5]
    let st1 := sumsetSortRows x y 1 (by omega)
    st1.ip < st1.cp := by
  decide

/-! ### Case-2 Refutations: Cubic Comparison Complexity of Algorithm 1
(`thm:comparison-complexity`, `amortizedTime`) -/

/-- Counterexample first array $X_n(i) = i$ (strictly increasing real sequence of length $n$). -/
@[expose] def badX (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (i.val : ℝ)

/-- Counterexample second array $Y_n(j) = n \cdot j$ (strictly increasing real sequence of length
$n$ for $n \ge 1$; all $n^2$ sums $i + n j$ are distinct). -/
@[expose] def badY (n : ℕ) : Fin n → ℝ :=
  fun j ↦ ((n * j.val : ℕ) : ℝ)

theorem badX_strictMono (n : ℕ) : StrictMono (badX n) := by
  intro a b hab
  exact Nat.cast_lt.mpr hab

theorem badY_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (badY n) := by
  intro a b hab
  have hmul : n * a.val < n * b.val := Nat.mul_lt_mul_of_pos_left hab (by omega)
  exact Nat.cast_lt.mpr hmul

/-- Count of elements `≤ s` is invariant under permutations. -/
private theorem countP_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) (p : α → Bool) :
    l₁.countP p = l₂.countP p :=
  h.countP_eq p

/-- In `rowPrefixSums (badX n) (badY n) m`, the number of entries `≤ t` (for `m ≤ t + 1` and
`t < n`) is `m`. -/
private theorem countP_rowPrefixSums_bad_le {n m t : ℕ} (hmt : m ≤ t + 1) (htn : t < n) :
    (rowPrefixSums (badX n) (badY n) m).countP (fun a ↦ decide (a ≤ (t : ℝ))) = m := by
  induction m with
  | zero => simp [rowPrefixSums_zero]
  | succ m ihm =>
      have hmn : m < n := by omega
      rw [rowPrefixSums_succ (badX n) (badY n) hmn, List.countP_append, ihm (by omega)]
      have hsingle : (singleRowPrefixSums (badX n) (badY n) ⟨m, hmn⟩ n).countP
          (fun a ↦ decide (a ≤ (t : ℝ))) = 1 := by
        have hfin : (List.finRange n).take n = List.finRange n :=
          List.take_of_length_le (by simp)
        simp only [singleRowPrefixSums, hfin, List.countP_map]
        have hpred : ((fun a : ℝ ↦ decide (a ≤ (t : ℝ))) ∘
            fun j : Fin n ↦ badX n ⟨m, hmn⟩ + badY n j) =
            (fun j : Fin n ↦ decide (j.val = 0)) := by
          funext j
          simp only [Function.comp_apply, badX, badY, ← Nat.cast_add, Nat.cast_le,
            decide_eq_decide]
          constructor
          · intro hle
            by_contra hjne
            have hmul : n ≤ n * j.val := Nat.le_mul_of_pos_right n (by omega)
            omega
          · intro hj0
            rw [hj0, Nat.mul_zero, Nat.add_zero]
            omega
        rw [hpred]
        have hperm : ((List.finRange n).filter (fun j : Fin n ↦ decide (j.val = 0))).Perm
            [⟨0, by omega⟩] := by
          rw [List.perm_ext_iff_of_nodup
            ((List.nodup_finRange n).filter _) (List.nodup_singleton _)]
          intro a
          simp [Fin.ext_iff]
        rw [List.countP_eq_length_filter, hperm.length_eq]
        rfl
      rw [hsingle]

/-- Every element in `rowPrefixSums (badX n) (badY n) r ++ singleRowPrefixSums ... r (n - 1)` is
`≤ r + n * (n - 1)`. -/
private theorem countP_all_le_last_bad {n r : ℕ} (hr : r < n) :
    (rowPrefixSums (badX n) (badY n) r ++
      singleRowPrefixSums (badX n) (badY n) ⟨r, hr⟩ (n - 1)).countP
      (fun a ↦ decide (a ≤ (r : ℝ) + ((n * (n - 1) : ℕ) : ℝ))) = (r + 1) * n - 1 := by
  have hall : ∀ a ∈ rowPrefixSums (badX n) (badY n) r ++
      singleRowPrefixSums (badX n) (badY n) ⟨r, hr⟩ (n - 1),
      decide (a ≤ (r : ℝ) + ((n * (n - 1) : ℕ) : ℝ)) = true := by
    intro a ha
    rw [decide_eq_true_eq]
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · simp only [rowPrefixSums, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨i, hi, j, _, rfl⟩ := ha
      have hi_lt : i.val < r := by
        rw [List.mem_iff_getElem] at hi
        obtain ⟨idx, hidx, hget⟩ := hi
        have hlen : ((List.finRange n).take r).length = r := by
          simp [Nat.le_of_lt hr]
        rw [List.getElem_take, List.getElem_finRange] at hget
        have hval : i.val = idx := congrArg Fin.val hget.symm
        omega
      have hj_le : j.val ≤ n - 1 := by omega
      simp only [badX, badY, ← Nat.cast_add, Nat.cast_le]
      have hmul : n * j.val ≤ n * (n - 1) := Nat.mul_le_mul_left n hj_le
      omega
    · simp only [singleRowPrefixSums, List.mem_map] at ha
      obtain ⟨j, _, rfl⟩ := ha
      have hj_le : j.val ≤ n - 1 := by omega
      simp only [badX, badY, ← Nat.cast_add, Nat.cast_le]
      have hmul : n * j.val ≤ n * (n - 1) := Nat.mul_le_mul_left n hj_le
      omega
  rw [List.countP_eq_length.mpr hall, List.length_append]
  have h1 : (rowPrefixSums (badX n) (badY n) r).length = r * n := by
    simp only [rowPrefixSums, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hr)]
  have h2 : (singleRowPrefixSums (badX n) (badY n) ⟨r, hr⟩ (n - 1)).length = n - 1 := by
    simp only [singleRowPrefixSums, List.length_map, List.length_take, List.length_finRange]
    omega
  rw [h1, h2]
  have hpos : 1 ≤ n := by omega
  calc r * n + (n - 1) = r * n + n - 1 := by omega
    _ = (r + 1) * n - 1 := by ring_nf

/-- Exact `ip` and `advComps` characterization on `(badX n, badY n)` after `r` rows. -/
private theorem sumsetSortRows_bad_state {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r ≤ n) :
    let st := sumsetSortRows (badX n) (badY n) r hr
    (r < n → st.ip = if r = 0 then 0 else r - 1) ∧
    2 * st.advComps + (if r = 0 then 0 else 2) = r * (r + 1) * n - r * (r - 1) := by
  have hx := (badX_strictMono n).monotone
  have hy := (badY_strictMono hn).monotone
  induction r with
  | zero =>
      simp [sumsetSortRows]
  | succ r ih =>
      obtain ⟨hip_r, hadv_r⟩ := ih (Nat.le_of_succ_le hr)
      have hrlt : r < n := hr
      set stR := sumsetSortRows (badX n) (badY n) r (Nat.le_of_succ_le hr)
      have hip_val : stR.ip = if r = 0 then 0 else r - 1 := hip_r hrlt
      obtain ⟨⟨hsort_r, hperm_r, _⟩, ⟨hip_le_r, hip_b_r⟩, _⟩ :=
        ip_invariant_repaired hx hy r (Nat.le_of_succ_le hr)
      -- Step 1: final `cp` after row `r` is `(r + 1) * n - 1`.
      have hcp_end : (processRow (badX n) (badY n) stR ⟨r, hrlt⟩).cp = (r + 1) * n - 1 := by
        have hstep_eq : processRow (badX n) (badY n) stR ⟨r, hrlt⟩ =
            innerStep (badX n ⟨r, hrlt⟩)
              (if hi : r + 1 < n then some (badX n ⟨r + 1, hi⟩ + badY n ⟨0, by omega⟩) else none)
              (processRowPrefix (badX n) (badY n) ⟨r, hrlt⟩ stR (n - 1) (by omega))
              (badY n ⟨n - 1, by omega⟩) := by
          unfold processRow
          conv_lhs =>
            rw [show processRowPrefix (badX n) (badY n) ⟨r, hrlt⟩ stR n le_rfl =
                processRowPrefix (badX n) (badY n) ⟨r, hrlt⟩ stR ((n - 1) + 1) (by omega) by
              congr 1; omega]
          rfl
        rw [hstep_eq]
        dsimp only [innerStep]
        have hinv := processRowPrefix_invariant hx hy ⟨r, hrlt⟩ stR
          (rowPrefixSums (badX n) (badY n) r) hsort_r hperm_r hip_le_r (hip_b_r hrlt).1
          (n - 1) (by omega)
        obtain ⟨hsort_p, hperm_p, hcp_le_p, _, hcp_lt_p, _, _⟩ := hinv
        rw [scanForward_cp_eq_countP_le hsort_p hcp_le_p
          (fun p hp hlt ↦ hcp_lt_p p hp hlt (by omega))]
        rw [countP_perm hperm_p]
        simpa [badX, badY] using countP_all_le_last_bad hrlt
      -- Step 2: `ip` after row `r` (when `r + 1 < n`) equals `r`.
      have hip_next : r + 1 < n → (processRow (badX n) (badY n) stR ⟨r, hrlt⟩).ip = r := by
        intro hr1lt
        have hip_at_1 : (processRowPrefix (badX n) (badY n) ⟨r, hrlt⟩ stR 1 hn).ip = r := by
          simp only [processRowPrefix, innerStep, hr1lt, ↓reduceDIte]
          have hs_le : badX n ⟨r, hrlt⟩ + badY n ⟨0, by omega⟩ ≤
              badX n ⟨r + 1, hr1lt⟩ + badY n ⟨0, by omega⟩ := by
            simp only [badX, badY, Nat.mul_zero, Nat.cast_zero, add_zero, Nat.cast_le]
            omega
          simp only [hs_le, ↓reduceIte]
          rw [scanForward_cp_eq_countP_le hsort_r hip_le_r (hip_b_r hrlt).1]
          rw [countP_perm hperm_r]
          simpa [badX, badY] using countP_rowPrefixSums_bad_le (n := n) (m := r) (t := r)
            (by omega) hrlt
        have hip_const : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n),
            (processRowPrefix (badX n) (badY n) ⟨r, hrlt⟩ stR k hk).ip = r := by
          intro k hk1 hk
          induction k with
          | zero => omega
          | succ k ihk =>
              by_cases hk0 : k = 0
              · subst hk0; exact hip_at_1
              · simp only [processRowPrefix, innerStep, hr1lt, ↓reduceDIte]
                have hs_gt : ¬ (badX n ⟨r, hrlt⟩ + badY n ⟨k, hk⟩ ≤
                    badX n ⟨r + 1, hr1lt⟩ + badY n ⟨0, by omega⟩) := by
                  simp only [badX, badY, Nat.mul_zero, Nat.cast_zero, add_zero, ← Nat.cast_add,
                    Nat.cast_le, not_le]
                  have hmul : n ≤ n * k := Nat.le_mul_of_pos_right n (by omega)
                  omega
                simp only [hs_gt, ↓reduceIte]
                exact ihk (by omega) (Nat.le_of_succ_le hk)
        exact hip_const n hn le_rfl
      -- Step 3: combine `advComps` via row telescoping `A_r = cp_{r, n} - ip_r`.
      have hrow_adv := (processRowPrefix_advComps_eq (badX n) (badY n) ⟨r, hrlt⟩ stR n le_rfl).1
      change (r + 1 < n → (processRow (badX n) (badY n) stR ⟨r, hrlt⟩).ip = r) ∧
        2 * (processRow (badX n) (badY n) stR ⟨r, hrlt⟩).advComps + 2 =
          (r + 1) * (r + 2) * n - (r + 1) * r
      refine ⟨hip_next, ?_⟩
      change (processRow (badX n) (badY n) stR ⟨r, hrlt⟩).advComps =
        stR.advComps + ((processRow (badX n) (badY n) stR ⟨r, hrlt⟩).cp - stR.ip) at hrow_adv
      rw [hrow_adv, hcp_end, hip_val]
      cases r with
      | zero =>
          simp only [↓reduceIte, Nat.sub_zero, Nat.zero_add, Nat.one_mul,
            Nat.mul_zero] at hadv_r ⊢
          have h0 : stR.advComps = 0 := by omega
          rw [h0]
          omega
      | succ r =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at hadv_r ⊢
          have h1le : 1 ≤ (r + 2) * n := Nat.mul_pos (by omega) hn
          have hge1 : r ≤ (r + 2) * n - 1 := by
            have : r + 2 ≤ (r + 2) * n := Nat.le_mul_of_pos_right _ hn
            omega
          have hsub_le : (r + 1) * r ≤ (r + 1) * (r + 2) * n := by
            have h1 : r ≤ r + 2 := by omega
            have h2 : (r + 1) * r ≤ (r + 1) * (r + 2) := Nat.mul_le_mul_left _ h1
            exact h2.trans (Nat.le_mul_of_pos_right _ hn)
          have hsub_le2 : (r + 2) * (r + 1) ≤ (r + 2) * (r + 3) * n := by
            have h1 : r + 1 ≤ r + 3 := by omega
            have h2 : (r + 2) * (r + 1) ≤ (r + 2) * (r + 3) := Nat.mul_le_mul_left _ h1
            exact h2.trans (Nat.le_mul_of_pos_right _ hn)
          zify [h1le, hge1, hsub_le, hsub_le2] at hadv_r ⊢
          linarith

/-- **Exact cubic formula for Algorithm 1 advancing comparisons**:
for all $n \ge 1$, on the strictly increasing arrays $X_n(i) = i$, $Y_n(j) = n j$,
$$2\,T_{\mathrm{adv}}(X_n, Y_n) + 2 = n^3 + n,$$
i.e., $T_{\mathrm{adv}}(X_n, Y_n) = \frac{n^3 + n}{2} - 1 = \Theta(n^3)$. -/
theorem sumsetSortRun_bad_advComps (n : ℕ) (hn : 1 ≤ n) :
    2 * (sumsetSortRun (badX n) (badY n)).advComps + 2 = n ^ 3 + n := by
  have h := (sumsetSortRows_bad_state hn n le_rfl).2
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at h
  have hle : n * (n - 1) ≤ n * (n + 1) * n := by
    have h1 : n - 1 ≤ n + 1 := by omega
    exact (Nat.mul_le_mul_left n h1).trans (Nat.le_mul_of_pos_right _ hn)
  have hcalc : n * (n + 1) * n - n * (n - 1) = n ^ 3 + n := by
    zify [hle, hn]
    ring
  rw [sumsetSortRun, h, hcalc]

/-- For every $n \ge 4$, Algorithm 1 already exceeds $2n^2$ advancing comparisons on
`(badX n, badY n)`. -/
theorem sumsetSortRun_bad_advComps_gt_two_sq {n : ℕ} (hn : 4 ≤ n) :
    2 * n ^ 2 < (sumsetSortRun (badX n) (badY n)).advComps := by
  have h := sumsetSortRun_bad_advComps n (by omega)
  have hcube : 4 * n ^ 2 + 2 < n ^ 3 + n := by nlinarith
  omega

/-- Single-row counterexample to the informal claim inside the proof of Lemma `lem:scan-bound`
(`main.tex:673`) that row `i` skips at most $n$ elements: for $n = 3$ on `(badX 3, badY 3)`,
row $2$ performs $7 > 3$ pointer advances (skipping $5 > 3$ earlier-row elements). -/
theorem row_advances_can_exceed_n :
    let x := badX 3
    let y := badY 3
    let st2 := sumsetSortRows x y 2 (by omega)
    let st3 := sumsetSortRows x y 3 le_rfl
    3 < st3.advComps - st2.advComps := by
  have h2 := (sumsetSortRows_bad_state (n := 3) (by omega) 2 (by omega)).2
  have h3 := (sumsetSortRows_bad_state (n := 3) (by omega) 3 le_rfl).2
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at h2 h3
  omega

/-- **Refutation of Theorem `thm:comparison-complexity`** (`main.tex:653-656`):
Algorithm 1 does NOT satisfy the claimed $2n^2$ upper bound on total comparisons (even counting
only advancing comparisons $T_{\mathrm{adv}}$ and restricting to strictly increasing inputs). -/
theorem not_sumsetSort_comparisons_le_two_sq :
    ¬ (∀ (n : ℕ) (x y : Fin n → ℝ), StrictMono x → StrictMono y →
      (sumsetSortRun x y).advComps ≤ 2 * n ^ 2) := by
  intro h
  have h4 := h 4 (badX 4) (badY 4) (badX_strictMono 4) (badY_strictMono (by omega))
  have hgt := sumsetSortRun_bad_advComps_gt_two_sq (n := 4) le_rfl
  omega

/-- **Refutation of Theorem `thm:comparison-complexity` in `Cslib.Query`** (`main.tex:653-656`):
in the `Cslib.FreeM (LEQuery ℝ)` comparison model, Algorithm 1 exceeds $2n^2$ key comparisons
already on strictly increasing sequences of length $n = 4$. -/
theorem not_sumsetSortQuery_comparisons_le_two_sq :
    ¬ (∀ (n : ℕ) (x y : Fin n → ℝ), StrictMono x → StrictMono y →
      (sumsetSortQuery x y).countQueries
        (LEQuery.oracleOf fun a b : ℝ ↦ decide (a ≤ b)) ≤ 2 * n ^ 2) := by
  intro h
  have h4 := h 4 (badX 4) (badY 4) (badX_strictMono 4) (badY_strictMono (by omega))
  have heq := (sumsetSortQuery_eval_and_count (badX 4) (badY 4)).2
  have hle := sumsetSortRun_advComps_le_valueComps (badX 4) (badY 4)
  have hgt := sumsetSortRun_bad_advComps_gt_two_sq (n := 4) le_rfl
  omega

/-- **Refutation of Corollary `amortizedTime`** (`main.tex:784-787`):
Algorithm 1 does NOT run in $O(n^2)$ comparisons — for every constant $C$ and threshold $N_0$,
there exists $n \ge N_0$ and strictly increasing real sequences of length $n$ on which
$T_{\mathrm{adv}} > C n^2$. -/
theorem not_sumsetSort_comparisons_bigO_sq :
    ¬ (∃ (C : ℝ) (N₀ : ℕ), ∀ (n : ℕ), N₀ ≤ n →
      ∀ (x y : Fin n → ℝ), StrictMono x → StrictMono y →
        ((sumsetSortRun x y).advComps : ℝ) ≤ C * (n : ℝ) ^ 2) := by
  rintro ⟨C, N₀, hC⟩
  obtain ⟨K, hK⟩ := exists_nat_gt C
  let n : ℕ := max N₀ (max 4 (2 * K + 2))
  have hnN : N₀ ≤ n := le_max_left _ _
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnK : 2 * K + 2 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbound := hC n hnN (badX n) (badY n) (badX_strictMono n) (badY_strictMono (by omega))
  have hexact : (2 : ℝ) * ((sumsetSortRun (badX n) (badY n)).advComps : ℝ) + 2 =
      (n : ℝ) ^ 3 + (n : ℝ) := by
    exact_mod_cast sumsetSortRun_bad_advComps n (by omega)
  have hnR : (2 : ℝ) * (K : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hnK
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hC2 : 2 * C * (n : ℝ) ^ 2 < 2 * (K : ℝ) * (n : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- **Refutation of Corollary `amortizedTime` in `Cslib.Query`** (`main.tex:784-787`):
Algorithm 1 in `Cslib.FreeM (LEQuery ℝ)` does not run in $O(n^2)$ comparisons even when restricted
to strictly increasing inputs. -/
theorem not_sumsetSortQuery_comparisons_bigO_sq :
    ¬ (∃ (C : ℝ) (N₀ : ℕ), ∀ (n : ℕ), N₀ ≤ n →
      ∀ (x y : Fin n → ℝ), StrictMono x → StrictMono y →
        ((sumsetSortQuery x y).countQueries
          (LEQuery.oracleOf fun a b : ℝ ↦ decide (a ≤ b)) : ℝ) ≤ C * (n : ℝ) ^ 2) := by
  rintro ⟨C, N₀, hC⟩
  obtain ⟨K, hK⟩ := exists_nat_gt C
  let n : ℕ := max N₀ (max 4 (2 * K + 2))
  have hnN : N₀ ≤ n := le_max_left _ _
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnK : 2 * K + 2 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbound := hC n hnN (badX n) (badY n) (badX_strictMono n) (badY_strictMono (by omega))
  have heq := (sumsetSortQuery_eval_and_count (badX n) (badY n)).2
  have hle : ((sumsetSortRun (badX n) (badY n)).advComps : ℝ) ≤
      ((sumsetSortQuery (badX n) (badY n)).countQueries
        (LEQuery.oracleOf fun a b : ℝ ↦ decide (a ≤ b)) : ℝ) := by
    rw [heq]
    exact_mod_cast sumsetSortRun_advComps_le_valueComps (badX n) (badY n)
  have hexact : (2 : ℝ) * ((sumsetSortRun (badX n) (badY n)).advComps : ℝ) + 2 =
      (n : ℝ) ^ 3 + (n : ℝ) := by
    exact_mod_cast sumsetSortRun_bad_advComps n (by omega)
  have hnR : (2 : ℝ) * (K : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hnK
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hC2 : 2 * C * (n : ℝ) ^ 2 < 2 * (K : ℝ) * (n : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Even if Algorithm 1's insertion pointer were replaced by the ideal theoretical index
$ip_i^* = \min\{k : Z^{(i)}[k] > \mathrm{low}[i]\} = i$ on `(badX n, badY n)`, the sum of
row pointer advances $\sum_{i=0}^{n-1} (((i + 1)n - 1) - i)$ is still $(n^3 - n)/2 = \Theta(n^3)$,
demonstrating that the cubic blowup is inherent to Algorithm 1's forward scan. -/
theorem idealIp_bad_advances_cubic (n : ℕ) (hn : 1 ≤ n) :
    2 * (∑ i ∈ Finset.range n, ((i + 1) * n - 1 - i)) = n ^ 3 - n := by
  suffices h : ∀ m ≤ n,
      2 * (∑ i ∈ Finset.range m, ((i + 1) * n - 1 - i)) + m * (m + 1) =
        m * (m + 1) * n by
    have hfull := h n le_rfl
    have hle : n ≤ n ^ 3 := by
      have : 1 ≤ n ^ 2 := by nlinarith
      nlinarith
    zify [hle]
    have hfullZ : (2 : ℤ) * ((∑ i ∈ Finset.range n, ((i + 1) * n - 1 - i)) : ℕ) +
        (n : ℤ) * ((n : ℤ) + 1) = (n : ℤ) * ((n : ℤ) + 1) * (n : ℤ) := by
      exact_mod_cast hfull
    linarith
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add]
      have hm_lt : m < n := hm
      have h1le : 1 ≤ (m + 1) * n := Nat.mul_pos (by omega) hn
      have hmle : m ≤ (m + 1) * n - 1 := by
        have : m + 1 ≤ (m + 1) * n := Nat.le_mul_of_pos_right (m + 1) hn
        omega
      have ih' := ih (Nat.le_of_succ_le hm)
      zify [h1le, hmle] at ih' ⊢
      linarith

/-- Unconditional standing-hypothesis non-vacuity witness for the Case-2 refutations:
`(badX 4, badY 4)` satisfies all standing hypotheses (strictly increasing real sequences of length
$4$), Algorithm 1 sorts their sumset correctly, and $T_{\mathrm{adv}} = 33 > 32 = 2 \cdot 4^2$. -/
theorem sumsetSort_standing_hyps_nonvacuity :
    ∃ (x y : Fin 4 → ℝ),
      StrictMono x ∧ StrictMono y ∧
      (sumsetSortRun x y).z.Pairwise (· ≤ ·) ∧
      (sumsetSortRun x y).z.Perm (allPairwiseSums x y) ∧
      (sumsetSortRun x y).advComps = 33 := by
  refine ⟨badX 4, badY 4, badX_strictMono 4, badY_strictMono (by omega), ?_, ?_, ?_⟩
  · exact (sumsetSort_correct (badX_strictMono 4).monotone
      (badY_strictMono (by omega)).monotone).1
  · exact (sumsetSort_correct (badX_strictMono 4).monotone
      (badY_strictMono (by omega)).monotone).2.1
  · have h := sumsetSortRun_bad_advComps 4 (by omega)
    omega

end Papers.arxiv_2504_16393
