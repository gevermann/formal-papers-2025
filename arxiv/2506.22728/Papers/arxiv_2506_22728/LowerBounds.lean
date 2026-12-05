module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2506_22728.Defs
public import Papers.arxiv_2506_22728.QueryModels

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimality and Lower Bounds for `CC` and `NN` (Section 6)

This module formalizes Section 6 of Umezaki et al. (`arXiv:2506.22728`):

## Main definitions

* `padString`, `padStringM`, `padFn`: the linear-time reduction `φ(x) = # x₁ # x₂ # ⋯ # xₙ #`
  (`main.tex:1103`).
* `simPadEqQuery`, `decideSquareFreeOfCrossingAlg`: equality-query transfer from any `CC`
  algorithm on `φ(x)` to square-freeness testing on `x`.
* `distinctNonCrossingFormula`: `k(k-1)/2 + (n-k)(n-k+1)/2` (`main.tex:1135`).

## Main results

* `isSquareFree_iff_crossingCount_padString`: Lemma `lem:square-to-C` (`main.tex:1096-1116`):
  `x` is square-free iff `CC(φ(x), k) = M(φ(x), k)` for every position `k` of `φ(x)`.
* `decideSquareFreeOfCrossingAlg_spec`: query-complexity transfer of Lemma `lem:square-to-C`
  in the deterministic equality-testing model (`main.tex:1118-1126`).
* `nodup_iff_nonCrossingCount_eq`: element-distinctness characterization via `NN(w, k)` for
  `2 < w.length` (`main.tex:1132-1140`), plus sharpness at `n = 2` (`nodup_formula_fails_at_two`).
* `elementDistinctness_eqQuery_lower_bound`: Lemma `lem:ed-equality-lower` (`main.tex:1145-1155`):
  every deterministic equality-testing algorithm for element distinctness requires at least
  `n.choose 2` equality tests in the worst case.
* `nonCrossing_eqQuery_lower_bound`: `Ω(n^2)` (`≥ n.choose 2`) equality-testing lower bound for
  computing all `NN(w, k)` (`3 ≤ n`, `main.tex:1157-1159`).
* `elementDistinctness_cmpQuery_lower_bound`, `nonCrossing_cmpQuery_lower_bound`:
  `Ω(n log n)` (`≥ Nat.clog 2 n.factorial`) comparison-model lower bounds for element distinctness
  and computing all `NN(w, k)` (`3 ≤ n`, `main.tex:1131-1141`), via
  `Cslib.FreeM.exists_countQueries_ge_clog`.
-/

public section

namespace Papers.arxiv_2506_22728

open Finset Cslib Cslib.Algorithms.Lean

/-! ### Section 6.1: Square-freeness reduction to `CC` (Lemma `lem:square-to-C`) -/

/-- The padded string `φ(x) = # x₁ # x₂ # ⋯ # xₙ #` over `Option α`, where `none` represents the
fresh separator `#` (`main.tex:1103`). -/
def padString {α : Type*} (x : List α) : List (Option α) :=
  none :: x.flatMap fun a => [some a, none]

@[simp]
theorem length_padString {α : Type*} (x : List α) :
    (padString x).length = 2 * x.length + 1 := by
  unfold padString
  induction x with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, List.length_nil] at ih ⊢
    omega

theorem getElem_padString_even {α : Type*} (x : List α) {i : ℕ}
    (hi : 2 * i < (padString x).length) :
    (padString x)[2 * i]'hi = none := by
  unfold padString at hi ⊢
  induction x generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      have hidx : 2 * (i + 1) = (2 * i) + 2 := by omega
      have hlt : 2 * i < (none :: xs.flatMap fun b => [some b, none]).length := by
        simp only [List.length_cons, List.flatMap_cons, List.length_append,
          List.length_nil] at hi ⊢
        omega
      simpa only [hidx, List.getElem_cons_succ] using ih hlt

theorem getElem_padString_odd {α : Type*} (x : List α) {i : ℕ}
    (hi : 2 * i + 1 < (padString x).length) :
    (padString x)[2 * i + 1]'hi = some (x[i]'(by rw [length_padString] at hi; omega)) := by
  unfold padString at hi ⊢
  induction x generalizing i with
  | nil =>
    simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, Nat.mul_zero, Nat.zero_add,
        List.getElem_cons_succ, List.getElem_cons_zero]
    | succ i =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      have hlt : 2 * i + 1 < (none :: xs.flatMap fun b => [some b, none]).length := by
        simp only [List.length_cons, List.flatMap_cons, List.length_append,
          List.length_nil] at hi ⊢
        omega
      simpa only [hidx, List.getElem_cons_succ] using ih hlt

/-- Linear-time construction of `padString x` in `TimeM ℕ`. -/
def padStringM {α : Type*} : List α → TimeM ℕ (List (Option α))
  | [] => TimeM.tick 1 >>= fun _ => pure [none]
  | a :: xs =>
    TimeM.tick 1 >>= fun _ =>
      padStringM xs >>= fun rest => pure (none :: some a :: rest)

theorem padStringM_spec {α : Type*} (x : List α) :
    (padStringM x).ret = padString x ∧ (padStringM x).time = x.length + 1 := by
  induction x with
  | nil =>
    simp [padStringM, padString]
  | cons a xs ih =>
    unfold padStringM
    rw [TimeM.ret_bind, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_bind, TimeM.time_pure, ih.1, ih.2]
    refine ⟨?_, by simp; omega⟩
    unfold padString
    simp

/-- **Lemma `lem:square-to-C`** (`main.tex:1096-1116`): `x` is square-free if and only if
`CC(φ(x), k) = M(φ(x), k)` for every position `k` (`1 ≤ k ≤ |φ(x)|`) of `φ(x)`. -/
theorem isSquareFree_iff_crossingCount_padString {α : Type*} [DecidableEq α] (x : List α) :
    IsSquareFree x ↔
      ∀ k, 1 ≤ k → k ≤ (padString x).length →
        crossingCount (padString x) k = crossingMultisetCard (padString x).length k := by
  rw [isSquareFree_iff_no_periodic_slice]
  constructor
  · intro hsf k hk1 hkn
    rw [crossingCount_eq_crossingMultisetCard_iff _ hk1 hkn, dupCount_eq_zero_iff]
    intro s hs
    by_contra hgt
    have h1 : 1 ≤ (cocc k s (padString x)).card := Finset.card_pos.mpr (mem_crossingSet_iff.mp hs)
    have h2 : 2 ≤ (cocc k s (padString x)).card := by omega
    obtain ⟨a, ha, b, hb, hab_ne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (cocc k s (padString x)).card)
    wlog hab : a < b generalizing a b
    · exact this b hb a ha hab_ne.symm (by omega)
    rw [mem_cocc_iff, mem_occ_iff] at ha hb
    rcases ha with ⟨⟨hs_ne, ha1, ha_le, ha_eq⟩, hak, hka⟩
    rcases hb with ⟨⟨_, hb1, hb_le, hb_eq⟩, hbk, hkb⟩
    set L := s.length
    have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs_ne).ne'
    set d := b - a
    have hd_pos : 1 ≤ d := by omega
    have hd_lt_L : d < L := by omega
    have hlen_pad : (padString x).length = 2 * x.length + 1 := length_padString x
    have hget_match : ∀ (t : ℕ), (ht : t < L) →
        (padString x)[a - 1 + t]'(by omega) = (padString x)[b - 1 + t]'(by omega) := by
      intro t ht
      have h1 : t < (slice (padString x) a (a + L - 1)).length := by
        rw [length_slice _ ha1 (by omega) ha_le]; omega
      have h2 : t < (slice (padString x) b (b + L - 1)).length := by
        rw [length_slice _ hb1 (by omega) hb_le]; omega
      have hg : (slice (padString x) a (a + L - 1))[t]'h1 =
          (slice (padString x) b (b + L - 1))[t]'h2 := by
        simp only [ha_eq, hb_eq]
      rwa [getElem_slice _ ha1 (by omega) ha_le h1,
        getElem_slice _ hb1 (by omega) hb_le h2] at hg
    have hd_even : d % 2 = 0 := by
      have h0 := hget_match 0 (by omega)
      simp only [Nat.add_zero] at h0
      by_contra hodd
      rcases Nat.even_or_odd (a - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hb_odd : ∃ q', b - 1 = 2 * q' + 1 := ⟨(b - 1) / 2, by omega⟩
        rcases hb_odd with ⟨q', hq'⟩
        have h1 : (padString x)[a - 1]'(by omega) = none := by
          have := getElem_padString_even x (i := q) (by omega)
          convert this using 2; omega
        have h2 : (padString x)[b - 1]'(by omega) = some (x[q']'(by omega)) := by
          have := getElem_padString_odd x (i := q') (by omega)
          convert this using 2
        rw [h1, h2] at h0
        cases h0
      · have hb_even : ∃ q', b - 1 = 2 * q' := ⟨(b - 1) / 2, by omega⟩
        rcases hb_even with ⟨q', hq'⟩
        have h1 : (padString x)[a - 1]'(by omega) = some (x[q]'(by omega)) := by
          have := getElem_padString_odd x (i := q) (by omega)
          convert this using 2
        have h2 : (padString x)[b - 1]'(by omega) = none := by
          have := getElem_padString_even x (i := q') (by omega)
          convert this using 2
        rw [h1, h2] at h0
        cases h0
    set p := d / 2
    have hp1 : 1 ≤ p := by omega
    have hd_eq : d = 2 * p := by omega
    set m := (a - 1) / 2
    have hm_bound : m + 2 * p ≤ x.length := by omega
    apply hsf (m + 1) p (by omega) hp1 (by omega)
    rw [slice_eq_iff x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    refine ⟨by omega, fun r hr1 hr2 => ?_⟩
    have hr_lt : r < p := by omega
    have hshift : ∃ t < L, a - 1 + t = 2 * (m + r) + 1 ∧ b - 1 + t = 2 * (m + p + r) + 1 := by
      rcases Nat.even_or_odd (a - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine ⟨2 * r + 1, by omega, by omega, by omega⟩
      · refine ⟨2 * r, by omega, by omega, by omega⟩
    rcases hshift with ⟨t, htL, ht1, ht2⟩
    have hm_eq := hget_match t htL
    have h1 : (padString x)[a - 1 + t]'(by omega) = some (x[m + r]'(by omega)) := by
      have := getElem_padString_odd x (i := m + r) (by omega)
      convert this using 2
    have h2 : (padString x)[b - 1 + t]'(by omega) = some (x[m + p + r]'(by omega)) := by
      have := getElem_padString_odd x (i := m + p + r) (by omega)
      convert this using 2
    rw [h1, h2] at hm_eq
    have heq := Option.some.inj hm_eq
    convert heq using 2 <;> omega
  · intro hall i p hi1 hp1 hbound hsq
    set w := padString x
    have hwlen : w.length = 2 * x.length + 1 := length_padString x
    set a := 2 * i - 1
    set b := 2 * i - 1 + 2 * p
    set L := 2 * p + 1
    set s := slice w a (a + L - 1)
    have hcc := hall b (by omega) (by omega)
    rw [crossingCount_eq_crossingMultisetCard_iff w (by omega) (by omega),
      dupCount_eq_zero_iff] at hcc
    have hslen : s.length = L := by
      rw [length_slice w (by omega) (by omega) (by omega)]; omega
    have hs_ne : s ≠ [] := slice_ne_nil w (by omega) (by omega) (by omega)
    have ha_cocc : a ∈ cocc b s w := by
      rw [mem_cocc_iff, mem_occ_iff]
      refine ⟨⟨hs_ne, by omega, by omega, ?_⟩, by omega, by omega⟩
      rw [hslen]
    have hb_slice : slice w b (b + L - 1) = s := by
      have hpad_len : (padString x).length = 2 * x.length + 1 := length_padString x
      rw [slice_eq_iff w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      refine ⟨by omega, fun t ht1 ht2 => ?_⟩
      rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h1 : w[b - 1 + t]'(by omega) = none := by
          have := getElem_padString_even x (i := i - 1 + p + r) (by omega)
          convert this using 2; omega
        have h2 : w[a - 1 + t]'(by omega) = none := by
          have := getElem_padString_even x (i := i - 1 + r) (by omega)
          convert this using 2; omega
        rw [h1, h2]
      · have h1 : w[b - 1 + t]'(by omega) = some (x[i - 1 + p + r]'(by omega)) := by
          have := getElem_padString_odd x (i := i - 1 + p + r) (by omega)
          convert this using 2; omega
        have h2 : w[a - 1 + t]'(by omega) = some (x[i - 1 + r]'(by omega)) := by
          have := getElem_padString_odd x (i := i - 1 + r) (by omega)
          convert this using 2; omega
        rw [h1, h2]
        congr 1
        rw [slice_eq_iff x hi1 (by omega) (by omega) (by omega) (by omega) hbound] at hsq
        have hx := hsq.2 r (by omega) (by omega)
        symm
        convert hx using 2; omega
    have hb_cocc : b ∈ cocc b s w := by
      rw [mem_cocc_iff, mem_occ_iff]
      refine ⟨⟨hs_ne, by omega, by omega, ?_⟩, le_rfl, by omega⟩
      rw [hslen]
      exact hb_slice
    have hcard_le := hcc s (mem_crossingSet_iff.mpr ⟨a, ha_cocc⟩)
    have hcard_ge : 2 ≤ (cocc b s w).card := by
      refine Finset.one_lt_card.mpr ⟨a, ha_cocc, b, hb_cocc, by omega⟩
    omega

/-- Indexed version of `padString` for `x : Fin n → α`. -/
def padFn {n : ℕ} {α : Type*} (x : Fin n → α) : Fin (2 * n + 1) → Option α :=
  fun i => if h : i.1 % 2 = 0 then none else some (x ⟨i.1 / 2, by omega⟩)

theorem list_ofFn_padFn {n : ℕ} {α : Type*} (x : Fin n → α) :
    List.ofFn (padFn x) = padString (List.ofFn x) := by
  refine List.ext_getElem (by rw [List.length_ofFn, length_padString, List.length_ofFn])
    fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  unfold padFn
  rcases Nat.even_or_odd i with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hev : i % 2 = 0 := by omega
    simp only [hev, ↓reduceDIte]
    have hg := getElem_padString_even (List.ofFn x) (i := q) (by omega)
    symm
    convert hg using 2; omega
  · have hodd : ¬ (i % 2 = 0) := by omega
    simp only [hodd, ↓reduceDIte]
    have hq_eq : i / 2 = q := by omega
    have hg := getElem_padString_odd (List.ofFn x) (i := q) (by omega)
    rw [List.getElem_ofFn] at hg
    have hi_eq : 2 * q + 1 = i := by omega
    have h1 :
        (padString (List.ofFn x))[i]'h2 = (padString (List.ofFn x))[2 * q + 1]'(by omega) := by
      congr 1
    rw [h1, hg]
    congr 1
    exact congrArg x (Fin.ext hq_eq)

/-- Simulate an equality query on `φ(x)` using at most `1` equality query on `x`. -/
def simPadEqQuery {n : ℕ} {γ : Type} : FreeM (EqQuery (2 * n + 1)) γ → FreeM (EqQuery n) γ
  | .pure a => .pure a
  | .liftBind (.eq i j) k =>
    if hi : i.1 % 2 = 0 then
      if hj : j.1 % 2 = 0 then simPadEqQuery (k true) else simPadEqQuery (k false)
    else if hj : j.1 % 2 = 0 then
      simPadEqQuery (k false)
    else
      FreeM.lift (EqQuery.eq ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩) >>=
        fun b => simPadEqQuery (k b)

theorem simPadEqQuery_eval {n : ℕ} {α : Type*} [DecidableEq α] {γ : Type}
    (x : Fin n → α) : ∀ (p : FreeM (EqQuery (2 * n + 1)) γ),
    (simPadEqQuery p).eval (eqOracle x) = p.eval (eqOracle (padFn x))
  | .pure _ => rfl
  | .liftBind (.eq i j) cont => by
    unfold simPadEqQuery
    change _ = (cont (eqOracle (padFn x) (.eq i j))).eval (eqOracle (padFn x))
    rw [eqOracle_eq]
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [hi, hj, ↓reduceDIte, padFn, decide_true]
      exact simPadEqQuery_eval x (cont true)
    · simp only [hi, hj, ↓reduceDIte, padFn, reduceCtorEq, decide_false]
      exact simPadEqQuery_eval x (cont false)
    · simp only [hi, hj, ↓reduceDIte, padFn, reduceCtorEq, decide_false]
      exact simPadEqQuery_eval x (cont false)
    · simp only [hi, hj, ↓reduceDIte, FreeM.eval_bind, FreeM.eval_lift,
        eqOracle_eq, padFn, Option.some.injEq]
      exact simPadEqQuery_eval x
        (cont (decide (x ⟨i.1 / 2, by omega⟩ = x ⟨j.1 / 2, by omega⟩)))

theorem simPadEqQuery_countQueries_le {n : ℕ} {α : Type*} [DecidableEq α] {γ : Type}
    (x : Fin n → α) : ∀ (p : FreeM (EqQuery (2 * n + 1)) γ),
    (simPadEqQuery p).countQueries (eqOracle x) ≤ p.countQueries (eqOracle (padFn x))
  | .pure _ => le_rfl
  | .liftBind (.eq i j) cont => by
    unfold simPadEqQuery
    change _ ≤ 1 + (cont (eqOracle (padFn x) (.eq i j))).countQueries (eqOracle (padFn x))
    rw [eqOracle_eq]
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [hi, hj, ↓reduceDIte, padFn, decide_true]
      exact (simPadEqQuery_countQueries_le x (cont true)).trans (Nat.le_add_left _ 1)
    · simp only [hi, hj, ↓reduceDIte, padFn, reduceCtorEq, decide_false]
      exact (simPadEqQuery_countQueries_le x (cont false)).trans (Nat.le_add_left _ 1)
    · simp only [hi, hj, ↓reduceDIte, padFn, reduceCtorEq, decide_false]
      exact (simPadEqQuery_countQueries_le x (cont false)).trans (Nat.le_add_left _ 1)
    · simp only [hi, hj, ↓reduceDIte, FreeM.countQueries_bind, FreeM.countQueries_lift,
        FreeM.eval_lift, eqOracle_eq, padFn, Option.some.injEq]
      exact Nat.add_le_add_left (simPadEqQuery_countQueries_le x _) 1

/-- Check whether an array/list of length `m` matches `[M(m, 1), ..., M(m, m)]`. -/
def allEqualMultisetCard (m : ℕ) (vals : List ℕ) : Bool :=
  decide (vals = (List.range m).map fun i => crossingMultisetCard m (i + 1))

/-- Reduction from square-freeness testing on length `n` to computing all `CC(w, k)` on length
`2 * n + 1` in the equality-testing model (`main.tex:1118-1126`). -/
def decideSquareFreeOfCrossingAlg {n : ℕ}
    (alg : FreeM (EqQuery (2 * n + 1)) (List ℕ)) : FreeM (EqQuery n) Bool :=
  simPadEqQuery alg >>= fun vals => pure (allEqualMultisetCard (2 * n + 1) vals)

/-- **Query-complexity transfer of Lemma `lem:square-to-C`** (`main.tex:1118-1126`):
any equality-testing algorithm computing `[CC(w, 1), ..., CC(w, 2n+1)]` induces an equality-testing
algorithm deciding square-freeness of length-`n` strings with at most the same number of queries. -/
theorem decideSquareFreeOfCrossingAlg_spec {n : ℕ} {α : Type*} [DecidableEq α]
    (alg : FreeM (EqQuery (2 * n + 1)) (List ℕ))
    (hcorrect : ∀ y : Fin (2 * n + 1) → Option α,
      alg.eval (eqOracle y) = (List.range (2 * n + 1)).map fun i =>
        crossingCount (List.ofFn y) (i + 1))
    (x : Fin n → α) :
    ((decideSquareFreeOfCrossingAlg alg).eval (eqOracle x) = true ↔ IsSquareFree (List.ofFn x)) ∧
    (decideSquareFreeOfCrossingAlg alg).countQueries (eqOracle x) ≤
      alg.countQueries (eqOracle (padFn x)) := by
  unfold decideSquareFreeOfCrossingAlg
  refine ⟨?_, ?_⟩
  · rw [FreeM.eval_bind, FreeM.eval_pure, simPadEqQuery_eval, hcorrect (padFn x),
      list_ofFn_padFn, allEqualMultisetCard, decide_eq_true_eq,
      isSquareFree_iff_crossingCount_padString]
    have hlen : (padString (List.ofFn x)).length = 2 * n + 1 := by
      rw [length_padString, List.length_ofFn]
    rw [hlen]
    constructor
    · intro heq k hk1 hkn
      have hget := congrArg (fun l => l[k - 1]?) heq
      simp only [List.getElem?_map, List.getElem?_range (by omega : k - 1 < 2 * n + 1),
        Option.map_some, Option.some.injEq, show k - 1 + 1 = k by omega] at hget
      exact hget
    · intro hall
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      exact hall (i + 1) (by omega) (by omega)
  · rw [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero]
    exact simPadEqQuery_countQueries_le x alg

/-! ### Section 6.2: Element-distinctness reduction to `NN` (`main.tex:1132-1141`) -/

/-- Closed-form value `k(k-1)/2 + (n-k)(n-k+1)/2` of `NN(w, k)` when all characters of `w` are
pairwise distinct (`main.tex:1135`). -/
def distinctNonCrossingFormula (n k : ℕ) : ℕ :=
  k * (k - 1) / 2 + (n - k) * (n - k + 1) / 2

private theorem card_allIntervals (m : ℕ) : (allIntervals m).card = m * (m + 1) / 2 := by
  induction m with
  | zero =>
    have hempty : allIntervals 0 = ∅ := by
      ext p; simp only [mem_allIntervals, notMem_empty, iff_false]; omega
    rw [hempty, card_empty]
  | succ m ih =>
    have hsplit : allIntervals (m + 1) =
        allIntervals m ∪ (Finset.Icc 1 (m + 1)).image (fun i => (i, m + 1)) := by
      ext ⟨i, j⟩
      simp only [mem_allIntervals, mem_union, mem_image, mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨hi1, hij, hjm⟩
        by_cases hj : j ≤ m
        · exact Or.inl ⟨hi1, hij, hj⟩
        · exact Or.inr ⟨i, ⟨hi1, by omega⟩, rfl, by omega⟩
      · rintro (⟨hi1, hij, hjm⟩ | ⟨a, ⟨ha1, ham⟩, rfl, rfl⟩)
        · exact ⟨hi1, hij, by omega⟩
        · exact ⟨ha1, ham, le_rfl⟩
    have hdisj : Disjoint (allIntervals m)
        ((Finset.Icc 1 (m + 1)).image (fun i => (i, m + 1))) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [mem_allIntervals] at h1
      rw [mem_image] at h2
      rcases h2 with ⟨_, _, rfl⟩
      dsimp only at h1
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Icc]
    have h1 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h1]
    have heven : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨q * (q + q + 1), by ring⟩
      · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
    rcases heven with ⟨q, hq⟩
    have h2 : (m + 1) * (m + 1 + 1) = 2 * (q + m + 1) := by
      have : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
    rw [hq, h2, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
      Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    omega

private theorem card_nonemptySubstr_le {α : Type*} [DecidableEq α] (u : List α) :
    (nonemptySubstr u).card ≤ u.length * (u.length + 1) / 2 := by
  have heq : nonemptySubstr u = (allIntervals u.length).image fun p => slice u p.1 p.2 := by
    ext s
    simp only [mem_nonemptySubstr_iff, mem_image, Prod.exists, mem_allIntervals, and_assoc]
  rw [heq, ← card_allIntervals u.length]
  exact Finset.card_image_le

private theorem card_nonemptySubstr_of_nodup {α : Type*} [DecidableEq α] {u : List α}
    (hnd : u.Nodup) : (nonemptySubstr u).card = u.length * (u.length + 1) / 2 := by
  have heq : nonemptySubstr u = (allIntervals u.length).image fun p => slice u p.1 p.2 := by
    ext s
    simp only [mem_nonemptySubstr_iff, mem_image, Prod.exists, mem_allIntervals, and_assoc]
  rw [heq, Finset.card_image_of_injOn, card_allIntervals]
  intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hslice
  rw [mem_coe, mem_allIntervals] at h1 h2
  have hlen := congrArg List.length hslice
  rw [length_slice u h1.1 h1.2.1 h1.2.2, length_slice u h2.1 h2.2.1 h2.2.2] at hlen
  have hget0 :
      (slice u i₁ j₁)[0]'(by rw [length_slice u h1.1 h1.2.1 h1.2.2]; omega) =
      (slice u i₂ j₂)[0]'(by rw [length_slice u h2.1 h2.2.1 h2.2.2]; omega) := by
    simp only [hslice]
  rw [getElem_slice u h1.1 h1.2.1 h1.2.2, getElem_slice u h2.1 h2.2.1 h2.2.2] at hget0
  simp only [Nat.add_zero] at hget0
  have hi_eq : i₁ - 1 = i₂ - 1 := hnd.getElem_inj_iff.mp hget0
  ext <;> dsimp only <;> omega

/-- **Element-distinctness characterization via `NN(w, k)`** (`main.tex:1132-1140`):
for any string `w` of length `n > 2`, all characters of `w` are pairwise distinct iff
`NN(w, k) = k(k-1)/2 + (n-k)(n-k+1)/2` for every `k ∈ [1, n]`. -/
theorem nodup_iff_nonCrossingCount_eq {α : Type*} [DecidableEq α] {w : List α}
    (hw : 2 < w.length) :
    w.Nodup ↔
      ∀ k, 1 ≤ k → k ≤ w.length →
        nonCrossingCount w k = distinctNonCrossingFormula w.length k := by
  constructor
  · intro hnd k hk1 hkn
    rw [nonCrossingCount_eq_card, nonCrossingSet_eq_union w hk1 hkn]
    have hdisj : Disjoint (nonemptySubstr (slice w 1 (k - 1)))
        (nonemptySubstr (slice w (k + 1) w.length)) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      rw [mem_nonemptySubstr_iff] at h1 h2
      rcases h1 with ⟨a₁, b₁, ha₁, hab₁, hb₁, rfl⟩
      rcases h2 with ⟨a₂, b₂, ha₂, hab₂, hb₂, hs_eq⟩
      have hlt_k : 1 ≤ k - 1 := by
        by_contra h0
        have : slice w 1 (k - 1) = [] := slice_of_gt w (by omega)
        rw [this, List.length_nil] at hb₁
        omega
      have hgt_k : k + 1 ≤ w.length := by
        by_contra h0
        have : slice w (k + 1) w.length = [] := slice_of_gt w (by omega)
        rw [this, List.length_nil] at hb₂
        omega
      have hlen1 := length_slice w le_rfl hlt_k (by omega)
      have hlen2 := length_slice w (by omega) hgt_k le_rfl
      rw [slice_slice w le_rfl hlt_k (by omega) ha₁ hab₁ (by omega),
        slice_slice w (by omega) hgt_k le_rfl ha₂ hab₂ (by omega)] at hs_eq
      have hget0 :
          (slice w (1 + a₁ - 1) (1 + b₁ - 1))[0]'(by
            rw [length_slice w (by omega) (by omega) (by omega)]; omega) =
          (slice w (k + 1 + a₂ - 1) (k + 1 + b₂ - 1))[0]'(by
            rw [length_slice w (by omega) (by omega) (by omega)]; omega) := by
        simp only [hs_eq]
      rw [getElem_slice w (by omega) (by omega) (by omega),
        getElem_slice w (by omega) (by omega) (by omega)] at hget0
      simp only [Nat.add_zero] at hget0
      have heq_idx := hnd.getElem_inj_iff.mp hget0
      omega
    rw [Finset.card_union_of_disjoint hdisj]
    have hnd1 : (slice w 1 (k - 1)).Nodup := by
      rw [slice_one_eq_take]; exact hnd.sublist (List.take_sublist _ _)
    have hnd2 : (slice w (k + 1) w.length).Nodup := by
      rw [slice_length_eq_drop w (by omega)]; exact hnd.sublist (List.drop_sublist _ _)
    rw [card_nonemptySubstr_of_nodup hnd1, card_nonemptySubstr_of_nodup hnd2]
    have hlen1 : (slice w 1 (k - 1)).length = k - 1 := by
      rw [slice_one_eq_take, List.length_take]; omega
    have hlen2 : (slice w (k + 1) w.length).length = w.length - k := by
      rw [slice_length_eq_drop w (by omega), List.length_drop]; omega
    rw [hlen1, hlen2]
    unfold distinctNonCrossingFormula
    rw [show k - 1 + 1 = k by omega, Nat.mul_comm (k - 1) k]
  · intro hall
    by_contra hnotnd
    rw [List.nodup_iff_injective_getElem, Function.Injective] at hnotnd
    push Not at hnotnd
    obtain ⟨a, b, heq, hne⟩ := hnotnd
    set i := a.1
    set j := b.1
    have hi : i < w.length := a.2
    have hj : j < w.length := b.2
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    have heq' : w[i]'hi = w[j]'hj := heq
    clear_value i j
    clear heq a b hne
    wlog hij : i < j generalizing i j
    · exact this j i hj hi hne'.symm heq'.symm (by omega)
    have hex_k : ∃ k, 1 ≤ k ∧ k ≤ w.length ∧ k ≠ i + 1 ∧ k ≠ j + 1 := by
      by_cases hi0 : i = 0
      · by_cases hj1 : j = 1
        · exact ⟨3, by omega, by omega, by omega, by omega⟩
        · exact ⟨2, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, le_rfl, by omega, by omega, by omega⟩
    obtain ⟨k, hk1, hkn, hki, hkj⟩ := hex_k
    have hcard_eq := hall k hk1 hkn
    rw [nonCrossingCount_eq_card, nonCrossingSet_eq_union w hk1 hkn] at hcard_eq
    set S₁ := nonemptySubstr (slice w 1 (k - 1))
    set S₂ := nonemptySubstr (slice w (k + 1) w.length)
    have hlen1 : (slice w 1 (k - 1)).length = k - 1 := by
      rw [slice_one_eq_take, List.length_take]; omega
    have hlen2 : (slice w (k + 1) w.length).length = w.length - k := by
      rw [slice_length_eq_drop w (by omega), List.length_drop]; omega
    have hle1 : S₁.card ≤ k * (k - 1) / 2 := by
      have := card_nonemptySubstr_le (slice w 1 (k - 1))
      rw [hlen1, show k - 1 + 1 = k by omega, Nat.mul_comm (k - 1) k] at this
      exact this
    have hle2 : S₂.card ≤ (w.length - k) * (w.length - k + 1) / 2 := by
      have := card_nonemptySubstr_le (slice w (k + 1) w.length)
      rwa [hlen2] at this
    unfold distinctNonCrossingFormula at hcard_eq
    have hmem_single : ∀ p, (hp : p < w.length) → p + 1 ≠ k →
        (p + 1 < k → [w[p]'hp] ∈ S₁) ∧ (k < p + 1 → [w[p]'hp] ∈ S₂) := by
      intro p hp hpk
      constructor
      · intro hlt
        refine mem_nonemptySubstr_iff.mpr ⟨p + 1, p + 1, by omega, le_rfl, by rw [hlen1]; omega, ?_⟩
        rw [slice_slice w le_rfl (by omega) (by omega) (by omega) le_rfl (by omega)]
        rw [show 1 + (p + 1) - 1 = p + 1 by omega, slice_eq_take_drop w (by omega) (by omega),
          show p + 1 + 1 - (p + 1) = 1 by omega, Nat.add_sub_cancel,
          List.drop_eq_getElem_cons hp]
        rfl
      · intro hgt
        refine mem_nonemptySubstr_iff.mpr
          ⟨p + 1 - k, p + 1 - k, by omega, le_rfl, by rw [hlen2]; omega, ?_⟩
        rw [slice_slice w (by omega) (by omega) le_rfl (by omega) le_rfl (by omega)]
        rw [show k + 1 + (p + 1 - k) - 1 = p + 1 by omega,
          slice_eq_take_drop w (by omega) (by omega),
          show p + 1 + 1 - (p + 1) = 1 by omega, Nat.add_sub_cancel,
          List.drop_eq_getElem_cons hp]
        rfl
    have hstrict_sub : ∀ (u : List α) (a b : ℕ) (ha : a < u.length) (hb : b < u.length),
        a < b → u[a]'ha = u[b]'hb → (nonemptySubstr u).card < u.length * (u.length + 1) / 2 := by
      intro u a b ha hb hab hval
      have himg : nonemptySubstr u = (allIntervals u.length).image fun p => slice u p.1 p.2 := by
        ext s
        simp only [mem_nonemptySubstr_iff, mem_image, Prod.exists, mem_allIntervals, and_assoc]
      rw [himg, ← card_allIntervals u.length]
      have ha_mem : (a + 1, a + 1) ∈ allIntervals u.length :=
        mem_allIntervals.mpr ⟨by omega, le_rfl, by omega⟩
      have hb_mem : (b + 1, b + 1) ∈ allIntervals u.length :=
        mem_allIntervals.mpr ⟨by omega, le_rfl, by omega⟩
      have heq_sl : slice u (a + 1) (a + 1) = slice u (b + 1) (b + 1) := by
        rw [slice_eq_iff u (by omega) le_rfl (by omega) (by omega) le_rfl (by omega)]
        refine ⟨by omega, fun t ht1 _ => ?_⟩
        have ht0 : t = 0 := by omega
        subst ht0
        simpa only [Nat.add_sub_cancel, Nat.add_zero] using hval
      have hsub : ((allIntervals u.length).image fun p => slice u p.1 p.2) =
          (((allIntervals u.length).erase (b + 1, b + 1)).image fun p => slice u p.1 p.2) := by
        ext s
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨p, hp, rfl⟩
          by_cases hpb : p = (b + 1, b + 1)
          · subst hpb
            exact ⟨(a + 1, a + 1), ⟨by simp; omega, ha_mem⟩, heq_sl⟩
          · exact ⟨p, ⟨hpb, hp⟩, rfl⟩
        · rintro ⟨p, ⟨_, hp⟩, rfl⟩
          exact ⟨p, hp, rfl⟩
      rw [hsub]
      calc
        (((allIntervals u.length).erase (b + 1, b + 1)).image fun p => slice u p.1 p.2).card
          ≤ ((allIntervals u.length).erase (b + 1, b + 1)).card := Finset.card_image_le
        _ < (allIntervals u.length).card := Finset.card_erase_lt_of_mem hb_mem
    by_cases h_split : i + 1 < k ∧ k < j + 1
    · have h1 : [w[i]'hi] ∈ S₁ := (hmem_single i hi hki.symm).1 h_split.1
      have h2 : [w[i]'hi] ∈ S₂ := by rw [heq']; exact (hmem_single j hj hkj.symm).2 h_split.2
      have hpos : 0 < (S₁ ∩ S₂).card := Finset.card_pos.mpr ⟨[w[i]'hi], mem_inter.mpr ⟨h1, h2⟩⟩
      have hiu := Finset.card_union_add_card_inter S₁ S₂
      omega
    · by_cases hboth_left : j + 1 < k
      · have hlt := hstrict_sub (slice w 1 (k - 1)) i j (by rw [hlen1]; omega)
          (by rw [hlen1]; omega) hij (by
            rw [getElem_slice w le_rfl (by omega) (by omega),
              getElem_slice w le_rfl (by omega) (by omega)]
            simpa only [Nat.sub_self, Nat.zero_add] using heq')
        rw [hlen1, show k - 1 + 1 = k by omega, Nat.mul_comm (k - 1) k] at hlt
        change S₁.card < _ at hlt
        have hu := Finset.card_union_le S₁ S₂
        omega
      · have hboth_right : k < i + 1 := by omega
        have hlt := hstrict_sub (slice w (k + 1) w.length) (i - k) (j - k)
          (by rw [hlen2]; omega) (by rw [hlen2]; omega) (by omega) (by
            rw [getElem_slice w (by omega) (by omega) le_rfl,
              getElem_slice w (by omega) (by omega) le_rfl]
            convert heq' using 2 <;> omega)
        rw [hlen2] at hlt
        change S₂.card < _ at hlt
        have hu := Finset.card_union_le S₁ S₂
        omega

/-- Sharpness of the `n > 2` hypothesis in `nodup_iff_nonCrossingCount_eq` (`main.tex:1138`):
for `w = [0, 0]` (`n = 2`), `¬ w.Nodup` yet `NN(w, k) = k(k-1)/2 + (2-k)(3-k)/2` holds for all
`k ∈ {1, 2}`. -/
theorem nodup_formula_fails_at_two :
    ¬ ([0, 0] : List ℕ).Nodup ∧
    ∀ k, 1 ≤ k → k ≤ 2 →
      nonCrossingCount ([0, 0] : List ℕ) k = distinctNonCrossingFormula 2 k := by
  have hsingle : nonemptySubstr ([0] : List ℕ) = {[0]} := by
    ext s
    rw [mem_nonemptySubstr_iff, mem_singleton]
    constructor
    · rintro ⟨a, b, ha, hab, hb, rfl⟩
      have ha1 : a = 1 := by simp at hb; omega
      have hb1 : b = 1 := by simp at hb; omega
      subst ha1; subst hb1
      rw [slice_eq_take_drop _ le_rfl le_rfl]; rfl
    · rintro rfl
      exact ⟨1, 1, le_rfl, le_rfl, by simp, by rw [slice_eq_take_drop _ le_rfl le_rfl]; rfl⟩
  have h22 : slice ([0, 0] : List ℕ) 2 2 = [0] := by
    rw [slice_eq_take_drop _ (by omega) le_rfl]; rfl
  have h11 : slice ([0, 0] : List ℕ) 1 1 = [0] := by
    rw [slice_eq_take_drop _ le_rfl le_rfl]; rfl
  refine ⟨by simp, fun k hk1 hk2 => ?_⟩
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · rw [nonCrossingCount_eq_card, nonCrossingSet_eq_union ([0, 0] : List ℕ) le_rfl (by decide)]
    have h1 : nonemptySubstr (slice ([0, 0] : List ℕ) 1 0) = ∅ := by
      rw [slice_of_gt _ Nat.zero_lt_one, nonemptySubstr_nil]
    rw [Nat.sub_self, h1, show (([0, 0] : List ℕ).length) = 2 from rfl, h22, hsingle,
      empty_union, card_singleton]
    rfl
  · rw [nonCrossingCount_eq_card, nonCrossingSet_eq_union ([0, 0] : List ℕ) (k := 2) (by omega)
      (by decide)]
    have h2 : nonemptySubstr (slice ([0, 0] : List ℕ) 3 2) = ∅ := by
      rw [slice_of_gt _ (by omega), nonemptySubstr_nil]
    rw [show 2 - 1 = 1 by rfl, show (([0, 0] : List ℕ).length) = 2 from rfl, h11, hsingle, h2,
      union_empty, card_singleton]
    rfl

/-! ### Lemma `lem:ed-equality-lower`: `Ω(n^2)` equality-testing lower bound -/

private theorem list_ofFn_nodup_iff_injective {n : ℕ} {α : Type*} (w : Fin n → α) :
    (List.ofFn w).Nodup ↔ Function.Injective w := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hinj a b hab
    have h := hinj (a₁ := ⟨a.1, by rw [List.length_ofFn]; exact a.2⟩)
      (a₂ := ⟨b.1, by rw [List.length_ofFn]; exact b.2⟩)
      (by simpa [List.getElem_ofFn] using hab)
    exact Fin.ext (congrArg (Fin.val : Fin (List.ofFn w).length → ℕ) h)
  · intro hinj a b hab
    have hlen : (List.ofFn w).length = n := List.length_ofFn
    have ha : a.1 < n := by have := a.2; omega
    have hb : b.1 < n := by have := b.2; omega
    have hab' : w ⟨a.1, ha⟩ = w ⟨b.1, hb⟩ := by simpa [List.getElem_ofFn] using hab
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hinj hab'))

private theorem card_lt_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card = n.choose 2 := by
  have hbij :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card =
        ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) (fun p hp => ?_)
      (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun s hs => ?_)
    · rw [mem_filter] at hp
      rw [mem_powersetCard]
      exact ⟨subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩
    · rw [mem_filter] at hp₁ hp₂
      have hm1 : p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 := by
        have := (Finset.ext_iff.mp heq p₁.1).mp (by simp)
        simpa using this
      have hm2 : p₁.2 = p₂.1 ∨ p₁.2 = p₂.2 := by
        have := (Finset.ext_iff.mp heq p₁.2).mp (by simp)
        simpa using this
      have h1lt : p₁.1 < p₁.2 := hp₁.2
      have h2lt : p₂.1 < p₂.2 := hp₂.2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exfalso; rw [h1, h2] at h1lt; exact lt_irrefl _ h1lt
      · exact Prod.ext h1 h2
      · exfalso; rw [h1, h2] at h1lt; exact lt_asymm h1lt h2lt
      · exfalso; rw [h1, h2] at h1lt; exact lt_irrefl _ h1lt
    · rw [mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Lemma `lem:ed-equality-lower`** (`main.tex:1145-1155`): any deterministic equality-testing
algorithm deciding element distinctness on `Fin n → Fin n` performs at least `n.choose 2` equality
queries on the all-distinct input `id : Fin n → Fin n`. -/
theorem elementDistinctness_eqQuery_lower_bound (n : ℕ)
    (prog : FreeM (EqQuery n) Bool)
    (hcorrect : ∀ w : Fin n → Fin n, prog.eval (eqOracle w) = decide (Function.Injective w)) :
    n.choose 2 ≤ prog.countQueries (eqOracle (id : Fin n → Fin n)) := by
  by_contra hlt
  push Not at hlt
  set qs := eqQueriedPairs (eqOracle (id : Fin n → Fin n)) prog
  have hqlen : qs.length < n.choose 2 := by
    rwa [length_eqQueriedPairs]
  let covered : Finset (Fin n × Fin n) :=
    qs.toFinset.image fun p => if p.1 < p.2 then p else (p.2, p.1)
  have hcov_card : covered.card < ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.1 < p.2).card := by
    rw [card_lt_pairs]
    calc
      covered.card ≤ qs.toFinset.card := Finset.card_image_le
      _ ≤ qs.length := List.toFinset_card_le qs
      _ < n.choose 2 := hqlen
  obtain ⟨⟨i, j⟩, hij_mem, hij_notcov⟩ := Finset.exists_mem_notMem_of_card_lt_card hcov_card
  rw [mem_filter] at hij_mem
  have hij : i < j := hij_mem.2
  have hnot_ij : (i, j) ∉ qs := by
    intro hmem
    apply hij_notcov
    refine mem_image.mpr ⟨(i, j), List.mem_toFinset.mpr hmem, ?_⟩
    simp only [hij, ↓reduceIte]
  have hnot_ji : (j, i) ∉ qs := by
    intro hmem
    apply hij_notcov
    refine mem_image.mpr ⟨(j, i), List.mem_toFinset.mpr hmem, ?_⟩
    simp only [not_lt_of_gt hij, ↓reduceIte]
  let w' : Fin n → Fin n := fun k => if k = j then i else k
  have hagree : ∀ a b, (a, b) ∈ qs →
      eqOracle (id : Fin n → Fin n) (.eq a b) = eqOracle w' (.eq a b) := by
    intro a b hab
    rw [eqOracle_eq, eqOracle_eq]
    dsimp only [id_eq, w']
    have hne_ij : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => hnot_ij (ha ▸ hb ▸ hab)
    have hne_ji : ¬ (a = j ∧ b = i) := fun ⟨ha, hb⟩ => hnot_ji (ha ▸ hb ▸ hab)
    by_cases haj : a = j <;> by_cases hbj : b = j
    · subst haj; subst hbj; simp
    · have hbi : b ≠ i := fun h => hne_ji ⟨haj, h⟩
      simp only [haj, hbj, ↓reduceIte]
      exact decide_eq_decide.mpr ⟨fun h => (hbj h.symm).elim, fun h => (hbi h.symm).elim⟩
    · have hai : a ≠ i := fun h => hne_ij ⟨h, hbj⟩
      simp only [haj, hbj, hai, ↓reduceIte, decide_false]
    · simp only [haj, hbj, ↓reduceIte]
  have heval_eq : prog.eval (eqOracle w') = prog.eval (eqOracle (id : Fin n → Fin n)) :=
    eval_eq_of_eqOracle_agree _ _ prog hagree
  have htrue : prog.eval (eqOracle (id : Fin n → Fin n)) = true := by
    rw [hcorrect id]
    exact decide_eq_true Function.injective_id
  have hnotinj : ¬ Function.Injective w' := by
    intro hinj
    have hwi : w' i = w' j := by simp [w']
    exact (ne_of_lt hij) (hinj hwi)
  have hfalse : prog.eval (eqOracle w') = false := by
    rw [hcorrect w']
    exact decide_eq_false hnotinj
  rw [htrue, hfalse] at heval_eq
  cases heval_eq

/-- **`Ω(n^2)` equality-testing lower bound for `NN`** (`main.tex:1157-1159`):
for `3 ≤ n`, any deterministic equality-testing algorithm computing `[NN(w, 1), ..., NN(w, n)]`
for all `w : Fin n → Fin n` performs at least `n.choose 2` equality queries on `id`. -/
theorem nonCrossing_eqQuery_lower_bound {n : ℕ} (hn : 3 ≤ n)
    (alg : FreeM (EqQuery n) (List ℕ))
    (hcorrect : ∀ w : Fin n → Fin n,
      alg.eval (eqOracle w) = (List.range n).map fun i => nonCrossingCount (List.ofFn w) (i + 1)) :
    n.choose 2 ≤ alg.countQueries (eqOracle (id : Fin n → Fin n)) := by
  let prog : FreeM (EqQuery n) Bool :=
    alg >>= fun vals =>
      pure (decide (vals = (List.range n).map fun i => distinctNonCrossingFormula n (i + 1)))
  have hprog_correct : ∀ w : Fin n → Fin n,
      prog.eval (eqOracle w) = decide (Function.Injective w) := by
    intro w
    dsimp only [prog]
    rw [FreeM.eval_bind, FreeM.eval_pure, hcorrect w]
    have hiff :
        ((List.range n).map fun i => nonCrossingCount (List.ofFn w) (i + 1)) =
          ((List.range n).map fun i => distinctNonCrossingFormula n (i + 1)) ↔
          Function.Injective w := by
      rw [← list_ofFn_nodup_iff_injective,
        nodup_iff_nonCrossingCount_eq (by rw [List.length_ofFn]; omega), List.length_ofFn]
      constructor
      · intro heq k hk1 hkn
        have hg := congrArg (fun l => l[k - 1]?) heq
        simp only [List.getElem?_map, List.getElem?_range (by omega : k - 1 < n),
          Option.map_some, Option.some.injEq, show k - 1 + 1 = k by omega] at hg
        exact hg
      · intro hall
        refine List.ext_getElem (by simp) fun i h1 _ => ?_
        simp only [List.length_map, List.length_range] at h1
        simp only [List.getElem_map, List.getElem_range]
        exact hall (i + 1) (by omega) (by omega)
    exact decide_eq_decide.mpr hiff
  have hlb := elementDistinctness_eqQuery_lower_bound n prog hprog_correct
  dsimp only [prog] at hlb
  rwa [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero] at hlb

/-! ### Comparison-model `Ω(n log n)` lower bound for element distinctness and `NN` -/

/-- Wrap a `CmpQuery` program to return its Boolean query-answer transcript while performing the
exact same queries. -/
private def withCmpTranscript {n : ℕ} {γ : Type} :
    FreeM (CmpQuery n) γ → FreeM (CmpQuery n) (List Bool)
  | .pure _ => .pure []
  | .liftBind (.le i j) cont =>
    FreeM.lift (CmpQuery.le i j) >>= fun b =>
      withCmpTranscript (cont b) >>= fun rest => pure (b :: rest)

private theorem withCmpTranscript_countQueries {n : ℕ} {γ : Type}
    (oracle : {ι : Type} → CmpQuery n ι → ι) : ∀ (p : FreeM (CmpQuery n) γ),
    (withCmpTranscript p).countQueries oracle = p.countQueries oracle
  | .pure _ => rfl
  | .liftBind (.le i j) cont => by
    unfold withCmpTranscript
    simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.eval_lift,
      FreeM.countQueries_pure, Nat.add_zero, withCmpTranscript_countQueries]
    rfl

private theorem cmpOracle_agree_of_transcript_eq {n : ℕ} {γ : Type}
    (w₁ w₂ : Fin n → ℕ) : ∀ (p : FreeM (CmpQuery n) γ),
    (withCmpTranscript p).eval (cmpOracle w₁) =
      (withCmpTranscript p).eval (cmpOracle w₂) →
    ∀ a b, (a, b) ∈ cmpQueriedPairs (cmpOracle w₁) p →
      cmpOracle w₁ (.le a b) = cmpOracle w₂ (.le a b)
  | .pure _, _, a, b, hab => by
    change (a, b) ∈ cmpQueriedPairs (cmpOracle w₁) (pure _) at hab
    rw [cmpQueriedPairs_pure] at hab
    cases hab
  | .liftBind (.le i j) cont, htr, a, b, hab => by
    unfold withCmpTranscript at htr
    simp only [FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure] at htr
    have hhead : cmpOracle w₁ (.le i j) = cmpOracle w₂ (.le i j) :=
      (List.cons.inj htr).1
    have htail := (List.cons.inj htr).2
    rw [hhead] at htail
    rw [cmpQueriedPairs_liftBind] at hab
    rcases List.mem_cons.mp hab with hpair | htail_mem
    · have ha : a = i := (Prod.mk.inj hpair).1
      have hb : b = j := (Prod.mk.inj hpair).2
      subst ha; subst hb
      exact hhead
    · rw [hhead] at htail_mem
      exact cmpOracle_agree_of_transcript_eq w₁ w₂ (cont _) htail a b htail_mem

private theorem exists_adjacent_inversion {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)} (hne : σ₁ ≠ σ₂) :
    ∃ (r : ℕ) (hr : r + 1 < n),
      σ₂ (σ₁.symm ⟨r + 1, hr⟩) < σ₂ (σ₁.symm ⟨r, by omega⟩) := by
  by_contra hall
  push Not at hall
  let τ : Equiv.Perm (Fin n) := σ₁.symm.trans σ₂
  have hmono : ∀ a b : Fin n, a < b → τ a < τ b := by
    have hstep : ∀ (r : ℕ) (hr : r + 1 < n), τ ⟨r, by omega⟩ < τ ⟨r + 1, hr⟩ := by
      intro r hr
      have hle := hall r hr
      have hne_val : τ ⟨r, by omega⟩ ≠ τ ⟨r + 1, hr⟩ := by
        intro heq
        have := τ.injective heq
        simp only [Fin.mk.injEq] at this
        omega
      exact lt_of_le_of_ne hle hne_val
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d + 1 := ⟨b.1 - a.1 - 1, by omega⟩
    induction d generalizing b with
    | zero =>
      have hbeq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hbeq]
      exact hstep a.1 (by have := b.2; omega)
    | succ d ih =>
      have hmid_lt : a.1 + d + 1 < n := by have := b.2; omega
      have h1 : τ a < τ ⟨a.1 + d + 1, hmid_lt⟩ :=
        ih ⟨a.1 + d + 1, hmid_lt⟩ (Fin.mk_lt_mk.mpr (by omega)) rfl
      have h2 : τ ⟨a.1 + d + 1, hmid_lt⟩ < τ b := by
        have hbeq : b = ⟨a.1 + d + 1 + 1, by have := b.2; omega⟩ := Fin.ext (by omega)
        rw [hbeq]
        exact hstep (a.1 + d + 1) (by have := b.2; omega)
      exact lt_trans h1 h2
  have hge : ∀ k : ℕ, (hk : k < n) → k ≤ (τ ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hmono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp)
      change (τ ⟨k, by omega⟩).1 < (τ ⟨k + 1, hk⟩).1 at h2
      omega
  have hle : ∀ k : ℕ, (hk : k < n) → (τ ⟨k, hk⟩).1 ≤ k := by
    intro k hk
    by_contra hgt
    have hgt' : k < (τ ⟨k, hk⟩).1 := Nat.lt_of_not_le hgt
    have hstep_up : ∀ d, (hkd : k + d < n) → k + d + 1 ≤ (τ ⟨k + d, hkd⟩).1 := by
      intro d
      induction d with
      | zero => intro _; simpa using hgt'
      | succ d ihd =>
        intro hkd
        have h1 := ihd (by omega)
        have h2 := hmono ⟨k + d, by omega⟩ ⟨k + d + 1, hkd⟩ (by simp)
        change (τ ⟨k + d, by omega⟩).1 < (τ ⟨k + d + 1, hkd⟩).1 at h2
        have hfin : (⟨k + d + 1, hkd⟩ : Fin n) = ⟨k + (d + 1), hkd⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin] at h2
        omega
    have hlast := hstep_up (n - 1 - k) (by omega)
    have hlt_n := (τ ⟨k + (n - 1 - k), by omega⟩).2
    omega
  have hτ_id : τ = Equiv.refl (Fin n) := by
    ext i
    exact le_antisymm (hle i.1 i.2) (hge i.1 i.2)
  apply hne
  apply Equiv.ext
  intro i
  have h := congrArg (fun f : Equiv.Perm (Fin n) => f (σ₁ i)) hτ_id
  simpa [τ] using h.symm

/-- **Comparison-model `Ω(n log n)` lower bound for element distinctness** (`main.tex:1131`):
every deterministic comparison-based algorithm deciding element distinctness on `Fin n → ℕ`
performs at least `Nat.clog 2 n.factorial` comparisons on some permutation input. -/
theorem elementDistinctness_cmpQuery_lower_bound (n : ℕ)
    (prog : FreeM (CmpQuery n) Bool)
    (hcorrect : ∀ w : Fin n → ℕ, prog.eval (cmpOracle w) = decide (Function.Injective w)) :
    ∃ σ : Equiv.Perm (Fin n),
      Nat.clog 2 n.factorial ≤ prog.countQueries (cmpOracle fun i => (σ i).1) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  let e : Fin n.factorial ≃ Equiv.Perm (Fin n) :=
    (Fintype.equivFinOfCardEq hcard_perm).symm
  let oracles : Fin n.factorial → ({ι : Type} → CmpQuery n ι → ι) :=
    fun idx => cmpOracle (fun i => ((e idx) i).1)
  have hcard_op : ∀ {ρ : Type}, CmpQuery n ρ → Cardinal.mk ρ ≤ (2 : ℕ) := by
    intro ρ op
    cases op
    simp
  have hinj : Function.Injective (fun idx => (withCmpTranscript prog).eval (oracles idx)) := by
    intro idx₁ idx₂ htr
    by_contra hne_idx
    have hne_perm : e idx₁ ≠ e idx₂ := fun h => hne_idx (e.injective h)
    set σ₁ := e idx₁
    set σ₂ := e idx₂
    obtain ⟨r, hr, hinv⟩ := exists_adjacent_inversion hne_perm
    set i := σ₁.symm ⟨r, by omega⟩
    set j := σ₁.symm ⟨r + 1, hr⟩
    have hi_val : (σ₁ i).1 = r := by simp [i]
    have hj_val : (σ₁ j).1 = r + 1 := by simp [j]
    have hij_ne : i ≠ j := by
      intro h; have := congrArg (fun k => (σ₁ k).1) h; omega
    have hagree := cmpOracle_agree_of_transcript_eq (fun k => (σ₁ k).1) (fun k => (σ₂ k).1)
      prog htr
    have hnot_ij : (i, j) ∉ cmpQueriedPairs (cmpOracle fun k => (σ₁ k).1) prog := by
      intro hmem
      have h := hagree i j hmem
      rw [cmpOracle_le, cmpOracle_le, hi_val, hj_val] at h
      have h1 : decide (r ≤ r + 1) = true := decide_eq_true (by omega)
      have h2 : decide ((σ₂ i).1 ≤ (σ₂ j).1) = false := by
        apply decide_eq_false
        have : (σ₂ j).1 < (σ₂ i).1 := hinv
        omega
      rw [h1, h2] at h
      cases h
    have hnot_ji : (j, i) ∉ cmpQueriedPairs (cmpOracle fun k => (σ₁ k).1) prog := by
      intro hmem
      have h := hagree j i hmem
      rw [cmpOracle_le, cmpOracle_le, hi_val, hj_val] at h
      have h1 : decide (r + 1 ≤ r) = false := decide_eq_false (by omega)
      have h2 : decide ((σ₂ j).1 ≤ (σ₂ i).1) = true := decide_eq_true (le_of_lt hinv)
      rw [h1, h2] at h
      cases h
    let w' : Fin n → ℕ := fun k => if k = j then r else (σ₁ k).1
    have hagree' : ∀ a b, (a, b) ∈ cmpQueriedPairs (cmpOracle fun k => (σ₁ k).1) prog →
        cmpOracle (fun k => (σ₁ k).1) (.le a b) = cmpOracle w' (.le a b) := by
      intro a b hab
      rw [cmpOracle_le, cmpOracle_le]
      dsimp only [w']
      have hne_ij' : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => hnot_ij (ha ▸ hb ▸ hab)
      have hne_ji' : ¬ (a = j ∧ b = i) := fun ⟨ha, hb⟩ => hnot_ji (ha ▸ hb ▸ hab)
      by_cases haj : a = j <;> by_cases hbj : b = j
      · subst haj; subst hbj; simp
      · have hbi : b ≠ i := fun h => hne_ji' ⟨haj, h⟩
        have hb_ne_r : (σ₁ b).1 ≠ r := fun h => hbi (σ₁.injective (Fin.ext (by omega)))
        have hb_ne_r1 : (σ₁ b).1 ≠ r + 1 := fun h => hbj (σ₁.injective (Fin.ext (by omega)))
        simp only [haj, hbj, ↓reduceIte, hj_val]
        exact decide_eq_decide.mpr ⟨by omega, by omega⟩
      · have hai : a ≠ i := fun h => hne_ij' ⟨h, hbj⟩
        have ha_ne_r : (σ₁ a).1 ≠ r := fun h => hai (σ₁.injective (Fin.ext (by omega)))
        have ha_ne_r1 : (σ₁ a).1 ≠ r + 1 := fun h => haj (σ₁.injective (Fin.ext (by omega)))
        simp only [haj, hbj, ↓reduceIte, hj_val]
        exact decide_eq_decide.mpr ⟨by omega, by omega⟩
      · simp only [haj, hbj, ↓reduceIte]
    have heval_eq : prog.eval (cmpOracle w') = prog.eval (cmpOracle fun k => (σ₁ k).1) :=
      eval_eq_of_cmpOracle_agree _ _ prog hagree'
    have htrue : prog.eval (cmpOracle fun k => (σ₁ k).1) = true := by
      rw [hcorrect]
      exact decide_eq_true fun a b h => σ₁.injective (Fin.ext h)
    have hnotinj : ¬ Function.Injective w' := by
      intro hinj'
      have hwi : w' i = w' j := by simp [w', hij_ne, hi_val]
      exact hij_ne (hinj' hwi)
    have hfalse : prog.eval (cmpOracle w') = false := by
      rw [hcorrect w']
      exact decide_eq_false hnotinj
    rw [htrue, hfalse] at heval_eq
    cases heval_eq
  obtain ⟨idx, hq⟩ := FreeM.exists_countQueries_ge_clog 2 hcard_op (withCmpTranscript prog)
    oracles (Nat.factorial_pos n) hinj
  rw [withCmpTranscript_countQueries] at hq
  exact ⟨e idx, hq⟩

/-- **Comparison-model `Ω(n log n)` lower bound for `NN`** (`main.tex:1131-1141`):
for `3 ≤ n`, every deterministic comparison-based algorithm computing `[NN(w, 1), ..., NN(w, n)]`
for all `w : Fin n → ℕ` performs at least `Nat.clog 2 n.factorial` comparisons on some permutation
input. -/
theorem nonCrossing_cmpQuery_lower_bound {n : ℕ} (hn : 3 ≤ n)
    (alg : FreeM (CmpQuery n) (List ℕ))
    (hcorrect : ∀ w : Fin n → ℕ,
      alg.eval (cmpOracle w) = (List.range n).map fun i => nonCrossingCount (List.ofFn w) (i + 1)) :
    ∃ σ : Equiv.Perm (Fin n),
      Nat.clog 2 n.factorial ≤ alg.countQueries (cmpOracle fun i => (σ i).1) := by
  let prog : FreeM (CmpQuery n) Bool :=
    alg >>= fun vals =>
      pure (decide (vals = (List.range n).map fun i => distinctNonCrossingFormula n (i + 1)))
  have hprog_correct : ∀ w : Fin n → ℕ,
      prog.eval (cmpOracle w) = decide (Function.Injective w) := by
    intro w
    dsimp only [prog]
    rw [FreeM.eval_bind, FreeM.eval_pure, hcorrect w]
    have hiff :
        ((List.range n).map fun i => nonCrossingCount (List.ofFn w) (i + 1)) =
          ((List.range n).map fun i => distinctNonCrossingFormula n (i + 1)) ↔
          Function.Injective w := by
      rw [← list_ofFn_nodup_iff_injective,
        nodup_iff_nonCrossingCount_eq (by rw [List.length_ofFn]; omega), List.length_ofFn]
      constructor
      · intro heq k hk1 hkn
        have hg := congrArg (fun l => l[k - 1]?) heq
        simp only [List.getElem?_map, List.getElem?_range (by omega : k - 1 < n),
          Option.map_some, Option.some.injEq, show k - 1 + 1 = k by omega] at hg
        exact hg
      · intro hall
        refine List.ext_getElem (by simp) fun i h1 _ => ?_
        simp only [List.length_map, List.length_range] at h1
        simp only [List.getElem_map, List.getElem_range]
        exact hall (i + 1) (by omega) (by omega)
    exact decide_eq_decide.mpr hiff
  obtain ⟨σ, hq⟩ := elementDistinctness_cmpQuery_lower_bound n prog hprog_correct
  dsimp only [prog] at hq
  rw [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero] at hq
  exact ⟨σ, hq⟩

end Papers.arxiv_2506_22728
