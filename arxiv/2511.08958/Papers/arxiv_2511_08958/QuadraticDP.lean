module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Tanzeem Rahat, Md. Manzurul Hasan,
   Sadia Sharmin, "The Longest Common Bitonic Subsequence: Match-Sensitive Algorithms and
   Conditional Hardness", arXiv:2511.08958, https://arxiv.org/abs/2511.08958. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08958.QuadraticDPLiteral
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 2.1–2.5: Repaired Quadratic-Time LCBS Algorithms and Tight Bounds

This module formalizes the repaired Section 2 (`sec:lcbs`, `main.tex:420-632`) algorithms of
`arXiv:2511.08958` (counterexamples to the literal guard bug in Algorithm 1/2 and literal table
size bound live in `Papers.arxiv_2511_08958.QuadraticDPLiteral`):

* Repaired Algorithm 1 (`lcisLengths`), Algorithm 3 (`reconstruct`, `main.tex:547-561`), and
  Algorithm 2 (`lcbsQuadratic`), instrumented in `TimeM Resource`.
* Complete correctness proofs for the repaired Lemma (`main.tex:566-568`) and Theorem
  (`main.tex:574-576`), tight `Θ(nm)` time and worst-case `Θ(nm)` space bounds for Proposition
  `prop:lcbstight` (`main.tex:597-604`, with constant-sequence lower-bound witness), and the
  Corollary (`main.tex:629-631`).
-/

public section

namespace Papers.arxiv_2511_08958

open Cslib.Algorithms.Lean
open scoped List

/-! ### Repaired Algorithms 1–3 (`LCISLengths`, `Reconstruct`, `LCBS`) -/

section RepairedAlgo

variable {α : Type*} [LinearOrder α]

/-- Single-column state update of repaired Algorithm 1 (`main.tex:454-466`). -/
private def lcisColStepState (A B : List α) (i : Fin A.length) (j : Fin B.length)
    (best : ℕ) (bestJ : Option (Fin B.length)) (st : LCISState A B) : LCISState A B :=
  if A[i] = B[j] then
    let parent' :=
      match bestJ with
      | some bj =>
        match st.dpI bj with
        | some pi => ((i, j), (pi, bj)) :: st.parent
        | none => st.parent
      | none => st.parent
    let inc' := ((i, j), best + 1) :: st.inc
    if best + 1 > st.dp j then
      { dp := Function.update st.dp j (best + 1)
        dpI := Function.update st.dpI j (some i)
        inc := inc'
        parent := parent' }
    else
      { st with inc := inc', parent := parent' }
  else st

/-- Inner loop of repaired Algorithm 1 (`main.tex:454-466`), recording `inc[(i, j)] ← best + 1`
and `parent[(i, j)]` on every match `A[i] = B[j]`, while guarding `dp[j]`/`dp_i[j]` updates by
`best + 1 > dp[j]`. Instrumented in `TimeM Resource`. -/
private def lcisColLoop (A B : List α) (i : Fin A.length) :
    (k : ℕ) → k ≤ B.length → ℕ → Option (Fin B.length) → LCISState A B →
      TimeM Resource (LCISState A B)
  | 0, _, _, _, st => pure st
  | k + 1, hk, best, bestJ, st => do
    let j : Fin B.length := ⟨B.length - (k + 1), by omega⟩
    let st1 := lcisColStepState A B i j best bestJ st
    let best' : ℕ := if B[j] < A[i] then if st1.dp j > best then st1.dp j else best else best
    let bestJ' : Option (Fin B.length) :=
      if B[j] < A[i] then if st1.dp j > best then some j else bestJ else bestJ
    tickRes 1 st1.space
    lcisColLoop A B i k (by omega) best' bestJ' st1

/-- Outer loop of repaired Algorithm 1 (`main.tex:452-468`). -/
private def lcisRowLoop (A B : List α) :
    (r : ℕ) → r ≤ A.length → LCISState A B → TimeM Resource (LCISState A B)
  | 0, _, st => pure st
  | r + 1, hr, st => do
    let i : Fin A.length := ⟨A.length - (r + 1), by omega⟩
    let st' ← lcisColLoop A B i B.length le_rfl 0 none st
    lcisRowLoop A B r (by omega) st'

/-- Repaired Algorithm 1 (`LCISLengths`, `main.tex:437-470`), instrumented in `TimeM Resource`. -/
def lcisLengths (A B : List α) : TimeM Resource (LCISState A B) := do
  recordSpace (LCISState.init A B).space
  lcisRowLoop A B A.length le_rfl (LCISState.init A B)

/-- Row invariant maintained after processing rows `0 .. r - 1` of `A` in `lcisLengths`. -/
private structure LCISInv (A B : List α) (r : ℕ) (st : LCISState A B) : Prop where
  dp_eq : ∀ j : Fin B.length, st.dp j = incLenCol A B r j
  dpI_spec : ∀ j : Fin B.length, 0 < st.dp j →
    ∃ (pi : Fin A.length), st.dpI j = some pi ∧ pi.val < r ∧
      ∃ h : A[pi] = B[j], incLenEndingAt A B ⟨pi, j, h⟩ = st.dp j
  inc_lookup : ∀ (i : Fin A.length) (j : Fin B.length),
    st.inc.lookup (i, j) =
      if h : i.val < r ∧ A[i] = B[j] then some (incLenEndingAt A B ⟨i, j, h.2⟩) else none
  parent_spec : ∀ (i : Fin A.length) (j : Fin B.length),
    (∀ h : i.val < r ∧ A[i] = B[j],
      (st.parent.lookup (i, j) = none ∧ incLenEndingAt A B ⟨i, j, h.2⟩ = 1) ∨
      (∃ (pi : Fin A.length) (pj : Fin B.length),
        st.parent.lookup (i, j) = some (pi, pj) ∧
        ∃ h' : A[pi] = B[pj],
          incEdge ⟨pi, pj, h'⟩ ⟨i, j, h.2⟩ ∧
          incLenEndingAt A B ⟨pi, pj, h'⟩ + 1 = incLenEndingAt A B ⟨i, j, h.2⟩)) ∧
    (¬(i.val < r ∧ A[i] = B[j]) → st.parent.lookup (i, j) = none)
  inc_len : st.inc.length = (Finset.univ.filter (fun v : MatchPos A B ↦ v.i.val < r)).card
  parent_len : st.parent.length ≤ st.inc.length
  inc_mem : ∀ p val, (p, val) ∈ st.inc →
    ∃ h : A[p.1] = B[p.2], val = incLenEndingAt A B ⟨p.1, p.2, h⟩

/-- Column invariant inside row `i` after processing columns `0 .. c - 1`. -/
private structure LCISColInv (A B : List α) (i : Fin A.length) (c : ℕ)
    (best : ℕ) (bestJ : Option (Fin B.length)) (st : LCISState A B) : Prop where
  dp_lt : ∀ j : Fin B.length, j.val < c → st.dp j = incLenCol A B (i.val + 1) j
  dp_ge : ∀ j : Fin B.length, c ≤ j.val → st.dp j = incLenCol A B i.val j
  dpI_spec : ∀ j : Fin B.length, 0 < st.dp j →
    ∃ (pi : Fin A.length), st.dpI j = some pi ∧
      (j.val < c → pi.val < i.val + 1) ∧ (c ≤ j.val → pi.val < i.val) ∧
      (B[j] < A[i] → pi.val < i.val) ∧
      ∃ h : A[pi] = B[j], incLenEndingAt A B ⟨pi, j, h⟩ = st.dp j
  best_eq : best =
    (Finset.univ.filter (fun k : Fin B.length ↦ k.val < c ∧ B[k] < A[i])).sup
      (incLenCol A B i.val)
  bestJ_spec :
    (best = 0 ∧ bestJ = none) ∨
    (0 < best ∧ ∃ bj : Fin B.length, bestJ = some bj ∧ bj.val < c ∧
      B[bj] < A[i] ∧ st.dp bj = best)
  inc_lookup : ∀ (i' : Fin A.length) (j : Fin B.length),
    st.inc.lookup (i', j) =
      if h : (i'.val < i.val ∨ (i' = i ∧ j.val < c)) ∧ A[i'] = B[j] then
        some (incLenEndingAt A B ⟨i', j, h.2⟩)
      else none
  parent_spec : ∀ (i' : Fin A.length) (j : Fin B.length),
    (∀ h : (i'.val < i.val ∨ (i' = i ∧ j.val < c)) ∧ A[i'] = B[j],
      (st.parent.lookup (i', j) = none ∧ incLenEndingAt A B ⟨i', j, h.2⟩ = 1) ∨
      (∃ (pi : Fin A.length) (pj : Fin B.length),
        st.parent.lookup (i', j) = some (pi, pj) ∧
        ∃ h' : A[pi] = B[pj],
          incEdge ⟨pi, pj, h'⟩ ⟨i', j, h.2⟩ ∧
          incLenEndingAt A B ⟨pi, pj, h'⟩ + 1 = incLenEndingAt A B ⟨i', j, h.2⟩)) ∧
    (¬((i'.val < i.val ∨ (i' = i ∧ j.val < c)) ∧ A[i'] = B[j]) →
      st.parent.lookup (i', j) = none)
  inc_len : st.inc.length =
    (Finset.univ.filter (fun v : MatchPos A B ↦ v.i.val < i.val ∨ (v.i = i ∧ v.j.val < c))).card
  parent_len : st.parent.length ≤ st.inc.length
  inc_mem : ∀ p val, (p, val) ∈ st.inc →
    ∃ h : A[p.1] = B[p.2], val = incLenEndingAt A B ⟨p.1, p.2, h⟩

private theorem lcisColLoop_step_inv (A B : List α) (i : Fin A.length) :
    ∀ (k : ℕ) (hk : k ≤ B.length) (best : ℕ) (bestJ : Option (Fin B.length))
      (st : LCISState A B),
      LCISColInv A B i (B.length - k) best bestJ st →
      LCISInv A B (i.val + 1) (lcisColLoop A B i k hk best bestJ st).ret := by
  intro k
  induction k with
  | zero =>
    intro hk best bestJ st hinv
    simp only [lcisColLoop, Nat.sub_zero, TimeM.ret_pure] at hinv ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, hinv.parent_len, hinv.inc_mem⟩
    · intro j; exact hinv.dp_lt j j.isLt
    · intro j hpos
      obtain ⟨pi, hpi, hlt, _, _, heq, hlen⟩ := hinv.dpI_spec j hpos
      exact ⟨pi, hpi, hlt j.isLt, heq, hlen⟩
    · intro i' j
      rw [hinv.inc_lookup i' j]
      have hiff : (i'.val < i.val ∨ i' = i ∧ j.val < B.length) ↔ i'.val < i.val + 1 := by
        constructor
        · rintro (h | ⟨rfl, _⟩) <;> omega
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨Fin.ext heq, j.isLt⟩
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd ⟨hiff.mp h1.1, h1.2⟩ h2
      · exact absurd ⟨hiff.mpr h3.1, h3.2⟩ h1
      · rfl
    · intro i' j
      have hiff : (i'.val < i.val ∨ i' = i ∧ j.val < B.length) ↔ i'.val < i.val + 1 := by
        constructor
        · rintro (h | ⟨rfl, _⟩) <;> omega
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨Fin.ext heq, j.isLt⟩
      exact ⟨fun h ↦ (hinv.parent_spec i' j).1 ⟨hiff.mpr h.1, h.2⟩,
        fun h ↦ (hinv.parent_spec i' j).2 (fun hc ↦ h ⟨hiff.mp hc.1, hc.2⟩)⟩
    · rw [hinv.inc_len]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | ⟨rfl, _⟩) <;> omega
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨Fin.ext heq, v.j.isLt⟩
  | succ k ih =>
    intro hk best bestJ st hinv
    simp only [lcisColLoop, TimeM.ret_bind]
    set j : Fin B.length := ⟨B.length - (k + 1), by omega⟩
    set c := j.val
    have hc_eq : c = B.length - (k + 1) := rfl
    have hc_succ : B.length - k = c + 1 := by omega
    set st1 := lcisColStepState A B i j best bestJ st
    set best' : ℕ := if B[j] < A[i] then if st1.dp j > best then st1.dp j else best else best
    set bestJ' : Option (Fin B.length) :=
      if B[j] < A[i] then if st1.dp j > best then some j else bestJ else bestJ
    apply ih (by omega) best' bestJ' st1
    rw [hc_succ]
    have hmatch_val : ∀ h : A[i] = B[j], best + 1 = incLenEndingAt A B ⟨i, j, h⟩ := by
      intro h
      rw [incLenEndingAt_eq_succ_sup_incLenCol A B ⟨i, j, h⟩, hinv.best_eq, Nat.add_comm]
      congr 1
    have hst1_dp_ne : ∀ col : Fin B.length, col ≠ j → st1.dp col = st.dp col := by
      intro col hne
      simp only [st1, lcisColStepState]
      split_ifs <;> simp [Function.update_of_ne hne]
    have hst1_dp_j : st1.dp j = incLenCol A B (i.val + 1) j := by
      rw [incLenCol_succ A B i j]
      simp only [st1, lcisColStepState]
      split_ifs with heq hgt
      · simp only [Function.update_self, hmatch_val heq]
        have hstj : st.dp j = incLenCol A B i.val j := hinv.dp_ge j (le_refl c)
        rw [hstj, hmatch_val heq] at hgt
        exact (max_eq_right (le_of_lt hgt)).symm
      · have hstj : st.dp j = incLenCol A B i.val j := hinv.dp_ge j (le_refl c)
        rw [hstj] at hgt ⊢
        rw [hmatch_val heq] at hgt
        exact (max_eq_left (Nat.le_of_not_lt hgt)).symm
      · exact hinv.dp_ge j (le_refl c)
    have hst1_dpI_ne : ∀ col : Fin B.length, col ≠ j → st1.dpI col = st.dpI col := by
      intro col hne
      simp only [st1, lcisColStepState]
      split_ifs <;> simp [Function.update_of_ne hne]
    have hst1_dp_lt_val : B[j] < A[i] → st1.dp j = incLenCol A B i.val j := by
      intro hlt
      have hne : A[i] ≠ B[j] := ne_of_gt hlt
      simp only [st1, lcisColStepState, hne, ↓reduceIte]
      exact hinv.dp_ge j (le_refl c)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- dp_lt
      intro col hcol
      rcases Nat.lt_succ_iff_lt_or_eq.mp hcol with hlt | heq
      · have hne : col ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
        rw [hst1_dp_ne col hne]
        exact hinv.dp_lt col hlt
      · have hcj : col = j := Fin.ext heq
        subst hcj
        exact hst1_dp_j
    · -- dp_ge
      intro col hcol
      have hne : col ≠ j := fun h ↦ by subst h; omega
      rw [hst1_dp_ne col hne]
      exact hinv.dp_ge col (by omega)
    · -- dpI_spec
      intro col hpos
      by_cases hcj : col = j
      · subst hcj
        simp only [st1, lcisColStepState] at hpos ⊢
        split_ifs at hpos ⊢ with heq hgt
        · refine ⟨i, by simp [Function.update_self], fun _ ↦ Nat.lt_succ_self _,
            fun h ↦ by omega, fun hlt ↦ absurd heq (ne_of_gt hlt), heq, ?_⟩
          simp only [Function.update_self, hmatch_val heq]
        · obtain ⟨pi, hpi, _, hge, _, hpi_eq, hpi_len⟩ := hinv.dpI_spec j hpos
          exact ⟨pi, hpi, fun _ ↦ Nat.lt_succ_of_lt (hge (le_refl c)),
            fun h ↦ by omega, fun _ ↦ hge (le_refl c), hpi_eq, hpi_len⟩
        · obtain ⟨pi, hpi, _, hge, _, hpi_eq, hpi_len⟩ := hinv.dpI_spec j hpos
          exact ⟨pi, hpi, fun _ ↦ Nat.lt_succ_of_lt (hge (le_refl c)),
            fun h ↦ by omega, fun _ ↦ hge (le_refl c), hpi_eq, hpi_len⟩
      · rw [hst1_dp_ne col hcj] at hpos ⊢
        rw [hst1_dpI_ne col hcj]
        obtain ⟨pi, hpi, hlt, hge, hblt, hpi_eq, hpi_len⟩ := hinv.dpI_spec col hpos
        have hcol_ne : col.val ≠ c := fun h ↦ hcj (Fin.ext h)
        exact ⟨pi, hpi, fun hc1 ↦ hlt (by omega), fun hc1 ↦ hge (by omega), hblt, hpi_eq, hpi_len⟩
    · -- best_eq
      have hsplit : Finset.univ.filter (fun col : Fin B.length ↦ col.val < c + 1 ∧ B[col] < A[i]) =
          (if B[j] < A[i] then {j} else ∅) ∪
            Finset.univ.filter (fun col : Fin B.length ↦ col.val < c ∧ B[col] < A[i]) := by
        ext col
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        split_ifs with hlt
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨hc1, hbc⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc1 with h | h
            · exact Or.inr ⟨h, hbc⟩
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | ⟨h, hbc⟩)
            · exact ⟨Nat.lt_succ_self _, hlt⟩
            · exact ⟨Nat.lt_succ_of_lt h, hbc⟩
        · simp only [Finset.notMem_empty, false_or]
          constructor
          · rintro ⟨hc1, hbc⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc1 with h | h
            · exact ⟨h, hbc⟩
            · exact absurd (by simpa [j, h] using hbc) hlt
          · rintro ⟨h, hbc⟩
            exact ⟨Nat.lt_succ_of_lt h, hbc⟩
      rw [hsplit, Finset.sup_union, ← hinv.best_eq]
      simp only [best']
      by_cases hblt : B[j] < A[i]
      · simp only [hblt, ↓reduceIte, Finset.sup_singleton, hst1_dp_lt_val hblt]
        split_ifs with hgt
        · exact (max_eq_left (le_of_lt hgt)).symm
        · exact (max_eq_right (Nat.le_of_not_lt hgt)).symm
      · simp only [hblt, ↓reduceIte, Finset.sup_empty, bot_sup_eq]
    · -- bestJ_spec
      simp only [best', bestJ']
      by_cases hblt : B[j] < A[i]
      · simp only [hblt, ↓reduceIte]
        split_ifs with hgt
        · right
          exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hgt, j, rfl, Nat.lt_succ_self _, hblt, rfl⟩
        · rcases hinv.bestJ_spec with ⟨h0, hnone⟩ | ⟨hpos, bj, hbj, hbj_lt, hbj_val, hbj_dp⟩
          · exact Or.inl ⟨h0, hnone⟩
          · right
            have hne : bj ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hbj_lt
            exact ⟨hpos, bj, hbj, Nat.lt_succ_of_lt hbj_lt, hbj_val,
              (hst1_dp_ne bj hne).trans hbj_dp⟩
      · simp only [hblt, ↓reduceIte]
        rcases hinv.bestJ_spec with ⟨h0, hnone⟩ | ⟨hpos, bj, hbj, hbj_lt, hbj_val, hbj_dp⟩
        · exact Or.inl ⟨h0, hnone⟩
        · right
          have hne : bj ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hbj_lt
          exact ⟨hpos, bj, hbj, Nat.lt_succ_of_lt hbj_lt, hbj_val,
            (hst1_dp_ne bj hne).trans hbj_dp⟩
    · -- inc_lookup
      intro i' col
      by_cases hkey : (i', col) = (i, j)
      · have hi' : i' = i := (Prod.mk.inj hkey).1
        have hj' : col = j := (Prod.mk.inj hkey).2
        rw [hi', hj']
        by_cases heq : A[i] = B[j]
        · have hinc_eq : st1.inc = ((i, j), best + 1) :: st.inc := by
            simp only [st1, lcisColStepState, heq, ↓reduceIte]
            split_ifs <;> rfl
          rw [hinc_eq, List.lookup_cons_self, hmatch_val heq]
          split_ifs with hcnd
          · rfl
          · exact absurd ⟨Or.inr ⟨rfl, Nat.lt_succ_self _⟩, heq⟩ hcnd
        · have hinc_eq : st1.inc = st.inc := by
            simp only [st1, lcisColStepState, heq, ↓reduceIte]
          rw [hinc_eq, hinv.inc_lookup i j]
          split_ifs with h1 h2 h3
          · exact absurd h1.2 heq
          · exact absurd h1.2 heq
          · exact absurd h3.2 heq
          · rfl
      · have hlookup : st1.inc.lookup (i', col) = st.inc.lookup (i', col) := by
          simp only [st1, lcisColStepState]
          split_ifs <;> simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hkey]
        rw [hlookup, hinv.inc_lookup i' col]
        have hiff : (i'.val < i.val ∨ i' = i ∧ col.val < c) ↔
            (i'.val < i.val ∨ i' = i ∧ col.val < c + 1) := by
          constructor
          · rintro (h | ⟨rfl, h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt h⟩
          · rintro (h | ⟨rfl, h⟩)
            · exact Or.inl h
            · rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heqc
              · exact Or.inr ⟨rfl, hlt⟩
              · exfalso
                have heqp : (i', col) = (i', j) := Prod.ext rfl (Fin.ext heqc)
                exact hkey heqp
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd ⟨hiff.mp h1.1, h1.2⟩ h2
        · exact absurd ⟨hiff.mpr h3.1, h3.2⟩ h1
        · rfl
    · -- parent_spec
      intro i' col
      by_cases hkey : (i', col) = (i, j)
      · have hi' : i' = i := (Prod.mk.inj hkey).1
        have hj' : col = j := (Prod.mk.inj hkey).2
        rw [hi', hj']
        constructor
        · intro h
          have heq : A[i] = B[j] := h.2
          have hst_none : st.parent.lookup (i, j) = none :=
            (hinv.parent_spec i j).2 (by rintro ⟨hlt | ⟨_, hlt⟩, _⟩ <;> omega)
          rcases hinv.bestJ_spec with ⟨hbest0, hnone⟩ | ⟨hpos, bj, hbj, hbj_lt, hbj_val, hbj_dp⟩
          · left
            have hp_eq : st1.parent = st.parent := by
              simp only [st1, lcisColStepState, heq, ↓reduceIte, hnone]
              split_ifs <;> rfl
            refine ⟨hp_eq ▸ hst_none, ?_⟩
            have := hmatch_val heq
            omega
          · right
            have hdp_pos : 0 < st.dp bj := hbj_dp ▸ hpos
            obtain ⟨pi, hpi, _, _, hpi_lt, hpi_eq, hpi_len⟩ := hinv.dpI_spec bj hdp_pos
            have hpi_lt_i : pi.val < i.val := hpi_lt hbj_val
            have hp_eq : st1.parent = ((i, j), (pi, bj)) :: st.parent := by
              simp only [st1, lcisColStepState, heq, ↓reduceIte, hbj, hpi]
              split_ifs <;> rfl
            refine ⟨pi, bj, by rw [hp_eq, List.lookup_cons_self], hpi_eq, ?_, ?_⟩
            · exact incEdge_iff.mpr ⟨hpi_lt_i, hbj_lt,
                by rw [MatchPos.val_eq_B, MatchPos.val_eq_B]; exact heq ▸ hbj_val⟩
            · have := hmatch_val heq
              omega
        · intro hnot
          have hne : A[i] ≠ B[j] := fun heq ↦ hnot ⟨Or.inr ⟨rfl, Nat.lt_succ_self _⟩, heq⟩
          have hp_eq : st1.parent = st.parent := by
            simp only [st1, lcisColStepState, hne, ↓reduceIte]
          rw [hp_eq]
          exact (hinv.parent_spec i j).2 (fun hc ↦ hne hc.2)
      · have hplookup : st1.parent.lookup (i', col) = st.parent.lookup (i', col) := by
          simp only [st1, lcisColStepState]
          split_ifs
          · cases bestJ with
            | none => rfl
            | some bj =>
              cases hdp : st.dpI bj <;> simp [hdp, List.lookup_cons, beq_eq_false_iff_ne.mpr hkey]
          · cases bestJ with
            | none => rfl
            | some bj =>
              cases hdp : st.dpI bj <;> simp [hdp, List.lookup_cons, beq_eq_false_iff_ne.mpr hkey]
          · rfl
        have hiff : (i'.val < i.val ∨ i' = i ∧ col.val < c) ↔
            (i'.val < i.val ∨ i' = i ∧ col.val < c + 1) := by
          constructor
          · rintro (h | ⟨rfl, h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt h⟩
          · rintro (h | ⟨rfl, h⟩)
            · exact Or.inl h
            · rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heqc
              · exact Or.inr ⟨rfl, hlt⟩
              · exfalso
                have heqp : (i', col) = (i', j) := Prod.ext rfl (Fin.ext heqc)
                exact hkey heqp
        rw [hplookup]
        exact ⟨fun h ↦ (hinv.parent_spec i' col).1 ⟨hiff.mpr h.1, h.2⟩,
          fun h ↦ (hinv.parent_spec i' col).2 (fun hc ↦ h ⟨hiff.mp hc.1, hc.2⟩)⟩
    · -- inc_len
      set S_old := Finset.univ.filter
        (fun v : MatchPos A B ↦ v.i.val < i.val ∨ (v.i = i ∧ v.j.val < c))
      set S_new := Finset.univ.filter
        (fun v : MatchPos A B ↦ v.i.val < i.val ∨ (v.i = i ∧ v.j.val < c + 1))
      by_cases heq : A[i] = B[j]
      · let v : MatchPos A B := ⟨i, j, heq⟩
        have hv_not : v ∉ S_old := by simp [S_old, v, c]
        have hS_eq : S_new = insert v S_old := by
          ext w
          simp only [S_new, S_old, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · rintro (h | ⟨hwi, hwj⟩)
            · exact Or.inr (Or.inl h)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hwj with hlt | heqc
              · exact Or.inr (Or.inr ⟨hwi, hlt⟩)
              · exact Or.inl (MatchPos.ext hwi (Fin.ext heqc))
          · rintro (rfl | h | ⟨hwi, hwj⟩)
            · exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
            · exact Or.inl h
            · exact Or.inr ⟨hwi, Nat.lt_succ_of_lt hwj⟩
        have hlen1 : st1.inc.length = st.inc.length + 1 := by
          simp only [st1, lcisColStepState, heq, ↓reduceIte]
          split_ifs <;> simp
        rw [hlen1, hinv.inc_len, hS_eq, Finset.card_insert_of_notMem hv_not]
      · have hS_eq : S_new = S_old := by
          ext w
          simp only [S_new, S_old, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (h | ⟨hwi, hwj⟩)
            · exact Or.inl h
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hwj with hlt | heqc
              · exact Or.inr ⟨hwi, hlt⟩
              · exfalso
                have hwj' : w.j = j := Fin.ext heqc
                exact heq (by simpa [hwi, hwj'] using w.eq)
          · rintro (h | ⟨hwi, hwj⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hwi, Nat.lt_succ_of_lt hwj⟩
        have hlen1 : st1.inc.length = st.inc.length := by
          simp only [st1, lcisColStepState, heq, ↓reduceIte]
        rw [hlen1, hinv.inc_len, hS_eq]
    · -- parent_len
      have hp := hinv.parent_len
      simp only [st1, lcisColStepState]
      split_ifs
      · cases bestJ with
        | none => simp; omega
        | some bj => cases hdp : st.dpI bj <;> simp [hdp] <;> omega
      · cases bestJ with
        | none => simp; omega
        | some bj => cases hdp : st.dpI bj <;> simp [hdp] <;> omega
      · exact hp
    · -- inc_mem
      intro p val hmem
      simp only [st1, lcisColStepState] at hmem
      split_ifs at hmem with heq hgt
      · rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
          exact ⟨heq, hmatch_val heq⟩
        · exact hinv.inc_mem p val htail
      · rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
          exact ⟨heq, hmatch_val heq⟩
        · exact hinv.inc_mem p val htail
      · exact hinv.inc_mem p val hmem

private theorem lcisRowLoop_inv (A B : List α) :
    ∀ (r : ℕ) (hr : r ≤ A.length) (st : LCISState A B),
      LCISInv A B (A.length - r) st →
      LCISInv A B A.length (lcisRowLoop A B r hr st).ret := by
  intro r
  induction r with
  | zero =>
    intro _ st hinv
    simpa [lcisRowLoop] using hinv
  | succ r ih =>
    intro hr st hinv
    simp only [lcisRowLoop, TimeM.ret_bind]
    set i : Fin A.length := ⟨A.length - (r + 1), by omega⟩
    have hi_val : i.val = A.length - (r + 1) := rfl
    have hi_succ : A.length - r = i.val + 1 := by omega
    have hcol0 : LCISColInv A B i (B.length - B.length) 0 none st := by
      rw [Nat.sub_self]
      refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _),
        fun j _ ↦ hinv.dp_eq j,
        fun j hpos ↦ ?_,
        by simp, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, hinv.parent_len, hinv.inc_mem⟩
      · obtain ⟨pi, hpi, hlt, heq, hlen⟩ := hinv.dpI_spec j hpos
        exact ⟨pi, hpi, fun h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ hlt, fun _ ↦ hlt, heq, hlen⟩
      · intro i' j
        simpa [i] using hinv.inc_lookup i' j
      · intro i' j
        simpa [i] using hinv.parent_spec i' j
      · simpa [i] using hinv.inc_len
    have hinv' := lcisColLoop_step_inv A B i B.length le_rfl 0 none st hcol0
    rw [← hi_succ] at hinv'
    exact ih (by omega) _ hinv'

private theorem lcisInv_init (A B : List α) : LCISInv A B 0 (LCISState.init A B) := by
  refine ⟨fun j ↦ by simp,
    fun j h ↦ by simp at h,
    fun i j ↦ by simp,
    fun i j ↦ ⟨fun h ↦ absurd h.1 (Nat.not_lt_zero _), fun _ ↦ by simp⟩,
    by simp, Nat.le_refl 0, fun _ _ h ↦ by simp at h⟩

/-- **Repaired Lemma (`main.tex:566-568`)**: For every match `v = (i, j)` with `A[i] = B[j]`,
repaired Algorithm 1 (`lcisLengths`) records `inc[(i, j)] = incLenEndingAt A B v` together with a
valid optimal predecessor pointer `parent[(i, j)]` (and `none` iff `incLenEndingAt A B v = 1`). -/
theorem lcisLengths_spec (A B : List α) :
    let st := (lcisLengths A B).ret
    (∀ v : MatchPos A B, st.inc.lookup (v.i, v.j) = some (incLenEndingAt A B v)) ∧
    (∀ (i : Fin A.length) (j : Fin B.length),
      A[i] ≠ B[j] → st.inc.lookup (i, j) = none) ∧
    (∀ v : MatchPos A B,
      (st.parent.lookup (v.i, v.j) = none ∧ incLenEndingAt A B v = 1) ∨
      (∃ u : MatchPos A B,
        st.parent.lookup (v.i, v.j) = some (u.i, u.j) ∧
        incEdge u v ∧ incLenEndingAt A B u + 1 = incLenEndingAt A B v)) ∧
    (st.inc.length = Fintype.card (MatchPos A B)) ∧
    (st.parent.length ≤ st.inc.length) ∧
    (∀ p val, (p, val) ∈ st.inc →
      ∃ h : A[p.1] = B[p.2], val = incLenEndingAt A B ⟨p.1, p.2, h⟩) := by
  have hinv : LCISInv A B A.length (lcisLengths A B).ret := by
    simp only [lcisLengths, TimeM.ret_bind]
    have h0 := lcisInv_init A B
    rw [← Nat.sub_self A.length] at h0
    exact lcisRowLoop_inv A B A.length le_rfl (LCISState.init A B) h0
  refine ⟨?_, ?_, ?_, ?_, hinv.parent_len, hinv.inc_mem⟩
  · intro v
    rw [hinv.inc_lookup v.i v.j]
    have hc : v.i.val < A.length ∧ A[v.i] = B[v.j] := ⟨v.i.isLt, v.eq⟩
    simp [hc]
  · intro i j hne
    rw [hinv.inc_lookup i j]
    split_ifs with h
    · exact absurd h.2 hne
    · rfl
  · intro v
    rcases (hinv.parent_spec v.i v.j).1 ⟨v.i.isLt, v.eq⟩ with
      ⟨hnone, h1⟩ | ⟨pi, pj, hsome, hpi_eq, hedge, hlen⟩
    · exact Or.inl ⟨hnone, h1⟩
    · exact Or.inr ⟨⟨pi, pj, hpi_eq⟩, hsome, hedge, hlen⟩
  · rw [hinv.inc_len]
    have hall : Finset.univ.filter (fun v : MatchPos A B ↦ v.i.val < A.length) = Finset.univ := by
      ext v; simp
    rw [hall, Finset.card_univ]

/-! #### Time and Space Bounds of `lcisLengths` -/

private theorem lcisColLoop_time_space (A B : List α) (i : Fin A.length) :
    ∀ (k : ℕ) (hk : k ≤ B.length) (best : ℕ) (bestJ : Option (Fin B.length))
      (st : LCISState A B),
      (lcisColLoop A B i k hk best bestJ st).time.time = k ∧
      st.space ≤ max st.space (lcisColLoop A B i k hk best bestJ st).time.peakSpace ∧
      (lcisColLoop A B i k hk best bestJ st).time.peakSpace ≤
        (lcisColLoop A B i k hk best bestJ st).ret.space ∧
      st.inc.length ≤ (lcisColLoop A B i k hk best bestJ st).ret.inc.length ∧
      st.parent.length ≤ (lcisColLoop A B i k hk best bestJ st).ret.parent.length := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ st
    simp [lcisColLoop]
  | succ k ih =>
    intro hk best bestJ st
    simp only [lcisColLoop, TimeM.time_bind, TimeM.ret_bind, time_tickRes,
      Resource.add_time, Resource.add_peakSpace]
    set j : Fin B.length := ⟨B.length - (k + 1), by omega⟩
    set st1 := lcisColStepState A B i j best bestJ st
    have hst1_inc : st.inc.length ≤ st1.inc.length := by
      simp only [st1, lcisColStepState]; split_ifs <;> simp
    have hpar_le :
        st.parent.length ≤
          (match bestJ with
           | some bj => match st.dpI bj with
             | some pi => ((i, j), (pi, bj)) :: st.parent
             | none => st.parent
           | none => st.parent).length := by
      cases bestJ with
      | none => exact le_rfl
      | some bj =>
        cases hdp : st.dpI bj <;> simp [hdp]
    have hst1_par : st.parent.length ≤ st1.parent.length := by
      simp only [st1, lcisColStepState]
      split_ifs
      · exact hpar_le
      · exact hpar_le
      · exact le_rfl
    set best' : ℕ := if B[j] < A[i] then if st1.dp j > best then st1.dp j else best else best
    set bestJ' : Option (Fin B.length) :=
      if B[j] < A[i] then if st1.dp j > best then some j else bestJ else bestJ
    have hrec := ih (by omega) best' bestJ' st1
    have hst1_le_ret : st1.space ≤
        (lcisColLoop A B i k (by omega) best' bestJ' st1).ret.space :=
      LCISState.space_mono hrec.2.2.2.1 hrec.2.2.2.2
    refine ⟨by omega, le_max_left _ _, max_le hst1_le_ret hrec.2.2.1,
      le_trans hst1_inc hrec.2.2.2.1, le_trans hst1_par hrec.2.2.2.2⟩

private theorem lcisRowLoop_time_space (A B : List α) :
    ∀ (r : ℕ) (hr : r ≤ A.length) (st : LCISState A B),
      (lcisRowLoop A B r hr st).time.time = r * B.length ∧
      (lcisRowLoop A B r hr st).time.peakSpace ≤ (lcisRowLoop A B r hr st).ret.space ∧
      st.inc.length ≤ (lcisRowLoop A B r hr st).ret.inc.length ∧
      st.parent.length ≤ (lcisRowLoop A B r hr st).ret.parent.length := by
  intro r
  induction r with
  | zero =>
    intro _ st
    simp [lcisRowLoop]
  | succ r ih =>
    intro hr st
    simp only [lcisRowLoop, TimeM.time_bind, TimeM.ret_bind,
      Resource.add_time, Resource.add_peakSpace]
    have hcol := lcisColLoop_time_space A B ⟨A.length - (r + 1), by omega⟩ B.length le_rfl
      0 none st
    have hrec := ih (by omega)
      (lcisColLoop A B ⟨A.length - (r + 1), by omega⟩ B.length le_rfl 0 none st).ret
    have hsp_mono :
        (lcisColLoop A B ⟨A.length - (r + 1), by omega⟩ B.length le_rfl 0 none st).ret.space ≤
        (lcisRowLoop A B r (by omega)
          (lcisColLoop A B ⟨A.length - (r + 1), by omega⟩ B.length le_rfl 0 none st).ret
        ).ret.space :=
      LCISState.space_mono hrec.2.2.1 hrec.2.2.2
    refine ⟨by rw [hcol.1, hrec.1, Nat.succ_mul, Nat.add_comm],
      max_le (le_trans hcol.2.2.1 hsp_mono) hrec.2.1,
      le_trans hcol.2.2.2.1 hrec.2.2.1,
      le_trans hcol.2.2.2.2 hrec.2.2.2⟩

/-- Exact step count and auxiliary space bounds for repaired Algorithm 1 (`lcisLengths`). -/
theorem lcisLengths_time_space (A B : List α) :
    (lcisLengths A B).time.time = A.length * B.length ∧
    (lcisLengths A B).time.peakSpace ≤ (lcisLengths A B).ret.space ∧
    2 * B.length + Fintype.card (MatchPos A B) ≤ (lcisLengths A B).ret.space ∧
    (lcisLengths A B).ret.space ≤ 2 * B.length + 2 * Fintype.card (MatchPos A B) := by
  have hrow := lcisRowLoop_time_space A B A.length le_rfl (LCISState.init A B)
  have hspec := lcisLengths_spec A B
  simp only [lcisLengths, TimeM.time_bind, TimeM.ret_bind, time_recordSpace,
    Resource.add_time, Resource.add_peakSpace, Nat.zero_add] at hspec ⊢
  have hinit_le : (LCISState.init A B).space ≤
      (lcisRowLoop A B A.length le_rfl (LCISState.init A B)).ret.space := by
    rw [LCISState.init_space]
    exact le_trans (Nat.le_add_right _ _) (LCISState.space_ge_inc _)
  refine ⟨hrow.1, max_le hinit_le hrow.2.1, ?_, ?_⟩
  · rw [← hspec.2.2.2.1]
    exact LCISState.space_ge_inc _
  · rw [← hspec.2.2.2.1]
    exact LCISState.space_le_of_parent_le hspec.2.2.2.2.1

/-! #### Algorithm 3 (`Reconstruct`, `main.tex:547-561`) -/

/-- Bounded-fuel path reconstruction walking `parents` from `node` (`main.tex:555-560`). -/
private def reconstructPathFuel {A B : List α}
    (parents : List ((Fin A.length × Fin B.length) × (Fin A.length × Fin B.length))) :
    ℕ → Fin A.length × Fin B.length → TimeM Resource (List (Fin A.length × Fin B.length))
  | 0, node => do
    tickTime 1
    pure [node]
  | fuel + 1, node => do
    tickTime 1
    match parents.lookup node with
    | none => pure [node]
    | some prev => do
      let rest ← reconstructPathFuel parents fuel prev
      pure (node :: rest)

/-- Algorithm 3 (`Reconstruct`, `main.tex:547-561`): follows `parents` from `node`, reverses iff
`rev = true`, and maps each node `(i, j)` to `A[i]`. -/
def reconstruct {A B : List α}
    (parents : List ((Fin A.length × Fin B.length) × (Fin A.length × Fin B.length)))
    (node : Fin A.length × Fin B.length) (rev : Bool) : TimeM Resource (List α) :=
  let pathRes := reconstructPathFuel parents (A.length + 1) node
  let seq := pathRes.ret.map (fun p ↦ A[p.1])
  ⟨if rev then seq.reverse else seq, pathRes.time⟩

private theorem reconstructPathFuel_inc_spec {A B : List α}
    (parents : List ((Fin A.length × Fin B.length) × (Fin A.length × Fin B.length)))
    (hpar : ∀ v : MatchPos A B,
      (parents.lookup (v.i, v.j) = none ∧ incLenEndingAt A B v = 1) ∨
      (∃ u : MatchPos A B,
        parents.lookup (v.i, v.j) = some (u.i, u.j) ∧
        incEdge u v ∧ incLenEndingAt A B u + 1 = incLenEndingAt A B v)) :
    ∀ (fuel : ℕ) (v : MatchPos A B),
      incLenEndingAt A B v ≤ fuel + 1 →
      ∃ p : List (MatchPos A B),
        IsIncMatchPath p ∧
        p.getLast? = some v ∧
        p.length = incLenEndingAt A B v ∧
        (reconstructPathFuel parents fuel (v.i, v.j)).ret.reverse =
          p.map (fun w ↦ (w.i, w.j)) ∧
        (reconstructPathFuel parents fuel (v.i, v.j)).time.time = incLenEndingAt A B v ∧
        (reconstructPathFuel parents fuel (v.i, v.j)).time.peakSpace = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hle
    have h1 : incLenEndingAt A B v = 1 :=
      le_antisymm hle (one_le_incLenEndingAt A B v)
    refine ⟨[v], isIncMatchPath_iff.mpr (List.pairwise_singleton _ _), rfl, h1.symm, ?_, ?_, ?_⟩ <;>
      simp [reconstructPathFuel, h1]
  | succ fuel ih =>
    intro v hle
    rcases hpar v with ⟨hnone, h1⟩ | ⟨u, hsome, huv, hlen⟩
    · refine ⟨[v], isIncMatchPath_iff.mpr (List.pairwise_singleton _ _),
          rfl, h1.symm, ?_, ?_, ?_⟩ <;>
        simp [reconstructPathFuel, hnone, h1]
    · have hle_u : incLenEndingAt A B u ≤ fuel + 1 := by omega
      obtain ⟨p, hp_inc, hp_last, hp_len, hp_ret, hp_time, hp_sp⟩ := ih u hle_u
      refine ⟨p ++ [v], ?_, List.getLast?_concat, ?_, ?_, ?_, ?_⟩
      · rw [isIncMatchPath_iff, List.pairwise_append]
        refine ⟨isIncMatchPath_iff.mp hp_inc, List.pairwise_singleton _ _, fun w hw z hz ↦ ?_⟩
        rw [List.mem_singleton.mp hz]
        cases p using List.reverseRecOn with
        | nil => simp at hp_last
        | append_singleton qs q =>
          simp only [List.getLast?_concat, Option.some.injEq] at hp_last
          subst hp_last
          rcases List.mem_append.mp hw with hwq | hwlast
          · exact incEdge_trans
              ((List.pairwise_append.mp (isIncMatchPath_iff.mp hp_inc)).2.2 w hwq q
                (List.mem_singleton_self _)) huv
          · rw [List.mem_singleton.mp hwlast]; exact huv
      · rw [List.length_append, List.length_singleton, hp_len, hlen]
      · simp only [reconstructPathFuel, hsome, TimeM.ret_bind, TimeM.ret_pure,
          List.reverse_cons, List.map_append, List.map_singleton, hp_ret]
      · simp only [reconstructPathFuel, hsome, TimeM.time_bind, TimeM.time_pure, time_tickTime,
          Resource.add_time, Resource.zero_time, hp_time]
        omega
      · simp only [reconstructPathFuel, hsome, TimeM.time_bind, TimeM.time_pure, time_tickTime,
          Resource.add_peakSpace, Resource.zero_peakSpace, hp_sp]
        simp

private theorem reconstructPathFuel_dec_spec {A B : List α}
    (parents : List ((Fin A.length × Fin B.length) × (Fin A.length × Fin B.length)))
    (hpar : ∀ v : MatchPos A B,
      (parents.lookup (v.i, v.j) = none ∧ decLenStartingAt A B v = 1) ∨
      (∃ w : MatchPos A B,
        parents.lookup (v.i, v.j) = some (w.i, w.j) ∧
        decEdge v w ∧ decLenStartingAt A B w + 1 = decLenStartingAt A B v)) :
    ∀ (fuel : ℕ) (v : MatchPos A B),
      decLenStartingAt A B v ≤ fuel + 1 →
      ∃ p : List (MatchPos A B),
        IsDecMatchPath p ∧
        p.head? = some v ∧
        p.length = decLenStartingAt A B v ∧
        (reconstructPathFuel parents fuel (v.i, v.j)).ret =
          p.map (fun w ↦ (w.i, w.j)) ∧
        (reconstructPathFuel parents fuel (v.i, v.j)).time.time = decLenStartingAt A B v ∧
        (reconstructPathFuel parents fuel (v.i, v.j)).time.peakSpace = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hle
    have h1 : decLenStartingAt A B v = 1 :=
      le_antisymm hle (one_le_decLenStartingAt A B v)
    refine ⟨[v], isDecMatchPath_iff.mpr (List.pairwise_singleton _ _), rfl, h1.symm, ?_, ?_, ?_⟩ <;>
      simp [reconstructPathFuel, h1]
  | succ fuel ih =>
    intro v hle
    rcases hpar v with ⟨hnone, h1⟩ | ⟨w, hsome, hvw, hlen⟩
    · refine ⟨[v], isDecMatchPath_iff.mpr (List.pairwise_singleton _ _),
          rfl, h1.symm, ?_, ?_, ?_⟩ <;>
        simp [reconstructPathFuel, hnone, h1]
    · have hle_w : decLenStartingAt A B w ≤ fuel + 1 := by omega
      obtain ⟨p, hp_dec, hp_head, hp_len, hp_ret, hp_time, hp_sp⟩ := ih w hle_w
      refine ⟨v :: p, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · rw [isDecMatchPath_iff, List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, isDecMatchPath_iff.mp hp_dec⟩
        cases p with
        | nil => simp at hp_head
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hp_head
          subst hp_head
          rcases List.mem_cons.mp hz with rfl | hxs
          · exact hvw
          · exact decEdge_trans hvw ((List.pairwise_cons.mp (isDecMatchPath_iff.mp hp_dec)).1 z hxs)
      · rw [List.length_cons, hp_len, hlen]
      · simp only [reconstructPathFuel, hsome, TimeM.ret_bind, TimeM.ret_pure,
          List.map_cons, hp_ret]
      · simp only [reconstructPathFuel, hsome, TimeM.time_bind, TimeM.time_pure, time_tickTime,
          Resource.add_time, Resource.zero_time, hp_time]
        omega
      · simp only [reconstructPathFuel, hsome, TimeM.time_bind, TimeM.time_pure, time_tickTime,
          Resource.add_peakSpace, Resource.zero_peakSpace, hp_sp]
        simp

/-! #### Algorithm 2 (`LCBS`, `main.tex:501-545`) -/

/-- Map reversed-coordinate parent pointers back to original coordinates (`main.tex:521-528`). -/
private def mapRevParents {A B : List α}
    (pars : List ((Fin A.reverse.length × Fin B.reverse.length) ×
      (Fin A.reverse.length × Fin B.reverse.length))) :
    List ((Fin A.length × Fin B.length) × (Fin A.length × Fin B.length)) :=
  pars.map fun ⟨⟨ir, jr⟩, ⟨pir, pjr⟩⟩ ↦
    ((ir.rev.cast List.length_reverse, jr.rev.cast List.length_reverse),
     (pir.rev.cast List.length_reverse, pjr.rev.cast List.length_reverse))

omit [LinearOrder α] in
private theorem lookup_mapRevTable {A B : List α}
    (tbl : List ((Fin A.reverse.length × Fin B.reverse.length) × ℕ))
    (i : Fin A.length) (j : Fin B.length) :
    (mapRevTable tbl).lookup (i, j) =
      tbl.lookup (i.rev.cast List.length_reverse.symm, j.rev.cast List.length_reverse.symm) := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨ir, jr⟩, val⟩
    rw [mapRevTable_cons]
    simp only [List.lookup_cons]
    have hiff : ((i, j) == (ir.rev.cast List.length_reverse, jr.rev.cast List.length_reverse)) =
        ((i.rev.cast List.length_reverse.symm,
          j.rev.cast List.length_reverse.symm) == (ir, jr)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_cast, Fin.val_rev,
        List.length_reverse]
      have hir : ir.val < A.length := by simpa [List.length_reverse] using ir.isLt
      have hjr : jr.val < B.length := by simpa [List.length_reverse] using jr.isLt
      have hi : i.val < A.length := i.isLt
      have hj : j.val < B.length := j.isLt
      constructor <;> (rintro ⟨h1, h2⟩; constructor <;> omega)
    rw [hiff]
    cases ((i.rev.cast List.length_reverse.symm, j.rev.cast List.length_reverse.symm) == (ir, jr))
    · exact ih
    · rfl

omit [LinearOrder α] in
private theorem lookup_mapRevParents {A B : List α}
    (pars : List ((Fin A.reverse.length × Fin B.reverse.length) ×
      (Fin A.reverse.length × Fin B.reverse.length)))
    (i : Fin A.length) (j : Fin B.length) :
    (mapRevParents pars).lookup (i, j) =
      (pars.lookup (i.rev.cast List.length_reverse.symm, j.rev.cast List.length_reverse.symm)).map
        fun p ↦ (p.1.rev.cast List.length_reverse, p.2.rev.cast List.length_reverse) := by
  induction pars with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨ir, jr⟩, ⟨pir, pjr⟩⟩
    simp only [mapRevParents, List.map_cons, List.lookup_cons]
    have hiff : ((i, j) == (ir.rev.cast List.length_reverse, jr.rev.cast List.length_reverse)) =
        ((i.rev.cast List.length_reverse.symm,
          j.rev.cast List.length_reverse.symm) == (ir, jr)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_cast, Fin.val_rev,
        List.length_reverse]
      have hir : ir.val < A.length := by simpa [List.length_reverse] using ir.isLt
      have hjr : jr.val < B.length := by simpa [List.length_reverse] using jr.isLt
      have hi : i.val < A.length := i.isLt
      have hj : j.val < B.length := j.isLt
      constructor <;> (rintro ⟨h1, h2⟩; constructor <;> omega)
    rw [hiff]
    cases ((i.rev.cast List.length_reverse.symm, j.rev.cast List.length_reverse.symm) == (ir, jr))
    · exact ih
    · rfl

/-- Peak selection loop (`main.tex:530-537`), maximizing `inc[k] + dec[k] - 1`. -/
private def peakScanLoop {A B : List α}
    (dec : List ((Fin A.length × Fin B.length) × ℕ)) (space : ℕ) :
    List ((Fin A.length × Fin B.length) × ℕ) → ℕ → Option (Fin A.length × Fin B.length) →
      TimeM Resource (ℕ × Option (Fin A.length × Fin B.length))
  | [], best, peak => pure (best, peak)
  | (k, incVal) :: rest, best, peak => do
    tickRes 1 space
    match dec.lookup k with
    | some decVal =>
      let cand := incVal + decVal - 1
      if cand > best then peakScanLoop dec space rest cand (some k)
      else peakScanLoop dec space rest best peak
    | none => peakScanLoop dec space rest best peak

/-- Repaired Algorithm 2 (`LCBS`, `main.tex:501-545`), returning `(witnessSeq, lcbsLen)` in
`TimeM Resource`. -/
def lcbsQuadratic (A B : List α) : TimeM Resource (List α × ℕ) :=
  let fwdRes := lcisLengths A B
  let revRes := lcisLengths A.reverse B.reverse
  let dec := mapRevTable revRes.ret.inc
  let parentDec := mapRevParents revRes.ret.parent
  let combinedSpace := fwdRes.ret.space + revRes.ret.space
  let scanRes := peakScanLoop dec combinedSpace fwdRes.ret.inc 0 none
  let preTime := fwdRes.time + revRes.time + ⟨0, combinedSpace⟩ + scanRes.time
  match scanRes.ret.2 with
  | none => ⟨([], 0), preTime⟩
  | some peak =>
    let rising := reconstruct fwdRes.ret.parent peak true
    let falling := reconstruct parentDec peak false
    ⟨(rising.ret ++ falling.ret.tail, scanRes.ret.1), preTime + rising.time + falling.time⟩

omit [LinearOrder α] in
/-- Clean time-and-space bound for `peakScanLoop`. -/
private theorem peakScanLoop_time_space {A B : List α}
    (dec : List ((Fin A.length × Fin B.length) × ℕ)) (space : ℕ) :
    ∀ (xs : List ((Fin A.length × Fin B.length) × ℕ))
      (best : ℕ) (peak : Option (Fin A.length × Fin B.length)),
      (peakScanLoop dec space xs best peak).time.time = xs.length ∧
      (peakScanLoop dec space xs best peak).time.peakSpace ≤ space := by
  intro xs
  induction xs with
  | nil =>
    intro best peak
    simp [peakScanLoop]
  | cons hd tl ih =>
    rcases hd with ⟨k, incVal⟩
    intro best peak
    simp only [peakScanLoop, TimeM.time_bind, time_tickRes, Resource.add_time,
      Resource.add_peakSpace, List.length_cons]
    cases hlu : dec.lookup k with
    | none =>
      have hrec := ih best peak
      exact ⟨by rw [hrec.1]; omega, max_le le_rfl hrec.2⟩
    | some decVal =>
      dsimp only
      by_cases hgt : incVal + decVal - 1 > best
      · simp only [hgt, ↓reduceIte]
        have hrec := ih (incVal + decVal - 1) (some k)
        exact ⟨by rw [hrec.1]; omega, max_le le_rfl hrec.2⟩
      · simp only [hgt, ↓reduceIte]
        have hrec := ih best peak
        exact ⟨by rw [hrec.1]; omega, max_le le_rfl hrec.2⟩

/-- Correctness invariant for `peakScanLoop` over valid match tables `inc` and `dec`. -/
private theorem peakScanLoop_correct {A B : List α}
    (dec : List ((Fin A.length × Fin B.length) × ℕ)) (space : ℕ)
    (hdec : ∀ v : MatchPos A B, dec.lookup (v.i, v.j) = some (decLenStartingAt A B v)) :
    ∀ (xs : List ((Fin A.length × Fin B.length) × ℕ))
      (best : ℕ) (peak : Option (Fin A.length × Fin B.length)),
      (∀ k val, (k, val) ∈ xs →
        ∃ h : A[k.1] = B[k.2], val = incLenEndingAt A B ⟨k.1, k.2, h⟩) →
      (peak = none → best = 0) →
      (∀ pk, peak = some pk → ∃ h : A[pk.1] = B[pk.2],
        best = incLenEndingAt A B ⟨pk.1, pk.2, h⟩ + decLenStartingAt A B ⟨pk.1, pk.2, h⟩ - 1) →
      let res := (peakScanLoop dec space xs best peak).ret
      (∀ k val, (k, val) ∈ xs →
        ∀ h : A[k.1] = B[k.2],
          incLenEndingAt A B ⟨k.1, k.2, h⟩ + decLenStartingAt A B ⟨k.1, k.2, h⟩ - 1 ≤ res.1) ∧
      best ≤ res.1 ∧
      (res.2 = none → res.1 = 0) ∧
      (∀ pk, res.2 = some pk → ∃ h : A[pk.1] = B[pk.2],
        res.1 = incLenEndingAt A B ⟨pk.1, pk.2, h⟩ + decLenStartingAt A B ⟨pk.1, pk.2, h⟩ - 1) := by
  intro xs
  induction xs with
  | nil =>
    intro best peak _ hnone hsome
    refine ⟨fun _ _ h ↦ by simp at h, le_rfl, hnone, hsome⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, incVal⟩
    intro best peak hxs hnone hsome
    simp only [peakScanLoop, TimeM.ret_bind]
    obtain ⟨hk_eq, hk_val⟩ := hxs k incVal (List.mem_cons_self ..)
    let vk : MatchPos A B := ⟨k.1, k.2, hk_eq⟩
    have hlookup : dec.lookup k = some (decLenStartingAt A B vk) := hdec vk
    rw [hlookup]
    dsimp only
    set cand := incVal + decLenStartingAt A B vk - 1
    have hcand : cand = incLenEndingAt A B vk + decLenStartingAt A B vk - 1 := by
      dsimp only [cand, vk]
      rw [hk_val]
    have hxs_tl : ∀ k' val', (k', val') ∈ tl →
        ∃ h : A[k'.1] = B[k'.2], val' = incLenEndingAt A B ⟨k'.1, k'.2, h⟩ :=
      fun k' val' hmem ↦ hxs k' val' (List.mem_cons_of_mem _ hmem)
    by_cases hgt : cand > best
    · simp only [hgt, ↓reduceIte]
      have hrec := ih cand (some k) hxs_tl (fun h ↦ by simp at h)
        (fun pk hpk ↦ by
          have heq : pk = k := (Option.some.inj hpk).symm
          subst heq
          exact ⟨hk_eq, hcand⟩)
      refine ⟨fun k' val' hmem h' ↦ ?_, le_trans (le_of_lt hgt) hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
        exact hcand ▸ hrec.2.1
      · exact hrec.1 k' val' htail h'
    · simp only [hgt, ↓reduceIte]
      have hrec := ih best peak hxs_tl hnone hsome
      refine ⟨fun k' val' hmem h' ↦ ?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
        exact le_trans (hcand ▸ Nat.le_of_not_lt hgt) hrec.2.1
      · exact hrec.1 k' val' htail h'

private theorem mem_of_lookup_eq_some {κ ν : Type*} [BEq κ] [LawfulBEq κ]
    {l : List (κ × ν)} {k : κ} {v : ν} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.lookup_cons] at h
    by_cases hk : (k == k') = true
    · rw [hk] at h
      have hkk : k = k' := beq_iff_eq.mp hk
      have hvv : v' = v := Option.some.inj h
      subst hkk; subst hvv
      exact List.mem_cons_self ..
    · have hfalse : (k == k') = false := Bool.eq_false_iff.mpr hk
      rw [hfalse] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem incLenEndingAt_le_length_left (A B : List α) (v : MatchPos A B) :
    incLenEndingAt A B v ≤ A.length := by
  obtain ⟨p, hp_inc, _, hp_len⟩ := exists_incMatchPath_endingAt A B v
  have hle := (isBitonicMatchPath_of_inc hp_inc).map_val_isCommonBitonicSubseq.length_le_left
  simp only [List.length_map, hp_len] at hle
  exact hle

private theorem decLenStartingAt_le_length_left (A B : List α) (v : MatchPos A B) :
    decLenStartingAt A B v ≤ A.length := by
  rw [decLenStartingAt_eq_incLenEndingAt_reverse]
  simpa using incLenEndingAt_le_length_left A.reverse B.reverse v.rev

private theorem revTables_spec (A B : List α) :
    let rev := (lcisLengths A.reverse B.reverse).ret
    (∀ v : MatchPos A B,
      (mapRevTable rev.inc).lookup (v.i, v.j) = some (decLenStartingAt A B v)) ∧
    (∀ v : MatchPos A B,
      ((mapRevParents rev.parent).lookup (v.i, v.j) = none ∧ decLenStartingAt A B v = 1) ∨
      (∃ w : MatchPos A B,
        (mapRevParents rev.parent).lookup (v.i, v.j) = some (w.i, w.j) ∧
        decEdge v w ∧ decLenStartingAt A B w + 1 = decLenStartingAt A B v)) := by
  have hrev := lcisLengths_spec A.reverse B.reverse
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [lookup_mapRevTable, ← MatchPos.rev_i, ← MatchPos.rev_j,
      decLenStartingAt_eq_incLenEndingAt_reverse]
    exact hrev.1 v.rev
  · rw [lookup_mapRevParents, ← MatchPos.rev_i, ← MatchPos.rev_j,
      decLenStartingAt_eq_incLenEndingAt_reverse]
    rcases hrev.2.2.1 v.rev with ⟨hnone, h1⟩ | ⟨u, hsome, huv, hlen⟩
    · rw [hnone]
      exact Or.inl ⟨rfl, h1⟩
    · let w : MatchPos A B := (matchPosRevEquiv A B).symm u
      have hw_rev : w.rev = u := matchPosRevEquiv_symm_rev u
      have hw_coords :
          (u.i.rev.cast List.length_reverse, u.j.rev.cast List.length_reverse) = (w.i, w.j) := by
        ext <;> simp [w]
      rw [hsome]
      refine Or.inr ⟨w, by simp [hw_coords],
        (decEdge_iff_incEdge_rev v w).mpr (hw_rev.symm ▸ huv), ?_⟩
      rw [decLenStartingAt_eq_incLenEndingAt_reverse, hw_rev]
      exact hlen

/-- **Repaired Theorem (`main.tex:574-576`)**: Repaired Algorithm 2 (`lcbsQuadratic`) outputs a
valid common bitonic subsequence of `A` and `B` whose length equals `lcbsLength A B`, together with
`lcbsLength A B`. -/
theorem lcbsQuadratic_spec (A B : List α) :
    let res := (lcbsQuadratic A B).ret
    res.2 = lcbsLength A B ∧
    res.1.length = lcbsLength A B ∧
    IsCommonBitonicSubseq A B res.1 := by
  have hfwd := lcisLengths_spec A B
  have hrevTbl := revTables_spec A B
  set fwd := (lcisLengths A B).ret
  set rev := (lcisLengths A.reverse B.reverse).ret
  set dec := mapRevTable rev.inc
  set parentDec := mapRevParents rev.parent
  have hscan := peakScanLoop_correct dec (fwd.space + rev.space) hrevTbl.1 fwd.inc 0 none
    hfwd.2.2.2.2.2 (fun _ ↦ rfl) (fun _ h ↦ by simp at h)
  set scanRes := (peakScanLoop dec (fwd.space + rev.space) fwd.inc 0 none).ret
  have hbest_eq : scanRes.1 = lcbsLength A B := by
    rw [lcbsLength_eq_sup_peak]
    apply le_antisymm
    · cases hpk : scanRes.2 with
      | none =>
        rw [hscan.2.2.1 hpk]
        exact Nat.zero_le _
      | some pk =>
        obtain ⟨hpk_eq, hpk_val⟩ := hscan.2.2.2 pk hpk
        rw [hpk_val]
        exact Finset.le_sup
          (f := fun v : MatchPos A B ↦ incLenEndingAt A B v + decLenStartingAt A B v - 1)
          (Finset.mem_univ (⟨pk.1, pk.2, hpk_eq⟩ : MatchPos A B))
    · refine Finset.sup_le fun v _ ↦ ?_
      have hmem := mem_of_lookup_eq_some (hfwd.1 v)
      exact hscan.1 (v.i, v.j) (incLenEndingAt A B v) hmem v.eq
  dsimp only [lcbsQuadratic]
  cases hpk : (peakScanLoop dec (fwd.space + rev.space) fwd.inc 0 none).ret.2 with
  | none =>
    have h0 : scanRes.1 = 0 := hscan.2.2.1 hpk
    have hlcbs0 : lcbsLength A B = 0 := hbest_eq.symm.trans h0
    simp only [hlcbs0, List.length_nil]
    exact ⟨trivial, trivial, isCommonBitonicSubseq_nil A B⟩
  | some pk =>
    obtain ⟨hpk_eq, hpk_val⟩ := hscan.2.2.2 pk hpk
    let vpk : MatchPos A B := ⟨pk.1, pk.2, hpk_eq⟩
    have hinc_le : incLenEndingAt A B vpk ≤ (A.length + 1) + 1 :=
      le_trans (incLenEndingAt_le_length_left A B vpk) (by omega)
    have hdec_le : decLenStartingAt A B vpk ≤ (A.length + 1) + 1 :=
      le_trans (decLenStartingAt_le_length_left A B vpk) (by omega)
    obtain ⟨pInc, hpInc, hpInc_last, hpInc_len, hpInc_ret, _, _⟩ :=
      reconstructPathFuel_inc_spec fwd.parent hfwd.2.2.1 (A.length + 1) vpk hinc_le
    obtain ⟨pDec, hpDec, hpDec_head, hpDec_len, hpDec_ret, _, _⟩ :=
      reconstructPathFuel_dec_spec parentDec hrevTbl.2 (A.length + 1) vpk hdec_le
    simp only [reconstruct, ↓reduceIte, Bool.false_eq_true]
    have hrising : ((reconstructPathFuel fwd.parent (A.length + 1) pk).ret.map
        (fun p ↦ A[p.1])).reverse = pInc.map MatchPos.val := by
      rw [← List.map_reverse, hpInc_ret, List.map_map]
      rfl
    have hfalling : (reconstructPathFuel parentDec (A.length + 1) pk).ret.map
        (fun p ↦ A[p.1]) = pDec.map MatchPos.val := by
      rw [hpDec_ret, List.map_map]
      rfl
    rw [hrising, hfalling, hbest_eq]
    cases pInc using List.reverseRecOn with
    | nil => simp at hpInc_last
    | append_singleton pre plast =>
      simp only [List.getLast?_concat, Option.some.injEq] at hpInc_last
      cases pDec with
      | nil => simp at hpDec_head
      | cons qhead suf =>
        simp only [List.head?_cons, Option.some.injEq] at hpDec_head
        rw [hpInc_last] at hpInc
        rw [hpDec_head] at hpDec
        have hbitPath : IsBitonicMatchPath (pre ++ vpk :: suf) :=
          isBitonicMatchPath_of_split hpInc hpDec
        have hseq_eq : (pre ++ [plast]).map MatchPos.val ++ ((qhead :: suf).map MatchPos.val).tail =
            (pre ++ vpk :: suf).map MatchPos.val := by
          simp [hpInc_last, List.append_assoc]
        rw [hseq_eq]
        refine ⟨rfl, ?_, hbitPath.map_val_isCommonBitonicSubseq⟩
        have h1 : 1 ≤ incLenEndingAt A B vpk := one_le_incLenEndingAt A B vpk
        have h2 : 1 ≤ decLenStartingAt A B vpk := one_le_decLenStartingAt A B vpk
        simp only [List.length_map, List.length_append, List.length_cons,
          List.length_nil] at hpInc_len hpDec_len ⊢
        rw [← hbest_eq, hpk_val]
        dsimp only [vpk] at hpInc_len hpDec_len h1 h2
        omega

/-- **Repaired Proposition `prop:lcbstight` (`main.tex:597-604`) — Upper bounds and universal time
lower bound**: for all inputs `A, B`, repaired Algorithm 2 (`lcbsQuadratic`) executes at least
`2 * n * m` steps, at most `3 * n * m + 2 * n` steps, and uses at most `4 * n * m + 4 * m`
auxiliary words. For `n ≥ m ≥ 1`, both time and space are `O(nm)`. -/
theorem lcbsQuadratic_time_space (A B : List α) :
    2 * (A.length * B.length) ≤ (lcbsQuadratic A B).time.time ∧
    (lcbsQuadratic A B).time.time ≤ 3 * (A.length * B.length) + 2 * A.length ∧
    (lcbsQuadratic A B).time.peakSpace ≤ 4 * (A.length * B.length) + 4 * B.length := by
  have hfwd_ts := lcisLengths_time_space A B
  have hrev_ts := lcisLengths_time_space A.reverse B.reverse
  have hfwd_sp := lcisLengths_spec A B
  have hrevTbl := revTables_spec A B
  set fwd := (lcisLengths A B).ret
  set revSt := (lcisLengths A.reverse B.reverse).ret
  set dec := mapRevTable revSt.inc
  set parentDec := mapRevParents revSt.parent
  have hcard_le : Fintype.card (MatchPos A B) ≤ A.length * B.length := by
    have hinj : Function.Injective (fun v : MatchPos A B ↦ (v.i, v.j)) := by
      intro u v h
      rcases Prod.mk.inj h with ⟨hi, hj⟩
      exact MatchPos.ext hi hj
    have hle := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_prod, Fintype.card_fin] using hle
  have hcard_rev : Fintype.card (MatchPos A.reverse B.reverse) = Fintype.card (MatchPos A B) :=
    (Fintype.card_congr (matchPosRevEquiv A B)).symm
  have hscan_ts := peakScanLoop_time_space dec (fwd.space + revSt.space) fwd.inc 0 none
  have hscan_corr := peakScanLoop_correct dec (fwd.space + revSt.space) hrevTbl.1 fwd.inc 0 none
    hfwd_sp.2.2.2.2.2 (fun _ ↦ rfl) (fun _ h ↦ by simp at h)
  have hcomb_le : fwd.space + revSt.space ≤ 4 * (A.length * B.length) + 4 * B.length := by
    have h1 := hfwd_ts.2.2.2
    have h2 := hrev_ts.2.2.2
    simp only [List.length_reverse, hcard_rev] at h2
    omega
  have h1 := hfwd_ts.1
  have h2 := hrev_ts.1
  simp only [List.length_reverse] at h2
  have h3 := hscan_ts.1
  have h4 := hfwd_sp.2.2.2.1
  have hs1 := hfwd_ts.2.1
  have hs2 := hrev_ts.2.1
  have hs3 := hscan_ts.2
  dsimp only [lcbsQuadratic]
  cases hpk : (peakScanLoop dec (fwd.space + revSt.space) fwd.inc 0 none).ret.2 with
  | none =>
    simp only [Resource.add_time, Resource.add_peakSpace]
    dsimp only [fwd, revSt, dec] at h3 h4 hs1 hs2 hs3 hcomb_le
    refine ⟨by omega, by omega, ?_⟩
    exact max_le (max_le (max_le (le_trans hs1 (by omega)) (le_trans hs2 (by omega))) hcomb_le)
      (le_trans hs3 hcomb_le)
  | some pk =>
    rcases pk with ⟨pki, pkj⟩
    obtain ⟨hpk_eq, _⟩ := hscan_corr.2.2.2 (pki, pkj) hpk
    let vpk : MatchPos A B := ⟨pki, pkj, hpk_eq⟩
    have hinc_le : incLenEndingAt A B vpk ≤ A.length := incLenEndingAt_le_length_left A B vpk
    have hdec_le : decLenStartingAt A B vpk ≤ A.length := decLenStartingAt_le_length_left A B vpk
    obtain ⟨_, _, _, _, _, htInc, hsInc⟩ :=
      reconstructPathFuel_inc_spec fwd.parent hfwd_sp.2.2.1 (A.length + 1) vpk (by omega)
    obtain ⟨_, _, _, _, _, htDec, hsDec⟩ :=
      reconstructPathFuel_dec_spec parentDec hrevTbl.2 (A.length + 1) vpk (by omega)
    simp only [reconstruct, Resource.add_time, Resource.add_peakSpace]
    dsimp only [fwd, revSt, dec, parentDec, vpk] at h3 h4 hs1 hs2 hs3 hcomb_le
    dsimp only [fwd, revSt, dec, parentDec, vpk] at htInc hsInc htDec hsDec hinc_le hdec_le
    refine ⟨by omega, by omega, ?_⟩
    exact max_le (max_le (max_le (max_le (max_le (le_trans hs1 (by omega))
      (le_trans hs2 (by omega))) hcomb_le) (le_trans hs3 hcomb_le))
      (hsInc ▸ Nat.zero_le _)) (hsDec ▸ Nat.zero_le _)

/-- **Repaired Proposition `prop:lcbstight` (`main.tex:597-604`) — Worst-case `Ω(nm)` space lower
bound**: for all `n, m`, on constant sequences `List.replicate n 0` and `List.replicate m 0`,
every pair `(i, j)` matches and is stored in both `inc` and `dec`, forcing
`(lcbsQuadratic A B).time.peakSpace ≥ 2 * n * m`. -/
theorem lcbsQuadratic_worstCase_space (n m : ℕ) :
    2 * (n * m) ≤
      (lcbsQuadratic (List.replicate n (0 : ℕ)) (List.replicate m 0)).time.peakSpace := by
  let A := List.replicate n (0 : ℕ)
  let B := List.replicate m (0 : ℕ)
  have hcard : Fintype.card (MatchPos A B) = n * m := by
    let e : MatchPos A B ≃ Fin n × Fin m :=
      { toFun := fun v ↦ (v.i.cast (List.length_replicate), v.j.cast (List.length_replicate))
        invFun := fun p ↦ ⟨p.1.cast (List.length_replicate).symm,
          p.2.cast (List.length_replicate).symm, by simp [A, B]⟩
        left_inv := fun v ↦ by ext <;> simp
        right_inv := fun p ↦ by ext <;> simp }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard_rev : Fintype.card (MatchPos A.reverse B.reverse) = n * m := by
    rw [(Fintype.card_congr (matchPosRevEquiv A B)).symm, hcard]
  have hfwd_ts := lcisLengths_time_space A B
  have hrev_ts := lcisLengths_time_space A.reverse B.reverse
  have hcomb_ge : 2 * (n * m) ≤
      (lcisLengths A B).ret.space + (lcisLengths A.reverse B.reverse).ret.space := by
    have h1 := hfwd_ts.2.2.1
    have h2 := hrev_ts.2.2.1
    rw [hcard] at h1
    rw [hcard_rev] at h2
    omega
  dsimp only [lcbsQuadratic]
  cases (peakScanLoop (mapRevTable (lcisLengths A.reverse B.reverse).ret.inc)
      ((lcisLengths A B).ret.space + (lcisLengths A.reverse B.reverse).ret.space)
      (lcisLengths A B).ret.inc 0 none).ret.2 with
  | none =>
    simp only [Resource.add_peakSpace]
    exact le_trans hcomb_ge (le_trans (le_max_right _ _) (le_max_left _ _))
  | some pk =>
    simp only [Resource.add_peakSpace]
    exact le_trans hcomb_ge
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _))))

/-- **Corollary (`main.tex:629-631`)**: An LCBS of any two sequences `A` and `B` of lengths
`n ≥ m ≥ 1` can be computed in `Θ(nm)` time (`2nm ≤ T ≤ 5nm`) and `Θ(nm)` worst-case auxiliary
space (`≤ 8nm`, with `≥ 2nm` achieved on constant sequences). -/
theorem lcbs_quadratic_corollary (A B : List α) (hnm : B.length ≤ A.length) (hm : 1 ≤ B.length) :
    let res := lcbsQuadratic A B
    res.ret.2 = lcbsLength A B ∧
    res.ret.1.length = lcbsLength A B ∧
    IsCommonBitonicSubseq A B res.ret.1 ∧
    2 * (A.length * B.length) ≤ res.time.time ∧
    res.time.time ≤ 5 * (A.length * B.length) ∧
    res.time.peakSpace ≤ 8 * (A.length * B.length) := by
  have hspec := lcbsQuadratic_spec A B
  have hts := lcbsQuadratic_time_space A B
  have hA_le : A.length ≤ A.length * B.length := Nat.le_mul_of_pos_right A.length hm
  have hB_le : B.length ≤ A.length * B.length := le_trans hnm hA_le
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, hts.1, by omega, by omega⟩

/-- Verification of `lcbsQuadratic` on the paper's running example (`main.tex:294-318`). -/
theorem lcbsQuadratic_example :
    (lcbsQuadratic exampleA exampleB).ret.2 = 4 ∧
      IsCommonBitonicSubseq exampleA exampleB (lcbsQuadratic exampleA exampleB).ret.1 := by
  have h := lcbsQuadratic_spec exampleA exampleB
  rw [lcbsLength_example] at h
  exact ⟨h.1, h.2.2⟩

end RepairedAlgo

end Papers.arxiv_2511_08958
