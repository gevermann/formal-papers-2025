module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2505_02373.PiecewiseLinear

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Davenport–Schinzel Sequences and Bounded-Degree Rational Functions

This file defines Davenport–Schinzel sequences of order `s` on `n` symbols, the extremal function
$\lambda_s(n)$ (`davenportSchinzel s n`), bounded-degree rational functions $\Pi_{i, j}$
(`RatFuncDeg i j`, `main.tex:789-791`), and Real-RAM $O(d)$ polynomial root-finding and monotone
threshold primitives (`main.tex:268`).

## Main definitions

- `Papers.arxiv_2505_02373.AlternatingSubseq`, `IsDavenportSchinzelSeq`: `(n, s)`-Davenport–
  Schinzel sequences with no adjacent duplicates and no alternating subsequence of length `s + 2`.
- `Papers.arxiv_2505_02373.davenportSchinzel`: $\lambda_s(n)$, maximum length of an
  `(n, s)`-Davenport–Schinzel sequence.
- `Papers.arxiv_2505_02373.RatFuncDeg`: $\Pi_{i, j}$ — rational functions $C(h) / D(h)$ with
  $\deg(C) \le i$ and $\deg(D) \le j$.
- `Papers.arxiv_2505_02373.polyRootsOnM`, `polyThresholdM`: Real-RAM $O(d)$ sorted real root
  extractor and monotone-sign threshold solver on `(lo, hi)`.

## Main results

- `Papers.arxiv_2505_02373.isDavenportSchinzelSeq_length_le_lambda`,
  `le_davenportSchinzel`, `davenportSchinzel_superadd`: core structural bounds on $\lambda_s(n)$.
- `Papers.arxiv_2505_02373.RatFuncDeg.diffPoly_natDegree_le`: any two functions in $\Pi_{i, j}$
  have difference polynomial of degree $\le i + j$ (so at most $2i - 1$ intersections for
  $\Pi_{i, i-1}$).
- `Papers.arxiv_2505_02373.polyThresholdM_spec`: exactness of `polyThresholdM` in $O(d)$ ticks.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Polynomial

/-! ### Davenport–Schinzel sequences and $\lambda_s(n)$ -/

/-- A list `w` contains an alternating subsequence `(a, b, a, b, ...)` of length `k` (with `a ≠ b`).
-/
def AlternatingSubseq {α : Type*} (a b : α) (k : ℕ) (w : List α) : Prop :=
  a ≠ b ∧ ∃ idx : Fin k → Fin w.length, StrictMono idx ∧
    ∀ t : Fin k, w[(idx t).val] = if t.val % 2 = 0 then a else b

/-- An `(n, s)`-Davenport–Schinzel sequence over `Fin n`: no two adjacent symbols are equal and no
alternating subsequence of length `s + 2` occurs. -/
def IsDavenportSchinzelSeq (n s : ℕ) (w : List (Fin n)) : Prop :=
  (∀ i (hi : i + 1 < w.length), w[i] ≠ w[i + 1]) ∧
  ∀ a b : Fin n, ¬ AlternatingSubseq a b (s + 2) w

/-- Constructor characterization of `IsDavenportSchinzelSeq` across module boundaries. -/
theorem isDavenportSchinzelSeq_of {n s : ℕ} {w : List (Fin n)}
    (hadj : ∀ i (hi : i + 1 < w.length), w[i] ≠ w[i + 1])
    (halt : ∀ a b : Fin n, a ≠ b →
      ∀ idx : Fin (s + 2) → Fin w.length, StrictMono idx →
        ¬ (∀ t : Fin (s + 2), w[(idx t).val] = if t.val % 2 = 0 then a else b)) :
    IsDavenportSchinzelSeq n s w :=
  ⟨hadj, fun a b ⟨hab, idx, hmono, heq⟩ => halt a b hab idx hmono heq⟩

/-- Elementary upper bound: every `(n, s)`-Davenport–Schinzel sequence has length at most
`n * n * (s + 1) + 1`, proving finiteness of the set of lengths. -/
theorem isDavenportSchinzelSeq_length_le {n s : ℕ} {w : List (Fin n)}
    (hw : IsDavenportSchinzelSeq n s w) : w.length ≤ n * n * (s + 1) + 1 := by
  by_cases hlen : w.length ≤ 1
  · omega
  have hpos : 0 < w.length - 1 := by omega
  let S : Finset ℕ := Finset.range (w.length - 1)
  have hcardS : S.card = w.length - 1 := Finset.card_range _
  let pairOf : ℕ → Fin n × Fin n := fun i =>
    if hi : i + 1 < w.length then (w[i], w[i + 1]) else (w[0], w[0])
  have hfiber : ∀ p : Fin n × Fin n, (S.filter (fun i => pairOf i = p)).card ≤ s + 1 := by
    intro ⟨a, b⟩
    by_contra hgt
    have hge : s + 2 ≤ (S.filter (fun i => pairOf i = (a, b))).card := by omega
    set F := S.filter (fun i => pairOf i = (a, b))
    let xs := F.sort (· ≤ ·)
    have hxs_len : xs.length = F.card := Finset.length_sort (· ≤ ·)
    have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ F := fun x => Finset.mem_sort (· ≤ ·)
    have hxs_pw : xs.Pairwise (· < ·) := by
      have hnd := Finset.sort_nodup F (· ≤ ·)
      have hle := Finset.pairwise_sort F (· ≤ ·)
      exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
        have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
        have h2 := List.pairwise_iff_getElem.mp hnd i j hi hj hij
        exact lt_of_le_of_ne h1 h2)
    have hxs_get_mem : ∀ (t : ℕ) (ht : t < xs.length), xs[t] + 1 < w.length ∧
        w[xs[t]]'(by have := (Finset.mem_range.mp (Finset.mem_filter.mp
          ((hxs_mem _).mp (List.getElem_mem ht))).1); omega) = a ∧
        w[xs[t] + 1]'(by have := (Finset.mem_range.mp (Finset.mem_filter.mp
          ((hxs_mem _).mp (List.getElem_mem ht))).1); omega) = b := by
      intro t ht
      have hm := (hxs_mem _).mp (List.getElem_mem ht)
      obtain ⟨hrng, heq⟩ := Finset.mem_filter.mp hm
      have hlt : xs[t] + 1 < w.length := by have := Finset.mem_range.mp hrng; omega
      simp only [pairOf, hlt, ↓reduceDIte, Prod.mk.injEq] at heq
      exact ⟨hlt, heq.1, heq.2⟩
    have hne_ab : a ≠ b := by
      have h0 : 0 < xs.length := by omega
      obtain ⟨hlt0, ha0, hb0⟩ := hxs_get_mem 0 h0
      have hne0 := hw.1 xs[0] hlt0
      rw [ha0, hb0] at hne0
      exact hne0
    have hgap : ∀ (t : ℕ) (ht : t + 1 < xs.length), xs[t] + 1 < xs[t + 1] := by
      intro t ht
      have hlt : xs[t] < xs[t + 1] :=
        List.pairwise_iff_getElem.mp hxs_pw t (t + 1) (by omega) ht (Nat.lt_succ_self t)
      have hne1 : xs[t] + 1 ≠ xs[t + 1] := by
        intro heq
        obtain ⟨_, _, hb⟩ := hxs_get_mem t (by omega)
        obtain ⟨_, ha, _⟩ := hxs_get_mem (t + 1) ht
        have : w[xs[t] + 1]'(by obtain ⟨h, _, _⟩ := hxs_get_mem t (by omega); exact h) =
            w[xs[t + 1]]'(by obtain ⟨h, _, _⟩ := hxs_get_mem (t + 1) ht; omega) := by
          congr 1
        rw [hb, ha] at this
        exact hne_ab this.symm
      omega
    let idx : Fin (s + 2) → Fin w.length := fun t =>
      ⟨xs[t.val / 2]'(by omega) + t.val % 2, by
        have hlt := (hxs_get_mem (t.val / 2) (by omega)).1
        omega⟩
    have hmono : StrictMono idx := by
      intro t₁ t₂ ht
      change xs[t₁.val / 2]'(by omega) + t₁.val % 2 < xs[t₂.val / 2]'(by omega) + t₂.val % 2
      have hdiv : t₁.val / 2 ≤ t₂.val / 2 := Nat.div_le_div_right ht.le
      rcases hdiv.eq_or_lt with heq | hlt
      · have hmod : t₁.val % 2 < t₂.val % 2 := by omega
        have hx : xs[t₁.val / 2]'(by omega) = xs[t₂.val / 2]'(by omega) := by congr 1
        omega
      · have hstep : xs[t₁.val / 2]'(by omega) + 1 < xs[t₂.val / 2]'(by omega) := by
          have h1 := hgap (t₁.val / 2) (by omega)
          have h2 : xs[t₁.val / 2 + 1]'(by omega) ≤ xs[t₂.val / 2]'(by omega) := by
            rcases (show t₁.val / 2 + 1 ≤ t₂.val / 2 by omega).eq_or_lt with heq2 | hlt2
            · exact le_of_eq (by congr 1)
            · exact (List.pairwise_iff_getElem.mp hxs_pw _ _ (by omega) (by omega) hlt2).le
          omega
        omega
    apply hw.2 a b
    refine ⟨hne_ab, idx, hmono, fun t => ?_⟩
    obtain ⟨hlt, ha, hb⟩ := hxs_get_mem (t.val / 2) (by omega)
    by_cases hev : t.val % 2 = 0
    · simp only [hev, ↓reduceIte, idx, Nat.add_zero]
      exact ha
    · have h1 : t.val % 2 = 1 := by omega
      simp only [hev, ↓reduceIte, idx]
      simpa [h1] using hb
  have hsum : S.card = ∑ p : Fin n × Fin n, (S.filter (fun i => pairOf i = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hi => ⟨pairOf i, hi, rfl⟩, fun ⟨_, hi, _⟩ => hi⟩
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  have hle_sum : ∑ p : Fin n × Fin n, (S.filter (fun i => pairOf i = p)).card ≤
      ∑ _p : Fin n × Fin n, (s + 1) :=
    Finset.sum_le_sum fun p _ => hfiber p
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hle_sum
  omega

/-- The Davenport–Schinzel number $\lambda_s(n)$: maximum length of an `(n, s)`-Davenport–Schinzel
sequence. -/
noncomputable def davenportSchinzel (s n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ w : List (Fin n), IsDavenportSchinzelSeq n s w ∧ w.length = m}

private lemma dsLengths_bddAbove (n s : ℕ) :
    BddAbove {m : ℕ | ∃ w : List (Fin n), IsDavenportSchinzelSeq n s w ∧ w.length = m} :=
  ⟨n * n * (s + 1) + 1, by rintro m ⟨w, hw, rfl⟩; exact isDavenportSchinzelSeq_length_le hw⟩

private lemma dsLengths_nonempty (n s : ℕ) :
    {m : ℕ | ∃ w : List (Fin n), IsDavenportSchinzelSeq n s w ∧ w.length = m}.Nonempty :=
  ⟨0, [], ⟨fun i hi => by simp at hi, fun a b ⟨_, idx, _, _⟩ =>
    Nat.not_lt_zero _ (idx ⟨0, by omega⟩).isLt⟩, rfl⟩

/-- Every `(n, s)`-Davenport–Schinzel sequence has length at most $\lambda_s(n)$. -/
theorem isDavenportSchinzelSeq_length_le_lambda {n s : ℕ} {w : List (Fin n)}
    (hw : IsDavenportSchinzelSeq n s w) : w.length ≤ davenportSchinzel s n :=
  le_csSup (dsLengths_bddAbove n s) ⟨w, hw, rfl⟩

/-- Existence of an extremal `(n, s)`-Davenport–Schinzel sequence achieving length $\lambda_s(n)$.
-/
theorem exists_extremal_dsSeq (s n : ℕ) :
    ∃ w : List (Fin n), IsDavenportSchinzelSeq n s w ∧ w.length = davenportSchinzel s n :=
  Nat.sSup_mem (dsLengths_nonempty n s) (dsLengths_bddAbove n s)

/-- $\lambda_s(0) = 0$. -/
theorem davenportSchinzel_zero (s : ℕ) : davenportSchinzel s 0 = 0 := by
  obtain ⟨w, _, hlen⟩ := exists_extremal_dsSeq s 0
  cases w with
  | nil => exact hlen.symm
  | cons x _ => exact Fin.elim0 x

/-- For $s \ge 1$, $n \le \lambda_s(n)$ (witnessed by `[0, 1, ..., n - 1]`). -/
theorem le_davenportSchinzel {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : n ≤ davenportSchinzel s n := by
  let w : List (Fin n) := List.finRange n
  have hw : IsDavenportSchinzelSeq n s w := by
    refine ⟨fun i hi => ?_, fun a b ⟨_, idx, hmono, halt⟩ => ?_⟩
    · simp only [w, List.getElem_finRange, ne_eq, Fin.ext_iff, Fin.val_cast]; omega
    · have h0 := halt ⟨0, by omega⟩
      have h2 := halt ⟨2, by omega⟩
      simp only [w, List.getElem_finRange, Nat.zero_mod, ↓reduceIte, Nat.mod_self] at h0 h2
      have hlt : idx ⟨0, by omega⟩ < idx ⟨2, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
      have heq : (idx ⟨0, by omega⟩).val = (idx ⟨2, by omega⟩).val := by
        simpa using congrArg Fin.val (h0.trans h2.symm)
      exact hlt.ne (Fin.ext heq)
  have hlen : w.length = n := List.length_finRange
  calc n = w.length := hlen.symm
    _ ≤ davenportSchinzel s n := isDavenportSchinzelSeq_length_le_lambda hw

/-- Monotonicity of $\lambda_s(n)$ in the order `s`. -/
theorem davenportSchinzel_mono_left {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (n : ℕ) :
    davenportSchinzel s₁ n ≤ davenportSchinzel s₂ n := by
  obtain ⟨w, hw, hlen⟩ := exists_extremal_dsSeq s₁ n
  rw [← hlen]
  apply isDavenportSchinzelSeq_length_le_lambda
  refine ⟨hw.1, fun a b ⟨hab, idx, hmono, halt⟩ => hw.2 a b ⟨hab,
    fun t => idx ⟨t.val, by omega⟩,
    fun t₁ t₂ ht => hmono ht,
    fun t => halt ⟨t.val, by omega⟩⟩⟩

/-- Monotonicity of $\lambda_s(n)$ in the alphabet size `n`. -/
theorem davenportSchinzel_mono_right (s : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    davenportSchinzel s n₁ ≤ davenportSchinzel s n₂ := by
  obtain ⟨w, hw, hlen⟩ := exists_extremal_dsSeq s n₁
  let w' : List (Fin n₂) := w.map (Fin.castLE hn)
  have hlen' : w'.length = w.length := List.length_map _
  rw [← hlen, ← hlen']
  apply isDavenportSchinzelSeq_length_le_lambda
  refine ⟨fun i hi => ?_, fun a b ⟨hab, idx, hmono, halt⟩ => ?_⟩
  · simp only [w', List.getElem_map]
    intro heq
    exact hw.1 i (by simpa [w'] using hi) (Fin.ext (by simpa using congrArg Fin.val heq))
  · have h0 := halt ⟨0, by omega⟩
    have h1 := halt ⟨1, by omega⟩
    simp only [w', List.getElem_map, Nat.zero_mod, ↓reduceIte,
      show ¬ (1 : ℕ) % 2 = 0 by omega] at h0 h1
    set a0 : Fin n₁ := w[(idx ⟨0, by omega⟩).val]'(by
      have := (idx ⟨0, by omega⟩).isLt; simpa [w'] using this)
    set b0 : Fin n₁ := w[(idx ⟨1, by omega⟩).val]'(by
      have := (idx ⟨1, by omega⟩).isLt; simpa [w'] using this)
    apply hw.2 a0 b0
    refine ⟨fun heq => hab (by rw [← h0, ← h1, heq]),
      fun t => ⟨(idx t).val, by have := (idx t).isLt; simpa [w'] using this⟩,
      fun t₁ t₂ ht => hmono ht, fun t => ?_⟩
    have ht := halt t
    simp only [w', List.getElem_map] at ht
    by_cases hev : t.val % 2 = 0
    · simp only [hev, ↓reduceIte] at ht ⊢
      exact Fin.ext (by simpa [a0] using congrArg Fin.val (ht.trans h0.symm))
    · simp only [hev, ↓reduceIte] at ht ⊢
      exact Fin.ext (by simpa [b0] using congrArg Fin.val (ht.trans h1.symm))

/-- Superadditivity of $\lambda_s(n)$ for $s \ge 1$:
$\lambda_s(a) + \lambda_s(b) \le \lambda_s(a + b)$. -/
theorem davenportSchinzel_superadd {s : ℕ} (hs : 1 ≤ s) (a b : ℕ) :
    davenportSchinzel s a + davenportSchinzel s b ≤ davenportSchinzel s (a + b) := by
  obtain ⟨wa, hwa, hlena⟩ := exists_extremal_dsSeq s a
  obtain ⟨wb, hwb, hlenb⟩ := exists_extremal_dsSeq s b
  let wa' : List (Fin (a + b)) := wa.map (Fin.castAdd b)
  let wb' : List (Fin (a + b)) := wb.map (Fin.natAdd a)
  let w : List (Fin (a + b)) := wa' ++ wb'
  have hw_len : w.length = wa.length + wb.length := by simp [w, wa', wb']
  have hwa_val : ∀ (i : ℕ) (hi : i < wa'.length), (wa'[i]).val < a := fun i hi => by
    simp only [wa', List.getElem_map, Fin.val_castAdd]
    exact (wa[i]'(by simpa [wa'] using hi)).isLt
  have hwb_val : ∀ (i : ℕ) (hi : i < wb'.length), a ≤ (wb'[i]).val := fun i hi => by
    simp only [wb', List.getElem_map, Fin.val_natAdd]; omega
  have hw_ds : IsDavenportSchinzelSeq (a + b) s w := by
    refine ⟨fun i hi => ?_, fun x y ⟨hxy, idx, hmono, halt⟩ => ?_⟩
    · by_cases hi1 : i + 1 < wa'.length
      · have h1 : w[i] = wa'[i] := List.getElem_append_left (by omega)
        have h2 : w[i + 1] = wa'[i + 1] := List.getElem_append_left hi1
        rw [h1, h2]
        simp only [wa', List.getElem_map]
        intro heq
        exact hwa.1 i (by simpa [wa'] using hi1) (Fin.ext (by simpa using congrArg Fin.val heq))
      · by_cases hi0 : i < wa'.length
        · have h1 : w[i] = wa'[i] := List.getElem_append_left hi0
          have h2 : w[i + 1] = wb'[i + 1 - wa'.length]'(by simp [w] at hi; omega) :=
            List.getElem_append_right (by omega)
          rw [h1, h2]
          intro heq
          have hlt := hwa_val i hi0
          have hge := hwb_val (i + 1 - wa'.length) (by simp [w] at hi; omega)
          have := congrArg Fin.val heq
          omega
        · have h1 : w[i] = wb'[i - wa'.length]'(by simp [w] at hi; omega) :=
            List.getElem_append_right (by omega)
          have h2 : w[i + 1] = wb'[i + 1 - wa'.length]'(by simp [w] at hi; omega) :=
            List.getElem_append_right (by omega)
          rw [h1, h2]
          simp only [wb', List.getElem_map,
            show i + 1 - wa'.length = (i - wa'.length) + 1 by omega]
          intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_natAdd] at hv
          have hi_lt : i - wa'.length + 1 < wb.length := by
            have : i + 1 < wa'.length + wb'.length := by simpa [w] using hi
            have hwb_len : wb'.length = wb.length := List.length_map _
            omega
          exact hwb.1 (i - wa'.length) hi_lt (Fin.ext (by omega))
    · have hidx_side : ∀ t : Fin (s + 2),
          ((idx t).val < wa'.length ∧ (w[(idx t).val]).val < a) ∨
          (wa'.length ≤ (idx t).val ∧ a ≤ (w[(idx t).val]).val) := fun t => by
        by_cases hlt : (idx t).val < wa'.length
        · left
          refine ⟨hlt, ?_⟩
          have hget : w[(idx t).val] = wa'[(idx t).val] := List.getElem_append_left hlt
          rw [hget]
          exact hwa_val _ hlt
        · right
          refine ⟨not_lt.mp hlt, ?_⟩
          have hlt' : (idx t).val - wa'.length < wb'.length := by
            have := (idx t).isLt; simp [w] at this; omega
          have hget : w[(idx t).val] = wb'[(idx t).val - wa'.length] :=
            List.getElem_append_right (not_lt.mp hlt)
          rw [hget]
          exact hwb_val _ hlt'
      by_cases hx : x.val < a
      · by_cases hy : y.val < a
        · have hall_lt : ∀ t : Fin (s + 2), (idx t).val < wa.length := fun t => by
            rcases hidx_side t with ⟨hlt, _⟩ | ⟨_, hge⟩
            · simpa [wa'] using hlt
            · exfalso
              have ht := halt t
              rw [ht] at hge
              split_ifs at hge <;> omega
          apply hwa.2 ⟨x.val, hx⟩ ⟨y.val, hy⟩
          refine ⟨fun heq => hxy (Fin.ext (by simpa using congrArg Fin.val heq)),
            fun t => ⟨(idx t).val, hall_lt t⟩, fun t₁ t₂ ht => hmono ht, fun t => ?_⟩
          have ht := halt t
          have hlt' : (idx t).val < wa'.length := by simpa [wa'] using hall_lt t
          have hget : w[(idx t).val] = wa'[(idx t).val] := List.getElem_append_left hlt'
          rw [hget] at ht
          simp only [wa', List.getElem_map] at ht
          apply Fin.ext
          have hv := congrArg Fin.val ht
          simp only [Fin.val_castAdd] at hv
          split_ifs at hv ⊢ <;> exact hv
        · have h1 := halt ⟨1, by omega⟩
          have h2 := halt ⟨2, by omega⟩
          simp only [show ¬ (1 : ℕ) % 2 = 0 by omega, ↓reduceIte, Nat.mod_self] at h1 h2
          rcases hidx_side ⟨1, by omega⟩ with ⟨_, hlt1⟩ | ⟨hge1, _⟩
          · rw [h1] at hlt1; omega
          · rcases hidx_side ⟨2, by omega⟩ with ⟨hlt2, _⟩ | ⟨_, hge2⟩
            · have h12 : (idx ⟨1, by omega⟩).val < (idx ⟨2, by omega⟩).val :=
                hmono (Fin.mk_lt_mk.mpr (by omega))
              omega
            · rw [h2] at hge2; omega
      · by_cases hy : y.val < a
        · have h0 := halt ⟨0, by omega⟩
          have h1 := halt ⟨1, by omega⟩
          simp only [Nat.zero_mod, ↓reduceIte, show ¬ (1 : ℕ) % 2 = 0 by omega] at h0 h1
          rcases hidx_side ⟨0, by omega⟩ with ⟨_, hlt0⟩ | ⟨hge0, _⟩
          · rw [h0] at hlt0; omega
          · rcases hidx_side ⟨1, by omega⟩ with ⟨hlt1, _⟩ | ⟨_, hge1⟩
            · have h01 : (idx ⟨0, by omega⟩).val < (idx ⟨1, by omega⟩).val :=
                hmono (Fin.mk_lt_mk.mpr (by omega))
              omega
            · rw [h1] at hge1; omega
        · have hall_ge : ∀ t : Fin (s + 2), wa'.length ≤ (idx t).val := fun t => by
            rcases hidx_side t with ⟨_, hlt⟩ | ⟨hge, _⟩
            · exfalso
              have ht := halt t
              rw [ht] at hlt
              split_ifs at hlt <;> omega
            · exact hge
          apply hwb.2 ⟨x.val - a, by omega⟩ ⟨y.val - a, by omega⟩
          refine ⟨fun heq => hxy (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)),
            fun t => ⟨(idx t).val - wa'.length, by
              have hlt_w := (idx t).isLt
              have hwa_l : wa'.length = wa.length := List.length_map _
              have hwb_l : wb'.length = wb.length := List.length_map _
              have hge_t := hall_ge t
              have : (idx t).val < wa'.length + wb'.length := by simpa [w] using hlt_w
              omega⟩,
            fun t₁ t₂ ht => by
              change (idx t₁).val - wa'.length < (idx t₂).val - wa'.length
              have h12 : (idx t₁).val < (idx t₂).val := hmono ht
              have hge1 := hall_ge t₁
              omega,
            fun t => ?_⟩
          have ht := halt t
          have hge := hall_ge t
          have hget : w[(idx t).val] = wb'[(idx t).val - wa'.length]'(by
              have hlt_w := (idx t).isLt
              have : (idx t).val < wa'.length + wb'.length := by simpa [w] using hlt_w
              have := hall_ge t
              omega) := List.getElem_append_right hge
          rw [hget] at ht
          simp only [wb', List.getElem_map] at ht
          apply Fin.ext
          have hv := congrArg Fin.val ht
          simp only [Fin.val_natAdd] at hv
          split_ifs at hv ⊢ <;> dsimp <;> omega
  calc davenportSchinzel s a + davenportSchinzel s b
      = wa.length + wb.length := by rw [hlena, hlenb]
    _ = w.length := hw_len.symm
    _ ≤ davenportSchinzel s (a + b) := isDavenportSchinzelSeq_length_le_lambda hw_ds

/-! ### Bounded-degree rational functions $\Pi_{i, j}$ (`main.tex:789-791`) -/

/-- The family $\Pi_{i, j}$ (`main.tex:789-791`): rational functions $C(h) / D(h)$ with real
polynomial numerator `num` of degree $\le i$ and real polynomial denominator `den` of degree
$\le j$. -/
structure RatFuncDeg (i j : ℕ) where
  /-- Numerator polynomial $C(h)$. -/
  num : Polynomial ℝ
  /-- Denominator polynomial $D(h)$. -/
  den : Polynomial ℝ
  /-- Degree bound $\deg(C) \le i$. -/
  num_deg : num.natDegree ≤ i
  /-- Degree bound $\deg(D) \le j$. -/
  den_deg : den.natDegree ≤ j

namespace RatFuncDeg

/-- Evaluate $C(h) / D(h)$ at `h : ℝ`. -/
noncomputable def eval {i j : ℕ} (r : RatFuncDeg i j) (h : ℝ) : ℝ :=
  r.num.eval h / r.den.eval h

/-- Unfolding formula for `RatFuncDeg.eval`. -/
theorem eval_eq {i j : ℕ} (r : RatFuncDeg i j) (h : ℝ) :
    r.eval h = r.num.eval h / r.den.eval h := by rfl

/-- Denominator positivity on the open interval `(a, b)`. -/
def PosOn {i j : ℕ} (r : RatFuncDeg i j) (a : ℝ) (b : WithTop ℝ) : Prop :=
  ∀ h : ℝ, a < h → (h : WithTop ℝ) < b → 0 < r.den.eval h

/-- Characterization of `RatFuncDeg.PosOn`. -/
theorem posOn_iff {i j : ℕ} (r : RatFuncDeg i j) (a : ℝ) (b : WithTop ℝ) :
    r.PosOn a b ↔ ∀ h : ℝ, a < h → (h : WithTop ℝ) < b → 0 < r.den.eval h := Iff.rfl

/-- Cross-multiplied difference polynomial $C_1 D_2 - C_2 D_1$. -/
noncomputable def diffPoly {i j : ℕ} (r₁ r₂ : RatFuncDeg i j) : Polynomial ℝ :=
  r₁.num * r₂.den - r₂.num * r₁.den

/-- Unfolding formula for `diffPoly`. -/
theorem diffPoly_eq {i j : ℕ} (r₁ r₂ : RatFuncDeg i j) :
    r₁.diffPoly r₂ = r₁.num * r₂.den - r₂.num * r₁.den := by rfl

/-- Skew-symmetry of `diffPoly`. -/
theorem diffPoly_skew {i j : ℕ} (r₁ r₂ : RatFuncDeg i j) :
    r₂.diffPoly r₁ = -(r₁.diffPoly r₂) := by
  unfold diffPoly; ring

/-- Degree bound for the cross-multiplied difference polynomial:
$\deg(C_1 D_2 - C_2 D_1) \le i + j$ (hence $\le 2i - 1$ for $\Pi_{i, i - 1}$). -/
theorem diffPoly_natDegree_le {i j : ℕ} (r₁ r₂ : RatFuncDeg i j) :
    (r₁.diffPoly r₂).natDegree ≤ i + j := by
  unfold diffPoly
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le_of_le r₁.num_deg r₂.den_deg
  · exact Polynomial.natDegree_mul_le_of_le r₂.num_deg r₁.den_deg

/-- Negate a rational function in $\Pi_{i, j}$ (preserving denominator positivity). -/
noncomputable def neg {i j : ℕ} (r : RatFuncDeg i j) : RatFuncDeg i j where
  num := -r.num
  den := r.den
  num_deg := by simpa using r.num_deg
  den_deg := r.den_deg

/-- Evaluation of `r.neg`. -/
theorem neg_eval {i j : ℕ} (r : RatFuncDeg i j) (h : ℝ) : r.neg.eval h = -r.eval h := by
  simp [neg, eval, neg_div]

/-- `r.neg` preserves denominator positivity on `(a, b)`. -/
theorem neg_posOn {i j : ℕ} {r : RatFuncDeg i j} {a : ℝ} {b : WithTop ℝ}
    (hr : r.PosOn a b) : r.neg.PosOn a b := hr

/-- Double negation of a `RatFuncDeg` is the identity. -/
theorem neg_neg {i j : ℕ} (r : RatFuncDeg i j) : r.neg.neg = r := by
  cases r; simp [neg]

/-- Embed an `AffineLine` $a h + b$ into $\Pi_{1, 0}$ with constant denominator `1`. -/
noncomputable def ofAffine (ℓ : AffineLine) : RatFuncDeg 1 0 where
  num := Polynomial.C ℓ.a * Polynomial.X + Polynomial.C ℓ.b
  den := 1
  num_deg := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le (p := Polynomial.C ℓ.a) (q := Polynomial.X)).trans
        (by simp)
    · simp
  den_deg := by simp

/-- Evaluation of `ofAffine`. -/
theorem ofAffine_eval (ℓ : AffineLine) (h : ℝ) : (ofAffine ℓ).eval h = ℓ.eval h := by
  simp [ofAffine, eval, AffineLine.eval_eq]

/-- `ofAffine` has strictly positive denominator everywhere. -/
theorem ofAffine_posOn (ℓ : AffineLine) (a : ℝ) (b : WithTop ℝ) : (ofAffine ℓ).PosOn a b := by
  intro _ _ _; simp [ofAffine]

/-- Continuity of `r.eval` at any interior point where `r.PosOn a b`. -/
theorem continuousAt_of_posOn {i j : ℕ} {r : RatFuncDeg i j} {a : ℝ} {b : WithTop ℝ}
    (hr : r.PosOn a b) {h : ℝ} (ha : a < h) (hb : (h : WithTop ℝ) < b) :
    ContinuousAt r.eval h :=
  r.num.continuousAt.div r.den.continuousAt (hr h ha hb).ne'

/-- Comparison of two rational functions via `diffPoly` when both denominators are positive. -/
theorem le_iff_diffPoly_nonpos {i j : ℕ} {r₁ r₂ : RatFuncDeg i j} {a : ℝ} {b : WithTop ℝ}
    (h1 : r₁.PosOn a b) (h2 : r₂.PosOn a b) {h : ℝ} (ha : a < h) (hb : (h : WithTop ℝ) < b) :
    r₁.eval h ≤ r₂.eval h ↔ (r₁.diffPoly r₂).eval h ≤ 0 := by
  unfold eval diffPoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]
  rw [div_le_div_iff₀ (h1 h ha hb) (h2 h ha hb)]
  constructor <;> intro h' <;> linarith

/-- Equality of two rational functions via `diffPoly` when both denominators are positive. -/
theorem eq_iff_diffPoly_eq_zero {i j : ℕ} {r₁ r₂ : RatFuncDeg i j} {a : ℝ} {b : WithTop ℝ}
    (h1 : r₁.PosOn a b) (h2 : r₂.PosOn a b) {h : ℝ} (ha : a < h) (hb : (h : WithTop ℝ) < b) :
    r₁.eval h = r₂.eval h ↔ (r₁.diffPoly r₂).eval h = 0 := by
  unfold eval diffPoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]
  rw [div_eq_div_iff (h1 h ha hb).ne' (h2 h ha hb).ne']
  constructor <;> intro h' <;> linarith

/-- Restrict `PosOn` to any subinterval `(a', b') ⊆ (a, b)`. -/
theorem PosOn.mono {i j : ℕ} {r : RatFuncDeg i j} {a a' : ℝ} {b b' : WithTop ℝ}
    (hr : r.PosOn a b) (ha : a ≤ a') (hb : b' ≤ b) : r.PosOn a' b' :=
  fun h h1 h2 => hr h (ha.trans_lt h1) (h2.trans_le hb)

end RatFuncDeg

/-! ### Real-RAM $O(d)$ polynomial root extractor and monotone threshold solver -/

/-- Real-RAM primitive (`main.tex:268`): returns the strictly sorted list of distinct real roots
of polynomial `P` in the open interval `(a, b)` (empty if `P = 0`), charging `P.natDegree + 1`
ticks. -/
noncomputable def polyRootsOnM (P : Polynomial ℝ) (a : ℝ) (b : WithTop ℝ) : TimeM ℕ (List ℝ) :=
  ⟨if P = 0 then []
   else (P.roots.toFinset.filter (fun r => a < r ∧ (r : WithTop ℝ) < b)).sort (· ≤ ·),
   P.natDegree + 1⟩

/-- `polyRootsOnM` takes exactly `P.natDegree + 1` ticks. -/
theorem polyRootsOnM_time (P : Polynomial ℝ) (a : ℝ) (b : WithTop ℝ) :
    (polyRootsOnM P a b).time = P.natDegree + 1 := by rfl

/-- `polyRootsOnM` returns at most `P.natDegree` roots. -/
theorem polyRootsOnM_length_le (P : Polynomial ℝ) (a : ℝ) (b : WithTop ℝ) :
    ⟪polyRootsOnM P a b⟫.length ≤ P.natDegree := by
  change (if P = 0 then [] else _).length ≤ P.natDegree
  by_cases hP : P = 0
  · simp [hP]
  · simp only [hP, ↓reduceIte, Finset.length_sort]
    calc (P.roots.toFinset.filter (fun r => a < r ∧ (r : WithTop ℝ) < b)).card
        ≤ P.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P

/-- `polyRootsOnM` returns a strictly increasing list of roots. -/
theorem polyRootsOnM_sorted (P : Polynomial ℝ) (a : ℝ) (b : WithTop ℝ) :
    ⟪polyRootsOnM P a b⟫.Pairwise (· < ·) := by
  change (if P = 0 then [] else _).Pairwise (· < ·)
  by_cases hP : P = 0
  · simp [hP]
  · simp only [hP, ↓reduceIte]
    set F := P.roots.toFinset.filter (fun r => a < r ∧ (r : WithTop ℝ) < b)
    have hnd := Finset.sort_nodup F (· ≤ ·)
    have hle := Finset.pairwise_sort F (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (List.pairwise_iff_getElem.mp hnd i j hi hj hij)

/-- Exact membership characterization of `polyRootsOnM` when `P ≠ 0`. -/
theorem polyRootsOnM_mem {P : Polynomial ℝ} (hP : P ≠ 0) (a : ℝ) (b : WithTop ℝ) (r : ℝ) :
    r ∈ ⟪polyRootsOnM P a b⟫ ↔ P.eval r = 0 ∧ a < r ∧ (r : WithTop ℝ) < b := by
  change r ∈ (if P = 0 then [] else _) ↔ _
  simp only [hP, ↓reduceIte, Finset.mem_sort, Finset.mem_filter, Multiset.mem_toFinset,
    Polynomial.mem_roots hP, Polynomial.IsRoot.def]

/-- Every element returned by `polyRootsOnM` lies strictly in `(a, b)` and is a root of `P`. -/
theorem polyRootsOnM_sound (P : Polynomial ℝ) (a : ℝ) (b : WithTop ℝ) {r : ℝ}
    (hr : r ∈ ⟪polyRootsOnM P a b⟫) : P.eval r = 0 ∧ a < r ∧ (r : WithTop ℝ) < b := by
  by_cases hP : P = 0
  · change r ∈ (if P = 0 then [] else _) at hr
    simp [hP] at hr
  · exact (polyRootsOnM_mem hP a b r).mp hr

/-- Interior midpoint of `(a, hi)` (duplicated here so `DavenportSchinzel` stays independent of
`ATCTwoAlgebra`). -/
noncomputable def intervalMid (a : ℝ) (hi : WithTop ℝ) : ℝ :=
  match hi with
  | ⊤ => a + 1
  | (b : ℝ) => (a + b) / 2

/-- `intervalMid a hi` lies strictly in `(a, hi)` whenever `a < hi`. -/
theorem intervalMid_spec {a : ℝ} {hi : WithTop ℝ} (hlt : (a : WithTop ℝ) < hi) :
    a < intervalMid a hi ∧ (intervalMid a hi : WithTop ℝ) < hi := by
  cases hi with
  | top => simp only [intervalMid, WithTop.coe_lt_top, and_true]; linarith
  | coe b =>
    have hab : a < b := WithTop.coe_lt_coe.mp hlt
    simp only [intervalMid, WithTop.coe_lt_coe]; constructor <;> linarith

/-- Auxiliary linear scan over sorted roots `rs ⊆ (cur, hi)` finding the leftmost subinterval
where `0 ≤ P.eval h`. -/
noncomputable def polyThresholdScanM (P : Polynomial ℝ) (hi : WithTop ℝ) (cur : ℝ) :
    List ℝ → TimeM ℕ (WithTop ℝ)
  | [] => do
    ✓
    if 0 ≤ P.eval (intervalMid cur hi) then pure (cur : WithTop ℝ) else pure hi
  | r :: rs => do
    ✓
    if 0 ≤ P.eval ((cur + r) / 2) then pure (cur : WithTop ℝ)
    else polyThresholdScanM P hi r rs

/-- `polyThresholdScanM` takes at most `rs.length + 1` ticks. -/
theorem polyThresholdScanM_time (P : Polynomial ℝ) (hi : WithTop ℝ) (cur : ℝ) (rs : List ℝ) :
    (polyThresholdScanM P hi cur rs).time ≤ rs.length + 1 := by
  induction rs generalizing cur with
  | nil =>
    simp only [polyThresholdScanM, time_bind, time_tick]
    split_ifs <;> simp
  | cons r rs ih =>
    simp only [polyThresholdScanM, time_bind, time_tick, List.length_cons]
    split_ifs
    · simp
    · have := ih r; omega

/-- Real-RAM $O(d)$ threshold solver for a degree-$d$ polynomial `P` whose nonnegativity set
`{h | 0 ≤ P.eval h}` is upward-closed on `(lo, hi)`. -/
noncomputable def polyThresholdM (P : Polynomial ℝ) (lo : ℝ) (hi : WithTop ℝ) :
    TimeM ℕ (WithTop ℝ) := do
  let rs ← polyRootsOnM P lo hi
  polyThresholdScanM P hi lo rs

/-- Running time of `polyThresholdM`: at most `2 * P.natDegree + 2` ticks ($O(d)$). -/
theorem polyThresholdM_time (P : Polynomial ℝ) (lo : ℝ) (hi : WithTop ℝ) :
    (polyThresholdM P lo hi).time ≤ 2 * P.natDegree + 2 := by
  unfold polyThresholdM
  simp only [time_bind, polyRootsOnM_time]
  have h1 := polyThresholdScanM_time P hi lo ⟪polyRootsOnM P lo hi⟫
  have h2 := polyRootsOnM_length_le P lo hi
  omega

/-- Exact correctness of `polyThresholdM`: when `0 ≤ P.eval h` is upward-closed on `(lo, hi)`,
`th = ⟪polyThresholdM P lo hi⟫` satisfies `lo ≤ th ≤ hi` and
`∀ h ∈ (lo, hi), 0 ≤ P.eval h ↔ th ≤ h`. -/
theorem polyThresholdM_spec {P : Polynomial ℝ} {lo : ℝ} {hi : WithTop ℝ}
    (hlohi : (lo : WithTop ℝ) < hi)
    (hmono : ∀ h₁ h₂ : ℝ, lo < h₁ → h₁ ≤ h₂ → (h₂ : WithTop ℝ) < hi →
      0 ≤ P.eval h₁ → 0 ≤ P.eval h₂) :
    let th := ⟪polyThresholdM P lo hi⟫
    (lo : WithTop ℝ) ≤ th ∧ th ≤ hi ∧
    ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi → (0 ≤ P.eval h ↔ th ≤ (h : WithTop ℝ)) := by
  -- Helper: on any open subinterval `(a, b)` containing no root of `P`, `0 ≤ P.eval` is constant
  have no_sign_change : ∀ (a : ℝ) (b : WithTop ℝ),
      (∀ r : ℝ, P.eval r = 0 → r ≤ a ∨ b ≤ (r : WithTop ℝ)) →
      ∀ x y : ℝ, a < x → (x : WithTop ℝ) < b → a < y → (y : WithTop ℝ) < b →
        0 ≤ P.eval x → 0 ≤ P.eval y := by
    intro a b hno x y hax hxb hay hyb hpx
    by_contra hlt
    have hpy : P.eval y < 0 := not_le.mp hlt
    rcases le_or_gt x y with hxy | hyx
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hxy P.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (P.eval y) (P.eval x) from ⟨hpy.le, hpx⟩)
      rcases hno c hc0 with hle | hge
      · linarith [hc.1]
      · exact ((WithTop.coe_le_coe.mpr hc.2).trans_lt hyb).not_ge hge
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hyx.le P.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (P.eval y) (P.eval x) from ⟨hpy.le, hpx⟩)
      rcases hno c hc0 with hle | hge
      · linarith [hc.1]
      · exact ((WithTop.coe_le_coe.mpr hc.2).trans_lt hxb).not_ge hge
  -- Prove specification of `polyThresholdScanM` by induction on `rs`
  have hscan : ∀ (rs : List ℝ) (cur : ℝ),
      lo ≤ cur → (cur : WithTop ℝ) < hi →
      rs.Pairwise (· < ·) →
      (∀ r ∈ rs, P.eval r = 0 ∧ cur < r ∧ (r : WithTop ℝ) < hi) →
      (∀ r : ℝ, cur < r → (r : WithTop ℝ) < hi → P.eval r = 0 → P = 0 ∨ r ∈ rs) →
      (cur : WithTop ℝ) ≤ ⟪polyThresholdScanM P hi cur rs⟫ ∧
      ⟪polyThresholdScanM P hi cur rs⟫ ≤ hi ∧
      ∀ h : ℝ, cur < h → (h : WithTop ℝ) < hi →
        (0 ≤ P.eval h ↔ ⟪polyThresholdScanM P hi cur rs⟫ ≤ (h : WithTop ℝ)) := by
    intro rs
    induction rs with
    | nil =>
      intro cur _ hcur_hi _ _ hcomplete
      simp only [polyThresholdScanM, ret_bind]
      have ⟨hm1, hm2⟩ := intervalMid_spec hcur_hi
      by_cases hP0 : P = 0
      · have h0 : 0 ≤ P.eval (intervalMid cur hi) := by simp [hP0]
        simp only [h0, ↓reduceIte, ret_pure]
        refine ⟨le_rfl, hcur_hi.le, fun h h1 _ => ?_⟩
        simp [hP0, h1.le]
      · have hno : ∀ r : ℝ, P.eval r = 0 → r ≤ cur ∨ hi ≤ (r : WithTop ℝ) := by
          intro r hr; by_contra hboth; push Not at hboth
          rcases hcomplete r hboth.1 hboth.2 hr with h0 | hmem
          · exact hP0 h0
          · cases hmem
        split_ifs with hq
        · simp only [ret_pure]
          refine ⟨le_rfl, hcur_hi.le, fun h h1 h2 => ?_⟩
          simp only [WithTop.coe_le_coe, h1.le, iff_true]
          exact no_sign_change cur hi hno (intervalMid cur hi) h hm1 hm2 h1 h2 hq
        · simp only [ret_pure]
          refine ⟨hcur_hi.le, le_rfl, fun h h1 h2 => ?_⟩
          simp only [h2.not_ge, iff_false]
          intro hph
          exact hq (no_sign_change cur hi hno h (intervalMid cur hi) h1 h2 hm1 hm2 hph)
    | cons r rs ih =>
      intro cur hlo_cur hcur_hi hpw hmem hcomplete
      simp only [polyThresholdScanM, ret_bind]
      obtain ⟨hr0, hcur_r, hr_hi⟩ := hmem r List.mem_cons_self
      have hmid1 : cur < (cur + r) / 2 := by linarith
      have hmid2 : (((cur + r) / 2 : ℝ) : WithTop ℝ) < (r : WithTop ℝ) :=
        WithTop.coe_lt_coe.mpr (by linarith)
      by_cases hq : 0 ≤ P.eval ((cur + r) / 2)
      · simp only [hq, ↓reduceIte, ret_pure]
        refine ⟨le_rfl, hcur_hi.le, fun h h1 h2 => ?_⟩
        simp only [WithTop.coe_le_coe, h1.le, iff_true]
        by_cases hP0 : P = 0
        · simp [hP0]
        · rcases lt_or_ge h r with hlt | hge
          · have hnoL : ∀ x : ℝ, P.eval x = 0 → x ≤ cur ∨ (r : WithTop ℝ) ≤ (x : WithTop ℝ) := by
              intro x hx; by_contra hboth; push Not at hboth
              rcases hcomplete x hboth.1 (hboth.2.trans hr_hi) hx with h0 | hxin
              · exact hP0 h0
              · rcases List.mem_cons.mp hxin with rfl | hxin'
                · exact lt_irrefl _ hboth.2
                · have hrx := (List.pairwise_cons.mp hpw).1 x hxin'
                  exact (WithTop.coe_lt_coe.mp hboth.2).not_ge hrx.le
            exact no_sign_change cur r hnoL _ h hmid1 hmid2 h1 (WithTop.coe_lt_coe.mpr hlt) hq
          · exact hmono ((cur + r) / 2) h (hlo_cur.trans_lt hmid1) (by linarith) h2 hq
      · simp only [hq, ↓reduceIte]
        have hP0 : P ≠ 0 := fun h0 => hq (by simp [h0])
        have hnoL : ∀ x : ℝ, P.eval x = 0 → x ≤ cur ∨ (r : WithTop ℝ) ≤ (x : WithTop ℝ) := by
          intro x hx; by_contra hboth; push Not at hboth
          rcases hcomplete x hboth.1 (hboth.2.trans hr_hi) hx with h0 | hxin
          · exact hP0 h0
          · rcases List.mem_cons.mp hxin with rfl | hxin'
            · exact lt_irrefl _ hboth.2
            · have hrx := (List.pairwise_cons.mp hpw).1 x hxin'
              exact (WithTop.coe_lt_coe.mp hboth.2).not_ge hrx.le
        have ⟨hih1, hih2, hih3⟩ := ih r (hlo_cur.trans hcur_r.le) hr_hi
          (List.pairwise_cons.mp hpw).2
          (fun x hx => ⟨(hmem x (List.mem_cons_of_mem r hx)).1,
            (List.pairwise_cons.mp hpw).1 x hx, (hmem x (List.mem_cons_of_mem r hx)).2.2⟩)
          (fun x hrx hxhi hx0 => by
            rcases hcomplete x (hcur_r.trans hrx) hxhi hx0 with h0 | hxin
            · exact Or.inl h0
            · rcases List.mem_cons.mp hxin with rfl | hxin'
              · exact (lt_irrefl _ hrx).elim
              · exact Or.inr hxin')
        refine ⟨(WithTop.coe_le_coe.mpr hcur_r.le).trans hih1, hih2, fun h h1 h2 => ?_⟩
        rcases lt_trichotomy h r with hlt | rfl | hgt
        · constructor
          · intro hph
            exact (hq (no_sign_change cur r hnoL h _ h1 (WithTop.coe_lt_coe.mpr hlt)
              hmid1 hmid2 hph)).elim
          · intro hle
            have := hih1.trans hle
            exact ((WithTop.coe_lt_coe.mpr hlt).not_ge this).elim
        · -- `h = r`: `P.eval h = 0 ≥ 0`, AND `⟪polyThresholdScanM P hi h rs⟫ = h`!
          have hth_eq_h : ⟪polyThresholdScanM P hi h rs⟫ = (h : WithTop ℝ) := by
            apply le_antisymm _ hih1
            by_contra hgt_th
            have hlt_th : (h : WithTop ℝ) < ⟪polyThresholdScanM P hi h rs⟫ := not_le.mp hgt_th
            have ⟨hm1, hm2⟩ := intervalMid_spec hlt_th
            set hm := intervalMid h ⟪polyThresholdScanM P hi h rs⟫
            have hpm : 0 ≤ P.eval hm :=
              hmono h hm (hlo_cur.trans_lt hcur_r) hm1.le (hm2.trans_le hih2) (by rw [hr0])
            have hle_hm := (hih3 hm hm1 (hm2.trans_le hih2)).mp hpm
            exact hm2.not_ge hle_hm
          simp [hr0, hth_eq_h]
        · exact hih3 h hgt h2
  unfold polyThresholdM
  simp only [ret_bind]
  exact hscan ⟪polyRootsOnM P lo hi⟫ lo le_rfl hlohi (polyRootsOnM_sorted P lo hi)
    (fun r hr => polyRootsOnM_sound P lo hi hr)
    (fun r h1 h2 hr0 => by
      by_cases hP : P = 0
      · exact Or.inl hP
      · exact Or.inr ((polyRootsOnM_mem hP lo hi r).mpr ⟨hr0, h1, h2⟩))

end Papers.arxiv_2505_02373
