module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqi Zhou, Zhongyi Zhang, Jiong Guo, "An
   FPT Constant-Factor Approximation Algorithm for Correlation Clustering", arXiv:2503.00281,
   https://arxiv.org/abs/2503.00281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2503_00281.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm `clean_cluster` and Lemmas 4–5 (`arXiv:2503.00281`)

This module implements Algorithm `clean_cluster` from Section 3.2 of Jianqi Zhou, Zhongyi Zhang,
and Jiong Guo, *An FPT Constant-Factor Approximation Algorithm for Correlation Clustering*
(`arXiv:2503.00281`, `δ = 1 / 65`) inside `Cslib.Algorithms.Lean.TimeM ℕ`, and proves Lemma 4
(`lem:existx`), Lemma 5 (`lem:3case`), and their `B = ∅` specializations used in complete-graph
correlation clustering.

## Main definitions

* `Papers.arxiv_2503_00281.cleanClusterTime`: timed deterministic implementation of Algorithm
  `clean_cluster(ℍ, B, u)` returning `(C'(u), C(u))` in `O((|V| + 1)^3)` time.
* `Papers.arxiv_2503_00281.isThreeDeltaCleanBool`,
  `Papers.arxiv_2503_00281.isThirteenDeltaCleanBool`: exact integer-arithmetic decidable
  predicates for `3δ`-clean and `13δ`-clean clusters at `δ = 1 / 65`.

## Main results

* `Papers.arxiv_2503_00281.cleanClusterTime_time_le`: `(cleanClusterTime H B u).time ≤
  3 * (Fintype.card V + 1) ^ 3`.
* `Papers.arxiv_2503_00281.cleanCluster_isThirteenDeltaClean`: whenever `C'(u)` is `3δ`-clean
  with `B ∪ {u} ⊆ C'(u)` and `|B| ≤ δ |C'(u)|`, the output `C(u)` is `13δ`-clean.
* `Papers.arxiv_2503_00281.cleanCluster_spec_of_large_badCluster` (Lemma 4, `lem:existx`):
  if `|C_B'| > (2 / δ) |B|` and `x ∈ N^+(B) ∩ C_B'`, then `C'(x) ⊇ B ∪ {x}`,
  `|C'(x)| > (1 / δ) |B|`, `C(x)` is `13δ`-clean, `C(x) ⊇ C_B'`, and `C(x) ∩ C_i' = ∅` for all
  other non-singleton clusters `C_i'` of `OPT'`.
* `Papers.arxiv_2503_00281.cleanCluster_three_cases` (Lemma 5, `lem:3case`):
  any qualifying output `C(y)` of Step 3(a) of `bad_cluster` satisfies one of the three structural
  conditions relative to `OPT'`.
* `Papers.arxiv_2503_00281.cleanCluster_empty_spec_of_part` and
  `Papers.arxiv_2503_00281.cleanCluster_empty_cases`: the `B = ∅` counterparts used by the
  Bansal–Blum–Chawla complete-graph subroutine.
-/

public section

namespace Papers.arxiv_2503_00281

open Cslib.Algorithms.Lean

section CleanClusterDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decidable check for `v` being `(m / 65)`-good with respect to `A` (exact integer form). -/
def isKDeltaGoodVertexBool (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (m : ℕ) (A : Finset V) (v : V) : Bool :=
  decide (65 * (H.negNeighbors v ∩ A).card ≤ m * A.card ∧
    65 * (H.posNeighbors v \ A).card ≤ m * A.card)

/-- Decidable check for `B` being `(m / 65)`-good with respect to `A` (exact integer form). -/
def isKDeltaGoodBadSetBool (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (m : ℕ) (B A : Finset V) : Bool :=
  decide (65 * (H.negEdgesBetween B (A \ B)).card ≤ m * B.card * A.card ∧
    65 * (H.posEdgesBetween B ((Finset.univ \ A) \ B)).card ≤ m * B.card * A.card)

/-- Decidable check for `A` being `(m / 65)`-clean with respect to `B` when `B ⊆ A`. -/
def isKDeltaCleanBool (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (m : ℕ) (B A : Finset V) : Bool :=
  decide (B ⊆ A) &&
    decide (∀ v ∈ A \ B, isKDeltaGoodVertexBool H m A v = true) &&
    isKDeltaGoodBadSetBool H m B A

/-- Decidable check for `3δ`-cleanliness (`δ = 1 / 65`) with `B ⊆ A`. -/
def isThreeDeltaCleanBool (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B A : Finset V) : Bool :=
  isKDeltaCleanBool H 3 B A

/-- Decidable check for `13δ`-cleanliness (`δ = 1 / 65`) with `B ⊆ A`. -/
def isThirteenDeltaCleanBool (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B A : Finset V) : Bool :=
  isKDeltaCleanBool H 13 B A

theorem isKDeltaGoodVertexBool_eq_true (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (m : ℕ) (A : Finset V) (v : V) :
    isKDeltaGoodVertexBool H m A v = true ↔ H.IsDeltaGoodVertex ((m : ℝ) * deltaParam) A v := by
  simp only [isKDeltaGoodVertexBool, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1R : (65 : ℝ) * ((H.negNeighbors v ∩ A).card : ℝ) ≤ (m : ℝ) * (A.card : ℝ) := by
        exact_mod_cast h1
      rw [deltaParam_eq]
      linarith
    · have h2R : (65 : ℝ) * ((H.posNeighbors v \ A).card : ℝ) ≤ (m : ℝ) * (A.card : ℝ) := by
        exact_mod_cast h2
      rw [deltaParam_eq]
      linarith
  · intro hg
    have h1 : (65 : ℝ) * ((H.negNeighbors v ∩ A).card : ℝ) ≤ (m : ℝ) * (A.card : ℝ) := by
      have := hg.neg_le
      rw [deltaParam_eq] at this
      linarith
    have h2 : (65 : ℝ) * ((H.posNeighbors v \ A).card : ℝ) ≤ (m : ℝ) * (A.card : ℝ) := by
      have := hg.pos_le
      rw [deltaParam_eq] at this
      linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem isKDeltaGoodBadSetBool_eq_true (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (m : ℕ) (B A : Finset V) :
    isKDeltaGoodBadSetBool H m B A = true ↔ H.IsDeltaGoodBadSet ((m : ℝ) * deltaParam) B A := by
  simp only [isKDeltaGoodBadSetBool, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1R : (65 : ℝ) * ((H.negEdgesBetween B (A \ B)).card : ℝ) ≤
          (m : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by exact_mod_cast h1
      rw [deltaParam_eq]
      linarith
    · have h2R : (65 : ℝ) * ((H.posEdgesBetween B ((Finset.univ \ A) \ B)).card : ℝ) ≤
          (m : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by exact_mod_cast h2
      rw [deltaParam_eq]
      linarith
  · intro hg
    have h1 : (65 : ℝ) * ((H.negEdgesBetween B (A \ B)).card : ℝ) ≤
        (m : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by
      have := hg.neg_le
      rw [deltaParam_eq] at this
      linarith
    have h2 : (65 : ℝ) * ((H.posEdgesBetween B ((Finset.univ \ A) \ B)).card : ℝ) ≤
        (m : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by
      have := hg.pos_le
      rw [deltaParam_eq] at this
      linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem isKDeltaCleanBool_eq_true (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (m : ℕ) (B A : Finset V) :
    isKDeltaCleanBool H m B A = true ↔ B ⊆ A ∧ H.IsDeltaClean ((m : ℝ) * deltaParam) B A := by
  simp only [isKDeltaCleanBool, Bool.and_eq_true, decide_eq_true_eq,
    isKDeltaGoodVertexBool_eq_true, isKDeltaGoodBadSetBool_eq_true]
  constructor
  · rintro ⟨⟨hBA, hvg⟩, hBg⟩
    exact ⟨hBA, (H.isDeltaClean_iff _ B A).mpr (Or.inr ⟨hBA, hvg, hBg⟩)⟩
  · rintro ⟨hBA, hclean⟩
    obtain ⟨hvg, hBg⟩ := H.isDeltaClean_of_subset hBA hclean
    exact ⟨⟨hBA, hvg⟩, hBg⟩

/-- Vertex-addition set `V'` from Step 3 of Algorithm `clean_cluster` (`δ = 1 / 65`). -/
def cleanAddSet (H : SignedGraph V) [DecidableRel H.pos.Adj] (A : Finset V) : Finset V :=
  Finset.univ.filter fun v =>
    56 * A.card ≤ 65 * (H.posNeighbors v ∩ A).card ∧
    65 * (H.posNeighbors v \ A).card ≤ 9 * A.card

theorem mem_cleanAddSet (H : SignedGraph V) [DecidableRel H.pos.Adj] {A : Finset V} {v : V} :
    v ∈ cleanAddSet H A ↔
      (1 - 9 * deltaParam) * (A.card : ℝ) ≤ ((H.posNeighbors v ∩ A).card : ℝ) ∧
      ((H.posNeighbors v \ A).card : ℝ) ≤ 9 * deltaParam * (A.card : ℝ) := by
  simp only [cleanAddSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have h1R : (56 : ℝ) * (A.card : ℝ) ≤ (65 : ℝ) * ((H.posNeighbors v ∩ A).card : ℝ) := by
      exact_mod_cast h1
    have h2R : (65 : ℝ) * ((H.posNeighbors v \ A).card : ℝ) ≤ (9 : ℝ) * (A.card : ℝ) := by
      exact_mod_cast h2
    rw [deltaParam_eq]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [deltaParam_eq] at h1 h2
    have h1R : (56 : ℝ) * (A.card : ℝ) ≤ (65 : ℝ) * ((H.posNeighbors v ∩ A).card : ℝ) := by
      linarith
    have h2R : (65 : ℝ) * ((H.posNeighbors v \ A).card : ℝ) ≤ (9 : ℝ) * (A.card : ℝ) := by
      linarith
    exact ⟨by exact_mod_cast h1R, by exact_mod_cast h2R⟩

/-- Step 2 vertex-removal loop of Algorithm `clean_cluster`, removing one `3δ`-bad good vertex in
`A \ (B ∪ {u})` per iteration (broken deterministically via `Finset.min'`). -/
def cleanRemoveLoopTime [LinearOrder V] (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (u : V) :
    ℕ → Finset V → TimeM ℕ (Finset V)
  | 0, A => pure A
  | fuel + 1, A => do
    TimeM.tick ((Fintype.card V + 1) ^ 2)
    let bad := ((A \ B).erase u).filter (fun v => !isKDeltaGoodVertexBool H 3 A v)
    if h : bad.Nonempty then
      cleanRemoveLoopTime H B u fuel (A.erase (bad.min' h))
    else
      pure A

/-- **Algorithm `clean_cluster`** (`arXiv:2503.00281`, Section 3.2, `δ = 1 / 65`):
given `H`, bad vertex set `B`, and good vertex `u`, produces `(C'(u), C(u))` inside `TimeM ℕ`. -/
def cleanClusterTime [LinearOrder V] (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (u : V) : TimeM ℕ (Finset V × Finset V) := do
  TimeM.tick (Fintype.card V + 1)
  let A₀ := H.closedPosNeighbors u ∪ B
  let A_fin ← cleanRemoveLoopTime H B u (Fintype.card V) A₀
  TimeM.tick ((Fintype.card V + 1) ^ 2)
  if isKDeltaGoodBadSetBool H 3 B A_fin && isKDeltaGoodVertexBool H 3 A_fin u then
    TimeM.tick ((Fintype.card V + 1) ^ 2)
    let C := A_fin ∪ cleanAddSet H A_fin
    pure (A_fin, C)
  else
    pure ({u}, {u})

private theorem cleanRemoveLoopTime_time_le [LinearOrder V] (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] (B : Finset V) (u : V) :
    ∀ (fuel : ℕ) (A : Finset V),
      (cleanRemoveLoopTime H B u fuel A).time ≤ fuel * (Fintype.card V + 1) ^ 2 := by
  intro fuel
  induction fuel with
  | zero => intro A; simp [cleanRemoveLoopTime]
  | succ k ih =>
    intro A
    simp only [cleanRemoveLoopTime, TimeM.time_bind, TimeM.time_tick]
    split_ifs with h
    · have := ih (A.erase (Finset.min' _ h))
      calc (Fintype.card V + 1) ^ 2 +
            (cleanRemoveLoopTime H B u k (A.erase (Finset.min' _ h))).time
          ≤ (Fintype.card V + 1) ^ 2 + k * (Fintype.card V + 1) ^ 2 := Nat.add_le_add_left this _
        _ = (k + 1) * (Fintype.card V + 1) ^ 2 := by ring
    · simp only [TimeM.time_pure, add_zero]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)

theorem cleanClusterTime_time_le [LinearOrder V] (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (u : V) :
    (cleanClusterTime H B u).time ≤ 3 * (Fintype.card V + 1) ^ 3 := by
  simp only [cleanClusterTime, TimeM.time_bind, TimeM.time_tick]
  set n := Fintype.card V
  have hloop : (cleanRemoveLoopTime H B u n (H.closedPosNeighbors u ∪ B)).time ≤
      n * (n + 1) ^ 2 := cleanRemoveLoopTime_time_le H B u n (H.closedPosNeighbors u ∪ B)
  have hbound : (n + 1) + n * (n + 1) ^ 2 + 2 * (n + 1) ^ 2 ≤ 3 * (n + 1) ^ 3 := by nlinarith
  split_ifs
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    change (n + 1) + ((cleanRemoveLoopTime H B u n (H.closedPosNeighbors u ∪ B)).time +
      ((n + 1) ^ 2 + (n + 1) ^ 2)) ≤ 3 * (n + 1) ^ 3
    omega
  · simp only [TimeM.time_pure, add_zero]
    change (n + 1) + ((cleanRemoveLoopTime H B u n (H.closedPosNeighbors u ∪ B)).time +
      (n + 1) ^ 2) ≤ 3 * (n + 1) ^ 3
    omega

private theorem cleanRemoveLoopTime_spec [LinearOrder V] (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] (B : Finset V) (u : V) :
    ∀ (fuel : ℕ) (A : Finset V), A.card ≤ fuel →
      let A' := (cleanRemoveLoopTime H B u fuel A).ret
      A' ⊆ A ∧
      (B ⊆ A → B ⊆ A') ∧
      (u ∈ A → u ∈ A') ∧
      (∀ v ∈ (A' \ B).erase u, H.IsDeltaGoodVertex (3 * deltaParam) A' v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A hA
    have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA)
    subst hAe
    simp [cleanRemoveLoopTime]
  | succ k ih =>
    intro A hA
    simp only [cleanRemoveLoopTime, TimeM.ret_bind]
    set bad := ((A \ B).erase u).filter (fun v => !isKDeltaGoodVertexBool H 3 A v)
    by_cases h : bad.Nonempty
    · simp only [h, ↓reduceDIte]
      set v₀ := bad.min' h
      have hv₀_bad : v₀ ∈ bad := Finset.min'_mem bad h
      have hv₀_mem : v₀ ∈ (A \ B).erase u := (Finset.mem_filter.mp hv₀_bad).1
      have hv₀_ne : v₀ ≠ u := (Finset.mem_erase.mp hv₀_mem).1
      have hv₀_sdiff : v₀ ∈ A \ B := (Finset.mem_erase.mp hv₀_mem).2
      have hv₀_A : v₀ ∈ A := (Finset.mem_sdiff.mp hv₀_sdiff).1
      have hv₀_nB : v₀ ∉ B := (Finset.mem_sdiff.mp hv₀_sdiff).2
      have hcard : (A.erase v₀).card ≤ k := by
        have h1 : (A.erase v₀).card = A.card - 1 := Finset.card_erase_of_mem hv₀_A
        have h2 : 1 ≤ A.card := Finset.card_pos.mpr ⟨v₀, hv₀_A⟩
        omega
      obtain ⟨hsub, hB_pres, hu_pres, hgood⟩ := ih (A.erase v₀) hcard
      refine ⟨hsub.trans (Finset.erase_subset v₀ A), ?_, ?_, hgood⟩
      · intro hBA
        exact hB_pres fun b hb => Finset.mem_erase.mpr ⟨fun heq => hv₀_nB (heq ▸ hb), hBA hb⟩
      · intro huA
        exact hu_pres (Finset.mem_erase.mpr ⟨hv₀_ne.symm, huA⟩)
    · simp only [h, ↓reduceDIte, TimeM.ret_pure]
      refine ⟨Finset.Subset.refl A, id, id, ?_⟩
      intro v hv
      have hnot : v ∉ bad := fun hmem => h ⟨v, hmem⟩
      simp only [bad, Finset.mem_filter, hv, true_and, Bool.not_eq_true',
        Bool.eq_false_iff, not_not] at hnot
      exact (isKDeltaGoodVertexBool_eq_true H 3 A v).mp hnot

private theorem cleanRemoveLoopTime_preserves_subset [LinearOrder V] (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] (B : Finset V) (u : V) (S A₀ : Finset V)
    (hinv : ∀ A, S ⊆ A → A ⊆ A₀ →
      ∀ v ∈ (S \ B).erase u, H.IsDeltaGoodVertex (3 * deltaParam) A v) :
    ∀ (fuel : ℕ) (A : Finset V), S ⊆ A → A ⊆ A₀ →
      S ⊆ (cleanRemoveLoopTime H B u fuel A).ret := by
  intro fuel
  induction fuel with
  | zero => intro A hSA _; simpa [cleanRemoveLoopTime] using hSA
  | succ k ih =>
    intro A hSA hAA₀
    simp only [cleanRemoveLoopTime, TimeM.ret_bind]
    set bad := ((A \ B).erase u).filter (fun v => !isKDeltaGoodVertexBool H 3 A v)
    by_cases h : bad.Nonempty
    · simp only [h, ↓reduceDIte]
      set v₀ := bad.min' h
      have hv₀_bad : v₀ ∈ bad := Finset.min'_mem bad h
      have hv₀_notS : v₀ ∉ S := by
        intro hv₀S
        have hmem := (Finset.mem_filter.mp hv₀_bad).1
        have hv₀_ne : v₀ ≠ u := (Finset.mem_erase.mp hmem).1
        have hv₀_nB : v₀ ∉ B := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmem).2).2
        have hgood := hinv A hSA hAA₀ v₀
          (Finset.mem_erase.mpr ⟨hv₀_ne, Finset.mem_sdiff.mpr ⟨hv₀S, hv₀_nB⟩⟩)
        have htrue := (isKDeltaGoodVertexBool_eq_true H 3 A v₀).mpr hgood
        have hfalse := (Finset.mem_filter.mp hv₀_bad).2
        simp [htrue] at hfalse
      refine ih (A.erase v₀) ?_ ((Finset.erase_subset v₀ A).trans hAA₀)
      intro w hwS
      exact Finset.mem_erase.mpr ⟨fun heq => hv₀_notS (heq ▸ hwS), hSA hwS⟩
    · simp only [h, ↓reduceDIte, TimeM.ret_pure]
      exact hSA

/-- Basic properties of `(C', C) = (cleanClusterTime H B u).ret` regardless of whether Step 2
succeeds or falls back to `({u}, {u})`. -/
theorem cleanClusterTime_basic [LinearOrder V] (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (u : V) :
    let res := (cleanClusterTime H B u).ret
    u ∈ res.1 ∧ res.1 ⊆ res.2 ∧
    (res.1 = {u} ∧ res.2 = {u} ∨
      B ⊆ res.1 ∧ res.1 ⊆ H.closedPosNeighbors u ∪ B ∧
      H.IsDeltaClean (3 * deltaParam) B res.1 ∧
      res.2 = res.1 ∪ cleanAddSet H res.1) := by
  simp only [cleanClusterTime, TimeM.ret_bind]
  set A₀ := H.closedPosNeighbors u ∪ B
  set A_fin := (cleanRemoveLoopTime H B u (Fintype.card V) A₀).ret
  have hspec := cleanRemoveLoopTime_spec H B u (Fintype.card V) A₀ (Finset.card_le_univ A₀)
  obtain ⟨hsub, hB_pres, hu_pres, hgood⟩ := hspec
  have hBA_fin : B ⊆ A_fin := hB_pres Finset.subset_union_right
  have huA_fin : u ∈ A_fin :=
    hu_pres (Finset.mem_union_left _ ((H.mem_closedPosNeighbors).mpr (Or.inl rfl)))
  by_cases hcond : isKDeltaGoodBadSetBool H 3 B A_fin && isKDeltaGoodVertexBool H 3 A_fin u
  · simp only [hcond, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
    simp only [Bool.and_eq_true, isKDeltaGoodBadSetBool_eq_true,
      isKDeltaGoodVertexBool_eq_true] at hcond
    have hclean : H.IsDeltaClean (3 * deltaParam) B A_fin := by
      rw [H.isDeltaClean_iff]
      refine Or.inr ⟨hBA_fin, ?_, hcond.1⟩
      intro v hv
      by_cases hvu : v = u
      · exact hvu ▸ hcond.2
      · exact hgood v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
    exact ⟨huA_fin, Finset.subset_union_left, Or.inr ⟨hBA_fin, hsub, hclean, trivial⟩⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
    exact ⟨Finset.mem_singleton_self u, Finset.Subset.refl {u}, Or.inl ⟨trivial, trivial⟩⟩

/-- If `(C', C) = (cleanClusterTime H B u).ret` satisfies `2 ≤ C'.card` or `B.Nonempty ∧ B ⊆ C'`
(when `u ∉ B`), then Step 2 succeeded, so `C'` is `3δ`-clean and `C = C' ∪ cleanAddSet H C'`. -/
theorem cleanClusterTime_nonfallback [LinearOrder V] (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B : Finset V} {u : V}
    (hgt : 2 ≤ (cleanClusterTime H B u).ret.1.card) :
    let res := (cleanClusterTime H B u).ret
    B ⊆ res.1 ∧ res.1 ⊆ H.closedPosNeighbors u ∪ B ∧
    H.IsDeltaClean (3 * deltaParam) B res.1 ∧
    res.2 = res.1 ∪ cleanAddSet H res.1 := by
  obtain ⟨_, _, hfb | hok⟩ := cleanClusterTime_basic H B u
  · exfalso
    rw [hfb.1, Finset.card_singleton] at hgt
    omega
  · exact hok

end CleanClusterDef

section StructuralLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upper bound on the added vertex set `V' \ C'`: if `C'` is nonempty and `3δ`-clean with
`B ⊆ C'` and `|B| ≤ δ |C'|`, then `|cleanAddSet H C' \ C'| ≤ (3δ / (1 - 10δ)) |C'|`. -/
theorem card_cleanAddSet_sdiff_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C' : Finset V}
    (hBC' : B ⊆ C') (hC'ne : C'.Nonempty) (hclean : H.IsDeltaClean (3 * deltaParam) B C')
    (hB_le : (B.card : ℝ) ≤ deltaParam * (C'.card : ℝ)) :
    ((cleanAddSet H C' \ C').card : ℝ) ≤
      (3 * deltaParam / (1 - 10 * deltaParam)) * (C'.card : ℝ) := by
  set Vadd := cleanAddSet H C' \ C'
  set G' := C' \ B
  have hgood := (H.isDeltaClean_of_subset hBC' hclean).1
  have hC'pos : (0 : ℝ) < (C'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC'ne)
  have hlow : (1 - 10 * deltaParam) * (C'.card : ℝ) * (Vadd.card : ℝ) ≤
      ((H.posEdgesBetween G' Vadd).card : ℝ) := by
    rw [H.card_posEdgesBetween_eq_sum_right, Nat.cast_sum]
    calc (1 - 10 * deltaParam) * (C'.card : ℝ) * (Vadd.card : ℝ)
        = ∑ _v ∈ Vadd, ((1 - 10 * deltaParam) * (C'.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Vadd, ((H.posNeighbors v ∩ G').card : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvadd := (mem_cleanAddSet H).mp (Finset.mem_sdiff.mp hv).1
          have hsub : H.posNeighbors v ∩ C' ⊆ (H.posNeighbors v ∩ G') ∪ B := by
            intro w hw
            simp only [G', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hw ⊢
            by_cases hwB : w ∈ B
            · exact Or.inr hwB
            · exact Or.inl ⟨hw.1, hw.2, hwB⟩
          have hcard : (H.posNeighbors v ∩ C').card ≤ (H.posNeighbors v ∩ G').card + B.card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hcardR : ((H.posNeighbors v ∩ C').card : ℝ) ≤
              ((H.posNeighbors v ∩ G').card : ℝ) + (B.card : ℝ) := by exact_mod_cast hcard
          linarith [hvadd.1]
  have hhigh : ((H.posEdgesBetween G' Vadd).card : ℝ) ≤
      (3 * deltaParam * (C'.card : ℝ)) * (C'.card : ℝ) := by
    rw [H.card_posEdgesBetween_eq_sum_left, Nat.cast_sum]
    have h1 : ∑ u ∈ G', ((H.posNeighbors u ∩ Vadd).card : ℝ) ≤
        ∑ _u ∈ G', (3 * deltaParam * (C'.card : ℝ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hsub : H.posNeighbors u ∩ Vadd ⊆ H.posNeighbors u \ C' := by
        intro w hw
        simp only [Vadd, Finset.mem_inter, Finset.mem_sdiff] at hw ⊢
        exact ⟨hw.1, hw.2.2⟩
      have hle : ((H.posNeighbors u ∩ Vadd).card : ℝ) ≤ ((H.posNeighbors u \ C').card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (hgood u hu).pos_le
    have hG'le : (G'.card : ℝ) ≤ (C'.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have hconst : ∑ _u ∈ G', (3 * deltaParam * (C'.card : ℝ)) =
        (G'.card : ℝ) * (3 * deltaParam * (C'.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcoeff_nn : 0 ≤ 3 * deltaParam * (C'.card : ℝ) := by
      rw [deltaParam_eq]; positivity
    have hmul := mul_le_mul_of_nonneg_right hG'le hcoeff_nn
    linarith
  have h10 : 0 < 1 - 10 * deltaParam := by norm_num [deltaParam_eq]
  have hcancel : (1 - 10 * deltaParam) * (Vadd.card : ℝ) ≤ 3 * deltaParam * (C'.card : ℝ) := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h10]
  linarith

/-- Whenever `C'` is nonempty and `3δ`-clean with `B ⊆ C'` and `|B| ≤ δ |C'|`, the augmented
cluster `C = C' ∪ cleanAddSet H C'` is `13δ`-clean. -/
theorem cleanCluster_isThirteenDeltaClean (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C' : Finset V}
    (hBC' : B ⊆ C') (hC'ne : C'.Nonempty) (hclean : H.IsDeltaClean (3 * deltaParam) B C')
    (hB_le : (B.card : ℝ) ≤ deltaParam * (C'.card : ℝ)) :
    H.IsDeltaClean (13 * deltaParam) B (C' ∪ cleanAddSet H C') := by
  set Vadd := cleanAddSet H C' \ C'
  set C := C' ∪ cleanAddSet H C'
  have hC_eq : C = C' ∪ Vadd := by
    ext w; simp [C, Vadd]
  have hBC : B ⊆ C := hBC'.trans Finset.subset_union_left
  have hC'leC : (C'.card : ℝ) ≤ (C.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_left
  have hVadd_le := card_cleanAddSet_sdiff_le H hBC' hC'ne hclean hB_le
  obtain ⟨hvg, hBg⟩ := H.isDeltaClean_of_subset hBC' hclean
  have hC'nn : (0 : ℝ) ≤ (C'.card : ℝ) := Nat.cast_nonneg _
  rw [H.isDeltaClean_iff]
  refine Or.inr ⟨hBC, ?_, ?_⟩
  · intro v hvCB
    have hvC : v ∈ C := (Finset.mem_sdiff.mp hvCB).1
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hvCB).2
    by_cases hvC' : v ∈ C'
    · have hvG' : v ∈ C' \ B := Finset.mem_sdiff.mpr ⟨hvC', hvB⟩
      refine ⟨?_, ?_⟩
      · have hsub : H.negNeighbors v ∩ C ⊆ (H.negNeighbors v ∩ C') ∪ Vadd := by
          intro w hw
          simp only [hC_eq, Finset.mem_inter, Finset.mem_union] at hw ⊢
          rcases hw.2 with hwC' | hwV
          · exact Or.inl ⟨hw.1, hwC'⟩
          · exact Or.inr hwV
        have hle : ((H.negNeighbors v ∩ C).card : ℝ) ≤
            ((H.negNeighbors v ∩ C').card : ℝ) + (Vadd.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h1 := (hvg v hvG').neg_le
        rw [deltaParam_eq] at h1 hVadd_le ⊢
        linarith
      · have hsub : H.posNeighbors v \ C ⊆ H.posNeighbors v \ C' :=
          Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
        have hle : ((H.posNeighbors v \ C).card : ℝ) ≤ ((H.posNeighbors v \ C').card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have h1 := (hvg v hvG').pos_le
        rw [deltaParam_eq] at h1 ⊢
        linarith
    · have hvV : v ∈ cleanAddSet H C' := (Finset.mem_union.mp hvC).resolve_left hvC'
      have hvadd := (mem_cleanAddSet H).mp hvV
      refine ⟨?_, ?_⟩
      · have hsub : H.negNeighbors v ∩ C ⊆ (H.negNeighbors v ∩ C') ∪ Vadd := by
          intro w hw
          simp only [hC_eq, Finset.mem_inter, Finset.mem_union] at hw ⊢
          rcases hw.2 with hwC' | hwV
          · exact Or.inl ⟨hw.1, hwC'⟩
          · exact Or.inr hwV
        have hle : ((H.negNeighbors v ∩ C).card : ℝ) ≤
            ((H.negNeighbors v ∩ C').card : ℝ) + (Vadd.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hdisj : Disjoint (H.negNeighbors v ∩ C') (H.posNeighbors v ∩ C') := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact H.not_neg_adj_of_pos ((H.mem_posNeighbors).mp (Finset.mem_inter.mp hw2).1)
            ((H.mem_negNeighbors).mp (Finset.mem_inter.mp hw1).1)
        have hsum_le : (H.negNeighbors v ∩ C').card + (H.posNeighbors v ∩ C').card ≤ C'.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card
            (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        have hsumR : ((H.negNeighbors v ∩ C').card : ℝ) + ((H.posNeighbors v ∩ C').card : ℝ) ≤
            (C'.card : ℝ) := by exact_mod_cast hsum_le
        have hnegC' : ((H.negNeighbors v ∩ C').card : ℝ) ≤ 9 * deltaParam * (C'.card : ℝ) := by
          linarith [hvadd.1]
        rw [deltaParam_eq] at hnegC' hVadd_le ⊢
        linarith
      · have hsub : H.posNeighbors v \ C ⊆ H.posNeighbors v \ C' :=
          Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
        have hle : ((H.posNeighbors v \ C).card : ℝ) ≤ ((H.posNeighbors v \ C').card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have h1 := hvadd.2
        rw [deltaParam_eq] at h1 ⊢
        linarith
  · refine ⟨?_, ?_⟩
    · have hsub : C \ B ⊆ (C' \ B) ∪ Vadd := by
        intro w hw
        simp only [hC_eq, Finset.mem_sdiff, Finset.mem_union] at hw ⊢
        rcases hw.1 with hwC' | hwV
        · exact Or.inl ⟨hwC', hw.2⟩
        · exact Or.inr hwV
      have hle : (H.negEdgesBetween B (C \ B)).card ≤
          (H.negEdgesBetween B (C' \ B)).card + B.card * Vadd.card := by
        calc (H.negEdgesBetween B (C \ B)).card
            ≤ (H.negEdgesBetween B ((C' \ B) ∪ Vadd)).card :=
              H.card_negEdgesBetween_mono (Finset.Subset.refl B) hsub
          _ ≤ (H.negEdgesBetween B (C' \ B)).card + (H.negEdgesBetween B Vadd).card :=
              H.card_negEdgesBetween_union_right_le B (C' \ B) Vadd
          _ ≤ (H.negEdgesBetween B (C' \ B)).card + B.card * Vadd.card :=
              Nat.add_le_add_left (H.card_negEdgesBetween_le B Vadd) _
      have hleR : ((H.negEdgesBetween B (C \ B)).card : ℝ) ≤
          ((H.negEdgesBetween B (C' \ B)).card : ℝ) + (B.card : ℝ) * (Vadd.card : ℝ) := by
        exact_mod_cast hle
      have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      have hBmul : (B.card : ℝ) * (Vadd.card : ℝ) ≤
          (B.card : ℝ) * ((3 * deltaParam / (1 - 10 * deltaParam)) * (C'.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hVadd_le hBnn
      have hBC'mul : (B.card : ℝ) * (C'.card : ℝ) ≤ (B.card : ℝ) * (C.card : ℝ) :=
        mul_le_mul_of_nonneg_left hC'leC hBnn
      have h1 := hBg.neg_le
      have hBC'nn : (0 : ℝ) ≤ (B.card : ℝ) * (C'.card : ℝ) := mul_nonneg hBnn hC'nn
      rw [deltaParam_eq] at h1 hBmul ⊢
      nlinarith
    · have hsub : (Finset.univ \ C) \ B ⊆ (Finset.univ \ C') \ B :=
        Finset.sdiff_subset_sdiff
          (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left)
          (Finset.Subset.refl B)
      have hle : ((H.posEdgesBetween B ((Finset.univ \ C) \ B)).card : ℝ) ≤
          ((H.posEdgesBetween B ((Finset.univ \ C') \ B)).card : ℝ) := by
        exact_mod_cast H.card_posEdgesBetween_mono (Finset.Subset.refl B) hsub
      have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      have hBC'mul : (B.card : ℝ) * (C'.card : ℝ) ≤ (B.card : ℝ) * (C.card : ℝ) :=
        mul_le_mul_of_nonneg_left hC'leC hBnn
      have h1 := hBg.pos_le
      have hBC'nn : (0 : ℝ) ≤ (B.card : ℝ) * (C'.card : ℝ) := mul_nonneg hBnn hC'nn
      rw [deltaParam_eq] at h1 ⊢
      nlinarith

/-- If a good vertex `w` is `α₁`-good w.r.t. `A₁` and `α₂`-good w.r.t. `A₂` in a `B`-good-complete
graph `H`, then `|(A₁ \ B) \ A₂| ≤ α₁ |A₁| + α₂ |A₂|`. -/
private theorem card_good_sdiff_le_of_common_good (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B A₁ A₂ : Finset V} {α₁ α₂ : ℝ} {w : V}
    (hH : H.IsGoodComplete B) (hwB : w ∉ B) (_hwA₁ : w ∈ A₁) (hwA₂ : w ∈ A₂)
    (hg₁ : H.IsDeltaGoodVertex α₁ A₁ w) (hg₂ : H.IsDeltaGoodVertex α₂ A₂ w) :
    (((A₁ \ B) \ A₂).card : ℝ) ≤ α₁ * (A₁.card : ℝ) + α₂ * (A₂.card : ℝ) := by
  have hsub : (A₁ \ B) \ A₂ ⊆ (H.negNeighbors w ∩ A₁) ∪ (H.posNeighbors w \ A₂) := by
    intro z hz
    have hz1 := Finset.mem_sdiff.mp hz
    have hz2 := Finset.mem_sdiff.mp hz1.1
    have hzw : w ≠ z := fun h => hz1.2 (h ▸ hwA₂)
    rcases hH.good_adj w z hwB hz2.2 hzw with hpos | hneg
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨(H.mem_posNeighbors).mpr hpos, hz1.2⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hneg, hz2.1⟩)
  have hle : ((A₁ \ B) \ A₂).card ≤
      (H.negNeighbors w ∩ A₁).card + (H.posNeighbors w \ A₂).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hleR : (((A₁ \ B) \ A₂).card : ℝ) ≤
      ((H.negNeighbors w ∩ A₁).card : ℝ) + ((H.posNeighbors w \ A₂).card : ℝ) := by
    exact_mod_cast hle
  linarith [hg₁.neg_le, hg₂.pos_le]

/-- If `C'` is `3δ`-clean with `B ⊆ C'`, `|B| ≤ δ |C'|`, and `D` is `δ`-clean with `2 ≤ D.card`,
`(D \ B).Nonempty`, `Disjoint D B ∨ B ⊆ D`, then `Disjoint C' (D \ B)` implies
`Disjoint (C' ∪ cleanAddSet H C') (D \ B)`. -/
private theorem cleanCluster_disjoint_of_clean_inter_empty (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C' D : Finset V}
    (hH : H.IsGoodComplete B) (hC'ne : C'.Nonempty)
    (hB_le : (B.card : ℝ) ≤ deltaParam * (C'.card : ℝ))
    (hD_card : 2 ≤ D.card) (hD_clean : H.IsDeltaClean deltaParam B D)
    (hdisj : Disjoint C' (D \ B)) :
    Disjoint (C' ∪ cleanAddSet H C') (D \ B) := by
  rw [Finset.disjoint_left]
  intro w hwC hwDB
  have hwD : w ∈ D := (Finset.mem_sdiff.mp hwDB).1
  have hwB : w ∉ B := (Finset.mem_sdiff.mp hwDB).2
  have hw_notC' : w ∉ C' := Finset.disjoint_right.mp hdisj hwDB
  have hwV : w ∈ cleanAddSet H C' := (Finset.mem_union.mp hwC).resolve_left hw_notC'
  have hwadd := (mem_cleanAddSet H).mp hwV
  have hwgD : H.IsDeltaGoodVertex deltaParam D w := by
    rcases (H.isDeltaClean_iff deltaParam B D).mp hD_clean with ⟨_, hg⟩ | ⟨_, hg, _⟩
    · exact hg w hwD
    · exact hg w hwDB
  -- Lower bound `|D|` from `|N^+(w) ∩ C'| ≤ |B| + |N^+(w) \ D|`.
  have hpos_sub : H.posNeighbors w ∩ C' ⊆ B ∪ (H.posNeighbors w \ D) := by
    intro z hz
    simp only [Finset.mem_inter] at hz
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hzB : z ∈ B
    · exact Or.inl hzB
    · refine Or.inr ⟨hz.1, fun hzD => ?_⟩
      exact Finset.disjoint_left.mp hdisj hz.2 (Finset.mem_sdiff.mpr ⟨hzD, hzB⟩)
  have hpos_le : ((H.posNeighbors w ∩ C').card : ℝ) ≤
      (B.card : ℝ) + ((H.posNeighbors w \ D).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hpos_sub).trans (Finset.card_union_le _ _)
  have hlowD : (1 - 10 * deltaParam) * (C'.card : ℝ) ≤ deltaParam * (D.card : ℝ) := by
    linarith [hwadd.1, hwgD.pos_le]
  -- Upper bound `|D|` via `D ⊆ B ∪ {w} ∪ (N^+(w) \ C') ∪ (N^-(w) ∩ D)`.
  have hD_sub : D ⊆ (B ∪ {w}) ∪ ((H.posNeighbors w \ C') ∪ (H.negNeighbors w ∩ D)) := by
    intro z hzD
    by_cases hzB : z ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzB)
    by_cases hzw : z = w
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hzw))
    have hz_notC' : z ∉ C' := Finset.disjoint_right.mp hdisj (Finset.mem_sdiff.mpr ⟨hzD, hzB⟩)
    rcases hH.good_adj w z hwB hzB (Ne.symm hzw) with hpos | hneg
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨(H.mem_posNeighbors).mpr hpos, hz_notC'⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hneg, hzD⟩))
  have hD_le : D.card ≤
      B.card + 1 + (H.posNeighbors w \ C').card + (H.negNeighbors w ∩ D).card := by
    calc D.card
        ≤ ((B ∪ {w}) ∪ ((H.posNeighbors w \ C') ∪ (H.negNeighbors w ∩ D))).card :=
          Finset.card_le_card hD_sub
      _ ≤ (B ∪ {w}).card + ((H.posNeighbors w \ C') ∪ (H.negNeighbors w ∩ D)).card :=
          Finset.card_union_le _ _
      _ ≤ (B.card + ({w} : Finset V).card) +
            ((H.posNeighbors w \ C').card + (H.negNeighbors w ∩ D).card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ = B.card + 1 + (H.posNeighbors w \ C').card + (H.negNeighbors w ∩ D).card := by
          rw [Finset.card_singleton]; omega
  have hD_leR : (D.card : ℝ) ≤ (B.card : ℝ) + 1 + ((H.posNeighbors w \ C').card : ℝ) +
      ((H.negNeighbors w ∩ D).card : ℝ) := by exact_mod_cast hD_le
  have hD2 : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD_card
  have hC'pos : (0 : ℝ) < (C'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC'ne)
  have h1 := hwadd.2
  have h2 := hwgD.neg_le
  rw [deltaParam_eq] at hlowD hB_le h1 h2
  nlinarith

/-- If `C'` is `3δ`-clean (`B ⊆ C'`, `|B| ≤ δ |C'|`, and `B = ∅ ∨ 23 ≤ C'.card`) and meets
`D \ B` for a `δ`-clean cluster `D`, then `|C' ∩ (D \ B)| > |C'| / 2` and
`D ⊆ C' ∪ cleanAddSet H C'`. -/
private theorem cleanCluster_subset_of_clean_inter_nonempty (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C' D : Finset V}
    (hH : H.IsGoodComplete B) (hBC' : B ⊆ C')
    (hC'_clean : H.IsDeltaClean (3 * deltaParam) B C')
    (hB_le : (B.card : ℝ) ≤ deltaParam * (C'.card : ℝ))
    (hB_or_large : B = ∅ ∨ 23 ≤ C'.card)
    (hD_clean : H.IsDeltaClean deltaParam B D)
    (hinter : (C' ∩ (D \ B)).Nonempty) :
    (C'.card : ℝ) / 2 < ((C' ∩ (D \ B)).card : ℝ) ∧ D ⊆ C' ∪ cleanAddSet H C' := by
  obtain ⟨w, hw⟩ := hinter
  have hwC' : w ∈ C' := (Finset.mem_inter.mp hw).1
  have hwDB : w ∈ D \ B := (Finset.mem_inter.mp hw).2
  have hwD : w ∈ D := (Finset.mem_sdiff.mp hwDB).1
  have hwB : w ∉ B := (Finset.mem_sdiff.mp hwDB).2
  have hw_gC' : H.IsDeltaGoodVertex (3 * deltaParam) C' w :=
    (H.isDeltaClean_of_subset hBC' hC'_clean).1 w (Finset.mem_sdiff.mpr ⟨hwC', hwB⟩)
  have hw_gD : H.IsDeltaGoodVertex deltaParam D w := by
    rcases (H.isDeltaClean_iff deltaParam B D).mp hD_clean with ⟨_, hg⟩ | ⟨_, hg, _⟩
    · exact hg w hwD
    · exact hg w hwDB
  have hsdiff1 : (((C' \ B) \ D).card : ℝ) ≤
      3 * deltaParam * (C'.card : ℝ) + deltaParam * (D.card : ℝ) :=
    card_good_sdiff_le_of_common_good H hH hwB hwC' hwD hw_gC' hw_gD
  have hsdiff2 : (((D \ B) \ C').card : ℝ) ≤
      deltaParam * (D.card : ℝ) + 3 * deltaParam * (C'.card : ℝ) :=
    card_good_sdiff_le_of_common_good H hH hwB hwD hwC' hw_gD hw_gC'
  have hC'_split : (C' \ B).card = (C' ∩ (D \ B)).card + ((C' \ B) \ D).card := by
    have hinter_eq : (C' \ B) ∩ D = C' ∩ (D \ B) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    calc (C' \ B).card
        = (((C' \ B) \ D) ∪ ((C' \ B) ∩ D)).card := by rw [Finset.sdiff_union_inter]
      _ = ((C' \ B) \ D).card + ((C' \ B) ∩ D).card :=
          Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (C' \ B) D)
      _ = (C' ∩ (D \ B)).card + ((C' \ B) \ D).card := by rw [hinter_eq, add_comm]
  have hD_split : (D \ B).card = (C' ∩ (D \ B)).card + ((D \ B) \ C').card := by
    calc (D \ B).card
        = (((D \ B) \ C') ∪ ((D \ B) ∩ C')).card := by rw [Finset.sdiff_union_inter]
      _ = ((D \ B) \ C').card + ((D \ B) ∩ C').card :=
          Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (D \ B) C')
      _ = (C' ∩ (D \ B)).card + ((D \ B) \ C').card := by rw [Finset.inter_comm, add_comm]
  have hC'B_card : (C' \ B).card + B.card = C'.card := Finset.card_sdiff_add_card_eq_card hBC'
  have hDB_le : (D.card : ℝ) ≤ ((D \ B).card : ℝ) + (B.card : ℝ) := by
    have h1 : D ⊆ (D \ B) ∪ B := by
      intro z hz; by_cases hzB : z ∈ B <;> simp [Finset.mem_union, hz, hzB]
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have hinter_le_C' : ((C' ∩ (D \ B)).card : ℝ) ≤ (C'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hinter_le_D : ((C' ∩ (D \ B)).card : ℝ) ≤ (D.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right.trans Finset.sdiff_subset)
  have hC'splitR : ((C' \ B).card : ℝ) = ((C' ∩ (D \ B)).card : ℝ) + (((C' \ B) \ D).card : ℝ) := by
    exact_mod_cast hC'_split
  have hDsplitR : ((D \ B).card : ℝ) = ((C' ∩ (D \ B)).card : ℝ) + (((D \ B) \ C').card : ℝ) := by
    exact_mod_cast hD_split
  have hC'B_R : ((C' \ B).card : ℝ) + (B.card : ℝ) = (C'.card : ℝ) := by exact_mod_cast hC'B_card
  have hC'pos : (0 : ℝ) < (C'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hwC'⟩)
  have hD_le_C' : (D.card : ℝ) ≤ (69 / 64 : ℝ) * (C'.card : ℝ) := by
    rw [deltaParam_eq] at hsdiff2 hB_le
    linarith
  have hinter_gt_half : (C'.card : ℝ) / 2 < ((C' ∩ (D \ B)).card : ℝ) := by
    rw [deltaParam_eq] at hsdiff1 hB_le
    linarith
  refine ⟨hinter_gt_half, ?_⟩
  intro v hvD
  by_cases hvB : v ∈ B
  · exact Finset.mem_union_left _ (hBC' hvB)
  have hvDB : v ∈ D \ B := Finset.mem_sdiff.mpr ⟨hvD, hvB⟩
  have hvgD : H.IsDeltaGoodVertex deltaParam D v := by
    rcases (H.isDeltaClean_iff deltaParam B D).mp hD_clean with ⟨_, hg⟩ | ⟨_, hg, _⟩
    · exact hg v hvD
    · exact hg v hvDB
  by_cases hsmall : B = ∅ ∧ C'.card ≤ 21
  · -- Exact isolated positive clique case: `D = C'`.
    obtain ⟨hBe, hC'21⟩ := hsmall
    have hD_lt65 : D.card < 65 := by
      have hC'R : (C'.card : ℝ) ≤ 21 := by exact_mod_cast hC'21
      have hDR : (D.card : ℝ) < 65 := by linarith
      exact_mod_cast hDR
    have hnegD0 : (H.negNeighbors w ∩ D).card = 0 := by
      have h1 := hw_gD.neg_le
      rw [deltaParam_eq] at h1
      have hDR : (D.card : ℝ) < 65 := by exact_mod_cast hD_lt65
      have hlt : ((H.negNeighbors w ∩ D).card : ℝ) < 1 := by linarith
      have hltN : (H.negNeighbors w ∩ D).card < 1 := by exact_mod_cast hlt
      omega
    have hposC'0 : (H.posNeighbors w \ C').card = 0 := by
      have h1 := hw_gC'.pos_le
      rw [deltaParam_eq] at h1
      have hC'R : (C'.card : ℝ) ≤ 21 := by exact_mod_cast hC'21
      have hlt : ((H.posNeighbors w \ C').card : ℝ) < 1 := by linarith
      have hltN : (H.posNeighbors w \ C').card < 1 := by exact_mod_cast hlt
      omega
    by_cases hvw : v = w
    · exact Finset.mem_union_left _ (hvw ▸ hwC')
    · rcases hH.good_adj w v hwB hvB (Ne.symm hvw) with hpos | hneg
      · by_contra hv_not_in
        have hv_notC' : v ∉ C' := fun h => hv_not_in (Finset.mem_union_left _ h)
        have hmem : v ∈ H.posNeighbors w \ C' :=
          Finset.mem_sdiff.mpr ⟨(H.mem_posNeighbors).mpr hpos, hv_notC'⟩
        have hpos_card := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      · exfalso
        have hmem : v ∈ H.negNeighbors w ∩ D :=
          Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hneg, hvD⟩
        have hpos_card := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
  · -- General case: show `v ∈ cleanAddSet H C'`.
    refine Finset.mem_union_right _ ((mem_cleanAddSet H).mpr ⟨?_, ?_⟩)
    · have hsub : C' ∩ (D \ B) ⊆ (H.posNeighbors v ∩ C') ∪ ((H.negNeighbors v ∩ D) ∪ {v}) := by
        intro z hz
        have hzC' := (Finset.mem_inter.mp hz).1
        have hzDB := (Finset.mem_inter.mp hz).2
        have hzD := (Finset.mem_sdiff.mp hzDB).1
        have hzB := (Finset.mem_sdiff.mp hzDB).2
        by_cases hzv : z = v
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hzv))
        · rcases hH.good_adj v z hvB hzB (Ne.symm hzv) with hpos | hneg
          · exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨(H.mem_posNeighbors).mpr hpos, hzC'⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hneg, hzD⟩))
      have hcard : (C' ∩ (D \ B)).card ≤
          (H.posNeighbors v ∩ C').card + (H.negNeighbors v ∩ D).card + 1 := by
        calc (C' ∩ (D \ B)).card
            ≤ ((H.posNeighbors v ∩ C') ∪ ((H.negNeighbors v ∩ D) ∪ {v})).card :=
              Finset.card_le_card hsub
          _ ≤ (H.posNeighbors v ∩ C').card + ((H.negNeighbors v ∩ D) ∪ {v}).card :=
              Finset.card_union_le _ _
          _ ≤ (H.posNeighbors v ∩ C').card +
                ((H.negNeighbors v ∩ D).card + ({v} : Finset V).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = (H.posNeighbors v ∩ C').card + (H.negNeighbors v ∩ D).card + 1 := by
              rw [Finset.card_singleton]; omega
      have hcardR : ((C' ∩ (D \ B)).card : ℝ) ≤
          ((H.posNeighbors v ∩ C').card : ℝ) + ((H.negNeighbors v ∩ D).card : ℝ) + 1 := by
        exact_mod_cast hcard
      have hneg_v := hvgD.neg_le
      rcases hB_or_large with hBe | h23
      · have h22 : 22 ≤ C'.card := by
          by_contra hlt; exact hsmall ⟨hBe, by omega⟩
        have hB0 : (B.card : ℝ) = 0 := by simp [hBe]
        have h22R : (22 : ℝ) ≤ (C'.card : ℝ) := by exact_mod_cast h22
        rw [deltaParam_eq] at hsdiff1 hneg_v ⊢
        linarith
      · have h23R : (23 : ℝ) ≤ (C'.card : ℝ) := by exact_mod_cast h23
        rw [deltaParam_eq] at hsdiff1 hneg_v hB_le ⊢
        linarith
    · have hsub : H.posNeighbors v \ C' ⊆ (H.posNeighbors v \ D) ∪ ((D \ B) \ C') := by
        intro z hz
        simp only [Finset.mem_union, Finset.mem_sdiff] at hz ⊢
        by_cases hzD : z ∈ D
        · exact Or.inr ⟨⟨hzD, fun hzB => hz.2 (hBC' hzB)⟩, hz.2⟩
        · exact Or.inl ⟨hz.1, hzD⟩
      have hcard : ((H.posNeighbors v \ C').card : ℝ) ≤
          ((H.posNeighbors v \ D).card : ℝ) + (((D \ B) \ C').card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hpos_v := hvgD.pos_le
      rw [deltaParam_eq] at hsdiff2 hpos_v ⊢
      linarith

end StructuralLemmas

section Lemma4

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Core engine for Lemma 4 (`lem:existx`) and its `B = ∅` counterpart:
given a `δ`-clean cluster `C_B' ⊇ B` with `|B| ≤ (δ / 2) |C_B'|`, `B = ∅ ∨ 65 ≤ C_B'.card`,
and a good vertex `x ∈ C_B' \ B`, `(C', C) = (cleanClusterTime H B x).ret` satisfies `B ∪ {x} ⊆ C'`,
`(1 - δ)|C_B'| ≤ |C'|`, `C` is `13δ`-clean, `C_B' ⊆ C`, and `Disjoint C D` for every other
`δ`-clean cluster `D` disjoint from `C_B'` and `B` with `2 ≤ D.card`. -/
private theorem cleanCluster_spec_core (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C_B' : Finset V} {x : V}
    (hH : H.IsGoodComplete B) (hBC : B ⊆ C_B') (hclean : H.IsDeltaClean deltaParam B C_B')
    (hxC : x ∈ C_B') (hxB : x ∉ B)
    (hB_small : (B.card : ℝ) ≤ (deltaParam / 2) * (C_B'.card : ℝ))
    (hB_or_large : B = ∅ ∨ 65 ≤ C_B'.card) :
    let res := (cleanClusterTime H B x).ret
    B ⊆ res.1 ∧ x ∈ res.1 ∧
    (1 - deltaParam) * (C_B'.card : ℝ) ≤ (res.1.card : ℝ) ∧
    H.IsDeltaClean (3 * deltaParam) B res.1 ∧
    res.2 = res.1 ∪ cleanAddSet H res.1 ∧
    H.IsDeltaClean (13 * deltaParam) B res.2 ∧
    C_B' ⊆ res.2 ∧
    ∀ D : Finset V, Disjoint C_B' D → Disjoint D B → 2 ≤ D.card →
      H.IsDeltaClean deltaParam B D → Disjoint res.2 D := by
  obtain ⟨hvg, hBg⟩ := H.isDeltaClean_of_subset hBC hclean
  have hxG : x ∈ C_B' \ B := Finset.mem_sdiff.mpr ⟨hxC, hxB⟩
  set A₀ := H.closedPosNeighbors x ∪ B
  set S := A₀ ∩ C_B'
  have hC_sdiff_A₀ : ((C_B' \ A₀).card : ℝ) ≤ deltaParam * (C_B'.card : ℝ) := by
    have hsub : C_B' \ A₀ ⊆ H.negNeighbors x ∩ C_B' := by
      intro w hw
      have hwC := (Finset.mem_sdiff.mp hw).1
      have hwA₀ := (Finset.mem_sdiff.mp hw).2
      have hwB : w ∉ B := fun h => hwA₀ (Finset.mem_union_right _ h)
      have hwx : x ≠ w := fun h =>
        hwA₀ (Finset.mem_union_left _ ((H.mem_closedPosNeighbors).mpr (Or.inl h.symm)))
      have hnotpos : ¬ H.pos.Adj x w := fun h =>
        hwA₀ (Finset.mem_union_left _ ((H.mem_closedPosNeighbors).mpr (Or.inr h)))
      rcases hH.good_adj x w hxB hwB hwx with hp | hn
      · exact absurd hp hnotpos
      · exact Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hn, hwC⟩
    have hle : ((C_B' \ A₀).card : ℝ) ≤ ((H.negNeighbors x ∩ C_B').card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (hvg x hxG).neg_le
  have hA₀_sdiff_C : ((A₀ \ C_B').card : ℝ) ≤ deltaParam * (C_B'.card : ℝ) := by
    have hsub : A₀ \ C_B' ⊆ H.posNeighbors x \ C_B' := by
      intro w hw
      have hwA₀ := (Finset.mem_sdiff.mp hw).1
      have hwC := (Finset.mem_sdiff.mp hw).2
      have hw_cl : w ∈ H.closedPosNeighbors x :=
        (Finset.mem_union.mp hwA₀).resolve_right (fun h => hwC (hBC h))
      rcases (H.mem_closedPosNeighbors).mp hw_cl with rfl | hpos
      · exact absurd hxC hwC
      · exact Finset.mem_sdiff.mpr ⟨(H.mem_posNeighbors).mpr hpos, hwC⟩
    have hle : ((A₀ \ C_B').card : ℝ) ≤ ((H.posNeighbors x \ C_B').card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (hvg x hxG).pos_le
  -- Every `A` with `S ⊆ A ⊆ A₀` keeps all of `S \ B` and `B` `3δ`-good w.r.t. `A`.
  have hA_size : ∀ A : Finset V, S ⊆ A → A ⊆ A₀ →
      (1 - deltaParam) * (C_B'.card : ℝ) ≤ (A.card : ℝ) ∧
      ((A \ C_B').card : ℝ) ≤ deltaParam * (C_B'.card : ℝ) ∧
      ((C_B' \ A).card : ℝ) ≤ deltaParam * (C_B'.card : ℝ) := by
    intro A hSA hAA₀
    have hS_card : (C_B' \ A₀).card + S.card = C_B'.card := by
      calc (C_B' \ A₀).card + S.card
          = (C_B' \ A₀).card + (C_B' ∩ A₀).card := by rw [Finset.inter_comm]
        _ = ((C_B' \ A₀) ∪ (C_B' ∩ A₀)).card :=
            (Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter C_B' A₀)).symm
        _ = C_B'.card := by rw [Finset.sdiff_union_inter]
    have hSA_card : (S.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hSA
    have hS_cardR : ((C_B' \ A₀).card : ℝ) + (S.card : ℝ) = (C_B'.card : ℝ) := by
      exact_mod_cast hS_card
    refine ⟨by linarith, ?_, ?_⟩
    · have hle : ((A \ C_B').card : ℝ) ≤ ((A₀ \ C_B').card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff hAA₀ (Finset.Subset.refl _))
      exact hle.trans hA₀_sdiff_C
    · have hsub : C_B' \ A ⊆ C_B' \ A₀ := by
        intro w hw
        have hwC := (Finset.mem_sdiff.mp hw).1
        have hwA := (Finset.mem_sdiff.mp hw).2
        exact Finset.mem_sdiff.mpr ⟨hwC, fun hwA₀ => hwA (hSA (Finset.mem_inter.mpr ⟨hwA₀, hwC⟩))⟩
      have hle : ((C_B' \ A).card : ℝ) ≤ ((C_B' \ A₀).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans hC_sdiff_A₀
  have hS_good : ∀ A : Finset V, S ⊆ A → A ⊆ A₀ →
      ∀ v ∈ S \ B, H.IsDeltaGoodVertex (3 * deltaParam) A v := by
    intro A hSA hAA₀ v hv
    obtain ⟨hAge, hAC, hCA⟩ := hA_size A hSA hAA₀
    have hvC : v ∈ C_B' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    have hvgv := hvg v (Finset.mem_sdiff.mpr ⟨hvC, hvB⟩)
    have hCnn : (0 : ℝ) ≤ (C_B'.card : ℝ) := Nat.cast_nonneg _
    refine ⟨?_, ?_⟩
    · have hsub : H.negNeighbors v ∩ A ⊆ (H.negNeighbors v ∩ C_B') ∪ (A \ C_B') := by
        intro w hw; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hw ⊢
        by_cases hwC : w ∈ C_B'
        · exact Or.inl ⟨hw.1, hwC⟩
        · exact Or.inr ⟨hw.2, hwC⟩
      have hle : ((H.negNeighbors v ∩ A).card : ℝ) ≤
          ((H.negNeighbors v ∩ C_B').card : ℝ) + ((A \ C_B').card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 := hvgv.neg_le
      rw [deltaParam_eq] at h1 hAge hAC ⊢
      linarith
    · have hsub : H.posNeighbors v \ A ⊆ (H.posNeighbors v \ C_B') ∪ (C_B' \ A) := by
        intro w hw; simp only [Finset.mem_union, Finset.mem_sdiff] at hw ⊢
        by_cases hwC : w ∈ C_B'
        · exact Or.inr ⟨hwC, hw.2⟩
        · exact Or.inl ⟨hw.1, hwC⟩
      have hle : ((H.posNeighbors v \ A).card : ℝ) ≤
          ((H.posNeighbors v \ C_B').card : ℝ) + ((C_B' \ A).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 := hvgv.pos_le
      rw [deltaParam_eq] at h1 hAge hCA ⊢
      linarith
  have hB_good_A : ∀ A : Finset V, S ⊆ A → A ⊆ A₀ → H.IsDeltaGoodBadSet (3 * deltaParam) B A := by
    intro A hSA hAA₀
    obtain ⟨hAge, hAC, hCA⟩ := hA_size A hSA hAA₀
    have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
    have hCnn : (0 : ℝ) ≤ (C_B'.card : ℝ) := Nat.cast_nonneg _
    refine ⟨?_, ?_⟩
    · have hsub : A \ B ⊆ (C_B' \ B) ∪ (A \ C_B') := by
        intro w hw; simp only [Finset.mem_union, Finset.mem_sdiff] at hw ⊢
        by_cases hwC : w ∈ C_B'
        · exact Or.inl ⟨hwC, hw.2⟩
        · exact Or.inr ⟨hw.1, hwC⟩
      have hle : (H.negEdgesBetween B (A \ B)).card ≤
          (H.negEdgesBetween B (C_B' \ B)).card + B.card * (A \ C_B').card := by
        calc (H.negEdgesBetween B (A \ B)).card
            ≤ (H.negEdgesBetween B ((C_B' \ B) ∪ (A \ C_B'))).card :=
              H.card_negEdgesBetween_mono (Finset.Subset.refl B) hsub
          _ ≤ (H.negEdgesBetween B (C_B' \ B)).card + (H.negEdgesBetween B (A \ C_B')).card :=
              H.card_negEdgesBetween_union_right_le B _ _
          _ ≤ (H.negEdgesBetween B (C_B' \ B)).card + B.card * (A \ C_B').card :=
              Nat.add_le_add_left (H.card_negEdgesBetween_le B _) _
      have hleR : ((H.negEdgesBetween B (A \ B)).card : ℝ) ≤
          ((H.negEdgesBetween B (C_B' \ B)).card : ℝ) + (B.card : ℝ) * ((A \ C_B').card : ℝ) := by
        exact_mod_cast hle
      have h1 := hBg.neg_le
      have hmul1 : (B.card : ℝ) * ((A \ C_B').card : ℝ) ≤
          (B.card : ℝ) * (deltaParam * (C_B'.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hAC hBnn
      have hmul2 : (B.card : ℝ) * ((1 - deltaParam) * (C_B'.card : ℝ)) ≤
          (B.card : ℝ) * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_left hAge hBnn
      rw [deltaParam_eq] at h1 hmul1 hmul2 ⊢
      nlinarith
    · have hsub : (Finset.univ \ A) \ B ⊆ ((Finset.univ \ C_B') \ B) ∪ (C_B' \ A) := by
        intro w hw
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at hw ⊢
        by_cases hwC : w ∈ C_B'
        · exact Or.inr ⟨hwC, hw.1⟩
        · exact Or.inl ⟨hwC, hw.2⟩
      have hle : (H.posEdgesBetween B ((Finset.univ \ A) \ B)).card ≤
          (H.posEdgesBetween B ((Finset.univ \ C_B') \ B)).card + B.card * (C_B' \ A).card := by
        calc (H.posEdgesBetween B ((Finset.univ \ A) \ B)).card
            ≤ (H.posEdgesBetween B (((Finset.univ \ C_B') \ B) ∪ (C_B' \ A))).card :=
              H.card_posEdgesBetween_mono (Finset.Subset.refl B) hsub
          _ ≤ (H.posEdgesBetween B ((Finset.univ \ C_B') \ B)).card +
                (H.posEdgesBetween B (C_B' \ A)).card :=
              H.card_posEdgesBetween_union_right_le B _ _
          _ ≤ (H.posEdgesBetween B ((Finset.univ \ C_B') \ B)).card + B.card * (C_B' \ A).card :=
              Nat.add_le_add_left (H.card_posEdgesBetween_le B _) _
      have hleR : ((H.posEdgesBetween B ((Finset.univ \ A) \ B)).card : ℝ) ≤
          ((H.posEdgesBetween B ((Finset.univ \ C_B') \ B)).card : ℝ) +
          (B.card : ℝ) * ((C_B' \ A).card : ℝ) := by exact_mod_cast hle
      have h1 := hBg.pos_le
      have hmul1 : (B.card : ℝ) * ((C_B' \ A).card : ℝ) ≤
          (B.card : ℝ) * (deltaParam * (C_B'.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hCA hBnn
      have hmul2 : (B.card : ℝ) * ((1 - deltaParam) * (C_B'.card : ℝ)) ≤
          (B.card : ℝ) * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_left hAge hBnn
      rw [deltaParam_eq] at h1 hmul1 hmul2 ⊢
      nlinarith
  -- Run the removal loop and establish Step 2 succeeds with `S ⊆ A_fin ⊆ A₀`.
  set A_fin := (cleanRemoveLoopTime H B x (Fintype.card V) A₀).ret
  have hS_Afin : S ⊆ A_fin :=
    cleanRemoveLoopTime_preserves_subset H B x S A₀
      (fun A hSA hAA₀ v hv => hS_good A hSA hAA₀ v (Finset.mem_erase.mp hv).2)
      (Fintype.card V) A₀ Finset.inter_subset_left (Finset.Subset.refl A₀)
  obtain ⟨hAfin_A₀, hB_pres, hx_pres, hgood_fin⟩ :=
    cleanRemoveLoopTime_spec H B x (Fintype.card V) A₀ (Finset.card_le_univ A₀)
  have hBAfin : B ⊆ A_fin := hB_pres Finset.subset_union_right
  have hxAfin : x ∈ A_fin :=
    hx_pres (Finset.mem_union_left _ ((H.mem_closedPosNeighbors).mpr (Or.inl rfl)))
  have hxS : x ∈ S := Finset.mem_inter.mpr
    ⟨Finset.mem_union_left _ ((H.mem_closedPosNeighbors).mpr (Or.inl rfl)), hxC⟩
  have hx_3good : H.IsDeltaGoodVertex (3 * deltaParam) A_fin x :=
    hS_good A_fin hS_Afin hAfin_A₀ x (Finset.mem_sdiff.mpr ⟨hxS, hxB⟩)
  have hB_3good : H.IsDeltaGoodBadSet (3 * deltaParam) B A_fin :=
    hB_good_A A_fin hS_Afin hAfin_A₀
  have hcond :
      (isKDeltaGoodBadSetBool H 3 B A_fin && isKDeltaGoodVertexBool H 3 A_fin x) = true := by
    simp only [Bool.and_eq_true, isKDeltaGoodBadSetBool_eq_true, isKDeltaGoodVertexBool_eq_true]
    exact ⟨hB_3good, hx_3good⟩
  have hres_eq : (cleanClusterTime H B x).ret = (A_fin, A_fin ∪ cleanAddSet H A_fin) := by
    simp only [cleanClusterTime, TimeM.ret_bind]
    change (if isKDeltaGoodBadSetBool H 3 B A_fin && isKDeltaGoodVertexBool H 3 A_fin x then
        (do TimeM.tick ((Fintype.card V + 1) ^ 2); pure (A_fin, A_fin ∪ cleanAddSet H A_fin))
      else pure ({x}, {x})).ret = _
    simp only [hcond, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
  obtain ⟨hAfin_ge, hAfin_sdiffC, hC_sdiffAfin⟩ := hA_size A_fin hS_Afin hAfin_A₀
  have hAfin_clean : H.IsDeltaClean (3 * deltaParam) B A_fin := by
    rw [H.isDeltaClean_iff]
    refine Or.inr ⟨hBAfin, ?_, hB_3good⟩
    intro v hv
    by_cases hvx : v = x
    · exact hvx ▸ hx_3good
    · exact hgood_fin v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
  have hB_le_Afin : (B.card : ℝ) ≤ deltaParam * (A_fin.card : ℝ) := by
    have hCnn : (0 : ℝ) ≤ (C_B'.card : ℝ) := Nat.cast_nonneg _
    rw [deltaParam_eq] at hB_small hAfin_ge ⊢
    linarith
  have h13clean : H.IsDeltaClean (13 * deltaParam) B (A_fin ∪ cleanAddSet H A_fin) :=
    cleanCluster_isThirteenDeltaClean H hBAfin ⟨x, hxAfin⟩ hAfin_clean hB_le_Afin
  have hCB_sub : C_B' ⊆ A_fin ∪ cleanAddSet H A_fin := by
    intro v hvC
    by_cases hvB : v ∈ B
    · exact Finset.mem_union_left _ (hBAfin hvB)
    have hvG : v ∈ C_B' \ B := Finset.mem_sdiff.mpr ⟨hvC, hvB⟩
    by_cases hsmall : B = ∅ ∧ C_B'.card < 65
    · -- Exact isolated positive clique: `C_B' ⊆ S ⊆ A_fin`.
      have hneg0 : (H.negNeighbors x ∩ C_B').card = 0 := by
        have h1 := (hvg x hxG).neg_le
        have hlt : (C_B'.card : ℝ) < 65 := by exact_mod_cast hsmall.2
        rw [deltaParam_eq] at h1
        have h2 : ((H.negNeighbors x ∩ C_B').card : ℝ) < 1 := by linarith
        have h3 : (H.negNeighbors x ∩ C_B').card < 1 := by exact_mod_cast h2
        omega
      by_cases hvx : v = x
      · exact Finset.mem_union_left _ (hvx ▸ hxAfin)
      · rcases hH.good_adj x v hxB hvB (Ne.symm hvx) with hp | hn
        · exact Finset.mem_union_left _ (hS_Afin (Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ ((H.mem_closedPosNeighbors).mpr (Or.inr hp)), hvC⟩))
        · exfalso
          have hpos_c := Finset.card_pos.mpr
            ⟨v, Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hn, hvC⟩⟩
          omega
    · have h65 : 65 ≤ C_B'.card := by
        rcases hB_or_large with hBe | hge
        · by_contra hlt; exact hsmall ⟨hBe, by omega⟩
        · exact hge
      refine Finset.mem_union_right _ ((mem_cleanAddSet H).mpr ⟨?_, ?_⟩)
      · have hsub : A_fin ∩ C_B' ⊆
            (H.posNeighbors v ∩ A_fin) ∪ ((H.negNeighbors v ∩ C_B') ∪ (B ∪ {v})) := by
          intro z hz
          have hzA := (Finset.mem_inter.mp hz).1
          have hzC := (Finset.mem_inter.mp hz).2
          by_cases hzB : z ∈ B
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hzB))
          by_cases hzv : z = v
          · exact Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hzv)))
          rcases hH.good_adj v z hvB hzB (Ne.symm hzv) with hp | hn
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(H.mem_posNeighbors).mpr hp, hzA⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hn, hzC⟩))
        have hcard1 : (A_fin ∩ C_B').card ≤ (H.posNeighbors v ∩ A_fin).card +
            (H.negNeighbors v ∩ C_B').card + B.card + 1 := by
          calc (A_fin ∩ C_B').card
              ≤ ((H.posNeighbors v ∩ A_fin) ∪ ((H.negNeighbors v ∩ C_B') ∪ (B ∪ {v}))).card :=
                Finset.card_le_card hsub
            _ ≤ (H.posNeighbors v ∩ A_fin).card +
                  ((H.negNeighbors v ∩ C_B') ∪ (B ∪ {v})).card := Finset.card_union_le _ _
            _ ≤ (H.posNeighbors v ∩ A_fin).card +
                  ((H.negNeighbors v ∩ C_B').card + (B ∪ {v}).card) :=
                Nat.add_le_add_left (Finset.card_union_le _ _) _
            _ ≤ (H.posNeighbors v ∩ A_fin).card +
                  ((H.negNeighbors v ∩ C_B').card + (B.card + ({v} : Finset V).card)) :=
                Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
            _ = (H.posNeighbors v ∩ A_fin).card + (H.negNeighbors v ∩ C_B').card + B.card + 1 := by
                rw [Finset.card_singleton]; omega
        have hsplitA : (A_fin \ C_B').card + (A_fin ∩ C_B').card = A_fin.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter A_fin C_B'),
            Finset.sdiff_union_inter]
        have hcard1R : ((A_fin ∩ C_B').card : ℝ) ≤ ((H.posNeighbors v ∩ A_fin).card : ℝ) +
            ((H.negNeighbors v ∩ C_B').card : ℝ) + (B.card : ℝ) + 1 := by exact_mod_cast hcard1
        have hsplitAR :
            ((A_fin \ C_B').card : ℝ) + ((A_fin ∩ C_B').card : ℝ) = (A_fin.card : ℝ) := by
          exact_mod_cast hsplitA
        have h65R : (65 : ℝ) ≤ (C_B'.card : ℝ) := by exact_mod_cast h65
        have hnegv := (hvg v hvG).neg_le
        rw [deltaParam_eq] at hAfin_ge hAfin_sdiffC hB_small hnegv ⊢
        linarith
      · have hsub : H.posNeighbors v \ A_fin ⊆ (H.posNeighbors v \ C_B') ∪ (C_B' \ A_fin) := by
          intro z hz; simp only [Finset.mem_union, Finset.mem_sdiff] at hz ⊢
          by_cases hzC : z ∈ C_B'
          · exact Or.inr ⟨hzC, hz.2⟩
          · exact Or.inl ⟨hz.1, hzC⟩
        have hcard : ((H.posNeighbors v \ A_fin).card : ℝ) ≤
            ((H.posNeighbors v \ C_B').card : ℝ) + ((C_B' \ A_fin).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hposv := (hvg v hvG).pos_le
        rw [deltaParam_eq] at hAfin_ge hC_sdiffAfin hposv ⊢
        linarith
  have hdisj_D : ∀ D : Finset V, Disjoint C_B' D → Disjoint D B → 2 ≤ D.card →
      H.IsDeltaClean deltaParam B D → Disjoint (A_fin ∪ cleanAddSet H A_fin) D := by
    intro D hdisjCD hdisjDB hD2 hDclean
    have hD_sdiff : D \ B = D := Finset.sdiff_eq_self_of_disjoint hdisjDB
    -- First show `Disjoint A_fin D`.
    have hdisj_Afin : Disjoint A_fin D := by
      rw [Finset.disjoint_left]
      intro w hwA hwD
      have hwB : w ∉ B := Finset.disjoint_left.mp hdisjDB hwD
      have hw_gA : H.IsDeltaGoodVertex (3 * deltaParam) A_fin w :=
        (H.isDeltaClean_of_subset hBAfin hAfin_clean).1 w (Finset.mem_sdiff.mpr ⟨hwA, hwB⟩)
      have hw_gD : H.IsDeltaGoodVertex deltaParam D w := by
        rcases (H.isDeltaClean_iff deltaParam B D).mp hDclean with ⟨_, hg⟩ | ⟨_, hg, _⟩
        · exact hg w hwD
        · exact hg w (Finset.mem_sdiff.mpr ⟨hwD, hwB⟩)
      have h1 := card_good_sdiff_le_of_common_good H hH hwB hwA hwD hw_gA hw_gD
      have h2 := card_good_sdiff_le_of_common_good H hH hwB hwD hwA hw_gD hw_gA
      rw [hD_sdiff] at h2
      have hAD_sub : A_fin ∩ D ⊆ A_fin \ C_B' := by
        intro z hz
        exact Finset.mem_sdiff.mpr
          ⟨(Finset.mem_inter.mp hz).1, Finset.disjoint_right.mp hdisjCD (Finset.mem_inter.mp hz).2⟩
      have hAD_le : ((A_fin ∩ D).card : ℝ) ≤ deltaParam * (C_B'.card : ℝ) :=
        (show ((A_fin ∩ D).card : ℝ) ≤ ((A_fin \ C_B').card : ℝ) by
          exact_mod_cast Finset.card_le_card hAD_sub).trans hAfin_sdiffC
      have hA_split : A_fin.card ≤ B.card + (A_fin ∩ D).card + ((A_fin \ B) \ D).card := by
        have hsub : A_fin ⊆ B ∪ ((A_fin ∩ D) ∪ ((A_fin \ B) \ D)) := by
          intro z hzA
          by_cases hzB : z ∈ B
          · exact Finset.mem_union_left _ hzB
          by_cases hzD : z ∈ D
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzA, hzD⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzA, hzB⟩, hzD⟩))
        calc A_fin.card
            ≤ (B ∪ ((A_fin ∩ D) ∪ ((A_fin \ B) \ D))).card := Finset.card_le_card hsub
          _ ≤ B.card + ((A_fin ∩ D) ∪ ((A_fin \ B) \ D)).card := Finset.card_union_le _ _
          _ ≤ B.card + ((A_fin ∩ D).card + ((A_fin \ B) \ D).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = B.card + (A_fin ∩ D).card + ((A_fin \ B) \ D).card := by omega
      have hD_split : D.card = (A_fin ∩ D).card + (D \ A_fin).card := by
        calc D.card
            = ((D \ A_fin) ∪ (D ∩ A_fin)).card := by rw [Finset.sdiff_union_inter]
          _ = (D \ A_fin).card + (D ∩ A_fin).card :=
              Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter D A_fin)
          _ = (A_fin ∩ D).card + (D \ A_fin).card := by rw [Finset.inter_comm, add_comm]
      have hA_splitR : (A_fin.card : ℝ) ≤
          (B.card : ℝ) + ((A_fin ∩ D).card : ℝ) + (((A_fin \ B) \ D).card : ℝ) := by
        exact_mod_cast hA_split
      have hD_splitR : (D.card : ℝ) = ((A_fin ∩ D).card : ℝ) + ((D \ A_fin).card : ℝ) := by
        exact_mod_cast hD_split
      have hApos : (0 : ℝ) < (A_fin.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hwA⟩)
      rw [deltaParam_eq] at h1 h2 hAD_le hB_le_Afin hAfin_ge
      nlinarith
    have hdisj_full := cleanCluster_disjoint_of_clean_inter_empty H hH ⟨x, hxAfin⟩ hB_le_Afin
      hD2 hDclean (by rwa [hD_sdiff])
    rwa [hD_sdiff] at hdisj_full
  rw [hres_eq]
  exact ⟨hBAfin, hxAfin, hAfin_ge, hAfin_clean, rfl, h13clean, hCB_sub, hdisj_D⟩

/-- **Lemma 4 (`lem:existx`)** (`arXiv:2503.00281`, Section 3.2, `δ = 1 / 65`):
If `|C_B'| > (2 / δ) |B|` in the `δ`-clean clustering `𝒪'`, then for every
`x ∈ N^+(B) ∩ C_B'`, the output `(C'(x), C(x))` of `cleanClusterTime H B x` satisfies:
1. `B ∪ {x} ⊆ C'(x)`,
2. `|C'(x)| > (1 / δ) |B|`,
3. `C(x)` is `13δ`-clean,
4. `C_B' ⊆ C(x)`, and
5. `Disjoint C(x) C_i'` for every other non-singleton cluster `C_i' ∈ 𝒪'.parts`. -/
theorem cleanCluster_spec_of_large_badCluster (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C_B' : Finset V} {𝒪' : Clustering V} {x : V}
    (hH : H.IsGoodComplete B) (h𝒪'_clean :
      ∀ D ∈ 𝒪'.parts, 2 ≤ D.card → (D \ B).Nonempty → H.IsDeltaClean deltaParam B D)
    (hCB_mem : C_B' ∈ 𝒪'.parts) (hBC : B ⊆ C_B')
    (hCB_gt : (2 / deltaParam) * (B.card : ℝ) < (C_B'.card : ℝ))
    (hxN : x ∈ H.posNeighborsSet B) (hxC : x ∈ C_B') :
    let res := (cleanClusterTime H B x).ret
    B ∪ {x} ⊆ res.1 ∧
    (1 / deltaParam) * (B.card : ℝ) < (res.1.card : ℝ) ∧
    H.IsDeltaClean (13 * deltaParam) B res.2 ∧
    C_B' ⊆ res.2 ∧
    ∀ D ∈ 𝒪'.parts, D ≠ C_B' → 2 ≤ D.card → Disjoint res.2 D := by
  obtain ⟨⟨b, hb, _⟩, hxB⟩ := (H.mem_posNeighborsSet).mp hxN
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hb⟩
  have hCB_65 : 65 ≤ C_B'.card := by
    have hB1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_pos
    rw [deltaParam_eq] at hCB_gt
    have hlt : (65 : ℝ) < (C_B'.card : ℝ) := by linarith
    have hltN : 65 < C_B'.card := by exact_mod_cast hlt
    omega
  have hCB_clean : H.IsDeltaClean deltaParam B C_B' :=
    h𝒪'_clean C_B' hCB_mem (by omega) ⟨x, Finset.mem_sdiff.mpr ⟨hxC, hxB⟩⟩
  have hB_small : (B.card : ℝ) ≤ (deltaParam / 2) * (C_B'.card : ℝ) := by
    rw [deltaParam_eq] at hCB_gt ⊢
    linarith
  obtain ⟨hBA, hxA, hAge, _, _, h13clean, hCB_sub, hdisj_D⟩ :=
    cleanCluster_spec_core H hH hBC hCB_clean hxC hxB hB_small (Or.inr hCB_65)
  refine ⟨Finset.union_subset hBA (Finset.singleton_subset_iff.mpr hxA), ?_, h13clean, hCB_sub, ?_⟩
  · rw [deltaParam_eq] at hCB_gt hAge ⊢
    linarith
  · intro D hD_mem hD_ne hD2
    have hdisjCD : Disjoint C_B' D := 𝒪'.disjoint hCB_mem hD_mem hD_ne.symm
    have hdisjDB : Disjoint D B := Finset.disjoint_of_subset_right hBC hdisjCD.symm
    have hD_good : (D \ B).Nonempty := by
      rw [Finset.sdiff_eq_self_of_disjoint hdisjDB]
      exact 𝒪'.nonempty_of_mem_parts hD_mem
    exact hdisj_D D hdisjCD hdisjDB hD2 (h𝒪'_clean D hD_mem hD2 hD_good)

/-- `B = ∅` specialization of Lemma 4 used in complete-graph correlation clustering:
for any non-singleton `δ`-clean part `D ∈ 𝒪'.parts` and any `x ∈ D`,
`(cleanClusterTime H ∅ x).ret.2` is `13δ`-clean, contains `D`, and is disjoint from all other
non-singleton parts of `𝒪'`. -/
theorem cleanCluster_empty_spec_of_part (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {D : Finset V} {𝒪' : Clustering V} {x : V}
    (hH : H.IsComplete) (h𝒪'_clean :
      ∀ P ∈ 𝒪'.parts, 2 ≤ P.card → H.IsDeltaClean deltaParam ∅ P)
    (hD_mem : D ∈ 𝒪'.parts) (hD2 : 2 ≤ D.card) (hxD : x ∈ D) :
    let res := (cleanClusterTime H ∅ x).ret
    x ∈ res.1 ∧
    H.IsDeltaClean (3 * deltaParam) ∅ res.1 ∧
    res.2 = res.1 ∪ cleanAddSet H res.1 ∧
    H.IsDeltaClean (13 * deltaParam) ∅ res.2 ∧
    D ⊆ res.2 ∧
    ∀ P ∈ 𝒪'.parts, P ≠ D → 2 ≤ P.card → Disjoint res.2 P := by
  have hHG : H.IsGoodComplete ∅ := H.isGoodComplete_empty_of_isComplete hH
  obtain ⟨_, hxA, _, h3clean, heq2, h13clean, hD_sub, hdisj⟩ :=
    cleanCluster_spec_core H hHG (Finset.empty_subset D) (h𝒪'_clean D hD_mem hD2) hxD
      (Finset.notMem_empty x) (by simp [deltaParam_eq]) (Or.inl rfl)
  refine ⟨hxA, h3clean, heq2, h13clean, hD_sub, ?_⟩
  intro P hP_mem hP_ne hP2
  exact hdisj P (𝒪'.disjoint hD_mem hP_mem hP_ne.symm) (Finset.disjoint_empty_right P) hP2
    (h𝒪'_clean P hP_mem hP2)

end Lemma4

section Lemma5

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- **Lemma 5 (`lem:3case`)** (`arXiv:2503.00281`, Section 3.2, `δ = 1 / 65`):
For any qualifying vertex `y ∈ N^+(B)` selected at Step 3(a) of `bad_cluster` (satisfying
`B ∪ {y} ⊆ C'(y)` and `|C'(y)| > (1 / δ) |B|`), the cluster `C(y)` satisfies one of:
1. `(C(y) \ B) ⊆ S` (every good vertex in `C(y)` is a singleton in `𝒪'`);
2. `C_B' ⊆ C(y)` and `Disjoint C(y) C_i'` for every other non-singleton cluster `C_i' ∈ 𝒪'.parts`;
3. there exists a unique non-singleton good cluster `C_j' ∈ 𝒪'.parts` (`C_j' ≠ C_B'`) such that
   `C_j' ⊆ C(y)`, `C(y) ∩ C_B' = B`, and `Disjoint C(y) C_i'` for all `C_i' ∉ {C_B', C_j'}`. -/
theorem cleanCluster_three_cases (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C_B' : Finset V} {𝒪' : Clustering V} {y : V}
    (hH : H.IsGoodComplete B) (h𝒪'_clean :
      ∀ D ∈ 𝒪'.parts, 2 ≤ D.card → (D \ B).Nonempty → H.IsDeltaClean deltaParam B D)
    (hCB_mem : C_B' ∈ 𝒪'.parts) (hBC_B' : B ⊆ C_B') (hBne : B.Nonempty)
    (hC'_gt : (1 / deltaParam) * (B.card : ℝ) < ((cleanClusterTime H B y).ret.1.card : ℝ)) :
    let C := (cleanClusterTime H B y).ret.2
    (∀ v ∈ C \ B, (𝒪'.part v).card = 1) ∨
    (C_B' ⊆ C ∧ ∀ D ∈ 𝒪'.parts, D ≠ C_B' → 2 ≤ D.card → Disjoint C D) ∨
    (∃ D ∈ 𝒪'.parts, D ≠ C_B' ∧ 2 ≤ D.card ∧ D ⊆ C ∧ C ∩ C_B' = B ∧
      ∀ D' ∈ 𝒪'.parts, D' ≠ C_B' → D' ≠ D → 2 ≤ D'.card → Disjoint C D') := by
  set C' := (cleanClusterTime H B y).ret.1
  set C := (cleanClusterTime H B y).ret.2
  have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hBne
  have hC'65 : 65 < C'.card := by
    have hB1R : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB1
    rw [deltaParam_eq] at hC'_gt
    have hlt : (65 : ℝ) < (C'.card : ℝ) := by linarith
    exact_mod_cast hlt
  obtain ⟨hBC', _, hC'_clean, hC_eq⟩ := cleanClusterTime_nonfallback H (by omega : 2 ≤ C'.card)
  have hB_le : (B.card : ℝ) ≤ deltaParam * (C'.card : ℝ) := by
    rw [deltaParam_eq] at hC'_gt ⊢
    linarith
  have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
  -- Helper: any non-singleton good-containing part `D ∈ 𝒪'.parts` hitting `C \ B` satisfies
  -- `|C' ∩ (D \ B)| > |C'| / 2` and `D ⊆ C`.
  have hhit_spec : ∀ D ∈ 𝒪'.parts, 2 ≤ D.card → (D \ B).Nonempty →
      (C ∩ (D \ B)).Nonempty →
      (C'.card : ℝ) / 2 < ((C' ∩ (D \ B)).card : ℝ) ∧ D ⊆ C := by
    intro D hD_mem hD2 hD_good hCD
    have hD_clean := h𝒪'_clean D hD_mem hD2 hD_good
    have hC'D : (C' ∩ (D \ B)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
      have hdisj := cleanCluster_disjoint_of_clean_inter_empty H hH hC'ne hB_le hD2 hD_clean hempty
      rw [← hC_eq, Finset.disjoint_iff_inter_eq_empty] at hdisj
      exact Finset.not_nonempty_empty (hdisj ▸ hCD)
    have hC'23 : 23 ≤ C'.card := by omega
    have hres := cleanCluster_subset_of_clean_inter_nonempty H hH hBC' hC'_clean hB_le
      (Or.inr hC'23) hD_clean hC'D
    rwa [← hC_eq] at hres
  -- Uniqueness: at most one non-singleton good-containing part can hit `C \ B`.
  have huniq : ∀ D₁ ∈ 𝒪'.parts, ∀ D₂ ∈ 𝒪'.parts,
      2 ≤ D₁.card → (D₁ \ B).Nonempty → (C ∩ (D₁ \ B)).Nonempty →
      2 ≤ D₂.card → (D₂ \ B).Nonempty → (C ∩ (D₂ \ B)).Nonempty → D₁ = D₂ := by
    intro D₁ hD₁ D₂ hD₂ h1card h1good h1hit h2card h2good h2hit
    by_contra hne
    have hdisj := 𝒪'.disjoint hD₁ hD₂ hne
    have h1 := (hhit_spec D₁ hD₁ h1card h1good h1hit).1
    have h2 := (hhit_spec D₂ hD₂ h2card h2good h2hit).1
    have hdisj_i : Disjoint (C' ∩ (D₁ \ B)) (C' ∩ (D₂ \ B)) :=
      hdisj.mono (Finset.inter_subset_right.trans Finset.sdiff_subset)
        (Finset.inter_subset_right.trans Finset.sdiff_subset)
    have hle : (C' ∩ (D₁ \ B)).card + (C' ∩ (D₂ \ B)).card ≤ C'.card := by
      rw [← Finset.card_union_of_disjoint hdisj_i]
      exact Finset.card_le_card
        (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hleR : ((C' ∩ (D₁ \ B)).card : ℝ) + ((C' ∩ (D₂ \ B)).card : ℝ) ≤ (C'.card : ℝ) := by
      exact_mod_cast hle
    linarith
  by_cases hex : ∃ D ∈ 𝒪'.parts, 2 ≤ D.card ∧ (D \ B).Nonempty ∧ (C ∩ (D \ B)).Nonempty
  · obtain ⟨D, hD_mem, hD2, hD_good, hD_hit⟩ := hex
    have hD_sub : D ⊆ C := (hhit_spec D hD_mem hD2 hD_good hD_hit).2
    by_cases hD_eq : D = C_B'
    · subst hD_eq
      refine Or.inr (Or.inl ⟨hD_sub, ?_⟩)
      intro D' hD'_mem hD'_ne hD'2
      have hdisjDB : Disjoint D' B :=
        Finset.disjoint_of_subset_right hBC_B' (𝒪'.disjoint hCB_mem hD'_mem hD'_ne.symm).symm
      have hD'_sdiff : D' \ B = D' := Finset.sdiff_eq_self_of_disjoint hdisjDB
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hhit : (C ∩ (D' \ B)).Nonempty := by
        rw [hD'_sdiff]
        exact Finset.nonempty_iff_ne_empty.mpr hne
      have hD'_good : (D' \ B).Nonempty := by
        rw [hD'_sdiff]; exact 𝒪'.nonempty_of_mem_parts hD'_mem
      exact hD'_ne (huniq D' hD'_mem D hCB_mem hD'2 hD'_good hhit hD2 hD_good hD_hit)
    · refine Or.inr (Or.inr ⟨D, hD_mem, hD_eq, hD2, hD_sub, ?_, ?_⟩)
      · -- Show `C ∩ C_B' = B`.
        apply Finset.Subset.antisymm
        · intro v hv
          have hvC := (Finset.mem_inter.mp hv).1
          have hvCB := (Finset.mem_inter.mp hv).2
          by_contra hvB
          have hCB_good : (C_B' \ B).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvCB, hvB⟩⟩
          obtain ⟨b, hb⟩ := hBne
          have hCB2 : 2 ≤ C_B'.card := by
            have hsub : ({b, v} : Finset V) ⊆ C_B' := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hBC_B' hb
              · exact (Finset.mem_singleton.mp hz') ▸ hvCB
            calc 2 = ({b, v} : Finset V).card :=
                (Finset.card_pair (fun (h : b = v) => hvB (h ▸ hb))).symm
              _ ≤ C_B'.card := Finset.card_le_card hsub
          have hCB_hit : (C ∩ (C_B' \ B)).Nonempty :=
            ⟨v, Finset.mem_inter.mpr ⟨hvC, Finset.mem_sdiff.mpr ⟨hvCB, hvB⟩⟩⟩
          exact hD_eq (huniq D hD_mem C_B' hCB_mem hD2 hD_good hD_hit hCB2 hCB_good hCB_hit)
        · exact Finset.subset_inter
            (hBC'.trans (by dsimp only [C]; rw [hC_eq]; exact Finset.subset_union_left)) hBC_B'
      · intro D' hD'_mem hD'_neCB hD'_neD hD'2
        have hdisjDB : Disjoint D' B :=
          Finset.disjoint_of_subset_right hBC_B' (𝒪'.disjoint hCB_mem hD'_mem hD'_neCB.symm).symm
        have hD'_sdiff : D' \ B = D' := Finset.sdiff_eq_self_of_disjoint hdisjDB
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        have hhit : (C ∩ (D' \ B)).Nonempty := by
          rw [hD'_sdiff]
          exact Finset.nonempty_iff_ne_empty.mpr hne
        have hD'_good : (D' \ B).Nonempty := by
          rw [hD'_sdiff]; exact 𝒪'.nonempty_of_mem_parts hD'_mem
        exact hD'_neD (huniq D' hD'_mem D hD_mem hD'2 hD'_good hhit hD2 hD_good hD_hit)
  · left
    intro v hvCB
    have hvC := (Finset.mem_sdiff.mp hvCB).1
    have hvB := (Finset.mem_sdiff.mp hvCB).2
    have hP_mem : 𝒪'.part v ∈ 𝒪'.parts := 𝒪'.part_mem.mpr (Finset.mem_univ v)
    have hvP : v ∈ 𝒪'.part v := 𝒪'.mem_part (Finset.mem_univ v)
    have hpos : 1 ≤ (𝒪'.part v).card := Finset.card_pos.mpr ⟨v, hvP⟩
    have hle1 : (𝒪'.part v).card ≤ 1 := by
      by_contra hgt
      exact hex ⟨𝒪'.part v, hP_mem, by omega,
        ⟨v, Finset.mem_sdiff.mpr ⟨hvP, hvB⟩⟩,
        ⟨v, Finset.mem_inter.mpr ⟨hvC, Finset.mem_sdiff.mpr ⟨hvP, hvB⟩⟩⟩⟩
    omega

omit [LinearOrder V] in
/-- `B = ∅` specialization of Lemma 5 used in complete-graph correlation clustering:
if `(C', C) = (cleanClusterTime H ∅ y).ret` has `C'` being `3δ`-clean and
`C = C' ∪ cleanAddSet H C'`, then either every vertex of `C` is a singleton in `𝒪'`, or `C`
contains a unique non-singleton cluster `D ∈ 𝒪'.parts` and is disjoint from all other
non-singleton clusters of `𝒪'`. -/
theorem cleanCluster_empty_cases (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {𝒪' : Clustering V} {C' : Finset V}
    (hH : H.IsComplete) (h𝒪'_clean :
      ∀ D ∈ 𝒪'.parts, 2 ≤ D.card → H.IsDeltaClean deltaParam ∅ D)
    (hC'ne : C'.Nonempty) (hC'_clean : H.IsDeltaClean (3 * deltaParam) ∅ C') :
    let C := C' ∪ cleanAddSet H C'
    (∀ v ∈ C, (𝒪'.part v).card = 1) ∨
    (∃ D ∈ 𝒪'.parts, 2 ≤ D.card ∧ D ⊆ C ∧
      ∀ D' ∈ 𝒪'.parts, D' ≠ D → 2 ≤ D'.card → Disjoint C D') := by
  set C := C' ∪ cleanAddSet H C'
  have hHG : H.IsGoodComplete ∅ := H.isGoodComplete_empty_of_isComplete hH
  have hB_le : ((∅ : Finset V).card : ℝ) ≤ deltaParam * (C'.card : ℝ) := by
    simp [deltaParam_eq]
  have hhit_spec : ∀ D ∈ 𝒪'.parts, 2 ≤ D.card → (C ∩ D).Nonempty →
      (C'.card : ℝ) / 2 < ((C' ∩ D).card : ℝ) ∧ D ⊆ C := by
    intro D hD_mem hD2 hCD
    have hD_clean := h𝒪'_clean D hD_mem hD2
    have hC'D : (C' ∩ (D \ ∅)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
      have hdisj := cleanCluster_disjoint_of_clean_inter_empty H hHG hC'ne hB_le hD2 hD_clean hempty
      simp only [Finset.sdiff_empty] at hdisj
      rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
      exact Finset.not_nonempty_empty (hdisj ▸ hCD)
    have hres := cleanCluster_subset_of_clean_inter_nonempty H hHG (Finset.empty_subset C')
      hC'_clean hB_le (Or.inl rfl) hD_clean hC'D
    simpa only [Finset.sdiff_empty] using hres
  by_cases hex : ∃ D ∈ 𝒪'.parts, 2 ≤ D.card ∧ (C ∩ D).Nonempty
  · obtain ⟨D, hD_mem, hD2, hD_hit⟩ := hex
    obtain ⟨hD_half, hD_sub⟩ := hhit_spec D hD_mem hD2 hD_hit
    refine Or.inr ⟨D, hD_mem, hD2, hD_sub, ?_⟩
    intro D' hD'_mem hD'_ne hD'2
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hD'_half := (hhit_spec D' hD'_mem hD'2 (Finset.nonempty_iff_ne_empty.mpr hne)).1
    have hdisj_i : Disjoint (C' ∩ D) (C' ∩ D') :=
      (𝒪'.disjoint hD_mem hD'_mem hD'_ne.symm).mono Finset.inter_subset_right
        Finset.inter_subset_right
    have hle : (C' ∩ D).card + (C' ∩ D').card ≤ C'.card := by
      rw [← Finset.card_union_of_disjoint hdisj_i]
      exact Finset.card_le_card
        (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hleR : ((C' ∩ D).card : ℝ) + ((C' ∩ D').card : ℝ) ≤ (C'.card : ℝ) := by exact_mod_cast hle
    linarith
  · left
    intro v hvC
    have hP_mem : 𝒪'.part v ∈ 𝒪'.parts := 𝒪'.part_mem.mpr (Finset.mem_univ v)
    have hvP : v ∈ 𝒪'.part v := 𝒪'.mem_part (Finset.mem_univ v)
    have hpos : 1 ≤ (𝒪'.part v).card := Finset.card_pos.mpr ⟨v, hvP⟩
    have hle1 : (𝒪'.part v).card ≤ 1 := by
      by_contra hgt
      exact hex ⟨𝒪'.part v, hP_mem, by omega, ⟨v, Finset.mem_inter.mpr ⟨hvC, hvP⟩⟩⟩
    omega

end Lemma5

end Papers.arxiv_2503_00281
