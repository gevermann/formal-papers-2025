module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Qiong Chang, Yun Li, Jun
   Miyazaki, "GRNND: A GPU-Parallel Relative NN-Descent Algorithm for Efficient Approximate
   Nearest Neighbor Graph Construction", arXiv:2510.02774, https://arxiv.org/abs/2510.02774.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.BitVec
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.WithBot
public import Papers.arxiv_2510_02774.Defs
public import Papers.arxiv_2510_02774.WarpDistance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Warp-Level Candidate Insertion and Interleaving Invariance (`WARP_INSERT`, Algorithm 6)

This module formalizes Algorithm 6 (`\label{alg:warp_insert}`, `main.tex:456-509`) from Section 3.4
of Xiang Li, Qiong Chang, Yun Li, and Jun Miyazaki, *"GRNND: A GPU-Parallel Relative NN-Descent
Algorithm for Efficient Approximate Nearest Neighbor Graph Construction"* (`arXiv:2510.02774`):

## Main definitions

- `warpDedupMask`: Stage 1 strided ballot deduplication (`BitVec 32`, `main.tex:465-471`).
- `shflDownMaxStep`, `warpReduceMax`, `laneLocalArgmax`: Stage 3 per-lane strided argmax scan and
  five-step butterfly max-reduction on `WithBot ℝ` (`main.tex:483-492`).
- `warpInsertLiteralStage3`, `warpInsertGuardedTidCheck`, `warpInsertNoTieBreak`: literal models of
  Algorithm 6 lines 23–26 (`main.tex:492-496`) isolating three pseudocode discrepancies.
- `warpInsert`: repaired three-stage warp-level insertion matching the prose specification
  (`main.tex:458, 503`) using butterfly max-reduction and single-lane ballot leader election.
- `warpInsertList`, `IsTopRPool`: batch insertion fold and canonical top-`R` pool invariant.

## Main results

- `warpDedupMask_ne_zero_iff`: exact correctness of Stage 1 ballot deduplication for all `R : ℕ`.
- `warpReduceMax_laneLocalArgmax_eq_maxDist`: exactness of warp max-reduction over all `R` slots.
- `warpInsertLiteral_duplicates_and_evicts_closest_counterexample`,
  `warpInsertLiteral_fails_above_warpWidth_counterexample`,
  `warpInsertLiteral_tie_duplicates_counterexample`: concrete Euclidean counterexamples for
  literal Algorithm 6 lines 23–26.
- `warpInsert_preserves_compacted`, `warpInsert_preserves_dedup`, `warpInsert_of_full_lt`,
  `warpInsert_sumDist_lt_of_full`, `warpInsert_minDist_le`, `warpInsert_minDist_le_cand`:
  full functional specification and strict Lyapunov descent of `warpInsert`.
- `warpInsertList_distMultiset_eq_of_toFinset_eq`,
  `warpInsertList_entryFinset_eq_of_toFinset_eq`: interleaving-invariance (confluence) theorems
  proving deterministic parallel pool updates (`main.tex:509, 517`).
-/

public section

namespace Papers.arxiv_2510_02774

/-! ### Stage 1: Warp-Level Ballot Deduplication (`main.tex:465-471`) -/

section WarpDedup

/-- Stage 1 of Algorithm 6 (`main.tex:465-471`): strided segment-by-segment `_ballot` OR-mask
checking whether `cand` already appears in `pool`. -/
def warpDedupMask {V : Type*} [DecidableEq V] {R : ℕ} (pool : FixedPool V R) (cand : V) :
    BitVec 32 :=
  (List.range ((R + 31) / 32)).foldl
    (fun mask s ↦
      mask ||| warpBallot fun tid : Fin 32 ↦
        if h : tid.1 + 32 * s < R then decide (pool.slots ⟨tid.1 + 32 * s, h⟩ = some cand)
        else false)
    0#32

private theorem bitvec_foldl_or_getElem {α : Type*} (l : List α) (f : α → BitVec 32)
    (init : BitVec 32) (i : Fin 32) :
    (l.foldl (fun acc x ↦ acc ||| f x) init)[i.1] =
      (init[i.1] || l.any fun x ↦ (f x)[i.1]) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons, ih, BitVec.getElem_or]
    cases init[i.1] <;> cases (f a)[i.1] <;> simp

/-- **Exact correctness of Algorithm 6 Stage 1 (`main.tex:465-471`)**: the accumulated 32-bit
ballot mask `warpDedupMask pool cand` is nonzero if and only if `cand` already occurs in `pool`,
for every fixed capacity `R : ℕ`. -/
theorem warpDedupMask_ne_zero_iff {V : Type*} [DecidableEq V] {R : ℕ} (pool : FixedPool V R)
    (cand : V) :
    warpDedupMask pool cand ≠ 0#32 ↔ pool.Mem cand := by
  unfold warpDedupMask
  rw [FixedPool.mem_iff]
  constructor
  · intro hne
    have hex : ∃ i : Fin 32,
        ((List.range ((R + 31) / 32)).foldl
          (fun mask s ↦
            mask ||| warpBallot fun tid : Fin 32 ↦
              if h : tid.1 + 32 * s < R then
                decide (pool.slots ⟨tid.1 + 32 * s, h⟩ = some cand)
              else false)
          0#32)[i.1] = true := by
      by_contra hall
      push Not at hall
      apply hne
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hf := Bool.eq_false_iff.mpr (hall ⟨i, hi⟩)
      simpa using hf
    rcases hex with ⟨tid, hbit⟩
    rw [bitvec_foldl_or_getElem] at hbit
    simp only [BitVec.getElem_zero, Bool.false_or, List.any_eq_true, List.mem_range,
      warpBallot_getElem] at hbit
    rcases hbit with ⟨s, _, hs⟩
    split_ifs at hs with hlt
    exact ⟨⟨tid.1 + 32 * s, hlt⟩, of_decide_eq_true hs⟩
  · rintro ⟨idx, hidx⟩ hzero
    let tid : Fin 32 := ⟨idx.1 % 32, Nat.mod_lt idx.1 (by omega)⟩
    have hbit := congrArg (fun b : BitVec 32 ↦ b[tid.1]) hzero
    rw [bitvec_foldl_or_getElem] at hbit
    simp only [BitVec.getElem_zero, Bool.false_or, List.any_eq_false, List.mem_range,
      warpBallot_getElem] at hbit
    have hs_lt : idx.1 / 32 < (R + 31) / 32 := by
      have hi : idx.1 < R := idx.2
      omega
    have hfalse := hbit (idx.1 / 32) hs_lt
    have hdecomp : tid.1 + 32 * (idx.1 / 32) = idx.1 := by
      dsimp [tid]
      omega
    have hlt : tid.1 + 32 * (idx.1 / 32) < R := by rw [hdecomp]; exact idx.2
    have hfin : (⟨tid.1 + 32 * (idx.1 / 32), hlt⟩ : Fin R) = idx := Fin.ext hdecomp
    simp [hlt, hfin, hidx] at hfalse

end WarpDedup

/-! ### Stage 3: Butterfly Max-Reduction, Counterexamples & Repaired Insertion -/

section WarpInsert

variable {V X : Type*} [PseudoMetricSpace X]

/-- Single `_shfl_down` butterfly max-reduction step on `WithBot ℝ` (`-∞` is `⊥`). -/
def shflDownMaxStep (offset : ℕ) (v : Fin 32 → WithBot ℝ) (t : Fin 32) : WithBot ℝ :=
  if h : t.1 + offset < 32 then v t ⊔ v ⟨t.1 + offset, h⟩ else v t

/-- Five-step butterfly warp max-reduction (`warp_max`, Algorithm 6 line 23 `main.tex:492`). -/
def warpReduceMax (v : Fin 32 → WithBot ℝ) : Fin 32 → WithBot ℝ :=
  shflDownMaxStep 1
    (shflDownMaxStep 2
      (shflDownMaxStep 4
        (shflDownMaxStep 8
          (shflDownMaxStep 16 v))))

/-- Halving-prefix invariant for `shflDownMaxStep`: taking `Finset.sup` over lanes `< m` after
one step with `offset = m` equals taking `Finset.sup` over lanes `< 2 * m`. -/
theorem sup_shflDownMaxStep_prefix {m : ℕ} (hm : 2 * m ≤ 32) (v : Fin 32 → WithBot ℝ) :
    (Finset.univ.filter (fun i : Fin 32 ↦ i.1 < m)).sup (shflDownMaxStep m v) =
      (Finset.univ.filter (fun i : Fin 32 ↦ i.1 < 2 * m)).sup v := by
  apply le_antisymm
  · refine Finset.sup_le fun t ht ↦ ?_
    have hlt : t.1 < m := (Finset.mem_filter.mp ht).2
    have hsum : t.1 + m < 32 := by omega
    unfold shflDownMaxStep
    simp only [hsum, ↓reduceDIte]
    refine sup_le ?_ ?_
    · exact Finset.le_sup (f := v) (Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩)
    · let t' : Fin 32 := ⟨t.1 + m, hsum⟩
      exact Finset.le_sup (f := v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t', by dsimp [t']; omega⟩)
  · refine Finset.sup_le fun t ht ↦ ?_
    have hlt : t.1 < 2 * m := (Finset.mem_filter.mp ht).2
    by_cases hlow : t.1 < m
    · have hsum : t.1 + m < 32 := by omega
      have h1 : v t ≤ shflDownMaxStep m v t := by
        unfold shflDownMaxStep
        simp only [hsum, ↓reduceDIte]
        exact le_sup_left
      exact h1.trans (Finset.le_sup (f := shflDownMaxStep m v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlow⟩))
    · let t' : Fin 32 := ⟨t.1 - m, by omega⟩
      have ht' : t'.1 < m := by dsimp [t']; omega
      have hsum : t'.1 + m < 32 := by dsimp [t']; omega
      have hfin : (⟨t'.1 + m, hsum⟩ : Fin 32) = t := Fin.ext (by dsimp [t']; omega)
      have h1 : v t ≤ shflDownMaxStep m v t' := by
        unfold shflDownMaxStep
        simp only [hsum, ↓reduceDIte, hfin]
        exact le_sup_right
      exact h1.trans (Finset.le_sup (f := shflDownMaxStep m v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t', ht'⟩))

/-- Exact correctness of `warpReduceMax`: lane `0` computes `Finset.univ.sup v` over all 32
lanes. -/
theorem warpReduceMax_lane0_eq_sup (v : Fin 32 → WithBot ℝ) :
    warpReduceMax v 0 = Finset.univ.sup v := by
  have h0 :
      warpReduceMax v 0 =
        (Finset.univ.filter (fun i : Fin 32 ↦ i.1 < 1)).sup (warpReduceMax v) := by
    have hsing : Finset.univ.filter (fun i : Fin 32 ↦ i.1 < 1) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      omega
    rw [hsing, Finset.sup_singleton]
  rw [h0]
  unfold warpReduceMax
  rw [sup_shflDownMaxStep_prefix (by omega),
      sup_shflDownMaxStep_prefix (by omega),
      sup_shflDownMaxStep_prefix (by omega),
      sup_shflDownMaxStep_prefix (by omega),
      sup_shflDownMaxStep_prefix (by omega)]
  have hall : Finset.univ.filter (fun i : Fin 32 ↦ i.1 < 2 * 16) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact i.2
  rw [hall]

/-- Per-lane strided argmax scan of Algorithm 6 lines 16–22 (`main.tex:483-490`): starts from
`(-∞, none)` and iterates `i = tid, tid + 32, ... < R`, updating `(max_dist, rep_idx)` whenever
`d(n_close, pool[i]) > max_dist`. -/
noncomputable def laneLocalArgmax {R : ℕ} (pos : V → X) (center : V) (pool : FixedPool V R)
    (tid : Fin 32) : WithBot ℝ × Option (Fin R) :=
  (laneStrideList R tid).foldl
    (fun acc i ↦
      match pool.slots i with
      | none => acc
      | some n =>
        let d : WithBot ℝ := (dist (pos center) (pos n) : WithBot ℝ)
        if acc.1 < d then (d, some i) else acc)
    (⊥, none)

private theorem laneLocalArgmax_foldl_spec {R : ℕ} (pos : V → X) (center : V)
    (pool : FixedPool V R) (l : List (Fin R)) (init : WithBot ℝ × Option (Fin R))
    (hinit : init.1 = ⊥ ∨ ∃ idx n, init.2 = some idx ∧ pool.slots idx = some n ∧
      (dist (pos center) (pos n) : WithBot ℝ) = init.1) :
    let res := l.foldl
      (fun acc i ↦
        match pool.slots i with
        | none => acc
        | some n =>
          let d : WithBot ℝ := (dist (pos center) (pos n) : WithBot ℝ)
          if acc.1 < d then (d, some i) else acc)
      init
    res.1 = init.1 ⊔ l.toFinset.sup (fun i ↦
      (pool.slots i).elim (⊥ : WithBot ℝ) (fun n ↦ (dist (pos center) (pos n) : WithBot ℝ))) ∧
    (res.1 = ⊥ ∨ ∃ idx n, res.2 = some idx ∧ pool.slots idx = some n ∧
      (dist (pos center) (pos n) : WithBot ℝ) = res.1) := by
  classical
  induction l generalizing init with
  | nil =>
    simpa using hinit
  | cons a t ih =>
    simp only [List.foldl_cons, List.toFinset_cons, Finset.sup_insert]
    cases hs : pool.slots a with
    | none =>
      simpa [hs, sup_assoc] using ih init hinit
    | some n =>
      dsimp only
      by_cases hlt : init.1 < (dist (pos center) (pos n) : WithBot ℝ)
      · simp only [hlt, ↓reduceIte]
        have hstep :
            ((dist (pos center) (pos n) : WithBot ℝ), some a).1 = ⊥ ∨
            ∃ idx m, ((dist (pos center) (pos n) : WithBot ℝ), some a).2 = some idx ∧
              pool.slots idx = some m ∧
              (dist (pos center) (pos m) : WithBot ℝ) =
                ((dist (pos center) (pos n) : WithBot ℝ), some a).1 :=
          Or.inr ⟨a, n, rfl, hs, rfl⟩
        have hrec := ih ((dist (pos center) (pos n) : WithBot ℝ), some a) hstep
        refine ⟨?_, hrec.2⟩
        rw [hrec.1]
        have hsup : init.1 ⊔ (dist (pos center) (pos n) : WithBot ℝ) =
            (dist (pos center) (pos n) : WithBot ℝ) := sup_eq_right.mpr (le_of_lt hlt)
        simp only [Option.elim_some]
        rw [← sup_assoc, hsup]
      · simp only [hlt, ↓reduceIte]
        have hrec := ih init hinit
        refine ⟨?_, hrec.2⟩
        rw [hrec.1]
        have hle : (dist (pos center) (pos n) : WithBot ℝ) ≤ init.1 := not_lt.mp hlt
        have hsup : init.1 ⊔ (dist (pos center) (pos n) : WithBot ℝ) = init.1 :=
          sup_eq_left.mpr hle
        simp only [Option.elim_some]
        rw [← sup_assoc, hsup]

/-- Each lane's local `max_dist` equals the supremum of distances over its strided slots, and
whenever it is finite its `rep_idx` witnesses an occupied slot attaining that distance. -/
theorem laneLocalArgmax_spec {R : ℕ} (pos : V → X) (center : V) (pool : FixedPool V R)
    (tid : Fin 32) :
    let res := laneLocalArgmax pos center pool tid
    res.1 = (Finset.univ.filter (fun i : Fin R ↦ i.1 % 32 = tid.1)).sup
      (fun i ↦ (pool.slots i).elim (⊥ : WithBot ℝ)
        (fun n ↦ (dist (pos center) (pos n) : WithBot ℝ))) ∧
    (res.1 = ⊥ ∨ ∃ idx n, res.2 = some idx ∧ pool.slots idx = some n ∧
      (dist (pos center) (pos n) : WithBot ℝ) = res.1) := by
  have h := laneLocalArgmax_foldl_spec pos center pool (laneStrideList R tid) (⊥, none)
    (Or.inl rfl)
  refine ⟨?_, h.2⟩
  unfold laneLocalArgmax
  rw [h.1, bot_sup_eq]
  congr 1
  ext i
  simp [mem_laneStrideList_iff]

/-- The warp max-reduction of per-lane local maxima equals `pool.maxDist pos center`. -/
theorem warpReduceMax_laneLocalArgmax_eq_maxDist {R : ℕ} (pos : V → X) (center : V)
    (pool : FixedPool V R) :
    warpReduceMax (fun tid ↦ (laneLocalArgmax pos center pool tid).1) 0 =
      pool.maxDist pos center := by
  rw [warpReduceMax_lane0_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun tid _ ↦ ?_
    rw [(laneLocalArgmax_spec pos center pool tid).1]
    refine Finset.sup_le fun i _ ↦ ?_
    cases hs : pool.slots i with
    | none => simp
    | some n => exact FixedPool.dist_le_maxDist pos center hs
  · rw [FixedPool.maxDist_le_iff]
    intro i n hs
    let tid : Fin 32 := ⟨i.1 % 32, Nat.mod_lt i.1 (by omega)⟩
    have h1 :
        (dist (pos center) (pos n) : WithBot ℝ) ≤ (laneLocalArgmax pos center pool tid).1 := by
      rw [(laneLocalArgmax_spec pos center pool tid).1]
      have hmem : i ∈ Finset.univ.filter (fun j : Fin R ↦ j.1 % 32 = tid.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hle := Finset.le_sup
        (f := fun j : Fin R ↦ (pool.slots j).elim (⊥ : WithBot ℝ)
          (fun m ↦ (dist (pos center) (pos m) : WithBot ℝ))) hmem
      rw [hs] at hle
      exact hle
    exact h1.trans (Finset.le_sup (f := fun t ↦ (laneLocalArgmax pos center pool t).1)
      (Finset.mem_univ tid))

/-! #### Formalization Notes: Concrete Counterexamples for Literal Algorithm 6 Lines 23–26 -/

/-- Literal pseudocode model of Algorithm 6 Stage 3 (`main.tex:483-496`): after `warp_max`, every
lane `tid` with `d(n_close, n_far) < globalMax` and `tid == rep_idx` concurrently writes
`pool[tid] ← n_far`. -/
noncomputable def warpInsertLiteralStage3 {R : ℕ} (pos : V → X) (center : V)
    (pool : FixedPool V R) (cand : V) : FixedPool V R :=
  let globalMax := warpReduceMax (fun tid ↦ (laneLocalArgmax pos center pool tid).1) 0
  ⟨fun i : Fin R ↦
    if hlt : i.1 < 32 then
      let tid : Fin 32 := ⟨i.1, hlt⟩
      if (dist (pos center) (pos cand) : WithBot ℝ) < globalMax ∧
         (laneLocalArgmax pos center pool tid).2 = some i then
        some cand
      else
        pool.slots i
    else
      pool.slots i⟩

/-- Variant of Algorithm 6 Stage 3 adding the missing `local_max == global_max` guard while keeping
the literal `tid == rep_idx` check (`main.tex:494-495`), showing `tid == rep_idx` still fails when
`R > 32` and the farthest neighbor lies at an index `≥ 32`. -/
noncomputable def warpInsertGuardedTidCheck {R : ℕ} (pos : V → X) (center : V)
    (pool : FixedPool V R) (cand : V) : FixedPool V R :=
  let globalMax := warpReduceMax (fun tid ↦ (laneLocalArgmax pos center pool tid).1) 0
  ⟨fun i : Fin R ↦
    if hlt : i.1 < 32 then
      let tid : Fin 32 := ⟨i.1, hlt⟩
      if (dist (pos center) (pos cand) : WithBot ℝ) < globalMax ∧
         (laneLocalArgmax pos center pool tid).1 = globalMax ∧
         (laneLocalArgmax pos center pool tid).2 = some i then
        some cand
      else
        pool.slots i
    else
      pool.slots i⟩

/-- Variant of Algorithm 6 Stage 3 guarding `local_max == global_max` and writing to `rep_idx`
(fixing `R > 32`) without single-lane ballot tie-breaking, showing ties across multiple lanes still
break deduplication. -/
noncomputable def warpInsertNoTieBreak {R : ℕ} (pos : V → X) (center : V)
    (pool : FixedPool V R) (cand : V) : FixedPool V R :=
  let globalMax := warpReduceMax (fun tid ↦ (laneLocalArgmax pos center pool tid).1) 0
  ⟨fun i : Fin R ↦
    let tid : Fin 32 := ⟨i.1 % 32, Nat.mod_lt i.1 (by omega)⟩
    if (dist (pos center) (pos cand) : WithBot ℝ) < globalMax ∧
       (laneLocalArgmax pos center pool tid).1 = globalMax ∧
       (laneLocalArgmax pos center pool tid).2 = some i then
      some cand
    else
      pool.slots i⟩

private noncomputable def pt1D (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x)

private theorem dist_pt1D (a b : ℝ) : dist (pt1D a) (pt1D b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp [pt1D, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- **Counterexample 1 (`main.tex:494-496`, `R = 2`)**: on a full, compacted, deduplicated pool
`pool = [1, 10]` around center `0` in `EuclideanSpace ℝ (Fin 1)` with candidate `cand = 2`,
literal Algorithm 6 Stage 3 (`d < globalMax ∧ tid == rep_idx`) fires on BOTH lanes `0` and `1`,
writing `cand` into both slots — breaking `IsDedup` and evicting the closer neighbor `1`. -/
theorem warpInsertLiteral_duplicates_and_evicts_closest_counterexample :
    ∃ (pos : Fin 4 → EuclideanSpace ℝ (Fin 1)) (pool : FixedPool (Fin 4) 2),
      pool.IsCompacted ∧ pool.IsDedup ∧ pool.size = 2 ∧ ¬ pool.Mem 3 ∧
      (dist (pos 0) (pos 3) : WithBot ℝ) < pool.maxDist pos 0 ∧
      ¬ (warpInsertLiteralStage3 pos 0 pool 3).IsDedup ∧
      ¬ (warpInsertLiteralStage3 pos 0 pool 3).Mem 1 := by
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => pt1D 0
      | ⟨1, _⟩ => pt1D 1
      | ⟨2, _⟩ => pt1D 10
      | ⟨3, _⟩ => pt1D 2
  let pool : FixedPool (Fin 4) 2 :=
    ⟨fun i ↦ match i with | ⟨0, _⟩ => some 1 | ⟨1, _⟩ => some 2⟩
  refine ⟨pos, pool, ?_⟩
  let out := warpInsertLiteralStage3 pos 0 pool 3
  have hd01 : dist (pos 0) (pos 1) = 1 := by simp only [pos, dist_pt1D]; norm_num
  have hd02 : dist (pos 0) (pos 2) = 10 := by simp only [pos, dist_pt1D]; norm_num
  have hd03 : dist (pos 0) (pos 3) = 2 := by simp only [pos, dist_pt1D]; norm_num
  have hmax : pool.maxDist pos 0 = ((10 : ℝ) : WithBot ℝ) := by
    apply le_antisymm
    · rw [FixedPool.maxDist_le_iff]
      intro i n hi
      fin_cases i
      · have hn : n = 1 := Option.some.inj hi.symm
        subst hn; rw [hd01]; exact WithBot.coe_le_coe.mpr (by norm_num)
      · have hn : n = 2 := Option.some.inj hi.symm
        subst hn; rw [hd02]
    · have h1 : pool.slots 1 = some 2 := rfl
      simpa [hd02] using FixedPool.dist_le_maxDist pos 0 h1
  have hlane0 : laneLocalArgmax pos 0 pool 0 = (((1 : ℝ) : WithBot ℝ), some 0) := by
    have hlist : laneStrideList 2 0 = [⟨0, by omega⟩] :=
      laneStrideList_eq_singleton_of_le (by omega) (by decide)
    unfold laneLocalArgmax
    rw [hlist]
    simp [pool, hd01]
  have hlane1 : laneLocalArgmax pos 0 pool 1 = (((10 : ℝ) : WithBot ℝ), some 1) := by
    have hlist : laneStrideList 2 1 = [⟨1, by omega⟩] :=
      laneStrideList_eq_singleton_of_le (by omega) (by decide)
    unfold laneLocalArgmax
    rw [hlist]
    simp [pool, hd02]
  have hlt2 : ((2 : ℝ) : WithBot ℝ) < ((10 : ℝ) : WithBot ℝ) :=
    WithBot.coe_lt_coe.mpr (by norm_num)
  have hout0 : out.slots 0 = some 3 := by
    unfold out warpInsertLiteralStage3
    simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte,
      warpReduceMax_laneLocalArgmax_eq_maxDist, hmax, hd03, hlt2, true_and]
    change (if (laneLocalArgmax pos 0 pool 0).2 = some 0 then some 3 else pool.slots 0) = some 3
    simp [hlane0]
  have hout1 : out.slots 1 = some 3 := by
    unfold out warpInsertLiteralStage3
    simp only [Fin.val_one, Nat.one_lt_succ_succ, ↓reduceDIte,
      warpReduceMax_laneLocalArgmax_eq_maxDist, hmax, hd03, hlt2, true_and]
    change (if (laneLocalArgmax pos 0 pool 1).2 = some 1 then some 3 else pool.slots 1) = some 3
    simp [hlane1]
  have hsz : pool.size = 2 := by
    rw [FixedPool.size_eq_cap_iff]
    intro i; fin_cases i <;> simp [pool]
  refine ⟨?_, ?_, hsz, ?_, ?_, ?_, ?_⟩
  · rw [FixedPool.isCompacted_iff]
    intro i; rw [hsz]; fin_cases i <;> simp [pool]
  · rw [FixedPool.isDedup_iff]
    intro i j v hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · have h1 : v = 1 := Option.some.inj hi.symm
      have h2 : v = 2 := Option.some.inj hj.symm
      have h12 : (1 : Fin 4) = 2 := h1.symm.trans h2
      exact (by decide : (1 : Fin 4) ≠ 2) h12 |>.elim
    · have h1 : v = 2 := Option.some.inj hi.symm
      have h2 : v = 1 := Option.some.inj hj.symm
      have h21 : (2 : Fin 4) = 1 := h1.symm.trans h2
      exact (by decide : (2 : Fin 4) ≠ 1) h21 |>.elim
    · rfl
  · rw [FixedPool.mem_iff]
    rintro ⟨i, hi⟩; fin_cases i <;> simp [pool] at hi
  · rw [hmax, hd03]; exact hlt2
  · intro hdedup
    rw [FixedPool.isDedup_iff] at hdedup
    have heq : (0 : Fin 2) = 1 := hdedup hout0 hout1
    simp at heq
  · rw [FixedPool.mem_iff]
    rintro ⟨i, hi⟩
    fin_cases i
    · change out.slots 0 = some 1 at hi
      rw [hout0] at hi; simp at hi
    · change out.slots 1 = some 1 at hi
      rw [hout1] at hi; simp at hi

/-- **Counterexample 2 (`main.tex:494-496`, `R = 33 > 32`)**: even after adding the missing
`local_max == global_max` check, keeping the literal condition `tid == rep_idx` fails whenever
`R > 32` (as in the paper's `R ∈ {40, 48, 64, 96, 128}` configurations) and the unique farthest
neighbor sits at index `32`: no lane fires and the pool remains unchanged despite `cand` being
strictly closer than `maxDist`. -/
theorem warpInsertLiteral_fails_above_warpWidth_counterexample :
    ∃ (pos : Fin 35 → EuclideanSpace ℝ (Fin 1)) (pool : FixedPool (Fin 35) 33),
      pool.IsCompacted ∧ pool.IsDedup ∧ pool.size = 33 ∧ ¬ pool.Mem 34 ∧
      (dist (pos 0) (pos 34) : WithBot ℝ) < pool.maxDist pos 0 ∧
      warpInsertGuardedTidCheck pos 0 pool 34 = pool := by
  let pos : Fin 35 → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦
      if v.1 = 0 then pt1D 0
      else if v.1 = 33 then pt1D 100
      else if v.1 = 34 then pt1D 2
      else pt1D 1
  let pool : FixedPool (Fin 35) 33 :=
    ⟨fun i ↦ some ⟨i.1 + 1, by omega⟩⟩
  refine ⟨pos, pool, ?_⟩
  have hd_small : ∀ i : Fin 33, i.1 < 32 → dist (pos 0) (pos ⟨i.1 + 1, by omega⟩) = 1 := by
    intro i hi
    have h1 : (⟨i.1 + 1, by omega⟩ : Fin 35).1 ≠ 0 := by dsimp; omega
    have h2 : (⟨i.1 + 1, by omega⟩ : Fin 35).1 ≠ 33 := by dsimp; omega
    have h3 : (⟨i.1 + 1, by omega⟩ : Fin 35).1 ≠ 34 := by dsimp; omega
    simp only [pos, Fin.val_zero, ↓reduceIte, h1, h2, h3, dist_pt1D]
    norm_num
  have hd_32 : dist (pos 0) (pos ⟨33, by omega⟩) = 100 := by
    change dist (pt1D 0) (pt1D 100) = 100
    rw [dist_pt1D]
    norm_num
  have hd_34 : dist (pos 0) (pos 34) = 2 := by
    change dist (pt1D 0) (pt1D 2) = 2
    rw [dist_pt1D]
    norm_num
  have hmax : pool.maxDist pos 0 = ((100 : ℝ) : WithBot ℝ) := by
    apply le_antisymm
    · rw [FixedPool.maxDist_le_iff]
      intro i n hs
      simp only [pool, Option.some.injEq] at hs
      subst hs
      by_cases hi : i.1 < 32
      · rw [hd_small i hi]; exact WithBot.coe_le_coe.mpr (by norm_num)
      · have hi32 : i.1 = 32 := by omega
        have hfin : (⟨i.1 + 1, by omega⟩ : Fin 35) = ⟨33, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, hd_32]
    · have h32 : pool.slots ⟨32, by omega⟩ = some ⟨33, by omega⟩ := rfl
      have hle := FixedPool.dist_le_maxDist pos 0 h32
      rwa [hd_32] at hle
  have hsz : pool.size = 33 := by
    rw [FixedPool.size_eq_cap_iff]
    intro i; simp [pool]
  refine ⟨?_, ?_, hsz, ?_, ?_, ?_⟩
  · rw [FixedPool.isCompacted_iff]
    intro i; rw [hsz]; simp [pool, i.2]
  · rw [FixedPool.isDedup_iff]
    intro i j v hi hj
    simp only [pool, Option.some.injEq] at hi hj
    have hval := congrArg Fin.val (hi.trans hj.symm)
    dsimp at hval
    exact Fin.ext (by omega)
  · rw [FixedPool.mem_iff]
    rintro ⟨i, hi⟩
    simp only [pool, Option.some.injEq] at hi
    have hval := congrArg Fin.val hi
    dsimp at hval
    omega
  · rw [hmax, hd_34]; exact WithBot.coe_lt_coe.mpr (by norm_num)
  · apply FixedPool.ext
    funext i
    unfold warpInsertGuardedTidCheck
    dsimp only
    by_cases hlt : i.1 < 32
    · simp only [hlt, ↓reduceDIte, warpReduceMax_laneLocalArgmax_eq_maxDist, hmax]
      by_cases hi0 : i.1 = 0
      · have hlane0 : (laneLocalArgmax pos 0 pool ⟨i.1, hlt⟩).2 = some ⟨32, by omega⟩ := by
          have hfin0 : (⟨i.1, hlt⟩ : Fin 32) = 0 := Fin.ext hi0
          rw [hfin0]
          unfold laneLocalArgmax
          rw [laneStrideList_33_zero]
          simp only [List.foldl_cons, List.foldl_nil, pool]
          have h0 : dist (pos 0) (pos ⟨1, by decide⟩) = 1 := hd_small ⟨0, by decide⟩ (by decide)
          have hlt0 : (⊥ : WithBot ℝ) < ((1 : ℝ) : WithBot ℝ) := WithBot.bot_lt_coe _
          have hlt32 : ((1 : ℝ) : WithBot ℝ) < ((100 : ℝ) : WithBot ℝ) :=
            WithBot.coe_lt_coe.mpr (by norm_num)
          have h0' : dist (pos 0) (pos ⟨0 + 1, by decide⟩) = 1 := h0
          have h32' : dist (pos 0) (pos ⟨32 + 1, by decide⟩) = 100 := hd_32
          rw [h0', h32', ite_eq_left_iff.mpr (fun h ↦ (h hlt0).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hlt32).elim)]
        have hne : (laneLocalArgmax pos 0 pool ⟨i.1, hlt⟩).2 ≠ some i := by
          rw [hlane0]
          intro heq
          have hv := congrArg Fin.val (Option.some.inj heq)
          dsimp at hv
          omega
        exact ite_eq_right_iff.mpr (fun h ↦ (hne h.2.2).elim)
      · have hlt100 : (laneLocalArgmax pos 0 pool ⟨i.1, hlt⟩).1 ≠ ((100 : ℝ) : WithBot ℝ) := by
          rw [(laneLocalArgmax_spec pos 0 pool ⟨i.1, hlt⟩).1]
          have hle1 :
              (Finset.univ.filter (fun j : Fin 33 ↦ j.1 % 32 = i.1)).sup
                (fun j ↦ (pool.slots j).elim (⊥ : WithBot ℝ)
                  (fun n ↦ (dist (pos 0) (pos n) : WithBot ℝ))) ≤
                ((1 : ℝ) : WithBot ℝ) := by
            refine Finset.sup_le fun j hj ↦ ?_
            have hmod : j.1 % 32 = i.1 := (Finset.mem_filter.mp hj).2
            have hjlt : j.1 < 32 := by omega
            simp only [pool, Option.elim_some, hd_small j hjlt, le_rfl]
          intro heq
          rw [heq] at hle1
          have : (100 : ℝ) ≤ 1 := WithBot.coe_le_coe.mp hle1
          linarith
        exact ite_eq_right_iff.mpr (fun h ↦ (hlt100 h.2.1).elim)
    · simp only [hlt, ↓reduceDIte]

/-- **Counterexample 3 (`main.tex:494-496`, tie-breaking across lanes)**: even after guarding
`local_max == global_max` and writing to `rep_idx`, if two distinct lanes tie for `global_max`
(e.g. neighbors at `10` and `-10` around center `0`), both lanes overwrite their slots with `cand`
unless a single winning lane is elected via `_ballot`, breaking `IsDedup`. -/
theorem warpInsertLiteral_tie_duplicates_counterexample :
    ∃ (pos : Fin 4 → EuclideanSpace ℝ (Fin 1)) (pool : FixedPool (Fin 4) 2),
      pool.IsCompacted ∧ pool.IsDedup ∧ pool.size = 2 ∧ ¬ pool.Mem 3 ∧
      (dist (pos 0) (pos 3) : WithBot ℝ) < pool.maxDist pos 0 ∧
      ¬ (warpInsertNoTieBreak pos 0 pool 3).IsDedup := by
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => pt1D 0
      | ⟨1, _⟩ => pt1D 10
      | ⟨2, _⟩ => pt1D (-10)
      | ⟨3, _⟩ => pt1D 2
  let pool : FixedPool (Fin 4) 2 :=
    ⟨fun i ↦ match i with | ⟨0, _⟩ => some 1 | ⟨1, _⟩ => some 2⟩
  refine ⟨pos, pool, ?_⟩
  let out := warpInsertNoTieBreak pos 0 pool 3
  have hd01 : dist (pos 0) (pos 1) = 10 := by simp only [pos, dist_pt1D]; norm_num
  have hd02 : dist (pos 0) (pos 2) = 10 := by simp only [pos, dist_pt1D]; norm_num
  have hd03 : dist (pos 0) (pos 3) = 2 := by simp only [pos, dist_pt1D]; norm_num
  have hmax : pool.maxDist pos 0 = ((10 : ℝ) : WithBot ℝ) := by
    apply le_antisymm
    · rw [FixedPool.maxDist_le_iff]
      intro i n hi
      fin_cases i
      · have hn : n = 1 := Option.some.inj hi.symm
        subst hn; rw [hd01]
      · have hn : n = 2 := Option.some.inj hi.symm
        subst hn; rw [hd02]
    · have h0 : pool.slots 0 = some 1 := rfl
      simpa [hd01] using FixedPool.dist_le_maxDist pos 0 h0
  have hlane0 : laneLocalArgmax pos 0 pool 0 = (((10 : ℝ) : WithBot ℝ), some 0) := by
    have hlist : laneStrideList 2 0 = [⟨0, by omega⟩] :=
      laneStrideList_eq_singleton_of_le (by omega) (by decide)
    unfold laneLocalArgmax
    rw [hlist]
    simp [pool, hd01]
  have hlane1 : laneLocalArgmax pos 0 pool 1 = (((10 : ℝ) : WithBot ℝ), some 1) := by
    have hlist : laneStrideList 2 1 = [⟨1, by omega⟩] :=
      laneStrideList_eq_singleton_of_le (by omega) (by decide)
    unfold laneLocalArgmax
    rw [hlist]
    simp [pool, hd02]
  have hlt2 : ((2 : ℝ) : WithBot ℝ) < ((10 : ℝ) : WithBot ℝ) :=
    WithBot.coe_lt_coe.mpr (by norm_num)
  have hout0 : out.slots 0 = some 3 := by
    unfold out warpInsertNoTieBreak
    simp only [warpReduceMax_laneLocalArgmax_eq_maxDist, hmax, hd03, hlt2, true_and]
    change (if (laneLocalArgmax pos 0 pool 0).1 = ↑(10 : ℝ) ∧
        (laneLocalArgmax pos 0 pool 0).2 = some 0 then some 3 else pool.slots 0) = some 3
    simp [hlane0]
  have hout1 : out.slots 1 = some 3 := by
    unfold out warpInsertNoTieBreak
    simp only [warpReduceMax_laneLocalArgmax_eq_maxDist, hmax, hd03, hlt2, true_and]
    change (if (laneLocalArgmax pos 0 pool 1).1 = ↑(10 : ℝ) ∧
        (laneLocalArgmax pos 0 pool 1).2 = some 1 then some 3 else pool.slots 1) = some 3
    simp [hlane1]
  have hsz : pool.size = 2 := by
    rw [FixedPool.size_eq_cap_iff]
    intro i; fin_cases i <;> simp [pool]
  refine ⟨?_, ?_, hsz, ?_, ?_, ?_⟩
  · rw [FixedPool.isCompacted_iff]
    intro i; rw [hsz]; fin_cases i <;> simp [pool]
  · rw [FixedPool.isDedup_iff]
    intro i j v hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · have h1 : v = 1 := Option.some.inj hi.symm
      have h2 : v = 2 := Option.some.inj hj.symm
      have h12 : (1 : Fin 4) = 2 := h1.symm.trans h2
      exact (by decide : (1 : Fin 4) ≠ 2) h12 |>.elim
    · have h1 : v = 2 := Option.some.inj hi.symm
      have h2 : v = 1 := Option.some.inj hj.symm
      have h21 : (2 : Fin 4) = 1 := h1.symm.trans h2
      exact (by decide : (2 : Fin 4) ≠ 1) h21 |>.elim
    · rfl
  · rw [FixedPool.mem_iff]
    rintro ⟨i, hi⟩; fin_cases i <;> simp [pool] at hi
  · rw [hmax, hd03]; exact hlt2
  · intro hdedup
    rw [FixedPool.isDedup_iff] at hdedup
    have heq : (0 : Fin 2) = 1 := hdedup hout0 hout1
    simp at heq

/-! #### Repaired `WARP_INSERT` (Max-Reduction + Ballot Leader Election, `main.tex:458, 503`) -/

/-- Repaired warp-level insertion (`WARP_INSERT`, Algorithm 6 `main.tex:458-503`):
1. Stage 1 (`warpDedupMask`): skip if `cand` already exists in `pool`.
2. Stage 2: directly insert at `pool.size` if `pool.size < R`.
3. Stage 3: compute `globalMax` via `warpReduceMax`, elect a single winning lane via
   `warpBallot (localMax == globalMax)` + `lowestSetLane`, and replace its `rep_idx` slot with
   `cand` iff `d(center, cand) < globalMax`. -/
noncomputable def warpInsert [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    (pool : FixedPool V R) (cand : V) : FixedPool V R :=
  if warpDedupMask pool cand ≠ 0#32 then
    pool
  else if hlt : pool.size < R then
    pool.setSlot ⟨pool.size, hlt⟩ (some cand)
  else
    let globalMax := warpReduceMax (fun tid ↦ (laneLocalArgmax pos center pool tid).1) 0
    if (dist (pos center) (pos cand) : WithBot ℝ) < globalMax then
      let winMask := warpBallot fun tid : Fin 32 ↦
        decide ((laneLocalArgmax pos center pool tid).1 = globalMax)
      match lowestSetLane winMask with
      | none => pool
      | some winLane =>
        match (laneLocalArgmax pos center pool winLane).2 with
        | none => pool
        | some idx => pool.setSlot idx (some cand)
    else
      pool

/-- Stage 1 idempotence: if `cand` already exists in `pool`, `warpInsert` leaves `pool`
unchanged. -/
theorem warpInsert_of_mem [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {pool : FixedPool V R} {cand : V} (hmem : pool.Mem cand) :
    warpInsert pos center pool cand = pool := by
  unfold warpInsert
  have hmask : warpDedupMask pool cand ≠ 0#32 := (warpDedupMask_ne_zero_iff pool cand).mpr hmem
  exact ite_eq_left_iff.mpr fun h ↦ (h hmask).elim

/-- Stage 2 specification: if `cand ∉ pool` and `pool.size < R`, `warpInsert` places `cand` in
slot `pool.size`. -/
theorem warpInsert_of_not_full [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {pool : FixedPool V R} {cand : V} (hnot : ¬ pool.Mem cand) (hlt : pool.size < R) :
    warpInsert pos center pool cand = pool.setSlot ⟨pool.size, hlt⟩ (some cand) := by
  unfold warpInsert
  have hmask : ¬ warpDedupMask pool cand ≠ 0#32 := by
    rw [warpDedupMask_ne_zero_iff]
    exact hnot
  simp only [hmask, ↓reduceIte, hlt, ↓reduceDIte]

/-- Stage 3 no-op specification: when full and `d(center, cand) ≥ maxDist`, `warpInsert` leaves
`pool` unchanged. -/
theorem warpInsert_of_full_ge [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {pool : FixedPool V R} {cand : V} (hnot : ¬ pool.Mem cand) (hfull : pool.size = R)
    (hge : pool.maxDist pos center ≤ (dist (pos center) (pos cand) : WithBot ℝ)) :
    warpInsert pos center pool cand = pool := by
  unfold warpInsert
  have hmask : ¬ warpDedupMask pool cand ≠ 0#32 := by
    rw [warpDedupMask_ne_zero_iff]
    exact hnot
  have hnlt : ¬ pool.size < R := by omega
  have hnlt_d : ¬ (dist (pos center) (pos cand) : WithBot ℝ) <
      warpReduceMax (fun tid ↦ (laneLocalArgmax pos center pool tid).1) 0 := by
    rw [warpReduceMax_laneLocalArgmax_eq_maxDist]
    exact not_lt.mpr hge
  simp only [hmask, ↓reduceIte, hnlt, ↓reduceDIte, hnlt_d]

/-- Stage 3 replacement specification: when full (`pool.size = R`), `cand ∉ pool`, and
`d(center, cand) < maxDist`, `warpInsert` replaces exactly one slot `idx` attaining `maxDist` with
`some cand`. -/
theorem warpInsert_of_full_lt [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {pool : FixedPool V R} {cand : V} (hnot : ¬ pool.Mem cand) (hfull : pool.size = R)
    (hlt : (dist (pos center) (pos cand) : WithBot ℝ) < pool.maxDist pos center) :
    ∃ (idx : Fin R) (old : V),
      pool.slots idx = some old ∧
      (dist (pos center) (pos old) : WithBot ℝ) = pool.maxDist pos center ∧
      warpInsert pos center pool cand = pool.setSlot idx (some cand) := by
  have hne_bot : pool.maxDist pos center ≠ ⊥ := by
    intro hbot
    rw [hbot] at hlt
    exact not_lt_bot hlt
  have hpos : 0 < pool.size := by
    by_contra h0
    have hzero : pool.size = 0 := by omega
    have hall := (FixedPool.size_eq_zero_iff pool).mp hzero
    exact hne_bot ((FixedPool.maxDist_eq_bot_iff pos center pool).mpr hall)
  obtain ⟨i₀, n₀, hi₀, hmax₀⟩ := FixedPool.exists_slot_eq_maxDist pos center hpos
  let globalMax := warpReduceMax (fun tid ↦ (laneLocalArgmax pos center pool tid).1) 0
  have hgm : globalMax = pool.maxDist pos center :=
    warpReduceMax_laneLocalArgmax_eq_maxDist pos center pool
  let tid₀ : Fin 32 := ⟨i₀.1 % 32, Nat.mod_lt i₀.1 (by omega)⟩
  have htid₀_eq : (laneLocalArgmax pos center pool tid₀).1 = globalMax := by
    apply le_antisymm
    · have hsup := Finset.le_sup (f := fun t : Fin 32 ↦ (laneLocalArgmax pos center pool t).1)
        (Finset.mem_univ tid₀)
      simpa [globalMax, warpReduceMax_lane0_eq_sup] using hsup
    · rw [hgm, ← hmax₀, (laneLocalArgmax_spec pos center pool tid₀).1]
      have hmem : i₀ ∈ Finset.univ.filter (fun j : Fin R ↦ j.1 % 32 = tid₀.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
      have hle := Finset.le_sup
        (f := fun j : Fin R ↦ (pool.slots j).elim (⊥ : WithBot ℝ)
          (fun m ↦ (dist (pos center) (pos m) : WithBot ℝ))) hmem
      rw [hi₀] at hle
      exact hle
  let winMask := warpBallot fun tid : Fin 32 ↦
    decide ((laneLocalArgmax pos center pool tid).1 = globalMax)
  have hwin_ne : winMask ≠ 0#32 :=
    (warpBallot_ne_zero_iff _).mpr ⟨tid₀, decide_eq_true htid₀_eq⟩
  obtain ⟨winLane, hlow, hbit⟩ := lowestSetLane_spec hwin_ne
  have hwin_eq : (laneLocalArgmax pos center pool winLane).1 = globalMax := by
    simp only [winMask, warpBallot_getElem, decide_eq_true_eq] at hbit
    exact hbit
  rcases (laneLocalArgmax_spec pos center pool winLane).2 with hbot | ⟨idx, old, hrep, hslot, hd⟩
  · exfalso
    rw [hwin_eq, hgm] at hbot
    exact hne_bot hbot
  · refine ⟨idx, old, hslot, ?_, ?_⟩
    · rw [hd, hwin_eq, hgm]
    · unfold warpInsert
      have hmask : ¬ warpDedupMask pool cand ≠ 0#32 := by
        rw [warpDedupMask_ne_zero_iff]; exact hnot
      have hnlt : ¬ pool.size < R := by omega
      have hlt' : (dist (pos center) (pos cand) : WithBot ℝ) < globalMax := by
        rwa [hgm]
      simp only [hmask, ↓reduceIte, hnlt, ↓reduceDIte]
      change (if (dist (pos center) (pos cand) : WithBot ℝ) < globalMax then
        match lowestSetLane winMask with
        | none => pool
        | some w =>
          match (laneLocalArgmax pos center pool w).2 with
          | none => pool
          | some j => pool.setSlot j (some cand)
        else pool) = pool.setSlot idx (some cand)
      simp only [hlt', ↓reduceIte, hlow, hrep]

/-- `warpInsert` preserves the compacted-buffer invariant `IsCompacted`. -/
theorem warpInsert_preserves_compacted [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {pool : FixedPool V R} (hc : pool.IsCompacted) (cand : V) :
    (warpInsert pos center pool cand).IsCompacted := by
  by_cases hmem : pool.Mem cand
  · rw [warpInsert_of_mem pos center hmem]; exact hc
  · by_cases hlt : pool.size < R
    · rw [warpInsert_of_not_full pos center hmem hlt]
      exact (FixedPool.setSlot_size_compacted hc hlt cand).2
    · have hfull : pool.size = R := le_antisymm pool.size_le (Nat.le_of_not_lt hlt)
      by_cases hd : (dist (pos center) (pos cand) : WithBot ℝ) < pool.maxDist pos center
      · obtain ⟨idx, old, hslot, _, heq⟩ := warpInsert_of_full_lt pos center hmem hfull hd
        rw [heq]
        exact (FixedPool.setSlot_occupied_size_compacted (by simp [hslot]) cand).2 hc
      · rw [warpInsert_of_full_ge pos center hmem hfull (not_lt.mp hd)]
        exact hc

/-- `warpInsert` preserves deduplication `IsDedup`. -/
theorem warpInsert_preserves_dedup [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {pool : FixedPool V R} (hd : pool.IsDedup) (cand : V) :
    (warpInsert pos center pool cand).IsDedup := by
  by_cases hmem : pool.Mem cand
  · rw [warpInsert_of_mem pos center hmem]; exact hd
  · by_cases hlt : pool.size < R
    · rw [warpInsert_of_not_full pos center hmem hlt]
      exact FixedPool.setSlot_isDedup_of_not_mem hd hmem
    · have hfull : pool.size = R := le_antisymm pool.size_le (Nat.le_of_not_lt hlt)
      by_cases hdist : (dist (pos center) (pos cand) : WithBot ℝ) < pool.maxDist pos center
      · obtain ⟨idx, _, _, _, heq⟩ := warpInsert_of_full_lt pos center hmem hfull hdist
        rw [heq]
        exact FixedPool.setSlot_isDedup_of_not_mem hd hmem
      · rw [warpInsert_of_full_ge pos center hmem hfull (not_lt.mp hdist)]
        exact hd

/-- Every member of `warpInsert pos center pool cand` either already belonged to `pool` or equals
`cand`. -/
theorem mem_warpInsert_subset [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    (pool : FixedPool V R) (cand w : V) (hw : (warpInsert pos center pool cand).Mem w) :
    w = cand ∨ pool.Mem w := by
  by_cases hmem : pool.Mem cand
  · rw [warpInsert_of_mem pos center hmem] at hw
    exact Or.inr hw
  · by_cases hlt : pool.size < R
    · rw [warpInsert_of_not_full pos center hmem hlt, FixedPool.mem_setSlot_iff] at hw
      rcases hw with rfl | ⟨i, _, hi⟩
      · exact Or.inl rfl
      · exact Or.inr ((FixedPool.mem_iff pool w).mpr ⟨i, hi⟩)
    · have hfull : pool.size = R := le_antisymm pool.size_le (Nat.le_of_not_lt hlt)
      by_cases hdist : (dist (pos center) (pos cand) : WithBot ℝ) < pool.maxDist pos center
      · obtain ⟨idx, _, _, _, heq⟩ := warpInsert_of_full_lt pos center hmem hfull hdist
        rw [heq, FixedPool.mem_setSlot_iff] at hw
        rcases hw with rfl | ⟨i, _, hi⟩
        · exact Or.inl rfl
        · exact Or.inr ((FixedPool.mem_iff pool w).mpr ⟨i, hi⟩)
      · rw [warpInsert_of_full_ge pos center hmem hfull (not_lt.mp hdist)] at hw
        exact Or.inr hw

/-- Strict Lyapunov descent: on a full pool replacement (`d(center, cand) < maxDist`), `warpInsert`
strictly decreases `sumDist` and does not increase `maxDist` or `minDist`. -/
theorem warpInsert_sumDist_lt_of_full [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {pool : FixedPool V R} {cand : V} (hnot : ¬ pool.Mem cand) (hfull : pool.size = R)
    (hlt : (dist (pos center) (pos cand) : WithBot ℝ) < pool.maxDist pos center) :
    (warpInsert pos center pool cand).sumDist pos center < pool.sumDist pos center ∧
    (warpInsert pos center pool cand).maxDist pos center ≤ pool.maxDist pos center ∧
    (warpInsert pos center pool cand).minDist pos center ≤ pool.minDist pos center := by
  obtain ⟨idx, old, hslot, hmax, heq⟩ := warpInsert_of_full_lt pos center hnot hfull hlt
  have hlt_real : dist (pos center) (pos cand) < dist (pos center) (pos old) := by
    rw [← hmax] at hlt
    exact WithBot.coe_lt_coe.mp hlt
  rw [heq]
  have hsum := FixedPool.sumDist_setSlot_of_some pos center hslot cand
  have hmm := FixedPool.minDist_maxDist_setSlot_le pos center hslot (le_of_lt hlt_real)
  exact ⟨by linarith, hmm.2, hmm.1⟩

/-- Monotonicity of `minDist` under `warpInsert`: for every compacted pool, inserting any candidate
never increases `minDist`. -/
theorem warpInsert_minDist_le [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {pool : FixedPool V R} (hc : pool.IsCompacted) (cand : V) :
    (warpInsert pos center pool cand).minDist pos center ≤ pool.minDist pos center := by
  by_cases hmem : pool.Mem cand
  · rw [warpInsert_of_mem pos center hmem]
  · by_cases hlt : pool.size < R
    · rw [warpInsert_of_not_full pos center hmem hlt]
      have hnone : pool.slots ⟨pool.size, hlt⟩ = none :=
        FixedPool.slots_eq_none_of_ge_size hc le_rfl
      exact (FixedPool.minDist_setSlot_of_none_le pos center hnone cand).1
    · have hfull : pool.size = R := le_antisymm pool.size_le (Nat.le_of_not_lt hlt)
      by_cases hdist : (dist (pos center) (pos cand) : WithBot ℝ) < pool.maxDist pos center
      · exact (warpInsert_sumDist_lt_of_full pos center hmem hfull hdist).2.2
      · rw [warpInsert_of_full_ge pos center hmem hfull (not_lt.mp hdist)]

/-- When `0 < R` and `pool` is compacted, after `warpInsert pos center pool cand` the pool's
minimum distance is at most `dist (pos center) (pos cand)`. -/
theorem warpInsert_minDist_le_cand [DecidableEq V] {R : ℕ} (hR : 0 < R) (pos : V → X)
    (center : V) {pool : FixedPool V R} (hc : pool.IsCompacted) (cand : V) :
    (warpInsert pos center pool cand).minDist pos center ≤
      (dist (pos center) (pos cand) : WithTop ℝ) := by
  by_cases hmem : pool.Mem cand
  · rw [warpInsert_of_mem pos center hmem]
    rw [FixedPool.mem_iff] at hmem
    rcases hmem with ⟨i, hi⟩
    exact FixedPool.minDist_le_dist pos center hi
  · by_cases hlt : pool.size < R
    · rw [warpInsert_of_not_full pos center hmem hlt]
      have hnone : pool.slots ⟨pool.size, hlt⟩ = none :=
        FixedPool.slots_eq_none_of_ge_size hc le_rfl
      exact (FixedPool.minDist_setSlot_of_none_le pos center hnone cand).2
    · have hfull : pool.size = R := le_antisymm pool.size_le (Nat.le_of_not_lt hlt)
      by_cases hdist : (dist (pos center) (pos cand) : WithBot ℝ) < pool.maxDist pos center
      · obtain ⟨idx, _, _, _, heq⟩ := warpInsert_of_full_lt pos center hmem hfull hdist
        rw [heq]
        exact FixedPool.minDist_le_dist pos center (FixedPool.setSlot_slots_same pool idx _)
      · rw [warpInsert_of_full_ge pos center hmem hfull (not_lt.mp hdist)]
        have hpos : 0 < pool.size := by omega
        obtain ⟨idx, old, hslot, hmax⟩ := FixedPool.exists_slot_eq_maxDist pos center hpos
        have hle1 : pool.minDist pos center ≤ (dist (pos center) (pos old) : WithTop ℝ) :=
          FixedPool.minDist_le_dist pos center hslot
        have hle2 : dist (pos center) (pos old) ≤ dist (pos center) (pos cand) := by
          have hge := not_lt.mp hdist
          rw [← hmax] at hge
          exact WithBot.coe_le_coe.mp hge
        exact hle1.trans (WithTop.coe_le_coe.mpr hle2)

/-! ### Batch Insertion, Top-`R` Invariant, and Interleaving-Invariance (Confluence) -/

/-- Sequential fold of `warpInsert` over a list of candidate neighbors (representing an arbitrary
linearization / warp interleaving of concurrent insertions into `pool_2[center]`). -/
noncomputable def warpInsertList [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    (init : FixedPool V R) (L : List V) : FixedPool V R :=
  L.foldl (fun acc x ↦ warpInsert pos center acc x) init

/-- `warpInsertList` on the empty list is the identity. -/
@[simp]
theorem warpInsertList_nil [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    (init : FixedPool V R) : warpInsertList pos center init [] = init := by
  rfl

/-- `warpInsertList` unfolds on `cons`. -/
@[simp]
theorem warpInsertList_cons [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    (init : FixedPool V R) (a : V) (t : List V) :
    warpInsertList pos center init (a :: t) =
      warpInsertList pos center (warpInsert pos center init a) t := by
  rfl

/-- `warpInsertList` distributes over list append. -/
theorem warpInsertList_append [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    (init : FixedPool V R) (L₁ L₂ : List V) :
    warpInsertList pos center init (L₁ ++ L₂) =
      warpInsertList pos center (warpInsertList pos center init L₁) L₂ :=
  List.foldl_append

/-- `warpInsertList` preserves `IsCompacted` and `IsDedup`, and never increases `minDist`. -/
theorem warpInsertList_preserves_invariants [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {init : FixedPool V R} (hc : init.IsCompacted) (hd : init.IsDedup) (L : List V) :
    (warpInsertList pos center init L).IsCompacted ∧
    (warpInsertList pos center init L).IsDedup ∧
    (warpInsertList pos center init L).minDist pos center ≤ init.minDist pos center := by
  induction L generalizing init with
  | nil => exact ⟨hc, hd, le_rfl⟩
  | cons a t ih =>
    have hc1 := warpInsert_preserves_compacted pos center hc a
    have hd1 := warpInsert_preserves_dedup pos center hd a
    have hm1 := warpInsert_minDist_le pos center hc a
    obtain ⟨hc2, hd2, hm2⟩ := ih hc1 hd1
    exact ⟨hc2, hd2, hm2.trans hm1⟩

/-- Every member of `warpInsertList pos center init L` either belonged to `init` or came from
`L`. -/
theorem mem_warpInsertList_subset [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    (init : FixedPool V R) (L : List V) (w : V)
    (hw : (warpInsertList pos center init L).Mem w) :
    w ∈ L ∨ init.Mem w := by
  induction L generalizing init with
  | nil => exact Or.inr hw
  | cons a t ih =>
    rw [warpInsertList_cons] at hw
    rcases ih (warpInsert pos center init a) hw with ht | hinit
    · exact Or.inl (List.mem_cons_of_mem a ht)
    · rcases mem_warpInsert_subset pos center init a w hinit with rfl | hm
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hm

/-- If `cand ∈ L`, `0 < R`, and `init` is compacted, then after `warpInsertList pos center init L`
the pool's minimum distance is at most `dist (pos center) (pos cand)`. -/
theorem warpInsertList_minDist_le_of_mem [DecidableEq V] {R : ℕ} (hR : 0 < R) (pos : V → X)
    (center : V) {init : FixedPool V R} (hc : init.IsCompacted) {L : List V} {cand : V}
    (hmem : cand ∈ L) :
    (warpInsertList pos center init L).minDist pos center ≤
      (dist (pos center) (pos cand) : WithTop ℝ) := by
  have hmono : ∀ (p : FixedPool V R) (l : List V), p.IsCompacted →
      (warpInsertList pos center p l).minDist pos center ≤ p.minDist pos center := by
    intro p l hp
    induction l generalizing p with
    | nil => exact le_rfl
    | cons b rest ih' =>
      exact (ih' _ (warpInsert_preserves_compacted pos center hp b)).trans
        (warpInsert_minDist_le pos center hp b)
  induction L generalizing init with
  | nil => cases hmem
  | cons a t ih =>
    rcases List.mem_cons.mp hmem with rfl | ht
    · have h1 := warpInsert_minDist_le_cand hR pos center hc cand
      have hc1 := warpInsert_preserves_compacted pos center hc cand
      exact (hmono _ t hc1).trans h1
    · exact ih (warpInsert_preserves_compacted pos center hc a) ht

/-- Canonical top-`R` invariant for a fixed-capacity pool `p` with respect to a set `S` of
offered candidates: `p` is compacted, deduplicated, holds `min |S| R` elements from `S`, and every
retained element is at least as close to `center` as every omitted element of `S`. -/
def IsTopRPool [DecidableEq V] {R : ℕ} (pos : V → X) (center : V) (S : Finset V)
    (p : FixedPool V R) : Prop :=
  p.IsCompacted ∧ p.IsDedup ∧ p.entryFinset ⊆ S ∧ p.size = min S.card R ∧
  ∀ a ∈ p.entryFinset, ∀ b ∈ S \ p.entryFinset,
    dist (pos center) (pos a) ≤ dist (pos center) (pos b)

/-- The empty pool satisfies `IsTopRPool` for `S = ∅`. -/
theorem isTopRPool_empty [DecidableEq V] {R : ℕ} (pos : V → X) (center : V) :
    IsTopRPool pos center (∅ : Finset V) (FixedPool.empty V R) := by
  refine ⟨FixedPool.isCompacted_empty, FixedPool.isDedup_empty, by simp, by simp, ?_⟩
  intro a ha
  simp at ha

/-- `warpInsert` preserves `IsTopRPool` while advancing the seen candidate set from `S` to
`insert cand S`. -/
theorem isTopRPool_warpInsert [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    {S : Finset V} {p : FixedPool V R} (htop : IsTopRPool pos center S p) (cand : V) :
    IsTopRPool pos center (insert cand S) (warpInsert pos center p cand) := by
  rcases htop with ⟨hc, hd, hsub, hsz, hord⟩
  by_cases hS : cand ∈ S
  · have hins : insert cand S = S := Finset.insert_eq_of_mem hS
    rw [hins]
    by_cases hmem : p.Mem cand
    · rw [warpInsert_of_mem pos center hmem]
      exact ⟨hc, hd, hsub, hsz, hord⟩
    · have hnot_fin : cand ∉ p.entryFinset := by
        rwa [FixedPool.mem_entryFinset_iff]
      have hcard_lt : p.entryFinset.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq ↦ hnot_fin (heq ▸ hS)⟩)
      rw [FixedPool.card_entryFinset_of_isDedup hd] at hcard_lt
      have hfull : p.size = R := by omega
      have hge : p.maxDist pos center ≤ (dist (pos center) (pos cand) : WithBot ℝ) := by
        rw [FixedPool.maxDist_le_iff]
        intro i a hs
        have ha : a ∈ p.entryFinset :=
          (FixedPool.mem_entryFinset_iff p a).mpr ((FixedPool.mem_iff p a).mpr ⟨i, hs⟩)
        have hcand : cand ∈ S \ p.entryFinset := Finset.mem_sdiff.mpr ⟨hS, hnot_fin⟩
        exact WithBot.coe_le_coe.mpr (hord a ha cand hcand)
      rw [warpInsert_of_full_ge pos center hmem hfull hge]
      exact ⟨hc, hd, hsub, hsz, hord⟩
  · have hnot_mem : ¬ p.Mem cand := fun hm ↦
      hS (hsub ((FixedPool.mem_entryFinset_iff p cand).mpr hm))
    have hcard_ins : (insert cand S).card = S.card + 1 := Finset.card_insert_of_notMem hS
    by_cases hlt : p.size < R
    · have hEqS : p.entryFinset = S := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [FixedPool.card_entryFinset_of_isDedup hd]
        omega
      have heq_ins := warpInsert_of_not_full pos center hnot_mem hlt
      rw [heq_ins]
      have hsc := FixedPool.setSlot_size_compacted hc hlt cand
      have hd' := FixedPool.setSlot_isDedup_of_not_mem hd (idx := ⟨p.size, hlt⟩) hnot_mem
      have hfin' :
          (p.setSlot ⟨p.size, hlt⟩ (some cand)).entryFinset = insert cand S := by
        ext w
        rw [FixedPool.mem_entryFinset_iff, FixedPool.mem_setSlot_iff, Finset.mem_insert, ← hEqS,
            FixedPool.mem_entryFinset_iff, FixedPool.mem_iff]
        constructor
        · rintro (rfl | ⟨i, _, hi⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨i, hi⟩
        · rintro (rfl | ⟨i, hi⟩)
          · exact Or.inl rfl
          · refine Or.inr ⟨i, ?_, hi⟩
            intro hidx
            subst hidx
            have hnone : p.slots ⟨p.size, hlt⟩ = none :=
              FixedPool.slots_eq_none_of_ge_size hc le_rfl
            rw [hnone] at hi
            cases hi
      refine ⟨hsc.2, hd', by rw [hfin'], ?_, ?_⟩
      · rw [hsc.1, hcard_ins]; omega
      · intro a _ b hb
        rw [hfin', Finset.sdiff_self] at hb
        exact (Finset.notMem_empty b hb).elim
    · have hfull : p.size = R := le_antisymm p.size_le (Nat.le_of_not_lt hlt)
      by_cases hdist : (dist (pos center) (pos cand) : WithBot ℝ) < p.maxDist pos center
      · obtain ⟨idx, old, hslot, hmax, heq⟩ := warpInsert_of_full_lt pos center hnot_mem hfull hdist
        rw [heq]
        have hsc := FixedPool.setSlot_occupied_size_compacted (by rw [hslot]; rfl) cand
        have hd' := FixedPool.setSlot_isDedup_of_not_mem hd (idx := idx) hnot_mem
        have hold_mem : old ∈ p.entryFinset :=
          (FixedPool.mem_entryFinset_iff p old).mpr ((FixedPool.mem_iff p old).mpr ⟨idx, hslot⟩)
        have hfin' :
            (p.setSlot idx (some cand)).entryFinset = insert cand (p.entryFinset.erase old) := by
          ext w
          rw [FixedPool.mem_entryFinset_iff, FixedPool.mem_setSlot_iff, Finset.mem_insert,
              Finset.mem_erase, FixedPool.mem_entryFinset_iff, FixedPool.mem_iff]
          constructor
          · rintro (rfl | ⟨i, hne, hi⟩)
            · exact Or.inl rfl
            · refine Or.inr ⟨?_, ⟨i, hi⟩⟩
              rintro rfl
              rw [FixedPool.isDedup_iff] at hd
              exact hne (hd hi hslot)
          · rintro (rfl | ⟨hne, ⟨i, hi⟩⟩)
            · exact Or.inl rfl
            · refine Or.inr ⟨i, ?_, hi⟩
              intro heq_i
              subst heq_i
              rw [hslot] at hi
              exact hne (Option.some.inj hi).symm
        have hsub' : (p.setSlot idx (some cand)).entryFinset ⊆ insert cand S := by
          rw [hfin']
          exact Finset.insert_subset_insert cand ((Finset.erase_subset old _).trans hsub)
        refine ⟨hsc.2 hc, hd', hsub', ?_, ?_⟩
        · rw [hsc.1, hcard_ins]; omega
        · intro a ha b hb
          have ha_le_old : dist (pos center) (pos a) ≤ dist (pos center) (pos old) := by
            rw [hfin', Finset.mem_insert, Finset.mem_erase] at ha
            rcases ha with rfl | ⟨_, ha'⟩
            · rw [← hmax] at hdist
              exact le_of_lt (WithBot.coe_lt_coe.mp hdist)
            · obtain ⟨i, hi⟩ :=
                (FixedPool.mem_iff p a).mp ((FixedPool.mem_entryFinset_iff p a).mp ha')
              have hle := FixedPool.dist_le_maxDist pos center hi
              rw [← hmax] at hle
              exact WithBot.coe_le_coe.mp hle
          simp only [Finset.mem_sdiff, hfin', Finset.mem_insert, Finset.mem_erase] at hb
          rcases hb.1 with rfl | hbS
          · exact (hb.2 (Or.inl rfl)).elim
          · by_cases hbo : b = old
            · rw [hbo]; exact ha_le_old
            · have hb_not : b ∉ p.entryFinset := fun hb' ↦ hb.2 (Or.inr ⟨hbo, hb'⟩)
              have hold_le_b : dist (pos center) (pos old) ≤ dist (pos center) (pos b) :=
                hord old hold_mem b (Finset.mem_sdiff.mpr ⟨hbS, hb_not⟩)
              exact ha_le_old.trans hold_le_b
      · rw [warpInsert_of_full_ge pos center hnot_mem hfull (not_lt.mp hdist)]
        refine ⟨hc, hd, hsub.trans (Finset.subset_insert cand S), ?_, ?_⟩
        · rw [hcard_ins]; omega
        · intro a ha b hb
          rw [Finset.mem_sdiff] at hb
          rcases Finset.mem_insert.mp hb.1 with rfl | hbS
          · obtain ⟨i, hi⟩ :=
              (FixedPool.mem_iff p a).mp ((FixedPool.mem_entryFinset_iff p a).mp ha)
            have h1 := FixedPool.dist_le_maxDist pos center hi
            exact WithBot.coe_le_coe.mp (h1.trans (not_lt.mp hdist))
          · exact hord a ha b (Finset.mem_sdiff.mpr ⟨hbS, hb.2⟩)

/-- Inserting any candidate list `L` into an empty pool via `warpInsertList` yields a pool
satisfying `IsTopRPool` for `L.toFinset`. -/
theorem isTopRPool_warpInsertList [DecidableEq V] {R : ℕ} (pos : V → X) (center : V)
    (L : List V) :
    IsTopRPool pos center L.toFinset
      (warpInsertList pos center (FixedPool.empty V R) L) := by
  suffices h : ∀ (init : FixedPool V R) (S : Finset V),
      IsTopRPool pos center S init →
      IsTopRPool pos center (S ∪ L.toFinset) (warpInsertList pos center init L) by
    simpa using h (FixedPool.empty V R) ∅ (isTopRPool_empty pos center)
  induction L with
  | nil =>
    intro init S hS
    simpa using hS
  | cons a t ih =>
    intro init S hS
    have h1 : IsTopRPool pos center (insert a S) (warpInsert pos center init a) :=
      isTopRPool_warpInsert pos center hS a
    have h2 := ih (warpInsert pos center init a) (insert a S) h1
    have hunion : insert a S ∪ t.toFinset = S ∪ (a :: t).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto
    rwa [hunion] at h2

private theorem distMultiset_eq_entryFinset_map [DecidableEq V] {R : ℕ} (pos : V → X)
    (center : V) {p : FixedPool V R} (hd : p.IsDedup) :
    p.distMultiset pos center = p.entryFinset.val.map (fun n ↦ dist (pos center) (pos n)) := by
  have hnd : p.entryList.Nodup := (FixedPool.isDedup_iff_entryList_nodup p).mp hd
  have hset : p.entryFinset = p.entryList.toFinset := by
    ext v
    simp [FixedPool.mem_entryFinset_iff, FixedPool.mem_entryList_iff]
  rw [hset, List.toFinset_val, List.dedup_eq_self.mpr hnd, FixedPool.distMultiset_eq_entryList_map]

/-- **Uniqueness of `distMultiset` for `IsTopRPool`**: any two pools satisfying `IsTopRPool` for
the same offered candidate set `S` have the exact same multiset of distances to `center` (even in
the presence of distance ties). -/
theorem IsTopRPool.distMultiset_eq [DecidableEq V] {R : ℕ} {pos : V → X} {center : V}
    {S : Finset V} {p₁ p₂ : FixedPool V R}
    (h₁ : IsTopRPool pos center S p₁) (h₂ : IsTopRPool pos center S p₂) :
    p₁.distMultiset pos center = p₂.distMultiset pos center := by
  rcases h₁ with ⟨_, hd₁, hsub₁, hsz₁, hord₁⟩
  rcases h₂ with ⟨_, hd₂, hsub₂, hsz₂, hord₂⟩
  rw [distMultiset_eq_entryFinset_map pos center hd₁,
      distMultiset_eq_entryFinset_map pos center hd₂]
  set A := p₁.entryFinset \ p₂.entryFinset
  set B := p₂.entryFinset \ p₁.entryFinset
  set C := p₁.entryFinset ∩ p₂.entryFinset
  have hU₁ : p₁.entryFinset = A ∪ C := by
    ext x; simp only [A, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hU₂ : p₂.entryFinset = B ∪ C := by
    ext x; simp only [B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    exact (Finset.mem_sdiff.mp hxA).2 (Finset.mem_inter.mp hxC).2
  have hdBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x hxB hxC
    exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hxC).1
  have hcardAB : A.card = B.card := by
    have h1 : p₁.entryFinset.card = A.card + C.card := by
      rw [hU₁, Finset.card_union_of_disjoint hdAC]
    have h2 : p₂.entryFinset.card = B.card + C.card := by
      rw [hU₂, Finset.card_union_of_disjoint hdBC]
    have heq : p₁.entryFinset.card = p₂.entryFinset.card := by
      rw [FixedPool.card_entryFinset_of_isDedup hd₁, FixedPool.card_entryFinset_of_isDedup hd₂,
          hsz₁, hsz₂]
    omega
  have hvalAC : (A ∪ C).val = A.val + C.val := by
    rw [← Finset.disjUnion_eq_union A C hdAC]; rfl
  have hvalBC : (B ∪ C).val = B.val + C.val := by
    rw [← Finset.disjUnion_eq_union B C hdBC]; rfl
  rw [hU₁, hU₂, hvalAC, hvalBC, Multiset.map_add, Multiset.map_add]
  congr 1
  by_cases hA : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hA
    have hB : B.Nonempty :=
      Finset.card_pos.mp (by rw [← hcardAB]; exact Finset.card_pos.mpr ⟨a₀, ha₀⟩)
    obtain ⟨b₀, hb₀⟩ := hB
    have hconst : ∀ a ∈ A, ∀ b ∈ B,
        dist (pos center) (pos a) = dist (pos center) (pos b) := by
      intro a ha b hb
      have ha1 : a ∈ p₁.entryFinset := (Finset.mem_sdiff.mp ha).1
      have ha2 : a ∈ S \ p₂.entryFinset :=
        Finset.mem_sdiff.mpr ⟨hsub₁ ha1, (Finset.mem_sdiff.mp ha).2⟩
      have hb2 : b ∈ p₂.entryFinset := (Finset.mem_sdiff.mp hb).1
      have hb1 : b ∈ S \ p₁.entryFinset :=
        Finset.mem_sdiff.mpr ⟨hsub₂ hb2, (Finset.mem_sdiff.mp hb).2⟩
      exact le_antisymm (hord₁ a ha1 b hb1) (hord₂ b hb2 a ha2)
    let c := dist (pos center) (pos a₀)
    have hmapA :
        A.val.map (fun n ↦ dist (pos center) (pos n)) = Multiset.replicate A.card c := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun r hr ↦ ?_⟩
      rcases Multiset.mem_map.mp hr with ⟨a, ha, rfl⟩
      exact (hconst a (Finset.mem_val.mp ha) b₀ hb₀).trans (hconst a₀ ha₀ b₀ hb₀).symm
    have hmapB :
        B.val.map (fun n ↦ dist (pos center) (pos n)) = Multiset.replicate B.card c := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun r hr ↦ ?_⟩
      rcases Multiset.mem_map.mp hr with ⟨b, hb, rfl⟩
      exact (hconst a₀ ha₀ b (Finset.mem_val.mp hb)).symm
    rw [hmapA, hmapB, hcardAB]
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (by rw [← hcardAB, hA0]; simp)
    simp [hA0, hB0]

/-- **Exact set determinism of `IsTopRPool`**: if either `|S| ≤ R` or distances from `center`
are injective on `S`, any two top-`R` pools for `S` contain the exact same neighbor set. -/
theorem IsTopRPool.entryFinset_eq [DecidableEq V] {R : ℕ} {pos : V → X} {center : V}
    {S : Finset V} {p₁ p₂ : FixedPool V R}
    (h₁ : IsTopRPool pos center S p₁) (h₂ : IsTopRPool pos center S p₂)
    (hdet : S.card ≤ R ∨ Set.InjOn (fun v ↦ dist (pos center) (pos v)) (S : Set V)) :
    p₁.entryFinset = p₂.entryFinset := by
  rcases h₁ with ⟨_, hd₁, hsub₁, hsz₁, hord₁⟩
  rcases h₂ with ⟨_, hd₂, hsub₂, hsz₂, hord₂⟩
  rcases hdet with hle | hinj
  · have heq₁ : p₁.entryFinset = S := Finset.eq_of_subset_of_card_le hsub₁
      (by rw [FixedPool.card_entryFinset_of_isDedup hd₁, hsz₁, min_eq_left hle])
    have heq₂ : p₂.entryFinset = S := Finset.eq_of_subset_of_card_le hsub₂
      (by rw [FixedPool.card_entryFinset_of_isDedup hd₂, hsz₂, min_eq_left hle])
    exact heq₁.trans heq₂.symm
  · by_contra hne
    have hcard_eq : p₁.entryFinset.card = p₂.entryFinset.card := by
      rw [FixedPool.card_entryFinset_of_isDedup hd₁, FixedPool.card_entryFinset_of_isDedup hd₂,
          hsz₁, hsz₂]
    have hnot_sub : ¬ p₁.entryFinset ⊆ p₂.entryFinset := fun hs ↦
      hne (Finset.eq_of_subset_of_card_le hs (le_of_eq hcard_eq.symm))
    have hnot_sub' : ¬ p₂.entryFinset ⊆ p₁.entryFinset := fun hs ↦
      hne (Finset.eq_of_subset_of_card_le hs (le_of_eq hcard_eq)).symm
    obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨b, hb2, hb1⟩ := Finset.not_subset.mp hnot_sub'
    have hda : dist (pos center) (pos a) = dist (pos center) (pos b) :=
      le_antisymm
        (hord₁ a ha1 b (Finset.mem_sdiff.mpr ⟨hsub₂ hb2, hb1⟩))
        (hord₂ b hb2 a (Finset.mem_sdiff.mpr ⟨hsub₁ ha1, ha2⟩))
    have hab : a = b := hinj (hsub₁ ha1) (hsub₂ hb2) hda
    exact ha2 (hab ▸ hb2)

/-- **Interleaving-invariance (distance-multiset confluence) of `WARP_INSERT`
(`main.tex:509, 517`)**: for any two candidate lists `L₁`, `L₂` with the same underlying set of
offered candidates (in particular, any permutation `L₁.Perm L₂` representing different GPU warp
interleavings), inserting into an empty fixed-capacity pool produces the exact same multiset of
neighbor distances. -/
theorem warpInsertList_distMultiset_eq_of_toFinset_eq [DecidableEq V] {R : ℕ} (pos : V → X)
    (center : V) {L₁ L₂ : List V} (heq : L₁.toFinset = L₂.toFinset) :
    (warpInsertList pos center (FixedPool.empty V R) L₁).distMultiset pos center =
      (warpInsertList pos center (FixedPool.empty V R) L₂).distMultiset pos center := by
  have h1 := isTopRPool_warpInsertList (R := R) pos center L₁
  have h2 := isTopRPool_warpInsertList (R := R) pos center L₂
  rw [heq] at h1
  exact h1.distMultiset_eq h2

/-- **Interleaving-invariance (exact neighbor-set confluence) of `WARP_INSERT`**: whenever either
`|L₁.toFinset| ≤ R` or distances from `center` are injective on `L₁.toFinset`, any permutation or
reordering `L₂` with `L₁.toFinset = L₂.toFinset` yields the exact same neighbor set. -/
theorem warpInsertList_entryFinset_eq_of_toFinset_eq [DecidableEq V] {R : ℕ} (pos : V → X)
    (center : V) {L₁ L₂ : List V} (heq : L₁.toFinset = L₂.toFinset)
    (hdet : L₁.toFinset.card ≤ R ∨
      Set.InjOn (fun v ↦ dist (pos center) (pos v)) (L₁.toFinset : Set V)) :
    (warpInsertList pos center (FixedPool.empty V R) L₁).entryFinset =
      (warpInsertList pos center (FixedPool.empty V R) L₂).entryFinset := by
  have h1 := isTopRPool_warpInsertList (R := R) pos center L₁
  have h2 := isTopRPool_warpInsertList (R := R) pos center L₂
  rw [← heq] at h2
  exact h1.entryFinset_eq h2 hdet

end WarpInsert

end Papers.arxiv_2510_02774

end
