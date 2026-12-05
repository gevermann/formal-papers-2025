module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilai Liu, Yuxuan Tian, Xiangyuan Wang,
   Yuhan Wu, Wenhao Wu, Tong Yang, Gaogang Xie, "ResidualSketch: Enhancing Layer Efficiency and
   Error Reduction in Hierarchical Heavy Hitter Detection with ResNet Innovations",
   arXiv:2505.12445, https://arxiv.org/abs/2505.12445. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2505_12445.Hierarchy
public import Papers.arxiv_2505_12445.PMFExpect
public import Papers.arxiv_2505_12445.ResidualBlock
public import Papers.arxiv_2505_12445.ResidualSketch

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Literal Algorithm 1 Counterexamples

This module formalizes the literal two-level insertion procedure of Algorithm 1
(`main.tex:469-508`, correcting only the loop upper bound from `d` to `L = 2`) and the
eviction-locking rule described in Section 3.1 (`main.tex:454`), and proves three explicit
standard-Lean-axioms counterexamples showing why literal Algorithm 1 violates exact unbiasedness
`𝔼[V̂_{f_p}] = V_{f_p}` (Theorem 1, `main.tex:623-625`):

1. `algo1_biased_unit_weights`: on unit-weight packets `[(A, 1), (B, 1), (A, 1)]` with a
   collision-free Level 2 (`b₁ = 1`, `b₂ = 2`, `g = 1`, `θ₂ = 3`), colliding Level-1 increments
   cause `A`'s Level-1 counter to hit `θ₂ = 3` while `A*` only has count `2` at Level 2,
   triggering `max(0, 2 - 3) = 0` truncation. The restored expected estimate of `A*` is `5/2`
   (under locked-key restoration) or `3` (under `v ≥ θ₂` restoration), both differing from the
   true frequency `V_{A*} = 2`.
2. `algo1_biased_nonunit_no_collision`: on non-unit packet sizes `[(A, 3), (A, 4)]`
   (explicitly permitted in Section 2.1, `main.tex:322`) with zero hash collisions at either level
   (`b₁ = 4`, `b₂ = 2`, injective hashes, `θ₂ = 5`), `cnt` jumps from `3` to `7 > 5`, bypassing
   the `cnt == θ₂` decrement branch and producing deterministic restored estimate `10 ≠ 7`.
3. `evictionLock_biased_level1`: under Section 3.1 item 1 (`main.tex:454`), preventing eviction
   from a locked Level-1 bucket yields `𝔼[V̂_1(C)] = 0 ≠ 1` for a colliding flow `C`.

See `Papers.arxiv_2505_12445.ResidualSketch` (`theorem1_onlineRC_unbiased`) for the sharp
online residual-split repair that preserves early-exit skipping and restores exact unbiasedness.

## Main definitions

* `Papers.arxiv_2505_12445.Algo1State`, `Papers.arxiv_2505_12445.algo1TwoLevelStep`,
  `Papers.arxiv_2505_12445.runAlgo1TwoLevel`: literal two-level Algorithm 1 transition semantics.
* `Papers.arxiv_2505_12445.algo1RestoredLockedEst`,
  `Papers.arxiv_2505_12445.algo1RestoredThreshEst`: Level-2 restored estimators.
* `Papers.arxiv_2505_12445.evictionLockedStep`: Level-1 insertion with eviction locking.

## Main results

* `Papers.arxiv_2505_12445.algo1_biased_unit_weights`: unit-weight collision counterexample.
* `Papers.arxiv_2505_12445.algo1_biased_nonunit_no_collision`: non-unit collision-free
  counterexample.
* `Papers.arxiv_2505_12445.evictionLock_biased_level1`: eviction-locking bias counterexample.
-/

public section

namespace Papers.arxiv_2505_12445

open Cslib.Probability.PMF

/-- Two-level state for literal Algorithm 1 (`main.tex:469-508`): Level-1 block, Level-2 block,
and the list of Level-1 keys that triggered `cnt == θ₂` (`isDecrement = 1`). -/
@[ext]
public structure Algo1State (α : Type*) (d g b₁ b₂ : ℕ) where
  /-- Level-1 (base layer 0) Residual Block. -/
  block1 : Block (Prefix α d) g b₁
  /-- Level-2 (layer `l₂`) Residual Block. -/
  block2 : Block (Prefix α d) g b₂
  /-- Level-1 keys that triggered `isDecrement = 1` at `cnt == θ₂`. -/
  decremented : List (Prefix α d)

/-- Initial empty state for literal two-level Algorithm 1. -/
@[expose]
public def Algo1State.empty {α : Type*} {d g b₁ b₂ : ℕ} : Algo1State α d g b₁ b₂ :=
  ⟨Block.empty, Block.empty, []⟩

/-- Literal Level-1 `Insert_level_i(f, 1, false)` returning `(B₁', cnt)` (`main.tex:476-495`):
Case 1 returns the updated counter `B₁[j][h(f)].v`; Case 2/3 returns `0`. -/
public noncomputable def algo1Level1Step {α : Type*} {d g b₁ : ℕ} [NeZero g] [DecidableEq α]
    (h₁ : Fin g → Prefix α d → Fin b₁) (B₁ : Block (Prefix α d) g b₁)
    (f : Prefix α d) (v : ℕ) : PMF (Block (Prefix α d) g b₁ × ℕ) :=
  if hv : v = 0 then
    PMF.pure (B₁, 0)
  else
    match findMatchRow h₁ B₁ f with
    | some j =>
      let m := h₁ j f
      let vNew := (B₁.table j m).val + v
      PMF.pure (B₁.set j m ⟨some f, vNew⟩, vNew)
    | none =>
      let jMin := minBucketRow h₁ B₁ f
      let mMin := h₁ jMin f
      let old := B₁.table jMin mMin
      let p := replaceProb old.val v (by omega)
      (coin p).map (fun rep =>
        (B₁.set jMin mMin ⟨if rep then some f else old.key, old.val + v⟩, 0))

/-- Literal Level-2 `Insert_level_i(f₂, 2, isDecrement)` (`main.tex:476-495`):
on Case 1 match, adds `v` and (when `isDecrement = true`) sets `v ← max(0, v - θ₂)`
(truncated natural subtraction `v - θ₂`); on Case 2/3, runs standard CocoSketch replacement. -/
public noncomputable def algo1Level2Step {α : Type*} {d g b₂ : ℕ} [NeZero g] [DecidableEq α]
    (h₂ : Fin g → Prefix α d → Fin b₂) (θ₂ : ℕ) (B₂ : Block (Prefix α d) g b₂)
    (f₂ : Prefix α d) (v : ℕ) (isDec : Bool) : PMF (Block (Prefix α d) g b₂) :=
  if v = 0 then
    PMF.pure B₂
  else
    match findMatchRow h₂ B₂ f₂ with
    | some j =>
      let m := h₂ j f₂
      let vAdded := (B₂.table j m).val + v
      let vFinal := if isDec then vAdded - θ₂ else vAdded
      PMF.pure (B₂.set j m ⟨some f₂, vFinal⟩)
    | none =>
      blockInsertStep h₂ B₂ (f₂, v)

/-- Literal two-level insertion step of Algorithm 1 (`main.tex:496-506` for `L = 2`):
inserts `fullPrefix u.1` at Level 1, breaks if `cnt > θ₂`, decrements Level 2 if `cnt == θ₂`,
and otherwise inserts `truncate l₂ u.1` into Level 2. -/
public noncomputable def algo1TwoLevelStep {α : Type*} {d g b₁ b₂ : ℕ} [NeZero g] [DecidableEq α]
    (l₂ : Fin (d + 1)) (h₁ : Fin g → Prefix α d → Fin b₁) (h₂ : Fin g → Prefix α d → Fin b₂)
    (θ₂ : ℕ) (st : Algo1State α d g b₁ b₂) (u : (Fin d → α) × ℕ) :
    PMF (Algo1State α d g b₁ b₂) :=
  let f₁ := fullPrefix u.1
  let f₂ := truncate l₂ u.1
  (algo1Level1Step h₁ st.block1 f₁ u.2).bind (fun res =>
    let B₁' := res.1
    let cnt := res.2
    if cnt > θ₂ then
      PMF.pure ⟨B₁', st.block2, st.decremented⟩
    else if cnt == θ₂ then
      let dec' := if f₁ ∈ st.decremented then st.decremented else f₁ :: st.decremented
      (algo1Level2Step h₂ θ₂ st.block2 f₂ u.2 true).map (fun B₂' => ⟨B₁', B₂', dec'⟩)
    else
      (algo1Level2Step h₂ θ₂ st.block2 f₂ u.2 false).map (fun B₂' => ⟨B₁', B₂', st.decremented⟩))

/-- Stream execution of literal two-level Algorithm 1 from distribution `μ`. -/
public noncomputable def runAlgo1From {α : Type*} {d g b₁ b₂ : ℕ} [NeZero g] [DecidableEq α]
    (l₂ : Fin (d + 1)) (h₁ : Fin g → Prefix α d → Fin b₁) (h₂ : Fin g → Prefix α d → Fin b₂)
    (θ₂ : ℕ) (μ : PMF (Algo1State α d g b₁ b₂)) :
    List ((Fin d → α) × ℕ) → PMF (Algo1State α d g b₁ b₂)
  | [] => μ
  | u :: s => runAlgo1From l₂ h₁ h₂ θ₂ (μ.bind (fun st => algo1TwoLevelStep l₂ h₁ h₂ θ₂ st u)) s

/-- Stream execution of literal two-level Algorithm 1 from empty state. -/
public noncomputable def runAlgo1TwoLevel {α : Type*} {d g b₁ b₂ : ℕ} [NeZero g] [DecidableEq α]
    (l₂ : Fin (d + 1)) (h₁ : Fin g → Prefix α d → Fin b₁) (h₂ : Fin g → Prefix α d → Fin b₂)
    (θ₂ : ℕ) (s : List ((Fin d → α) × ℕ)) : PMF (Algo1State α d g b₁ b₂) :=
  runAlgo1From l₂ h₁ h₂ θ₂ (PMF.pure Algo1State.empty) s

/-- Restored Level-2 prefix estimator (locked-only semantics): adds Level-2 estimate for `p`
plus Level-1 counters of keys descending from `p` that triggered `isDecrement`. -/
@[expose]
public def algo1RestoredLockedEst {α : Type*} {d g b₁ b₂ : ℕ} [DecidableEq α]
    (st : Algo1State α d g b₁ b₂) (p : Prefix α d) : ℕ :=
  levelPrefixEst st.block2 p +
    blockSubsetEst st.block1 (fun k => IsDescendant k p ∧ k ∈ st.decremented)

/-- Restored Level-2 prefix estimator (threshold-scan semantics): adds Level-2 estimate for `p`
plus all Level-1 buckets whose key descends from `p` and whose counter satisfies `v ≥ θ₂`. -/
@[expose]
public def algo1RestoredThreshEst {α : Type*} {d g b₁ b₂ : ℕ} [DecidableEq α]
    (θ₂ : ℕ) (st : Algo1State α d g b₁ b₂) (p : Prefix α d) : ℕ :=
  levelPrefixEst st.block2 p +
    ∑ j : Fin g, ∑ m : Fin b₁,
      match (st.block1.table j m).key with
      | some k =>
        if IsDescendant k p ∧ θ₂ ≤ (st.block1.table j m).val then (st.block1.table j m).val else 0
      | none => 0

/-- Concrete 2-bit flow key `A = (false, false)` for the Algorithm 1 counterexamples. -/
@[expose]
public def ceFlowA : Fin 2 → Bool := ![false, false]

/-- Concrete 2-bit flow key `B = (true, false)` with distinct layer-1 prefix from `ceFlowA`. -/
@[expose]
public def ceFlowB : Fin 2 → Bool := ![true, false]

/-- Level-2 layer index `l₂ = 1` in the depth-2 binary hierarchy. -/
@[expose]
public def ceLayer1 : Fin 3 := ⟨1, by decide⟩

/-- Layer-1 prefix `A*` generalizing `ceFlowA` (and not `ceFlowB`). -/
@[expose]
public def cePrefAStar : Prefix Bool 2 := truncate ceLayer1 ceFlowA

/-- Single-bucket hash function (`b₁ = 1`, `g = 1`). -/
@[expose]
public def ceHash1Single : Fin 1 → Prefix Bool 2 → Fin 1 := fun _ _ => ⟨0, by decide⟩

/-- Collision-free hash function on layer-1 binary prefixes (`b₂ = 2`, `g = 1`). -/
@[expose]
public def ceHash2Inj : Fin 1 → Prefix Bool 2 → Fin 2 := fun _ p =>
  if h : p.layer.val = 1 then
    if p.bits ⟨0, by omega⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
  else ⟨0, by decide⟩

/-- Collision-free hash function on layer-0 2-bit keys (`b₁ = 4`, `g = 1`). -/
@[expose]
public def ceHash1Inj : Fin 1 → Prefix Bool 2 → Fin 4 := fun _ p =>
  if h : p.layer.val = 0 then
    match p.bits ⟨0, by omega⟩, p.bits ⟨1, by omega⟩ with
    | false, false => ⟨0, by decide⟩
    | false, true => ⟨1, by decide⟩
    | true, false => ⟨2, by decide⟩
    | true, true => ⟨3, by decide⟩
  else ⟨0, by decide⟩

private lemma pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) :=
  PMF.pure_bind a (fun x => PMF.pure (f x))

private lemma coin_one_eq_pure_true (p : unitInterval) (hp : (p : ℝ) = 1) :
    coin p = PMF.pure true := by
  ext b
  rw [Cslib.Probability.PMF.coin_apply, PMF.pure_apply]
  cases b <;> simp [hp]

private lemma block_empty_val {K : Type*} {g b : ℕ} (j : Fin g) (m : Fin b) :
    ((Block.empty : Block K g b).table j m).val = 0 := rfl

private lemma coin_replaceProb_zero_map {α : Type*} {vOld vNew : ℕ} (hpos : 0 < vOld + vNew)
    (h0 : vOld = 0) (f : Bool → α) :
    (coin (replaceProb vOld vNew hpos)).map f = PMF.pure (f true) := by
  have hp : (replaceProb vOld vNew hpos : ℝ) = 1 := by
    simp only [replaceProb_coe, h0, Nat.zero_add]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  rw [coin_one_eq_pure_true _ hp, pmf_map_pure]

private lemma cePrefA_ne_B : fullPrefix ceFlowA ≠ fullPrefix ceFlowB := by
  intro h
  have hAB : ceFlowA = ceFlowB :=
    (isDescendant_fullPrefix_fullPrefix_iff ceFlowA ceFlowB).mp (h ▸ isDescendant_refl _)
  have h0 := congrFun hAB 0
  simp [ceFlowA, ceFlowB] at h0

private lemma ceDesc_A_AStar : IsDescendant (fullPrefix ceFlowA) cePrefAStar :=
  isDescendant_truncate ceLayer1 ceFlowA

private lemma ceNotDesc_B_AStar : ¬ IsDescendant (fullPrefix ceFlowB) cePrefAStar := by
  rw [show cePrefAStar = truncate ceLayer1 ceFlowA from rfl, isDescendant_fullPrefix_truncate_iff]
  intro h
  have h0 := h ⟨0, by decide⟩
  simp [ceFlowA, ceFlowB] at h0

private lemma ceDesc_AStar_AStar : IsDescendant cePrefAStar cePrefAStar :=
  isDescendant_refl _

private lemma ceNotDesc_BStar_AStar :
    ¬ IsDescendant (truncate ceLayer1 ceFlowB) cePrefAStar :=
  fun h => ceNotDesc_B_AStar (isDescendant_trans (isDescendant_truncate ceLayer1 ceFlowB) h)

private lemma ceHash2_AStar : ceHash2Inj 0 cePrefAStar = ⟨0, by decide⟩ := rfl

private lemma ceHash2_BStar : ceHash2Inj 0 (truncate ceLayer1 ceFlowB) = ⟨1, by decide⟩ := rfl

private lemma minBucketRow_one {K : Type*} {b : ℕ}
    (h : Fin 1 → K → Fin b) (B : Block K 1 b) (f : K) :
    minBucketRow h B f = 0 :=
  Fin.eq_zero _

/-- **Counterexample 1 (`main.tex:469-508`, `main.tex:623-625`)**:
On the 3-packet unit-weight stream `[(A, 1), (B, 1), (A, 1)]` with `L = 2`, `g = 1`, `b₁ = 1`,
collision-free `b₂ = 2`, and `θ₂ = 3`, true prefix frequency is `V_{A*} = 2`, while literal
Algorithm 1 has expected restored estimate `5 / 2 ≠ 2` (locked-only restoration) and `3 ≠ 2`
(threshold-scan restoration). -/
public theorem algo1_biased_unit_weights :
    let s : List ((Fin 2 → Bool) × ℕ) := [(ceFlowA, 1), (ceFlowB, 1), (ceFlowA, 1)]
    let dist := runAlgo1TwoLevel ceLayer1 ceHash1Single ceHash2Inj 3 s
    prefixFreq s cePrefAStar = 2 ∧
      pmfExpect dist (fun st => (algo1RestoredLockedEst st cePrefAStar : ℝ)) = 5 / 2 ∧
      pmfExpect dist (fun st => (algo1RestoredLockedEst st cePrefAStar : ℝ)) ≠
        (prefixFreq s cePrefAStar : ℝ) ∧
      pmfExpect dist (fun st => (algo1RestoredThreshEst 3 st cePrefAStar : ℝ)) = 3 ∧
      pmfExpect dist (fun st => (algo1RestoredThreshEst 3 st cePrefAStar : ℝ)) ≠
        (prefixFreq s cePrefAStar : ℝ) := by
  intro s dist
  have hfreq : prefixFreq s cePrefAStar = 2 := by
    simp [s, ceDesc_A_AStar, ceNotDesc_B_AStar]
  let b1_A1 : Block (Prefix Bool 2) 1 1 :=
    Block.empty.set 0 0 ⟨some (fullPrefix ceFlowA), 1⟩
  let b2_A1 : Block (Prefix Bool 2) 1 2 :=
    Block.empty.set 0 0 ⟨some cePrefAStar, 1⟩
  let st1 : Algo1State Bool 2 1 1 2 := ⟨b1_A1, b2_A1, []⟩
  let b1_A2 : Block (Prefix Bool 2) 1 1 :=
    b1_A1.set 0 0 ⟨some (fullPrefix ceFlowA), 2⟩
  let b1_B2 : Block (Prefix Bool 2) 1 1 :=
    b1_A1.set 0 0 ⟨some (fullPrefix ceFlowB), 2⟩
  let b2_A1B1 : Block (Prefix Bool 2) 1 2 :=
    b2_A1.set 0 1 ⟨some (truncate ceLayer1 ceFlowB), 1⟩
  let st2A : Algo1State Bool 2 1 1 2 := ⟨b1_A2, b2_A1B1, []⟩
  let st2B : Algo1State Bool 2 1 1 2 := ⟨b1_B2, b2_A1B1, []⟩
  let b1_A3 : Block (Prefix Bool 2) 1 1 :=
    b1_A2.set 0 0 ⟨some (fullPrefix ceFlowA), 3⟩
  let b2_A0B1 : Block (Prefix Bool 2) 1 2 :=
    b2_A1B1.set 0 0 ⟨some cePrefAStar, 0⟩
  let st3A : Algo1State Bool 2 1 1 2 := ⟨b1_A3, b2_A0B1, [fullPrefix ceFlowA]⟩
  let b1_BA3 : Block (Prefix Bool 2) 1 1 :=
    b1_B2.set 0 0 ⟨some (fullPrefix ceFlowA), 3⟩
  let b1_BB3 : Block (Prefix Bool 2) 1 1 :=
    b1_B2.set 0 0 ⟨some (fullPrefix ceFlowB), 3⟩
  let b2_A2B1 : Block (Prefix Bool 2) 1 2 :=
    b2_A1B1.set 0 0 ⟨some cePrefAStar, 2⟩
  let st3BA : Algo1State Bool 2 1 1 2 := ⟨b1_BA3, b2_A2B1, []⟩
  let st3BB : Algo1State Bool 2 1 1 2 := ⟨b1_BB3, b2_A2B1, []⟩
  have hstep1 : algo1TwoLevelStep ceLayer1 ceHash1Single ceHash2Inj 3 Algo1State.empty
      (ceFlowA, 1) = PMF.pure st1 := by
    have hf1 : findMatchRow ceHash1Single (Block.empty : Block (Prefix Bool 2) 1 1)
        (fullPrefix ceFlowA) = none :=
      findMatchRow_one_eq_none _ _ _ (by simp)
    have hf2 : findMatchRow ceHash2Inj (Block.empty : Block (Prefix Bool 2) 1 2)
        cePrefAStar = none :=
      findMatchRow_one_eq_none _ _ _ (by simp)
    have hb2step : blockInsertStep ceHash2Inj (Block.empty : Block (Prefix Bool 2) 1 2)
        (cePrefAStar, 1) = PMF.pure b2_A1 := by
      rw [blockInsertStep_of_findMatch_none ceHash2Inj Block.empty (cePrefAStar, 1)
        Nat.one_ne_zero hf2]
      dsimp only
      rw [coin_replaceProb_zero_map _ (block_empty_val _ _)]
      simp only [minBucketRow_one, ceHash2_AStar, ↓reduceIte]
      rfl
    have hL1 : algo1Level1Step ceHash1Single (Block.empty : Block (Prefix Bool 2) 1 1)
        (fullPrefix ceFlowA) 1 = PMF.pure (b1_A1, 0) := by
      unfold algo1Level1Step
      simp only [Nat.one_ne_zero, ↓reduceDIte, hf1]
      rw [coin_replaceProb_zero_map _ (block_empty_val _ _)]
      simp only [minBucketRow_one, ceHash1Single, ↓reduceIte]
      rfl
    have hL2 : algo1Level2Step ceHash2Inj 3 (Block.empty : Block (Prefix Bool 2) 1 2)
        cePrefAStar 1 false = PMF.pure b2_A1 := by
      unfold algo1Level2Step
      simp only [Nat.one_ne_zero, ↓reduceIte, hf2, hb2step]
    unfold algo1TwoLevelStep
    dsimp only [Algo1State.empty]
    rw [hL1, PMF.pure_bind]
    have hnotgt : ¬ (0 > 3) := by decide
    have hneq : (0 == 3) = false := by decide
    simp only [hnotgt, hneq, Bool.false_eq_true, ↓reduceIte]
    change (algo1Level2Step ceHash2Inj 3 Block.empty cePrefAStar 1 false).map _ = PMF.pure st1
    rw [hL2, pmf_map_pure]
  let pHalf : unitInterval := replaceProb 1 1 (by decide)
  have hstep2 : algo1TwoLevelStep ceLayer1 ceHash1Single ceHash2Inj 3 st1 (ceFlowB, 1) =
      (coin pHalf).map (fun rep => if rep then st2B else st2A) := by
    have hf1 : findMatchRow ceHash1Single b1_A1 (fullPrefix ceFlowB) = none :=
      findMatchRow_one_eq_none _ _ _ (by
        simp [b1_A1, ceHash1Single, cePrefA_ne_B])
    have hf2 : findMatchRow ceHash2Inj b2_A1 (truncate ceLayer1 ceFlowB) = none :=
      findMatchRow_one_eq_none _ _ _ (by
        simp [b2_A1, ceHash2_BStar, Block.table_set])
    have hb2_val : (b2_A1.table 0 1).val = 0 := by
      simp [b2_A1, Block.table_set]
    have hb2step : blockInsertStep ceHash2Inj b2_A1 (truncate ceLayer1 ceFlowB, 1) =
        PMF.pure b2_A1B1 := by
      rw [blockInsertStep_of_findMatch_none ceHash2Inj b2_A1 (truncate ceLayer1 ceFlowB, 1)
        Nat.one_ne_zero hf2]
      dsimp only
      have h0v : (b2_A1.table (minBucketRow ceHash2Inj b2_A1 (truncate ceLayer1 ceFlowB))
          (ceHash2Inj (minBucketRow ceHash2Inj b2_A1 (truncate ceLayer1 ceFlowB))
            (truncate ceLayer1 ceFlowB))).val = 0 := by
        rw [minBucketRow_one, ceHash2_BStar]
        exact hb2_val
      rw [coin_replaceProb_zero_map _ h0v]
      simp only [minBucketRow_one, ceHash2_BStar, ↓reduceIte]
      have h1fin : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      rw [h1fin, hb2_val]
    have hL1 : algo1Level1Step ceHash1Single b1_A1 (fullPrefix ceFlowB) 1 =
        (coin pHalf).map (fun rep => (if rep then b1_B2 else b1_A2, 0)) := by
      unfold algo1Level1Step
      simp only [Nat.one_ne_zero, ↓reduceDIte, hf1, minBucketRow_one, ceHash1Single]
      have h0fin : (⟨0, by decide⟩ : Fin 1) = 0 := rfl
      have h1val : (b1_A1.table 0 0).val = 1 := by simp [b1_A1]
      have h1key : (b1_A1.table 0 0).key = some (fullPrefix ceFlowA) := by simp [b1_A1]
      simp only [h0fin, h1val, h1key]
      congr 1
      funext rep
      cases rep <;> rfl
    have hL2 : algo1Level2Step ceHash2Inj 3 b2_A1 (truncate ceLayer1 ceFlowB) 1 false =
        PMF.pure b2_A1B1 := by
      unfold algo1Level2Step
      simp only [Nat.one_ne_zero, ↓reduceIte, hf2, hb2step]
    unfold algo1TwoLevelStep
    dsimp only [st1]
    rw [hL1, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hnotgt : ¬ (0 > 3) := by decide
    have hneq : (0 == 3) = false := by decide
    simp only [hnotgt, hneq, Bool.false_eq_true, ↓reduceIte, hL2, pmf_map_pure]
    change (coin pHalf).bind
        (fun x => PMF.pure ⟨if x then b1_B2 else b1_A2, b2_A1B1, []⟩) =
      (coin pHalf).bind (fun rep => PMF.pure (if rep then st2B else st2A))
    congr 1
    funext rep
    cases rep <;> rfl
  have hstep3A : algo1TwoLevelStep ceLayer1 ceHash1Single ceHash2Inj 3 st2A (ceFlowA, 1) =
      PMF.pure st3A := by
    have hf1 : findMatchRow ceHash1Single b1_A2 (fullPrefix ceFlowA) = some 0 :=
      findMatchRow_one_eq_some _ _ _ (by simp [b1_A2, ceHash1Single])
    have hf2 : findMatchRow ceHash2Inj b2_A1B1 cePrefAStar = some 0 :=
      findMatchRow_one_eq_some _ _ _ (by simp [b2_A1B1, b2_A1, ceHash2_AStar, Block.table_set])
    have hb2_0 : (b2_A1B1.table 0 0).val = 1 := by
      simp [b2_A1B1, b2_A1, Block.table_set]
    have hL1 : algo1Level1Step ceHash1Single b1_A2 (fullPrefix ceFlowA) 1 =
        PMF.pure (b1_A3, 3) := by
      unfold algo1Level1Step
      simp only [Nat.one_ne_zero, ↓reduceDIte, hf1, ceHash1Single]
      have h0fin : (⟨0, by decide⟩ : Fin 1) = 0 := rfl
      have hval2 : (b1_A2.table 0 0).val = 2 := by simp [b1_A2]
      simp only [h0fin, hval2]
      rfl
    have hL2 : algo1Level2Step ceHash2Inj 3 b2_A1B1 cePrefAStar 1 true = PMF.pure b2_A0B1 := by
      unfold algo1Level2Step
      simp only [Nat.one_ne_zero, ↓reduceIte, hf2, ceHash2_AStar]
      have h0fin : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      simp only [h0fin, hb2_0]
      rfl
    unfold algo1TwoLevelStep
    dsimp only [st2A]
    rw [hL1, PMF.pure_bind]
    have hnotgt : ¬ (3 > 3) := by decide
    have heq : (3 == 3) = true := by decide
    simp only [hnotgt, heq, ↓reduceIte, List.not_mem_nil]
    change (algo1Level2Step ceHash2Inj 3 b2_A1B1 cePrefAStar 1 true).map _ = PMF.pure st3A
    rw [hL2, pmf_map_pure]
  let pThird : unitInterval := replaceProb 2 1 (by decide)
  have hstep3B : algo1TwoLevelStep ceLayer1 ceHash1Single ceHash2Inj 3 st2B (ceFlowA, 1) =
      (coin pThird).map (fun rep => if rep then st3BA else st3BB) := by
    have hf1 : findMatchRow ceHash1Single b1_B2 (fullPrefix ceFlowA) = none :=
      findMatchRow_one_eq_none _ _ _ (by
        simp [b1_B2, ceHash1Single, cePrefA_ne_B.symm])
    have hf2 : findMatchRow ceHash2Inj b2_A1B1 cePrefAStar = some 0 :=
      findMatchRow_one_eq_some _ _ _ (by simp [b2_A1B1, b2_A1, ceHash2_AStar, Block.table_set])
    have hb2_0 : (b2_A1B1.table 0 0).val = 1 := by
      simp [b2_A1B1, b2_A1, Block.table_set]
    have hL1 : algo1Level1Step ceHash1Single b1_B2 (fullPrefix ceFlowA) 1 =
        (coin pThird).map (fun rep => (if rep then b1_BA3 else b1_BB3, 0)) := by
      unfold algo1Level1Step
      simp only [Nat.one_ne_zero, ↓reduceDIte, hf1, minBucketRow_one, ceHash1Single]
      have h0fin : (⟨0, by decide⟩ : Fin 1) = 0 := rfl
      have h2val : (b1_B2.table 0 0).val = 2 := by simp [b1_B2]
      have h2key : (b1_B2.table 0 0).key = some (fullPrefix ceFlowB) := by simp [b1_B2]
      simp only [h0fin, h2val, h2key]
      congr 1
      funext rep
      cases rep <;> rfl
    have hL2 : algo1Level2Step ceHash2Inj 3 b2_A1B1 cePrefAStar 1 false = PMF.pure b2_A2B1 := by
      unfold algo1Level2Step
      simp only [Nat.one_ne_zero, ↓reduceIte, hf2, ceHash2_AStar, Bool.false_eq_true]
      have h0fin : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      simp only [h0fin, hb2_0]
      rfl
    unfold algo1TwoLevelStep
    dsimp only [st2B]
    rw [hL1, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hnotgt : ¬ (0 > 3) := by decide
    have hneq : (0 == 3) = false := by decide
    simp only [hnotgt, hneq, Bool.false_eq_true, ↓reduceIte]
    have hL2' : algo1Level2Step ceHash2Inj 3 b2_A1B1 (truncate ceLayer1 ceFlowA) 1 false =
        PMF.pure b2_A2B1 := hL2
    simp only [hL2', pmf_map_pure]
    change (coin pThird).bind
        (fun x => PMF.pure ⟨if x then b1_BA3 else b1_BB3, b2_A2B1, []⟩) =
      (coin pThird).bind (fun rep => PMF.pure (if rep then st3BA else st3BB))
    congr 1
    funext rep
    cases rep <;> rfl
  have hdist : dist =
      ((coin pHalf).map (fun rep => if rep then st2B else st2A)).bind
        (fun st => algo1TwoLevelStep ceLayer1 ceHash1Single ceHash2Inj 3 st (ceFlowA, 1)) := by
    simp only [dist, s, runAlgo1TwoLevel, runAlgo1From, PMF.pure_bind, hstep1, hstep2]
  have hL_3A : algo1RestoredLockedEst st3A cePrefAStar = 3 := by
    rw [algo1RestoredLockedEst, levelPrefixEst_one_two, blockSubsetEst_one_one]
    simp [st3A, b2_A0B1, b2_A1B1, b1_A3, Block.table_set,
      ceDesc_AStar_AStar, ceNotDesc_BStar_AStar, ceDesc_A_AStar]
  have hL_3BA : algo1RestoredLockedEst st3BA cePrefAStar = 2 := by
    rw [algo1RestoredLockedEst, levelPrefixEst_one_two, blockSubsetEst_one_one]
    simp [st3BA, b2_A2B1, b2_A1B1, b1_BA3, Block.table_set,
      ceDesc_AStar_AStar, ceNotDesc_BStar_AStar]
  have hL_3BB : algo1RestoredLockedEst st3BB cePrefAStar = 2 := by
    rw [algo1RestoredLockedEst, levelPrefixEst_one_two, blockSubsetEst_one_one]
    simp [st3BB, b2_A2B1, b2_A1B1, b1_BB3, Block.table_set,
      ceDesc_AStar_AStar, ceNotDesc_BStar_AStar]
  have hT_3A : algo1RestoredThreshEst 3 st3A cePrefAStar = 3 := by
    rw [algo1RestoredThreshEst, levelPrefixEst_one_two]
    simp [st3A, b2_A0B1, b2_A1B1, b1_A3, Block.table_set,
      ceDesc_AStar_AStar, ceNotDesc_BStar_AStar, ceDesc_A_AStar]
  have hT_3BA : algo1RestoredThreshEst 3 st3BA cePrefAStar = 5 := by
    rw [algo1RestoredThreshEst, levelPrefixEst_one_two]
    simp [st3BA, b2_A2B1, b2_A1B1, b1_BA3, Block.table_set,
      ceDesc_AStar_AStar, ceNotDesc_BStar_AStar, ceDesc_A_AStar]
  have hT_3BB : algo1RestoredThreshEst 3 st3BB cePrefAStar = 2 := by
    rw [algo1RestoredThreshEst, levelPrefixEst_one_two]
    simp [st3BB, b2_A2B1, b2_A1B1, b1_BB3, Block.table_set,
      ceDesc_AStar_AStar, ceNotDesc_BStar_AStar, ceNotDesc_B_AStar]
  have hfin2 : ((coin pHalf).map (fun rep => if rep then st2B else st2A)).support.Finite :=
    finite_support_map (finite_support_coin pHalf) _
  have hfin3 : ∀ st ∈ ((coin pHalf).map (fun rep => if rep then st2B else st2A)).support,
      (algo1TwoLevelStep ceLayer1 ceHash1Single ceHash2Inj 3 st (ceFlowA, 1)).support.Finite := by
    intro st hst
    rw [PMF.mem_support_map_iff] at hst
    rcases hst with ⟨rep, _, rfl⟩
    cases rep
    · simp only [Bool.false_eq_true, ↓reduceIte, hstep3A]
      exact finite_support_pure _
    · simp only [↓reduceIte, hstep3B]
      exact finite_support_map (finite_support_coin _) _
  have hpHalf_val : (pHalf : ℝ) = 1 / 2 := by simp [pHalf, replaceProb_coe]
  have hpThird_val : (pThird : ℝ) = 1 / 3 := by simp [pThird, replaceProb_coe]
  have hExpL : pmfExpect dist (fun st => (algo1RestoredLockedEst st cePrefAStar : ℝ)) = 5 / 2 := by
    rw [hdist, pmfExpect_bind hfin2 hfin3, pmfExpect_coin_ite, hstep3B, hstep3A,
      pmfExpect_pure, pmfExpect_coin_ite, hL_3A, hL_3BA, hL_3BB, hpHalf_val, hpThird_val]
    norm_num
  have hExpT : pmfExpect dist (fun st => (algo1RestoredThreshEst 3 st cePrefAStar : ℝ)) = 3 := by
    rw [hdist, pmfExpect_bind hfin2 hfin3, pmfExpect_coin_ite, hstep3B, hstep3A,
      pmfExpect_pure, pmfExpect_coin_ite, hT_3A, hT_3BA, hT_3BB, hpHalf_val, hpThird_val]
    norm_num
  refine ⟨hfreq, hExpL, ?_, hExpT, ?_⟩
  · rw [hExpL, hfreq]; norm_num
  · rw [hExpT, hfreq]; norm_num

/-- **Counterexample 2 (`main.tex:322, 469-508`, `main.tex:623-625`)**:
On non-unit packet weights `[(A, 3), (A, 4)]` with zero hash collisions at either level
(`b₁ = 4`, `b₂ = 2`, injective hashes, `θ₂ = 5`), true prefix frequency is `V_{A*} = 7`, while
literal Algorithm 1 skips `cnt == 5` when `cnt` jumps from `3` to `7 > 5` and breaks without
decrementing Level 2, yielding deterministic restored estimate `10 ≠ 7`. -/
public theorem algo1_biased_nonunit_no_collision :
    let s : List ((Fin 2 → Bool) × ℕ) := [(ceFlowA, 3), (ceFlowA, 4)]
    let dist := runAlgo1TwoLevel ceLayer1 ceHash1Inj ceHash2Inj 5 s
    prefixFreq s cePrefAStar = 7 ∧
      pmfExpect dist (fun st => (algo1RestoredThreshEst 5 st cePrefAStar : ℝ)) = 10 ∧
      pmfExpect dist (fun st => (algo1RestoredThreshEst 5 st cePrefAStar : ℝ)) ≠
        (prefixFreq s cePrefAStar : ℝ) := by
  intro s dist
  have hfreq : prefixFreq s cePrefAStar = 7 := by
    simp [s, ceDesc_A_AStar]
  have hHash1A : ceHash1Inj 0 (fullPrefix ceFlowA) = ⟨0, by decide⟩ := rfl
  let b1_3 : Block (Prefix Bool 2) 1 4 := Block.empty.set 0 0 ⟨some (fullPrefix ceFlowA), 3⟩
  let b2_3 : Block (Prefix Bool 2) 1 2 := Block.empty.set 0 0 ⟨some cePrefAStar, 3⟩
  let st1 : Algo1State Bool 2 1 4 2 := ⟨b1_3, b2_3, []⟩
  let b1_7 : Block (Prefix Bool 2) 1 4 := b1_3.set 0 0 ⟨some (fullPrefix ceFlowA), 7⟩
  let st2 : Algo1State Bool 2 1 4 2 := ⟨b1_7, b2_3, []⟩
  have hstep1 : algo1TwoLevelStep ceLayer1 ceHash1Inj ceHash2Inj 5 Algo1State.empty
      (ceFlowA, 3) = PMF.pure st1 := by
    have hf1 : findMatchRow ceHash1Inj (Block.empty : Block (Prefix Bool 2) 1 4)
        (fullPrefix ceFlowA) = none :=
      findMatchRow_one_eq_none _ _ _ (by simp)
    have hf2 : findMatchRow ceHash2Inj (Block.empty : Block (Prefix Bool 2) 1 2)
        cePrefAStar = none :=
      findMatchRow_one_eq_none _ _ _ (by simp)
    have hb2step : blockInsertStep ceHash2Inj (Block.empty : Block (Prefix Bool 2) 1 2)
        (cePrefAStar, 3) = PMF.pure b2_3 := by
      rw [blockInsertStep_of_findMatch_none ceHash2Inj Block.empty (cePrefAStar, 3)
        (by decide) hf2]
      dsimp only
      rw [coin_replaceProb_zero_map _ (block_empty_val _ _)]
      simp only [minBucketRow_one, ceHash2_AStar, ↓reduceIte]
      rfl
    have hL1 : algo1Level1Step ceHash1Inj (Block.empty : Block (Prefix Bool 2) 1 4)
        (fullPrefix ceFlowA) 3 = PMF.pure (b1_3, 0) := by
      unfold algo1Level1Step
      simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceDIte, hf1]
      rw [coin_replaceProb_zero_map _ (block_empty_val _ _)]
      simp only [minBucketRow_one, hHash1A, ↓reduceIte]
      rfl
    have hL2 : algo1Level2Step ceHash2Inj 5 (Block.empty : Block (Prefix Bool 2) 1 2)
        cePrefAStar 3 false = PMF.pure b2_3 := by
      unfold algo1Level2Step
      simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, hf2, hb2step]
    unfold algo1TwoLevelStep
    dsimp only [Algo1State.empty]
    rw [hL1, PMF.pure_bind]
    have hnotgt : ¬ (0 > 5) := by decide
    have hneq : (0 == 5) = false := by decide
    simp only [hnotgt, hneq, Bool.false_eq_true, ↓reduceIte]
    change (algo1Level2Step ceHash2Inj 5 Block.empty cePrefAStar 3 false).map _ = PMF.pure st1
    rw [hL2, pmf_map_pure]
  have hstep2 : algo1TwoLevelStep ceLayer1 ceHash1Inj ceHash2Inj 5 st1 (ceFlowA, 4) =
      PMF.pure st2 := by
    have hf1 : findMatchRow ceHash1Inj b1_3 (fullPrefix ceFlowA) = some 0 :=
      findMatchRow_one_eq_some _ _ _ (by simp [b1_3, hHash1A])
    have hL1 : algo1Level1Step ceHash1Inj b1_3 (fullPrefix ceFlowA) 4 = PMF.pure (b1_7, 7) := by
      unfold algo1Level1Step
      simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceDIte, hf1, hHash1A]
      have h0fin : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      have hval3 : (b1_3.table 0 0).val = 3 := by simp [b1_3]
      simp only [h0fin, hval3]
      rfl
    unfold algo1TwoLevelStep
    dsimp only [st1]
    rw [hL1, PMF.pure_bind]
    have hgt : 7 > 5 := by decide
    simp only [hgt, ↓reduceIte]
    rfl
  have hdist : dist = PMF.pure st2 := by
    simp only [dist, s, runAlgo1TwoLevel, runAlgo1From, PMF.pure_bind, hstep1, hstep2]
  have hEst : algo1RestoredThreshEst 5 st2 cePrefAStar = 10 := by
    rw [algo1RestoredThreshEst, levelPrefixEst_one_two]
    simp [st2, b1_7, b1_3, b2_3, Fin.sum_univ_four, Block.table_set,
      ceDesc_AStar_AStar, ceDesc_A_AStar]
  refine ⟨hfreq, ?_, ?_⟩
  · rw [hdist, pmfExpect_pure, hEst]
    norm_num
  · rw [hdist, pmfExpect_pure, hEst, hfreq]
    norm_num

/-- Single-level insertion with eviction locking (Section 3.1 item 1, `main.tex:454`):
when no matching bucket is found and the minimum bucket has `val ≥ θ` (marked to avoid eviction),
the bucket is left unchanged. -/
public noncomputable def evictionLockedStep {K : Type*} {g b : ℕ} [NeZero g] [DecidableEq K]
    (h : Fin g → K → Fin b) (θ : ℕ) (B : Block K g b) (u : K × ℕ) : PMF (Block K g b) :=
  match findMatchRow h B u.1 with
  | some _ => blockInsertStep h B u
  | none =>
    let jMin := minBucketRow h B u.1
    if θ ≤ (B.table jMin (h jMin u.1)).val then PMF.pure B
    else blockInsertStep h B u

/-- **Counterexample 3 (`main.tex:454, 623-625`)**:
If eviction locking secures a bucket with `val ≥ θ` against replacement, then a colliding key `C`
arriving with weight `1` receives expected increment `0 ≠ 1`, violating unbiasedness at Level 1. -/
public theorem evictionLock_biased_level1 :
    let B₀ : Block (Prefix Bool 2) 1 1 :=
      Block.empty.set 0 0 ⟨some (fullPrefix ceFlowA), 3⟩
    pmfExpect (evictionLockedStep ceHash1Single 3 B₀ (fullPrefix ceFlowB, 1))
        (fun B' => (blockPointEst B' (fullPrefix ceFlowB) : ℝ)) = 0 ∧
      pmfExpect (evictionLockedStep ceHash1Single 3 B₀ (fullPrefix ceFlowB, 1))
        (fun B' => (blockPointEst B' (fullPrefix ceFlowB) : ℝ)) ≠
        (blockPointEst B₀ (fullPrefix ceFlowB) : ℝ) + 1 := by
  intro B₀
  have hf : findMatchRow ceHash1Single B₀ (fullPrefix ceFlowB) = none :=
    findMatchRow_one_eq_none _ _ _ (by simp [B₀, ceHash1Single, cePrefA_ne_B])
  have hstep : evictionLockedStep ceHash1Single 3 B₀ (fullPrefix ceFlowB, 1) = PMF.pure B₀ := by
    unfold evictionLockedStep
    simp [hf, minBucketRow_one, ceHash1Single, B₀]
  have hEst : blockPointEst B₀ (fullPrefix ceFlowB) = 0 := by
    rw [blockPointEst_one_one]
    simp [B₀, cePrefA_ne_B]
  rw [hstep, pmfExpect_pure, hEst]
  norm_num

end Papers.arxiv_2505_12445
