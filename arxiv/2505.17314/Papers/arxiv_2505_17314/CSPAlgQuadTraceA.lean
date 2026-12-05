module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgQuadPostC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract Dyadic State, Valid-Triangle Bridge, and Invariant Definition for Theorem 4.3(2)

Provides the pure functional simulation state `QuadSim`, transition function `quadSimStep`,
iteration `quadSimRun`, valid-triangle bridge (`quadValidTri`, `quadBoxHasTri_iff_exists_validTri`,
`quadValidTri_leafScore_eq`), strictly increasing lexicographic key (`quadTripleRank`,
`quadStepKey`, `quadStepKey_lt_next`), and main invariant `QuadSimInv` with its base case
`quadSimInv_init` and grid-diagonal cardinality bound `prevLen_le_grid_diags`, under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Finset PaperLib PaperLib.BooleanFunction

/-- Evaluates `(Classical.propDecidable P).decide` to `true` when `P` holds. -/
theorem classical_decide_eq_true {P : Prop} (h : P) :
    (Classical.propDecidable P).decide = true := by
  cases Classical.propDecidable P with
  | isTrue _ => rfl
  | isFalse hf => exact absurd h hf

/-- Evaluates `(Classical.propDecidable P).decide` to `false` when `¬P` holds. -/
theorem classical_decide_eq_false {P : Prop} (h : ¬P) :
    (Classical.propDecidable P).decide = false := by
  cases Classical.propDecidable P with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

/-- Extracts `P` from `(Classical.propDecidable P).decide = true`. -/
theorem of_classical_decide_eq_true {P : Prop}
    (h : (Classical.propDecidable P).decide = true) : P := by
  by_contra hnp
  have hf := classical_decide_eq_false hnp
  rw [h] at hf; exact Bool.noConfusion hf

/-! ### 1. Pure Simulation State `QuadSim` and Step Function `quadSimStep` -/

/-- Pure abstract state of the Theorem 4.3(2) dyadic outer loop. -/
structure QuadSim where
  /-- Scalar control registers. -/
  ctrl : QuadCtrl
  /-- Running maximum CSP score found so far. -/
  best : ℕ
  /-- Active parent boxes at level `ctrl.curD`. -/
  prevBoxes : List Box3
  /-- Diagonal table mapping `idx < D_cap` to the best (smallest-shift) box seen so far. -/
  diagBox : ℕ → Option Box3
  /-- Ordered deduplicated list of seen diagonal indices for level `ctrl.curD + 1`. -/
  activeIdxs : List ℕ

/-- Initial pure outer-loop state at `(w12, w23, w13) = (0, 0, 0)`, `curD = 0`, `prev = [(0,0,0)]`.
-/
@[expose, simps] def quadSimInit (P : ℕ) : QuadSim :=
  { ctrl := { curD := 0, sNext := P / 2, w12 := 0, w23 := 0, w13 := 0,
              prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0, cont := 1 }
    best := 0
    prevBoxes := [(0, 0, 0)]
    diagBox := fun _ ↦ none
    activeIdxs := [] }

/-- Leaf-triangle score evaluated for singleton box `(I1, I2, I3)` and cross weights
`(w12, w23, w13)` with respect to `QuadStaticTables`. -/
@[expose] def quadLeafScore {F : ConstraintFamily} (Φ : CSPInstance F) (P k oddStart : ℕ)
    (mem0 : ℕ → ℕ) (box : Box3) (w12 w23 w13 : ℕ) : ℕ :=
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  let emptyAddr := Φ.n + (Φ.n + 1) * Φ.n
  let posEmpty := brutePosCell 2 Φ.constraints emptyAddr
  let negShift := bruteNegCell 2 Φ.constraints emptyAddr + quadTotalShift F k Φ.constraints.length
  let nw1 := mem0 (oddStart + 2 * (sl.nw1 + box.1))
  let nw2 := mem0 (oddStart + 2 * (sl.nw2 + box.2.1))
  let nw3 := mem0 (oddStart + 2 * (sl.nw3 + box.2.2))
  (posEmpty + nw1 + nw2 + nw3 + w12 + w23 + w13) - negShift

/-- Arithmetic expansion of `quadLeafScore`. -/
theorem quadLeafScore_eq {F : ConstraintFamily} (Φ : CSPInstance F) (P k oddStart : ℕ)
    (mem0 : ℕ → ℕ) (box : Box3) (w12 w23 w13 : ℕ) :
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    let emptyAddr := Φ.n + (Φ.n + 1) * Φ.n
    quadLeafScore Φ P k oddStart mem0 box w12 w23 w13 =
      (brutePosCell 2 Φ.constraints emptyAddr +
        mem0 (oddStart + 2 * (sl.nw1 + box.1)) +
        mem0 (oddStart + 2 * (sl.nw2 + box.2.1)) +
        mem0 (oddStart + 2 * (sl.nw3 + box.2.2)) + w12 + w23 + w13) -
      (bruteNegCell 2 Φ.constraints emptyAddr + quadTotalShift F k Φ.constraints.length) := rfl

/-- One abstract iteration of the Theorem 4.3(2) outer loop, matching `quadPrepCall0` +
`quadCheckHitCode` + `quadRecordHitCode` + `quadAdvanceStateCode`. -/
@[expose] noncomputable def quadSimStep {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (st : QuadSim) : QuadSim :=
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let c := st.ctrl
  let parent := st.prevBoxes.getD c.bIdx (0, 0, 0)
  let child := quadChildBoxOf k parent c.cIdx
  let hit : Prop := quadBoxHasTri Φ P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13
  let post : ℕ × (ℕ → Option Box3) × List ℕ × QuadCtrl :=
    if (Classical.propDecidable hit).decide then
      if c.curD + 1 = D then
        (max st.best (quadLeafScore Φ P k oddStart mem0 child c.w12 c.w23 c.w13),
          st.diagBox, st.activeIdxs, c)
      else
        let idx := quadDiagIdx N1 N2 N3 child
        match st.diagBox idx with
        | none =>
          (st.best, Function.update st.diagBox idx (some child), st.activeIdxs ++ [idx],
            { c with actLen := c.actLen + 1 })
        | some old =>
          if boxShift child < boxShift old then
            (st.best, Function.update st.diagBox idx (some child), st.activeIdxs, c)
          else (st.best, st.diagBox, st.activeIdxs, c)
    else (st.best, st.diagBox, st.activeIdxs, c)
  let best1 := post.1; let diag1 := post.2.1; let act1 := post.2.2.1; let c1 := post.2.2.2
  let c2 := quadNextCtrl F k D P c1
  let isCommit : Prop := c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 = c1.prevLen ∧
    c1.curD + 1 < D ∧ 0 < c1.actLen
  let isReset : Prop := c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 = c1.prevLen ∧
    ¬(c1.curD + 1 < D ∧ 0 < c1.actLen)
  if (Classical.propDecidable isCommit).decide then
    { ctrl := c2, best := best1,
      prevBoxes := act1.map fun idx ↦ (diag1 idx).getD (0, 0, 0),
      diagBox := fun _ ↦ none, activeIdxs := [] }
  else if (Classical.propDecidable isReset).decide then
    { ctrl := c2, best := best1, prevBoxes := [(0, 0, 0)],
      diagBox := fun _ ↦ none, activeIdxs := [] }
  else
    { ctrl := c2, best := best1, prevBoxes := st.prevBoxes,
      diagBox := diag1, activeIdxs := act1 }

/-- `t`-th state of the pure abstract outer loop. -/
@[expose] noncomputable def quadSimRun {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (t : ℕ) : QuadSim :=
  (quadSimStep Φ D P k oddStart hk mem0)^[t] (quadSimInit P)

/-- Base case `quadSimRun ... 0 = quadSimInit P`. -/
@[simp] theorem quadSimRun_zero {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) :
    quadSimRun Φ D P k oddStart hk mem0 0 = quadSimInit P := rfl

/-- Step-`t` post-hit `actLen` (before `quadAdvanceStateCode`). -/
@[expose] noncomputable def quadSimPostActLen {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (st : QuadSim) : ℕ :=
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let c := st.ctrl
  let child := quadChildBoxOf k (st.prevBoxes.getD c.bIdx (0, 0, 0)) c.cIdx
  let hit : Prop := quadBoxHasTri Φ P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13
  if (Classical.propDecidable hit).decide then
    if c.curD + 1 = D then c.actLen
    else match st.diagBox (quadDiagIdx N1 N2 N3 child) with
      | none => c.actLen + 1
      | some _ => c.actLen
  else c.actLen

/-- Expansion of `quadSimPostActLen`. -/
theorem quadSimPostActLen_eq {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (st : QuadSim) :
    let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
    let c := st.ctrl
    let child := quadChildBoxOf k (st.prevBoxes.getD c.bIdx (0, 0, 0)) c.cIdx
    let hit : Prop := quadBoxHasTri Φ P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13
    quadSimPostActLen Φ D P k oddStart hk mem0 st =
      if (Classical.propDecidable hit).decide then
        if c.curD + 1 = D then c.actLen
        else match st.diagBox (quadDiagIdx N1 N2 N3 child) with
          | none => c.actLen + 1
          | some _ => c.actLen
      else c.actLen := rfl

/-- Commit cost paid by `quadAdvanceStateCode` on state `st`: equals `postActLen` on the final
iteration of a non-leaf dyadic level, and `0` on all other iterations. -/
@[expose] noncomputable def quadSimCommitCost {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (st : QuadSim) : ℕ :=
  let c := st.ctrl
  let al := quadSimPostActLen Φ D P k oddStart hk mem0 st
  if c.cIdx + 1 = 2 ^ k ∧ c.bIdx + 1 = c.prevLen ∧ c.curD + 1 < D ∧ 0 < al then al else 0

/-- Expansion of `quadSimCommitCost`. -/
theorem quadSimCommitCost_eq {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (st : QuadSim) :
    let c := st.ctrl
    let al := quadSimPostActLen Φ D P k oddStart hk mem0 st
    quadSimCommitCost Φ D P k oddStart hk mem0 st =
      if c.cIdx + 1 = 2 ^ k ∧ c.bIdx + 1 = c.prevLen ∧ c.curD + 1 < D ∧ 0 < al then al else 0 :=
  rfl

/-- Expansion of `quadSimStep`. -/
theorem quadSimStep_eq {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (st : QuadSim) :
    let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
    let c := st.ctrl
    let parent := st.prevBoxes.getD c.bIdx (0, 0, 0)
    let child := quadChildBoxOf k parent c.cIdx
    let hit : Prop := quadBoxHasTri Φ P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13
    let post : ℕ × (ℕ → Option Box3) × List ℕ × QuadCtrl :=
      if (Classical.propDecidable hit).decide then
        if c.curD + 1 = D then
          (max st.best (quadLeafScore Φ P k oddStart mem0 child c.w12 c.w23 c.w13),
            st.diagBox, st.activeIdxs, c)
        else
          let idx := quadDiagIdx N1 N2 N3 child
          match st.diagBox idx with
          | none =>
            (st.best, Function.update st.diagBox idx (some child), st.activeIdxs ++ [idx],
              { c with actLen := c.actLen + 1 })
          | some old =>
            if boxShift child < boxShift old then
              (st.best, Function.update st.diagBox idx (some child), st.activeIdxs, c)
            else (st.best, st.diagBox, st.activeIdxs, c)
      else (st.best, st.diagBox, st.activeIdxs, c)
    let best1 := post.1; let diag1 := post.2.1; let act1 := post.2.2.1; let c1 := post.2.2.2
    let c2 := quadNextCtrl F k D P c1
    let isCommit : Prop := c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 = c1.prevLen ∧
      c1.curD + 1 < D ∧ 0 < c1.actLen
    let isReset : Prop := c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 = c1.prevLen ∧
      ¬(c1.curD + 1 < D ∧ 0 < c1.actLen)
    quadSimStep Φ D P k oddStart hk mem0 st =
      if (Classical.propDecidable isCommit).decide then
        { ctrl := c2, best := best1,
          prevBoxes := act1.map fun idx ↦ (diag1 idx).getD (0, 0, 0),
          diagBox := fun _ ↦ none, activeIdxs := [] }
      else if (Classical.propDecidable isReset).decide then
        { ctrl := c2, best := best1, prevBoxes := [(0, 0, 0)],
          diagBox := fun _ ↦ none, activeIdxs := [] }
      else
        { ctrl := c2, best := best1, prevBoxes := st.prevBoxes,
          diagBox := diag1, activeIdxs := act1 } := rfl

/-! ### 2. Valid-Triangle Bridge, Lexicographic Key, and Main Invariant -/

/-- Valid-triangle relation on sorted-part vertex indices `(v1, v2, v3)` for cross weights
`(w12, w23, w13)`. -/
@[expose] def quadValidTri {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (w12 w23 w13 v1 v2 v3 : ℕ) : Prop :=
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let ha := quadA_pos_and_sum hk
  let c1 (v : ℕ) := mem0 (oddStart + 2 * (sl.code1 + v))
  let val1 (v : ℕ) := mem0 (oddStart + 2 * (sl.val1 + v))
  let c2 (v : ℕ) := mem0 (oddStart + 2 * (sl.code2 + v))
  let val2 (v : ℕ) := mem0 (oddStart + 2 * (sl.val2 + v))
  let c3 (v : ℕ) := mem0 (oddStart + 2 * (sl.code3 + v))
  let val3 (v : ℕ) := mem0 (oddStart + 2 * (sl.val3 + v))
  quadCrossEdgeInd Φ P a1 a2 ha.1 ha.2.1 c1 val1 c2 val2 w12 v1 v2 = 1 ∧
  quadCrossEdgeInd Φ P a2 a3 ha.2.1 ha.2.2.1 c2 val2 c3 val3 w23 v2 v3 = 1 ∧
  quadCrossEdgeInd Φ P a1 a3 ha.1 ha.2.2.1 c1 val1 c3 val3 w13 v1 v3 = 1

/-- `quadBoxHasTri` is equivalent to the existence of a `quadValidTri` vertex triple inside the box
`[I1 * p, (I1 + 1) * p) × [I2 * q, (I2 + 1) * q) × [I3 * r, (I3 + 1) * r)`. -/
theorem quadBoxHasTri_iff_exists_validTri {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (box : Box3) (sNext w12 w23 w13 : ℕ) :
    quadBoxHasTri Φ P k oddStart hk mem0 box sNext w12 w23 w13 ↔
      ∃ v1 v2 v3,
        box.1 * sNext ^ quadA1 k ≤ v1 ∧ v1 < (box.1 + 1) * sNext ^ quadA1 k ∧
        box.2.1 * sNext ^ quadA2 k ≤ v2 ∧ v2 < (box.2.1 + 1) * sNext ^ quadA2 k ∧
        box.2.2 * sNext ^ quadA3 k ≤ v3 ∧ v3 < (box.2.2 + 1) * sNext ^ quadA3 k ∧
        quadValidTri Φ P k oddStart hk mem0 w12 w23 w13 v1 v2 v3 := by
  let p := sNext ^ quadA1 k; let q := sNext ^ quadA2 k; let r := sNext ^ quadA3 k
  constructor
  · rintro ⟨i, hi, l, hl, j, hj, h12, h23, h13⟩
    exact ⟨box.1 * p + i, box.2.1 * q + l, box.2.2 * r + j,
      Nat.le_add_right _ _, by dsimp only [p]; rw [Nat.add_mul, Nat.one_mul]; omega,
      Nat.le_add_right _ _, by dsimp only [q]; rw [Nat.add_mul, Nat.one_mul]; omega,
      Nat.le_add_right _ _, by dsimp only [r]; rw [Nat.add_mul, Nat.one_mul]; omega, h12, h23, h13⟩
  · rintro ⟨v1, v2, v3, h1l, h1h, h2l, h2h, h3l, h3h, h12, h23, h13⟩
    refine ⟨v1 - box.1 * p, by dsimp only [p]; rw [Nat.add_mul, Nat.one_mul] at h1h; omega,
      v2 - box.2.1 * q, by dsimp only [q]; rw [Nat.add_mul, Nat.one_mul] at h2h; omega,
      v3 - box.2.2 * r, by dsimp only [r]; rw [Nat.add_mul, Nat.one_mul] at h3h; omega, ?_, ?_, ?_⟩
    · rwa [Nat.add_sub_of_le h1l, Nat.add_sub_of_le h2l]
    · rwa [Nat.add_sub_of_le h2l, Nat.add_sub_of_le h3l]
    · rwa [Nat.add_sub_of_le h1l, Nat.add_sub_of_le h3l]

/-- Every `quadValidTri` vertex triple `(v1, v2, v3)` in `[0, P^{a1}) × [0, P^{a2}) × [0, P^{a3})`
corresponds to a `k`-subset of `Fin x.inst.n` whose exact CSP evaluation equals `quadLeafScore`. -/
theorem quadValidTri_leafScore_eq {F : ConstraintFamily} {k D P oddStart : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (hstat : QuadStaticTables x.inst D P k oddStart mem0)
    {w12 w23 w13 v1 v2 v3 : ℕ}
    (hv1 : v1 < P ^ quadA1 k) (hv2 : v2 < P ^ quadA2 k) (hv3 : v3 < P ^ quadA3 k)
    (htri : quadValidTri x.inst P k oddStart hk mem0 w12 w23 w13 v1 v2 v3) :
    ∃ S ∈ (Finset.univ : Finset (Fin x.inst.n)).powersetCard k,
      quadLeafScore x.inst P k oddStart mem0 (v1, v2, v3) w12 w23 w13 =
        x.inst.eval (fun u ↦ decide (u ∈ S)) := by
  obtain ⟨ha1, ha2, ha3, _⟩ := quadA_pos_and_sum hk
  obtain ⟨h12, h23, h13⟩ := htri
  have hextract : ∀ {ar as : ℕ} {har1 : 1 ≤ ar} {has1 : 1 ≤ as}
      {cR vR cS vS : ℕ → ℕ} {wT uR uS : ℕ},
      quadCrossEdgeInd x.inst P ar as har1 has1 cR vR cS vS wT uR uS = 1 →
      vR uR = 1 ∧ vS uS = 1 ∧
      ∃ (hR : ∀ i : Fin ar, decodeBaseVec P ar (cR uR) i < x.inst.n)
        (hS : ∀ j : Fin as, decodeBaseVec P as (cS uS) j < x.inst.n),
        (⟨decodeBaseVec P ar (cR uR) ⟨ar - 1, by omega⟩, hR _⟩ : Fin x.inst.n) <
          ⟨decodeBaseVec P as (cS uS) ⟨0, by omega⟩, hS _⟩ ∧
        quadCrossWeight x.inst (fun i ↦ ⟨decodeBaseVec P ar (cR uR) i, hR i⟩)
          (fun j ↦ ⟨decodeBaseVec P as (cS uS) j, hS j⟩) = wT := by
    intro ar as har1 has1 cR vR cS vS wT uR uS h
    rw [quadCrossEdgeInd_eq_ite] at h
    split_ifs at h with hd
    exact of_classical_decide_eq_true hd
  obtain ⟨hv1_eq, hv2_eq, hR1, hS2, hlt12, hcw12⟩ := hextract h12
  obtain ⟨_, hv3_eq, hR2, hS3, hlt23, hcw23⟩ := hextract h23
  obtain ⟨_, _, hR1', hS3', _, hcw13⟩ := hextract h13
  obtain ⟨h1s, hm1, hnw1⟩ := hstat.sorted1.sound_valid v1 hv1 hv1_eq
  obtain ⟨h2s, hm2, hnw2⟩ := hstat.sorted2.sound_valid v2 hv2 hv2_eq
  obtain ⟨h3s, hm3, hnw3⟩ := hstat.sorted3.sound_valid v3 hv3 hv3_eq
  let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
  let t1 (i : Fin (quadA1 k)) : Fin x.inst.n :=
    ⟨decodeBaseVec P (quadA1 k) (mem0 (oddStart + 2 * (sl.code1 + v1))) i, h1s i⟩
  let t2 (j : Fin (quadA2 k)) : Fin x.inst.n :=
    ⟨decodeBaseVec P (quadA2 k) (mem0 (oddStart + 2 * (sl.code2 + v2))) j, h2s j⟩
  let t3 (l : Fin (quadA3 k)) : Fin x.inst.n :=
    ⟨decodeBaseVec P (quadA3 k) (mem0 (oddStart + 2 * (sl.code3 + v3))) l, h3s l⟩
  have hvalid : ValidTriTriple hk t1 t2 t3 := ⟨hm1, hm2, hm3, hlt12, hlt23⟩
  have hcard := (validTriTriple_lt_and_card hk hvalid).2.2.2
  have heq := quadTripartite_eval_eq hk har x hvalid
  refine ⟨triUnion t1 t2 t3, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
  dsimp only [quadLeafScore]
  rw [hnw1, hnw2, hnw3, ← hcw12, ← hcw23, ← hcw13]
  have hre : brutePosCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) +
      quadNodeWeight x.inst t1 + quadNodeWeight x.inst t2 + quadNodeWeight x.inst t3 +
      quadCrossWeight x.inst t1 t2 + quadCrossWeight x.inst t2 t3 + quadCrossWeight x.inst t1 t3 =
      brutePosCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) +
      (quadNodeWeight x.inst t1 + quadNodeWeight x.inst t2 + quadNodeWeight x.inst t3) +
      (quadCrossWeight x.inst t1 t2 + quadCrossWeight x.inst t2 t3 +
        quadCrossWeight x.inst t1 t3) := by omega
  rw [hre, heq]; omega

/-- Linearized cross-weight triple rank `< (W12_max + 1) * (W23_max + 1) * (W13_max + 1)`. -/
@[expose] def quadTripleRank (F : ConstraintFamily) (k w12 w23 w13 : ℕ) : ℕ :=
  let B23 := quadW23Max F k + 1
  let B13 := quadW13Max F k + 1
  (w12 * B23 + w23) * B13 + w13

/-- Arithmetic formula for `quadTripleRank`. -/
theorem quadTripleRank_eq (F : ConstraintFamily) (k w12 w23 w13 : ℕ) :
    quadTripleRank F k w12 w23 w13 =
      (w12 * (quadW23Max F k + 1) + w23) * (quadW13Max F k + 1) + w13 := rfl

/-- Strict monotonicity of `quadTripleRank` across lexicographic triple increment. -/
theorem quadTripleRank_next_eq {F : ConstraintFamily} {k w12 w23 w13 : ℕ}
    (h12 : w12 ≤ quadW12Max F k) (h23 : w23 ≤ quadW23Max F k) (h13 : w13 ≤ quadW13Max F k) :
    (w13 < quadW13Max F k →
      quadTripleRank F k w12 w23 (w13 + 1) = quadTripleRank F k w12 w23 w13 + 1) ∧
    (¬w13 < quadW13Max F k → w23 < quadW23Max F k →
      quadTripleRank F k w12 (w23 + 1) 0 = quadTripleRank F k w12 w23 w13 + 1) ∧
    (¬w13 < quadW13Max F k → ¬w23 < quadW23Max F k → w12 < quadW12Max F k →
      quadTripleRank F k (w12 + 1) 0 0 = quadTripleRank F k w12 w23 w13 + 1) ∧
    quadTripleRank F k w12 w23 w13 <
      (quadW12Max F k + 1) * (quadW23Max F k + 1) * (quadW13Max F k + 1) := by
  dsimp only [quadTripleRank]
  refine ⟨fun _ ↦ by omega,
    fun h1 _ ↦ by have : w13 = quadW13Max F k := by omega
                  subst this; ring,
    fun h1 h2 _ ↦ by
      have : w13 = quadW13Max F k := by omega
      have : w23 = quadW23Max F k := by omega
      subst_vars; ring, ?_⟩
  have h1 : w12 * (quadW23Max F k + 1) + w23 < (quadW12Max F k + 1) * (quadW23Max F k + 1) := by
    nlinarith
  nlinarith

/-- Injectivity of `quadTripleRank` on valid cross-weight triples. -/
theorem quadTripleRank_inj {F : ConstraintFamily} {k a12 a23 a13 b12 b23 b13 : ℕ}
    (ha23 : a23 ≤ quadW23Max F k) (ha13 : a13 ≤ quadW13Max F k)
    (hb23 : b23 ≤ quadW23Max F k) (hb13 : b13 ≤ quadW13Max F k)
    (heq : quadTripleRank F k a12 a23 a13 = quadTripleRank F k b12 b23 b13) :
    a12 = b12 ∧ a23 = b23 ∧ a13 = b13 := by
  dsimp only [quadTripleRank] at heq
  have h13 : a13 = b13 := by
    have := congrArg (· % (quadW13Max F k + 1)) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hq : a12 * (quadW23Max F k + 1) + a23 = b12 * (quadW23Max F k + 1) + b23 := by
    have := congrArg (· / (quadW13Max F k + 1)) heq
    rw [Nat.mul_comm _ (quadW13Max F k + 1), Nat.mul_comm _ (quadW13Max F k + 1),
      Nat.mul_add_div (Nat.succ_pos _), Nat.mul_add_div (Nat.succ_pos _),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), add_zero, add_zero] at this
    exact this
  have h23 : a23 = b23 := by
    have := congrArg (· % (quadW23Max F k + 1)) hq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have h12 : a12 = b12 := by
    have := congrArg (· / (quadW23Max F k + 1)) hq
    rw [Nat.mul_comm _ (quadW23Max F k + 1), Nat.mul_comm _ (quadW23Max F k + 1),
      Nat.mul_add_div (Nat.succ_pos _), Nat.mul_add_div (Nat.succ_pos _),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), add_zero, add_zero] at this
    exact this
  exact ⟨h12, h23, h13⟩

/-- Total number of cross-weight triples `(W12_max + 1) * (W23_max + 1) * (W13_max + 1)`. -/
@[expose] def quadNumTriples (F : ConstraintFamily) (k : ℕ) : ℕ :=
  (quadW12Max F k + 1) * (quadW23Max F k + 1) * (quadW13Max F k + 1)

/-- Product formula for `quadNumTriples`. -/
theorem quadNumTriples_eq (F : ConstraintFamily) (k : ℕ) :
    quadNumTriples F k = (quadW12Max F k + 1) * (quadW23Max F k + 1) * (quadW13Max F k + 1) := rfl

/-- Monotone step key `quadStepKey` that strictly increases at every active step of `quadSimStep`.
-/
@[expose] def quadStepKey (F : ConstraintFamily) (k D P : ℕ) (c : QuadCtrl) : ℕ :=
  let D_cap := P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
    P ^ quadA1 k * P ^ quadA2 k
  let K_lvl := (D_cap + 1) * 2 ^ k
  let K_tri := D * K_lvl
  if c.cont = 0 then quadNumTriples F k * K_tri
  else quadTripleRank F k c.w12 c.w23 c.w13 * K_tri +
    c.curD * K_lvl + c.bIdx * 2 ^ k + c.cIdx

/-- Value of `quadStepKey` on active states (`c.cont ≠ 0`). -/
theorem quadStepKey_of_cont_ne_zero (F : ConstraintFamily) (k D P : ℕ) {c : QuadCtrl}
    (hc : c.cont ≠ 0) :
    let D_cap := P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
      P ^ quadA1 k * P ^ quadA2 k
    let K_lvl := (D_cap + 1) * 2 ^ k
    let K_tri := D * K_lvl
    quadStepKey F k D P c =
      quadTripleRank F k c.w12 c.w23 c.w13 * K_tri +
        c.curD * K_lvl + c.bIdx * 2 ^ k + c.cIdx := by
  dsimp only [quadStepKey]; exact ite_eq_right hc

/-- Strict increase and upper bound of `quadStepKey` across `quadNextCtrl`. -/
theorem quadStepKey_lt_next {F : ConstraintFamily} {k D P : ℕ}
    {c c1 : QuadCtrl}
    (hc_same : c1.curD = c.curD ∧ c1.w12 = c.w12 ∧ c1.w23 = c.w23 ∧ c1.w13 = c.w13 ∧
      c1.prevLen = c.prevLen ∧ c1.bIdx = c.bIdx ∧ c1.cIdx = c.cIdx ∧ c1.cont = 1)
    (hc_ct : c.cont = 1)
    (hD : c.curD < D) (hbi : c.bIdx < c.prevLen) (hpl : c.prevLen ≤
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hci : c.cIdx < 2 ^ k)
    (hw : c.w12 ≤ quadW12Max F k ∧ c.w23 ≤ quadW23Max F k ∧ c.w13 ≤ quadW13Max F k) :
    quadStepKey F k D P c < quadStepKey F k D P (quadNextCtrl F k D P c1) ∧
    quadStepKey F k D P (quadNextCtrl F k D P c1) ≤
      quadNumTriples F k * (D * ((P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
        P ^ quadA1 k * P ^ quadA2 k + 1) * 2 ^ k)) := by
  let D_cap := P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
    P ^ quadA1 k * P ^ quadA2 k
  let K_lvl := (D_cap + 1) * 2 ^ k
  let K_tri := D * K_lvl
  have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
  have hK_lvl_pos : 0 < K_lvl := Nat.mul_pos (Nat.succ_pos _) h2k
  have htr := quadTripleRank_next_eq hw.1 hw.2.1 hw.2.2
  have hcell_lt : c.bIdx * 2 ^ k + c.cIdx < K_lvl := by
    have : c.bIdx * 2 ^ k + c.cIdx < (c.bIdx + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact this.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hlvl_lt : c.curD * K_lvl + c.bIdx * 2 ^ k + c.cIdx < K_tri := by
    have : c.curD * K_lvl + (c.bIdx * 2 ^ k + c.cIdx) < (c.curD + 1) * K_lvl := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle : (c.curD + 1) * K_lvl ≤ D * K_lvl := Nat.mul_le_mul_right _ hD
    omega
  have hkey_c : quadStepKey F k D P c =
      quadTripleRank F k c.w12 c.w23 c.w13 * K_tri +
        c.curD * K_lvl + c.bIdx * 2 ^ k + c.cIdx := by
    simp [quadStepKey, hc_ct, K_tri, K_lvl, D_cap]
  have hkey_c_lt : quadStepKey F k D P c < quadNumTriples F k * K_tri := by
    rw [hkey_c]
    have : quadTripleRank F k c.w12 c.w23 c.w13 * K_tri +
        (c.curD * K_lvl + c.bIdx * 2 ^ k + c.cIdx) <
        (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle : (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri ≤
        quadNumTriples F k * K_tri := Nat.mul_le_mul_right _ htr.2.2.2
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc_same
  rw [quadNextCtrl_eq]
  rw [h1, h2, h3, h4, h5, h6, h7]
  split_ifs with g1 g2 g3 g4 g5 g6
  · have hlt' : quadTripleRank F k c.w12 c.w23 c.w13 * K_tri + c.curD * K_lvl + c.bIdx * 2 ^ k +
        c.cIdx < quadNumTriples F k * K_tri := hkey_c ▸ hkey_c_lt
    dsimp only [K_tri, K_lvl, D_cap] at hlt'
    simp only [quadStepKey, h8, hc_ct, one_ne_zero, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · simp only [quadStepKey, h8, one_ne_zero, ↓reduceIte, add_zero]
    change quadStepKey F k D P c < _ ∧ _ ≤ quadNumTriples F k * K_tri
    rw [hkey_c]
    have hlt1 : c.bIdx * 2 ^ k + c.cIdx < (c.bIdx + 1) * 2 ^ k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle1 : (c.bIdx + 1) * 2 ^ k ≤ K_lvl := Nat.mul_le_mul_right _ (by omega)
    have hle2 : c.curD * K_lvl + (c.bIdx + 1) * 2 ^ k ≤ K_tri := by
      calc c.curD * K_lvl + (c.bIdx + 1) * 2 ^ k ≤ c.curD * K_lvl + K_lvl := by omega
        _ = (c.curD + 1) * K_lvl := by ring
        _ ≤ D * K_lvl := Nat.mul_le_mul_right _ hD
    have hle3 : quadTripleRank F k c.w12 c.w23 c.w13 * K_tri + K_tri ≤
        quadNumTriples F k * K_tri := by
      rw [show quadTripleRank F k c.w12 c.w23 c.w13 * K_tri + K_tri =
        (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri by ring]
      exact Nat.mul_le_mul_right _ htr.2.2.2
    exact ⟨by dsimp only [K_tri, K_lvl, D_cap] at hlt1 ⊢; omega,
      by dsimp only [K_tri, K_lvl, D_cap] at hle2 hle3 ⊢; omega⟩
  · simp only [quadStepKey, h8, one_ne_zero, ↓reduceIte, zero_mul, add_zero]
    change quadStepKey F k D P c < _ ∧ _ ≤ quadNumTriples F k * K_tri
    rw [hkey_c]
    have hlt1 : c.curD * K_lvl + c.bIdx * 2 ^ k + c.cIdx < (c.curD + 1) * K_lvl := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle1 : (c.curD + 1) * K_lvl ≤ K_tri := Nat.mul_le_mul_right _ g3.1.le
    have hle2 : quadTripleRank F k c.w12 c.w23 c.w13 * K_tri + K_tri ≤
        quadNumTriples F k * K_tri := by
      rw [show quadTripleRank F k c.w12 c.w23 c.w13 * K_tri + K_tri =
        (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri by ring]
      exact Nat.mul_le_mul_right _ htr.2.2.2
    exact ⟨by dsimp only [K_tri, K_lvl, D_cap] at hlt1 ⊢; omega,
      by dsimp only [K_tri, K_lvl, D_cap] at hle1 hle2 ⊢; omega⟩
  · simp only [quadStepKey, h8, one_ne_zero, ↓reduceIte, zero_mul, add_zero, htr.1 g4]
    change quadStepKey F k D P c < (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri ∧
      (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri ≤ quadNumTriples F k * K_tri
    rw [hkey_c]
    refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, Nat.mul_le_mul_right _ htr.2.2.2⟩
  · simp only [quadStepKey, h8, one_ne_zero, ↓reduceIte, zero_mul, add_zero, htr.2.1 g4 g5]
    change quadStepKey F k D P c < (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri ∧
      (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri ≤ quadNumTriples F k * K_tri
    rw [hkey_c]
    refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, Nat.mul_le_mul_right _ htr.2.2.2⟩
  · simp only [quadStepKey, h8, one_ne_zero, ↓reduceIte, zero_mul, add_zero, htr.2.2.1 g4 g5 g6]
    change quadStepKey F k D P c < (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri ∧
      (quadTripleRank F k c.w12 c.w23 c.w13 + 1) * K_tri ≤ quadNumTriples F k * K_tri
    rw [hkey_c]
    refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, Nat.mul_le_mul_right _ htr.2.2.2⟩
  · simp only [quadStepKey, ↓reduceIte]
    exact ⟨hkey_c_lt, le_rfl⟩

/-- Complete structural and optimality invariant of `QuadSim`. -/
structure QuadSimInv {F : ConstraintFamily} (x : CSPSetInstance F)
    (D P k oddStart : ℕ) (hk : 3 ≤ k) (mem0 : ℕ → ℕ) (st : QuadSim) : Prop where
  /-- `cont ≤ 1`. -/
  cont_le : st.ctrl.cont ≤ 1
  /-- Soundness: `st.best ≤ maxCSPVal k x.inst`. -/
  best_le : st.best ≤ maxCSPVal k x.inst
  /-- Active-state structural invariants when `st.ctrl.cont = 1`. -/
  active_inv : st.ctrl.cont = 1 →
    let c := st.ctrl
    let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
    let N1 := P ^ a1; let N2 := P ^ a2; let N3 := P ^ a3
    let D_cap := N2 * N3 + N1 * N3 + N1 * N2
    let m_d := 2 ^ c.curD
    c.curD < D ∧ c.sNext = 2 ^ (D - 1 - c.curD) ∧
    1 ≤ c.prevLen ∧ st.prevBoxes.length = c.prevLen ∧
    c.bIdx < c.prevLen ∧ c.cIdx < 2 ^ k ∧
    c.actLen = st.activeIdxs.length ∧
    c.w12 ≤ quadW12Max F k ∧ c.w23 ≤ quadW23Max F k ∧ c.w13 ≤ quadW13Max F k ∧
    (c.curD + 1 = D → c.actLen = 0) ∧
    (∀ b ∈ st.prevBoxes, b.1 < m_d ^ a1 ∧ b.2.1 < m_d ^ a2 ∧ b.2.2 < m_d ^ a3) ∧
    (∀ i (hi : i < st.prevBoxes.length), ∀ j (hj : j < st.prevBoxes.length),
      boxDiag st.prevBoxes[i] = boxDiag st.prevBoxes[j] → i = j) ∧
    (0 < c.curD → ∀ b ∈ st.prevBoxes,
      quadBoxHasTri x.inst P k oddStart hk mem0 b (2 * c.sNext) c.w12 c.w23 c.w13) ∧
    st.activeIdxs.Nodup ∧
    (∀ idx ∈ st.activeIdxs, idx < D_cap) ∧
    (∀ idx < D_cap, (st.diagBox idx).isSome ↔ idx ∈ st.activeIdxs) ∧
    (∀ idx < D_cap, ∀ b, st.diagBox idx = some b →
      b.1 < (2 * m_d) ^ a1 ∧ b.2.1 < (2 * m_d) ^ a2 ∧ b.2.2 < (2 * m_d) ^ a3 ∧
      quadDiagIdx N1 N2 N3 b = idx ∧
      quadBoxHasTri x.inst P k oddStart hk mem0 b c.sNext c.w12 c.w23 c.w13) ∧
    (∀ (j : ℕ) (hj : j < st.prevBoxes.length), ∀ c' < 2 ^ k,
      (j < c.bIdx ∨ (j = c.bIdx ∧ c' < c.cIdx)) →
      let ch := quadChildBoxOf k st.prevBoxes[j] c'
      quadBoxHasTri x.inst P k oddStart hk mem0 ch c.sNext c.w12 c.w23 c.w13 →
        if c.curD + 1 = D then
          quadLeafScore x.inst P k oddStart mem0 ch c.w12 c.w23 c.w13 ≤ st.best
        else
          ∃ bStar, st.diagBox (quadDiagIdx N1 N2 N3 ch) = some bStar ∧
            boxShift bStar ≤ boxShift ch)
  /-- Completeness invariant: every valid triangle `(v1, v2, v3)` with cross weights
  `(w12*, w23*, w13*)` is either in a strictly future triple, dominated in `prevBoxes`, or
  already beaten by `st.best`. -/
  complete_inv :
    let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
    let nw1 (v : ℕ) := mem0 (oddStart + 2 * (sl.nw1 + v))
    let nw2 (v : ℕ) := mem0 (oddStart + 2 * (sl.nw2 + v))
    let nw3 (v : ℕ) := mem0 (oddStart + 2 * (sl.nw3 + v))
    ∀ w12 w23 w13 v1 v2 v3,
      w12 ≤ quadW12Max F k → w23 ≤ quadW23Max F k → w13 ≤ quadW13Max F k →
      v1 < P ^ quadA1 k → v2 < P ^ quadA2 k → v3 < P ^ quadA3 k →
      quadValidTri x.inst P k oddStart hk mem0 w12 w23 w13 v1 v2 v3 →
        (st.ctrl.cont = 1 ∧
          quadTripleRank F k st.ctrl.w12 st.ctrl.w23 st.ctrl.w13 <
            quadTripleRank F k w12 w23 w13) ∨
        (st.ctrl.cont = 1 ∧
          st.ctrl.w12 = w12 ∧ st.ctrl.w23 = w23 ∧ st.ctrl.w13 = w13 ∧
          ∃ p ∈ st.prevBoxes, ∃ u1 u2 u3,
            p.1 * (2 * st.ctrl.sNext) ^ quadA1 k ≤ u1 ∧
            u1 < (p.1 + 1) * (2 * st.ctrl.sNext) ^ quadA1 k ∧
            p.2.1 * (2 * st.ctrl.sNext) ^ quadA2 k ≤ u2 ∧
            u2 < (p.2.1 + 1) * (2 * st.ctrl.sNext) ^ quadA2 k ∧
            p.2.2 * (2 * st.ctrl.sNext) ^ quadA3 k ≤ u3 ∧
            u3 < (p.2.2 + 1) * (2 * st.ctrl.sNext) ^ quadA3 k ∧
            quadValidTri x.inst P k oddStart hk mem0 w12 w23 w13 u1 u2 u3 ∧
            nw1 v1 + nw2 v2 + nw3 v3 ≤ nw1 u1 + nw2 u2 + nw3 u3) ∨
        quadLeafScore x.inst P k oddStart mem0 (v1, v2, v3) w12 w23 w13 ≤ st.best

/-- Grid bound for a child box `quadChildBoxOf k p cIdx` when `p` lies in the `m_d`-grid. -/
theorem child_grid_bound {k m_d : ℕ} (hk : 3 ≤ k) {p : Box3} {cIdx : ℕ}
    (hp : p.1 < m_d ^ quadA1 k ∧ p.2.1 < m_d ^ quadA2 k ∧ p.2.2 < m_d ^ quadA3 k)
    (hc : cIdx < 2 ^ k) :
    let ch := quadChildBoxOf k p cIdx
    ch.1 < (2 * m_d) ^ quadA1 k ∧ ch.2.1 < (2 * m_d) ^ quadA2 k ∧
      ch.2.2 < (2 * m_d) ^ quadA3 k := by
  obtain ⟨_, _, _, hasum⟩ := quadA_pos_and_sum hk
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  have hc1 : cIdx % 2 ^ a1 < 2 ^ a1 := Nat.mod_lt _ (Nat.two_pow_pos a1)
  have hrem : cIdx / 2 ^ a1 < 2 ^ (a2 + a3) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show a1 + (a2 + a3) = k from by omega]; exact hc
  have hc2 : (cIdx / 2 ^ a1) % 2 ^ a2 < 2 ^ a2 := Nat.mod_lt _ (Nat.two_pow_pos a2)
  have hc3 : (cIdx / 2 ^ a1) / 2 ^ a2 < 2 ^ a3 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hrem)
  rw [quadChildBoxOf_eq]
  dsimp only [a1, a2, a3] at hc1 hc2 hc3
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
  have h1 : 2 ^ quadA1 k * (p.1 + 1) ≤ 2 ^ quadA1 k * m_d ^ quadA1 k :=
    Nat.mul_le_mul_left _ hp.1
  have h2 : 2 ^ quadA2 k * (p.2.1 + 1) ≤ 2 ^ quadA2 k * m_d ^ quadA2 k :=
    Nat.mul_le_mul_left _ hp.2.1
  have h3 : 2 ^ quadA3 k * (p.2.2 + 1) ≤ 2 ^ quadA3 k * m_d ^ quadA3 k :=
    Nat.mul_le_mul_left _ hp.2.2
  rw [Nat.mul_add, Nat.mul_one] at h1 h2 h3
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

/-- Initial `QuadSimInit P` satisfies `QuadSimInv`. -/
theorem quadSimInv_init {F : ConstraintFamily} {k D P oddStart : ℕ}
    (hk : 3 ≤ k) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (hstat : QuadStaticTables x.inst D P k oddStart mem0) :
    QuadSimInv x D P k oddStart hk mem0 (quadSimInit P) := by
  obtain ⟨hD2, hP_eq, _, _⟩ := hstat.dyadic_bounds
  have hs0 : P / 2 = 2 ^ (D - 1) := by
    conv_lhs =>
      rw [hP_eq, show D = (D - 1) + 1 from by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]
  refine ⟨le_rfl, Nat.zero_le _, fun _ ↦ ?_, fun w12 w23 w13 v1 v2 v3 _ _ _ hv1 hv2 hv3 htri ↦ ?_⟩
  · dsimp only [quadSimInit]
    refine ⟨by omega, by simpa using hs0, le_rfl, rfl, by decide, Nat.two_pow_pos k,
      rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun h ↦ absurd h (by omega),
      fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; simp,
      fun i hi j hj _ ↦ by simp at hi hj; omega,
      fun h0 ↦ absurd h0 (by decide), List.nodup_nil, fun _ h ↦ by simp at h,
      fun _ _ ↦ by simp, fun _ _ _ h ↦ by simp at h,
      fun _ _ _ _ hlt ↦ by simp at hlt⟩
  · by_cases hz : w12 = 0 ∧ w23 = 0 ∧ w13 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hz
      refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, (0, 0, 0), by simp [quadSimInit], v1, v2, v3, ?_⟩)
      have h2s : 2 * (quadSimInit P).ctrl.sNext = P := by
        dsimp only [quadSimInit]; rw [hs0]
        conv_rhs => rw [hP_eq, show D = (D - 1) + 1 from by omega, pow_succ]
        ring
      rw [h2s]
      exact ⟨by simp, by simpa using hv1, by simp, by simpa using hv2,
        by simp, by simpa using hv3, htri, le_rfl⟩
    · refine Or.inl ⟨rfl, ?_⟩
      dsimp only [quadSimInit, quadTripleRank]
      simp only [zero_mul, add_zero]
      have : 0 < w12 ∨ 0 < w23 ∨ 0 < w13 := by omega
      rcases this with h | h | h
      · have := Nat.mul_pos (Nat.mul_pos h (by omega : 0 < quadW23Max F k + 1))
          (by omega : 0 < quadW13Max F k + 1)
        rw [Nat.add_mul]; omega
      · have := Nat.mul_pos h (by omega : 0 < quadW13Max F k + 1)
        rw [Nat.add_mul]; omega
      · omega

/-- Cardinality bound on `prevLen` at level `curD`: bounded by the number of distinct grid diagonals
in `[0, m_d^{a1}) × [0, m_d^{a2}) × [0, m_d^{a3})`. -/
theorem prevLen_le_grid_diags {F : ConstraintFamily} {k D P oddStart : ℕ}
    {hk : 3 ≤ k} {x : CSPSetInstance F} {mem0 : ℕ → ℕ} {st : QuadSim}
    (hinv : QuadSimInv x D P k oddStart hk mem0 st) (hct : st.ctrl.cont = 1) :
    let m_d := 2 ^ st.ctrl.curD
    st.ctrl.prevLen ≤ m_d ^ (quadA2 k + quadA3 k) + m_d ^ (quadA1 k + quadA3 k) +
      m_d ^ (quadA1 k + quadA2 k) := by
  intro m_d
  obtain ⟨_, _, _, hlen, _, _, _, _, _, _, _, hgrid, hinj, _⟩ := hinv.active_inv hct
  let S := st.prevBoxes.toFinset
  have hnd : st.prevBoxes.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    exact Fin.ext (hinj i hi j hj (congrArg boxDiag heq))
  have hcard : S.card = st.ctrl.prevLen := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have hle := card_diags_in_box_grid_le (m_d ^ quadA1 k) (m_d ^ quadA2 k) (m_d ^ quadA3 k) S
    (fun b hb ↦ hgrid b (List.mem_toFinset.mp hb))
    (fun b₁ hb₁ b₂ hb₂ hEq ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb₁)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb₂)
      have hij := hinj i hi j hj hEq; subst hij; rfl)
  rw [hcard, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at hle
  exact hle

end Papers.arxiv_2505_17314

end
