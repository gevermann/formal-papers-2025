module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.KasteleynTC1BlockA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `UniformTC1` Circuit Block for Deterministic BFS Kasteleyn Orientations (Stages 6a–11e)

Continuation of `KasteleynTC1BlockA`: defines stages 6a through 11e and the full
`O(log Ecap)`-depth threshold block `kasteleynOriBlock Ecap`.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib Cslib.Complexity Cslib.Complexity.Graph

section KasLayers

/-! #### Stage 6a: carry Slots A,B,C & `reachLe[t, f, g]`; compute `noSmallerComp[f, r]` -/

/-- Kasteleyn stage `S6a` wire-weight function. -/
@[expose] def kasS6aWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffPE Ecap then
      if src = dst then 1 else 0
    else if W + D * D ≤ dst ∧ dst < W + 2 * (D * D) then
      let rel := dst - (W + D * D); let f := rel / D; let r := rel % D
      if W + D * W + f * D ≤ src ∧ src < W + D * W + f * D + r then 1 else 0
    else if W ≤ dst ∧ (dst - W) / W ≤ D ∧ (dst - W) % W < D * D then
      if src = dst then 1 else 0
    else 0

theorem kasS6aWW_eq (Ecap dst src : ℕ) :
    kasS6aWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffPE Ecap then
          if src = dst then 1 else 0
        else if W + D * D ≤ dst ∧ dst < W + 2 * (D * D) then
          let rel := dst - (W + D * D); let f := rel / D; let r := rel % D
          if W + D * W + f * D ≤ src ∧ src < W + D * W + f * D + r then 1 else 0
        else if W ≤ dst ∧ (dst - W) / W ≤ D ∧ (dst - W) % W < D * D then
          if src = dst then 1 else 0
        else 0 := rfl

/-- Kasteleyn stage `S6a` gate-negation flag. -/
@[expose] def kasS6aNeg (Ecap dst : ℕ) : Bool :=
  if Ecap = 0 then false
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    decide (W + D * D ≤ dst ∧ dst < W + 2 * (D * D))

theorem kasS6aNeg_eq (Ecap dst : ℕ) :
    kasS6aNeg Ecap dst =
      if Ecap = 0 then false
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        decide (W + D * D ≤ dst ∧ dst < W + 2 * (D * D)) := rfl

theorem kasS6a_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS6aWW Ecap dst.val src.val) ≤ kasD Ecap + 1 := by
  unfold kasS6aWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs with h1 h2 h3
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · set D := kasD Ecap; set W := kasWimm Ecap
      set rel := dst.val - (W + D * D); set f := rel / D; set r := rel % D
      have hr : r < D := Nat.mod_lt _ (by dsimp only [D]; dsimp only [kasD_eq]; omega)
      have hrew : ∀ src : Fin (kasWidth Ecap),
          (if W + D * W + f * D ≤ src.val ∧ src.val < W + D * W + f * D + r then 1 else 0) =
            if W + D * W + f * D ≤ src.val ∧ src.val - (W + D * W + f * D) < r then 1 else 0 :=
        fun src => by
          by_cases hc : W + D * W + f * D ≤ src.val ∧ src.val < W + D * W + f * D + r
          · have hc' : W + D * W + f * D ≤ src.val ∧ src.val - (W + D * W + f * D) < r := by omega
            simp [hc, hc']
          · have hc' : ¬ (W + D * W + f * D ≤ src.val ∧ src.val - (W + D * W + f * D) < r) := by
              omega
            simp [hc, hc']
      simp_rw [hrew]
      exact (sum_ite_sub_range_le (off := W + D * W + f * D) (fun x => x < r)
        (fun _ hx => hx)).trans (by omega)
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · simp

/-- Kasteleyn stage `S6a` layered `TC^1` block. -/
@[expose] def kasS6aBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS6aWW Ecap d.val s.val)
    (fun _ => 1) (fun d => kasS6aNeg Ecap d.val) (kasD Ecap + 1) (kasS6a_fanIn Ecap)

theorem kasS6aBlock_eq (Ecap : ℕ) :
    kasS6aBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS6aWW Ecap d.val s.val)
        (fun _ => 1) (fun d => kasS6aNeg Ecap d.val) (kasD Ecap + 1) (kasS6a_fanIn Ecap) := rfl

/-! #### Stage 6b: carry Slots A,B,C & `reachLe`; compute `isRoot[f, r]` -/

/-- Kasteleyn stage `S6b` wire-weight function. -/
@[expose] def kasS6bWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffPE Ecap then
      if src = dst then 1 else 0
    else if W + D * D ≤ dst ∧ dst < W + 2 * (D * D) then
      let rel := dst - (W + D * D); let f := rel / D; let r := rel % D
      (if src = W + D * W + f * D + r then 1 else 0) + (if src = dst then 1 else 0)
    else if W ≤ dst ∧ (dst - W) / W ≤ D ∧ (dst - W) % W < D * D then
      if src = dst then 1 else 0
    else 0

theorem kasS6bWW_eq (Ecap dst src : ℕ) :
    kasS6bWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffPE Ecap then
          if src = dst then 1 else 0
        else if W + D * D ≤ dst ∧ dst < W + 2 * (D * D) then
          let rel := dst - (W + D * D); let f := rel / D; let r := rel % D
          (if src = W + D * W + f * D + r then 1 else 0) + (if src = dst then 1 else 0)
        else if W ≤ dst ∧ (dst - W) / W ≤ D ∧ (dst - W) % W < D * D then
          if src = dst then 1 else 0
        else 0 := rfl

/-- Kasteleyn stage `S6b` gate-threshold function. -/
@[expose] def kasS6bTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W + D * D ≤ dst ∧ dst < W + 2 * (D * D) then 2 else 1

theorem kasS6bTh_eq (Ecap dst : ℕ) :
    kasS6bTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W + D * D ≤ dst ∧ dst < W + 2 * (D * D) then 2 else 1 := rfl

theorem kasS6b_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS6bWW Ecap dst.val src.val) ≤ 2 := by
  unfold kasS6bWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · rw [Finset.sum_add_distrib]
      have a := sum_ite_eq_le_one (W := kasWidth Ecap)
        (kasWimm Ecap + kasD Ecap * kasWimm Ecap +
          (dst.val - (kasWimm Ecap + kasD Ecap * kasD Ecap)) / kasD Ecap * kasD Ecap +
          (dst.val - (kasWimm Ecap + kasD Ecap * kasD Ecap)) % kasD Ecap)
      have b := sum_ite_eq_le_one (W := kasWidth Ecap) dst.val
      omega
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · simp

/-- Kasteleyn stage `S6b` layered `TC^1` block. -/
@[expose] def kasS6bBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS6bWW Ecap d.val s.val)
    (fun d => kasS6bTh Ecap d.val) (fun _ => false) 2 (kasS6b_fanIn Ecap)

theorem kasS6bBlock_eq (Ecap : ℕ) :
    kasS6bBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS6bWW Ecap d.val s.val)
        (fun d => kasS6bTh Ecap d.val) (fun _ => false) 2 (kasS6b_fanIn Ecap) := rfl

/-! #### Stage 6c: carry Slots A,B,C; compute `rootReach[t, f, r] = isRoot[f, r] ∧ reachLe[t, r, f]`
-/

/-- Kasteleyn stage `S6c` wire-weight function. -/
@[expose] def kasS6cWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffPE Ecap then
      if src = dst then 1 else 0
    else if W ≤ dst ∧ (dst - W) / W < D ∧ (dst - W) % W < D * D then
      let t := (dst - W) / W; let w := (dst - W) % W; let f := w / D; let r := w % D
      (if src = W + D * D + f * D + r then 1 else 0) +
      (if src = W + t * W + r * D + f then 1 else 0)
    else 0

theorem kasS6cWW_eq (Ecap dst src : ℕ) :
    kasS6cWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffPE Ecap then
          if src = dst then 1 else 0
        else if W ≤ dst ∧ (dst - W) / W < D ∧ (dst - W) % W < D * D then
          let t := (dst - W) / W; let w := (dst - W) % W; let f := w / D; let r := w % D
          (if src = W + D * D + f * D + r then 1 else 0) +
          (if src = W + t * W + r * D + f then 1 else 0)
        else 0 := rfl

/-- Kasteleyn stage `S6c` gate-threshold function. -/
@[expose] def kasS6cTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ (dst - W) / W < D ∧ (dst - W) % W < D * D then 2 else 1

theorem kasS6cTh_eq (Ecap dst : ℕ) :
    kasS6cTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ (dst - W) / W < D ∧ (dst - W) % W < D * D then 2 else 1 := rfl

theorem kasS6c_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS6cWW Ecap dst.val src.val) ≤ 2 := by
  unfold kasS6cWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · exact sum_two_ite_eq_le_two _ _
    · simp

/-- Kasteleyn stage `S6c` layered `TC^1` block. -/
@[expose] def kasS6cBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS6cWW Ecap d.val s.val)
    (fun d => kasS6cTh Ecap d.val) (fun _ => false) 2 (kasS6c_fanIn Ecap)

theorem kasS6cBlock_eq (Ecap : ℕ) :
    kasS6cBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS6cWW Ecap d.val s.val)
        (fun d => kasS6cTh Ecap d.val) (fun _ => false) 2 (kasS6c_fanIn Ecap) := rfl

/-! #### Stage 6d: carry Slots A,B,C; compute `distLe[t, f]` and `notDistLe[t, f]` -/

/-- Kasteleyn stage `S6d` wire-weight function. -/
@[expose] def kasS6dWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffPE Ecap then
      if src = dst then 1 else 0
    else if W ≤ dst ∧ dst < W + 2 * (D * D) then
      let rel := (dst - W) % (D * D); let t := rel / D; let f := rel % D
      if W + t * W + f * D ≤ src ∧ src < W + t * W + f * D + D then 1 else 0
    else 0

theorem kasS6dWW_eq (Ecap dst src : ℕ) :
    kasS6dWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffPE Ecap then
          if src = dst then 1 else 0
        else if W ≤ dst ∧ dst < W + 2 * (D * D) then
          let rel := (dst - W) % (D * D); let t := rel / D; let f := rel % D
          if W + t * W + f * D ≤ src ∧ src < W + t * W + f * D + D then 1 else 0
        else 0 := rfl

/-- Kasteleyn stage `S6d` gate-negation flag. -/
@[expose] def kasS6dNeg (Ecap dst : ℕ) : Bool :=
  if Ecap = 0 then false
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    decide (W + D * D ≤ dst ∧ dst < W + 2 * (D * D))

theorem kasS6dNeg_eq (Ecap dst : ℕ) :
    kasS6dNeg Ecap dst =
      if Ecap = 0 then false
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        decide (W + D * D ≤ dst ∧ dst < W + 2 * (D * D)) := rfl

theorem kasS6d_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS6dWW Ecap dst.val src.val) ≤ kasD Ecap + 1 := by
  unfold kasS6dWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · set D := kasD Ecap; set W := kasWimm Ecap
      set rel := (dst.val - W) % (D * D); set t := rel / D; set f := rel % D
      have hrew : ∀ src : Fin (kasWidth Ecap),
          (if W + t * W + f * D ≤ src.val ∧ src.val < W + t * W + f * D + D then 1 else 0) =
            if W + t * W + f * D ≤ src.val ∧ src.val - (W + t * W + f * D) < D then 1 else 0 :=
        fun src => by
          by_cases hc : W + t * W + f * D ≤ src.val ∧ src.val < W + t * W + f * D + D
          · have hc' : W + t * W + f * D ≤ src.val ∧ src.val - (W + t * W + f * D) < D := by omega
            simp [hc, hc']
          · have hc' : ¬ (W + t * W + f * D ≤ src.val ∧ src.val - (W + t * W + f * D) < D) := by
              omega
            simp [hc, hc']
      simp_rw [hrew]
      exact (sum_ite_sub_range_le (off := W + t * W + f * D) (fun r => r < D)
        (fun _ hr => hr)).trans (by omega)
    · simp

/-- Kasteleyn stage `S6d` layered `TC^1` block. -/
@[expose] def kasS6dBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS6dWW Ecap d.val s.val)
    (fun _ => 1) (fun d => kasS6dNeg Ecap d.val) (kasD Ecap + 1) (kasS6d_fanIn Ecap)

theorem kasS6dBlock_eq (Ecap : ℕ) :
    kasS6dBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS6dWW Ecap d.val s.val)
        (fun _ => 1) (fun d => kasS6dNeg Ecap d.val) (kasD Ecap + 1) (kasS6d_fanIn Ecap) := rfl

/-! #### Stage 7a & 7b: compute `closerT[t, g, f]` and `closer[g, f]` -/

/-- Kasteleyn stage `S7a` wire-weight function. -/
@[expose] def kasS7aWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffPE Ecap then
      if src = dst then 1 else 0
    else if W ≤ dst ∧ dst < W + D * D * D then
      let rel := dst - W; let f := rel % D; let g := rel / D % D; let t := rel / D / D
      (if src = W + t * D + g then 1 else 0) + (if src = W + D * D + t * D + f then 1 else 0)
    else 0

theorem kasS7aWW_eq (Ecap dst src : ℕ) :
    kasS7aWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffPE Ecap then
          if src = dst then 1 else 0
        else if W ≤ dst ∧ dst < W + D * D * D then
          let rel := dst - W; let f := rel % D; let g := rel / D % D; let t := rel / D / D
          (if src = W + t * D + g then 1 else 0) + (if src = W + D * D + t * D + f then 1 else 0)
        else 0 := rfl

/-- Kasteleyn stage `S7a` gate-threshold function. -/
@[expose] def kasS7aTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + D * D * D then 2 else 1

theorem kasS7aTh_eq (Ecap dst : ℕ) :
    kasS7aTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + D * D * D then 2 else 1 := rfl

theorem kasS7a_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS7aWW Ecap dst.val src.val) ≤ 2 := by
  unfold kasS7aWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · exact sum_two_ite_eq_le_two _ _
    · simp

/-- Kasteleyn stage `S7a` layered `TC^1` block. -/
@[expose] def kasS7aBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS7aWW Ecap d.val s.val)
    (fun d => kasS7aTh Ecap d.val) (fun _ => false) 2 (kasS7a_fanIn Ecap)

theorem kasS7aBlock_eq (Ecap : ℕ) :
    kasS7aBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS7aWW Ecap d.val s.val)
        (fun d => kasS7aTh Ecap d.val) (fun _ => false) 2 (kasS7a_fanIn Ecap) := rfl

/-- Kasteleyn stage `S7b` wire-weight function. -/
@[expose] def kasS7bWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffPE Ecap then
      if src = dst then 1 else 0
    else if W ≤ dst ∧ dst < W + D * D then
      if W ≤ src ∧ src < W + D * D * D ∧ (src - W) % (D * D) = dst - W then 1 else 0
    else 0

theorem kasS7bWW_eq (Ecap dst src : ℕ) :
    kasS7bWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffPE Ecap then
          if src = dst then 1 else 0
        else if W ≤ dst ∧ dst < W + D * D then
          if W ≤ src ∧ src < W + D * D * D ∧ (src - W) % (D * D) = dst - W then 1 else 0
        else 0 := rfl

theorem kasS7b_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS7bWW Ecap dst.val src.val) ≤ kasD Ecap + 1 := by
  unfold kasS7bWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · rw [← Finset.card_filter]
      exact (card_filter_mod_slice_le (kasWidth Ecap) (kasWimm Ecap) (kasD Ecap)
        (dst.val - kasWimm Ecap) _ fun _ h => h).trans (by omega)
    · simp

/-- Kasteleyn stage `S7b` layered `TC^1` block. -/
@[expose] def kasS7bBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS7bWW Ecap d.val s.val)
    (fun _ => 1) (fun _ => false) (kasD Ecap + 1) (kasS7b_fanIn Ecap)

theorem kasS7bBlock_eq (Ecap : ℕ) :
    kasS7bBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS7bWW Ecap d.val s.val)
        (fun _ => 1) (fun _ => false) (kasD Ecap + 1) (kasS7b_fanIn Ecap) := rfl

/-! #### Stage 8a..8e: `candDart`, `candEdge` + `noSmallerCand`, `parentEdge`, `parentDart`,
`boolPowBank parentFace` -/

/-- Kasteleyn stage `S8a` wire-weight function. -/
@[expose] def kasS8aWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffPE Ecap then
      if src = dst then 1 else 0
    else if W ≤ dst ∧ dst < W + D * D * D then
      let rel := dst - W; let g := rel % D; let f := rel / D % D; let d := rel / D / D
      (if src = d * D + f then 1 else 0) +
      (if src = revDartIdx d * D + g then 1 else 0) +
      (if src = W + g * D + f then 1 else 0)
    else 0

theorem kasS8aWW_eq (Ecap dst src : ℕ) :
    kasS8aWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffPE Ecap then
          if src = dst then 1 else 0
        else if W ≤ dst ∧ dst < W + D * D * D then
          let rel := dst - W; let g := rel % D; let f := rel / D % D; let d := rel / D / D
          (if src = d * D + f then 1 else 0) +
          (if src = revDartIdx d * D + g then 1 else 0) +
          (if src = W + g * D + f then 1 else 0)
        else 0 := rfl

/-- Kasteleyn stage `S8a` gate-threshold function. -/
@[expose] def kasS8aTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + D * D * D then 3 else 1

theorem kasS8aTh_eq (Ecap dst : ℕ) :
    kasS8aTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + D * D * D then 3 else 1 := rfl

theorem kasS8a_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS8aWW Ecap dst.val src.val) ≤ 3 := by
  unfold kasS8aWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · exact sum_three_ite_eq_le_three _ _ _
    · simp

/-- Kasteleyn stage `S8a` layered `TC^1` block. -/
@[expose] def kasS8aBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS8aWW Ecap d.val s.val)
    (fun d => kasS8aTh Ecap d.val) (fun _ => false) 3 (kasS8a_fanIn Ecap)

theorem kasS8aBlock_eq (Ecap : ℕ) :
    kasS8aBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS8aWW Ecap d.val s.val)
        (fun d => kasS8aTh Ecap d.val) (fun _ => false) 3 (kasS8a_fanIn Ecap) := rfl

/-- Kasteleyn stage `S8b` wire-layout offset `OffCE`. -/
@[expose] def kasS8bOffCE (Ecap : ℕ) : ℕ := kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap

theorem kasS8bOffCE_eq (Ecap : ℕ) :
    kasS8bOffCE Ecap = kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap := rfl

/-- Kasteleyn stage `S8b` wire-layout offset `OffNS`. -/
@[expose] def kasS8bOffNS (Ecap : ℕ) : ℕ := kasS8bOffCE Ecap + kasD Ecap * Ecap

theorem kasS8bOffNS_eq (Ecap : ℕ) : kasS8bOffNS Ecap = kasS8bOffCE Ecap + kasD Ecap * Ecap := rfl

/-- Kasteleyn stage `S8b` wire-weight function. -/
@[expose] def kasS8bWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffPE Ecap ∨ (W ≤ dst ∧ dst < kasS8bOffCE Ecap) then
      if src = dst then 1 else 0
    else if kasS8bOffCE Ecap ≤ dst ∧ dst < kasS8bOffNS Ecap then
      let rel := dst - kasS8bOffCE Ecap; let f := rel / Ecap; let e := rel % Ecap
      if W ≤ src ∧ src < kasS8bOffCE Ecap ∧
          (src - W) / D / D / 2 = e ∧ (src - W) / D % D = f then 1 else 0
    else if kasS8bOffNS Ecap ≤ dst ∧ dst < kasS8bOffNS Ecap + D * Ecap then
      let rel := dst - kasS8bOffNS Ecap; let f := rel / Ecap; let e := rel % Ecap
      if W ≤ src ∧ src < kasS8bOffCE Ecap ∧
          (src - W) / D / D / 2 < e ∧ (src - W) / D % D = f then 1 else 0
    else 0

theorem kasS8bWW_eq (Ecap dst src : ℕ) :
    kasS8bWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffPE Ecap ∨ (W ≤ dst ∧ dst < kasS8bOffCE Ecap) then
          if src = dst then 1 else 0
        else if kasS8bOffCE Ecap ≤ dst ∧ dst < kasS8bOffNS Ecap then
          let rel := dst - kasS8bOffCE Ecap; let f := rel / Ecap; let e := rel % Ecap
          if W ≤ src ∧ src < kasS8bOffCE Ecap ∧
              (src - W) / D / D / 2 = e ∧ (src - W) / D % D = f then 1 else 0
        else if kasS8bOffNS Ecap ≤ dst ∧ dst < kasS8bOffNS Ecap + D * Ecap then
          let rel := dst - kasS8bOffNS Ecap; let f := rel / Ecap; let e := rel % Ecap
          if W ≤ src ∧ src < kasS8bOffCE Ecap ∧
              (src - W) / D / D / 2 < e ∧ (src - W) / D % D = f then 1 else 0
        else 0 := rfl

/-- Kasteleyn stage `S8b` gate-negation flag. -/
@[expose] def kasS8bNeg (Ecap dst : ℕ) : Bool :=
  if Ecap = 0 then false
  else decide (kasS8bOffNS Ecap ≤ dst ∧ dst < kasS8bOffNS Ecap + kasD Ecap * Ecap)

theorem kasS8bNeg_eq (Ecap dst : ℕ) :
    kasS8bNeg Ecap dst =
      if Ecap = 0 then false
      else decide (kasS8bOffNS Ecap ≤ dst ∧ dst < kasS8bOffNS Ecap + kasD Ecap * Ecap) := rfl

theorem kasS8b_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS8bWW Ecap dst.val src.val) ≤ kasD Ecap * kasD Ecap + 1 := by
  unfold kasS8bWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · rw [← Finset.card_filter]
      set D := kasD Ecap; set W := kasWimm Ecap
      have hD : 0 < D := by dsimp only [D]; dsimp only [kasD_eq]; omega
      have hmap : ∀ a ∈ (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
          W ≤ src.val ∧ src.val < kasS8bOffCE Ecap ∧
          (src.val - W) / D / D / 2 = (dst.val - kasS8bOffCE Ecap) % Ecap ∧
          (src.val - W) / D % D = (dst.val - kasS8bOffCE Ecap) / Ecap),
          ((a.val - W) / D / D) * D + (a.val - W) % D ∈ Finset.range (D * D) := fun a ha => by
        have hlt : a.val - W < D * D * D := by
          have h1 := (Finset.mem_filter.mp ha).2.1
          have h2 := (Finset.mem_filter.mp ha).2.2.1
          change a.val < W + D * D * D at h2; omega
        have hd1 : (a.val - W) / D < D * D := Nat.div_lt_of_lt_mul (mul_comm (D * D) D ▸ hlt)
        have hd2 : (a.val - W) / D / D < D := Nat.div_lt_of_lt_mul (mul_comm D D ▸ hd1)
        have hm : (a.val - W) % D < D := Nat.mod_lt _ hD
        exact Finset.mem_range.mpr (by nlinarith only [hd2, hm])
      have hinj : Set.InjOn (fun a : Fin (kasWidth Ecap) =>
            ((a.val - W) / D / D) * D + (a.val - W) % D)
          (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
            W ≤ src.val ∧ src.val < kasS8bOffCE Ecap ∧
            (src.val - W) / D / D / 2 = (dst.val - kasS8bOffCE Ecap) % Ecap ∧
            (src.val - W) / D % D = (dst.val - kasS8bOffCE Ecap) / Ecap) := by
        intro a ha b hb heq
        have ha1 := (Finset.mem_filter.mp ha).2.1
        have hb1 := (Finset.mem_filter.mp hb).2.1
        have ha3 := (Finset.mem_filter.mp ha).2.2.2.2
        have hb3 := (Finset.mem_filter.mp hb).2.2.2.2
        have hm_a : (a.val - W) % D < D := Nat.mod_lt _ hD
        have hm_b : (b.val - W) % D < D := Nat.mod_lt _ hD
        have hdiv := congrArg (· / D) heq
        have hmod := congrArg (· % D) heq
        rw [mul_add_div_right hD hm_a, mul_add_div_right hD hm_b] at hdiv
        rw [mul_add_mod_right hm_a, mul_add_mod_right hm_b] at hmod
        have e1a := Nat.div_add_mod (a.val - W) D
        have e2a := Nat.div_add_mod ((a.val - W) / D) D
        have e1b := Nat.div_add_mod (b.val - W) D
        have e2b := Nat.div_add_mod ((b.val - W) / D) D
        have hq : (a.val - W) / D = (b.val - W) / D := by rw [← e2a, ← e2b, hdiv, ha3, hb3]
        have hsub : a.val - W = b.val - W := by rw [← e1a, ← e1b, hq, hmod]
        exact Fin.ext (by omega)
      calc (Finset.univ.filter _).card
          ≤ (Finset.range (D * D)).card := Finset.card_le_card_of_injOn _ hmap hinj
        _ = D * D := Finset.card_range _
        _ ≤ D * D + 1 := by omega
    · rw [← Finset.card_filter]
      set D := kasD Ecap; set W := kasWimm Ecap
      have hD : 0 < D := by dsimp only [D]; dsimp only [kasD_eq]; omega
      have hmap : ∀ a ∈ (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
          W ≤ src.val ∧ src.val < kasS8bOffCE Ecap ∧
          (src.val - W) / D / D / 2 < (dst.val - kasS8bOffNS Ecap) % Ecap ∧
          (src.val - W) / D % D = (dst.val - kasS8bOffNS Ecap) / Ecap),
          ((a.val - W) / D / D) * D + (a.val - W) % D ∈ Finset.range (D * D) := fun a ha => by
        have hlt : a.val - W < D * D * D := by
          have h1 := (Finset.mem_filter.mp ha).2.1
          have h2 := (Finset.mem_filter.mp ha).2.2.1
          change a.val < W + D * D * D at h2; omega
        have hd1 : (a.val - W) / D < D * D := Nat.div_lt_of_lt_mul (mul_comm (D * D) D ▸ hlt)
        have hd2 : (a.val - W) / D / D < D := Nat.div_lt_of_lt_mul (mul_comm D D ▸ hd1)
        have hm : (a.val - W) % D < D := Nat.mod_lt _ hD
        exact Finset.mem_range.mpr (by nlinarith only [hd2, hm])
      have hinj : Set.InjOn (fun a : Fin (kasWidth Ecap) =>
            ((a.val - W) / D / D) * D + (a.val - W) % D)
          (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
            W ≤ src.val ∧ src.val < kasS8bOffCE Ecap ∧
            (src.val - W) / D / D / 2 < (dst.val - kasS8bOffNS Ecap) % Ecap ∧
            (src.val - W) / D % D = (dst.val - kasS8bOffNS Ecap) / Ecap) := by
        intro a ha b hb heq
        have ha1 := (Finset.mem_filter.mp ha).2.1
        have hb1 := (Finset.mem_filter.mp hb).2.1
        have ha3 := (Finset.mem_filter.mp ha).2.2.2.2
        have hb3 := (Finset.mem_filter.mp hb).2.2.2.2
        have hm_a : (a.val - W) % D < D := Nat.mod_lt _ hD
        have hm_b : (b.val - W) % D < D := Nat.mod_lt _ hD
        have hdiv := congrArg (· / D) heq
        have hmod := congrArg (· % D) heq
        rw [mul_add_div_right hD hm_a, mul_add_div_right hD hm_b] at hdiv
        rw [mul_add_mod_right hm_a, mul_add_mod_right hm_b] at hmod
        have e1a := Nat.div_add_mod (a.val - W) D
        have e2a := Nat.div_add_mod ((a.val - W) / D) D
        have e1b := Nat.div_add_mod (b.val - W) D
        have e2b := Nat.div_add_mod ((b.val - W) / D) D
        have hq : (a.val - W) / D = (b.val - W) / D := by rw [← e2a, ← e2b, hdiv, ha3, hb3]
        have hsub : a.val - W = b.val - W := by rw [← e1a, ← e1b, hq, hmod]
        exact Fin.ext (by omega)
      calc (Finset.univ.filter _).card
          ≤ (Finset.range (D * D)).card := Finset.card_le_card_of_injOn _ hmap hinj
        _ = D * D := Finset.card_range _
        _ ≤ D * D + 1 := by omega
    · simp

/-- Kasteleyn stage `S8b` layered `TC^1` block. -/
@[expose] def kasS8bBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS8bWW Ecap d.val s.val)
    (fun _ => 1) (fun d => kasS8bNeg Ecap d.val) (kasD Ecap * kasD Ecap + 1) (kasS8b_fanIn Ecap)

theorem kasS8bBlock_eq (Ecap : ℕ) :
    kasS8bBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS8bWW Ecap d.val s.val)
        (fun _ => 1) (fun d => kasS8bNeg Ecap d.val) (kasD Ecap * kasD Ecap +
          1) (kasS8b_fanIn Ecap) := rfl

/-- Kasteleyn stage `S8c` wire-weight function. -/
@[expose] def kasS8cWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let W := kasWimm Ecap
    if dst < kasOffPE Ecap ∨ (W ≤ dst ∧ dst < kasS8bOffCE Ecap) then
      if src = dst then 1 else 0
    else if kasOffPE Ecap ≤ dst ∧ dst < kasCarryEnd Ecap then
      let rel := dst - kasOffPE Ecap
      (if src = kasS8bOffCE Ecap + rel then 1 else 0) +
      (if src = kasS8bOffNS Ecap + rel then 1 else 0)
    else 0

theorem kasS8cWW_eq (Ecap dst src : ℕ) :
    kasS8cWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let W := kasWimm Ecap
        if dst < kasOffPE Ecap ∨ (W ≤ dst ∧ dst < kasS8bOffCE Ecap) then
          if src = dst then 1 else 0
        else if kasOffPE Ecap ≤ dst ∧ dst < kasCarryEnd Ecap then
          let rel := dst - kasOffPE Ecap
          (if src = kasS8bOffCE Ecap + rel then 1 else 0) +
          (if src = kasS8bOffNS Ecap + rel then 1 else 0)
        else 0 := rfl

/-- Kasteleyn stage `S8c` gate-threshold function. -/
@[expose] def kasS8cTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else if kasOffPE Ecap ≤ dst ∧ dst < kasCarryEnd Ecap then 2 else 1

theorem kasS8cTh_eq (Ecap dst : ℕ) :
    kasS8cTh Ecap dst =
      if Ecap = 0 then 1
      else if kasOffPE Ecap ≤ dst ∧ dst < kasCarryEnd Ecap then 2 else 1 := rfl

theorem kasS8c_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS8cWW Ecap dst.val src.val) ≤ 2 := by
  unfold kasS8cWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · exact sum_two_ite_eq_le_two _ _
    · simp

/-- Kasteleyn stage `S8c` layered `TC^1` block. -/
@[expose] def kasS8cBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS8cWW Ecap d.val s.val)
    (fun d => kasS8cTh Ecap d.val) (fun _ => false) 2 (kasS8c_fanIn Ecap)

theorem kasS8cBlock_eq (Ecap : ℕ) :
    kasS8cBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS8cWW Ecap d.val s.val)
        (fun d => kasS8cTh Ecap d.val) (fun _ => false) 2 (kasS8c_fanIn Ecap) := rfl

/-- Kasteleyn stage `S8d` wire-weight function. -/
@[expose] def kasS8dWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasCarryEnd Ecap then
      if src = dst then 1 else 0
    else if W ≤ dst ∧ dst < W + D * D * D then
      let rel := dst - W; let f := rel / D % D; let d := rel / D / D
      (if src = kasOffPE Ecap + f * Ecap + d / 2 then 1 else 0) +
      (if src = dst then 1 else 0)
    else 0

theorem kasS8dWW_eq (Ecap dst src : ℕ) :
    kasS8dWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasCarryEnd Ecap then
          if src = dst then 1 else 0
        else if W ≤ dst ∧ dst < W + D * D * D then
          let rel := dst - W; let f := rel / D % D; let d := rel / D / D
          (if src = kasOffPE Ecap + f * Ecap + d / 2 then 1 else 0) +
          (if src = dst then 1 else 0)
        else 0 := rfl

/-- Kasteleyn stage `S8d` gate-threshold function. -/
@[expose] def kasS8dTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + D * D * D then 2 else 1

theorem kasS8dTh_eq (Ecap dst : ℕ) :
    kasS8dTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + D * D * D then 2 else 1 := rfl

theorem kasS8d_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS8dWW Ecap dst.val src.val) ≤ 2 := by
  unfold kasS8dWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · exact sum_two_ite_eq_le_two _ _
    · simp

/-- Kasteleyn stage `S8d` layered `TC^1` block. -/
@[expose] def kasS8dBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS8dWW Ecap d.val s.val)
    (fun d => kasS8dTh Ecap d.val) (fun _ => false) 2 (kasS8d_fanIn Ecap)

theorem kasS8dBlock_eq (Ecap : ℕ) :
    kasS8dBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS8dWW Ecap d.val s.val)
        (fun d => kasS8dTh Ecap d.val) (fun _ => false) 2 (kasS8d_fanIn Ecap) := rfl

/-- Kasteleyn stage `S8e` wire-weight function. -/
@[expose] def kasS8eWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasCarryEnd Ecap then
      if src = dst then 1 else 0
    else if W ≤ dst ∧ dst < W + 2 ^ kasL Ecap * D * D then
      let w := dst - W; let f := w % D; let g := w / D % D; let q := w / D / D
      if q < D ∧ g ≠ f then
        if W ≤ src ∧ src < W + D * D * D ∧ (src - W) % (D * D) = g * D + f then 1 else 0
      else 0
    else 0

theorem kasS8eWW_eq (Ecap dst src : ℕ) :
    kasS8eWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasCarryEnd Ecap then
          if src = dst then 1 else 0
        else if W ≤ dst ∧ dst < W + 2 ^ kasL Ecap * D * D then
          let w := dst - W; let f := w % D; let g := w / D % D; let q := w / D / D
          if q < D ∧ g ≠ f then
            if W ≤ src ∧ src < W + D * D * D ∧ (src - W) % (D * D) = g * D + f then 1 else 0
          else 0
        else 0 := rfl

/-- Kasteleyn stage `S8e` gate-threshold function. -/
@[expose] def kasS8eTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + 2 ^ kasL Ecap * D * D then
      let w := dst - W
      if w / D % D = w % D then 0 else 1
    else 1

theorem kasS8eTh_eq (Ecap dst : ℕ) :
    kasS8eTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + 2 ^ kasL Ecap * D * D then
          let w := dst - W
          if w / D % D = w % D then 0 else 1
        else 1 := rfl

theorem kasS8e_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS8eWW Ecap dst.val src.val) ≤ kasD Ecap + 1 := by
  unfold kasS8eWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · rw [← Finset.card_filter]
      exact (card_filter_mod_slice_le (kasWidth Ecap) (kasWimm Ecap) (kasD Ecap)
        ((dst.val - kasWimm Ecap) / kasD Ecap % kasD Ecap * kasD Ecap +
          (dst.val - kasWimm Ecap) % kasD Ecap) _ fun _ h => h).trans (by omega)
    · simp
    · simp

/-- Kasteleyn stage `S8e` layered `TC^1` block. -/
@[expose] def kasS8eBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS8eWW Ecap d.val s.val)
    (fun d => kasS8eTh Ecap d.val) (fun _ => false) (kasD Ecap + 1) (kasS8e_fanIn Ecap)

theorem kasS8eBlock_eq (Ecap : ℕ) :
    kasS8eBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS8eWW Ecap d.val s.val)
        (fun d => kasS8eTh Ecap d.val) (fun _ => false) (kasD Ecap + 1) (kasS8e_fanIn Ecap) := rfl

/-! #### Stage 11a..11e: subtree parity readout to output wires `0 .. Ecap - 1` -/

/-- Kasteleyn stage `S11a` wire-weight function. -/
@[expose] def kasS11aWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + Ecap * D * D then
      let rel := dst - W; let g := rel % D; let f := rel / D % D; let e := rel / D / D
      (if src = kasOffPE Ecap + f * Ecap + e then 1 else 0) +
      (if src = W + g * D + f then 1 else 0) +
      (if src = kasOffEven Ecap + g then 1 else 0)
    else 0

theorem kasS11aWW_eq (Ecap dst src : ℕ) :
    kasS11aWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + Ecap * D * D then
          let rel := dst - W; let g := rel % D; let f := rel / D % D; let e := rel / D / D
          (if src = kasOffPE Ecap + f * Ecap + e then 1 else 0) +
          (if src = W + g * D + f then 1 else 0) +
          (if src = kasOffEven Ecap + g then 1 else 0)
        else 0 := rfl

/-- Kasteleyn stage `S11a` gate-threshold function. -/
@[expose] def kasS11aTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + Ecap * D * D then 3 else 1

theorem kasS11aTh_eq (Ecap dst : ℕ) :
    kasS11aTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + Ecap * D * D then 3 else 1 := rfl

theorem kasS11a_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS11aWW Ecap dst.val src.val) ≤ 3 := by
  unfold kasS11aWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact sum_three_ite_eq_le_three _ _ _
    · simp

/-- Kasteleyn stage `S11a` layered `TC^1` block. -/
@[expose] def kasS11aBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS11aWW Ecap d.val s.val)
    (fun d => kasS11aTh Ecap d.val) (fun _ => false) 3 (kasS11a_fanIn Ecap)

theorem kasS11aBlock_eq (Ecap : ℕ) :
    kasS11aBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS11aWW Ecap d.val s.val)
        (fun d => kasS11aTh Ecap d.val) (fun _ => false) 3 (kasS11a_fanIn Ecap) := rfl

/-- Kasteleyn stage `S11b` wire-weight function. -/
@[expose] def kasS11bWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + Ecap * D then
      let e := (dst - W) / D; let g := (dst - W) % D
      if W ≤ src ∧ src < W + Ecap * D * D ∧
          (src - W) / D / D = e ∧ (src - W) % D = g then 1 else 0
    else 0

theorem kasS11bWW_eq (Ecap dst src : ℕ) :
    kasS11bWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + Ecap * D then
          let e := (dst - W) / D; let g := (dst - W) % D
          if W ≤ src ∧ src < W + Ecap * D * D ∧
              (src - W) / D / D = e ∧ (src - W) % D = g then 1 else 0
        else 0 := rfl

theorem kasS11b_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS11bWW Ecap dst.val src.val) ≤ kasD Ecap + 1 := by
  unfold kasS11bWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · rw [← Finset.card_filter]
      set D := kasD Ecap; set W := kasWimm Ecap
      have hD : 0 < D := by dsimp only [D]; dsimp only [kasD_eq]; omega
      have hmap : ∀ a ∈ (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
          W ≤ src.val ∧ src.val < W + Ecap * D * D ∧
          (src.val - W) / D / D = (dst.val - W) / D ∧
          (src.val - W) % D = (dst.val - W) % D),
          (a.val - W) / D % D ∈ Finset.range D := fun _ _ =>
        Finset.mem_range.mpr (Nat.mod_lt _ hD)
      have hinj : Set.InjOn (fun a : Fin (kasWidth Ecap) => (a.val - W) / D % D)
          (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
            W ≤ src.val ∧ src.val < W + Ecap * D * D ∧
            (src.val - W) / D / D = (dst.val - W) / D ∧
            (src.val - W) % D = (dst.val - W) % D) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha1 := (Finset.mem_filter.mp ha).2.1
        have hb1 := (Finset.mem_filter.mp hb).2.1
        have ha2 := (Finset.mem_filter.mp ha).2.2.2.1
        have hb2 := (Finset.mem_filter.mp hb).2.2.2.1
        have ha3 := (Finset.mem_filter.mp ha).2.2.2.2
        have hb3 := (Finset.mem_filter.mp hb).2.2.2.2
        have e1a := Nat.div_add_mod (a.val - W) D
        have e2a := Nat.div_add_mod ((a.val - W) / D) D
        have e1b := Nat.div_add_mod (b.val - W) D
        have e2b := Nat.div_add_mod ((b.val - W) / D) D
        have hq : (a.val - W) / D = (b.val - W) / D := by rw [← e2a, ← e2b, ha2, hb2, heq]
        have hsub : a.val - W = b.val - W := by rw [← e1a, ← e1b, hq, ha3, hb3]
        exact Fin.ext (by omega)
      calc (Finset.univ.filter _).card
          ≤ (Finset.range D).card := Finset.card_le_card_of_injOn _ hmap hinj
        _ = D := Finset.card_range _
        _ ≤ D + 1 := by omega
    · simp

/-- Kasteleyn stage `S11b` layered `TC^1` block. -/
@[expose] def kasS11bBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS11bWW Ecap d.val s.val)
    (fun _ => 1) (fun _ => false) (kasD Ecap + 1) (kasS11b_fanIn Ecap)

theorem kasS11bBlock_eq (Ecap : ℕ) :
    kasS11bBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS11bWW Ecap d.val s.val)
        (fun _ => 1) (fun _ => false) (kasD Ecap + 1) (kasS11b_fanIn Ecap) := rfl

/-- Kasteleyn stage `S11c` wire-weight function. -/
@[expose] def kasS11cWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + Ecap * (D + 1) * 2 then
      let e := (dst - W) / 2 / (D + 1)
      if W + e * D ≤ src ∧ src < W + e * D + D then 1 else 0
    else 0

theorem kasS11cWW_eq (Ecap dst src : ℕ) :
    kasS11cWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + Ecap * (D + 1) * 2 then
          let e := (dst - W) / 2 / (D + 1)
          if W + e * D ≤ src ∧ src < W + e * D + D then 1 else 0
        else 0 := rfl

/-- Kasteleyn stage `S11c` gate-threshold function. -/
@[expose] def kasS11cTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + Ecap * (D + 1) * 2 then
      let rel := dst - W; let side := rel % 2; let c := rel / 2 % (D + 1)
      if side = 0 then c else c + 1
    else 1

theorem kasS11cTh_eq (Ecap dst : ℕ) :
    kasS11cTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + Ecap * (D + 1) * 2 then
          let rel := dst - W; let side := rel % 2; let c := rel / 2 % (D + 1)
          if side = 0 then c else c + 1
        else 1 := rfl

/-- Kasteleyn stage `S11c` gate-negation flag. -/
@[expose] def kasS11cNeg (Ecap dst : ℕ) : Bool :=
  if Ecap = 0 then false
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + Ecap * (D + 1) * 2 then decide ((dst - W) % 2 = 1) else false

theorem kasS11cNeg_eq (Ecap dst : ℕ) :
    kasS11cNeg Ecap dst =
      if Ecap = 0 then false
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + Ecap * (D + 1) * 2 then decide ((dst - W) % 2 = 1) else false := rfl

theorem kasS11c_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS11cWW Ecap dst.val src.val) ≤ kasD Ecap + 1 := by
  unfold kasS11cWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · set D := kasD Ecap; set W := kasWimm Ecap
      set e := (dst.val - W) / 2 / (D + 1)
      have hrew : ∀ src : Fin (kasWidth Ecap),
          (if W + e * D ≤ src.val ∧ src.val < W + e * D + D then 1 else 0) =
            if W + e * D ≤ src.val ∧ src.val - (W + e * D) < D then 1 else 0 := fun src => by
        by_cases hc : W + e * D ≤ src.val ∧ src.val < W + e * D + D
        · have hc' : W + e * D ≤ src.val ∧ src.val - (W + e * D) < D := by omega
          simp [hc, hc']
        · have hc' : ¬ (W + e * D ≤ src.val ∧ src.val - (W + e * D) < D) := by omega
          simp [hc, hc']
      simp_rw [hrew]
      exact (sum_ite_sub_range_le (off := W + e * D) (fun r => r < D)
        (fun _ hr => hr)).trans (by omega)
    · simp

/-- Kasteleyn stage `S11c` layered `TC^1` block. -/
@[expose] def kasS11cBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS11cWW Ecap d.val s.val)
    (fun d => kasS11cTh Ecap d.val) (fun d => kasS11cNeg Ecap d.val)
    (kasD Ecap + 1) (kasS11c_fanIn Ecap)

theorem kasS11cBlock_eq (Ecap : ℕ) :
    kasS11cBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS11cWW Ecap d.val s.val)
        (fun d => kasS11cTh Ecap d.val) (fun d => kasS11cNeg Ecap d.val)
        (kasD Ecap + 1) (kasS11c_fanIn Ecap) := rfl

/-- Kasteleyn stage `S11d` wire-weight function. -/
@[expose] def kasS11dWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + Ecap * (D + 1) then
      let rel := dst - W; let c := rel % (D + 1)
      if c % 2 = 1 then
        (if src = W + rel * 2 then 1 else 0) + (if src = W + rel * 2 + 1 then 1 else 0)
      else 0
    else 0

theorem kasS11dWW_eq (Ecap dst src : ℕ) :
    kasS11dWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + Ecap * (D + 1) then
          let rel := dst - W; let c := rel % (D + 1)
          if c % 2 = 1 then
            (if src = W + rel * 2 then 1 else 0) + (if src = W + rel * 2 + 1 then 1 else 0)
          else 0
        else 0 := rfl

/-- Kasteleyn stage `S11d` gate-threshold function. -/
@[expose] def kasS11dTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + Ecap * (D + 1) then
      if (dst - W) % (D + 1) % 2 = 1 then 2 else 1
    else 1

theorem kasS11dTh_eq (Ecap dst : ℕ) :
    kasS11dTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + Ecap * (D + 1) then
          if (dst - W) % (D + 1) % 2 = 1 then 2 else 1
        else 1 := rfl

theorem kasS11d_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS11dWW Ecap dst.val src.val) ≤ 2 := by
  unfold kasS11dWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact sum_two_ite_eq_le_two _ _
    · simp
    · simp

/-- Kasteleyn stage `S11d` layered `TC^1` block. -/
@[expose] def kasS11dBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS11dWW Ecap d.val s.val)
    (fun d => kasS11dTh Ecap d.val) (fun _ => false) 2 (kasS11d_fanIn Ecap)

theorem kasS11dBlock_eq (Ecap : ℕ) :
    kasS11dBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS11dWW Ecap d.val s.val)
        (fun d => kasS11dTh Ecap d.val) (fun _ => false) 2 (kasS11d_fanIn Ecap) := rfl

/-- Kasteleyn stage `S11e` wire-weight function. -/
@[expose] def kasS11eWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < Ecap then
      if W + dst * (D + 1) ≤ src ∧ src < W + dst * (D + 1) + (D + 1) then 1 else 0
    else 0

theorem kasS11eWW_eq (Ecap dst src : ℕ) :
    kasS11eWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < Ecap then
          if W + dst * (D + 1) ≤ src ∧ src < W + dst * (D + 1) + (D + 1) then 1 else 0
        else 0 := rfl

theorem kasS11e_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS11eWW Ecap dst.val src.val) ≤ kasD Ecap + 1 := by
  unfold kasS11eWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs
    · set D := kasD Ecap; set W := kasWimm Ecap
      have hrew : ∀ src : Fin (kasWidth Ecap),
          (if W + dst.val * (D + 1) ≤ src.val ∧ src.val < W + dst.val * (D + 1) + (D + 1)
            then 1 else 0) =
            if W + dst.val * (D + 1) ≤ src.val ∧ src.val - (W + dst.val * (D + 1)) < D + 1
            then 1 else 0 := fun src => by
        by_cases hc : W + dst.val * (D + 1) ≤ src.val ∧
            src.val < W + dst.val * (D + 1) + (D + 1)
        · have hc' : W + dst.val * (D + 1) ≤ src.val ∧
              src.val - (W + dst.val * (D + 1)) < D + 1 := by omega
          rw [ite_eq_left hc, ite_eq_left hc']
        · have hc' : ¬ (W + dst.val * (D + 1) ≤ src.val ∧
              src.val - (W + dst.val * (D + 1)) < D + 1) := by omega
          rw [ite_eq_right hc, ite_eq_right hc']
      simp_rw [hrew]
      exact sum_ite_sub_range_le (off := W + dst.val * (D + 1)) (fun r => r < D + 1)
        (fun _ hr => hr)
    · simp

/-- Kasteleyn stage `S11e` layered `TC^1` block. -/
@[expose] def kasS11eBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS11eWW Ecap d.val s.val)
    (fun _ => 1) (fun _ => false) (kasD Ecap + 1) (kasS11e_fanIn Ecap)

theorem kasS11eBlock_eq (Ecap : ℕ) :
    kasS11eBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS11eWW Ecap d.val s.val)
        (fun _ => 1) (fun _ => false) (kasD Ecap + 1) (kasS11e_fanIn Ecap) := rfl

/-- Complete `O(log Ecap)`-depth threshold circuit block computing the deterministic BFS
dual-spanning-forest Kasteleyn orientation `kasteleynOriOfForest P (detBfsDualSpanningForest P)`
on output wires `0 .. Ecap - 1`. -/
@[expose] def kasteleynOriBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  ((((((((((((((((((((((((kasS1Block Ecap).seq (kasImmStage Ecap)).seq
    (kasS3aBlock Ecap)).seq (kasS3bBlock Ecap)).seq (kasS4aBlock Ecap)).seq
    (kasS4bBlock Ecap)).seq (kasS4cBlock Ecap)).seq (kasImmStage Ecap)).seq
    (kasS6aBlock Ecap)).seq (kasS6bBlock Ecap)).seq (kasS6cBlock Ecap)).seq
    (kasS6dBlock Ecap)).seq (kasS7aBlock Ecap)).seq (kasS7bBlock Ecap)).seq
    (kasS8aBlock Ecap)).seq (kasS8bBlock Ecap)).seq (kasS8cBlock Ecap)).seq
    (kasS8dBlock Ecap)).seq (kasS8eBlock Ecap)).seq (kasImmStage Ecap)).seq
    (kasS11aBlock Ecap)).seq (kasS11bBlock Ecap)).seq (kasS11cBlock Ecap)).seq
    (kasS11dBlock Ecap)).seq (kasS11eBlock Ecap)

theorem kasteleynOriBlock_eq (Ecap : ℕ) :
    kasteleynOriBlock Ecap =
      ((((((((((((((((((((((((kasS1Block Ecap).seq (kasImmStage Ecap)).seq
        (kasS3aBlock Ecap)).seq (kasS3bBlock Ecap)).seq (kasS4aBlock Ecap)).seq
        (kasS4bBlock Ecap)).seq (kasS4cBlock Ecap)).seq (kasImmStage Ecap)).seq
        (kasS6aBlock Ecap)).seq (kasS6bBlock Ecap)).seq (kasS6cBlock Ecap)).seq
        (kasS6dBlock Ecap)).seq (kasS7aBlock Ecap)).seq (kasS7bBlock Ecap)).seq
        (kasS8aBlock Ecap)).seq (kasS8bBlock Ecap)).seq (kasS8cBlock Ecap)).seq
        (kasS8dBlock Ecap)).seq (kasS8eBlock Ecap)).seq (kasImmStage Ecap)).seq
        (kasS11aBlock Ecap)).seq (kasS11bBlock Ecap)).seq (kasS11cBlock Ecap)).seq
        (kasS11dBlock Ecap)).seq (kasS11eBlock Ecap) := rfl

theorem kasteleynOriBlock_depth (Ecap : ℕ) :
    (kasteleynOriBlock Ecap).depth = 6 * kasL Ecap + 22 := by
  dsimp only [kasteleynOriBlock, kasImmStage_eq, kasS1Block_eq, kasS3aBlock_eq, kasS3bBlock_eq,
    kasS4aBlock_eq,
    kasS4bBlock_eq, kasS4cBlock_eq, kasS6aBlock, kasS6bBlock, kasS6cBlock, kasS6dBlock, kasS7aBlock,
    kasS7bBlock, kasS8aBlock, kasS8bBlock, kasS8cBlock, kasS8dBlock, kasS8eBlock, kasS11aBlock,
    kasS11bBlock, kasS11cBlock, kasS11dBlock, kasS11eBlock, LayeredBlock.seq_depth,
    LayeredBlock.shift_depth, LayeredBlock.parRep_depth, LayeredBlock.oneLayer_depth,
    LayeredBlock.routeLayer_depth]
  omega

end KasLayers

end Papers.arxiv_2512_09374
