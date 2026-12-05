module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Daly, Thomas Krauss, Julia Shapiro,
   "Quantum Approaches to the Quadratic Assignment Problem", arXiv:2505.00182,
   https://arxiv.org/abs/2505.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00182.Gadgets

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crossing, Restricted-OR, and Restricted-AND `4 × 4` King's Graph Gadgets

This module constructs and verifies the four multi-wire logic/crossing `4 × 4` king's graph
gadgets used in the QAP reduction of *Quantum Approaches to the Quadratic Assignment Problem*
(`arXiv:2505.00182`):

- `xingBiasTile` / `xingBiasCompiled`: `(1,1)`-biased crossing (`k = 10`, `wTilde = |w|`) with
  universal bias-difference bound `xingBias_deficit_and_bias` and `xingBias_localCorrect`.
- `xing11RestrTile` / `xing11RestrCompiled`: `(1,1)`-restricted crossing (`k = 10`, `wTilde = 0`)
  with `xing11Restr_deficit`, `xing11Restr_localCorrect`, and `xing11Restr_oneDefect_witness`.
- `or11Tile` / `or11Compiled`: `(1,1)`-restricted OR (`k = 6`, `wTilde = 0`).
- `and00Tile` / `and00Compiled`: `(0,0)`-restricted AND (`k = 6`, `wTilde = 0`).
-/

public section

namespace Papers.arxiv_2505_00182

/-! #### 8 & 9. Biased Crossing (`xingBias`) and `(1,1)`-Restricted Crossing (`xing11Restr`) -/

/-- Crossing tile (`x_1 = x_3` and `x_2 = x_4`) with `(1,1)`-bias `w`. -/
@[expose, simps]
def xingBiasTile (w : ℝ) : CircuitTile where
  wires := {.right, .top, .left, .bottom}
  validSet := {a | a .right = a .left ∧ a .top = a .bottom}
  valid_congr a b hab := by
    change (a .right = a .left ∧ a .top = a .bottom) ↔ (b .right = b .left ∧ b .top = b .bottom)
    rw [hab .right (by simp), hab .left (by simp), hab .top (by simp), hab .bottom (by simp)]
  weight a := if a .right && a .top then w else 0
  weight_congr a b hab := by rw [hab .right (by simp), hab .top (by simp)]

/-- `(1,1)`-restricted crossing tile (`x_1 = x_3`, `x_2 = x_4`, and `¬(x_1 ∧ x_2)`). -/
@[expose, simps]
def xing11RestrTile : CircuitTile where
  wires := {.right, .top, .left, .bottom}
  validSet := {a | a .right = a .left ∧ a .top = a .bottom ∧ ¬ (a .right = true ∧ a .top = true)}
  valid_congr a b hab := by
    change (a .right = a .left ∧ a .top = a .bottom ∧ ¬ (a .right = true ∧ a .top = true)) ↔
      (b .right = b .left ∧ b .top = b .bottom ∧ ¬ (b .right = true ∧ b .top = true))
    rw [hab .right (by simp), hab .left (by simp), hab .top (by simp), hab .bottom (by simp)]
  weight _ := 0
  weight_congr _ _ _ := rfl

/-- Connecting vertex coordinate per edge in crossing gadgets. -/
@[expose]
def xingConCoord : Edge → Fin 4 × Fin 4
  | .right => pt 3 2
  | .top => pt 1 3
  | .left => pt 0 1
  | .bottom => pt 2 0

/-- Integer `δ`-weight coefficient per vertex in crossing gadgets (`4` interior, `2` boundary). -/
@[expose]
def xingDwt (u : Fin 4 × Fin 4) : ℕ :=
  if u = pt 1 1 ∨ u = pt 1 2 ∨ u = pt 2 1 ∨ u = pt 2 2 then 4 else 2

/-- Real bias-weight term per vertex in `xingBiasCompiled w`. -/
@[expose]
noncomputable def xingBiasBwt (w : ℝ) (u : Fin 4 × Fin 4) : ℝ :=
  if 0 ≤ w then
    if u = pt 1 2 then w else 0
  else
    if u = pt 3 2 ∨ u = pt 2 0 then w / 2
    else if u = pt 1 1 ∨ u = pt 2 2 then -w / 2
    else 0

/-- Compiled `4 × 4` king's graph gadget for `xingBiasTile w` (`k = 10`, `wTilde = |w|`). -/
@[expose]
noncomputable def xingBiasCompiled (w : ℝ) : CompiledTile (xingBiasTile w) where
  verts := {pt 3 2, pt 1 3, pt 0 1, pt 2 0, pt 1 1, pt 1 2, pt 2 1, pt 2 2}
  conVertex e _ := xingConCoord e
  conVertex_mem e _ := by cases e <;> simp [xingConCoord]
  conVertex_onEdge e _ := by
    cases e <;> simp [xingConCoord, onEdge_right_iff, onEdge_top_iff, onEdge_left_iff,
      onEdge_bottom_iff]
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨.right, by simp [xingBiasTile], rfl⟩
    · exact Or.inr ⟨.top, by simp [xingBiasTile], rfl⟩
    · exact Or.inr ⟨.left, by simp [xingBiasTile], rfl⟩
    · exact Or.inr ⟨.bottom, by simp [xingBiasTile], rfl⟩
    · exact Or.inl (by simp [isInterior_iff])
    · exact Or.inl (by simp [isInterior_iff])
    · exact Or.inl (by simp [isInterior_iff])
    · exact Or.inl (by simp [isInterior_iff])
  weight δ u := (xingDwt u : ℝ) * δ + xingBiasBwt w u

private def xingVertsList : List (Fin 4 × Fin 4) :=
  [pt 3 2, pt 1 3, pt 0 1, pt 2 0, pt 1 1, pt 1 2, pt 2 1, pt 2 2]

private def xingConList : List (Fin 4 × Fin 4) :=
  [pt 3 2, pt 1 3, pt 0 1, pt 2 0]

theorem xingBias_deficit_and_bias (w δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ (xingBiasCompiled w).verts) (hSind : IsLocalIndep S) :
    let d := localDeltaWeight xingDwt (xingBiasCompiled w) S
    let x := localWireAssign (xingBiasCompiled w) S
    let b := ∑ u ∈ S, xingBiasBwt w u
    d ≤ 10 ∧
    (if x .right ≠ x .left then 1 else 0) + (if x .top ≠ x .bottom then 1 else 0) ≤ 10 - d ∧
    localCircuitWeight (xingBiasCompiled w) δ S = (d : ℝ) * δ + b ∧
    b ≤ |w| ∧
    (∀ b1 b2 : Bool,
      b - (if b1 && b2 then w else 0) ≤
        ((if b1 ≠ x .right ∨ b1 ≠ x .left then (1 : ℝ) else 0) +
          (if b2 ≠ x .top ∨ b2 ≠ x .bottom then (1 : ℝ) else 0)) * |w|) := by
  have hcw := localCircuitWeight_eq_delta_add_bias (xingBiasCompiled w) xingDwt (xingBiasBwt w)
    δ (fun _ _ ↦ rfl) hS
  have hcon : xingConList.toFinset = localConVerts (xingBiasCompiled w) := by
    ext u
    simp only [xingConList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_localConVerts_iff, xingBiasTile, xingBiasCompiled]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨.right, by simp, rfl⟩
      · exact ⟨.top, by simp, rfl⟩
      · exact ⟨.left, by simp, rfl⟩
      · exact ⟨.bottom, by simp, rfl⟩
    · rintro ⟨e, _, rfl⟩
      cases e <;> simp [xingConCoord]
  have hcheck :
      allIndepCheck (fun l ↦
        let d := listDeltaWeight xingDwt xingConList l
        let x1 := Edge.right.wireVal (l.contains (pt 3 2))
        let x2 := Edge.top.wireVal (l.contains (pt 1 3))
        let x3 := Edge.left.wireVal (l.contains (pt 0 1))
        let x4 := Edge.bottom.wireVal (l.contains (pt 2 0))
        decide (d ≤ 10 ∧
          (if x1 ≠ x3 then 1 else 0) + (if x2 ≠ x4 then 1 else 0) ≤ 10 - d))
      xingVertsList [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _ xingVertsList hcheck
    (by decide) (by simpa [xingVertsList, xingBiasCompiled] using hS) hSind
  simp only [decide_eq_true_eq] at hok
  rw [listDeltaWeight_eq_localDeltaWeight (xingBiasCompiled w) xingDwt xingConList res
    (by decide) hcon hnodup hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres] at hok
  have hx1 : localWireAssign (xingBiasCompiled w) S .right =
      Edge.right.wireVal (decide (pt 3 2 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [xingBiasTile])]; rfl
  have hx2 : localWireAssign (xingBiasCompiled w) S .top =
      Edge.top.wireVal (decide (pt 1 3 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [xingBiasTile])]; rfl
  have hx3 : localWireAssign (xingBiasCompiled w) S .left =
      Edge.left.wireVal (decide (pt 0 1 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [xingBiasTile])]; rfl
  have hx4 : localWireAssign (xingBiasCompiled w) S .bottom =
      Edge.bottom.wireVal (decide (pt 2 0 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [xingBiasTile])]; rfl
  -- Explicit formula for `∑ u ∈ S, xingBiasBwt w u`
  have hsum_nonneg : 0 ≤ w →
      ∑ u ∈ S, xingBiasBwt w u = if pt 1 2 ∈ S then w else 0 := by
    intro hw
    have hsub : S ⊆ (xingBiasCompiled w).verts := hS
    rw [← Finset.sum_filter_add_sum_filter_not S (fun u ↦ u = pt 1 2)]
    have h2 : ∑ u ∈ S.filter (fun u ↦ ¬ u = pt 1 2), xingBiasBwt w u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        simp [xingBiasBwt, hw, (Finset.mem_filter.mp hu).2]
    rw [h2, add_zero]
    by_cases h12 : pt 1 2 ∈ S
    · have hfeq : S.filter (fun u ↦ u = pt 1 2) = {pt 1 2} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.right, fun h ↦ ⟨h ▸ h12, h⟩⟩
      rw [hfeq, Finset.sum_singleton]; simp [xingBiasBwt, hw, h12]
    · have hfeq : S.filter (fun u ↦ u = pt 1 2) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hu rfl; exact h12 hu
      rw [hfeq, Finset.sum_empty]; simp [h12]
  have hsum_neg : w < 0 →
      ∑ u ∈ S, xingBiasBwt w u =
        ((if pt 3 2 ∈ S then (1 : ℝ) else 0) + (if pt 2 0 ∈ S then 1 else 0)) * (w / 2) +
        ((if pt 1 1 ∈ S then (1 : ℝ) else 0) + (if pt 2 2 ∈ S then 1 else 0)) * (-w / 2) := by
    intro hw
    have hnot : ¬ (0 ≤ w) := not_le.mpr hw
    have hsub_all : S ⊆ {pt 3 2, pt 1 3, pt 0 1, pt 2 0, pt 1 1, pt 1 2, pt 2 1, pt 2 2} := hS
    conv_lhs => rw [← Finset.inter_eq_right.mpr hsub_all]
    have hsum_ite :
        ∑ u ∈ {pt 3 2, pt 1 3, pt 0 1, pt 2 0, pt 1 1, pt 1 2, pt 2 1, pt 2 2} ∩ S,
            xingBiasBwt w u =
          ∑ u ∈ ({pt 3 2, pt 1 3, pt 0 1, pt 2 0, pt 1 1, pt 1 2, pt 2 1, pt 2 2} :
            Finset (Fin 4 × Fin 4)), if u ∈ S then xingBiasBwt w u else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    rw [hsum_ite]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      xingBiasBwt, hnot, ↓reduceIte, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
      or_self, or_false, or_true, not_false_eq_true, ite_self, zero_add]
    simp only [add_mul, ite_mul, one_mul, zero_mul]
    ring
  have hSind' := isLocalIndep_iff.mp hSind
  have hnot_12_c2 : pt 1 2 ∈ S → pt 1 3 ∉ S := fun h1 h2 ↦ by
    have := hSind' (pt 1 2) h1 (pt 1 3) h2; simp [localKingAdj_eq_decide] at this
  have hnot_12_c3 : pt 1 2 ∈ S → pt 0 1 ∉ S := fun h1 h2 ↦ by
    have := hSind' (pt 1 2) h1 (pt 0 1) h2; simp [localKingAdj_eq_decide] at this
  have hnot_11_22 : ¬ (pt 1 1 ∈ S ∧ pt 2 2 ∈ S) := fun ⟨h1, h2⟩ ↦ by
    have := hSind' (pt 1 1) h1 (pt 2 2) h2; simp [localKingAdj_eq_decide] at this
  have hnot_11_c4 : pt 1 1 ∈ S → pt 2 0 ∉ S := fun h1 h2 ↦ by
    have := hSind' (pt 1 1) h1 (pt 2 0) h2; simp [localKingAdj_eq_decide] at this
  have hnot_11_c3 : pt 1 1 ∈ S → pt 0 1 ∉ S := fun h1 h2 ↦ by
    have := hSind' (pt 1 1) h1 (pt 0 1) h2; simp [localKingAdj_eq_decide] at this
  have hnot_22_c1 : pt 2 2 ∈ S → pt 3 2 ∉ S := fun h1 h2 ↦ by
    have := hSind' (pt 2 2) h1 (pt 3 2) h2; simp [localKingAdj_eq_decide] at this
  have hnot_22_c2 : pt 2 2 ∈ S → pt 1 3 ∉ S := fun h1 h2 ↦ by
    have := hSind' (pt 2 2) h1 (pt 1 3) h2; simp [localKingAdj_eq_decide] at this
  have hble : ∑ u ∈ S, xingBiasBwt w u ≤ |w| := by
    by_cases hw : 0 ≤ w
    · rw [hsum_nonneg hw, abs_of_nonneg hw]
      split_ifs <;> linarith
    · push Not at hw
      rw [hsum_neg hw, abs_of_neg hw]
      by_cases h11 : pt 1 1 ∈ S <;> by_cases h22 : pt 2 2 ∈ S
      · exact absurd ⟨h11, h22⟩ hnot_11_22
      · by_cases hc1 : pt 3 2 ∈ S <;> by_cases hc4 : pt 2 0 ∈ S <;> simp [h11, h22, hc1, hc4] <;>
          linarith
      · by_cases hc1 : pt 3 2 ∈ S <;> by_cases hc4 : pt 2 0 ∈ S <;> simp [h11, h22, hc1, hc4] <;>
          linarith
      · by_cases hc1 : pt 3 2 ∈ S <;> by_cases hc4 : pt 2 0 ∈ S <;> simp [h11, h22, hc1, hc4] <;>
          linarith
  have hdiff : ∀ b1 b2 : Bool,
      (∑ u ∈ S, xingBiasBwt w u) - (if b1 && b2 then w else 0) ≤
        ((if b1 ≠ localWireAssign (xingBiasCompiled w) S .right ∨
            b1 ≠ localWireAssign (xingBiasCompiled w) S .left then (1 : ℝ) else 0) +
          (if b2 ≠ localWireAssign (xingBiasCompiled w) S .top ∨
            b2 ≠ localWireAssign (xingBiasCompiled w) S .bottom then (1 : ℝ) else 0)) * |w| := by
    intro b1 b2
    rw [hx1, hx2, hx3, hx4]
    by_cases hw : 0 ≤ w
    · rw [hsum_nonneg hw, abs_of_nonneg hw]
      by_cases h12 : pt 1 2 ∈ S
      · have hc2 : pt 1 3 ∉ S := hnot_12_c2 h12
        have hc3 : pt 0 1 ∉ S := hnot_12_c3 h12
        by_cases hc1 : pt 3 2 ∈ S <;> by_cases hc4 : pt 2 0 ∈ S <;>
          cases b1 <;> cases b2 <;>
          simp [h12, hc1, hc2, hc3, hc4] <;> linarith
      · by_cases hc1 : pt 3 2 ∈ S <;> by_cases hc2 : pt 1 3 ∈ S <;>
          by_cases hc3 : pt 0 1 ∈ S <;> by_cases hc4 : pt 2 0 ∈ S <;>
          cases b1 <;> cases b2 <;>
          simp [h12, hc1, hc2, hc3, hc4] <;> linarith
    · push Not at hw
      rw [hsum_neg hw, abs_of_neg hw]
      by_cases h11 : pt 1 1 ∈ S
      · have h22 : pt 2 2 ∉ S := fun h ↦ hnot_11_22 ⟨h11, h⟩
        have hc3 : pt 0 1 ∉ S := hnot_11_c3 h11
        have hc4 : pt 2 0 ∉ S := hnot_11_c4 h11
        by_cases hc1 : pt 3 2 ∈ S <;> by_cases hc2 : pt 1 3 ∈ S <;>
          cases b1 <;> cases b2 <;>
          simp [hc1, hc2, hc3, hc4, h11, h22] <;> linarith
      · by_cases h22 : pt 2 2 ∈ S
        · have hc1 : pt 3 2 ∉ S := hnot_22_c1 h22
          have hc2 : pt 1 3 ∉ S := hnot_22_c2 h22
          by_cases hc3 : pt 0 1 ∈ S <;> by_cases hc4 : pt 2 0 ∈ S <;>
            cases b1 <;> cases b2 <;>
            simp [hc1, hc2, hc3, hc4, h11, h22] <;> linarith
        · by_cases hc1 : pt 3 2 ∈ S <;> by_cases hc2 : pt 1 3 ∈ S <;>
            by_cases hc3 : pt 0 1 ∈ S <;> by_cases hc4 : pt 2 0 ∈ S <;>
            cases b1 <;> cases b2 <;>
            simp [hc1, hc2, hc3, hc4, h11, h22] <;> linarith
  exact ⟨hok.1, by simpa [hx1, hx2, hx3, hx4] using hok.2, hcw, hble, hdiff⟩

theorem xingBias_localCorrect (w : ℝ) :
    IsLocalCorrectCompilation (xingBiasCompiled w) 10 |w| := by
  rw [isLocalCorrectCompilation_iff]
  refine ⟨abs_nonneg w, fun a _ ↦ ?_, fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · dsimp only [xingBiasTile]; split_ifs <;> simp
  · have hcon : localConVerts (xingBiasCompiled w) = {pt 3 2, pt 1 3, pt 0 1, pt 2 0} := by
      ext u
      simp only [mem_localConVerts_iff, xingBiasTile, xingBiasCompiled, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨e, _, h⟩ ↦ by cases e <;> simp [xingConCoord, ← h],
        fun h ↦ by
          rcases h with rfl | rfl | rfl | rfl
          · exact ⟨.right, by simp, rfl⟩
          · exact ⟨.top, by simp, rfl⟩
          · exact ⟨.left, by simp, rfl⟩
          · exact ⟨.bottom, by simp, rfl⟩⟩
    obtain ⟨h13, h24⟩ := ha
    -- Explicit independent sets realizing the 4 valid states `(a .right, a .top)`:
    -- `(false, false) ↦ {(1,3), (0,1), (2,1)}`
    -- `(false, true)  ↦ {(0,1), (2,0), (2,2)}`
    -- `(true,  false) ↦ {(3,2), (1,3), (1,1)}`
    -- `(true,  true)  ↦ {(3,2), (2,0), (1,2)}`
    cases h1 : a .right <;> cases h2 : a .top
    · have h3 : a .left = false := h13.symm.trans h1
      have h4 : a .bottom = false := h24.symm.trans h2
      let S0 : Finset (Fin 4 × Fin 4) := {pt 1 3, pt 0 1, pt 2 1}
      have hS0sub : S0 ⊆ (xingBiasCompiled w).verts := by
        dsimp only [S0, xingBiasCompiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 1 3, pt 0 1, pt 2 1] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · cases e <;> rw [localWireAssign_of_mem _ _ he] <;>
          simp [S0, xingBiasCompiled, xingConCoord, h1, h2, h3, h4]
      · rw [(xingBias_deficit_and_bias w δ hS0sub hS0ind).2.2.1]
        have hdw : localDeltaWeight xingDwt (xingBiasCompiled w) S0 = 10 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        have hb0 : ∑ u ∈ S0, xingBiasBwt w u = 0 := by
          simp only [S0, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
            or_self, not_false_eq_true, xingBiasBwt, ↓reduceIte]
          split_ifs <;> ring
        rw [hdw]; simp [hb0, xingBiasTile, h1, h2]
    · have h3 : a .left = false := h13.symm.trans h1
      have h4 : a .bottom = true := h24.symm.trans h2
      let S0 : Finset (Fin 4 × Fin 4) := {pt 0 1, pt 2 0, pt 2 2}
      have hS0sub : S0 ⊆ (xingBiasCompiled w).verts := by
        dsimp only [S0, xingBiasCompiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 0 1, pt 2 0, pt 2 2] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · cases e <;> rw [localWireAssign_of_mem _ _ he] <;>
          simp [S0, xingBiasCompiled, xingConCoord, h1, h2, h3, h4]
      · rw [(xingBias_deficit_and_bias w δ hS0sub hS0ind).2.2.1]
        have hdw : localDeltaWeight xingDwt (xingBiasCompiled w) S0 = 10 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        have hb0 : ∑ u ∈ S0, xingBiasBwt w u = 0 := by
          simp only [S0, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
            or_self, not_false_eq_true, xingBiasBwt, or_true, ↓reduceIte]
          split_ifs <;> ring
        rw [hdw]; simp [hb0, xingBiasTile, h1, h2]
    · have h3 : a .left = true := h13.symm.trans h1
      have h4 : a .bottom = false := h24.symm.trans h2
      let S0 : Finset (Fin 4 × Fin 4) := {pt 3 2, pt 1 3, pt 1 1}
      have hS0sub : S0 ⊆ (xingBiasCompiled w).verts := by
        dsimp only [S0, xingBiasCompiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 3 2, pt 1 3, pt 1 1] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · cases e <;> rw [localWireAssign_of_mem _ _ he] <;>
          simp [S0, xingBiasCompiled, xingConCoord, h1, h2, h3, h4]
      · rw [(xingBias_deficit_and_bias w δ hS0sub hS0ind).2.2.1]
        have hdw : localDeltaWeight xingDwt (xingBiasCompiled w) S0 = 10 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        have hb0 : ∑ u ∈ S0, xingBiasBwt w u = 0 := by
          simp only [S0, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
            or_self, not_false_eq_true, xingBiasBwt, or_false, ↓reduceIte]
          split_ifs <;> ring
        rw [hdw]; simp [hb0, xingBiasTile, h1, h2]
    · have h3 : a .left = true := h13.symm.trans h1
      have h4 : a .bottom = true := h24.symm.trans h2
      let S0 : Finset (Fin 4 × Fin 4) := {pt 3 2, pt 2 0, pt 1 2}
      have hS0sub : S0 ⊆ (xingBiasCompiled w).verts := by
        dsimp only [S0, xingBiasCompiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 3 2, pt 2 0, pt 1 2] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · cases e <;> rw [localWireAssign_of_mem _ _ he] <;>
          simp [S0, xingBiasCompiled, xingConCoord, h1, h2, h3, h4]
      · rw [(xingBias_deficit_and_bias w δ hS0sub hS0ind).2.2.1]
        have hdw : localDeltaWeight xingDwt (xingBiasCompiled w) S0 = 10 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        have hb0 : ∑ u ∈ S0, xingBiasBwt w u = w := by
          simp only [S0, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, false_and,
            or_self, not_false_eq_true, xingBiasBwt, or_false, or_true, ↓reduceIte]
          split_ifs <;> ring
        rw [hdw]; simp [hb0, xingBiasTile, h1, h2]
  · obtain ⟨hd, hdef, hcw, hble, hdiff⟩ := xingBias_deficit_and_bias w δ hS hSind
    refine ⟨fun hv ↦ ?_, fun hnot ↦ ?_⟩
    · have h0 := hdiff (localWireAssign (xingBiasCompiled w) S .right)
        (localWireAssign (xingBiasCompiled w) S .top)
      simp only [hv.1, hv.2, ne_eq, not_true_eq_false, or_self, ↓reduceIte, add_zero,
        zero_mul] at h0
      have hdR : (localDeltaWeight xingDwt (xingBiasCompiled w) S : ℝ) ≤ 10 := by exact_mod_cast hd
      have hwt : (xingBiasTile w).weight (localWireAssign (xingBiasCompiled w) S) =
          if (localWireAssign (xingBiasCompiled w) S .left &&
            localWireAssign (xingBiasCompiled w) S .bottom) = true then w else 0 := by
        change (if (localWireAssign (xingBiasCompiled w) S .right &&
            localWireAssign (xingBiasCompiled w) S .top) = true then w else 0) = _
        rw [hv.1, hv.2]
      rw [hcw, hwt]; push_cast; nlinarith
    · have hne : localWireAssign (xingBiasCompiled w) S .right ≠
          localWireAssign (xingBiasCompiled w) S .left ∨
          localWireAssign (xingBiasCompiled w) S .top ≠
          localWireAssign (xingBiasCompiled w) S .bottom := by
        by_contra hall
        push Not at hall
        exact hnot hall
      have hge1 : 1 ≤ 10 - localDeltaWeight xingDwt (xingBiasCompiled w) S := by
        rcases hne with h | h <;> simp [h] at hdef <;> omega
      have hd9 : (localDeltaWeight xingDwt (xingBiasCompiled w) S : ℝ) ≤ 9 := by
        exact_mod_cast (show localDeltaWeight xingDwt (xingBiasCompiled w) S ≤ 9 by omega)
      rw [hcw]; push_cast; nlinarith

/-- Compiled `4 × 4` king's graph gadget for `xing11RestrTile` (`k = 10`, `wTilde = 0`), obtained
from `xingBiasCompiled` by deleting the interior vertex `(1, 2)`. -/
@[expose]
def xing11RestrCompiled : CompiledTile xing11RestrTile where
  verts := {pt 3 2, pt 1 3, pt 0 1, pt 2 0, pt 1 1, pt 2 1, pt 2 2}
  conVertex e _ := xingConCoord e
  conVertex_mem e _ := by cases e <;> simp [xingConCoord]
  conVertex_onEdge e _ := by
    cases e <;> simp [xingConCoord, onEdge_right_iff, onEdge_top_iff, onEdge_left_iff,
      onEdge_bottom_iff]
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨.right, by simp [xing11RestrTile], rfl⟩
    · exact Or.inr ⟨.top, by simp [xing11RestrTile], rfl⟩
    · exact Or.inr ⟨.left, by simp [xing11RestrTile], rfl⟩
    · exact Or.inr ⟨.bottom, by simp [xing11RestrTile], rfl⟩
    · exact Or.inl (by simp [isInterior_iff])
    · exact Or.inl (by simp [isInterior_iff])
    · exact Or.inl (by simp [isInterior_iff])
  weight δ u := (xingDwt u : ℝ) * δ

private def xing11VertsList : List (Fin 4 × Fin 4) :=
  [pt 3 2, pt 1 3, pt 0 1, pt 2 0, pt 1 1, pt 2 1, pt 2 2]

theorem xing11Restr_deficit (δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ xing11RestrCompiled.verts) (hSind : IsLocalIndep S) :
    let d := localDeltaWeight xingDwt xing11RestrCompiled S
    let x := localWireAssign xing11RestrCompiled S
    d ≤ 10 ∧
    (if x .right ≠ x .left then 1 else 0) + (if x .top ≠ x .bottom then 1 else 0) +
      (if x .right && x .top && x .left && x .bottom then 1 else 0) ≤ 10 - d ∧
    localCircuitWeight xing11RestrCompiled δ S = (d : ℝ) * δ := by
  have hcw := localCircuitWeight_eq_delta_add_bias xing11RestrCompiled xingDwt (fun _ ↦ 0) δ
    (fun _ _ ↦ by simp [xing11RestrCompiled]) hS
  have hcon : xingConList.toFinset = localConVerts xing11RestrCompiled := by
    ext u
    simp only [xingConList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_localConVerts_iff, xing11RestrTile, xing11RestrCompiled]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨.right, by simp, rfl⟩
      · exact ⟨.top, by simp, rfl⟩
      · exact ⟨.left, by simp, rfl⟩
      · exact ⟨.bottom, by simp, rfl⟩
    · rintro ⟨e, _, rfl⟩
      cases e <;> simp [xingConCoord]
  have hcheck :
      allIndepCheck (fun l ↦
        let d := listDeltaWeight xingDwt xingConList l
        let x1 := Edge.right.wireVal (l.contains (pt 3 2))
        let x2 := Edge.top.wireVal (l.contains (pt 1 3))
        let x3 := Edge.left.wireVal (l.contains (pt 0 1))
        let x4 := Edge.bottom.wireVal (l.contains (pt 2 0))
        decide (d ≤ 10 ∧
          (if x1 ≠ x3 then 1 else 0) + (if x2 ≠ x4 then 1 else 0) +
            (if x1 && x2 && x3 && x4 then 1 else 0) ≤ 10 - d))
      xing11VertsList [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _ xing11VertsList hcheck
    (by decide) (by simpa [xing11VertsList, xing11RestrCompiled] using hS) hSind
  simp only [decide_eq_true_eq] at hok
  rw [listDeltaWeight_eq_localDeltaWeight xing11RestrCompiled xingDwt xingConList res
    (by decide) hcon hnodup hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres] at hok
  have hx1 : localWireAssign xing11RestrCompiled S .right =
      Edge.right.wireVal (decide (pt 3 2 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [xing11RestrTile])]; rfl
  have hx2 : localWireAssign xing11RestrCompiled S .top =
      Edge.top.wireVal (decide (pt 1 3 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [xing11RestrTile])]; rfl
  have hx3 : localWireAssign xing11RestrCompiled S .left =
      Edge.left.wireVal (decide (pt 0 1 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [xing11RestrTile])]; rfl
  have hx4 : localWireAssign xing11RestrCompiled S .bottom =
      Edge.bottom.wireVal (decide (pt 2 0 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [xing11RestrTile])]; rfl
  exact ⟨hok.1, by simpa [hx1, hx2, hx3, hx4] using hok.2, by simpa using hcw⟩

theorem xing11Restr_localCorrect : IsLocalCorrectCompilation xing11RestrCompiled 10 0 := by
  rw [isLocalCorrectCompilation_iff]
  refine ⟨le_refl 0, fun _ _ ↦ by simp [xing11RestrTile],
    fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · have hcon : localConVerts xing11RestrCompiled = {pt 3 2, pt 1 3, pt 0 1, pt 2 0} := by
      ext u
      simp only [mem_localConVerts_iff, xing11RestrTile, xing11RestrCompiled, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨e, _, h⟩ ↦ by cases e <;> simp [xingConCoord, ← h],
        fun h ↦ by
          rcases h with rfl | rfl | rfl | rfl
          · exact ⟨.right, by simp, rfl⟩
          · exact ⟨.top, by simp, rfl⟩
          · exact ⟨.left, by simp, rfl⟩
          · exact ⟨.bottom, by simp, rfl⟩⟩
    obtain ⟨h13, h24, hnot11⟩ := ha
    cases h1 : a .right <;> cases h2 : a .top
    · have h3 : a .left = false := h13.symm.trans h1
      have h4 : a .bottom = false := h24.symm.trans h2
      let S0 : Finset (Fin 4 × Fin 4) := {pt 1 3, pt 0 1, pt 2 1}
      have hS0sub : S0 ⊆ xing11RestrCompiled.verts := by
        dsimp only [S0, xing11RestrCompiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 1 3, pt 0 1, pt 2 1] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · cases e <;> rw [localWireAssign_of_mem _ _ he] <;>
          simp [S0, xing11RestrCompiled, xingConCoord, h1, h2, h3, h4]
      · rw [(xing11Restr_deficit δ hS0sub hS0ind).2.2]
        have hdw : localDeltaWeight xingDwt xing11RestrCompiled S0 = 10 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        rw [hdw]; simp [xing11RestrTile]
    · have h3 : a .left = false := h13.symm.trans h1
      have h4 : a .bottom = true := h24.symm.trans h2
      let S0 : Finset (Fin 4 × Fin 4) := {pt 0 1, pt 2 0, pt 2 2}
      have hS0sub : S0 ⊆ xing11RestrCompiled.verts := by
        dsimp only [S0, xing11RestrCompiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 0 1, pt 2 0, pt 2 2] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · cases e <;> rw [localWireAssign_of_mem _ _ he] <;>
          simp [S0, xing11RestrCompiled, xingConCoord, h1, h2, h3, h4]
      · rw [(xing11Restr_deficit δ hS0sub hS0ind).2.2]
        have hdw : localDeltaWeight xingDwt xing11RestrCompiled S0 = 10 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        rw [hdw]; simp [xing11RestrTile]
    · have h3 : a .left = true := h13.symm.trans h1
      have h4 : a .bottom = false := h24.symm.trans h2
      let S0 : Finset (Fin 4 × Fin 4) := {pt 3 2, pt 1 3, pt 1 1}
      have hS0sub : S0 ⊆ xing11RestrCompiled.verts := by
        dsimp only [S0, xing11RestrCompiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 3 2, pt 1 3, pt 1 1] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · cases e <;> rw [localWireAssign_of_mem _ _ he] <;>
          simp [S0, xing11RestrCompiled, xingConCoord, h1, h2, h3, h4]
      · rw [(xing11Restr_deficit δ hS0sub hS0ind).2.2]
        have hdw : localDeltaWeight xingDwt xing11RestrCompiled S0 = 10 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        rw [hdw]; simp [xing11RestrTile]
    · exact absurd ⟨h1, h2⟩ hnot11
  · obtain ⟨hd, hdef, hcw⟩ := xing11Restr_deficit δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
    · have hdR : (localDeltaWeight xingDwt xing11RestrCompiled S : ℝ) ≤ 10 := by exact_mod_cast hd
      rw [hcw]; simp only [xing11RestrTile, Int.cast_ofNat,
        add_zero]; exact mul_le_mul_of_nonneg_right hdR hδ.le
    · have hge1 : 1 ≤ 10 - localDeltaWeight xingDwt xing11RestrCompiled S := by
        by_cases h13 : localWireAssign xing11RestrCompiled S .right =
            localWireAssign xing11RestrCompiled S .left
        · by_cases h24 : localWireAssign xing11RestrCompiled S .top =
              localWireAssign xing11RestrCompiled S .bottom
          · have h11 : localWireAssign xing11RestrCompiled S .right = true ∧
                localWireAssign xing11RestrCompiled S .top = true := by
              by_contra h
              exact hnot ⟨h13, h24, h⟩
            have h3t : localWireAssign xing11RestrCompiled S .left = true := h13.symm.trans h11.1
            have h4t : localWireAssign xing11RestrCompiled S .bottom = true := h24.symm.trans h11.2
            simp [h11.1, h11.2, h3t, h4t] at hdef
            omega
          · simp [h24] at hdef; omega
        · simp [h13] at hdef; omega
      have hd9 : (localDeltaWeight xingDwt xing11RestrCompiled S : ℝ) ≤ 9 := by
        exact_mod_cast (show localDeltaWeight xingDwt xing11RestrCompiled S ≤ 9 by omega)
      rw [hcw]; push_cast; nlinarith

/-- Explicit 1-defect independent set `{(2, 0), (2, 2)}` on `xing11RestrCompiled` realizing the
broken state `(x_1 = 0, x_2 = 1, x_3 = 1, x_4 = 1)` with circuit weight `9 * δ` (used in the
disproof of Theorem 4.1's literal bound `δ > M`). -/
theorem xing11Restr_oneDefect_witness (δ : ℝ) :
    let S0 : Finset (Fin 4 × Fin 4) := {pt 2 0, pt 2 2}
    S0 ⊆ xing11RestrCompiled.verts ∧
    IsLocalIndep S0 ∧
    localWireAssign xing11RestrCompiled S0 .right = false ∧
    localWireAssign xing11RestrCompiled S0 .top = true ∧
    localWireAssign xing11RestrCompiled S0 .left = true ∧
    localWireAssign xing11RestrCompiled S0 .bottom = true ∧
    localCircuitWeight xing11RestrCompiled δ S0 = 9 * δ := by
  dsimp only
  have hsub : ({pt 2 0, pt 2 2} : Finset (Fin 4 × Fin 4)) ⊆ xing11RestrCompiled.verts := by
    dsimp only [xing11RestrCompiled]; decide
  have hind : IsLocalIndep ({pt 2 0, pt 2 2} : Finset (Fin 4 × Fin 4)) :=
    isLocalIndep_of_list_eq [pt 2 0, pt 2 2] (by simp) (by decide)
  have hcon : localConVerts xing11RestrCompiled = {pt 3 2, pt 1 3, pt 0 1, pt 2 0} := by
    ext u
    simp only [mem_localConVerts_iff, xing11RestrTile, xing11RestrCompiled, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨e, _, h⟩ ↦ by cases e <;> simp [xingConCoord, ← h],
      fun h ↦ by
        rcases h with rfl | rfl | rfl | rfl
        · exact ⟨.right, by simp, rfl⟩
        · exact ⟨.top, by simp, rfl⟩
        · exact ⟨.left, by simp, rfl⟩
        · exact ⟨.bottom, by simp, rfl⟩⟩
  refine ⟨hsub, hind, ?_, ?_, ?_, ?_, ?_⟩
  · rw [localWireAssign_of_mem _ _ (by simp [xing11RestrTile])]
    simp [xing11RestrCompiled, xingConCoord]
  · rw [localWireAssign_of_mem _ _ (by simp [xing11RestrTile])]
    simp [xing11RestrCompiled, xingConCoord]
  · rw [localWireAssign_of_mem _ _ (by simp [xing11RestrTile])]
    simp [xing11RestrCompiled, xingConCoord]
  · rw [localWireAssign_of_mem _ _ (by simp [xing11RestrTile])]
    simp [xing11RestrCompiled, xingConCoord]
  · rw [(xing11Restr_deficit δ hsub hind).2.2]
    have hdw : localDeltaWeight xingDwt xing11RestrCompiled {pt 2 0, pt 2 2} = 9 := by
      rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; decide
    rw [hdw]; simp

/-! #### 10. `(1,1)`-Restricted OR Tile (`in: right, top; out: bottom`) -/

/-- `(1,1)`-restricted OR tile with inputs on `right` and `top` and output on `bottom`. -/
@[expose, simps]
def or11Tile : CircuitTile where
  wires := {.right, .top, .bottom}
  validSet := {a | ¬ (a .right = true ∧ a .top = true) ∧ a .bottom = (a .right || a .top)}
  valid_congr a b hab := by
    change (¬ (a .right = true ∧ a .top = true) ∧ a .bottom = (a .right || a .top)) ↔
      (¬ (b .right = true ∧ b .top = true) ∧ b .bottom = (b .right || b .top))
    rw [hab .right (by simp), hab .top (by simp), hab .bottom (by simp)]
  weight _ := 0
  weight_congr _ _ _ := rfl

/-- Connecting vertex coordinate per edge in `or11Compiled`. -/
@[expose]
def or11ConCoord : Edge → Fin 4 × Fin 4
  | .right => pt 3 1
  | .top => pt 1 3
  | _ => pt 1 0

/-- Compiled `4 × 4` king's graph gadget for `or11Tile` (`k = 6`, `wTilde = 0`). -/
@[expose]
def or11Compiled : CompiledTile or11Tile where
  verts := {pt 3 1, pt 1 3, pt 1 0, pt 2 1, pt 2 2}
  conVertex e _ := or11ConCoord e
  conVertex_mem e he := by
    simp only [or11Tile, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [or11ConCoord]
  conVertex_onEdge e he := by
    simp only [or11Tile, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      simp [or11ConCoord, onEdge_right_iff, onEdge_top_iff, onEdge_bottom_iff]
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨.right, by simp [or11Tile], rfl⟩
    · exact Or.inr ⟨.top, by simp [or11Tile], rfl⟩
    · exact Or.inr ⟨.bottom, by simp [or11Tile], rfl⟩
    · exact Or.inl (by simp [isInterior_iff])
    · exact Or.inl (by simp [isInterior_iff])
  weight δ _ := 2 * δ

theorem or11_deficit (δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ or11Compiled.verts) (hSind : IsLocalIndep S) :
    let d := localDeltaWeight uniformTwoDwt or11Compiled S
    let x := localWireAssign or11Compiled S
    d ≤ 6 ∧
    (((boolToNat (x .right) : ℤ) + (boolToNat (x .top) : ℤ) - (boolToNat (x .bottom) : ℤ)).natAbs
      ≤ 6 - d) ∧
    localCircuitWeight or11Compiled δ S = (d : ℝ) * δ := by
  have hcw := localCircuitWeight_eq_delta_add_bias or11Compiled uniformTwoDwt (fun _ ↦ 0) δ
    (fun _ _ ↦ by simp [or11Compiled]) hS
  have hcon : ([pt 3 1, pt 1 3, pt 1 0] : List (Fin 4 × Fin 4)).toFinset =
      localConVerts or11Compiled := by
    ext u
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_localConVerts_iff, or11Tile, or11Compiled]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨.right, by simp, rfl⟩
      · exact ⟨.top, by simp, rfl⟩
      · exact ⟨.bottom, by simp, rfl⟩
    · rintro ⟨e, he, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [or11ConCoord]
  have hcheck :
      allIndepCheck (fun l ↦
        let d := listDeltaWeight uniformTwoDwt [pt 3 1, pt 1 3, pt 1 0] l
        let x1 := Edge.right.wireVal (l.contains (pt 3 1))
        let x2 := Edge.top.wireVal (l.contains (pt 1 3))
        let x4 := Edge.bottom.wireVal (l.contains (pt 1 0))
        let n1 : ℤ := if x1 then 1 else 0
        let n2 : ℤ := if x2 then 1 else 0
        let n4 : ℤ := if x4 then 1 else 0
        decide (d ≤ 6 ∧ (n1 + n2 - n4).natAbs ≤ 6 - d))
      [pt 3 1, pt 1 3, pt 1 0, pt 2 1, pt 2 2] [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _
    [pt 3 1, pt 1 3, pt 1 0, pt 2 1, pt 2 2] hcheck (by decide)
    (by simpa [or11Compiled] using hS) hSind
  simp only [decide_eq_true_eq] at hok
  rw [listDeltaWeight_eq_localDeltaWeight or11Compiled uniformTwoDwt [pt 3 1, pt 1 3, pt 1 0] res
    (by decide) hcon hnodup hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres,
    list_contains_eq_decide_mem hres] at hok
  have hx1 : localWireAssign or11Compiled S .right = Edge.right.wireVal (decide (pt 3 1 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [or11Tile])]; rfl
  have hx2 : localWireAssign or11Compiled S .top = Edge.top.wireVal (decide (pt 1 3 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [or11Tile])]; rfl
  have hx4 : localWireAssign or11Compiled S .bottom =
      Edge.bottom.wireVal (decide (pt 1 0 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [or11Tile])]; rfl
  have hcast : ∀ b : Bool, (boolToNat b : ℤ) = if b then 1 else 0 := by intro b; cases b <;> simp
  exact ⟨hok.1, by simpa [hx1, hx2, hx4, hcast] using hok.2, by simpa using hcw⟩

theorem or11_localCorrect : IsLocalCorrectCompilation or11Compiled 6 0 := by
  rw [isLocalCorrectCompilation_iff]
  refine ⟨le_refl 0, fun _ _ ↦ by simp [or11Tile], fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · have hcon : localConVerts or11Compiled = {pt 3 1, pt 1 3, pt 1 0} := by
      ext u; simp only [mem_localConVerts_iff, or11Tile, or11Compiled, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨e, he, h⟩ ↦ by rcases he with rfl | rfl | rfl <;> simp [or11ConCoord, ← h],
        fun h ↦ by
          rcases h with rfl | rfl | rfl
          · exact ⟨.right, by simp, rfl⟩
          · exact ⟨.top, by simp, rfl⟩
          · exact ⟨.bottom, by simp, rfl⟩⟩
    obtain ⟨hnot11, hout⟩ := ha
    cases h1 : a .right <;> cases h2 : a .top
    · have h4 : a .bottom = false := by simpa [h1, h2] using hout
      let S0 : Finset (Fin 4 × Fin 4) := {pt 1 3, pt 2 1}
      have hS0sub : S0 ⊆ or11Compiled.verts := by dsimp only [S0, or11Compiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 1 3, pt 2 1] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · simp only [or11Tile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rw [localWireAssign_of_mem _ _ (by simp [or11Tile])] <;>
          simp [S0, or11Compiled, or11ConCoord, h1, h2, h4]
      · rw [(or11_deficit δ hS0sub hS0ind).2.2]
        have hdw : localDeltaWeight uniformTwoDwt or11Compiled S0 = 6 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        rw [hdw]; simp [or11Tile]
    · have h4 : a .bottom = true := by simpa [h1, h2] using hout
      let S0 : Finset (Fin 4 × Fin 4) := {pt 1 0, pt 2 2}
      have hS0sub : S0 ⊆ or11Compiled.verts := by dsimp only [S0, or11Compiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 1 0, pt 2 2] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · simp only [or11Tile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rw [localWireAssign_of_mem _ _ (by simp [or11Tile])] <;>
          simp [S0, or11Compiled, or11ConCoord, h1, h2, h4]
      · rw [(or11_deficit δ hS0sub hS0ind).2.2]
        have hdw : localDeltaWeight uniformTwoDwt or11Compiled S0 = 6 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        rw [hdw]; simp [or11Tile]
    · have h4 : a .bottom = true := by simpa [h1, h2] using hout
      let S0 : Finset (Fin 4 × Fin 4) := {pt 3 1, pt 1 3, pt 1 0}
      have hS0sub : S0 ⊆ or11Compiled.verts := by dsimp only [S0, or11Compiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 3 1, pt 1 3, pt 1 0] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · simp only [or11Tile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rw [localWireAssign_of_mem _ _ (by simp [or11Tile])] <;>
          simp [S0, or11Compiled, or11ConCoord, h1, h2, h4]
      · rw [(or11_deficit δ hS0sub hS0ind).2.2]
        have hdw : localDeltaWeight uniformTwoDwt or11Compiled S0 = 6 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        rw [hdw]; simp [or11Tile]
    · exact absurd ⟨h1, h2⟩ hnot11
  · obtain ⟨hd, hdef, hcw⟩ := or11_deficit δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
    · have hdR : (localDeltaWeight uniformTwoDwt or11Compiled S : ℝ) ≤ 6 := by exact_mod_cast hd
      rw [hcw]; simp only [or11Tile, Int.cast_ofNat,
        add_zero]; exact mul_le_mul_of_nonneg_right hdR hδ.le
    · have hge1 : 1 ≤ 6 - localDeltaWeight uniformTwoDwt or11Compiled S := by
        cases h1 : localWireAssign or11Compiled S .right <;>
          cases h2 : localWireAssign or11Compiled S .top <;>
          cases h4 : localWireAssign or11Compiled S .bottom
        · exact absurd ⟨by simp [h1], by simp [h1, h2, h4]⟩ hnot
        · simp [h1, h2, h4] at hdef; omega
        · simp [h1, h2, h4] at hdef; omega
        · exact absurd ⟨by simp [h1], by simp [h1, h2, h4]⟩ hnot
        · simp [h1, h2, h4] at hdef; omega
        · exact absurd ⟨by simp [h2], by simp [h1, h2, h4]⟩ hnot
        · simp [h1, h2, h4] at hdef; omega
        · simp [h1, h2, h4] at hdef; omega
      have hd5 : (localDeltaWeight uniformTwoDwt or11Compiled S : ℝ) ≤ 5 := by
        exact_mod_cast (show localDeltaWeight uniformTwoDwt or11Compiled S ≤ 5 by omega)
      rw [hcw]; push_cast; nlinarith

/-! #### 11. `(0,0)`-Restricted AND Tile (`in: top, left; out: right`) -/

/-- `(0,0)`-restricted AND tile with inputs on `top` and `left` and output on `right`. -/
@[expose, simps]
def and00Tile : CircuitTile where
  wires := {.right, .top, .left}
  validSet := {a | (a .top = true ∨ a .left = true) ∧ a .right = (a .top && a .left)}
  valid_congr a b hab := by
    change ((a .top = true ∨ a .left = true) ∧ a .right = (a .top && a .left)) ↔
      ((b .top = true ∨ b .left = true) ∧ b .right = (b .top && b .left))
    rw [hab .right (by simp), hab .top (by simp), hab .left (by simp)]
  weight _ := 0
  weight_congr _ _ _ := rfl

/-- Connecting vertex coordinate per edge in `and00Compiled`. -/
@[expose]
def and00ConCoord : Edge → Fin 4 × Fin 4
  | .right => pt 3 1
  | .top => pt 1 3
  | _ => pt 0 2

/-- Compiled `4 × 4` king's graph gadget for `and00Tile` (`k = 6`, `wTilde = 0`). -/
@[expose]
def and00Compiled : CompiledTile and00Tile where
  verts := {pt 3 1, pt 1 3, pt 0 2, pt 1 2, pt 2 1}
  conVertex e _ := and00ConCoord e
  conVertex_mem e he := by
    simp only [and00Tile, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [and00ConCoord]
  conVertex_onEdge e he := by
    simp only [and00Tile, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      simp [and00ConCoord, onEdge_right_iff, onEdge_top_iff, onEdge_left_iff]
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨.right, by simp [and00Tile], rfl⟩
    · exact Or.inr ⟨.top, by simp [and00Tile], rfl⟩
    · exact Or.inr ⟨.left, by simp [and00Tile], rfl⟩
    · exact Or.inl (by simp [isInterior_iff])
    · exact Or.inl (by simp [isInterior_iff])
  weight δ _ := 2 * δ

theorem and00_deficit (δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ and00Compiled.verts) (hSind : IsLocalIndep S) :
    let d := localDeltaWeight uniformTwoDwt and00Compiled S
    let x := localWireAssign and00Compiled S
    d ≤ 6 ∧
    (x .top = true ∨ x .left = true) ∧
    (1 - boolToNat (x .top)) + (1 - boolToNat (x .left)) ≤ (1 - boolToNat (x .right)) + (6 - d) ∧
    (¬ and00Tile.valid x → d ≤ 5) ∧
    localCircuitWeight and00Compiled δ S = (d : ℝ) * δ := by
  have hcw := localCircuitWeight_eq_delta_add_bias and00Compiled uniformTwoDwt (fun _ ↦ 0) δ
    (fun _ _ ↦ by simp [and00Compiled]) hS
  have hcon : ([pt 3 1, pt 1 3, pt 0 2] : List (Fin 4 × Fin 4)).toFinset =
      localConVerts and00Compiled := by
    ext u
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_localConVerts_iff, and00Tile, and00Compiled]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨.right, by simp, rfl⟩
      · exact ⟨.top, by simp, rfl⟩
      · exact ⟨.left, by simp, rfl⟩
    · rintro ⟨e, he, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [and00ConCoord]
  have hcheck :
      allIndepCheck (fun l ↦
        let d := listDeltaWeight uniformTwoDwt [pt 3 1, pt 1 3, pt 0 2] l
        let x1 := Edge.right.wireVal (l.contains (pt 3 1))
        let x2 := Edge.top.wireVal (l.contains (pt 1 3))
        let x3 := Edge.left.wireVal (l.contains (pt 0 2))
        let z1 : ℕ := if x1 then 0 else 1
        let z2 : ℕ := if x2 then 0 else 1
        let z3 : ℕ := if x3 then 0 else 1
        decide (d ≤ 6 ∧ (x2 = true ∨ x3 = true) ∧ z2 + z3 ≤ z1 + (6 - d) ∧
          (¬ ((x2 = true ∨ x3 = true) ∧ x1 = (x2 && x3)) → d ≤ 5)))
      [pt 3 1, pt 1 3, pt 0 2, pt 1 2, pt 2 1] [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _
    [pt 3 1, pt 1 3, pt 0 2, pt 1 2, pt 2 1] hcheck (by decide)
    (by simpa [and00Compiled] using hS) hSind
  simp only [decide_eq_true_eq] at hok
  rw [listDeltaWeight_eq_localDeltaWeight and00Compiled uniformTwoDwt [pt 3 1, pt 1 3, pt 0 2] res
    (by decide) hcon hnodup hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres,
    list_contains_eq_decide_mem hres] at hok
  have hx1 : localWireAssign and00Compiled S .right = Edge.right.wireVal (decide (pt 3 1 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [and00Tile])]; rfl
  have hx2 : localWireAssign and00Compiled S .top = Edge.top.wireVal (decide (pt 1 3 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [and00Tile])]; rfl
  have hx3 : localWireAssign and00Compiled S .left = Edge.left.wireVal (decide (pt 0 2 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [and00Tile])]; rfl
  have hzero : ∀ b : Bool, 1 - boolToNat b = if b then 0 else 1 := by intro b; cases b <;> simp
  rw [← hx1, ← hx2, ← hx3] at hok
  refine ⟨hok.1, hok.2.1, by simpa [hzero] using hok.2.2.1, hok.2.2.2, by simpa using hcw⟩

theorem and00_localCorrect : IsLocalCorrectCompilation and00Compiled 6 0 := by
  rw [isLocalCorrectCompilation_iff]
  refine ⟨le_refl 0, fun _ _ ↦ by simp [and00Tile], fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · have hcon : localConVerts and00Compiled = {pt 3 1, pt 1 3, pt 0 2} := by
      ext u; simp only [mem_localConVerts_iff, and00Tile, and00Compiled, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨e, he, h⟩ ↦ by rcases he with rfl | rfl | rfl <;> simp [and00ConCoord, ← h],
        fun h ↦ by
          rcases h with rfl | rfl | rfl
          · exact ⟨.right, by simp, rfl⟩
          · exact ⟨.top, by simp, rfl⟩
          · exact ⟨.left, by simp, rfl⟩⟩
    obtain ⟨hor, hout⟩ := ha
    cases h2 : a .top <;> cases h3 : a .left
    · simp [h2, h3] at hor
    · have h1 : a .right = false := by simpa [h2, h3] using hout
      let S0 : Finset (Fin 4 × Fin 4) := {pt 1 3, pt 2 1}
      have hS0sub : S0 ⊆ and00Compiled.verts := by dsimp only [S0, and00Compiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 1 3, pt 2 1] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · simp only [and00Tile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rw [localWireAssign_of_mem _ _ (by simp [and00Tile])] <;>
          simp [S0, and00Compiled, and00ConCoord, h1, h2, h3]
      · rw [(and00_deficit δ hS0sub hS0ind).2.2.2.2]
        have hdw : localDeltaWeight uniformTwoDwt and00Compiled S0 = 6 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        rw [hdw]; simp [and00Tile]
    · have h1 : a .right = false := by simpa [h2, h3] using hout
      let S0 : Finset (Fin 4 × Fin 4) := {pt 0 2, pt 2 1}
      have hS0sub : S0 ⊆ and00Compiled.verts := by dsimp only [S0, and00Compiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 0 2, pt 2 1] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · simp only [and00Tile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rw [localWireAssign_of_mem _ _ (by simp [and00Tile])] <;>
          simp [S0, and00Compiled, and00ConCoord, h1, h2, h3]
      · rw [(and00_deficit δ hS0sub hS0ind).2.2.2.2]
        have hdw : localDeltaWeight uniformTwoDwt and00Compiled S0 = 6 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        rw [hdw]; simp [and00Tile]
    · have h1 : a .right = true := by simpa [h2, h3] using hout
      let S0 : Finset (Fin 4 × Fin 4) := {pt 3 1, pt 1 2}
      have hS0sub : S0 ⊆ and00Compiled.verts := by dsimp only [S0, and00Compiled]; decide
      have hS0ind : IsLocalIndep S0 :=
        isLocalIndep_of_list_eq [pt 3 1, pt 1 2] (by simp [S0]) (by decide)
      refine ⟨S0, hS0sub, hS0ind, fun e he ↦ ?_, ?_⟩
      · simp only [and00Tile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rw [localWireAssign_of_mem _ _ (by simp [and00Tile])] <;>
          simp [S0, and00Compiled, and00ConCoord, h1, h2, h3]
      · rw [(and00_deficit δ hS0sub hS0ind).2.2.2.2]
        have hdw : localDeltaWeight uniformTwoDwt and00Compiled S0 = 6 := by
          rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
        rw [hdw]; simp [and00Tile]
  · obtain ⟨hd, _, _, hinv, hcw⟩ := and00_deficit δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
    · have hdR : (localDeltaWeight uniformTwoDwt and00Compiled S : ℝ) ≤ 6 := by exact_mod_cast hd
      rw [hcw]; simp only [and00Tile, Int.cast_ofNat,
        add_zero]; exact mul_le_mul_of_nonneg_right hdR hδ.le
    · have hd5 : (localDeltaWeight uniformTwoDwt and00Compiled S : ℝ) ≤ 5 :=
        by exact_mod_cast hinv hnot
      rw [hcw]; push_cast; nlinarith


end Papers.arxiv_2505_00182

end
