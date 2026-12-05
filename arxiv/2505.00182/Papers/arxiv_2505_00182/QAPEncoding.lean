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

public import Papers.arxiv_2505_00182.QAPGridProps

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CBOP Encoding and Theorem 3.5 Correspondence for the QAP Circuit (Section 4.3)

This module proves that the closed 2D Carcassonne weighted circuit `qapCircuit hm I` faithfully
encodes `reducedQAPCBOP I` (with offset `0`) and `canonicalQAPCBOP I` (with offset
`-reducedQAPConstant I`), and derives the Theorem 3.5 MWIS-to-QAP correspondence on
`(qapCompiled hm I).graph` (`main.tex:727-779`).

## Main definitions

- `qapGraphAssignment`: maps a vertex subset `S` of `(qapCompiled hm I).graph` to its full
  `(m + 1) × (m + 1)` binary QAP assignment.

## Main results

- `qapExtract_valid`: every valid assignment of `qapCircuit hm I` extracts to a valid reduced QAP
  assignment.
- `qapCircuit_assignmentWeight_of_valid`: on every valid assignment `a`,
  `(qapCircuit hm I).assignmentWeight a = reducedQAPWeight I (qapExtract hm I a)`.
- `qapCircuit_encodes_reducedQAP` and `qapCircuit_encodes_canonicalQAP`: exact CBOP encodings.
- `qap_mwis_correspondence_of_thm35`: Theorem 3.5 MWIS-to-optimal-QAP correspondence for
  `δ > 2 * ∑_p wTilde_p`.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Wire Propagation on Valid Assignments -/

private theorem valid_step_down {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    {c r : ℤ} (hp : (c, r) ∈ (qapCircuit hm I).cells)
    (he : Edge.top ∈ ((qapCircuit hm I).tile (c, r)).wires)
    (hp1 : (c, r + 1) ∈ (qapCircuit hm I).cells)
    (he1 : Edge.bottom ∈ ((qapCircuit hm I).tile (c, r + 1)).wires) :
    a ⟨((c, r), .top), hp, he⟩ = a ⟨((c, r + 1), .bottom), hp1, he1⟩ := by
  have hnb : Edge.neighbor (c, r) .top = (c, r + 1) := by simp
  have h := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).2 (c, r) hp .top he
    (by simpa [hnb] using hp1)
  convert h using 2
  exact Subtype.ext (by simp [hnb])

private theorem valid_step_left {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    {c r : ℤ} (hp : (c, r) ∈ (qapCircuit hm I).cells)
    (he : Edge.right ∈ ((qapCircuit hm I).tile (c, r)).wires)
    (hp1 : (c + 1, r) ∈ (qapCircuit hm I).cells)
    (he1 : Edge.left ∈ ((qapCircuit hm I).tile (c + 1, r)).wires) :
    a ⟨((c, r), .right), hp, he⟩ = a ⟨((c + 1, r), .left), hp1, he1⟩ := by
  have hnb : Edge.neighbor (c, r) .right = (c + 1, r) := by simp
  have h := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).2 (c, r) hp .right he
    (by simpa [hnb] using hp1)
  convert h using 2
  exact Subtype.ext (by simp [hnb])

private theorem valid_vert_prop {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    (x i : Fin m) :
    ∀ k : ℕ, ∀ (r : ℤ), r = qapTopRow m - (k : ℤ) → qapRow m x i < r →
      ∀ (hp : (qapCol m x i, r) ∈ (qapCircuit hm I).cells)
        (he : Edge.bottom ∈ ((qapCircuit hm I).tile (qapCol m x i, r)).wires),
        a ⟨((qapCol m x i, r), .bottom), hp, he⟩ = qapExtract hm I a (x, i) := by
  intro k
  induction k with
  | zero =>
    intro r hr _ hp he
    have hr' : r = qapTopRow m := by omega
    subst hr'
    rfl
  | succ k ih =>
    intro r hr hgt hp he
    have hr1_lt : r < qapTopRow m := by omega
    have hseg := qapCell_vert_segment hm I x i hgt hr1_lt
    have hv := hseg.2.2.2 _ (((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1 _ hp)
    rw [WeightedCircuit.tileEval_of_mem _ _ hp hseg.2.1,
      WeightedCircuit.tileEval_of_mem _ _ hp hseg.2.2.1] at hv
    have hr_succ : r + 1 = qapTopRow m - (k : ℤ) := by omega
    have hgt_succ : qapRow m x i < r + 1 := by omega
    have hp1 : (qapCol m x i, r + 1) ∈ (qapCircuit hm I).cells := by
      by_cases hk0 : k = 0
      · have : r + 1 = qapTopRow m := by omega
        rw [this, qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_varBias]; rfl
      · exact (qapCell_vert_segment hm I x i hgt_succ (by omega)).1
    have he1 : Edge.bottom ∈ ((qapCircuit hm I).tile (qapCol m x i, r + 1)).wires := by
      by_cases hk0 : k = 0
      · have : r + 1 = qapTopRow m := by omega
        rw [this, qapCircuit_tile_of_some hm I (qapClassify_varBias hm x i)]; simp
      · exact (qapCell_vert_segment hm I x i hgt_succ (by omega)).2.2.1
    calc
      a ⟨((qapCol m x i, r), .bottom), hp, he⟩
        = a ⟨((qapCol m x i, r), .top), hp, hseg.2.1⟩ := hv.symm
      _ = a ⟨((qapCol m x i, r + 1), .bottom), hp1, he1⟩ :=
          valid_step_down hm I ha hp hseg.2.1 hp1 he1
      _ = qapExtract hm I a (x, i) := ih (r + 1) hr_succ hgt_succ hp1 he1

theorem qapExtract_vert_top {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    (x i : Fin m) {r : ℤ} (hr1 : qapRow m x i ≤ r) (hr2 : r < qapTopRow m)
    (hp : (qapCol m x i, r) ∈ (qapCircuit hm I).cells)
    (he : Edge.top ∈ ((qapCircuit hm I).tile (qapCol m x i, r)).wires) :
    a ⟨((qapCol m x i, r), .top), hp, he⟩ = qapExtract hm I a (x, i) := by
  have hp1 : (qapCol m x i, r + 1) ∈ (qapCircuit hm I).cells := by
    by_cases htop : r + 1 = qapTopRow m
    · rw [htop, qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_varBias]; rfl
    · exact (qapCell_vert_segment hm I x i (by omega) (by omega)).1
  have he1 : Edge.bottom ∈ ((qapCircuit hm I).tile (qapCol m x i, r + 1)).wires := by
    by_cases htop : r + 1 = qapTopRow m
    · rw [htop, qapCircuit_tile_of_some hm I (qapClassify_varBias hm x i)]; simp
    · exact (qapCell_vert_segment hm I x i (by omega) (by omega)).2.2.1
  rw [valid_step_down hm I ha hp he hp1 he1]
  exact valid_vert_prop hm I ha x i (qapTopRow m - (r + 1)).toNat (r + 1) (by omega)
    (by omega) hp1 he1

private theorem valid_horiz_prop {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    (x i : Fin m) :
    ∀ k : ℕ, ∀ (c : ℤ), c = qapCol m x i - (k : ℤ) → (m : ℤ) + 1 ≤ c →
      ∀ (hp : (c, qapRow m x i) ∈ (qapCircuit hm I).cells)
        (he : Edge.left ∈ ((qapCircuit hm I).tile (c, qapRow m x i)).wires),
        a ⟨((c, qapRow m x i), .left), hp, he⟩ = qapExtract hm I a (x, i) := by
  intro k
  induction k with
  | zero =>
    intro c hc _ hp he
    have hc' : c = qapCol m x i := by omega
    subst hc'
    have htop : Edge.top ∈ ((qapCircuit hm I).tile (qapCol m x i, qapRow m x i)).wires := by
      rw [qapCircuit_tile_of_some hm I (qapClassify_turnCorner hm x i)]; simp
    have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1 (qapCol m x i, qapRow m x i) hp
    rw [qapCircuit_tile_of_some hm I (qapClassify_turnCorner hm x i)] at hv
    have hteq : (qapCircuit hm I).tileEval a (qapCol m x i, qapRow m x i) hp .top =
        (qapCircuit hm I).tileEval a (qapCol m x i, qapRow m x i) hp .left := hv
    rw [WeightedCircuit.tileEval_of_mem _ _ hp htop,
      WeightedCircuit.tileEval_of_mem _ _ hp he] at hteq
    have hrb := qapRow_bounds x i
    rw [← hteq]
    exact qapExtract_vert_top hm I ha x i (le_refl _) (by rw [qapTopRow_eq]; omega) hp htop
  | succ k ih =>
    intro c hc hge hp he
    have hlt : c < qapCol m x i := by omega
    have hseg := qapCell_horiz_segment hm I x i hge hlt
    have hv := hseg.2.2.2 _ (((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1 _ hp)
    rw [WeightedCircuit.tileEval_of_mem _ _ hp hseg.2.1,
      WeightedCircuit.tileEval_of_mem _ _ hp hseg.2.2.1] at hv
    have hp1 : (c + 1, qapRow m x i) ∈ (qapCircuit hm I).cells := by
      by_cases hk0 : k = 0
      · have : c + 1 = qapCol m x i := by omega
        rw [this, qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_turnCorner]; rfl
      · exact (qapCell_horiz_segment hm I x i (by omega) (by omega)).1
    have he1 : Edge.left ∈ ((qapCircuit hm I).tile (c + 1, qapRow m x i)).wires := by
      by_cases hk0 : k = 0
      · have : c + 1 = qapCol m x i := by omega
        rw [this, qapCircuit_tile_of_some hm I (qapClassify_turnCorner hm x i)]; simp
      · exact (qapCell_horiz_segment hm I x i (by omega) (by omega)).2.2.1
    calc
      a ⟨((c, qapRow m x i), .left), hp, he⟩
        = a ⟨((c, qapRow m x i), .right), hp, hseg.2.1⟩ := hv.symm
      _ = a ⟨((c + 1, qapRow m x i), .left), hp1, he1⟩ :=
          valid_step_left hm I ha hp hseg.2.1 hp1 he1
      _ = qapExtract hm I a (x, i) := ih (c + 1) (by omega) (by omega) hp1 he1

theorem qapExtract_horiz_right {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    (x i : Fin m) {c : ℤ} (hc1 : (m : ℤ) ≤ c) (hc2 : c < qapCol m x i)
    (hp : (c, qapRow m x i) ∈ (qapCircuit hm I).cells)
    (he : Edge.right ∈ ((qapCircuit hm I).tile (c, qapRow m x i)).wires) :
    a ⟨((c, qapRow m x i), .right), hp, he⟩ = qapExtract hm I a (x, i) := by
  have hp1 : (c + 1, qapRow m x i) ∈ (qapCircuit hm I).cells := by
    by_cases hcor : c + 1 = qapCol m x i
    · rw [hcor, qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_turnCorner]; rfl
    · exact (qapCell_horiz_segment hm I x i (by omega) (by omega)).1
  have he1 : Edge.left ∈ ((qapCircuit hm I).tile (c + 1, qapRow m x i)).wires := by
    by_cases hcor : c + 1 = qapCol m x i
    · rw [hcor, qapCircuit_tile_of_some hm I (qapClassify_turnCorner hm x i)]; simp
    · exact (qapCell_horiz_segment hm I x i (by omega) (by omega)).2.2.1
  rw [valid_step_left hm I ha hp he hp1 he1]
  exact valid_horiz_prop hm I ha x i (qapCol m x i - (c + 1)).toNat (c + 1) (by omega)
    (by omega) hp1 he1

/-! ### Validity of Extracted Assignment (`qapExtract_valid`) -/

private theorem valid_or_chain {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    (x : Fin m) :
    ∀ (k : ℕ) (hk : k < m),
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ k),
          boolToNat (qapExtract hm I a (x, i))) ≤ 1 ∧
      ∀ (hp : ((m : ℤ), qapRow m x ⟨k, hk⟩) ∈ (qapCircuit hm I).cells)
        (he : Edge.bottom ∈ ((qapCircuit hm I).tile ((m : ℤ), qapRow m x ⟨k, hk⟩)).wires),
        a ⟨(((m : ℤ), qapRow m x ⟨k, hk⟩), .bottom), hp, he⟩ =
          decide (∃ i : Fin m, i.1 ≤ k ∧ qapExtract hm I a (x, i) = true) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ 0) = {⟨0, hk⟩} := by
      ext i; simp [Fin.ext_iff]
    refine ⟨by rw [hfilt, Finset.sum_singleton]; cases qapExtract hm I a (x, ⟨0, hk⟩) <;> simp,
      fun hp he ↦ ?_⟩
    have hr : Edge.right ∈ ((qapCircuit hm I).tile ((m : ℤ), qapRow m x ⟨0, hk⟩)).wires := by
      rw [qapCircuit_tile_of_some hm I (qapClassify_colM_turn14 hm x)]; simp
    have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1
      ((m : ℤ), qapRow m x ⟨0, hk⟩) hp
    rw [qapCircuit_tile_of_some hm I (qapClassify_colM_turn14 hm x)] at hv
    have heq : (qapCircuit hm I).tileEval a ((m : ℤ), qapRow m x ⟨0, hk⟩) hp .right =
        (qapCircuit hm I).tileEval a ((m : ℤ), qapRow m x ⟨0, hk⟩) hp .bottom := hv
    rw [WeightedCircuit.tileEval_of_mem _ _ hp hr,
      WeightedCircuit.tileEval_of_mem _ _ hp he] at heq
    have hcb := qapCol_bounds x ⟨0, hk⟩
    have hval := qapExtract_horiz_right hm I ha x ⟨0, hk⟩ (le_refl _) (by omega) hp hr
    rw [← heq, hval, Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro h; exact ⟨⟨0, hk⟩, le_refl 0, h⟩
    · rintro ⟨i, hi0, hi⟩
      have hi_eq : i = ⟨0, hk⟩ := Fin.ext (by change i.1 = 0; omega)
      rwa [← hi_eq]
  | succ k ih =>
    intro hk
    have hk' : k < m := by omega
    obtain ⟨hsum_prev, hbot_prev⟩ := ih hk'
    have hcl := qapClassify_colM_or11 hm x ⟨k + 1, hk⟩ (Nat.succ_pos k)
    have hp : ((m : ℤ), qapRow m x ⟨k + 1, hk⟩) ∈ (qapCircuit hm I).cells := by
      rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
    have hr : Edge.right ∈ ((qapCircuit hm I).tile ((m : ℤ), qapRow m x ⟨k + 1, hk⟩)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have ht : Edge.top ∈ ((qapCircuit hm I).tile ((m : ℤ), qapRow m x ⟨k + 1, hk⟩)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have hb : Edge.bottom ∈ ((qapCircuit hm I).tile ((m : ℤ), qapRow m x ⟨k + 1, hk⟩)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have hrow_step : qapRow m x ⟨k + 1, hk⟩ + 1 = qapRow m x ⟨k, hk'⟩ := by
      rw [qapRow_eq, qapRow_eq]; dsimp only; omega
    have hp_up : ((m : ℤ), qapRow m x ⟨k, hk'⟩) ∈ (qapCircuit hm I).cells := by
      rw [qapCircuit_cells_eq, mem_qapCells_iff]
      by_cases hk0 : k = 0
      · subst hk0; rw [qapClassify_colM_turn14 hm x]; rfl
      · rw [qapClassify_colM_or11 hm x ⟨k, hk'⟩ (Nat.pos_of_ne_zero hk0)]; rfl
    have hb_up : Edge.bottom ∈ ((qapCircuit hm I).tile ((m : ℤ), qapRow m x ⟨k, hk'⟩)).wires := by
      by_cases hk0 : k = 0
      · subst hk0; rw [qapCircuit_tile_of_some hm I (qapClassify_colM_turn14 hm x)]; simp
      · rw [qapCircuit_tile_of_some hm I
          (qapClassify_colM_or11 hm x ⟨k, hk'⟩ (Nat.pos_of_ne_zero hk0))]; simp
    have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1
      ((m : ℤ), qapRow m x ⟨k + 1, hk⟩) hp
    rw [qapCircuit_tile_of_some hm I hcl] at hv
    obtain ⟨hnot11, hout⟩ := hv
    rw [WeightedCircuit.tileEval_of_mem _ _ hp hr,
      WeightedCircuit.tileEval_of_mem _ _ hp ht] at hnot11
    rw [WeightedCircuit.tileEval_of_mem _ _ hp hr,
      WeightedCircuit.tileEval_of_mem _ _ hp ht,
      WeightedCircuit.tileEval_of_mem _ _ hp hb] at hout
    have hcb := qapCol_bounds x ⟨k + 1, hk⟩
    have hr_val : a ⟨(((m : ℤ), qapRow m x ⟨k + 1, hk⟩), .right), hp, hr⟩ =
        qapExtract hm I a (x, ⟨k + 1, hk⟩) :=
      qapExtract_horiz_right hm I ha x ⟨k + 1, hk⟩ (le_refl _) (by omega) hp hr
    have ht_val : a ⟨(((m : ℤ), qapRow m x ⟨k + 1, hk⟩), .top), hp, ht⟩ =
        decide (∃ i : Fin m, i.1 ≤ k ∧ qapExtract hm I a (x, i) = true) := by
      have hsd := valid_step_down hm I ha hp ht
        (by rw [hrow_step]; exact hp_up) (by rw [hrow_step]; exact hb_up)
      rw [hsd]
      have hbp := hbot_prev hp_up hb_up
      convert hbp using 2
      exact Subtype.ext (by simp [hrow_step])
    rw [hr_val, ht_val] at hnot11 hout
    have hsplit : Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : (⟨k + 1, hk⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ k) := by
      simp
    refine ⟨?_, fun hp' hb' ↦ ?_⟩
    · rw [hsplit, Finset.sum_insert hnotmem]
      cases hcur : qapExtract hm I a (x, ⟨k + 1, hk⟩)
      · simp [hsum_prev]
      · have hnone : ¬ (∃ i : Fin m, i.1 ≤ k ∧ qapExtract hm I a (x, i) = true) := by
          intro hex
          exact hnot11 ⟨hcur, by simp [hex]⟩
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ k),
            boolToNat (qapExtract hm I a (x, i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hle : i.1 ≤ k := (Finset.mem_filter.mp hi).2
          cases hvi : qapExtract hm I a (x, i)
          · simp
          · exact absurd ⟨i, hle, hvi⟩ hnone
        rw [hzero]; simp
    · rw [hout]
      have hiff : (∃ i : Fin m, i.1 ≤ k + 1 ∧ qapExtract hm I a (x, i) = true) ↔
          (qapExtract hm I a (x, ⟨k + 1, hk⟩) = true ∨
            ∃ i : Fin m, i.1 ≤ k ∧ qapExtract hm I a (x, i) = true) := by
        constructor
        · rintro ⟨i, hi, hval⟩
          by_cases heq : i.1 = k + 1
          · left; have : i = ⟨k + 1, hk⟩ := Fin.ext heq; rwa [← this]
          · right; exact ⟨i, by omega, hval⟩
        · rintro (h | ⟨i, hi, hval⟩)
          · exact ⟨⟨k + 1, hk⟩, le_refl _, h⟩
          · exact ⟨i, by omega, hval⟩
      by_cases h1 : qapExtract hm I a (x, ⟨k + 1, hk⟩) = true <;>
        by_cases h2 : ∃ i : Fin m, i.1 ≤ k ∧ qapExtract hm I a (x, i) = true <;>
        simp [h1, h2, hiff]

private theorem valid_bus_horiz {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    (x : Fin m) :
    ∀ k : ℕ, ∀ (c : ℤ), c = (m : ℤ) - (k : ℤ) → qapBusCol m x < c →
      ∀ (hp : (c, qapSpRow m x) ∈ (qapCircuit hm I).cells)
        (he : Edge.left ∈ ((qapCircuit hm I).tile (c, qapSpRow m x)).wires),
        a ⟨((c, qapSpRow m x), .left), hp, he⟩ = rowHasOne (qapExtract hm I a) x := by
  intro k
  induction k with
  | zero =>
    intro c hc _ hp he
    have hc' : c = (m : ℤ) := by omega
    subst hc'
    have hcl := qapClassify_colM_turn23 hm x
    have ht : Edge.top ∈ ((qapCircuit hm I).tile ((m : ℤ), qapSpRow m x)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1 ((m : ℤ), qapSpRow m x) hp
    rw [qapCircuit_tile_of_some hm I hcl] at hv
    have heq : (qapCircuit hm I).tileEval a ((m : ℤ), qapSpRow m x) hp .top =
        (qapCircuit hm I).tileEval a ((m : ℤ), qapSpRow m x) hp .left := hv
    rw [WeightedCircuit.tileEval_of_mem _ _ hp ht,
      WeightedCircuit.tileEval_of_mem _ _ hp he] at heq
    have hm1 : m - 1 < m := by omega
    have hstep : qapSpRow m x + 1 = qapRow m x ⟨m - 1, hm1⟩ := by
      rw [qapSpRow_eq, qapRow_eq]; dsimp only; omega
    have hp_up : ((m : ℤ), qapRow m x ⟨m - 1, hm1⟩) ∈ (qapCircuit hm I).cells := by
      rw [qapCircuit_cells_eq, mem_qapCells_iff]
      by_cases h1 : m - 1 = 0
      · have hzero : (⟨m - 1, hm1⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext h1
        rw [hzero, qapClassify_colM_turn14 hm x]; rfl
      · rw [qapClassify_colM_or11 hm x ⟨m - 1, hm1⟩ (Nat.pos_of_ne_zero h1)]; rfl
    have hb_up :
        Edge.bottom ∈ ((qapCircuit hm I).tile ((m : ℤ), qapRow m x ⟨m - 1, hm1⟩)).wires := by
      by_cases h1 : m - 1 = 0
      · have hzero : (⟨m - 1, hm1⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext h1
        rw [hzero, qapCircuit_tile_of_some hm I (qapClassify_colM_turn14 hm x)]; simp
      · rw [qapCircuit_tile_of_some hm I
          (qapClassify_colM_or11 hm x ⟨m - 1, hm1⟩ (Nat.pos_of_ne_zero h1))]; simp
    rw [← heq, valid_step_down hm I ha hp ht (by rw [hstep]; exact hp_up)
      (by rw [hstep]; exact hb_up)]
    have hbot := (valid_or_chain hm I ha x (m - 1) hm1).2 hp_up hb_up
    have hconv : a ⟨(((m : ℤ), qapSpRow m x + 1), .bottom), by rw [hstep]; exact hp_up,
        by rw [hstep]; exact hb_up⟩ =
        decide (∃ i : Fin m, i.1 ≤ m - 1 ∧ qapExtract hm I a (x, i) = true) := by
      convert hbot using 2
      exact Subtype.ext (by simp [hstep])
    rw [hconv, rowHasOne_eq_decide]
    have hiff : (∃ i : Fin m, i.1 ≤ m - 1 ∧ qapExtract hm I a (x, i) = true) ↔
        ∃ i : Fin m, qapExtract hm I a (x, i) = true :=
      ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, by omega, h⟩⟩
    simp [hiff]
  | succ k ih =>
    intro c hc hgt hp he
    have hcm : c < (m : ℤ) := by omega
    have hcl := qapClassify_bus_wireH hm x hgt hcm
    have hr : Edge.right ∈ ((qapCircuit hm I).tile (c, qapSpRow m x)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1 (c, qapSpRow m x) hp
    rw [qapCircuit_tile_of_some hm I hcl] at hv
    have heq : (qapCircuit hm I).tileEval a (c, qapSpRow m x) hp .right =
        (qapCircuit hm I).tileEval a (c, qapSpRow m x) hp .left := hv
    rw [WeightedCircuit.tileEval_of_mem _ _ hp hr,
      WeightedCircuit.tileEval_of_mem _ _ hp he] at heq
    have hp1 : (c + 1, qapSpRow m x) ∈ (qapCircuit hm I).cells := by
      rw [qapCircuit_cells_eq, mem_qapCells_iff]
      by_cases hk0 : k = 0
      · have : c + 1 = (m : ℤ) := by omega
        rw [this, qapClassify_colM_turn23 hm x]; rfl
      · rw [qapClassify_bus_wireH hm x (by omega) (by omega)]; rfl
    have he1 : Edge.left ∈ ((qapCircuit hm I).tile (c + 1, qapSpRow m x)).wires := by
      by_cases hk0 : k = 0
      · have : c + 1 = (m : ℤ) := by omega
        rw [this, qapCircuit_tile_of_some hm I (qapClassify_colM_turn23 hm x)]; simp
      · rw [qapCircuit_tile_of_some hm I (qapClassify_bus_wireH hm x (by omega) (by omega))]; simp
    rw [← heq, valid_step_left hm I ha hp hr hp1 he1]
    exact ih (c + 1) (by omega) (by omega) hp1 he1

private theorem valid_bus_vert {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    (x : Fin m) :
    ∀ k : ℕ, ∀ (r : ℤ), r = qapSpRow m x - (k : ℤ) → 1 ≤ r →
      ∀ (hp : (qapBusCol m x, r) ∈ (qapCircuit hm I).cells)
        (he : Edge.bottom ∈ ((qapCircuit hm I).tile (qapBusCol m x, r)).wires),
        a ⟨((qapBusCol m x, r), .bottom), hp, he⟩ = rowHasOne (qapExtract hm I a) x := by
  intro k
  induction k with
  | zero =>
    intro r hr _ hp he
    have hr' : r = qapSpRow m x := by omega
    subst hr'
    have hcl := qapClassify_bus_turn14 hm x
    have hrt : Edge.right ∈ ((qapCircuit hm I).tile (qapBusCol m x, qapSpRow m x)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1
      (qapBusCol m x, qapSpRow m x) hp
    rw [qapCircuit_tile_of_some hm I hcl] at hv
    have heq : (qapCircuit hm I).tileEval a (qapBusCol m x, qapSpRow m x) hp .right =
        (qapCircuit hm I).tileEval a (qapBusCol m x, qapSpRow m x) hp .bottom := hv
    rw [WeightedCircuit.tileEval_of_mem _ _ hp hrt,
      WeightedCircuit.tileEval_of_mem _ _ hp he] at heq
    have hbc_lt : qapBusCol m x < (m : ℤ) := by rw [qapBusCol_eq]; omega
    have hp1 : (qapBusCol m x + 1, qapSpRow m x) ∈ (qapCircuit hm I).cells := by
      rw [qapCircuit_cells_eq, mem_qapCells_iff]
      by_cases hx0 : x.1 = 0
      · have : qapBusCol m x + 1 = (m : ℤ) := by rw [qapBusCol_eq]; omega
        rw [this, qapClassify_colM_turn23 hm x]; rfl
      · rw [qapClassify_bus_wireH hm x (by omega) (by rw [qapBusCol_eq]; omega)]; rfl
    have he1 : Edge.left ∈ ((qapCircuit hm I).tile (qapBusCol m x + 1, qapSpRow m x)).wires := by
      by_cases hx0 : x.1 = 0
      · have : qapBusCol m x + 1 = (m : ℤ) := by rw [qapBusCol_eq]; omega
        rw [this, qapCircuit_tile_of_some hm I (qapClassify_colM_turn23 hm x)]; simp
      · rw [qapCircuit_tile_of_some hm I
          (qapClassify_bus_wireH hm x (by omega) (by rw [qapBusCol_eq]; omega))]; simp
    rw [← heq, valid_step_left hm I ha hp hrt hp1 he1]
    exact valid_bus_horiz hm I ha x ((m : ℤ) - (qapBusCol m x + 1)).toNat (qapBusCol m x + 1)
      (by omega) (by omega) hp1 he1
  | succ k ih =>
    intro r hr hge hp he
    have hlt : r < qapSpRow m x := by omega
    have hcl := qapClassify_bus_wireV hm x hge hlt
    have ht : Edge.top ∈ ((qapCircuit hm I).tile (qapBusCol m x, r)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1 (qapBusCol m x, r) hp
    rw [qapCircuit_tile_of_some hm I hcl] at hv
    have heq : (qapCircuit hm I).tileEval a (qapBusCol m x, r) hp .top =
        (qapCircuit hm I).tileEval a (qapBusCol m x, r) hp .bottom := hv
    rw [WeightedCircuit.tileEval_of_mem _ _ hp ht,
      WeightedCircuit.tileEval_of_mem _ _ hp he] at heq
    have hp1 : (qapBusCol m x, r + 1) ∈ (qapCircuit hm I).cells := by
      rw [qapCircuit_cells_eq, mem_qapCells_iff]
      by_cases hk0 : k = 0
      · have : r + 1 = qapSpRow m x := by omega
        rw [this, qapClassify_bus_turn14 hm x]; rfl
      · rw [qapClassify_bus_wireV hm x (by omega) (by omega)]; rfl
    have he1 : Edge.bottom ∈ ((qapCircuit hm I).tile (qapBusCol m x, r + 1)).wires := by
      by_cases hk0 : k = 0
      · have : r + 1 = qapSpRow m x := by omega
        rw [this, qapCircuit_tile_of_some hm I (qapClassify_bus_turn14 hm x)]; simp
      · rw [qapCircuit_tile_of_some hm I (qapClassify_bus_wireV hm x (by omega) (by omega))]; simp
    rw [← heq, valid_step_down hm I ha hp ht hp1 he1]
    exact ih (r + 1) (by omega) (by omega) hp1 he1

private theorem valid_row0_top {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a)
    (x : Fin m)
    (hp : (qapBusCol m x, 0) ∈ (qapCircuit hm I).cells)
    (he : Edge.top ∈ ((qapCircuit hm I).tile (qapBusCol m x, 0)).wires) :
    a ⟨((qapBusCol m x, 0), .top), hp, he⟩ = rowHasOne (qapExtract hm I a) x := by
  have hrb := qapSpRow_bounds x
  have hp1 : (qapBusCol m x, 1) ∈ (qapCircuit hm I).cells := by
    rw [qapCircuit_cells_eq, mem_qapCells_iff]
    by_cases hx0 : x.1 = 0
    · have hsp1 : qapSpRow m x = 1 := by
        rw [qapSpRow_eq]; have hx0' : (x : ℤ) = 0 := by omega
        rw [hx0']; ring
      rw [← hsp1, qapClassify_bus_turn14 hm x]; rfl
    · have hgt : 1 < qapSpRow m x := by
        rw [qapSpRow_eq]; have hx1 : (1 : ℤ) ≤ (x : ℤ) := by omega
        nlinarith
      rw [qapClassify_bus_wireV hm x (le_refl 1) hgt]; rfl
  have he1 : Edge.bottom ∈ ((qapCircuit hm I).tile (qapBusCol m x, 1)).wires := by
    by_cases hx0 : x.1 = 0
    · have hsp1 : qapSpRow m x = 1 := by
        rw [qapSpRow_eq]; have hx0' : (x : ℤ) = 0 := by omega
        rw [hx0']; ring
      rw [← hsp1, qapCircuit_tile_of_some hm I (qapClassify_bus_turn14 hm x)]; simp
    · have hgt : 1 < qapSpRow m x := by
        rw [qapSpRow_eq]; have hx1 : (1 : ℤ) ≤ (x : ℤ) := by omega
        nlinarith
      rw [qapCircuit_tile_of_some hm I (qapClassify_bus_wireV hm x (le_refl 1) hgt)]; simp
  rw [valid_step_down hm I ha hp he hp1 he1]
  exact valid_bus_vert hm I ha x (qapSpRow m x - 1).toNat 1 (by omega) (le_refl 1) hp1 he1

private theorem valid_and_chain {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a) :
    ∀ (c : ℕ), c < m →
      (∑ x ∈ Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ)),
          (1 - boolToNat (rowHasOne (qapExtract hm I a) x))) ≤ 1 ∧
      ∀ (hp : ((c : ℤ), 0) ∈ (qapCircuit hm I).cells)
        (he : Edge.right ∈ ((qapCircuit hm I).tile ((c : ℤ), 0)).wires),
        a ⟨(((c : ℤ), 0), .right), hp, he⟩ =
          decide (∀ x : Fin m, (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ) →
            rowHasOne (qapExtract hm I a) x = true) := by
  intro c
  induction c with
  | zero =>
    intro _hc
    let xm : Fin m := ⟨m - 1, by omega⟩
    have hfilt : Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - ((0 : ℕ) : ℤ) ≤ (x : ℤ)) =
        {xm} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Nat.cast_zero, xm]; omega
    refine ⟨by rw [hfilt, Finset.sum_singleton]; cases rowHasOne (qapExtract hm I a) xm <;> simp,
      fun hp he ↦ ?_⟩
    have hcl := qapClassify_row0_turn12 hm
    have ht : Edge.top ∈ ((qapCircuit hm I).tile (((0 : ℕ) : ℤ), 0)).wires := by
      rw [Nat.cast_zero, qapCircuit_tile_of_some hm I hcl]; simp
    have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1 (((0 : ℕ) : ℤ), 0) hp
    have hv' : (qapCircuit hm I).tileEval a (((0 : ℕ) : ℤ), 0) hp .right =
        (qapCircuit hm I).tileEval a (((0 : ℕ) : ℤ), 0) hp .top := by
      have hv0 : ((qapCircuit hm I).tile (0, 0)).valid
          ((qapCircuit hm I).tileEval a (((0 : ℕ) : ℤ), 0) hp) := by
        simpa only [Nat.cast_zero] using hv
      rw [qapCircuit_tile_of_some hm I hcl] at hv0
      exact hv0
    rw [WeightedCircuit.tileEval_of_mem _ _ hp he,
      WeightedCircuit.tileEval_of_mem _ _ hp ht] at hv'
    have hbc : qapBusCol m xm = ((0 : ℕ) : ℤ) := by rw [qapBusCol_eq]; dsimp only [xm]; omega
    have htval := valid_row0_top hm I ha xm (by rw [hbc]; exact hp) (by rw [hbc]; exact ht)
    have hconv : a ⟨((((0 : ℕ) : ℤ), 0), .top), hp, ht⟩ = rowHasOne (qapExtract hm I a) xm := by
      convert htval using 2
      exact Subtype.ext (by simp [hbc])
    rw [hv', hconv, Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro h x hx; have : x = xm := Fin.ext (by dsimp [xm]; omega); rwa [this]
    · intro h; exact h xm (by dsimp [xm]; omega)
  | succ c ih =>
    intro hc
    have hc' : c < m := by omega
    obtain ⟨hsum_prev, hr_prev⟩ := ih hc'
    let xc : Fin m := ⟨m - 1 - (c + 1), by omega⟩
    have hbc : qapBusCol m xc = ((c + 1 : ℕ) : ℤ) := by rw [qapBusCol_eq]; dsimp only [xc]; omega
    have hcl := qapClassify_row0_and00 hm (c := ((c + 1 : ℕ) : ℤ)) (by omega) (by omega)
    have hp : (((c + 1 : ℕ) : ℤ), 0) ∈ (qapCircuit hm I).cells := by
      rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
    have hrt : Edge.right ∈ ((qapCircuit hm I).tile (((c + 1 : ℕ) : ℤ), 0)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have htp : Edge.top ∈ ((qapCircuit hm I).tile (((c + 1 : ℕ) : ℤ), 0)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have hlt : Edge.left ∈ ((qapCircuit hm I).tile (((c + 1 : ℕ) : ℤ), 0)).wires := by
      rw [qapCircuit_tile_of_some hm I hcl]; simp
    have hp_prev : ((c : ℤ), 0) ∈ (qapCircuit hm I).cells := by
      rw [qapCircuit_cells_eq, mem_qapCells_iff]
      by_cases hc0 : c = 0
      · subst hc0; rw [Nat.cast_zero, qapClassify_row0_turn12 hm]; rfl
      · rw [qapClassify_row0_and00 hm (by omega) (by omega)]; rfl
    have hr_p : Edge.right ∈ ((qapCircuit hm I).tile ((c : ℤ), 0)).wires := by
      by_cases hc0 : c = 0
      · subst hc0; rw [Nat.cast_zero, qapCircuit_tile_of_some hm I (qapClassify_row0_turn12 hm)]
        simp
      · rw [qapCircuit_tile_of_some hm I (qapClassify_row0_and00 hm (by omega) (by omega))]; simp
    have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1 (((c + 1 : ℕ) : ℤ), 0) hp
    rw [qapCircuit_tile_of_some hm I hcl] at hv
    obtain ⟨hor, hout⟩ := hv
    rw [WeightedCircuit.tileEval_of_mem _ _ hp htp,
      WeightedCircuit.tileEval_of_mem _ _ hp hlt] at hor
    rw [WeightedCircuit.tileEval_of_mem _ _ hp hrt,
      WeightedCircuit.tileEval_of_mem _ _ hp htp,
      WeightedCircuit.tileEval_of_mem _ _ hp hlt] at hout
    have ht_val : a ⟨((((c + 1 : ℕ) : ℤ), 0), .top), hp, htp⟩ =
        rowHasOne (qapExtract hm I a) xc := by
      have htv := valid_row0_top hm I ha xc (by rw [hbc]; exact hp) (by rw [hbc]; exact htp)
      convert htv using 2
      exact Subtype.ext (by simp [hbc])
    have hl_val : a ⟨((((c + 1 : ℕ) : ℤ), 0), .left), hp, hlt⟩ =
        decide (∀ x : Fin m, (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ) →
          rowHasOne (qapExtract hm I a) x = true) := by
      have hsl := valid_step_left hm I ha hp_prev hr_p
        (by exact_mod_cast hp) (by exact_mod_cast hlt)
      have hpr := hr_prev hp_prev hr_p
      have hconv : a ⟨((((c + 1 : ℕ) : ℤ), 0), .left), hp, hlt⟩ =
          a ⟨(((c : ℤ), 0), .right), hp_prev, hr_p⟩ := by
        rw [hsl]
        congr 1
      rw [hconv, hpr]
    rw [ht_val, hl_val] at hor hout
    have hsplit : Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - ((c + 1 : ℕ) : ℤ) ≤ (x : ℤ)) =
        insert xc (Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ))) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, xc]; omega
    have hnotmem : xc ∉ Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ)) := by
      simp [xc]; omega
    refine ⟨?_, fun hp' he' ↦ ?_⟩
    · rw [hsplit, Finset.sum_insert hnotmem]
      cases hcur : rowHasOne (qapExtract hm I a) xc
      · have hall : ∀ x : Fin m, (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ) →
            rowHasOne (qapExtract hm I a) x = true := by
          rcases hor with h1 | h2
          · exact absurd (hcur.symm.trans h1) (by decide)
          · exact of_decide_eq_true h2
        have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ)),
            (1 - boolToNat (rowHasOne (qapExtract hm I a) x)) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [hall x (Finset.mem_filter.mp hx).2]; simp
        rw [hzero]; simp
      · simp only [boolToNat_true, Nat.sub_self, zero_add]
        exact hsum_prev
    · rw [hout, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        by_cases heq : (x : ℤ) = (m : ℤ) - 1 - ((c + 1 : ℕ) : ℤ)
        · have : x = xc := Fin.ext (by dsimp [xc]; omega); rwa [this]
        · exact h2 x (by omega)
      · intro h
        exact ⟨h xc (by dsimp [xc]; omega), fun x hx ↦ h x (by omega)⟩

/-- Every valid assignment of `qapCircuit hm I` extracts to a valid reduced QAP assignment. -/
theorem qapExtract_valid {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a) :
    IsValidReducedQAP (qapExtract hm I a) := by
  have hrow_le : ∀ x : Fin m, ∑ i : Fin m, boolToNat (qapExtract hm I a (x, i)) ≤ 1 := by
    intro x
    have h1 := (valid_or_chain hm I ha x (m - 1) (by omega)).1
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ m - 1) = Finset.univ := by
      ext i; simp; omega
    rwa [hfilt] at h1
  have hcol_le : ∀ i : Fin m, ∑ x : Fin m, boolToNat (qapExtract hm I a (x, i)) ≤ 1 := by
    intro i
    have hpair : ∀ x y : Fin m, x < y →
        ¬ (qapExtract hm I a (x, i) = true ∧ qapExtract hm I a (y, i) = true) := by
      intro x y hxy ⟨hx1, hy1⟩
      have hcl := qapClassify_xing11Restr hm hxy i
      have hp : (qapCol m x i, qapRow m y i) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      have hr : Edge.right ∈ ((qapCircuit hm I).tile (qapCol m x i, qapRow m y i)).wires := by
        rw [qapCircuit_tile_of_some hm I hcl]; simp
      have ht : Edge.top ∈ ((qapCircuit hm I).tile (qapCol m x i, qapRow m y i)).wires := by
        rw [qapCircuit_tile_of_some hm I hcl]; simp
      have hv := ((WeightedCircuit.isValidAssignment_iff _ _).mp ha).1
        (qapCol m x i, qapRow m y i) hp
      rw [qapCircuit_tile_of_some hm I hcl] at hv
      have hnot := hv.2.2
      rw [WeightedCircuit.tileEval_of_mem _ _ hp hr,
        WeightedCircuit.tileEval_of_mem _ _ hp ht] at hnot
      have hrow_lt : qapRow m x i ≤ qapRow m y i := by
        rw [qapRow_eq, qapRow_eq]; have : (x : ℤ) < (y : ℤ) := by exact_mod_cast hxy
        nlinarith
      have hcol_lt : qapCol m x i < qapCol m y i := by
        rw [qapCol_eq, qapCol_eq]; have : (x : ℤ) < (y : ℤ) := by exact_mod_cast hxy
        nlinarith
      have hrb := qapRow_bounds y i
      have hcb := qapCol_bounds x i
      rw [qapExtract_horiz_right hm I ha y i (by omega) hcol_lt hp hr,
        qapExtract_vert_top hm I ha x i hrow_lt (by rw [qapTopRow_eq]; omega) hp ht] at hnot
      exact hnot ⟨hy1, hx1⟩
    by_cases hex : ∃ x : Fin m, qapExtract hm I a (x, i) = true
    · obtain ⟨x₀, hx₀⟩ := hex
      have hsum : ∑ x : Fin m, boolToNat (qapExtract hm I a (x, i)) =
          boolToNat (qapExtract hm I a (x₀, i)) := by
        refine Finset.sum_eq_single x₀ (fun x _ hne ↦ ?_) (by simp)
        cases hxv : qapExtract hm I a (x, i)
        · simp
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd ⟨hxv, hx₀⟩ (hpair x x₀ hlt)
          · exact absurd ⟨hx₀, hxv⟩ (hpair x₀ x hgt)
      rw [hsum, hx₀]; simp
    · have hzero : ∑ x : Fin m, boolToNat (qapExtract hm I a (x, i)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        cases hxv : qapExtract hm I a (x, i)
        · simp
        · exact absurd ⟨x, hxv⟩ hex
      omega
  have hrow_eq : ∀ x : Fin m,
      ∑ i : Fin m, boolToNat (qapExtract hm I a (x, i)) =
        boolToNat (rowHasOne (qapExtract hm I a) x) := by
    intro x
    have hle := hrow_le x
    by_cases hex : ∃ i : Fin m, qapExtract hm I a (x, i) = true
    · obtain ⟨i₀, hi₀⟩ := hex
      have hge : 1 ≤ ∑ i : Fin m, boolToNat (qapExtract hm I a (x, i)) := by
        have hle1 : boolToNat (qapExtract hm I a (x, i₀)) ≤
            ∑ i : Fin m, boolToNat (qapExtract hm I a (x, i)) :=
          Finset.single_le_sum (f := fun i ↦ boolToNat (qapExtract hm I a (x, i)))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        rw [hi₀] at hle1; simpa using hle1
      have hr1 : rowHasOne (qapExtract hm I a) x = true := by
        rw [rowHasOne_eq_decide, decide_eq_true_eq]; exact ⟨i₀, hi₀⟩
      rw [hr1]; simp; omega
    · have hzero : ∑ i : Fin m, boolToNat (qapExtract hm I a (x, i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        cases hvi : qapExtract hm I a (x, i)
        · simp
        · exact absurd ⟨i, hvi⟩ hex
      have hr0 : rowHasOne (qapExtract hm I a) x = false := by rw [rowHasOne_eq_decide]; simp [hex]
      rw [hzero, hr0]; simp
  have htot : m - 1 ≤ ∑ x : Fin m, ∑ i : Fin m, boolToNat (qapExtract hm I a (x, i)) := by
    have hand := (valid_and_chain hm I ha (m - 1) (by omega)).1
    have hfilt : Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - ((m - 1 : ℕ) : ℤ) ≤ (x : ℤ)) =
        Finset.univ := by
      ext x; simp; omega
    rw [hfilt] at hand
    have hadd :
        (∑ x : Fin m, (1 - boolToNat (rowHasOne (qapExtract hm I a) x))) +
          (∑ x : Fin m, boolToNat (rowHasOne (qapExtract hm I a) x)) = m := by
      rw [← Finset.sum_add_distrib]
      have : ∀ x : Fin m,
          (1 - boolToNat (rowHasOne (qapExtract hm I a) x)) +
            boolToNat (rowHasOne (qapExtract hm I a) x) = 1 := by
        intro x; cases rowHasOne (qapExtract hm I a) x <;> simp
      simp [this]
    have hsum_eq : ∑ x : Fin m, ∑ i : Fin m, boolToNat (qapExtract hm I a (x, i)) =
        ∑ x : Fin m, boolToNat (rowHasOne (qapExtract hm I a) x) :=
      Finset.sum_congr rfl fun x _ ↦ hrow_eq x
    omega
  exact ⟨hrow_le, hcol_le, htot⟩

/-! ### Exact Assignment Weight on Valid Assignments -/

/-- On every valid assignment `a` of `qapCircuit hm I`, its circuit weight equals
`reducedQAPWeight I (qapExtract hm I a)`. -/
theorem qapCircuit_assignmentWeight_of_valid {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {a : WireId (qapCircuit hm I) → Bool} (ha : (qapCircuit hm I).IsValidAssignment a) :
    (qapCircuit hm I).assignmentWeight a = reducedQAPWeight I (qapExtract hm I a) := by
  classical
  rw [WeightedCircuit.assignmentWeight_eq_sum]
  let f : ℤ × ℤ → ℝ := fun p ↦
    if hp : p ∈ (qapCircuit hm I).cells then
      ((qapCircuit hm I).tile p).weight ((qapCircuit hm I).tileEval a p hp)
    else 0
  have hsum_f :
      (∑ p ∈ (qapCircuit hm I).cells.attach,
          ((qapCircuit hm I).tile p.1).weight ((qapCircuit hm I).tileEval a p.1 p.2)) =
        ∑ p ∈ qapCells hm, f p := by
    have h1 : (∑ p ∈ (qapCircuit hm I).cells.attach,
        ((qapCircuit hm I).tile p.1).weight ((qapCircuit hm I).tileEval a p.1 p.2)) =
        ∑ p ∈ (qapCircuit hm I).cells.attach, f p.1 :=
      Finset.sum_congr rfl fun p _ ↦ by simp only [f, p.2, ↓reduceDIte]
    rw [h1, Finset.sum_attach (qapCircuit hm I).cells f, qapCircuit_cells_eq]
  rw [hsum_f]
  let varCells : Finset (ℤ × ℤ) :=
    (Finset.univ : Finset (Fin m × Fin m)).image fun xi ↦ (qapCol m xi.1 xi.2, qapTopRow m)
  let quadIdx : Finset ((Fin m × Fin m) × (Fin m × Fin m)) :=
    Finset.univ.filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.2 ≠ p.1.2
  let xingCells : Finset (ℤ × ℤ) :=
    quadIdx.image fun p ↦ (qapCol m p.1.1 p.1.2, qapRow m p.2.1 p.2.2)
  have hvar_sub : varCells ⊆ qapCells hm := by
    intro p hp
    obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_qapCells_iff, qapClassify_varBias hm x i]; rfl
  have hxing_sub : xingCells ⊆ qapCells hm := by
    intro p hp
    obtain ⟨⟨⟨x, i⟩, ⟨y, j⟩⟩, hidx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hxy, hji⟩ := (Finset.mem_filter.mp hidx).2
    rw [mem_qapCells_iff, qapClassify_xingBias hm hxy hji.symm]; rfl
  have hdisj : Disjoint varCells xingCells := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨⟨⟨u, k⟩, ⟨y, j⟩⟩, _, heq⟩ := Finset.mem_image.mp hp2
    have hr := congrArg Prod.snd heq
    have hrb := qapRow_bounds y j
    dsimp only at hr; rw [qapTopRow_eq] at hr; omega
  have hzero_outside : ∀ p ∈ qapCells hm, p ∉ varCells ∪ xingCells → f p = 0 := by
    intro p hp hnot
    have hsome := (mem_qapCells_iff hm).mp hp
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
    simp only [f, qapCircuit_cells_eq, hp, ↓reduceDIte, qapCircuit_tile_of_some hm I ht]
    cases t with
    | varBias x i =>
      have hpeq := eq_of_qapClassify_varBias hm ht
      exfalso; apply hnot
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, hpeq.symm⟩)
    | xingBias x i y j hxy hij =>
      have hpeq := eq_of_qapClassify_xingBias hm ht
      exfalso; apply hnot
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((x, i), (y, j)), ?_, hpeq.symm⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hij.symm⟩
    | varCap3 | wireH | wireV | turn12 | turn14 | turn23 | xing11Restr _ _ _ _ | or11 | and00 =>
      simp
  have hsum_union : ∑ p ∈ qapCells hm, f p = ∑ p ∈ varCells, f p + ∑ p ∈ xingCells, f p := by
    rw [← Finset.sum_subset (Finset.union_subset hvar_sub hxing_sub) hzero_outside,
      Finset.sum_union hdisj]
  have hvar_sum :
      ∑ p ∈ varCells, f p =
        ∑ x : Fin m, ∑ i : Fin m,
          reducedLinearWeight I x i * boolToReal (qapExtract hm I a (x, i)) := by
    rw [Finset.sum_image]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : (qapCol m x i, qapTopRow m) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_varBias]; rfl
      have hb : Edge.bottom ∈ ((qapCircuit hm I).tile (qapCol m x i, qapTopRow m)).wires := by
        rw [qapCircuit_tile_of_some hm I (qapClassify_varBias hm x i)]; simp
      simp only [f, hp, ↓reduceDIte]
      have hte := WeightedCircuit.tileEval_of_mem (qapCircuit hm I) a hp hb
      have hwt : ((qapCircuit hm I).tile (qapCol m x i, qapTopRow m)).weight
          ((qapCircuit hm I).tileEval a (qapCol m x i, qapTopRow m) hp) =
          if (qapCircuit hm I).tileEval a (qapCol m x i, qapTopRow m) hp .bottom then
            reducedLinearWeight I x i else 0 := by
        rw [qapCircuit_tile_of_some hm I (qapClassify_varBias hm x i)]; rfl
      rw [hwt, hte]
      change (if qapExtract hm I a (x, i) then reducedLinearWeight I x i else 0) = _
      cases qapExtract hm I a (x, i) <;> simp
    · intro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ heq
      have hc := congrArg Prod.fst heq
      obtain ⟨rfl, rfl⟩ := qapCol_inj hc
      rfl
  have hxing_sum :
      ∑ p ∈ xingCells, f p =
        ∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
          ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
            reducedQuadWeight I x i y j * boolToReal (qapExtract hm I a (x, i)) *
              boolToReal (qapExtract hm I a (y, j)) := by
    rw [Finset.sum_image]
    · have hval : ∀ p ∈ quadIdx,
          f (qapCol m p.1.1 p.1.2, qapRow m p.2.1 p.2.2) =
            reducedQuadWeight I p.1.1 p.1.2 p.2.1 p.2.2 *
              boolToReal (qapExtract hm I a (p.1.1, p.1.2)) *
              boolToReal (qapExtract hm I a (p.2.1, p.2.2)) := by
        rintro ⟨⟨x, i⟩, ⟨y, j⟩⟩ hidx
        obtain ⟨hxy, hji⟩ := (Finset.mem_filter.mp hidx).2
        dsimp only at hxy hji
        have hcl := qapClassify_xingBias hm hxy hji.symm
        have hp : (qapCol m x i, qapRow m y j) ∈ (qapCircuit hm I).cells := by
          rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
        have hr : Edge.right ∈ ((qapCircuit hm I).tile (qapCol m x i, qapRow m y j)).wires := by
          rw [qapCircuit_tile_of_some hm I hcl]; simp
        have ht : Edge.top ∈ ((qapCircuit hm I).tile (qapCol m x i, qapRow m y j)).wires := by
          rw [qapCircuit_tile_of_some hm I hcl]; simp
        simp only [f, hp, ↓reduceDIte]
        have hwt : ((qapCircuit hm I).tile (qapCol m x i, qapRow m y j)).weight
            ((qapCircuit hm I).tileEval a (qapCol m x i, qapRow m y j) hp) =
            if ((qapCircuit hm I).tileEval a (qapCol m x i, qapRow m y j) hp .right &&
                (qapCircuit hm I).tileEval a (qapCol m x i, qapRow m y j) hp .top) = true then
              reducedQuadWeight I x i y j else 0 := by
          rw [qapCircuit_tile_of_some hm I hcl]; rfl
        rw [hwt, WeightedCircuit.tileEval_of_mem _ _ hp hr,
          WeightedCircuit.tileEval_of_mem _ _ hp ht]
        have hxyZ : (x : ℤ) + 1 ≤ (y : ℤ) := by exact_mod_cast hxy
        have hrow_le : qapRow m x i ≤ qapRow m y j := by
          rw [qapRow_eq, qapRow_eq]
          nlinarith [i.isLt, j.isLt]
        have hcol_lt : qapCol m x i < qapCol m y j := by
          rw [qapCol_eq, qapCol_eq]
          nlinarith [i.isLt, j.isLt]
        have hrb := qapRow_bounds y j
        have hcb := qapCol_bounds x i
        rw [qapExtract_horiz_right hm I ha y j (by omega) hcol_lt hp hr,
          qapExtract_vert_top hm I ha x i hrow_le (by rw [qapTopRow_eq]; omega) hp ht]
        cases qapExtract hm I a (x, i) <;> cases qapExtract hm I a (y, j) <;> simp
      rw [Finset.sum_congr rfl hval]
      simp only [quadIdx, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x < y
      · simp only [hxy, true_and, ↓reduceIte]
      · simp [hxy]
    · intro ⟨⟨x₁, i₁⟩, ⟨y₁, j₁⟩⟩ _ ⟨⟨x₂, i₂⟩, ⟨y₂, j₂⟩⟩ _ heq
      obtain ⟨rfl, rfl⟩ := qapCol_inj (congrArg Prod.fst heq)
      obtain ⟨rfl, rfl⟩ := qapRow_inj (congrArg Prod.snd heq)
      rfl
  rw [hsum_union, hvar_sum, hxing_sum, reducedQAPWeight_eq_sum]
  ring

/-! ### Exact CBOP Encoding and Theorem 3.5 MWIS Correspondence -/

/-- **Section 4.3 CBOP encoding theorem (reduced QAP)**: `qapCircuit hm I` encodes
`reducedQAPCBOP I` via `qapExtract hm I` with offset `0` (`main.tex:750-778`). -/
theorem qapCircuit_encodes_reducedQAP {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    EncodesWith (qapCircuit hm I).toCBOP (reducedQAPCBOP I) (qapExtract hm I) 0 := by
  rw [encodesWith_iff]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · ext b
    simp only [Set.mem_image, WeightedCircuit.mem_toCBOP_valid_iff, reducedQAPCBOP_valid,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact qapExtract_valid hm I ha
    · intro hb
      exact ⟨qapValidAssignOfReduced hm I b, qapValidAssignOfReduced_isValid hm I hb,
        qapExtract_qapValidAssignOfReduced hm I b⟩
  · rw [WeightedCircuit.mem_toCBOP_valid_iff] at ha
    rw [WeightedCircuit.toCBOP_weight, qapCircuit_assignmentWeight_of_valid hm I ha]
    simp

/-- **Section 4.3 CBOP encoding theorem (canonical QAP)**: `qapCircuit hm I` encodes
`canonicalQAPCBOP I` via `extendReducedBool ∘ qapExtract hm I` with constant offset
`-reducedQAPConstant I` (`main.tex:750-778`). -/
theorem qapCircuit_encodes_canonicalQAP {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    EncodesWith (qapCircuit hm I).toCBOP (canonicalQAPCBOP I)
      (extendReducedBool ∘ qapExtract hm I) (-reducedQAPConstant I) := by
  simpa using (qapCircuit_encodes_reducedQAP hm I).comp (reducedQAPCBOP_encodes_canonical I)

/-- Existence of at least one valid assignment of `qapCircuit hm I` (from the identity
permutation). -/
theorem exists_validAssignment_qapCircuit {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    ∃ a : WireId (qapCircuit hm I) → Bool, (qapCircuit hm I).IsValidAssignment a :=
  ⟨qapValidAssignOfReduced hm I (restrictPerm (Equiv.refl (Fin (m + 1)))),
    qapValidAssignOfReduced_isValid hm I (restrictPerm_valid (Equiv.refl (Fin (m + 1))))⟩

/-- Extract the full `(m + 1) × (m + 1)` binary assignment from a vertex subset of
`(qapCompiled hm I).graph`. -/
@[expose]
noncomputable def qapGraphAssignment {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (qapCompiled hm I).vertexSet) : Fin (m + 1) × Fin (m + 1) → Bool :=
  extendReducedBool (qapExtract hm I ((qapCompiled hm I).graphWireAssignment S))

theorem qapGraphAssignment_apply {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (qapCompiled hm I).vertexSet) (uv : Fin (m + 1) × Fin (m + 1)) :
    qapGraphAssignment hm I S uv =
      extendReducedBool (qapExtract hm I ((qapCompiled hm I).graphWireAssignment S)) uv := rfl

/-- **Theorem 3.5 applied to `qapCompiled hm I`**: for `δ > 2 * ∑_p wTilde_p`, the map
`qapGraphAssignment hm I` sends every MWIS of `(qapCompiled hm I).graph` to an optimal solution of
`canonicalQAPCBOP I` (hence a unique optimal QAP permutation), and maps the set of MWIS
surjectively onto the set of all optimal QAP solutions. -/
theorem qap_mwis_correspondence_of_thm35 {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {δ : ℝ}
    (hδ : 2 * (∑ p ∈ qapCells hm,
      match qapClassify hm p with | some t => qapTagWTilde I t | none => 0) < δ) :
    Set.MapsTo (qapGraphAssignment hm I)
      {S : Finset (qapCompiled hm I).vertexSet |
        IsMWIS (qapCompiled hm I).graph ((qapCompiled hm I).graphWeight δ) S}
      {a : Fin (m + 1) × Fin (m + 1) → Bool | IsOptimalCBOP (canonicalQAPCBOP I) a} ∧
    Set.SurjOn (qapGraphAssignment hm I)
      {S : Finset (qapCompiled hm I).vertexSet |
        IsMWIS (qapCompiled hm I).graph ((qapCompiled hm I).graphWeight δ) S}
      {a : Fin (m + 1) × Fin (m + 1) → Bool | IsOptimalCBOP (canonicalQAPCBOP I) a} := by
  have hcorr := qapCompiled_isCorrect hm I
  have hmwis := mwis_correspondence_closed (qapCompiled hm I) (qapCircuit_isClosed hm I)
    hcorr (exists_validAssignment_qapCircuit hm I) hδ
  have henc := qapCircuit_encodes_canonicalQAP hm I
  constructor
  · intro S hS
    have hopt : IsOptimalCBOP (qapCircuit hm I).toCBOP
        ((qapCompiled hm I).graphWireAssignment S) := hmwis.1 hS
    exact (henc.isOptimalCBOP_iff (isOptimalCBOP_iff.mp hopt).1).mp hopt
  · intro a ha
    obtain ⟨x, hxopt, hxa⟩ := henc.surjOn_optimal ha
    obtain ⟨S, hSmwis, hSx⟩ := hmwis.2 hxopt
    exact ⟨S, hSmwis, by dsimp [qapGraphAssignment]; rw [hSx]; exact hxa⟩

end Papers.arxiv_2505_00182

end
