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

public import Papers.arxiv_2505_00182.QAPCircuit

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Grid Region Classifications and Valid Assignment Construction for `qapCircuit`

This module provides closed-form evaluations of `qapClassify` across all regions of `qapCircuit`
(row `0` `C_AND` chain, column `m` `C_OR` chain, left bus, vertical/horizontal crossing-lattice
segments, and coordinate inversion lemmas), together with variable extraction `qapExtract` and
the explicit valid circuit assignment construction `qapValidAssignOfReduced`.

## Main definitions

- `qapExtract`: extracts the `m × m` reduced QAP assignment from the top variable-cap wires.
- `rowHasOne`: indicates whether row `x` of `b : Fin m × Fin m → Bool` contains a `true`.
- `qapHorizVal`, `qapVertVal`, `qapEdgeVal`, `qapValidAssignOfReduced`: explicit wire assignment
  of `qapCircuit hm I` induced by any `b : Fin m × Fin m → Bool`.

## Main results

- `qapCell_vert_segment` and `qapCell_horiz_segment`: uniform validity/wire properties along every
  vertical and horizontal variable wire in the crossing lattice.
- `qapValidAssignOfReduced_isValid`: every `IsValidReducedQAP b` induces a valid circuit
  assignment of `qapCircuit hm I` inverting `qapExtract`.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Explicit `qapClassify` Evaluations Across All Grid Regions -/

theorem qapClassify_row0_turn12 {m : ℕ} (hm : 1 ≤ m) :
    qapClassify hm (0, 0) = some .turn12 := by
  rw [qapClassify_row0_eq]; simp

theorem qapClassify_row0_and00 {m : ℕ} (hm : 1 ≤ m) {c : ℤ} (hc1 : 1 ≤ c) (hcm : c < (m : ℤ)) :
    qapClassify hm (c, 0) = some .and00 := by
  have hc0 : c ≠ 0 := by omega
  rw [qapClassify_row0_eq]; simp [hc0, hc1, hcm]

theorem qapClassify_row0_varCap3 {m : ℕ} (hm : 1 ≤ m) :
    qapClassify hm ((m : ℤ), 0) = some .varCap3 := by
  have hm0 : m ≠ 0 := by omega
  rw [qapClassify_row0_eq]; simp [hm0]

theorem qapClassify_colM_turn23 {m : ℕ} (hm : 1 ≤ m) (x : Fin m) :
    qapClassify hm ((m : ℤ), qapSpRow m x) = some .turn23 := by
  rw [qapClassify_colM_eq hm (qapSpRow_bounds x), qapSpRow_mod]; simp

theorem qapClassify_colM_turn14 {m : ℕ} (hm : 1 ≤ m) (x : Fin m) :
    qapClassify hm ((m : ℤ), qapRow m x ⟨0, hm⟩) = some .turn14 := by
  have hm0 : m ≠ 0 := by omega
  rw [qapClassify_colM_eq hm (qapRow_bounds x ⟨0, hm⟩), qapRow_mod]
  simp [hm0]

theorem qapClassify_colM_or11 {m : ℕ} (hm : 1 ≤ m) (x i : Fin m) (hi : 0 < i.1) :
    qapClassify hm ((m : ℤ), qapRow m x i) = some .or11 := by
  have hne0 : (m : ℤ) - (i : ℤ) ≠ 0 := by omega
  have hnem : (m : ℤ) - (i : ℤ) ≠ (m : ℤ) := by omega
  rw [qapClassify_colM_eq hm (qapRow_bounds x i), qapRow_mod]
  simp [hne0, hnem]

theorem qapClassify_bus_wireH {m : ℕ} (hm : 1 ≤ m) (x : Fin m) {c : ℤ}
    (hc1 : qapBusCol m x < c) (hc2 : c < (m : ℤ)) :
    qapClassify hm (c, qapSpRow m x) = some .wireH := by
  have hc0 : 0 ≤ c := by rw [qapBusCol_eq] at hc1; omega
  have hgt : 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1) < qapSpRow m x := by
    rw [qapSpRow_eq]; rw [qapBusCol_eq] at hc1; nlinarith
  have hnotlt : ¬ (qapSpRow m x < 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1)) := by omega
  have hnoteq : qapSpRow m x ≠ 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1) := by omega
  rw [qapClassify_bus_eq hm (qapSpRow_bounds x) ⟨hc0, hc2⟩, qapSpRow_mod]
  simp [hnotlt, hnoteq]

theorem qapClassify_bus_turn14 {m : ℕ} (hm : 1 ≤ m) (x : Fin m) :
    qapClassify hm (qapBusCol m x, qapSpRow m x) = some .turn14 := by
  have hc0 : 0 ≤ qapBusCol m x := by rw [qapBusCol_eq]; omega
  have hcm : qapBusCol m x < (m : ℤ) := by rw [qapBusCol_eq]; omega
  have heq : qapSpRow m x = 1 + ((m : ℤ) - 1 - qapBusCol m x) * ((m : ℤ) + 1) := by
    rw [qapSpRow_eq, qapBusCol_eq]; ring
  rw [qapClassify_bus_eq hm (qapSpRow_bounds x) ⟨hc0, hcm⟩]
  simp [heq]

theorem qapClassify_bus_wireV {m : ℕ} (hm : 1 ≤ m) (x : Fin m) {r : ℤ}
    (hr1 : 1 ≤ r) (hr2 : r < qapSpRow m x) :
    qapClassify hm (qapBusCol m x, r) = some .wireV := by
  have hrb := qapSpRow_bounds x
  have hc0 : 0 ≤ qapBusCol m x := by rw [qapBusCol_eq]; omega
  have hcm : qapBusCol m x < (m : ℤ) := by rw [qapBusCol_eq]; omega
  have hlt : r < 1 + ((m : ℤ) - 1 - qapBusCol m x) * ((m : ℤ) + 1) := by
    rw [qapSpRow_eq] at hr2; rw [qapBusCol_eq]; linarith
  rw [qapClassify_bus_eq hm ⟨hr1, by omega⟩ ⟨hc0, hcm⟩]
  simp [hlt]

/-! ### Uniform Lattice Segment Properties & Inversion Lemmas -/

private theorem int_div_mod_decomp {a b : ℤ} (hb : 0 < b) :
    b * (a / b) + a % b = a ∧ 0 ≤ a % b ∧ a % b < b :=
  ⟨by linarith [Int.emod_add_mul_ediv a b], Int.emod_nonneg a (ne_of_gt hb),
    Int.emod_lt_of_pos a hb⟩

theorem exists_qapCol_of_lat {m : ℕ} (hm : 1 ≤ m) {c : ℤ}
    (hc : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)) :
    ∃ x i : Fin m, c = qapCol m x i := by
  have hmpos : (0 : ℤ) < (m : ℤ) := by omega
  have hcm := int_div_mod_decomp (a := c - ((m : ℤ) + 1)) hmpos
  have hx0 : 0 ≤ (c - ((m : ℤ) + 1)) / (m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
  have hxlt : (c - ((m : ℤ) + 1)) / (m : ℤ) < (m : ℤ) := qapDiv_lt_of_le_mul (by nlinarith) hmpos
  refine ⟨⟨((c - ((m : ℤ) + 1)) / (m : ℤ)).toNat, by omega⟩,
    ⟨((c - ((m : ℤ) + 1)) % (m : ℤ)).toNat, by omega⟩, ?_⟩
  rw [qapCol_eq]
  have h1 : (((c - ((m : ℤ) + 1)) / (m : ℤ)).toNat : ℤ) = (c - ((m : ℤ) + 1)) / (m : ℤ) := by omega
  have h2 : (((c - ((m : ℤ) + 1)) % (m : ℤ)).toNat : ℤ) = (c - ((m : ℤ) + 1)) % (m : ℤ) := by omega
  dsimp only; rw [h1, h2]; linarith [hcm.1]

theorem exists_qapSpRow_or_qapRow {m : ℕ} (hm : 1 ≤ m) {r : ℤ}
    (hr : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)) :
    (∃ y : Fin m, r = qapSpRow m y) ∨ (∃ y j : Fin m, r = qapRow m y j) := by
  have hmp : (0 : ℤ) < (m : ℤ) + 1 := by omega
  have hrm := int_div_mod_decomp (a := r - 1) hmp
  have hy0 : 0 ≤ (r - 1) / ((m : ℤ) + 1) := Int.ediv_nonneg (by omega) (by omega)
  have hylt : (r - 1) / ((m : ℤ) + 1) < (m : ℤ) := qapDiv_lt_of_le_mul (by omega) hmp
  let y : Fin m := ⟨((r - 1) / ((m : ℤ) + 1)).toNat, by omega⟩
  have hy_eq : (y : ℤ) = (r - 1) / ((m : ℤ) + 1) := by dsimp only [y]; omega
  by_cases hd0 : (r - 1) % ((m : ℤ) + 1) = 0
  · left; refine ⟨y, ?_⟩; rw [qapSpRow_eq, hy_eq]; linarith [hrm.1]
  · right; let j : Fin m := ⟨((m : ℤ) - (r - 1) % ((m : ℤ) + 1)).toNat, by omega⟩
    have hj_eq : (j : ℤ) = (m : ℤ) - (r - 1) % ((m : ℤ) + 1) := by dsimp only [j]; omega
    refine ⟨y, j, ?_⟩; rw [qapRow_eq, hy_eq, hj_eq]; linarith [hrm.1]

/-- Every cell strictly above `(qapCol m x i, qapRow m x i)` and strictly below `qapTopRow m`
lies in `qapCells hm`, carries both `.top` and `.bottom` wires, and enforces `top = bottom`. -/
theorem qapCell_vert_segment {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (x i : Fin m) {r : ℤ}
    (hr1 : qapRow m x i < r) (hr2 : r < qapTopRow m) :
    let p : ℤ × ℤ := (qapCol m x i, r)
    p ∈ (qapCircuit hm I).cells ∧
    Edge.top ∈ ((qapCircuit hm I).tile p).wires ∧
    Edge.bottom ∈ ((qapCircuit hm I).tile p).wires ∧
    (∀ a : Edge → Bool, ((qapCircuit hm I).tile p).valid a → a .top = a .bottom) := by
  have hrb := qapRow_bounds x i
  have hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1) := by rw [qapTopRow_eq] at hr2; omega
  have htag_ok : ∀ t : QAPTileTag m, qapClassify hm (qapCol m x i, r) = some t →
      (t = .wireV ∨
        (∃ x' i' y' j' hxy hij, t = .xingBias x' i' y' j' hxy hij) ∨
        (∃ x' y' hxy i', t = .xing11Restr x' y' hxy i')) →
      (qapCol m x i, r) ∈ (qapCircuit hm I).cells ∧
      Edge.top ∈ ((qapCircuit hm I).tile (qapCol m x i, r)).wires ∧
      Edge.bottom ∈ ((qapCircuit hm I).tile (qapCol m x i, r)).wires ∧
      (∀ a : Edge → Bool, ((qapCircuit hm I).tile (qapCol m x i, r)).valid a →
        a .top = a .bottom) := by
    intro t ht hcase
    refine ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, ht]; rfl, ?_, ?_, ?_⟩
    · rw [qapCircuit_tile_of_some hm I ht]
      rcases hcase with rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
    · rw [qapCircuit_tile_of_some hm I ht]
      rcases hcase with rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
    · intro a ha; rw [qapCircuit_tile_of_some hm I ht] at ha
      rcases hcase with rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact ha
      · exact ha.2
      · exact ha.2.1
  rcases exists_qapSpRow_or_qapRow hm hrMid with ⟨y, rfl⟩ | ⟨y, j, rfl⟩
  · have hxy : x < y := by
      rw [qapRow_eq, qapSpRow_eq] at hr1
      have : (x : ℤ) < (y : ℤ) := by nlinarith [i.isLt]
      exact Fin.lt_def.mpr (by omega)
    exact htag_ok .wireV (by rw [qapClassify_lat_spRow]; simp [hxy]) (Or.inl rfl)
  · have hxy_le : (x : ℤ) ≤ (y : ℤ) := by
      rw [qapRow_eq, qapRow_eq] at hr1
      by_contra hgt; push Not at hgt
      have h1 : (y : ℤ) + 1 ≤ (x : ℤ) := by omega
      nlinarith [i.isLt, j.isLt]
    rcases lt_or_eq_of_le hxy_le with hxlt | hxeq
    · have hxy : x < y := Fin.lt_def.mpr (by omega)
      by_cases hij : i = j
      · exact htag_ok (.xing11Restr x y hxy i) (by rw [qapClassify_lat_row]; simp [hxy, hij])
          (Or.inr (Or.inr ⟨x, y, hxy, i, rfl⟩))
      · exact htag_ok (.xingBias x i y j hxy hij) (by rw [qapClassify_lat_row]; simp [hxy, hij])
          (Or.inr (Or.inl ⟨x, i, y, j, hxy, hij, rfl⟩))
    · have hxye : x = y := Fin.ext (by omega)
      have hjlt : j < i := by
        rw [qapRow_eq, qapRow_eq, hxeq] at hr1; exact Fin.lt_def.mpr (by omega)
      exact htag_ok .wireV (by rw [qapClassify_lat_row]; simp [hxye, hjlt]) (Or.inl rfl)

/-- Every cell strictly left of `(qapCol m x i, qapRow m x i)` down to column `m + 1` lies in
`qapCells hm`, carries both `.right` and `.left` wires, and enforces `right = left`. -/
theorem qapCell_horiz_segment {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (x i : Fin m) {c : ℤ}
    (hc1 : (m : ℤ) + 1 ≤ c) (hc2 : c < qapCol m x i) :
    let p : ℤ × ℤ := (c, qapRow m x i)
    p ∈ (qapCircuit hm I).cells ∧
    Edge.right ∈ ((qapCircuit hm I).tile p).wires ∧
    Edge.left ∈ ((qapCircuit hm I).tile p).wires ∧
    (∀ a : Edge → Bool, ((qapCircuit hm I).tile p).valid a → a .right = a .left) := by
  have hcb := qapCol_bounds x i
  obtain ⟨u, k, rfl⟩ := exists_qapCol_of_lat hm ⟨hc1, by omega⟩
  have htag_ok : ∀ t : QAPTileTag m, qapClassify hm (qapCol m u k, qapRow m x i) = some t →
      (t = .wireH ∨
        (∃ x' i' y' j' hxy hij, t = .xingBias x' i' y' j' hxy hij) ∨
        (∃ x' y' hxy i', t = .xing11Restr x' y' hxy i')) →
      (qapCol m u k, qapRow m x i) ∈ (qapCircuit hm I).cells ∧
      Edge.right ∈ ((qapCircuit hm I).tile (qapCol m u k, qapRow m x i)).wires ∧
      Edge.left ∈ ((qapCircuit hm I).tile (qapCol m u k, qapRow m x i)).wires ∧
      (∀ a : Edge → Bool, ((qapCircuit hm I).tile (qapCol m u k, qapRow m x i)).valid a →
        a .right = a .left) := by
    intro t ht hcase
    refine ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, ht]; rfl, ?_, ?_, ?_⟩
    · rw [qapCircuit_tile_of_some hm I ht]
      rcases hcase with rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
    · rw [qapCircuit_tile_of_some hm I ht]
      rcases hcase with rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
    · intro a ha; rw [qapCircuit_tile_of_some hm I ht] at ha
      rcases hcase with rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact ha
      · exact ha.1
      · exact ha.1
  have hulex : (u : ℤ) ≤ (x : ℤ) := by
    rw [qapCol_eq, qapCol_eq] at hc2
    by_contra hgt; push Not at hgt
    have h1 : (x : ℤ) + 1 ≤ (u : ℤ) := by omega
    nlinarith [i.isLt, k.isLt]
  rcases lt_or_eq_of_le hulex with hult | hueq
  · have hux : u < x := Fin.lt_def.mpr (by omega)
    by_cases hki : k = i
    · exact htag_ok (.xing11Restr u x hux k) (by rw [qapClassify_lat_row]; simp [hux, hki])
        (Or.inr (Or.inr ⟨u, x, hux, k, rfl⟩))
    · exact htag_ok (.xingBias u k x i hux hki) (by rw [qapClassify_lat_row]; simp [hux, hki])
        (Or.inr (Or.inl ⟨u, k, x, i, hux, hki, rfl⟩))
  · have huxe : u = x := Fin.ext (by omega)
    have hklt : k < i := by
      rw [qapCol_eq, qapCol_eq, hueq] at hc2; exact Fin.lt_def.mpr (by omega)
    have hnotilt : ¬ i < k := by omega
    have hnotieq : i ≠ k := ne_of_gt hklt
    exact htag_ok .wireH (by rw [qapClassify_lat_row]; simp [huxe, hnotilt, hnotieq]) (Or.inl rfl)

/-- If `qapClassify hm p = some (.varBias x i)`, then `p = (qapCol m x i, qapTopRow m)`. -/
theorem eq_of_qapClassify_varBias {m : ℕ} (hm : 1 ≤ m) {p : ℤ × ℤ} {x i : Fin m}
    (h : qapClassify hm p = some (.varBias x i)) :
    p = (qapCol m x i, qapTopRow m) := by
  rcases p with ⟨c, r⟩
  by_cases hr0 : r = 0
  · subst hr0; rw [qapClassify_row0_eq] at h; split_ifs at h <;> cases h
  · by_cases hrTop : r = qapTopRow m
    · subst hrTop
      by_cases hc : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
      · obtain ⟨x', i', rfl⟩ := exists_qapCol_of_lat hm hc
        rw [qapClassify_varBias] at h; cases h; rfl
      · rw [qapClassify_topRow_of_not_lat hm hc] at h; cases h
    · by_cases hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)
      · by_cases hcBus : 0 ≤ c ∧ c < (m : ℤ)
        · rw [qapClassify_bus_eq hm hrMid hcBus] at h; split_ifs at h <;> cases h
        · by_cases hcOR : c = (m : ℤ)
          · subst hcOR; rw [qapClassify_colM_eq hm hrMid] at h; split_ifs at h <;> cases h
          · by_cases hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
            · obtain ⟨x', i', rfl⟩ := exists_qapCol_of_lat hm hcLat
              rcases exists_qapSpRow_or_qapRow hm hrMid with ⟨y', rfl⟩ | ⟨y', j', rfl⟩
              · rw [qapClassify_lat_spRow] at h; split_ifs at h; cases h
              · rw [qapClassify_lat_row] at h; split_ifs at h <;> cases h
            · rw [qapClassify_none_of_col_out hm hrMid hcBus hcOR hcLat] at h; cases h
      · rw [qapClassify_none_of_row_out hm hr0 hrTop hrMid] at h; cases h

/-- If `qapClassify hm p = some (.xingBias x i y j hxy hij)`, then
`p = (qapCol m x i, qapRow m y j)`. -/
theorem eq_of_qapClassify_xingBias {m : ℕ} (hm : 1 ≤ m) {p : ℤ × ℤ} {x i y j : Fin m}
    {hxy : x < y} {hij : i ≠ j} (h : qapClassify hm p = some (.xingBias x i y j hxy hij)) :
    p = (qapCol m x i, qapRow m y j) := by
  rcases p with ⟨c, r⟩
  by_cases hr0 : r = 0
  · subst hr0; rw [qapClassify_row0_eq] at h; split_ifs at h <;> cases h
  · by_cases hrTop : r = qapTopRow m
    · subst hrTop
      by_cases hc : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
      · obtain ⟨x', i', rfl⟩ := exists_qapCol_of_lat hm hc
        rw [qapClassify_varBias] at h; cases h
      · rw [qapClassify_topRow_of_not_lat hm hc] at h; cases h
    · by_cases hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)
      · by_cases hcBus : 0 ≤ c ∧ c < (m : ℤ)
        · rw [qapClassify_bus_eq hm hrMid hcBus] at h; split_ifs at h <;> cases h
        · by_cases hcOR : c = (m : ℤ)
          · subst hcOR; rw [qapClassify_colM_eq hm hrMid] at h; split_ifs at h <;> cases h
          · by_cases hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
            · obtain ⟨x', i', rfl⟩ := exists_qapCol_of_lat hm hcLat
              rcases exists_qapSpRow_or_qapRow hm hrMid with ⟨y', rfl⟩ | ⟨y', j', rfl⟩
              · rw [qapClassify_lat_spRow] at h; split_ifs at h; cases h
              · rw [qapClassify_lat_row] at h; split_ifs at h <;> cases h; rfl
            · rw [qapClassify_none_of_col_out hm hrMid hcBus hcOR hcLat] at h; cases h
      · rw [qapClassify_none_of_row_out hm hr0 hrTop hrMid] at h; cases h

theorem qapCol_inj {m : ℕ} {x₁ i₁ x₂ i₂ : Fin m} (h : qapCol m x₁ i₁ = qapCol m x₂ i₂) :
    x₁ = x₂ ∧ i₁ = i₂ := by
  have hx : (x₁ : ℤ) = (x₂ : ℤ) := by
    rw [← qapCol_div x₁ i₁, ← qapCol_div x₂ i₂, h]
  have hi : (i₁ : ℤ) = (i₂ : ℤ) := by
    rw [← qapCol_mod x₁ i₁, ← qapCol_mod x₂ i₂, h]
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem qapRow_inj {m : ℕ} {x₁ i₁ x₂ i₂ : Fin m} (h : qapRow m x₁ i₁ = qapRow m x₂ i₂) :
    x₁ = x₂ ∧ i₁ = i₂ := by
  have hx : (x₁ : ℤ) = (x₂ : ℤ) := by
    rw [← qapRow_div x₁ i₁, ← qapRow_div x₂ i₂, h]
  have hi : (m : ℤ) - (i₁ : ℤ) = (m : ℤ) - (i₂ : ℤ) := by
    rw [← qapRow_mod x₁ i₁, ← qapRow_mod x₂ i₂, h]
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-! ### Variable Extraction and Explicit Valid Assignment Construction -/

/-- Extract the `m × m` reduced QAP binary assignment `π_{xi}` from the top variable-cap wires of
`qapCircuit hm I`. -/
@[expose]
def qapExtract {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (a : WireId (qapCircuit hm I) → Bool) : Fin m × Fin m → Bool :=
  fun xi ↦
    a ⟨((qapCol m xi.1 xi.2, qapTopRow m), .bottom),
      by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_varBias]; rfl,
      by rw [qapCircuit_tile_of_some hm I (qapClassify_varBias hm xi.1 xi.2)]; simp⟩

theorem qapExtract_apply {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (a : WireId (qapCircuit hm I) → Bool) (x i : Fin m) :
    qapExtract hm I a (x, i) =
      a ⟨((qapCol m x i, qapTopRow m), .bottom),
        by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_varBias]; rfl,
        by rw [qapCircuit_tile_of_some hm I (qapClassify_varBias hm x i)]; simp⟩ := rfl

/-- Whether row `x` of `b : Fin m × Fin m → Bool` contains at least one `true`. -/
@[expose]
def rowHasOne {m : ℕ} (b : Fin m × Fin m → Bool) (x : Fin m) : Bool :=
  decide (∃ i : Fin m, b (x, i) = true)

theorem rowHasOne_eq_decide {m : ℕ} (b : Fin m × Fin m → Bool) (x : Fin m) :
    rowHasOne b x = decide (∃ i : Fin m, b (x, i) = true) := rfl

/-- Horizontal (`.right`) edge value at cell `(c, r)` determined by `b : Fin m × Fin m → Bool`. -/
@[expose]
def qapHorizVal {m : ℕ} (hm : 1 ≤ m) (b : Fin m × Fin m → Bool) (c r : ℤ) : Bool :=
  if r = 0 then
    decide (∀ x : Fin m, (m : ℤ) - 1 - c ≤ (x : ℤ) → rowHasOne b x = true)
  else if hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1) then
    have hmp : (0 : ℤ) < (m : ℤ) + 1 := by omega
    let yVal := (r - 1) / ((m : ℤ) + 1)
    let dVal := (r - 1) % ((m : ℤ) + 1)
    have hy0 : 0 ≤ yVal := Int.ediv_nonneg (by omega) (by omega)
    have hylt : yVal < (m : ℤ) := qapDiv_lt_of_le_mul (by omega) hmp
    have hd0 : 0 ≤ dVal := Int.emod_nonneg _ (ne_of_gt hmp)
    have hdlt : dVal < (m : ℤ) + 1 := Int.emod_lt_of_pos _ hmp
    let y : Fin m := ⟨yVal.toNat, by omega⟩
    if hd0eq : dVal = 0 then rowHasOne b y
    else b (y, ⟨((m : ℤ) - dVal).toNat, by omega⟩)
  else false

/-- Vertical (`.top`) edge value at cell `(c, r)` determined by `b : Fin m × Fin m → Bool`. -/
@[expose]
def qapVertVal {m : ℕ} (hm : 1 ≤ m) (b : Fin m × Fin m → Bool) (c r : ℤ) : Bool :=
  if hcBus : 0 ≤ c ∧ c < (m : ℤ) then
    rowHasOne b ⟨((m : ℤ) - 1 - c).toNat, by omega⟩
  else if hcOR : c = (m : ℤ) then
    if hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1) then
      have hmp : (0 : ℤ) < (m : ℤ) + 1 := by omega
      let yVal := (r - 1) / ((m : ℤ) + 1)
      let dVal := (r - 1) % ((m : ℤ) + 1)
      have hy0 : 0 ≤ yVal := Int.ediv_nonneg (by omega) (by omega)
      have hylt : yVal < (m : ℤ) := qapDiv_lt_of_le_mul (by omega) hmp
      let y : Fin m := ⟨yVal.toNat, by omega⟩
      decide (∃ k : Fin m, (k : ℤ) < (m : ℤ) - dVal ∧ b (y, k) = true)
    else false
  else if hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ) then
    have hmpos : (0 : ℤ) < (m : ℤ) := by omega
    let xVal := (c - ((m : ℤ) + 1)) / (m : ℤ)
    let iVal := (c - ((m : ℤ) + 1)) % (m : ℤ)
    have hx0 : 0 ≤ xVal := Int.ediv_nonneg (by omega) (by omega)
    have hxlt : xVal < (m : ℤ) := qapDiv_lt_of_le_mul (by nlinarith) hmpos
    have hi0 : 0 ≤ iVal := Int.emod_nonneg _ (ne_of_gt hmpos)
    have hilt : iVal < (m : ℤ) := Int.emod_lt_of_pos _ hmpos
    b (⟨xVal.toNat, by omega⟩, ⟨iVal.toNat, by omega⟩)
  else false

/-- Edge value at `(p, e)` induced by `b : Fin m × Fin m → Bool`; automatically agrees across
every shared grid edge. -/
@[expose]
def qapEdgeVal {m : ℕ} (hm : 1 ≤ m) (b : Fin m × Fin m → Bool) (p : ℤ × ℤ) : Edge → Bool
  | .right => qapHorizVal hm b p.1 p.2
  | .top => qapVertVal hm b p.1 p.2
  | .left => qapHorizVal hm b (p.1 - 1) p.2
  | .bottom => qapVertVal hm b p.1 (p.2 - 1)

theorem qapEdgeVal_neighbor_opp {m : ℕ} (hm : 1 ≤ m) (b : Fin m × Fin m → Bool)
    (p : ℤ × ℤ) (e : Edge) :
    qapEdgeVal hm b (Edge.neighbor p e) e.opp = qapEdgeVal hm b p e := by
  rcases p with ⟨c, r⟩
  cases e <;> simp [qapEdgeVal, sub_eq_add_neg]

/-- Wire assignment of `qapCircuit hm I` induced by `b : Fin m × Fin m → Bool`. -/
@[expose]
def qapValidAssignOfReduced {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (b : Fin m × Fin m → Bool) : WireId (qapCircuit hm I) → Bool :=
  fun w ↦ qapEdgeVal hm b w.1.1 w.1.2

theorem qapExtract_qapValidAssignOfReduced {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (b : Fin m × Fin m → Bool) :
    qapExtract hm I (qapValidAssignOfReduced hm I b) = b := by
  ext ⟨x, i⟩
  have hcb := qapCol_bounds x i
  have hnotBus : ¬ (0 ≤ qapCol m x i ∧ qapCol m x i < (m : ℤ)) := by omega
  have hnotOR : qapCol m x i ≠ (m : ℤ) := by omega
  simp only [qapExtract, qapValidAssignOfReduced, qapEdgeVal, qapVertVal, hnotBus, hnotOR,
    hcb.1, hcb.2, and_self, ↓reduceDIte, qapCol_div, qapCol_mod, Int.toNat_natCast, Fin.eta]

private theorem atMostOne_zero_row_of_valid {m : ℕ} {b : Fin m × Fin m → Bool}
    (hb : IsValidReducedQAP b) {x y : Fin m}
    (hx : rowHasOne b x = false) (hy : rowHasOne b y = false) :
    x = y := by
  by_contra hne
  have hrow_eq : ∀ u : Fin m, ∑ i : Fin m, boolToNat (b (u, i)) ≤
      if u = x ∨ u = y then 0 else 1 := by
    intro u
    by_cases hux : u = x
    · subst hux
      simp only [true_or, ↓reduceIte]
      have h0 : ∀ i : Fin m, b (u, i) = false := by
        intro i; cases h : b (u, i)
        · rfl
        · exfalso
          have : rowHasOne b u = true := by simp only [rowHasOne, decide_eq_true_eq]; exact ⟨i, h⟩
          exact absurd (hx.symm.trans this) (by decide)
      simp [h0]
    · by_cases huy : u = y
      · subst huy
        simp only [hux, or_true, ↓reduceIte]
        have h0 : ∀ i : Fin m, b (u, i) = false := by
          intro i; cases h : b (u, i)
          · rfl
          · exfalso
            have : rowHasOne b u = true := by simp only [rowHasOne, decide_eq_true_eq]; exact ⟨i, h⟩
            exact absurd (hy.symm.trans this) (by decide)
        simp [h0]
      · simp only [hux, huy, or_self, ↓reduceIte]
        exact hb.1 u
  have hle : (∑ u : Fin m, ∑ i : Fin m, boolToNat (b (u, i))) ≤
      ∑ u : Fin m, (if u = x ∨ u = y then (0 : ℕ) else 1) :=
    Finset.sum_le_sum fun u _ ↦ hrow_eq u
  have hcard : ∑ u : Fin m, (if u = x ∨ u = y then (0 : ℕ) else 1) = m - 2 := by
    have h1 : (∑ u : Fin m, (if u = x ∨ u = y then (0 : ℕ) else 1)) +
        (∑ u : Fin m, (if u = x ∨ u = y then (1 : ℕ) else 0)) = m := by
      rw [← Finset.sum_add_distrib]
      have : ∀ u : Fin m, (if u = x ∨ u = y then (0 : ℕ) else 1) +
          (if u = x ∨ u = y then (1 : ℕ) else 0) = 1 := by
        intro u; split_ifs <;> rfl
      simp [this]
    have h2 : ∑ u : Fin m, (if u = x ∨ u = y then (1 : ℕ) else 0) = 2 := by
      have : Finset.univ.filter (fun u : Fin m ↦ u = x ∨ u = y) = {x, y} := by
        ext u; simp
      rw [← Finset.card_filter, this, Finset.card_pair hne]
    omega
  have hge := hb.2.2
  have hm2 : 2 ≤ m := by
    have : ({x, y} : Finset (Fin m)).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    rw [Finset.card_pair hne, Fintype.card_fin] at this
    exact this
  omega

/-- For any `IsValidReducedQAP b`, `qapValidAssignOfReduced hm I b` is a valid assignment of
`qapCircuit hm I`. -/
theorem qapValidAssignOfReduced_isValid {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {b : Fin m × Fin m → Bool} (hb : IsValidReducedQAP b) :
    (qapCircuit hm I).IsValidAssignment (qapValidAssignOfReduced hm I b) := by
  rw [WeightedCircuit.isValidAssignment_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp e he hq ↦ (qapEdgeVal_neighbor_opp hm b p e).symm⟩
  have hcongr : ∀ (T : CircuitTile), T = (qapCircuit hm I).tile p →
      (T.valid (qapEdgeVal hm b p)) →
      ((qapCircuit hm I).tile p).valid ((qapCircuit hm I).tileEval
        (qapValidAssignOfReduced hm I b) p hp) := by
    intro T hT hval
    rw [← hT]
    refine (T.valid_congr _ _ fun e he ↦ ?_).mpr hval
    rw [WeightedCircuit.tileEval_of_mem _ _ hp (by rwa [← hT])]
    rfl
  rcases p with ⟨c, r⟩
  have hsome : (qapClassify hm (c, r)).isSome := by
    rwa [qapCircuit_cells_eq, mem_qapCells_iff] at hp
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hc0 : c = 0
    · subst hc0
      have hcl := qapClassify_row0_turn12 hm
      refine hcongr turn12Tile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
      change qapHorizVal hm b 0 0 = qapVertVal hm b 0 0
      have h0 : 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < (m : ℤ) := ⟨le_refl 0, by omega⟩
      simp only [qapHorizVal, qapVertVal, ↓reduceIte, h0, and_self, ↓reduceDIte]
      let xm : Fin m := ⟨((m : ℤ) - 1 - 0).toNat, by omega⟩
      have hiff : (∀ x : Fin m, (m : ℤ) - 1 - 0 ≤ (x : ℤ) → rowHasOne b x = true) ↔
          rowHasOne b xm = true := by
        constructor
        · intro h; exact h xm (by dsimp [xm]; omega)
        · intro h x hx; have : x = xm := Fin.ext (by dsimp [xm]; omega); rwa [this]
      change decide (∀ x : Fin m, (m : ℤ) - 1 - 0 ≤ (x : ℤ) → rowHasOne b x = true) =
        rowHasOne b xm
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact hiff
    · by_cases hcand : 1 ≤ c ∧ c < (m : ℤ)
      · have hcl := qapClassify_row0_and00 hm hcand.1 hcand.2
        refine hcongr and00Tile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
        change (qapVertVal hm b c 0 = true ∨ qapHorizVal hm b (c - 1) 0 = true) ∧
          qapHorizVal hm b c 0 = (qapVertVal hm b c 0 && qapHorizVal hm b (c - 1) 0)
        have hbus : 0 ≤ c ∧ c < (m : ℤ) := ⟨by omega, hcand.2⟩
        simp only [qapHorizVal, qapVertVal, ↓reduceIte, hbus, and_self, ↓reduceDIte]
        let xc : Fin m := ⟨((m : ℤ) - 1 - c).toNat, by omega⟩
        constructor
        · by_cases h1 : rowHasOne b xc = true
          · exact Or.inl h1
          · right
            have hf : rowHasOne b xc = false := by cases h : rowHasOne b xc <;> simp_all
            simp only [decide_eq_true_eq]
            intro x hx
            cases hxr : rowHasOne b x
            · exfalso
              have heq := atMostOne_zero_row_of_valid hb hf hxr
              have := congrArg Fin.val heq; dsimp [xc] at this; omega
            · rfl
        · have hiff : (∀ x : Fin m, (m : ℤ) - 1 - c ≤ (x : ℤ) → rowHasOne b x = true) ↔
              (rowHasOne b xc = true ∧
                ∀ x : Fin m, (m : ℤ) - 1 - (c - 1) ≤ (x : ℤ) → rowHasOne b x = true) := by
            constructor
            · intro h; exact ⟨h xc (by dsimp [xc]; omega), fun x hx ↦ h x (by omega)⟩
            · rintro ⟨h1, h2⟩ x hx
              by_cases heq : (x : ℤ) = (m : ℤ) - 1 - c
              · have : x = xc := Fin.ext (by dsimp [xc]; omega); rwa [this]
              · exact h2 x (by omega)
          change decide (∀ x : Fin m, (m : ℤ) - 1 - c ≤ (x : ℤ) → rowHasOne b x = true) =
            (rowHasOne b xc &&
              decide (∀ x : Fin m, (m : ℤ) - 1 - (c - 1) ≤ (x : ℤ) → rowHasOne b x = true))
          rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
          exact hiff
      · by_cases hcm : c = (m : ℤ)
        · subst hcm
          have hcl := qapClassify_row0_varCap3 hm
          refine hcongr varCap3Tile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) trivial
        · rw [qapClassify_row0_eq] at hsome
          simp [hc0, hcand, hcm] at hsome
  · by_cases hrTop : r = qapTopRow m
    · subst hrTop
      by_cases hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
      · obtain ⟨x, i, rfl⟩ := exists_qapCol_of_lat hm hcLat
        have hcl : qapClassify hm (qapCol m x i, qapTopRow m) = some (.varBias x i) :=
          qapClassify_varBias hm x i
        refine hcongr (varBiasTile (reducedLinearWeight I x i))
          (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) trivial
      · rw [qapClassify_topRow_of_not_lat hm hcLat] at hsome
        simp at hsome
    · by_cases hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)
      · have hmp : (0 : ℤ) < (m : ℤ) + 1 := by omega
        have hrm := int_div_mod_decomp (a := r - 1) hmp
        have hy0 : 0 ≤ (r - 1) / ((m : ℤ) + 1) := Int.ediv_nonneg (by omega) (by omega)
        have hylt : (r - 1) / ((m : ℤ) + 1) < (m : ℤ) := qapDiv_lt_of_le_mul (by omega) hmp
        let y : Fin m := ⟨((r - 1) / ((m : ℤ) + 1)).toNat, by omega⟩
        by_cases hcBus : 0 ≤ c ∧ c < (m : ℤ)
        · by_cases hlt : r < 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1)
          · have hcl : qapClassify hm (c, r) = some .wireV := by
              rw [qapClassify_bus_eq hm hrMid hcBus]; simp [hlt]
            refine hcongr wireVTile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
            change qapVertVal hm b c r = qapVertVal hm b c (r - 1)
            simp [qapVertVal, hcBus]
          · by_cases heq : r = 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1)
            · have hcl : qapClassify hm (c, r) = some .turn14 := by
                rw [qapClassify_bus_eq hm hrMid hcBus]; simp [heq]
              refine hcongr turn14Tile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
              change qapHorizVal hm b c r = qapVertVal hm b c (r - 1)
              have hd0 : (r - 1) % ((m : ℤ) + 1) = 0 := by
                rw [heq]
                have : 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1) - 1 =
                    ((m : ℤ) - 1 - c) * ((m : ℤ) + 1) := by ring
                rw [this, Int.mul_emod_left]
              have hyval : (r - 1) / ((m : ℤ) + 1) = (m : ℤ) - 1 - c := by
                rw [heq]
                have : 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1) - 1 =
                    ((m : ℤ) - 1 - c) * ((m : ℤ) + 1) := by ring
                rw [this, Int.mul_ediv_cancel _ (ne_of_gt hmp)]
              simp only [qapHorizVal, qapVertVal, hr0, hrMid, hcBus, and_self, ↓reduceIte,
                ↓reduceDIte, hd0]
              congr 1; ext; dsimp only; omega
            · by_cases hd0 : (r - 1) % ((m : ℤ) + 1) = 0
              · have hcl : qapClassify hm (c, r) = some .wireH := by
                  rw [qapClassify_bus_eq hm hrMid hcBus]; simp [hlt, heq, hd0]
                refine hcongr wireHTile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
                change qapHorizVal hm b c r = qapHorizVal hm b (c - 1) r
                simp [qapHorizVal, hr0, hrMid]
              · exfalso
                rw [qapClassify_bus_eq hm hrMid hcBus] at hsome
                simp [hlt, heq, hd0] at hsome
        · by_cases hcOR : c = (m : ℤ)
          · subst hcOR
            by_cases hd0 : (r - 1) % ((m : ℤ) + 1) = 0
            · have hcl : qapClassify hm ((m : ℤ), r) = some .turn23 := by
                rw [qapClassify_colM_eq hm hrMid]; simp [hd0]
              refine hcongr turn23Tile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
              change qapVertVal hm b (m : ℤ) r = qapHorizVal hm b ((m : ℤ) - 1) r
              simp only [qapVertVal, qapHorizVal, hcBus, hr0, hrMid, and_self, ↓reduceDIte,
                ↓reduceIte, hd0, sub_zero, rowHasOne]
              rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
              exact ⟨fun ⟨k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k, by omega, h⟩⟩
            · by_cases hdm : (r - 1) % ((m : ℤ) + 1) = (m : ℤ)
              · have hm0 : m ≠ 0 := by omega
                have hcl : qapClassify hm ((m : ℤ), r) = some .turn14 := by
                  rw [qapClassify_colM_eq hm hrMid]; simp [hdm, hm0]
                refine hcongr turn14Tile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
                change qapHorizVal hm b (m : ℤ) r = qapVertVal hm b (m : ℤ) (r - 1)
                have hprod_nn : 0 ≤ ((r - 1) / ((m : ℤ) + 1)) * ((m : ℤ) + 1) :=
                  mul_nonneg hy0 (le_of_lt hmp)
                have hr1_mid : 1 ≤ r - 1 ∧ r - 1 ≤ (m : ℤ) * ((m : ℤ) + 1) := by
                  have : r = 1 + ((r - 1) / ((m : ℤ) + 1)) * ((m : ℤ) + 1) + (m : ℤ) := by
                    linarith [hrm.1, hdm]
                  omega
                have hr1_eq : r - 1 - 1 =
                    ((m : ℤ) - 1) + ((r - 1) / ((m : ℤ) + 1)) * ((m : ℤ) + 1) := by
                  linarith [hrm.1, hdm]
                have hdiv1 : (r - 1 - 1) / ((m : ℤ) + 1) = (r - 1) / ((m : ℤ) + 1) := by
                  rw [hr1_eq, Int.add_mul_ediv_right _ _ (ne_of_gt hmp),
                    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
                have hmod1 : (r - 1 - 1) % ((m : ℤ) + 1) = (m : ℤ) - 1 := by
                  rw [hr1_eq, Int.add_mul_emod_self_right,
                    Int.emod_eq_of_lt (by omega) (by omega)]
                simp only [qapHorizVal, qapVertVal, hr0, hrMid, hcBus, hr1_mid, and_self,
                  ↓reduceIte, ↓reduceDIte, hd0]
                simp only [hdiv1, hmod1, hdm, sub_self, Int.toNat_zero]
                rw [Bool.eq_iff_iff, decide_eq_true_iff]
                constructor
                · intro h; exact ⟨⟨0, hm⟩, by simp only [Nat.cast_zero]; omega, h⟩
                · rintro ⟨k, hk, h⟩
                  have hk0 : k = ⟨0, hm⟩ := Fin.ext (by change k.1 = 0; omega)
                  rwa [← hk0]
              · have hcl : qapClassify hm ((m : ℤ), r) = some .or11 := by
                  rw [qapClassify_colM_eq hm hrMid]; simp [hd0, hdm]
                refine hcongr or11Tile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
                change ¬ (qapHorizVal hm b (m : ℤ) r = true ∧ qapVertVal hm b (m : ℤ) r = true) ∧
                  qapVertVal hm b (m : ℤ) (r - 1) =
                    (qapHorizVal hm b (m : ℤ) r || qapVertVal hm b (m : ℤ) r)
                have hprod_nn : 0 ≤ ((r - 1) / ((m : ℤ) + 1)) * ((m : ℤ) + 1) :=
                  mul_nonneg hy0 (le_of_lt hmp)
                have hr1_mid : 1 ≤ r - 1 ∧ r - 1 ≤ (m : ℤ) * ((m : ℤ) + 1) := by
                  have : r = 1 + ((r - 1) / ((m : ℤ) + 1)) * ((m : ℤ) + 1) +
                      (r - 1) % ((m : ℤ) + 1) := by linarith [hrm.1]
                  omega
                have hr1_eq : r - 1 - 1 =
                    ((r - 1) % ((m : ℤ) + 1) - 1) + ((r - 1) / ((m : ℤ) + 1)) * ((m : ℤ) + 1) := by
                  linarith [hrm.1]
                have hdiv1 : (r - 1 - 1) / ((m : ℤ) + 1) = (r - 1) / ((m : ℤ) + 1) := by
                  rw [hr1_eq, Int.add_mul_ediv_right _ _ (ne_of_gt hmp),
                    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
                have hmod1 : (r - 1 - 1) % ((m : ℤ) + 1) = (r - 1) % ((m : ℤ) + 1) - 1 := by
                  rw [hr1_eq, Int.add_mul_emod_self_right,
                    Int.emod_eq_of_lt (by omega) (by omega)]
                simp only [qapHorizVal, qapVertVal, hr0, hrMid, hcBus, hr1_mid, and_self,
                  ↓reduceIte, ↓reduceDIte, hdiv1, hmod1, hd0]
                let i : Fin m := ⟨((m : ℤ) - (r - 1) % ((m : ℤ) + 1)).toNat, by omega⟩
                have hi_val : (i : ℤ) = (m : ℤ) - (r - 1) % ((m : ℤ) + 1) := by dsimp [i]; omega
                constructor
                · rintro ⟨hbi, hprev⟩
                  obtain ⟨k, hklt, hbk⟩ := of_decide_eq_true hprev
                  have heq := hb.toIsPartialPerm.eq_of_row hbi hbk
                  rw [← heq, hi_val] at hklt; omega
                · rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.or_eq_true, decide_eq_true_iff]
                  constructor
                  · rintro ⟨k, hklt, hbk⟩
                    by_cases heq : (k : ℤ) = (m : ℤ) - (r - 1) % ((m : ℤ) + 1)
                    · left; have hki : k = i := Fin.ext (by omega)
                      exact (show b (y, i) = true from hki ▸ hbk)
                    · right; exact ⟨k, by omega, hbk⟩
                  · rintro (h | ⟨k, hklt, hbk⟩)
                    · exact ⟨i, by omega, h⟩
                    · exact ⟨k, by omega, hbk⟩
          · by_cases hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
            · have hmpos : (0 : ℤ) < (m : ℤ) := by omega
              have hcm := int_div_mod_decomp (a := c - ((m : ℤ) + 1)) hmpos
              have hx0 : 0 ≤ (c - ((m : ℤ) + 1)) / (m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
              have hxlt : (c - ((m : ℤ) + 1)) / (m : ℤ) < (m : ℤ) :=
                qapDiv_lt_of_le_mul (by nlinarith) hmpos
              let x : Fin m := ⟨((c - ((m : ℤ) + 1)) / (m : ℤ)).toNat, by omega⟩
              let i : Fin m := ⟨((c - ((m : ℤ) + 1)) % (m : ℤ)).toNat, by omega⟩
              have hce : c = qapCol m x i := by
                rw [qapCol_eq]; dsimp only [x, i]
                have hq : (((c - ((m : ℤ) + 1)) / (m : ℤ)).toNat : ℤ) =
                    (c - ((m : ℤ) + 1)) / (m : ℤ) := by omega
                have hr' : (((c - ((m : ℤ) + 1)) % (m : ℤ)).toNat : ℤ) =
                    (c - ((m : ℤ) + 1)) % (m : ℤ) := by omega
                rw [hq, hr']; linarith [hcm.1]
              have hv_eq : qapVertVal hm b c r = b (x, i) ∧ qapVertVal hm b c (r - 1) = b (x, i) :=
                ⟨by simp only [qapVertVal, hcBus, hcOR, hcLat, and_self, ↓reduceDIte]; rfl,
                 by simp only [qapVertVal, hcBus, hcOR, hcLat, and_self, ↓reduceDIte]; rfl⟩
              by_cases hd0 : (r - 1) % ((m : ℤ) + 1) = 0
              · have hre : r = qapSpRow m y := by
                  rw [qapSpRow_eq]; dsimp only [y]
                  have hq : (((r - 1) / ((m : ℤ) + 1)).toNat : ℤ) =
                      (r - 1) / ((m : ℤ) + 1) := by omega
                  rw [hq]; linarith [hrm.1, hd0]
                have hcl_sp : qapClassify hm (c, r) = if x < y then some .wireV else none := by
                  rw [hce, hre, qapClassify_lat_spRow]
                by_cases hxy : x < y
                · have hcl : qapClassify hm (c, r) = some .wireV := by rw [hcl_sp]; simp [hxy]
                  refine hcongr wireVTile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
                  change qapVertVal hm b c r = qapVertVal hm b c (r - 1)
                  rw [hv_eq.1, hv_eq.2]
                · exfalso
                  rw [hcl_sp] at hsome
                  simp [hxy] at hsome
              · let j : Fin m := ⟨((m : ℤ) - (r - 1) % ((m : ℤ) + 1)).toNat, by omega⟩
                have hre : r = qapRow m y j := by
                  rw [qapRow_eq]; dsimp only [y, j]
                  have hq : (((r - 1) / ((m : ℤ) + 1)).toNat : ℤ) =
                      (r - 1) / ((m : ℤ) + 1) := by omega
                  have hj' : (((m : ℤ) - (r - 1) % ((m : ℤ) + 1)).toNat : ℤ) =
                      (m : ℤ) - (r - 1) % ((m : ℤ) + 1) := by omega
                  rw [hq, hj']; linarith [hrm.1]
                have hh_eq : qapHorizVal hm b c r = b (y, j) ∧
                    qapHorizVal hm b (c - 1) r = b (y, j) := by
                  constructor <;>
                    · simp only [qapHorizVal, hr0, hrMid, and_self, ↓reduceIte, ↓reduceDIte, hd0]
                      rfl
                have hcl_mid :
                    qapClassify hm (c, r) =
                      if hxy : x < y then
                        if hij : i = j then some (.xing11Restr x y hxy i)
                        else some (.xingBias x i y j hxy hij)
                      else if x = y then
                        if j < i then some .wireV
                        else if j = i then some .turn23
                        else some .wireH
                      else none := by
                  rw [hce, hre, qapClassify_lat_row]
                by_cases hxy : x < y
                · by_cases hij : i = j
                  · have hcl : qapClassify hm (c, r) = some (.xing11Restr x y hxy i) := by
                      rw [hcl_mid]; simp [hxy, hij]
                    refine hcongr xing11RestrTile
                      (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
                    change qapHorizVal hm b c r = qapHorizVal hm b (c - 1) r ∧
                      qapVertVal hm b c r = qapVertVal hm b c (r - 1) ∧
                      ¬ (qapHorizVal hm b c r = true ∧ qapVertVal hm b c r = true)
                    rw [hh_eq.1, hh_eq.2, hv_eq.1, hv_eq.2, hij]
                    refine ⟨rfl, rfl, fun ⟨hy1, hx1⟩ ↦ ?_⟩
                    exact (ne_of_lt hxy) (hb.toIsPartialPerm.eq_of_col hx1 hy1)
                  · have hcl : qapClassify hm (c, r) = some (.xingBias x i y j hxy hij) := by
                      rw [hcl_mid]; simp [hxy, hij]
                    refine hcongr (xingBiasTile (reducedQuadWeight I x i y j))
                      (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
                    change qapHorizVal hm b c r = qapHorizVal hm b (c - 1) r ∧
                      qapVertVal hm b c r = qapVertVal hm b c (r - 1)
                    rw [hh_eq.1, hh_eq.2, hv_eq.1, hv_eq.2]; exact ⟨rfl, rfl⟩
                · by_cases hxye : x = y
                  · by_cases hjlt : j < i
                    · have hcl : qapClassify hm (c, r) = some .wireV := by
                        rw [hcl_mid]; simp [hxye, hjlt]
                      refine hcongr wireVTile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
                      change qapVertVal hm b c r = qapVertVal hm b c (r - 1)
                      rw [hv_eq.1, hv_eq.2]
                    · by_cases hjeq : j = i
                      · have hcl : qapClassify hm (c, r) = some .turn23 := by
                          rw [hcl_mid]; simp [hxye, hjeq]
                        refine hcongr turn23Tile
                          (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
                        change qapVertVal hm b c r = qapHorizVal hm b (c - 1) r
                        rw [hv_eq.1, hh_eq.2, hxye, hjeq]
                      · have hcl : qapClassify hm (c, r) = some .wireH := by
                          rw [hcl_mid]; simp [hxye, hjlt, hjeq]
                        refine hcongr wireHTile (by rw [qapCircuit_tile_of_some hm I hcl]; rfl) ?_
                        change qapHorizVal hm b c r = qapHorizVal hm b (c - 1) r
                        rw [hh_eq.1, hh_eq.2]
                  · exfalso; rw [hcl_mid] at hsome; simp [hxy, hxye] at hsome
            · exfalso
              rw [qapClassify_none_of_col_out hm hrMid hcBus hcOR hcLat] at hsome
              simp at hsome
      · exfalso
        rw [qapClassify_none_of_row_out hm hr0 hrTop hrMid] at hsome
        simp at hsome

end Papers.arxiv_2505_00182

end
