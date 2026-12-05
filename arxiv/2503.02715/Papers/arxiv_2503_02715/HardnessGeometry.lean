module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02715.HardnessClauses

import Mathlib.Tactic.Basic

/-!
# `CycleClauseSystem` Realization of `PlanarGrid` for Theorem 4.4

Assembles `planarGridCycleSystem G : CycleClauseSystem` from `HardnessTiling` and
`HardnessClauses`, establishing pairwise `20`-satisfiability
(`planarGridCycleSystem_pairwiseSatisfiable`) and exact equivalence between
`SatisfiableByOne 20` and `G.Satisfiable` (`planarGridCycleSystem_satisfiableByOne_iff`).
-/

public section

namespace Papers.arxiv_2503_02715

section PlanarGridSystem

/-- **Concrete `CycleClauseSystem` for any `PlanarGrid`**: satisfies all invariants of
`CycleClauseSystem` (`gb_adj_iff`, `bo_valid`, `go_valid`, `forward_sat`, `backward_o1`) on
standard Lean axioms. -/
@[expose]
def planarGridCycleSystem (G : PlanarGrid) : CycleClauseSystem where
  V := GridVar G
  fintypeV := instFintypeGridVar G
  decEqV := inferInstance
  len := gridVarLen G
  len_ge := gridVarLen_ge G
  green := gridVarGreen G
  blue := gridVarBlue G
  gb_adj_iff := gridVar_gb_adj_iff G
  clauses := (allGlobalClauses G).map GlobalClauseRec.toGadget
  orangeMap := planarGridOrangeMap G
  bo_perm := Equiv.refl _
  bo_valid := fun x ↦ by
    dsimp only [Equiv.refl_apply]
    by_cases hmem : ∃ r ∈ allGlobalClauses G,
        ∃ i : Fin r.toSlotBlock.size, r.toSlotBlock.slots i = x
    · rcases hmem with ⟨r, hr, i, rfl⟩
      rw [planarGridOrangeMap_apply_mem G hr i]
      exact r.bo_slot_valid i
    · have hnot : ∀ r ∈ allGlobalClauses G, ∀ i : Fin r.toSlotBlock.size,
          r.toSlotBlock.slots i ≠ x := fun r hr i h ↦ hmem ⟨r, hr, i, h⟩
      rw [planarGridOrangeMap_apply_not_mem G hnot, zLinf_self]
      omega
  go_perm := composePermBlocks ((allGlobalClauses G).map GlobalClauseRec.toGoPermBlock)
  go_valid := fun x ↦ by
    have hpw := allGlobalClauses_pairwise_disjoint G
    have hpwP : ((allGlobalClauses G).map GlobalClauseRec.toGoPermBlock).Pairwise
        (fun b₁ b₂ ↦ ∀ i j, b₁.slots i ≠ b₂.slots j) := by
      rw [List.pairwise_map]
      exact hpw.imp fun {r₁ r₂} h i j ↦ by
        obtain ⟨h1, hs1⟩ := r₁.toGoPermBlock_slots_eq
        obtain ⟨h2, hs2⟩ := r₂.toGoPermBlock_slots_eq
        rw [hs1 i, hs2 j]; exact h _ _
    by_cases hmem : ∃ r ∈ allGlobalClauses G,
        ∃ i : Fin r.toGoPermBlock.size, r.toGoPermBlock.slots i = x
    · rcases hmem with ⟨r, hr, i, rfl⟩
      rw [composePermBlocks_apply_mem hpwP r.toGoPermBlock (List.mem_map.mpr ⟨r, hr, rfl⟩) i]
      exact r.go_slot_valid hr i
    · have hnotP : ∀ b ∈ (allGlobalClauses G).map GlobalClauseRec.toGoPermBlock,
          ∀ i : Fin b.size, b.slots i ≠ x := by
        intro b hb i; rw [List.mem_map] at hb; obtain ⟨r, hr, rfl⟩ := hb
        exact fun h ↦ hmem ⟨r, hr, i, h⟩
      have hnotS : ∀ r ∈ allGlobalClauses G,
          ∀ i : Fin r.toSlotBlock.size, r.toSlotBlock.slots i ≠ x := by
        intro r hr i
        obtain ⟨hsz, hs⟩ := r.toGoPermBlock_slots_eq
        have hEq := hs (Fin.cast hsz.symm i)
        intro h
        exact hmem ⟨r, hr, Fin.cast hsz.symm i, by simpa [hEq] using h⟩
      rw [composePermBlocks_apply_not_mem hnotP, planarGridOrangeMap_apply_not_mem G hnotS]
      exact (gridVar_gb_adj_iff G x.1 x.2 x.1 x.2).mpr ⟨rfl, Or.inl rfl⟩
  forward_sat := fun α hα ↦ by
    have hpw := allGlobalClauses_pairwise_disjoint G
    have hpwP : ((allGlobalClauses G).map (GlobalClauseRec.toSatPermBlock α)).Pairwise
        (fun b₁ b₂ ↦ ∀ i j, b₁.slots i ≠ b₂.slots j) := by
      rw [List.pairwise_map]
      exact hpw.imp fun {r₁ r₂} h i j ↦ by
        obtain ⟨h1, hs1⟩ := r₁.toSatPermBlock_slots_eq α
        obtain ⟨h2, hs2⟩ := r₂.toSatPermBlock_slots_eq α
        rw [hs1 i, hs2 j]; exact h _ _
    refine ⟨composePermBlocks ((allGlobalClauses G).map (GlobalClauseRec.toSatPermBlock α)),
      fun x ↦ ?_⟩
    by_cases hmem : ∃ r ∈ allGlobalClauses G,
        ∃ i : Fin (r.toSatPermBlock α).size, (r.toSatPermBlock α).slots i = x
    · rcases hmem with ⟨r, hr, i, rfl⟩
      have hsat : r.toGadget.eval α = true := hα r.toGadget (List.mem_map.mpr ⟨r, hr, rfl⟩)
      rw [composePermBlocks_apply_mem hpwP (r.toSatPermBlock α) (List.mem_map.mpr ⟨r, hr, rfl⟩) i]
      exact r.sat_slot_valid α hr hsat i
    · have hnotP : ∀ b ∈ (allGlobalClauses G).map (GlobalClauseRec.toSatPermBlock α),
          ∀ i : Fin b.size, b.slots i ≠ x := by
        intro b hb i; rw [List.mem_map] at hb; obtain ⟨r, hr, rfl⟩ := hb
        exact fun h ↦ hmem ⟨r, hr, i, h⟩
      have hnotS : ∀ r ∈ allGlobalClauses G,
          ∀ i : Fin r.toSlotBlock.size, r.toSlotBlock.slots i ≠ x := by
        intro r hr i
        obtain ⟨hsz, hs⟩ := r.toSatPermBlock_slots_eq α
        have hEq := hs (Fin.cast hsz.symm i)
        intro h
        exact hmem ⟨r, hr, Fin.cast hsz.symm i, by simpa [hEq] using h⟩
      rw [composePermBlocks_apply_not_mem hnotP, planarGridOrangeMap_apply_not_mem G hnotS]
      refine ⟨(gridVar_gb_adj_iff G x.1 _ x.1 x.2).mpr ⟨rfl, ?_⟩, ?_⟩
      · cases α x.1 <;> simp
      · rw [zLinf_self]; omega
  backward_o1 := fun cl hcl ↦ by
    rw [List.mem_map] at hcl
    obtain ⟨r, hr, rfl⟩ := hcl
    have hsz : 0 < r.toSlotBlock.size := r.toSlotBlock_size_pos
    refine ⟨r.toSlotBlock.slots ⟨0, hsz⟩, fun v idx val hG hB α hαv ↦ ?_⟩
    rw [planarGridOrangeMap_apply_mem G hr ⟨0, hsz⟩] at hG hB
    cases r with
    | cell col row c hc =>
      have hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) c hc
      rw [GlobalClauseRec.cell_o1_val col row c hc hsz] at hG hB
      rw [GlobalClauseRec.cell_toGadget_eval_eq]
      cases c with
      | two s₁ l₁ s₂ l₂ oranges perms =>
        obtain ⟨_, hl1, hl2, _, hu1, hu2, hdisj, hbox⟩ := checkLocalClause_two_sound hv
        rw [gridVarGreen_eq] at hG
        rw [gridVarBlue_eq] at hB
        dsimp only at hG hB
        have hG := (nClose_eq_true_iff _
          ((oranges 0).1 + 3200 * col.1, (oranges 0).2 + 4000 * row.1)).mpr hG
        have hB := (nClose_eq_true_iff _
          ((oranges 0).1 + 3200 * col.1, (oranges 0).2 + 4000 * row.1)).mpr hB
        by_cases hin : ∃ s : CellSlot, cellSlotVar G col row s = v
        · rcases hin with ⟨s, rfl⟩
          have hL := gridVarLen_ge G (cellSlotVar G col row s)
          have hL_eq := gridVarLen_cellSlotVar G col row s
          have hlen := cellEnv_length (G.cell col row) s
          have hptB := cellSlotVar_ptNat G col row s (idx := 2 * idx.1 + 1) (by omega)
          have hptG := cellSlotVar_ptNat G col row s
            (idx := 2 * (if val then idx else nextMod (by omega) idx).1) (by
              cases val <;> simp only [↓reduceIte, Bool.false_eq_true, nextMod_val]
              · have := Nat.mod_lt (idx.1 + 1)
                  (by omega : 0 < gridVarLen G (cellSlotVar G col row s))
                omega
              · omega)
          rw [hptB, nClose_shift] at hB
          rw [hptG, nClose_shift] at hG
          by_cases hs1 : s = s₁
          · subst hs1
            have hlit := checkOrangeHitsUnique_forces_lit (cellEnv_valid _ s) hu1
              (by omega) (by omega) (by omega : idx.1 < (flattenPieces (cellEnv _ s)).length / 2)
              val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
            rw [evalLocalClause_two]; simp only [hαv, hlit, Bool.true_or]
          · by_cases hs2 : s = s₂
            · subst hs2
              have hlit := checkOrangeHitsUnique_forces_lit (cellEnv_valid _ s) hu2
                (by omega) (by omega) (by omega : idx.1 < (flattenPieces (cellEnv _ s)).length / 2)
                val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
              rw [evalLocalClause_two]; simp only [hαv, hlit, Bool.or_true]
            · have hsMem : s ∈ allCellSlots := by cases s <;> decide
              have hf := checkOrangeDisjointLoop_sound (cellEnv_valid _ s)
                (hdisj s hsMem hs1 hs2) (i := 2 * idx.1 + 1) (by omega)
              rw [← getPtAt_eq_getElem] at hf
              rw [hf] at hB; cases hB
        · have hin' : ∀ s, cellSlotVar G col row s ≠ v := fun s h ↦ hin ⟨s, h⟩
          have hf := cellO1_far_outside G col row hbox hin' (idx := 2 * idx.1 + 1) (by omega)
          rw [hf] at hB; cases hB
      | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
        obtain ⟨_, hl1, hl2, hl3, _, hu1, hu2, hu3, hdisj, hbox⟩ := checkLocalClause_three_sound hv
        rw [gridVarGreen_eq] at hG
        rw [gridVarBlue_eq] at hB
        dsimp only at hG hB
        have hG := (nClose_eq_true_iff _
          ((oranges 0).1 + 3200 * col.1, (oranges 0).2 + 4000 * row.1)).mpr hG
        have hB := (nClose_eq_true_iff _
          ((oranges 0).1 + 3200 * col.1, (oranges 0).2 + 4000 * row.1)).mpr hB
        by_cases hin : ∃ s : CellSlot, cellSlotVar G col row s = v
        · rcases hin with ⟨s, rfl⟩
          have hL := gridVarLen_ge G (cellSlotVar G col row s)
          have hL_eq := gridVarLen_cellSlotVar G col row s
          have hlen := cellEnv_length (G.cell col row) s
          have hptB := cellSlotVar_ptNat G col row s (idx := 2 * idx.1 + 1) (by omega)
          have hptG := cellSlotVar_ptNat G col row s
            (idx := 2 * (if val then idx else nextMod (by omega) idx).1) (by
              cases val <;> simp only [↓reduceIte, Bool.false_eq_true, nextMod_val]
              · have := Nat.mod_lt (idx.1 + 1)
                  (by omega : 0 < gridVarLen G (cellSlotVar G col row s))
                omega
              · omega)
          rw [hptB, nClose_shift] at hB
          rw [hptG, nClose_shift] at hG
          by_cases hs1 : s = s₁
          · subst hs1
            have hlit := checkOrangeHitsUnique_forces_lit (cellEnv_valid _ s) hu1
              (by omega) (by omega) (by omega : idx.1 < (flattenPieces (cellEnv _ s)).length / 2)
              val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
            rw [evalLocalClause_three]; simp only [hαv, hlit, Bool.true_or]
          · by_cases hs2 : s = s₂
            · subst hs2
              have hlit := checkOrangeHitsUnique_forces_lit (cellEnv_valid _ s) hu2
                (by omega) (by omega) (by omega : idx.1 < (flattenPieces (cellEnv _ s)).length / 2)
                val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
              rw [evalLocalClause_three]; simp only [hαv, hlit, Bool.or_true, Bool.true_or]
            · by_cases hs3 : s = s₃
              · subst hs3
                have hlit := checkOrangeHitsUnique_forces_lit (cellEnv_valid _ s) hu3
                  (by omega) (by omega)
                  (by omega : idx.1 < (flattenPieces (cellEnv _ s)).length / 2)
                  val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
                rw [evalLocalClause_three]; simp only [hαv, hlit, Bool.or_true]
              · have hsMem : s ∈ allCellSlots := by cases s <;> decide
                have hf := checkOrangeDisjointLoop_sound (cellEnv_valid _ s)
                  (hdisj s hsMem hs1 hs2 hs3) (i := 2 * idx.1 + 1) (by omega)
                rw [← getPtAt_eq_getElem] at hf
                rw [hf] at hB; cases hB
        · have hin' : ∀ s, cellSlotVar G col row s ≠ v := fun s h ↦ hin ⟨s, h⟩
          have hf := cellO1_far_outside G col row hbox hin' (idx := 2 * idx.1 + 1) (by omega)
          rw [hf] at hB; cases hB
    | top c cl hcl' =>
      have hv := List.all_eq_true.mp topClauses_valid cl hcl'
      rw [GlobalClauseRec.top_o1_val c cl hcl' hsz] at hG hB
      rw [GlobalClauseRec.top_toGadget_eval_eq]
      cases cl with
      | two s₁ l₁ s₂ l₂ oranges perms =>
        obtain ⟨_, hl1, hl2, _, hu1, hu2, hdisj, hbox⟩ := checkLocalClause_two_sound hv
        rw [gridVarGreen_eq] at hG
        rw [gridVarBlue_eq] at hB
        dsimp only at hG hB
        have hG := (nClose_eq_true_iff _
          ((oranges 0).1 + 9600 * c.1, (oranges 0).2 + 4000 * G.numRows)).mpr hG
        have hB := (nClose_eq_true_iff _
          ((oranges 0).1 + 9600 * c.1, (oranges 0).2 + 4000 * G.numRows)).mpr hB
        by_cases hin : ∃ s : TopSlot, topSlotVar G c s = v
        · rcases hin with ⟨s, rfl⟩
          have hL := gridVarLen_ge G (topSlotVar G c s)
          have hL_eq := gridVarLen_topSlotVar G c s
          have hlen := topEnv_length s
          have hptB := topSlotVar_ptNat G c s (idx := 2 * idx.1 + 1) (by omega)
          have hptG := topSlotVar_ptNat G c s
            (idx := 2 * (if val then idx else nextMod (by omega) idx).1) (by
              cases val <;> simp only [↓reduceIte, Bool.false_eq_true, nextMod_val]
              · have := Nat.mod_lt (idx.1 + 1) (by omega : 0 < gridVarLen G (topSlotVar G c s))
                omega
              · omega)
          rw [hptB, nClose_shift] at hB
          rw [hptG, nClose_shift] at hG
          by_cases hs1 : s = s₁
          · subst hs1
            have hlit := checkOrangeHitsUnique_forces_lit (topEnv_valid s) hu1
              (by omega) (by omega) (by omega : idx.1 < (flattenPieces (topEnv s)).length / 2)
              val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
            rw [evalLocalClause_two]; simp only [hαv, hlit, Bool.true_or]
          · by_cases hs2 : s = s₂
            · subst hs2
              have hlit := checkOrangeHitsUnique_forces_lit (topEnv_valid s) hu2
                (by omega) (by omega) (by omega : idx.1 < (flattenPieces (topEnv s)).length / 2)
                val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
              rw [evalLocalClause_two]; simp only [hαv, hlit, Bool.or_true]
            · have hsMem : s ∈ allTopSlots := by cases s <;> decide
              have hf := checkOrangeDisjointLoop_sound (topEnv_valid s)
                (hdisj s hsMem hs1 hs2) (i := 2 * idx.1 + 1) (by omega)
              rw [← getPtAt_eq_getElem] at hf
              rw [hf] at hB; cases hB
        · have hin' : ∀ s, topSlotVar G c s ≠ v := fun s h ↦ hin ⟨s, h⟩
          have hf := topO1_far_outside G c hbox hin' (idx := 2 * idx.1 + 1) (by omega)
          rw [hf] at hB; cases hB
      | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
        obtain ⟨_, hl1, hl2, hl3, _, hu1, hu2, hu3, hdisj, hbox⟩ := checkLocalClause_three_sound hv
        rw [gridVarGreen_eq] at hG
        rw [gridVarBlue_eq] at hB
        dsimp only at hG hB
        have hG := (nClose_eq_true_iff _
          ((oranges 0).1 + 9600 * c.1, (oranges 0).2 + 4000 * G.numRows)).mpr hG
        have hB := (nClose_eq_true_iff _
          ((oranges 0).1 + 9600 * c.1, (oranges 0).2 + 4000 * G.numRows)).mpr hB
        by_cases hin : ∃ s : TopSlot, topSlotVar G c s = v
        · rcases hin with ⟨s, rfl⟩
          have hL := gridVarLen_ge G (topSlotVar G c s)
          have hL_eq := gridVarLen_topSlotVar G c s
          have hlen := topEnv_length s
          have hptB := topSlotVar_ptNat G c s (idx := 2 * idx.1 + 1) (by omega)
          have hptG := topSlotVar_ptNat G c s
            (idx := 2 * (if val then idx else nextMod (by omega) idx).1) (by
              cases val <;> simp only [↓reduceIte, Bool.false_eq_true, nextMod_val]
              · have := Nat.mod_lt (idx.1 + 1) (by omega : 0 < gridVarLen G (topSlotVar G c s))
                omega
              · omega)
          rw [hptB, nClose_shift] at hB
          rw [hptG, nClose_shift] at hG
          by_cases hs1 : s = s₁
          · subst hs1
            have hlit := checkOrangeHitsUnique_forces_lit (topEnv_valid s) hu1
              (by omega) (by omega) (by omega : idx.1 < (flattenPieces (topEnv s)).length / 2)
              val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
            rw [evalLocalClause_three]; simp only [hαv, hlit, Bool.true_or]
          · by_cases hs2 : s = s₂
            · subst hs2
              have hlit := checkOrangeHitsUnique_forces_lit (topEnv_valid s) hu2
                (by omega) (by omega) (by omega : idx.1 < (flattenPieces (topEnv s)).length / 2)
                val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
              rw [evalLocalClause_three]; simp only [hαv, hlit, Bool.or_true, Bool.true_or]
            · by_cases hs3 : s = s₃
              · subst hs3
                have hlit := checkOrangeHitsUnique_forces_lit (topEnv_valid s) hu3
                  (by omega) (by omega) (by omega : idx.1 < (flattenPieces (topEnv s)).length / 2)
                  val (by cases val <;> simpa [nextMod_val, hlen, hL_eq] using hG) hB
                rw [evalLocalClause_three]; simp only [hαv, hlit, Bool.or_true]
              · have hsMem : s ∈ allTopSlots := by cases s <;> decide
                have hf := checkOrangeDisjointLoop_sound (topEnv_valid s)
                  (hdisj s hsMem hs1 hs2 hs3) (i := 2 * idx.1 + 1) (by omega)
                rw [← getPtAt_eq_getElem] at hf
                rw [hf] at hB; cases hB
        · have hin' : ∀ s, topSlotVar G c s ≠ v := fun s h ↦ hin ⟨s, h⟩
          have hf := topO1_far_outside G c hbox hin' (idx := 2 * idx.1 + 1) (by omega)
          rw [hf] at hB; cases hB

/-- Equivalence between `cellClauses` evaluation and `PlanarGrid.CellSatisfied`. -/
private lemma cellClauses_eval_iff (G : PlanarGrid) (α : GridVar G → Bool)
    (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    (∀ (cl : LocalClauseData CellSlot) (hcl : cl ∈ cellClauses (G.cell col row)),
      (GlobalClauseRec.cell col row cl hcl).toGadget.eval α = true) ↔
      G.CellSatisfied α col row := by
  simp_rw [GlobalClauseRec.cell_toGadget_eval_eq]
  rw [cellClauses_eval_local_iff (G.cell col row) (fun s ↦ α (cellSlotVar G col row s)),
    PlanarGrid.cellSatisfied_iff]
  rfl

/-- Equivalence between `topClauses` evaluation and `PlanarGrid.TopClauseSatisfied`. -/
private lemma topClauses_eval_iff (G : PlanarGrid) (α : GridVar G → Bool) (c : Fin G.numClauses) :
    (∀ (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses),
      (GlobalClauseRec.top c cl hcl).toGadget.eval α = true) ↔
      G.TopClauseSatisfied α c := by
  simp_rw [GlobalClauseRec.top_toGadget_eval_eq]
  rw [topClauses_eval_local_iff (fun s ↦ α (topSlotVar G c s)), PlanarGrid.topClauseSatisfied_iff]
  rfl

/-- Pointwise coordinate formula for `(planarGridCycleSystem G).toRealChains`. -/
theorem planarGridCycleSystem_toRealChains_eq (G : PlanarGrid) (c : Fin 3)
    (j : Fin (planarGridCycleSystem G).numStores) :
    (planarGridCycleSystem G).toRealChains c j =
      let x := (Fintype.equivFin (GridSlot G)).symm j
      let p : ℤ × ℤ :=
        match c.1 with
        | 0 => gridVarGreen G x.1 x.2
        | 1 => gridVarBlue G x.1 x.2
        | _ => planarGridOrangeMap G x
      ((p.1 : ℝ), (p.2 : ℝ)) := rfl

/-- Pairwise `20`-satisfiability of `planarGridCycleSystem G`. -/
theorem planarGridCycleSystem_pairwiseSatisfiable (G : PlanarGrid) :
    PairwiseSatisfiable (20 : ℝ) (planarGridCycleSystem G).toRealChains :=
  (planarGridCycleSystem G).pairwiseSatisfiable

/-- Exact geometric reduction equivalence: `planarGridCycleSystem G` is `20`-satisfiable by a
single supermarket chain if and only if `G` is satisfiable. -/
theorem planarGridCycleSystem_satisfiableByOne_iff (G : PlanarGrid) :
    SatisfiableByOne (20 : ℝ) (planarGridCycleSystem G).toRealChains ↔ G.Satisfiable := by
  rw [(planarGridCycleSystem G).satisfiableByOne_iff]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, fun col row ↦ (cellClauses_eval_iff G α col row).mp fun cl hcl ↦ ?_,
      fun c ↦ (topClauses_eval_iff G α c).mp fun cl hcl ↦ ?_⟩
    · exact hα _ (List.mem_map.mpr ⟨_, mem_cell_globalClauses G col row cl hcl, rfl⟩)
    · exact hα _ (List.mem_map.mpr ⟨_, mem_top_globalClauses G c cl hcl, rfl⟩)
  · rintro ⟨α, hcells, htops⟩
    refine ⟨α, fun cl hcl ↦ ?_⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp
      (show cl ∈ (allGlobalClauses G).map GlobalClauseRec.toGadget from hcl)
    cases r with
    | cell col row c hc => exact (cellClauses_eval_iff G α col row).mpr (hcells col row) c hc
    | top c cl hcl' => exact (topClauses_eval_iff G α c).mpr (htops c) cl hcl'

end PlanarGridSystem

end Papers.arxiv_2503_02715
