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

public import Papers.arxiv_2503_02715.HardnessGeometry

/-!
# Direct Local-Lookup Characterization of the Orange Chain for Theorem 4.4

Defines `gridVarDirectOrangeNat`, which computes each orange store coordinate of
`planarGridCycleSystem G` solely from the 1–2 neighboring `CellKind`s via constant-size local
clause lookup (`lookupLocalOrange`), and proves pointwise agreement
(`planarGridOrangeMap_eq_direct`). This enables the `ComputableInPolyTime` reduction in
`HardnessComplexity.lean`.
-/

public section

namespace Papers.arxiv_2503_02715

section DirectOrangeLookup

/-- Local lookup of an orange override inside a list of `LocalClauseData Slot` for slot `s` and
blue index `m : ℕ` (returning `some (ox, oy)` in the local frame, or `none` if unmarked). -/
@[expose]
def lookupLocalOrange {Slot : Type} [DecidableEq Slot] (halfLen : Slot → ℕ)
    (s : Slot) (m : ℕ) : List (LocalClauseData Slot) → Option (ℕ × ℕ)
  | [] => none
  | .two s₁ l₁ s₂ l₂ oranges _ :: rest =>
    if s = s₁ ∧ m = armMark1 l₁ then some (oranges 0)
    else if s = s₁ ∧ m = armMark2 (halfLen s₁) l₁ then some (oranges 1)
    else if s = s₂ ∧ m = armMark1 l₂ then some (oranges 2)
    else if s = s₂ ∧ m = armMark2 (halfLen s₂) l₂ then some (oranges 3)
    else lookupLocalOrange halfLen s m rest
  | .three s₁ l₁ s₂ l₂ s₃ l₃ oranges _ :: rest =>
    if s = s₁ ∧ m = armMark1 l₁ then some (oranges 0)
    else if s = s₁ ∧ m = armMark2 (halfLen s₁) l₁ then some (oranges 1)
    else if s = s₂ ∧ m = armMark1 l₂ then some (oranges 2)
    else if s = s₂ ∧ m = armMark2 (halfLen s₂) l₂ then some (oranges 3)
    else if s = s₃ ∧ m = armMark1 l₃ then some (oranges 4)
    else if s = s₃ ∧ m = armMark2 (halfLen s₃) l₃ then some (oranges 5)
    else lookupLocalOrange halfLen s m rest

/-- Direct `O(1)`-neighbor lookup for the orange coordinate of `(v, r)` in `ℕ × ℕ`, depending ONLY
on the 1–2 adjacent `CellKind`s of `v` (used by the polynomial-time encoder in
`HardnessComplexity.lean`). -/
@[expose]
def gridVarDirectOrangeNat (G : PlanarGrid) (v : GridVar G) (r : Fin (gridVarLen G v)) : ℕ × ℕ :=
  let cHL k s := templateHalfLen (cellSlotTemplate k s)
  let tHL s := templateHalfLen (topSlotTemplate s)
  let base := gridVarPtNat G v (2 * r.1 + 1)
  match v with
  | .h col row =>
    let eastOpt :=
      if hc : col.1 < 3 * G.numClauses then
        match lookupLocalOrange (cHL (G.cell ⟨col.1, hc⟩ row)) .hL r.1
            (cellClauses (G.cell ⟨col.1, hc⟩ row)) with
        | some p => some (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
        | none => none
      else none
    match eastOpt with
    | some q => q
    | none =>
      if hc : 0 < col.1 then
        match lookupLocalOrange (cHL (G.cell ⟨col.1 - 1, by omega⟩ row)) .hR r.1
            (cellClauses (G.cell ⟨col.1 - 1, by omega⟩ row)) with
        | some p => (p.1 + 3200 * (col.1 - 1), p.2 + 4000 * row.1)
        | none => base
      else base
  | .u col row =>
    let northOpt :=
      if hr : row.1 < G.numRows then
        match lookupLocalOrange (cHL (G.cell col ⟨row.1, hr⟩)) .uB r.1
            (cellClauses (G.cell col ⟨row.1, hr⟩)) with
        | some p => some (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
        | none => none
      else
        let slot : TopSlot := match col.1 % 3 with | 0 => .u0 | 1 => .u1 | _ => .u2
        match lookupLocalOrange tHL slot r.1 topClauses with
        | some p => some (p.1 + 9600 * (col.1 / 3), p.2 + 4000 * G.numRows)
        | none => none
    match northOpt with
    | some q => q
    | none =>
      if hr : 0 < row.1 then
        match lookupLocalOrange (cHL (G.cell col ⟨row.1 - 1, by omega⟩)) .uT r.1
            (cellClauses (G.cell col ⟨row.1 - 1, by omega⟩)) with
        | some p => (p.1 + 3200 * col.1, p.2 + 4000 * (row.1 - 1))
        | none => base
      else base
  | .a1 col row =>
    match lookupLocalOrange (cHL (G.cell col row)) .i1 r.1 (cellClauses (G.cell col row)) with
    | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
    | none => base
  | .a2 col row =>
    match lookupLocalOrange (cHL (G.cell col row)) .i2 r.1 (cellClauses (G.cell col row)) with
    | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
    | none => base
  | .a3 col row =>
    match lookupLocalOrange (cHL (G.cell col row)) .i3 r.1 (cellClauses (G.cell col row)) with
    | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
    | none => base
  | .a4 col row =>
    match lookupLocalOrange (cHL (G.cell col row)) .i4 r.1 (cellClauses (G.cell col row)) with
    | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
    | none => base
  | .mid col row =>
    match lookupLocalOrange (cHL (G.cell col row)) .mid r.1 (cellClauses (G.cell col row)) with
    | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
    | none => base
  | .topBLBot c =>
    match lookupLocalOrange tHL .blBot r.1 topClauses with
    | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
    | none => base
  | .topBLTop c =>
    match lookupLocalOrange tHL .blTop r.1 topClauses with
    | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
    | none => base
  | .topBM c =>
    match lookupLocalOrange tHL .bm r.1 topClauses with
    | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
    | none => base
  | .topBRBot c =>
    match lookupLocalOrange tHL .brBot r.1 topClauses with
    | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
    | none => base
  | .topBRTop c =>
    match lookupLocalOrange tHL .brTop r.1 topClauses with
    | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
    | none => base

private lemma lookupLocalOrange_cell_eq_some {G : PlanarGrid}
    (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) (s : CellSlot) (m : ℕ) (p : ℕ × ℕ)
    (hlook : lookupLocalOrange (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
      s m (cellClauses (G.cell col row)) = some p) :
    ∃ (cl : LocalClauseData CellSlot) (hcl : cl ∈ cellClauses (G.cell col row))
      (i : Fin (GlobalClauseRec.cell col row cl hcl).toSlotBlock.size),
      (GlobalClauseRec.cell col row cl hcl).toSlotBlock.slots i =
        ⟨cellSlotVar G col row s, mkFinLen G (cellSlotVar G col row s) m⟩ ∧
      (GlobalClauseRec.cell col row cl hcl).toSlotBlock.vals i =
        (((p.1 + 3200 * col.1 : ℕ) : ℤ), ((p.2 + 4000 * row.1 : ℕ) : ℤ)) := by
  have hgen : ∀ (L : List (LocalClauseData CellSlot))
      (hsub : ∀ cl ∈ L, cl ∈ cellClauses (G.cell col row)),
      lookupLocalOrange (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
        s m L = some p →
      ∃ (cl : LocalClauseData CellSlot) (hcl : cl ∈ cellClauses (G.cell col row))
        (i : Fin (GlobalClauseRec.cell col row cl hcl).toSlotBlock.size),
        (GlobalClauseRec.cell col row cl hcl).toSlotBlock.slots i =
          ⟨cellSlotVar G col row s, mkFinLen G (cellSlotVar G col row s) m⟩ ∧
        (GlobalClauseRec.cell col row cl hcl).toSlotBlock.vals i =
          (((p.1 + 3200 * col.1 : ℕ) : ℤ), ((p.2 + 4000 * row.1 : ℕ) : ℤ)) := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons cl rest ih =>
      intro hsub h
      have hcl : cl ∈ cellClauses (G.cell col row) := hsub cl List.mem_cons_self
      have hm := GlobalClauseRec.cell_slotBlock_at_mark col row cl hcl
      cases cl with
      | two s₁ l₁ s₂ l₂ oranges perms =>
        obtain ⟨hsz, hs0, hv0, hs1, hv1, hs2, hv2, hs3, hv3⟩ := hm
        dsimp only [lookupLocalOrange] at h
        split_ifs at h with h1 h2 h3 h4
        · rcases h1 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨0, by omega⟩, hs0, hv0⟩
        · rcases h2 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨1, by omega⟩, hs1, hv1⟩
        · rcases h3 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨2, by omega⟩, hs2, hv2⟩
        · rcases h4 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨3, by omega⟩, hs3, hv3⟩
        · exact ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) h
      | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
        obtain ⟨hsz, hs0, hv0, hs1, hv1, hs2, hv2, hs3, hv3, hs4, hv4, hs5, hv5⟩ := hm
        dsimp only [lookupLocalOrange] at h
        split_ifs at h with h1 h2 h3 h4 h5 h6
        · rcases h1 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨0, by omega⟩, hs0, hv0⟩
        · rcases h2 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨1, by omega⟩, hs1, hv1⟩
        · rcases h3 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨2, by omega⟩, hs2, hv2⟩
        · rcases h4 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨3, by omega⟩, hs3, hv3⟩
        · rcases h5 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨4, by omega⟩, hs4, hv4⟩
        · rcases h6 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨5, by omega⟩, hs5, hv5⟩
        · exact ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) h
  exact hgen _ (fun _ h ↦ h) hlook

private lemma lookupLocalOrange_top_eq_some {G : PlanarGrid}
    (c : Fin G.numClauses) (s : TopSlot) (m : ℕ) (p : ℕ × ℕ)
    (hlook : lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s')) s m topClauses =
      some p) :
    ∃ (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses)
      (i : Fin (GlobalClauseRec.top c cl hcl).toSlotBlock.size),
      (GlobalClauseRec.top c cl hcl).toSlotBlock.slots i =
        ⟨topSlotVar G c s, mkFinLen G (topSlotVar G c s) m⟩ ∧
      (GlobalClauseRec.top c cl hcl).toSlotBlock.vals i =
        (((p.1 + 9600 * c.1 : ℕ) : ℤ), ((p.2 + 4000 * G.numRows : ℕ) : ℤ)) := by
  have hgen : ∀ (L : List (LocalClauseData TopSlot)) (hsub : ∀ cl ∈ L, cl ∈ topClauses),
      lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s')) s m L = some p →
      ∃ (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses)
        (i : Fin (GlobalClauseRec.top c cl hcl).toSlotBlock.size),
        (GlobalClauseRec.top c cl hcl).toSlotBlock.slots i =
          ⟨topSlotVar G c s, mkFinLen G (topSlotVar G c s) m⟩ ∧
        (GlobalClauseRec.top c cl hcl).toSlotBlock.vals i =
          (((p.1 + 9600 * c.1 : ℕ) : ℤ), ((p.2 + 4000 * G.numRows : ℕ) : ℤ)) := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons cl rest ih =>
      intro hsub h
      have hcl : cl ∈ topClauses := hsub cl List.mem_cons_self
      have hm := GlobalClauseRec.top_slotBlock_at_mark c cl hcl
      cases cl with
      | two s₁ l₁ s₂ l₂ oranges perms =>
        obtain ⟨hsz, hs0, hv0, hs1, hv1, hs2, hv2, hs3, hv3⟩ := hm
        dsimp only [lookupLocalOrange] at h
        split_ifs at h with h1 h2 h3 h4
        · rcases h1 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨0, by omega⟩, hs0, hv0⟩
        · rcases h2 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨1, by omega⟩, hs1, hv1⟩
        · rcases h3 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨2, by omega⟩, hs2, hv2⟩
        · rcases h4 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨3, by omega⟩, hs3, hv3⟩
        · exact ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) h
      | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
        obtain ⟨hsz, hs0, hv0, hs1, hv1, hs2, hv2, hs3, hv3, hs4, hv4, hs5, hv5⟩ := hm
        dsimp only [lookupLocalOrange] at h
        split_ifs at h with h1 h2 h3 h4 h5 h6
        · rcases h1 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨0, by omega⟩, hs0, hv0⟩
        · rcases h2 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨1, by omega⟩, hs1, hv1⟩
        · rcases h3 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨2, by omega⟩, hs2, hv2⟩
        · rcases h4 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨3, by omega⟩, hs3, hv3⟩
        · rcases h5 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨4, by omega⟩, hs4, hv4⟩
        · rcases h6 with ⟨rfl, rfl⟩; cases h; exact ⟨_, hcl, ⟨5, by omega⟩, hs5, hv5⟩
        · exact ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) h
  exact hgen _ (fun _ h ↦ h) hlook

private lemma lookupLocalOrange_eq_none_of_not_mem {Slot : Type} [DecidableEq Slot]
    (halfLen : Slot → ℕ) (s : Slot) (m : ℕ) :
    ∀ (L : List (LocalClauseData Slot)),
      lookupLocalOrange halfLen s m L = none →
      ∀ cl ∈ L, (s, m) ∉ cl.markedPairs halfLen := by
  intro L
  induction L with
  | nil => intro _ _ h; cases h
  | cons cl rest ih =>
    intro h cl' hcl'
    rcases List.mem_cons.mp hcl' with rfl | hrest
    · cases cl' with
      | two s₁ l₁ s₂ l₂ oranges perms =>
        dsimp only [lookupLocalOrange] at h
        split_ifs at h with h1 h2 h3 h4
        simp only [LocalClauseData.markedPairs_two, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, not_or]
        exact ⟨h1, h2, h3, h4⟩
      | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
        dsimp only [lookupLocalOrange] at h
        split_ifs at h with h1 h2 h3 h4 h5 h6
        simp only [LocalClauseData.markedPairs_three, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, not_or]
        exact ⟨h1, h2, h3, h4, h5, h6⟩
    · cases cl with
      | two s₁ l₁ s₂ l₂ oranges perms =>
        dsimp only [lookupLocalOrange] at h
        split_ifs at h
        exact ih h cl' hrest
      | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
        dsimp only [lookupLocalOrange] at h
        split_ifs at h
        exact ih h cl' hrest

/-- Pointwise agreement between `planarGridOrangeMap G` and `gridVarDirectOrangeNat G`. -/
theorem planarGridOrangeMap_eq_direct (G : PlanarGrid) (x : GridSlot G) :
    planarGridOrangeMap G x =
      let p := gridVarDirectOrangeNat G x.1 x.2
      ((p.1 : ℤ), (p.2 : ℤ)) := by
  have hmk_self : ∀ (v : GridVar G) (r : Fin (gridVarLen G v)),
      mkFinLen G v r.1 = r := fun v r ↦ Fin.ext (mkFinLen_val r.2)
  have hhit_cell : ∀ (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) (s : CellSlot)
      {v : GridVar G} (hv : cellSlotVar G col row s = v)
      (r : Fin (gridVarLen G v)) (p : ℕ × ℕ),
      lookupLocalOrange (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
        s r.1 (cellClauses (G.cell col row)) = some p →
      planarGridOrangeMap G ⟨v, r⟩ =
        (((p.1 + 3200 * col.1 : ℕ) : ℤ), ((p.2 + 4000 * row.1 : ℕ) : ℤ)) := by
    intro col row s v hv r p hlook
    subst hv
    obtain ⟨cl, hcl, i, hslot, hval⟩ := lookupLocalOrange_cell_eq_some col row s r.1 p hlook
    rw [hmk_self] at hslot
    rw [← hslot, planarGridOrangeMap_apply_mem G (mem_cell_globalClauses G col row cl hcl) i, hval]
  have hhit_top : ∀ (c : Fin G.numClauses) (s : TopSlot)
      {v : GridVar G} (hv : topSlotVar G c s = v)
      (r : Fin (gridVarLen G v)) (p : ℕ × ℕ),
      lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s')) s r.1 topClauses = some p →
      planarGridOrangeMap G ⟨v, r⟩ =
        (((p.1 + 9600 * c.1 : ℕ) : ℤ), ((p.2 + 4000 * G.numRows : ℕ) : ℤ)) := by
    intro c s v hv r p hlook
    subst hv
    obtain ⟨cl, hcl, i, hslot, hval⟩ := lookupLocalOrange_top_eq_some c s r.1 p hlook
    rw [hmk_self] at hslot
    rw [← hslot, planarGridOrangeMap_apply_mem G (mem_top_globalClauses G c cl hcl) i, hval]
  have hmiss : ∀ (x : GridSlot G),
      (∀ (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) (s : CellSlot),
        cellSlotVar G col row s = x.1 →
        lookupLocalOrange (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
          s x.2.1 (cellClauses (G.cell col row)) = none) →
      (∀ (c : Fin G.numClauses) (s : TopSlot),
        topSlotVar G c s = x.1 →
        lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s'))
          s x.2.1 topClauses = none) →
      planarGridOrangeMap G x = gridVarBlue G x.1 x.2 := by
    intro x hC hT
    refine planarGridOrangeMap_apply_not_mem G fun rec _ i heq ↦ ?_
    cases rec with
    | cell col row cl hcl =>
      obtain ⟨s, m, hm, hslot⟩ := mem_markedPairs_of_cellSlotBlock col row cl hcl i
      rw [hslot] at heq
      have hv : cellSlotVar G col row s = x.1 := congrArg Sigma.fst heq
      have hmEq : m = x.2.1 := by
        have := congrArg (fun z : GridSlot G ↦ z.2.1) heq
        dsimp only at this
        rwa [mkFinLen_val (cellSlotBlock_marks_lt col row cl hcl hm)] at this
      subst hmEq
      exact lookupLocalOrange_eq_none_of_not_mem _ s x.2.1 _ (hC col row s hv) cl hcl hm
    | top c cl hcl =>
      obtain ⟨s, m, hm, hslot⟩ := mem_markedPairs_of_topSlotBlock c cl hcl i
      rw [hslot] at heq
      have hv : topSlotVar G c s = x.1 := congrArg Sigma.fst heq
      have hmEq : m = x.2.1 := by
        have := congrArg (fun z : GridSlot G ↦ z.2.1) heq
        dsimp only at this
        rwa [mkFinLen_val (topSlotBlock_marks_lt c cl hcl hm)] at this
      subst hmEq
      exact lookupLocalOrange_eq_none_of_not_mem _ s x.2.1 _ (hT c s hv) cl hcl hm
  rcases x with ⟨v, r⟩
  cases v with
  | h col row =>
    dsimp only [gridVarDirectOrangeNat]
    by_cases hc : col.1 < 3 * G.numClauses
    · simp only [hc, ↓reduceDIte]
      cases hE : lookupLocalOrange
          (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell ⟨col.1, hc⟩ row) s'))
          .hL r.1 (cellClauses (G.cell ⟨col.1, hc⟩ row)) with
      | some p =>
        exact hhit_cell ⟨col.1, hc⟩ row .hL (by rw [cellSlotVar_hL]) r p hE
      | none =>
        by_cases hc0 : 0 < col.1
        · simp only [hc0, ↓reduceDIte]
          cases hW : lookupLocalOrange
              (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell ⟨col.1 - 1, by omega⟩ row) s'))
              .hR r.1 (cellClauses (G.cell ⟨col.1 - 1, by omega⟩ row)) with
          | some p =>
            exact hhit_cell ⟨col.1 - 1, by omega⟩ row .hR
              (by rw [cellSlotVar_hR]; congr 1; exact Fin.ext (by dsimp only; omega)) r p hW
          | none =>
            exact hmiss ⟨.h col row, r⟩ (fun c' r' s hs ↦ by
              cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
                cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
                  cellSlotVar_mid] at hs <;> try contradiction
              · injection hs with hc' hr'
                have hv := congrArg Fin.val hc'; dsimp only at hv
                have hcEq : c' = ⟨col.1, hc⟩ := Fin.ext hv
                rw [hcEq, hr']; exact hE
              · injection hs with hc' hr'
                have hv := congrArg Fin.val hc'; dsimp only at hv
                have hcEq : c' = ⟨col.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hcEq, hr']; exact hW)
              (fun c' s hs ↦ by cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
                topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
                  topSlotVar_brTop] at hs <;> contradiction)
        · simp only [hc0, ↓reduceDIte]
          exact hmiss ⟨.h col row, r⟩ (fun c' r' s hs ↦ by
            cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
              cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
                cellSlotVar_mid] at hs <;> try contradiction
            · injection hs with hc' hr'
              have hv := congrArg Fin.val hc'; dsimp only at hv
              have hcEq : c' = ⟨col.1, hc⟩ := Fin.ext hv
              rw [hcEq, hr']; exact hE
            · injection hs with hc' _
              have := congrArg Fin.val hc'; dsimp only at this; omega)
            (fun c' s hs ↦ by cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
              topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
                topSlotVar_brTop] at hs <;> contradiction)
    · simp only [hc, ↓reduceDIte]
      by_cases hc0 : 0 < col.1
      · simp only [hc0, ↓reduceDIte]
        cases hW : lookupLocalOrange
            (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell ⟨col.1 - 1, by omega⟩ row) s'))
            .hR r.1 (cellClauses (G.cell ⟨col.1 - 1, by omega⟩ row)) with
        | some p =>
          exact hhit_cell ⟨col.1 - 1, by omega⟩ row .hR
            (by rw [cellSlotVar_hR]; congr 1; exact Fin.ext (by dsimp only; omega)) r p hW
        | none =>
          exact hmiss ⟨.h col row, r⟩ (fun c' r' s hs ↦ by
            cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
              cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
                cellSlotVar_mid] at hs <;> try contradiction
            · injection hs with hc' _
              have := congrArg Fin.val hc'; dsimp only at this; have := c'.2; omega
            · injection hs with hc' hr'
              have hv := congrArg Fin.val hc'; dsimp only at hv
              have hcEq : c' = ⟨col.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hcEq, hr']; exact hW)
            (fun c' s hs ↦ by cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
              topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
                topSlotVar_brTop] at hs <;> contradiction)
      · simp only [hc0, ↓reduceDIte]
        exact hmiss ⟨.h col row, r⟩ (fun c' r' s hs ↦ by
          cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
            cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
              cellSlotVar_mid] at hs <;> try contradiction
          · injection hs with hc' _; have := congrArg Fin.val hc'; dsimp only at this; have :=
            c'.2; omega
          · injection hs with hc' _; have := congrArg Fin.val hc'; dsimp only at this; omega)
          (fun c' s hs ↦ by cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
            topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
              topSlotVar_brTop] at hs <;> contradiction)
  | u col row =>
    dsimp only [gridVarDirectOrangeNat]
    by_cases hr : row.1 < G.numRows
    · simp only [hr, ↓reduceDIte]
      cases hN : lookupLocalOrange
          (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col ⟨row.1, hr⟩) s'))
          .uB r.1 (cellClauses (G.cell col ⟨row.1, hr⟩)) with
      | some p =>
        exact hhit_cell col ⟨row.1, hr⟩ .uB (by rw [cellSlotVar_uB]) r p hN
      | none =>
        by_cases hr0 : 0 < row.1
        · simp only [hr0, ↓reduceDIte]
          cases hS : lookupLocalOrange
              (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col ⟨row.1 - 1, by omega⟩) s'))
              .uT r.1 (cellClauses (G.cell col ⟨row.1 - 1, by omega⟩)) with
          | some p =>
            exact hhit_cell col ⟨row.1 - 1, by omega⟩ .uT
              (by rw [cellSlotVar_uT]; congr 1; exact Fin.ext (by dsimp only; omega)) r p hS
          | none =>
            exact hmiss ⟨.u col row, r⟩ (fun c' r' s hs ↦ by
              cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
                cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
                  cellSlotVar_mid] at hs <;> try contradiction
              · injection hs with hc' hr'
                have hv := congrArg Fin.val hr'; dsimp only at hv
                have hrEq : r' = ⟨row.1, hr⟩ := Fin.ext hv
                rw [hc', hrEq]; exact hN
              · injection hs with hc' hr'
                have hv := congrArg Fin.val hr'; dsimp only at hv
                have hrEq : r' = ⟨row.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hc', hrEq]; exact hS)
              (fun c' s hs ↦ by
                cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
                  topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
                    topSlotVar_brTop] at hs <;> try contradiction
                all_goals
                  injection hs with _ hr'
                  have := congrArg Fin.val hr'; dsimp only at this; omega)
        · simp only [hr0, ↓reduceDIte]
          exact hmiss ⟨.u col row, r⟩ (fun c' r' s hs ↦ by
            cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
              cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
                cellSlotVar_mid] at hs <;> try contradiction
            · injection hs with hc' hr'
              have hv := congrArg Fin.val hr'; dsimp only at hv
              have hrEq : r' = ⟨row.1, hr⟩ := Fin.ext hv
              rw [hc', hrEq]; exact hN
            · injection hs with _ hr'
              have := congrArg Fin.val hr'; dsimp only at this; omega)
            (fun c' s hs ↦ by
              cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2, topSlotVar_blBot,
                topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
                  topSlotVar_brTop] at hs <;> try contradiction
              all_goals
                injection hs with _ hr'
                have := congrArg Fin.val hr'; dsimp only at this; omega)
    · simp only [hr, ↓reduceDIte]
      have hrowTop : row = ⟨G.numRows, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
      let cTop : Fin G.numClauses := ⟨col.1 / 3, by omega⟩
      let slot : TopSlot := match col.1 % 3 with | 0 => .u0 | 1 => .u1 | _ => .u2
      have htopVar_eq : topSlotVar G cTop slot = .u col row := by
        dsimp only [slot, cTop]
        rcases (by omega : col.1 % 3 = 0 ∨ col.1 % 3 = 1 ∨ col.1 % 3 = 2) with h0 | h1 | h2
        · rw [h0]; simp only [topSlotVar_u0]; congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact hrowTop.symm
        · rw [h1]; simp only [topSlotVar_u1]; congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact hrowTop.symm
        · rw [h2]; simp only [topSlotVar_u2]; congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact hrowTop.symm
      cases hN : lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s'))
          slot r.1 topClauses with
      | some p => exact hhit_top cTop slot htopVar_eq r p hN
      | none =>
        by_cases hr0 : 0 < row.1
        · simp only [hr0, ↓reduceDIte]
          cases hS : lookupLocalOrange
              (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col ⟨row.1 - 1, by omega⟩) s'))
              .uT r.1 (cellClauses (G.cell col ⟨row.1 - 1, by omega⟩)) with
          | some p =>
            exact hhit_cell col ⟨row.1 - 1, by omega⟩ .uT
              (by rw [cellSlotVar_uT]; congr 1; exact Fin.ext (by dsimp only; omega)) r p hS
          | none =>
            exact hmiss ⟨.u col row, r⟩ (fun c' r' s hs ↦ by
              cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
                cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
                  cellSlotVar_mid] at hs <;> try contradiction
              · injection hs with _ hr'
                have := congrArg Fin.val hr'; dsimp only at this; have := r'.2; omega
              · injection hs with hc' hr'
                have hv := congrArg Fin.val hr'; dsimp only at hv
                have hrEq : r' = ⟨row.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hc', hrEq]; exact hS)
              (fun c' s hs ↦ by
                have hslotEq : s = slot := by
                  cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
                    topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
                      topSlotVar_brTop] at hs <;> try contradiction
                  · injection hs with hc' _
                    have := congrArg Fin.val hc'; dsimp only at this
                    dsimp only [slot]; rw [show col.1 % 3 = 0 by omega]
                    rfl
                  · injection hs with hc' _
                    have := congrArg Fin.val hc'; dsimp only at this
                    dsimp only [slot]; rw [show col.1 % 3 = 1 by omega]
                    rfl
                  · injection hs with hc' _
                    have := congrArg Fin.val hc'; dsimp only at this
                    dsimp only [slot]; rw [show col.1 % 3 = 2 by omega]
                    rfl
                subst hslotEq; exact hN)
        · simp only [hr0, ↓reduceDIte]
          exact hmiss ⟨.u col row, r⟩ (fun c' r' s hs ↦ by
            cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
              cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
                cellSlotVar_mid] at hs <;> try contradiction
            · injection hs with _ hr'; have := congrArg Fin.val hr'; dsimp only at this; have :=
              r'.2; omega
            · injection hs with _ hr'; have := congrArg Fin.val hr'; dsimp only at this; omega)
            (fun c' s hs ↦ by
              have hslotEq : s = slot := by
                cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
                  topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
                    topSlotVar_brTop] at hs <;> try contradiction
                · injection hs with hc' _
                  have := congrArg Fin.val hc'; dsimp only at this
                  dsimp only [slot]; rw [show col.1 % 3 = 0 by omega]
                  rfl
                · injection hs with hc' _
                  have := congrArg Fin.val hc'; dsimp only at this
                  dsimp only [slot]; rw [show col.1 % 3 = 1 by omega]
                  rfl
                · injection hs with hc' _
                  have := congrArg Fin.val hc'; dsimp only at this
                  dsimp only [slot]; rw [show col.1 % 3 = 2 by omega]
                  rfl
              subst hslotEq; exact hN)
  | a1 col row =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange
        (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
        .i1 r.1 (cellClauses (G.cell col row)) with
    | some p => exact hhit_cell col row .i1 (cellSlotVar_i1 G col row) r p hL
    | none =>
      exact hmiss ⟨.a1 col row, r⟩
        (fun c' r' s hs ↦ by
          cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
            cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
              cellSlotVar_mid] at hs <;> try contradiction
          injection hs with hc' hr'; subst hc'; subst hr'; exact hL)
        (fun c' s hs ↦ by cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
          topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
            topSlotVar_brTop] at hs <;> contradiction)
  | a2 col row =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange
        (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
        .i2 r.1 (cellClauses (G.cell col row)) with
    | some p => exact hhit_cell col row .i2 (cellSlotVar_i2 G col row) r p hL
    | none =>
      exact hmiss ⟨.a2 col row, r⟩
        (fun c' r' s hs ↦ by
          cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
            cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
              cellSlotVar_mid] at hs <;> try contradiction
          injection hs with hc' hr'; subst hc'; subst hr'; exact hL)
        (fun c' s hs ↦ by cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
          topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
            topSlotVar_brTop] at hs <;> contradiction)
  | a3 col row =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange
        (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
        .i3 r.1 (cellClauses (G.cell col row)) with
    | some p => exact hhit_cell col row .i3 (cellSlotVar_i3 G col row) r p hL
    | none =>
      exact hmiss ⟨.a3 col row, r⟩
        (fun c' r' s hs ↦ by
          cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
            cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
              cellSlotVar_mid] at hs <;> try contradiction
          injection hs with hc' hr'; subst hc'; subst hr'; exact hL)
        (fun c' s hs ↦ by cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
          topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
            topSlotVar_brTop] at hs <;> contradiction)
  | a4 col row =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange
        (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
        .i4 r.1 (cellClauses (G.cell col row)) with
    | some p => exact hhit_cell col row .i4 (cellSlotVar_i4 G col row) r p hL
    | none =>
      exact hmiss ⟨.a4 col row, r⟩
        (fun c' r' s hs ↦ by
          cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
            cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
              cellSlotVar_mid] at hs <;> try contradiction
          injection hs with hc' hr'; subst hc'; subst hr'; exact hL)
        (fun c' s hs ↦ by cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
          topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
            topSlotVar_brTop] at hs <;> contradiction)
  | mid col row =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange
        (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
        .mid r.1 (cellClauses (G.cell col row)) with
    | some p => exact hhit_cell col row .mid (cellSlotVar_mid G col row) r p hL
    | none =>
      exact hmiss ⟨.mid col row, r⟩
        (fun c' r' s hs ↦ by
          cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
            cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
              cellSlotVar_mid] at hs <;> try contradiction
          injection hs with hc' hr'; subst hc'; subst hr'; exact hL)
        (fun c' s hs ↦ by cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2,
          topSlotVar_blBot, topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
            topSlotVar_brTop] at hs <;> contradiction)
  | topBLBot c =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s'))
        .blBot r.1 topClauses with
    | some p => exact hhit_top c .blBot (topSlotVar_blBot G c) r p hL
    | none =>
      exact hmiss ⟨.topBLBot c, r⟩
        (fun _ _ s hs ↦ by cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB,
          cellSlotVar_uT, cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
            cellSlotVar_mid] at hs <;> contradiction)
        (fun c' s hs ↦ by
          cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2, topSlotVar_blBot,
            topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
              topSlotVar_brTop] at hs <;> try contradiction
          exact hL)
  | topBLTop c =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s'))
        .blTop r.1 topClauses with
    | some p => exact hhit_top c .blTop (topSlotVar_blTop G c) r p hL
    | none =>
      exact hmiss ⟨.topBLTop c, r⟩
        (fun _ _ s hs ↦ by cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB,
          cellSlotVar_uT, cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
            cellSlotVar_mid] at hs <;> contradiction)
        (fun c' s hs ↦ by
          cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2, topSlotVar_blBot,
            topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
              topSlotVar_brTop] at hs <;> try contradiction
          exact hL)
  | topBM c =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s'))
        .bm r.1 topClauses with
    | some p => exact hhit_top c .bm (topSlotVar_bm G c) r p hL
    | none =>
      exact hmiss ⟨.topBM c, r⟩
        (fun _ _ s hs ↦ by cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB,
          cellSlotVar_uT, cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
            cellSlotVar_mid] at hs <;> contradiction)
        (fun c' s hs ↦ by
          cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2, topSlotVar_blBot,
            topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
              topSlotVar_brTop] at hs <;> try contradiction
          exact hL)
  | topBRBot c =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s'))
        .brBot r.1 topClauses with
    | some p => exact hhit_top c .brBot (topSlotVar_brBot G c) r p hL
    | none =>
      exact hmiss ⟨.topBRBot c, r⟩
        (fun _ _ s hs ↦ by cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB,
          cellSlotVar_uT, cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
            cellSlotVar_mid] at hs <;> contradiction)
        (fun c' s hs ↦ by
          cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2, topSlotVar_blBot,
            topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
              topSlotVar_brTop] at hs <;> try contradiction
          exact hL)
  | topBRTop c =>
    dsimp only [gridVarDirectOrangeNat]
    cases hL : lookupLocalOrange (fun s' ↦ templateHalfLen (topSlotTemplate s'))
        .brTop r.1 topClauses with
    | some p => exact hhit_top c .brTop (topSlotVar_brTop G c) r p hL
    | none =>
      exact hmiss ⟨.topBRTop c, r⟩
        (fun _ _ s hs ↦ by cases s <;> simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB,
          cellSlotVar_uT, cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4,
            cellSlotVar_mid] at hs <;> contradiction)
        (fun c' s hs ↦ by
          cases s <;> simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2, topSlotVar_blBot,
            topSlotVar_blTop, topSlotVar_bm, topSlotVar_brBot,
              topSlotVar_brTop] at hs <;> try contradiction
          exact hL)


/-- Direct orange lookup equation for `.h`. -/
theorem gridVarDirectOrangeNat_h (G : PlanarGrid) (col : Fin (3 * G.numClauses + 1))
    (row : Fin G.numRows) (r : Fin (gridVarLen G (.h col row))) :
    gridVarDirectOrangeNat G (.h col row) r =
      let cHL k s := templateHalfLen (cellSlotTemplate k s)
      let base := gridVarPtNat G (.h col row) (2 * r.1 + 1)
      let eastOpt :=
        if hc : col.1 < 3 * G.numClauses then
          match lookupLocalOrange (cHL (G.cell ⟨col.1, hc⟩ row)) .hL r.1
              (cellClauses (G.cell ⟨col.1, hc⟩ row)) with
          | some p => some (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
          | none => none
        else none
      match eastOpt with
      | some q => q
      | none =>
        if hc : 0 < col.1 then
          match lookupLocalOrange (cHL (G.cell ⟨col.1 - 1, by omega⟩ row)) .hR r.1
              (cellClauses (G.cell ⟨col.1 - 1, by omega⟩ row)) with
          | some p => (p.1 + 3200 * (col.1 - 1), p.2 + 4000 * row.1)
          | none => base
        else base := rfl

/-- Direct orange lookup equation for `.u`. -/
theorem gridVarDirectOrangeNat_u (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin (G.numRows + 1)) (r : Fin (gridVarLen G (.u col row))) :
    gridVarDirectOrangeNat G (.u col row) r =
      let cHL k s := templateHalfLen (cellSlotTemplate k s)
      let tHL s := templateHalfLen (topSlotTemplate s)
      let base := gridVarPtNat G (.u col row) (2 * r.1 + 1)
      let northOpt :=
        if hr : row.1 < G.numRows then
          match lookupLocalOrange (cHL (G.cell col ⟨row.1, hr⟩)) .uB r.1
              (cellClauses (G.cell col ⟨row.1, hr⟩)) with
          | some p => some (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
          | none => none
        else
          let slot : TopSlot := match col.1 % 3 with | 0 => .u0 | 1 => .u1 | _ => .u2
          match lookupLocalOrange tHL slot r.1 topClauses with
          | some p => some (p.1 + 9600 * (col.1 / 3), p.2 + 4000 * G.numRows)
          | none => none
      match northOpt with
      | some q => q
      | none =>
        if hr : 0 < row.1 then
          match lookupLocalOrange (cHL (G.cell col ⟨row.1 - 1, by omega⟩)) .uT r.1
              (cellClauses (G.cell col ⟨row.1 - 1, by omega⟩)) with
          | some p => (p.1 + 3200 * col.1, p.2 + 4000 * (row.1 - 1))
          | none => base
        else base := rfl

/-- Direct orange lookup equation for `.a1`. -/
theorem gridVarDirectOrangeNat_a1 (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (r : Fin (gridVarLen G (.a1 col row))) :
    gridVarDirectOrangeNat G (.a1 col row) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s))
          .i1 r.1 (cellClauses (G.cell col row)) with
      | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
      | none => gridVarPtNat G (.a1 col row) (2 * r.1 + 1) := rfl
/-- Direct orange lookup equation for `.a2`. -/
theorem gridVarDirectOrangeNat_a2 (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (r : Fin (gridVarLen G (.a2 col row))) :
    gridVarDirectOrangeNat G (.a2 col row) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s))
          .i2 r.1 (cellClauses (G.cell col row)) with
      | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
      | none => gridVarPtNat G (.a2 col row) (2 * r.1 + 1) := rfl
/-- Direct orange lookup equation for `.a3`. -/
theorem gridVarDirectOrangeNat_a3 (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (r : Fin (gridVarLen G (.a3 col row))) :
    gridVarDirectOrangeNat G (.a3 col row) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s))
          .i3 r.1 (cellClauses (G.cell col row)) with
      | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
      | none => gridVarPtNat G (.a3 col row) (2 * r.1 + 1) := rfl
/-- Direct orange lookup equation for `.a4`. -/
theorem gridVarDirectOrangeNat_a4 (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (r : Fin (gridVarLen G (.a4 col row))) :
    gridVarDirectOrangeNat G (.a4 col row) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s))
          .i4 r.1 (cellClauses (G.cell col row)) with
      | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
      | none => gridVarPtNat G (.a4 col row) (2 * r.1 + 1) := rfl
/-- Direct orange lookup equation for `.mid`. -/
theorem gridVarDirectOrangeNat_mid (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (r : Fin (gridVarLen G (.mid col row))) :
    gridVarDirectOrangeNat G (.mid col row) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s))
          .mid r.1 (cellClauses (G.cell col row)) with
      | some p => (p.1 + 3200 * col.1, p.2 + 4000 * row.1)
      | none => gridVarPtNat G (.mid col row) (2 * r.1 + 1) := rfl
/-- Direct orange lookup equation for `.topBLBot`. -/
theorem gridVarDirectOrangeNat_topBLBot (G : PlanarGrid) (c : Fin G.numClauses)
    (r : Fin (gridVarLen G (.topBLBot c))) :
    gridVarDirectOrangeNat G (.topBLBot c) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s))
          .blBot r.1 topClauses with
      | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
      | none => gridVarPtNat G (.topBLBot c) (2 * r.1 + 1) := rfl
/-- Direct orange lookup equation for `.topBLTop`. -/
theorem gridVarDirectOrangeNat_topBLTop (G : PlanarGrid) (c : Fin G.numClauses)
    (r : Fin (gridVarLen G (.topBLTop c))) :
    gridVarDirectOrangeNat G (.topBLTop c) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s))
          .blTop r.1 topClauses with
      | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
      | none => gridVarPtNat G (.topBLTop c) (2 * r.1 + 1) := rfl
/-- Direct orange lookup equation for `.topBM`. -/
theorem gridVarDirectOrangeNat_topBM (G : PlanarGrid) (c : Fin G.numClauses)
    (r : Fin (gridVarLen G (.topBM c))) :
    gridVarDirectOrangeNat G (.topBM c) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s))
          .bm r.1 topClauses with
      | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
      | none => gridVarPtNat G (.topBM c) (2 * r.1 + 1) := rfl
/-- Direct orange lookup equation for `.topBRBot`. -/
theorem gridVarDirectOrangeNat_topBRBot (G : PlanarGrid) (c : Fin G.numClauses)
    (r : Fin (gridVarLen G (.topBRBot c))) :
    gridVarDirectOrangeNat G (.topBRBot c) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s))
          .brBot r.1 topClauses with
      | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
      | none => gridVarPtNat G (.topBRBot c) (2 * r.1 + 1) := rfl
/-- Direct orange lookup equation for `.topBRTop`. -/
theorem gridVarDirectOrangeNat_topBRTop (G : PlanarGrid) (c : Fin G.numClauses)
    (r : Fin (gridVarLen G (.topBRTop c))) :
    gridVarDirectOrangeNat G (.topBRTop c) r =
      match lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s))
          .brTop r.1 topClauses with
      | some p => (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows)
      | none => gridVarPtNat G (.topBRTop c) (2 * r.1 + 1) := rfl

end DirectOrangeLookup


end Papers.arxiv_2503_02715
