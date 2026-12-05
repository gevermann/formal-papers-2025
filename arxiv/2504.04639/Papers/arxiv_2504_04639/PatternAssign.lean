module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.PatternBlocks

/-!
# Section-Wise Assignment Extraction and Construction for `PatternBlockSpec`

This module equips `PatternBlockSpec` with clean, index-free bridges in both directions:

- **Extraction (`valAt`, `valAt_eq_of_mem_blockEqs`)**: read any variable value from a
  `MinorAssignment (spec.blockCond J) N` at its expected positive arity and directly extract
  minor equations from `globEqs`, `relGadget`, `originGadget`, and `stepAt`.
- **Construction (`StepGadget.Sat`, `blockAssign_of_sections`)**: construct a satisfying
  `MinorAssignment (spec.blockCond J) M` from per-section element providers by checking only the
  local gadget equations and projection compatibilities.
-/

public section

namespace Papers.arxiv_2504_04639

/-! ### Raw Minor Map and Assignment Extraction -/

/-- Interpret a validated raw minor-map list `m` as a function `Fin n₂ → Fin n₁`. -/
@[expose] def rawMinorMap {n₁ n₂ : ℕ+} (m : List ℕ) (hlen : m.length = n₂.val)
    (hlt : ∀ y ∈ m, y < n₁.val) : Fin n₂ → Fin n₁ :=
  fun k => ⟨m[k.val]'(by rw [hlen]; exact k.isLt), hlt _ (List.getElem_mem _)⟩

/-- Evaluate `rawMinorMap` at index `k`. -/
@[simp] theorem rawMinorMap_val {n₁ n₂ : ℕ+} (m : List ℕ) (hlen : m.length = n₂.val)
    (hlt : ∀ y ∈ m, y < n₁.val) (k : Fin n₂) :
    (rawMinorMap m hlen hlt k).val = m[k.val]'(by rw [hlen]; exact k.isLt) := rfl

/-- Build a `MinorAssignment (spec.blockCond J) M` from a parallel list `vals` of arity-tagged
minion elements matching `spec.blockArs J`, checking each raw equation directly on `vals`. -/
def PatternBlockSpec.blockAssign_mkList {sig : RelSig} {h : ℕ+} (spec : PatternBlockSpec sig h)
    {M : Minion} (J : FinRelStruct sig)
    (vals : List (Σ n : ℕ+, M.Elem n))
    (hars : vals.map (fun x => x.1.val) = spec.blockArs J)
    (hsat : ∀ (e : RawMinorEq) (he : e ∈ spec.blockEqs J),
      let hev := (spec.blockCondValid J).2 e he
      have hl : e.1.1 < vals.length := by
        have := congrArg List.length hars; simp at this; omega
      have hr : e.1.2 < vals.length := by
        have := congrArg List.length hars; simp at this; omega
      have hlen : e.2.length = (vals[e.1.2]'hr).1.val := by
        have h1 := hev.2.2.1
        rw [List.getD_eq_getElem _ _ hev.2.1] at h1
        have h2 := congrArg (fun l => l[e.1.2]?) hars
        rw [List.getElem?_eq_getElem (by simp [hr]), List.getElem?_eq_getElem hev.2.1] at h2
        simp only [List.getElem_map, Option.some.injEq] at h2
        omega
      (vals[e.1.1]'hl).2 = M.minor (vals[e.1.2]'hr).2 (fun k =>
        have hk : k.val < e.2.length := by rw [hlen]; exact k.isLt
        have hlt : e.2[k.val]'hk < (vals[e.1.1]'hl).1.val := by
          have h1 := hev.2.2.2 e.2[k.val] (List.getElem_mem hk)
          rw [List.getD_eq_getElem _ _ hev.1] at h1
          have h2 := congrArg (fun l => l[e.1.1]?) hars
          rw [List.getElem?_eq_getElem (by simp [hl]), List.getElem?_eq_getElem hev.1] at h2
          simp only [List.getElem_map, Option.some.injEq] at h2
          omega
        ⟨e.2[k.val]'hk, hlt⟩)) :
    MinorAssignment (spec.blockCond J) M :=
  have hlenV : vals.length = (spec.blockArs J).length := by
    have := congrArg List.length hars; simpa using this
  have harAt : ∀ (i : Fin (spec.blockArs J).length),
      (vals[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlenV.symm)).1 = ((spec.blockCond J).varAr i).val :=
    fun i => by
      apply PNat.eq
      have h2 := congrArg (fun l => l[i.val]?) hars
      rw [List.getElem?_eq_getElem (by
        simp only [List.length_map]; exact Nat.lt_of_lt_of_eq i.isLt hlenV.symm),
        List.getElem?_eq_getElem i.isLt] at h2
      simp only [List.getElem_map, Option.some.injEq] at h2
      exact h2
  minorAssignment_mkRaw
    (fun i => cast (congrArg M.Elem (harAt i))
      (vals[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlenV.symm)).2)
    fun e he => by
      have hEq := hsat e he
      set i1 : Fin (spec.blockArs J).length := ⟨e.1.1, ((spec.blockCondValid J).2 e he).1⟩
      set i2 : Fin (spec.blockArs J).length := ⟨e.1.2, ((spec.blockCondValid J).2 e he).2.1⟩
      have h1 := harAt i1
      have h2 := harAt i2
      have hcast : ∀ {n₁ n₂ m₁ m₂ : ℕ+} (hn₁ : n₁ = m₁) (hn₂ : n₂ = m₂)
          (x : M.Elem n₁) (y : M.Elem n₂)
          (π : Fin n₂ → Fin n₁) (π' : Fin m₂ → Fin m₁),
          x = M.minor y π →
          (∀ k : Fin n₂, (π k).val = (π' ⟨k.val, hn₂ ▸ k.isLt⟩).val) →
          cast (congrArg M.Elem hn₁) x = M.minor (cast (congrArg M.Elem hn₂) y) π' := by
        intro n₁ n₂ m₁ m₂ hn₁ hn₂ x y π π' hxy hπ
        subst hn₁; subst hn₂
        have : π = π' := funext fun k => Fin.ext (hπ k)
        simpa [this] using hxy
      exact hcast h1 h2 _ _ _ _ hEq fun _ => rfl

section AssignmentExtract

variable {sig : RelSig} {h : ℕ+} (spec : PatternBlockSpec sig h)

/-- Read the value assigned to variable index `i` at its known positive arity `n`. -/
@[expose] def PatternBlockSpec.valAt {N : Minion} (J : FinRelStruct sig)
    (a : MinorAssignment (spec.blockCond J) N) (i : ℕ) (hi : i < (spec.blockArs J).length)
    {n : ℕ+} (hn : (spec.blockArs J).getD i 0 = n.val) : N.Elem n :=
  cast (congrArg N.Elem (PNat.eq (by
    change (spec.blockArs J)[i]'hi = n.val
    rw [← List.getD_eq_getElem (spec.blockArs J) 0 hi]
    exact hn))) (a.val ⟨i, hi⟩)

/-- `valAt` at `blockVarV J v` agrees with the cast vertex assignment used in `PatternInstance`. -/
theorem PatternBlockSpec.valAt_blockVarV {N : Minion} (J : FinRelStruct sig)
    (a : MinorAssignment (spec.blockCond J) N) (v : Fin J.size) :
    spec.valAt J a ((spec.globArs J.size).length + v.val) (spec.vert_lt J v.isLt)
      (spec.blockArs_getD_vert J v.isLt) =
      cast (congrArg N.Elem (spec.blockVarV_ar J v)) (a.val (spec.blockVarV J v)) := rfl

/-- `valAt` at `blockVarR J R r` agrees with the cast relation assignment used in
`PatternInstance`. -/
theorem PatternBlockSpec.valAt_blockVarR {N : Minion} (J : FinRelStruct sig)
    (a : MinorAssignment (spec.blockCond J) N) (R : sig.Sym) (r : Fin (J.rels R).length) :
    spec.valAt J a (spec.relBase J R r.val)
      (by simpa using (spec.rel_lt J R r.isLt (j := 0)
        (by dsimp only [PatternBlockSpec.relStride]; omega)))
      (by
        have h1 := spec.blockArs_getD_rel J R r.isLt (j := 0)
          (by dsimp only [PatternBlockSpec.relStride]; omega)
        simpa using h1) =
      cast (congrArg N.Elem (spec.blockVarR_ar J R r)) (a.val (spec.blockVarR J R r)) := rfl

/-- Extract the minor identity enforced by any raw equation `e ∈ spec.blockEqs J` at known arities
`n₁, n₂`. -/
theorem PatternBlockSpec.valAt_eq_of_mem_blockEqs {N : Minion} (J : FinRelStruct sig)
    (a : MinorAssignment (spec.blockCond J) N) {e : RawMinorEq} (he : e ∈ spec.blockEqs J)
    {n₁ n₂ : ℕ+}
    (h1 : (spec.blockArs J).getD e.1.1 0 = n₁.val)
    (h2 : (spec.blockArs J).getD e.1.2 0 = n₂.val) :
    let hev := (spec.blockCondValid J).2 e he
    spec.valAt J a e.1.1 hev.1 h1 =
      N.minor (spec.valAt J a e.1.2 hev.2.1 h2)
        (rawMinorMap e.2 (hev.2.2.1.trans h2) (fun y hy => h1 ▸ hev.2.2.2 y hy)) := by
  have hsat := minorAssignment_ofRaw_mem a he
  have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ+} (ha₁ : a₁ = b₁) (ha₂ : a₂ = b₂)
      (x : N.Elem a₁) (y : N.Elem a₂)
      (π : Fin a₂ → Fin a₁) (π' : Fin b₂ → Fin b₁),
      x = N.minor y π →
      (∀ k : Fin a₂, (π k).val = (π' ⟨k.val, ha₂ ▸ k.isLt⟩).val) →
      cast (congrArg N.Elem ha₁) x = N.minor (cast (congrArg N.Elem ha₂) y) π' := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ x y π π' hxy hπ
    subst ha₁; subst ha₂
    have : π = π' := funext fun k => Fin.ext (hπ k)
    simpa [this] using hxy
  dsimp only [PatternBlockSpec.valAt]
  have ha₁ : ((spec.blockCond J).varAr ⟨e.1.1, ((spec.blockCondValid J).2 e he).1⟩).val = n₁ :=
    PNat.eq (by
      change (spec.blockArs J)[e.1.1]'((spec.blockCondValid J).2 e he).1 = n₁.val
      rw [← List.getD_eq_getElem (spec.blockArs J) 0 ((spec.blockCondValid J).2 e he).1]; exact h1)
  have ha₂ : ((spec.blockCond J).varAr ⟨e.1.2, ((spec.blockCondValid J).2 e he).2.1⟩).val = n₂ :=
    PNat.eq (by
      change (spec.blockArs J)[e.1.2]'((spec.blockCondValid J).2 e he).2.1 = n₂.val
      rw [← List.getD_eq_getElem (spec.blockArs J) 0 ((spec.blockCondValid J).2 e he).2.1]
      exact h2)
  exact hcast ha₁ ha₂ _ _ _ _ hsat fun _ => rfl

end AssignmentExtract

/-! ### Section-Wise Satisfying Assignment Builder -/

/-- Local satisfaction of a `StepGadget` on arity-tagged elements `(prev, next, ref, glob, aux)`. -/
@[expose] def StepGadget.Sat {M : Minion} (g : StepGadget)
    (prev next ref : Σ n : ℕ+, M.Elem n) (glob aux : List (Σ n : ℕ+, M.Elem n)) : Prop :=
  ∀ e ∈ g.eqs,
    let l := match e.lhs with
      | .prev => prev | .next => next | .ref => ref
      | .glob k => glob.getD k prev | .aux k => aux.getD k prev
    let r := match e.rhs with
      | .prev => prev | .next => next | .ref => ref
      | .glob k => glob.getD k prev | .aux k => aux.getD k prev
    ∃ (hlen : e.map.length = r.1.val) (hlt : ∀ y ∈ e.map, y < l.1.val),
      l.2 = M.minor r.2 (rawMinorMap e.map hlen hlt)

section AssignmentBuild

variable {sig : RelSig} {h : ℕ+} (spec : PatternBlockSpec sig h)

private theorem length_flatMap_sum {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, ih]

private theorem getElem_flatMap_prefix {α β : Type*} (l : List α) (f : α → List β)
    (k j : ℕ) (hk : k < l.length) (hj : j < (f (l[k]'hk)).length) :
    let off := ((l.take k).map fun x => (f x).length).sum
    ∃ hlt : off + j < (l.flatMap f).length,
      (l.flatMap f)[off + j]'hlt = (f (l[k]'hk))[j]'hj := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons,
        List.getElem_cons_zero] at hj ⊢
      exact ⟨by simp only [List.length_append]; omega, List.getElem_append_left hj⟩
    | succ k =>
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      simp only [List.getElem_cons_succ] at hj ⊢
      obtain ⟨hlt, hEq⟩ := ih k hk' hj
      have hlen : (((a :: rest).take (k + 1)).map fun x => (f x).length).sum + j =
          (f a).length + (((rest.take k).map fun x => (f x).length).sum + j) := by
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      have hlt' : (((a :: rest).take (k + 1)).map fun x => (f x).length).sum + j <
          ((a :: rest).flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append]; omega
      refine ⟨hlt', ?_⟩
      have hcongr : ∀ {l : List β} {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : n₁ < l.length)
          (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 := fun hn h1 h2 => by subst hn; rfl
      have hlt2 : (f a).length + (((rest.take k).map fun x => (f x).length).sum + j) <
          (f a ++ rest.flatMap f).length := by simp only [List.length_append]; omega
      change (f a ++ rest.flatMap f)[_]'(by simpa [List.flatMap_cons] using hlt') = _
      rw [hcongr hlen _ hlt2, List.getElem_append_right (Nat.le_add_right _ _)]
      rw [hcongr (Nat.add_sub_cancel_left _ _) _ hlt]
      exact hEq

private theorem rawRel_len_eq (J : FinRelStruct sig) (R : sig.Sym) :
    ((finRelStructToRaw J).2.getD (FinEnum.equiv R).val []).length = (J.rels R).length := by
  rw [finRelStructToRaw_snd, List.getD_eq_getElem _ _ (by simp [(FinEnum.equiv R).isLt]),
    List.getElem_map]
  have hR : (FinEnum.equiv (α := sig.Sym)).symm
      ((List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv R).val]'(by
        simp [(FinEnum.equiv R).isLt])) = R := by simp [List.getElem_finRange]
  rw [hR, List.length_map]

private theorem rawRel_entry_eq (J : FinRelStruct sig) (R : sig.Sym)
    {r : ℕ} (hr : r < (J.rels R).length) (i : Fin (sig.ar R)) :
    (((finRelStructToRaw J).2.getD (FinEnum.equiv R).val []).getD r []).getD i.val 0 =
      (((J.rels R)[r]'hr) i).val := by
  have htbl : (finRelStructToRaw J).2.getD (FinEnum.equiv R).val [] =
      (J.rels R).map fun t => (List.finRange (sig.ar R)).map fun j => (t j).val := by
    rw [finRelStructToRaw_snd, List.getD_eq_getElem _ _ (by simp [(FinEnum.equiv R).isLt]),
      List.getElem_map]
    have hR : (FinEnum.equiv (α := sig.Sym)).symm
        ((List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv R).val]'(by
          simp [(FinEnum.equiv R).isLt])) = R := by simp [List.getElem_finRange]
    rw [hR]
  rw [htbl]
  have h1 := List.getD_eq_getElem
    ((J.rels R).map fun t => (List.finRange (sig.ar R)).map fun j => (t j).val) [] (n := r)
    (by simp [hr])
  rw [h1, List.getElem_map]
  have h2 := List.getD_eq_getElem
    ((List.finRange (sig.ar R)).map fun j => (((J.rels R)[r]'hr) j).val) 0 (n := i.val)
    (by simp [i.isLt])
  rw [h2, List.getElem_map, List.getElem_finRange]
  rfl

/-- Build a `MinorAssignment (spec.blockCond J) M` from per-section witnesses by checking only
global equations, projection compatibility, relation gadgets, origin gadgets, and climb step
gadgets. -/
def PatternBlockSpec.blockAssign_of_sections {M : Minion} (J : FinRelStruct sig)
    (globVals : List (Σ n : ℕ+, M.Elem n))
    (hglobArs : globVals.map (fun x => x.1.val) = spec.globArs J.size)
    (vertVals : Fin J.size → M.Elem spec.domAr)
    (relVals : (R : sig.Sym) → Fin (J.rels R).length → M.Elem (spec.relAr R))
    (relAuxVals : (R : sig.Sym) → Fin (J.rels R).length → List (Σ n : ℕ+, M.Elem n))
    (hrelAuxArs : ∀ R r, (relAuxVals R r).map (fun x => x.1.val) = (spec.relGadget R).auxArs)
    (origAuxVals : Fin J.size → List (Σ n : ℕ+, M.Elem n))
    (horigAuxArs : ∀ v, (origAuxVals v).map (fun x => x.1.val) = spec.originGadget.auxArs)
    (stepNodeVals : (v : Fin J.size) → Fin ((spec.steps J).getD v.val []).length →
      M.Elem spec.domAr)
    (stepAuxVals : (v : Fin J.size) → (s : Fin ((spec.steps J).getD v.val []).length) →
      List (Σ n : ℕ+, M.Elem n))
    (hstepAuxArs : ∀ v s,
      (stepAuxVals v s).map (fun x => x.1.val) =
        (spec.stepAt (((spec.steps J).getD v.val []).getD s.val 0)).auxArs)
    -- 1. Global prefix equations
    (hglobSat : ∀ (e : RawMinorEq) (he : e ∈ spec.globEqs J.size),
      let hev := (spec.globValid J.size).2 e he
      have hl : e.1.1 < globVals.length := by
        have := congrArg List.length hglobArs; simp at this; omega
      have hr : e.1.2 < globVals.length := by
        have := congrArg List.length hglobArs; simp at this; omega
      ∃ (hlen : e.2.length = (globVals[e.1.2]'hr).1.val)
        (hlt : ∀ y ∈ e.2, y < (globVals[e.1.1]'hl).1.val),
        (globVals[e.1.1]'hl).2 = M.minor (globVals[e.1.2]'hr).2 (rawMinorMap e.2 hlen hlt))
    -- 2. Relation projection compatibility
    (hcompatSat : ∀ (R : sig.Sym) (r : Fin (J.rels R).length) (i : Fin (sig.ar R)),
      vertVals (((J.rels R)[r.val]'r.isLt) i) =
        M.minor (relVals R r)
          (rawMinorMap (spec.projMap R i) (spec.projMap_len R i) (spec.projMap_lt R i)))
    -- 3. Relation gadgets
    (hrelSat : ∀ (R : sig.Sym) (r : Fin (J.rels R).length),
      let refEl := globVals[spec.refIdx J.size]'(by
        have := congrArg List.length hglobArs; simp at this
        have := spec.refIdx_lt J.size; omega)
      (spec.relGadget R).Sat ⟨spec.relAr R, relVals R r⟩ ⟨spec.relAr R, relVals R r⟩
        refEl globVals (relAuxVals R r))
    -- 4. Origin gadgets
    (horigSat : ∀ (v : Fin J.size),
      let refEl := globVals[spec.refIdx J.size]'(by
        have := congrArg List.length hglobArs; simp at this
        have := spec.refIdx_lt J.size; omega)
      let n0 : M.Elem spec.domAr :=
        if h0 : 0 < ((spec.steps J).getD v.val []).length then stepNodeVals v ⟨0, h0⟩
        else vertVals v
      spec.originGadget.Sat ⟨spec.domAr, n0⟩ ⟨spec.domAr, n0⟩ refEl globVals (origAuxVals v))
    -- 5. Climb step gadgets
    (hstepSat : ∀ (v : Fin J.size) (s : Fin ((spec.steps J).getD v.val []).length),
      let refEl := globVals[spec.refIdx J.size]'(by
        have := congrArg List.length hglobArs; simp at this
        have := spec.refIdx_lt J.size; omega)
      let nextEl : M.Elem spec.domAr :=
        if hs1 : s.val + 1 < ((spec.steps J).getD v.val []).length then
          stepNodeVals v ⟨s.val + 1, hs1⟩
        else vertVals v
      (spec.stepAt (((spec.steps J).getD v.val []).getD s.val 0)).Sat
        ⟨spec.domAr, stepNodeVals v s⟩ ⟨spec.domAr, nextEl⟩ refEl globVals (stepAuxVals v s)) :
    MinorAssignment (spec.blockCond J) M := by
  let vVals : List (Σ n : ℕ+, M.Elem n) :=
    (List.finRange J.size).map fun v => ⟨spec.domAr, vertVals v⟩
  let relSecVals (R : sig.Sym) : List (Σ n : ℕ+, M.Elem n) :=
    (List.finRange (J.rels R).length).flatMap fun r =>
      ⟨spec.relAr R, relVals R r⟩ :: relAuxVals R r
  let allRelVals : List (Σ n : ℕ+, M.Elem n) :=
    (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
      relSecVals ((FinEnum.equiv (α := sig.Sym)).symm idx)
  let vClimbVals (v : Fin J.size) : List (Σ n : ℕ+, M.Elem n) :=
    origAuxVals v ++
      (List.finRange ((spec.steps J).getD v.val []).length).flatMap fun s =>
        ⟨spec.domAr, stepNodeVals v s⟩ :: stepAuxVals v s
  let allClimbVals : List (Σ n : ℕ+, M.Elem n) :=
    (List.finRange J.size).flatMap vClimbVals
  let vals : List (Σ n : ℕ+, M.Elem n) := globVals ++ vVals ++ allRelVals ++ allClimbVals
  have hrelSecMap : ∀ R, (relSecVals R).map (fun x => x.1.val) = spec.relSecArs J R := by
    intro R
    rw [spec.relSecArs_eq J R]
    simp only [relSecVals, List.map_flatMap]
    have h1 : (List.finRange (J.rels R).length).flatMap
        (fun r => (⟨spec.relAr R, relVals R r⟩ :: relAuxVals R r).map (fun x => x.1.val)) =
        (List.finRange (J.rels R).length).flatMap
          (fun _ => (spec.relAr R).val :: (spec.relGadget R).auxArs) := by
      refine List.flatMap_congr fun r _ => ?_
      simp only [List.map_cons, hrelAuxArs R r]
    rw [h1]
    have hfr : List.range (J.rels R).length = (List.finRange (J.rels R).length).map Fin.val := by
      refine List.ext_getElem (by simp) fun i hi1 _ => by simp
    rw [hfr, List.flatMap_map]
  have hvClimbMap : ∀ v : Fin J.size,
      (vClimbVals v).map (fun x => x.1.val) = spec.vClimbArs J v.val := by
    intro v
    rw [spec.vClimbArs_eq J v.val]
    simp only [vClimbVals, List.map_append, horigAuxArs v, List.map_flatMap]
    congr 1
    have h1 : (List.finRange ((spec.steps J).getD v.val []).length).flatMap
        (fun s => (⟨spec.domAr, stepNodeVals v s⟩ :: stepAuxVals v s).map (fun x => x.1.val)) =
        (List.finRange ((spec.steps J).getD v.val []).length).flatMap
          (fun s => spec.domAr.val ::
            (spec.stepAt (((spec.steps J).getD v.val []).getD s.val 0)).auxArs) := by
      refine List.flatMap_congr fun s _ => ?_
      simp only [List.map_cons, hstepAuxArs v s]
    rw [h1]
    have hst : (spec.steps J).getD v.val [] =
        (List.finRange ((spec.steps J).getD v.val []).length).map
          (fun s => ((spec.steps J).getD v.val []).getD s.val 0) := by
      refine List.ext_getElem (by simp) fun i hi1 _ => ?_
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      exact (List.getD_eq_getElem _ _ hi1).symm
    conv_rhs => rw [hst, List.flatMap_map]
  have hars : vals.map (fun x => x.1.val) = spec.blockArs J := by
    rw [spec.blockArs_eq J]
    simp only [vals, List.map_append, hglobArs]
    congr 1
    · congr 1
      · congr 1
        simp only [vVals, List.map_map]
        refine List.ext_getElem (by simp) fun i hi1 _ => by simp
      · simp only [allRelVals, List.map_flatMap]
        exact List.flatMap_congr fun idx _ => hrelSecMap _
    · simp only [allClimbVals, List.map_flatMap]
      have hfr : List.range J.size = (List.finRange J.size).map Fin.val :=
        List.ext_getElem (by simp) fun i hi1 _ => by simp
      rw [hfr, List.flatMap_map]
      exact List.flatMap_congr fun v _ => hvClimbMap v
  have hlenG : globVals.length = (spec.globArs J.size).length := by
    have := congrArg List.length hglobArs; simpa using this
  have hlenV : vVals.length = J.size := by simp [vVals]
  have hlenRelSec : ∀ R, (relSecVals R).length = (J.rels R).length * spec.relStride R := by
    intro R
    have := congrArg List.length (hrelSecMap R)
    rw [List.length_map] at this
    exact this.trans (spec.length_relSecArs J R)
  have hlenAllRel : allRelVals.length =
      spec.climbStart J - ((spec.globArs J.size).length + J.size) := by
    rw [length_flatMap_sum, spec.climbStart_sub_prefix J]
    have hm : ((List.finRange (FinEnum.card sig.Sym)).map fun idx =>
        (relSecVals ((FinEnum.equiv (α := sig.Sym)).symm idx)).length) =
        ((List.finRange (FinEnum.card sig.Sym)).map fun idx =>
          (J.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length *
            spec.relStride ((FinEnum.equiv (α := sig.Sym)).symm idx)) :=
      List.map_congr_left fun idx _ => hlenRelSec _
    rw [hm]
  have hlenVClimb : ∀ v : Fin J.size, (vClimbVals v).length = spec.vBlockLen J v.val := by
    intro v
    have := congrArg List.length (hvClimbMap v)
    rw [List.length_map] at this
    exact this.trans (spec.length_vClimbArs J v.val)
  have hlenAll : vals.length = (spec.blockArs J).length := by
    have := congrArg List.length hars; simpa using this
  -- Lookup lemmas on `vals`
  have hgetGlob : ∀ (k : ℕ) (hk : k < (spec.globArs J.size).length) (hkl : k < vals.length),
      vals[k]'hkl = globVals[k]'(by omega) := by
    intro k hk hkl
    simp only [vals]
    rw [List.getElem_append_left (by simp [List.length_append, hlenG, hlenV]; omega),
      List.getElem_append_left (by simp [List.length_append, hlenG, hlenV]; omega),
      List.getElem_append_left (by omega)]
  have hgetVert : ∀ (v : Fin J.size) (hvl : (spec.globArs J.size).length + v.val < vals.length),
      vals[(spec.globArs J.size).length + v.val]'hvl = ⟨spec.domAr, vertVals v⟩ := by
    intro v hvl
    simp only [vals]
    rw [List.getElem_append_left
        (by rw [List.length_append, List.length_append, hlenG, hlenV]; omega),
      List.getElem_append_left (by rw [List.length_append, hlenG, hlenV]; omega),
      List.getElem_append_right (by omega)]
    simp [vVals, hlenG]
  have hgetRel : ∀ (R : sig.Sym) (r : Fin (J.rels R).length) (j : ℕ) (hj : j < spec.relStride R)
      (hlt : spec.relBase J R r.val + j < vals.length),
      vals[spec.relBase J R r.val + j]'hlt =
        (⟨spec.relAr R, relVals R r⟩ :: relAuxVals R r)[j]'(by
          have h1 := congrArg List.length (hrelAuxArs R r)
          simp only [List.length_map] at h1
          rw [spec.relStride_eq R] at hj
          simp only [List.length_cons]; omega) := by
    intro R r j hj hlt
    have h12 : (globVals ++ vVals).length = (spec.globArs J.size).length + J.size := by
      simp [hlenG, hlenV]
    have hlt123 : spec.relBase J R r.val + j < (globVals ++ vVals ++ allRelVals).length := by
      rw [List.length_append, h12, hlenAllRel]
      have hge12 := spec.climbStart_ge J
      have hbaseLt := spec.relBase_add_lt_climbStart J R r.isLt hj
      omega
    have hge12 : (globVals ++ vVals).length ≤ spec.relBase J R r.val + j := by
      rw [h12]; have := spec.relBase_ge_prefix J R r.val; omega
    simp only [vals]
    rw [List.getElem_append_left hlt123, List.getElem_append_right hge12]
    have hidx1 : spec.relBase J R r.val + j - (globVals ++ vVals).length =
        (((List.finRange (FinEnum.card sig.Sym)).take (FinEnum.equiv R).val).map fun idx =>
          (relSecVals ((FinEnum.equiv (α := sig.Sym)).symm idx)).length).sum +
          (r.val * spec.relStride R + j) := by
      rw [h12, spec.relBase_add_sub_prefix J R r.val j]
      have hm : (((List.finRange (FinEnum.card sig.Sym)).take (FinEnum.equiv R).val).map fun idx =>
          (relSecVals ((FinEnum.equiv (α := sig.Sym)).symm idx)).length) =
          (((List.finRange (FinEnum.card sig.Sym)).take (FinEnum.equiv R).val).map fun idx =>
            (J.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length *
              spec.relStride ((FinEnum.equiv (α := sig.Sym)).symm idx)) :=
        List.map_congr_left fun idx _ => hlenRelSec _
      rw [hm]
    have hsym : (FinEnum.equiv (α := sig.Sym)).symm
        ((List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv R).val]'(by
          simp [(FinEnum.equiv R).isLt])) = R := by simp [List.getElem_finRange]
    have hmul : (r.val + 1) * spec.relStride R ≤ (J.rels R).length * spec.relStride R :=
      Nat.mul_le_mul_right _ r.isLt
    rw [Nat.succ_mul] at hmul
    obtain ⟨hltA, hEqA⟩ := getElem_flatMap_prefix (List.finRange (FinEnum.card sig.Sym))
      (fun idx => relSecVals ((FinEnum.equiv (α := sig.Sym)).symm idx))
      (FinEnum.equiv R).val (r.val * spec.relStride R + j)
      (by simp [(FinEnum.equiv R).isLt])
      (by rw [hsym, hlenRelSec R]; omega)
    have hcongr : ∀ {l : List (Σ n : ℕ+, M.Elem n)} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        (h1 : n₁ < l.length) (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 :=
      fun hn h1 h2 => by subst hn; rfl
    have hstep1 : allRelVals[spec.relBase J R r.val + j - (globVals ++ vVals).length]'(by
        have := hlt123; rw [List.length_append] at this; omega) =
        (relSecVals R)[r.val * spec.relStride R + j]'(by rw [hlenRelSec R]; omega) := by
      dsimp only [allRelVals]
      rw [hcongr hidx1 _ hltA, hEqA]
      generalize_proofs _ hp1 hp2
      revert hp1 hp2; rw [hsym]; intro _ _; rfl
    rw [hstep1]
    have hlenItem : ∀ s : Fin (J.rels R).length,
        (⟨spec.relAr R, relVals R s⟩ :: relAuxVals R s).length = spec.relStride R := by
      intro s
      have h1 := congrArg List.length (hrelAuxArs R s)
      simp only [List.length_map] at h1
      rw [spec.relStride_eq R]
      simp only [List.length_cons]; omega
    obtain ⟨hltB, hEqB⟩ := getElem_flatMap_prefix (List.finRange (J.rels R).length)
      (fun s => ⟨spec.relAr R, relVals R s⟩ :: relAuxVals R s) r.val j
      (by simp [r.isLt]) (by rw [hlenItem]; exact hj)
    have hsumR : (((List.finRange (J.rels R).length).take r.val).map fun s =>
        (⟨spec.relAr R, relVals R s⟩ :: relAuxVals R s).length).sum = r.val * spec.relStride R := by
      have hm : (((List.finRange (J.rels R).length).take r.val).map fun s =>
          (⟨spec.relAr R, relVals R s⟩ :: relAuxVals R s).length) =
          List.replicate r.val (spec.relStride R) := by
        refine List.ext_getElem (by
          simp only [List.length_map, List.length_take, List.length_finRange,
            List.length_replicate]; omega) fun i hi1 _ => ?_
        simp only [List.getElem_map, List.getElem_replicate, hlenItem]
      rw [hm, List.sum_replicate, smul_eq_mul]
    have hrewB : (relSecVals R)[r.val * spec.relStride R + j]'(by rw [hlenRelSec R]; omega) =
        ((List.finRange (J.rels R).length).flatMap fun s =>
          ⟨spec.relAr R, relVals R s⟩ :: relAuxVals R s)[r.val * spec.relStride R + j]'(by
            rw [← hsumR]; exact hltB) := rfl
    rw [hrewB, hcongr (by rw [hsumR]) _ hltB, hEqB]
    have hfin : (List.finRange (J.rels R).length)[r.val]'(by simp [r.isLt]) = r := by
      apply Fin.ext; simp
    generalize_proofs _ hp1 hp2
    revert hp1 hp2; rw [hfin]; intro _ _; rfl
  have hgetClimb : ∀ (v : Fin J.size) (j : ℕ) (hj : j < spec.vBlockLen J v.val)
      (hlt : spec.vOff J v.val + j < vals.length),
      vals[spec.vOff J v.val + j]'hlt = (vClimbVals v)[j]'(by rw [hlenVClimb v]; exact hj) := by
    intro v j hj hlt
    have hlenP : (globVals ++ vVals ++ allRelVals).length = spec.climbStart J := by
      rw [List.length_append, List.length_append, hlenG, hlenV, hlenAllRel]
      have hge := spec.climbStart_ge J
      omega
    simp only [vals]
    rw [List.getElem_append_right (by rw [hlenP]; have := spec.vOff_ge_climbStart J v.val; omega)]
    have hidx : spec.vOff J v.val + j - (globVals ++ vVals ++ allRelVals).length =
        (((List.finRange J.size).take v.val).map fun u => (vClimbVals u).length).sum + j := by
      rw [hlenP, spec.vOff_eq J v.val, Nat.add_assoc, Nat.add_sub_cancel_left]
      congr 1
      have hm : ((List.finRange J.size).take v.val).map (fun u => (vClimbVals u).length) =
          (List.range v.val).map (spec.vBlockLen J) := by
        refine List.ext_getElem (by
          simp only [List.length_map, List.length_take, List.length_finRange,
            List.length_range]; omega) fun i hi1 _ => ?_
        simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_range,
          hlenVClimb, Fin.val_cast]
      rw [hm]
    obtain ⟨hltA, hEqA⟩ := getElem_flatMap_prefix (List.finRange J.size) vClimbVals v.val j
      (by simp [v.isLt]) (by simp only [List.getElem_finRange, hlenVClimb]; exact hj)
    have hcongr : ∀ {l : List (Σ n : ℕ+, M.Elem n)} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        (h1 : n₁ < l.length) (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 :=
      fun hn h1 h2 => by subst hn; rfl
    dsimp only [allClimbVals]
    rw [hcongr hidx _ hltA, hEqA]
    have hfin : (List.finRange J.size)[v.val]'(by simp [v.isLt]) = v := by
      apply Fin.ext; simp
    generalize_proofs _ hp1 hp2
    revert hp1 hp2; rw [hfin]; intro _ _; rfl
  have hgetOrigAux : ∀ (v : Fin J.size) (k : ℕ) (hk : k < spec.originGadget.auxArs.length)
      (hlt : spec.vOff J v.val + k < vals.length),
      vals[spec.vOff J v.val + k]'hlt = (origAuxVals v)[k]'(by
        have := congrArg List.length (horigAuxArs v); simp at this; omega) := by
    intro v k hk hlt
    have hj : k < spec.vBlockLen J v.val := by rw [spec.vBlockLen_eq J v.val]; omega
    rw [hgetClimb v k hj hlt]
    dsimp only [vClimbVals]
    have hko : k < (origAuxVals v).length := by
      have := congrArg List.length (horigAuxArs v); simp at this; omega
    exact List.getElem_append_left hko
  have hgetNode : ∀ (v : Fin J.size) (s : ℕ) (hs : s ≤ ((spec.steps J).getD v.val []).length)
      (hlt : spec.nodeIdx J v.val s < vals.length),
      vals[spec.nodeIdx J v.val s]'hlt =
        ⟨spec.domAr, if hltS : s < ((spec.steps J).getD v.val []).length then
          stepNodeVals v ⟨s, hltS⟩ else vertVals v⟩ := by
    intro v s hs hlt
    by_cases hEq : s = ((spec.steps J).getD v.val []).length
    · subst hEq
      have hidx : spec.nodeIdx J v.val ((spec.steps J).getD v.val []).length =
          (spec.globArs J.size).length + v.val := spec.nodeIdx_length J v.val
      simp only [lt_irrefl, ↓reduceDIte]
      have hcongr : ∀ {l : List (Σ n : ℕ+, M.Elem n)} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
          (h1 : n₁ < l.length) (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 :=
        fun hn h1 h2 => by subst hn; rfl
      have hltV : (spec.globArs J.size).length + v.val < vals.length := hidx ▸ hlt
      exact (hcongr hidx hlt hltV).trans (hgetVert v hltV)
    · have hltS : s < ((spec.steps J).getD v.val []).length := by omega
      simp only [hltS, ↓reduceDIte]
      have hmul : (s + 1) * spec.stepStride ≤
          ((spec.steps J).getD v.val []).length * spec.stepStride :=
        Nat.mul_le_mul_right _ hltS
      rw [Nat.succ_mul] at hmul
      have hj : spec.originGadget.auxArs.length + s * spec.stepStride < spec.vBlockLen J v.val := by
        rw [spec.vBlockLen_eq J v.val]
        rw [spec.stepStride_eq] at hmul ⊢; omega
      have hcongr : ∀ {l : List (Σ n : ℕ+, M.Elem n)} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
          (h1 : n₁ < l.length) (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 :=
        fun hn h1 h2 => by subst hn; rfl
      have hltC : spec.vOff J v.val + (spec.originGadget.auxArs.length + s * spec.stepStride) <
          vals.length := by
        rw [hlenAll]; exact spec.climb_lt J v.isLt hj
      have hidx : spec.nodeIdx J v.val s =
          spec.vOff J v.val + (spec.originGadget.auxArs.length + s * spec.stepStride) := by
        rw [spec.nodeIdx_of_lt hltS, Nat.add_assoc]
      rw [hcongr hidx hlt hltC, hgetClimb v _ hj hltC]
      have hlenO : (origAuxVals v).length = spec.originGadget.auxArs.length := by
        have := congrArg List.length (horigAuxArs v); simpa using this
      dsimp only [vClimbVals]
      rw [List.getElem_append_right (by omega)]
      have hlenStep : ∀ idx : Fin ((spec.steps J).getD v.val []).length,
          (⟨spec.domAr, stepNodeVals v idx⟩ :: stepAuxVals v idx).length = spec.stepStride := by
        intro idx
        have h1 := congrArg List.length (hstepAuxArs v idx)
        simp only [List.length_map] at h1
        have h2 := spec.stepAt_auxLen (((spec.steps J).getD v.val []).getD idx.val 0)
        rw [spec.stepStride_eq]; simp only [List.length_cons]; omega
      obtain ⟨hltB, hEqB⟩ := getElem_flatMap_prefix
        (List.finRange ((spec.steps J).getD v.val []).length)
        (fun idx => ⟨spec.domAr, stepNodeVals v idx⟩ :: stepAuxVals v idx) s 0
        (by rw [List.length_finRange]; exact hltS) (by simp)
      have hsumS : (((List.finRange ((spec.steps J).getD v.val []).length).take s).map fun idx =>
          (⟨spec.domAr, stepNodeVals v idx⟩ :: stepAuxVals v idx).length).sum =
          s * spec.stepStride := by
        have hm : (((List.finRange ((spec.steps J).getD v.val []).length).take s).map fun idx =>
            (⟨spec.domAr, stepNodeVals v idx⟩ :: stepAuxVals v idx).length) =
            List.replicate s spec.stepStride := by
          refine List.ext_getElem (by
          simp only [List.length_map, List.length_take, List.length_finRange,
            List.length_replicate]; omega) fun i hi1 _ => ?_
          simp only [List.getElem_map, List.getElem_replicate, hlenStep]
        rw [hm, List.sum_replicate, smul_eq_mul]
      rw [hcongr (by rw [hlenO, Nat.add_sub_cancel_left, hsumS, add_zero]) _ hltB, hEqB]
      simp
  have hgetStepAux : ∀ (v : Fin J.size) (s : Fin ((spec.steps J).getD v.val []).length)
      (k : ℕ) (hk : k < spec.stepAuxLen)
      (hlt : spec.stepAuxBase J v.val s.val + k < vals.length),
      vals[spec.stepAuxBase J v.val s.val + k]'hlt = (stepAuxVals v s)[k]'(by
        have h1 := congrArg List.length (hstepAuxArs v s)
        have h2 := spec.stepAt_auxLen (((spec.steps J).getD v.val []).getD s.val 0)
        simp only [List.length_map] at h1; omega) := by
    intro v s k hk hlt
    have hmul : (s.val + 1) * spec.stepStride ≤
        ((spec.steps J).getD v.val []).length * spec.stepStride :=
      Nat.mul_le_mul_right _ s.isLt
    rw [Nat.succ_mul] at hmul
    have hj : spec.originGadget.auxArs.length + s.val * spec.stepStride + (1 + k) <
        spec.vBlockLen J v.val := by
      rw [spec.vBlockLen_eq J v.val]
      rw [spec.stepStride_eq] at hmul ⊢; omega
    have hcongr : ∀ {l : List (Σ n : ℕ+, M.Elem n)} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        (h1 : n₁ < l.length) (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 :=
      fun hn h1 h2 => by subst hn; rfl
    have hrew : spec.stepAuxBase J v.val s.val + k =
        spec.vOff J v.val +
          (spec.originGadget.auxArs.length + s.val * spec.stepStride + (1 + k)) := by
      rw [spec.stepAuxBase_eq J v.val s.val]; omega
    have hltC : spec.vOff J v.val +
        (spec.originGadget.auxArs.length + s.val * spec.stepStride + (1 + k)) < vals.length := by
      rw [hlenAll]; exact spec.climb_lt J v.isLt hj
    rw [hcongr hrew hlt hltC, hgetClimb v _ hj hltC]
    have hlenO : (origAuxVals v).length = spec.originGadget.auxArs.length := by
      have := congrArg List.length (horigAuxArs v); simpa using this
    dsimp only [vClimbVals]
    rw [List.getElem_append_right (by omega)]
    have hlenStep : ∀ idx : Fin ((spec.steps J).getD v.val []).length,
        (⟨spec.domAr, stepNodeVals v idx⟩ :: stepAuxVals v idx).length = spec.stepStride := by
      intro idx
      have h1 := congrArg List.length (hstepAuxArs v idx)
      simp only [List.length_map] at h1
      have h2 := spec.stepAt_auxLen (((spec.steps J).getD v.val []).getD idx.val 0)
      rw [spec.stepStride_eq]; simp only [List.length_cons]; omega
    obtain ⟨hltB, hEqB⟩ := getElem_flatMap_prefix
      (List.finRange ((spec.steps J).getD v.val []).length)
      (fun idx => ⟨spec.domAr, stepNodeVals v idx⟩ :: stepAuxVals v idx) s.val (1 + k)
      (by rw [List.length_finRange]; exact s.isLt)
      (by rw [hlenStep, spec.stepStride_eq]; omega)
    have hsumS : (((List.finRange ((spec.steps J).getD v.val []).length).take s.val).map fun idx =>
        (⟨spec.domAr, stepNodeVals v idx⟩ :: stepAuxVals v idx).length).sum =
        s.val * spec.stepStride := by
      have hm : (((List.finRange ((spec.steps J).getD v.val []).length).take s.val).map fun idx =>
          (⟨spec.domAr, stepNodeVals v idx⟩ :: stepAuxVals v idx).length) =
          List.replicate s.val spec.stepStride := by
        refine List.ext_getElem (by
          simp only [List.length_map, List.length_take, List.length_finRange,
            List.length_replicate]; omega) fun i hi1 _ => ?_
        simp only [List.getElem_map, List.getElem_replicate, hlenStep]
      rw [hm, List.sum_replicate, smul_eq_mul]
    rw [hcongr (by rw [hlenO, hsumS]; omega) _ hltB, hEqB]
    have hfin : (List.finRange ((spec.steps J).getD v.val []).length)[s.val]'(by
        rw [List.length_finRange]; exact s.isLt) = s := by
      apply Fin.ext; simp
    have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
    generalize_proofs _ hp1 hp2
    revert hp1 hp2; rw [hfin, h1k]; intro _ _; rfl
  -- Helper lifting `StepGadget.Sat` to `blockAssign_mkList`'s raw-equation obligation
  have hEqOfSigma : ∀ {a₁ a₂ b₁ b₂ : Σ n : ℕ+, M.Elem n} (h1 : a₁ = b₁) (h2 : a₂ = b₂)
      (m : List ℕ) (hlenB : m.length = b₂.1.val) (hltB : ∀ y ∈ m, y < b₁.1.val)
      (hlenA : m.length = a₂.1.val) (hltA : ∀ y ∈ m, y < a₁.1.val),
      b₁.2 = M.minor b₂.2 (rawMinorMap m hlenB hltB) →
      a₁.2 = M.minor a₂.2 (fun k =>
        ⟨m[k.val]'(by rw [hlenA]; exact k.isLt), hltA _ (List.getElem_mem _)⟩) := by
    intro a₁ a₂ b₁ b₂ h1 h2 m hlenB hltB hlenA hltA hsat
    subst h1; subst h2; exact hsat
  have hCheckGadget : ∀ (g : StepGadget) (prevIdx nextIdx baseIdx : ℕ)
      (prevEl nextEl : Σ n : ℕ+, M.Elem n) (auxList : List (Σ n : ℕ+, M.Elem n))
      (hauxLen : auxList.length = g.auxArs.length)
      (hprev : ∀ hlt, vals[prevIdx]'hlt = prevEl)
      (hnext : ∀ hlt, vals[nextIdx]'hlt = nextEl)
      (haux : ∀ k (hk : k < g.auxArs.length) hlt, vals[baseIdx + k]'hlt = auxList[k]'(by omega))
      (hgv : ∀ ge ∈ g.eqs,
        ge.lhs.InBounds (spec.globArs J.size).length g.auxArs.length ∧
        ge.rhs.InBounds (spec.globArs J.size).length g.auxArs.length)
      (hsatG : g.Sat prevEl nextEl
        (globVals[spec.refIdx J.size]'(by
          have := spec.refIdx_lt J.size; omega)) globVals auxList)
      (e : RawMinorEq) (he : e ∈ g.instEqs prevIdx nextIdx (spec.refIdx J.size) baseIdx)
      (hl : e.1.1 < vals.length) (hr : e.1.2 < vals.length)
      (hlen : e.2.length = (vals[e.1.2]'hr).1.val)
      (hlt : ∀ y ∈ e.2, y < (vals[e.1.1]'hl).1.val),
      (vals[e.1.1]'hl).2 = M.minor (vals[e.1.2]'hr).2 (fun k =>
        ⟨e.2[k.val]'(by rw [hlen]; exact k.isLt), hlt _ (List.getElem_mem _)⟩) := by
    intro g prevIdx nextIdx baseIdx prevEl nextEl auxList hauxLen hprev hnext haux hgv hsatG
      e he hl hr hlen hlt
    obtain ⟨ge, hge, rfl⟩ := List.mem_map.mp he
    obtain ⟨hlb, hrb⟩ := hgv ge hge
    obtain ⟨hlenB, hltB, hsatB⟩ := hsatG ge hge
    let evalRef : StepVarRef → Σ n : ℕ+, M.Elem n
      | .prev => prevEl
      | .next => nextEl
      | .ref => globVals[spec.refIdx J.size]'(by have := spec.refIdx_lt J.size; omega)
      | .glob k => globVals.getD k prevEl
      | .aux k => auxList.getD k prevEl
    have hresolve : ∀ (r : StepVarRef)
        (hb : r.InBounds (spec.globArs J.size).length g.auxArs.length)
        (hrlt : r.resolve prevIdx nextIdx (spec.refIdx J.size) baseIdx < vals.length),
        vals[r.resolve prevIdx nextIdx (spec.refIdx J.size) baseIdx]'hrlt = evalRef r := by
      intro r hb hrlt
      cases r with
      | prev => exact hprev hrlt
      | next => exact hnext hrlt
      | ref => exact hgetGlob (spec.refIdx J.size) (spec.refIdx_lt J.size) hrlt
      | glob k =>
        simp only [StepVarRef.resolve_glob, StepVarRef.inBounds_glob, evalRef] at hb hrlt ⊢
        rw [hgetGlob k hb hrlt, List.getD_eq_getElem _ _ (by omega)]
      | aux k =>
        simp only [StepVarRef.resolve_aux, StepVarRef.inBounds_aux, evalRef] at hb hrlt ⊢
        rw [haux k hb hrlt, List.getD_eq_getElem _ _ (by omega)]
    exact hEqOfSigma (hresolve ge.lhs hlb hl) (hresolve ge.rhs hrb hr) ge.map hlenB hltB
      hlen hlt hsatB
  refine spec.blockAssign_mkList J vals hars fun e he => ?_
  intro hev hl hr hlen
  have hltE : ∀ y ∈ e.2, y < (vals[e.1.1]'hl).1.val := by
    intro y hy
    have h1 := hev.2.2.2 y hy
    rw [List.getD_eq_getElem _ _ hev.1] at h1
    have h2 := congrArg (fun l => l[e.1.1]?) hars
    rw [List.getElem?_eq_getElem (by simp [hl]), List.getElem?_eq_getElem hev.1] at h2
    simp only [List.getElem_map, Option.some.injEq] at h2
    omega
  rw [spec.mem_blockEqs_iff J] at he
  rcases he with (he | ⟨idx, he⟩) | ⟨v, hv, he⟩
  · -- Global prefix equation
    have hgv := (spec.globValid J.size).2 e he
    obtain ⟨hlenB, hltB, hsatB⟩ := hglobSat e he
    exact hEqOfSigma (hgetGlob e.1.1 hgv.1 hl) (hgetGlob e.1.2 hgv.2.1 hr)
      e.2 hlenB hltB hlen hltE hsatB
  · -- Relation section equation
    set R := (FinEnum.equiv (α := sig.Sym)).symm idx
    rw [spec.mem_relSecEqs_iff J R] at he
    obtain ⟨r, hrR, he⟩ := he
    have hr' : r < (J.rels R).length := by rwa [rawRel_len_eq J R] at hrR
    rcases he with he | he
    · -- Projection compatibility equation
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      have hveq := rawRel_entry_eq J R hr' i
      let vFin : Fin J.size := ((J.rels R)[r]'hr') i
      have h1 : vals[(spec.globArs J.size).length +
          (((finRelStructToRaw J).2.getD (FinEnum.equiv R).val []).getD r []).getD i.val 0]'hl =
          ⟨spec.domAr, vertVals vFin⟩ := by
        have hcongr : ∀ {l : List (Σ n : ℕ+, M.Elem n)} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
            (h1 : n₁ < l.length) (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 :=
          fun hn h1 h2 => by subst hn; rfl
        have hvl : (spec.globArs J.size).length + vFin.val < vals.length := by
          rw [hlenAll]; exact spec.vert_lt J vFin.isLt
        rw [hcongr (by rw [hveq]) hl hvl]
        exact hgetVert vFin hvl
      have h2 : vals[spec.relBase J R r]'hr = ⟨spec.relAr R, relVals R ⟨r, hr'⟩⟩ := by
        simpa using hgetRel R ⟨r, hr'⟩ 0 (spec.relStride_pos R) hr
      exact hEqOfSigma h1 h2 (spec.projMap R i) (spec.projMap_len R i) (spec.projMap_lt R i)
        hlen hltE (hcompatSat R ⟨r, hr'⟩ i)
    · -- Relation gadget equation
      exact hCheckGadget (spec.relGadget R) (spec.relBase J R r) (spec.relBase J R r)
        (spec.relBase J R r + 1) ⟨spec.relAr R, relVals R ⟨r, hr'⟩⟩
        ⟨spec.relAr R, relVals R ⟨r, hr'⟩⟩ (relAuxVals R ⟨r, hr'⟩)
        (by have := congrArg List.length (hrelAuxArs R ⟨r, hr'⟩); simpa using this)
        (fun hlt => by
          have h := hgetRel R ⟨r, hr'⟩ 0 (spec.relStride_pos R)
            (by simpa [Nat.add_zero] using hlt)
          simpa [Nat.add_zero] using h)
        (fun hlt => by
          have h := hgetRel R ⟨r, hr'⟩ 0 (spec.relStride_pos R)
            (by simpa [Nat.add_zero] using hlt)
          simpa [Nat.add_zero] using h)
        (fun k hk hlt => by
          have hadd : spec.relBase J R r + 1 + k = spec.relBase J R r + (k + 1) := by omega
          have hcongr : ∀ {l : List (Σ n : ℕ+, M.Elem n)} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
              (h1 : n₁ < l.length) (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 :=
            fun hn h1 h2 => by subst hn; rfl
          have hlt' : spec.relBase J R r + (k + 1) < vals.length := by omega
          rw [hcongr hadd hlt hlt']
          simpa using hgetRel R ⟨r, hr'⟩ (k + 1)
            (by rw [spec.relStride_eq R]; omega) hlt')
        (fun ge hge => ⟨((spec.relGadget_valid J.size R).2 ge hge).1,
          ((spec.relGadget_valid J.size R).2 ge hge).2.1⟩)
        (hrelSat R ⟨r, hr'⟩) e he hl hr hlen hltE
  · -- Vertex climb section equation
    rw [spec.mem_vClimbEqs_iff J v] at he
    rcases he with he | ⟨s, hs, he⟩
    · -- Origin gadget equation
      exact hCheckGadget spec.originGadget (spec.nodeIdx J v 0) (spec.nodeIdx J v 0)
        (spec.vOff J v)
        ⟨spec.domAr, if h0 : 0 < ((spec.steps J).getD v []).length then
          stepNodeVals ⟨v, hv⟩ ⟨0, h0⟩ else vertVals ⟨v, hv⟩⟩
        ⟨spec.domAr, if h0 : 0 < ((spec.steps J).getD v []).length then
          stepNodeVals ⟨v, hv⟩ ⟨0, h0⟩ else vertVals ⟨v, hv⟩⟩
        (origAuxVals ⟨v, hv⟩)
        (by have := congrArg List.length (horigAuxArs ⟨v, hv⟩); simpa using this)
        (fun hlt => hgetNode ⟨v, hv⟩ 0 (Nat.zero_le _) hlt)
        (fun hlt => hgetNode ⟨v, hv⟩ 0 (Nat.zero_le _) hlt)
        (fun k hk hlt => hgetOrigAux ⟨v, hv⟩ k hk hlt)
        (fun ge hge => ⟨((spec.originGadget_valid J.size).2 ge hge).1,
          ((spec.originGadget_valid J.size).2 ge hge).2.1⟩)
        (horigSat ⟨v, hv⟩) e he hl hr hlen hltE
    · -- Climb step gadget equation
      set t := ((spec.steps J).getD v []).getD s 0
      exact hCheckGadget (spec.stepAt t) (spec.nodeIdx J v s) (spec.nodeIdx J v (s + 1))
        (spec.stepAuxBase J v s)
        ⟨spec.domAr, stepNodeVals ⟨v, hv⟩ ⟨s, hs⟩⟩
        ⟨spec.domAr, if hs1 : s + 1 < ((spec.steps J).getD v []).length then
          stepNodeVals ⟨v, hv⟩ ⟨s + 1, hs1⟩ else vertVals ⟨v, hv⟩⟩
        (stepAuxVals ⟨v, hv⟩ ⟨s, hs⟩)
        (by
          have h := congrArg List.length (hstepAuxArs ⟨v, hv⟩ ⟨s, hs⟩)
          rw [List.length_map] at h; exact h)
        (fun hlt => by
          have h := hgetNode ⟨v, hv⟩ s (le_of_lt hs) hlt
          simp only [hs, ↓reduceDIte] at h; exact h)
        (fun hlt => hgetNode ⟨v, hv⟩ (s + 1) hs hlt)
        (fun k hk hlt => hgetStepAux ⟨v, hv⟩ ⟨s, hs⟩ k (by rwa [spec.stepAt_auxLen] at hk) hlt)
        (fun ge hge => ⟨((spec.stepGadget_valid J.size _ (spec.stepAt_mem t)).2 ge hge).1,
          ((spec.stepGadget_valid J.size _ (spec.stepAt_mem t)).2 ge hge).2.1⟩)
        (hstepSat ⟨v, hv⟩ ⟨s, hs⟩) e he hl hr hlen hltE

end AssignmentBuild

end Papers.arxiv_2504_04639
