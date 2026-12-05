module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.IPScore

/-!
# Forward Path Partition Construction (Section 2)

Formalizes path mapping, partition transport, and the forward direction of the Claim in
`\label{thm:ip}` (`main.tex:302-399`) from De Carufel, Maheshwari,
Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, "Deciding if a DAG is Interesting is Hard"):

1. **Path mapping and partition transport**: `mapIPPath`, `listArcs_map`,
   `isDirectedPath_mapIPPath`, `pathScore_mapIPPath_unit`, `pathScore_mapIPPath_six`, and
   `isPathPartition_of_nodup_length`.
2. **Forward construction (`Φ.IsSatisfiable → ipReduction Φ ∈ ipLanguage`)**: `fwdPaths6`,
   `fwdPaths4`, `fwdPaths1Var`, `fwdPaths1Clause`, `fwdPaths2`, and `fwd_paths_exists`.

## Main declarations

- `Papers.arxiv_2503_13398.mapIPPath`, `Papers.arxiv_2503_13398.listArcs_map`
- `Papers.arxiv_2503_13398.isDirectedPath_mapIPPath`
- `Papers.arxiv_2503_13398.isPathPartition_of_nodup_length`
- `Papers.arxiv_2503_13398.fwd_paths_exists`

## Source correspondence

- `main.tex` (`\label{thm:ip}`, Claim lines 302–342):
  `fwd_paths_exists`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-! ### Section 1: Path Mapping and Partition Transport -/

/-- Equivalence between `IPVert Φ` and `Fin (ipReductionGraph Φ).numVerts`. -/
noncomputable def ipVertEquivVert (Φ : ThreeSATInstance) :
    IPVert Φ ≃ Fin (ipReductionGraph Φ).numVerts :=
  ipVertEquivFin Φ

lemma ipReductionGraph_weight_vert {Φ : ThreeSATInstance} (a b : IPVert Φ) :
    (ipReductionGraph Φ).weight (ipVertEquivVert Φ a) (ipVertEquivVert Φ b) = ipWeight Φ a b :=
  ipReductionGraph_weight_eq a b

/-- Map a vertex list in `IPVert Φ` into `Fin (ipReductionGraph Φ).numVerts`. -/
noncomputable def mapIPPath (Φ : ThreeSATInstance) (P : List (IPVert Φ)) :
    List (Fin (ipReductionGraph Φ).numVerts) :=
  P.map (ipVertEquivVert Φ)

lemma mapIPPath_def (Φ : ThreeSATInstance) (P : List (IPVert Φ)) :
    mapIPPath Φ P = P.map (ipVertEquivVert Φ) :=
  rfl

lemma listArcs_map {α β : Type*} (f : α → β) :
    ∀ P : List α, Digraph.listArcs (P.map f) = (Digraph.listArcs P).map (Prod.map f f)
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    change (f u, f v) :: Digraph.listArcs ((v :: rest).map f) =
      (f u, f v) :: (Digraph.listArcs (v :: rest)).map (Prod.map f f)
    rw [listArcs_map]

lemma isDirectedPath_mapIPPath {Φ : ThreeSATInstance} {P : List (IPVert Φ)}
    (hne : P ≠ []) (hnd : P.Nodup) (hch : P.IsChain (ipAdj Φ)) :
    (ipReductionGraph Φ).digraph.IsDirectedPath (mapIPPath Φ P) := by
  refine ⟨fun h ↦ hne (List.map_eq_nil_iff.mp h), hnd.map (ipVertEquivVert Φ).injective, ?_⟩
  unfold mapIPPath
  rw [List.isChain_map]
  exact hch.imp fun a b h ↦ (ipReductionGraph_adj_iff a b).mpr h

lemma pathScore_mapIPPath_unit {Φ : ThreeSATInstance} {P : List (IPVert Φ)}
    (hw : ∀ e ∈ Digraph.listArcs P, ipWeight Φ e.1 e.2 = 1) :
    pathScore (ipReductionGraph Φ) (mapIPPath Φ P) =
      Real.logb 2 (Nat.factorial ((Digraph.listArcs P).length + 1) : ℝ) := by
  have hw' : ∀ e ∈ Digraph.listArcs (mapIPPath Φ P), (ipReductionGraph Φ).weight e.1 e.2 = 1 := by
    intro e he
    rw [mapIPPath, listArcs_map, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact (ipReductionGraph_weight_eq a.1 a.2).trans (hw a ha)
  rw [pathScore_unit_eq_logb_factorial _ _ hw', mapIPPath, listArcs_map, List.length_map]

lemma pathScore_mapIPPath_six {Φ : ThreeSATInstance} (i : Fin Φ.numVars)
    (r r' : Fin (ipVarOccCount Φ i)) (w4 : IPVert Φ)
    (hw4 : w4 = .y i r ∨ w4 = .ybar i r) :
    pathScore (ipReductionGraph Φ)
      (mapIPPath Φ [.s i, .t1 i r, .t2 i r, .v i r, w4, .u i r', .t i]) =
      Real.logb 2 (Nat.factorial 6 : ℝ) + (29 * (Φ.clauses.length : ℝ)) * Real.logb 2 7 := by
  have hlog : Real.logb 2 (Nat.factorial 6 : ℝ) =
      1 + Real.logb 2 3 + Real.logb 2 4 + Real.logb 2 5 + Real.logb 2 6 := by
    have h6 : (Nat.factorial 6 : ℝ) = 2 * 3 * 4 * 5 * 6 := by norm_num [Nat.factorial]
    rw [h6, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  rcases hw4 with rfl | rfl <;>
    (simp only [mapIPPath, List.map_cons, List.map_nil]
     rw [pathScore_seven]
     simp only [ipReductionGraph_weight_vert]
     rw [ipWeight_apply, ipWeight_apply, ipWeight_apply, ipWeight_apply, ipWeight_apply,
       ipWeight_apply]
     push_cast
     linarith)

lemma isPathPartition_of_nodup_length {Φ : ThreeSATInstance}
    {pathsV : List (List (IPVert Φ))}
    (hvalid : ∀ P ∈ pathsV, 2 ≤ P.length ∧ P.Nodup ∧ P.IsChain (ipAdj Φ))
    (hnodup : (pathsV.flatMap Digraph.listArcs).Nodup)
    (hlen : (pathsV.flatMap Digraph.listArcs).length = 29 * Φ.clauses.length) :
    IsPathPartition (ipReductionGraph Φ) (pathsV.map (mapIPPath Φ)) := by
  let f : IPVert Φ × IPVert Φ →
      Fin (ipReductionGraph Φ).numVerts × Fin (ipReductionGraph Φ).numVerts :=
    Prod.map (ipVertEquivVert Φ) (ipVertEquivVert Φ)
  have hfinj : Function.Injective f := fun a b h ↦
    Prod.ext ((ipVertEquivVert Φ).injective (Prod.mk.inj h).1)
      ((ipVertEquivVert Φ).injective (Prod.mk.inj h).2)
  have hflat : (pathsV.map (mapIPPath Φ)).flatMap Digraph.listArcs =
      (pathsV.flatMap Digraph.listArcs).map f := by
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun P _ ↦ ?_
    rw [mapIPPath, listArcs_map]
  refine isPathPartition_iff.mpr ⟨?_, ?_⟩
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨hl, hnd, hch⟩ := hvalid P hP
    exact ⟨isDirectedPath_mapIPPath (by intro h; simp [h] at hl) hnd hch,
      by simp only [mapIPPath, List.length_map]; exact hl⟩
  · intro u v hadj
    let a : IPVert Φ × IPVert Φ := ((ipVertEquivVert Φ).symm u, (ipVertEquivVert Φ).symm v)
    have hadj' : ipAdj Φ a.1 a.2 := hadj
    have ha_mem : a ∈ ipAllArcs Φ := (mem_ipAllArcs_iff a).mpr hadj'
    have hsub : (pathsV.flatMap Digraph.listArcs) ⊆ ipAllArcs Φ := by
      intro e he
      obtain ⟨P, hP, heP⟩ := List.mem_flatMap.mp he
      obtain ⟨hl, hnd, hch⟩ := hvalid P hP
      have hch_arcs : ipAdj Φ e.1 e.2 := by
        clear hnodup hlen hflat hP hl hnd
        induction P with
        | nil => simp at heP
        | cons x xs ih =>
          cases xs with
          | nil => simp at heP
          | cons y ys =>
            rw [Digraph.listArcs_cons_cons, List.mem_cons] at heP
            obtain ⟨hxy, hch'⟩ := List.isChain_cons_cons.mp hch
            rcases heP with rfl | hrest
            · exact hxy
            · exact ih hrest hch'
      exact (mem_ipAllArcs_iff e).mpr hch_arcs
    have hset : (pathsV.flatMap Digraph.listArcs).toFinset = (ipAllArcs Φ).toFinset := by
      refine Finset.eq_of_subset_of_card_le
        (fun x hx ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))) ?_
      rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup (ipAllArcs_nodup Φ),
        hlen, ipAllArcs_length]
    have ha_in : a ∈ pathsV.flatMap Digraph.listArcs :=
      List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr ha_mem)
    rw [hflat]
    have hfa : f a = (u, v) := Prod.ext ((ipVertEquivVert Φ).apply_symm_apply u)
      ((ipVertEquivVert Φ).apply_symm_apply v)
    rw [← hfa, List.count_map_of_injective _ _ hfinj]
    exact List.count_eq_one_of_mem hnodup ha_in

/-! ### Section 3: Forward Direction (`Φ.IsSatisfiable → ipReduction Φ ∈ ipLanguage`) -/

/-- Select a literal slot `p ∈ {0, 1, 2}` of clause `j` satisfied by `τ`. -/
def fwdChosenSlot (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (j : Fin Φ.clauses.length) : Fin 3 :=
  if τ (slotLit Φ (j, ⟨0, by decide⟩)).1 = (slotLit Φ (j, ⟨0, by decide⟩)).2 then ⟨0, by decide⟩
  else if τ (slotLit Φ (j, ⟨1, by decide⟩)).1 = (slotLit Φ (j, ⟨1, by decide⟩)).2 then
    ⟨1, by decide⟩
  else ⟨2, by decide⟩

private lemma fwdChosenSlot_sat {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) (j : Fin Φ.clauses.length) :
    τ (slotLit Φ (j, fwdChosenSlot Φ τ j)).1 = (slotLit Φ (j, fwdChosenSlot Φ τ j)).2 := by
  unfold fwdChosenSlot
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · have hc := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]) (List.getElem_mem j.2))
    rw [slotLit_def] at h0 h1; rw [slotLit_def]
    rw [clauseLit_apply] at h0 h1; rw [clauseLit_apply]
    rcases hc with h | h | h
    · exact absurd h h0
    · exact absurd h h1
    · exact h

/-- Occurrence pair `⟨i, r⟩` corresponding to `fwdChosenSlot Φ τ j`. -/
def fwdChosenOcc (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (j : Fin Φ.clauses.length) : Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i) :=
  ipSlotOcc Φ j (fwdChosenSlot Φ τ j)

private lemma fwdChosenOcc_injective (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    Function.Injective (fwdChosenOcc Φ τ) := by
  intro j₁ j₂ h
  have hslot := congrArg (fun p : Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i) ↦
    ipOccSlot Φ p.1 p.2) h
  dsimp only [fwdChosenOcc] at hslot
  rw [ipOccSlot_ipSlotOcc, ipOccSlot_ipSlotOcc] at hslot
  exact (Prod.mk.inj hslot).1

/-- The `3m` 6-edge paths traversing each variable gadget according to `τ`. -/
def fwdPaths6 (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : List (List (IPVert Φ)) :=
  (allOccPairs Φ).map fun p ↦
    if τ p.1 then [.s p.1, .t1 p.1 p.2, .t2 p.1 p.2, .v p.1 p.2, .ybar p.1 p.2,
      .u p.1 (nextOcc p.2), .t p.1]
    else [.s p.1, .t1 p.1 p.2, .t2 p.1 p.2, .v p.1 p.2, .y p.1 p.2, .u p.1 p.2, .t p.1]

/-- The `m` 4-edge paths starting at clause gadgets and ending at type-U edges. -/
def fwdPaths4 (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : List (List (IPVert Φ)) :=
  (List.finRange Φ.clauses.length).map fun j ↦
    let p := fwdChosenOcc Φ τ j
    if (slotLit Φ (j, fwdChosenSlot Φ τ j)).2 then
      [.z0 j, .z1 j, .z2 j, .y p.1 p.2, .u p.1 p.2]
    else
      [.z0 j, .z1 j, .z2 j, .ybar p.1 p.2, .u p.1 (nextOcc p.2)]

/-- The `m` 1-edge paths `[v, y/ybar]` paired with the chosen clause literals. -/
def fwdPaths1Var (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : List (List (IPVert Φ)) :=
  (List.finRange Φ.clauses.length).map fun j ↦
    let p := fwdChosenOcc Φ τ j
    [.v p.1 p.2, if (slotLit Φ (j, fwdChosenSlot Φ τ j)).2 then .y p.1 p.2 else .ybar p.1 p.2]

/-- The `2m` 1-edge paths `[z2, y/ybar]` from non-chosen clause literal slots. -/
def fwdPaths1Clause (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : List (List (IPVert Φ)) :=
  ((allSlots Φ.clauses.length).filter fun s ↦ s.2 ≠ fwdChosenSlot Φ τ s.1).map fun s ↦
    let p := ipSlotOcc Φ s.1 s.2
    [.z2 s.1, if (slotLit Φ s).2 then .y p.1 p.2 else .ybar p.1 p.2]

/-- The `2m` 2-edge paths `[v, y/ybar, u]` on remaining unchosen literal occurrences. -/
def fwdPaths2 (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : List (List (IPVert Φ)) :=
  ((allOccPairs Φ).filter fun p ↦
      (ipOccSlot Φ p.1 p.2).2 ≠ fwdChosenSlot Φ τ (ipOccSlot Φ p.1 p.2).1).map fun p ↦
    if τ p.1 then [.v p.1 p.2, .y p.1 p.2, .u p.1 p.2]
    else [.v p.1 p.2, .ybar p.1 p.2, .u p.1 (nextOcc p.2)]

private lemma nodup_flatMap_of_inj {α β : Type*} {L : List α} (hL : L.Nodup)
    (f : α → List β) (hf_nd : ∀ a ∈ L, (f a).Nodup)
    (hf_disj : ∀ a₁ ∈ L, ∀ a₂ ∈ L, a₁ ≠ a₂ → List.Disjoint (f a₁) (f a₂)) :
    (L.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨hf_nd, hL.imp_of_mem fun ha₁ ha₂ hne ↦ hf_disj _ ha₁ _ ha₂ hne⟩

private lemma fwd_arcs_nodup {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    ((fwdPaths6 Φ τ ++ fwdPaths4 Φ τ ++ fwdPaths1Var Φ τ ++
      fwdPaths1Clause Φ τ ++ fwdPaths2 Φ τ).flatMap Digraph.listArcs).Nodup := by
  have hocc := allOccPairs_nodup Φ
  have hcl := List.nodup_finRange Φ.clauses.length
  have h6 : ((fwdPaths6 Φ τ).flatMap Digraph.listArcs).Nodup := by
    dsimp only [fwdPaths6]; rw [List.flatMap_map]
    refine nodup_flatMap_of_inj hocc _ (fun p _ ↦ ?_) (fun p₁ _ p₂ _ hne ↦ ?_)
    · split_ifs <;>
        exact List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp,
          List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp,
          List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩⟩⟩⟩⟩
    · intro e he₁ he₂
      rcases p₁ with ⟨i₁, r₁⟩; rcases p₂ with ⟨i₂, r₂⟩
      split_ifs at he₁ he₂ <;> simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
        List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂ <;>
        rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases he₂ with h | h | h | h | h | h <;>
        simp only [Prod.mk.injEq, IPVert.s.injEq, IPVert.t1.injEq, IPVert.t2.injEq,
          IPVert.v.injEq, IPVert.y.injEq, IPVert.ybar.injEq, IPVert.u.injEq, IPVert.t.injEq,
          reduceCtorEq, and_false, false_and] at h
      all_goals
        try { rcases h with ⟨⟨rfl, h2⟩, _⟩
              have hr := nextOcc_injective _ (eq_of_heq h2)
              subst hr; exact hne rfl }
        try { rcases h with ⟨⟨rfl, h2⟩, _⟩; cases h2; exact hne rfl }
        try { rcases h with ⟨_, rfl, h2⟩; cases h2; exact hne rfl }
      all_goals { rcases h with ⟨⟨rfl, _⟩, _⟩; contradiction }
  have h4 : ((fwdPaths4 Φ τ).flatMap Digraph.listArcs).Nodup := by
    dsimp only [fwdPaths4]; rw [List.flatMap_map]
    refine nodup_flatMap_of_inj hcl _ (fun j _ ↦ ?_) (fun j₁ _ j₂ _ hne ↦ ?_)
    · split_ifs <;>
        exact List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp,
          List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩⟩⟩
    · intro e he₁ he₂
      split_ifs at he₁ he₂ <;> simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
        List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂ <;>
        rcases he₁ with rfl | rfl | rfl | rfl <;>
        rcases he₂ with h | h | h | h <;>
        simp only [Prod.mk.injEq, IPVert.z0.injEq, IPVert.z1.injEq, IPVert.z2.injEq,
          IPVert.y.injEq, IPVert.ybar.injEq, IPVert.u.injEq, reduceCtorEq,
          and_false, false_and] at h
      all_goals
        try exact hne h.1
      all_goals exact hne (fwdChosenOcc_injective Φ τ (Sigma.ext h.1.1 h.1.2))
  have h1v : ((fwdPaths1Var Φ τ).flatMap Digraph.listArcs).Nodup := by
    dsimp only [fwdPaths1Var]; rw [List.flatMap_map]
    refine nodup_flatMap_of_inj hcl _ (fun _ _ ↦ List.nodup_singleton _) (fun j₁ _ j₂ _ hne ↦ ?_)
    intro e he₁ he₂
    simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
      List.mem_singleton] at he₁ he₂
    rw [he₁] at he₂
    simp only [Prod.mk.injEq, IPVert.v.injEq] at he₂
    exact hne (fwdChosenOcc_injective Φ τ (Sigma.ext he₂.1.1 he₂.1.2))
  have h1c : ((fwdPaths1Clause Φ τ).flatMap Digraph.listArcs).Nodup := by
    dsimp only [fwdPaths1Clause]; rw [List.flatMap_map]
    refine nodup_flatMap_of_inj ((allSlots_nodup _).filter _) _
      (fun _ _ ↦ List.nodup_singleton _) (fun s₁ _ s₂ _ hne ↦ ?_)
    intro e he₁ he₂
    simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
      List.mem_singleton] at he₁ he₂
    rw [he₁] at he₂
    have hs1 : s₁.1 = s₂.1 := by
      simp only [Prod.mk.injEq, IPVert.z2.injEq] at he₂; exact he₂.1
    have hs2 : ipSlotOcc Φ s₁.1 s₁.2 = ipSlotOcc Φ s₂.1 s₂.2 := by
      have h2 := (Prod.mk.inj he₂).2
      split_ifs at h2 <;>
        simp only [IPVert.y.injEq, IPVert.ybar.injEq] at h2
      all_goals
        exact Sigma.ext ((ipSlotOcc_fst _ _ _).trans (h2.1.trans (ipSlotOcc_fst _ _ _).symm)) h2.2
    have hslot := congrArg (fun p : Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i) ↦
      ipOccSlot Φ p.1 p.2) hs2
    rw [ipOccSlot_ipSlotOcc, ipOccSlot_ipSlotOcc] at hslot
    exact hne hslot
  have h2 : ((fwdPaths2 Φ τ).flatMap Digraph.listArcs).Nodup := by
    dsimp only [fwdPaths2]; rw [List.flatMap_map]
    refine nodup_flatMap_of_inj (hocc.filter _) _ (fun p _ ↦ ?_) (fun p₁ _ p₂ _ hne ↦ ?_)
    · split_ifs <;> exact List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩
    · intro e he₁ he₂
      rcases p₁ with ⟨i₁, r₁⟩; rcases p₂ with ⟨i₂, r₂⟩
      split_ifs at he₁ he₂ <;> simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
        List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂ <;>
        rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;>
        simp only [Prod.mk.injEq, IPVert.v.injEq, IPVert.y.injEq, IPVert.ybar.injEq,
          IPVert.u.injEq, reduceCtorEq, and_false, false_and] at h
      all_goals
        rcases h with ⟨⟨rfl, h2⟩, _⟩; cases h2; exact hne rfl
  have h6_4 : List.Disjoint ((fwdPaths6 Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths4 Φ τ).flatMap Digraph.listArcs) := by
    intro e he6 he4
    simp only [fwdPaths6, fwdPaths4, List.flatMap_map, List.mem_flatMap] at he6 he4
    obtain ⟨p, _, hep⟩ := he6; obtain ⟨j, _, hej⟩ := he4
    have hsat := fwdChosenSlot_sat hτ j
    dsimp only [fwdChosenOcc] at hej
    split_ifs at hep hej with ht hb hb <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hep hej <;>
      rcases hep with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hej with h | h | h | h <;>
      simp only [Prod.mk.injEq, IPVert.y.injEq, IPVert.ybar.injEq, reduceCtorEq,
        and_false, false_and] at h
    · rcases h with ⟨⟨hi_eq, _⟩, _⟩; rw [hi_eq, ipSlotOcc_fst] at ht; simp [ht, hb] at hsat
    · rcases h with ⟨⟨hi_eq, _⟩, _⟩; rw [hi_eq, ipSlotOcc_fst] at ht; simp [ht, hb] at hsat
  have h6_1v : List.Disjoint ((fwdPaths6 Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths1Var Φ τ).flatMap Digraph.listArcs) := by
    intro e he6 he1v
    simp only [fwdPaths6, fwdPaths1Var, List.flatMap_map, List.mem_flatMap] at he6 he1v
    obtain ⟨p, _, hep⟩ := he6; obtain ⟨j, _, hej⟩ := he1v
    have hsat := fwdChosenSlot_sat hτ j
    dsimp only [fwdChosenOcc] at hej
    split_ifs at hep hej with ht hb hb <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hep hej <;>
      rcases hep with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq, IPVert.v.injEq, IPVert.y.injEq, IPVert.ybar.injEq,
        reduceCtorEq, and_false] at hej
    · rcases hej with ⟨⟨hi_eq, _⟩, _⟩; rw [hi_eq, ipSlotOcc_fst] at ht; simp [ht, hb] at hsat
    · rcases hej with ⟨⟨hi_eq, _⟩, _⟩; rw [hi_eq, ipSlotOcc_fst] at ht; simp [ht, hb] at hsat
  have h6_1c : List.Disjoint ((fwdPaths6 Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths1Clause Φ τ).flatMap Digraph.listArcs) := by
    intro e he6 he1c
    simp only [fwdPaths6, fwdPaths1Clause, List.flatMap_map, List.mem_flatMap] at he6 he1c
    obtain ⟨p, _, hep⟩ := he6; obtain ⟨s, _, hes⟩ := he1c
    split_ifs at hep hes <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hep hes <;>
      rcases hep with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hes
  have h6_2 : List.Disjoint ((fwdPaths6 Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths2 Φ τ).flatMap Digraph.listArcs) := by
    intro e he6 he2
    simp only [fwdPaths6, fwdPaths2, List.flatMap_map, List.mem_flatMap] at he6 he2
    obtain ⟨p, _, hep⟩ := he6; obtain ⟨q, _, heq⟩ := he2
    rcases p with ⟨i₁, r₁⟩; rcases q with ⟨i₂, r₂⟩
    split_ifs at hep heq with ht hq hq <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hep heq <;>
      rcases hep with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases heq with h | h <;>
      simp only [Prod.mk.injEq, IPVert.v.injEq, IPVert.y.injEq, IPVert.ybar.injEq,
        reduceCtorEq, and_false, false_and] at h
    all_goals
      rcases h with ⟨⟨rfl, _⟩, _⟩; simp [ht] at hq
  have h4_1v : List.Disjoint ((fwdPaths4 Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths1Var Φ τ).flatMap Digraph.listArcs) := by
    intro e he4 he1v
    simp only [fwdPaths4, fwdPaths1Var, List.flatMap_map, List.mem_flatMap] at he4 he1v
    obtain ⟨j₁, _, hej1⟩ := he4; obtain ⟨j₂, _, hej2⟩ := he1v
    split_ifs at hej1 hej2 <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hej1 hej2 <;>
      rcases hej1 with rfl | rfl | rfl | rfl <;> simp at hej2
  have h4_1c : List.Disjoint ((fwdPaths4 Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths1Clause Φ τ).flatMap Digraph.listArcs) := by
    intro e he4 he1c
    simp only [fwdPaths4, fwdPaths1Clause, List.flatMap_map, List.mem_flatMap] at he4 he1c
    obtain ⟨j, _, hej⟩ := he4; obtain ⟨s, hs, hes⟩ := he1c
    have hne_slot : s.2 ≠ fwdChosenSlot Φ τ s.1 := (List.mem_filter.mp hs).2 |> of_decide_eq_true
    dsimp only [fwdChosenOcc] at hej
    split_ifs at hej hes with hb hb2 hb2 <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hej hes <;>
      rcases hej with rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq, IPVert.z2.injEq, IPVert.y.injEq, IPVert.ybar.injEq,
        reduceCtorEq, and_false] at hes
    all_goals
      rcases hes with ⟨hj_eq, h2a, h2b⟩; cases hj_eq
      have hocc_eq : ipSlotOcc Φ s.1 (fwdChosenSlot Φ τ s.1) = ipSlotOcc Φ s.1 s.2 :=
        Sigma.ext h2a h2b
      have hslot := congrArg (fun p : Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i) ↦
        ipOccSlot Φ p.1 p.2) hocc_eq
      rw [ipOccSlot_ipSlotOcc, ipOccSlot_ipSlotOcc] at hslot
      exact hne_slot (Prod.mk.inj hslot).2.symm
  have h4_2 : List.Disjoint ((fwdPaths4 Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths2 Φ τ).flatMap Digraph.listArcs) := by
    intro e he4 he2
    simp only [fwdPaths4, fwdPaths2, List.flatMap_map, List.mem_flatMap] at he4 he2
    obtain ⟨j, _, hej⟩ := he4; obtain ⟨p, hp, hep⟩ := he2
    have hne_slot : (ipOccSlot Φ p.1 p.2).2 ≠ fwdChosenSlot Φ τ (ipOccSlot Φ p.1 p.2).1 :=
      (List.mem_filter.mp hp).2 |> of_decide_eq_true
    dsimp only [fwdChosenOcc] at hej
    split_ifs at hej hep with hb ht ht <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hej hep <;>
      rcases hej with rfl | rfl | rfl | rfl <;>
      rcases hep with h | h <;>
      simp only [Prod.mk.injEq, IPVert.y.injEq, IPVert.ybar.injEq, reduceCtorEq,
        and_false, false_and] at h
    · rcases h with ⟨⟨h1, h2⟩, _⟩
      have hp_eq : ipSlotOcc Φ j (fwdChosenSlot Φ τ j) = p := Sigma.ext h1 h2
      rw [← hp_eq, ipOccSlot_ipSlotOcc] at hne_slot; exact hne_slot rfl
    · rcases h with ⟨⟨h1, h2⟩, _⟩
      have hp_eq : ipSlotOcc Φ j (fwdChosenSlot Φ τ j) = p := Sigma.ext h1 h2
      rw [← hp_eq, ipOccSlot_ipSlotOcc] at hne_slot; exact hne_slot rfl
  have h1v_1c : List.Disjoint ((fwdPaths1Var Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths1Clause Φ τ).flatMap Digraph.listArcs) := by
    intro e he1v he1c
    simp only [fwdPaths1Var, fwdPaths1Clause, List.flatMap_map, List.mem_flatMap] at he1v he1c
    obtain ⟨j, _, hej⟩ := he1v; obtain ⟨s, _, hes⟩ := he1c
    split_ifs at hej hes <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
        List.mem_singleton] at hej hes <;>
      rw [hej] at hes <;> simp at hes
  have h1v_2 : List.Disjoint ((fwdPaths1Var Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths2 Φ τ).flatMap Digraph.listArcs) := by
    intro e he1v he2
    simp only [fwdPaths1Var, fwdPaths2, List.flatMap_map, List.mem_flatMap] at he1v he2
    obtain ⟨j, _, hej⟩ := he1v; obtain ⟨p, hp, hep⟩ := he2
    rcases p with ⟨i, r⟩
    have hne_slot : (ipOccSlot Φ i r).2 ≠ fwdChosenSlot Φ τ (ipOccSlot Φ i r).1 :=
      (List.mem_filter.mp hp).2 |> of_decide_eq_true
    dsimp only [fwdChosenOcc] at hej
    generalize hq : ipSlotOcc Φ j (fwdChosenSlot Φ τ j) = q at hej
    rcases q with ⟨iq, rq⟩
    split_ifs at hej hep with hb ht ht <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hej hep <;>
      rcases hep with h | h <;>
      rw [hej] at h <;> cases h
    all_goals
      have hj_eq := congrArg (fun s ↦ ipOccSlot Φ s.1 s.2) hq
      rw [ipOccSlot_ipSlotOcc] at hj_eq
      rw [← hj_eq] at hne_slot; exact hne_slot rfl
  have h1c_2 : List.Disjoint ((fwdPaths1Clause Φ τ).flatMap Digraph.listArcs)
      ((fwdPaths2 Φ τ).flatMap Digraph.listArcs) := by
    intro e he1c he2
    simp only [fwdPaths1Clause, fwdPaths2, List.flatMap_map, List.mem_flatMap] at he1c he2
    obtain ⟨s, _, hes⟩ := he1c; obtain ⟨p, _, hep⟩ := he2
    split_ifs at hes hep <;>
      simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hes hep <;>
      rcases hep with h | h <;>
      rw [hes] at h <;> simp at h
  simp only [List.flatMap_append]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨
    List.nodup_append.mpr ⟨h6, h4, fun _ ha _ hb h ↦ h6_4 ha (h ▸ hb)⟩, h1v, ?_⟩, h1c, ?_⟩, h2, ?_⟩
  · intro a ha b hb h; simp only [List.mem_append] at ha
    (rcases ha with h1 | h1) <;> [exact h6_1v h1 (h ▸ hb); exact h4_1v h1 (h ▸ hb)]
  · intro a ha b hb h; simp only [List.mem_append] at ha
    (rcases ha with (h1 | h1) | h1) <;>
      [exact h6_1c h1 (h ▸ hb); exact h4_1c h1 (h ▸ hb); exact h1v_1c h1 (h ▸ hb)]
  · intro a ha b hb h; simp only [List.mem_append] at ha
    (rcases ha with ((h1 | h1) | h1) | h1) <;>
      [exact h6_2 h1 (h ▸ hb); exact h4_2 h1 (h ▸ hb); exact h1v_2 h1 (h ▸ hb);
        exact h1c_2 h1 (h ▸ hb)]

private lemma length_filter_add_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons]
    have ih := length_filter_add_not p xs
    cases p x <;> simp <;> omega

/-- Forward path partition construction achieving exact interestingness score
`Real.logb 2 (ipReductionTarget Φ : ℝ)`. -/
theorem fwd_paths_exists {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    ∃ paths : List (List (Fin (ipReductionGraph Φ).numVerts)),
      IsPathPartition (ipReductionGraph Φ) paths ∧
        collectionScore (ipReductionGraph Φ) paths = Real.logb 2 (ipReductionTarget Φ : ℝ) := by
  let P6 := fwdPaths6 Φ τ; let P4 := fwdPaths4 Φ τ; let P1v := fwdPaths1Var Φ τ
  let P1c := fwdPaths1Clause Φ τ; let P2 := fwdPaths2 Φ τ
  let allV := P6 ++ P4 ++ P1v ++ P1c ++ P2
  have hP1c_len : P1c.length = 2 * Φ.clauses.length := by
    have hpart : ((allSlots Φ.clauses.length).filter fun s ↦ s.2 = fwdChosenSlot Φ τ s.1).length +
        ((allSlots Φ.clauses.length).filter fun s ↦ s.2 ≠ fwdChosenSlot Φ τ s.1).length =
        (allSlots Φ.clauses.length).length := by
      simpa [bne] using length_filter_add_not
        (fun s : Fin Φ.clauses.length × Fin 3 ↦ decide (s.2 = fwdChosenSlot Φ τ s.1))
        (allSlots Φ.clauses.length)
    have hchosen_len :
        ((allSlots Φ.clauses.length).filter fun s ↦ s.2 = fwdChosenSlot Φ τ s.1).length =
          Φ.clauses.length := by
      have heq : ((allSlots Φ.clauses.length).filter fun s ↦ s.2 = fwdChosenSlot Φ τ s.1).Perm
          ((List.finRange Φ.clauses.length).map fun j ↦ (j, fwdChosenSlot Φ τ j)) := by
        rw [List.perm_ext_iff_of_nodup ((allSlots_nodup _).filter _)
          ((List.nodup_finRange _).map fun j₁ j₂ h ↦ (Prod.mk.inj h).1)]
        intro s
        simp only [List.mem_filter, mem_allSlots, true_and, decide_eq_true_eq, List.mem_map,
          List.mem_finRange]
        exact ⟨fun h ↦ ⟨s.1, Prod.ext rfl h.symm⟩, fun ⟨j, hj⟩ ↦ hj ▸ rfl⟩
      rw [heq.length_eq, List.length_map, List.length_finRange]
    rw [allSlots_length] at hpart
    dsimp only [P1c, fwdPaths1Clause]
    rw [List.length_map]
    omega
  have hP2_len : P2.length = 2 * Φ.clauses.length := by
    have hpart : ((allOccPairs Φ).filter fun p ↦
          (ipOccSlot Φ p.1 p.2).2 = fwdChosenSlot Φ τ (ipOccSlot Φ p.1 p.2).1).length +
        ((allOccPairs Φ).filter fun p ↦
          (ipOccSlot Φ p.1 p.2).2 ≠ fwdChosenSlot Φ τ (ipOccSlot Φ p.1 p.2).1).length =
        (allOccPairs Φ).length := by
      simpa [bne] using length_filter_add_not
        (fun p : Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i) ↦
          decide ((ipOccSlot Φ p.1 p.2).2 = fwdChosenSlot Φ τ (ipOccSlot Φ p.1 p.2).1))
        (allOccPairs Φ)
    have hchosen_len : ((allOccPairs Φ).filter fun p ↦
          (ipOccSlot Φ p.1 p.2).2 = fwdChosenSlot Φ τ (ipOccSlot Φ p.1 p.2).1).length =
        Φ.clauses.length := by
      have heq : ((allOccPairs Φ).filter fun p ↦
            (ipOccSlot Φ p.1 p.2).2 = fwdChosenSlot Φ τ (ipOccSlot Φ p.1 p.2).1).Perm
          ((List.finRange Φ.clauses.length).map (fwdChosenOcc Φ τ)) := by
        rw [List.perm_ext_iff_of_nodup ((allOccPairs_nodup _).filter _)
          ((List.nodup_finRange _).map (fwdChosenOcc_injective Φ τ))]
        intro p
        simp only [List.mem_filter, mem_allOccPairs, true_and, decide_eq_true_eq, List.mem_map,
          List.mem_finRange]
        constructor
        · intro h
          refine ⟨(ipOccSlot Φ p.1 p.2).1, ?_⟩
          have hslot : ipOccSlot Φ p.1 p.2 =
              ((ipOccSlot Φ p.1 p.2).1, fwdChosenSlot Φ τ (ipOccSlot Φ p.1 p.2).1) :=
            Prod.ext rfl h
          have := congrArg (fun s : Fin Φ.clauses.length × Fin 3 ↦ ipSlotOcc Φ s.1 s.2) hslot
          simpa [fwdChosenOcc] using this.symm
        · rintro ⟨j, rfl⟩
          simp [-ipSlotOcc_fst, fwdChosenOcc, ipOccSlot_ipSlotOcc]
      rw [heq.length_eq, List.length_map, List.length_finRange]
    rw [allOccPairs_length] at hpart
    dsimp only [P2, fwdPaths2]
    rw [List.length_map]
    omega
  have hvalid : ∀ P ∈ allV, 2 ≤ P.length ∧ P.Nodup ∧ P.IsChain (ipAdj Φ) := by
    intro P hP
    simp only [allV, List.mem_append] at hP
    rcases hP with (((h | h) | h) | h) | h
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
      split_ifs <;> refine ⟨by simp, ?_, ?_⟩
      all_goals repeat rw [List.nodup_cons]
      all_goals simp [ipAdj_apply, nextOcc_def]
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      have hsat := fwdChosenSlot_sat hτ j
      dsimp only; split_ifs with hb <;> refine ⟨by simp, ?_, ?_⟩
      all_goals repeat rw [List.nodup_cons]
      all_goals
        simp [-ipSlotOcc_fst, ipAdj_apply, fwdChosenOcc, ipOccSlot_ipSlotOcc, hb, nextOcc_def]
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      dsimp only; split_ifs <;> refine ⟨by simp, ?_, by simp [ipAdj_apply]⟩
      all_goals repeat rw [List.nodup_cons]
      all_goals simp
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      dsimp only; split_ifs with hb <;>
        refine ⟨by simp, ?_, by simp [-ipSlotOcc_fst, ipAdj_apply, ipOccSlot_ipSlotOcc, hb]⟩
      all_goals repeat rw [List.nodup_cons]
      all_goals simp
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
      split_ifs <;> refine ⟨by simp, ?_, by simp [ipAdj_apply, nextOcc_def]⟩
      all_goals repeat rw [List.nodup_cons]
      all_goals simp
  have hlen : (allV.flatMap Digraph.listArcs).length = 29 * Φ.clauses.length := by
    have h6 : (P6.flatMap Digraph.listArcs).length = 18 * Φ.clauses.length := by
      dsimp only [P6, fwdPaths6]; rw [List.flatMap_map, List.length_flatMap]
      have hconst : ∀ p ∈ allOccPairs Φ, (Digraph.listArcs (if τ p.1 then
          [IPVert.s p.1, .t1 p.1 p.2, .t2 p.1 p.2, .v p.1 p.2, .ybar p.1 p.2,
            .u p.1 (nextOcc p.2), .t p.1]
          else [.s p.1, .t1 p.1 p.2, .t2 p.1 p.2, .v p.1 p.2, .y p.1 p.2,
            .u p.1 p.2, .t p.1])).length = 6 := fun p _ ↦ by split_ifs <;> rfl
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, allOccPairs_length]
      simp; omega
    have h4 : (P4.flatMap Digraph.listArcs).length = 4 * Φ.clauses.length := by
      dsimp only [P4, fwdPaths4]; rw [List.flatMap_map, List.length_flatMap]
      have hconst : ∀ j ∈ List.finRange Φ.clauses.length,
          (Digraph.listArcs (let p := fwdChosenOcc Φ τ j
            if (slotLit Φ (j, fwdChosenSlot Φ τ j)).2 then
              [IPVert.z0 j, .z1 j, .z2 j, .y p.1 p.2, .u p.1 p.2]
            else [.z0 j, .z1 j, .z2 j, .ybar p.1 p.2, .u p.1 (nextOcc p.2)])).length = 4 :=
        fun j _ ↦ by dsimp only; split_ifs <;> rfl
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, List.length_finRange]
      simp; omega
    have h1v : (P1v.flatMap Digraph.listArcs).length = Φ.clauses.length := by
      dsimp only [P1v, fwdPaths1Var]; rw [List.flatMap_map, List.length_flatMap]
      have hconst : ∀ j ∈ List.finRange Φ.clauses.length,
          (Digraph.listArcs (let p := fwdChosenOcc Φ τ j
            [IPVert.v p.1 p.2, if (slotLit Φ (j, fwdChosenSlot Φ τ j)).2 then
              .y p.1 p.2 else .ybar p.1 p.2])).length = 1 :=
        fun j _ ↦ by dsimp only; split_ifs <;> rfl
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, List.length_finRange]
      simp
    have h1c : (P1c.flatMap Digraph.listArcs).length = 2 * Φ.clauses.length := by
      have hlen1 : ∀ Q ∈ P1c, (Digraph.listArcs Q).length = 1 := by
        intro Q hQ; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hQ; dsimp only; split_ifs <;> rfl
      rw [List.length_flatMap, List.map_congr_left hlen1, List.map_const', List.sum_replicate,
        hP1c_len]
      simp
    have h2 : (P2.flatMap Digraph.listArcs).length = 4 * Φ.clauses.length := by
      have hlen2 : ∀ Q ∈ P2, (Digraph.listArcs Q).length = 2 := by
        intro Q hQ; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hQ; split_ifs <;> rfl
      rw [List.length_flatMap, List.map_congr_left hlen2, List.map_const', List.sum_replicate,
        hP2_len]
      simp; omega
    simp only [allV, List.flatMap_append, List.length_append, h6, h4, h1v, h1c, h2]
    omega
  refine ⟨allV.map (mapIPPath Φ),
    isPathPartition_of_nodup_length hvalid (fwd_arcs_nodup hτ) hlen, ?_⟩
  let m : ℝ := (Φ.clauses.length : ℝ)
  have hs6 : collectionScore (ipReductionGraph Φ) (P6.map (mapIPPath Φ)) =
      (3 * m) * (Real.logb 2 (Nat.factorial 6 : ℝ) + (29 * m) * Real.logb 2 7) := by
    rw [collectionScore_def, List.map_map]
    have hconst : ∀ p ∈ allOccPairs Φ,
        pathScore (ipReductionGraph Φ) (mapIPPath Φ (if τ p.1 then
          [IPVert.s p.1, .t1 p.1 p.2, .t2 p.1 p.2, .v p.1 p.2, .ybar p.1 p.2,
            .u p.1 (nextOcc p.2), .t p.1]
          else [.s p.1, .t1 p.1 p.2, .t2 p.1 p.2, .v p.1 p.2, .y p.1 p.2,
            .u p.1 p.2, .t p.1])) =
          Real.logb 2 (Nat.factorial 6 : ℝ) + (29 * m) * Real.logb 2 7 := by
      intro p _; split_ifs
      · exact pathScore_mapIPPath_six p.1 p.2 (nextOcc p.2) (.ybar p.1 p.2) (Or.inr rfl)
      · exact pathScore_mapIPPath_six p.1 p.2 p.2 (.y p.1 p.2) (Or.inl rfl)
    dsimp only [P6, fwdPaths6]
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [List.map_congr_left hconst, List.map_const',
      List.sum_replicate, allOccPairs_length, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hs4 : collectionScore (ipReductionGraph Φ) (P4.map (mapIPPath Φ)) =
      m * Real.logb 2 (Nat.factorial 5 : ℝ) := by
    rw [collectionScore_def, List.map_map]
    have hconst : ∀ j ∈ List.finRange Φ.clauses.length,
        pathScore (ipReductionGraph Φ) (mapIPPath Φ (let p := fwdChosenOcc Φ τ j
          if (slotLit Φ (j, fwdChosenSlot Φ τ j)).2 then
            [IPVert.z0 j, .z1 j, .z2 j, .y p.1 p.2, .u p.1 p.2]
          else [.z0 j, .z1 j, .z2 j, .ybar p.1 p.2, .u p.1 (nextOcc p.2)])) =
          Real.logb 2 (Nat.factorial 5 : ℝ) := by
      intro j _; dsimp only; split_ifs <;>
        (rw [pathScore_mapIPPath_unit fun e he ↦ by
           simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
             List.mem_cons, List.not_mem_nil, or_false] at he
           rcases he with rfl | rfl | rfl | rfl <;> rfl]
         rfl)
    dsimp only [P4, fwdPaths4]
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [List.map_congr_left hconst, List.map_const',
      List.sum_replicate, List.length_finRange, nsmul_eq_mul]
  have hs1v : collectionScore (ipReductionGraph Φ) (P1v.map (mapIPPath Φ)) =
      m * Real.logb 2 2 := by
    rw [collectionScore_def, List.map_map]
    have hconst : ∀ j ∈ List.finRange Φ.clauses.length,
        pathScore (ipReductionGraph Φ) (mapIPPath Φ (let p := fwdChosenOcc Φ τ j
          [IPVert.v p.1 p.2, if (slotLit Φ (j, fwdChosenSlot Φ τ j)).2 then
            .y p.1 p.2 else .ybar p.1 p.2])) = Real.logb 2 2 := by
      intro j _; dsimp only; split_ifs <;>
        (rw [pathScore_mapIPPath_unit fun e he ↦ by
           simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
             List.mem_singleton] at he
           subst he; rfl]
         rfl)
    dsimp only [P1v, fwdPaths1Var]
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [List.map_congr_left hconst, List.map_const',
      List.sum_replicate, List.length_finRange, nsmul_eq_mul]
  have hs1c : collectionScore (ipReductionGraph Φ) (P1c.map (mapIPPath Φ)) =
      (2 * m) * Real.logb 2 2 := by
    rw [collectionScore_def, List.map_map]
    have hconst : ∀ Q ∈ P1c,
        (pathScore (ipReductionGraph Φ) ∘ mapIPPath Φ) Q = Real.logb 2 2 := by
      intro Q hQ; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hQ
      dsimp only [Function.comp_apply]; split_ifs <;>
        (rw [pathScore_mapIPPath_unit fun e he ↦ by
           simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
             List.mem_singleton] at he
           subst he; rfl]
         rfl)
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, hP1c_len, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
  have hs2 : collectionScore (ipReductionGraph Φ) (P2.map (mapIPPath Φ)) =
      (2 * m) * (Real.logb 2 2 + Real.logb 2 3) := by
    rw [collectionScore_def, List.map_map]
    have hconst : ∀ Q ∈ P2,
        (pathScore (ipReductionGraph Φ) ∘ mapIPPath Φ) Q = Real.logb 2 2 + Real.logb 2 3 := by
      intro Q hQ; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hQ
      dsimp only [Function.comp_apply]; split_ifs <;>
        (rw [pathScore_mapIPPath_unit fun e he ↦ by
           simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
             List.mem_cons, List.not_mem_nil, or_false] at he
           rcases he with rfl | rfl <;> rfl]
         have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 2 * 3 := by norm_num [Nat.factorial]
         change Real.logb 2 ((Nat.factorial 3 : ℕ) : ℝ) = _
         rw [h6, Real.logb_mul (by norm_num) (by norm_num)])
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, hP2_len, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
  simp only [allV, List.map_append, collectionScore_append, hs6, hs4, hs1v, hs1c, hs2,
    logb_ipReductionTarget]
  push_cast
  dsimp only [m]
  ring

end Papers.arxiv_2503_13398
