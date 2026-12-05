module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.PQStructure

import Mathlib.Tactic.Linarith

/-!
# Explicit PQ-Tree Realizations and the Consecutive Set Theorem

This module parameterizes all linear orderings represented by a canonical PQ-tree and establishes
the Consecutive Set Theorem for P-nodes:

* `PQTree.realize`, `ValidPIdx`, `PQTree.represents_realize`, `PQTree.exists_realize_of_represents`:
  every represented ordering of a canonical PQ-tree is realized by binary node orientation bits
  `flip` and degree-`≥ 3` P-node child index permutations `pIdx`.
* `precedes_realize_iff_binary`, `precedes_realize_iff_pNode3`: exact relative-order formulas at
  binary nodes and degree-`≥ 3` P-nodes.
* `exists_represents_with_subtree` and `consecIn_pNode_full`: the Consecutive Set Theorem for
  P-nodes of any degree `≥ 2`.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Explicit Realization Parameterization (`PQTree.realize`) -/

/-- Explicit realization of a PQ-tree given orientation bits `flip` for binary nodes (Q-nodes and
degree-2 P-nodes) and child index permutations `pIdx` for degree-`≥ 3` P-nodes. -/
def PQTree.realize {α : Type*} (flip : PQTree α → Bool)
    (pIdx : PQTree α → List ℕ) : PQTree α → List α
  | .null => []
  | .empty => []
  | .leaf x => [x]
  | .pNode cs =>
    if cs.length = 2 then
      let cs' := if flip (.pNode cs) then cs.reverse else cs
      cs'.attach.flatMap fun ⟨c, hc⟩ ↦
        have hmem : c ∈ cs := by
          dsimp only [cs'] at hc
          split_ifs at hc with hf
          · exact List.mem_reverse.mp hc
          · exact hc
        PQTree.realize flip pIdx c
    else
      (pIdx (.pNode cs)).flatMap fun i ↦
        if hi : i < cs.length then PQTree.realize flip pIdx (cs[i]'hi) else []
  | .qNode cs =>
    let cs' := if flip (.qNode cs) then cs.reverse else cs
    cs'.attach.flatMap fun ⟨c, hc⟩ ↦
      have hmem : c ∈ cs := by
        dsimp only [cs'] at hc
        split_ifs at hc with hf
        · exact List.mem_reverse.mp hc
        · exact hc
      PQTree.realize flip pIdx c
termination_by T => sizeOf T
decreasing_by
  all_goals
    first
      | (have hlt := List.sizeOf_lt_of_mem hmem
         first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
               | (simp only [PQTree.qNode.sizeOf_spec]; omega))
      | (have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
         simp only [PQTree.pNode.sizeOf_spec]; omega)

/-- Equation lemma for `PQTree.realize` on `null`. -/
theorem PQTree.realize_null {α : Type*} (flip : PQTree α → Bool) (pIdx : PQTree α → List ℕ) :
    (PQTree.null : PQTree α).realize flip pIdx = [] := by rw [realize]

/-- Equation lemma for `PQTree.realize` on `empty`. -/
theorem PQTree.realize_empty {α : Type*} (flip : PQTree α → Bool) (pIdx : PQTree α → List ℕ) :
    (PQTree.empty : PQTree α).realize flip pIdx = [] := by rw [realize]

/-- Equation lemma for `PQTree.realize` on `leaf`. -/
theorem PQTree.realize_leaf {α : Type*} (flip : PQTree α → Bool) (pIdx : PQTree α → List ℕ)
    (x : α) : (PQTree.leaf x).realize flip pIdx = [x] := by rw [realize]

/-- Equation lemma for `PQTree.realize` on a degree-2 `pNode`. -/
theorem PQTree.realize_pNode_two {α : Type*} (flip : PQTree α → Bool)
    (pIdx : PQTree α → List ℕ) {cs : List (PQTree α)} (h2 : cs.length = 2) :
    (PQTree.pNode cs).realize flip pIdx =
      (if flip (.pNode cs) then cs.reverse else cs).flatMap (PQTree.realize flip pIdx) := by
  rw [realize]
  simp only [h2, ↓reduceIte, List.flatMap_def, List.map_attach_eq_pmap, List.pmap_eq_map]

/-- Equation lemma for `PQTree.realize` on a degree-`≥ 3` `pNode`. -/
theorem PQTree.realize_pNode_three {α : Type*} (flip : PQTree α → Bool)
    (pIdx : PQTree α → List ℕ) {cs : List (PQTree α)} (h3 : 3 ≤ cs.length) :
    (PQTree.pNode cs).realize flip pIdx =
      (pIdx (.pNode cs)).flatMap fun i ↦
        if hi : i < cs.length then (cs[i]'hi).realize flip pIdx else [] := by
  rw [realize]
  simp only [show cs.length ≠ 2 by omega, ↓reduceIte]

/-- Equation lemma for `PQTree.realize` on `qNode`. -/
theorem PQTree.realize_qNode {α : Type*} (flip : PQTree α → Bool)
    (pIdx : PQTree α → List ℕ) (cs : List (PQTree α)) :
    (PQTree.qNode cs).realize flip pIdx =
      (if flip (.qNode cs) then cs.reverse else cs).flatMap (PQTree.realize flip pIdx) := by
  rw [realize]
  simp only [List.flatMap_def, List.map_attach_eq_pmap, List.pmap_eq_map]

/-- Validity of `pIdx` on `T`: every degree-`≥ 3` P-node subtree receives a permutation of
`List.range cs.length`. -/
def ValidPIdx {α : Type*} (T : PQTree α) (pIdx : PQTree α → List ℕ) : Prop :=
  ∀ cs, (PQTree.pNode cs).IsSubtreeOf T → 3 ≤ cs.length →
    (pIdx (.pNode cs)).Perm (List.range cs.length)

/-- Characterization of `ValidPIdx`. -/
theorem validPIdx_iff {α : Type*} (T : PQTree α) (pIdx : PQTree α → List ℕ) :
    ValidPIdx T pIdx ↔
      ∀ cs, (PQTree.pNode cs).IsSubtreeOf T → 3 ≤ cs.length →
        (pIdx (.pNode cs)).Perm (List.range cs.length) := Iff.rfl

/-- Helper: mapping `List.range cs.length` through `cs[i]?` equals `cs`. -/
theorem map_getElem_range {α : Type*} (cs : List α) :
    (List.range cs.length).filterMap (fun i ↦ cs[i]?) = cs := by
  induction cs using List.reverseRecOn with
  | nil => simp
  | append_singleton cs' a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
    have hcongr : (List.range cs'.length).filterMap (fun i ↦ (cs' ++ [a])[i]?) =
        (List.range cs'.length).filterMap (fun i ↦ cs'[i]?) := by
      refine List.filterMap_congr fun i hi ↦ ?_
      have hlt : i < cs'.length := List.mem_range.mp hi
      rw [List.getElem?_append_left hlt]
    rw [hcongr, ih]
    simp

/-- Helper: `filterMap (cs[·]?)` along a permutation of `List.range cs.length` is a permutation
of `cs`. -/
theorem perm_filterMap_getElem_of_perm_range {α : Type*} {cs : List α} {idx : List ℕ}
    (hp : idx.Perm (List.range cs.length)) :
    (idx.filterMap (fun i ↦ cs[i]?)).Perm cs := by
  have h1 := hp.filterMap (fun i ↦ cs[i]?)
  rwa [map_getElem_range] at h1

/-- Helper: `flatMap` of `if hi : i < cs.length then f cs[i] else []` equals
`(idx.filterMap (cs[·]?)).flatMap f`. -/
theorem flatMap_getElem_eq_filterMap {α β : Type*} (cs : List α) (f : α → List β)
    (idx : List ℕ) :
    (idx.flatMap fun i ↦ if hi : i < cs.length then f (cs[i]'hi) else []) =
      (idx.filterMap fun i ↦ cs[i]?).flatMap f := by
  induction idx with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.filterMap_cons, ih]
    by_cases hi : i < cs.length
    · simp [hi]
    · simp [hi]

/-- Realization depends only on values of `flip` and `pIdx` on subtrees of `T`. -/
theorem PQTree.realize_congr {α : Type*} {T : PQTree α}
    {flip₁ flip₂ : PQTree α → Bool} {pIdx₁ pIdx₂ : PQTree α → List ℕ}
    (hflip : ∀ μ, μ.IsSubtreeOf T → flip₁ μ = flip₂ μ)
    (hpIdx : ∀ μ, μ.IsSubtreeOf T → pIdx₁ μ = pIdx₂ μ) :
    T.realize flip₁ pIdx₁ = T.realize flip₂ pIdx₂ := by
  match T with
  | .null => rw [realize_null, realize_null]
  | .empty => rw [realize_empty, realize_empty]
  | .leaf x => rw [realize_leaf, realize_leaf]
  | .pNode cs =>
    by_cases h2 : cs.length = 2
    · rw [realize_pNode_two _ _ h2, realize_pNode_two _ _ h2,
        hflip (.pNode cs) .refl]
      refine List.flatMap_congr fun c hc ↦ ?_
      have hmem : c ∈ cs := by
        split_ifs at hc with hf
        · exact List.mem_reverse.mp hc
        · exact hc
      exact PQTree.realize_congr
        (fun μ hμ ↦ hflip μ (.pChild hmem hμ))
        (fun μ hμ ↦ hpIdx μ (.pChild hmem hμ))
    · rw [realize, realize]
      simp only [h2, ↓reduceIte, hpIdx (.pNode cs) .refl]
      refine List.flatMap_congr fun i _ ↦ ?_
      split_ifs with hi
      · exact PQTree.realize_congr
          (fun μ hμ ↦ hflip μ (.pChild (List.getElem_mem hi) hμ))
          (fun μ hμ ↦ hpIdx μ (.pChild (List.getElem_mem hi) hμ))
      · rfl
  | .qNode cs =>
    rw [realize_qNode, realize_qNode, hflip (.qNode cs) .refl]
    refine List.flatMap_congr fun c hc ↦ ?_
    have hmem : c ∈ cs := by
      split_ifs at hc with hf
      · exact List.mem_reverse.mp hc
      · exact hc
    exact PQTree.realize_congr
      (fun μ hμ ↦ hflip μ (.qChild hmem hμ))
      (fun μ hμ ↦ hpIdx μ (.qChild hmem hμ))
termination_by sizeOf T
decreasing_by
  all_goals
    first
      | (have hlt := List.sizeOf_lt_of_mem hmem
         first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
               | (simp only [PQTree.qNode.sizeOf_spec]; omega))
      | (have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
         simp only [PQTree.pNode.sizeOf_spec]; omega)

/-- Every valid realization of a canonical non-null PQ-tree is represented by `T`. -/
theorem PQTree.represents_realize {α : Type*} {T : PQTree α}
    (hcan : T = .empty ∨ T.IsCanonicalSubtree)
    {flip : PQTree α → Bool} {pIdx : PQTree α → List ℕ} (hv : ValidPIdx T pIdx) :
    T.Represents (T.realize flip pIdx) := by
  match T with
  | .null => rcases hcan with h | h <;> [cases h; exact absurd h not_isCanonicalSubtree_null]
  | .empty => rw [realize_empty]; exact .empty
  | .leaf x => rw [realize_leaf]; exact .leaf x
  | .pNode cs =>
    rcases hcan with h | hcan
    · cases h
    · rw [isCanonicalSubtree_pNode] at hcan
      by_cases h2 : cs.length = 2
      · rw [realize_pNode_two _ _ h2, List.flatMap_def]
        set cs' := if flip (.pNode cs) then cs.reverse else cs
        have hperm : cs'.Perm cs := by
          dsimp only [cs']; split_ifs
          · exact List.reverse_perm cs
          · exact List.Perm.refl cs
        refine .pNode hperm ?_
        rw [List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun c hc ↦
          PQTree.represents_realize (Or.inr (hcan.2 c (hperm.subset hc)))
            (fun ds hds h3 ↦ hv ds (.pChild (hperm.subset hc) hds) h3)
      · have h3 : 3 ≤ cs.length := by omega
        rw [realize_pNode_three _ _ h3, flatMap_getElem_eq_filterMap, List.flatMap_def]
        have hperm := perm_filterMap_getElem_of_perm_range (hv cs .refl h3)
        refine .pNode hperm ?_
        rw [List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun c hc ↦
          PQTree.represents_realize (Or.inr (hcan.2 c (hperm.subset hc)))
            (fun ds hds h3' ↦ hv ds (.pChild (hperm.subset hc) hds) h3')
  | .qNode cs =>
    rcases hcan with h | hcan
    · cases h
    · rw [isCanonicalSubtree_qNode] at hcan
      rw [realize_qNode, List.flatMap_def]
      set cs' := if flip (.qNode cs) then cs.reverse else cs
      have hdir : cs' = cs ∨ cs' = cs.reverse := by
        dsimp only [cs']; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hmem : ∀ c ∈ cs', c ∈ cs := by
        rcases hdir with h | h <;> rw [h]
        · exact fun _ h' ↦ h'
        · exact fun _ h' ↦ List.mem_reverse.mp h'
      refine .qNode hdir ?_
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun c hc ↦
        PQTree.represents_realize (Or.inr (hcan.2 c (hmem c hc)))
          (fun ds hds h3 ↦ hv ds (.qChild (hmem c hc) hds) h3)
termination_by sizeOf T
decreasing_by
  all_goals
    first
      | (have hlt := List.sizeOf_lt_of_mem (hperm.subset hc)
         simp only [PQTree.pNode.sizeOf_spec]; omega)
      | (have hlt := List.sizeOf_lt_of_mem (hmem c hc)
         simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- Conversely, every ordering represented by a canonical PQ-tree is `T.realize flip pIdx` for
some `flip` and valid `pIdx`. -/
theorem PQTree.exists_realize_of_represents {α : Type*} {T : PQTree α}
    (hcan : T.IsCanonical) {l : List α} (hrep : T.Represents l) :
    ∃ flip pIdx, ValidPIdx T pIdx ∧ l = T.realize flip pIdx := by
  classical
  match T with
  | .null => cases hrep
  | .empty =>
    cases hrep
    exact ⟨fun _ ↦ false, fun _ ↦ [],
      ⟨fun _ h _ ↦ (by rw [isSubtreeOf_empty] at h; cases h), (realize_empty _ _).symm⟩⟩
  | .leaf x =>
    cases hrep
    exact ⟨fun _ ↦ false, fun _ ↦ [],
      ⟨fun _ h _ ↦ (by rw [isSubtreeOf_leaf] at h; cases h), (realize_leaf _ _ x).symm⟩⟩
  | .pNode cs =>
    rw [isCanonical_iff] at hcan
    have hcs : (PQTree.pNode cs).IsCanonicalSubtree := by
      rcases hcan.2 with h | h | hs <;> [cases h; cases h; exact hs]
    rw [isCanonicalSubtree_pNode] at hcs
    have hnd := hcan.1
    rw [leavesList_pNode] at hnd
    have hcs_nd : cs.Nodup := nodup_children_of_nodup_flatMap hnd fun c hc ↦
      length_leavesList_pos_of_isNonNullSubtree c (hcs.2 c hc).isNonNullSubtree
    cases hrep with
    | @pNode _ cs' ls hperm hls =>
      have hchild : ∀ c ∈ cs, ∃ fc pc, ValidPIdx c pc ∧
          ∀ k (hk : k < cs'.length), cs'[k]'hk = c →
            ls[k]'(hls.length_eq ▸ hk) = c.realize fc pc := by
        intro c hc
        have hmem' : c ∈ cs' := hperm.symm.subset hc
        obtain ⟨k₀, hk₀, hck₀⟩ := List.mem_iff_getElem.mp hmem'
        have hrep_c : c.Represents (ls[k₀]'(hls.length_eq ▸ hk₀)) := by
          rw [← hck₀]; exact (List.forall₂_iff_get.mp hls).2 k₀ hk₀ (hls.length_eq ▸ hk₀)
        have hc_can : c.IsCanonical :=
          (isCanonical_iff c).mpr ⟨nodup_child_leavesList hnd hc, Or.inr (Or.inr (hcs.2 c hc))⟩
        obtain ⟨fc, pc, hvc, heqc⟩ := PQTree.exists_realize_of_represents hc_can hrep_c
        refine ⟨fc, pc, hvc, fun k hk hck ↦ ?_⟩
        have hk_eq : k = k₀ := (List.Nodup.getElem_inj_iff (hperm.nodup_iff.mpr hcs_nd)).mp
          (hck.trans hck₀.symm)
        subst hk_eq; exact heqc
      choose fc pc hvc hmatch using hchild
      let idxList : List ℕ := cs'.map (fun c ↦ cs.idxOf c)
      have hidx_perm : idxList.Perm (List.range cs.length) := by
        have hcs_eq : cs.map (fun c ↦ cs.idxOf c) = List.range cs.length := by
          refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
          simp only [List.getElem_map, List.getElem_range]
          have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem (by simpa using hi))
          exact (List.Nodup.getElem_inj_iff hcs_nd).mp (List.getElem_idxOf hlt)
        rw [← hcs_eq]
        exact hperm.map _
      have hflt_eq : idxList.filterMap (fun i ↦ cs[i]?) = cs' := by
        have hgen : ∀ ds : List (PQTree α), (∀ c ∈ ds, c ∈ cs) →
            (ds.map (fun c ↦ cs.idxOf c)).filterMap (fun i ↦ cs[i]?) = ds := by
          intro ds hds
          induction ds with
          | nil => rfl
          | cons a rest ih =>
            have hlt := List.idxOf_lt_length_of_mem (hds a List.mem_cons_self)
            simp only [List.map_cons, List.filterMap_cons, List.getElem?_eq_getElem hlt,
              List.getElem_idxOf hlt, ih (fun x hx ↦ hds x (List.mem_cons_of_mem _ hx))]
        exact hgen cs' (fun c hc ↦ hperm.subset hc)
      let flipTop : Bool := decide (cs' = cs.reverse ∧ cs' ≠ cs)
      let flipAll : PQTree α → Bool := fun μ ↦
        if μ = .pNode cs then flipTop
        else if h : ∃ c, ∃ _ : c ∈ cs, μ.IsSubtreeOf c then
          fc h.choose h.choose_spec.choose μ
        else false
      let pIdxAll : PQTree α → List ℕ := fun μ ↦
        if μ = .pNode cs then idxList
        else if h : ∃ c, ∃ _ : c ∈ cs, μ.IsSubtreeOf c then
          pc h.choose h.choose_spec.choose μ
        else []
      have hsub_uniq : ∀ (c : PQTree α) (hc : c ∈ cs) (μ : PQTree α), μ.IsSubtreeOf c →
          flipAll μ = fc c hc μ ∧ pIdxAll μ = pc c hc μ := by
        intro c hc μ hμ
        have hne_top : μ ≠ .pNode cs := by
          intro heq; subst heq
          have h1 := hμ.sizeOf_le; have h2 := List.sizeOf_lt_of_mem hc
          simp only [PQTree.pNode.sizeOf_spec] at h1; omega
        have hex : ∃ c', ∃ _ : c' ∈ cs, μ.IsSubtreeOf c' := ⟨c, hc, hμ⟩
        have hchoose_eq : hex.choose = c := by
          have hc' := hex.choose_spec.choose
          have hμ' := hex.choose_spec.choose_spec
          obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hc'
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hc
          by_contra hneq
          have hij : i ≠ j := fun heq ↦ by subst heq; exact hneq (hi_eq.symm.trans hj_eq)
          have hpos := length_leavesList_pos_of_isNonNullSubtree μ
            (hμ.isCanonicalSubtree (hcs.2 c hc)).isNonNullSubtree
          obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
          exact disjoint_getElem_leavesList hnd hi hj hij
            (hi_eq ▸ hμ'.leavesList_subset x hx) (hj_eq ▸ hμ.leavesList_subset x hx)
        have hf_eq : fc hex.choose hex.choose_spec.choose μ = fc c hc μ := by congr 1
        have hp_eq : pc hex.choose hex.choose_spec.choose μ = pc c hc μ := by congr 1
        simp only [flipAll, pIdxAll, hne_top, ↓reduceIte, hex, ↓reduceDIte, hf_eq, hp_eq, and_self]
      have hls_eq : ls = cs'.map (PQTree.realize flipAll pIdxAll) := by
        refine List.ext_getElem (by rw [List.length_map, hls.length_eq]) fun k hk₁ hk₂ ↦ ?_
        have hk' : k < cs'.length := hls.length_eq ▸ hk₁
        have hc : cs'[k]'hk' ∈ cs := hperm.subset (List.getElem_mem hk')
        rw [List.getElem_map, hmatch (cs'[k]'hk') hc k hk' rfl]
        exact PQTree.realize_congr (fun μ hμ ↦ (hsub_uniq _ hc μ hμ).1.symm)
          (fun μ hμ ↦ (hsub_uniq _ hc μ hμ).2.symm)
      refine ⟨flipAll, pIdxAll, ?_, ?_⟩
      · intro ds hds h3
        rw [isSubtreeOf_pNode] at hds
        rcases hds with htop | ⟨c, hc, hsub⟩
        · cases htop
          simpa [pIdxAll] using hidx_perm
        · rw [(hsub_uniq c hc (.pNode ds) hsub).2]
          exact hvc c hc ds hsub h3
      · by_cases h2 : cs.length = 2
        · rw [realize_pNode_two _ _ h2]
          have hcs'_dir : cs' = cs ∨ cs' = cs.reverse := by
            rcases cs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at h2
            rcases cs' with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
            · have := hperm.length_eq; simp at this
            · have := hperm.length_eq; simp at this
            · have hx := hperm.subset List.mem_cons_self
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with hx | hx
              · subst hx
                have hp' : [y].Perm [b] := (List.perm_cons x).mp hperm
                have hy := (List.cons.inj (List.perm_singleton.mp hp')).1
                exact Or.inl (by subst hy; rfl)
              · subst hx
                have hp' : [x, y].Perm [x, a] := hperm.trans (List.Perm.swap x a [])
                have hp'' : [y].Perm [a] := (List.perm_cons x).mp hp'
                have hy := (List.cons.inj (List.perm_singleton.mp hp'')).1
                exact Or.inr (by subst hy; rfl)
            · have := hperm.length_eq; simp at this
          have hsel : (if flipAll (.pNode cs) then cs.reverse else cs) = cs' := by
            simp only [flipAll, ↓reduceIte, flipTop]
            rcases hcs'_dir with rfl | hrev
            · simp
            · by_cases hne : cs' = cs
              · simp [hne]
              · have hne' : cs.reverse ≠ cs := hrev ▸ hne
                simp [hrev, hne']
          rw [hsel, List.flatMap_def, ← hls_eq]
        · have h3 : 3 ≤ cs.length := by omega
          rw [realize_pNode_three _ _ h3, flatMap_getElem_eq_filterMap]
          simp only [pIdxAll, ↓reduceIte, hflt_eq, List.flatMap_def, ← hls_eq]
  | .qNode cs =>
    rw [isCanonical_iff] at hcan
    have hcs : (PQTree.qNode cs).IsCanonicalSubtree := by
      rcases hcan.2 with h | h | hs <;> [cases h; cases h; exact hs]
    rw [isCanonicalSubtree_qNode] at hcs
    have hnd := hcan.1
    rw [leavesList_qNode] at hnd
    have hcs_nd : cs.Nodup := nodup_children_of_nodup_flatMap hnd fun c hc ↦
      length_leavesList_pos_of_isNonNullSubtree c (hcs.2 c hc).isNonNullSubtree
    cases hrep with
    | @qNode _ cs' ls hdir hls =>
      have hperm : cs'.Perm cs := by
        rcases hdir with rfl | rfl
        · exact List.Perm.refl _
        · exact List.reverse_perm _
      have hchild : ∀ c ∈ cs, ∃ fc pc, ValidPIdx c pc ∧
          ∀ k (hk : k < cs'.length), cs'[k]'hk = c →
            ls[k]'(hls.length_eq ▸ hk) = c.realize fc pc := by
        intro c hc
        have hmem' : c ∈ cs' := hperm.symm.subset hc
        obtain ⟨k₀, hk₀, hck₀⟩ := List.mem_iff_getElem.mp hmem'
        have hrep_c : c.Represents (ls[k₀]'(hls.length_eq ▸ hk₀)) := by
          rw [← hck₀]; exact (List.forall₂_iff_get.mp hls).2 k₀ hk₀ (hls.length_eq ▸ hk₀)
        have hc_can : c.IsCanonical :=
          (isCanonical_iff c).mpr ⟨nodup_child_leavesList hnd hc, Or.inr (Or.inr (hcs.2 c hc))⟩
        obtain ⟨fc, pc, hvc, heqc⟩ := PQTree.exists_realize_of_represents hc_can hrep_c
        refine ⟨fc, pc, hvc, fun k hk hck ↦ ?_⟩
        have hk_eq : k = k₀ := (List.Nodup.getElem_inj_iff (hperm.nodup_iff.mpr hcs_nd)).mp
          (hck.trans hck₀.symm)
        subst hk_eq; exact heqc
      choose fc pc hvc hmatch using hchild
      let flipTop : Bool := decide (cs' = cs.reverse ∧ cs' ≠ cs)
      let flipAll : PQTree α → Bool := fun μ ↦
        if μ = .qNode cs then flipTop
        else if h : ∃ c, ∃ _ : c ∈ cs, μ.IsSubtreeOf c then
          fc h.choose h.choose_spec.choose μ
        else false
      let pIdxAll : PQTree α → List ℕ := fun μ ↦
        if h : ∃ c, ∃ _ : c ∈ cs, μ.IsSubtreeOf c then
          pc h.choose h.choose_spec.choose μ
        else []
      have hsub_uniq : ∀ (c : PQTree α) (hc : c ∈ cs) (μ : PQTree α), μ.IsSubtreeOf c →
          flipAll μ = fc c hc μ ∧ pIdxAll μ = pc c hc μ := by
        intro c hc μ hμ
        have hne_top : μ ≠ .qNode cs := by
          intro heq; subst heq
          have h1 := hμ.sizeOf_le; have h2 := List.sizeOf_lt_of_mem hc
          simp only [PQTree.qNode.sizeOf_spec] at h1; omega
        have hex : ∃ c', ∃ _ : c' ∈ cs, μ.IsSubtreeOf c' := ⟨c, hc, hμ⟩
        have hchoose_eq : hex.choose = c := by
          have hc' := hex.choose_spec.choose
          have hμ' := hex.choose_spec.choose_spec
          obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hc'
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hc
          by_contra hneq
          have hij : i ≠ j := fun heq ↦ by subst heq; exact hneq (hi_eq.symm.trans hj_eq)
          have hpos := length_leavesList_pos_of_isNonNullSubtree μ
            (hμ.isCanonicalSubtree (hcs.2 c hc)).isNonNullSubtree
          obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
          exact disjoint_getElem_leavesList hnd hi hj hij
            (hi_eq ▸ hμ'.leavesList_subset x hx) (hj_eq ▸ hμ.leavesList_subset x hx)
        have hf_eq : fc hex.choose hex.choose_spec.choose μ = fc c hc μ := by congr 1
        have hp_eq : pc hex.choose hex.choose_spec.choose μ = pc c hc μ := by congr 1
        simp only [flipAll, pIdxAll, hne_top, ↓reduceIte, hex, ↓reduceDIte, hf_eq, hp_eq, and_self]
      have hls_eq : ls = cs'.map (PQTree.realize flipAll pIdxAll) := by
        refine List.ext_getElem (by rw [List.length_map, hls.length_eq]) fun k hk₁ hk₂ ↦ ?_
        have hk' : k < cs'.length := hls.length_eq ▸ hk₁
        have hc : cs'[k]'hk' ∈ cs := hperm.subset (List.getElem_mem hk')
        rw [List.getElem_map, hmatch (cs'[k]'hk') hc k hk' rfl]
        exact PQTree.realize_congr (fun μ hμ ↦ (hsub_uniq _ hc μ hμ).1.symm)
          (fun μ hμ ↦ (hsub_uniq _ hc μ hμ).2.symm)
      refine ⟨flipAll, pIdxAll, ?_, ?_⟩
      · intro ds hds h3
        rw [isSubtreeOf_qNode] at hds
        rcases hds with htop | ⟨c, hc, hsub⟩
        · cases htop
        · rw [(hsub_uniq c hc (.pNode ds) hsub).2]
          exact hvc c hc ds hsub h3
      · rw [realize_qNode]
        have hsel : (if flipAll (.qNode cs) then cs.reverse else cs) = cs' := by
          simp only [flipAll, ↓reduceIte, flipTop]
          rcases hdir with rfl | hrev
          · simp
          · by_cases hne : cs' = cs
            · simp [hne]
            · have hne' : cs.reverse ≠ cs := hrev ▸ hne
              simp [hrev, hne']
        rw [hsel, List.flatMap_def, ← hls_eq]
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- In any valid realization of a canonical subtree, `Precedes` lifts from any subtree. -/
theorem precedes_realize_of_subtree {α : Type*} {T μ : PQTree α}
    (hcan : T.IsCanonicalSubtree) (hsub : μ.IsSubtreeOf T)
    {flip : PQTree α → Bool} {pIdx : PQTree α → List ℕ} (hv : ValidPIdx T pIdx)
    {x y : α} (h : Precedes (μ.realize flip pIdx) x y) :
    Precedes (T.realize flip pIdx) x y := by
  induction hsub with
  | refl => exact h
  | @pChild cs c hc hsub' ih =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    have hrec := ih (hcan.2 c hc) (fun ds hds h3 ↦ hv ds (.pChild hc hds) h3)
    by_cases h2 : cs.length = 2
    · rw [PQTree.realize_pNode_two _ _ h2, List.flatMap_def]
      set cs' := if flip (.pNode cs) then cs.reverse else cs
      have hc' : c ∈ cs' := by
        dsimp only [cs']; split_ifs
        · exact List.mem_reverse.mpr hc
        · exact hc
      obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hc'
      have hki : k < (cs'.map (PQTree.realize flip pIdx)).length := by simpa using hk
      exact precedes_flatten_of_same hki (by simpa [hck] using hrec)
    · have h3 : 3 ≤ cs.length := by omega
      rw [PQTree.realize_pNode_three _ _ h3, flatMap_getElem_eq_filterMap, List.flatMap_def]
      have hperm := perm_filterMap_getElem_of_perm_range (hv cs .refl h3)
      have hc' : c ∈ (pIdx (.pNode cs)).filterMap (fun i ↦ cs[i]?) := hperm.symm.subset hc
      obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hc'
      have hki : k < (((pIdx (.pNode cs)).filterMap (fun i ↦ cs[i]?)).map
          (PQTree.realize flip pIdx)).length := by simpa using hk
      exact precedes_flatten_of_same hki (by simpa [hck] using hrec)
  | @qChild cs c hc hsub' ih =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    have hrec := ih (hcan.2 c hc) (fun ds hds h3 ↦ hv ds (.qChild hc hds) h3)
    rw [PQTree.realize_qNode, List.flatMap_def]
    set cs' := if flip (.qNode cs) then cs.reverse else cs
    have hc' : c ∈ cs' := by
      dsimp only [cs']; split_ifs
      · exact List.mem_reverse.mpr hc
      · exact hc
    obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hc'
    have hki : k < (cs'.map (PQTree.realize flip pIdx)).length := by simpa using hk
    exact precedes_flatten_of_same hki (by simpa [hck] using hrec)

/-- Leaves of `T.realize flip pIdx` equal those of `T.leavesList`. -/
theorem mem_realize_iff {α : Type*} {T : PQTree α}
    (hcan : T = .empty ∨ T.IsCanonicalSubtree)
    {flip : PQTree α → Bool} {pIdx : PQTree α → List ℕ} (hv : ValidPIdx T pIdx) {x : α} :
    x ∈ T.realize flip pIdx ↔ x ∈ T.leavesList :=
  (PQTree.represents_realize hcan hv).perm_leavesList.mem_iff

/-- Relative order of two leaves split by a binary node in `T.realize flip pIdx`. -/
theorem precedes_realize_iff_binary {α : Type*} {T v : PQTree α}
    (hnd : T.leavesList.Nodup) (hcan : T.IsCanonicalSubtree)
    (hsub : v.IsSubtreeOf T) (hb : v.IsBinaryNode)
    {flip : PQTree α → Bool} {pIdx : PQTree α → List ℕ} (hv : ValidPIdx T pIdx)
    {i j : ℕ} (hi : i < v.children.length) (hj : j < v.children.length) (hij : i ≠ j)
    {x y : α} (hx : x ∈ (v.children[i]'hi).leavesList) (hy : y ∈ (v.children[j]'hj).leavesList) :
    Precedes (T.realize flip pIdx) x y ↔ xor (decide (i < j)) (flip v) = true := by
  have hvcan := hsub.isCanonicalSubtree hcan
  have hreal_nd : (T.realize flip pIdx).Nodup :=
    ((PQTree.represents_realize (Or.inr hcan) hv).perm_leavesList.nodup_iff).mpr hnd
  have haux : ∀ (cs : List (PQTree α)),
      (v = .qNode cs ∨ (v = .pNode cs ∧ cs.length = 2)) →
      ∀ (hi' : i < cs.length) (hj' : j < cs.length),
      x ∈ (cs[i]'hi').leavesList → y ∈ (cs[j]'hj').leavesList →
      (Precedes (T.realize flip pIdx) x y ↔ xor (decide (i < j)) (flip v) = true) := by
    intro cs hvc hi' hj' hx' hy'
    have hcs_can : ∀ c ∈ cs, c.IsCanonicalSubtree := by
      rcases hvc with rfl | ⟨rfl, _⟩
      · exact ((PQTree.isCanonicalSubtree_qNode cs).mp hvcan).2
      · exact ((PQTree.isCanonicalSubtree_pNode cs).mp hvcan).2
    have hchild_valid : ∀ c ∈ cs, ValidPIdx c pIdx := by
      intro c hc ds hds h3
      rcases hvc with rfl | ⟨rfl, _⟩
      · exact hv ds ((PQTree.IsSubtreeOf.qChild hc hds).trans hsub) h3
      · exact hv ds ((PQTree.IsSubtreeOf.pChild hc hds).trans hsub) h3
    have hv_eq : v.realize flip pIdx =
        ((if flip v then cs.reverse else cs).map (PQTree.realize flip pIdx)).flatten := by
      rcases hvc with rfl | ⟨rfl, h2⟩
      · rw [PQTree.realize_qNode, List.flatMap_def]
      · rw [PQTree.realize_pNode_two _ _ h2, List.flatMap_def]
    have hx_mem : x ∈ (cs[i]'hi').realize flip pIdx :=
      (mem_realize_iff (Or.inr (hcs_can _ (List.getElem_mem hi')))
        (hchild_valid _ (List.getElem_mem hi'))).mpr hx'
    have hy_mem : y ∈ (cs[j]'hj').realize flip pIdx :=
      (mem_realize_iff (Or.inr (hcs_can _ (List.getElem_mem hj')))
        (hchild_valid _ (List.getElem_mem hj'))).mpr hy'
    have hdir_pos : ∀ {a b : ℕ} (ha : a < cs.length) (hb' : b < cs.length)
        {u w : α} (hu : u ∈ (cs[a]'ha).realize flip pIdx)
        (hw : w ∈ (cs[b]'hb').realize flip pIdx),
        (flip v = false → a < b → Precedes (v.realize flip pIdx) u w) ∧
        (flip v = true → b < a → Precedes (v.realize flip pIdx) u w) := by
      intro a b ha hb' u w hu hw
      constructor
      · intro hf hab
        rw [hv_eq, hf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact precedes_flatten_of_lt (i := a) (j := b) (by simpa using ha) (by simpa using hb') hab
          (by simpa using hu) (by simpa using hw)
      · intro hf hba
        rw [hv_eq, hf]
        simp only [↓reduceIte]
        have ha' : cs.length - 1 - a < (cs.reverse.map (PQTree.realize flip pIdx)).length := by
          simp; omega
        have hb'' : cs.length - 1 - b < (cs.reverse.map (PQTree.realize flip pIdx)).length := by
          simp; omega
        have hu' : u ∈ (cs.reverse.map (PQTree.realize flip pIdx))[cs.length - 1 - a]'ha' := by
          simp only [List.getElem_map, List.getElem_reverse]
          have heq : cs.length - 1 - (cs.length - 1 - a) = a := by omega
          simpa [heq] using hu
        have hw' : w ∈ (cs.reverse.map (PQTree.realize flip pIdx))[cs.length - 1 - b]'hb'' := by
          simp only [List.getElem_map, List.getElem_reverse]
          have heq : cs.length - 1 - (cs.length - 1 - b) = b := by omega
          simpa [heq] using hw
        exact precedes_flatten_of_lt ha' hb'' (by omega) hu' hw'
    cases hf : flip v with
    | false =>
      by_cases hlt : i < j
      · simp only [hlt, decide_true, Bool.xor_false, iff_true]
        exact precedes_realize_of_subtree hcan hsub hv
          ((hdir_pos hi' hj' hx_mem hy_mem).1 hf hlt)
      · have hgt : j < i := by omega
        simp only [hlt, decide_false, Bool.xor_false, Bool.false_eq_true, iff_false]
        intro hxy
        exact hxy.not_symm hreal_nd (precedes_realize_of_subtree hcan hsub hv
          ((hdir_pos hj' hi' hy_mem hx_mem).1 hf hgt))
    | true =>
      by_cases hlt : i < j
      · simp only [hlt, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, iff_false]
        intro hxy
        exact hxy.not_symm hreal_nd (precedes_realize_of_subtree hcan hsub hv
          ((hdir_pos hj' hi' hy_mem hx_mem).2 hf hlt))
      · have hgt : j < i := by omega
        simp only [hlt, decide_false, Bool.xor_true, Bool.not_false, iff_true]
        exact precedes_realize_of_subtree hcan hsub hv
          ((hdir_pos hi' hj' hx_mem hy_mem).2 hf hgt)
  rw [PQTree.isBinaryNode_iff] at hb
  obtain ⟨cs, (⟨rfl, _⟩ | ⟨rfl, h2⟩)⟩ := hb
  · simp only [PQTree.children_qNode] at hi hj hx hy
    exact haux cs (Or.inl rfl) hi hj hx hy
  · simp only [PQTree.children_pNode] at hi hj hx hy
    exact haux cs (Or.inr ⟨rfl, h2⟩) hi hj hx hy

/-- Relative order of two leaves split by a degree-`≥ 3` P-node in `T.realize flip pIdx`. -/
theorem precedes_realize_iff_pNode3 {α : Type*} {T : PQTree α} {cs : List (PQTree α)}
    (hnd : T.leavesList.Nodup) (hcan : T.IsCanonicalSubtree)
    (hsub : (PQTree.pNode cs).IsSubtreeOf T) (h3 : 3 ≤ cs.length)
    {flip : PQTree α → Bool} {pIdx : PQTree α → List ℕ} (hv : ValidPIdx T pIdx)
    {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length) (hij : i ≠ j)
    {x y : α} (hx : x ∈ (cs[i]'hi).leavesList) (hy : y ∈ (cs[j]'hj).leavesList) :
    Precedes (T.realize flip pIdx) x y ↔ Precedes (pIdx (.pNode cs)) i j := by
  have hvcan := hsub.isCanonicalSubtree hcan
  rw [PQTree.isCanonicalSubtree_pNode] at hvcan
  have hreal_nd : (T.realize flip pIdx).Nodup :=
    ((PQTree.represents_realize (Or.inr hcan) hv).perm_leavesList.nodup_iff).mpr hnd
  have hperm := hv cs hsub h3
  have hi_mem : i ∈ pIdx (.pNode cs) := hperm.symm.subset (List.mem_range.mpr hi)
  have hj_mem : j ∈ pIdx (.pNode cs) := hperm.symm.subset (List.mem_range.mpr hj)
  have hdir : ∀ {a b : ℕ} (ha : a < cs.length) (hb : b < cs.length)
      {u w : α} (hu : u ∈ (cs[a]'ha).leavesList) (hw : w ∈ (cs[b]'hb).leavesList),
      Precedes (pIdx (.pNode cs)) a b → Precedes (T.realize flip pIdx) u w := by
    intro a b ha hb u w hu hw hab
    have hchild_valid : ∀ c ∈ cs, ValidPIdx c pIdx := fun c hc ds hds h3' ↦
      hv ds ((PQTree.IsSubtreeOf.pChild hc hds).trans hsub) h3'
    have hu_r : u ∈ (cs[a]'ha).realize flip pIdx :=
      (mem_realize_iff (Or.inr (hvcan.2 _ (List.getElem_mem ha)))
        (hchild_valid _ (List.getElem_mem ha))).mpr hu
    have hw_r : w ∈ (cs[b]'hb).realize flip pIdx :=
      (mem_realize_iff (Or.inr (hvcan.2 _ (List.getElem_mem hb)))
        (hchild_valid _ (List.getElem_mem hb))).mpr hw
    rw [precedes_iff] at hab
    obtain ⟨l₁, l₂, l₃, heq⟩ := hab
    have hreal : (PQTree.pNode cs).realize flip pIdx =
        (l₁.flatMap fun k ↦ if hk : k < cs.length then (cs[k]'hk).realize flip pIdx else []) ++
        (cs[a]'ha).realize flip pIdx ++
        (l₂.flatMap fun k ↦ if hk : k < cs.length then (cs[k]'hk).realize flip pIdx else []) ++
        (cs[b]'hb).realize flip pIdx ++
        (l₃.flatMap fun k ↦ if hk : k < cs.length then (cs[k]'hk).realize flip pIdx else []) := by
      rw [PQTree.realize_pNode_three _ _ h3, heq]
      simp [List.flatMap_append, ha, hb, List.append_assoc]
    have hvp : Precedes ((PQTree.pNode cs).realize flip pIdx) u w := by
      rw [hreal]
      have h1 : Precedes ((cs[a]'ha).realize flip pIdx ++
          (l₂.flatMap fun k ↦ if hk : k < cs.length then (cs[k]'hk).realize flip pIdx else []) ++
          (cs[b]'hb).realize flip pIdx) u w :=
        precedes_append_of_mem (List.mem_append_left _ hu_r) hw_r
      have h2 := h1.append_left (a := l₁.flatMap fun k ↦
        if hk : k < cs.length then (cs[k]'hk).realize flip pIdx else [])
      have h3' := h2.append_right (b := l₃.flatMap fun k ↦
        if hk : k < cs.length then (cs[k]'hk).realize flip pIdx else [])
      simpa only [List.append_assoc] using h3'
    exact precedes_realize_of_subtree hcan hsub hv hvp
  constructor
  · intro hxy
    rcases precedes_or_precedes_of_ne hi_mem hj_mem hij with hab | hba
    · exact hab
    · exact absurd (hdir hj hi hy hx hba) (fun hyx ↦ hxy.not_symm hreal_nd hyx)
  · exact hdir hi hj hx hy

/-! ### Subtree Extension and Consecutive Set Theorem -/

/-- Any ordering of a subtree `μ` of a canonical subtree `T` extends as a contiguous sublist of
some ordering represented by `T`. -/
theorem exists_represents_with_subtree {α : Type*} {T μ : PQTree α}
    (hcan : T.IsCanonicalSubtree) (hsub : μ.IsSubtreeOf T)
    {lμ : List α} (hrep : μ.Represents lμ) :
    ∃ pre suf, T.Represents (pre ++ lμ ++ suf) := by
  induction hsub with
  | refl => exact ⟨[], [], by simpa using hrep⟩
  | @pChild cs c hc hsub' ih =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    obtain ⟨pre, suf, hc_rep⟩ := ih (hcan.2 c hc)
    obtain ⟨cs₁, cs₂, rfl⟩ := List.append_of_mem hc
    have hr₁ : List.Forall₂ PQTree.Represents cs₁ (cs₁.map PQTree.leavesList) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun d hd ↦
        PQTree.represents_leavesList
          (Or.inr (hcan.2 d (List.mem_append_left _ hd)).isNonNullSubtree)
    have hr₂ : List.Forall₂ PQTree.Represents cs₂ (cs₂.map PQTree.leavesList) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun d hd ↦
        PQTree.represents_leavesList
          (Or.inr (hcan.2 d (List.mem_append_right _ (List.mem_cons_of_mem _ hd))).isNonNullSubtree)
    have htot := forall₂_append_of hr₁ (.cons hc_rep hr₂)
    refine ⟨(cs₁.map PQTree.leavesList).flatten ++ pre,
      suf ++ (cs₂.map PQTree.leavesList).flatten, ?_⟩
    have hflat : ((cs₁.map PQTree.leavesList) ++ (pre ++ lμ ++ suf) ::
        (cs₂.map PQTree.leavesList)).flatten =
        ((cs₁.map PQTree.leavesList).flatten ++ pre) ++ lμ ++
          (suf ++ (cs₂.map PQTree.leavesList).flatten) := by
      simp [List.append_assoc]
    rw [← hflat]
    exact .pNode (List.Perm.refl _) htot
  | @qChild cs c hc hsub' ih =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    obtain ⟨pre, suf, hc_rep⟩ := ih (hcan.2 c hc)
    obtain ⟨cs₁, cs₂, rfl⟩ := List.append_of_mem hc
    have hr₁ : List.Forall₂ PQTree.Represents cs₁ (cs₁.map PQTree.leavesList) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun d hd ↦
        PQTree.represents_leavesList
          (Or.inr (hcan.2 d (List.mem_append_left _ hd)).isNonNullSubtree)
    have hr₂ : List.Forall₂ PQTree.Represents cs₂ (cs₂.map PQTree.leavesList) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun d hd ↦
        PQTree.represents_leavesList
          (Or.inr (hcan.2 d (List.mem_append_right _ (List.mem_cons_of_mem _ hd))).isNonNullSubtree)
    have htot := forall₂_append_of hr₁ (.cons hc_rep hr₂)
    refine ⟨(cs₁.map PQTree.leavesList).flatten ++ pre,
      suf ++ (cs₂.map PQTree.leavesList).flatten, ?_⟩
    have hflat : ((cs₁.map PQTree.leavesList) ++ (pre ++ lμ ++ suf) ::
        (cs₂.map PQTree.leavesList)).flatten =
        ((cs₁.map PQTree.leavesList).flatten ++ pre) ++ lμ ++
          (suf ++ (cs₂.map PQTree.leavesList).flatten) := by
      simp [List.append_assoc]
    rw [← hflat]
    exact .qNode (Or.inl rfl) htot

/-- Helper: `cs[i] :: cs.eraseIdx i` is a permutation of `cs`. -/
theorem perm_cons_eraseIdx_self {α : Type*} {cs : List α} {i : ℕ} (hi : i < cs.length) :
    (cs[i]'hi :: cs.eraseIdx i).Perm cs := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => exact List.Perm.refl _
    | succ i' =>
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      exact (List.Perm.swap a _ _).trans ((ih (Nat.lt_of_succ_lt_succ hi)).cons a)

/-- Helper: place two distinct indexed elements at the front of a list. -/
theorem perm_prefix_two {α : Type*} {cs : List α} {i j : ℕ}
    (hi : i < cs.length) (hj : j < cs.length) (hij : i ≠ j) :
    ∃ rest, (cs[i]'hi :: cs[j]'hj :: rest).Perm cs := by
  have hpi : (cs[i]'hi :: cs.eraseIdx i).Perm cs := perm_cons_eraseIdx_self hi
  have hmem_j : cs[j]'hj ∈ cs.eraseIdx i := by
    by_cases hlt : j < i
    · have hj' : j < (cs.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
      have : (cs.eraseIdx i)[j]'hj' = cs[j]'hj := List.getElem_eraseIdx_of_lt hj' hlt
      rw [← this]; exact List.getElem_mem hj'
    · have hj' : j - 1 < (cs.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
      have : (cs.eraseIdx i)[j - 1]'hj' = cs[j]'hj := by
        rw [List.getElem_eraseIdx_of_ge hj' (by omega)]; congr 1; omega
      rw [← this]; exact List.getElem_mem hj'
  obtain ⟨b₁, b₂, hbeq⟩ := List.append_of_mem hmem_j
  refine ⟨b₁ ++ b₂, ?_⟩
  have h2 : (cs[j]'hj :: (b₁ ++ b₂)).Perm (cs.eraseIdx i) := by
    rw [hbeq]; exact List.perm_middle.symm
  exact (h2.cons _).trans hpi

/-- Helper: place three distinct indexed elements at the front of a list. -/
theorem perm_prefix_three {α : Type*} {cs : List α} {i j k : ℕ}
    (hi : i < cs.length) (hj : j < cs.length) (hk : k < cs.length)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ rest, (cs[i]'hi :: cs[j]'hj :: cs[k]'hk :: rest).Perm cs := by
  have hpi : (cs[i]'hi :: cs.eraseIdx i).Perm cs := perm_cons_eraseIdx_self hi
  let cs1 := cs.eraseIdx i
  let j1 : ℕ := if j < i then j else j - 1
  have hj1 : j1 < cs1.length := by
    dsimp only [cs1, j1]; rw [List.length_eraseIdx_of_lt hi]; split_ifs <;> omega
  have hget_j1 : cs1[j1]'hj1 = cs[j]'hj := by
    dsimp only [cs1, j1]
    split_ifs with hlt
    · exact List.getElem_eraseIdx_of_lt _ hlt
    · rw [List.getElem_eraseIdx_of_ge _ (by omega)]; congr 1; omega
  let k1 : ℕ := if k < i then k else k - 1
  have hk1 : k1 < cs1.length := by
    dsimp only [cs1, k1]; rw [List.length_eraseIdx_of_lt hi]; split_ifs <;> omega
  have hget_k1 : cs1[k1]'hk1 = cs[k]'hk := by
    dsimp only [cs1, k1]
    split_ifs with hlt
    · exact List.getElem_eraseIdx_of_lt _ hlt
    · rw [List.getElem_eraseIdx_of_ge _ (by omega)]; congr 1; omega
  have hjk1 : j1 ≠ k1 := by dsimp only [j1, k1]; split_ifs <;> omega
  obtain ⟨rest, hperm2⟩ := perm_prefix_two hj1 hk1 hjk1
  rw [hget_j1, hget_k1] at hperm2
  exact ⟨rest, (hperm2.cons _).trans hpi⟩

/-- **Consecutive Set Theorem for P-nodes (`consecIn_pNode_full`)**: If a predicate `p` appears
consecutively in every ordering represented by a canonical tree `T`, and `p` hits at least two
distinct children of a P-node subtree `v = .pNode cs` (of any degree `≥ 2`), then `p` holds on
every leaf of `v`. -/
theorem consecIn_pNode_full {α : Type*} {T : PQTree α} {cs : List (PQTree α)}
    (hnd : T.leavesList.Nodup) (hcan : T.IsCanonicalSubtree)
    (hsub : (PQTree.pNode cs).IsSubtreeOf T)
    {p : α → Bool} (hconsec : ∀ L, T.Represents L → ConsecIn p L)
    {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length) (hij : i ≠ j)
    {x y : α} (hx : x ∈ (cs[i]'hi).leavesList) (hy : y ∈ (cs[j]'hj).leavesList)
    (hpx : p x = true) (hpy : p y = true) :
    ∀ z ∈ (PQTree.pNode cs).leavesList, p z = true := by
  have hv_consec : ∀ l, (PQTree.pNode cs).Represents l → ConsecIn p l := fun l hl ↦ by
    obtain ⟨pre, suf, hT⟩ := exists_represents_with_subtree hcan hsub hl
    exact consecIn_sublist_mid (hconsec _ hT)
  have hv_nd : (PQTree.pNode cs).leavesList.Nodup := hsub.nodup hnd
  have hv_can : (PQTree.pNode cs).IsCanonicalSubtree := hsub.isCanonicalSubtree hcan
  rw [PQTree.isCanonicalSubtree_pNode] at hv_can
  have hrep_child : ∀ {c : PQTree α}, c ∈ cs → c.Represents c.leavesList := fun hc ↦
    PQTree.represents_leavesList (Or.inr (hv_can.2 _ hc).isNonNullSubtree)
  intro z hz
  by_contra hne_true
  have hpz : p z = false := Bool.eq_false_iff.mpr hne_true
  rw [PQTree.leavesList_pNode, List.mem_flatMap] at hz
  obtain ⟨cz, hcz, hzm⟩ := hz
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcz
  by_cases hki : k = i
  · subst hki
    have hci_rep := hrep_child (List.getElem_mem hk)
    have hxz_ne : x ≠ z := fun h ↦ by subst h; rw [hpx] at hpz; cases hpz
    obtain ⟨lk, hlk_rep, hlk_prec⟩ :
        ∃ lk, (cs[k]'hk).Represents lk ∧ Precedes lk x z := by
      rcases precedes_or_precedes_of_ne hx hzm hxz_ne with hxz | hzx
      · exact ⟨_, hci_rep, hxz⟩
      · exact ⟨_, hci_rep.reverse, precedes_reverse_iff.mpr hzx⟩
    obtain ⟨rest, hperm⟩ := perm_prefix_two hk hj hij
    have hrest_rep : List.Forall₂ PQTree.Represents rest (rest.map PQTree.leavesList) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun d hd ↦
        hrep_child (hperm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)))
    have hLrep : (PQTree.pNode cs).Represents
        (lk ++ (cs[j]'hj).leavesList ++ (rest.map PQTree.leavesList).flatten) := by
      have htot := PQTree.Represents.pNode hperm
        (.cons hlk_rep (.cons (hrep_child (List.getElem_mem hj)) hrest_rep))
      simpa [List.append_assoc] using htot
    have hLnd := hLrep.perm_leavesList.nodup_iff.mpr hv_nd
    exact consecIn_not_sandwiched hLnd (hv_consec _ hLrep) hpx hpz hpy
      hlk_prec.append_right.append_right
      ((precedes_append_of_mem hlk_prec.mem_right hy).append_right)
  · by_cases hkj : k = j
    · subst hkj
      have hcj_rep := hrep_child (List.getElem_mem hk)
      have hzy_ne : z ≠ y := fun h ↦ by subst h; rw [hpy] at hpz; cases hpz
      obtain ⟨lk, hlk_rep, hlk_prec⟩ :
          ∃ lk, (cs[k]'hk).Represents lk ∧ Precedes lk z y := by
        rcases precedes_or_precedes_of_ne hzm hy hzy_ne with hzy | hyz
        · exact ⟨_, hcj_rep, hzy⟩
        · exact ⟨_, hcj_rep.reverse, precedes_reverse_iff.mpr hyz⟩
      obtain ⟨rest, hperm⟩ := perm_prefix_two hi hk hij
      have hrest_rep : List.Forall₂ PQTree.Represents rest (rest.map PQTree.leavesList) := by
        rw [List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun d hd ↦
          hrep_child (hperm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)))
      have hLrep : (PQTree.pNode cs).Represents
          ((cs[i]'hi).leavesList ++ lk ++ (rest.map PQTree.leavesList).flatten) := by
        have htot := PQTree.Represents.pNode hperm
          (.cons (hrep_child (List.getElem_mem hi)) (.cons hlk_rep hrest_rep))
        simpa [List.append_assoc] using htot
      have hLnd := hLrep.perm_leavesList.nodup_iff.mpr hv_nd
      exact consecIn_not_sandwiched hLnd (hv_consec _ hLrep) hpx hpz hpy
        ((precedes_append_of_mem hx hlk_prec.mem_left).append_right)
        hlk_prec.append_left.append_right
    · obtain ⟨rest, hperm⟩ := perm_prefix_three hi hk hj (Ne.symm hki) hij hkj
      have hrest_rep : List.Forall₂ PQTree.Represents rest (rest.map PQTree.leavesList) := by
        rw [List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun d hd ↦
          hrep_child (hperm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hd))))
      have hLrep : (PQTree.pNode cs).Represents
          ((cs[i]'hi).leavesList ++ (cs[k]'hk).leavesList ++ (cs[j]'hj).leavesList ++
            (rest.map PQTree.leavesList).flatten) := by
        have htot := PQTree.Represents.pNode hperm
          (.cons (hrep_child (List.getElem_mem hi))
            (.cons (hrep_child (List.getElem_mem hk))
              (.cons (hrep_child (List.getElem_mem hj)) hrest_rep)))
        simpa [List.append_assoc] using htot
      have hLnd := hLrep.perm_leavesList.nodup_iff.mpr hv_nd
      exact consecIn_not_sandwiched hLnd (hv_consec _ hLrep) hpx hpz hpy
        ((precedes_append_of_mem hx hzm).append_right.append_right)
        ((precedes_append_of_mem (List.mem_append_right _ hzm) hy).append_right)

end Papers.arxiv_2502_16621
