module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Erdős-Gallai Theorems for Paths and Cycles", arXiv:2504.01501,
   https://arxiv.org/abs/2504.01501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Vertex-Based Localization of Erdos-Gallai Theorems for Paths and Cycles
Authors: Rajat Adak, L. Sunil Chandran
Source: arXiv:2504.01501, https://arxiv.org/abs/2504.01501
Copyright: Copyright (c) 2025 Rajat Adak, L. Sunil Chandran (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
         https://creativecommons.org/licenses/by/4.0/
         Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided "as is" without warranties or conditions of any kind
                     (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from arXiv:2504.01501.
Non-endorsement: The original authors and licensors do not endorse this adapted work.
-/

public import Papers.arxiv_2504_01501.CycleExtremal

/-!
# Cyclic Walk Lists, Branch/Front Exclusion, and Longest Cycles in `G \ L*` (Section 2.2.4)

This module formalizes the cyclic-walk helper API and the structural exclusion lemmas of
Section 2.2.4 of Adak and Chandran (`arXiv:2504.01501`):

- `IsCyclicWalkList`: simple cycles represented as duplicate-free cyclic vertex lists supporting
  rotation (`isCyclicWalkList_rotate`) and reversal (`isCyclicWalkList_reverse`);
- `no_two_branch_on_extNeighbors_erase_pivot` (Lemma 2.28, `cl:branch`): no vertex in `S \ {w}` has
  a `2`-branch outside `P_v`;
- `no_adj_front_before_pred_pivot_of_extNeighbors_erase_pivot` (Lemma 2.29, `cl:nbr`): no vertex in
  `S \ {w}` is adjacent to a vertex on `P_v(u, Pred_w(2))`;
- `exists_max_cyclicWalkList_in_complement`: existence of a maximum-length simple cycle `C` in
  `G₁ = G \ L*(G, P, u)` passing through at least one vertex of `S \ {w}`, with `|C| ≥ c(v)`.
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section CyclicWalkLists

variable {V : Type*}

private lemma walk_isChain_support {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), w.support.IsChain G.Adj
  | _, _, .nil => List.isChain_singleton _
  | _, _, .cons hadj r => by
    rw [Walk.support_cons]
    cases r with
    | nil => exact List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩
    | cons hadj2 s =>
      rw [Walk.support_cons]
      exact List.isChain_cons_cons.mpr ⟨hadj, walk_isChain_support (Walk.cons hadj2 s)⟩

/-- A list-backed simple cycle in `G`: a duplicate-free vertex list `C` of length at least `3`
whose consecutive entries are adjacent in `G`, with `C.getLast` adjacent to `C.head`. -/
def IsCyclicWalkList (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
    ∀ (hne : C ≠ []), G.Adj (C.getLast hne) (C.head hne)

/-- Any `IsCyclicWalkList G C` is an `IsGraphPath G C`. -/
theorem IsCyclicWalkList.isGraphPath {G : SimpleGraph V} {C : List V}
    (hC : IsCyclicWalkList G C) : IsGraphPath G C :=
  have h3 := hC.1
  ⟨List.ne_nil_of_length_pos (by omega), hC.2.1, hC.2.2.1⟩

/-- Any vertex on `IsCyclicWalkList G C` has `C.length ≤ vertexCycleWeight G x`. -/
theorem IsCyclicWalkList.le_vertexCycleWeight [Fintype V] {G : SimpleGraph V} {C : List V}
    (hC : IsCyclicWalkList G C) {x : V} (hx : x ∈ C) :
    C.length ≤ vertexCycleWeight G x :=
  have h3 := hC.1
  hC.isGraphPath.length_le_vertexCycleWeight_of_adj hC.1
    (hC.2.2.2 (List.ne_nil_of_length_pos (by omega))) hx

/-- Rotating a cyclic walk list `C` at any index `k < C.length` yields a cyclic walk list
`C.drop k ++ C.take k` of the same length. -/
theorem isCyclicWalkList_rotate {G : SimpleGraph V} {C : List V}
    (hC : IsCyclicWalkList G C) {k : ℕ} (hk : k < C.length) :
    IsCyclicWalkList G (C.drop k ++ C.take k) := by
  have h3 := hC.1
  have hne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlen : (C.drop k ++ C.take k).length = C.length := by
    simp only [List.length_append, List.length_drop, List.length_take]
    omega
  have hnd : (C.drop k ++ C.take k).Nodup := by
    rw [List.nodup_append_comm]
    simpa only [List.take_append_drop] using hC.2.1
  by_cases hk0 : k = 0
  · subst hk0; simpa using hC
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hdrop_ne : C.drop k ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have htake_ne : C.take k ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have hchain_drop : (C.drop k).IsChain G.Adj := hC.2.2.1.drop k
    have hchain_take : (C.take k).IsChain G.Adj := hC.2.2.1.take k
    have hjoin : G.Adj ((C.drop k).getLast hdrop_ne) ((C.take k).head htake_ne) := by
      rw [List.getLast_drop, List.head_take]
      exact hC.2.2.2 hne
    have hchain : (C.drop k ++ C.take k).IsChain G.Adj :=
      List.isChain_append.mpr ⟨hchain_drop, hchain_take, fun _ hx _ hy ↦ by
        rw [Option.mem_def, List.getLast?_eq_some_getLast hdrop_ne, Option.some.injEq] at hx
        rw [Option.mem_def, List.head?_eq_some_head htake_ne, Option.some.injEq] at hy
        exact hx ▸ hy ▸ hjoin⟩
    refine ⟨by omega, hnd, hchain, fun hne' ↦ ?_⟩
    rw [List.getLast_append_of_ne_nil _ htake_ne, List.head_append_of_ne_nil hdrop_ne,
      List.getLast_eq_getElem, List.head_eq_getElem]
    simp only [List.length_take, Nat.min_eq_left (by omega : k ≤ C.length),
      List.getElem_take, List.getElem_drop, Nat.add_zero]
    have hadj_step := List.isChain_iff_getElem.mp hC.2.2.1 (k - 1) (by omega)
    convert hadj_step using 2
    omega

/-- Reversing a cyclic walk list `C` yields a cyclic walk list `C.reverse`. -/
theorem isCyclicWalkList_reverse {G : SimpleGraph V} {C : List V}
    (hC : IsCyclicWalkList G C) : IsCyclicWalkList G C.reverse := by
  have h3 := hC.1
  have hne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hchain : C.reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]
    exact hC.2.2.1.imp fun _ _ h ↦ h.symm
  refine ⟨by simp; omega, List.nodup_reverse.mpr hC.2.1, hchain, fun _ ↦ ?_⟩
  rw [List.getLast_reverse, List.head_reverse]
  exact (hC.2.2.2 hne).symm

/-- Extracting `c.support.tail.map Subtype.val` from a cycle `c` in `G.induce U` yields an
`IsCyclicWalkList G` of length `c.length` whose vertices all lie in `U`. -/
theorem isCyclicWalkList_of_isCycle_induce {G : SimpleGraph V} {U : Set V} {a : U}
    {c : (G.induce U).Walk a a} (hc : c.IsCycle) :
    IsCyclicWalkList G (c.support.tail.map Subtype.val) ∧
      (c.support.tail.map Subtype.val).length = c.length ∧
      ∀ x ∈ c.support.tail.map Subtype.val, x ∈ U := by
  have hlen : (c.support.tail.map Subtype.val).length = c.length := by
    rw [List.length_map, List.length_tail, Walk.length_support]
    omega
  have hnd : (c.support.tail.map Subtype.val).Nodup :=
    hc.support_nodup.map Subtype.val_injective
  have hU : ∀ x ∈ c.support.tail.map Subtype.val, x ∈ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.2
  have h3 : 3 ≤ (c.support.tail.map Subtype.val).length := by
    rw [hlen]; exact hc.three_le_length
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ b _ hadj w =>
    simp only [Walk.support_cons, List.tail_cons] at hlen hnd hU h3 ⊢
    have hchain : (w.support.map Subtype.val).IsChain G.Adj := by
      rw [List.isChain_map]
      exact walk_isChain_support w
    refine ⟨⟨h3, hnd, hchain, fun _ ↦ ?_⟩, hlen, hU⟩
    rw [List.getLast_map, List.head_map, Walk.getLast_support, Walk.head_support]
    exact hadj

/-- Every `IsCyclicWalkList G C` contained in `U` induces a `Walk.IsCycle` in `G.induce U` of
length `C.length` passing through all vertices of `C`. -/
theorem exists_isCycle_induce_of_isCyclicWalkList {G : SimpleGraph V} {U : Set V} {C : List V}
    (hC : IsCyclicWalkList G C) (hU : ∀ x ∈ C, x ∈ U) :
    ∃ (a : U) (c : (G.induce U).Walk a a),
      c.IsCycle ∧ c.length = C.length ∧ ∀ x ∈ C, ∀ (hx : x ∈ U), (⟨x, hx⟩ : U) ∈ c.support := by
  have h3 := hC.1
  let CU : List U := C.attach.map fun ⟨x, hx⟩ ↦ ⟨x, hU x hx⟩
  have hCU_len : CU.length = C.length := by simp [CU]
  have hCU_ne : CU ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hCU_nd : CU.Nodup := by
    refine List.Nodup.map (fun a b h ↦ Subtype.ext (Subtype.mk.inj h)) ?_
    exact List.nodup_attach.mpr hC.2.1
  have hCU_chain : CU.IsChain (G.induce U).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [CU, List.getElem_map, List.getElem_attach, comap_adj,
      Function.Embedding.coe_subtype]
    exact List.isChain_iff_getElem.mp hC.2.2.1 i (by omega)
  have hCU_close : (G.induce U).Adj (CU.getLast hCU_ne) (CU.head hCU_ne) := by
    simp only [CU, comap_adj, Function.Embedding.coe_subtype,
      List.getLast_eq_getElem, List.head_eq_getElem, List.getElem_map, List.getElem_attach,
      List.length_map, List.length_attach]
    have h1 : C.getLast (List.ne_nil_of_length_pos (by omega)) =
        C[C.length - 1]'(by omega) := List.getLast_eq_getElem _
    have h2 : C.head (List.ne_nil_of_length_pos (by omega)) =
        C[0]'(by omega) := List.head_eq_getElem _
    rw [← h1, ← h2]
    exact hC.2.2.2 _
  let w := walkOfChain (G.induce U) CU hCU_ne hCU_chain
  let c : (G.induce U).Walk (CU.getLast hCU_ne) (CU.getLast hCU_ne) := Walk.cons hCU_close w
  have hc : c.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by
      simpa [c] using (Walk.IsPath.mk' (by rw [support_walkOfChain]; exact hCU_nd)),
      by simp [c, w, length_walkOfChain, hCU_len]; omega⟩
  refine ⟨CU.getLast hCU_ne, c, hc, ?_, fun x hxC hxU ↦ ?_⟩
  · simp [c, w, length_walkOfChain, hCU_len]; omega
  · simp only [c, w, Walk.support_cons, support_walkOfChain, List.mem_cons]
    right
    simp only [CU, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨x, hxC, rfl⟩

end CyclicWalkLists

section AlternatingExclusions

variable {V : Type*}

/-- Helper locating any `t ∈ S \ {w}` at an even offset `2 ≤ d < c` from `pivotIndex G P v`
on `P`. -/
theorem exists_even_offset_of_mem_extNeighbors_erase_pivot [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {t : V} (htS : t ∈ extNeighbors G P (P.getLast hP.1.1))
    (ht_ne_piv : t ≠ pivotVertex G P (P.getLast hP.1.1) P) :
    ∃ (d : ℕ) (hd : pivotIndex G P (P.getLast hP.1.1) + d < P.length),
      2 ≤ d ∧ d < vertexCycleWeight G (P.getLast hP.1.1) ∧ Even d ∧
        P[pivotIndex G P (P.getLast hP.1.1) + d]'hd = t := by
  set v := P.getLast hP.1.1
  have hvL : v ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hv_ext : v ∈ extTerminalSet G P := Finset.mem_union_left _ hvL
  have hP_term : isTerminalPath G P v P :=
    Or.inl ⟨hvL, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv_ext
  have halt := alternating_structure_of_mem_terminalSet heq hP hP2 hvL
    Relation.ReflTransGen.refl (List.getLast?_eq_some_getLast hP.1.1) hS_gt
  have hadj_vt : G.Adj v t := by
    have := htS
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
      mem_neighborFinset] at this
    exact this.1
  have ht_bs := mem_backStarList_of_adj hP hP2 hv_ext hP_term hadj_vt
  rw [backStarList_def, List.mem_iff_getElem] at ht_bs
  obtain ⟨d, hd_lt, hd_eq⟩ := ht_bs
  simp only [List.length_drop, pivotIndex_def] at hd_lt
  rw [List.getElem_drop] at hd_eq
  have hd_lt_c : d < vertexCycleWeight G v := by omega
  have hd_even : Even d := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have htL := halt.2.2.2.1 d hd_lt_c hodd
    rw [hd_eq] at htL
    have := htS
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff] at this
    exact this.2 (Finset.mem_union_left _ htL)
  have hd_ne0 : d ≠ 0 := by
    intro h0
    subst h0
    apply ht_ne_piv
    rw [← hd_eq]
    simp only [pivotVertex_def, Nat.add_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [pivotIndex_def]; omega : pivotIndex G P v < P.length),
      Option.getD_some]
  refine ⟨d, by simp only [pivotIndex_def]; omega, ?_, hd_lt_c, hd_even, hd_eq⟩
  obtain ⟨m, hm⟩ := hd_even
  omega

private lemma alternating_pred2_adj_getLast [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {t : V} (htS : t ∈ extNeighbors G P (P.getLast hP.1.1))
    (ht_ne_piv : t ≠ pivotVertex G P (P.getLast hP.1.1) P) :
    ∃ (d : ℕ) (hd_lt_P : pivotIndex G P (P.getLast hP.1.1) + d < P.length),
      2 ≤ d ∧ d < vertexCycleWeight G (P.getLast hP.1.1) ∧ Even d ∧
      pivotIndex G P (P.getLast hP.1.1) + vertexCycleWeight G (P.getLast hP.1.1) = P.length ∧
      P[pivotIndex G P (P.getLast hP.1.1) + d]'hd_lt_P = t ∧
      G.Adj (P[pivotIndex G P (P.getLast hP.1.1) + d - 2]'(by omega)) (P.getLast hP.1.1) := by
  set v := P.getLast hP.1.1
  have hvL : v ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hv_ext : v ∈ extTerminalSet G P := Finset.mem_union_left _ hvL
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv_ext
  have halt := alternating_structure_of_mem_terminalSet heq hP hP2 hvL
    Relation.ReflTransGen.refl (List.getLast?_eq_some_getLast hP.1.1) hS_gt
  obtain ⟨d, hd_lt_P, hd2, hd_lt_c, hd_even, hd_eq⟩ :=
    exists_even_offset_of_mem_extNeighbors_erase_pivot heq hP hP2 hS_gt htS ht_ne_piv
  set p := pivotIndex G P v
  set c := vertexCycleWeight G v
  have hpc : p + c = P.length := by simp only [p, c, pivotIndex_def]; omega
  have hpred2_S : P[p + d - 2]'(by omega) ∈ extNeighbors G P v := by
    have h1 := halt.2.2.1 (d - 2) (by omega)
      (by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 1, by omega⟩)
    convert h1 using 2; omega
  have hadj_v_pred2 : G.Adj (P[p + d - 2]'(by omega)) v := by
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
      mem_neighborFinset] at hpred2_S
    exact hpred2_S.1.symm
  exact ⟨d, hd_lt_P, hd2, hd_lt_c, hd_even, hpc, hd_eq, hadj_v_pred2⟩

/-- Under alternating structure (`|S| > 1`), no vertex `t ∈ S \ {w}` can have a `2`-branch
`t, t₁, t₂` with `t₁, t₂ ∉ V(P)` and `t₁ ≠ t₂`. -/
theorem no_two_branch_on_extNeighbors_erase_pivot [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {t t₁ t₂ : V} (htS : t ∈ extNeighbors G P (P.getLast hP.1.1))
    (ht_ne_piv : t ≠ pivotVertex G P (P.getLast hP.1.1) P)
    (ht₁_not_P : t₁ ∉ P) (ht₂_not_P : t₂ ∉ P) (ht₁_ne_t₂ : t₁ ≠ t₂)
    (hadj₁ : G.Adj t t₁) (hadj₂ : G.Adj t₁ t₂) : False := by
  obtain ⟨d, hd_lt_P, hd2, hd_lt_c, _, hpc, hd_eq, hadj_v_pred2⟩ :=
    alternating_pred2_adj_getLast heq hP hP2 hS_gt htS ht_ne_piv
  set v := P.getLast hP.1.1
  set p := pivotIndex G P v
  set c := vertexCycleWeight G v
  let pref := P.take (p + d - 1)
  let suff := (P.drop (p + d)).reverse
  let P' := pref ++ suff ++ [t₁, t₂]
  have hpref_ne : pref ≠ [] := List.ne_nil_of_length_pos (by simp [pref]; omega)
  have hsuff_ne : suff ≠ [] := List.ne_nil_of_length_pos (by simp [suff]; omega)
  have hpref_last : pref.getLast hpref_ne = P[p + d - 2]'(by omega) := by
    simp only [pref, List.getLast_eq_getElem, List.length_take,
      Nat.min_eq_left (by omega : p + d - 1 ≤ P.length), List.getElem_take]
    congr 1
  have hsuff_head : suff.head hsuff_ne = v := by
    simp only [suff, List.head_reverse, List.getLast_drop, v]
  have hsuff_last : suff.getLast hsuff_ne = t := by
    simp only [suff, List.getLast_reverse, List.head_drop]
    exact hd_eq
  have hchain_ps : (pref ++ suff).IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨hP.1.2.2.take _, ?_, fun _ hx _ hy ↦ ?_⟩
    · rw [List.isChain_reverse]
      exact (hP.1.2.2.drop _).imp fun _ _ h ↦ h.symm
    · rw [Option.mem_def, List.getLast?_eq_some_getLast hpref_ne, Option.some.injEq] at hx
      rw [Option.mem_def, List.head?_eq_some_head hsuff_ne, Option.some.injEq] at hy
      exact hx ▸ hy ▸ hpref_last ▸ hsuff_head ▸ hadj_v_pred2
  have hps_ne : pref ++ suff ≠ [] := List.append_ne_nil_of_left_ne_nil hpref_ne _
  have hchain_P' : P'.IsChain G.Adj := by
    refine List.isChain_append.mpr
      ⟨hchain_ps, List.isChain_cons_cons.mpr ⟨hadj₂, List.isChain_singleton _⟩,
      fun _ hx _ hy ↦ ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast hps_ne, Option.some.injEq] at hx
    rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
    rw [← hx, ← hy, List.getLast_append_of_ne_nil _ hsuff_ne, hsuff_last]
    exact hadj₁
  have hnd_ps : (pref ++ suff).Nodup := by
    refine List.nodup_append.mpr ⟨hP.1.2.1.sublist (List.take_sublist _ P),
      List.nodup_reverse.mpr (hP.1.2.1.sublist (List.drop_sublist _ P)), fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    rw [List.mem_reverse] at hy
    obtain ⟨ix, hix_lt, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.getElem_of_mem hy
    simp only [pref, List.length_take, Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hix_lt
    simp only [List.length_drop] at hiy_lt
    simp only [pref, List.getElem_take, List.getElem_drop] at hiy_eq
    have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
      (a₁ := ⟨ix, by omega⟩) (a₂ := ⟨p + d + iy, by omega⟩) (by simpa using hiy_eq.symm)
    have hfin := Fin.mk.inj hidx
    omega
  have hnd_P' : P'.Nodup := by
    refine List.nodup_append.mpr ⟨hnd_ps, by simp [ht₁_ne_t₂], fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    have hxP : x ∈ P := by
      rcases List.mem_append.mp hx with h1 | h2
      · exact List.mem_of_mem_take h1
      · exact List.mem_of_mem_drop (List.mem_reverse.mp h2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ht₁_not_P hxP
    · exact ht₂_not_P hxP
  have hhead_P' : P'.head? = some u := by
    have hne_P' : P' ≠ [] := List.append_ne_nil_of_left_ne_nil hps_ne _
    rw [List.head?_eq_some_head hne_P', Option.some.injEq,
      List.head_append_of_ne_nil hps_ne, List.head_append_of_ne_nil hpref_ne]
    simp only [pref, List.head_take]
    have := hP.2.1
    rw [List.head?_eq_some_head hP.1.1, Option.some.injEq] at this
    exact this
  have hlen_P' : P'.length = P.length + 1 := by
    simp only [P', pref, suff, List.length_append, List.length_take, List.length_reverse,
      List.length_drop, List.length_cons, List.length_nil,
      Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)]
    omega
  have hle := hP.2.2 P' ⟨List.append_ne_nil_of_left_ne_nil hps_ne _, hnd_P', hchain_P'⟩ hhead_P'
  omega

/-- Under alternating structure (`|S| > 1`), no vertex `t ∈ S \ {w}` can be adjacent to `P[j]` for
any `j + 1 < pivotIndex G P v` (vertices on `P_v(u, Pred_w(2))`). -/
theorem no_adj_front_before_pred_pivot_of_extNeighbors_erase_pivot [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {t : V} (htS : t ∈ extNeighbors G P (P.getLast hP.1.1))
    (ht_ne_piv : t ≠ pivotVertex G P (P.getLast hP.1.1) P)
    {j : ℕ} (hj : j + 1 < pivotIndex G P (P.getLast hP.1.1))
    (hadj : G.Adj t (P[j]'(by
      have := (vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2
        (Finset.mem_union_left _ (getLast_mem_terminalSet G hP.1.1))).2
      simp only [pivotIndex_def] at hj; omega))) : False := by
  obtain ⟨d, hd_lt_P, hd2, hd_lt_c, _, hpc, hd_eq, hadj_v_pred2⟩ :=
    alternating_pred2_adj_getLast heq hP hP2 hS_gt htS ht_ne_piv
  set v := P.getLast hP.1.1
  set p := pivotIndex G P v
  set c := vertexCycleWeight G v
  let seg1 := (P.take (p + d - 1)).drop j
  let seg2 := (P.drop (p + d)).reverse
  let Q := seg1 ++ seg2
  have hseg1_ne : seg1 ≠ [] := List.ne_nil_of_length_pos (by
    simp only [seg1, List.length_drop, List.length_take,
      Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)]; omega)
  have hseg2_ne : seg2 ≠ [] := List.ne_nil_of_length_pos (by simp [seg2]; omega)
  have hseg1_head : seg1.head hseg1_ne = P[j]'(by omega) := by
    simp only [seg1, List.head_eq_getElem, List.getElem_drop, List.getElem_take, Nat.add_zero]
  have hseg1_last : seg1.getLast hseg1_ne = P[p + d - 2]'(by omega) := by
    simp only [seg1, List.getLast_eq_getElem, List.length_drop, List.length_take,
      Nat.min_eq_left (by omega : p + d - 1 ≤ P.length), List.getElem_drop, List.getElem_take]
    congr 1; omega
  have hseg2_head : seg2.head hseg2_ne = v := by
    simp only [seg2, List.head_reverse, List.getLast_drop, v]
  have hseg2_last : seg2.getLast hseg2_ne = t := by
    simp only [seg2, List.getLast_reverse, List.head_drop]
    exact hd_eq
  have hchain_Q : Q.IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨(hP.1.2.2.take _).drop _, ?_, fun _ hx _ hy ↦ ?_⟩
    · rw [List.isChain_reverse]
      exact (hP.1.2.2.drop _).imp fun _ _ h ↦ h.symm
    · rw [Option.mem_def, List.getLast?_eq_some_getLast hseg1_ne, Option.some.injEq] at hx
      rw [Option.mem_def, List.head?_eq_some_head hseg2_ne, Option.some.injEq] at hy
      exact hx ▸ hy ▸ hseg1_last ▸ hseg2_head ▸ hadj_v_pred2
  have hnd_Q : Q.Nodup := by
    refine List.nodup_append.mpr ⟨(hP.1.2.1.sublist (List.take_sublist _ P)).sublist
        (List.drop_sublist _ _),
      List.nodup_reverse.mpr (hP.1.2.1.sublist (List.drop_sublist _ P)), fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    rw [List.mem_reverse] at hy
    obtain ⟨ix, hix_lt, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.getElem_of_mem hy
    simp only [seg1, List.length_drop, List.length_take,
      Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hix_lt
    simp only [List.length_drop] at hiy_lt
    simp only [seg1, List.getElem_drop, List.getElem_take] at hiy_eq
    have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
      (a₁ := ⟨j + ix, by omega⟩) (a₂ := ⟨p + d + iy, by omega⟩) (by simpa using hiy_eq.symm)
    have hfin := Fin.mk.inj hidx
    omega
  have hQ_ne : Q ≠ [] := List.append_ne_nil_of_left_ne_nil hseg1_ne _
  have hlen_Q : Q.length = p + c - 1 - j := by
    simp only [Q, seg1, seg2, List.length_append, List.length_drop, List.length_take,
      List.length_reverse, Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)]
    omega
  have hv_mem_Q : v ∈ Q := by
    rw [← hseg2_head]
    exact List.mem_append_right _ (List.head_mem hseg2_ne)
  have hclose : G.Adj (Q.getLast hQ_ne) (Q.head hQ_ne) := by
    rw [List.getLast_append_of_ne_nil _ hseg2_ne, List.head_append_of_ne_nil hseg1_ne,
      hseg2_last, hseg1_head]
    exact hadj
  have hle := IsGraphPath.length_le_vertexCycleWeight_of_adj ⟨hQ_ne, hnd_Q, hchain_Q⟩
    (by omega) hclose hv_mem_Q
  dsimp only [c] at hlen_Q
  omega

/-- Existence of a longest simple cycle `C` in `G₁ = G \ L*(G, P, u)` passing through at least
one vertex of `S \ {w}` when `|S| > 1` in a graph attaining equality
`2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)`. -/
theorem exists_max_cyclicWalkList_in_complement [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card) :
    ∃ C : List V, IsCyclicWalkList G C ∧
      vertexCycleWeight G (P.getLast hP.1.1) ≤ C.length ∧
      (∀ x ∈ C, x ∉ extTerminalSet G P) ∧
      (∃ t ∈ C, t ∈ extNeighbors G P (P.getLast hP.1.1) ∧
        t ≠ pivotVertex G P (P.getLast hP.1.1) P) ∧
      (∀ C' : List V, IsCyclicWalkList G C' → (∀ x ∈ C', x ∉ extTerminalSet G P) →
        (∃ t ∈ C', t ∈ extNeighbors G P (P.getLast hP.1.1) ∧
          t ≠ pivotVertex G P (P.getLast hP.1.1) P) →
        C'.length ≤ C.length) := by
  classical
  set v := P.getLast hP.1.1
  have hvL : v ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hv_ext : v ∈ extTerminalSet G P := Finset.mem_union_left _ hvL
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv_ext
  have halt := alternating_structure_of_mem_terminalSet heq hP hP2 hvL
    Relation.ReflTransGen.refl (List.getLast?_eq_some_getLast hP.1.1) hS_gt
  set w := pivotVertex G P v P
  obtain ⟨s₀, hs₀S, hs₀_ne_w⟩ := Finset.exists_mem_ne hS_gt w
  have hs₀_not_ext : s₀ ∉ extTerminalSet G P := by
    have := hs₀S
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff] at this
    exact this.2
  have hs₀_ne_u : s₀ ≠ u := by
    intro h_eq
    have hu_head : P[0]'(by omega) = u := by
      have := hP.2.1
      rw [List.head?_eq_some_head hP.1.1, Option.some.injEq, List.head_eq_getElem] at this
      exact this
    obtain ⟨d, hd_lt_P, hd2, _, _, hd_eq⟩ :=
      exists_even_offset_of_mem_extNeighbors_erase_pivot heq hP hP2 hS_gt hs₀S hs₀_ne_w
    have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨pivotIndex G P v + d, hd_lt_P⟩)
      (by dsimp only; rw [hu_head, hd_eq]; exact h_eq.symm)
    have hfin := Fin.mk.inj hidx
    omega
  have hc_le_s₀ : vertexCycleWeight G v ≤ vertexCycleWeight G s₀ := by
    have hsub_gp : IsGraphPath G (P.drop (pivotIndex G P v)) := by
      refine ⟨List.ne_nil_of_length_pos (by simp [pivotIndex_def]; omega),
        hP.1.2.1.sublist (List.drop_sublist _ P), hP.1.2.2.drop _⟩
    have hlen_sub : 3 ≤ (P.drop (pivotIndex G P v)).length := by
      simp only [List.length_drop, pivotIndex_def]; omega
    have hadj_close : G.Adj ((P.drop (pivotIndex G P v)).getLast hsub_gp.1)
        ((P.drop (pivotIndex G P v)).head hsub_gp.1) := by
      rw [List.getLast_drop]
      simp only [List.head_eq_getElem, List.getElem_drop, Nat.add_zero]
      have hadj_vw := adj_pivotVertex_of_no_hole hP hP2 hv_ext
        (Or.inl ⟨hvL, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩)
        ((eq_conditions_of_cycleBound_eq heq hP hP2).1 v hv_ext).1
        ((eq_conditions_of_cycleBound_eq heq hP hP2).1 v hv_ext).2
      have hpiv_lt : pivotIndex G P v < P.length := by simp only [pivotIndex_def]; omega
      simpa only [pivotVertex_def, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hpiv_lt, Option.getD_some] using hadj_vw
    have hs₀_mem : s₀ ∈ P.drop (pivotIndex G P v) := by
      have hadj_vs₀ : G.Adj v s₀ := by
        have := hs₀S
        rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
          mem_neighborFinset] at this
        exact this.1
      exact mem_backStarList_of_adj hP hP2 hv_ext
        (Or.inl ⟨hvL, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩) hadj_vs₀
    have hle := hsub_gp.length_le_vertexCycleWeight_of_adj hlen_sub hadj_close hs₀_mem
    simp only [List.length_drop, pivotIndex_def] at hle
    omega
  let G₁ := G.induce {x : V | x ∉ extTerminalSet G P}
  have hcw_G₁ : vertexCycleWeight G₁ ⟨s₀, hs₀_not_ext⟩ = vertexCycleWeight G s₀ :=
    (eq_conditions_of_cycleBound_eq heq hP hP2).2.2 s₀ hs₀_not_ext hs₀_ne_u
  have hgt2 : 2 < vertexCycleWeight G₁ ⟨s₀, hs₀_not_ext⟩ := by omega
  obtain ⟨a₀, c₀, hc₀, hs₀_c₀, hlen_c₀⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt2
  obtain ⟨hC₀_cyc, hC₀_len, hC₀_U⟩ := isCyclicWalkList_of_isCycle_induce hc₀
  have hs₀_mem_C₀ : s₀ ∈ c₀.support.tail.map Subtype.val := by
    rw [List.mem_map]
    refine ⟨⟨s₀, hs₀_not_ext⟩, ?_, rfl⟩
    cases c₀ with
    | nil => exact absurd rfl hc₀.ne_nil
    | @cons _ b _ hadj r =>
      simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hs₀_c₀ ⊢
      rcases hs₀_c₀ with h_eq | hr
      · subst h_eq
        exact Eq.subst (motive := (· ∈ r.support)) (Walk.getLast_support r)
          (List.getLast_mem r.support_ne_nil)
      · exact hr
  let Lset : Finset ℕ := (Finset.Icc 3 (Fintype.card V)).filter fun r ↦
    ∃ C : List V, IsCyclicWalkList G C ∧ C.length = r ∧
      (∀ x ∈ C, x ∉ extTerminalSet G P) ∧
      (∃ t ∈ C, t ∈ extNeighbors G P v ∧ t ≠ w)
  have hC₀_le_V : (c₀.support.tail.map Subtype.val).length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hC₀_cyc.2.1]
    exact Finset.card_le_univ _
  have hLset_ne : Lset.Nonempty := by
    refine ⟨(c₀.support.tail.map Subtype.val).length, ?_⟩
    simp only [Lset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hC₀_cyc.1, hC₀_le_V⟩, c₀.support.tail.map Subtype.val, hC₀_cyc, rfl, hC₀_U,
      ⟨s₀, hs₀_mem_C₀, hs₀S, hs₀_ne_w⟩⟩
  have hmax_mem := Finset.max'_mem Lset hLset_ne
  simp only [Lset, Finset.mem_filter, Finset.mem_Icc] at hmax_mem
  obtain ⟨_, C, hC_cyc, hC_len, hC_U, hC_hit⟩ := hmax_mem
  have hC₀_mem_Lset : (c₀.support.tail.map Subtype.val).length ∈ Lset := by
    simp only [Lset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hC₀_cyc.1, hC₀_le_V⟩, c₀.support.tail.map Subtype.val, hC₀_cyc, rfl, hC₀_U,
      ⟨s₀, hs₀_mem_C₀, hs₀S, hs₀_ne_w⟩⟩
  have hC₀_le_max : (c₀.support.tail.map Subtype.val).length ≤ C.length := by
    rw [hC_len]
    exact Finset.le_max' Lset _ hC₀_mem_Lset
  refine ⟨C, hC_cyc, by omega, hC_U, hC_hit, fun C' hC'_cyc hC'_U hC'_hit ↦ ?_⟩
  have hC'_le_V : C'.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hC'_cyc.2.1]
    exact Finset.card_le_univ _
  have hC'_mem : C'.length ∈ Lset := by
    simp only [Lset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hC'_cyc.1, hC'_le_V⟩, C', hC'_cyc, rfl, hC'_U, hC'_hit⟩
  exact hC_len ▸ Finset.le_max' Lset C'.length hC'_mem

end AlternatingExclusions

end

end Papers.arxiv_2504_01501
