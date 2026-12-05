module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Guan, Shaohua Zhang, "Optimizing Text
   Search: A Novel Pattern Matching Algorithm Based on Ukkonen's Approach", arXiv:2512.16927,
   https://arxiv.org/abs/2512.16927. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16927.UkkonenInv

/-!
# Tree-Surgery Preservation Lemmas for Ukkonen's Rule 2 Operations

Helper invariants and `ValidTreeAt` preservation theorems for the two structural modifications
performed by Ukkonen's Rule 2 extensions: leaf attachment at an existing node
(`validTreeAt_addLeaf`) and mid-edge splitting with leaf attachment (`validTreeAt_splitEdge`), plus
the key structural invariants governing `activeNode` and `lastNew`.

## Main results

- `activeNode_not_leaf`: a non-root `activeNode` in `InnerInv` is never a leaf.
- `lastNew_ne_activeNode`: any pending `lastNew` has strictly greater depth than `activeNode`.
- `nextChar_ne_cur_of_lastNew_some`: Rule 3 (`nextChar = w[i]`) cannot occur mid-edge while
  `lastNew = some prev`.
- `validTreeAt_addLeaf`: Rule 2 leaf attachment at `activeNode` preserves `ValidTreeAt w (i + 1)`.
- `validTreeAt_splitEdge`: Rule 2 mid-edge split + leaf attachment preserves
  `ValidTreeAt w (i + 1)`.
-/

public section

namespace Papers.arxiv_2512_16927

section ArrayAndListHelpers

variable {β : Type*}

/-- Tail of a non-empty `arrSlice w l r` equals `arrSlice w (l + 1) r`. -/
theorem arrSlice_tail_eq (w : Array β) {l r : ℕ} (hl : l < r) (hr : r ≤ w.size) :
    (arrSlice w l r).tail = arrSlice w (l + 1) r := by
  apply List.ext_getElem
  · rw [List.length_tail, arrSlice_length w (by omega) hr, arrSlice_length w (by omega) hr]
    omega
  · intro k hk1 hk2
    rw [List.getElem_tail, arrSlice_getElem w _ hr, arrSlice_getElem w hk2 hr]
    congr 1; omega

/-- Unique-key child-list lookup lemma without requiring `DecidableEq`. -/
theorem eq_of_mem_children_fst_eq {l : List (β × ℕ)} (hnd : (l.map Prod.fst).Nodup)
    {c : β} {u v : ℕ} (hu : (c, u) ∈ l) (hv : (c, v) ∈ l) : u = v := by
  induction l with
  | nil => simp at hu
  | cons hd rest ih =>
    rcases hd with ⟨k, x⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at hu hv
    rcases hu with ⟨rfl, rfl⟩ | hu'
    · rcases hv with ⟨_, hxv⟩ | hv'
      · exact hxv.symm
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(c, v), hv', rfl⟩)
    · rcases hv with ⟨rfl, rfl⟩ | hv'
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(c, u), hu', rfl⟩)
      · exact ih hnd.2 hu' hv'

/-- Convenience lemma for indexing the newly pushed element at index `a.size` after `Array.set`. -/
theorem getElem_push_set_end {α : Type*} (a : Array α) (idx : ℕ) (hidx : idx < a.size)
    (v x : α) :
    ((a.set idx v hidx).push x)[a.size]'(by simp) = x := by
  simp [Array.getElem_push]

end ArrayAndListHelpers

section InnerStructuralHelpers

variable {β : Type*}

/-- In `InnerInv` with `0 < st.remainder`, a non-root `activeNode` is never a leaf. -/
theorem activeNode_not_leaf {w : Array β} {i : ℕ} {st : UkkonenState β}
    {lastNew : Option ℕ} {label : ℕ → List β}
    (hI : InnerInv w i st lastNew label) (hrem : 0 < st.remainder)
    (hpos : 0 < st.activeNode) :
    (st.nodes[st.activeNode]'hI.active_lt).children ≠ [] := by
  intro hleaf
  have hlt := (hI.leaf_is_suffix st.activeNode hI.active_lt hpos hleaf).1
  have hdep := hI.active_depth hrem
  have hle := hI.valid.label_length_le hI.active_lt
  omega

/-- In `InnerInv` with `0 < st.remainder`, `lastNew` never equals `some st.activeNode` because
`(label prev).length = st.remainder > (label st.activeNode).length`. -/
theorem lastNew_ne_activeNode {w : Array β} {i : ℕ} {st : UkkonenState β}
    {lastNew : Option ℕ} {label : ℕ → List β}
    (hI : InnerInv w i st lastNew label) (hrem : 0 < st.remainder) :
    lastNew ≠ some st.activeNode := by
  intro hEq
  rw [hEq] at hI
  obtain ⟨_, hprev, hpos, _, htail, _⟩ := hI.lastNew_inv
  have hdep := hI.active_depth hrem
  have hrem_le := hI.rem_le
  have hhi := hI.hi
  have hlen_ne : 0 < (label st.activeNode).length := by
    obtain ⟨p, hp, a, ha⟩ := hI.valid.has_parent st.activeNode hpos hprev
    have hlt := hI.valid.label_length_lt_of_child hp ha
    omega
  have htail_len := congrArg List.length htail
  rw [List.length_tail, arrSlice_length w (by omega) (by omega)] at htail_len
  omega

/-- If `lastNew = some prev` and the canonical active point lies strictly inside edge `(act → ch)`
at offset `0 < st.activeLen`, then the next character along that edge equals the witness character
`b ≠ w[i]` from `lastNew_inv`. In particular, Rule 3 (`nextChar = w[i]`) is impossible while
`lastNew ≠ none`. -/
theorem nextChar_ne_cur_of_lastNew_some {w : Array β} {i : ℕ} {st : UkkonenState β}
    {prev : ℕ} {label : ℕ → List β}
    (hI : InnerInv w i st (some prev) label) (hrem : 0 < st.remainder)
    (hlen_pos : 0 < st.activeLen)
    {edgeChar : β} {ch : ℕ} (hch : ch < st.nodes.size)
    (hmem_ch : (edgeChar, ch) ∈ (st.nodes[st.activeNode]'hI.active_lt).children)
    (hlt_edge : st.activeLen < (st.nodes[ch]'hch).edgeLen (i + 1))
    (hsplit_lt_i : (st.nodes[ch]'hch).edgeStart + st.activeLen < i)
    (hslice_eq :
      label st.activeNode ++
          arrSlice w (st.nodes[ch]'hch).edgeStart
            ((st.nodes[ch]'hch).edgeStart + st.activeLen) =
        arrSlice w (i + 1 - st.remainder) i) :
    w[(st.nodes[ch]'hch).edgeStart + st.activeLen]'(by have := hI.hi; omega) ≠
      w[i]'hI.hi := by
  have hhi := hI.hi
  have hrem_le := hI.rem_le
  have hdep := hI.active_depth hrem
  obtain ⟨_, hprev, hprev_pos, _, hprev_tail, b, hb_ne, k, hk_le, hk_eq⟩ := hI.lastNew_inv
  have hprev_len_pos : 0 < (label prev).length := by
    obtain ⟨p, hp, a, ha⟩ := hI.valid.has_parent prev hprev_pos hprev
    have hlt := hI.valid.label_length_lt_of_child hp ha
    omega
  have hk_tail : arrSlice w (k + 1) (k + (label prev).length + 1) =
      arrSlice w (i + 1 - st.remainder) i ++ [b] := by
    have h1 := congrArg List.tail hk_eq
    rw [arrSlice_tail_eq w (by omega) (by omega)] at h1
    have h2 : (label prev ++ [b]).tail = (label prev).tail ++ [b] := by
      cases hlp : label prev with
      | nil => simp [hlp] at hprev_len_pos
      | cons x xs => rfl
    rw [h2, hprev_tail] at h1
    exact h1
  obtain ⟨v, hv, hv_pref⟩ := hI.old_suffixes_present (k + 1) (by omega)
  have hvb_pref : arrSlice w (i + 1 - st.remainder) i ++ [b] <+: label v := by
    rw [← hk_tail]
    exact (arrSlice_prefix_of_le w (by omega) hk_le (by omega)).trans hv_pref
  have hlen_act_str : (arrSlice w (i + 1 - st.remainder) i).length = st.remainder - 1 := by
    rw [arrSlice_length w (by omega) (by omega)]; omega
  have hact_pref_v : label st.activeNode <+: label v := by
    have h1 : label st.activeNode <+: arrSlice w (i + 1 - st.remainder) i := by
      rw [← hslice_eq]; exact List.prefix_append _ _
    exact h1.trans ((List.prefix_append _ _).trans hvb_pref)
  have hlen_lt_v : (label st.activeNode).length < (label v).length := by
    have := hvb_pref.length_le
    rw [List.length_append, List.length_singleton, hlen_act_str] at this
    omega
  obtain ⟨ch', hch', hmem_ch', hsub_ch'⟩ :=
    exists_child_of_strict_prefix hI.valid hI.active_lt hv hact_pref_v hlen_lt_v
  obtain ⟨_, _, hst_ch, hen_ch, hwc, hlab_ch⟩ :=
    hI.valid.child_valid st.activeNode hI.active_lt edgeChar ch hmem_ch
  have hwc' : w[(st.nodes[ch]'hch).edgeStart]'(by omega) = edgeChar := by
    rw [Array.getElem?_eq_getElem (by omega)] at hwc
    exact Option.some.inj hwc
  have hch_eq : ch' = ch := by
    have hchar_eq : (label v)[(label st.activeNode).length]'hlen_lt_v = edgeChar := by
      obtain ⟨r, hr⟩ := hvb_pref
      have hidx1 : (label st.activeNode).length <
          (arrSlice w (i + 1 - st.remainder) i ++ [b]).length := by
        rw [List.length_append, hlen_act_str]; omega
      have h1 : (label v)[(label st.activeNode).length]'hlen_lt_v =
          (arrSlice w (i + 1 - st.remainder) i ++ [b])[(label st.activeNode).length]'hidx1 := by
        have := List.getElem_append_left (bs := r)
          (h' := by rw [List.length_append]; omega) hidx1
        simpa only [hr] using this
      have hidx2 : (label st.activeNode).length <
          (arrSlice w (i + 1 - st.remainder) i).length := by omega
      have h2 : (arrSlice w (i + 1 - st.remainder) i ++ [b])[(label st.activeNode).length]'hidx1 =
          (arrSlice w (i + 1 - st.remainder) i)[(label st.activeNode).length]'hidx2 :=
        List.getElem_append_left hidx2
      have hidx3 : (label st.activeNode).length <
          (label st.activeNode ++
            arrSlice w (st.nodes[ch]'hch).edgeStart
              ((st.nodes[ch]'hch).edgeStart + st.activeLen)).length := by
        rw [hslice_eq]; exact hidx2
      have h3 : (arrSlice w (i + 1 - st.remainder) i)[(label st.activeNode).length]'hidx2 =
          (arrSlice w (st.nodes[ch]'hch).edgeStart
            ((st.nodes[ch]'hch).edgeStart + st.activeLen))[0]'(by
              rw [arrSlice_length w (by omega) (by omega)]; omega) := by
        have h4 : (label st.activeNode ++
            arrSlice w (st.nodes[ch]'hch).edgeStart
              ((st.nodes[ch]'hch).edgeStart + st.activeLen))[(label st.activeNode).length]'hidx3 =
            (arrSlice w (st.nodes[ch]'hch).edgeStart
              ((st.nodes[ch]'hch).edgeStart + st.activeLen))[0]'(by
                rw [arrSlice_length w (by omega) (by omega)]; omega) := by
          rw [List.getElem_append_right (le_refl _)]
          simp
        simpa only [hslice_eq] using h4
      have h4 : (arrSlice w (st.nodes[ch]'hch).edgeStart
          ((st.nodes[ch]'hch).edgeStart + st.activeLen))[0]'(by
            rw [arrSlice_length w (by omega) (by omega)]; omega) = edgeChar := by
        rw [arrSlice_getElem w _ (by omega)]
        simpa only [Nat.add_zero] using hwc'
      exact h1.trans (h2.trans (h3.trans h4))
    rw [hchar_eq] at hmem_ch'
    exact eq_of_mem_children_fst_eq (hI.valid.children_keys_nodup st.activeNode hI.active_lt)
      hmem_ch' hmem_ch
  have hsub_ch : InSubtree st.nodes ch v := hch_eq ▸ hsub_ch'
  have hch_pref_v : label ch <+: label v := hI.valid.prefix_of_inSubtree hsub_ch
  have hidx_pos : (label st.activeNode).length + st.activeLen < (label v).length := by
    have := hvb_pref.length_le
    rw [List.length_append, List.length_singleton, hlen_act_str] at this
    omega
  have hidx_ch : (label st.activeNode).length + st.activeLen < (label ch).length := by
    obtain ⟨_, hlen_ch, _⟩ := hI.valid.child_label_length hI.active_lt hmem_ch
    omega
  have hv_eq_ch : (label v)[(label st.activeNode).length + st.activeLen]'hidx_pos =
      (label ch)[(label st.activeNode).length + st.activeLen]'hidx_ch := by
    obtain ⟨r, hr⟩ := hch_pref_v
    have := List.getElem_append_left (bs := r)
      (h' := by rw [List.length_append]; omega) hidx_ch
    simpa only [hr] using this
  have hch_elem : (label ch)[(label st.activeNode).length + st.activeLen]'hidx_ch =
      w[(st.nodes[ch]'hch).edgeStart + st.activeLen]'(by omega) :=
    label_child_getElem hI.valid hI.active_lt hmem_ch hch hlt_edge
  have hv_eq_b : (label v)[(label st.activeNode).length + st.activeLen]'hidx_pos = b := by
    obtain ⟨r, hr⟩ := hvb_pref
    set xs := arrSlice w (i + 1 - st.remainder) i ++ [b]
    have hidx_b : (label st.activeNode).length + st.activeLen < xs.length := by
      dsimp only [xs]; rw [List.length_append, List.length_singleton, hlen_act_str]; omega
    have h1 := List.getElem_append_left (bs := r)
      (h' := by rw [List.length_append]; omega) hidx_b
    have h2 : xs[(label st.activeNode).length + st.activeLen]'hidx_b = b := by
      dsimp only [xs]
      rw [List.getElem_append_right (by omega)]
      have hzero : (label st.activeNode).length + st.activeLen -
          (arrSlice w (i + 1 - st.remainder) i).length = 0 := by omega
      simp [hzero]
    simpa only [hr] using h1.trans h2
  have hnext_eq_b : w[(st.nodes[ch]'hch).edgeStart + st.activeLen]'(by omega) = b := by
    rw [← hch_elem, ← hv_eq_ch, hv_eq_b]
  rw [hnext_eq_b]
  exact hb_ne

end InnerStructuralHelpers

section Rule2Surgery

variable {β : Type*} [DecidableEq β]

/-- Rule 2 (at-node leaf attachment) preserves `ValidTreeAt w (i + 1)`. -/
theorem validTreeAt_addLeaf {w : Array β} {i : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w (i + 1) nodes label) (hi : i < w.size)
    {act : ℕ} (hact : act < nodes.size)
    (hact_not_leaf : 0 < act → (nodes[act]'hact).children ≠ [])
    (hnone : (nodes[act]'hact).lookupChild (w[i]'hi) = none)
    (hleaf_substr : ∃ j, j + (label act ++ [w[i]'hi]).length ≤ i + 1 ∧
      label act ++ [w[i]'hi] = arrSlice w j (j + (label act ++ [w[i]'hi]).length)) :
    let c := w[i]'hi
    let leafId := nodes.size
    let leafNd : STNode β := ⟨i, none, 0, []⟩
    let actNd' := (nodes[act]'hact).setChild c leafId
    let nodes1 := (nodes.set act actNd' hact).push leafNd
    let label' : ℕ → List β := fun v ↦ if v = leafId then label act ++ [c] else label v
    ValidTreeAt w (i + 1) nodes1 label' := by
  intro c leafId leafNd actNd' nodes1 label'
  have hsz : nodes1.size = nodes.size + 1 := by simp [nodes1]
  have hget_leaf : nodes1[leafId]'(by rw [hsz]; omega) = leafNd :=
    getElem_push_set_end nodes act hact actNd' leafNd
  have hget_act : nodes1[act]'(by rw [hsz]; omega) = actNd' := by
    have h1 : nodes1[act]'(by rw [hsz]; omega) =
        (nodes.set act actNd' hact)[act]'(by simp [hact]) :=
      Array.getElem_push_lt (h := by simp [hact])
    rw [h1, Array.getElem_set_self]
  have hget_other : ∀ (v : ℕ) (hv : v < nodes.size), v ≠ act →
      nodes1[v]'(by rw [hsz]; omega) = nodes[v]'hv := by
    intro v hv hne
    have h1 : nodes1[v]'(by rw [hsz]; omega) =
        (nodes.set act actNd' hact)[v]'(by simp [hv]) :=
      Array.getElem_push_lt (h := by simp [hv])
    rw [h1]
    exact Array.getElem_set_ne hact hv (Ne.symm hne)
  have hlab_old : ∀ v < nodes.size, label' v = label v := fun v hv ↦ by
    have : v ≠ leafId := by omega
    simp [label', this]
  have hlab_leaf : label' leafId = label act ++ [c] := by simp [label']
  have hno_c : ∀ ch, (c, ch) ∉ (nodes[act]'hact).children :=
    STNode.lookupChild_eq_none_iff.mp hnone
  have hno_dup : ∀ v < nodes.size, label v ≠ label act ++ [c] := by
    intro v hv heq
    have hpref : label act <+: label v := by rw [heq]; exact List.prefix_append _ _
    have hlt : (label act).length < (label v).length := by rw [heq]; simp
    obtain ⟨ch, _, hmem, _⟩ := exists_child_of_strict_prefix hT hact hv hpref hlt
    have hchar : (label v)[(label act).length]'hlt = c := by
      have : (label act ++ [c])[(label act).length]'(by simp) = c := by simp
      simpa only [heq] using this
    rw [hchar] at hmem
    exact hno_c ch hmem
  have hact_ch_iff : ∀ a u,
      (a, u) ∈ actNd'.children ↔ (a = c ∧ u = leafId) ∨ (a, u) ∈ (nodes[act]'hact).children := by
    intro a u
    rw [STNode.setChild_children,
      mem_updateChildList_iff c leafId (hT.children_keys_nodup act hact)]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨?_, h⟩
        rintro rfl
        exact hno_c u h
  refine
    { pos_le := hT.pos_le
      root_exists := by rw [hsz]; have := hT.root_exists; omega
      root_edgeStart := by
        by_cases ha0 : act = 0
        · simp only [← ha0, hget_act, actNd', STNode.setChild_edgeStart]
          simp only [ha0]; exact hT.root_edgeStart
        · rw [hget_other 0 hT.root_exists (Ne.symm ha0)]; exact hT.root_edgeStart
      root_edgeEnd := by
        by_cases ha0 : act = 0
        · simp only [← ha0, hget_act, actNd', STNode.setChild_edgeEnd]
          simp only [ha0]; exact hT.root_edgeEnd
        · rw [hget_other 0 hT.root_exists (Ne.symm ha0)]; exact hT.root_edgeEnd
      root_suffixLink := by
        by_cases ha0 : act = 0
        · simp only [← ha0, hget_act, actNd', STNode.setChild_suffixLink]
          simp only [ha0]; exact hT.root_suffixLink
        · rw [hget_other 0 hT.root_exists (Ne.symm ha0)]; exact hT.root_suffixLink
      root_label := by
        rw [hlab_old 0 hT.root_exists, hT.root_label]
      children_keys_nodup := fun v hv ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hget_leaf]; simp [leafNd]
        · have hv' : v < nodes.size := by rw [hsz] at hv; omega
          by_cases hva : v = act
          · subst hva
            rw [hget_act]
            exact nodup_map_fst_updateChildList c leafId (hT.children_keys_nodup v hact)
          · rw [hget_other v hv' hva]
            exact hT.children_keys_nodup v hv'
      child_valid := fun v hv a ch hmem ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hget_leaf] at hmem; simp [leafNd] at hmem
        · have hv' : v < nodes.size := by rw [hsz] at hv; omega
          have hmem_split :
              (v = act ∧ a = c ∧ ch = leafId) ∨ (a, ch) ∈ (nodes[v]'hv').children := by
            by_cases hva : v = act
            · simp only [hva, hget_act] at hmem
              rcases (hact_ch_iff a ch).mp hmem with ⟨rfl, rfl⟩ | hold
              · exact Or.inl ⟨hva, rfl, rfl⟩
              · exact Or.inr (by simp only [hva]; exact hold)
            · rw [hget_other v hv' hva] at hmem
              exact Or.inr hmem
          rcases hmem_split with ⟨hva, ha_eq, hch_eq⟩ | hold
          · subst ha_eq; subst hch_eq
            refine ⟨by rw [hsz]; omega, by have := hT.root_exists; omega, ?_, ?_, ?_, ?_⟩
            · rw [hget_leaf]; simp [leafNd]
            · rw [hget_leaf]; simp [leafNd]
            · rw [hget_leaf]; exact Array.getElem?_eq_getElem hi
            · rw [hget_leaf, hlab_leaf, hva, hlab_old act hact, STNode.edgeLabel_eq_arrSlice]
              simp only [leafNd, STNode.resolvedEnd_mk_none]
              have hsing : arrSlice w i (i + 1) = [c] := by
                apply List.ext_getElem
                · rw [arrSlice_length w (by omega) (by omega)]; simp
                · intro k hk1 hk2
                  have hk0 : k = 0 := by simp at hk2; omega
                  subst hk0
                  rw [arrSlice_getElem w hk1 (by omega)]; simp [c]
              rw [hsing]
          · obtain ⟨hch_lt, hch_ne0, hst_lt, hen_le, hwc, hlab⟩ :=
              hT.child_valid v hv' a ch hold
            have hch_es_ee :
                (nodes1[ch]'(by rw [hsz]; omega)).edgeStart = (nodes[ch]'hch_lt).edgeStart ∧
                (nodes1[ch]'(by rw [hsz]; omega)).edgeEnd = (nodes[ch]'hch_lt).edgeEnd := by
              by_cases hca : ch = act
              · simp only [hca, hget_act, actNd', STNode.setChild_edgeStart,
                  STNode.setChild_edgeEnd, and_self]
              · rw [hget_other ch hch_lt hca]; exact ⟨rfl, rfl⟩
            refine ⟨by rw [hsz]; omega, hch_ne0, ?_, ?_, ?_, ?_⟩
            · rw [hch_es_ee.1, STNode.resolvedEnd_congr hch_es_ee.2]; exact hst_lt
            · rw [STNode.resolvedEnd_congr hch_es_ee.2]; exact hen_le
            · rw [hch_es_ee.1]; exact hwc
            · rw [hlab_old ch hch_lt, hlab_old v hv',
                STNode.edgeLabel_congr hch_es_ee.1 hch_es_ee.2]
              exact hlab
      has_parent := fun u hu0 hu ↦ by
        by_cases hul : u = leafId
        · subst hul
          refine ⟨act, by rw [hsz]; omega, c, ?_⟩
          rw [hget_act]
          exact (hact_ch_iff c leafId).mpr (Or.inl ⟨rfl, rfl⟩)
        · have hu' : u < nodes.size := by rw [hsz] at hu; omega
          obtain ⟨p, hp, a, ha⟩ := hT.has_parent u hu0 hu'
          refine ⟨p, by rw [hsz]; omega, a, ?_⟩
          by_cases hpa : p = act
          · simp only [hpa, hget_act]
            exact (hact_ch_iff a u).mpr (Or.inr (by simp only [← hpa]; exact ha))
          · rw [hget_other p hp hpa]; exact ha
      leaf_iff_open := fun v hv hv0 ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hget_leaf]; simp [leafNd]
        · have hv' : v < nodes.size := by rw [hsz] at hv; omega
          by_cases hva : v = act
          · subst hva
            rw [hget_act]
            have hne1 : actNd'.children ≠ [] := updateChildList_ne_nil c leafId _
            have hne2 : (nodes[v]'hact).children ≠ [] := hact_not_leaf hv0
            have hopen := hT.leaf_iff_open v hact hv0
            have hne_end : actNd'.edgeEnd ≠ none := fun h ↦ hne2 (hopen.mpr h)
            simp [hne1, hne_end]
          · rw [hget_other v hv' hva]
            exact hT.leaf_iff_open v hv' hv0
      internal_branching := fun v hv hv0 hne ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hget_leaf] at hne; simp [leafNd] at hne
        · have hv' : v < nodes.size := by rw [hsz] at hv; omega
          by_cases hva : v = act
          · subst hva
            rw [hget_act]
            have h2 := hT.internal_branching v hact hv0 (hact_not_leaf hv0)
            have hle := length_le_length_updateChildList c leafId (nodes[v]'hact).children
            exact le_trans h2 hle
          · rw [hget_other v hv' hva] at hne ⊢
            exact hT.internal_branching v hv' hv0 hne
      label_substr := fun v hv ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hlab_leaf]; exact hleaf_substr
        · have hv' : v < nodes.size := by rw [hsz] at hv; omega
          rw [hlab_old v hv']
          exact hT.label_substr v hv'
      label_injective := fun u v hu hv heq ↦ by
        by_cases hul : u = leafId <;> by_cases hvl : v = leafId
        · rw [hul, hvl]
        · have hv' : v < nodes.size := by rw [hsz] at hv; omega
          subst hul
          rw [hlab_leaf, hlab_old v hv'] at heq
          exact False.elim (hno_dup v hv' heq.symm)
        · have hu' : u < nodes.size := by rw [hsz] at hu; omega
          subst hvl
          rw [hlab_leaf, hlab_old u hu'] at heq
          exact False.elim (hno_dup u hu' heq)
        · have hu' : u < nodes.size := by rw [hsz] at hu; omega
          have hv' : v < nodes.size := by rw [hsz] at hv; omega
          rw [hlab_old u hu', hlab_old v hv'] at heq
          exact hT.label_injective u v hu' hv' heq }

/-- Rule 2 (mid-edge split + leaf attachment) preserves `ValidTreeAt w (i + 1)`. -/
theorem validTreeAt_splitEdge {w : Array β} {i : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w (i + 1) nodes label) (hi : i < w.size)
    {act ch : ℕ} (hact : act < nodes.size) (hch : ch < nodes.size)
    (hact_not_leaf : 0 < act → (nodes[act]'hact).children ≠ [])
    {edgeChar : β} (hmem_ch : (edgeChar, ch) ∈ (nodes[act]'hact).children)
    {activeLen : ℕ} (hlen_pos : 0 < activeLen)
    (hlen_lt : activeLen < (nodes[ch]'hch).edgeLen (i + 1))
    (hsplit_lt_i : (nodes[ch]'hch).edgeStart + activeLen < i)
    (hnext_ne : w[(nodes[ch]'hch).edgeStart + activeLen]'(by omega) ≠ w[i]'hi)
    (hleaf_substr :
      let splitLabel := label act ++
        arrSlice w (nodes[ch]'hch).edgeStart ((nodes[ch]'hch).edgeStart + activeLen)
      ∃ j, j + (splitLabel ++ [w[i]'hi]).length ≤ i + 1 ∧
        splitLabel ++ [w[i]'hi] = arrSlice w j (j + (splitLabel ++ [w[i]'hi]).length)) :
    let c := w[i]'hi
    let splitPos := (nodes[ch]'hch).edgeStart + activeLen
    let nextChar := w[splitPos]'(by omega)
    let splitId := nodes.size
    let leafId := nodes.size + 1
    let chNd' : STNode β := { nodes[ch]'hch with edgeStart := splitPos }
    let leafNd : STNode β := ⟨i, none, 0, []⟩
    let splitNd : STNode β :=
      ⟨(nodes[ch]'hch).edgeStart, some splitPos, 0, [(nextChar, ch), (c, leafId)]⟩
    let actNd' := (nodes[act]'hact).setChild edgeChar splitId
    let nodes1 := nodes.set act actNd' hact
    let nodes2 := ((nodes1.set ch chNd' (by simpa [nodes1] using hch)).push splitNd).push leafNd
    let splitLabel := label act ++ arrSlice w (nodes[ch]'hch).edgeStart splitPos
    let label' : ℕ → List β :=
      fun v ↦ if v = splitId then splitLabel else if v = leafId then splitLabel ++ [c] else label v
    ValidTreeAt w (i + 1) nodes2 label' := by
  intro c splitPos nextChar splitId leafId chNd' leafNd splitNd actNd' nodes1 nodes2
    splitLabel label'
  obtain ⟨_, hch_ne0, hch_st_lt, hch_en_le, hch_wc, hch_lab⟩ :=
    hT.child_valid act hact edgeChar ch hmem_ch
  have hch_wc' : w[(nodes[ch]'hch).edgeStart]'(by omega) = edgeChar := by
    rw [Array.getElem?_eq_getElem (by omega)] at hch_wc
    exact Option.some.inj hch_wc
  have hch_ne_act : ch ≠ act := by
    have hlt := hT.label_length_lt_of_child hact hmem_ch
    intro hEq
    rw [hEq] at hlt
    omega
  have hsz : nodes2.size = nodes.size + 2 := by simp [nodes2, nodes1]
  have hch1 : ch < nodes1.size := by simpa [nodes1] using hch
  have hget_leaf : nodes2[leafId]'(by rw [hsz]; omega) = leafNd := by
    simp [nodes2, nodes1, leafId, Array.getElem_push]
  have hget_split : nodes2[splitId]'(by rw [hsz]; omega) = splitNd := by
    have h1 : nodes2[splitId]'(by rw [hsz]; omega) =
        ((nodes1.set ch chNd' hch1).push splitNd)[splitId]'(by simp [nodes1, splitId]) :=
      Array.getElem_push_lt (h := by simp [nodes1, splitId])
    rw [h1]
    simp [nodes1, splitId, Array.getElem_push]
  have hget_ch : nodes2[ch]'(by rw [hsz]; omega) = chNd' := by
    have h1 : nodes2[ch]'(by rw [hsz]; omega) =
        ((nodes1.set ch chNd' hch1).push splitNd)[ch]'(by simp [nodes1]; omega) :=
      Array.getElem_push_lt (h := by simp [nodes1]; omega)
    have h2 : ((nodes1.set ch chNd' hch1).push splitNd)[ch]'(by simp [nodes1]; omega) =
        (nodes1.set ch chNd' hch1)[ch]'(by simp [hch1]) :=
      Array.getElem_push_lt (h := by simp [hch1])
    rw [h1, h2, Array.getElem_set_self]
  have hget_act : nodes2[act]'(by rw [hsz]; omega) = actNd' := by
    have h1 : nodes2[act]'(by rw [hsz]; omega) =
        ((nodes1.set ch chNd' hch1).push splitNd)[act]'(by simp [nodes1]; omega) :=
      Array.getElem_push_lt (h := by simp [nodes1]; omega)
    have h2 : ((nodes1.set ch chNd' hch1).push splitNd)[act]'(by simp [nodes1]; omega) =
        (nodes1.set ch chNd' hch1)[act]'(by simp [nodes1, hact]) :=
      Array.getElem_push_lt (h := by simp [nodes1, hact])
    rw [h1, h2, Array.getElem_set_ne hch1 (by simp [nodes1, hact]) hch_ne_act]
    simp [nodes1]
  have hget_other : ∀ (v : ℕ) (hv : v < nodes.size), v ≠ act → v ≠ ch →
      nodes2[v]'(by rw [hsz]; omega) = nodes[v]'hv := by
    intro v hv hva hvc
    have h1 : nodes2[v]'(by rw [hsz]; omega) =
        ((nodes1.set ch chNd' hch1).push splitNd)[v]'(by simp [nodes1]; omega) :=
      Array.getElem_push_lt (h := by simp [nodes1]; omega)
    have h2 : ((nodes1.set ch chNd' hch1).push splitNd)[v]'(by simp [nodes1]; omega) =
        (nodes1.set ch chNd' hch1)[v]'(by simp [nodes1, hv]) :=
      Array.getElem_push_lt (h := by simp [nodes1, hv])
    rw [h1, h2, Array.getElem_set_ne hch1 (by simp [nodes1, hv]) (Ne.symm hvc)]
    exact Array.getElem_set_ne hact hv (Ne.symm hva)
  have hlab_old : ∀ v < nodes.size, label' v = label v := fun v hv ↦ by
    have h1 : v ≠ splitId := by omega
    have h2 : v ≠ leafId := by omega
    simp [label', h1, h2]
  have hlab_split : label' splitId = splitLabel := by simp [label']
  have hlab_leaf : label' leafId = splitLabel ++ [c] := by
    have : leafId ≠ splitId := by omega
    simp [label', this]
  have hact_ch_iff : ∀ a u,
      (a, u) ∈ actNd'.children ↔
        (a = edgeChar ∧ u = splitId) ∨ (a ≠ edgeChar ∧ (a, u) ∈ (nodes[act]'hact).children) := by
    intro a u
    exact mem_updateChildList_iff edgeChar splitId (hT.children_keys_nodup act hact)
  have hlen_split : splitLabel.length = (label act).length + activeLen := by
    dsimp only [splitLabel, splitPos]
    rw [List.length_append, arrSlice_length w (by omega) (by omega)]
    omega
  have hlen_ch : (label ch).length = (label act).length + (nodes[ch]'hch).edgeLen (i + 1) :=
    (hT.child_label_length hact hmem_ch).2.1
  have hno_dup_split : ∀ v < nodes.size, label v ≠ splitLabel := by
    intro v hv heq
    have hpref : label act <+: label v := by rw [heq]; exact List.prefix_append _ _
    have hlt : (label act).length < (label v).length := by rw [heq, hlen_split]; omega
    obtain ⟨ch', hch', hmem', hsub'⟩ := exists_child_of_strict_prefix hT hact hv hpref hlt
    have hchar : (label v)[(label act).length]'hlt = edgeChar := by
      have hidx : (label act).length < splitLabel.length := by omega
      have h1 : splitLabel[(label act).length]'hidx =
          (arrSlice w (nodes[ch]'hch).edgeStart splitPos)[0]'(by
            dsimp only [splitPos]; rw [arrSlice_length w (by omega) (by omega)]; omega) := by
        dsimp only [splitLabel]
        rw [List.getElem_append_right (le_refl _)]
        simp
      have h2 : (arrSlice w (nodes[ch]'hch).edgeStart splitPos)[0]'(by
            dsimp only [splitPos]; rw [arrSlice_length w (by omega) (by omega)]; omega) =
          edgeChar := by
        dsimp only [splitPos]
        rw [arrSlice_getElem w _ (by omega)]
        simpa only [Nat.add_zero] using hch_wc'
      simpa only [heq] using h1.trans h2
    rw [hchar] at hmem'
    have hEq_ch : ch' = ch :=
      eq_of_mem_children_fst_eq (hT.children_keys_nodup act hact) hmem' hmem_ch
    have hsub : InSubtree nodes ch v := hEq_ch ▸ hsub'
    have hle := (hT.prefix_of_inSubtree hsub).length_le
    rw [heq, hlen_split, hlen_ch] at hle
    omega
  have hno_dup_leaf : ∀ v < nodes.size, label v ≠ splitLabel ++ [c] := by
    intro v hv heq
    have hpref : label act <+: label v := by
      rw [heq]
      exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    have hlt : (label act).length < (label v).length := by
      rw [heq, List.length_append, List.length_singleton, hlen_split]; omega
    obtain ⟨ch', hch', hmem', hsub'⟩ := exists_child_of_strict_prefix hT hact hv hpref hlt
    have hchar : (label v)[(label act).length]'hlt = edgeChar := by
      have hidx : (label act).length < (splitLabel ++ [c]).length := by
        rw [List.length_append, hlen_split]; omega
      have hidx1 : (label act).length < splitLabel.length := by omega
      have h1 : (splitLabel ++ [c])[(label act).length]'hidx =
          splitLabel[(label act).length]'hidx1 := List.getElem_append_left hidx1
      have h2 : splitLabel[(label act).length]'hidx1 =
          (arrSlice w (nodes[ch]'hch).edgeStart splitPos)[0]'(by
            dsimp only [splitPos]; rw [arrSlice_length w (by omega) (by omega)]; omega) := by
        dsimp only [splitLabel]
        rw [List.getElem_append_right (le_refl _)]
        simp
      have h3 : (arrSlice w (nodes[ch]'hch).edgeStart splitPos)[0]'(by
            dsimp only [splitPos]; rw [arrSlice_length w (by omega) (by omega)]; omega) =
          edgeChar := by
        dsimp only [splitPos]
        rw [arrSlice_getElem w _ (by omega)]
        simpa only [Nat.add_zero] using hch_wc'
      simpa only [heq] using h1.trans (h2.trans h3)
    rw [hchar] at hmem'
    have hEq_ch : ch' = ch :=
      eq_of_mem_children_fst_eq (hT.children_keys_nodup act hact) hmem' hmem_ch
    have hsub : InSubtree nodes ch v := hEq_ch ▸ hsub'
    have hpref_ch_v : label ch <+: label v := hT.prefix_of_inSubtree hsub
    have hidx_pos : (label act).length + activeLen < (label v).length := by
      rw [heq, List.length_append, List.length_singleton, hlen_split]; omega
    have hidx_ch : (label act).length + activeLen < (label ch).length := by omega
    have hv_eq_ch : (label v)[(label act).length + activeLen]'hidx_pos =
        (label ch)[(label act).length + activeLen]'hidx_ch := by
      obtain ⟨r, hr⟩ := hpref_ch_v
      have := List.getElem_append_left (bs := r)
        (h' := by rw [List.length_append]; omega) hidx_ch
      simpa only [hr] using this
    have hch_elem : (label ch)[(label act).length + activeLen]'hidx_ch = nextChar :=
      label_child_getElem hT hact hmem_ch hch hlen_lt
    have hv_eq_c : (label v)[(label act).length + activeLen]'hidx_pos = c := by
      have h1 : (splitLabel ++ [c])[(label act).length + activeLen]'(by
          rw [List.length_append, List.length_singleton, hlen_split]; omega) = c := by
        rw [List.getElem_append_right (by omega)]
        have : (label act).length + activeLen - splitLabel.length = 0 := by omega
        simp [this]
      simpa only [heq] using h1
    exact hnext_ne (hch_elem.symm.trans (hv_eq_ch.symm.trans hv_eq_c))
  have hsplit_substr : ∃ j, j + splitLabel.length ≤ i + 1 ∧
      splitLabel = arrSlice w j (j + splitLabel.length) := by
    obtain ⟨j, hj_le, hj_eq⟩ := hT.label_substr ch hch
    refine ⟨j, by omega, ?_⟩
    have hp1 : splitLabel <+: label ch := by
      rw [hch_lab, STNode.edgeLabel_eq_arrSlice]
      obtain ⟨r, hr⟩ := arrSlice_prefix_of_le w (l := (nodes[ch]'hch).edgeStart) (r₁ := splitPos)
        (r₂ := (nodes[ch]'hch).resolvedEnd (i + 1)) (by dsimp only [splitPos]; omega)
        (by dsimp only [splitPos]; rw [STNode.edgeLen_eq_sub] at hlen_lt; omega)
        (by have := hT.pos_le; omega)
      exact ⟨r, by dsimp only [splitLabel]; rw [List.append_assoc, hr]⟩
    have hp2 : arrSlice w j (j + splitLabel.length) <+: label ch := by
      rw [hj_eq]
      exact arrSlice_prefix_of_le w (by omega) (by omega) (by have := hT.pos_le; omega)
    exact eq_of_prefix_of_prefix_of_length_eq hp1 hp2
      (by rw [arrSlice_length w (by omega) (by have := hT.pos_le; omega)]; omega)
  refine
    { pos_le := hT.pos_le
      root_exists := by rw [hsz]; have := hT.root_exists; omega
      root_edgeStart := by
        by_cases ha0 : act = 0
        · simp only [← ha0, hget_act, actNd', STNode.setChild_edgeStart]
          simp only [ha0]; exact hT.root_edgeStart
        · rw [hget_other 0 hT.root_exists (Ne.symm ha0) (Ne.symm hch_ne0)]
          exact hT.root_edgeStart
      root_edgeEnd := by
        by_cases ha0 : act = 0
        · simp only [← ha0, hget_act, actNd', STNode.setChild_edgeEnd]
          simp only [ha0]; exact hT.root_edgeEnd
        · rw [hget_other 0 hT.root_exists (Ne.symm ha0) (Ne.symm hch_ne0)]
          exact hT.root_edgeEnd
      root_suffixLink := by
        by_cases ha0 : act = 0
        · simp only [← ha0, hget_act, actNd', STNode.setChild_suffixLink]
          simp only [ha0]; exact hT.root_suffixLink
        · rw [hget_other 0 hT.root_exists (Ne.symm ha0) (Ne.symm hch_ne0)]
          exact hT.root_suffixLink
      root_label := by rw [hlab_old 0 hT.root_exists, hT.root_label]
      children_keys_nodup := fun v hv ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hget_leaf]; simp [leafNd]
        · by_cases hvs : v = splitId
          · subst hvs; rw [hget_split]; simp [splitNd, nextChar, splitPos, c, hnext_ne]
          · have hv' : v < nodes.size := by rw [hsz] at hv; omega
            by_cases hva : v = act
            · subst hva; rw [hget_act]
              exact nodup_map_fst_updateChildList edgeChar splitId (hT.children_keys_nodup v hact)
            · by_cases hvc : v = ch
              · subst hvc; rw [hget_ch]; exact hT.children_keys_nodup v hch
              · rw [hget_other v hv' hva hvc]; exact hT.children_keys_nodup v hv'
      child_valid := fun v hv a u hmem ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hget_leaf] at hmem; simp [leafNd] at hmem
        · by_cases hvs : v = splitId
          · subst hvs
            rw [hget_split] at hmem
            simp only [splitNd, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
            rcases hmem with ⟨ha_eq, hu_eq⟩ | ⟨ha_eq, hu_eq⟩
            · subst ha_eq; subst hu_eq
              have hch_res :
                  chNd'.resolvedEnd (i + 1) = (nodes[u]'hch).resolvedEnd (i + 1) :=
                STNode.resolvedEnd_congr (nd₁ := chNd') (nd₂ := nodes[u]'hch) rfl (i + 1)
              refine ⟨by rw [hsz]; omega, hch_ne0, ?_, ?_, ?_, ?_⟩
              · rw [hget_ch, hch_res]
                dsimp only [chNd', splitPos]
                rw [STNode.edgeLen_eq_sub] at hlen_lt
                omega
              · rw [hget_ch, hch_res]
                exact hch_en_le
              · rw [hget_ch]; dsimp only [chNd', splitPos, nextChar]
                exact Array.getElem?_eq_getElem (by omega)
              · rw [hget_ch, hlab_old u hch, hlab_split, STNode.edgeLabel_eq_arrSlice, hch_res]
                dsimp only [chNd', splitLabel, splitPos]
                rw [List.append_assoc, arrSlice_append w (by omega)
                  (by rw [STNode.edgeLen_eq_sub] at hlen_lt; omega)
                  (by have := hT.pos_le; omega), ← STNode.edgeLabel_eq_arrSlice]
                exact hch_lab
            · subst ha_eq; subst hu_eq
              refine ⟨by rw [hsz]; omega, by have := hT.root_exists; omega, ?_, ?_, ?_, ?_⟩
              · rw [hget_leaf]; simp [leafNd]
              · rw [hget_leaf]; simp [leafNd]
              · rw [hget_leaf]; exact Array.getElem?_eq_getElem hi
              · rw [hget_leaf, hlab_leaf, hlab_split, STNode.edgeLabel_eq_arrSlice]
                simp only [leafNd, STNode.resolvedEnd_mk_none]
                have hsing : arrSlice w i (i + 1) = [c] := by
                  apply List.ext_getElem
                  · rw [arrSlice_length w (by omega) (by omega)]; simp
                  · intro k hk1 hk2
                    have hk0 : k = 0 := by simp at hk2; omega
                    subst hk0
                    rw [arrSlice_getElem w hk1 (by omega)]; simp [c]
                rw [hsing]
          · have hv' : v < nodes.size := by rw [hsz] at hv; omega
            have hmem_split :
                (v = act ∧ a = edgeChar ∧ u = splitId) ∨
                ((v = act → a ≠ edgeChar) ∧ (a, u) ∈ (nodes[v]'hv').children) := by
              by_cases hva : v = act
              · simp only [hva, hget_act] at hmem
                rcases (hact_ch_iff a u).mp hmem with ⟨rfl, rfl⟩ | ⟨hne, hold⟩
                · exact Or.inl ⟨hva, rfl, rfl⟩
                · exact Or.inr ⟨fun _ ↦ hne, by simp only [hva]; exact hold⟩
              · by_cases hvc : v = ch
                · simp only [hvc, hget_ch] at hmem
                  exact Or.inr ⟨fun h ↦ False.elim (hva h), by simp only [hvc]; exact hmem⟩
                · rw [hget_other v hv' hva hvc] at hmem
                  exact Or.inr ⟨fun h ↦ False.elim (hva h), hmem⟩
            rcases hmem_split with ⟨hva, ha_eq, hu_eq⟩ | ⟨hnot_old, hold⟩
            · subst ha_eq; subst hu_eq
              refine ⟨by rw [hsz]; omega, by have := hT.root_exists; omega, ?_, ?_, ?_, ?_⟩
              · rw [hget_split]; simp [splitNd, splitPos]; omega
              · rw [hget_split]; simp [splitNd, splitPos]; omega
              · rw [hget_split]; exact hch_wc
              · rw [hget_split, hlab_split, hva, hlab_old act hact, STNode.edgeLabel_eq_arrSlice]
                simp only [splitNd, STNode.resolvedEnd_mk_some]
                rfl
            · obtain ⟨hu_lt, hu_ne0, hst_lt, hen_le, hwc, hlab⟩ :=
                hT.child_valid v hv' a u hold
              have hu_ne_ch : u ≠ ch := by
                intro hEq
                subst hEq
                have hp_eq := hT.parent_unique hv' hact hold hmem_ch
                rcases hp_eq with ⟨hva, hae⟩
                exact hnot_old hva hae
              have hu_es_ee :
                  (nodes2[u]'(by rw [hsz]; omega)).edgeStart = (nodes[u]'hu_lt).edgeStart ∧
                  (nodes2[u]'(by rw [hsz]; omega)).edgeEnd = (nodes[u]'hu_lt).edgeEnd := by
                by_cases hua : u = act
                · simp only [hua, hget_act, actNd', STNode.setChild_edgeStart,
                    STNode.setChild_edgeEnd, and_self]
                · rw [hget_other u hu_lt hua hu_ne_ch]; exact ⟨rfl, rfl⟩
              refine ⟨by rw [hsz]; omega, hu_ne0, ?_, ?_, ?_, ?_⟩
              · rw [hu_es_ee.1, STNode.resolvedEnd_congr hu_es_ee.2]; exact hst_lt
              · rw [STNode.resolvedEnd_congr hu_es_ee.2]; exact hen_le
              · rw [hu_es_ee.1]; exact hwc
              · rw [hlab_old u hu_lt, hlab_old v hv',
                  STNode.edgeLabel_congr hu_es_ee.1 hu_es_ee.2]
                exact hlab
      has_parent := fun u hu0 hu ↦ by
        by_cases hul : u = leafId
        · subst hul
          refine ⟨splitId, by rw [hsz]; omega, c, ?_⟩
          rw [hget_split]; simp [splitNd]
        · by_cases hus : u = splitId
          · subst hus
            refine ⟨act, by rw [hsz]; omega, edgeChar, ?_⟩
            rw [hget_act]; exact (hact_ch_iff edgeChar splitId).mpr (Or.inl ⟨rfl, rfl⟩)
          · have hu' : u < nodes.size := by rw [hsz] at hu; omega
            by_cases huc : u = ch
            · subst huc
              refine ⟨splitId, by rw [hsz]; omega, nextChar, ?_⟩
              rw [hget_split]; simp [splitNd]
            · obtain ⟨p, hp, a, ha⟩ := hT.has_parent u hu0 hu'
              refine ⟨p, by rw [hsz]; omega, a, ?_⟩
              by_cases hpa : p = act
              · simp only [hpa, hget_act]
                have ha' : (a, u) ∈ (nodes[act]'hact).children := by simp only [← hpa]; exact ha
                refine (hact_ch_iff a u).mpr (Or.inr ⟨?_, ha'⟩)
                rintro rfl
                exact huc (eq_of_mem_children_fst_eq (hT.children_keys_nodup act hact)
                  ha' hmem_ch)
              · by_cases hpc : p = ch
                · simp only [hpc, hget_ch, chNd']; simp only [← hpc]; exact ha
                · rw [hget_other p hp hpa hpc]; exact ha
      leaf_iff_open := fun v hv hv0 ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hget_leaf]; simp [leafNd]
        · by_cases hvs : v = splitId
          · subst hvs; rw [hget_split]; simp [splitNd]
          · have hv' : v < nodes.size := by rw [hsz] at hv; omega
            by_cases hva : v = act
            · subst hva
              rw [hget_act]
              have hne1 : actNd'.children ≠ [] := updateChildList_ne_nil edgeChar splitId _
              have hne2 : (nodes[v]'hact).children ≠ [] := hact_not_leaf hv0
              have hopen := hT.leaf_iff_open v hact hv0
              have hne_end : actNd'.edgeEnd ≠ none := fun h ↦ hne2 (hopen.mpr h)
              simp [hne1, hne_end]
            · by_cases hvc : v = ch
              · subst hvc; rw [hget_ch]; exact hT.leaf_iff_open v hch hv0
              · rw [hget_other v hv' hva hvc]; exact hT.leaf_iff_open v hv' hv0
      internal_branching := fun v hv hv0 hne ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hget_leaf] at hne; simp [leafNd] at hne
        · by_cases hvs : v = splitId
          · subst hvs; rw [hget_split]; simp [splitNd]
          · have hv' : v < nodes.size := by rw [hsz] at hv; omega
            by_cases hva : v = act
            · subst hva
              rw [hget_act]
              exact le_trans (hT.internal_branching v hact hv0 (hact_not_leaf hv0))
                (length_le_length_updateChildList edgeChar splitId _)
            · by_cases hvc : v = ch
              · subst hvc; rw [hget_ch] at hne ⊢
                exact hT.internal_branching v hch hv0 hne
              · rw [hget_other v hv' hva hvc] at hne ⊢
                exact hT.internal_branching v hv' hv0 hne
      label_substr := fun v hv ↦ by
        by_cases hvl : v = leafId
        · subst hvl; rw [hlab_leaf]; exact hleaf_substr
        · by_cases hvs : v = splitId
          · subst hvs; rw [hlab_split]; exact hsplit_substr
          · have hv' : v < nodes.size := by rw [hsz] at hv; omega
            rw [hlab_old v hv']; exact hT.label_substr v hv'
      label_injective := fun u v hu hv heq ↦ by
        by_cases hul : u = leafId <;> by_cases hvl : v = leafId
        · rw [hul, hvl]
        · subst hul; rw [hlab_leaf] at heq
          by_cases hvs : v = splitId
          · subst hvs; rw [hlab_split] at heq
            have := congrArg List.length heq; simp at this
          · have hv' : v < nodes.size := by rw [hsz] at hv; omega
            rw [hlab_old v hv'] at heq
            exact False.elim (hno_dup_leaf v hv' heq.symm)
        · subst hvl; rw [hlab_leaf] at heq
          by_cases hus : u = splitId
          · subst hus; rw [hlab_split] at heq
            have := congrArg List.length heq; simp at this
          · have hu' : u < nodes.size := by rw [hsz] at hu; omega
            rw [hlab_old u hu'] at heq
            exact False.elim (hno_dup_leaf u hu' heq)
        · by_cases hus : u = splitId <;> by_cases hvs : v = splitId
          · rw [hus, hvs]
          · subst hus; rw [hlab_split] at heq
            have hv' : v < nodes.size := by rw [hsz] at hv; omega
            rw [hlab_old v hv'] at heq
            exact False.elim (hno_dup_split v hv' heq.symm)
          · subst hvs; rw [hlab_split] at heq
            have hu' : u < nodes.size := by rw [hsz] at hu; omega
            rw [hlab_old u hu'] at heq
            exact False.elim (hno_dup_split u hu' heq)
          · have hu' : u < nodes.size := by rw [hsz] at hu; omega
            have hv' : v < nodes.size := by rw [hsz] at hv; omega
            rw [hlab_old u hu', hlab_old v hv'] at heq
            exact hT.label_injective u v hu' hv' heq }

end Rule2Surgery

end Papers.arxiv_2512_16927
