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

public import Papers.arxiv_2512_16927.UkkonenSurgery

/-!
# Correctness and Linear Space Bounds of Ukkonen's Online Suffix Tree Algorithm

End-to-end correctness proof of `ukkonenBuild` (Ukkonen 1995 [14]) for Sections I, II, III.B,
IV.B.2, and V of Xinyu Guan and Shaohua Zhang, *"Optimizing Text Search: A Novel Pattern Matching
Algorithm Based on Ukkonen's Approach"* (`arXiv:2512.16927`).

## Main results

- `ukkonenExtendStep_preserves_innerInv`: preservation of `InnerInv` across Rule 2 (leaf
  attachment and edge splitting with suffix-link wiring) and transition to `PhaseInv` on Rule 3.
- `ukkonenPhase_preserves_phaseInv` and `ukkonenBuildState_phaseInv`: phase-by-phase invariant
  preservation across all online phases.
- `phaseInv_terminated_remainder_zero`: sentinel flush guaranteeing `remainder = 0` at completion.
- `ukkonenBuild_isSuffixTree`: for every text `t : List α`, `ukkonenBuild t` produces a valid
  compressed Suffix Tree satisfying `IsSuffixTree (terminated t).toArray (ukkonenBuild t).nodes`.
- `ukkonenBuild_nodeCount_le`, `ukkonenBuild_nodeCount_terminated_le`, and
  `ukkonenBuild_nodup_nodeCount`: exact linear `O(n)` node count bounds (`≤ 2n + 1` for `t ≠ []`,
  and `= n + 2` when `t.Nodup`).
- `ukkonenBuild_vs_suffixTrie_separation`: exact `O(n)` vs. `Ω(n²)` node-count separation between
  Ukkonen's compressed Suffix Tree and the uncompressed Suffix Trie on duplicate-free texts
  (§IV.B.2).
-/

public section

namespace Papers.arxiv_2512_16927

section StepAndPhaseCorrectness

variable {β : Type*} [DecidableEq β]

/-- One canonicalized extension step `ukkonenExtendStep` either terminates the phase in a valid
`PhaseInv w (i + 1)` state (Rule 3) or advances to a valid `InnerInv` state with `remainder`
decremented by `1` (Rule 2). -/
theorem ukkonenExtendStep_preserves_innerInv {w : Array β} {i : ℕ} (hi : i < w.size)
    {st : UkkonenState β} {lastNew : Option ℕ} {label : ℕ → List β}
    (hI : InnerInv w i st lastNew label) (hrem : 0 < st.remainder) :
    match ukkonenExtendStep w i (w[i]'hi) lastNew (canonize w i st) with
    | .done st' => PhaseInv w (i + 1) st' label
    | .cont nextLast stNext =>
      ∃ label', InnerInv w i stNext nextLast label' ∧ stNext.remainder = st.remainder - 1 := by
  have hcan := canonizeAux_preserves_innerInv st.activeLen hI hrem (le_refl _)
  change InnerInv w i (canonize w i st) lastNew label ∧
      (canonize w i st).nodes = st.nodes ∧
      (canonize w i st).remainder = st.remainder ∧
      (0 < (canonize w i st).activeLen →
        ∃ (c : β) (ch : ℕ) (hch : ch < (canonize w i st).nodes.size)
          (hact' : (canonize w i st).activeNode < (canonize w i st).nodes.size),
          w[i - (canonize w i st).activeLen]? = some c ∧
          (c, ch) ∈ ((canonize w i st).nodes[(canonize w i st).activeNode]'hact').children ∧
          (canonize w i st).activeLen < ((canonize w i st).nodes[ch]'hch).edgeLen (i + 1) ∧
          ((canonize w i st).nodes[ch]'hch).edgeStart + (canonize w i st).activeLen < i ∧
          label (canonize w i st).activeNode ++
              arrSlice w ((canonize w i st).nodes[ch]'hch).edgeStart
                (((canonize w i st).nodes[ch]'hch).edgeStart + (canonize w i st).activeLen) =
            arrSlice w (i + 1 - (canonize w i st).remainder) i) at hcan
  set st1 := canonize w i st
  obtain ⟨hI1, _, hrem1_eq, hcanon_pos⟩ := hcan
  have hrem1 : 0 < st1.remainder := by omega
  have hact1 : st1.activeNode < st1.nodes.size := hI1.active_lt
  have hrem1_le : st1.remainder ≤ i + 1 := hI1.rem_le
  have hdep1 : (label st1.activeNode).length + st1.activeLen = st1.remainder - 1 :=
    hI1.active_depth hrem1
  have hpath1 : label st1.activeNode ++ arrSlice w (i - st1.activeLen) i =
      arrSlice w (i + 1 - st1.remainder) i := hI1.active_path hrem1
  have hno0 : lastNew ≠ some 0 := by
    intro h0
    rw [h0] at hI1
    obtain ⟨_, _, hpos, _⟩ := hI1.lastNew_inv
    omega
  by_cases hlen0 : st1.activeLen = 0
  · have hlab_act_eq : label st1.activeNode = arrSlice w (i + 1 - st1.remainder) i := by
      have hp := hpath1
      rw [hlen0, Nat.sub_zero, arrSlice_self, List.append_nil] at hp
      exact hp
    have hlast_match : ∀ prev, lastNew = some prev →
        (label prev).tail = label st1.activeNode := by
      intro prev hprev
      rw [hprev] at hI1
      obtain ⟨_, _, _, _, htail, _⟩ := hI1.lastNew_inv
      exact htail.trans hlab_act_eq.symm
    cases hlook : (st1.nodes[st1.activeNode]'hact1).lookupChild (w[i]'hi) with
    | some ch =>
      rw [ukkonenExtendStep_zero_some hact1 hlen0 hlook]
      dsimp only
      have hmem : (w[i]'hi, ch) ∈ (st1.nodes[st1.activeNode]'hact1).children :=
        (STNode.lookupChild_eq_some_iff
          (hI1.valid.children_keys_nodup st1.activeNode hact1)).mp hlook
      obtain ⟨hch_lt, _, hst_lt, hen_le, hwc, hlab_ch⟩ :=
        hI1.valid.child_valid st1.activeNode hact1 (w[i]'hi) ch hmem
      have hwc' : w[(st1.nodes[ch]'hch_lt).edgeStart]'(by omega) = w[i]'hi := by
        rw [Array.getElem?_eq_getElem (by omega)] at hwc
        exact Option.some.inj hwc
      have hpref_ch : arrSlice w (i + 1 - st1.remainder) (i + 1) <+: label ch := by
        rw [arrSlice_append_singleton w (by omega) hi, ← hlab_act_eq, hlab_ch,
          STNode.edgeLabel_eq_arrSlice, arrSlice_cons w (by omega) (by omega), hwc']
        exact ⟨arrSlice w ((st1.nodes[ch]'hch_lt).edgeStart + 1)
          ((st1.nodes[ch]'hch_lt).resolvedEnd (i + 1)), by simp⟩
      have hphase := innerInv_rule3_to_phaseInv hI1 hrem1 ch hch_lt hpref_ch hlast_match
      simpa only [hlen0, Nat.zero_add] using hphase
    | none =>
      rw [ukkonenExtendStep_zero_none hact1 hlen0 hlook]
      dsimp only
      set c := w[i]'hi
      set leafId := st1.nodes.size
      set leafNd : STNode β := ⟨i, none, 0, []⟩
      set actNd' := (st1.nodes[st1.activeNode]'hact1).setChild c leafId
      set nodes1 := (st1.nodes.set st1.activeNode actNd' hact1).push leafNd
      set nodes2 := setSuffixLink nodes1 lastNew st1.activeNode
      set label' : ℕ → List β :=
        fun v ↦ if v = leafId then label st1.activeNode ++ [c] else label v
      have hleaf_eq : label st1.activeNode ++ [c] =
          arrSlice w (i + 1 - st1.remainder) (i + 1) := by
        rw [hlab_act_eq, arrSlice_append_singleton w (by omega) hi]
      have hleaf_substr : ∃ j, j + (label st1.activeNode ++ [c]).length ≤ i + 1 ∧
          label st1.activeNode ++ [c] =
            arrSlice w j (j + (label st1.activeNode ++ [c]).length) := by
        refine ⟨i + 1 - st1.remainder, ?_, ?_⟩
        · rw [hleaf_eq, arrSlice_length w (by omega) (by omega)]; omega
        · rw [hleaf_eq, arrSlice_length w (by omega) (by omega)]
          congr 1; omega
      have hvalid1 : ValidTreeAt w (i + 1) nodes1 label' :=
        validTreeAt_addLeaf hI1.valid hi hact1 (activeNode_not_leaf hI1 hrem1) hlook hleaf_substr
      have hvalid2 : ValidTreeAt w (i + 1) nodes2 label' :=
        validTreeAt_setSuffixLink hvalid1 lastNew st1.activeNode hno0
      have hsz1 : nodes1.size = st1.nodes.size + 1 := by simp [nodes1]
      have hsz2 : nodes2.size = st1.nodes.size + 1 := by
        rw [size_setSuffixLink, hsz1]
      have hlab_old : ∀ v < st1.nodes.size, label' v = label v := fun v hv ↦ by
        have : v ≠ leafId := by omega
        simp [label', this]
      have hlab_leaf : label' leafId = arrSlice w (i + 1 - st1.remainder) (i + 1) := by
        simp [label', hleaf_eq]
      have hget1_leaf : nodes1[leafId]'(by rw [hsz1]; omega) = leafNd :=
        getElem_push_set_end st1.nodes st1.activeNode hact1 actNd' leafNd
      have hget1_act : nodes1[st1.activeNode]'(by rw [hsz1]; omega) = actNd' := by
        have h1 : nodes1[st1.activeNode]'(by rw [hsz1]; omega) =
            (st1.nodes.set st1.activeNode actNd' hact1)[st1.activeNode]'(by
              rw [Array.size_set]; exact hact1) :=
          Array.getElem_push_lt (h := by rw [Array.size_set]; exact hact1)
        rw [h1, Array.getElem_set_self]
      have hget1_other : ∀ (v : ℕ) (hv : v < st1.nodes.size), v ≠ st1.activeNode →
          nodes1[v]'(by rw [hsz1]; omega) = st1.nodes[v]'hv := by
        intro v hv hne
        have h1 : nodes1[v]'(by rw [hsz1]; omega) =
            (st1.nodes.set st1.activeNode actNd' hact1)[v]'(by simp [hv]) :=
          Array.getElem_push_lt (h := by simp [hv])
        rw [h1]
        exact Array.getElem_set_ne hact1 hv (Ne.symm hne)
      have hnext_lt : (if st1.activeNode = 0 then 0 else
          (st1.nodes[st1.activeNode]'hact1).suffixLink) < nodes2.size := by
        split_ifs with h0
        · rw [hsz2]; have := hI1.valid.root_exists; omega
        · have hne_ln := lastNew_ne_activeNode hI1 hrem1
          have hne_ch := activeNode_not_leaf hI1 hrem1 (by omega)
          obtain ⟨hu, _⟩ := hI1.suffixLink_valid st1.activeNode hact1 (by omega) hne_ch hne_ln
          rw [hsz2]; omega
      have hnext_lab : 0 < st1.remainder - 1 →
          label' (if st1.activeNode = 0 then 0 else
            (st1.nodes[st1.activeNode]'hact1).suffixLink) =
            arrSlice w (i + 1 - (st1.remainder - 1)) i := by
        intro hrem_next
        have hact_ne0 : st1.activeNode ≠ 0 := by
          intro h0
          rw [h0, hI1.valid.root_label, List.length_nil] at hdep1
          omega
        simp only [hact_ne0, ↓reduceIte]
        have hne_ln := lastNew_ne_activeNode hI1 hrem1
        have hne_ch := activeNode_not_leaf hI1 hrem1 (by omega)
        obtain ⟨hu, hlink⟩ := hI1.suffixLink_valid st1.activeNode hact1 (by omega) hne_ch hne_ln
        rw [hlab_old _ hu, hlink, hlab_act_eq, arrSlice_tail_eq w (by omega) (by omega)]
        congr 1; omega
      refine ⟨label', ?_, by exact congrArg (· - 1) hrem1_eq⟩
      refine
        { hi := hi
          valid := hvalid2
          rem_le := by dsimp only; omega
          leaf_is_suffix := fun v hv hv0 hleaf ↦ by
            have hv1 : v < nodes1.size := by dsimp only at hv; omega
            have hf := getElem_setSuffixLink_fields nodes1 lastNew st1.activeNode v hv1
            dsimp only at hleaf
            rw [hf.2.2.1] at hleaf
            by_cases hvl : v = leafId
            · subst hvl
              rw [hlab_leaf]
              refine ⟨?_, ?_⟩
              · rw [arrSlice_length w (by omega) (by omega)]; dsimp only; omega
              · rw [arrSlice_length w (by omega) (by omega)]; congr 1; omega
            · have hv' : v < st1.nodes.size := by rw [hsz1] at hv1; omega
              have hva : v ≠ st1.activeNode := by
                intro hEq; subst hEq
                rw [hget1_act] at hleaf
                exact updateChildList_ne_nil c leafId _ hleaf
              rw [hget1_other v hv' hva] at hleaf
              obtain ⟨hjl, hlsuf⟩ := hI1.leaf_is_suffix v hv' hv0 hleaf
              rw [hlab_old v hv']
              exact ⟨by dsimp only; omega, hlsuf⟩
          suffix_has_leaf := fun j hj ↦ by
            dsimp only at hj
            by_cases hlt : j < i + 1 - st1.remainder
            · obtain ⟨v, hv, hv0, hleaf, hlab⟩ := hI1.suffix_has_leaf j hlt
              have hv1 : v < nodes1.size := by rw [hsz1]; omega
              have hva : v ≠ st1.activeNode := by
                intro hEq; subst hEq
                exact activeNode_not_leaf hI1 hrem1 hv0 hleaf
              have hf := getElem_setSuffixLink_fields nodes1 lastNew st1.activeNode v hv1
              refine ⟨v, by dsimp only; rw [hsz2]; omega, hv0, ?_, ?_⟩
              · dsimp only; rw [hf.2.2.1, hget1_other v hv hva]; exact hleaf
              · rw [hlab_old v hv]; exact hlab
            · have hj_eq : j = i + 1 - st1.remainder := by omega
              subst hj_eq
              have hlf1 : leafId < nodes1.size := by rw [hsz1]; omega
              have hf := getElem_setSuffixLink_fields nodes1 lastNew st1.activeNode leafId hlf1
              refine ⟨leafId, by dsimp only; rw [hsz2]; omega, hI1.valid.root_exists, ?_, hlab_leaf⟩
              dsimp only; rw [hf.2.2.1, hget1_leaf]
          old_suffixes_present := fun j hj ↦ by
            obtain ⟨v, hv, hpref⟩ := hI1.old_suffixes_present j hj
            exact ⟨v, by dsimp only; rw [hsz2]; omega, by rw [hlab_old v hv]; exact hpref⟩
          internal_old := fun v hv hne ↦ by
            have hv1 : v < nodes1.size := by dsimp only at hv; omega
            have hf := getElem_setSuffixLink_fields nodes1 lastNew st1.activeNode v hv1
            dsimp only at hne ⊢
            rw [hf.2.2.1] at hne
            have hvl : v ≠ leafId := by
              intro hEq; subst hEq; rw [hget1_leaf] at hne; exact hne rfl
            have hv' : v < st1.nodes.size := by rw [hsz1] at hv1; omega
            rw [hlab_old v hv']
            have hres_eq : (nodes2[v]'(by rw [hsz2]; omega)).resolvedEnd (i + 1) =
                (st1.nodes[v]'hv').resolvedEnd (i + 1) := by
              apply STNode.resolvedEnd_congr
              rw [hf.2.1]
              by_cases hva : v = st1.activeNode
              · simp only [hva, hget1_act, actNd', STNode.setChild_edgeEnd]
              · rw [hget1_other v hv' hva]
            rw [hres_eq]
            by_cases hva : v = st1.activeNode
            · subst hva
              by_cases h0 : st1.activeNode = 0
              · rw [STNode.resolvedEnd_some (by simp only [h0]; exact hI1.valid.root_edgeEnd)]
                simp only [h0, hI1.valid.root_label]
                exact ⟨Nat.zero_le _, 0, by simp⟩
              · exact hI1.internal_old st1.activeNode hact1
                  (activeNode_not_leaf hI1 hrem1 (by omega))
            · rw [hget1_other v hv' hva] at hne
              exact hI1.internal_old v hv' hne
          active_lt := hnext_lt
          active_depth := fun hrem_next ↦ by
            dsimp only at hrem_next ⊢
            rw [hnext_lab hrem_next, arrSlice_length w (by omega) (by omega)]
            omega
          active_path := fun hrem_next ↦ by
            dsimp only at hrem_next ⊢
            rw [hnext_lab hrem_next, hlen0, Nat.sub_zero, arrSlice_self, List.append_nil]
          active_zero := fun hrem0 ↦ by
            dsimp only at hrem0 ⊢
            have hact0 : st1.activeNode = 0 := by
              have hlen_zero : (label st1.activeNode).length = 0 := by omega
              have hnil : label st1.activeNode = label 0 := by
                rw [hI1.valid.root_label]
                exact List.eq_nil_of_length_eq_zero hlen_zero
              exact hI1.valid.label_injective st1.activeNode 0 hact1 hI1.valid.root_exists hnil
            simp [hact0, hlen0]
          suffixLink_valid := fun v hv hv0 hne _ ↦ by
            have hv1 : v < nodes1.size := by dsimp only at hv; omega
            have hf := getElem_setSuffixLink_fields nodes1 lastNew st1.activeNode v hv1
            dsimp only at hne ⊢
            rw [hf.2.2.1] at hne
            have hvl : v ≠ leafId := by
              intro hEq; subst hEq; rw [hget1_leaf] at hne; exact hne rfl
            have hv' : v < st1.nodes.size := by rw [hsz1] at hv1; omega
            rw [hf.2.2.2]
            by_cases hln : lastNew = some v
            · simp only [hln, ↓reduceIte]
              refine ⟨by rw [hsz2]; omega, ?_⟩
              rw [hlab_old st1.activeNode hact1, hlab_old v hv']
              exact (hlast_match v hln).symm
            · simp only [hln, ↓reduceIte]
              have hne_old : (st1.nodes[v]'hv').children ≠ [] := by
                by_cases hva : v = st1.activeNode
                · subst hva; exact activeNode_not_leaf hI1 hrem1 hv0
                · rw [hget1_other v hv' hva] at hne; exact hne
              have hsl_eq : (nodes1[v]'hv1).suffixLink = (st1.nodes[v]'hv').suffixLink := by
                by_cases hva : v = st1.activeNode
                · simp only [hva, hget1_act, actNd', STNode.setChild_suffixLink]
                · rw [hget1_other v hv' hva]
              rw [hsl_eq]
              obtain ⟨hu, hlink⟩ := hI1.suffixLink_valid v hv' hv0 hne_old hln
              refine ⟨by rw [hsz2]; omega, ?_⟩
              rw [hlab_old _ hu, hlab_old v hv']
              exact hlink
          lastNew_inv := trivial }
  · have hlen_pos : 0 < st1.activeLen := by omega
    obtain ⟨edgeChar, ch, hch, _, hw_edge, hmem_ch, hlt_edge, hsplit_lt_i, hslice_eq⟩ :=
      hcanon_pos hlen_pos
    have hlook_edge : (st1.nodes[st1.activeNode]'hact1).lookupChild edgeChar = some ch :=
      (STNode.lookupChild_eq_some_iff
        (hI1.valid.children_keys_nodup st1.activeNode hact1)).mpr hmem_ch
    have hw_next : w[(st1.nodes[ch]'hch).edgeStart + st1.activeLen]? =
        some (w[(st1.nodes[ch]'hch).edgeStart + st1.activeLen]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    set splitPos := (st1.nodes[ch]'hch).edgeStart + st1.activeLen
    set nextChar := w[splitPos]'(by omega)
    by_cases hnext_eq : nextChar = w[i]'hi
    · rw [ukkonenExtendStep_pos_match hact1 hlen0 hw_edge hlook_edge hch
        (by rw [hw_next, hnext_eq])]
      dsimp only
      have hlast_none : lastNew = none := by
        cases hln : lastNew with
        | none => rfl
        | some prev =>
          rw [hln] at hI1
          exact False.elim (nextChar_ne_cur_of_lastNew_some hI1 hrem1 hlen_pos hch hmem_ch
            hlt_edge hsplit_lt_i hslice_eq hnext_eq)
      have hpref_ch : arrSlice w (i + 1 - st1.remainder) (i + 1) <+: label ch := by
        rw [arrSlice_append_singleton w (by omega) hi, ← hslice_eq, ← hnext_eq]
        obtain ⟨_, _, hst_lt, hen_le, _, hlab_ch⟩ :=
          hI1.valid.child_valid st1.activeNode hact1 edgeChar ch hmem_ch
        rw [hlab_ch, List.append_assoc, STNode.edgeLabel_eq_arrSlice]
        dsimp only [nextChar, splitPos]
        rw [← arrSlice_append_singleton w (by omega) (by omega)]
        obtain ⟨r, hr⟩ := arrSlice_prefix_of_le w
          (l := (st1.nodes[ch]'hch).edgeStart)
          (r₁ := (st1.nodes[ch]'hch).edgeStart + st1.activeLen + 1)
          (r₂ := (st1.nodes[ch]'hch).resolvedEnd (i + 1)) (by omega)
          (by rw [STNode.edgeLen_eq_sub] at hlt_edge; omega) (by omega)
        exact ⟨r, by rw [List.append_assoc, hr]⟩
      exact innerInv_rule3_to_phaseInv hI1 hrem1 ch hch hpref_ch
        (fun prev hprev ↦ by rw [hlast_none] at hprev; simp at hprev)
    · rw [ukkonenExtendStep_pos_split hact1 hlen0 hw_edge hlook_edge hch hw_next hnext_eq]
      dsimp only
      set c := w[i]'hi
      set splitId := st1.nodes.size
      set leafId := st1.nodes.size + 1
      set chNd' : STNode β := { st1.nodes[ch]'hch with edgeStart := splitPos }
      set leafNd : STNode β := ⟨i, none, 0, []⟩
      set splitNd : STNode β :=
        ⟨(st1.nodes[ch]'hch).edgeStart, some splitPos, 0, [(nextChar, ch), (c, leafId)]⟩
      set actNd' := (st1.nodes[st1.activeNode]'hact1).setChild edgeChar splitId
      set nodes1 := st1.nodes.set st1.activeNode actNd' hact1
      have hch1 : ch < nodes1.size := by simpa [nodes1] using hch
      set nodes2 := ((nodes1.set ch chNd' hch1).push splitNd).push leafNd
      set nodes3 := setSuffixLink nodes2 lastNew splitId
      set splitLabel := label st1.activeNode ++ arrSlice w (st1.nodes[ch]'hch).edgeStart splitPos
      set label' : ℕ → List β := fun v ↦
        if v = splitId then splitLabel else if v = leafId then splitLabel ++ [c] else label v
      have hleaf_eq : splitLabel ++ [c] = arrSlice w (i + 1 - st1.remainder) (i + 1) := by
        rw [hslice_eq, arrSlice_append_singleton w (by omega) hi]
      have hleaf_substr : ∃ j, j + (splitLabel ++ [c]).length ≤ i + 1 ∧
          splitLabel ++ [c] = arrSlice w j (j + (splitLabel ++ [c]).length) := by
        refine ⟨i + 1 - st1.remainder, ?_, ?_⟩
        · rw [hleaf_eq, arrSlice_length w (by omega) (by omega)]; omega
        · rw [hleaf_eq, arrSlice_length w (by omega) (by omega)]; congr 1; omega
      have hvalid2 : ValidTreeAt w (i + 1) nodes2 label' :=
        validTreeAt_splitEdge hI1.valid hi hact1 hch (activeNode_not_leaf hI1 hrem1)
          hmem_ch hlen_pos hlt_edge hsplit_lt_i hnext_eq hleaf_substr
      have hvalid3 : ValidTreeAt w (i + 1) nodes3 label' :=
        validTreeAt_setSuffixLink hvalid2 lastNew splitId hno0
      obtain ⟨_, hch_ne0, hch_st_lt, hch_en_le, _, hch_lab⟩ :=
        hI1.valid.child_valid st1.activeNode hact1 edgeChar ch hmem_ch
      have hch_ne_act : ch ≠ st1.activeNode := by
        have hlt := hI1.valid.label_length_lt_of_child hact1 hmem_ch
        intro hEq; rw [hEq] at hlt; omega
      have hsz2 : nodes2.size = st1.nodes.size + 2 := by simp [nodes2, nodes1]
      have hsz3 : nodes3.size = st1.nodes.size + 2 := by rw [size_setSuffixLink, hsz2]
      have hlab_old : ∀ v < st1.nodes.size, label' v = label v := fun v hv ↦ by
        have h1 : v ≠ splitId := by omega
        have h2 : v ≠ leafId := by omega
        simp [label', h1, h2]
      have hlab_split : label' splitId = arrSlice w (i + 1 - st1.remainder) i := by
        simp [label', splitLabel, hslice_eq]
      have hlab_leaf : label' leafId = arrSlice w (i + 1 - st1.remainder) (i + 1) := by
        have : leafId ≠ splitId := by omega
        simp [label', this, hleaf_eq]
      have hget2_leaf : nodes2[leafId]'(by rw [hsz2]; omega) = leafNd := by
        simp [nodes2, nodes1, leafId, Array.getElem_push]
      have hget2_split : nodes2[splitId]'(by rw [hsz2]; omega) = splitNd := by
        have h1 : nodes2[splitId]'(by rw [hsz2]; omega) =
            ((nodes1.set ch chNd' hch1).push splitNd)[splitId]'(by simp [nodes1, splitId]) :=
          Array.getElem_push_lt (h := by simp [nodes1, splitId])
        rw [h1]; simp [nodes1, splitId, Array.getElem_push]
      have hget2_ch : nodes2[ch]'(by rw [hsz2]; omega) = chNd' := by
        have h1 : nodes2[ch]'(by rw [hsz2]; omega) =
            ((nodes1.set ch chNd' hch1).push splitNd)[ch]'(by simp [nodes1]; omega) :=
          Array.getElem_push_lt (h := by simp [nodes1]; omega)
        have h2 : ((nodes1.set ch chNd' hch1).push splitNd)[ch]'(by simp [nodes1]; omega) =
            (nodes1.set ch chNd' hch1)[ch]'(by simp [hch1]) :=
          Array.getElem_push_lt (h := by simp [hch1])
        rw [h1, h2, Array.getElem_set_self]
      have hget2_act : nodes2[st1.activeNode]'(by rw [hsz2]; omega) = actNd' := by
        have hact_n1 : st1.activeNode < nodes1.size := by
          simp only [nodes1, Array.size_set]; exact hact1
        have h1 : nodes2[st1.activeNode]'(by rw [hsz2]; omega) =
            ((nodes1.set ch chNd' hch1).push splitNd)[st1.activeNode]'(by
              simp only [Array.size_push, Array.size_set]; omega) :=
          Array.getElem_push_lt (h := by simp only [Array.size_push, Array.size_set]; omega)
        have h2 :
            ((nodes1.set ch chNd' hch1).push splitNd)[st1.activeNode]'(by
              simp only [Array.size_push, Array.size_set]; omega) =
            (nodes1.set ch chNd' hch1)[st1.activeNode]'(by rw [Array.size_set]; exact hact_n1) :=
          Array.getElem_push_lt (h := by rw [Array.size_set]; exact hact_n1)
        rw [h1, h2, Array.getElem_set_ne hch1 hact_n1 hch_ne_act]
        simp [nodes1]
      have hget2_other : ∀ (v : ℕ) (hv : v < st1.nodes.size), v ≠ st1.activeNode → v ≠ ch →
          nodes2[v]'(by rw [hsz2]; omega) = st1.nodes[v]'hv := by
        intro v hv hva hvc
        have h1 : nodes2[v]'(by rw [hsz2]; omega) =
            ((nodes1.set ch chNd' hch1).push splitNd)[v]'(by simp [nodes1]; omega) :=
          Array.getElem_push_lt (h := by simp [nodes1]; omega)
        have h2 : ((nodes1.set ch chNd' hch1).push splitNd)[v]'(by simp [nodes1]; omega) =
            (nodes1.set ch chNd' hch1)[v]'(by simp [nodes1, hv]) :=
          Array.getElem_push_lt (h := by simp [nodes1, hv])
        rw [h1, h2, Array.getElem_set_ne hch1 (by simp [nodes1, hv]) (Ne.symm hvc)]
        exact Array.getElem_set_ne hact1 hv (Ne.symm hva)
      have hrem_ge2 : 2 ≤ st1.remainder := by omega
      have hsplit_next_occ : ∃ k, k + (label' splitId).length + 1 ≤ i ∧
          arrSlice w k (k + (label' splitId).length + 1) = label' splitId ++ [nextChar] := by
        have hpref_next : label' splitId ++ [nextChar] <+: label ch := by
          rw [hlab_split, ← hslice_eq, hch_lab, List.append_assoc, STNode.edgeLabel_eq_arrSlice]
          dsimp only [nextChar, splitPos]
          rw [← arrSlice_append_singleton w (by omega) (by omega)]
          obtain ⟨r, hr⟩ := arrSlice_prefix_of_le w
            (l := (st1.nodes[ch]'hch).edgeStart)
            (r₁ := (st1.nodes[ch]'hch).edgeStart + st1.activeLen + 1)
            (r₂ := (st1.nodes[ch]'hch).resolvedEnd (i + 1)) (by omega)
            (by rw [STNode.edgeLen_eq_sub] at hlt_edge; omega) (by omega)
          exact ⟨r, by rw [List.append_assoc, hr]⟩
        have hlen_sp : (label' splitId).length = st1.remainder - 1 := by
          rw [hlab_split, arrSlice_length w (by omega) (by omega)]; omega
        by_cases hch_leaf : (st1.nodes[ch]'hch).children = []
        · obtain ⟨hjl, hlsuf⟩ := hI1.leaf_is_suffix ch hch (by omega) hch_leaf
          set jch := (i + 1) - (label ch).length
          refine ⟨jch, by omega, ?_⟩
          have hp2 : arrSlice w jch (jch + (label' splitId).length + 1) <+: label ch := by
            rw [hlsuf]
            exact arrSlice_prefix_of_le w (by omega) (by omega) (by omega)
          exact eq_of_prefix_of_prefix_of_length_eq hp2 hpref_next (by
            rw [arrSlice_length w (by omega) (by omega), List.length_append, List.length_singleton]
            omega)
        · obtain ⟨_, k, hk_le, hk_eq⟩ := hI1.internal_old ch hch hch_leaf
          have hlen_le_ch := hpref_next.length_le
          rw [List.length_append, List.length_singleton] at hlen_le_ch
          refine ⟨k, by omega, ?_⟩
          have hp2 : arrSlice w k (k + (label' splitId).length + 1) <+: label ch := by
            rw [hk_eq]
            exact arrSlice_prefix_of_le w (by omega) (by omega) (by omega)
          exact eq_of_prefix_of_prefix_of_length_eq hp2 hpref_next (by
            rw [arrSlice_length w (by omega) (by omega), List.length_append, List.length_singleton]
            omega)
      refine ⟨label', ?_, by exact congrArg (· - 1) hrem1_eq⟩
      refine
        { hi := hi
          valid := hvalid3
          rem_le := by dsimp only; omega
          leaf_is_suffix := fun v hv hv0 hleaf ↦ by
            have hv2 : v < nodes2.size := by dsimp only at hv; omega
            have hf := getElem_setSuffixLink_fields nodes2 lastNew splitId v hv2
            dsimp only at hleaf
            rw [hf.2.2.1] at hleaf
            by_cases hvl : v = leafId
            · subst hvl; rw [hlab_leaf]
              refine ⟨?_, ?_⟩
              · rw [arrSlice_length w (by omega) (by omega)]; dsimp only; omega
              · rw [arrSlice_length w (by omega) (by omega)]; congr 1; omega
            · have hvs : v ≠ splitId := by
                intro hEq; subst hEq; rw [hget2_split] at hleaf; simp [splitNd] at hleaf
              have hv' : v < st1.nodes.size := by rw [hsz2] at hv2; omega
              have hva : v ≠ st1.activeNode := by
                intro hEq; subst hEq; rw [hget2_act] at hleaf
                exact updateChildList_ne_nil edgeChar splitId _ hleaf
              have hleaf_old : (st1.nodes[v]'hv').children = [] := by
                by_cases hvc : v = ch
                · subst hvc; rw [hget2_ch] at hleaf; exact hleaf
                · rw [hget2_other v hv' hva hvc] at hleaf; exact hleaf
              obtain ⟨hjl, hlsuf⟩ := hI1.leaf_is_suffix v hv' hv0 hleaf_old
              rw [hlab_old v hv']
              exact ⟨by dsimp only; omega, hlsuf⟩
          suffix_has_leaf := fun j hj ↦ by
            dsimp only at hj
            by_cases hlt : j < i + 1 - st1.remainder
            · obtain ⟨v, hv, hv0, hleaf, hlab⟩ := hI1.suffix_has_leaf j hlt
              have hv2 : v < nodes2.size := by rw [hsz2]; omega
              have hva : v ≠ st1.activeNode := by
                intro hEq; subst hEq; exact activeNode_not_leaf hI1 hrem1 hv0 hleaf
              have hf := getElem_setSuffixLink_fields nodes2 lastNew splitId v hv2
              refine ⟨v, by dsimp only; rw [hsz3]; omega, hv0, ?_, ?_⟩
              · dsimp only
                rw [hf.2.2.1]
                by_cases hvc : v = ch
                · subst hvc; rw [hget2_ch]; exact hleaf
                · rw [hget2_other v hv hva hvc]; exact hleaf
              · rw [hlab_old v hv]; exact hlab
            · have hj_eq : j = i + 1 - st1.remainder := by omega
              subst hj_eq
              have hlf2 : leafId < nodes2.size := by rw [hsz2]; omega
              have hf := getElem_setSuffixLink_fields nodes2 lastNew splitId leafId hlf2
              refine ⟨leafId, by dsimp only; rw [hsz3]; omega,
                by have := hI1.valid.root_exists; omega, ?_, hlab_leaf⟩
              dsimp only; rw [hf.2.2.1, hget2_leaf]
          old_suffixes_present := fun j hj ↦ by
            obtain ⟨v, hv, hpref⟩ := hI1.old_suffixes_present j hj
            exact ⟨v, by dsimp only; rw [hsz3]; omega, by rw [hlab_old v hv]; exact hpref⟩
          internal_old := fun v hv hne ↦ by
            have hv2 : v < nodes2.size := by dsimp only at hv; omega
            have hf := getElem_setSuffixLink_fields nodes2 lastNew splitId v hv2
            dsimp only at hne ⊢
            rw [hf.2.2.1] at hne
            have hvl : v ≠ leafId := by
              intro hEq; subst hEq; rw [hget2_leaf] at hne; exact hne rfl
            by_cases hvs : v = splitId
            · subst hvs
              refine ⟨?_, i + 1 - st1.remainder, ?_, ?_⟩
              · rw [STNode.resolvedEnd_congr hf.2.1, hget2_split]
                simp only [splitNd, STNode.resolvedEnd_mk_some, splitPos]
                omega
              · rw [hlab_split, arrSlice_length w (by omega) (by omega)]; omega
              · rw [hlab_split, arrSlice_length w (by omega) (by omega)]; congr 1; omega
            · have hv' : v < st1.nodes.size := by rw [hsz2] at hv2; omega
              rw [hlab_old v hv']
              have hres_eq : (nodes3[v]'(by rw [hsz3]; omega)).resolvedEnd (i + 1) =
                  (st1.nodes[v]'hv').resolvedEnd (i + 1) := by
                apply STNode.resolvedEnd_congr
                rw [hf.2.1]
                by_cases hva : v = st1.activeNode
                · simp only [hva, hget2_act, actNd', STNode.setChild_edgeEnd]
                · by_cases hvc : v = ch
                  · simp only [hvc, hget2_ch, chNd']
                  · rw [hget2_other v hv' hva hvc]
              rw [hres_eq]
              by_cases hva : v = st1.activeNode
              · subst hva
                by_cases h0 : st1.activeNode = 0
                · rw [STNode.resolvedEnd_some (by simp only [h0]; exact hI1.valid.root_edgeEnd)]
                  simp only [h0, hI1.valid.root_label]
                  exact ⟨Nat.zero_le _, 0, by simp⟩
                · exact hI1.internal_old st1.activeNode hact1
                    (activeNode_not_leaf hI1 hrem1 (by omega))
              · by_cases hvc : v = ch
                · subst hvc; rw [hget2_ch] at hne
                  exact hI1.internal_old v hch hne
                · rw [hget2_other v hv' hva hvc] at hne
                  exact hI1.internal_old v hv' hne
          active_lt := by
            dsimp only
            split_ifs with h0
            · rw [hsz3]; have := hI1.valid.root_exists; omega
            · have hne_ln := lastNew_ne_activeNode hI1 hrem1
              have hne_ch := activeNode_not_leaf hI1 hrem1 (by omega)
              obtain ⟨hu, _⟩ := hI1.suffixLink_valid st1.activeNode hact1 (by omega) hne_ch hne_ln
              rw [hsz3]; omega
          active_depth := fun _ ↦ by
            dsimp only
            split_ifs with h0
            · rw [hlab_old 0 hI1.valid.root_exists, hI1.valid.root_label, List.length_nil]
              rw [h0, hI1.valid.root_label, List.length_nil] at hdep1
              omega
            · have hne_ln := lastNew_ne_activeNode hI1 hrem1
              have hne_ch := activeNode_not_leaf hI1 hrem1 (by omega)
              obtain ⟨hu, hlink⟩ :=
                hI1.suffixLink_valid st1.activeNode hact1 (by omega) hne_ch hne_ln
              have hact_len_pos : 0 < (label st1.activeNode).length := by
                obtain ⟨p, hp, a, ha⟩ := hI1.valid.has_parent st1.activeNode (by omega) hact1
                have hlt := hI1.valid.label_length_lt_of_child hp ha
                omega
              rw [hlab_old _ hu, hlink, List.length_tail]
              omega
          active_path := fun _ ↦ by
            dsimp only
            split_ifs with h0
            · rw [hlab_old 0 hI1.valid.root_exists, hI1.valid.root_label, List.nil_append]
              rw [h0, hI1.valid.root_label, List.length_nil] at hdep1
              congr 1; omega
            · have hne_ln := lastNew_ne_activeNode hI1 hrem1
              have hne_ch := activeNode_not_leaf hI1 hrem1 (by omega)
              obtain ⟨hu, hlink⟩ :=
                hI1.suffixLink_valid st1.activeNode hact1 (by omega) hne_ch hne_ln
              have hact_ne_nil : label st1.activeNode ≠ [] := by
                intro hnil
                have hEq : st1.activeNode = 0 :=
                  hI1.valid.label_injective st1.activeNode 0 hact1 hI1.valid.root_exists
                    (hnil.trans hI1.valid.root_label.symm)
                exact h0 hEq
              rw [hlab_old _ hu, hlink]
              have htail_app : (label st1.activeNode).tail ++ arrSlice w (i - st1.activeLen) i =
                  (label st1.activeNode ++ arrSlice w (i - st1.activeLen) i).tail := by
                cases hl : label st1.activeNode with
                | nil => exact False.elim (hact_ne_nil hl)
                | cons x xs => rfl
              rw [htail_app, hpath1, arrSlice_tail_eq w (by omega) (by omega)]
              congr 1; omega
          active_zero := fun hrem0 ↦ by dsimp only at hrem0; omega
          suffixLink_valid := fun v hv hv0 hne hne_sp ↦ by
            have hv2 : v < nodes2.size := by dsimp only at hv; omega
            have hf := getElem_setSuffixLink_fields nodes2 lastNew splitId v hv2
            dsimp only at hne ⊢
            rw [hf.2.2.1] at hne
            have hvl : v ≠ leafId := by
              intro hEq; subst hEq; rw [hget2_leaf] at hne; exact hne rfl
            have hvs : v ≠ splitId := fun hEq ↦ hne_sp (congrArg some hEq.symm)
            have hv' : v < st1.nodes.size := by rw [hsz2] at hv2; omega
            rw [hf.2.2.2]
            by_cases hln : lastNew = some v
            · simp only [hln, ↓reduceIte]
              refine ⟨by rw [hsz3]; omega, ?_⟩
              rw [hlab_split, hlab_old v hv']
              rw [hln] at hI1
              obtain ⟨_, _, _, _, htail, _⟩ := hI1.lastNew_inv
              exact htail.symm
            · simp only [hln, ↓reduceIte]
              have hne_old : (st1.nodes[v]'hv').children ≠ [] := by
                by_cases hva : v = st1.activeNode
                · subst hva; exact activeNode_not_leaf hI1 hrem1 hv0
                · by_cases hvc : v = ch
                  · subst hvc; rw [hget2_ch] at hne; exact hne
                  · rw [hget2_other v hv' hva hvc] at hne; exact hne
              have hsl_eq : (nodes2[v]'hv2).suffixLink = (st1.nodes[v]'hv').suffixLink := by
                by_cases hva : v = st1.activeNode
                · simp only [hva, hget2_act, actNd', STNode.setChild_suffixLink]
                · by_cases hvc : v = ch
                  · simp only [hvc, hget2_ch, chNd']
                  · rw [hget2_other v hv' hva hvc]
              rw [hsl_eq]
              obtain ⟨hu, hlink⟩ := hI1.suffixLink_valid v hv' hv0 hne_old hln
              refine ⟨by rw [hsz3]; omega, ?_⟩
              rw [hlab_old _ hu, hlab_old v hv']
              exact hlink
          lastNew_inv := by
            dsimp only
            refine ⟨by omega, by rw [hsz3]; omega, hI1.valid.root_exists, ?_, ?_,
              nextChar, hnext_eq, hsplit_next_occ⟩
            · have hf := getElem_setSuffixLink_fields nodes2 lastNew splitId splitId
                (by rw [hsz2]; omega)
              rw [hf.2.2.1, hget2_split]
              simp [splitNd]
            · rw [hlab_split, arrSlice_tail_eq w (by omega) (by omega)]
              congr 1; omega }

/-- The structurally recursive inner phase loop `ukkonenPhaseLoopAux` completes any valid `InnerInv`
state with `st.remainder ≤ fuel` into a valid `PhaseInv w (i + 1)` state. -/
theorem ukkonenPhaseLoopAux_preserves_inv {w : Array β} {i : ℕ} (hi : i < w.size) (fuel : ℕ)
    {lastNew : Option ℕ} {st : UkkonenState β} {label : ℕ → List β}
    (hI : InnerInv w i st lastNew label) (hfuel : st.remainder ≤ fuel) :
    ∃ label', PhaseInv w (i + 1) (ukkonenPhaseLoopAux w i (w[i]'hi) fuel lastNew st) label' := by
  induction fuel generalizing lastNew st label with
  | zero =>
    have hrem0 : st.remainder = 0 := by omega
    exact ⟨label, innerInv_zero_to_phaseInv hI hrem0⟩
  | succ f ih =>
    rw [ukkonenPhaseLoopAux_succ]
    by_cases hrem : 0 < st.remainder
    · simp only [hrem, ↓reduceIte]
      have hstep := ukkonenExtendStep_preserves_innerInv hi hI hrem
      cases hres : ukkonenExtendStep w i (w[i]'hi) lastNew (canonize w i st) with
      | done st' =>
        rw [hres] at hstep
        exact ⟨label, hstep⟩
      | cont nextLast stNext =>
        rw [hres] at hstep
        obtain ⟨label1, hI1, hrem_next⟩ := hstep
        exact ih hI1 (by omega)
    · simp only [hrem, ↓reduceIte]
      have hrem0 : st.remainder = 0 := by omega
      exact ⟨label, innerInv_zero_to_phaseInv hI hrem0⟩

/-- One online phase `ukkonenPhase` preserves `PhaseInv`. -/
theorem ukkonenPhase_preserves_phaseInv {w : Array β} {i : ℕ} (hi : i < w.size)
    {st : UkkonenState β} {label : ℕ → List β} (hP : PhaseInv w i st label) :
    ∃ label', PhaseInv w (i + 1) (ukkonenPhase w i (w[i]'hi) st) label' := by
  rw [ukkonenPhase_eq_loopAux]
  exact ukkonenPhaseLoopAux_preserves_inv hi (st.remainder + 1)
    (phaseInv_to_innerInv hi hP) (le_refl _)

/-- Every prefix `k ≤ w.size` processed by `ukkonenBuildAux w k` satisfies `PhaseInv w k`. -/
theorem ukkonenBuildAux_phaseInv (w : Array β) (k : ℕ) (hk : k ≤ w.size) :
    ∃ label, PhaseInv w k (ukkonenBuildAux w k) label := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ [], phaseInv_init w⟩
  | succ k ih =>
    obtain ⟨label, hP⟩ := ih (by omega)
    have hk_lt : k < w.size := by omega
    rw [ukkonenBuildAux_succ, Array.getElem?_eq_getElem hk_lt]
    exact ukkonenPhase_preserves_phaseInv hk_lt hP

/-- After all `w.size` phases, `ukkonenBuildState w` satisfies `PhaseInv w w.size`. -/
theorem ukkonenBuildState_phaseInv (w : Array β) :
    ∃ label, PhaseInv w w.size (ukkonenBuildState w) label :=
  ukkonenBuildAux_phaseInv w w.size (le_refl _)

end StepAndPhaseCorrectness

section SentinelFlush

variable {α : Type*}

/-- Helper: in `(terminated t).toArray`, element `r` equals `none` iff `r = t.length`. -/
private theorem terminated_toArray_getElem_eq_none_iff (t : List α) {r : ℕ}
    (hr : r < (terminated t).toArray.size) :
    (terminated t).toArray[r]'hr = none ↔ r = t.length := by
  rw [List.getElem_toArray]
  exact terminated_getElem_eq_none_iff t (by simpa using hr)

/-- Final sentinel flush: after processing all `t.length + 1` characters of `terminated t`
(ending with the unique sentinel `none`), no implicit suffixes remain (`st.remainder = 0`). -/
theorem phaseInv_terminated_remainder_zero (t : List α) {st : UkkonenState (Option α)}
    {label : ℕ → List (Option α)}
    (hP : PhaseInv (terminated t).toArray (terminated t).toArray.size st label) :
    st.remainder = 0 := by
  have hsz : (terminated t).toArray.size = t.length + 1 := terminated_toArray_size t
  obtain ⟨v, hv, hv_pref⟩ := hP.all_suffixes_present t.length (by omega)
  have hnone_slice : arrSlice (terminated t).toArray t.length (terminated t).toArray.size =
      [none] := by
    have hw_last : (terminated t).toArray[t.length]'(by omega) = none :=
      (terminated_toArray_getElem_eq_none_iff t (by omega)).mpr rfl
    apply List.ext_getElem
    · rw [arrSlice_length _ (by omega) le_rfl, List.length_singleton]; omega
    · intro k hk1 hk2
      have hk0 : k = 0 := by simp at hk2; omega
      subst hk0
      rw [arrSlice_getElem _ hk1 le_rfl]
      simpa only [Nat.add_zero, List.getElem_singleton] using hw_last
  rw [hnone_slice] at hv_pref
  obtain ⟨j, hj_le, hj_eq⟩ := hP.valid.label_substr v hv
  have hv_len_pos : 0 < (label v).length := by
    have := hv_pref.length_le; simp at this; omega
  have hv_head : (label v)[0]'hv_len_pos = none := by
    obtain ⟨r, hr⟩ := hv_pref
    have h1 : ([none] ++ r)[0]'(by simp) = none := rfl
    simpa only [hr] using h1
  have hj_none : (terminated t).toArray[j]'(by omega) = none := by
    have h0 : 0 < (arrSlice (terminated t).toArray j (j + (label v).length)).length := by
      rw [← hj_eq]; exact hv_len_pos
    have hget := arrSlice_getElem (terminated t).toArray h0 hj_le
    simpa only [Nat.add_zero, ← hj_eq, hv_head] using hget.symm
  have hj_eq_len : j = t.length :=
    (terminated_toArray_getElem_eq_none_iff t (by omega)).mp hj_none
  have hv_len1 : (label v).length = 1 := by omega
  have hv_ne0 : 0 < v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    rw [hv0, hP.valid.root_label] at hv_len1
    simp at hv_len1
  have hv_leaf : (st.nodes[v]'hv).children = [] := by
    cases hchs : (st.nodes[v]'hv).children with
    | nil => rfl
    | cons hd rest =>
      rcases hd with ⟨a, ch⟩
      have hmem : (a, ch) ∈ (st.nodes[v]'hv).children := by simp [hchs]
      obtain ⟨hch_lt, _, hst_lt, hen_le, _, hlab_ch⟩ := hP.valid.child_valid v hv a ch hmem
      have hch_len_ge2 : 2 ≤ (label ch).length := by
        have hlt := hP.valid.label_length_lt_of_child hv hmem
        omega
      have hch_head : (label ch)[0]'(by omega) = none := by
        have h1 : (label v ++ (st.nodes[ch]'hch_lt).edgeLabel (terminated t).toArray
            (terminated t).toArray.size)[0]'(by rw [List.length_append]; omega) =
            (label v)[0]'hv_len_pos :=
          List.getElem_append_left hv_len_pos
        simpa only [← hlab_ch, hv_head] using h1
      obtain ⟨j', hj'_le, hj'_eq⟩ := hP.valid.label_substr ch hch_lt
      have hj'_none : (terminated t).toArray[j']'(by omega) = none := by
        have h0 : 0 < (arrSlice (terminated t).toArray j' (j' + (label ch).length)).length := by
          rw [← hj'_eq]; omega
        have hget := arrSlice_getElem (terminated t).toArray h0 hj'_le
        simpa only [Nat.add_zero, ← hj'_eq, hch_head] using hget.symm
      have hj'_eq_len : j' = t.length :=
        (terminated_toArray_getElem_eq_none_iff t (by omega)).mp hj'_none
      omega
  have hlt := (hP.leaf_is_suffix v hv hv_ne0 hv_leaf).1
  omega

end SentinelFlush

section MainCorrectnessAndSpaceBounds

variable {α : Type*} [DecidableEq α]

/-- **Main Ukkonen Correctness Theorem (§I, §II [14], §III.B, §V):**
For every text `t : List α`, `ukkonenBuild t` produces a valid compressed Suffix Tree for the
sentinel-terminated text `(terminated t).toArray`. -/
theorem ukkonenBuild_isSuffixTree (t : List α) :
    IsSuffixTree (terminated t).toArray (ukkonenBuild t).nodes := by
  obtain ⟨label, hP⟩ := ukkonenBuildState_phaseInv (terminated t).toArray
  have hrem0 := phaseInv_terminated_remainder_zero t hP
  refine ⟨label,
    { valid := hP.valid
      leaf_is_suffix := fun v hv hv0 hleaf ↦ by
        have hsuf := (hP.leaf_is_suffix v hv hv0 hleaf).2
        exact hsuf.trans (arrSlice_end _ _)
      suffix_has_leaf := fun j hj ↦ by
        obtain ⟨v, hv, hv0, hleaf, hlab⟩ := hP.suffix_has_leaf j (by omega)
        exact ⟨v, hv, hv0, hleaf, by rw [hlab, arrSlice_end]⟩
      suffixLink_valid := hP.suffixLink_valid }⟩

/-- **Linear Space Bound (unrestricted `t`, §I, §III.B, §IV.B.2):**
The Suffix Tree built by `ukkonenBuild t` has at most `2 * t.length + 2` nodes. -/
theorem ukkonenBuild_nodeCount_le (t : List α) :
    (ukkonenBuild t).nodes.size ≤ 2 * t.length + 2 := by
  have hst := ukkonenBuild_isSuffixTree t
  have hsz : (terminated t).toArray.size = t.length + 1 := terminated_toArray_size t
  have hle := hst.nodeCount_le (by omega)
  omega

/-- **Sharp Linear Space Bound for non-empty texts (§III.B, §IV.B.2):**
For any non-empty text `t ≠ []`, `(ukkonenBuild t).nodes.size ≤ 2 * t.length + 1`. -/
theorem ukkonenBuild_nodeCount_terminated_le {t : List α} (ht : t ≠ []) :
    (ukkonenBuild t).nodes.size ≤ 2 * t.length + 1 :=
  (ukkonenBuild_isSuffixTree t).nodeCount_terminated_le ht

/-- **Exact Linear Node Count on Duplicate-Free Texts (§IV.B.2):**
When all characters of `t` are distinct (`t.Nodup`), every non-root node of `ukkonenBuild t` is a
leaf (no non-empty substring repeats), so `(ukkonenBuild t).nodes.size = t.length + 2`. -/
theorem ukkonenBuild_nodup_nodeCount {t : List α} (ht : t.Nodup) :
    (ukkonenBuild t).nodes.size = t.length + 2 := by
  obtain ⟨label, hST⟩ := ukkonenBuild_isSuffixTree t
  have hT := hST.valid
  have hwnodup : (terminated t).toArray.toList.Nodup := by
    simpa using terminated_nodup_of_nodup ht
  have hno_internal : ∀ (v : ℕ) (hv : v < (ukkonenBuild t).nodes.size),
      0 < v → ((ukkonenBuild t).nodes[v]'hv).children = [] := by
    intro v hv hv0
    by_contra hne
    have hge2 := hT.internal_branching v hv hv0 hne
    have hv_len_pos : 0 < (label v).length := by
      obtain ⟨p, hp, a, ha⟩ := hT.has_parent v hv0 hv
      have hlt := hT.label_length_lt_of_child hp ha
      omega
    cases hchs : ((ukkonenBuild t).nodes[v]'hv).children with
    | nil => exact hne hchs
    | cons p₁ rest =>
      cases rest with
      | nil => rw [hchs] at hge2; simp at hge2
      | cons p₂ tail =>
        rcases p₁ with ⟨a₁, c₁⟩
        rcases p₂ with ⟨a₂, c₂⟩
        have hnd := hT.children_keys_nodup v hv
        rw [hchs] at hnd
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        have ha_ne : a₁ ≠ a₂ := hnd.1.1
        have hm₁ : (a₁, c₁) ∈ ((ukkonenBuild t).nodes[v]'hv).children := by simp [hchs]
        have hm₂ : (a₂, c₂) ∈ ((ukkonenBuild t).nodes[v]'hv).children := by simp [hchs]
        obtain ⟨hc₁, _, hst₁, hen₁, hwc₁, hlab₁⟩ := hT.child_valid v hv a₁ c₁ hm₁
        obtain ⟨hc₂, _, hst₂, hen₂, hwc₂, hlab₂⟩ := hT.child_valid v hv a₂ c₂ hm₂
        have hwc₁' : (terminated t).toArray[((ukkonenBuild t).nodes[c₁]'hc₁).edgeStart]'(by
            omega) = a₁ := by
          rw [Array.getElem?_eq_getElem (by omega)] at hwc₁; exact Option.some.inj hwc₁
        have hwc₂' : (terminated t).toArray[((ukkonenBuild t).nodes[c₂]'hc₂).edgeStart]'(by
            omega) = a₂ := by
          rw [Array.getElem?_eq_getElem (by omega)] at hwc₂; exact Option.some.inj hwc₂
        obtain ⟨j₁, hj₁_le, hj₁_eq⟩ := hT.label_substr c₁ hc₁
        obtain ⟨j₂, hj₂_le, hj₂_eq⟩ := hT.label_substr c₂ hc₂
        have hc₁_len : (label v).length < (label c₁).length := hT.label_length_lt_of_child hv hm₁
        have hc₂_len : (label v).length < (label c₂).length := hT.label_length_lt_of_child hv hm₂
        have hhead₁ : (terminated t).toArray[j₁]'(by omega) = (label v)[0]'hv_len_pos := by
          have h0 : 0 < (arrSlice (terminated t).toArray j₁ (j₁ + (label c₁).length)).length := by
            rw [← hj₁_eq]; omega
          have hg := arrSlice_getElem (terminated t).toArray h0 hj₁_le
          have hl : (label c₁)[0]'(by omega) = (label v)[0]'hv_len_pos := by
            have := List.getElem_append_left
              (bs := ((ukkonenBuild t).nodes[c₁]'hc₁).edgeLabel (terminated t).toArray
                (terminated t).toArray.size)
              (h' := by rw [List.length_append]; omega) hv_len_pos
            simpa only [← hlab₁] using this
          simpa only [Nat.add_zero, ← hj₁_eq, hl] using hg.symm
        have hhead₂ : (terminated t).toArray[j₂]'(by omega) = (label v)[0]'hv_len_pos := by
          have h0 : 0 < (arrSlice (terminated t).toArray j₂ (j₂ + (label c₂).length)).length := by
            rw [← hj₂_eq]; omega
          have hg := arrSlice_getElem (terminated t).toArray h0 hj₂_le
          have hl : (label c₂)[0]'(by omega) = (label v)[0]'hv_len_pos := by
            have := List.getElem_append_left
              (bs := ((ukkonenBuild t).nodes[c₂]'hc₂).edgeLabel (terminated t).toArray
                (terminated t).toArray.size)
              (h' := by rw [List.length_append]; omega) hv_len_pos
            simpa only [← hlab₂] using this
          simpa only [Nat.add_zero, ← hj₂_eq, hl] using hg.symm
        have hj_eq : j₁ = j₂ := by
          have hget_eq : (terminated t).toArray.toList[j₁]'(by rw [Array.length_toList]; omega) =
              (terminated t).toArray.toList[j₂]'(by rw [Array.length_toList]; omega) :=
            hhead₁.trans hhead₂.symm
          exact (List.Nodup.getElem_inj_iff hwnodup).mp hget_eq
        subst hj_eq
        have hnext₁ : (terminated t).toArray[j₁ + (label v).length]'(by omega) = a₁ := by
          have hk : (label v).length <
              (arrSlice (terminated t).toArray j₁ (j₁ + (label c₁).length)).length := by
            rw [← hj₁_eq]; exact hc₁_len
          have hg := arrSlice_getElem (terminated t).toArray hk hj₁_le
          have hl : (label c₁)[(label v).length]'hc₁_len = a₁ := by
            have h1 := label_child_getElem hT hv hm₁ hc₁ (hT.child_label_length hv hm₁).2.2
            simpa only [Nat.add_zero, hwc₁'] using h1
          simpa only [← hj₁_eq, hl] using hg.symm
        have hnext₂ : (terminated t).toArray[j₁ + (label v).length]'(by omega) = a₂ := by
          have hk : (label v).length <
              (arrSlice (terminated t).toArray j₁ (j₁ + (label c₂).length)).length := by
            rw [← hj₂_eq]; exact hc₂_len
          have hg := arrSlice_getElem (terminated t).toArray hk hj₂_le
          have hl : (label c₂)[(label v).length]'hc₂_len = a₂ := by
            have h1 := label_child_getElem hT hv hm₂ hc₂ (hT.child_label_length hv hm₂).2.2
            simpa only [Nat.add_zero, hwc₂'] using h1
          simpa only [← hj₂_eq, hl] using hg.symm
        exact ha_ne (hnext₁.symm.trans hnext₂)
  have hleaves := hST.leafCount_eq
  have hcount_eq :
      ((List.range (ukkonenBuild t).nodes.size).filter fun v ↦
        if hv : v < (ukkonenBuild t).nodes.size then
          decide (0 < v) && ((ukkonenBuild t).nodes[v]'hv).children.isEmpty
        else false).length = (ukkonenBuild t).nodes.size - 1 := by
    have hfilt :
        (List.range (ukkonenBuild t).nodes.size).filter (fun v ↦
          if hv : v < (ukkonenBuild t).nodes.size then
            decide (0 < v) && ((ukkonenBuild t).nodes[v]'hv).children.isEmpty
          else false) =
        (List.range (ukkonenBuild t).nodes.size).filter (fun v ↦ decide (0 < v)) := by
      apply List.filter_congr
      intro v hv
      have hv_lt : v < (ukkonenBuild t).nodes.size := List.mem_range.mp hv
      simp only [hv_lt, ↓reduceDIte]
      by_cases hv0 : 0 < v
      · simp [hv0, hno_internal v hv_lt hv0]
      · simp [hv0]
    rw [hfilt]
    have hpos : 0 < (ukkonenBuild t).nodes.size := hT.root_exists
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (ukkonenBuild t).nodes.size ≠ 0)
    rw [hm, List.range_succ_eq_map]
    simp only [List.filter_cons, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_map]
    have hall : (List.range m).filter (fun x ↦ decide (0 < x + 1)) = List.range m := by
      apply List.filter_eq_self.mpr
      intro x _
      simp
    rw [List.length_map, show ((fun v ↦ decide (0 < v)) ∘ Nat.succ) = (fun x ↦ decide (0 < x + 1))
      from rfl, hall, List.length_range]
    omega
  have hsz_w : (terminated t).toArray.size = t.length + 1 := terminated_toArray_size t
  have hpos : 0 < (ukkonenBuild t).nodes.size := hT.root_exists
  rw [leafCount_eq_filter_length, hcount_eq] at hleaves
  omega

/-- **Exact Linear vs. Quadratic Space Separation (§IV.B.2):**
On any duplicate-free text `t` of length `n`, Ukkonen's compressed Suffix Tree uses exactly `n + 2`
nodes while the uncompressed Suffix Trie uses `(n + 1)(n + 2) / 2 + 1` nodes. -/
theorem ukkonenBuild_vs_suffixTrie_separation {t : List α} (ht : t.Nodup) :
    (ukkonenBuild t).nodes.size = t.length + 2 ∧
      (buildSuffixTrie (terminated t)).nodeCount = (t.length + 1) * (t.length + 2) / 2 + 1 := by
  refine ⟨ukkonenBuild_nodup_nodeCount ht, ?_⟩
  have hnd := terminated_nodup_of_nodup ht
  have hlen : (terminated t).length = t.length + 1 := terminated_length t
  simpa only [hlen] using buildSuffixTrie_nodeCount_of_nodup hnd

end MainCorrectnessAndSpaceBounds

end Papers.arxiv_2512_16927
