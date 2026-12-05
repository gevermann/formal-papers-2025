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

public import Papers.arxiv_2512_16927.Ukkonen

/-!
# Inductive Invariants for Ukkonen's Online Suffix Tree Construction

Outer phase invariant (`PhaseInv`), inner extension-loop invariant (`InnerInv`), Rule 1 global
leaf-end advancement (`phaseInv_to_innerInv`), skip-count canonicalization preservation
(`canonizeAux_preserves_innerInv`), and Rule 3 show-stopper completion
(`innerInv_rule3_to_phaseInv`) for Ukkonen's algorithm (`arXiv:2512.16927` §I, §II [14], §III.B).

## Main definitions

- `PhaseInv`: outer invariant holding after `pos` online phases (`ukkonenBuildAux w pos`).
- `InnerInv`: inner extension-loop invariant holding during phase `i`.

## Main results

- `phaseInv_init` and `phaseInv_to_innerInv`: base case and Rule 1 phase-start transition.
- `canonizeAux_preserves_innerInv`: skip-count canonicalization preserves `InnerInv` and produces
  a canonical active point.
- `innerInv_rule3_to_phaseInv`: Rule 3 show-stopper establishes `PhaseInv` at `i + 1`.
-/

public section

namespace Papers.arxiv_2512_16927

section BasicHelpers

variable {β : Type*}

/-- `setSuffixLink` preserves `ValidTreeAt` whenever `lastNew ≠ some 0`. -/
theorem validTreeAt_setSuffixLink {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) (lastNew : Option ℕ)
    (target : ℕ) (hno0 : lastNew ≠ some 0) :
    ValidTreeAt w pos (setSuffixLink nodes lastNew target) label := by
  have hsz : (setSuffixLink nodes lastNew target).size = nodes.size :=
    size_setSuffixLink nodes lastNew target
  have hfld : ∀ (v : ℕ) (hv : v < nodes.size),
      ((setSuffixLink nodes lastNew target)[v]'(by omega)).edgeStart = (nodes[v]'hv).edgeStart ∧
        ((setSuffixLink nodes lastNew target)[v]'(by omega)).edgeEnd = (nodes[v]'hv).edgeEnd ∧
        ((setSuffixLink nodes lastNew target)[v]'(by omega)).children = (nodes[v]'hv).children := by
    intro v hv
    have hf := getElem_setSuffixLink_fields nodes lastNew target v hv
    exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  refine
    { pos_le := hT.pos_le
      root_exists := by rw [hsz]; exact hT.root_exists
      root_edgeStart := by
        simpa only [(hfld 0 hT.root_exists).1] using hT.root_edgeStart
      root_edgeEnd := by
        simpa only [(hfld 0 hT.root_exists).2.1] using hT.root_edgeEnd
      root_suffixLink := by
        have hf := getElem_setSuffixLink_fields nodes lastNew target 0 hT.root_exists
        have hroot := hT.root_suffixLink
        simp only [hno0, ↓reduceIte] at hf
        simpa only [hf.2.2.2] using hroot
      root_label := hT.root_label
      children_keys_nodup := fun v hv ↦ by
        have hv0 : v < nodes.size := by omega
        rw [(hfld v hv0).2.2]
        exact hT.children_keys_nodup v hv0
      child_valid := fun v hv c ch hch ↦ by
        have hv0 : v < nodes.size := by omega
        rw [(hfld v hv0).2.2] at hch
        obtain ⟨hch0, hne, h1, h2, h3, h4⟩ := hT.child_valid v hv0 c ch hch
        refine ⟨by omega, hne, ?_, ?_, ?_, ?_⟩
        · rw [(hfld ch hch0).1, STNode.resolvedEnd_congr (hfld ch hch0).2.1]; exact h1
        · rw [STNode.resolvedEnd_congr (hfld ch hch0).2.1]; exact h2
        · rw [(hfld ch hch0).1]; exact h3
        · rw [STNode.edgeLabel_congr (hfld ch hch0).1 (hfld ch hch0).2.1]; exact h4
      has_parent := fun u hu0 hu ↦ by
        obtain ⟨v, hv, c, hch⟩ := hT.has_parent u hu0 (by omega)
        exact ⟨v, by omega, c, by rw [(hfld v hv).2.2]; exact hch⟩
      leaf_iff_open := fun v hv hv0 ↦ by
        have hv' : v < nodes.size := by omega
        rw [(hfld v hv').2.2, (hfld v hv').2.1]
        exact hT.leaf_iff_open v hv' hv0
      internal_branching := fun v hv hv0 hne ↦ by
        have hv' : v < nodes.size := by omega
        rw [(hfld v hv').2.2] at hne ⊢
        exact hT.internal_branching v hv' hv0 hne
      label_substr := fun v hv ↦ hT.label_substr v (by omega)
      label_injective := fun u v hu hv ↦ hT.label_injective u v (by omega) (by omega) }

/-- Prefix-extension lemma: if `label u <+: label v` strictly, then `u` has an outgoing child along
`(label v)[(label u).length]` whose subtree contains `v`. -/
theorem exists_child_of_strict_prefix {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label)
    {u v : ℕ} (hu : u < nodes.size) (hv : v < nodes.size)
    (hpref : label u <+: label v) (hlt : (label u).length < (label v).length) :
    ∃ ch, ch < nodes.size ∧
      ((label v)[(label u).length]'hlt, ch) ∈ (nodes[u]'hu).children ∧
      InSubtree nodes ch v := by
  have hsub : InSubtree nodes u v := (hT.inSubtree_iff_prefix hu hv).mpr hpref
  cases hsub with
  | refl => omega
  | @step _ ch _ c _ hmem hrest =>
    obtain ⟨hch, _, hst, hen, hwc, hlab⟩ := hT.child_valid u hu c ch hmem
    have hpch : label ch <+: label v := hT.prefix_of_inSubtree hrest
    have hlen_edge : 0 < ((nodes[ch]'hch).edgeLabel w pos).length := by
      rw [STNode.edgeLabel_eq_arrSlice, arrSlice_length w (by omega) (by have := hT.pos_le; omega)]
      omega
    have hwc' : w[(nodes[ch]'hch).edgeStart]'(by have := hT.pos_le; omega) = c := by
      rw [Array.getElem?_eq_getElem (by have := hT.pos_le; omega)] at hwc
      exact Option.some.inj hwc
    have hc_eq : (label v)[(label u).length]'hlt = c := by
      obtain ⟨r, hr⟩ := hpch
      have h1 : (label ch)[(label u).length]'(by rw [hlab, List.length_append]; omega) = c := by
        have h2 : (label u ++ (nodes[ch]'hch).edgeLabel w pos)[(label u).length]'(by
            rw [List.length_append]; omega) =
            ((nodes[ch]'hch).edgeLabel w pos)[0]'hlen_edge := by
          rw [List.getElem_append_right le_rfl]; simp
        have h3 : ((nodes[ch]'hch).edgeLabel w pos)[0]'hlen_edge = c := by
          have hk' : 0 < (arrSlice w (nodes[ch]'hch).edgeStart
              ((nodes[ch]'hch).resolvedEnd pos)).length := by
            simpa only [STNode.edgeLabel_eq_arrSlice] using hlen_edge
          simpa only [STNode.edgeLabel_eq_arrSlice, Nat.add_zero, hwc'] using
            arrSlice_getElem w hk' (by have := hT.pos_le; omega)
        simpa only [hlab] using h2.trans h3
      have h4 : (label ch ++ r)[(label u).length]'(by
          rw [List.length_append, hlab, List.length_append]; omega) =
          (label ch)[(label u).length]'(by rw [hlab, List.length_append]; omega) :=
        List.getElem_append_left (by rw [hlab, List.length_append]; omega)
      simpa only [hr] using h4.trans h1
    rw [hc_eq]
    exact ⟨ch, hch, hmem, hrest⟩

/-- Character at index `(label u).length + k` of `label ch` along edge `(c, ch)`. -/
theorem label_child_getElem {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label)
    {u ch : ℕ} (hu : u < nodes.size) {c : β} (hmem : (c, ch) ∈ (nodes[u]'hu).children)
    {k : ℕ} (hch : ch < nodes.size) (hk : k < (nodes[ch]'hch).edgeLen pos) :
    (label ch)[(label u).length + k]'(by
      obtain ⟨_, _, hst, hen, _, hlab⟩ := hT.child_valid u hu c ch hmem
      rw [hlab, List.length_append,
        STNode.edgeLabel_length (by omega) (by have := hT.pos_le; omega)]
      omega) =
      w[(nodes[ch]'hch).edgeStart + k]'(by
        obtain ⟨_, _, hst, hen, _, _⟩ := hT.child_valid u hu c ch hmem
        rw [STNode.edgeLen_eq_sub] at hk
        have := hT.pos_le; omega) := by
  obtain ⟨_, _, hst, hen, _, hlab⟩ := hT.child_valid u hu c ch hmem
  have hlen_edge : ((nodes[ch]'hch).edgeLabel w pos).length = (nodes[ch]'hch).edgeLen pos :=
    STNode.edgeLabel_length (by omega) (by have := hT.pos_le; omega)
  have h1 : (label u ++ (nodes[ch]'hch).edgeLabel w pos)[(label u).length + k]'(by
      rw [List.length_append, hlen_edge]; omega) =
      ((nodes[ch]'hch).edgeLabel w pos)[k]'(by omega) := by
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have h2 : ((nodes[ch]'hch).edgeLabel w pos)[k]'(by omega) =
      w[(nodes[ch]'hch).edgeStart + k]'(by
        rw [STNode.edgeLen_eq_sub] at hk; have := hT.pos_le; omega) := by
    have hk' :
        k < (arrSlice w (nodes[ch]'hch).edgeStart ((nodes[ch]'hch).resolvedEnd pos)).length := by
      simpa only [STNode.edgeLabel_eq_arrSlice] using
        (show k < ((nodes[ch]'hch).edgeLabel w pos).length by omega)
    simpa only [STNode.edgeLabel_eq_arrSlice] using
      arrSlice_getElem w hk' (by have := hT.pos_le; omega)
  simpa only [hlab] using h1.trans h2

/-- Two prefixes of a common list agree up to the shorter length. -/
theorem eq_of_prefix_of_prefix_of_length_eq {a b s : List β}
    (ha : a <+: s) (hb : b <+: s) (hlen : a.length = b.length) : a = b := by
  obtain ⟨r₁, hr₁⟩ := ha
  obtain ⟨r₂, hr₂⟩ := hb
  have h1 : s.take a.length = a := by rw [← hr₁, List.take_left]
  have h2 : s.take b.length = b := by rw [← hr₂, List.take_left]
  rw [← h1, hlen, h2]

/-- If `a` and `b` are prefixes of a common list `s` and `a.length ≤ b.length`, then `a <+: b`. -/
theorem prefix_of_prefix_of_length_le {a b s : List β}
    (ha : a <+: s) (hb : b <+: s) (hlen : a.length ≤ b.length) : a <+: b := by
  obtain ⟨r₁, hr₁⟩ := ha
  obtain ⟨r₂, hr₂⟩ := hb
  have h1 : s.take a.length = a := by rw [← hr₁, List.take_left]
  have h2 : s.take b.length = b := by rw [← hr₂, List.take_left]
  rw [← h1, ← h2]
  have htake : (s.take b.length).take a.length = s.take a.length := by
    rw [List.take_take, Nat.min_eq_left hlen]
  rw [← htake]
  exact List.take_prefix a.length (s.take b.length)

end BasicHelpers

section Invariants

variable {β : Type*}

/-- Outer inductive invariant holding after `pos` online phases of Ukkonen's algorithm
(`ukkonenBuildAux w pos`). -/
structure PhaseInv (w : Array β) (pos : ℕ) (st : UkkonenState β) (label : ℕ → List β) : Prop where
  /-- Valid compressed Suffix Tree structure over prefix `w[0..pos)`. -/
  valid : ValidTreeAt w pos st.nodes label
  /-- Remaining implicit suffix count does not exceed `pos`. -/
  rem_le : st.remainder ≤ pos
  /-- Every leaf represents a suffix `w[j..pos)` with `j < pos - st.remainder`. -/
  leaf_is_suffix : ∀ (v : ℕ) (hv : v < st.nodes.size),
    0 < v → (st.nodes[v]'hv).children = [] →
      pos - (label v).length < pos - st.remainder ∧
        label v = arrSlice w (pos - (label v).length) pos
  /-- Every suffix index `j < pos - st.remainder` is realized by an explicit leaf. -/
  suffix_has_leaf : ∀ j < pos - st.remainder,
    ∃ (v : ℕ) (hv : v < st.nodes.size),
      0 < v ∧ (st.nodes[v]'hv).children = [] ∧ label v = arrSlice w j pos
  /-- Every suffix of `w[0..pos)` is present as a prefix of some node. -/
  all_suffixes_present : ∀ j < pos, ∃ v < st.nodes.size, arrSlice w j pos <+: label v
  /-- Active node index lies within the arena. -/
  active_lt : st.activeNode < st.nodes.size
  /-- Active point string depth equals `st.remainder`. -/
  active_depth : (label st.activeNode).length + st.activeLen = st.remainder
  /-- Active point spells the suffix `w[pos - st.remainder .. pos)`. -/
  active_path :
    label st.activeNode ++ arrSlice w (pos - st.activeLen) pos =
      arrSlice w (pos - st.remainder) pos
  /-- Every non-root internal node has a valid suffix link. -/
  suffixLink_valid : ∀ (v : ℕ) (hv : v < st.nodes.size),
    0 < v → (st.nodes[v]'hv).children ≠ [] →
      ∃ (_hu : (st.nodes[v]'hv).suffixLink < st.nodes.size),
        label (st.nodes[v]'hv).suffixLink = (label v).tail

/-- Inner inductive invariant holding inside phase `i` (`i < w.size`, global leaf end `i + 1`)
prior to canonicalization and the next extension step. -/
structure InnerInv (w : Array β) (i : ℕ) (st : UkkonenState β) (lastNew : Option ℕ)
    (label : ℕ → List β) : Prop where
  /-- Current phase index `i` is in bounds of `w`. -/
  hi : i < w.size
  /-- Valid compressed tree at prefix length `i + 1`. -/
  valid : ValidTreeAt w (i + 1) st.nodes label
  /-- Remaining suffixes bound `st.remainder ≤ i + 1`. -/
  rem_le : st.remainder ≤ i + 1
  /-- Every leaf represents a suffix `w[j..i+1)` with `j < (i + 1) - st.remainder`. -/
  leaf_is_suffix : ∀ (v : ℕ) (hv : v < st.nodes.size),
    0 < v → (st.nodes[v]'hv).children = [] →
      (i + 1) - (label v).length < (i + 1) - st.remainder ∧
        label v = arrSlice w ((i + 1) - (label v).length) (i + 1)
  /-- Every suffix index `j < (i + 1) - st.remainder` is realized by an explicit leaf. -/
  suffix_has_leaf : ∀ j < (i + 1) - st.remainder,
    ∃ (v : ℕ) (hv : v < st.nodes.size),
      0 < v ∧ (st.nodes[v]'hv).children = [] ∧ label v = arrSlice w j (i + 1)
  /-- Every suffix of the previous prefix `w[0..i)` remains represented as a prefix of some node. -/
  old_suffixes_present : ∀ j < i, ∃ v < st.nodes.size, arrSlice w j i <+: label v
  /-- Every internal node's incoming edge ends at `≤ i` and its label lies in `w[0..i)`. -/
  internal_old : ∀ (v : ℕ) (hv : v < st.nodes.size),
    (st.nodes[v]'hv).children ≠ [] →
      (st.nodes[v]'hv).resolvedEnd (i + 1) ≤ i ∧
      ∃ k, k + (label v).length ≤ i ∧ label v = arrSlice w k (k + (label v).length)
  /-- Active node index lies within the arena. -/
  active_lt : st.activeNode < st.nodes.size
  /-- When `0 < st.remainder`, the active point has string depth `st.remainder - 1`. -/
  active_depth : 0 < st.remainder → (label st.activeNode).length + st.activeLen = st.remainder - 1
  /-- When `0 < st.remainder`, the active point spells `w[i + 1 - st.remainder .. i)`. -/
  active_path : 0 < st.remainder →
    label st.activeNode ++ arrSlice w (i - st.activeLen) i =
      arrSlice w (i + 1 - st.remainder) i
  /-- When `st.remainder = 0`, the active point sits at root `0` with `activeLen = 0`. -/
  active_zero : st.remainder = 0 → st.activeNode = 0 ∧ st.activeLen = 0
  /-- Suffix links are valid on every non-root internal node except possibly `lastNew`. -/
  suffixLink_valid : ∀ (v : ℕ) (hv : v < st.nodes.size),
    0 < v → (st.nodes[v]'hv).children ≠ [] → lastNew ≠ some v →
      ∃ (_hu : (st.nodes[v]'hv).suffixLink < st.nodes.size),
        label (st.nodes[v]'hv).suffixLink = (label v).tail
  /-- Pending `lastNew` invariant: when `lastNew = some prev`, `0 < st.remainder`, `prev` is a
  non-root internal node whose tail equals the current active string `w[i + 1 - st.remainder .. i)`,
  and `label prev ++ [b]` occurred in `w[0..i)` for some `b ≠ w[i]`. -/
  lastNew_inv : match lastNew with
    | none => True
    | some prev =>
      0 < st.remainder ∧
      ∃ (hprev : prev < st.nodes.size),
        0 < prev ∧ (st.nodes[prev]'hprev).children ≠ [] ∧
        (label prev).tail = arrSlice w (i + 1 - st.remainder) i ∧
        ∃ b, b ≠ w[i]'hi ∧ ∃ k, k + (label prev).length + 1 ≤ i ∧
          arrSlice w k (k + (label prev).length + 1) = label prev ++ [b]

/-- Base case: `UkkonenState.init` satisfies `PhaseInv w 0`. -/
theorem phaseInv_init (w : Array β) :
    PhaseInv w 0 (UkkonenState.init : UkkonenState β) (fun _ ↦ []) := by
  refine
    { valid :=
        { pos_le := Nat.zero_le _
          root_exists := by simp
          root_edgeStart := rfl
          root_edgeEnd := rfl
          root_suffixLink := rfl
          root_label := rfl
          children_keys_nodup := fun v hv ↦ by
            have hv0 : v = 0 := by simp at hv; omega
            subst hv0; simp
          child_valid := fun v hv c ch hch ↦ by
            have hv0 : v = 0 := by simp at hv; omega
            subst hv0; simp at hch
          has_parent := fun u hu0 hu ↦ by simp at hu; omega
          leaf_iff_open := fun v hv hv0 ↦ by simp at hv; omega
          internal_branching := fun v hv hv0 _ ↦ by simp at hv; omega
          label_substr := fun v hv ↦ ⟨0, Nat.zero_le _, by simp⟩
          label_injective := fun u v hu hv _ ↦ by simp at hu hv; omega }
      rem_le := le_rfl
      leaf_is_suffix := fun v hv hv0 _ ↦ by simp at hv; omega
      suffix_has_leaf := fun j hj ↦ by omega
      all_suffixes_present := fun j hj ↦ by omega
      active_lt := by simp
      active_depth := rfl
      active_path := by simp
      suffixLink_valid := fun v hv hv0 _ ↦ by simp at hv; omega }

/-- Advancing from `PhaseInv w i st label` to `InnerInv w i {st with remainder := st.remainder + 1}`
via Ukkonen's Rule 1 (global open-ended leaf extension). -/
theorem phaseInv_to_innerInv {w : Array β} {i : ℕ} (hi : i < w.size)
    {st : UkkonenState β} {label : ℕ → List β} (hP : PhaseInv w i st label) :
    let label' : ℕ → List β := fun v ↦
      if hv : v < st.nodes.size then
        if (st.nodes[v]'hv).edgeEnd = none then label v ++ [w[i]'hi] else label v
      else []
    InnerInv w i { st with remainder := st.remainder + 1 } none label' := by
  intro label'
  have hT := hP.valid
  have hlab_int : ∀ (v : ℕ) (hv : v < st.nodes.size),
      (st.nodes[v]'hv).edgeEnd ≠ none → label' v = label v := by
    intro v hv hne
    simp [label', hv, hne]
  have hlab_leaf : ∀ (v : ℕ) (hv : v < st.nodes.size),
      (st.nodes[v]'hv).edgeEnd = none → label' v = label v ++ [w[i]'hi] := by
    intro v hv heq
    simp [label', hv, heq]
  have hlab_root : label' 0 = [] := by
    rw [hlab_int 0 hT.root_exists (by rw [hT.root_edgeEnd]; simp), hT.root_label]
  have hnot_leaf_parent : ∀ (v : ℕ) (hv : v < st.nodes.size),
      (st.nodes[v]'hv).children ≠ [] → (st.nodes[v]'hv).edgeEnd ≠ none := by
    intro v hv hne
    by_cases hv0 : v = 0
    · subst hv0; rw [hT.root_edgeEnd]; simp
    · intro hopen
      exact hne ((hT.leaf_iff_open v hv (by omega)).mpr hopen)
  have hnot_leaf_active : (st.nodes[st.activeNode]'hP.active_lt).edgeEnd ≠ none := by
    by_cases h0 : st.activeNode = 0
    · simp only [h0, hT.root_edgeEnd]; simp
    · intro hopen
      have hleaf : (st.nodes[st.activeNode]'hP.active_lt).children = [] :=
        (hT.leaf_iff_open st.activeNode hP.active_lt (by omega)).mpr hopen
      have hlt := (hP.leaf_is_suffix st.activeNode hP.active_lt (by omega) hleaf).1
      have hd := hP.active_depth
      have hle := hT.label_length_le hP.active_lt
      omega
  have hvalid' : ValidTreeAt w (i + 1) st.nodes label' :=
    { pos_le := by omega
      root_exists := hT.root_exists
      root_edgeStart := hT.root_edgeStart
      root_edgeEnd := hT.root_edgeEnd
      root_suffixLink := hT.root_suffixLink
      root_label := hlab_root
      children_keys_nodup := hT.children_keys_nodup
      child_valid := fun v hv c ch hch ↦ by
        obtain ⟨hch_lt, hne0, hst, hen, hwc, hlab⟩ := hT.child_valid v hv c ch hch
        have hv_int : (st.nodes[v]'hv).edgeEnd ≠ none :=
          hnot_leaf_parent v hv (by intro h; simp [h] at hch)
        rw [hlab_int v hv hv_int]
        cases hend : (st.nodes[ch]'hch_lt).edgeEnd with
        | some e =>
          have hch_int : (st.nodes[ch]'hch_lt).edgeEnd ≠ none := by simp [hend]
          rw [hlab_int ch hch_lt hch_int]
          have hres1 := STNode.resolvedEnd_some hend i
          have hres2 := STNode.resolvedEnd_some hend (i + 1)
          rw [hres1] at hst hen
          rw [STNode.edgeLabel_eq_arrSlice, hres1] at hlab
          refine ⟨hch_lt, hne0, ?_, ?_, hwc, ?_⟩
          · rw [hres2]; exact hst
          · rw [hres2]; omega
          · rw [STNode.edgeLabel_eq_arrSlice, hres2]; exact hlab
        | none =>
          rw [hlab_leaf ch hch_lt hend]
          have hres1 := STNode.resolvedEnd_none hend i
          have hres2 := STNode.resolvedEnd_none hend (i + 1)
          rw [hres1] at hst hen
          rw [STNode.edgeLabel_eq_arrSlice, hres1] at hlab
          refine ⟨hch_lt, hne0, ?_, ?_, hwc, ?_⟩
          · rw [hres2]; omega
          · rw [hres2]
          · rw [STNode.edgeLabel_eq_arrSlice, hres2,
              arrSlice_append_singleton w (by omega) hi, ← List.append_assoc, ← hlab]
      has_parent := hT.has_parent
      leaf_iff_open := hT.leaf_iff_open
      internal_branching := hT.internal_branching
      label_substr := fun v hv ↦ by
        cases hend : (st.nodes[v]'hv).edgeEnd with
        | some e =>
          rw [hlab_int v hv (by simp [hend])]
          obtain ⟨j, hj, hsub⟩ := hT.label_substr v hv
          exact ⟨j, by omega, hsub⟩
        | none =>
          have hv0 : 0 < v := by
            by_contra h0
            have : v = 0 := by omega
            subst this; rw [hT.root_edgeEnd] at hend; cases hend
          have hleaf := (hT.leaf_iff_open v hv hv0).mpr hend
          obtain ⟨_, hlsuf⟩ := hP.leaf_is_suffix v hv hv0 hleaf
          rw [hlab_leaf v hv hend]
          have hle := hT.label_length_le hv
          refine ⟨i - (label v).length, by simp; omega, ?_⟩
          have hidx : i - (label v).length + (label v ++ [w[i]'hi]).length = i + 1 := by
            simp; omega
          rw [hidx, arrSlice_append_singleton w (by omega) hi, ← hlsuf]
      label_injective := fun u v hu hv heq ↦ by
        cases hu_e : (st.nodes[u]'hu).edgeEnd with
        | some eu =>
          rw [hlab_int u hu (by simp [hu_e])] at heq
          cases hv_e : (st.nodes[v]'hv).edgeEnd with
          | some ev =>
            rw [hlab_int v hv (by simp [hv_e])] at heq
            exact hT.label_injective u v hu hv heq
          | none =>
            rw [hlab_leaf v hv hv_e] at heq
            have hv0 : 0 < v := by
              by_contra h0; have : v = 0 := by omega
              subst this; rw [hT.root_edgeEnd] at hv_e; cases hv_e
            have hv_leaf := (hT.leaf_iff_open v hv hv0).mpr hv_e
            have hpref : label v <+: label u := ⟨[w[i]'hi], heq.symm⟩
            have hsub := (hT.inSubtree_iff_prefix hv hu).mpr hpref
            cases hsub with
            | refl =>
              have := congrArg List.length heq
              simp at this
            | step _ hch _ => simp [hv_leaf] at hch
        | none =>
          rw [hlab_leaf u hu hu_e] at heq
          cases hv_e : (st.nodes[v]'hv).edgeEnd with
          | some ev =>
            rw [hlab_int v hv (by simp [hv_e])] at heq
            have hu0 : 0 < u := by
              by_contra h0; have : u = 0 := by omega
              subst this; rw [hT.root_edgeEnd] at hu_e; cases hu_e
            have hu_leaf := (hT.leaf_iff_open u hu hu0).mpr hu_e
            have hpref : label u <+: label v := ⟨[w[i]'hi], heq⟩
            have hsub := (hT.inSubtree_iff_prefix hu hv).mpr hpref
            cases hsub with
            | refl =>
              have := congrArg List.length heq
              simp at this
            | step _ hch _ => simp [hu_leaf] at hch
          | none =>
            rw [hlab_leaf v hv hv_e] at heq
            exact hT.label_injective u v hu hv (List.append_cancel_right heq) }
  refine
    { hi := hi
      valid := hvalid'
      rem_le := by dsimp only; have := hP.rem_le; omega
      leaf_is_suffix := fun v hv hv0 hleaf ↦ by
        have hopen := (hT.leaf_iff_open v hv hv0).mp hleaf
        obtain ⟨hjl, hlsuf⟩ := hP.leaf_is_suffix v hv hv0 hleaf
        rw [hlab_leaf v hv hopen]
        have hle := hT.label_length_le hv
        have hlen : (label v ++ [w[i]'hi]).length = (label v).length + 1 := by simp
        rw [hlen]
        refine ⟨by dsimp only; omega, ?_⟩
        have hidx : i + 1 - ((label v).length + 1) = i - (label v).length := by omega
        rw [hidx, arrSlice_append_singleton w (by omega) hi, ← hlsuf]
      suffix_has_leaf := fun j hj ↦ by
        dsimp only at hj
        obtain ⟨v, hv, hv0, hleaf, hlab⟩ := hP.suffix_has_leaf j (by omega)
        have hopen := (hT.leaf_iff_open v hv hv0).mp hleaf
        refine ⟨v, hv, hv0, hleaf, ?_⟩
        rw [hlab_leaf v hv hopen, hlab, arrSlice_append_singleton w (by omega) hi]
      old_suffixes_present := fun j hj ↦ by
        obtain ⟨v, hv, hpref⟩ := hP.all_suffixes_present j hj
        refine ⟨v, hv, ?_⟩
        cases hend : (st.nodes[v]'hv).edgeEnd with
        | some e => rw [hlab_int v hv (by simp [hend])]; exact hpref
        | none => rw [hlab_leaf v hv hend]; exact hpref.trans (List.prefix_append _ _)
      internal_old := fun v hv hne ↦ by
        have hv_int := hnot_leaf_parent v hv hne
        rw [hlab_int v hv hv_int]
        refine ⟨?_, hT.label_substr v hv⟩
        by_cases hv0 : v = 0
        · subst hv0; rw [STNode.resolvedEnd_some hT.root_edgeEnd]; exact Nat.zero_le _
        · obtain ⟨p, hp, c, hch⟩ := hT.has_parent v (by omega) hv
          obtain ⟨_, _, _, hen, _, _⟩ := hT.child_valid p hp c v hch
          cases hend : (st.nodes[v]'hv).edgeEnd with
          | none => exact absurd hend hv_int
          | some e =>
            rw [STNode.resolvedEnd_some hend] at hen ⊢
            exact hen
      active_lt := hP.active_lt
      active_depth := fun _ ↦ by
        dsimp only
        rw [hlab_int st.activeNode hP.active_lt hnot_leaf_active]
        have := hP.active_depth; omega
      active_path := fun _ ↦ by
        dsimp only
        rw [hlab_int st.activeNode hP.active_lt hnot_leaf_active]
        have hidx : i + 1 - (st.remainder + 1) = i - st.remainder := by omega
        rw [hidx]
        exact hP.active_path
      active_zero := fun h0 ↦ by dsimp only at h0; omega
      suffixLink_valid := fun v hv hv0 hne _ ↦ by
        obtain ⟨hu, hlink⟩ := hP.suffixLink_valid v hv hv0 hne
        have hv_int := hnot_leaf_parent v hv hne
        rw [hlab_int v hv hv_int]
        have hu_int : (st.nodes[(st.nodes[v]'hv).suffixLink]'hu).edgeEnd ≠ none := by
          by_cases hu0 : (st.nodes[v]'hv).suffixLink = 0
          · simp only [hu0, hT.root_edgeEnd]; simp
          · intro hopen
            have hu_leaf := (hT.leaf_iff_open _ hu (by omega)).mpr hopen
            cases hchs : (st.nodes[v]'hv).children with
            | nil => exact absurd hchs hne
            | cons p₁ rest =>
              rcases p₁ with ⟨c₁, ch₁⟩
              have hmem₁ : (c₁, ch₁) ∈ (st.nodes[v]'hv).children := by simp [hchs]
              obtain ⟨hch₁, _, _, _, _, hlab₁⟩ := hT.child_valid v hv c₁ ch₁ hmem₁
              obtain ⟨k, hk, hsub₁⟩ := hT.label_substr ch₁ hch₁
              have hlen_lt : (label v).length < (label ch₁).length :=
                hT.label_length_lt_of_child hv hmem₁
              have hlen_pos : 0 < (label v).length := by
                obtain ⟨par, hpar, cp, hchp⟩ := hT.has_parent v hv0 hv
                have := hT.label_length_lt_of_child hpar hchp; omega
              have hp_ch : label v ++ [(label ch₁)[(label v).length]'hlen_lt] <+: label ch₁ := by
                have htake : (label ch₁).take ((label v).length + 1) =
                    label v ++ [(label ch₁)[(label v).length]'hlen_lt] := by
                  rw [List.take_add_one, List.getElem?_eq_getElem hlen_lt, Option.toList_some]
                  congr 1
                  rw [hlab₁, List.take_left]
                rw [← htake]
                exact List.take_prefix _ _
              have hp_slice : label v ++ [(label ch₁)[(label v).length]'hlen_lt] <+:
                  arrSlice w k i :=
                hp_ch.trans (hsub₁ ▸ arrSlice_prefix_of_le w (by omega) hk hT.pos_le)
              obtain ⟨r, hr⟩ := hp_slice
              have htail_sub : (label v).tail ++ [(label ch₁)[(label v).length]'hlen_lt] <+:
                  arrSlice w (k + 1) i := by
                refine ⟨r, ?_⟩
                have htail_eq := congrArg List.tail hr
                have hne_lv : label v ≠ [] := List.ne_nil_of_length_pos hlen_pos
                rw [arrSlice_tail w (by omega) hT.pos_le, List.append_assoc,
                  List.tail_append_of_ne_nil hne_lv, ← List.append_assoc] at htail_eq
                exact htail_eq
              obtain ⟨w_nd, hw_nd, hw_pref⟩ := hP.all_suffixes_present (k + 1) (by omega)
              have hstrict : (label (st.nodes[v]'hv).suffixLink).length < (label w_nd).length := by
                rw [hlink]
                have h1 := (htail_sub.trans hw_pref).length_le
                simp only [List.length_append, List.length_singleton] at h1
                omega
              have hpref_u : label (st.nodes[v]'hv).suffixLink <+: label w_nd := by
                rw [hlink]
                exact (List.prefix_append _ _).trans (htail_sub.trans hw_pref)
              have hsub_u := (hT.inSubtree_iff_prefix hu hw_nd).mpr hpref_u
              cases hsub_u with
              | refl => omega
              | step _ hch_u _ => simp [hu_leaf] at hch_u
        rw [hlab_int _ hu hu_int]
        exact ⟨hu, hlink⟩
      lastNew_inv := trivial }

/-- When `InnerInv` finishes with `st.remainder = 0`, it directly gives `PhaseInv w (i + 1)`. -/
theorem innerInv_zero_to_phaseInv {w : Array β} {i : ℕ} {st : UkkonenState β}
    {lastNew : Option ℕ} {label : ℕ → List β}
    (hI : InnerInv w i st lastNew label) (hrem0 : st.remainder = 0) :
    PhaseInv w (i + 1) st label := by
  have hlast : lastNew = none := by
    cases lastNew with
    | none => rfl
    | some prev =>
      have hpos := hI.lastNew_inv.1
      omega
  obtain ⟨hact0, hlen0⟩ := hI.active_zero hrem0
  refine
    { valid := hI.valid
      rem_le := hI.rem_le
      leaf_is_suffix := hI.leaf_is_suffix
      suffix_has_leaf := hI.suffix_has_leaf
      all_suffixes_present := fun j hj ↦ by
        obtain ⟨v, hv, _, _, hlab⟩ := hI.suffix_has_leaf j (by omega)
        exact ⟨v, hv, by rw [hlab]⟩
      active_lt := hI.active_lt
      active_depth := by rw [hact0, hlen0, hI.valid.root_label]; simp [hrem0]
      active_path := by rw [hact0, hlen0, hrem0, hI.valid.root_label]; simp
      suffixLink_valid := fun v hv hv0 hne ↦
        hI.suffixLink_valid v hv hv0 hne (by rw [hlast]; simp) }

end Invariants

section CanonizeAndRule3

variable {β : Type*} [DecidableEq β]

/-- Skip-count canonicalization `canonizeAux` preserves `InnerInv`, leaves `nodes` and `remainder`
unchanged, and when `st.activeLen ≤ fuel` returns a canonical active point (either `activeLen = 0`
or `0 < activeLen < edgeLen` along the active child edge). -/
theorem canonizeAux_preserves_innerInv {w : Array β} {i : ℕ} (fuel : ℕ)
    {st : UkkonenState β} {lastNew : Option ℕ} {label : ℕ → List β}
    (hI : InnerInv w i st lastNew label) (hrem : 0 < st.remainder) (hfuel : st.activeLen ≤ fuel) :
    let st' := canonizeAux w i fuel st
    InnerInv w i st' lastNew label ∧
      st'.nodes = st.nodes ∧
      st'.remainder = st.remainder ∧
      (0 < st'.activeLen →
        ∃ (c : β) (ch : ℕ) (hch : ch < st'.nodes.size) (hact' : st'.activeNode < st'.nodes.size),
          w[i - st'.activeLen]? = some c ∧
          (c, ch) ∈ (st'.nodes[st'.activeNode]'hact').children ∧
          st'.activeLen < (st'.nodes[ch]'hch).edgeLen (i + 1) ∧
          (st'.nodes[ch]'hch).edgeStart + st'.activeLen < i ∧
          label st'.activeNode ++
              arrSlice w (st'.nodes[ch]'hch).edgeStart
                ((st'.nodes[ch]'hch).edgeStart + st'.activeLen) =
            arrSlice w (i + 1 - st'.remainder) i) := by
  induction fuel generalizing st with
  | zero =>
    have hlen0 : st.activeLen = 0 := by omega
    simp only [canonizeAux_zero]
    exact ⟨hI, trivial, trivial, fun hpos ↦ by omega⟩
  | succ f ih =>
    rw [canonizeAux_succ]
    by_cases hlen : 0 < st.activeLen
    · simp only [hlen, ↓reduceIte]
      have hdep := hI.active_depth hrem
      have hrem_le := hI.rem_le
      have hhi := hI.hi
      have hsub_lt : i - st.activeLen < w.size := by omega
      have hsub_lt_i : i - st.activeLen < i := by omega
      have hw_some : w[i - st.activeLen]? = some (w[i - st.activeLen]'hsub_lt) :=
        Array.getElem?_eq_getElem hsub_lt
      have hnd_some : st.nodes[st.activeNode]? = some (st.nodes[st.activeNode]'hI.active_lt) :=
        Array.getElem?_eq_getElem hI.active_lt
      rw [hw_some, hnd_some]
      dsimp only
      set c := w[i - st.activeLen]'hsub_lt
      -- Locate a witness node `v` containing `activeStr = arrSlice w (i + 1 - st.remainder) i`
      obtain ⟨v, hv, hv_pref⟩ := hI.old_suffixes_present (i + 1 - st.remainder) (by omega)
      have hact_path := hI.active_path hrem
      have hpref_u : label st.activeNode <+: label v := by
        have hp1 : label st.activeNode <+: arrSlice w (i + 1 - st.remainder) i :=
          ⟨_, hact_path⟩
        exact hp1.trans hv_pref
      have hlen_act_str : (arrSlice w (i + 1 - st.remainder) i).length = st.remainder - 1 := by
        rw [arrSlice_length w (by omega) (by omega)]; omega
      have hlt_uv : (label st.activeNode).length < (label v).length := by
        have := hv_pref.length_le
        omega
      obtain ⟨ch, hch, hmem_raw, hsub_ch⟩ :=
        exists_child_of_strict_prefix hI.valid hI.active_lt hv hpref_u hlt_uv
      have hchar_eq : (label v)[(label st.activeNode).length]'hlt_uv = c := by
        obtain ⟨r, hr⟩ := hv_pref
        have hidx1 : (label st.activeNode).length <
            (arrSlice w (i + 1 - st.remainder) i).length := by omega
        have h1 : (label v)[(label st.activeNode).length]'hlt_uv =
            (arrSlice w (i + 1 - st.remainder) i)[(label st.activeNode).length]'hidx1 := by
          have := List.getElem_append_left (bs := r)
            (h' := by rw [List.length_append]; omega) hidx1
          simpa only [hr] using this
        have h2 :
            (arrSlice w (i + 1 - st.remainder) i)[(label st.activeNode).length]'hidx1 = c := by
          rw [arrSlice_getElem w hidx1 (by omega)]
          congr 1; omega
        exact h1.trans h2
      rw [hchar_eq] at hmem_raw
      have hlook : (st.nodes[st.activeNode]'hI.active_lt).lookupChild c = some ch :=
        (STNode.lookupChild_eq_some_iff (hI.valid.children_keys_nodup _ hI.active_lt)).mpr hmem_raw
      have hch_some : st.nodes[ch]? = some (st.nodes[ch]'hch) := Array.getElem?_eq_getElem hch
      simp only [hlook, hch_some]
      obtain ⟨_, hch_ne0, hst_lt, hen_le, _, hlab_ch⟩ :=
        hI.valid.child_valid st.activeNode hI.active_lt c ch hmem_raw
      obtain ⟨_, hlab_ch_len, heLen_pos⟩ :=
        hI.valid.child_label_length hI.active_lt hmem_raw
      have hp_ch_v : label ch <+: label v := hI.valid.prefix_of_inSubtree hsub_ch
      by_cases hstep : (st.nodes[ch]'hch).edgeLen (i + 1) ≤ st.activeLen
      · have hcond : 0 < (st.nodes[ch]'hch).edgeLen (i + 1) ∧
            (st.nodes[ch]'hch).edgeLen (i + 1) ≤ st.activeLen := ⟨heLen_pos, hstep⟩
        simp only [hcond, and_self, ↓reduceIte]
        set eLen := (st.nodes[ch]'hch).edgeLen (i + 1)
        have hpref_ch_str : label ch <+: arrSlice w (i + 1 - st.remainder) i :=
          prefix_of_prefix_of_length_le hp_ch_v hv_pref (by omega)
        have hnew_path :
            label ch ++ arrSlice w (i - (st.activeLen - eLen)) i =
              arrSlice w (i + 1 - st.remainder) i := by
          have htake : (arrSlice w (i + 1 - st.remainder) i).take (label ch).length = label ch := by
            obtain ⟨r, hr⟩ := hpref_ch_str
            rw [← hr, List.take_left]
          have hch_eq :
              label ch = arrSlice w (i + 1 - st.remainder) (i - (st.activeLen - eLen)) := by
            rw [← htake]
            apply List.ext_getElem
            · rw [List.length_take, arrSlice_length w (by omega) (by omega),
                arrSlice_length w (by omega) (by omega)]
              omega
            · intro k hk1 hk2
              rw [List.getElem_take, arrSlice_getElem w _ (by omega),
                arrSlice_getElem w hk2 (by omega)]
          rw [hch_eq, arrSlice_append w (by omega) (by omega) (by omega)]
        have hI_next : InnerInv w i
            { st with
              activeNode := ch
              activeLen := st.activeLen - eLen
              canonSteps := st.canonSteps + 1 } lastNew label :=
          { hi := hI.hi
            valid := hI.valid
            rem_le := hI.rem_le
            leaf_is_suffix := hI.leaf_is_suffix
            suffix_has_leaf := hI.suffix_has_leaf
            old_suffixes_present := hI.old_suffixes_present
            internal_old := hI.internal_old
            active_lt := hch
            active_depth := fun _ ↦ by dsimp only; omega
            active_path := fun _ ↦ by dsimp only; exact hnew_path
            active_zero := fun h0 ↦ by dsimp only at h0; omega
            suffixLink_valid := hI.suffixLink_valid
            lastNew_inv := by
              cases lastNew with
              | none => trivial
              | some _ => exact hI.lastNew_inv }
        exact ih hI_next hrem (by dsimp only; omega)
      · have hnot : ¬ (0 < (st.nodes[ch]'hch).edgeLen (i + 1) ∧
            (st.nodes[ch]'hch).edgeLen (i + 1) ≤ st.activeLen) := fun h ↦ hstep h.2
        simp only [hnot, ↓reduceIte]
        have hlt_edge : st.activeLen < (st.nodes[ch]'hch).edgeLen (i + 1) := by omega
        have hsplit_lt_i : (st.nodes[ch]'hch).edgeStart + st.activeLen < i := by
          by_cases hleaf : (st.nodes[ch]'hch).children = []
          · have hopen := (hI.valid.leaf_iff_open ch hch (by omega)).mp hleaf
            have hres := STNode.resolvedEnd_none hopen (i + 1)
            have hjl := (hI.leaf_is_suffix ch hch (by omega) hleaf).1
            rw [STNode.edgeLen_eq_sub, hres] at hlab_ch_len
            omega
          · have hint := (hI.internal_old ch hch hleaf).1
            rw [STNode.edgeLen_eq_sub] at hlt_edge
            omega
        have hslice_eq :
            label st.activeNode ++
                arrSlice w (st.nodes[ch]'hch).edgeStart
                  ((st.nodes[ch]'hch).edgeStart + st.activeLen) =
              arrSlice w (i + 1 - st.remainder) i := by
          have hp1 : label st.activeNode ++
              arrSlice w (st.nodes[ch]'hch).edgeStart
                ((st.nodes[ch]'hch).edgeStart + st.activeLen) <+: label ch := by
            rw [hlab_ch, STNode.edgeLabel_eq_arrSlice]
            obtain ⟨r, hr⟩ := arrSlice_prefix_of_le w
              (l := (st.nodes[ch]'hch).edgeStart)
              (r₁ := (st.nodes[ch]'hch).edgeStart + st.activeLen)
              (r₂ := (st.nodes[ch]'hch).resolvedEnd (i + 1))
              (by omega) (by rw [STNode.edgeLen_eq_sub] at hlt_edge; omega) (by omega)
            exact ⟨r, by rw [List.append_assoc, hr]⟩
          apply eq_of_prefix_of_prefix_of_length_eq (hp1.trans hp_ch_v) hv_pref
          rw [List.length_append, arrSlice_length w (by omega) (by omega), hlen_act_str]
          omega
        exact ⟨hI, trivial, trivial, fun _ ↦
          ⟨c, ch, hch, hI.active_lt, hw_some, hmem_raw, hlt_edge, hsplit_lt_i, hslice_eq⟩⟩
    · simp only [hlen, ↓reduceIte]
      exact ⟨hI, trivial, trivial, fun hpos ↦ False.elim hpos⟩

end CanonizeAndRule3

section Rule3Completion

variable {β : Type*}

/-- Rule 3 show-stopper completion: if `arrSlice w (i + 1 - st1.remainder) (i + 1)` already occurs
as a prefix of `label ch` for some node `ch`, and `lastNew` is wired to `st1.activeNode`, then the
resulting state satisfies `PhaseInv w (i + 1)`. -/
theorem innerInv_rule3_to_phaseInv {w : Array β} {i : ℕ} {st1 : UkkonenState β}
    {lastNew : Option ℕ} {label : ℕ → List β}
    (hI : InnerInv w i st1 lastNew label) (hrem : 0 < st1.remainder)
    (ch : ℕ) (hch : ch < st1.nodes.size)
    (hpref_ch : arrSlice w (i + 1 - st1.remainder) (i + 1) <+: label ch)
    (hlast_match : ∀ prev, lastNew = some prev → (label prev).tail = label st1.activeNode) :
    PhaseInv w (i + 1)
      { st1 with
        nodes := setSuffixLink st1.nodes lastNew st1.activeNode
        activeLen := st1.activeLen + 1
        rule3Steps := st1.rule3Steps + 1 } label := by
  have hhi := hI.hi
  have hrem_le := hI.rem_le
  have hdep := hI.active_depth hrem
  have hno0 : lastNew ≠ some 0 := by
    intro h0
    rw [h0] at hI
    obtain ⟨_, _, hpos, _⟩ := hI.lastNew_inv
    omega
  have hvalid' := validTreeAt_setSuffixLink hI.valid lastNew st1.activeNode hno0
  -- First show `arrSlice w (i + 1 - st1.remainder) (i + 1)` occurs inside `w[0..i)`.
  have hoccurs_old : ∃ k, k + st1.remainder ≤ i ∧
      arrSlice w (i + 1 - st1.remainder) (i + 1) = arrSlice w k (k + st1.remainder) := by
    by_cases hleaf : (st1.nodes[ch]'hch).children = []
    · by_cases hch0 : ch = 0
      · subst hch0
        have := hpref_ch.length_le
        rw [hI.valid.root_label, List.length_nil, arrSlice_length w (by omega) (by omega)] at this
        omega
      · obtain ⟨hjl, hlsuf⟩ := hI.leaf_is_suffix ch hch (by omega) hleaf
        set jch := (i + 1) - (label ch).length
        have hjch_le : jch + st1.remainder ≤ i := by omega
        refine ⟨jch, hjch_le, ?_⟩
        have hlen_l : (arrSlice w (i + 1 - st1.remainder) (i + 1)).length = st1.remainder := by
          rw [arrSlice_length w (by omega) (by omega)]; omega
        have hp1 : arrSlice w jch (jch + st1.remainder) <+: label ch := by
          rw [hlsuf]
          exact arrSlice_prefix_of_le w (by omega) (by omega) (by omega)
        exact eq_of_prefix_of_prefix_of_length_eq hpref_ch hp1 (by
          rw [hlen_l, arrSlice_length w (by omega) (by omega)]; omega)
    · obtain ⟨_, k, hk_le, hk_eq⟩ := hI.internal_old ch hch hleaf
      have hlen_l : (arrSlice w (i + 1 - st1.remainder) (i + 1)).length = st1.remainder := by
        rw [arrSlice_length w (by omega) (by omega)]; omega
      have hlen_pref := hpref_ch.length_le
      rw [hlen_l] at hlen_pref
      refine ⟨k, by omega, ?_⟩
      have hp1 : arrSlice w k (k + st1.remainder) <+: label ch := by
        rw [hk_eq]
        exact arrSlice_prefix_of_le w (by omega) (by omega) (by omega)
      exact eq_of_prefix_of_prefix_of_length_eq hpref_ch hp1 (by
        rw [hlen_l, arrSlice_length w (by omega) (by omega)]; omega)
  have hsz := size_setSuffixLink st1.nodes lastNew st1.activeNode
  refine
    { valid := hvalid'
      rem_le := hrem_le
      leaf_is_suffix := fun v hv hv0 hleaf ↦ by
        have hv0' : v < st1.nodes.size := by dsimp only at hv; omega
        have hf := getElem_setSuffixLink_fields st1.nodes lastNew st1.activeNode v hv0'
        dsimp only at hleaf
        rw [hf.2.2.1] at hleaf
        exact hI.leaf_is_suffix v hv0' hv0 hleaf
      suffix_has_leaf := fun j hj ↦ by
        obtain ⟨v, hv, hv0, hleaf, hlab⟩ := hI.suffix_has_leaf j hj
        have hf := getElem_setSuffixLink_fields st1.nodes lastNew st1.activeNode v hv
        exact ⟨v, by dsimp only; omega, hv0, by dsimp only; rw [hf.2.2.1]; exact hleaf, hlab⟩
      all_suffixes_present := fun j hj ↦ by
        by_cases hlt : j < i + 1 - st1.remainder
        · obtain ⟨v, hv, _, _, hlab⟩ := hI.suffix_has_leaf j hlt
          exact ⟨v, by dsimp only; omega, by rw [hlab]⟩
        · obtain ⟨k, hk_le, hk_eq⟩ := hoccurs_old
          set j₀ := i + 1 - st1.remainder
          set k' := k + (j - j₀)
          have hk'_lt : k' < i := by omega
          obtain ⟨v, hv, hv_pref⟩ := hI.old_suffixes_present k' hk'_lt
          refine ⟨v, by dsimp only; omega, ?_⟩
          have hsuf_eq : arrSlice w j (i + 1) = arrSlice w k' (k + st1.remainder) := by
            have hdrop := congrArg (List.drop (j - j₀)) hk_eq
            have h1 : (arrSlice w j₀ (i + 1)).drop (j - j₀) = arrSlice w j (i + 1) := by
              apply List.ext_getElem
              · rw [List.length_drop, arrSlice_length w (by omega) (by omega),
                  arrSlice_length w (by omega) (by omega)]
                omega
              · intro r hr1 hr2
                rw [List.getElem_drop, arrSlice_getElem w _ (by omega),
                  arrSlice_getElem w hr2 (by omega)]
                congr 1; omega
            have h2 : (arrSlice w k (k + st1.remainder)).drop (j - j₀) =
                arrSlice w k' (k + st1.remainder) := by
              apply List.ext_getElem
              · rw [List.length_drop, arrSlice_length w (by omega) (by omega),
                  arrSlice_length w (by omega) (by omega)]
                omega
              · intro r hr1 hr2
                rw [List.getElem_drop, arrSlice_getElem w _ (by omega),
                  arrSlice_getElem w hr2 (by omega)]
                congr 1; omega
            rw [← h1, hdrop, h2]
          rw [hsuf_eq]
          exact (arrSlice_prefix_of_le w (by omega) hk_le (by omega)).trans hv_pref
      active_lt := by dsimp only; rw [hsz]; exact hI.active_lt
      active_depth := by dsimp only; omega
      active_path := by
        dsimp only
        have hidx : i + 1 - (st1.activeLen + 1) = i - st1.activeLen := by omega
        rw [hidx, arrSlice_append_singleton w (by omega) hhi, ← List.append_assoc,
          hI.active_path hrem, arrSlice_append_singleton w (by omega) hhi]
      suffixLink_valid := fun v hv hv0 hne ↦ by
        have hv' : v < st1.nodes.size := by dsimp only at hv; omega
        have hf := getElem_setSuffixLink_fields st1.nodes lastNew st1.activeNode v hv'
        dsimp only at hne ⊢
        rw [hf.2.2.1] at hne
        rw [hf.2.2.2]
        by_cases hln : lastNew = some v
        · simp only [hln, ↓reduceIte]
          exact ⟨by rw [size_setSuffixLink]; exact hI.active_lt, (hlast_match v hln).symm⟩
        · simp only [hln, ↓reduceIte]
          obtain ⟨hu, hlink⟩ := hI.suffixLink_valid v hv' hv0 hne hln
          exact ⟨by rw [size_setSuffixLink]; exact hu, hlink⟩ }

end Rule3Completion

end Papers.arxiv_2512_16927
