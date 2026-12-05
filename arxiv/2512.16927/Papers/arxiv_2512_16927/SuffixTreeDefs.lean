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

public import Papers.arxiv_2512_16927.SuffixTrie

/-!
# Compressed Suffix Tree Data Structures, Invariants, and Linear Space Bounds

Core data structures and mathematical specification for compressed Suffix Trees with coordinate-pair
edge slices and suffix-link attributes, as used in Sections I, III.B, IV.B.2, and V of Xinyu Guan
and Shaohua Zhang, *"Optimizing Text Search: A Novel Pattern Matching Algorithm Based on Ukkonen's
Approach"* (`arXiv:2512.16927`).

## Main definitions

- `arrSlice`: substring slice `w[l..r)` of an array `w`.
- `STNode` and `SuffixTree`: compressed Suffix Tree node with incoming edge coordinates
  `(edgeStart, edgeEnd)`, suffix-link pointer `suffixLink`, and outgoing children list.
- `ValidTreeAt`: structural and semantic invariant of a compressed suffix tree arena over prefix
  `w[0..pos)`.
- `IsSuffixTreeWith` and `IsSuffixTree`: full Suffix Tree specification including leaf-suffix
  bijection and suffix-link validity.
- `InSubtree`: transitive child reachability inside a Suffix Tree arena.
- `IsRightBranching`: textbook right-branching predicate for substrings of `w`.

## Main results

- `ValidTreeAt.parent_unique` and `ValidTreeAt.inSubtree_iff_prefix`: unique parentage and exact
  equivalence between subtree membership and path-label prefixes.
- `IsSuffixTreeWith.leaf_startIndex_eq`: exact depth-adjusted leaf start-index identity
  `w.size - (label v).length = edgeStart - parentDepth` underlying Section III.B.2.
- `IsSuffixTree.nodeCount_le` and `IsSuffixTree.nodeCount_terminated_le`: general linear node
  bounds `nodes.size ≤ 2 * w.size` (and `≤ 2 * t.length + 1` for nonempty `t`) for every compressed
  Suffix Tree.
- `IsRightBranching.tail`: Ukkonen's suffix-link existence theorem for branching internal strings.
-/

public section

namespace Papers.arxiv_2512_16927

section ArraySlice

variable {β : Type*}

/-- Substring slice `w[l..r)` of array `w` represented as a list. -/
@[expose] def arrSlice (w : Array β) (l r : ℕ) : List β :=
  (w.toList.drop l).take (r - l)

/-- Length of `arrSlice w l r` when `l ≤ r ≤ w.size`. -/
theorem arrSlice_length (w : Array β) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ w.size) :
    (arrSlice w l r).length = r - l := by
  simp only [arrSlice, List.length_take, List.length_drop, Array.length_toList]
  omega

/-- Empty slice whenever `r ≤ l`. -/
@[simp]
theorem arrSlice_eq_nil_of_ge (w : Array β) {l r : ℕ} (h : r ≤ l) :
    arrSlice w l r = [] := by
  have h0 : r - l = 0 := Nat.sub_eq_zero_of_le h
  simp [arrSlice, h0]

/-- Element lookup in `arrSlice w l r`. -/
theorem arrSlice_getElem (w : Array β) {l r k : ℕ} (hk : k < (arrSlice w l r).length)
    (hr : r ≤ w.size) :
    (arrSlice w l r)[k]'hk = w[l + k]'(by
      simp only [arrSlice, List.length_take, List.length_drop, Array.length_toList] at hk
      omega) := by
  simp only [arrSlice, List.getElem_take, List.getElem_drop, Array.getElem_toList]

/-- Single-character slice `w[i..i+1)`. -/
theorem arrSlice_singleton (w : Array β) {i : ℕ} (hi : i < w.size) :
    arrSlice w i (i + 1) = [w[i]'hi] := by
  apply List.ext_getElem
  · rw [arrSlice_length w (by omega) (by omega)]; simp
  · intro k hk1 hk2
    have hk0 : k = 0 := by simp at hk2; omega
    subst hk0
    rw [arrSlice_getElem w hk1 (by omega)]
    simp

/-- Concatenation of adjacent slices `w[a..b) ++ w[b..c) = w[a..c)`. -/
theorem arrSlice_append (w : Array β) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ w.size) :
    arrSlice w a b ++ arrSlice w b c = arrSlice w a c := by
  apply List.ext_getElem
  · rw [List.length_append, arrSlice_length w hab (by omega), arrSlice_length w hbc hc,
      arrSlice_length w (by omega) hc]
    omega
  · intro k hk1 hk2
    rw [arrSlice_getElem w hk2 hc]
    by_cases hlt : k < (arrSlice w a b).length
    · rw [List.getElem_append_left hlt, arrSlice_getElem w hlt (by omega)]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      rw [arrSlice_getElem w _ hc]
      have hlab : (arrSlice w a b).length = b - a := arrSlice_length w hab (by omega)
      congr 1
      omega

/-- Extending a slice by one element on the right. -/
theorem arrSlice_append_singleton (w : Array β) {l r : ℕ} (hlr : l ≤ r) (hr : r < w.size) :
    arrSlice w l (r + 1) = arrSlice w l r ++ [w[r]'hr] := by
  rw [← arrSlice_singleton w hr, arrSlice_append w hlr (by omega) (by omega)]

/-- Peeling off the first element of a non-empty slice. -/
theorem arrSlice_cons (w : Array β) {l r : ℕ} (hlr : l < r) (hr : r ≤ w.size) :
    arrSlice w l r = w[l]'(by omega) :: arrSlice w (l + 1) r := by
  have h := arrSlice_append w (a := l) (b := l + 1) (c := r) (by omega) (by omega) hr
  rw [arrSlice_singleton w (by omega), List.singleton_append] at h
  exact h.symm

/-- Tail of a non-empty slice drops its starting index by `1`. -/
theorem arrSlice_tail (w : Array β) {l r : ℕ} (hlr : l < r) (hr : r ≤ w.size) :
    (arrSlice w l r).tail = arrSlice w (l + 1) r := by
  rw [arrSlice_cons w hlr hr, List.tail_cons]

/-- Slice to the end of `w` equals `w.toList.drop l`. -/
theorem arrSlice_end (w : Array β) (l : ℕ) :
    arrSlice w l w.size = w.toList.drop l := by
  unfold arrSlice
  rw [List.take_of_length_le]
  simp only [List.length_drop, Array.length_toList]
  omega

/-- Leading character of a non-empty slice. -/
theorem arrSlice_head? (w : Array β) {l r : ℕ} (hlr : l < r) (hr : r ≤ w.size) :
    (arrSlice w l r).head? = some (w[l]'(by omega)) := by
  rw [arrSlice_cons w hlr hr, List.head?_cons]

/-- Prefix monotonicity in the right endpoint of `arrSlice`. -/
theorem arrSlice_prefix_of_le (w : Array β) {l r₁ r₂ : ℕ} (hlr₁ : l ≤ r₁) (hr : r₁ ≤ r₂)
    (hr₂ : r₂ ≤ w.size) :
    arrSlice w l r₁ <+: arrSlice w l r₂ :=
  ⟨arrSlice w r₁ r₂, arrSlice_append w hlr₁ hr hr₂⟩

/-- Empty slice `arrSlice w i i = []`. -/
theorem arrSlice_self (w : Array β) (i : ℕ) : arrSlice w i i = [] := by
  unfold arrSlice; simp

end ArraySlice

section SuffixTreeStructures

/-- A node in a compressed Suffix Tree storing coordinate-pair edge parameters
`(edgeStart, edgeEnd)`, a suffix-link pointer `suffixLink`, and outgoing children indexed by
leading character (§I L21–23, §III.B). -/
@[ext]
structure STNode (β : Type*) where
  /-- Start index in the text array of this node's incoming edge (`0` at the root). -/
  edgeStart : ℕ
  /-- Fixed end index `some e` for internal nodes, or `none` for open-ended leaves (Rule 1). -/
  edgeEnd : Option ℕ
  /-- Suffix-link target node ID (`0` for the root or default). -/
  suffixLink : ℕ
  /-- Outgoing child edges `(firstChar, childNodeId)`. -/
  children : List (β × ℕ)

/-- Compressed Suffix Tree over `text : Array β` represented as a flat node arena rooted at `0`. -/
@[ext]
structure SuffixTree (β : Type*) where
  /-- Underlying text array (typically `(terminated t).toArray`). -/
  text : Array β
  /-- Arena of tree nodes with root at index `0`. -/
  nodes : Array (STNode β)

variable {β : Type*}

/-- Resolved end coordinate of node `nd`'s incoming edge at prefix length `pos`: open-ended leaves
(`edgeEnd = none`) automatically extend to `pos` (Ukkonen's Rule 1). -/
@[expose] def STNode.resolvedEnd (nd : STNode β) (pos : ℕ) : ℕ :=
  nd.edgeEnd.getD pos

/-- Length of node `nd`'s incoming edge at prefix length `pos`. -/
@[expose] def STNode.edgeLen (nd : STNode β) (pos : ℕ) : ℕ :=
  nd.resolvedEnd pos - nd.edgeStart

/-- Substring spelled by node `nd`'s incoming edge in `w` at prefix length `pos`. -/
@[expose] def STNode.edgeLabel (nd : STNode β) (w : Array β) (pos : ℕ) : List β :=
  arrSlice w nd.edgeStart (nd.resolvedEnd pos)

/-- Look up the child node ID of `nd` along outgoing edge starting with character `c`. -/
@[expose] def STNode.lookupChild [DecidableEq β] (nd : STNode β) (c : β) : Option ℕ :=
  (nd.children.find? fun p ↦ p.1 == c).map Prod.snd

/-- Update or insert the child pointer for leading character `c` in a child association list. -/
@[expose] def updateChildList [DecidableEq β] (c : β) (ch : ℕ) :
    List (β × ℕ) → List (β × ℕ)
  | [] => [(c, ch)]
  | (k, v) :: rest => if k = c then (k, ch) :: rest else (k, v) :: updateChildList c ch rest

/-- Replace or add the outgoing edge for leading character `c` in `nd`. -/
@[expose] def STNode.setChild [DecidableEq β] (nd : STNode β) (c : β) (ch : ℕ) : STNode β :=
  { nd with children := updateChildList c ch nd.children }

/-- Open-ended leaf edge resolves to the current phase position `pos`. -/
theorem STNode.resolvedEnd_none {nd : STNode β} (h : nd.edgeEnd = none) (pos : ℕ) :
    nd.resolvedEnd pos = pos := by
  simp [STNode.resolvedEnd, h]

/-- Fixed internal edge resolves to its stored end coordinate `e`. -/
theorem STNode.resolvedEnd_some {nd : STNode β} {e : ℕ} (h : nd.edgeEnd = some e) (pos : ℕ) :
    nd.resolvedEnd pos = e := by
  simp [STNode.resolvedEnd, h]

/-- `resolvedEnd` depends only on `edgeEnd`. -/
theorem STNode.resolvedEnd_congr {nd₁ nd₂ : STNode β} (h : nd₁.edgeEnd = nd₂.edgeEnd) (pos : ℕ) :
    nd₁.resolvedEnd pos = nd₂.resolvedEnd pos := by
  simp [STNode.resolvedEnd, h]

/-- `resolvedEnd` on an explicit node literal with `edgeEnd = none`. -/
@[simp]
theorem STNode.resolvedEnd_mk_none (s sl : ℕ) (chs : List (β × ℕ)) (pos : ℕ) :
    (STNode.mk s none sl chs).resolvedEnd pos = pos := rfl

/-- `resolvedEnd` on an explicit node literal with `edgeEnd = some e`. -/
@[simp]
theorem STNode.resolvedEnd_mk_some (s e sl : ℕ) (chs : List (β × ℕ)) (pos : ℕ) :
    (STNode.mk s (some e) sl chs).resolvedEnd pos = e := rfl

/-- Characterization of `STNode.edgeLen` as the coordinate span `resolvedEnd pos - edgeStart`. -/
theorem STNode.edgeLen_eq_sub (nd : STNode β) (pos : ℕ) :
    nd.edgeLen pos = nd.resolvedEnd pos - nd.edgeStart := rfl

/-- Characterization of `STNode.edgeLabel` as the array slice `[edgeStart .. resolvedEnd pos)`. -/
theorem STNode.edgeLabel_eq_arrSlice (nd : STNode β) (w : Array β) (pos : ℕ) :
    nd.edgeLabel w pos = arrSlice w nd.edgeStart (nd.resolvedEnd pos) := rfl

/-- Length of `nd.edgeLabel w pos` equals `nd.edgeLen pos` whenever coordinates are in range. -/
theorem STNode.edgeLabel_length {nd : STNode β} {w : Array β} {pos : ℕ}
    (hle : nd.edgeStart ≤ nd.resolvedEnd pos) (hpos : nd.resolvedEnd pos ≤ w.size) :
    (nd.edgeLabel w pos).length = nd.edgeLen pos :=
  arrSlice_length w hle hpos

/-- `edgeLabel` depends only on `edgeStart` and `edgeEnd`. -/
theorem STNode.edgeLabel_congr {nd₁ nd₂ : STNode β} (hs : nd₁.edgeStart = nd₂.edgeStart)
    (he : nd₁.edgeEnd = nd₂.edgeEnd) (w : Array β) (pos : ℕ) :
    nd₁.edgeLabel w pos = nd₂.edgeLabel w pos := by
  simp [STNode.edgeLabel, STNode.resolvedEnd, hs, he]

/-- `STNode.setChild` preserves `edgeStart`. -/
@[simp]
theorem STNode.setChild_edgeStart [DecidableEq β] (nd : STNode β) (c : β) (ch : ℕ) :
    (nd.setChild c ch).edgeStart = nd.edgeStart := rfl

/-- `STNode.setChild` preserves `edgeEnd`. -/
@[simp]
theorem STNode.setChild_edgeEnd [DecidableEq β] (nd : STNode β) (c : β) (ch : ℕ) :
    (nd.setChild c ch).edgeEnd = nd.edgeEnd := rfl

/-- `STNode.setChild` preserves `suffixLink`. -/
@[simp]
theorem STNode.setChild_suffixLink [DecidableEq β] (nd : STNode β) (c : β) (ch : ℕ) :
    (nd.setChild c ch).suffixLink = nd.suffixLink := rfl

/-- `STNode.setChild` updates `children` via `updateChildList`. -/
@[simp]
theorem STNode.setChild_children [DecidableEq β] (nd : STNode β) (c : β) (ch : ℕ) :
    (nd.setChild c ch).children = updateChildList c ch nd.children := rfl

/-- Lookup lemma connecting `STNode.lookupChild` with membership in `nd.children` when keys are
distinct. -/
theorem STNode.lookupChild_eq_some_iff [DecidableEq β] {nd : STNode β}
    (hnodup : (nd.children.map Prod.fst).Nodup) {c : β} {ch : ℕ} :
    nd.lookupChild c = some ch ↔ (c, ch) ∈ nd.children := by
  cases nd with
  | mk es ee sl chs =>
    dsimp only [STNode.lookupChild] at hnodup ⊢
    induction chs with
    | nil => simp
    | cons hd rest ih =>
      rcases hd with ⟨k, v⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.find?_cons, List.mem_cons]
      by_cases hkc : k = c
      · subst hkc
        simp only [beq_self_eq_true, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
        constructor
        · intro hv; exact Or.inl hv.symm
        · rintro (rfl | hmem)
          · rfl
          · exfalso
            exact hnodup.1 (List.mem_map.mpr ⟨(k, ch), hmem, rfl⟩)
      · have hne : (k == c) = false := beq_false_of_ne hkc
        simp only [hne, Prod.mk.injEq, Ne.symm hkc, false_and, false_or]
        exact ih hnodup.2

/-- Lookup returns `none` iff no child edge has leading character `c`. -/
theorem STNode.lookupChild_eq_none_iff [DecidableEq β] {nd : STNode β} {c : β} :
    nd.lookupChild c = none ↔ ∀ ch, (c, ch) ∉ nd.children := by
  unfold STNode.lookupChild
  simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  constructor
  · intro h ch hmem
    exact h (c, ch) hmem rfl
  · intro h p hp heq
    rcases p with ⟨k, ch⟩
    dsimp only at heq
    subst heq
    exact h ch hp

private theorem mem_map_fst_updateChildList [DecidableEq β] (c : β) (ch : ℕ) (l : List (β × ℕ))
    {x : β} (hx : x ∈ (updateChildList c ch l).map Prod.fst) :
    x = c ∨ x ∈ l.map Prod.fst := by
  induction l with
  | nil =>
    simp only [updateChildList, List.map_cons, List.map_nil, List.mem_singleton] at hx
    exact Or.inl hx
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [updateChildList] at hx
    split_ifs at hx with hkc
    · simp only [List.map_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · simp only [List.map_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inr (Or.inl rfl)
      · rcases ih hrest with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

/-- Keys of `updateChildList c ch l` remain duplicate-free whenever keys of `l` are. -/
theorem nodup_map_fst_updateChildList [DecidableEq β] (c : β) (ch : ℕ) {l : List (β × ℕ)}
    (hl : (l.map Prod.fst).Nodup) :
    ((updateChildList c ch l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [updateChildList]
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at hl
    simp only [updateChildList]
    split_ifs with hkc
    · simp only [List.map_cons, List.nodup_cons]
      exact hl
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem
      rcases mem_map_fst_updateChildList c ch rest hmem with rfl | hin
      · exact hkc rfl
      · exact hl.1 hin

/-- Membership characterization for `updateChildList c ch l` when keys of `l` are distinct. -/
theorem mem_updateChildList_iff [DecidableEq β] (c : β) (ch : ℕ) {l : List (β × ℕ)}
    (hl : (l.map Prod.fst).Nodup) {a : β} {u : ℕ} :
    (a, u) ∈ updateChildList c ch l ↔ (a = c ∧ u = ch) ∨ (a ≠ c ∧ (a, u) ∈ l) := by
  induction l with
  | nil =>
    simp [updateChildList]
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at hl
    simp only [updateChildList, List.mem_cons, Prod.mk.injEq]
    by_cases hkc : k = c
    · subst hkc
      simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | hmem)
        · exact Or.inl ⟨rfl, rfl⟩
        · have hak : a ≠ k := by
            intro h; subst h
            exact hl.1 (List.mem_map.mpr ⟨(a, u), hmem, rfl⟩)
          exact Or.inr ⟨hak, Or.inr hmem⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hak, (⟨rfl, rfl⟩ | hmem)⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact absurd rfl hak
        · exact Or.inr hmem
    · simp only [hkc, ↓reduceIte, List.mem_cons, Prod.mk.injEq, ih hl.2]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hac, hmem⟩)
        · exact Or.inr ⟨hkc, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hac, Or.inr hmem⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hac, (⟨rfl, rfl⟩ | hmem)⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨hac, hmem⟩)

/-- `updateChildList c ch l` is always nonempty. -/
theorem updateChildList_ne_nil [DecidableEq β] (c : β) (ch : ℕ) (l : List (β × ℕ)) :
    updateChildList c ch l ≠ [] := by
  cases l with
  | nil => simp [updateChildList]
  | cons hd rest =>
    rcases hd with ⟨k, v⟩
    simp only [updateChildList]
    split_ifs <;> simp

/-- Length of `updateChildList c ch l` is at least `l.length`. -/
theorem length_le_length_updateChildList [DecidableEq β] (c : β) (ch : ℕ) (l : List (β × ℕ)) :
    l.length ≤ (updateChildList c ch l).length := by
  induction l with
  | nil => simp [updateChildList]
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [updateChildList, List.length_cons]
    split_ifs <;> simp only [List.length_cons] <;> omega

end SuffixTreeStructures

section ValidTreeAndSpec

variable {β : Type*}

/-- Structural and semantic invariant of a compressed Suffix Tree arena `nodes` over prefix
`w[0..pos)` with path-label assignment `label : ℕ → List β`. -/
structure ValidTreeAt (w : Array β) (pos : ℕ) (nodes : Array (STNode β))
    (label : ℕ → List β) : Prop where
  /-- Prefix length `pos` does not exceed `w.size`. -/
  pos_le : pos ≤ w.size
  /-- Root node `0` exists in `nodes`. -/
  root_exists : 0 < nodes.size
  /-- Root has `edgeStart = 0`. -/
  root_edgeStart : (nodes[0]'root_exists).edgeStart = 0
  /-- Root has fixed `edgeEnd = some 0`. -/
  root_edgeEnd : (nodes[0]'root_exists).edgeEnd = some 0
  /-- Root's suffix link points to `0`. -/
  root_suffixLink : (nodes[0]'root_exists).suffixLink = 0
  /-- Root has empty path label `[]`. -/
  root_label : label 0 = []
  /-- Outgoing edges of every node have pairwise distinct leading characters. -/
  children_keys_nodup : ∀ (v : ℕ) (hv : v < nodes.size),
    ((nodes[v]'hv).children.map Prod.fst).Nodup
  /-- Every child edge `(c, ch)` of `v` points to a valid non-root node with a non-empty valid
  slice starting at `c`, extending `label v` to `label ch`. -/
  child_valid : ∀ (v : ℕ) (hv : v < nodes.size) (c : β) (ch : ℕ),
    (c, ch) ∈ (nodes[v]'hv).children →
      ∃ (hch : ch < nodes.size),
        ch ≠ 0 ∧
        (nodes[ch]'hch).edgeStart < (nodes[ch]'hch).resolvedEnd pos ∧
        (nodes[ch]'hch).resolvedEnd pos ≤ pos ∧
        w[(nodes[ch]'hch).edgeStart]? = some c ∧
        label ch = label v ++ (nodes[ch]'hch).edgeLabel w pos
  /-- Every non-root node has a parent in `nodes`. -/
  has_parent : ∀ u, 0 < u → u < nodes.size →
    ∃ (v : ℕ) (hv : v < nodes.size) (c : β), (c, u) ∈ (nodes[v]'hv).children
  /-- Non-root nodes are leaves (`children = []`) iff their edge end is open (`edgeEnd = none`). -/
  leaf_iff_open : ∀ (v : ℕ) (hv : v < nodes.size),
    0 < v → ((nodes[v]'hv).children = [] ↔ (nodes[v]'hv).edgeEnd = none)
  /-- Compression invariant: every non-root internal node has at least two outgoing children. -/
  internal_branching : ∀ (v : ℕ) (hv : v < nodes.size),
    0 < v → (nodes[v]'hv).children ≠ [] → 2 ≤ (nodes[v]'hv).children.length
  /-- Every node's path label is a substring of `w[0..pos)`. -/
  label_substr : ∀ v, v < nodes.size →
    ∃ j, j + (label v).length ≤ pos ∧ label v = arrSlice w j (j + (label v).length)
  /-- Distinct nodes in `nodes` carry distinct path labels. -/
  label_injective : ∀ u v, u < nodes.size → v < nodes.size → label u = label v → u = v

/-- Reachability (`InSubtree nodes u x`): node `x` lies in the subtree rooted at node `u`. -/
inductive InSubtree (nodes : Array (STNode β)) : ℕ → ℕ → Prop where
  | refl (u : ℕ) (hu : u < nodes.size) : InSubtree nodes u u
  | step {u v x : ℕ} {c : β} (hu : u < nodes.size) (hch : (c, v) ∈ (nodes[u]'hu).children)
      (hsub : InSubtree nodes v x) : InSubtree nodes u x

/-- Transitivity of subtree reachability. -/
theorem InSubtree.trans {nodes : Array (STNode β)} {u v x : ℕ}
    (h1 : InSubtree nodes u v) (h2 : InSubtree nodes v x) : InSubtree nodes u x := by
  induction h1 with
  | refl => exact h2
  | step hu hch _ ih => exact .step hu hch (ih h2)

/-- Exact child label length identity and positive edge length along any valid tree edge. -/
theorem ValidTreeAt.child_label_length {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) {v : ℕ} (hv : v < nodes.size)
    {c : β} {ch : ℕ} (hch : (c, ch) ∈ (nodes[v]'hv).children) :
    ∃ (hch_lt : ch < nodes.size),
      (label ch).length = (label v).length + (nodes[ch]'hch_lt).edgeLen pos ∧
      0 < (nodes[ch]'hch_lt).edgeLen pos := by
  obtain ⟨hch_lt, _, hstart_lt, hend_le, _, hlab⟩ := hT.child_valid v hv c ch hch
  refine ⟨hch_lt, ?_, by rw [STNode.edgeLen_eq_sub]; omega⟩
  rw [hlab, List.length_append, STNode.edgeLabel_length (by omega) (by have := hT.pos_le; omega)]

/-- Every child of a node in `ValidTreeAt` has strictly larger path-label length. -/
theorem ValidTreeAt.label_length_lt_of_child {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) {v : ℕ} (hv : v < nodes.size)
    {c : β} {ch : ℕ} (hch : (c, ch) ∈ (nodes[v]'hv).children) :
    (label v).length < (label ch).length := by
  obtain ⟨hch_lt, _, hstart_lt, hend_le, _, hlab⟩ := hT.child_valid v hv c ch hch
  rw [hlab, List.length_append]
  unfold STNode.edgeLabel
  rw [arrSlice_length w (by omega) (by have := hT.pos_le; omega)]
  omega

/-- Every node's path label has length at most `pos`. -/
theorem ValidTreeAt.label_length_le {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) {v : ℕ} (hv : v < nodes.size) :
    (label v).length ≤ pos := by
  obtain ⟨j, hj, _⟩ := hT.label_substr v hv
  omega

/-- Every non-root node has a strictly unique parent and edge character. -/
theorem ValidTreeAt.parent_unique {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label)
    {v₁ v₂ u : ℕ} (hv₁ : v₁ < nodes.size) (hv₂ : v₂ < nodes.size) {c₁ c₂ : β}
    (h₁ : (c₁, u) ∈ (nodes[v₁]'hv₁).children) (h₂ : (c₂, u) ∈ (nodes[v₂]'hv₂).children) :
    v₁ = v₂ ∧ c₁ = c₂ := by
  obtain ⟨hu, _, _, _, hc₁, hlab₁⟩ := hT.child_valid v₁ hv₁ c₁ u h₁
  obtain ⟨_, _, _, _, hc₂, hlab₂⟩ := hT.child_valid v₂ hv₂ c₂ u h₂
  have hlab : label v₁ = label v₂ := List.append_cancel_right (hlab₁.symm.trans hlab₂)
  exact ⟨hT.label_injective v₁ v₂ hv₁ hv₂ hlab, Option.some.inj (hc₁.symm.trans hc₂)⟩

/-- Every node's child ID list has no duplicate node IDs. -/
theorem ValidTreeAt.children_snd_nodup {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) {v : ℕ} (hv : v < nodes.size) :
    ((nodes[v]'hv).children.map Prod.snd).Nodup := by
  have hfst := hT.children_keys_nodup v hv
  have hkey : ∀ p ∈ (nodes[v]'hv).children,
      ∃ hp : p.2 < nodes.size, w[(nodes[p.2]'hp).edgeStart]? = some p.1 := by
    intro p hp
    obtain ⟨h1, _, _, _, h2, _⟩ := hT.child_valid v hv p.1 p.2 hp
    exact ⟨h1, h2⟩
  clear hT
  generalize (nodes[v]'hv).children = chs at hfst hkey ⊢
  induction chs with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨c, ch⟩
    simp only [List.map_cons, List.nodup_cons] at hfst ⊢
    refine ⟨?_, ih hfst.2 (fun p hp ↦ hkey p (List.mem_cons_of_mem _ hp))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨c', ch'⟩, hmem', rfl⟩
    obtain ⟨_, hc⟩ := hkey (c, ch') (List.mem_cons_self ..)
    obtain ⟨_, hc'⟩ := hkey (c', ch') (List.mem_cons_of_mem _ hmem')
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
    subst hcc
    exact hfst.1 (List.mem_map.mpr ⟨(c', ch'), hmem', rfl⟩)

/-- Every valid node is reachable from root `0`. -/
theorem ValidTreeAt.inSubtree_root {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) {u : ℕ} (hu : u < nodes.size) :
    InSubtree nodes 0 u := by
  induction hn : (label u).length using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    by_cases hu0 : u = 0
    · subst hu0; exact .refl 0 hT.root_exists
    · obtain ⟨v, hv, c, hch⟩ := hT.has_parent u (by omega) hu
      have hlt := hT.label_length_lt_of_child hv hch
      have hrv := ih (label v).length (by omega) hv rfl
      exact hrv.trans (.step hv hch (.refl u hu))

/-- Subtree membership implies path-label prefix. -/
theorem ValidTreeAt.prefix_of_inSubtree {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) {u x : ℕ}
    (hsub : InSubtree nodes u x) : label u <+: label x := by
  induction hsub with
  | refl => exact List.prefix_rfl
  | step hu hch _ ih =>
    obtain ⟨_, _, _, _, _, hlab⟩ := hT.child_valid _ hu _ _ hch
    exact List.IsPrefix.trans ⟨_, hlab.symm⟩ ih

/-- Every node in a subtree of a valid node has index `< nodes.size`. -/
theorem InSubtree.right_lt {nodes : Array (STNode β)} {u x : ℕ} (hsub : InSubtree nodes u x) :
    x < nodes.size := by
  induction hsub with
  | refl _ hu => exact hu
  | step _ _ _ ih => exact ih

private theorem inSubtree_of_prefix_aux {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label)
    {a u x : ℕ} (hau : InSubtree nodes a u) (hax : InSubtree nodes a x)
    (hpref : label u <+: label x) : InSubtree nodes u x := by
  classical
  induction hau with
  | refl u hu => exact hax
  | @step a₀ v_u _ c_u ha hch_u hsub_u ih =>
    cases hax with
    | refl _ _ =>
      have hlt := hT.label_length_lt_of_child ha hch_u
      have hle1 := (hT.prefix_of_inSubtree hsub_u).length_le
      have hle2 := hpref.length_le
      omega
    | @step _ v' _ c' _ hch_x hsub_x =>
      obtain ⟨hv_u, _, hstart_u, hend_u, hc_u, hlab_u⟩ := hT.child_valid a₀ ha c_u v_u hch_u
      obtain ⟨hv_x, _, hstart_x, hend_x, hc_x, hlab_x⟩ := hT.child_valid a₀ ha c' v' hch_x
      have hp_vu : label v_u <+: label x :=
        List.IsPrefix.trans (hT.prefix_of_inSubtree hsub_u) hpref
      have hp_vx : label v' <+: label x := hT.prefix_of_inSubtree hsub_x
      have hidx_lt : (label a₀).length < (label x).length := by
        have h1 := hT.label_length_lt_of_child ha hch_u
        have h2 := hp_vu.length_le
        omega
      have helem_u : (label x)[(label a₀).length]'hidx_lt = c_u := by
        obtain ⟨r, hr⟩ := hp_vu
        have hlen_edge : 0 < ((nodes[v_u]'hv_u).edgeLabel w pos).length := by
          unfold STNode.edgeLabel
          rw [arrSlice_length w (by omega) (by have := hT.pos_le; omega)]
          omega
        have hwc_u : w[(nodes[v_u]'hv_u).edgeStart]'(by have := hT.pos_le; omega) = c_u := by
          rw [Array.getElem?_eq_getElem (by have := hT.pos_le; omega)] at hc_u
          exact Option.some.inj hc_u
        have h1 : (label v_u)[(label a₀).length]'(by rw [hlab_u, List.length_append]; omega) =
            c_u := by
          have h2 : (label a₀ ++ (nodes[v_u]'hv_u).edgeLabel w pos)[(label a₀).length]'(by
              rw [List.length_append]; omega) =
              ((nodes[v_u]'hv_u).edgeLabel w pos)[0]'hlen_edge := by
            rw [List.getElem_append_right le_rfl]
            simp
          have h3 : ((nodes[v_u]'hv_u).edgeLabel w pos)[0]'hlen_edge = c_u := by
            unfold STNode.edgeLabel
            rw [arrSlice_getElem w hlen_edge (by have := hT.pos_le; omega)]
            simpa using hwc_u
          simpa only [hlab_u] using h2.trans h3
        have h4 : (label v_u ++ r)[(label a₀).length]'(by
            rw [List.length_append, hlab_u, List.length_append]; omega) =
            (label v_u)[(label a₀).length]'(by rw [hlab_u, List.length_append]; omega) :=
          List.getElem_append_left (by rw [hlab_u, List.length_append]; omega)
        simpa only [hr] using h4.trans h1
      have helem_x : (label x)[(label a₀).length]'hidx_lt = c' := by
        obtain ⟨r, hr⟩ := hp_vx
        have hlen_edge : 0 < ((nodes[v']'hv_x).edgeLabel w pos).length := by
          unfold STNode.edgeLabel
          rw [arrSlice_length w (by omega) (by have := hT.pos_le; omega)]
          omega
        have hwc_x : w[(nodes[v']'hv_x).edgeStart]'(by have := hT.pos_le; omega) = c' := by
          rw [Array.getElem?_eq_getElem (by have := hT.pos_le; omega)] at hc_x
          exact Option.some.inj hc_x
        have h1 : (label v')[(label a₀).length]'(by rw [hlab_x, List.length_append]; omega) =
            c' := by
          have h2 : (label a₀ ++ (nodes[v']'hv_x).edgeLabel w pos)[(label a₀).length]'(by
              rw [List.length_append]; omega) =
              ((nodes[v']'hv_x).edgeLabel w pos)[0]'hlen_edge := by
            rw [List.getElem_append_right le_rfl]
            simp
          have h3 : ((nodes[v']'hv_x).edgeLabel w pos)[0]'hlen_edge = c' := by
            unfold STNode.edgeLabel
            rw [arrSlice_getElem w hlen_edge (by have := hT.pos_le; omega)]
            simpa using hwc_x
          simpa only [hlab_x] using h2.trans h3
        have h4 : (label v' ++ r)[(label a₀).length]'(by
            rw [List.length_append, hlab_x, List.length_append]; omega) =
            (label v')[(label a₀).length]'(by rw [hlab_x, List.length_append]; omega) :=
          List.getElem_append_left (by rw [hlab_x, List.length_append]; omega)
        simpa only [hr] using h4.trans h1
      have hcc : c_u = c' := helem_u.symm.trans helem_x
      subst hcc
      have hv_eq : v_u = v' := by
        have h1 := (STNode.lookupChild_eq_some_iff (hT.children_keys_nodup a₀ ha)).mpr hch_u
        have h2 := (STNode.lookupChild_eq_some_iff (hT.children_keys_nodup a₀ ha)).mpr hch_x
        exact Option.some.inj (h1.symm.trans h2)
      subst hv_eq
      exact ih hsub_x hpref

/-- Fundamental subtree theorem: in a valid Suffix Tree, node `x` lies in the subtree of node `u`
if and only if `label u` is a prefix of `label x`. -/
theorem ValidTreeAt.inSubtree_iff_prefix {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) {u x : ℕ}
    (hu : u < nodes.size) (hx : x < nodes.size) :
    InSubtree nodes u x ↔ label u <+: label x :=
  ⟨hT.prefix_of_inSubtree,
    inSubtree_of_prefix_aux hT (hT.inSubtree_root hu) (hT.inSubtree_root hx)⟩

/-- Full compressed Suffix Tree specification with explicit label map `label`: valid compressed
tree at `pos = w.size`, leaves biject with all suffixes `w[j..w.size)` (`j < w.size`), and every
non-root internal node carries a valid suffix link `label (suffixLink v) = (label v).tail`. -/
structure IsSuffixTreeWith (w : Array β) (nodes : Array (STNode β)) (label : ℕ → List β) : Prop
    where
  /-- Underlying compressed tree validity at `pos = w.size`. -/
  valid : ValidTreeAt w w.size nodes label
  /-- Every leaf `v` spells the suffix starting at `w.size - (label v).length`. -/
  leaf_is_suffix : ∀ (v : ℕ) (hv : v < nodes.size),
    0 < v → (nodes[v]'hv).children = [] →
      label v = w.toList.drop (w.size - (label v).length)
  /-- Every suffix index `j < w.size` is realized by some leaf in `nodes`. -/
  suffix_has_leaf : ∀ j < w.size,
    ∃ (v : ℕ) (hv : v < nodes.size),
      0 < v ∧ (nodes[v]'hv).children = [] ∧ label v = w.toList.drop j
  /-- Every non-root internal node has a valid suffix link
  (`label (suffixLink v) = (label v).tail`). -/
  suffixLink_valid : ∀ (v : ℕ) (hv : v < nodes.size),
    0 < v → (nodes[v]'hv).children ≠ [] →
      ∃ (_hu : (nodes[v]'hv).suffixLink < nodes.size),
        label (nodes[v]'hv).suffixLink = (label v).tail

/-- Full Suffix Tree specification `IsSuffixTree w nodes` (existence of path-label assignment). -/
@[expose] def IsSuffixTree (w : Array β) (nodes : Array (STNode β)) : Prop :=
  ∃ label : ℕ → List β, IsSuffixTreeWith w nodes label

/-- Depth-adjusted leaf start-index formula (§III.B.2 L100): for any leaf `ℓ` with parent `p`, the
suffix start index computed from cumulative depth `w.size - (label ℓ).length` equals the leaf's
edge start coordinate adjusted by the parent's cumulative depth `ℓ.edgeStart - (label p).length`. -/
theorem IsSuffixTreeWith.leaf_startIndex_eq {w : Array β} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hST : IsSuffixTreeWith w nodes label)
    {p ℓ : ℕ} (hp : p < nodes.size) {c : β} (hch : (c, ℓ) ∈ (nodes[p]'hp).children)
    (hleaf : ∀ hℓ : ℓ < nodes.size, (nodes[ℓ]'hℓ).children = []) :
    ∃ (hℓ : ℓ < nodes.size),
      w.size - (label ℓ).length = (nodes[ℓ]'hℓ).edgeStart - (label p).length ∧
      (label p).length ≤ (nodes[ℓ]'hℓ).edgeStart := by
  obtain ⟨hℓ, hne, hstart_lt, hend_le, _, hlab⟩ := hST.valid.child_valid p hp c ℓ hch
  have hopen : (nodes[ℓ]'hℓ).edgeEnd = none :=
    (hST.valid.leaf_iff_open ℓ hℓ (by omega)).mp (hleaf hℓ)
  have hres : (nodes[ℓ]'hℓ).resolvedEnd w.size = w.size := by
    simp [STNode.resolvedEnd, hopen]
  have hlen : (label ℓ).length = (label p).length + (w.size - (nodes[ℓ]'hℓ).edgeStart) := by
    rw [hlab, List.length_append]
    unfold STNode.edgeLabel
    rw [hres, arrSlice_length w (by rw [hres] at hstart_lt; omega) le_rfl]
  have hle_tot : (label ℓ).length ≤ w.size := hST.valid.label_length_le hℓ
  rw [hres] at hstart_lt
  exact ⟨hℓ, by omega, by omega⟩

end ValidTreeAndSpec

section LinearSpaceAndSuffixLinks

variable {β : Type*}

private theorem sum_children_eq_edges {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) :
    ((List.range nodes.size).map fun v ↦
      if hv : v < nodes.size then (nodes[v]'hv).children.length else 0).sum = nodes.size - 1 := by
  set allKids : List ℕ := (List.range nodes.size).flatMap fun v ↦
    if hv : v < nodes.size then (nodes[v]'hv).children.map Prod.snd else []
  have hlen : allKids.length =
      ((List.range nodes.size).map fun v ↦
        if hv : v < nodes.size then (nodes[v]'hv).children.length else 0).sum := by
    simp only [allKids, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro v _
    split_ifs <;> simp
  rw [← hlen]
  have hnodup : allKids.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v _ ↦ ?_, ?_⟩
    · split_ifs with hv
      · exact hT.children_snd_nodup hv
      · exact List.nodup_nil
    · refine List.pairwise_lt_range.imp_of_mem fun {v₁ v₂} _ _ hlt ↦ ?_
      intro u hu₁ hu₂
      dsimp only at hu₁ hu₂
      split_ifs at hu₁ with hv₁
      · split_ifs at hu₂ with hv₂
        · rw [List.mem_map] at hu₁ hu₂
          rcases hu₁ with ⟨⟨c₁, u₁⟩, h₁, rfl⟩
          rcases hu₂ with ⟨⟨c₂, u₂⟩, h₂, heq⟩
          dsimp only at heq
          subst heq
          have hv_eq := (hT.parent_unique hv₁ hv₂ h₁ h₂).1
          omega
        · simp at hu₂
      · simp at hu₁
  have hmem : ∀ u, u ∈ allKids ↔ u ∈ (List.range (nodes.size - 1)).map (· + 1) := by
    intro u
    simp only [allKids, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, hu⟩
      simp only [hv, ↓reduceDIte, List.mem_map] at hu
      rcases hu with ⟨⟨c, ch⟩, hch, rfl⟩
      obtain ⟨hch_lt, hne, _, _, _, _⟩ := hT.child_valid v hv c ch hch
      exact ⟨ch - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨v, hv, c, hch⟩ := hT.has_parent (k + 1) (by omega) (by omega)
      refine ⟨v, hv, ?_⟩
      simp only [hv, ↓reduceDIte]
      exact List.mem_map.mpr ⟨(c, k + 1), hch, rfl⟩
  have hnodup2 : ((List.range (nodes.size - 1)).map (· + 1)).Nodup :=
    List.nodup_range.map (fun _ _ h ↦ by omega)
  have hperm : allKids.Perm ((List.range (nodes.size - 1)).map (· + 1)) :=
    (List.perm_ext_iff_of_nodup hnodup hnodup2).mpr hmem
  simpa only [List.length_map, List.length_range] using hperm.length_eq

private theorem sum_range_split_three {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (isLeaf : ℕ → Bool) :
    ((List.range n).map f).sum =
      f 0 +
      (((List.range n).filter fun v ↦ decide (0 < v) && isLeaf v).map f).sum +
      (((List.range n).filter fun v ↦ decide (0 < v) && !isLeaf v).map f).sum := by
  have hsplit : ∀ l : List ℕ, (l.map f).sum =
      ((l.filter isLeaf).map f).sum + ((l.filter (!isLeaf ·)).map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      cases h : isLeaf a <;> simp [h, ih] <;> omega
  have hrange : List.range n = 0 :: (List.range (n - 1)).map (· + 1) := by
    cases n with
    | zero => omega
    | succ m => exact List.range_succ_eq_map
  have hpos_filter : ∀ (p : ℕ → Bool),
      ((List.range n).filter fun v ↦ decide (0 < v) && p v) =
        (((List.range (n - 1)).map (· + 1)).filter p) := by
    intro p
    rw [hrange, List.filter_cons]
    simp only [lt_self_iff_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply List.filter_congr
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨k, _, rfl⟩
    simp
  rw [hpos_filter isLeaf, hpos_filter (!isLeaf ·), hrange, List.map_cons, List.sum_cons,
    hsplit ((List.range (n - 1)).map (· + 1))]
  omega

/-- Number of leaf nodes in a compressed Suffix Tree arena. -/
@[expose] def leafCount (nodes : Array (STNode β)) : ℕ :=
  ((List.range nodes.size).filter fun v ↦
    if hv : v < nodes.size then decide (0 < v) && (nodes[v]'hv).children.isEmpty else false).length

/-- Filter-length characterization of `leafCount`. -/
theorem leafCount_eq_filter_length (nodes : Array (STNode β)) :
    leafCount nodes =
      ((List.range nodes.size).filter fun v ↦
        if hv : v < nodes.size then
          decide (0 < v) && (nodes[v]'hv).children.isEmpty
        else false).length := rfl

/-- General branching-tree linear node bound: in any valid compressed tree, the total number of
nodes satisfies `nodes.size + rootDeg ≤ 2 * leafCount nodes + 1`, where `rootDeg` is the number of
children of the root. -/
theorem ValidTreeAt.nodeCount_add_rootDeg_le {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label) :
    nodes.size + (nodes[0]'hT.root_exists).children.length ≤ 2 * leafCount nodes + 1 := by
  set isLeaf : ℕ → Bool := fun v ↦
    if hv : v < nodes.size then (nodes[v]'hv).children.isEmpty else false
  set deg : ℕ → ℕ := fun v ↦
    if hv : v < nodes.size then (nodes[v]'hv).children.length else 0
  have hedges : ((List.range nodes.size).map deg).sum = nodes.size - 1 :=
    sum_children_eq_edges hT
  have hsplit_deg := sum_range_split_three hT.root_exists deg isLeaf
  have hsplit_one := sum_range_split_three hT.root_exists (fun _ ↦ 1) isLeaf
  have hsum_one : ∀ l : List ℕ, (l.map (fun _ ↦ 1)).sum = l.length := by
    intro l; induction l with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  rw [hsum_one, List.length_range, hsum_one, hsum_one] at hsplit_one
  set L := ((List.range nodes.size).filter fun v ↦ decide (0 < v) && isLeaf v).length
  set I := ((List.range nodes.size).filter fun v ↦ decide (0 < v) && !isLeaf v).length
  have hL_eq : L = leafCount nodes := by
    dsimp only [L]
    unfold leafCount
    congr 1
    apply List.filter_congr
    intro v hv
    rw [List.mem_range] at hv
    simp [isLeaf, hv]
  have hI_deg : 2 * I ≤
      (((List.range nodes.size).filter fun v ↦ decide (0 < v) && !isLeaf v).map deg).sum := by
    have hge : ∀ v ∈ (List.range nodes.size).filter (fun v ↦ decide (0 < v) && !isLeaf v),
        2 ≤ deg v := by
      intro v hv
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hv
      rcases hv with ⟨hv_lt, hv_pos, hnotleaf⟩
      simp only [deg, hv_lt, ↓reduceDIte]
      simp only [isLeaf, hv_lt, ↓reduceDIte, List.isEmpty_eq_false_iff] at hnotleaf
      exact hT.internal_branching v hv_lt hv_pos hnotleaf
    have haux : ∀ l : List ℕ, (∀ v ∈ l, 2 ≤ deg v) → 2 * l.length ≤ (l.map deg).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hl a (List.mem_cons_self ..)
        have h2 := ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
        omega
    exact haux _ hge
  have hdeg0 : deg 0 = (nodes[0]'hT.root_exists).children.length := by
    simp [deg, hT.root_exists]
  have hroot_pos := hT.root_exists
  omega

/-- Exact leaf count of any full compressed Suffix Tree for `w`: the leaves are in bijection with
the `w.size` suffix indices `0, 1, ..., w.size - 1`, so `leafCount nodes = w.size`. -/
theorem IsSuffixTreeWith.leafCount_eq {w : Array β} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hST : IsSuffixTreeWith w nodes label) :
    leafCount nodes = w.size := by
  set leaves : List ℕ := (List.range nodes.size).filter fun v ↦
    if hv : v < nodes.size then decide (0 < v) && (nodes[v]'hv).children.isEmpty else false
  have hlen_eq : leafCount nodes = leaves.length := rfl
  rw [hlen_eq]
  set f : ℕ → ℕ := fun v ↦ w.size - (label v).length
  have hnodup_l : leaves.Nodup := List.nodup_range.filter _
  have hnodup_map : (leaves.map f).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup_l]
    intro u hu v hv heq
    simp only [leaves, List.mem_filter, List.mem_range] at hu hv
    rcases hu with ⟨hu_lt, hu_p⟩
    rcases hv with ⟨hv_lt, hv_p⟩
    simp only [hu_lt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hu_p
    simp only [hv_lt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hv_p
    have hlu := hST.leaf_is_suffix u hu_lt hu_p.1 hu_p.2
    have hlv := hST.leaf_is_suffix v hv_lt hv_p.1 hv_p.2
    have hlab : label u = label v := by
      dsimp only [f] at heq
      rw [hlu, hlv, heq]
    exact hST.valid.label_injective u v hu_lt hv_lt hlab
  have hmem : ∀ j, j ∈ leaves.map f ↔ j ∈ List.range w.size := by
    intro j
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simp only [leaves, List.mem_filter, List.mem_range] at hv
      rcases hv with ⟨hv_lt, hv_p⟩
      simp only [hv_lt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hv_p
      have hpos_len : 0 < (label v).length := by
        obtain ⟨p, hp, c, hch⟩ := hST.valid.has_parent v hv_p.1 hv_lt
        have hlt := hST.valid.label_length_lt_of_child hp hch
        omega
      have hle := hST.valid.label_length_le hv_lt
      dsimp only [f]
      omega
    · intro hj
      obtain ⟨v, hv_lt, hv_pos, hv_leaf, hv_lab⟩ := hST.suffix_has_leaf j hj
      refine ⟨v, ?_, ?_⟩
      · simp only [leaves, List.mem_filter, List.mem_range]
        refine ⟨hv_lt, ?_⟩
        simp only [hv_lt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff]
        exact ⟨hv_pos, hv_leaf⟩
      · dsimp only [f]
        have hlen : (label v).length = w.size - j := by
          rw [hv_lab, List.length_drop, Array.length_toList]
        omega
  have hperm : (leaves.map f).Perm (List.range w.size) :=
    (List.perm_ext_iff_of_nodup hnodup_map List.nodup_range).mpr hmem
  have hlen := hperm.length_eq
  simp only [List.length_map, List.length_range] at hlen
  exact hlen

/-- Linear space / node-count theorem for compressed Suffix Trees (§I, §III.B, §V):
any compressed Suffix Tree for a nonempty string `w` of length `m` has at most `2 * m` nodes. -/
theorem IsSuffixTree.nodeCount_le {w : Array β} {nodes : Array (STNode β)}
    (hST : IsSuffixTree w nodes) (hw : 0 < w.size) :
    nodes.size ≤ 2 * w.size := by
  rcases hST with ⟨label, h⟩
  have hbound := h.valid.nodeCount_add_rootDeg_le
  have hleaf := h.leafCount_eq
  have hroot_deg : 1 ≤ (nodes[0]'h.valid.root_exists).children.length := by
    obtain ⟨v, hv, hv_pos, _, _⟩ := h.suffix_has_leaf 0 hw
    have hsub := h.valid.inSubtree_root hv
    cases hsub with
    | refl => omega
    | step _ hch _ =>
      cases hchs : (nodes[0]'h.valid.root_exists).children with
      | nil => simp [hchs] at hch
      | cons _ _ => simp
  omega

/-- Sharper linear node-count bound for sentinel-terminated nonempty texts: when `t ≠ []`, the
root of any compressed Suffix Tree for `terminated t` has at least `2` outgoing edges (one for
`some t[0]` and one for the sentinel `none`), so `nodes.size ≤ 2 * t.length + 1`. -/
theorem IsSuffixTree.nodeCount_terminated_le {α : Type*} {t : List α}
    (ht : t ≠ []) {nodes : Array (STNode (Option α))}
    (hST : IsSuffixTree (terminated t).toArray nodes) :
    nodes.size ≤ 2 * t.length + 1 := by
  rcases hST with ⟨label, h⟩
  have hbound := h.valid.nodeCount_add_rootDeg_le
  have hleaf := h.leafCount_eq
  have hsz : (terminated t).toArray.size = t.length + 1 := by simp
  have htpos : 0 < t.length := List.length_pos_of_ne_nil ht
  have hroot_deg : 2 ≤ (nodes[0]'h.valid.root_exists).children.length := by
    obtain ⟨v₁, hv₁, hv₁_pos, _, hv₁_lab⟩ := h.suffix_has_leaf 0 (by omega)
    obtain ⟨v₂, hv₂, hv₂_pos, _, hv₂_lab⟩ := h.suffix_has_leaf t.length (by omega)
    have hsub₁ := h.valid.inSubtree_root hv₁
    have hsub₂ := h.valid.inSubtree_root hv₂
    cases hsub₁ with
    | refl => omega
    | @step _ u₁ _ c₁ _ hch₁ hrest₁ =>
      cases hsub₂ with
      | refl => omega
      | @step _ u₂ _ c₂ _ hch₂ hrest₂ =>
        have hc₁ : c₁ = some (t[0]'htpos) := by
          obtain ⟨hu₁, _, hst₁, hen₁, hwc₁, hlu₁⟩ :=
            h.valid.child_valid 0 h.valid.root_exists c₁ u₁ hch₁
          have hp₁ : label u₁ <+: label v₁ := h.valid.prefix_of_inSubtree hrest₁
          rw [h.valid.root_label, List.nil_append] at hlu₁
          have h0_lt : 0 < (label u₁).length := by
            rw [hlu₁]; unfold STNode.edgeLabel
            rw [arrSlice_length _ (by omega) (by have := h.valid.pos_le; omega)]
            omega
          have hwc₁' : (terminated t).toArray[(nodes[u₁]'hu₁).edgeStart]'(by
              have := h.valid.pos_le; omega) = c₁ := by
            rw [Array.getElem?_eq_getElem (by have := h.valid.pos_le; omega)] at hwc₁
            exact Option.some.inj hwc₁
          have h1 : (label u₁)[0]'h0_lt = c₁ := by
            have h2 : (arrSlice (terminated t).toArray (nodes[u₁]'hu₁).edgeStart
                ((nodes[u₁]'hu₁).resolvedEnd (terminated t).toArray.size))[0]'(by
                  simpa only [hlu₁, STNode.edgeLabel] using h0_lt) = c₁ := by
              rw [arrSlice_getElem _ _ hen₁]
              simpa using hwc₁'
            simpa only [hlu₁, STNode.edgeLabel] using h2
          obtain ⟨r, hr⟩ := hp₁
          have h3 : (label v₁)[0]'(by rw [← hr, List.length_append]; omega) = c₁ := by
            have := List.getElem_append_left (bs := r) (h' := by rw [List.length_append]; omega)
              h0_lt
            simpa only [hr, h1] using this
          have h4 : (label v₁)[0]'(by rw [← hr, List.length_append]; omega) =
              some (t[0]'htpos) := by
            simpa only [hv₁_lab, List.toList_toArray, List.drop_zero] using
              terminated_getElem_lt t htpos
          exact h3.symm.trans h4
        have hc₂ : c₂ = none := by
          obtain ⟨hu₂, _, hst₂, hen₂, hwc₂, hlu₂⟩ :=
            h.valid.child_valid 0 h.valid.root_exists c₂ u₂ hch₂
          have hp₂ : label u₂ <+: label v₂ := h.valid.prefix_of_inSubtree hrest₂
          rw [h.valid.root_label, List.nil_append] at hlu₂
          have h0_lt : 0 < (label u₂).length := by
            rw [hlu₂]; unfold STNode.edgeLabel
            rw [arrSlice_length _ (by omega) (by have := h.valid.pos_le; omega)]
            omega
          have hwc₂' : (terminated t).toArray[(nodes[u₂]'hu₂).edgeStart]'(by
              have := h.valid.pos_le; omega) = c₂ := by
            rw [Array.getElem?_eq_getElem (by have := h.valid.pos_le; omega)] at hwc₂
            exact Option.some.inj hwc₂
          have h1 : (label u₂)[0]'h0_lt = c₂ := by
            have h2 : (arrSlice (terminated t).toArray (nodes[u₂]'hu₂).edgeStart
                ((nodes[u₂]'hu₂).resolvedEnd (terminated t).toArray.size))[0]'(by
                  simpa only [hlu₂, STNode.edgeLabel] using h0_lt) = c₂ := by
              rw [arrSlice_getElem _ _ hen₂]
              simpa using hwc₂'
            simpa only [hlu₂, STNode.edgeLabel] using h2
          obtain ⟨r, hr⟩ := hp₂
          have h3 : (label v₂)[0]'(by rw [← hr, List.length_append]; omega) = c₂ := by
            have := List.getElem_append_left (bs := r) (h' := by rw [List.length_append]; omega)
              h0_lt
            simpa only [hr, h1] using this
          have h4 : (label v₂)[0]'(by rw [← hr, List.length_append]; omega) = none := by
            have hdrop : (terminated t).drop t.length = [none] := terminated_drop_length t
            have hlab2 : label v₂ = [none] := by
              rw [hv₂_lab, List.toList_toArray, hdrop]
            simp [hlab2]
          exact h3.symm.trans h4
        have hne : (c₁, u₁) ≠ (c₂, u₂) := by
          intro hEq
          have hceq : c₁ = c₂ := congrArg Prod.fst hEq
          rw [hc₁, hc₂] at hceq
          cases hceq
        cases hchs : (nodes[0]'h.valid.root_exists).children with
        | nil => simp [hchs] at hch₁
        | cons x xs =>
          rw [hchs] at hch₁ hch₂
          cases xs with
          | nil =>
            simp only [List.mem_singleton] at hch₁ hch₂
            exact absurd (hch₁.trans hch₂.symm) hne
          | cons _ _ => simp
  omega

/-- Right-branching predicate for substrings of `w`: `u` is right-branching in `w` if there exist
two distinct characters `b ≠ c` such that both `u ++ [b]` and `u ++ [c]` occur as substrings of
`w`. -/
def IsRightBranching (w u : List β) : Prop :=
  ∃ b c : β, b ≠ c ∧ (u ++ [b]) <:+: w ∧ (u ++ [c]) <:+: w

/-- Ukkonen's Suffix-Link Existence Theorem (§I L21, Ukkonen 1995 [14]): if `a :: x` is
right-branching in `w` (an internal branching node of the Suffix Tree), then its suffix `x` is
also right-branching in `w` (hence also an internal branching node, guaranteeing the existence of a
well-defined suffix link `a :: x ↦ x`). -/
theorem IsRightBranching.tail {w : List β} {a : β} {x : List β}
    (h : IsRightBranching w (a :: x)) : IsRightBranching w x := by
  rcases h with ⟨b, c, hbc, ⟨s₁, t₁, h₁⟩, ⟨s₂, t₂, h₂⟩⟩
  refine ⟨b, c, hbc, ⟨s₁ ++ [a], t₁, ?_⟩, ⟨s₂ ++ [a], t₂, ?_⟩⟩
  · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      h₁
  · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      h₂

end LinearSpaceAndSuffixLinks

end Papers.arxiv_2512_16927
