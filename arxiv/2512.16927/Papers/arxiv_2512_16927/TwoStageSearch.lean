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

public import Papers.arxiv_2512_16927.UkkonenCorrect
public import Papers.arxiv_2512_16927.Baselines
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import CslibFrontier.Algorithms.Lean.SuffixArray.Search

/-!
# Guan–Zhang Two-Stage Suffix Tree Search Algorithm, Accuracy, Complexity, and Witnesses

Formalization of the novel two-stage pattern matching algorithm presented in Sections I, III.B
(§III.B.1, §III.B.2, Fig. 5), IV, and V of Xinyu Guan and Shaohua Zhang, *"Optimizing Text Search:
A Novel Pattern Matching Algorithm Based on Ukkonen's Approach"* (`arXiv:2512.16927`).

## Main definitions

- `prefixMatchLen`: executable longest common prefix length along a compressed Suffix Tree edge
  (proved equal to upstream `List.lcpLen` from `CslibFrontier.Foundations.Data.List.CommonPrefix`).
- `findMatchingNode` and `stage1Comparisons`: Stage 1 pattern-matching descent (§III.B.1, Fig. 5)
  locating the minimal node whose subtree encodes all occurrences of pattern `p`, together with its
  exact character-comparison counter.
- `collectSubtreeIndices` and `stage2Visited`: Stage 2 subtree leaf traversal (§III.B.2, Fig. 5)
  extracting all starting positions via depth-adjusted leaf coordinates, together with its exact
  visited-node counter.
- `twoStageSearch`, `twoStageMultiSearch`, and `twoStageTotalWork`: combined single-pattern and
  multi-pattern search interfaces over a prebuilt Suffix Tree.

## Main results

- `mem_twoStageSearch_iff` and `nodup_twoStageSearch`: 100% exact search accuracy with zero
  duplicates (`s ∈ twoStageSearch (ukkonenBuild t) p ↔ IsMatchPos p t s`, Abstract, §III.B, §V).
- `twoStageSearch_perm_naive`, `twoStageSearch_perm_kmp`, `twoStageSearch_perm_boyerMoore`,
  `twoStageSearch_perm_rabinKarp`, `twoStageSearch_equiv_ahoCorasick`, and
  `twoStageSearch_equiv_suffixArray`: exact equivalence with all classical baselines (§III.A, §IV.B)
  and upstream `CslibFrontier` KMP, Aho–Corasick, and Suffix Array search algorithms.
- `twoStageSearch_stage1_complexity`, `twoStageSearch_stage2_complexity`, and
  `twoStageSearch_total_complexity`: unconditional `O(|p| + occ)` query complexity independent of
  text length `n` (`stage1Comparisons ≤ |p|`, `stage2Visited ≤ 2 * occ`).
- `ukkonen_twoStage_pipeline`: end-to-end headline theorem uniting `O(n)` construction time,
  `O(n)` node count, 100% accuracy, and `O(|p| + occ)` query work.
- `witness_mississippi_twoStage`, `witness_dna_twoStage`, and `witness_abcabcabc_unified`:
  kernel-checked non-degenerate concrete witnesses.
-/

public section

namespace Papers.arxiv_2512_16927

section PrefixMatching

variable {β : Type*} [DecidableEq β]

/-- Computable longest common prefix length of two lists, used during Stage 1 edge matching. -/
@[expose] def prefixMatchLen : List β → List β → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then prefixMatchLen as bs + 1 else 0

/-- `prefixMatchLen` agrees identically with upstream `List.lcpLen` from `CslibFrontier`. -/
theorem prefixMatchLen_eq_lcpLen (u v : List β) :
    prefixMatchLen u v = List.lcpLen u v := by
  induction u generalizing v with
  | nil => simp [prefixMatchLen, List.lcpLen_nil_left]
  | cons a as ih =>
    cases v with
    | nil => simp [prefixMatchLen, List.lcpLen_nil_right]
    | cons b bs =>
      simp only [prefixMatchLen, List.lcpLen_cons_cons]
      split_ifs with h
      · rw [ih]
      · rfl

/-- `prefixMatchLen u v ≤ u.length`. -/
theorem prefixMatchLen_le_left (u v : List β) : prefixMatchLen u v ≤ u.length := by
  rw [prefixMatchLen_eq_lcpLen]; exact List.lcpLen_le_length_left u v

/-- `prefixMatchLen u v ≤ v.length`. -/
theorem prefixMatchLen_le_right (u v : List β) : prefixMatchLen u v ≤ v.length := by
  rw [prefixMatchLen_eq_lcpLen]; exact List.lcpLen_le_length_right u v

/-- `prefixMatchLen u v = u.length` iff `u <+: v`. -/
theorem prefixMatchLen_eq_left_iff {u v : List β} :
    prefixMatchLen u v = u.length ↔ u <+: v := by
  rw [prefixMatchLen_eq_lcpLen]
  have hle := List.lcpLen_le_length_left u v
  constructor
  · intro h
    have hge : u.length ≤ List.lcpLen (u ++ []) v := by simpa using h.ge
    exact List.length_le_lcpLen_append_iff.mp hge
  · intro hpref
    have hge : u.length ≤ List.lcpLen u v := by
      simpa using (List.length_le_lcpLen_append_iff (x := [])).mpr hpref
    omega

/-- `prefixMatchLen u v = v.length` iff `v <+: u`. -/
theorem prefixMatchLen_eq_right_iff {u v : List β} :
    prefixMatchLen u v = v.length ↔ v <+: u := by
  rw [prefixMatchLen_eq_lcpLen, List.lcpLen_comm, ← prefixMatchLen_eq_lcpLen]
  exact prefixMatchLen_eq_left_iff

/-- When `prefixMatchLen u v` is strictly smaller than both `u.length` and `v.length`, `u` and `v`
differ at index `k = prefixMatchLen u v`. -/
theorem prefixMatchLen_mismatch {u v : List β}
    (hu : prefixMatchLen u v < u.length) (hv : prefixMatchLen u v < v.length) :
    u[prefixMatchLen u v]'hu ≠ v[prefixMatchLen u v]'hv := by
  induction u generalizing v with
  | nil => simp at hu
  | cons a as ih =>
    cases v with
    | nil => simp at hv
    | cons b bs =>
      dsimp only [prefixMatchLen] at hu hv ⊢
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, List.length_cons] at hu hv ⊢
        exact ih (by omega) (by omega)
      · simp only [hab, ↓reduceIte] at hu hv ⊢
        exact hab

end PrefixMatching

section Stage1Descent

variable {β : Type*} [DecidableEq β]

/-- Structurally recursive Stage 1 pattern-matching descent (§III.B.1, Fig. 5):
starting at node `u` at cumulative string depth `d`, consumes remaining pattern `rem` along
compressed edges until either `rem` is exhausted (returning `some (v, depth v)`) or a mismatch
occurs (returning `none`). -/
@[expose] def findMatchingNodeAux (T : SuffixTree β) :
    ℕ → ℕ → ℕ → List β → Option (ℕ × ℕ)
  | _, u, d, [] => some (u, d)
  | 0, _, _, _ :: _ => none
  | fuel + 1, u, d, c :: cs =>
    match T.nodes[u]? with
    | none => none
    | some nd =>
      match nd.lookupChild c with
      | none => none
      | some ch =>
        match T.nodes[ch]? with
        | none => none
        | some chNd =>
          let edge := chNd.edgeLabel T.text T.text.size
          let rem := c :: cs
          let k := prefixMatchLen rem edge
          if k = rem.length then
            some (ch, d + edge.length)
          else if k = edge.length then
            if 0 < edge.length then
              findMatchingNodeAux T fuel ch (d + edge.length) (rem.drop edge.length)
            else none
          else none

/-- Stage 1 pattern-matching descent (§III.B.1, Fig. 5) from the root `0`. -/
@[expose] def findMatchingNode (T : SuffixTree β) (p : List β) : Option (ℕ × ℕ) :=
  findMatchingNodeAux T p.length 0 0 p

/-- Exact character-comparison counter for Stage 1 descent (`findMatchingNodeAux`). -/
@[expose] def stage1ComparisonsAux (T : SuffixTree β) :
    ℕ → ℕ → List β → ℕ
  | _, _, [] => 0
  | 0, _, _ :: _ => 0
  | fuel + 1, u, c :: cs =>
    match T.nodes[u]? with
    | none => 0
    | some nd =>
      match nd.lookupChild c with
      | none => 0
      | some ch =>
        match T.nodes[ch]? with
        | none => 0
        | some chNd =>
          let edge := chNd.edgeLabel T.text T.text.size
          let rem := c :: cs
          let k := prefixMatchLen rem edge
          if k = rem.length then
            rem.length
          else if k = edge.length then
            if 0 < edge.length then
              edge.length + stage1ComparisonsAux T fuel ch (rem.drop edge.length)
            else 0
          else k + 1

/-- Exact number of character comparisons performed during Stage 1 descent on pattern `p`. -/
@[expose] def stage1Comparisons (T : SuffixTree β) (p : List β) : ℕ :=
  stage1ComparisonsAux T p.length 0 p

/-- **Stage 1 Linear Comparison Bound (Auxiliary):**
`stage1ComparisonsAux T fuel u rem ≤ rem.length` unconditionally. -/
theorem stage1ComparisonsAux_le (T : SuffixTree β) (fuel u : ℕ) (rem : List β) :
    stage1ComparisonsAux T fuel u rem ≤ rem.length := by
  induction fuel generalizing u rem with
  | zero =>
    cases rem <;> simp [stage1ComparisonsAux]
  | succ f ih =>
    cases rem with
    | nil => simp [stage1ComparisonsAux]
    | cons c cs =>
      dsimp only [stage1ComparisonsAux]
      cases hnd : T.nodes[u]? with
      | none => simp
      | some nd =>
        dsimp only
        cases hlook : nd.lookupChild c with
        | none => simp
        | some ch =>
          dsimp only
          cases hch : T.nodes[ch]? with
          | none => simp
          | some chNd =>
            dsimp only
            set edge := chNd.edgeLabel T.text T.text.size
            set k := prefixMatchLen (c :: cs) edge
            have hk_le : k ≤ (c :: cs).length := prefixMatchLen_le_left (c :: cs) edge
            split_ifs with h1 h2 h3
            · exact le_refl _
            · have hrec := ih ch ((c :: cs).drop edge.length)
              have hlt : edge.length < (c :: cs).length := by
                have := prefixMatchLen_le_left (c :: cs) edge
                omega
              rw [List.length_drop] at hrec
              omega
            · omega
            · omega

/-- **Stage 1 `O(|p|)` Query Complexity Bound (§III.B.1, §V):**
Stage 1 performs at most `p.length` character comparisons, completely independent of text length. -/
theorem stage1Comparisons_le (T : SuffixTree β) (p : List β) :
    stage1Comparisons T p ≤ p.length :=
  stage1ComparisonsAux_le T p.length 0 p

/-- Stage 1 correctness invariant for `findMatchingNodeAux` on any valid Suffix Tree. -/
theorem findMatchingNodeAux_spec {T : SuffixTree β} {label : ℕ → List β}
    (hT : ValidTreeAt T.text T.text.size T.nodes label)
    (fuel u d : ℕ) (rem : List β)
    (hu : u < T.nodes.size) (hd : d = (label u).length) (hfuel : rem.length ≤ fuel) :
    match findMatchingNodeAux T fuel u d rem with
    | some (v, dv) =>
      v < T.nodes.size ∧
      dv = (label v).length ∧
      label u ++ rem <+: label v ∧
      ∀ x < T.nodes.size, label u ++ rem <+: label x ↔ InSubtree T.nodes v x
    | none =>
      ∀ x < T.nodes.size, ¬ (label u ++ rem <+: label x) := by
  induction fuel generalizing u d rem with
  | zero =>
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [findMatchingNodeAux, List.append_nil]
    exact ⟨hu, hd, List.prefix_refl _, fun x hx ↦ (hT.inSubtree_iff_prefix hu hx).symm⟩
  | succ f ih =>
    cases rem with
    | nil =>
      simp only [findMatchingNodeAux, List.append_nil]
      exact ⟨hu, hd, List.prefix_refl _, fun x hx ↦ (hT.inSubtree_iff_prefix hu hx).symm⟩
    | cons c cs =>
      dsimp only [findMatchingNodeAux]
      rw [Array.getElem?_eq_getElem hu]
      dsimp only
      cases hlook : (T.nodes[u]'hu).lookupChild c with
      | none =>
        intro x hx hpref
        have hu_pref : label u <+: label x := (List.prefix_append _ _).trans hpref
        have hlt : (label u).length < (label x).length := by
          have := hpref.length_le; simp at this; omega
        obtain ⟨ch, _, hmem, _⟩ := exists_child_of_strict_prefix hT hu hx hu_pref hlt
        have hchar : (label x)[(label u).length]'hlt = c := by
          obtain ⟨r, hr⟩ := hpref
          have h1 : (label u ++ (c :: cs))[(label u).length]'(by simp) = c := by simp
          have h2 := List.getElem_append_left (bs := r)
            (h' := by rw [List.length_append]; simp; omega) (show (label u).length <
              (label u ++ (c :: cs)).length by simp)
          simpa only [hr, h1] using h2
        rw [hchar] at hmem
        exact STNode.lookupChild_eq_none_iff.mp hlook ch hmem
      | some ch =>
        dsimp only
        have hmem : (c, ch) ∈ (T.nodes[u]'hu).children :=
          (STNode.lookupChild_eq_some_iff (hT.children_keys_nodup u hu)).mp hlook
        obtain ⟨hch, _, hst_lt, hen_le, hwc, hlab_ch⟩ := hT.child_valid u hu c ch hmem
        rw [Array.getElem?_eq_getElem hch]
        dsimp only
        set edge := (T.nodes[ch]'hch).edgeLabel T.text T.text.size
        have hedge_pos : 0 < edge.length := by
          dsimp only [edge]
          rw [STNode.edgeLabel_length (by omega) hen_le]
          exact (hT.child_label_length hu hmem).2.2
        have hlen_ch : (label ch).length = (label u).length + edge.length := by
          rw [hlab_ch, List.length_append]
        have hsub_of_pref : ∀ x < T.nodes.size,
            label u ++ (c :: cs) <+: label x → InSubtree T.nodes ch x := by
          intro x hx hpref
          have hu_pref : label u <+: label x := (List.prefix_append _ _).trans hpref
          have hlt : (label u).length < (label x).length := by
            have := hpref.length_le; simp at this; omega
          obtain ⟨ch', _, hmem', hsub'⟩ := exists_child_of_strict_prefix hT hu hx hu_pref hlt
          have hchar : (label x)[(label u).length]'hlt = c := by
            obtain ⟨r, hr⟩ := hpref
            have h1 : (label u ++ (c :: cs))[(label u).length]'(by simp) = c := by simp
            have h2 := List.getElem_append_left (bs := r)
              (h' := by rw [List.length_append]; simp; omega) (show (label u).length <
                (label u ++ (c :: cs)).length by simp)
            simpa only [hr, h1] using h2
          rw [hchar] at hmem'
          have hEq := eq_of_mem_children_fst_eq (hT.children_keys_nodup u hu) hmem' hmem
          exact hEq ▸ hsub'
        set k := prefixMatchLen (c :: cs) edge
        by_cases h1 : k = (c :: cs).length
        · simp only [h1, ↓reduceIte]
          have hrem_pref_edge : c :: cs <+: edge := prefixMatchLen_eq_left_iff.mp h1
          have hpref_ch : label u ++ (c :: cs) <+: label ch := by
            rw [hlab_ch]
            obtain ⟨r, hr⟩ := hrem_pref_edge
            exact ⟨r, by rw [List.append_assoc, hr]⟩
          refine ⟨hch, by omega, hpref_ch, fun x hx ↦ ⟨hsub_of_pref x hx, fun hsub ↦ ?_⟩⟩
          exact hpref_ch.trans (hT.prefix_of_inSubtree hsub)
        · simp only [h1, ↓reduceIte]
          by_cases h2 : k = edge.length
          · simp only [h2, hedge_pos, ↓reduceIte]
            have hedge_pref_rem : edge <+: c :: cs := prefixMatchLen_eq_right_iff.mp h2
            have hrem_split : edge ++ (c :: cs).drop edge.length = c :: cs := by
              obtain ⟨r, hr⟩ := hedge_pref_rem
              rw [← hr, List.drop_left]
            have hfuel' : ((c :: cs).drop edge.length).length ≤ f := by
              rw [List.length_drop]; simp at hfuel ⊢; omega
            have hrec := ih ch (d + edge.length) ((c :: cs).drop edge.length)
              hch (by omega) hfuel'
            have hlab_eq : label ch ++ (c :: cs).drop edge.length = label u ++ (c :: cs) := by
              rw [hlab_ch, List.append_assoc, hrem_split]
            simpa only [hlab_eq] using hrec
          · simp only [h2, ↓reduceIte]
            intro x hx hpref
            have hsub := hsub_of_pref x hx hpref
            have hch_pref : label ch <+: label x := hT.prefix_of_inSubtree hsub
            have hk_lt_rem : k < (c :: cs).length :=
              Nat.lt_of_le_of_ne (prefixMatchLen_le_left (c :: cs) edge) h1
            have hk_lt_edge : k < edge.length :=
              Nat.lt_of_le_of_ne (prefixMatchLen_le_right (c :: cs) edge) h2
            have hne := prefixMatchLen_mismatch hk_lt_rem hk_lt_edge
            have hx_idx : (label u).length + k < (label x).length := by
              have := hch_pref.length_le; omega
            have hval_rem : (label x)[(label u).length + k]'hx_idx = (c :: cs)[k]'hk_lt_rem := by
              obtain ⟨r, hr⟩ := hpref
              have hidx1 : (label u).length + k < (label u ++ (c :: cs)).length := by
                rw [List.length_append]; omega
              have hleft := List.getElem_append_left (bs := r)
                (h' := by rw [List.length_append]; omega) hidx1
              have hright : (label u ++ (c :: cs))[(label u).length + k]'hidx1 =
                  (c :: cs)[k]'hk_lt_rem := by
                rw [List.getElem_append_right (by omega)]
                congr 1; omega
              simpa only [hr] using hleft.trans hright
            have hval_edge : (label x)[(label u).length + k]'hx_idx = edge[k]'hk_lt_edge := by
              obtain ⟨r, hr⟩ := hch_pref
              have hidx1 : (label u).length + k < (label ch).length := by omega
              have hleft := List.getElem_append_left (bs := r)
                (h' := by rw [List.length_append]; omega) hidx1
              have hright : (label ch)[(label u).length + k]'hidx1 = edge[k]'hk_lt_edge := by
                have hidx2 : (label u).length + k < (label u ++ edge).length := by
                  rw [List.length_append]; omega
                have h3 : (label u ++ edge)[(label u).length + k]'hidx2 = edge[k]'hk_lt_edge := by
                  rw [List.getElem_append_right (by omega)]
                  congr 1; omega
                simpa only [hlab_ch] using h3
              simpa only [hr] using hleft.trans hright
            exact hne (hval_rem.symm.trans hval_edge)

/-- **Stage 1 Correctness Theorem (§III.B.1, Fig. 5):**
On any valid compressed Suffix Tree, `findMatchingNode T p` returns `some (v, (label v).length)`
where `v` is the unique minimal node whose subtree contains precisely all nodes with prefix `p`
(or `none` iff no node has prefix `p`). -/
theorem findMatchingNode_spec {T : SuffixTree β} {label : ℕ → List β}
    (hT : ValidTreeAt T.text T.text.size T.nodes label) (p : List β) :
    match findMatchingNode T p with
    | some (v, dv) =>
      v < T.nodes.size ∧
      dv = (label v).length ∧
      p <+: label v ∧
      ∀ x < T.nodes.size, p <+: label x ↔ InSubtree T.nodes v x
    | none =>
      ∀ x < T.nodes.size, ¬ (p <+: label x) := by
  have h := findMatchingNodeAux_spec hT p.length 0 0 p hT.root_exists
    (by rw [hT.root_label]; rfl) (le_refl _)
  simpa only [findMatchingNode, hT.root_label, List.nil_append] using h

end Stage1Descent

section Stage2Collection

variable {β : Type*}

/-- Structurally recursive Stage 2 subtree leaf collection (§III.B.2, Fig. 5):
starting at matched node `u` with cumulative depth `d`, collects `T.text.size - depth ℓ` for every
leaf `ℓ` in `u`'s subtree (equal to `ℓ.edgeStart - depth parent` by
`IsSuffixTreeWith.leaf_startIndex_eq`). -/
@[expose] def collectSubtreeIndicesAux (T : SuffixTree β) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, u, d =>
    match T.nodes[u]? with
    | none => []
    | some nd =>
      if nd.children.isEmpty then
        if 0 < u then [T.text.size - d] else []
      else
        nd.children.flatMap fun p ↦
          match T.nodes[p.2]? with
          | none => []
          | some chNd => collectSubtreeIndicesAux T fuel p.2 (d + chNd.edgeLen T.text.size)

/-- Stage 2 subtree leaf collection (§III.B.2, Fig. 5) starting from `(u, d)`. -/
@[expose] def collectSubtreeIndices (T : SuffixTree β) (u d : ℕ) : List ℕ :=
  collectSubtreeIndicesAux T (T.text.size + 1 - d) u d

/-- Exact visited-node counter for Stage 2 subtree traversal (`collectSubtreeIndicesAux`). -/
@[expose] def stage2VisitedAux (T : SuffixTree β) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    match T.nodes[u]? with
    | none => 0
    | some nd =>
      if nd.children.isEmpty then 1
      else 1 + (nd.children.map fun p ↦ stage2VisitedAux T fuel p.2).sum

/-- Total nodes visited during Stage 2 traversal for pattern `p` (zero if Stage 1 mismatches). -/
@[expose] def stage2Visited [DecidableEq β] (T : SuffixTree β) (p : List β) : ℕ :=
  match findMatchingNode T p with
  | none => 0
  | some (u, d) => stage2VisitedAux T (T.text.size + 1 - d) u

/-- Stage 2 exact membership characterization: `collectSubtreeIndicesAux` returns precisely the
starting indices `T.text.size - (label ℓ).length` of all leaves `ℓ` in the subtree rooted at `u`. -/
theorem mem_collectSubtreeIndicesAux_iff {T : SuffixTree β} {label : ℕ → List β}
    (hT : ValidTreeAt T.text T.text.size T.nodes label)
    (fuel u d : ℕ) (hu : u < T.nodes.size) (hd : d = (label u).length)
    (hfuel : T.text.size + 1 - d ≤ fuel) (s : ℕ) :
    s ∈ collectSubtreeIndicesAux T fuel u d ↔
      ∃ (ℓ : ℕ) (hℓ : ℓ < T.nodes.size),
        InSubtree T.nodes u ℓ ∧ 0 < ℓ ∧ (T.nodes[ℓ]'hℓ).children = [] ∧
          s = T.text.size - (label ℓ).length := by
  have hle_u : d ≤ T.text.size := by
    rw [hd]; exact hT.label_length_le hu
  induction fuel generalizing u d with
  | zero => omega
  | succ f ih =>
    dsimp only [collectSubtreeIndicesAux]
    rw [Array.getElem?_eq_getElem hu]
    dsimp only
    by_cases hleaf : (T.nodes[u]'hu).children.isEmpty
    · simp only [hleaf, ↓reduceIte]
      have hnil : (T.nodes[u]'hu).children = [] := List.isEmpty_iff.mp hleaf
      by_cases hu0 : 0 < u
      · simp only [hu0, ↓reduceIte, List.mem_singleton]
        constructor
        · intro hs
          exact ⟨u, hu, InSubtree.refl u hu, hu0, hnil, by omega⟩
        · rintro ⟨ℓ, hℓ, hsub, _, _, rfl⟩
          cases hsub with
          | refl => rw [hd]
          | step _ hch _ => rw [hnil] at hch; simp at hch
      · simp only [hu0, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨ℓ, hℓ, hsub, hℓ0, _, _⟩
        cases hsub with
        | refl => omega
        | step _ hch _ => rw [hnil] at hch; simp at hch
    · have hne : (T.nodes[u]'hu).children ≠ [] := fun h ↦ hleaf (by simp [h])
      have hleaf_f : (T.nodes[u]'hu).children.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      simp only [hleaf_f, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      constructor
      · rintro ⟨⟨c, ch⟩, hmem, hsin⟩
        obtain ⟨hch, hlen_raw, hedge_pos⟩ := hT.child_label_length hu hmem
        rw [Array.getElem?_eq_getElem hch] at hsin
        dsimp only at hsin
        have hlen_ch : (label ch).length = d + (T.nodes[ch]'hch).edgeLen T.text.size := by
          rw [hlen_raw, hd]
        have hle_ch : (label ch).length ≤ T.text.size := hT.label_length_le hch
        obtain ⟨ℓ, hℓ, hsub, hℓ0, hℓleaf, hs⟩ :=
          (ih ch (d + (T.nodes[ch]'hch).edgeLen T.text.size) hch hlen_ch.symm
            (by omega) (by omega)).mp hsin
        exact ⟨ℓ, hℓ, InSubtree.step hu hmem hsub, hℓ0, hℓleaf, hs⟩
      · rintro ⟨ℓ, hℓ, hsub, hℓ0, hℓleaf, hs⟩
        cases hsub with
        | refl => exact False.elim (hne hℓleaf)
        | @step _ ch _ c _ hmem hrest =>
          obtain ⟨hch, hlen_raw, hedge_pos⟩ := hT.child_label_length hu hmem
          have hlen_ch : (label ch).length = d + (T.nodes[ch]'hch).edgeLen T.text.size := by
            rw [hlen_raw, hd]
          have hle_ch : (label ch).length ≤ T.text.size := hT.label_length_le hch
          refine ⟨(c, ch), hmem, ?_⟩
          rw [Array.getElem?_eq_getElem hch]
          dsimp only
          exact (ih ch (d + (T.nodes[ch]'hch).edgeLen T.text.size) hch hlen_ch.symm
            (by omega) (by omega)).mpr ⟨ℓ, hℓ, hrest, hℓ0, hℓleaf, hs⟩

/-- Subtrees of two distinct children of a common parent are completely disjoint. -/
private theorem disjoint_subtrees_of_children {w : Array β} {pos : ℕ} {nodes : Array (STNode β)}
    {label : ℕ → List β} (hT : ValidTreeAt w pos nodes label)
    {u : ℕ} (hu : u < nodes.size) {c₁ c₂ : β} {ch₁ ch₂ : ℕ}
    (h₁ : (c₁, ch₁) ∈ (nodes[u]'hu).children) (h₂ : (c₂, ch₂) ∈ (nodes[u]'hu).children)
    (hne : (c₁, ch₁) ≠ (c₂, ch₂)) {ℓ : ℕ}
    (hs₁ : InSubtree nodes ch₁ ℓ) (hs₂ : InSubtree nodes ch₂ ℓ) : False := by
  have hc_ne : c₁ ≠ c₂ := by
    intro hEq
    subst hEq
    have hch_eq := eq_of_mem_children_fst_eq (hT.children_keys_nodup u hu) h₁ h₂
    exact hne (by rw [hch_eq])
  obtain ⟨hch₁, _, hst₁, hen₁, hwc₁, hlab₁⟩ := hT.child_valid u hu c₁ ch₁ h₁
  obtain ⟨hch₂, _, hst₂, hen₂, hwc₂, hlab₂⟩ := hT.child_valid u hu c₂ ch₂ h₂
  have hp₁ : label ch₁ <+: label ℓ := hT.prefix_of_inSubtree hs₁
  have hp₂ : label ch₂ <+: label ℓ := hT.prefix_of_inSubtree hs₂
  have hlt₁ : (label u).length < (label ch₁).length := hT.label_length_lt_of_child hu h₁
  have hlt₂ : (label u).length < (label ch₂).length := hT.label_length_lt_of_child hu h₂
  have hlt_ℓ : (label u).length < (label ℓ).length := Nat.lt_of_lt_of_le hlt₁ hp₁.length_le
  have hwc₁' : w[(nodes[ch₁]'hch₁).edgeStart]'(by have := hT.pos_le; omega) = c₁ := by
    rw [Array.getElem?_eq_getElem (by have := hT.pos_le; omega)] at hwc₁
    exact Option.some.inj hwc₁
  have hwc₂' : w[(nodes[ch₂]'hch₂).edgeStart]'(by have := hT.pos_le; omega) = c₂ := by
    rw [Array.getElem?_eq_getElem (by have := hT.pos_le; omega)] at hwc₂
    exact Option.some.inj hwc₂
  have he₁ : (label ℓ)[(label u).length]'hlt_ℓ = c₁ := by
    obtain ⟨r, hr⟩ := hp₁
    have hleft := List.getElem_append_left (bs := r)
      (h' := by rw [List.length_append]; omega) hlt₁
    have hch_e := label_child_getElem hT hu h₁ hch₁ (hT.child_label_length hu h₁).2.2
    simpa only [hr, Nat.add_zero, hwc₁'] using hleft.trans hch_e
  have he₂ : (label ℓ)[(label u).length]'hlt_ℓ = c₂ := by
    obtain ⟨r, hr⟩ := hp₂
    have hleft := List.getElem_append_left (bs := r)
      (h' := by rw [List.length_append]; omega) hlt₂
    have hch_e := label_child_getElem hT hu h₂ hch₂ (hT.child_label_length hu h₂).2.2
    simpa only [hr, Nat.add_zero, hwc₂'] using hleft.trans hch_e
  exact hc_ne (he₁.symm.trans he₂)

/-- **Stage 2 Duplicate-Freedom Theorem:**
On any valid compressed Suffix Tree, `collectSubtreeIndicesAux` never emits a duplicate starting
index. -/
theorem nodup_collectSubtreeIndicesAux {T : SuffixTree β} {label : ℕ → List β}
    (hST : IsSuffixTreeWith T.text T.nodes label)
    (fuel u d : ℕ) (hu : u < T.nodes.size) (hd : d = (label u).length)
    (hfuel : T.text.size + 1 - d ≤ fuel) :
    (collectSubtreeIndicesAux T fuel u d).Nodup := by
  have hT := hST.valid
  have hle_u : d ≤ T.text.size := by rw [hd]; exact hT.label_length_le hu
  induction fuel generalizing u d with
  | zero => omega
  | succ f ih =>
    dsimp only [collectSubtreeIndicesAux]
    rw [Array.getElem?_eq_getElem hu]
    dsimp only
    by_cases hleaf : (T.nodes[u]'hu).children.isEmpty
    · simp only [hleaf, ↓reduceIte]
      split_ifs <;> simp
    · have hne : (T.nodes[u]'hu).children ≠ [] := fun h ↦ hleaf (by simp [h])
      have hleaf_f : (T.nodes[u]'hu).children.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      simp only [hleaf_f, Bool.false_eq_true, ↓reduceIte]
      rw [List.nodup_flatMap]
      constructor
      · rintro ⟨c, ch⟩ hmem
        obtain ⟨hch, hlen_raw, hedge_pos⟩ := hT.child_label_length hu hmem
        rw [Array.getElem?_eq_getElem hch]
        dsimp only
        have hlen_ch : (label ch).length = d + (T.nodes[ch]'hch).edgeLen T.text.size := by
          rw [hlen_raw, hd]
        have hle_ch : (label ch).length ≤ T.text.size := hT.label_length_le hch
        exact ih ch (d + (T.nodes[ch]'hch).edgeLen T.text.size) hch hlen_ch.symm
          (by omega) (by omega)
      · have hpw_ne : (T.nodes[u]'hu).children.Pairwise (· ≠ ·) :=
          List.Pairwise.imp (fun h hEq ↦ h (congrArg Prod.fst hEq))
            (List.pairwise_map.mp (hT.children_keys_nodup u hu))
        have hmem_pair : ∀ (l : List (β × ℕ)),
            (∀ p ∈ l, p ∈ (T.nodes[u]'hu).children) → l.Pairwise (· ≠ ·) →
            l.Pairwise fun p₁ p₂ ↦
              ∀ s, s ∈ (match T.nodes[p₁.2]? with
                  | none => []
                  | some chNd =>
                    collectSubtreeIndicesAux T f p₁.2 (d + chNd.edgeLen T.text.size)) →
                s ∉ (match T.nodes[p₂.2]? with
                  | none => []
                  | some chNd =>
                    collectSubtreeIndicesAux T f p₂.2 (d + chNd.edgeLen T.text.size)) := by
          intro l hl hpw
          induction hpw with
          | nil => exact List.Pairwise.nil
          | @cons p₁ rest hne_rest _ ih_pw =>
            refine List.Pairwise.cons (fun p₂ hp₂ s hs₁ hs₂ ↦ ?_)
              (ih_pw fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
            rcases p₁ with ⟨c₁, ch₁⟩
            rcases p₂ with ⟨c₂, ch₂⟩
            have hm₁ : (c₁, ch₁) ∈ (T.nodes[u]'hu).children := hl _ (List.mem_cons_self ..)
            have hm₂ : (c₂, ch₂) ∈ (T.nodes[u]'hu).children :=
              hl _ (List.mem_cons_of_mem _ hp₂)
            obtain ⟨hch₁, hlen₁_raw, hp1_pos⟩ := hT.child_label_length hu hm₁
            obtain ⟨hch₂, hlen₂_raw, hp2_pos⟩ := hT.child_label_length hu hm₂
            rw [Array.getElem?_eq_getElem hch₁] at hs₁
            rw [Array.getElem?_eq_getElem hch₂] at hs₂
            dsimp only at hs₁ hs₂
            have hlen₁ : (label ch₁).length = d + (T.nodes[ch₁]'hch₁).edgeLen T.text.size := by
              rw [hlen₁_raw, hd]
            have hlen₂ : (label ch₂).length = d + (T.nodes[ch₂]'hch₂).edgeLen T.text.size := by
              rw [hlen₂_raw, hd]
            obtain ⟨ℓ₁, hℓ₁, hsub₁, hℓ₁0, hleaf₁, hs1_eq⟩ :=
              (mem_collectSubtreeIndicesAux_iff hT f ch₁ _ hch₁ hlen₁.symm
                (by omega) s).mp hs₁
            obtain ⟨ℓ₂, hℓ₂, hsub₂, hℓ₂0, hleaf₂, hs2_eq⟩ :=
              (mem_collectSubtreeIndicesAux_iff hT f ch₂ _ hch₂ hlen₂.symm
                (by omega) s).mp hs₂
            have hlab_eq : label ℓ₁ = label ℓ₂ := by
              rw [hST.leaf_is_suffix ℓ₁ hℓ₁ hℓ₁0 hleaf₁, hST.leaf_is_suffix ℓ₂ hℓ₂ hℓ₂0 hleaf₂,
                ← hs1_eq, ← hs2_eq]
            have hℓ_eq : ℓ₁ = ℓ₂ := hT.label_injective ℓ₁ ℓ₂ hℓ₁ hℓ₂ hlab_eq
            subst hℓ_eq
            exact disjoint_subtrees_of_children hT hu hm₁ hm₂ (hne_rest _ hp₂) hsub₁ hsub₂
        exact hmem_pair _ (fun _ h ↦ h) hpw_ne

/-- **Stage 2 Linear Visited-Node Bound (Non-Root Subtrees):**
Because every non-root internal node of a compressed Suffix Tree has branching degree `≥ 2`,
traversing the subtree of any non-root node `u > 0` visits strictly fewer than `2 * occ` nodes
(`visited + 1 ≤ 2 * occ`). -/
theorem stage2VisitedAux_nonroot_le {T : SuffixTree β} {label : ℕ → List β}
    (hT : ValidTreeAt T.text T.text.size T.nodes label)
    (fuel u d : ℕ) (hu : u < T.nodes.size) (hu0 : 0 < u) (hd : d = (label u).length)
    (hfuel : T.text.size + 1 - d ≤ fuel) :
    stage2VisitedAux T fuel u + 1 ≤ 2 * (collectSubtreeIndicesAux T fuel u d).length := by
  have hle_u : d ≤ T.text.size := by rw [hd]; exact hT.label_length_le hu
  induction fuel generalizing u d with
  | zero => omega
  | succ f ih =>
    dsimp only [stage2VisitedAux, collectSubtreeIndicesAux]
    rw [Array.getElem?_eq_getElem hu]
    dsimp only
    by_cases hleaf : (T.nodes[u]'hu).children.isEmpty
    · simp only [hleaf, hu0, ↓reduceIte, List.length_singleton]
      omega
    · have hne : (T.nodes[u]'hu).children ≠ [] := fun h ↦ hleaf (by simp [h])
      have hleaf_f : (T.nodes[u]'hu).children.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      simp only [hleaf_f, Bool.false_eq_true, ↓reduceIte]
      have hdeg2 : 2 ≤ (T.nodes[u]'hu).children.length :=
        hT.internal_branching u hu hu0 hne
      have hsum : ∀ (l : List (β × ℕ)), (∀ p ∈ l, p ∈ (T.nodes[u]'hu).children) →
          (l.map fun p ↦ stage2VisitedAux T f p.2).sum + l.length ≤
            2 * (l.flatMap fun p ↦
              match T.nodes[p.2]? with
              | none => []
              | some chNd =>
                collectSubtreeIndicesAux T f p.2 (d + chNd.edgeLen T.text.size)).length := by
        intro l hl
        induction l with
        | nil => simp
        | cons hd_p rest ih_l =>
          rcases hd_p with ⟨c, ch⟩
          have hmem : (c, ch) ∈ (T.nodes[u]'hu).children := hl _ (List.mem_cons_self ..)
          obtain ⟨hch, hch_ne0, _, _, _, _⟩ := hT.child_valid u hu c ch hmem
          obtain ⟨_, hlen_raw, hedge_pos⟩ := hT.child_label_length hu hmem
          have hlen_ch : (label ch).length = d + (T.nodes[ch]'hch).edgeLen T.text.size := by
            rw [hlen_raw, hd]
          have hle_ch : (label ch).length ≤ T.text.size := hT.label_length_le hch
          have hch_bound := ih ch (d + (T.nodes[ch]'hch).edgeLen T.text.size) hch
            (by omega) hlen_ch.symm (by omega) (by omega)
          have hrest_bound := ih_l (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
            List.length_append, Array.getElem?_eq_getElem hch]
          omega
      have hall := hsum (T.nodes[u]'hu).children (fun _ h ↦ h)
      omega

/-- **Stage 2 Linear Visited-Node Bound (All Nodes Including Root):**
For every node `u` (including root `0` when `T.nodes[0]` has at least one child),
`stage2VisitedAux T fuel u ≤ 2 * (collectSubtreeIndicesAux T fuel u d).length`. -/
theorem stage2VisitedAux_le {T : SuffixTree β} {label : ℕ → List β}
    (hT : ValidTreeAt T.text T.text.size T.nodes label)
    (hroot_ne : (T.nodes[0]'hT.root_exists).children ≠ [])
    (fuel u d : ℕ) (hu : u < T.nodes.size) (hd : d = (label u).length)
    (hfuel : T.text.size + 1 - d ≤ fuel) :
    stage2VisitedAux T fuel u ≤ 2 * (collectSubtreeIndicesAux T fuel u d).length := by
  by_cases hu0 : 0 < u
  · have h := stage2VisitedAux_nonroot_le hT fuel u d hu hu0 hd hfuel
    omega
  · have hu_eq : u = 0 := by omega
    subst hu_eq
    have hd0 : d = 0 := by rw [hd, hT.root_label]; rfl
    subst hd0
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [stage2VisitedAux, collectSubtreeIndicesAux]
      rw [Array.getElem?_eq_getElem hT.root_exists]
      dsimp only
      have hne_empty : (T.nodes[0]'hT.root_exists).children.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr hroot_ne
      simp only [hne_empty, Bool.false_eq_true, ↓reduceIte]
      have hdeg1 : 1 ≤ (T.nodes[0]'hT.root_exists).children.length :=
        List.length_pos_of_ne_nil hroot_ne
      have hsum : ∀ (l : List (β × ℕ)), (∀ p ∈ l, p ∈ (T.nodes[0]'hT.root_exists).children) →
          (l.map fun p ↦ stage2VisitedAux T f p.2).sum + l.length ≤
            2 * (l.flatMap fun p ↦
              match T.nodes[p.2]? with
              | none => []
              | some chNd =>
                collectSubtreeIndicesAux T f p.2 (0 + chNd.edgeLen T.text.size)).length := by
        intro l hl
        induction l with
        | nil => simp
        | cons hd_p rest ih_l =>
          rcases hd_p with ⟨c, ch⟩
          have hmem : (c, ch) ∈ (T.nodes[0]'hT.root_exists).children :=
            hl _ (List.mem_cons_self ..)
          obtain ⟨hch, hch_ne0, _, _, _, _⟩ := hT.child_valid 0 hT.root_exists c ch hmem
          obtain ⟨_, hlen_raw, hedge_pos⟩ := hT.child_label_length hT.root_exists hmem
          have hlen_ch : (label ch).length = 0 + (T.nodes[ch]'hch).edgeLen T.text.size := by
            rw [hlen_raw, hT.root_label, List.length_nil]
          have hle_ch : (label ch).length ≤ T.text.size := hT.label_length_le hch
          have hch_bound := stage2VisitedAux_nonroot_le hT f ch
            (0 + (T.nodes[ch]'hch).edgeLen T.text.size) hch (by omega) hlen_ch.symm (by omega)
          have hrest_bound := ih_l (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
            List.length_append, Array.getElem?_eq_getElem hch]
          omega
      have hall := hsum (T.nodes[0]'hT.root_exists).children (fun _ h ↦ h)
      omega

end Stage2Collection

section TwoStageAlgorithm

variable {α : Type*} [DecidableEq α]

/-- **Guan–Zhang Two-Stage Suffix Tree Pattern Matching Algorithm (§III.B, Fig. 5):**
- Stage 1 (`findMatchingNode`): descends compressed edges along `p.map some` in `O(|p|)` time.
- Stage 2 (`collectSubtreeIndices`): traverses the matched node's subtree in `O(occ)` time to
  report all starting indices via depth-adjusted leaf coordinates. -/
@[expose] def twoStageSearch (T : SuffixTree (Option α)) (p : List α) : List ℕ :=
  match findMatchingNode T (p.map some) with
  | none => []
  | some (u, d) => collectSubtreeIndices T u d

/-- Multi-pattern search interface reusing a single prebuilt Suffix Tree `T` across a batch of
patterns (§IV.A.1, §V). -/
@[expose] def twoStageMultiSearch (T : SuffixTree (Option α)) (patterns : List (List α)) :
    List (List α × List ℕ) :=
  patterns.map fun p ↦ (p, twoStageSearch T p)

/-- Combined exact primitive work counter (Stage 1 character comparisons + Stage 2 visited nodes)
for querying pattern `p` against Suffix Tree `T`. -/
@[expose] def twoStageTotalWork (T : SuffixTree (Option α)) (p : List α) : ℕ :=
  stage1Comparisons T (p.map some) + stage2Visited T (p.map some)

/-- **Main Accuracy Theorem (100% Exact Search — Abstract, §III.B, §V):**
For every text `t : List α`, pattern `p : List α`, and position `s : ℕ`,
`s ∈ twoStageSearch (ukkonenBuild t) p ↔ IsMatchPos p t s`. -/
theorem mem_twoStageSearch_iff (t p : List α) (s : ℕ) :
    s ∈ twoStageSearch (ukkonenBuild t) p ↔ IsMatchPos p t s := by
  obtain ⟨label, hST⟩ := ukkonenBuild_isSuffixTree t
  have hT := hST.valid
  have hspec := findMatchingNode_spec (T := ukkonenBuild t) hT (p.map some)
  rw [isMatchPos_iff_terminated]
  dsimp only [twoStageSearch]
  cases hfind : findMatchingNode (ukkonenBuild t) (p.map some) with
  | none =>
    rw [hfind] at hspec
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨hs_lt, hpref⟩
    have hs_arr : s < (terminated t).toArray.size := by simpa using hs_lt
    obtain ⟨ℓ, hℓ, _, _, hlab⟩ := hST.suffix_has_leaf s hs_arr
    have hpref_ℓ : p.map some <+: label ℓ := by
      simpa only [hlab, List.toList_toArray] using hpref
    exact hspec ℓ hℓ hpref_ℓ
  | some ud =>
    rcases ud with ⟨u, d⟩
    rw [hfind] at hspec
    obtain ⟨hu, hd, _, hsub_iff⟩ := hspec
    unfold collectSubtreeIndices
    rw [mem_collectSubtreeIndicesAux_iff hT _ u d hu hd (le_refl _)]
    constructor
    · rintro ⟨ℓ, hℓ, hsub, hℓ0, hleaf, rfl⟩
      have hlab_ℓ := hST.leaf_is_suffix ℓ hℓ hℓ0 hleaf
      have hpref_ℓ : p.map some <+: label ℓ := (hsub_iff ℓ hℓ).mpr hsub
      have hlen_pos : 0 < (label ℓ).length := by
        obtain ⟨par, hpar, c, hch⟩ := hT.has_parent ℓ hℓ0 hℓ
        have := hT.label_length_lt_of_child hpar hch
        omega
      have hle_ℓ : (label ℓ).length ≤ (terminated t).toArray.size := hT.label_length_le hℓ
      have hsz_eq : (terminated t).toArray.size = (terminated t).length := List.size_toArray
      have htext_eq : (ukkonenBuild t).text = (terminated t).toArray := rfl
      refine ⟨by rw [htext_eq]; omega, ?_⟩
      rw [htext_eq]
      rwa [hlab_ℓ, List.toList_toArray] at hpref_ℓ
    · rintro ⟨hs_lt, hpref⟩
      have hs_arr : s < (terminated t).toArray.size := by simpa using hs_lt
      obtain ⟨ℓ, hℓ, hℓ0, hleaf, hlab⟩ := hST.suffix_has_leaf s hs_arr
      have hpref_ℓ : p.map some <+: label ℓ := by
        simpa only [hlab, List.toList_toArray] using hpref
      have hlen_ℓ : (label ℓ).length = (terminated t).toArray.size - s := by
        rw [hlab, List.length_drop, Array.length_toList]
      refine ⟨ℓ, hℓ, (hsub_iff ℓ hℓ).mp hpref_ℓ, hℓ0, hleaf, ?_⟩
      rw [ukkonenBuild_text]
      omega

/-- **Main Duplicate-Freedom Theorem:**
`twoStageSearch (ukkonenBuild t) p` never outputs duplicate starting positions. -/
theorem nodup_twoStageSearch (t p : List α) :
    (twoStageSearch (ukkonenBuild t) p).Nodup := by
  obtain ⟨label, hST⟩ := ukkonenBuild_isSuffixTree t
  have hspec := findMatchingNode_spec (T := ukkonenBuild t) hST.valid (p.map some)
  dsimp only [twoStageSearch]
  cases hfind : findMatchingNode (ukkonenBuild t) (p.map some) with
  | none => simp
  | some ud =>
    rcases ud with ⟨u, d⟩
    rw [hfind] at hspec
    obtain ⟨hu, hd, _, _⟩ := hspec
    exact nodup_collectSubtreeIndicesAux hST _ u d hu hd (le_refl _)

/-- **Equivalence with Naive Search (§III.A, §IV.B):**
`twoStageSearch (ukkonenBuild t) p` is a permutation of `naiveMatches p t`. -/
theorem twoStageSearch_perm_naive (t p : List α) :
    (twoStageSearch (ukkonenBuild t) p).Perm (naiveMatches p t) := by
  have hnd1 := nodup_twoStageSearch t p
  have hnd2 : (naiveMatches p t).Nodup :=
    List.Pairwise.imp (fun h ↦ Nat.ne_of_lt h) (pairwise_lt_naiveMatches p t)
  exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun s ↦ by
    rw [mem_twoStageSearch_iff, mem_naiveMatches_iff]

/-- **Equivalence with KMP (`CslibFrontier.Algorithms.Lean.KMP`, §III.A, §IV.B):**
`twoStageSearch (ukkonenBuild t) p` is a permutation of `kmpMatches p t`. -/
theorem twoStageSearch_perm_kmp (t p : List α) :
    (twoStageSearch (ukkonenBuild t) p).Perm (kmpMatches p t) := by
  rw [kmpMatches_eq_naiveMatches]
  exact twoStageSearch_perm_naive t p

/-- **Equivalence with Boyer–Moore (§III.A, §IV.B):**
`twoStageSearch (ukkonenBuild t) p` is a permutation of `boyerMooreMatches p t`. -/
theorem twoStageSearch_perm_boyerMoore (t p : List α) :
    (twoStageSearch (ukkonenBuild t) p).Perm (boyerMooreMatches p t) := by
  rw [boyerMooreMatches_eq_naiveMatches]
  exact twoStageSearch_perm_naive t p

/-- **Equivalence with Rabin–Karp (§III.A, §IV.B):**
`twoStageSearch (ukkonenBuild t) p` is a permutation of `rabinKarpMatches code base mod p t`. -/
theorem twoStageSearch_perm_rabinKarp (code : α → ℕ)
    (base mod : ℕ) (t p : List α) :
    (twoStageSearch (ukkonenBuild t) p).Perm (rabinKarpMatches code base mod p t) := by
  rw [rabinKarpMatches_eq_naiveMatches]
  exact twoStageSearch_perm_naive t p

/-- **Exact Occurrence Count Agreement:**
`twoStageSearch (ukkonenBuild t) p` reports the exact same number of occurrences as `naiveMatches`
and `kmpMatches`. -/
theorem twoStageSearch_length_eq_naive (t p : List α) :
    (twoStageSearch (ukkonenBuild t) p).length = (naiveMatches p t).length :=
  (twoStageSearch_perm_naive t p).length_eq

/-- **Bridge to Upstream Aho–Corasick (`CslibFrontier.Algorithms.Lean.AhoCorasick`):**
For any non-empty pattern `p ≠ []`, starting positions reported by `twoStageSearch` correspond
bijectively (shifted by `p.length`) to ending positions reported by `ahoCorasickSearch [p] t`. -/
theorem twoStageSearch_equiv_ahoCorasick {t p : List α} (hp : p ≠ []) (s : ℕ) :
    s ∈ twoStageSearch (ukkonenBuild t) p ↔
      (s + p.length, p) ∈ ahoCorasickSearch [p] t := by
  rw [mem_twoStageSearch_iff, ahoCorasickSearch_singleton hp t, List.mem_map]
  constructor
  · intro hm
    exact ⟨s, (mem_kmpMatches_iff p t s).mpr hm, rfl⟩
  · rintro ⟨s', hs', heq⟩
    have hss : s' = s := by
      have := congrArg Prod.fst heq
      dsimp only at this
      omega
    subst hss
    exact (mem_kmpMatches_iff p t s').mp hs'

/-- **Bridge to Upstream Suffix Array Search (`CslibFrontier.Algorithms.Lean.SuffixArray`):**
For any linearly ordered alphabet `[LinearOrder α]`, any valid suffix array `sa` of `t`, and any
non-empty pattern `p ≠ []`, `twoStageSearch (ukkonenBuild t) p` reports the exact same match
positions as `Cslib.Algorithms.Lean.SuffixArray.occurrences t sa p`. -/
theorem twoStageSearch_equiv_suffixArray {α : Type*} [LinearOrder α]
    {t : List α} {sa : List ℕ} (hsa : Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray t sa)
    {p : List α} (hp : p ≠ []) (s : ℕ) :
    s ∈ twoStageSearch (ukkonenBuild t) p ↔
      s ∈ Cslib.Algorithms.Lean.SuffixArray.occurrences t sa p := by
  rw [mem_twoStageSearch_iff, Cslib.Algorithms.Lean.SuffixArray.mem_occurrences hsa p]
  constructor
  · intro hm
    obtain ⟨hle, htake⟩ := isMatchPos_iff_take_eq.mp hm
    have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
    refine ⟨by omega, ?_⟩
    have hpref := List.take_prefix p.length (t.drop s)
    rwa [htake] at hpref
  · rintro ⟨hs_lt, hpref⟩
    have hlen_le := hpref.length_le
    rw [List.length_drop] at hlen_le
    apply isMatchPos_iff_take_eq.mpr
    refine ⟨by omega, ?_⟩
    obtain ⟨r, hr⟩ := hpref
    rw [← hr, List.take_left]

/-- **Multi-Pattern Query Correctness (§IV.A.1, §V):**
Querying any batch `patterns` against a single prebuilt Suffix Tree `ukkonenBuild t` returns exact,
duplicate-free occurrence lists for every pattern in the batch. -/
theorem twoStageMultiSearch_spec (t : List α) (patterns : List (List α)) :
    ∀ p ∈ patterns,
      (p, twoStageSearch (ukkonenBuild t) p) ∈ twoStageMultiSearch (ukkonenBuild t) patterns ∧
      (twoStageSearch (ukkonenBuild t) p).Nodup ∧
      ∀ s, s ∈ twoStageSearch (ukkonenBuild t) p ↔ IsMatchPos p t s := by
  intro p hp
  exact ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, nodup_twoStageSearch t p, mem_twoStageSearch_iff t p⟩

/-- **Stage 1 `O(|p|)` Query Complexity on `ukkonenBuild t` (§III.B.1, §V).** -/
theorem twoStageSearch_stage1_complexity (t p : List α) :
    stage1Comparisons (ukkonenBuild t) (p.map some) ≤ p.length := by
  have h := stage1Comparisons_le (ukkonenBuild t) (p.map some)
  simpa only [List.length_map] using h

/-- **Stage 2 `O(occ)` Query Complexity on `ukkonenBuild t` (§III.B.2, §V):**
Stage 2 visits at most `2 * occ` nodes, where `occ = (twoStageSearch (ukkonenBuild t) p).length`. -/
theorem twoStageSearch_stage2_complexity (t p : List α) :
    stage2Visited (ukkonenBuild t) (p.map some) ≤
      2 * (twoStageSearch (ukkonenBuild t) p).length := by
  obtain ⟨label, hST⟩ := ukkonenBuild_isSuffixTree t
  have hT := hST.valid
  have hroot_ne : ((ukkonenBuild t).nodes[0]'hT.root_exists).children ≠ [] := by
    obtain ⟨v, hv, hv0, _, _⟩ := hST.suffix_has_leaf 0 (by rw [terminated_toArray_size]; omega)
    have hsub := hT.inSubtree_root hv
    cases hsub with
    | refl => omega
    | step _ hch _ =>
      intro hnil
      rw [hnil] at hch
      simp at hch
  have hspec := findMatchingNode_spec (T := ukkonenBuild t) hT (p.map some)
  dsimp only [stage2Visited, twoStageSearch]
  cases hfind : findMatchingNode (ukkonenBuild t) (p.map some) with
  | none => simp
  | some ud =>
    rcases ud with ⟨u, d⟩
    rw [hfind] at hspec
    obtain ⟨hu, hd, _, _⟩ := hspec
    exact stage2VisitedAux_le hT hroot_ne _ u d hu hd (le_refl _)

/-- **Combined `O(|p| + occ)` Query Complexity Theorem (Abstract, §I, §III.B, §V):**
Total work performed by `twoStageSearch` (Stage 1 character comparisons + Stage 2 visited tree
nodes) is bounded by `|p| + 2 * occ`, completely independent of the text length `n`. -/
theorem twoStageSearch_total_complexity (t p : List α) :
    twoStageTotalWork (ukkonenBuild t) p ≤
      p.length + 2 * (twoStageSearch (ukkonenBuild t) p).length := by
  unfold twoStageTotalWork
  have h1 := twoStageSearch_stage1_complexity t p
  have h2 := twoStageSearch_stage2_complexity t p
  omega

/-- **End-to-End Guan–Zhang Pipeline Theorem (Abstract, §I, §III.B, §IV.B.2, §V):**
For any text `t : List α` of length `n`:
1. **Linear construction time**: Ukkonen's online build executes at most `3 * (n + 1)` primitive
   operations (`canonSteps + rule2Steps + rule3Steps`).
2. **Linear space**: the compressed Suffix Tree contains at most `2 * n + 2` nodes (`≤ 2 * n + 1`
   whenever `t ≠ []`).
3. **100% exact accuracy & no duplicates**: for every pattern `p : List α`,
   `twoStageSearch (ukkonenBuild t) p` is duplicate-free and returns precisely all `s` satisfying
   `IsMatchPos p t s`.
4. **`O(|p| + occ)` query complexity**: Stage 1 + Stage 2 total work is at most `|p| + 2 * occ`,
   independent of `n`. -/
theorem ukkonen_twoStage_pipeline (t : List α) :
    let st := ukkonenBuildState (terminated t).toArray
    let T := ukkonenBuild t
    st.canonSteps + st.rule2Steps + st.rule3Steps ≤ 3 * (t.length + 1) ∧
    T.nodes.size ≤ 2 * t.length + 2 ∧
    (t ≠ [] → T.nodes.size ≤ 2 * t.length + 1) ∧
    (∀ p : List α,
      (twoStageSearch T p).Nodup ∧
      (∀ s : ℕ, s ∈ twoStageSearch T p ↔ IsMatchPos p t s) ∧
      twoStageTotalWork T p ≤ p.length + 2 * (twoStageSearch T p).length) := by
  refine ⟨ukkonenBuild_steps_le t, ukkonenBuild_nodeCount_le t,
    fun ht ↦ ukkonenBuild_nodeCount_terminated_le ht, fun p ↦
      ⟨nodup_twoStageSearch t p, mem_twoStageSearch_iff t p,
        twoStageSearch_total_complexity t p⟩⟩

end TwoStageAlgorithm

section ConcreteWitnesses

private theorem perm_of_nodup_of_all_mem {l₁ l₂ : List ℕ}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (h12 : l₁.all (fun x ↦ decide (x ∈ l₂)) = true)
    (h21 : l₂.all (fun x ↦ decide (x ∈ l₁)) = true) : l₁.Perm l₂ :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr fun x ↦
    ⟨fun hx ↦ decide_eq_true_eq.mp (List.all_eq_true.mp h12 x hx),
     fun hx ↦ decide_eq_true_eq.mp (List.all_eq_true.mp h21 x hx)⟩

/-- Non-degenerate joint witness on `"Mississippi"` (§IV.B.2 L167):
verifies exact Suffix Tree size (`19` nodes) vs. Suffix Trie size (`66` nodes), exact match
positions for `"issi"` (`{1, 4}`), `"ss"` (`{2, 5}`), `"ipp"` (`{7}`), and absent `"xyz"` (`∅`),
plus Stage 1 comparison counts bounded by pattern length. -/
theorem witness_mississippi_twoStage :
    let t := "Mississippi".toList
    let T := ukkonenBuild t
    T.nodes.size = 19 ∧
    (buildSuffixTrie (terminated t)).nodeCount = 66 ∧
    (twoStageSearch T "issi".toList).Perm [1, 4] ∧
    (twoStageSearch T "ss".toList).Perm [2, 5] ∧
    twoStageSearch T "ipp".toList = [7] ∧
    twoStageSearch T "xyz".toList = [] ∧
    stage1Comparisons T ("issi".toList.map some) ≤ 4 := by
  refine ⟨mississippi_suffixTree_nodeCount, mississippi_suffixTrie_nodeCount, ?_, ?_, ?_, ?_, ?_⟩
  · exact perm_of_nodup_of_all_mem (nodup_twoStageSearch _ _) (by decide) (by decide) (by decide)
  · exact perm_of_nodup_of_all_mem (nodup_twoStageSearch _ _) (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact twoStageSearch_stage1_complexity "Mississippi".toList "issi".toList

/-- Non-degenerate joint witness on a genomic DNA sequence `"ACGTACGTACGTTACGT"` (Abstract &
§IV.A.1 bioinformatics application): verifies linear Suffix Tree space, exact match recovery for
repeated motif `"ACGT"` (`{0, 4, 8, 13}`) and mutation motif `"CGTT"` (`{9}`), and `O(|p| + occ)`
query work. -/
theorem witness_dna_twoStage :
    let dna := "ACGTACGTACGTTACGT".toList
    let T := ukkonenBuild dna
    T.nodes.size ≤ 2 * dna.length + 1 ∧
    (twoStageSearch T "ACGT".toList).Perm [0, 4, 8, 13] ∧
    twoStageSearch T "CGTT".toList = [9] ∧
    twoStageSearch T "TTTT".toList = [] ∧
    twoStageTotalWork T "ACGT".toList ≤ 4 + 2 * 4 := by
  refine ⟨ukkonenBuild_nodeCount_terminated_le (by decide), ?_, ?_, ?_, ?_⟩
  · exact perm_of_nodup_of_all_mem (nodup_twoStageSearch _ _) (by decide) (by decide) (by decide)
  · decide
  · decide
  · have hwork := twoStageSearch_total_complexity "ACGTACGTACGTTACGT".toList "ACGT".toList
    have hlen :
        (twoStageSearch (ukkonenBuild "ACGTACGTACGTTACGT".toList) "ACGT".toList).length = 4 := by
      decide
    have hplen : ("ACGT".toList).length = 4 := rfl
    omega

/-- Non-degenerate joint witness unifying Fig. 1 (`"ABCABCABC"`, §III.A L61–66) with the two-stage
Suffix Tree search algorithm: verifies the exact KMP LPS array `[0, 0, 0, 1, 2, 3, 4, 5, 6]`
alongside exact Suffix Tree recovery of `"ABC"` (`{0, 3, 6}`) and `"ABCABC"` (`{0, 3}`). -/
theorem witness_abcabcabc_unified :
    let s := "ABCABCABC".toList
    let T := ukkonenBuild s
    (kmpLpsArray s.toArray).toList = [0, 0, 0, 1, 2, 3, 4, 5, 6] ∧
    (twoStageSearch T "ABC".toList).Perm [0, 3, 6] ∧
    (twoStageSearch T "ABCABC".toList).Perm [0, 3] := by
  refine ⟨fig1_kmp_lps_abcabcabc.1, ?_, ?_⟩
  · exact perm_of_nodup_of_all_mem (nodup_twoStageSearch _ _) (by decide) (by decide) (by decide)
  · exact perm_of_nodup_of_all_mem (nodup_twoStageSearch _ _) (by decide) (by decide) (by decide)

end ConcreteWitnesses

end Papers.arxiv_2512_16927
