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

public import Papers.arxiv_2512_16927.Baselines

/-!
# Sentinel-Terminated Texts and Suffix Tries

Formalization of sentinel-terminated strings and the uncompressed Suffix Trie structure discussed
in Section III.B (Fig. 4) and Section IV.B.2 of Xinyu Guan and Shaohua Zhang, *"Optimizing Text
Search: A Novel Pattern Matching Algorithm Based on Ukkonen's Approach"* (`arXiv:2512.16927`).

## Main definitions

- `terminated`: appends a unique sentinel `none : Option α` to `t.map some`, guaranteeing that no
  suffix is a proper prefix of another distinct suffix.
- `SuffixTrie`: uncompressed single-character branching trie storing every suffix of a text.
- `buildSuffixTrie`, `SuffixTrie.nodeCount`, `SuffixTrie.search`: suffix trie construction, node
  count, and pattern search.

## Main results

- `isMatchPos_iff_terminated` and `terminated_suffix_prefix_iff`: exact correspondence between
  matches in `t` and `terminated t`, and prefix-freedom of distinct suffixes.
- `mem_suffixTrie_search_iff`: exactness of pattern matching in `buildSuffixTrie (terminated t)`.
- `buildSuffixTrie_nodeCount_le` and `buildSuffixTrie_nodeCount_of_nodup`: quadratic `Θ(n²)` node
  bound (`≤ m(m+1)/2 + 1`, achieved with equality on texts with pairwise distinct characters).
- `mississippi_suffixTrie_nodeCount`: exact verification of Section IV.B.2 (L167) that the Suffix
  Trie of `"Mississippi$"` uses exactly `66` nodes.
-/

public section

namespace Papers.arxiv_2512_16927

section Terminated

variable {α : Type*}

/-- Appends a fresh unique sentinel character `none` (corresponding to `$`) to `t.map some`, so
every non-empty suffix terminates uniquely at index `t.length`. -/
@[expose] def terminated (t : List α) : List (Option α) :=
  t.map some ++ [none]

/-- Length of `terminated t` is `t.length + 1`. -/
@[simp]
theorem terminated_length (t : List α) : (terminated t).length = t.length + 1 := by
  simp [terminated]

/-- Before the sentinel position, `terminated t` agrees with `t.map some`. -/
theorem terminated_getElem_lt (t : List α) {i : ℕ} (hi : i < t.length) :
    (terminated t)[i]'(by simp; omega) = some (t[i]'hi) := by
  have hlen : i < (t.map some).length := by simp [hi]
  change (t.map some ++ [none])[i]'(by simp; omega) = some (t[i]'hi)
  rw [List.getElem_append_left hlen, List.getElem_map]

/-- At the final position `t.length`, `terminated t` holds the sentinel `none`. -/
theorem terminated_getElem_last (t : List α) :
    (terminated t)[t.length]'(by simp) = none := by
  simp [terminated]

/-- The sentinel `none` occurs in `terminated t` exclusively at index `t.length`. -/
theorem terminated_getElem_eq_none_iff (t : List α) {i : ℕ} (hi : i < (terminated t).length) :
    (terminated t)[i]'hi = none ↔ i = t.length := by
  simp only [terminated_length] at hi
  by_cases hlt : i < t.length
  · rw [terminated_getElem_lt t hlt]
    exact ⟨by simp, fun h ↦ by omega⟩
  · have heq : i = t.length := by omega
    subst heq
    simp [terminated_getElem_last]

/-- Dropping `t.length` elements from `terminated t` yields the singleton sentinel `[none]`. -/
theorem terminated_drop_length (t : List α) : (terminated t).drop t.length = [none] := by
  simp [terminated]

/-- Array size of `(terminated t).toArray` equals `t.length + 1`. -/
theorem terminated_toArray_size (t : List α) : (terminated t).toArray.size = t.length + 1 := by
  simp [terminated]

/-- Every suffix of `terminated t` is nonempty. -/
theorem terminated_drop_ne_nil (t : List α) {i : ℕ} (hi : i < (terminated t).length) :
    (terminated t).drop i ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [List.length_drop, List.length_nil] at this
  omega

/-- Exact match correspondence between `t` and `terminated t`. -/
theorem isMatchPos_iff_terminated (p t : List α) (s : ℕ) :
    IsMatchPos p t s ↔ s < (terminated t).length ∧ p.map some <+: (terminated t).drop s := by
  rw [isMatchPos_iff_getElem?]
  constructor
  · rintro ⟨hle, hget⟩
    refine ⟨by simp; omega, ?_⟩
    refine ⟨((terminated t).drop s).drop p.length, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_map, List.length_drop, terminated_length]
      omega
    · intro j hj1 hj2
      by_cases hj : j < p.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_drop]
        have hq := hget j hj
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at hq
        rw [terminated_getElem_lt t (by omega), Option.some.inj hq]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.getElem_drop]
        congr 1
        omega
  · rintro ⟨hs, hpref⟩
    simp only [terminated_length] at hs
    have hlen : p.length ≤ t.length + 1 - s := by
      have h1 := hpref.length_le
      simp only [List.length_map, List.length_drop, terminated_length] at h1
      exact h1
    have hget : ∀ j < p.length, s + j < t.length ∧ p[j]? = t[s + j]? := by
      intro j hj
      obtain ⟨r, hr⟩ := hpref
      have hj' : j < (p.map some).length := by simp [hj]
      have h1 : ((terminated t).drop s)[j]'(by simp; omega) = some (p[j]'hj) := by
        have h2 : (p.map some ++ r)[j]'(by rw [List.length_append]; omega) = some (p[j]'hj) := by
          rw [List.getElem_append_left hj', List.getElem_map]
        simpa only [hr] using h2
      rw [List.getElem_drop] at h1
      have hne : s + j ≠ t.length := by
        intro heq
        have hnone := (terminated_getElem_eq_none_iff t (by simp; omega)).mpr heq
        rw [hnone] at h1
        cases h1
      have hlt : s + j < t.length := by omega
      rw [terminated_getElem_lt t hlt] at h1
      refine ⟨hlt, ?_⟩
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hlt, Option.some.inj h1]
    have hle : s + p.length ≤ t.length := by
      cases hp : p.length with
      | zero => omega
      | succ k =>
        have hk := (hget k (by omega)).1
        omega
    exact ⟨hle, fun j hj ↦ (hget j hj).2⟩

/-- Prefix-freedom of sentinel-terminated suffixes: among valid suffix indices
`i, j < (terminated t).length`, one suffix is a prefix of another if and only if `i = j`. -/
theorem terminated_suffix_prefix_iff (t : List α) {i j : ℕ}
    (hi : i < (terminated t).length) (hj : j < (terminated t).length) :
    (terminated t).drop i <+: (terminated t).drop j ↔ i = j := by
  simp only [terminated_length] at hi hj
  constructor
  · intro hpref
    obtain ⟨r, hr⟩ := hpref
    have hlen : t.length + 1 - i ≤ t.length + 1 - j := by
      have := congrArg List.length hr
      simp only [List.length_append, List.length_drop, terminated_length] at this
      omega
    set d := t.length - i
    have hd : d < ((terminated t).drop i).length := by
      simp only [List.length_drop, terminated_length]
      omega
    have hlast_i : ((terminated t).drop i)[d]'hd = none := by
      rw [List.getElem_drop]
      have hidx : i + d = t.length := by omega
      simpa only [hidx] using terminated_getElem_last t
    have hdj : d < ((terminated t).drop j).length := by
      simp only [List.length_drop, terminated_length]
      omega
    have hlast_j : ((terminated t).drop j)[d]'hdj = none := by
      have h2 : ((terminated t).drop i ++ r)[d]'(by rw [List.length_append]; omega) = none := by
        rw [List.getElem_append_left hd, hlast_i]
      simpa only [hr] using h2
    rw [List.getElem_drop] at hlast_j
    have heq := (terminated_getElem_eq_none_iff t (by simp only [terminated_length]; omega)).mp
      hlast_j
    omega
  · rintro rfl
    exact List.prefix_rfl

/-- Appending the sentinel preserves pairwise distinctness of characters. -/
theorem terminated_nodup_of_nodup {t : List α} (ht : t.Nodup) : (terminated t).Nodup := by
  unfold terminated
  rw [List.nodup_append]
  refine ⟨ht.map (fun _ _ h ↦ Option.some.inj h), List.nodup_singleton none, ?_⟩
  intro x hx y hy hxy
  rw [List.mem_map] at hx
  rw [List.mem_singleton] at hy
  rcases hx with ⟨a, _, rfl⟩
  subst hy
  cases hxy

end Terminated

section SuffixTrieDef

variable {β : Type*}

/-- Uncompressed Suffix Trie (§III.B, Fig. 4): each node stores the starting indices of suffixes
terminating at this node and a list of single-character labeled child edges. -/
inductive SuffixTrie (β : Type*) where
  | node (leaves : List ℕ) (children : List (β × SuffixTrie β)) : SuffixTrie β

/-- The empty single-root Suffix Trie. -/
@[expose] def SuffixTrie.empty : SuffixTrie β :=
  .node [] []

mutual
/-- Total number of nodes in a `SuffixTrie` (including the root). -/
@[expose] def SuffixTrie.nodeCount : SuffixTrie β → ℕ
  | .node _ chs => 1 + SuffixTrie.nodeCountChildren chs

/-- Sum of node counts over a child edge list. -/
@[expose] def SuffixTrie.nodeCountChildren : List (β × SuffixTrie β) → ℕ
  | [] => 0
  | (_, child) :: rest => child.nodeCount + SuffixTrie.nodeCountChildren rest
end

mutual
/-- Collect all suffix start indices stored at leaves inside a subtree. -/
@[expose] def SuffixTrie.collectLeaves : SuffixTrie β → List ℕ
  | .node ls chs => ls ++ SuffixTrie.collectLeavesChildren chs

/-- Collect leaves across a child edge list. -/
@[expose] def SuffixTrie.collectLeavesChildren : List (β × SuffixTrie β) → List ℕ
  | [] => []
  | (_, child) :: rest => child.collectLeaves ++ SuffixTrie.collectLeavesChildren rest
end

/-- Update the child branch for character `c` by applying `f`, inserting a new branch from
`SuffixTrie.empty` if `c` is not yet present. -/
@[expose] def SuffixTrie.insertChild [DecidableEq β] (c : β)
    (f : SuffixTrie β → SuffixTrie β) :
    List (β × SuffixTrie β) → List (β × SuffixTrie β)
  | [] => [(c, f SuffixTrie.empty)]
  | (k, child) :: rest =>
    if k = c then (k, f child) :: rest
    else (k, child) :: SuffixTrie.insertChild c f rest

/-- Insert suffix `s` with starting index `idx` character-by-character into a `SuffixTrie`. -/
@[expose] def SuffixTrie.insertPath [DecidableEq β] (idx : ℕ) :
    List β → SuffixTrie β → SuffixTrie β
  | [], .node ls chs => .node (idx :: ls) chs
  | c :: cs, .node ls chs =>
    .node ls (SuffixTrie.insertChild c (SuffixTrie.insertPath idx cs) chs)

/-- Build the uncompressed Suffix Trie for the first `k` suffixes of `w`. -/
@[expose] def buildSuffixTrieAux [DecidableEq β] (w : List β) : ℕ → SuffixTrie β
  | 0 => SuffixTrie.empty
  | k + 1 => SuffixTrie.insertPath k (w.drop k) (buildSuffixTrieAux w k)

/-- Build the uncompressed Suffix Trie of `w` (§III.B, Fig. 4). -/
@[expose] def buildSuffixTrie [DecidableEq β] (w : List β) : SuffixTrie β :=
  buildSuffixTrieAux w w.length

/-- Walk down a `SuffixTrie` matching pattern `p` character-by-character from the root. -/
@[expose] def SuffixTrie.lookup [DecidableEq β] : List β → SuffixTrie β → Option (SuffixTrie β)
  | [], t => some t
  | c :: cs, .node _ chs =>
    match chs.find? (fun p ↦ p.1 == c) with
    | some (_, child) => child.lookup cs
    | none => none

/-- Search a `SuffixTrie` for pattern `p`, returning all suffix start indices in the matched
subtree. -/
@[expose] def SuffixTrie.search [DecidableEq β] (t : SuffixTrie β) (p : List β) : List ℕ :=
  match t.lookup p with
  | some sub => sub.collectLeaves
  | none => []

end SuffixTrieDef

section SuffixTrieProperties

variable {β : Type*} [DecidableEq β]

private theorem nodeCount_insertPath_empty (idx : ℕ) (s : List β) :
    (SuffixTrie.insertPath idx s SuffixTrie.empty).nodeCount = s.length + 1 := by
  induction s with
  | nil =>
    simp [SuffixTrie.insertPath, SuffixTrie.empty, SuffixTrie.nodeCount,
      SuffixTrie.nodeCountChildren]
  | cons c cs ih =>
    have h1 : SuffixTrie.insertPath idx (c :: cs) SuffixTrie.empty =
        .node [] [(c, SuffixTrie.insertPath idx cs SuffixTrie.empty)] := rfl
    rw [h1]
    simp only [SuffixTrie.nodeCount, SuffixTrie.nodeCountChildren, ih, List.length_cons]
    omega

private theorem nodeCount_insertPath_le (idx : ℕ) (s : List β) (t : SuffixTrie β) :
    (SuffixTrie.insertPath idx s t).nodeCount ≤ t.nodeCount + s.length := by
  induction s generalizing t with
  | nil =>
    cases t with
    | node ls chs =>
      simp only [SuffixTrie.insertPath, SuffixTrie.nodeCount, List.length_nil, Nat.add_zero]
      exact le_rfl
  | cons c cs ih =>
    cases t with
    | node ls chs =>
      simp only [SuffixTrie.insertPath, SuffixTrie.nodeCount, List.length_cons]
      have hchs :
          SuffixTrie.nodeCountChildren
              (SuffixTrie.insertChild c (SuffixTrie.insertPath idx cs) chs) ≤
            SuffixTrie.nodeCountChildren chs + (cs.length + 1) := by
        induction chs with
        | nil =>
          simp only [SuffixTrie.insertChild, SuffixTrie.nodeCountChildren,
            nodeCount_insertPath_empty]
          omega
        | cons hd rest ihr =>
          rcases hd with ⟨k, child⟩
          simp only [SuffixTrie.insertChild]
          split_ifs
          · simp only [SuffixTrie.nodeCountChildren]
            have hc := ih child
            omega
          · simp only [SuffixTrie.nodeCountChildren]
            omega
      omega

private theorem nodeCount_buildSuffixTrieAux_le (w : List β) (k : ℕ) (hk : k ≤ w.length) :
    (buildSuffixTrieAux w k).nodeCount ≤
      1 + ((List.range k).map fun i ↦ w.length - i).sum := by
  induction k with
  | zero =>
    simp [buildSuffixTrieAux, SuffixTrie.empty, SuffixTrie.nodeCount,
      SuffixTrie.nodeCountChildren]
  | succ k' ih =>
    simp only [buildSuffixTrieAux, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    have hstep := nodeCount_insertPath_le k' (w.drop k') (buildSuffixTrieAux w k')
    have hrec := ih (by omega)
    rw [List.length_drop] at hstep
    omega

private theorem sum_range_sub (n : ℕ) :
    ((List.range n).map fun i ↦ n - i).sum = n * (n + 1) / 2 := by
  have h2 : 2 * ((List.range n).map fun i ↦ n - i).sum = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hcongr :
          ((List.range m).map ((fun i ↦ m + 1 - i) ∘ Nat.succ)) =
            (List.range m).map (fun i ↦ m - i) := by
        apply List.map_congr_left
        intro x _
        simp only [Function.comp_apply]
        omega
      have hmap :
          ((List.range (m + 1)).map fun i ↦ m + 1 - i).sum =
            (m + 1) + ((List.range m).map fun i ↦ m - i).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.sub_zero,
          List.map_map, hcongr]
      rw [hmap, Nat.mul_add, ih]
      have hmul1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
        have h1 : (m + 1) * (m + 2) = (m + 1) * m + (m + 1) * 2 := Nat.mul_add (m + 1) m 2
        rw [Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2] at h1
        exact h1
      omega
  omega

/-- Quadratic upper bound on the number of nodes in a Suffix Trie (§III.B): for any text `w` of
length `m`, the Suffix Trie has at most `m(m + 1)/2 + 1` nodes. -/
theorem buildSuffixTrie_nodeCount_le (w : List β) :
    (buildSuffixTrie w).nodeCount ≤ w.length * (w.length + 1) / 2 + 1 := by
  unfold buildSuffixTrie
  have h := nodeCount_buildSuffixTrieAux_le w w.length le_rfl
  rw [sum_range_sub] at h
  omega

private def RootKeysDisjoint (c : β) : SuffixTrie β → Prop
  | .node _ chs => ∀ p ∈ chs, p.1 ≠ c

private theorem rootKeysDisjoint_insertPath {c : β} {idx : ℕ} {s : List β} {t : SuffixTrie β}
    (ht : RootKeysDisjoint c t) (hs : ∀ a, s.head? = some a → a ≠ c) :
    RootKeysDisjoint c (SuffixTrie.insertPath idx s t) := by
  cases s with
  | nil =>
    cases t with
    | node ls chs =>
      simpa only [SuffixTrie.insertPath, RootKeysDisjoint] using ht
  | cons a as =>
    cases t with
    | node ls chs =>
      have hac : a ≠ c := hs a rfl
      simp only [SuffixTrie.insertPath, RootKeysDisjoint] at ht ⊢
      induction chs with
      | nil =>
        intro p hp
        simp only [SuffixTrie.insertChild, List.mem_singleton] at hp
        subst hp
        exact hac
      | cons hd rest ih =>
        rcases hd with ⟨k, child⟩
        simp only [SuffixTrie.insertChild]
        split_ifs
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact ht (k, child) (List.mem_cons_self ..)
          · exact ht p (List.mem_cons_of_mem _ hrest)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact ht (k, child) (List.mem_cons_self ..)
          · exact ih (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq)) p hrest

private theorem nodeCount_insertPath_of_rootKeysDisjoint {c : β} {idx : ℕ} {cs : List β}
    {t : SuffixTrie β} (ht : RootKeysDisjoint c t) :
    (SuffixTrie.insertPath idx (c :: cs) t).nodeCount = t.nodeCount + (cs.length + 1) := by
  cases t with
  | node ls chs =>
    simp only [SuffixTrie.insertPath, SuffixTrie.nodeCount]
    have hchs :
        SuffixTrie.nodeCountChildren
            (SuffixTrie.insertChild c (SuffixTrie.insertPath idx cs) chs) =
          SuffixTrie.nodeCountChildren chs + (cs.length + 1) := by
      induction chs with
      | nil =>
        simp only [SuffixTrie.insertChild, SuffixTrie.nodeCountChildren,
          nodeCount_insertPath_empty]
        omega
      | cons hd rest ih =>
        rcases hd with ⟨k, child⟩
        have hkc : k ≠ c := ht (k, child) (List.mem_cons_self ..)
        simp only [SuffixTrie.insertChild, hkc, ↓reduceIte, SuffixTrie.nodeCountChildren]
        have hrec := ih (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq))
        omega
    omega

private theorem rootKeysDisjoint_buildSuffixTrieAux {w : List β} (hw : w.Nodup) {k : ℕ}
    (hk : k < w.length) :
    RootKeysDisjoint (w[k]'hk) (buildSuffixTrieAux w k) := by
  have hgen : ∀ m ≤ k, RootKeysDisjoint (w[k]'hk) (buildSuffixTrieAux w m) := by
    intro m hm
    induction m with
    | zero =>
      intro p hp
      cases hp
    | succ m' ih =>
      simp only [buildSuffixTrieAux]
      apply rootKeysDisjoint_insertPath (ih (by omega))
      intro a ha
      rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at ha
      rcases Option.some.inj ha with rfl
      intro heq
      have hfin : (⟨m', by omega⟩ : Fin w.length) = ⟨k, hk⟩ :=
        (List.nodup_iff_injective_getElem.mp hw) heq
      have hmk : m' = k := congrArg Fin.val hfin
      omega
  exact hgen k le_rfl

private theorem nodeCount_buildSuffixTrieAux_of_nodup {w : List β} (hw : w.Nodup) (k : ℕ)
    (hk : k ≤ w.length) :
    (buildSuffixTrieAux w k).nodeCount =
      1 + ((List.range k).map fun i ↦ w.length - i).sum := by
  induction k with
  | zero =>
    simp [buildSuffixTrieAux, SuffixTrie.empty, SuffixTrie.nodeCount,
      SuffixTrie.nodeCountChildren]
  | succ k' ih =>
    simp only [buildSuffixTrieAux, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    have hdrop : w.drop k' = w[k']'(by omega) :: w.drop (k' + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop, nodeCount_insertPath_of_rootKeysDisjoint (rootKeysDisjoint_buildSuffixTrieAux hw _)]
    rw [ih (by omega), List.length_drop]
    omega

/-- Exact quadratic node count for strings with pairwise distinct characters (§III.B): when
`w.Nodup`, the Suffix Trie of `w` has exactly `w.length * (w.length + 1) / 2 + 1` nodes (`Θ(n²)`),
quantifying the quadratic space blowup of Suffix Tries compared to linear-space Suffix Trees. -/
theorem buildSuffixTrie_nodeCount_of_nodup {w : List β} (hw : w.Nodup) :
    (buildSuffixTrie w).nodeCount = w.length * (w.length + 1) / 2 + 1 := by
  unfold buildSuffixTrie
  rw [nodeCount_buildSuffixTrieAux_of_nodup hw w.length le_rfl, sum_range_sub]
  omega

private theorem mem_collectLeaves_insertPath_empty (idx : ℕ) (s : List β) (i : ℕ) :
    i ∈ (SuffixTrie.insertPath idx s SuffixTrie.empty).collectLeaves ↔ i = idx := by
  induction s with
  | nil =>
    simp [SuffixTrie.insertPath, SuffixTrie.empty, SuffixTrie.collectLeaves,
      SuffixTrie.collectLeavesChildren]
  | cons c cs ih =>
    have h1 : SuffixTrie.insertPath idx (c :: cs) SuffixTrie.empty =
        .node [] [(c, SuffixTrie.insertPath idx cs SuffixTrie.empty)] := rfl
    rw [h1]
    simp [SuffixTrie.collectLeaves, SuffixTrie.collectLeavesChildren, ih]

private theorem mem_search_insertPath_empty (idx : ℕ) (s p : List β) (i : ℕ) :
    i ∈ (SuffixTrie.insertPath idx s SuffixTrie.empty).search p ↔ i = idx ∧ p <+: s := by
  induction p generalizing s with
  | nil =>
    simp only [SuffixTrie.search, SuffixTrie.lookup, List.nil_prefix, and_true]
    exact mem_collectLeaves_insertPath_empty idx s i
  | cons a ps ih =>
    cases s with
    | nil =>
      simp [SuffixTrie.insertPath, SuffixTrie.empty, SuffixTrie.search, SuffixTrie.lookup]
    | cons c cs =>
      have h1 : SuffixTrie.insertPath idx (c :: cs) SuffixTrie.empty =
          .node [] [(c, SuffixTrie.insertPath idx cs SuffixTrie.empty)] := rfl
      rw [h1]
      simp only [SuffixTrie.search, SuffixTrie.lookup, List.find?_cons]
      by_cases hca : c = a
      · subst hca
        simp only [beq_self_eq_true, List.cons_prefix_cons, true_and]
        exact ih cs
      · have hca' : (c == a) = false := beq_false_of_ne hca
        simp [hca', Ne.symm hca]

private theorem mem_collectLeaves_insertPath (idx : ℕ) (s : List β) (t : SuffixTrie β) (i : ℕ) :
    i ∈ (SuffixTrie.insertPath idx s t).collectLeaves ↔ i = idx ∨ i ∈ t.collectLeaves := by
  induction s generalizing t with
  | nil =>
    cases t with
    | node ls chs =>
      simp [SuffixTrie.insertPath, SuffixTrie.collectLeaves]
  | cons c cs ih =>
    cases t with
    | node ls chs =>
      simp only [SuffixTrie.insertPath, SuffixTrie.collectLeaves, List.mem_append]
      have hchs :
          i ∈ SuffixTrie.collectLeavesChildren
              (SuffixTrie.insertChild c (SuffixTrie.insertPath idx cs) chs) ↔
            i = idx ∨ i ∈ SuffixTrie.collectLeavesChildren chs := by
        induction chs with
        | nil =>
          simp only [SuffixTrie.insertChild, SuffixTrie.collectLeavesChildren, List.append_nil,
            List.not_mem_nil, or_false]
          exact mem_collectLeaves_insertPath_empty idx cs i
        | cons hd rest ihr =>
          rcases hd with ⟨k, child⟩
          simp only [SuffixTrie.insertChild]
          split_ifs
          · simp only [SuffixTrie.collectLeavesChildren, List.mem_append, ih]
            tauto
          · simp only [SuffixTrie.collectLeavesChildren, List.mem_append, ihr]
            tauto
      rw [hchs]
      tauto

private theorem find?_insertChild (c a : β) (f : SuffixTrie β → SuffixTrie β)
    (chs : List (β × SuffixTrie β)) :
    (SuffixTrie.insertChild c f chs).find? (fun p ↦ p.1 == a) =
      if c = a then
        match chs.find? (fun p ↦ p.1 == a) with
        | some (_, child) => some (a, f child)
        | none => some (a, f SuffixTrie.empty)
      else
        chs.find? (fun p ↦ p.1 == a) := by
  induction chs with
  | nil =>
    simp only [SuffixTrie.insertChild, List.find?_cons, List.find?_nil]
    by_cases hca : c = a
    · subst hca; simp
    · have hne : (c == a) = false := beq_false_of_ne hca
      simp [hca, hne]
  | cons hd rest ih =>
    rcases hd with ⟨k, child⟩
    simp only [SuffixTrie.insertChild]
    by_cases hkc : k = c
    · subst hkc
      simp only [↓reduceIte, List.find?_cons]
      by_cases hka : k = a
      · subst hka; simp
      · have hne : (k == a) = false := beq_false_of_ne hka
        simp [hka, hne]
    · simp only [hkc, ↓reduceIte, List.find?_cons]
      by_cases hka : k = a
      · subst hka
        have hne : c ≠ k := Ne.symm hkc
        simp [hne]
      · have hne : (k == a) = false := beq_false_of_ne hka
        simp only [hne]
        exact ih

private theorem mem_search_insertPath (idx : ℕ) (s p : List β) (t : SuffixTrie β) (i : ℕ) :
    i ∈ (SuffixTrie.insertPath idx s t).search p ↔ (i = idx ∧ p <+: s) ∨ i ∈ t.search p := by
  induction p generalizing s t with
  | nil =>
    simp only [SuffixTrie.search, SuffixTrie.lookup, List.nil_prefix, and_true]
    exact mem_collectLeaves_insertPath idx s t i
  | cons a ps ih =>
    cases s with
    | nil =>
      cases t with
      | node ls chs =>
        simp [SuffixTrie.insertPath, SuffixTrie.search, SuffixTrie.lookup]
    | cons c cs =>
      cases t with
      | node ls chs =>
        simp only [SuffixTrie.insertPath, SuffixTrie.search, SuffixTrie.lookup]
        rw [find?_insertChild]
        by_cases hca : c = a
        · subst hca
          simp only [↓reduceIte, List.cons_prefix_cons, true_and]
          cases hfind : chs.find? (fun p ↦ p.1 == c) with
          | none =>
            simp only [List.not_mem_nil, or_false]
            exact mem_search_insertPath_empty idx cs ps i
          | some kc =>
            rcases kc with ⟨k, child⟩
            exact ih cs child
        · simp only [hca, ↓reduceIte, List.cons_prefix_cons, Ne.symm hca, false_and, and_false,
            false_or]

private theorem mem_search_buildSuffixTrieAux (w p : List β) (k i : ℕ) :
    i ∈ (buildSuffixTrieAux w k).search p ↔ i < k ∧ p <+: w.drop i := by
  induction k with
  | zero =>
    cases p <;>
      simp [buildSuffixTrieAux, SuffixTrie.empty, SuffixTrie.search, SuffixTrie.lookup,
        SuffixTrie.collectLeaves, SuffixTrie.collectLeavesChildren]
  | succ k' ih =>
    simp only [buildSuffixTrieAux, mem_search_insertPath, ih]
    constructor
    · rintro (⟨rfl, hpref⟩ | ⟨hlt, hpref⟩)
      · exact ⟨Nat.lt_succ_self i, hpref⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hpref⟩
    · rintro ⟨hlt, hpref⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact Or.inr ⟨hlt', hpref⟩
      · subst heq
        exact Or.inl ⟨rfl, hpref⟩

/-- Exactness of Suffix Trie pattern search on any string `w`. -/
theorem mem_search_buildSuffixTrie (w p : List β) (i : ℕ) :
    i ∈ (buildSuffixTrie w).search p ↔ i < w.length ∧ p <+: w.drop i :=
  mem_search_buildSuffixTrieAux w p w.length i

/-- Exactness of Suffix Trie pattern search on a sentinel-terminated text (§III.B, Fig. 4). -/
theorem mem_suffixTrie_search_iff {α : Type*} [DecidableEq α] (p t : List α) (s : ℕ) :
    s ∈ (buildSuffixTrie (terminated t)).search (p.map some) ↔ IsMatchPos p t s := by
  rw [mem_search_buildSuffixTrie, isMatchPos_iff_terminated]

/-- Exact verification of Section IV.B.2 (L167) of `arXiv:2512.16927`: the uncompressed Suffix
Trie for `"Mississippi$"` generates exactly `66` nodes. -/
theorem mississippi_suffixTrie_nodeCount :
    (buildSuffixTrie (terminated "Mississippi".toList)).nodeCount = 66 := by
  have hw : terminated "Mississippi".toList =
      [some 'M', some 'i', some 's', some 's', some 'i', some 's', some 's',
       some 'i', some 'p', some 'p', some 'i', none] := by decide
  rw [buildSuffixTrie, hw]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, buildSuffixTrieAux,
    List.drop_succ_cons, List.drop_zero, SuffixTrie.insertPath, SuffixTrie.insertChild,
    SuffixTrie.empty, SuffixTrie.nodeCount, SuffixTrie.nodeCountChildren, Option.some.injEq,
    Char.reduceEq, reduceCtorEq, ↓reduceIte]

end SuffixTrieProperties

end Papers.arxiv_2512_16927
