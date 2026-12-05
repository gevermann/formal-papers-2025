module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Krapivensky, "glass: ordered set
   data structure for client-side order books", arXiv:2506.13991,
   https://arxiv.org/abs/2506.13991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13991.TrieCapacity
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Red-Blue Path Intersection and Cached Path Truncation on Erasure

Formalization of Sections 5.1.1 (`main.tex:739-800`) and 5.1.3 (`main.tex:885-1027`) of Viktor
Krapivensky, *"glass: ordered set data structure for client-side order books"*
(`arXiv:2506.13991`).

## Main definitions

* `Papers.arxiv_2506_13991.UniformDepthTree`: a rooted tree where every node has a parent chain
  to a unique root of depth `0` and depth at most `L` (leaves at depth `L`).
* `Papers.arxiv_2506_13991.UniformDepthTree.rootPath`,
  `Papers.arxiv_2506_13991.UniformDepthTree.tailPath`,
  `Papers.arxiv_2506_13991.UniformDepthTree.lcaDepth`: red path (root to `r`), blue path (`B`
  edges ending at a leaf `ℓ`), and depth `Z` of `lca(r, ℓ)`.
* `Papers.arxiv_2506_13991.CachedPath`: cached path `(lastKey, nodeCount)` storing `nodeCount ≤ L`
  internal nodes along `lastKey` in a trie, together with `CachedPath.Valid`, `jumpDepth`,
  `removedBlueEdges`, and `truncatedNodeCount`.

## Main results

* `Papers.arxiv_2506_13991.UniformDepthTree.redBlue_intersection_card`: proof of
  `I = max { 0, Z + B + 1 - L }` (`main.tex:965`), independent of the red path length `R`.
* `Papers.arxiv_2506_13991.CachedPath.jumpDepth_spec`: lookup/insertion jump using
  `commonPrefixLen` lands at the deepest cached ancestor of the target key (`main.tex:871-874`).
* `Papers.arxiv_2506_13991.CachedPath.truncatedNodeCount_exact`: exact preservation and
  maximality of the truncated cached path after erasing a key (`main.tex:970-978`).
* `Papers.arxiv_2506_13991.CachedPath.cachedPath_nodeCount_offByOne_counterexample`: counterexample
  showing why substituting node count `d = L` directly into `Z = min(d, λ)` over-truncates when
  only the post-leaf is removed (`B = 0`), justifying the sharp repair `Z = min(nodeCount - 1, λ)`.
-/

public section

namespace Papers.arxiv_2506_13991

section UniformDepthTree

/-- A rooted tree where all leaves lie at uniform depth `L` (`main.tex:887-962`): every node `v`
has a depth `depth v ≤ L` and a unique parent chain terminating at `root` (`depth root = 0`). -/
structure UniformDepthTree (V : Type*) (L : ℕ) where
  /-- The unique root node at depth `0`. -/
  root : V
  /-- Parent pointer (`none` iff the node is `root`). -/
  parent : V → Option V
  /-- Distance in edges from `root` to `v`. -/
  depth : V → ℕ
  /-- The root has depth `0`. -/
  depth_root : depth root = 0
  /-- A node has no parent iff it is the root. -/
  parent_eq_none_iff : ∀ v, parent v = none ↔ v = root
  /-- Stepping to a parent decreases depth by `1`. -/
  depth_parent : ∀ v u, parent v = some u → depth v = depth u + 1
  /-- All nodes have depth at most `L`. -/
  depth_le : ∀ v, depth v ≤ L

namespace UniformDepthTree

variable {V : Type*} {L : ℕ} (T : UniformDepthTree V L)

/-- The ancestor reached by taking `k` parent steps upward from `v` (staying at `root` once
reached). -/
def ancUp (T : UniformDepthTree V L) : ℕ → V → V
  | 0, v => v
  | k + 1, v =>
    match T.parent v with
    | none => T.root
    | some u => T.ancUp k u

/-- Depth of `T.ancUp k v` is `T.depth v - k`. -/
theorem depth_ancUp (k : ℕ) (v : V) : T.depth (T.ancUp k v) = T.depth v - k := by
  induction k generalizing v with
  | zero => simp [ancUp]
  | succ k ih =>
    simp only [ancUp]
    cases hp : T.parent v with
    | none =>
      have hvr : v = T.root := (T.parent_eq_none_iff v).mp hp
      subst hvr
      simp [T.depth_root]
    | some u =>
      have hdu := T.depth_parent v u hp
      rw [ih u]
      omega

/-- Ancestor composition: `ancUp a (ancUp b v) = ancUp (a + b) v`. -/
theorem ancUp_add (a b : ℕ) (v : V) : T.ancUp a (T.ancUp b v) = T.ancUp (a + b) v := by
  induction b generalizing v with
  | zero => simp [ancUp]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [ancUp]
    cases hp : T.parent v with
    | none =>
      have hroot : ∀ m, T.ancUp m T.root = T.root := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp only [ancUp]
          rw [(T.parent_eq_none_iff T.root).mpr rfl]
      exact hroot a
    | some u =>
      exact ih u

/-- The unique ancestor of `v` at depth `d` (for `d ≤ T.depth v`). -/
def ancAtDepth (v : V) (d : ℕ) : V :=
  T.ancUp (T.depth v - d) v

/-- `T.ancAtDepth v d` has exact depth `d` whenever `d ≤ T.depth v`. -/
theorem depth_ancAtDepth {v : V} {d : ℕ} (hd : d ≤ T.depth v) :
    T.depth (T.ancAtDepth v d) = d := by
  unfold ancAtDepth
  rw [T.depth_ancUp]
  omega

/-- Taking an ancestor of an ancestor stays on the same root-to-node chain. -/
theorem ancAtDepth_ancAtDepth {v : V} {d₁ d₂ : ℕ} (h12 : d₁ ≤ d₂) (h2 : d₂ ≤ T.depth v) :
    T.ancAtDepth (T.ancAtDepth v d₂) d₁ = T.ancAtDepth v d₁ := by
  calc
    T.ancAtDepth (T.ancAtDepth v d₂) d₁
        = T.ancUp (T.depth (T.ancAtDepth v d₂) - d₁) (T.ancAtDepth v d₂) := rfl
    _ = T.ancUp (d₂ - d₁) (T.ancUp (T.depth v - d₂) v) := by
          rw [T.depth_ancAtDepth h2]
          rfl
    _ = T.ancUp ((d₂ - d₁) + (T.depth v - d₂)) v := T.ancUp_add _ _ v
    _ = T.ancAtDepth v d₁ := by
          unfold ancAtDepth
          congr 1
          omega

/-- The red path: set of all nodes on the path from `root` to `r` (depths `0, ..., depth r`). -/
def rootPath [DecidableEq V] (r : V) : Finset V :=
  (Finset.range (T.depth r + 1)).image (T.ancAtDepth r)

/-- The blue path of `B` edges ending at node `ℓ` (depths `depth ℓ - B, ..., depth ℓ`). -/
def tailPath [DecidableEq V] (ℓ : V) (B : ℕ) : Finset V :=
  (Finset.Icc (T.depth ℓ - B) (T.depth ℓ)).image (T.ancAtDepth ℓ)

/-- Depth `Z` of the lowest common ancestor of `r` and `ℓ` (`main.tex:960-961`). -/
def lcaDepth [DecidableEq V] (r ℓ : V) : ℕ :=
  let common := (Finset.range (min (T.depth r) (T.depth ℓ) + 1)).filter
    (fun d ↦ T.ancAtDepth r d = T.ancAtDepth ℓ d)
  have h0 : 0 ∈ common := by
    simp only [common, Finset.mem_filter, Finset.mem_range, Nat.succ_pos, true_and]
    have hr : T.depth (T.ancAtDepth r 0) = 0 := T.depth_ancAtDepth (Nat.zero_le _)
    have hℓ : T.depth (T.ancAtDepth ℓ 0) = 0 := T.depth_ancAtDepth (Nat.zero_le _)
    have hroot_of_d0 : ∀ x, T.depth x = 0 → x = T.root := by
      intro x hx
      by_contra hne
      have hps : (T.parent x).isSome := by
        cases hp : T.parent x with
        | none => exact False.elim (hne ((T.parent_eq_none_iff x).mp hp))
        | some _ => rfl
      rcases Option.isSome_iff_exists.mp hps with ⟨u, hu⟩
      have := T.depth_parent x u hu
      omega
    exact (hroot_of_d0 _ hr).trans (hroot_of_d0 _ hℓ).symm
  common.max' ⟨0, h0⟩

/-- `T.ancAtDepth r d = T.ancAtDepth ℓ d` holds for `d ≤ min (depth r) (depth ℓ)` iff
`d ≤ T.lcaDepth r ℓ`. -/
theorem ancAtDepth_eq_iff_le_lcaDepth [DecidableEq V] (r ℓ : V) {d : ℕ}
    (hd : d ≤ min (T.depth r) (T.depth ℓ)) :
    T.ancAtDepth r d = T.ancAtDepth ℓ d ↔ d ≤ T.lcaDepth r ℓ := by
  unfold lcaDepth
  set common := (Finset.range (min (T.depth r) (T.depth ℓ) + 1)).filter
    (fun k ↦ T.ancAtDepth r k = T.ancAtDepth ℓ k)
  have h0 : 0 ∈ common := by
    simp only [common, Finset.mem_filter, Finset.mem_range, Nat.succ_pos, true_and]
    have hr : T.depth (T.ancAtDepth r 0) = 0 := T.depth_ancAtDepth (Nat.zero_le _)
    have hℓ : T.depth (T.ancAtDepth ℓ 0) = 0 := T.depth_ancAtDepth (Nat.zero_le _)
    have hroot_of_d0 : ∀ x, T.depth x = 0 → x = T.root := by
      intro x hx
      by_contra hne
      cases hp : T.parent x with
      | none => exact hne ((T.parent_eq_none_iff x).mp hp)
      | some u =>
        have := T.depth_parent x u hp
        omega
    exact (hroot_of_d0 _ hr).trans (hroot_of_d0 _ hℓ).symm
  have hmax_mem : common.max' ⟨0, h0⟩ ∈ common := Finset.max'_mem common ⟨0, h0⟩
  rcases Finset.mem_filter.mp hmax_mem with ⟨hmax_rng, hmax_eq⟩
  have hmax_le : common.max' ⟨0, h0⟩ ≤ min (T.depth r) (T.depth ℓ) := by
    have := Finset.mem_range.mp hmax_rng
    omega
  constructor
  · intro heq
    have hmem : d ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
    exact Finset.le_max' common d hmem
  · intro hle
    have hr1 : d ≤ T.depth r := le_trans hd (min_le_left _ _)
    have hℓ1 : d ≤ T.depth ℓ := le_trans hd (min_le_right _ _)
    have hmr : common.max' ⟨0, h0⟩ ≤ T.depth r := le_trans hmax_le (min_le_left _ _)
    have hmℓ : common.max' ⟨0, h0⟩ ≤ T.depth ℓ := le_trans hmax_le (min_le_right _ _)
    rw [← T.ancAtDepth_ancAtDepth hle hmr, hmax_eq, T.ancAtDepth_ancAtDepth hle hmℓ]

/-- `T.lcaDepth r ℓ ≤ min (T.depth r) (T.depth ℓ)`. -/
theorem lcaDepth_le_min [DecidableEq V] (r ℓ : V) :
    T.lcaDepth r ℓ ≤ min (T.depth r) (T.depth ℓ) := by
  unfold lcaDepth
  set common := (Finset.range (min (T.depth r) (T.depth ℓ) + 1)).filter
    (fun k ↦ T.ancAtDepth r k = T.ancAtDepth ℓ k)
  have h0 : 0 ∈ common := by
    simp only [common, Finset.mem_filter, Finset.mem_range, Nat.succ_pos, true_and]
    have hr : T.depth (T.ancAtDepth r 0) = 0 := T.depth_ancAtDepth (Nat.zero_le _)
    have hℓ : T.depth (T.ancAtDepth ℓ 0) = 0 := T.depth_ancAtDepth (Nat.zero_le _)
    have hroot_of_d0 : ∀ x, T.depth x = 0 → x = T.root := by
      intro x hx
      by_contra hne
      cases hp : T.parent x with
      | none => exact hne ((T.parent_eq_none_iff x).mp hp)
      | some u =>
        have := T.depth_parent x u hp
        omega
    exact (hroot_of_d0 _ hr).trans (hroot_of_d0 _ hℓ).symm
  have hmax_mem : common.max' ⟨0, h0⟩ ∈ common := Finset.max'_mem common ⟨0, h0⟩
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmax_mem).1
  exact Nat.lt_succ_iff.mp hlt

/-- Main Red-Blue Path Intersection Theorem (`main.tex:887-968`): in any rooted tree whose leaves
all lie at depth `L`, for any red path from `root` to `r` (of arbitrary edge length `R = depth r`)
and any blue path of `B ≤ L` edges ending at a leaf `ℓ` (`depth ℓ = L`), the number of vertices
in their intersection is `I = max { 0, Z + B + 1 - L }`, where `Z = lcaDepth r ℓ`. -/
theorem redBlue_intersection_card [DecidableEq V] (r ℓ : V) (hℓ : T.depth ℓ = L) {B : ℕ}
    (hB : B ≤ L) :
    (((T.rootPath r) ∩ (T.tailPath ℓ B)).card : ℤ) =
      max 0 ((T.lcaDepth r ℓ : ℤ) + (B : ℤ) + 1 - (L : ℤ)) := by
  set Z := T.lcaDepth r ℓ
  have hZ_le : Z ≤ min (T.depth r) (T.depth ℓ) := T.lcaDepth_le_min r ℓ
  have hZ_r : Z ≤ T.depth r := le_trans hZ_le (min_le_left _ _)
  have hZ_L : Z ≤ L := by
    have := le_trans hZ_le (min_le_right _ _)
    omega
  have hinter : (T.rootPath r) ∩ (T.tailPath ℓ B) =
      (Finset.Icc (L - B) Z).image (T.ancAtDepth ℓ) := by
    ext v
    simp only [Finset.mem_inter, rootPath, tailPath, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc, hℓ]
    constructor
    · rintro ⟨⟨dr, hdr, rfl⟩, ⟨dℓ, ⟨hdℓ1, hdℓ2⟩, heq⟩⟩
      have hd_eq : dℓ = dr := by
        have h1 := T.depth_ancAtDepth (v := ℓ) (d := dℓ) (by omega)
        have h2 := T.depth_ancAtDepth (v := r) (d := dr) (by omega)
        rw [heq] at h1
        omega
      subst hd_eq
      have hd_min : dℓ ≤ min (T.depth r) (T.depth ℓ) := le_min (by omega) (by omega)
      have hleZ : dℓ ≤ Z := (T.ancAtDepth_eq_iff_le_lcaDepth r ℓ hd_min).mp heq.symm
      exact ⟨dℓ, ⟨hdℓ1, hleZ⟩, heq⟩
    · rintro ⟨d, ⟨hd1, hd2⟩, rfl⟩
      have hd_min : d ≤ min (T.depth r) (T.depth ℓ) := le_min (by omega) (by omega)
      have heq : T.ancAtDepth r d = T.ancAtDepth ℓ d :=
        (T.ancAtDepth_eq_iff_le_lcaDepth r ℓ hd_min).mpr hd2
      exact ⟨⟨d, by omega, heq⟩, ⟨d, ⟨hd1, by omega⟩, rfl⟩⟩
  rw [hinter]
  have hinj : Set.InjOn (T.ancAtDepth ℓ) (Finset.Icc (L - B) Z) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have h1 := T.depth_ancAtDepth (v := ℓ) (d := a) (by omega)
    have h2 := T.depth_ancAtDepth (v := ℓ) (d := b) (by omega)
    rw [heq] at h1
    omega
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  by_cases hcmp : L - B ≤ Z
  · have hnat : Z + 1 - (L - B) = Z + B + 1 - L := by omega
    rw [hnat]
    have hpos : (0 : ℤ) ≤ (Z : ℤ) + (B : ℤ) + 1 - (L : ℤ) := by omega
    rw [max_eq_right hpos]
    omega
  · have hzero : Z + 1 - (L - B) = 0 := by omega
    rw [hzero]
    have hneg : (Z : ℤ) + (B : ℤ) + 1 - (L : ℤ) ≤ 0 := by omega
    rw [max_eq_left hneg]
    rfl

end UniformDepthTree

end UniformDepthTree

section TrieCachedPath

/-- A node `(d, p)` at depth `d < trieHeight K C` is present in the trie for key set `keys` iff
some `k ∈ keys` has prefix `p` at depth `d`. -/
def hasTrieNode (K C : ℕ) (keys : Finset ℕ) (d p : ℕ) : Prop :=
  ∃ k ∈ keys, keyPrefix K C k d = p

/-- Two keys `k₁, k₂ < 2 ^ K` share the same depth-`d` prefix (`d ≤ L`) iff
`d ≤ commonPrefixLen K C k₁ k₂`. -/
theorem keyPrefix_eq_iff_le_commonPrefixLen {K C k₁ k₂ d : ℕ} (hC : 0 < C)
    (hk₁ : k₁ < 2 ^ K) (hk₂ : k₂ < 2 ^ K) (hd : d ≤ trieHeight K C) :
    keyPrefix K C k₁ d = keyPrefix K C k₂ d ↔ d ≤ commonPrefixLen K C k₁ k₂ := by
  have hiff : keyPrefix K C k₁ d = keyPrefix K C k₂ d ↔
      ∀ j < d, keyChunk K C k₁ j = keyChunk K C k₂ j := by
    induction d with
    | zero =>
      simp [keyPrefix_zero hC hk₁, keyPrefix_zero hC hk₂]
    | succ d' ih =>
      have hd' : d' < trieHeight K C := by omega
      constructor
      · intro heq j hj
        have hpar : keyPrefix K C k₁ d' = keyPrefix K C k₂ d' := by
          rw [← keyPrefix_succ_div hd', ← keyPrefix_succ_div hd', heq]
        by_cases hjd : j = d'
        · subst hjd
          have hs1 := keyPrefix_succ hd' (k := k₁)
          have hs2 := keyPrefix_succ hd' (k := k₂)
          rw [hs1, hs2, hpar] at heq
          omega
        · exact (ih (le_of_lt hd')).mp hpar j (by omega)
      · intro hall
        have hpar : keyPrefix K C k₁ d' = keyPrefix K C k₂ d' :=
          (ih (le_of_lt hd')).mpr (fun j hj ↦ hall j (by omega))
        rw [keyPrefix_succ hd', keyPrefix_succ hd', hpar, hall d' (Nat.lt_succ_self d')]
  rw [hiff]
  have hlam_le : commonPrefixLen K C k₁ k₂ ≤ trieHeight K C := commonPrefixLen_le K C k₁ k₂
  have hspec := (commonPrefixLen_eq_iff hlam_le).mp rfl
  constructor
  · intro hall
    by_contra hgt
    have hlt : commonPrefixLen K C k₁ k₂ < d := by omega
    exact hspec.2 (lt_of_lt_of_le hlt hd) (hall _ hlt)
  · intro hle j hj
    exact hspec.1 j (lt_of_lt_of_le hj hle)

/-- Cached path state (`main.tex:747-752`): the last accessed key `lastKey` and the number
`nodeCount ≤ trieHeight K C` of valid cached internal nodes `[0, ..., nodeCount - 1]` along
`lastKey`. -/
structure CachedPath (K C : ℕ) where
  /-- Last inserted/accessed key (`main.tex:749`). -/
  lastKey : ℕ
  /-- Number of currently valid internal nodes cached along `lastKey` (`0 ≤ nodeCount ≤ L`). -/
  nodeCount : ℕ
  /-- The cached path stores at most `L = trieHeight K C` internal nodes. -/
  nodeCount_le : nodeCount ≤ trieHeight K C
  /-- The cached key is a valid `K`-bit key. -/
  lastKey_lt : lastKey < 2 ^ K

namespace CachedPath

variable {K C : ℕ}

/-- Validity invariant of a `CachedPath`: every cached node `(d, keyPrefix K C lastKey d)` for
`d < nodeCount` exists in the trie for `keys`. -/
def Valid (cp : CachedPath K C) (keys : Finset ℕ) : Prop :=
  ∀ d < cp.nodeCount, hasTrieNode K C keys d (keyPrefix K C cp.lastKey d)

/-- Lookup/insertion jump depth (`main.tex:871-874`): given a non-empty cached path
(`nodeCount ≥ 1`), jump to depth `min (nodeCount - 1) (commonPrefixLen K C lastKey newKey)`. -/
def jumpDepth (cp : CachedPath K C) (newKey : ℕ) : ℕ :=
  min (cp.nodeCount - 1) (commonPrefixLen K C cp.lastKey newKey)

/-- Correctness of the cached-path lookup/insertion jump (`main.tex:871-874`):
jumping to `cp.jumpDepth newKey` lands at a node present in `keys` that is an ancestor of `newKey`,
and it is the deepest such cached node. -/
theorem jumpDepth_spec {cp : CachedPath K C} {keys : Finset ℕ} (hC : 0 < C)
    (hvalid : cp.Valid keys) (hne : 0 < cp.nodeCount) {newKey : ℕ} (hnew : newKey < 2 ^ K) :
    let j := cp.jumpDepth newKey
    j < cp.nodeCount ∧
    keyPrefix K C cp.lastKey j = keyPrefix K C newKey j ∧
    hasTrieNode K C keys j (keyPrefix K C newKey j) ∧
    ∀ d, j < d → d < cp.nodeCount → keyPrefix K C cp.lastKey d ≠ keyPrefix K C newKey d := by
  set j := cp.jumpDepth newKey
  have hj_lt : j < cp.nodeCount := by
    have : j ≤ cp.nodeCount - 1 := min_le_left _ _
    omega
  have hj_L : j ≤ trieHeight K C := le_trans (le_of_lt hj_lt) cp.nodeCount_le
  have hj_lam : j ≤ commonPrefixLen K C cp.lastKey newKey := min_le_right _ _
  have hpref_eq : keyPrefix K C cp.lastKey j = keyPrefix K C newKey j :=
    (keyPrefix_eq_iff_le_commonPrefixLen hC cp.lastKey_lt hnew hj_L).mpr hj_lam
  have hnode : hasTrieNode K C keys j (keyPrefix K C newKey j) := by
    rw [← hpref_eq]
    exact hvalid j hj_lt
  refine ⟨hj_lt, hpref_eq, hnode, fun d hjd hd_lt ↦ ?_⟩
  have hgt_lam : commonPrefixLen K C cp.lastKey newKey < d := by
    have : min (cp.nodeCount - 1) (commonPrefixLen K C cp.lastKey newKey) < d := hjd
    omega
  intro heq
  have hle := (keyPrefix_eq_iff_le_commonPrefixLen hC cp.lastKey_lt hnew
    (le_trans (le_of_lt hd_lt) cp.nodeCount_le)).mp heq
  omega

/-- Number of edges `B ≤ L` in the "blue path" of nodes removed when erasing key `k` from `keys`:
if `keys.erase k = ∅`, all `L` edges (including the root) are removed (`B = L`); otherwise
`B = L - 1 - max_{k' ∈ keys.erase k} commonPrefixLen K C k k'`, so a node at depth `d < L` along
`k` is removed iff `L - B ≤ d` (`main.tex:970-978`). -/
def removedBlueEdges (K C : ℕ) (keys : Finset ℕ) (k : ℕ) : ℕ :=
  if hrem : (keys.erase k).Nonempty then
    let maxPref := ((keys.erase k).image (commonPrefixLen K C k)).max' (hrem.image _)
    trieHeight K C - 1 - maxPref
  else
    trieHeight K C

/-- Exact characterization of which internal nodes along `k` are removed when erasing `k` from
`keys`: a node `(d, keyPrefix K C k d)` (`d < L`) is absent from `keys.erase k` iff
`L - removedBlueEdges K C keys k ≤ d`. -/
theorem not_hasTrieNode_erase_iff {K C : ℕ} (hC : 0 < C) {keys : Finset ℕ}
    (hkeys : ∀ x ∈ keys, x < 2 ^ K) {k : ℕ} (hk : k ∈ keys) {d : ℕ} (hd : d < trieHeight K C) :
    ¬ hasTrieNode K C (keys.erase k) d (keyPrefix K C k d) ↔
      trieHeight K C - removedBlueEdges K C keys k ≤ d := by
  unfold removedBlueEdges hasTrieNode
  have hk_lt : k < 2 ^ K := hkeys k hk
  split_ifs with hrem
  · set maxPref := ((keys.erase k).image (commonPrefixLen K C k)).max' (hrem.image _)
    have hmax_mem : maxPref ∈ (keys.erase k).image (commonPrefixLen K C k) :=
      Finset.max'_mem _ (hrem.image _)
    rcases Finset.mem_image.mp hmax_mem with ⟨k₀, hk₀_rem, hk₀_eq⟩
    have hk₀_ne : k₀ ≠ k := (Finset.mem_erase.mp hk₀_rem).1
    have hk₀_lt : k₀ < 2 ^ K := hkeys k₀ (Finset.mem_erase.mp hk₀_rem).2
    have hmax_lt_L : maxPref < trieHeight K C := by
      by_contra hge
      have hlam_le : commonPrefixLen K C k k₀ ≤ trieHeight K C := commonPrefixLen_le K C k k₀
      have hEq : commonPrefixLen K C k k₀ = trieHeight K C := by omega
      have hpk := (keyPrefix_eq_iff_le_commonPrefixLen hC hk_lt hk₀_lt (le_refl _)).mpr
        (le_of_eq hEq.symm)
      rw [keyPrefix_height, keyPrefix_height] at hpk
      exact hk₀_ne hpk.symm
    have hsub : trieHeight K C - (trieHeight K C - 1 - maxPref) = maxPref + 1 := by omega
    rw [hsub]
    constructor
    · intro hnot
      by_contra hle
      have hd_le : d ≤ commonPrefixLen K C k k₀ := by omega
      have hpref := (keyPrefix_eq_iff_le_commonPrefixLen hC hk_lt hk₀_lt (le_of_lt hd)).mpr hd_le
      exact hnot ⟨k₀, hk₀_rem, hpref.symm⟩
    · intro hd_gt ⟨x, hx_rem, hx_pref⟩
      have hx_lt : x < 2 ^ K := hkeys x (Finset.mem_erase.mp hx_rem).2
      have hd_le : d ≤ commonPrefixLen K C k x :=
        (keyPrefix_eq_iff_le_commonPrefixLen hC hk_lt hx_lt (le_of_lt hd)).mp hx_pref.symm
      have hle_max : commonPrefixLen K C k x ≤ maxPref :=
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x, hx_rem, rfl⟩)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hrem
    simp [hrem]

/-- Truncated cached path node count after erasing `k` (`main.tex:971-978`):
with `R = nodeCount - 1` edges, `Z = min R λ(lastKey, k)`, and `I = max { 0, Z + B + 1 - L }`,
the new node count is `nodeCount - I` (and `0` if already `0`). -/
def truncatedNodeCount (cp : CachedPath K C) (B k : ℕ) : ℕ :=
  if cp.nodeCount = 0 then 0
  else
    let Z := min (cp.nodeCount - 1) (commonPrefixLen K C cp.lastKey k)
    let I := (max (0 : ℤ) ((Z : ℤ) + (B : ℤ) + 1 - (trieHeight K C : ℤ))).toNat
    cp.nodeCount - I

/-- Main Cached-Path Truncation Theorem (`main.tex:970-978`):
after erasing `k ∈ keys` with blue-path edge length `B = removedBlueEdges K C keys k`,
`n' = cp.truncatedNodeCount B k` is the **exact** surviving length of the cached path:
1. Every cached node at depth `d < n'` still exists in `keys.erase k`;
2. Every cached node at depth `n' ≤ d < cp.nodeCount` was removed from `keys.erase k`. -/
theorem truncatedNodeCount_exact {cp : CachedPath K C} {keys : Finset ℕ}
    (hC : 0 < C) (hkeys : ∀ x ∈ keys, x < 2 ^ K)
    (hvalid : cp.Valid keys) {k : ℕ} (hk : k ∈ keys) :
    let B := removedBlueEdges K C keys k
    let n' := cp.truncatedNodeCount B k
    n' ≤ cp.nodeCount ∧
    (∀ d < n', hasTrieNode K C (keys.erase k) d (keyPrefix K C cp.lastKey d)) ∧
    (∀ d, n' ≤ d → d < cp.nodeCount →
      ¬ hasTrieNode K C (keys.erase k) d (keyPrefix K C cp.lastKey d)) := by
  set B := removedBlueEdges K C keys k
  set n' := cp.truncatedNodeCount B k
  have hk_lt : k < 2 ^ K := hkeys k hk
  have hB_le : B ≤ trieHeight K C := by
    unfold B removedBlueEdges
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
    · exact le_refl _
  by_cases hn0 : cp.nodeCount = 0
  · have hn'0 : n' = 0 := by simp [n', truncatedNodeCount, hn0]
    refine ⟨by omega, fun d hd ↦ by omega, fun d _ hd ↦ by omega⟩
  · set lam := commonPrefixLen K C cp.lastKey k
    set Z := min (cp.nodeCount - 1) lam
    set I := (max (0 : ℤ) ((Z : ℤ) + (B : ℤ) + 1 - (trieHeight K C : ℤ))).toNat
    have hn'_eq : n' = cp.nodeCount - I := by
      simp [n', truncatedNodeCount, hn0, Z, I, lam]
    -- Crucial trie-branching lemma: if `lam < cp.nodeCount - 1`, then the depth-`lam` node
    -- has another child along `lastKey` (depth `lam + 1 < cp.nodeCount`), so erasure stops
    -- strictly below depth `lam`, forcing `I = 0`!
    have hbranch : lam < cp.nodeCount - 1 → trieHeight K C - B > lam := by
      intro hlam_lt
      have hd_lt : lam + 1 < cp.nodeCount := by omega
      rcases hvalid (lam + 1) hd_lt with ⟨x, hx_in, hx_pref⟩
      have hx_ne : x ≠ k := by
        intro hxk
        subst hxk
        have hle := (keyPrefix_eq_iff_le_commonPrefixLen hC cp.lastKey_lt hk_lt
          (le_trans (le_of_lt hd_lt) cp.nodeCount_le)).mp hx_pref.symm
        omega
      have hx_rem : x ∈ keys.erase k := Finset.mem_erase.mpr ⟨hx_ne, hx_in⟩
      have hlam_L : lam < trieHeight K C := by
        have := cp.nodeCount_le
        omega
      have hpref_lam : keyPrefix K C x lam = keyPrefix K C k lam := by
        have h1 : keyPrefix K C x lam = keyPrefix K C cp.lastKey lam := by
          rw [← keyPrefix_succ_div hlam_L, ← keyPrefix_succ_div hlam_L, hx_pref]
        have h2 : keyPrefix K C cp.lastKey lam = keyPrefix K C k lam :=
          (keyPrefix_eq_iff_le_commonPrefixLen hC cp.lastKey_lt hk_lt (le_of_lt hlam_L)).mpr
            (le_refl lam)
        exact h1.trans h2
      have hhas : hasTrieNode K C (keys.erase k) lam (keyPrefix K C k lam) :=
        ⟨x, hx_rem, hpref_lam⟩
      have hnot := mt (not_hasTrieNode_erase_iff hC hkeys hk hlam_L).mpr
      have hlt_cut : ¬ (trieHeight K C - B ≤ lam) := fun hle ↦ hnot (by push Not; exact hhas) hle
      omega
    have hn'_le : n' ≤ cp.nodeCount := by
      rw [hn'_eq]
      exact Nat.sub_le _ _
    refine ⟨hn'_le, ?_, ?_⟩
    · intro d hd_lt
      have hd_cp : d < cp.nodeCount := lt_of_lt_of_le hd_lt hn'_le
      have hd_L : d < trieHeight K C := lt_of_lt_of_le hd_cp cp.nodeCount_le
      by_cases hd_lam : d ≤ lam
      · have hpref_eq : keyPrefix K C cp.lastKey d = keyPrefix K C k d :=
          (keyPrefix_eq_iff_le_commonPrefixLen hC cp.lastKey_lt hk_lt (le_of_lt hd_L)).mpr hd_lam
        rw [hpref_eq]
        by_contra hnot
        have hcut : trieHeight K C - B ≤ d :=
          (not_hasTrieNode_erase_iff hC hkeys hk hd_L).mp hnot
        have hZ_eq : Z = cp.nodeCount - 1 := by
          by_contra hne
          have hlam_lt : lam < cp.nodeCount - 1 := by omega
          have hgt := hbranch hlam_lt
          omega
        have hI_val : I = Z + B + 1 - trieHeight K C := by
          unfold I
          have hnonneg : (0 : ℤ) ≤ (Z : ℤ) + (B : ℤ) + 1 - (trieHeight K C : ℤ) := by omega
          rw [max_eq_right hnonneg]
          omega
        omega
      · rcases hvalid d hd_cp with ⟨x, hx_in, hx_pref⟩
        have hx_ne : x ≠ k := by
          intro hxk
          subst hxk
          have hle := (keyPrefix_eq_iff_le_commonPrefixLen hC cp.lastKey_lt hk_lt
            (le_of_lt hd_L)).mp hx_pref.symm
          omega
        exact ⟨x, Finset.mem_erase.mpr ⟨hx_ne, hx_in⟩, hx_pref⟩
    · intro d hd_ge hd_cp
      have hd_L : d < trieHeight K C := lt_of_lt_of_le hd_cp cp.nodeCount_le
      have hI_pos : 0 < I := by omega
      have hpos : (0 : ℤ) < (Z : ℤ) + (B : ℤ) + 1 - (trieHeight K C : ℤ) := by
        by_contra hle
        push Not at hle
        have hI0 : I = 0 := by
          unfold I
          rw [max_eq_left hle]
          rfl
        omega
      have hI_val : I = Z + B + 1 - trieHeight K C := by
        unfold I
        rw [max_eq_right (le_of_lt hpos)]
        omega
      have hZ_eq : Z = cp.nodeCount - 1 := by
        by_contra hne
        have hlam_lt : lam < cp.nodeCount - 1 := by omega
        have hgt := hbranch hlam_lt
        omega
      have hd_lam : d ≤ lam := by omega
      have hpref_eq : keyPrefix K C cp.lastKey d = keyPrefix K C k d :=
        (keyPrefix_eq_iff_le_commonPrefixLen hC cp.lastKey_lt hk_lt (le_of_lt hd_L)).mpr hd_lam
      rw [hpref_eq]
      exact (not_hasTrieNode_erase_iff hC hkeys hk hd_L).mpr (by omega)

/-- Counterexample (`main.tex:751, 756, 971-977`): plugging node count `d = L = 4` directly into
`Z = min(d, λ)` and `I = max(0, Z + B + 1 - L)` when erasing key `0b0110` (`6`) from `{6, 7}`
(where `B = 0`, because pre-leaf `011` still retains sibling leaf `0b0111` (`7`)) gives `I = 1`,
falsely truncating the surviving pre-leaf, whereas `truncatedNodeCount` using `R = nodeCount - 1`
keeps all `4` cached nodes intact. -/
theorem cachedPath_nodeCount_offByOne_counterexample :
    let K := 4
    let C := 1
    let keys : Finset ℕ := {6, 7}
    let cp : CachedPath K C := ⟨6, 4, by decide, by decide⟩
    let B := removedBlueEdges K C keys 6
    let lam := commonPrefixLen K C 6 6
    let literalZ := min cp.nodeCount lam
    let literalI := (max (0 : ℤ) ((literalZ : ℤ) + (B : ℤ) + 1 - (trieHeight K C : ℤ))).toNat
    B = 0 ∧
    literalI = 1 ∧
    cp.truncatedNodeCount B 6 = 4 ∧
    hasTrieNode K C (keys.erase 6) 3 (keyPrefix K C 6 3) := by
  have hB : removedBlueEdges 4 1 ({6, 7} : Finset ℕ) 6 = 0 := by
    unfold removedBlueEdges
    have hrem : (({6, 7} : Finset ℕ).erase 6) = {7} := by decide
    simp only [hrem, Finset.singleton_nonempty, ↓reduceDIte, Finset.image_singleton,
      Finset.max'_singleton]
    have hlam67 : commonPrefixLen 4 1 6 7 = 3 := by decide
    have hL4 : trieHeight 4 1 = 4 := by decide
    omega
  have hlam : commonPrefixLen 4 1 6 6 = 4 := by decide
  have hL : trieHeight 4 1 = 4 := by decide
  have htrunc : (⟨6, 4, by decide, by decide⟩ : CachedPath 4 1).truncatedNodeCount 0 6 = 4 := by
    simp [truncatedNodeCount, hlam, hL]
  refine ⟨hB, ?_, ?_, ?_⟩
  · simp [hB, hlam, hL]
  · simpa [hB] using htrunc
  · refine ⟨7, by decide, ?_⟩
    decide

end CachedPath

end TrieCachedPath

end Papers.arxiv_2506_13991
