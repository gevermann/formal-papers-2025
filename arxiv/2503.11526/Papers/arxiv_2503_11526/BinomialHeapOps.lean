module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.BinomialHeapMerge
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Binomial Heap Forest with Lazy Tags: `findMin`, `keyValue`, `addAll`, `meld`, and `insert`

This module implements and proves exact correctness and `TimeM ℕ` complexity bounds for five of
the six Table 1 (`table:operation`, `main.tex:342-359`) binomial-heap operations with Appendix A
(`app:lazy_tag`, `main.tex:682-705`) lazy tags:

* `findMin`: `O(1)` (`time = 1`) via cached `minRoot`.
* `keyValue`: `O(log n)` (`time ≤ Nat.log 2 n + 2`) via parent-pointer tree climbing.
* `addAll`: `O(log n)` (`time ≤ Nat.log 2 n + 2`) via root-only lazy tag shifting.
* `meld`: `O(log n)` (`time ≤ 5 * (Nat.log 2 n + 1) + 3`) via `mergeRoots` + `recomputeMinRoot`.
* `insert`: `O(log n)` (`time ≤ 3 * (Nat.log 2 n + 1) + 3`) via order-`0` allocation and carry.

`deleteVertex` (Appendix A bubble-up with swapped-down key adjustment and child tag pushdown)
and the `MaxHeapForest` wrapper live in `BinomialHeapDelete.lean`.

## Main results

* `Papers.arxiv_2503_11526.BinomialHeap.findMin_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.keyValue_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.addAll_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.meld_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.insert_spec`
-/

public section

namespace Papers.arxiv_2503_11526.BinomialHeap

open Cslib.Algorithms.Lean

universe u

variable {n : ℕ} {K : Type u} [AddCommGroup K] [LinearOrder K]

private theorem perm_flatMap {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction hp with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact List.Perm.append_left (f x) ih
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem disjoint_of_nodup_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (h : (l.flatMap f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    List.Disjoint (f a) (f b) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact fun s hsa hsb ↦ h.2.2 s hsa s (List.mem_flatMap.mpr ⟨b, hb', hsb⟩) rfl
    · exact fun s hsa hsb ↦ h.2.2 s hsb s (List.mem_flatMap.mpr ⟨a, ha', hsa⟩) rfl
    · exact ih h.2.1 ha' hb'

/-! ### `findMin` (`O(1)`) -/

/-- **Table 1 `find-min(H)`** (`O(1)`): reads the cached minimum root slot in `1` step. -/
def findMin (f : HeapForest n K) (h : Fin n) : TimeM ℕ (Option (Fin n)) :=
  ⟨(f.heaps h).minRoot.map fun r ↦ (f.nodes r).vertex, 1⟩

/-- Exact correctness and `O(1)` time bound for `findMin`. -/
theorem findMin_spec {f : HeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : IsValidForest f m) (h : Fin n) :
    (findMin f h).time = 1 ∧
      ((findMin f h).ret = none ↔ ∀ u, m h u = none) ∧
      (∀ u, (findMin f h).ret = some u →
        ∃ k, m h u = some k ∧ ∀ v k', m h v = some k' → k ≤ k') := by
  obtain ⟨trees, hvf, hm⟩ := isValidForest_iff.mp hv
  have hvh := hvf.validHeap h
  have hspec := hvh.minRoot_spec
  refine ⟨rfl, ?_, ?_⟩
  · cases hmr : (f.heaps h).minRoot with
    | none =>
      rw [hmr] at hspec
      simp only [findMin, hmr, Option.map_none, true_iff]
      intro u
      rw [← hm h u, hvf.heapMap_eq_none_iff]
      intro t ht
      rw [hspec] at ht
      cases ht
    | some mr =>
      rw [hmr] at hspec
      obtain ⟨t, ht, _, _⟩ := hspec
      simp only [findMin, hmr, Option.map_some, reduceCtorEq, false_iff, not_forall]
      refine ⟨t.vertex, ?_⟩
      rw [← hm h t.vertex]
      have hsome := hvf.heapMap_eq_some_iff.mpr ⟨t, ht, t.root_mem_entries 0⟩
      simp [hsome]
  · intro u hu
    cases hmr : (f.heaps h).minRoot with
    | none =>
      simp [findMin, hmr] at hu
    | some mr =>
      rw [hmr] at hspec
      obtain ⟨t, ht, hslot, hmin⟩ := hspec
      simp only [findMin, hmr, Option.map_some, Option.some.injEq] at hu
      have hrep := (hvh.trees_valid t ht).2.1
      have hnode := hrep.root_eq
      rw [hslot] at hnode
      have hvu : t.vertex = u := by rw [← hu, hnode]
      subst hvu
      refine ⟨t.rootEffKey 0, ?_, ?_⟩
      · rw [← hm h t.vertex]
        exact hvf.heapMap_eq_some_iff.mpr ⟨t, ht, t.root_mem_entries 0⟩
      · intro v k' hmv
        obtain ⟨t', ht', hmem'⟩ := hvf.heapMap_eq_some_iff.mp ((hm h v).trans hmv)
        have hmh' := (hvh.trees_valid t' ht').2.2
        exact le_trans (hmin t' ht') (hmh'.root_le_of_mem_entries hmem')

/-! ### `climbKey` and `keyValue` (`O(log n)`) -/

/-- Climb parent pointers from slot `s` up to its binomial-tree root, summing lazy tags along the
path, with explicit fuel (`Nat.log 2 n` suffices in any valid forest). -/
def climbKey (nodes : ℕ → Node n K) : ℕ → ℕ → K → TimeM ℕ K
  | 0, s, acc => ⟨(nodes s).tag + acc, 1⟩
  | fuel + 1, s, acc =>
      let nd := nodes s
      let acc' := nd.tag + acc
      match nd.parent with
      | none => ⟨acc', 1⟩
      | some p =>
          let r := climbKey nodes fuel p acc'
          ⟨r.ret, 1 + r.time⟩

/-- **Table 1 `key-value(H, u)`** (`O(log n)`): climbs parent pointers from `loc u` to its root,
returning the exact effective key of `u` (or `0` if `u` is not present). -/
def keyValue (f : HeapForest n K) (u : Fin n) : TimeM ℕ K :=
  match f.loc u with
  | none => ⟨0, 1⟩
  | some s =>
      let nd := f.nodes s
      let r := climbKey f.nodes (Nat.log 2 n) s 0
      ⟨nd.rawKey + r.ret, 1 + r.time⟩

private theorem climbKey_tree {nodes : ℕ → Node n K} {t : LazyTree n K}
    {parentOpt : Option ℕ} {accParent : K} {d₀ : ℕ}
    (hrep : t.Represents nodes parentOpt)
    (hpar : match parentOpt with
      | none => accParent = 0 ∧ d₀ = 0
      | some p => 1 ≤ d₀ ∧ ∀ fuel, d₀ - 1 ≤ fuel → ∀ acc,
          (climbKey nodes fuel p acc).ret = accParent + acc ∧
          (climbKey nodes fuel p acc).time ≤ d₀) :
    ∀ {s d : ℕ}, t.slotDepth s = some d →
      ∀ fuel, d + d₀ ≤ fuel → ∀ acc,
        (∃ k, ((nodes s).vertex, k) ∈ t.entries accParent ∧
          (nodes s).rawKey + (climbKey nodes fuel s acc).ret = k + acc) ∧
        (climbKey nodes fuel s acc).time ≤ d + d₀ + 1 := by
  match t with
  | .mk s0 v rk tg o cs =>
    obtain ⟨hnode, hcs⟩ := LazyTree.represents_mk_iff.mp hrep
    intro s d hd fuel hfuel acc
    rw [LazyTree.slotDepth_mk] at hd
    by_cases hs : s0 = s
    · subst hs
      simp only [↓reduceIte, Option.some.injEq] at hd
      subst hd
      cases parentOpt with
      | none =>
        obtain ⟨rfl, rfl⟩ := hpar
        cases fuel with
        | zero =>
          refine ⟨⟨rk + (tg + 0), by rw [hnode]; simp, ?_⟩, le_rfl⟩
          simp only [climbKey, hnode]; abel
        | succ fuel' =>
          refine ⟨⟨rk + (tg + 0), by rw [hnode]; simp, ?_⟩, by simp only [climbKey, hnode]; omega⟩
          simp only [climbKey, hnode]; abel
      | some p =>
        obtain ⟨hd₀, hpar_p⟩ := hpar
        cases fuel with
        | zero => omega
        | succ fuel' =>
          obtain ⟨hret, htime⟩ := hpar_p fuel' (by omega) (tg + acc)
          refine ⟨⟨rk + (tg + accParent), by rw [hnode]; simp, ?_⟩, ?_⟩
          · simp only [climbKey, hnode, hret]; abel
          · simp only [climbKey, hnode]; omega
    · simp only [hs, ↓reduceIte, Option.map_eq_some_iff] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      obtain ⟨_, ⟨c, hc_mem⟩, _, _, hc_d, _⟩ := List.findSome?_eq_some_iff.mp hd'
      have hpar_c : 1 ≤ d₀ + 1 ∧ ∀ fuel', (d₀ + 1) - 1 ≤ fuel' → ∀ acc',
          (climbKey nodes fuel' s0 acc').ret = (tg + accParent) + acc' ∧
          (climbKey nodes fuel' s0 acc').time ≤ d₀ + 1 := by
        refine ⟨by omega, fun fuel' hfuel' acc' ↦ ?_⟩
        cases parentOpt with
        | none =>
          obtain ⟨rfl, rfl⟩ := hpar
          cases fuel' with
          | zero => simp only [climbKey, hnode]; exact ⟨by abel, le_rfl⟩
          | succ f'' => simp only [climbKey, hnode]; exact ⟨by abel, le_rfl⟩
        | some p =>
          obtain ⟨hd₀, hpar_p⟩ := hpar
          cases fuel' with
          | zero => omega
          | succ f'' =>
            obtain ⟨hr, ht⟩ := hpar_p f'' (by omega) (tg + acc')
            simp only [climbKey, hnode, hr]
            exact ⟨by abel, by omega⟩
      obtain ⟨⟨k, hk_mem, hk_eq⟩, htime⟩ :=
        climbKey_tree (hcs c hc_mem) hpar_c hc_d fuel (by omega) acc
      refine ⟨⟨k, ?_, hk_eq⟩, by omega⟩
      simp only [LazyTree.entries_mk, List.mem_cons, List.mem_flatten, List.mem_map]
      exact Or.inr ⟨c.entries (tg + accParent), ⟨c, hc_mem, rfl⟩, hk_mem⟩

/-- Exact correctness and `O(log n)` time bound for `keyValue`. -/
theorem keyValue_spec {f : HeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : IsValidForest f m) {h u : Fin n} {k : K} (hmu : m h u = some k) :
    (keyValue f u).ret = k ∧ (keyValue f u).time ≤ Nat.log 2 n + 2 := by
  obtain ⟨trees, hvf, hm⟩ := isValidForest_iff.mp hv
  obtain ⟨t, ht, huk⟩ := hvf.heapMap_eq_some_iff.mp ((hm h u).trans hmu)
  have hu_v : u ∈ t.vertices := by
    rw [← LazyTree.map_fst_entries 0 t]
    exact List.mem_map.mpr ⟨(u, k), huk, rfl⟩
  have hrep := ((hvf.validHeap h).trees_valid t ht).2.1
  obtain ⟨s, hs_in, hvu⟩ := hrep.exists_slot_of_mem_vertices hu_v
  have hloc : f.loc u = some s := (hvf.loc_iff u s).mpr ⟨h, t, ht, hs_in, hvu⟩
  obtain ⟨d, hd⟩ := LazyTree.mem_slots_iff_exists_slotDepth.mp hs_in
  have hd_le : d ≤ Nat.log 2 n :=
    le_trans (LazyTree.slotDepth_le_order ((hvf.validHeap h).trees_valid t ht).1 hd)
      (hvf.order_le_log ht)
  obtain ⟨⟨k', hk'_mem, hk'_eq⟩, htime⟩ :=
    climbKey_tree (d₀ := 0) hrep ⟨rfl, rfl⟩ hd (Nat.log 2 n) (by omega) 0
  rw [hvu] at hk'_mem
  rw [add_zero] at hk'_eq
  have hk_eq : k' = k := by
    have h1 := hvf.heapMap_eq_some_iff.mpr ⟨t, ht, hk'_mem⟩
    have h2 := (hm h u).trans hmu
    rw [h1] at h2
    exact Option.some.inj h2
  simp only [keyValue, hloc]
  exact ⟨hk'_eq.trans (by rw [hk_eq]), by omega⟩

/-! ### `addAll` (`O(log n)`) -/

/-- Add `Δ` to the lazy tag of each root in `roots` (`O(log n)`). -/
def addAllRoots (Δ : K) : List ℕ → (ℕ → Node n K) → TimeM ℕ (ℕ → Node n K)
  | [], nodes => ⟨nodes, 0⟩
  | r :: rs, nodes =>
      let nd := nodes r
      let nodes' := updateNode nodes r { nd with tag := nd.tag + Δ }
      let res := addAllRoots Δ rs nodes'
      ⟨res.ret, 1 + res.time⟩

/-- **Table 1 `add-all(H, Δ)`** (`O(log n)`): shifts the lazy tag of every root of heap `h` by
`Δ` without changing `minRoot`. -/
def addAll (f : HeapForest n K) (h : Fin n) (Δ : K) : TimeM ℕ (HeapForest n K) :=
  let res := addAllRoots Δ (f.heaps h).roots f.nodes
  ⟨{ f with nodes := res.ret }, 1 + res.time⟩

omit [LinearOrder K] in
private theorem addAllRoots_spec (Δ : K) (rs : List ℕ) (nodes : ℕ → Node n K)
    (hnd : rs.Nodup) :
    (addAllRoots Δ rs nodes).time = rs.length ∧
      (∀ s ∈ rs, let nd := nodes s; (addAllRoots Δ rs nodes).ret s =
        { nd with tag := nd.tag + Δ }) ∧
      (∀ s ∉ rs, (addAllRoots Δ rs nodes).ret s = nodes s) := by
  induction rs generalizing nodes with
  | nil => simp [addAllRoots]
  | cons r rs ih =>
    obtain ⟨hr_not, hrs_nd⟩ := List.nodup_cons.mp hnd
    let ndr := nodes r
    let nodes₁ := updateNode nodes r { ndr with tag := ndr.tag + Δ }
    obtain ⟨htime, hmem, hnot⟩ := ih nodes₁ hrs_nd
    dsimp only [addAllRoots]
    refine ⟨by change 1 + (addAllRoots Δ rs nodes₁).time = (r :: rs).length
               rw [htime, List.length_cons]; omega, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · change (addAllRoots Δ rs nodes₁).ret s = _
        rw [hnot s hr_not]
        simp [nodes₁, ndr]
      · have hsr : s ≠ r := fun h ↦ hr_not (h ▸ hs')
        change (addAllRoots Δ rs nodes₁).ret s = _
        rw [hmem s hs']
        simp [nodes₁, hsr]
    · intro s hs
      simp only [List.mem_cons, not_or] at hs
      change (addAllRoots Δ rs nodes₁).ret s = _
      rw [hnot s hs.2]
      simp [nodes₁, hs.1]

/-- Exact correctness and `O(log n)` time bound for `addAll`. -/
theorem addAll_spec [IsOrderedAddMonoid K] {f : HeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : IsValidForest f m) (h : Fin n) (Δ : K) :
    IsValidForest (addAll f h Δ).ret
        (fun h' u ↦ if h' = h then (m h u).map (· + Δ) else m h' u) ∧
      (addAll f h Δ).time ≤ Nat.log 2 n + 2 := by
  obtain ⟨trees, hvf, hm⟩ := isValidForest_iff.mp hv
  have hvh := hvf.validHeap h
  have hroots_nd : (f.heaps h).roots.Nodup := by
    have hsub : ((trees h).flatMap LazyTree.slots).Nodup := by
      have hflat : ((List.finRange n).flatMap fun h' ↦ (trees h').flatMap LazyTree.slots).Nodup :=
        by simpa [List.flatMap_assoc] using hvf.nodup_slots
      exact (List.nodup_flatMap.mp hflat).1 h (List.mem_finRange h)
    rw [hvh.roots_eq]
    have hroots_sub : ((trees h).map LazyTree.slot).Sublist ((trees h).flatMap LazyTree.slots) := by
      clear hsub hvh hvf hm
      induction trees h with
      | nil => simp
      | cons t ts ih =>
        cases t
        simp only [List.map_cons, List.flatMap_cons, LazyTree.slot_mk, LazyTree.slots_mk,
          List.cons_append]
        exact List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right _ _))
    exact hsub.sublist hroots_sub
  obtain ⟨htime, hmem_r, hnot_r⟩ := addAllRoots_spec Δ (f.heaps h).roots f.nodes hroots_nd
  have htime_le : (addAll f h Δ).time ≤ Nat.log 2 n + 2 := by
    have := hvf.roots_length_le h
    simp only [addAll, htime]
    omega
  refine ⟨?_, htime_le⟩
  let trees' : Fin n → List (LazyTree n K) :=
    fun h' ↦ if h' = h then (trees h).map (LazyTree.shiftTag Δ) else trees h'
  have hnode_vertex : ∀ s, ((addAll f h Δ).ret.nodes s).vertex = (f.nodes s).vertex := by
    intro s
    simp only [addAll]
    by_cases hs : s ∈ (f.heaps h).roots
    · rw [hmem_r s hs]
    · rw [hnot_r s hs]
  have hall_slots : (((List.finRange n).flatMap trees').flatMap LazyTree.slots) =
      (((List.finRange n).flatMap trees).flatMap LazyTree.slots) := by
    rw [List.flatMap_assoc, List.flatMap_assoc]
    refine List.flatMap_congr fun h' _ ↦ ?_
    dsimp only [trees']
    split_ifs with hh'
    · subst hh'; rw [List.flatMap_map]; exact List.flatMap_congr fun t _ ↦ by simp
    · rfl
  have hall_verts : (((List.finRange n).flatMap trees').flatMap LazyTree.vertices) =
      (((List.finRange n).flatMap trees).flatMap LazyTree.vertices) := by
    rw [List.flatMap_assoc, List.flatMap_assoc]
    refine List.flatMap_congr fun h' _ ↦ ?_
    dsimp only [trees']
    split_ifs with hh'
    · subst hh'; rw [List.flatMap_map]; exact List.flatMap_congr fun t _ ↦ by simp
    · rfl
  have hslot_disj : ∀ (h₁ h₂ : Fin n) {t₁ t₂ : LazyTree n K},
      t₁ ∈ trees h₁ → t₂ ∈ trees h₂ → (h₁ ≠ h₂ ∨ t₁ ≠ t₂) →
      ∀ s ∈ t₁.slots, s ∉ t₂.slots := by
    intro h₁ h₂ t₁ t₂ ht₁ ht₂ hne s hs₁ hs₂
    have hflat_h : ((List.finRange n).flatMap fun h' ↦ (trees h').flatMap LazyTree.slots).Nodup :=
      by simpa [List.flatMap_assoc] using hvf.nodup_slots
    rcases hne with hh | htne
    · have hdisj := disjoint_of_nodup_flatMap hflat_h (List.mem_finRange h₁)
        (List.mem_finRange h₂) hh
      exact hdisj (List.mem_flatMap.mpr ⟨t₁, ht₁, hs₁⟩) (List.mem_flatMap.mpr ⟨t₂, ht₂, hs₂⟩)
    · have hnd_h := (List.nodup_flatMap.mp hflat_h).1 h₁ (List.mem_finRange h₁)
      have hdisj := disjoint_of_nodup_flatMap hnd_h ht₁
        (by
          by_cases heq : h₁ = h₂
          · exact heq ▸ ht₂
          · exfalso
            have hd := disjoint_of_nodup_flatMap hflat_h (List.mem_finRange h₁)
              (List.mem_finRange h₂) heq
            exact hd (List.mem_flatMap.mpr ⟨t₁, ht₁, hs₁⟩)
              (List.mem_flatMap.mpr ⟨t₂, ht₂, hs₂⟩)) htne
      exact hdisj hs₁ hs₂
  have hchild_not_root : ∀ {t : LazyTree n K} (_ : t ∈ trees h) {c : LazyTree n K},
      c ∈ t.children → ∀ s ∈ c.slots, s ∉ (f.heaps h).roots := by
    intro t ht c hc s hs hsr
    rw [hvh.roots_eq, List.mem_map] at hsr
    obtain ⟨t', ht', hs_eq⟩ := hsr
    have hflat_h : ((List.finRange n).flatMap fun h' ↦ (trees h').flatMap LazyTree.slots).Nodup :=
      by simpa [List.flatMap_assoc] using hvf.nodup_slots
    have hnd_h := (List.nodup_flatMap.mp hflat_h).1 h (List.mem_finRange h)
    by_cases heq : t' = t
    · subst heq
      have hnd_t := (List.nodup_flatMap.mp hnd_h).1 t' ht'
      cases t' with
      | mk s0 v rk tg o cs =>
        simp only [LazyTree.slot_mk, LazyTree.children_mk, LazyTree.slots_mk,
          List.nodup_cons] at hnd_t hc hs_eq
        subst hs_eq
        exact hnd_t.1 (List.mem_flatten.mpr ⟨c.slots, List.mem_map_of_mem hc, hs⟩)
    · have hs_in_t : s ∈ t.slots := by
        cases t with
        | mk s0 v rk tg o cs =>
          simp only [LazyTree.children_mk, LazyTree.slots_mk, List.mem_cons, List.mem_flatten,
            List.mem_map] at hc ⊢
          exact Or.inr ⟨c.slots, ⟨c, hc, rfl⟩, hs⟩
      exact hslot_disj h h ht' ht (Or.inr heq) s (hs_eq ▸ t'.slot_mem_slots) hs_in_t
  have hvf' : ValidForest (addAll f h Δ).ret trees' := by
    refine ⟨fun h' ↦ ?_, hall_slots ▸ hvf.nodup_slots, hall_verts ▸ hvf.nodup_vertices,
      fun s hs ↦ hvf.slot_lt_nextSlot s (hall_slots ▸ hs), ?_⟩
    · dsimp only [trees']
      split_ifs with hh'
      · subst hh'
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [addAll]
          rw [List.map_map, hvh.roots_eq]
          exact List.map_congr_left fun t _ ↦ (LazyTree.slot_shiftTag Δ t).symm
        · rw [ordersStrictInc_iff, List.map_map]
          have hord_map : ((trees h').map (LazyTree.order ∘ LazyTree.shiftTag Δ)) =
              (trees h').map LazyTree.order :=
            List.map_congr_left fun t _ ↦ LazyTree.order_shiftTag Δ t
          rw [hord_map]
          exact (ordersStrictInc_iff _).mp hvh.strictInc
        · intro t' ht'
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
          obtain ⟨hbin, hrep, hmh⟩ := hvh.trees_valid t ht
          refine ⟨hbin.shiftTag Δ, ?_, hmh.shiftTag Δ⟩
          cases t with
          | mk s0 v rk tg o cs =>
            rw [LazyTree.shiftTag_mk, LazyTree.represents_mk_iff]
            obtain ⟨hnd_s0, hcs_rep⟩ := LazyTree.represents_mk_iff.mp hrep
            refine ⟨?_, fun c hc ↦ (hcs_rep c hc).of_agree fun s hs ↦ ?_⟩
            · simp only [addAll]
              rw [hmem_r s0 (hvh.roots_eq ▸ List.mem_map.mpr ⟨_, ht, rfl⟩), hnd_s0]
            · simp only [addAll]
              exact hnot_r s (hchild_not_root ht hc s hs)
        · have hspec := hvh.minRoot_spec
          cases hmr : (f.heaps h').minRoot with
          | none =>
            rw [hmr] at hspec
            simp [addAll, hmr, hspec]
          | some mr =>
            rw [hmr] at hspec
            obtain ⟨t, ht, hslot, hmin⟩ := hspec
            simp only [addAll, hmr]
            refine ⟨t.shiftTag Δ, List.mem_map_of_mem ht, by simp [hslot], fun t' ht' ↦ ?_⟩
            obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht'
            have hle := hmin t₀ ht₀
            cases t; cases t₀
            simp only [LazyTree.shiftTag_mk, LazyTree.rootEffKey_mk] at hle ⊢
            have h1 : ∀ a b : K, a + (b + Δ + 0) = (a + (b + 0)) + Δ := fun a b ↦ by abel
            rw [h1, h1]
            gcongr
      · have hvh' := hvf.validHeap h'
        have hdisj_h' : ∀ t ∈ trees h', ∀ s ∈ t.slots, s ∉ (f.heaps h).roots := by
          intro t ht s hs hsr
          rw [hvh.roots_eq, List.mem_map] at hsr
          obtain ⟨t₀, ht₀, hs_eq⟩ := hsr
          exact hslot_disj h h' ht₀ ht (Or.inl (Ne.symm hh')) s (hs_eq ▸ t₀.slot_mem_slots) hs
        refine ⟨hvh'.roots_eq, hvh'.strictInc, fun t ht ↦ ?_, hvh'.minRoot_spec⟩
        obtain ⟨hbin, hrep, hmh⟩ := hvh'.trees_valid t ht
        refine ⟨hbin, hrep.of_agree fun s hs ↦ ?_, hmh⟩
        simp only [addAll]
        exact hnot_r s (hdisj_h' t ht s hs)
    · intro u s
      rw [hnode_vertex s]
      simp only [addAll]
      rw [hvf.loc_iff u s]
      constructor
      · rintro ⟨h', t, ht, hs_in, hvu⟩
        refine ⟨h', ?_⟩
        dsimp only [trees']
        split_ifs with hh'
        · subst hh'
          exact ⟨t.shiftTag Δ, List.mem_map_of_mem ht, by simpa using hs_in, hvu⟩
        · exact ⟨t, ht, hs_in, hvu⟩
      · rintro ⟨h', t', ht', hs_in, hvu⟩
        dsimp only [trees'] at ht'
        split_ifs at ht' with hh'
        · subst hh'
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
          exact ⟨h', t, ht, by simpa using hs_in, hvu⟩
        · exact ⟨h', t', ht', hs_in, hvu⟩
  refine isValidForest_iff.mpr ⟨trees', hvf', fun h' u ↦ ?_⟩
  by_cases hh' : h' = h
  · subst hh'
    simp only [↓reduceIte]
    cases hval : m h' u with
    | none =>
      simp only [Option.map_none]
      rw [hvf'.heapMap_eq_none_iff]
      intro t' ht'
      dsimp only [trees'] at ht'
      simp only [↓reduceIte, List.mem_map] at ht'
      obtain ⟨t, ht, rfl⟩ := ht'
      rw [LazyTree.vertices_shiftTag]
      exact (hvf.heapMap_eq_none_iff.mp ((hm h' u).trans hval)) t ht
    | some k =>
      simp only [Option.map_some]
      obtain ⟨t, ht, huk⟩ := hvf.heapMap_eq_some_iff.mp ((hm h' u).trans hval)
      rw [hvf'.heapMap_eq_some_iff]
      refine ⟨t.shiftTag Δ, by simp [trees', List.mem_map_of_mem ht], ?_⟩
      rw [LazyTree.entries_shiftTag]
      exact List.mem_map.mpr ⟨(u, k), huk, rfl⟩
  · simp only [hh', ↓reduceIte]
    rw [← hm h' u]
    exact heapMap_congr (by simp [trees', hh']) u

/-! ### `meld` (`O(log n)`) -/

/-- **Table 1 `meld(H₁, H₂)`** (`O(log n)`): melds heap `h₂` into heap `h₁` and empties `h₂`. -/
def meld (f : HeapForest n K) (h₁ h₂ : Fin n) : TimeM ℕ (HeapForest n K) :=
  if h₁ = h₂ then
    ⟨f, 1⟩
  else
    let m := mergeRoots (f.heaps h₁).roots (f.heaps h₂).roots f.nodes
    let minRes := recomputeMinRoot m.ret.2 m.ret.1
    let heaps₁ := updateHeap f.heaps h₂ HeapRef.empty
    let heaps₂ := updateHeap heaps₁ h₁ ⟨m.ret.1, minRes.ret⟩
    ⟨{ f with nodes := m.ret.2, heaps := heaps₂ }, 1 + m.time + minRes.time⟩

private theorem finRange_flatMap_perm_meld {α : Type*} {n : ℕ}
    (g : Fin n → List α) {h₁ h₂ : Fin n} (hne : h₁ ≠ h₂) {l' : List α}
    (hperm : l'.Perm (g h₁ ++ g h₂)) :
    let g' : Fin n → List α := fun h ↦ if h = h₁ then l' else if h = h₂ then [] else g h
    ((List.finRange n).flatMap g').Perm ((List.finRange n).flatMap g) := by
  intro g'
  have hmem₁ : h₁ ∈ List.finRange n := List.mem_finRange h₁
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  obtain ⟨a, b, hab⟩ := List.append_of_mem hmem₁
  have hmem₂ : h₂ ∈ a ++ b := by
    have hm : h₂ ∈ List.finRange n := List.mem_finRange h₂
    rw [hab, List.mem_append, List.mem_cons] at hm
    rcases hm with ha | rfl | hb
    · exact List.mem_append_left _ ha
    · exact (hne rfl).elim
    · exact List.mem_append_right _ hb
  have hperm_idx : (List.finRange n).Perm (h₁ :: h₂ :: ((a ++ b).erase h₂)) := by
    rw [hab]
    refine List.perm_middle.trans (List.Perm.cons h₁ ?_)
    exact List.perm_cons_erase hmem₂
  have hnot_in : ∀ h ∈ (a ++ b).erase h₂, h ≠ h₁ ∧ h ≠ h₂ := by
    intro h hh
    have hnd' : (h₁ :: h₂ :: (a ++ b).erase h₂).Nodup := hperm_idx.nodup_iff.mp hnd
    rw [List.nodup_cons, List.nodup_cons] at hnd'
    exact ⟨fun heq ↦ hnd'.1 (List.mem_cons_of_mem _ (heq ▸ hh)), fun heq ↦ hnd'.2.1 (heq ▸ hh)⟩
  have hagree : ((a ++ b).erase h₂).flatMap g' = ((a ++ b).erase h₂).flatMap g := by
    refine List.flatMap_congr fun h hh ↦ ?_
    obtain ⟨h1, h2⟩ := hnot_in h hh
    simp [g', h1, h2]
  have h1 : ((List.finRange n).flatMap g').Perm
      (l' ++ ((a ++ b).erase h₂).flatMap g) := by
    have hp := perm_flatMap g' hperm_idx
    simpa [g', hne.symm, hagree, List.append_assoc] using hp
  have h2 : (l' ++ ((a ++ b).erase h₂).flatMap g).Perm
      ((g h₁ ++ g h₂) ++ ((a ++ b).erase h₂).flatMap g) :=
    List.Perm.append_right _ hperm
  have h3 : ((g h₁ ++ g h₂) ++ ((a ++ b).erase h₂).flatMap g).Perm
      ((List.finRange n).flatMap g) := by
    simpa [List.append_assoc] using perm_flatMap g hperm_idx.symm
  exact (h1.trans h2).trans h3

/-- Exact correctness and `O(log n)` time bound for `meld`. -/
theorem meld_spec {f : HeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : IsValidForest f m) {h₁ h₂ : Fin n} (hne : h₁ ≠ h₂) :
    IsValidForest (meld f h₁ h₂).ret
        (fun h' u ↦ if h' = h₁ then (m h₁ u).or (m h₂ u) else if h' = h₂ then none else m h' u) ∧
      (meld f h₁ h₂).time ≤ 5 * (Nat.log 2 n + 1) + 3 := by
  obtain ⟨trees, hvf, hm⟩ := isValidForest_iff.mp hv
  have hvh₁ := hvf.validHeap h₁
  have hvh₂ := hvf.validHeap h₂
  have hflat_h : ((List.finRange n).flatMap fun h' ↦ (trees h').flatMap LazyTree.slots).Nodup :=
    by simpa [List.flatMap_assoc] using hvf.nodup_slots
  have hnd₁₂ : (((trees h₁) ++ (trees h₂)).flatMap LazyTree.slots).Nodup := by
    rw [List.flatMap_append, List.nodup_append]
    exact ⟨(List.nodup_flatMap.mp hflat_h).1 h₁ (List.mem_finRange h₁),
      (List.nodup_flatMap.mp hflat_h).1 h₂ (List.mem_finRange h₂),
      fun s hs₁ s' hs₂ hss ↦ disjoint_of_nodup_flatMap hflat_h (List.mem_finRange h₁)
        (List.mem_finRange h₂) hne hs₁ (hss ▸ hs₂)⟩
  have hvalid₁₂ : ∀ t ∈ trees h₁ ++ trees h₂,
      t.IsBinomial ∧ t.Represents f.nodes none ∧ t.IsMinHeap 0 := by
    intro t ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · exact hvh₁.trees_valid t ht1
    · exact hvh₂.trees_valid t ht2
  obtain ⟨hm_time, ts', hm_roots, hm_inc, hm_val, hm_sl, hm_v, hm_e, hm_ag, hm_ve⟩ :=
    mergeRoots_spec hvh₁.strictInc hvh₂.strictInc hvalid₁₂ hnd₁₂
  set mres := mergeRoots ((trees h₁).map LazyTree.slot) ((trees h₂).map LazyTree.slot) f.nodes
  have hm_eq : mergeRoots (f.heaps h₁).roots (f.heaps h₂).roots f.nodes = mres := by
    rw [hvh₁.roots_eq, hvh₂.roots_eq]
  obtain ⟨hmin_time, hmin_spec⟩ := recomputeMinRoot_spec (nodes := mres.ret.2) (ts := ts')
    (fun t ht ↦ (hm_val t ht).2.1)
  let trees' : Fin n → List (LazyTree n K) :=
    fun h ↦ if h = h₁ then ts' else if h = h₂ then [] else trees h
  have hperm_slots :
      (((List.finRange n).flatMap trees').flatMap LazyTree.slots).Perm
        (((List.finRange n).flatMap trees).flatMap LazyTree.slots) := by
    rw [List.flatMap_assoc, List.flatMap_assoc]
    have hperm_g := finRange_flatMap_perm_meld (fun h ↦ (trees h).flatMap LazyTree.slots) hne
      (l' := ts'.flatMap LazyTree.slots) (by simpa [List.flatMap_append] using hm_sl)
    have hfun : (fun h ↦ (trees' h).flatMap LazyTree.slots) =
        (fun h ↦ if h = h₁ then ts'.flatMap LazyTree.slots
          else if h = h₂ then [] else (trees h).flatMap LazyTree.slots) := by
      funext h; dsimp only [trees']; split_ifs <;> simp
    rw [hfun]
    exact hperm_g
  have hperm_verts :
      (((List.finRange n).flatMap trees').flatMap LazyTree.vertices).Perm
        (((List.finRange n).flatMap trees).flatMap LazyTree.vertices) := by
    rw [List.flatMap_assoc, List.flatMap_assoc]
    have hperm_g := finRange_flatMap_perm_meld (fun h ↦ (trees h).flatMap LazyTree.vertices) hne
      (l' := ts'.flatMap LazyTree.vertices) (by simpa [List.flatMap_append] using hm_v)
    have hfun : (fun h ↦ (trees' h).flatMap LazyTree.vertices) =
        (fun h ↦ if h = h₁ then ts'.flatMap LazyTree.vertices
          else if h = h₂ then [] else (trees h).flatMap LazyTree.vertices) := by
      funext h; dsimp only [trees']; split_ifs <;> simp
    rw [hfun]
    exact hperm_g
  have hvf' : ValidForest (meld f h₁ h₂).ret trees' := by
    refine ⟨fun h ↦ ?_, hperm_slots.nodup_iff.mpr hvf.nodup_slots,
      hperm_verts.nodup_iff.mpr hvf.nodup_vertices,
      fun s hs ↦ by
        simp only [meld, hne, ↓reduceIte]
        exact hvf.slot_lt_nextSlot s (hperm_slots.subset hs),
      ?_⟩
    · simp only [meld, hne, ↓reduceIte, hm_eq]
      dsimp only [trees']
      by_cases hh1 : h = h₁
      · subst hh1
        simp only [↓reduceIte, updateHeap_self]
        refine ⟨hm_roots, hm_inc, hm_val, ?_⟩
        rw [hm_roots]
        exact hmin_spec
      · rw [updateHeap_ne _ hh1]
        by_cases hh2 : h = h₂
        · subst hh2
          simp only [hh1, ↓reduceIte, updateHeap_self]
          exact ⟨by simp, ordersStrictInc_nil, (fun _ hc ↦ nomatch hc), by simp⟩
        · simp only [hh1, hh2, ↓reduceIte, updateHeap_ne _ hh2]
          have hvh := hvf.validHeap h
          refine ⟨hvh.roots_eq, hvh.strictInc, fun t ht ↦ ?_, hvh.minRoot_spec⟩
          obtain ⟨hb, hr, hmh⟩ := hvh.trees_valid t ht
          refine ⟨hb, hr.of_agree fun s hs ↦ hm_ag s fun hmem ↦ ?_, hmh⟩
          rw [List.flatMap_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · exact disjoint_of_nodup_flatMap hflat_h (List.mem_finRange h)
              (List.mem_finRange h₁) hh1 (List.mem_flatMap.mpr ⟨t, ht, hs⟩) h1
          · exact disjoint_of_nodup_flatMap hflat_h (List.mem_finRange h)
              (List.mem_finRange h₂) hh2 (List.mem_flatMap.mpr ⟨t, ht, hs⟩) h2
    · intro u s
      simp only [meld, hne, ↓reduceIte, hm_eq, hm_ve]
      rw [hvf.loc_iff u s]
      have hmem_iff : (∃ h : Fin n, ∃ t ∈ trees h, s ∈ t.slots) ↔
          (∃ h : Fin n, ∃ t ∈ trees' h, s ∈ t.slots) := by
        have h1 : ∀ (tsf : Fin n → List (LazyTree n K)),
            (∃ h : Fin n, ∃ t ∈ tsf h, s ∈ t.slots) ↔
              s ∈ ((List.finRange n).flatMap tsf).flatMap LazyTree.slots := by
          intro tsf
          simp only [List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨fun ⟨h, t, ht, hs⟩ ↦ ⟨t, ⟨h, ht⟩, hs⟩, fun ⟨t, ⟨h, ht⟩, hs⟩ ↦ ⟨h, t, ht, hs⟩⟩
        rw [h1 trees, h1 trees']
        exact hperm_slots.mem_iff.symm
      constructor
      · rintro ⟨h, t, ht, hs_in, hvu⟩
        obtain ⟨h', t', ht', hs'⟩ := hmem_iff.mp ⟨h, t, ht, hs_in⟩
        exact ⟨h', t', ht', hs', hvu⟩
      · rintro ⟨h', t', ht', hs', hvu⟩
        obtain ⟨h, t, ht, hs_in⟩ := hmem_iff.mpr ⟨h', t', ht', hs'⟩
        exact ⟨h, t, ht, hs_in, hvu⟩
  have hts'_len : ts'.length ≤ Nat.log 2 n + 1 :=
    length_le_log_add_one_of_ordersStrictInc hm_inc fun t ht ↦
      hvf'.order_le_log (h := h₁) (by simp [trees', ht])
  have hlen₁ : (trees h₁).length ≤ Nat.log 2 n + 1 := by
    have := hvf.roots_length_le h₁; rw [hvh₁.roots_eq, List.length_map] at this; exact this
  have hlen₂ : (trees h₂).length ≤ Nat.log 2 n + 1 := by
    have := hvf.roots_length_le h₂; rw [hvh₂.roots_eq, List.length_map] at this; exact this
  refine ⟨isValidForest_iff.mpr ⟨trees', hvf', fun h u ↦ ?_⟩, ?_⟩
  · by_cases hh1 : h = h₁
    · simp only [hh1, ↓reduceIte]
      cases hval : (m h₁ u).or (m h₂ u) with
      | none =>
        have hnone₁ : m h₁ u = none := by cases h1 : m h₁ u <;> simp_all
        have hnone₂ : m h₂ u = none := by cases h2 : m h₂ u <;> simp_all
        rw [hvf'.heapMap_eq_none_iff]
        intro t ht hu
        have hu_mem : u ∈ ts'.flatMap LazyTree.vertices :=
          List.mem_flatMap.mpr ⟨t, by simpa [trees'] using ht, hu⟩
        have hu_orig : u ∈ (trees h₁).flatMap LazyTree.vertices ∨
            u ∈ (trees h₂).flatMap LazyTree.vertices := by
          simpa [List.flatMap_append] using hm_v.subset hu_mem
        rcases hu_orig with h1 | h2
        · obtain ⟨t₁, ht₁, hu₁⟩ := List.mem_flatMap.mp h1
          exact (hvf.heapMap_eq_none_iff.mp ((hm h₁ u).trans hnone₁)) t₁ ht₁ hu₁
        · obtain ⟨t₂, ht₂, hu₂⟩ := List.mem_flatMap.mp h2
          exact (hvf.heapMap_eq_none_iff.mp ((hm h₂ u).trans hnone₂)) t₂ ht₂ hu₂
      | some k =>
        rw [hvf'.heapMap_eq_some_iff]
        have hmem_e : (u, k) ∈ ((trees h₁ ++ trees h₂).flatMap (LazyTree.entries 0)) := by
          rw [List.flatMap_append, List.mem_append]
          cases h1 : m h₁ u with
          | some k₁ =>
            rw [h1] at hval
            have hk : k₁ = k := Option.some.inj (by simpa using hval)
            subst hk
            exact Or.inl (List.mem_flatMap.mpr (hvf.heapMap_eq_some_iff.mp ((hm h₁ u).trans h1)))
          | none =>
            rw [h1, Option.none_or] at hval
            exact Or.inr (List.mem_flatMap.mpr (hvf.heapMap_eq_some_iff.mp ((hm h₂ u).trans hval)))
        obtain ⟨t, ht, huk⟩ := List.mem_flatMap.mp (hm_e.symm.subset hmem_e)
        exact ⟨t, by simp [trees', ht], huk⟩
    · by_cases hh2 : h = h₂
      · simp only [hh2, hne.symm, ↓reduceIte]
        rw [hvf'.heapMap_eq_none_iff]
        simp [trees', hne.symm]
      · simp only [hh1, hh2, ↓reduceIte]
        rw [← hm h u]
        exact heapMap_congr (by simp [trees', hh1, hh2]) u
  · simp only [meld, hne, ↓reduceIte, hm_eq, hm_roots]
    omega

/-! ### `insert` (`O(log n)`) -/

/-- **Table 1 `insert(H, u, k)`** (`O(log n)`): allocates a fresh order-`0` binomial tree for
`(u, k)` and melds it into heap `h`. -/
def insert (f : HeapForest n K) (h : Fin n) (u : Fin n) (k : K) : TimeM ℕ (HeapForest n K) :=
  let s := f.nextSlot
  let nd : Node n K := ⟨u, k, 0, 0, none, []⟩
  let nodes₁ := updateNode f.nodes s nd
  let ins := insertRoot s (f.heaps h).roots nodes₁
  let minRes := recomputeMinRoot ins.ret.2 ins.ret.1
  ⟨{
    nodes := ins.ret.2
    loc := updateLoc f.loc u (some s)
    nextSlot := s + 1
    heaps := updateHeap f.heaps h ⟨ins.ret.1, minRes.ret⟩
  }, 1 + ins.time + minRes.time⟩

private theorem finRange_flatMap_perm_insert {α : Type*} {n : ℕ}
    (g : Fin n → List α) (h : Fin n) {extra l' : List α}
    (hperm : l'.Perm (extra ++ g h)) :
    let g' : Fin n → List α := fun h' ↦ if h' = h then l' else g h'
    ((List.finRange n).flatMap g').Perm (extra ++ (List.finRange n).flatMap g) := by
  intro g'
  have hmem : h ∈ List.finRange n := List.mem_finRange h
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hperm_idx : (List.finRange n).Perm (h :: (List.finRange n).erase h) :=
    List.perm_cons_erase hmem
  have hnot_in : ∀ h' ∈ (List.finRange n).erase h, h' ≠ h := by
    intro h' hh' heq
    have hnd' := hperm_idx.nodup_iff.mp hnd
    rw [List.nodup_cons] at hnd'
    exact hnd'.1 (heq ▸ hh')
  have hagree : ((List.finRange n).erase h).flatMap g' =
      ((List.finRange n).erase h).flatMap g :=
    List.flatMap_congr fun h' hh' ↦ by simp [g', hnot_in h' hh']
  have h1 : ((List.finRange n).flatMap g').Perm
      (l' ++ ((List.finRange n).erase h).flatMap g) := by
    simpa [g', hagree] using perm_flatMap g' hperm_idx
  have h2 : (l' ++ ((List.finRange n).erase h).flatMap g).Perm
      ((extra ++ g h) ++ ((List.finRange n).erase h).flatMap g) :=
    List.Perm.append_right _ hperm
  have h3 : ((extra ++ g h) ++ ((List.finRange n).erase h).flatMap g).Perm
      (extra ++ (List.finRange n).flatMap g) := by
    rw [List.append_assoc]
    exact List.Perm.append_left extra (perm_flatMap g hperm_idx.symm)
  exact (h1.trans h2).trans h3

/-- Exact correctness and `O(log n)` time bound for `insert`. -/
theorem insert_spec {f : HeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : IsValidForest f m) (h : Fin n) (u : Fin n) (k : K)
    (hfresh : ∀ h', m h' u = none) :
    IsValidForest (insert f h u k).ret
        (fun h' u' ↦ if h' = h ∧ u' = u then some k else m h' u') ∧
      (insert f h u k).time ≤ 3 * (Nat.log 2 n + 1) + 3 := by
  obtain ⟨trees, hvf, hm⟩ := isValidForest_iff.mp hv
  have hvh := hvf.validHeap h
  let s0 := f.nextSlot
  let tc : LazyTree n K := .mk s0 u k 0 0 []
  let nodes₁ := updateNode f.nodes s0 ⟨u, k, 0, 0, none, []⟩
  have hs0_fresh : ∀ s ∈ ((List.finRange n).flatMap trees).flatMap LazyTree.slots, s ≠ s0 := by
    intro s hs heq
    have hlt := hvf.slot_lt_nextSlot s hs
    dsimp only [s0] at heq
    omega
  have hu_fresh : u ∉ ((List.finRange n).flatMap trees).flatMap LazyTree.vertices := by
    intro hu_mem
    rw [List.mem_flatMap] at hu_mem
    obtain ⟨t, ht_all, hu_t⟩ := hu_mem
    obtain ⟨h', _, ht'⟩ := List.mem_flatMap.mp ht_all
    exact (hvf.heapMap_eq_none_iff.mp ((hm h' u).trans (hfresh h'))) t ht' hu_t
  have htc_valid : tc.IsBinomial ∧ tc.Represents nodes₁ none ∧ tc.IsMinHeap 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [LazyTree.isBinomial_mk_iff]; simp
    · rw [LazyTree.represents_mk_iff]; simp [nodes₁]
    · rw [LazyTree.isMinHeap_mk_iff]; simp
  have hrep₁ : ∀ h' : Fin n, ∀ t ∈ trees h',
      t.IsBinomial ∧ t.Represents nodes₁ none ∧ t.IsMinHeap 0 := by
    intro h' t ht
    obtain ⟨hb, hr, hmh⟩ := (hvf.validHeap h').trees_valid t ht
    refine ⟨hb, hr.of_agree fun s hs ↦ ?_, hmh⟩
    have hs_all : s ∈ ((List.finRange n).flatMap trees).flatMap LazyTree.slots :=
      List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ht⟩, hs⟩
    exact updateNode_ne f.nodes (hs0_fresh s hs_all) _
  have hflat_h : ((List.finRange n).flatMap fun h' ↦ (trees h').flatMap LazyTree.slots).Nodup :=
    by simpa [List.flatMap_assoc] using hvf.nodup_slots
  have hnd_ins : ((tc :: trees h).flatMap LazyTree.slots).Nodup := by
    rw [List.flatMap_cons, LazyTree.slots_mk]
    simp only [List.map_nil, List.flatten_nil, List.singleton_append, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, (List.nodup_flatMap.mp hflat_h).1 h (List.mem_finRange h)⟩
    obtain ⟨t, ht, hs_in⟩ := List.mem_flatMap.mp hmem
    exact hs0_fresh s0
      (List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨h, List.mem_finRange h, ht⟩, hs_in⟩) rfl
  obtain ⟨hins_time, ts', hins_roots, hins_inc, hins_val, hins_sl, hins_v, hins_e, _,
      hins_ag, hins_ve⟩ :=
    insertRoot_spec hvh.strictInc htc_valid (hrep₁ h) hnd_ins
  simp only [tc, LazyTree.slot_mk] at hins_time hins_roots hins_val hins_ag hins_ve
  set ins := insertRoot s0 ((trees h).map LazyTree.slot) nodes₁
  have hins_eq : insertRoot s0 (f.heaps h).roots nodes₁ = ins := by
    rw [hvh.roots_eq]
  obtain ⟨hmin_time, hmin_spec⟩ := recomputeMinRoot_spec (nodes := ins.ret.2) (ts := ts')
    (fun t ht ↦ (hins_val t ht).2.1)
  let trees' : Fin n → List (LazyTree n K) := fun h' ↦ if h' = h then ts' else trees h'
  have hperm_slots :
      (((List.finRange n).flatMap trees').flatMap LazyTree.slots).Perm
        (s0 :: (((List.finRange n).flatMap trees).flatMap LazyTree.slots)) := by
    rw [List.flatMap_assoc, List.flatMap_assoc]
    have hperm_g := finRange_flatMap_perm_insert (fun h' ↦ (trees h').flatMap LazyTree.slots) h
      (extra := [s0]) (l' := ts'.flatMap LazyTree.slots) (by simpa [tc] using hins_sl)
    have hfun : (fun h' ↦ (trees' h').flatMap LazyTree.slots) =
        (fun h' ↦ if h' = h then ts'.flatMap LazyTree.slots
          else (trees h').flatMap LazyTree.slots) := by
      funext h'; dsimp only [trees']; split_ifs <;> simp
    rw [hfun]
    simpa using hperm_g
  have hperm_verts :
      (((List.finRange n).flatMap trees').flatMap LazyTree.vertices).Perm
        (u :: (((List.finRange n).flatMap trees).flatMap LazyTree.vertices)) := by
    rw [List.flatMap_assoc, List.flatMap_assoc]
    have hperm_g := finRange_flatMap_perm_insert (fun h' ↦ (trees h').flatMap LazyTree.vertices) h
      (extra := [u]) (l' := ts'.flatMap LazyTree.vertices) (by simpa [tc] using hins_v)
    have hfun : (fun h' ↦ (trees' h').flatMap LazyTree.vertices) =
        (fun h' ↦ if h' = h then ts'.flatMap LazyTree.vertices
          else (trees h').flatMap LazyTree.vertices) := by
      funext h'; dsimp only [trees']; split_ifs <;> simp
    rw [hfun]
    simpa using hperm_g
  have hvf' : ValidForest (insert f h u k).ret trees' := by
    refine ⟨fun h' ↦ ?_, ?_, ?_, ?_, ?_⟩
    · simp only [insert, s0, nodes₁, hins_eq]
      dsimp only [trees']
      by_cases hh' : h' = h
      · subst hh'
        simp only [↓reduceIte, updateHeap_self]
        refine ⟨hins_roots, hins_inc, hins_val, ?_⟩
        rw [hins_roots]
        exact hmin_spec
      · simp only [hh', ↓reduceIte, updateHeap_ne _ hh']
        have hvh' := hvf.validHeap h'
        refine ⟨hvh'.roots_eq, hvh'.strictInc, fun t ht ↦ ?_, hvh'.minRoot_spec⟩
        obtain ⟨hb, hr, hmh⟩ := hrep₁ h' t ht
        refine ⟨hb, hr.of_agree fun s hs ↦ hins_ag s fun hmem ↦ ?_, hmh⟩
        simp only [List.flatMap_cons, LazyTree.slots_mk, List.map_nil, List.flatten_nil,
          List.singleton_append, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · exact hs0_fresh s
            (List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ht⟩, hs⟩) heq
        · exact disjoint_of_nodup_flatMap hflat_h (List.mem_finRange h')
            (List.mem_finRange h) hh' (List.mem_flatMap.mpr ⟨t, ht, hs⟩) hmem'
    · refine hperm_slots.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, hvf.nodup_slots⟩)
      exact fun hm ↦ hs0_fresh s0 hm rfl
    · exact hperm_verts.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_fresh, hvf.nodup_vertices⟩)
    · intro s hs
      simp only [insert]
      rcases List.mem_cons.mp (hperm_slots.subset hs) with rfl | hs_old
      · dsimp only [s0]; omega
      · exact Nat.lt_succ_of_lt (hvf.slot_lt_nextSlot s hs_old)
    · intro u' s
      simp only [insert, s0, nodes₁, hins_eq]
      have hv_eq : (ins.ret.2 s).vertex = if s = s0 then u else (f.nodes s).vertex := by
        rw [hins_ve s]
        by_cases hs : s = s0 <;> simp [nodes₁, hs]
      rw [hv_eq]
      by_cases hu' : u' = u
      · subst hu'
        rw [updateLoc_self]
        constructor
        · rintro ⟨rfl⟩
          have hs0_in : s0 ∈ ((List.finRange n).flatMap trees').flatMap LazyTree.slots :=
            hperm_slots.symm.subset List.mem_cons_self
          obtain ⟨t, ht_all, hs0_t⟩ := List.mem_flatMap.mp hs0_in
          obtain ⟨h', _, ht'⟩ := List.mem_flatMap.mp ht_all
          exact ⟨h', t, ht', hs0_t, by simp [s0]⟩
        · rintro ⟨h', t, ht, hs_t, hvu⟩
          by_cases hs0 : s = s0
          · rw [hs0]
          · exfalso
            simp only [hs0, ↓reduceIte] at hvu
            have hs_in_all : s ∈ ((List.finRange n).flatMap trees').flatMap LazyTree.slots :=
              List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ht⟩, hs_t⟩
            have hs_old : s ∈ ((List.finRange n).flatMap trees).flatMap LazyTree.slots :=
              (List.mem_cons.mp (hperm_slots.subset hs_in_all)).resolve_left hs0
            obtain ⟨t₀, ht₀_all, hs_t₀⟩ := List.mem_flatMap.mp hs_old
            obtain ⟨h₀, _, ht₀⟩ := List.mem_flatMap.mp ht₀_all
            have hu_v := ((hvf.validHeap h₀).trees_valid t₀ ht₀).2.1.vertex_mem_of_mem_slots hs_t₀
            rw [hvu] at hu_v
            exact hu_fresh (List.mem_flatMap.mpr
              ⟨t₀, List.mem_flatMap.mpr ⟨h₀, List.mem_finRange h₀, ht₀⟩, hu_v⟩)
      · rw [updateLoc_ne _ hu', hvf.loc_iff u' s]
        constructor
        · rintro ⟨h', t, ht, hs_t, hvu⟩
          have hs_ne : s ≠ s0 := hs0_fresh s
            (List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ht⟩, hs_t⟩)
          have hs_in' : s ∈ ((List.finRange n).flatMap trees').flatMap LazyTree.slots :=
            hperm_slots.symm.subset (List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ht⟩, hs_t⟩))
          obtain ⟨t', ht'_all, hs_t'⟩ := List.mem_flatMap.mp hs_in'
          obtain ⟨h'', _, ht''⟩ := List.mem_flatMap.mp ht'_all
          exact ⟨h'', t', ht'', hs_t', by simp [hs_ne, hvu]⟩
        · rintro ⟨h', t', ht', hs_t', hvu⟩
          have hs_ne : s ≠ s0 := by
            rintro rfl
            simp only [↓reduceIte] at hvu
            exact hu' hvu.symm
          simp only [hs_ne, ↓reduceIte] at hvu
          have hs_old : s ∈ ((List.finRange n).flatMap trees).flatMap LazyTree.slots :=
            (List.mem_cons.mp (hperm_slots.subset
              (List.mem_flatMap.mpr ⟨t', List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ht'⟩,
                hs_t'⟩))).resolve_left hs_ne
          obtain ⟨t, ht_all, hs_t⟩ := List.mem_flatMap.mp hs_old
          obtain ⟨h₀, _, ht₀⟩ := List.mem_flatMap.mp ht_all
          exact ⟨h₀, t, ht₀, hs_t, hvu⟩
  have hts'_len : ts'.length ≤ Nat.log 2 n + 1 :=
    length_le_log_add_one_of_ordersStrictInc hins_inc fun t ht ↦
      hvf'.order_le_log (h := h) (by simp [trees', ht])
  have hlen_h : (trees h).length ≤ Nat.log 2 n + 1 := by
    have := hvf.roots_length_le h; rw [hvh.roots_eq, List.length_map] at this; exact this
  refine ⟨isValidForest_iff.mpr ⟨trees', hvf', fun h' u' ↦ ?_⟩, ?_⟩
  · by_cases hh' : h' = h
    · subst hh'
      by_cases hu' : u' = u
      · subst hu'
        simp only [and_self, ↓reduceIte]
        rw [hvf'.heapMap_eq_some_iff]
        have hmem_e : (u', k) ∈ ts'.flatMap (LazyTree.entries 0) :=
          hins_e.symm.subset (by simp [tc])
        obtain ⟨t, ht, huk⟩ := List.mem_flatMap.mp hmem_e
        exact ⟨t, by simp [trees', ht], huk⟩
      · simp only [hu', and_false, ↓reduceIte]
        cases hval : m h' u' with
        | none =>
          rw [hvf'.heapMap_eq_none_iff]
          intro t ht hu_t
          have hmem_v : u' ∈ ts'.flatMap LazyTree.vertices :=
            List.mem_flatMap.mpr ⟨t, by simpa [trees'] using ht, hu_t⟩
          have hmem_orig : u' ∈ (tc :: trees h').flatMap LazyTree.vertices := hins_v.subset hmem_v
          simp only [List.flatMap_cons, tc, LazyTree.vertices_mk, List.map_nil, List.flatten_nil,
            List.singleton_append, List.mem_cons, hu', false_or] at hmem_orig
          obtain ⟨t₀, ht₀, hu₀⟩ := List.mem_flatMap.mp hmem_orig
          exact (hvf.heapMap_eq_none_iff.mp ((hm h' u').trans hval)) t₀ ht₀ hu₀
        | some k' =>
          obtain ⟨t₀, ht₀, huk⟩ := hvf.heapMap_eq_some_iff.mp ((hm h' u').trans hval)
          rw [hvf'.heapMap_eq_some_iff]
          have hmem_e : (u', k') ∈ ts'.flatMap (LazyTree.entries 0) :=
            hins_e.symm.subset (by
              simp only [List.flatMap_cons, List.mem_append]
              exact Or.inr (List.mem_flatMap.mpr ⟨t₀, ht₀, huk⟩))
          obtain ⟨t, ht, huk'⟩ := List.mem_flatMap.mp hmem_e
          exact ⟨t, by simp [trees', ht], huk'⟩
    · simp only [hh', false_and, ↓reduceIte]
      rw [← hm h' u']
      exact heapMap_congr (by simp [trees', hh']) u'
  · simp only [insert, s0, nodes₁, hins_eq]
    rw [hins_roots]
    omega

end Papers.arxiv_2503_11526.BinomialHeap
