module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17327.FibTree
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Verified Fibonacci Heaps (`peek`, `meld`, `push`, `decreaseKey`, `pop`)

Fredman–Tarjan Fibonacci heap data structure (`main.tex:236-249`) built on
`Papers.arxiv_2504_17327.FibTree`, with explicit time and key-comparison cost accounting and
exact amortized potential proofs (`potential h = h.roots.length + 3 * h.numMarked`).

## Main definitions

* `Papers.arxiv_2504_17327.FibHeap`: a Fibonacci heap storing a root forest, cached minimum,
  and total element count.
* `Papers.arxiv_2504_17327.FibHeap.Valid`, `FibHeap.potential`, `FibHeap.entries`.
* `Papers.arxiv_2504_17327.FibHeap.peek`, `meld`, `push`, `decreaseKey`, `pop`.

## Main results

* `Papers.arxiv_2504_17327.FibHeap.meld_spec`: worst-case `O(1)` time, `≤ 1` comparison,
  `Δpotential = 0`.
* `Papers.arxiv_2504_17327.FibHeap.push_spec`: amortized `O(1)` time and `≤ 1` comparison.
* `Papers.arxiv_2504_17327.FibHeap.decreaseKey_spec`: amortized `O(1)` time and `≤ 2`
  comparisons.
* `Papers.arxiv_2504_17327.FibHeap.pop_spec`: amortized `O(1 + Nat.log 2 h.size)` time and
  comparisons.
-/

public section

namespace Papers.arxiv_2504_17327

universe u v

/-- A Fredman–Tarjan Fibonacci heap storing a root forest, cached minimum root, and total size. -/
structure FibHeap (α : Type u) (K : Type v) : Type (max u v) where
  /-- List of unmarked root trees. -/
  roots : List (FibTree α K)
  /-- Cached minimum `(elem, key)` among all roots (`none` iff empty). -/
  minRoot : Option (α × K)
  /-- Total number of elements stored in the heap. -/
  size : ℕ

namespace FibHeap

variable {α : Type u} {K : Type v}

/-- All `(elem, key)` entries in a Fibonacci heap. -/
def entries (h : FibHeap α K) : List (α × K) :=
  (h.roots.map FibTree.entries).flatten

/-- Total number of marked nodes in a Fibonacci heap. -/
def numMarked (h : FibHeap α K) : ℕ :=
  (h.roots.map FibTree.numMarked).sum

/-- Amortized potential function `Φ(h) = |roots| + 3 * numMarked`. -/
def potential (h : FibHeap α K) : ℕ :=
  h.roots.length + 3 * h.numMarked

/-- Structural validity invariant of a Fibonacci heap. -/
def Valid [LinearOrder K] (h : FibHeap α K) : Prop :=
  (∀ t ∈ h.roots, t.Valid ∧ t.marked = false) ∧
  h.size = (h.roots.map FibTree.size).sum ∧
  (h.entries.map Prod.fst).Nodup ∧
  (h.roots = [] → h.minRoot = none) ∧
  (h.roots ≠ [] →
    ∃ p, h.minRoot = some p ∧
      p ∈ h.roots.map (fun t ↦ (t.elem, t.key)) ∧
      ∀ t ∈ h.roots, p.2 ≤ t.key)

/-- In a valid heap, `h.minRoot = none` iff `h.size = 0`. -/
theorem Valid.minRoot_eq_none_iff [LinearOrder K] {h : FibHeap α K} (hv : h.Valid) :
    h.minRoot = none ↔ h.size = 0 := by
  obtain ⟨_, hsz, _, hnil, hcons⟩ := hv
  cases hr : h.roots with
  | nil => simp [hnil hr, hsz, hr]
  | cons t ts =>
    obtain ⟨p, hp, _, _⟩ := hcons (by simp [hr])
    have htpos := t.size_pos
    rw [hp, hsz, hr]
    simp only [reduceCtorEq, List.map_cons, List.sum_cons, false_iff]
    omega

/-- In a valid heap, `h.entries.length = h.size`. -/
theorem Valid.length_entries [LinearOrder K] {h : FibHeap α K} (hv : h.Valid) :
    h.entries.length = h.size := by
  rw [hv.2.1, entries, List.length_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  exact t.length_entries

/-- In a valid heap, stored element keys are pairwise distinct. -/
theorem Valid.nodup_fst [LinearOrder K] {h : FibHeap α K} (hv : h.Valid) :
    (h.entries.map Prod.fst).Nodup :=
  hv.2.2.1

/-- In a valid heap, the cached minimum key is at most every key stored in the heap. -/
theorem Valid.minRoot_le_of_mem [LinearOrder K] {h : FibHeap α K} (hv : h.Valid)
    {p q : α × K} (hmin : h.minRoot = some p) (hq : q ∈ h.entries) : p.2 ≤ q.2 := by
  obtain ⟨hroots, _, _, hnil, hcons⟩ := hv
  have hne : h.roots ≠ [] := by
    intro h0
    rw [hnil h0] at hmin
    cases hmin
  obtain ⟨p', hp', _, hle⟩ := hcons hne
  rw [hp'] at hmin
  injection hmin with hpeq
  subst hpeq
  rw [entries, List.mem_flatten] at hq
  obtain ⟨l, hl, hql⟩ := hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
  exact (hle t ht).trans ((hroots t ht).1.heapOrdered.key_le_of_mem_entries hql)

/-- In a valid heap, the cached minimum pair belongs to `h.entries`. -/
theorem Valid.minRoot_mem_entries [LinearOrder K] {h : FibHeap α K} (hv : h.Valid)
    {p : α × K} (hmin : h.minRoot = some p) : p ∈ h.entries := by
  obtain ⟨_, _, _, hnil, hcons⟩ := hv
  have hne : h.roots ≠ [] := by
    intro h0
    rw [hnil h0] at hmin
    cases hmin
  obtain ⟨p', hp', hmem, _⟩ := hcons hne
  rw [hp'] at hmin
  injection hmin with hpeq
  subst hpeq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
  exact List.mem_flatten.mpr ⟨t.entries, List.mem_map.mpr ⟨t, ht, rfl⟩, t.root_mem_entries⟩

/-- Empty Fibonacci heap (`potential = 0`). -/
def empty : FibHeap α K :=
  ⟨[], none, 0⟩

theorem empty_valid [LinearOrder K] : (empty : FibHeap α K).Valid :=
  ⟨(fun _ h ↦ by cases h), rfl, by simp [empty, entries], fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩

@[simp]
theorem potential_empty : (empty : FibHeap α K).potential = 0 := by rfl

@[simp]
theorem size_empty : (empty : FibHeap α K).size = 0 := by rfl

@[simp]
theorem entries_empty : (empty : FibHeap α K).entries = [] := by rfl

/-- Singleton Fibonacci heap (`potential = 1`). -/
def singleton (x : α) (k : K) : FibHeap α K :=
  ⟨[.node x k false []], some (x, k), 1⟩

theorem singleton_valid [LinearOrder K] (x : α) (k : K) : (singleton x k).Valid := by
  refine ⟨?_, ?_, ?_, (fun h ↦ by cases h), fun _ ↦ ?_⟩
  · intro t ht
    simp only [singleton, List.mem_singleton] at ht
    subst ht
    exact ⟨FibTree.Valid.singleton x k false, FibTree.marked_node _ _ _ _⟩
  · simp [singleton, FibTree.size_node]
  · simp [singleton, entries, FibTree.entries_node]
  · refine ⟨(x, k), rfl, by simp [singleton], fun t ht ↦ ?_⟩
    simp only [singleton, List.mem_singleton] at ht
    subst ht
    simp [FibTree.key_node]

@[simp]
theorem potential_singleton (x : α) (k : K) : (singleton x k).potential = 1 := by
  simp [potential, numMarked, singleton, FibTree.numMarked_node]

@[simp]
theorem size_singleton (x : α) (k : K) : (singleton x k).size = 1 := by rfl

@[simp]
theorem entries_singleton (x : α) (k : K) : (singleton x k).entries = [(x, k)] := by
  simp [entries, singleton, FibTree.entries_node]

/-- `Peek()`: return the minimum `(elem, key)` pair in worst-case `O(1)` time
and `0` comparisons. -/
def peek (h : FibHeap α K) : Option (α × K) :=
  h.minRoot

/-- `Meld(h₁, h₂)`: merge two disjoint Fibonacci heaps in worst-case `O(1)` time and at most `1`
comparison. Returns `(mergedHeap, timeCost, compCost)`. -/
def meld [LinearOrder K] (h₁ h₂ : FibHeap α K) : FibHeap α K × ℕ × ℕ :=
  let (m, comps) :=
    match h₁.minRoot, h₂.minRoot with
    | none, m₂ => (m₂, 0)
    | m₁, none => (m₁, 0)
    | some p₁, some p₂ =>
      if p₁.2 ≤ p₂.2 then (some p₁, 1) else (some p₂, 1)
  (⟨h₁.roots ++ h₂.roots, m, h₁.size + h₂.size⟩, 1, comps)

/-- Correctness, validity, and exact `O(1)` worst-case cost of `meld`. -/
theorem meld_spec [LinearOrder K] {h₁ h₂ : FibHeap α K}
    (hv₁ : h₁.Valid) (hv₂ : h₂.Valid)
    (hdisj : ∀ a ∈ h₁.entries.map Prod.fst, a ∉ h₂.entries.map Prod.fst) :
    let res := meld h₁ h₂
    res.1.Valid ∧
    res.1.entries = h₁.entries ++ h₂.entries ∧
    res.1.size = h₁.size + h₂.size ∧
    res.1.potential = h₁.potential + h₂.potential ∧
    res.2.1 = 1 ∧ res.2.2 ≤ 1 := by
  obtain ⟨hr₁, hsz₁, hnd₁, hnil₁, hcons₁⟩ := hv₁
  obtain ⟨hr₂, hsz₂, hnd₂, hnil₂, hcons₂⟩ := hv₂
  have hent : ((h₁.roots ++ h₂.roots).map FibTree.entries).flatten = h₁.entries ++ h₂.entries := by
    simp [entries]
  have hnd : (((h₁.roots ++ h₂.roots).map FibTree.entries).flatten.map Prod.fst).Nodup := by
    rw [hent, List.map_append]
    exact List.nodup_append.mpr ⟨hnd₁, hnd₂, fun a ha b hb hab ↦ hdisj a ha (hab ▸ hb)⟩
  have hpot : (h₁.roots ++ h₂.roots).length +
      3 * ((h₁.roots ++ h₂.roots).map FibTree.numMarked).sum =
      h₁.potential + h₂.potential := by
    simp only [potential, numMarked, List.length_append, List.map_append, List.sum_append]
    omega
  unfold meld
  cases hm₁ : h₁.minRoot with
  | none =>
    have hr₁_nil : h₁.roots = [] := by
      by_contra hne
      obtain ⟨p, hp, _, _⟩ := hcons₁ hne
      rw [hm₁] at hp; cases hp
    refine ⟨⟨?_, ?_, hnd, ?_, ?_⟩, hent, rfl, hpot, rfl, Nat.zero_le 1⟩
    · intro t ht; rw [hr₁_nil, List.nil_append] at ht; exact hr₂ t ht
    · simp [hsz₁, hsz₂]
    · intro h0; rw [hr₁_nil, List.nil_append] at h0; exact hnil₂ h0
    · intro hne
      simp only [hr₁_nil, List.nil_append] at hne ⊢
      exact hcons₂ hne
  | some p₁ =>
    cases hm₂ : h₂.minRoot with
    | none =>
      have hr₂_nil : h₂.roots = [] := by
        by_contra hne
        obtain ⟨p, hp, _, _⟩ := hcons₂ hne
        rw [hm₂] at hp; cases hp
      refine ⟨⟨?_, ?_, hnd, ?_, ?_⟩, hent, rfl, hpot, rfl, Nat.zero_le 1⟩
      · intro t ht; rw [hr₂_nil, List.append_nil] at ht; exact hr₁ t ht
      · simp [hsz₁, hsz₂]
      · intro h0; rw [hr₂_nil, List.append_nil] at h0; rw [hnil₁ h0] at hm₁; cases hm₁
      · intro hne
        simp only [hr₂_nil, List.append_nil] at hne ⊢
        obtain ⟨p, hp, hpmem, hple⟩ := hcons₁ hne
        rw [hm₁] at hp
        exact ⟨p, hp, hpmem, hple⟩
    | some p₂ =>
      have hne₁ : h₁.roots ≠ [] := fun h0 ↦ by rw [hnil₁ h0] at hm₁; cases hm₁
      have hne₂ : h₂.roots ≠ [] := fun h0 ↦ by rw [hnil₂ h0] at hm₂; cases hm₂
      obtain ⟨q₁, hq₁, hmem₁, hle₁⟩ := hcons₁ hne₁
      obtain ⟨q₂, hq₂, hmem₂, hle₂⟩ := hcons₂ hne₂
      rw [hm₁] at hq₁; injection hq₁ with heq₁; subst heq₁
      rw [hm₂] at hq₂; injection hq₂ with heq₂; subst heq₂
      dsimp only
      by_cases hle : p₁.2 ≤ p₂.2
      · rw [ite_eq_left hle]
        refine ⟨⟨?_, ?_, hnd, ?_, ?_⟩, hent, rfl, hpot, rfl, le_rfl⟩
        · intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact hr₁ t ht
          · exact hr₂ t ht
        · simp [hsz₁, hsz₂]
        · intro h0; exfalso; exact hne₁ (List.append_eq_nil_iff.mp h0).1
        · intro _
          refine ⟨p₁, rfl, by simp [hmem₁], fun t ht ↦ ?_⟩
          rcases List.mem_append.mp ht with ht | ht
          · exact hle₁ t ht
          · exact hle.trans (hle₂ t ht)
      · rw [ite_eq_right hle]
        have hle' : p₂.2 ≤ p₁.2 := le_of_not_ge hle
        refine ⟨⟨?_, ?_, hnd, ?_, ?_⟩, hent, rfl, hpot, rfl, le_rfl⟩
        · intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact hr₁ t ht
          · exact hr₂ t ht
        · simp [hsz₁, hsz₂]
        · intro h0; exfalso; exact hne₁ (List.append_eq_nil_iff.mp h0).1
        · intro _
          refine ⟨p₂, rfl, by simp [hmem₂], fun t ht ↦ ?_⟩
          rcases List.mem_append.mp ht with ht | ht
          · exact hle'.trans (hle₁ t ht)
          · exact hle₂ t ht

/-- `Push(x, k)`: insert a fresh element `x` with key `k` in amortized `O(1)` time and `≤ 1`
comparison. -/
def push [LinearOrder K] (h : FibHeap α K) (x : α) (k : K) : FibHeap α K × ℕ × ℕ :=
  meld (singleton x k) h

theorem push_spec [LinearOrder K] {h : FibHeap α K} (hv : h.Valid) {x : α} {k : K}
    (hfresh : x ∉ h.entries.map Prod.fst) :
    let res := push h x k
    res.1.Valid ∧
    res.1.entries = (x, k) :: h.entries ∧
    res.1.size = h.size + 1 ∧
    res.1.potential = h.potential + 1 ∧
    res.2.1 = 1 ∧ res.2.2 ≤ 1 := by
  have hdisj : ∀ a ∈ (singleton x k).entries.map Prod.fst, a ∉ h.entries.map Prod.fst := by
    intro a ha
    simp only [entries_singleton, List.map_cons, List.map_nil, List.mem_singleton] at ha
    exact ha ▸ hfresh
  obtain ⟨hv', hent, hsz, hpot, ht, hc⟩ := meld_spec (singleton_valid x k) hv hdisj
  unfold push
  refine ⟨hv', by simpa [entries_singleton] using hent, by simpa [Nat.add_comm] using hsz,
    by simpa [Nat.add_comm] using hpot, ht, hc⟩

/-- Helper: in a list of `(α × K)` pairs with unique first components, equal first components
imply equal second components. -/
private theorem eq_snd_of_nodup_fst {l : List (α × K)} (hnd : (l.map Prod.fst).Nodup)
    {x : α} {k₁ k₂ : K} (h₁ : (x, k₁) ∈ l) (h₂ : (x, k₂) ∈ l) : k₁ = k₂ := by
  induction l with
  | nil => cases h₁
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁
    · rcases h₂ with h₂ | h₂
      · exact (Prod.mk.inj h₂).2.symm
      · exact (hnd.1 (List.mem_map.mpr ⟨(x, k₂), h₂, rfl⟩)).elim
    · rcases h₂ with rfl | h₂
      · exact (hnd.1 (List.mem_map.mpr ⟨(x, k₁), h₁, rfl⟩)).elim
      · exact ih hnd.2 h₁ h₂

/-- `DecreaseKey(x, newKey)`: lower the key of `x ∈ h` to `newKey ≤ oldKey` with cascading cuts,
in amortized `O(1)` time and `≤ 2` comparisons. Returns `(updatedHeap, timeCost, compCost)`. -/
def decreaseKey [DecidableEq α] [LinearOrder K] (h : FibHeap α K) (x : α) (newKey : K) :
    FibHeap α K × ℕ × ℕ :=
  let res := decreaseInForest x newKey h.roots
  let rs' := res.2 ++ res.1
  let m' :=
    match h.minRoot with
    | none => none
    | some (e₀, k₀) =>
      if newKey < k₀ then some (x, newKey)
      else if e₀ = x then some (x, newKey)
      else some (e₀, k₀)
  (⟨rs', m', h.size⟩, 1 + res.2.length, 2)

theorem decreaseKey_spec [DecidableEq α] [LinearOrder K] {h : FibHeap α K} (hv : h.Valid)
    {x : α} {oldKey newKey : K} (hx : (x, oldKey) ∈ h.entries) (hle : newKey ≤ oldKey) :
    let res := decreaseKey h x newKey
    res.1.Valid ∧
    res.1.entries.Perm (updateEntries x newKey h.entries) ∧
    res.1.size = h.size ∧
    res.2.1 + res.1.potential ≤ h.potential + 6 ∧
    res.2.2 ≤ 2 := by
  obtain ⟨hr_v, hsz, hnd, hnil, hcons⟩ := hv
  have hdec : ∀ k', (x, k') ∈ (h.roots.map FibTree.entries).flatten → newKey ≤ k' := fun k' hk' ↦
    (eq_snd_of_nodup_fst hnd hk' hx) ▸ hle
  obtain ⟨hv', hsz', hlen', hpot', hent', hroot', hmin'⟩ :=
    decreaseInForest_spec x newKey h.roots hr_v hnd hdec
  have hne : h.roots ≠ [] := by
    intro h0
    simp [entries, h0] at hx
  obtain ⟨⟨e₀, k₀⟩, hm_eq, hmem₀, _⟩ := hcons hne
  have hk0_all : ∀ p ∈ h.entries, k₀ ≤ p.2 := fun p hp ↦
    Valid.minRoot_le_of_mem ⟨hr_v, hsz, hnd, hnil, hcons⟩ hm_eq hp
  have hx_fst : x ∈ (h.roots.map FibTree.entries).flatten.map Prod.fst :=
    List.mem_map.mpr ⟨(x, oldKey), hx, rfl⟩
  have hnd' : ((((decreaseInForest x newKey h.roots).2 ++
      (decreaseInForest x newKey h.roots).1).map FibTree.entries).flatten.map Prod.fst).Nodup := by
    have hperm_fst := hent'.map Prod.fst
    rw [map_fst_updateEntries] at hperm_fst
    exact hperm_fst.nodup_iff.mpr hnd
  have hall_ge : ∀ (t : FibTree α K), t ∈ (decreaseInForest x newKey h.roots).2 ++
      (decreaseInForest x newKey h.roots).1 →
      ∀ mval : K, mval ≤ newKey → mval ≤ k₀ → mval ≤ t.key := by
    intro t ht mval hm_nk hm_k0
    have ht_ent : (t.elem, t.key) ∈
        (((decreaseInForest x newKey h.roots).2 ++
          (decreaseInForest x newKey h.roots).1).map FibTree.entries).flatten :=
      List.mem_flatten.mpr ⟨t.entries, List.mem_map.mpr ⟨t, ht, rfl⟩, t.root_mem_entries⟩
    have ht_upd : (t.elem, t.key) ∈ updateEntries x newKey (h.roots.map FibTree.entries).flatten :=
      hent'.subset ht_ent
    obtain ⟨q, hq, ⟨_, hqeq⟩ | ⟨_, hqeq⟩⟩ := mem_updateEntries_elim ht_upd
    · have hk : t.key = newKey := (Prod.mk.inj hqeq).2
      exact hk ▸ hm_nk
    · have hk : t.key = q.2 := (Prod.mk.inj hqeq).2
      exact hk ▸ hm_k0.trans (hk0_all q hq)
  unfold decreaseKey
  dsimp only
  rw [hm_eq]
  refine ⟨⟨hv', hsz.trans hsz'.symm, hnd', ?_, ?_⟩, hent', rfl, ?_, le_rfl⟩
  · intro h0
    exfalso
    dsimp only at h0
    rw [h0] at hlen'
    simp only [List.length_nil] at hlen'
    exact hne (List.eq_nil_of_length_eq_zero (by omega))
  · intro _
    dsimp only
    split_ifs with hlt heq0
    · refine ⟨(x, newKey), rfl, hmin' k₀ hk0_all hx_fst hlt, fun t ht ↦ ?_⟩
      exact hall_ge t ht newKey le_rfl hlt.le
    · have hk_eq : newKey = k₀ := by
        have h1 : k₀ ≤ newKey := le_of_not_gt hlt
        have hx_in : (e₀, k₀) ∈ h.entries :=
          Valid.minRoot_mem_entries ⟨hr_v, hsz, hnd, hnil, hcons⟩ hm_eq
        have h2 : oldKey = k₀ := eq_snd_of_nodup_fst hnd hx (heq0 ▸ hx_in)
        exact le_antisymm (h2 ▸ hle) h1
      refine ⟨(x, newKey), rfl, ?_, fun t ht ↦ hall_ge t ht newKey le_rfl hk_eq.le⟩
      exact heq0 ▸ (hroot' e₀ k₀ hmem₀).2 heq0
    · have hge : k₀ ≤ newKey := le_of_not_gt hlt
      refine ⟨(e₀, k₀), rfl, (hroot' e₀ k₀ hmem₀).1 heq0, fun t ht ↦ ?_⟩
      exact hall_ge t ht k₀ hge le_rfl
  · simp only [potential, numMarked] at hpot' ⊢
    omega

/-- Helper: extract a tree of minimum root key from a nonempty list of trees. -/
private def extractMinTree [LinearOrder K] :
    List (FibTree α K) → Option (FibTree α K × List (FibTree α K))
  | [] => none
  | [t] => some (t, [])
  | t :: rest =>
    match extractMinTree rest with
    | none => some (t, [])
    | some (m, others) =>
      if t.key ≤ m.key then some (t, m :: others)
      else some (m, t :: others)

private theorem extractMinTree_spec [LinearOrder K] {rs : List (FibTree α K)} (hne : rs ≠ []) :
    ∃ r others, extractMinTree rs = some (r, others) ∧
      rs.Perm (r :: others) ∧ ∀ t ∈ rs, r.key ≤ t.key := by
  induction rs with
  | nil => exact (hne rfl).elim
  | cons t rest ih =>
    cases rest with
    | nil =>
      exact ⟨t, [], rfl, List.Perm.refl _, fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact le_rfl⟩
    | cons u us =>
      obtain ⟨m, others, hrec, hperm, hle⟩ := ih (by simp)
      simp only [extractMinTree, hrec]
      split_ifs with htm
      · refine ⟨t, m :: others, rfl, List.Perm.cons t hperm, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact htm.trans (hle x hx)
      · have hmt : m.key ≤ t.key := le_of_not_ge htm
        refine ⟨m, t :: others, rfl, (List.Perm.cons t hperm).trans (List.Perm.swap m t others),
          fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hmt
        · exact hle x hx

/-- Helper: compute cached minimum root of a root list. -/
private def minOfRoots [LinearOrder K] : List (FibTree α K) → Option (α × K)
  | [] => none
  | t :: rest =>
    match minOfRoots rest with
    | none => some (t.elem, t.key)
    | some p => if t.key ≤ p.2 then some (t.elem, t.key) else some p

private theorem minOfRoots_spec [LinearOrder K] (rs : List (FibTree α K)) :
    (rs = [] → minOfRoots rs = none) ∧
    (rs ≠ [] → ∃ p, minOfRoots rs = some p ∧
      p ∈ rs.map (fun t ↦ (t.elem, t.key)) ∧ ∀ t ∈ rs, p.2 ≤ t.key) := by
  induction rs with
  | nil => exact ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
  | cons t rest ih =>
    refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_⟩
    cases rest with
    | nil =>
      refine ⟨(t.elem, t.key), rfl, by simp, fun u hu ↦ ?_⟩
      simp only [List.mem_singleton] at hu; subst hu; exact le_rfl
    | cons u us =>
      obtain ⟨p, hp, hpmem, hple⟩ := ih.2 (by simp)
      rw [minOfRoots, hp]
      dsimp only
      split_ifs with hle
      · refine ⟨(t.elem, t.key), rfl, by simp, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact hle.trans (hple x hx)
      · have hle' : p.2 ≤ t.key := le_of_not_ge hle
        refine ⟨p, rfl, List.mem_cons_of_mem _ hpmem, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hle'
        · exact hple x hx

/-- `Pop()`: remove and return a minimum-key element from the Fibonacci heap, consolidating the
remaining roots by degree. Returns `(poppedPair?, updatedHeap, timeCost, compCost)`. -/
def pop [LinearOrder K] (h : FibHeap α K) :
    Option (α × K) × FibHeap α K × ℕ × ℕ :=
  match extractMinTree h.roots with
  | none => (none, h, 1, 0)
  | some (r, others) =>
    let work := r.children.map FibTree.unmark ++ others
    let (finalRoots, links) := consolidateList [] work
    let m' := minOfRoots finalRoots
    let timeCost := 1 + r.degree + links + finalRoots.length
    let compCost := links + finalRoots.length
    (some (r.elem, r.key), ⟨finalRoots, m', h.size - 1⟩, timeCost, compCost)

/-- Full correctness, validity, and amortized `O(1 + Nat.log 2 h.size)` time & comparison bounds
for `FibHeap.pop`. -/
theorem pop_spec [LinearOrder K] {h : FibHeap α K} (hv : h.Valid) (hne : 0 < h.size) :
    let res := pop h
    ∃ p : α × K,
      res.1 = some p ∧
      p ∈ h.entries ∧
      (∀ q ∈ h.entries, p.2 ≤ q.2) ∧
      res.2.1.Valid ∧
      h.entries.Perm (p :: res.2.1.entries) ∧
      res.2.1.size + 1 = h.size ∧
      res.2.2.1 + res.2.1.potential ≤ h.potential + 6 * Nat.log 2 h.size + 4 ∧
      res.2.2.2 + res.2.1.potential ≤ h.potential + 4 * Nat.log 2 h.size + 3 := by
  obtain ⟨hr_v, hsz, hnd, hnil, hcons⟩ := hv
  have hr_ne : h.roots ≠ [] := by
    intro h0
    rw [h0] at hsz
    simp at hsz
    omega
  obtain ⟨r, others, hextr, hperm, hr_min⟩ := extractMinTree_spec hr_ne
  have hr_mem : r ∈ h.roots := hperm.symm.subset List.mem_cons_self
  have hr_valid : r.Valid ∧ r.marked = false := hr_v r hr_mem
  have hoth_valid : ∀ u ∈ others, u.Valid ∧ u.marked = false :=
    fun u hu ↦ hr_v u (hperm.symm.subset (List.mem_cons_of_mem r hu))
  let work := r.children.map FibTree.unmark ++ others
  have hwork_valid : ∀ u ∈ work, u.Valid ∧ u.marked = false := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
      exact ⟨(hr_valid.1.children_valid hc).unmark, FibTree.marked_unmark c⟩
    · exact hoth_valid u hu
  obtain ⟨hlen_c, hnd_deg, hv_c, hsz_c, hmk_c, hent_c⟩ :=
    consolidateList_spec (tbl := []) (ts := work) List.nodup_nil (fun _ h ↦ by cases h) hwork_valid
  rcases hconsRes : consolidateList [] work with ⟨finalRoots, links⟩
  simp only [hconsRes] at hlen_c hnd_deg hv_c hsz_c hmk_c hent_c
  have hr_sz_sum : (h.roots.map FibTree.size).sum =
      r.size + (others.map FibTree.size).sum := by
    simpa using (hperm.map FibTree.size).sum_eq
  have hr_mk_sum : (h.roots.map FibTree.numMarked).sum =
      r.numMarked + (others.map FibTree.numMarked).sum := by
    simpa using (hperm.map FibTree.numMarked).sum_eq
  have hr_len : h.roots.length = others.length + 1 := by
    simpa using hperm.length_eq
  have hwork_sz : (work.map FibTree.size).sum + 1 = h.size := by
    cases r with
    | node e k m cs =>
      simp only [work, FibTree.children_node, List.map_append, List.sum_append, List.map_map]
      have hmap : cs.map (FibTree.size ∘ FibTree.unmark) = cs.map FibTree.size := by
        refine List.map_congr_left fun c _ ↦ FibTree.size_unmark c
      rw [hmap, hsz, hr_sz_sum, FibTree.size_node]
      omega
  have hwork_mk : (work.map FibTree.numMarked).sum ≤ (h.roots.map FibTree.numMarked).sum := by
    cases r with
    | node e k m cs =>
      simp only [work, FibTree.children_node, List.map_append, List.sum_append, List.map_map]
      have hsum_le : (cs.map (FibTree.numMarked ∘ FibTree.unmark)).sum ≤
          (cs.map FibTree.numMarked).sum := by
        clear * -
        induction cs with
        | nil => simp
        | cons c rest ih =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons]
          have := c.numMarked_unmark_le
          omega
      rw [hr_mk_sum, FibTree.numMarked_node]
      cases m <;> simp <;> omega
  have hwork_ent : h.entries.Perm ((r.elem, r.key) :: (work.map FibTree.entries).flatten) := by
    have h1 : h.entries.Perm (r.entries ++ (others.map FibTree.entries).flatten) := by
      simpa [entries] using (hperm.map FibTree.entries).flatten
    cases r with
    | node e k m cs =>
      rw [FibTree.entries_node, List.cons_append] at h1
      have hmap : (cs.map FibTree.unmark).map FibTree.entries = cs.map FibTree.entries := by
        rw [List.map_map]
        refine List.map_congr_left fun c _ ↦ FibTree.entries_unmark c
      simpa [work, hmap] using h1
  have hfinal_ent :
      h.entries.Perm ((r.elem, r.key) :: (finalRoots.map FibTree.entries).flatten) := by
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hent_c
    exact hwork_ent.trans (List.Perm.cons _ hent_c.symm)
  have hfinal_nd : (((finalRoots.map FibTree.entries).flatten).map Prod.fst).Nodup := by
    have h1 : (h.entries.map Prod.fst).Perm
        (r.elem :: ((finalRoots.map FibTree.entries).flatten).map Prod.fst) := by
      simpa using hfinal_ent.map Prod.fst
    exact (List.nodup_cons.mp (h1.nodup_iff.mp hnd)).2
  have hfinal_sz : (finalRoots.map FibTree.size).sum = h.size - 1 := by
    simp only [List.map_nil, List.sum_nil, zero_add] at hsz_c
    omega
  have hr_deg_le : r.degree ≤ 2 * Nat.log 2 h.size + 1 :=
    FibTree.degree_le_two_log hr_valid.1.rankValid (by omega)
  have hfinal_deg_le : ∀ u ∈ finalRoots, u.degree ≤ 2 * Nat.log 2 h.size + 1 := by
    intro u hu
    have hu_sz : u.size ≤ h.size := by
      have h1 : u.size ≤ (finalRoots.map FibTree.size).sum :=
        FibTree.nat_mem_le_sum (List.mem_map.mpr ⟨u, hu, rfl⟩)
      omega
    exact FibTree.degree_le_two_log (hv_c u hu).1.rankValid hu_sz
  have hfinal_len_le : finalRoots.length ≤ 2 * Nat.log 2 h.size + 2 := by
    have hle := length_le_of_nodup_lt hnd_deg (B := 2 * Nat.log 2 h.size + 1) (by
      intro d hd
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
      exact hfinal_deg_le u hu)
    simpa using hle
  have hwork_len : work.length = r.degree + others.length := by
    simp [work, FibTree.degree_eq_children_length]
  have hcons_len_id : finalRoots.length + links = r.degree + others.length := by
    simp only [List.length_nil, zero_add] at hlen_c
    omega
  have hmin_spec := minOfRoots_spec finalRoots
  unfold pop
  dsimp only
  rw [hextr]
  dsimp only
  rw [show consolidateList [] (r.children.map FibTree.unmark ++ others) = (finalRoots, links) from
    hconsRes]
  change ∃ p : α × K,
    some (r.elem, r.key) = some p ∧
    p ∈ h.entries ∧
    (∀ q ∈ h.entries, p.2 ≤ q.2) ∧
    (⟨finalRoots, minOfRoots finalRoots, h.size - 1⟩ : FibHeap α K).Valid ∧
    h.entries.Perm (p :: (⟨finalRoots, minOfRoots finalRoots, h.size - 1⟩ : FibHeap α K).entries) ∧
    (⟨finalRoots, minOfRoots finalRoots, h.size - 1⟩ : FibHeap α K).size + 1 = h.size ∧
    (1 + r.degree + links + finalRoots.length) +
      (⟨finalRoots, minOfRoots finalRoots, h.size - 1⟩ : FibHeap α K).potential ≤
      h.potential + 6 * Nat.log 2 h.size + 4 ∧
    (links + finalRoots.length) +
      (⟨finalRoots, minOfRoots finalRoots, h.size - 1⟩ : FibHeap α K).potential ≤
      h.potential + 4 * Nat.log 2 h.size + 3
  refine ⟨(r.elem, r.key), rfl, hfinal_ent.symm.subset List.mem_cons_self, ?_, ?_, hfinal_ent,
    by dsimp only; omega, ?_, ?_⟩
  · intro q hq
    rw [entries, List.mem_flatten] at hq
    obtain ⟨l, hl, hql⟩ := hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    exact (hr_min t ht).trans ((hr_v t ht).1.heapOrdered.key_le_of_mem_entries hql)
  · exact ⟨hv_c, hfinal_sz.symm, hfinal_nd, hmin_spec.1, hmin_spec.2⟩
  · simp only [potential, numMarked, List.map_nil, List.sum_nil, zero_add] at hmk_c ⊢
    omega
  · simp only [potential, numMarked, List.map_nil, List.sum_nil, zero_add] at hmk_c ⊢
    omega

end FibHeap

end Papers.arxiv_2504_17327
