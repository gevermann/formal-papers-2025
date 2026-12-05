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

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Fibonacci Trees, Degree Consolidation, and Cascading Cuts

Core tree-level machinery for our verified Fredman–Tarjan Fibonacci heap
(`Papers.arxiv_2504_17327.FibonacciHeap`), supporting the timestamp-optimal heap construction
in Section 3 of *Simpler Universally Optimal Dijkstra* (`arXiv:2504.17327`).

## Main definitions

* `Papers.arxiv_2504_17327.FibTree`: heap-ordered rose trees carrying elements, keys,
  cascading-cut marks, and reverse-chronological child lists.
* `Papers.arxiv_2504_17327.FibTree.Valid`: heap-order and Fredman–Tarjan rank invariants.
* `Papers.arxiv_2504_17327.consolidateList`: distinct-degree consolidation of a root forest.
* `Papers.arxiv_2504_17327.decreaseInForest`: key decrease with cascading cuts across a forest.

## Main results

* `Papers.arxiv_2504_17327.FibTree.fib_le_size` and `degree_le_two_log`: Fredman–Tarjan
  Fibonacci lower bound on subtree size, giving `t.degree ≤ 2 * Nat.log 2 N + 1`.
* `Papers.arxiv_2504_17327.consolidateList_spec`: link conservation, degree distinctness, and
  validity preservation of consolidation.
* `Papers.arxiv_2504_17327.decreaseInForest_spec`: validity, entry-multiset update, and
  `O(1)` amortized potential bound for cascading cuts.
-/

public section

namespace Papers.arxiv_2504_17327

universe u v

/-- A rose tree node in a Fibonacci heap storing an element, key, mark bit, and
reverse-chronological child list (newest linked child at the head). -/
inductive FibTree (α : Type u) (K : Type v) : Type (max u v)
  | node (elem : α) (key : K) (marked : Bool) (children : List (FibTree α K)) : FibTree α K

namespace FibTree

variable {α : Type u} {K : Type v}

/-- Element stored at the root of a `FibTree`. -/
def elem : FibTree α K → α
  | .node e _ _ _ => e

/-- Key stored at the root of a `FibTree`. -/
def key : FibTree α K → K
  | .node _ k _ _ => k

/-- Cascading-cut mark bit at the root of a `FibTree`. -/
def marked : FibTree α K → Bool
  | .node _ _ m _ => m

/-- Reverse-chronological list of children of the root. -/
def children : FibTree α K → List (FibTree α K)
  | .node _ _ _ cs => cs

/-- Number of children (degree) of the root. -/
def degree (t : FibTree α K) : ℕ :=
  t.children.length

/-- Total number of nodes in a `FibTree`. -/
def size : FibTree α K → ℕ
  | .node _ _ _ cs => 1 + (cs.attach.map (fun ⟨c, _⟩ ↦ c.size)).sum

/-- Number of marked nodes in a `FibTree`. -/
def numMarked : FibTree α K → ℕ
  | .node _ _ m cs =>
    (if m then 1 else 0) + (cs.attach.map (fun ⟨c, _⟩ ↦ c.numMarked)).sum

/-- List of all `(elem, key)` entries in a `FibTree`. -/
def entries : FibTree α K → List (α × K)
  | .node e k _ cs => (e, k) :: (cs.attach.map (fun ⟨c, _⟩ ↦ c.entries)).flatten

/-- Clear the mark bit at the root of a `FibTree`. -/
def unmark : FibTree α K → FibTree α K
  | .node e k _ cs => .node e k false cs

@[simp]
theorem elem_node (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).elem = e := by rfl

@[simp]
theorem key_node (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).key = k := by rfl

@[simp]
theorem marked_node (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).marked = m := by rfl

@[simp]
theorem children_node (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).children = cs := by rfl

@[simp]
theorem degree_node (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).degree = cs.length := by rfl

theorem degree_eq_children_length (t : FibTree α K) :
    t.degree = t.children.length := by rfl

theorem size_node (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).size = 1 + (cs.map FibTree.size).sum := by
  unfold size
  congr 1
  simp

theorem numMarked_node (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).numMarked =
      (if m then 1 else 0) + (cs.map FibTree.numMarked).sum := by
  unfold numMarked
  congr 1
  simp

theorem entries_node (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).entries = (e, k) :: (cs.map FibTree.entries).flatten := by
  unfold entries
  congr 1
  simp

@[simp]
theorem size_pos (t : FibTree α K) : 1 ≤ t.size := by
  cases t with
  | node e k m cs => rw [size_node]; omega

@[simp]
theorem elem_unmark (t : FibTree α K) : t.unmark.elem = t.elem := by
  cases t; rfl

@[simp]
theorem key_unmark (t : FibTree α K) : t.unmark.key = t.key := by
  cases t; rfl

@[simp]
theorem marked_unmark (t : FibTree α K) : t.unmark.marked = false := by
  cases t; rfl

@[simp]
theorem children_unmark (t : FibTree α K) : t.unmark.children = t.children := by
  cases t; rfl

@[simp]
theorem degree_unmark (t : FibTree α K) : t.unmark.degree = t.degree := by
  cases t; rfl

@[simp]
theorem size_unmark (t : FibTree α K) : t.unmark.size = t.size := by
  cases t with
  | node e k m cs => simp [unmark, size_node]

@[simp]
theorem entries_unmark (t : FibTree α K) : t.unmark.entries = t.entries := by
  cases t with
  | node e k m cs => simp [unmark, entries_node]

theorem nat_mem_le_sum {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · have := ih ha; simp; omega

theorem numMarked_unmark_le (t : FibTree α K) : t.unmark.numMarked ≤ t.numMarked := by
  cases t with
  | node e k m cs =>
    simp only [unmark, numMarked_node]
    cases m <;> simp

/-- Length of `t.entries` equals `t.size`. -/
theorem length_entries (t : FibTree α K) : t.entries.length = t.size := by
  match t with
  | .node e k m cs =>
    rw [entries_node, size_node, List.length_cons, List.length_flatten, List.map_map]
    have hmap : cs.map (List.length ∘ FibTree.entries) = cs.map FibTree.size := by
      refine List.map_congr_left fun c hc ↦ ?_
      exact length_entries c
    rw [hmap]
    omega
termination_by t.size
decreasing_by
  rw [size_node]
  have hle : c.size ≤ (cs.map FibTree.size).sum :=
    nat_mem_le_sum (List.mem_map.mpr ⟨c, hc, rfl⟩)
  omega

/-- The root pair `(t.elem, t.key)` belongs to `t.entries`. -/
theorem root_mem_entries (t : FibTree α K) : (t.elem, t.key) ∈ t.entries := by
  cases t with
  | node e k m cs => rw [entries_node]; simp

/-- Min-heap ordering invariant on a `FibTree`. -/
def HeapOrdered [LinearOrder K] : FibTree α K → Prop
  | .node _ k _ cs =>
    ∀ c ∈ cs, k ≤ c.key ∧ c.HeapOrdered

theorem heapOrdered_node [LinearOrder K] (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).HeapOrdered ↔ ∀ c ∈ cs, k ≤ c.key ∧ c.HeapOrdered := by
  conv_lhs => unfold HeapOrdered

/-- Fredman–Tarjan reverse-chronological child-rank invariant on a child list. -/
def RankInvList : List (FibTree α K) → Prop
  | [] => True
  | c :: rest =>
    (if c.marked then rest.length ≤ c.degree + 1 else rest.length ≤ c.degree) ∧
    RankInvList rest

/-- Recursive Fredman–Tarjan rank validity on a `FibTree`. -/
def RankValid : FibTree α K → Prop
  | .node _ _ _ cs => RankInvList cs ∧ ∀ c ∈ cs, c.RankValid

theorem rankValid_node (e : α) (k : K) (m : Bool) (cs : List (FibTree α K)) :
    (FibTree.node e k m cs).RankValid ↔ RankInvList cs ∧ ∀ c ∈ cs, c.RankValid := by
  conv_lhs => unfold RankValid

/-- Full validity of a Fibonacci tree: heap-ordered and rank-valid. -/
def Valid [LinearOrder K] (t : FibTree α K) : Prop :=
  t.HeapOrdered ∧ t.RankValid

theorem Valid.heapOrdered [LinearOrder K] {t : FibTree α K} (hv : t.Valid) : t.HeapOrdered :=
  hv.1

theorem Valid.rankValid [LinearOrder K] {t : FibTree α K} (hv : t.Valid) : t.RankValid :=
  hv.2

theorem Valid.singleton [LinearOrder K] (e : α) (k : K) (m : Bool) :
    (FibTree.node e k m []).Valid :=
  ⟨(heapOrdered_node e k m []).mpr (fun _ h ↦ by cases h),
   (rankValid_node e k m []).mpr ⟨trivial, fun _ h ↦ by cases h⟩⟩

theorem Valid.children_valid [LinearOrder K] {t : FibTree α K} (hv : t.Valid)
    {c : FibTree α K} (hc : c ∈ t.children) : c.Valid := by
  cases t with
  | node e k m cs =>
    exact ⟨((heapOrdered_node e k m cs).mp hv.1 c hc).2,
           ((rankValid_node e k m cs).mp hv.2).2 c hc⟩

theorem HeapOrdered.unmark [LinearOrder K] {t : FibTree α K} (h : t.HeapOrdered) :
    t.unmark.HeapOrdered := by
  cases t with
  | node e k m cs =>
    change (FibTree.node e k false cs).HeapOrdered
    rw [heapOrdered_node]
    exact (heapOrdered_node e k m cs).mp h

theorem RankValid.unmark {t : FibTree α K} (h : t.RankValid) :
    t.unmark.RankValid := by
  cases t with
  | node e k m cs =>
    change (FibTree.node e k false cs).RankValid
    rw [rankValid_node]
    exact (rankValid_node e k m cs).mp h

theorem Valid.unmark [LinearOrder K] {t : FibTree α K} (h : t.Valid) :
    t.unmark.Valid :=
  ⟨h.1.unmark, h.2.unmark⟩

/-- In a heap-ordered tree, the root key is at most every key in the tree. -/
theorem HeapOrdered.key_le_of_mem_entries [LinearOrder K] {t : FibTree α K}
    (h : t.HeapOrdered) {p : α × K} (hp : p ∈ t.entries) : t.key ≤ p.2 := by
  match t with
  | .node e k m cs =>
    rw [entries_node, List.mem_cons] at hp
    rcases hp with rfl | hflat
    · exact le_rfl
    · rw [List.mem_flatten] at hflat
      obtain ⟨l, hl_mem, hp_l⟩ := hflat
      rw [List.mem_map] at hl_mem
      obtain ⟨c, hc_mem, rfl⟩ := hl_mem
      obtain ⟨hkc, hc_ho⟩ := (heapOrdered_node e k m cs).mp h c hc_mem
      exact hkc.trans (hc_ho.key_le_of_mem_entries hp_l)
termination_by t.size
decreasing_by
  rw [size_node]
  have hle : c.size ≤ (cs.map FibTree.size).sum :=
    nat_mem_le_sum (List.mem_map.mpr ⟨c, hc_mem, rfl⟩)
  omega

/-- Auxiliary list lemma for the Fredman–Tarjan Fibonacci lower bound. -/
private theorem fib_le_sum_of_rankInvList :
    ∀ {cs : List (FibTree α K)}, RankInvList cs →
      (∀ c ∈ cs, Nat.fib (c.degree + 2) ≤ c.size) →
      Nat.fib (cs.length + 2) ≤ 1 + (cs.map FibTree.size).sum
  | [], _, _ => by simp
  | c :: rest, ⟨hdeg, hrest⟩, hfib => by
    have ih := fib_le_sum_of_rankInvList hrest (fun x hx ↦ hfib x (List.mem_cons_of_mem c hx))
    have hc_deg : rest.length + 1 ≤ c.degree + 2 := by
      cases hm : c.marked <;> simp [hm] at hdeg <;> omega
    have hc_fib : Nat.fib (rest.length + 1) ≤ c.size :=
      (Nat.fib_mono hc_deg).trans (hfib c List.mem_cons_self)
    have hrec : Nat.fib (rest.length + 1 + 2) =
        Nat.fib (rest.length + 1) + Nat.fib (rest.length + 2) := by
      simpa [Nat.add_assoc] using Nat.fib_add_two (n := rest.length + 1)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Fredman–Tarjan Fibonacci lower bound: every rank-valid tree of degree `d` has size at least
`Nat.fib (d + 2)`. -/
theorem fib_le_size {t : FibTree α K} (h : t.RankValid) :
    Nat.fib (t.degree + 2) ≤ t.size := by
  match t with
  | .node e k m cs =>
    rw [degree_node, size_node]
    obtain ⟨hlist, hchildren⟩ := (rankValid_node e k m cs).mp h
    exact fib_le_sum_of_rankInvList hlist fun c hc ↦
      fib_le_size (hchildren c hc)
termination_by t.size
decreasing_by
  rw [size_node]
  have hle : c.size ≤ (cs.map FibTree.size).sum :=
    nat_mem_le_sum (List.mem_map.mpr ⟨c, hc, rfl⟩)
  omega

/-- Exponential lower bound on even Fibonacci numbers: `2 ^ k ≤ Nat.fib (2 * k + 2)`. -/
theorem pow_two_le_fib (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.fib (2 * (k + 1) + 2) =
        Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
      simpa [Nat.mul_add, Nat.add_assoc] using Nat.fib_add_two (n := 2 * k + 2)
    have h2 : Nat.fib (2 * k + 2) ≤ Nat.fib (2 * k + 3) :=
      Nat.fib_mono (by omega)
    rw [h1, Nat.pow_succ]
    omega

/-- Logarithmic degree bound for Fibonacci trees: if `t.RankValid` and `t.size ≤ N`, then
`t.degree ≤ 2 * Nat.log 2 N + 1`. -/
theorem degree_le_two_log {t : FibTree α K} (h : t.RankValid) {N : ℕ} (hN : t.size ≤ N) :
    t.degree ≤ 2 * Nat.log 2 N + 1 := by
  have hpow : 2 ^ (t.degree / 2) ≤ N := by
    calc 2 ^ (t.degree / 2)
        ≤ Nat.fib (2 * (t.degree / 2) + 2) := pow_two_le_fib _
      _ ≤ Nat.fib (t.degree + 2) := Nat.fib_mono (by omega)
      _ ≤ t.size := fib_le_size h
      _ ≤ N := hN
  have hlog : t.degree / 2 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by norm_num) hpow
  omega

/-- Link two equal-degree trees by making the larger-key root an unmarked child of the
smaller-key root (1 key comparison). -/
def link [LinearOrder K] (t₁ t₂ : FibTree α K) : FibTree α K :=
  if t₁.key ≤ t₂.key then
    .node t₁.elem t₁.key false (t₂.unmark :: t₁.children)
  else
    .node t₂.elem t₂.key false (t₁.unmark :: t₂.children)

theorem link_valid [LinearOrder K] {t₁ t₂ : FibTree α K}
    (h₁ : t₁.Valid) (h₂ : t₂.Valid) (hdeg : t₁.degree = t₂.degree) :
    (link t₁ t₂).Valid := by
  unfold link
  split_ifs with hle
  · cases t₁ with
    | node e₁ k₁ m₁ cs₁ =>
      have h1ho := (heapOrdered_node e₁ k₁ m₁ cs₁).mp h₁.1
      have h1rv := (rankValid_node e₁ k₁ m₁ cs₁).mp h₁.2
      refine ⟨(heapOrdered_node _ _ _ _).mpr ?_, (rankValid_node _ _ _ _).mpr ?_⟩
      · intro c hc
        simp only [children_node, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨by simpa using hle, h₂.1.unmark⟩
        · exact h1ho c hc
      · refine ⟨⟨?_, h1rv.1⟩, ?_⟩
        · simp only [marked_unmark, Bool.false_eq_true, ↓reduceIte, degree_unmark]
          exact hdeg.le
        · intro c hc
          simp only [children_node, List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact h₂.2.unmark
          · exact h1rv.2 c hc
  · have hle' : t₂.key ≤ t₁.key := le_of_not_ge hle
    cases t₂ with
    | node e₂ k₂ m₂ cs₂ =>
      have h2ho := (heapOrdered_node e₂ k₂ m₂ cs₂).mp h₂.1
      have h2rv := (rankValid_node e₂ k₂ m₂ cs₂).mp h₂.2
      refine ⟨(heapOrdered_node _ _ _ _).mpr ?_, (rankValid_node _ _ _ _).mpr ?_⟩
      · intro c hc
        simp only [children_node, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨by simpa using hle', h₁.1.unmark⟩
        · exact h2ho c hc
      · refine ⟨⟨?_, h2rv.1⟩, ?_⟩
        · simp only [marked_unmark, Bool.false_eq_true, ↓reduceIte, degree_unmark]
          exact hdeg.ge
        · intro c hc
          simp only [children_node, List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact h₁.2.unmark
          · exact h2rv.2 c hc

theorem link_marked [LinearOrder K] (t₁ t₂ : FibTree α K) : (link t₁ t₂).marked = false := by
  unfold link; split_ifs <;> rfl

theorem link_size [LinearOrder K] (t₁ t₂ : FibTree α K) :
    (link t₁ t₂).size = t₁.size + t₂.size := by
  unfold link
  split_ifs
  · cases t₁ with | node _ _ _ cs₁ => simp [size_node]; omega
  · cases t₂ with | node _ _ _ cs₂ => simp [size_node]; omega

theorem link_numMarked_le [LinearOrder K] (t₁ t₂ : FibTree α K) :
    (link t₁ t₂).numMarked ≤ t₁.numMarked + t₂.numMarked := by
  unfold link
  split_ifs
  · cases t₁ with
    | node e₁ k₁ m₁ cs₁ =>
      have h2 := t₂.numMarked_unmark_le
      simp only [numMarked_node, children_node, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      cases m₁ <;> omega
  · cases t₂ with
    | node e₂ k₂ m₂ cs₂ =>
      have h1 := t₁.numMarked_unmark_le
      simp only [numMarked_node, children_node, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      cases m₂ <;> omega

theorem link_entries_perm [LinearOrder K] (t₁ t₂ : FibTree α K) :
    (link t₁ t₂).entries.Perm (t₁.entries ++ t₂.entries) := by
  unfold link
  split_ifs
  · cases t₁ with
    | node e₁ k₁ m₁ cs₁ =>
      simp only [entries_node, children_node, List.map_cons, List.flatten_cons, entries_unmark,
        List.cons_append]
      exact List.Perm.cons (e₁, k₁) List.perm_append_comm
  · cases t₂ with
    | node e₂ k₂ m₂ cs₂ =>
      simp only [entries_node, children_node, List.map_cons, List.flatten_cons, entries_unmark]
      refine List.Perm.trans ?_ List.perm_append_comm
      rw [List.cons_append]
      exact List.Perm.cons (e₂, k₂) List.perm_append_comm

end FibTree

/-! ## Consolidation by degree -/

section Consolidation

variable {α : Type u} {K : Type v} [LinearOrder K]

private def extractDegree (d : ℕ) :
    List (FibTree α K) → Option (FibTree α K × List (FibTree α K))
  | [] => none
  | u :: rest =>
    if u.degree = d then some (u, rest)
    else
      match extractDegree d rest with
      | none => none
      | some (found, rest') => some (found, u :: rest')

omit [LinearOrder K] in
private theorem extractDegree_none_iff {d : ℕ} {tbl : List (FibTree α K)} :
    extractDegree d tbl = none ↔ ∀ u ∈ tbl, u.degree ≠ d := by
  induction tbl with
  | nil => simp [extractDegree]
  | cons u rest ih =>
    simp only [extractDegree]
    split_ifs with h
    · constructor
      · intro hcontr; cases hcontr
      · intro hall; exact (hall u List.mem_cons_self h).elim
    · cases hrec : extractDegree d rest with
      | none =>
        have hrest := ih.mp hrec
        constructor
        · intro _ x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h
          · exact hrest x hx
        · intro _; rfl
      | some p =>
        constructor
        · intro hcontr; cases hcontr
        · intro hall
          have hnone : extractDegree d rest = none :=
            ih.mpr (fun x hx ↦ hall x (List.mem_cons_of_mem u hx))
          rw [hnone] at hrec
          cases hrec

omit [LinearOrder K] in
private theorem extractDegree_some {d : ℕ} {tbl : List (FibTree α K)} {u : FibTree α K}
    {rest : List (FibTree α K)} (h : extractDegree d tbl = some (u, rest)) :
    u.degree = d ∧ tbl.Perm (u :: rest) ∧ rest.length < tbl.length := by
  induction tbl generalizing u rest with
  | nil => simp [extractDegree] at h
  | cons x xs ih =>
    simp only [extractDegree] at h
    split_ifs at h with hx
    · injection h with hpair
      injection hpair with h1 h2
      subst h1; subst h2
      exact ⟨hx, List.Perm.refl _, by simp⟩
    · cases hrec : extractDegree d xs with
      | none => rw [hrec] at h; cases h
      | some p =>
        rw [hrec] at h
        injection h with hpair
        injection hpair with h1 h2
        subst h1; subst h2
        obtain ⟨hd, hperm, hlen⟩ := ih hrec
        refine ⟨hd, ?_, by simp; omega⟩
        exact (List.Perm.cons x hperm).trans (List.Perm.swap p.1 x p.2)

/-- Consolidate one tree into a distinct-degree root table, repeatedly linking collisions. -/
private def consolidateOne (tbl : List (FibTree α K)) (t : FibTree α K) :
    List (FibTree α K) × ℕ :=
  match h : extractDegree t.degree tbl with
  | none => (t :: tbl, 0)
  | some (u, rest) =>
    have : rest.length < tbl.length := (extractDegree_some h).2.2
    let res := consolidateOne rest (FibTree.link u t)
    (res.1, res.2 + 1)
termination_by tbl.length

/-- Consolidate a list of trees into a distinct-degree root list. -/
def consolidateList (tbl : List (FibTree α K)) :
    List (FibTree α K) → List (FibTree α K) × ℕ
  | [] => (tbl, 0)
  | t :: ts =>
    let r₁ := consolidateOne tbl t
    let r₂ := consolidateList r₁.1 ts
    (r₂.1, r₁.2 + r₂.2)

private theorem consolidateOne_spec {tbl : List (FibTree α K)} {t : FibTree α K}
    (htbl_nd : (tbl.map FibTree.degree).Nodup)
    (htbl_v : ∀ u ∈ tbl, u.Valid ∧ u.marked = false)
    (ht_v : t.Valid) (ht_m : t.marked = false) :
    let res := consolidateOne tbl t
    res.1.length + res.2 = tbl.length + 1 ∧
    (res.1.map FibTree.degree).Nodup ∧
    (∀ u ∈ res.1, u.Valid ∧ u.marked = false) ∧
    (res.1.map FibTree.size).sum = (tbl.map FibTree.size).sum + t.size ∧
    (res.1.map FibTree.numMarked).sum ≤ (tbl.map FibTree.numMarked).sum + t.numMarked ∧
    (res.1.map FibTree.entries).flatten.Perm
      ((tbl.map FibTree.entries).flatten ++ t.entries) := by
  unfold consolidateOne
  split
  next hnone =>
    have hnot : ∀ u ∈ tbl, u.degree ≠ t.degree := extractDegree_none_iff.mp hnone
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, htbl_nd⟩
      intro hmem
      obtain ⟨u, hu, hdeg⟩ := List.mem_map.mp hmem
      exact hnot u hu hdeg
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨ht_v, ht_m⟩
      · exact htbl_v u hu
    · simp; omega
    · simp; omega
    · simp only [List.map_cons, List.flatten_cons]
      exact List.perm_append_comm
  next u rest hsome =>
    obtain ⟨hdeg, hperm, _⟩ := extractDegree_some hsome
    have hnd_ur : ((u :: rest).map FibTree.degree).Nodup := (hperm.map _).nodup_iff.mp htbl_nd
    have hrest_nd : (rest.map FibTree.degree).Nodup := (List.nodup_cons.mp hnd_ur).2
    have hu_mem : u ∈ tbl := hperm.symm.subset List.mem_cons_self
    have hrest_v : ∀ x ∈ rest, x.Valid ∧ x.marked = false :=
      fun x hx ↦ htbl_v x (hperm.symm.subset (List.mem_cons_of_mem u hx))
    have hu_v := htbl_v u hu_mem
    have hlink_v : (FibTree.link u t).Valid := FibTree.link_valid hu_v.1 ht_v hdeg
    have hlink_m : (FibTree.link u t).marked = false := FibTree.link_marked u t
    have ih := consolidateOne_spec hrest_nd hrest_v hlink_v hlink_m
    obtain ⟨hlen, hnd', hv', hsz', hmk', hent'⟩ := ih
    have htbl_len : tbl.length = rest.length + 1 := by simpa using hperm.length_eq
    have htbl_sz : (tbl.map FibTree.size).sum = u.size + (rest.map FibTree.size).sum := by
      simpa using (hperm.map FibTree.size).sum_eq
    have htbl_mk : (tbl.map FibTree.numMarked).sum =
        u.numMarked + (rest.map FibTree.numMarked).sum := by
      simpa using (hperm.map FibTree.numMarked).sum_eq
    have htbl_ent : (tbl.map FibTree.entries).flatten.Perm
        (u.entries ++ (rest.map FibTree.entries).flatten) := by
      simpa using (hperm.map FibTree.entries).flatten
    refine ⟨?_, hnd', hv', ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only
      rw [hsz', FibTree.link_size, htbl_sz]
      omega
    · dsimp only
      have hlm := FibTree.link_numMarked_le u t
      omega
    · dsimp only
      refine hent'.trans ?_
      refine (List.Perm.append_left _ (FibTree.link_entries_perm u t)).trans ?_
      refine List.Perm.trans ?_ (List.Perm.append_right t.entries htbl_ent.symm)
      rw [← List.append_assoc]
      exact List.Perm.append_right t.entries List.perm_append_comm
termination_by tbl.length

/-- Validity, size, mark, entry-permutation, and link-count specification for `consolidateList`. -/
theorem consolidateList_spec {tbl ts : List (FibTree α K)}
    (htbl_nd : (tbl.map FibTree.degree).Nodup)
    (htbl_v : ∀ u ∈ tbl, u.Valid ∧ u.marked = false)
    (hts_v : ∀ t ∈ ts, t.Valid ∧ t.marked = false) :
    let res := consolidateList tbl ts
    res.1.length + res.2 = tbl.length + ts.length ∧
    (res.1.map FibTree.degree).Nodup ∧
    (∀ u ∈ res.1, u.Valid ∧ u.marked = false) ∧
    (res.1.map FibTree.size).sum = (tbl.map FibTree.size).sum + (ts.map FibTree.size).sum ∧
    (res.1.map FibTree.numMarked).sum ≤
      (tbl.map FibTree.numMarked).sum + (ts.map FibTree.numMarked).sum ∧
    (res.1.map FibTree.entries).flatten.Perm
      ((tbl.map FibTree.entries).flatten ++ (ts.map FibTree.entries).flatten) := by
  induction ts generalizing tbl with
  | nil =>
    refine ⟨by simp [consolidateList], htbl_nd, htbl_v, by simp [consolidateList],
      by simp [consolidateList], by simp [consolidateList]⟩
  | cons t ts ih =>
    have ht := hts_v t List.mem_cons_self
    have hts' : ∀ x ∈ ts, x.Valid ∧ x.marked = false :=
      fun x hx ↦ hts_v x (List.mem_cons_of_mem t hx)
    obtain ⟨hl1, hnd1, hv1, hsz1, hmk1, hent1⟩ := consolidateOne_spec htbl_nd htbl_v ht.1 ht.2
    obtain ⟨hl2, hnd2, hv2, hsz2, hmk2, hent2⟩ := ih hnd1 hv1 hts'
    simp only [consolidateList]
    refine ⟨?_, hnd2, hv2, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.flatten_cons]
      refine hent2.trans ?_
      rw [← List.append_assoc]
      exact List.Perm.append_right _ hent1

/-- A `Nodup` list of natural numbers all bounded by `B` has length at most `B + 1`. -/
theorem length_le_of_nodup_lt {l : List ℕ} {B : ℕ}
    (hnd : l.Nodup) (hb : ∀ x ∈ l, x ≤ B) : l.length ≤ B + 1 := by
  have hsub : l.toFinset ⊆ Finset.range (B + 1) := by
    intro x hx
    rw [Finset.mem_range]
    have := hb x (List.mem_toFinset.mp hx)
    omega
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range (B + 1)).card := Finset.card_le_card hsub
    _ = B + 1 := Finset.card_range _

end Consolidation

/-! ## Entry-list key updates and cascading cuts -/

section DecreaseKey

variable {α : Type u} {K : Type v} [DecidableEq α] [LinearOrder K]

/-- Replace the key of any entry with element `x` by `newKey`. -/
def updateEntries (x : α) (newKey : K) (es : List (α × K)) : List (α × K) :=
  es.map fun p ↦ if p.1 = x then (p.1, newKey) else p

omit [LinearOrder K] in
theorem mem_updateEntries_elim {x : α} {newKey : K} {es : List (α × K)} {p : α × K}
    (hp : p ∈ updateEntries x newKey es) :
    ∃ q ∈ es, (q.1 = x ∧ p = (x, newKey)) ∨ (q.1 ≠ x ∧ p = q) := by
  obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hp
  by_cases hqx : q.1 = x
  · simp only [hqx, ↓reduceIte] at hqeq
    exact ⟨q, hq, Or.inl ⟨hqx, hqeq.symm⟩⟩
  · simp only [hqx, ↓reduceIte] at hqeq
    exact ⟨q, hq, Or.inr ⟨hqx, hqeq.symm⟩⟩

omit [LinearOrder K] in
theorem updateEntries_append (x : α) (newKey : K) (l₁ l₂ : List (α × K)) :
    updateEntries x newKey (l₁ ++ l₂) =
      updateEntries x newKey l₁ ++ updateEntries x newKey l₂ := by
  simp [updateEntries]

omit [LinearOrder K] in
theorem updateEntries_perm {x : α} {newKey : K} {l₁ l₂ : List (α × K)} (h : l₁.Perm l₂) :
    (updateEntries x newKey l₁).Perm (updateEntries x newKey l₂) :=
  h.map _

omit [LinearOrder K] in
theorem updateEntries_eq_of_not_mem {x : α} {newKey : K} {es : List (α × K)}
    (hx : x ∉ es.map Prod.fst) : updateEntries x newKey es = es := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    simp only [updateEntries, List.map_cons, Ne.symm hx.1, ↓reduceIte, List.cons.injEq, true_and]
    exact ih hx.2

omit [LinearOrder K] in
theorem map_fst_updateEntries (x : α) (newKey : K) (es : List (α × K)) :
    (updateEntries x newKey es).map Prod.fst = es.map Prod.fst := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    simp only [updateEntries, List.map_cons]
    split_ifs <;> exact congrArg (p.1 :: ·) ih

/-- Result of `decreaseInTree`. -/
private structure CutRes (α : Type u) (K : Type v) where
  found : Bool
  stay : Option (FibTree α K)
  cuts : List (FibTree α K)

/-- Result of `decreaseInChildren`. -/
private structure ChildCutRes (α : Type u) (K : Type v) where
  found : Bool
  children : List (FibTree α K)
  cuts : List (FibTree α K)
  lostChild : Bool

mutual
/-- Decrease key of `x` in a tree with cascading cuts. -/
private def decreaseInTree (x : α) (newKey : K) (parentKey : Option K) :
    FibTree α K → CutRes α K
  | .node e k m cs =>
    if e = x then
      match parentKey with
      | none => ⟨true, some (.node e newKey false cs), []⟩
      | some pk =>
        if newKey < pk then
          ⟨true, none, [.node e newKey false cs]⟩
        else
          ⟨true, some (.node e newKey m cs), []⟩
    else
      let cr := decreaseInChildren x newKey k cs
      if !cr.found then
        ⟨false, some (.node e k m cs), []⟩
      else if !cr.lostChild then
        ⟨true, some (.node e k m cr.children), cr.cuts⟩
      else
        match parentKey with
        | none => ⟨true, some (.node e k false cr.children), cr.cuts⟩
        | some _ =>
          if m then
            ⟨true, none, (.node e k false cr.children) :: cr.cuts⟩
          else
            ⟨true, some (.node e k true cr.children), cr.cuts⟩

private def decreaseInChildren (x : α) (newKey : K) (pk : K) :
    List (FibTree α K) → ChildCutRes α K
  | [] => ⟨false, [], [], false⟩
  | c :: rest =>
    let r := decreaseInTree x newKey (some pk) c
    if r.found then
      match r.stay with
      | some c' => ⟨true, c' :: rest, r.cuts, false⟩
      | none => ⟨true, rest, r.cuts, true⟩
    else
      let cr := decreaseInChildren x newKey pk rest
      ⟨cr.found, c :: cr.children, cr.cuts, cr.lostChild⟩
end

/-- Combined specification predicate for `decreaseInTree`. -/
private def DecTreeSpec (x : α) (newKey : K) (parentKey : Option K) (t : FibTree α K)
    (r : CutRes α K) : Prop :=
  (r.found = false → x ∉ t.entries.map Prod.fst ∧ r.stay = some t ∧ r.cuts = []) ∧
  (r.found = true →
    x ∈ t.entries.map Prod.fst ∧
    (∀ u ∈ r.cuts, u.Valid ∧ u.marked = false) ∧
    (match r.stay with
     | none =>
       parentKey.isSome = true ∧
       (r.cuts.map FibTree.size).sum = t.size ∧
       2 * r.cuts.length + 3 * (r.cuts.map FibTree.numMarked).sum ≤ 3 * t.numMarked + 2 ∧
       (r.cuts.map FibTree.entries).flatten.Perm (updateEntries x newKey t.entries) ∧
       (∀ k0, (∀ p ∈ t.entries, k0 ≤ p.2) → (∀ pk, parentKey = some pk → k0 ≤ pk) →
         newKey < k0 → (x, newKey) ∈ r.cuts.map (fun u ↦ (u.elem, u.key)))
     | some t' =>
       t'.Valid ∧
       (parentKey = none → t'.marked = false) ∧
       (∀ pk, parentKey = some pk → pk ≤ t'.key) ∧
       (t'.elem = t.elem ∧ (t.elem ≠ x → t'.key = t.key) ∧ (t.elem = x → t'.key = newKey)) ∧
       (parentKey.isSome = true →
         (if t.marked then t.degree + 1 else t.degree) ≤
           (if t'.marked then t'.degree + 1 else t'.degree)) ∧
       t'.size + (r.cuts.map FibTree.size).sum = t.size ∧
       2 * r.cuts.length + 3 * (t'.numMarked + (r.cuts.map FibTree.numMarked).sum) ≤
         3 * t.numMarked + 5 ∧
       (t'.entries ++ (r.cuts.map FibTree.entries).flatten).Perm
         (updateEntries x newKey t.entries) ∧
       (∀ k0, (∀ p ∈ t.entries, k0 ≤ p.2) → (∀ pk, parentKey = some pk → k0 ≤ pk) →
         newKey < k0 → (x, newKey) ∈ (t' :: r.cuts).map (fun u ↦ (u.elem, u.key)))))

/-- Combined specification predicate for `decreaseInChildren`. -/
private def DecChildrenSpec (x : α) (newKey : K) (pk : K) (cs : List (FibTree α K))
    (cr : ChildCutRes α K) : Prop :=
  (cr.found = false →
    x ∉ (cs.map FibTree.entries).flatten.map Prod.fst ∧
    cr.children = cs ∧ cr.cuts = [] ∧ cr.lostChild = false) ∧
  (cr.found = true →
    x ∈ (cs.map FibTree.entries).flatten.map Prod.fst ∧
    (∀ u ∈ cr.cuts, u.Valid ∧ u.marked = false) ∧
    (∀ c ∈ cr.children, pk ≤ c.key ∧ c.Valid) ∧
    FibTree.RankInvList cr.children ∧
    (cr.lostChild = false → cr.children.length = cs.length) ∧
    (cr.lostChild = true → cr.children.length + 1 = cs.length) ∧
    (cr.children.map FibTree.size).sum + (cr.cuts.map FibTree.size).sum =
      (cs.map FibTree.size).sum ∧
    (cr.lostChild = true →
      2 * cr.cuts.length +
        3 * ((cr.children.map FibTree.numMarked).sum + (cr.cuts.map FibTree.numMarked).sum) ≤
        3 * (cs.map FibTree.numMarked).sum + 2) ∧
    (cr.lostChild = false →
      2 * cr.cuts.length +
        3 * ((cr.children.map FibTree.numMarked).sum + (cr.cuts.map FibTree.numMarked).sum) ≤
        3 * (cs.map FibTree.numMarked).sum + 5) ∧
    ((cr.children.map FibTree.entries).flatten ++ (cr.cuts.map FibTree.entries).flatten).Perm
      (updateEntries x newKey (cs.map FibTree.entries).flatten) ∧
    (∀ k0, (∀ p ∈ (cs.map FibTree.entries).flatten, k0 ≤ p.2) → newKey < k0 → k0 ≤ pk →
      (x, newKey) ∈ cr.cuts.map (fun u ↦ (u.elem, u.key))))

omit [DecidableEq α] [LinearOrder K] in
private theorem rankInvList_replace {c c' : FibTree α K} {rest : List (FibTree α K)}
    (h : FibTree.RankInvList (c :: rest))
    (hdeg : (if c.marked then c.degree + 1 else c.degree) ≤
      (if c'.marked then c'.degree + 1 else c'.degree)) :
    FibTree.RankInvList (c' :: rest) := by
  unfold FibTree.RankInvList at h ⊢
  refine ⟨?_, h.2⟩
  have h1 := h.1
  cases hm : c.marked <;> cases hm' : c'.marked <;>
    simp [hm, hm'] at h1 hdeg ⊢ <;> omega

omit [DecidableEq α] [LinearOrder K] in
private theorem rankInvList_shorten {c : FibTree α K} {rest rest' : List (FibTree α K)}
    (h : FibTree.RankInvList (c :: rest)) (hlen : rest'.length ≤ rest.length)
    (hrest' : FibTree.RankInvList rest') :
    FibTree.RankInvList (c :: rest') := by
  unfold FibTree.RankInvList at h ⊢
  refine ⟨?_, hrest'⟩
  have h1 := h.1
  cases hm : c.marked <;> simp [hm] at h1 ⊢ <;> omega

private theorem decreaseInTree_and_children_spec (x : α) (newKey : K) :
    (∀ (t : FibTree α K) (parentKey : Option K),
      t.Valid → (parentKey = none → t.marked = false) →
      (∀ pk, parentKey = some pk → pk ≤ t.key) →
      (t.entries.map Prod.fst).Nodup →
      (∀ k', (x, k') ∈ t.entries → newKey ≤ k') →
      DecTreeSpec x newKey parentKey t (decreaseInTree x newKey parentKey t)) ∧
    (∀ (cs : List (FibTree α K)) (pk : K),
      FibTree.RankInvList cs →
      (∀ c ∈ cs, pk ≤ c.key ∧ c.Valid) →
      ((cs.map FibTree.entries).flatten.map Prod.fst).Nodup →
      (∀ k', (x, k') ∈ (cs.map FibTree.entries).flatten → newKey ≤ k') →
      DecChildrenSpec x newKey pk cs (decreaseInChildren x newKey pk cs)) := by
  -- Prove mutually by strong induction on `size` / `sum size`.
  suffices ∀ n : ℕ,
      (∀ (t : FibTree α K), t.size ≤ n → ∀ (parentKey : Option K),
        t.Valid → (parentKey = none → t.marked = false) →
        (∀ pk, parentKey = some pk → pk ≤ t.key) →
        (t.entries.map Prod.fst).Nodup →
        (∀ k', (x, k') ∈ t.entries → newKey ≤ k') →
        DecTreeSpec x newKey parentKey t (decreaseInTree x newKey parentKey t)) ∧
      (∀ (cs : List (FibTree α K)), (cs.map FibTree.size).sum ≤ n → ∀ (pk : K),
        FibTree.RankInvList cs →
        (∀ c ∈ cs, pk ≤ c.key ∧ c.Valid) →
        ((cs.map FibTree.entries).flatten.map Prod.fst).Nodup →
        (∀ k', (x, k') ∈ (cs.map FibTree.entries).flatten → newKey ≤ k') →
        DecChildrenSpec x newKey pk cs (decreaseInChildren x newKey pk cs)) by
    exact ⟨fun t pk h1 h2 h3 h4 h5 ↦ (this t.size).1 t le_rfl pk h1 h2 h3 h4 h5,
           fun cs pk h1 h2 h3 h4 ↦ (this (cs.map FibTree.size).sum).2 cs le_rfl pk h1 h2 h3 h4⟩
  intro n
  induction n with
  | zero =>
    constructor
    · intro t hle
      have := t.size_pos
      omega
    · intro cs hle pk _ _ _ _
      cases cs with
      | nil =>
        refine ⟨fun _ ↦ ⟨by simp, rfl, rfl, rfl⟩, fun hf ↦ by simp [decreaseInChildren] at hf⟩
      | cons c rest =>
        simp only [List.map_cons, List.sum_cons] at hle
        have := c.size_pos
        omega
  | succ n ih =>
    have htree : ∀ (t : FibTree α K), t.size ≤ n + 1 → ∀ (parentKey : Option K),
        t.Valid → (parentKey = none → t.marked = false) →
        (∀ pk, parentKey = some pk → pk ≤ t.key) →
        (t.entries.map Prod.fst).Nodup →
        (∀ k', (x, k') ∈ t.entries → newKey ≤ k') →
        DecTreeSpec x newKey parentKey t (decreaseInTree x newKey parentKey t) := by
      intro t hsz parentKey ht_v ht_rm hpk hnd hdec
      cases t with
      | node e k m cs =>
        rw [FibTree.size_node] at hsz
        have hcs_sz : (cs.map FibTree.size).sum ≤ n := by omega
        have ht_ho := (FibTree.heapOrdered_node e k m cs).mp ht_v.1
        have ht_rv := (FibTree.rankValid_node e k m cs).mp ht_v.2
        have hnd_split : e ∉ (cs.map FibTree.entries).flatten.map Prod.fst ∧
            ((cs.map FibTree.entries).flatten.map Prod.fst).Nodup := by
          rw [FibTree.entries_node, List.map_cons, List.nodup_cons] at hnd
          exact hnd
        unfold decreaseInTree DecTreeSpec
        by_cases heq : e = x
        · -- `e = x`
          subst heq
          simp only [↓reduceIte]
          have hnk : newKey ≤ k := hdec k (by rw [FibTree.entries_node]; simp)
          have hho' : ∀ m', (FibTree.node e newKey m' cs).HeapOrdered := fun m' ↦
            (FibTree.heapOrdered_node e newKey m' cs).mpr fun c hc ↦
              ⟨hnk.trans (ht_ho c hc).1, (ht_ho c hc).2⟩
          have hrv' : ∀ m', (FibTree.node e newKey m' cs).RankValid := fun m' ↦
            (FibTree.rankValid_node e newKey m' cs).mpr ht_rv
          have hcs_upd : updateEntries e newKey (cs.map FibTree.entries).flatten =
              (cs.map FibTree.entries).flatten :=
            updateEntries_eq_of_not_mem hnd_split.1
          have hent_eq : ∀ m',
              (FibTree.node e newKey m' cs).entries =
                updateEntries e newKey (FibTree.node e k m cs).entries := by
            intro m'
            rw [FibTree.entries_node, FibTree.entries_node, updateEntries, List.map_cons]
            simp only [↓reduceIte, List.cons.injEq, true_and]
            exact hcs_upd.symm
          have hxmem : e ∈ (FibTree.node e k m cs).entries.map Prod.fst := by
            rw [FibTree.entries_node]; simp
          cases parentKey with
          | none =>
            dsimp only
            refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
            refine ⟨hxmem, by simp, ⟨hho' false, hrv' false⟩, fun _ ↦ rfl, (fun _ h ↦ nomatch h),
              ⟨rfl, fun hne ↦ (hne rfl).elim, fun _ ↦ rfl⟩, (fun h ↦ nomatch h), ?_, ?_, ?_, ?_⟩
            · simp [FibTree.size_node]
            · simp only [List.length_nil, List.map_nil, List.sum_nil, FibTree.numMarked_node]
              cases m
              · simp
              · simp; omega
            · simp [hent_eq false]
            · intro _ _ _ _
              simp
          | some pk =>
            dsimp only
            by_cases hlt : newKey < pk
            · simp only [hlt, ↓reduceIte]
              refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
              refine ⟨hxmem, ?_, rfl, ?_, ?_, ?_, ?_⟩
              · intro u hu
                simp only [List.mem_singleton] at hu
                subst hu
                exact ⟨⟨hho' false, hrv' false⟩, rfl⟩
              · simp [FibTree.size_node]
              · simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil, FibTree.numMarked_node]
                cases m <;> simp <;> omega
              · simp [hent_eq false]
              · intro _ _ _ _
                simp
            · simp only [hlt, ↓reduceIte]
              have hpk' : pk ≤ newKey := le_of_not_gt hlt
              refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
              refine ⟨hxmem, by simp, ⟨hho' m, hrv' m⟩, (fun h ↦ nomatch h),
                fun pk' hp ↦ (Option.some.inj hp) ▸ hpk',
                ⟨rfl, fun hne ↦ (hne rfl).elim, fun _ ↦ rfl⟩, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩
              · simp [FibTree.size_node]
              · simp only [List.length_nil, List.map_nil, List.sum_nil, FibTree.numMarked_node]
                omega
              · simp [hent_eq m]
              · intro k0 _ hk0_pk hlt0
                have h1 : k0 ≤ pk := hk0_pk pk rfl
                exact (not_lt_of_ge (h1.trans hpk') hlt0).elim
        · -- `e ≠ x`
          simp only [heq, ↓reduceIte]
          have hdec_cs : ∀ k', (x, k') ∈ (cs.map FibTree.entries).flatten → newKey ≤ k' :=
            fun k' hk' ↦ hdec k' (by rw [FibTree.entries_node]; exact List.mem_cons_of_mem _ hk')
          have hcs_spec := ih.2 cs hcs_sz k ht_rv.1
            (fun c hc ↦ ⟨(ht_ho c hc).1, (ht_ho c hc).2, ht_rv.2 c hc⟩) hnd_split.2 hdec_cs
          set cr := decreaseInChildren x newKey k cs
          cases hfound : cr.found
          · obtain ⟨hnotmem, _, _, _⟩ := hcs_spec.1 hfound
            simp only [Bool.not_false, ↓reduceIte]
            refine ⟨fun _ ↦ ⟨?_, trivial, trivial⟩, (fun h ↦ nomatch h)⟩
            rw [FibTree.entries_node, List.map_cons, List.mem_cons, not_or]
            exact ⟨Ne.symm heq, hnotmem⟩
          · obtain ⟨hxcs, hcuts_v, hch_v, hch_rank, hlen_f, hlen_t, hsz_cs, hmk_t, hmk_f, hent_cs,
              hmin_cs⟩ := hcs_spec.2 hfound
            have hxmem : x ∈ (FibTree.node e k m cs).entries.map Prod.fst := by
              rw [FibTree.entries_node, List.map_cons, List.mem_cons]
              exact Or.inr hxcs
            have hupd_root : updateEntries x newKey (FibTree.node e k m cs).entries =
                (e, k) :: updateEntries x newKey (cs.map FibTree.entries).flatten := by
              rw [FibTree.entries_node, updateEntries, List.map_cons]
              simp [heq, updateEntries]
            have hnode_valid : ∀ m', (FibTree.node e k m' cr.children).Valid := fun m' ↦
              ⟨(FibTree.heapOrdered_node _ _ _ _).mpr
                (fun c hc ↦ ⟨(hch_v c hc).1, (hch_v c hc).2.1⟩),
               (FibTree.rankValid_node _ _ _ _).mpr ⟨hch_rank, fun c hc ↦ (hch_v c hc).2.2⟩⟩
            cases hlost : cr.lostChild
            · -- `cr.lostChild = false`
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
              have hlen_eq : cr.children.length = cs.length := hlen_f hlost
              have hmk_le := hmk_f hlost
              refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
              refine ⟨hxmem, hcuts_v, hnode_valid m,
                ht_rm, hpk, ⟨rfl, fun _ ↦ rfl, fun h ↦ (heq h).elim⟩, ?_, ?_, ?_, ?_, ?_⟩
              · intro _
                simp [FibTree.degree_node, hlen_eq]
              · simp only [FibTree.size_node]; omega
              · simp only [FibTree.numMarked_node]; cases m <;> simp at * <;> omega
              · rw [FibTree.entries_node, List.cons_append, hupd_root]
                exact List.Perm.cons (e, k) hent_cs
              · intro k0 hk0 _ hlt0
                have hk0_k : k0 ≤ k := hk0 (e, k) (by rw [FibTree.entries_node]; simp)
                have hk0_cs : ∀ p ∈ (cs.map FibTree.entries).flatten, k0 ≤ p.2 :=
                  fun p hp ↦ hk0 p (by rw [FibTree.entries_node]; exact List.mem_cons_of_mem _ hp)
                exact List.mem_cons_of_mem _ (hmin_cs k0 hk0_cs hlt0 hk0_k)
            · -- `cr.lostChild = true`
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hlen_eq : cr.children.length + 1 = cs.length := hlen_t hlost
              have hmk_le := hmk_t hlost
              cases parentKey with
              | none =>
                dsimp only
                refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
                have hm0 : m = false := ht_rm rfl
                refine ⟨hxmem, hcuts_v, hnode_valid false,
                  fun _ ↦ rfl, (fun _ h ↦ nomatch h),
                  ⟨rfl, fun _ ↦ rfl, fun h ↦ (heq h).elim⟩, (fun h ↦ nomatch h), ?_, ?_, ?_, ?_⟩
                · simp only [FibTree.size_node]; omega
                · simp only [FibTree.numMarked_node, hm0]; simp at *; omega
                · rw [FibTree.entries_node, List.cons_append, hupd_root]
                  exact List.Perm.cons (e, k) hent_cs
                · intro k0 hk0 _ hlt0
                  have hk0_k : k0 ≤ k := hk0 (e, k) (by rw [FibTree.entries_node]; simp)
                  have hk0_cs : ∀ p ∈ (cs.map FibTree.entries).flatten, k0 ≤ p.2 :=
                    fun p hp ↦ hk0 p (by rw [FibTree.entries_node]; exact List.mem_cons_of_mem _ hp)
                  exact List.mem_cons_of_mem _ (hmin_cs k0 hk0_cs hlt0 hk0_k)
              | some pk =>
                dsimp only
                cases m
                · -- Mark `t` (`m = false → true`)!
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
                  refine ⟨hxmem, hcuts_v, hnode_valid true,
                    (fun h ↦ nomatch h), hpk,
                    ⟨rfl, fun _ ↦ rfl, fun h ↦ (heq h).elim⟩, fun _ ↦ ?_, ?_, ?_, ?_, ?_⟩
                  · simp only [FibTree.marked_node, Bool.false_eq_true, ↓reduceIte,
                      FibTree.degree_node]
                    omega
                  · simp only [FibTree.size_node]; omega
                  · simp only [FibTree.numMarked_node, Bool.false_eq_true, ↓reduceIte]
                    omega
                  · rw [FibTree.entries_node, List.cons_append, hupd_root]
                    exact List.Perm.cons (e, k) hent_cs
                  · intro k0 hk0 _ hlt0
                    have hk0_k : k0 ≤ k := hk0 (e, k) (by rw [FibTree.entries_node]; simp)
                    have hk0_cs : ∀ p ∈ (cs.map FibTree.entries).flatten, k0 ≤ p.2 :=
                      fun p hp ↦ hk0 p
                        (by rw [FibTree.entries_node]; exact List.mem_cons_of_mem _ hp)
                    exact List.mem_cons_of_mem _ (hmin_cs k0 hk0_cs hlt0 hk0_k)
                · -- Cascading cut (`m = true`)!
                  simp only [↓reduceIte]
                  refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
                  refine ⟨hxmem, ?_, rfl, ?_, ?_, ?_, ?_⟩
                  · intro u hu
                    rcases List.mem_cons.mp hu with rfl | hu
                    · exact ⟨hnode_valid false, rfl⟩
                    · exact hcuts_v u hu
                  · simp only [List.map_cons, List.sum_cons, FibTree.size_node]; omega
                  · simp only [List.length_cons, List.map_cons, List.sum_cons,
                      FibTree.numMarked_node, ↓reduceIte, Bool.false_eq_true]
                    omega
                  · rw [List.map_cons, List.flatten_cons, FibTree.entries_node,
                      List.cons_append, hupd_root]
                    exact List.Perm.cons (e, k) hent_cs
                  · intro k0 hk0 _ hlt0
                    have hk0_k : k0 ≤ k := hk0 (e, k) (by rw [FibTree.entries_node]; simp)
                    have hk0_cs : ∀ p ∈ (cs.map FibTree.entries).flatten, k0 ≤ p.2 :=
                      fun p hp ↦ hk0 p
                        (by rw [FibTree.entries_node]; exact List.mem_cons_of_mem _ hp)
                    exact List.mem_cons_of_mem _ (hmin_cs k0 hk0_cs hlt0 hk0_k)
    refine ⟨htree, ?_⟩
    -- Now prove the `cs` half for `(cs.map size).sum ≤ n + 1` by induction on `cs`, using `htree`!
    intro cs hcs_sz pk hrank hch hnd hdec
    induction cs with
    | nil =>
      refine ⟨fun _ ↦ ⟨by simp, rfl, rfl, rfl⟩, fun hf ↦ by simp [decreaseInChildren] at hf⟩
    | cons c rest ih_cs =>
      simp only [List.map_cons, List.sum_cons] at hcs_sz
      have hc_sz : c.size ≤ n + 1 := by omega
      have hrest_sz : (rest.map FibTree.size).sum ≤ n + 1 := by omega
      have hc_pk : pk ≤ c.key := (hch c List.mem_cons_self).1
      have hc_v : c.Valid := (hch c List.mem_cons_self).2
      have hrest_v : ∀ u ∈ rest, pk ≤ u.key ∧ u.Valid :=
        fun u hu ↦ hch u (List.mem_cons_of_mem c hu)
      have hnd_split : (c.entries.map Prod.fst).Nodup ∧
          ((rest.map FibTree.entries).flatten.map Prod.fst).Nodup ∧
          (∀ a ∈ c.entries.map Prod.fst, a ∉ (rest.map FibTree.entries).flatten.map Prod.fst) := by
        simp only [List.map_cons, List.flatten_cons, List.map_append] at hnd
        obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp hnd
        exact ⟨h1, h2, fun a ha hb ↦ h3 a ha a hb rfl⟩
      have hdec_c : ∀ k', (x, k') ∈ c.entries → newKey ≤ k' :=
        fun k' hk' ↦ hdec k' (by simp [hk'])
      have hdec_rest : ∀ k', (x, k') ∈ (rest.map FibTree.entries).flatten → newKey ≤ k' :=
        fun k' hk' ↦ hdec k' (by simp [hk'])
      have hc_spec := htree c hc_sz (some pk) hc_v (fun h ↦ nomatch h)
        (fun _ hp ↦ (Option.some.inj hp) ▸ hc_pk) hnd_split.1 hdec_c
      unfold decreaseInChildren DecChildrenSpec
      set r := decreaseInTree x newKey (some pk) c
      cases hrf : r.found
      · -- Not found in `c`: recurse on `rest`!
        obtain ⟨hx_not_c, _, _⟩ := hc_spec.1 hrf
        have hrest_spec := ih_cs hrest_sz hrank.2 hrest_v hnd_split.2.1 hdec_rest
        set cr := decreaseInChildren x newKey pk rest
        simp only [hrf, Bool.false_eq_true, ↓reduceIte]
        have hc_upd : updateEntries x newKey c.entries = c.entries :=
          updateEntries_eq_of_not_mem hx_not_c
        cases hcrf : cr.found
        · obtain ⟨hx_not_rest, hceq, hcuts, hlost⟩ := hrest_spec.1 hcrf
          refine ⟨fun _ ↦ ⟨?_, by simp [hceq], hcuts, hlost⟩, (fun h ↦ nomatch h)⟩
          simp only [List.map_cons, List.flatten_cons, List.map_append, List.mem_append, not_or]
          exact ⟨hx_not_c, hx_not_rest⟩
        · obtain ⟨hx_rest, hcuts_v, hch_v, hch_rank, hlen_f, hlen_t, hsz_r, hmk_t, hmk_f, hent_r,
            hmin_r⟩ := hrest_spec.2 hcrf
          have hlen_le : cr.children.length ≤ rest.length := by
            cases hl : cr.lostChild
            · exact (hlen_f hl).le
            · have := hlen_t hl; omega
          refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
          refine ⟨?_, hcuts_v, ?_, rankInvList_shorten hrank hlen_le hch_rank,
            fun hl ↦ by simp [hlen_f hl], fun hl ↦ by simp [hlen_t hl], ?_,
            fun hl ↦ ?_, fun hl ↦ ?_, ?_, ?_⟩
          · simp only [List.map_cons, List.flatten_cons, List.map_append, List.mem_append]
            exact Or.inr hx_rest
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact ⟨hc_pk, hc_v⟩
            · exact hch_v u hu
          · simp only [List.map_cons, List.sum_cons]; omega
          · have := hmk_t hl
            simp only [List.map_cons, List.sum_cons]; omega
          · have := hmk_f hl
            simp only [List.map_cons, List.sum_cons]; omega
          · simp only [List.map_cons, List.flatten_cons, updateEntries_append, hc_upd,
              List.append_assoc]
            exact List.Perm.append_left c.entries hent_r
          · intro k0 hk0 hlt0 hk0_pk
            have hk0_rest : ∀ p ∈ (rest.map FibTree.entries).flatten, k0 ≤ p.2 :=
              fun p hp ↦ hk0 p (by simp [hp])
            exact hmin_r k0 hk0_rest hlt0 hk0_pk
      · -- Found in `c`!
        obtain ⟨hx_c, hcuts_v, hstay⟩ := hc_spec.2 hrf
        have hx_not_rest : x ∉ (rest.map FibTree.entries).flatten.map Prod.fst :=
          hnd_split.2.2 x hx_c
        have hrest_upd : updateEntries x newKey (rest.map FibTree.entries).flatten =
            (rest.map FibTree.entries).flatten :=
          updateEntries_eq_of_not_mem hx_not_rest
        simp only [hrf, ↓reduceIte]
        cases hst : r.stay with
        | none =>
          rw [hst] at hstay
          obtain ⟨_, hsz_c, hmk_c, hent_c, hmin_c⟩ := hstay
          refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
          refine ⟨?_, hcuts_v, hrest_v, hrank.2,
            (fun hl ↦ nomatch hl), fun _ ↦ by simp, ?_, fun _ ↦ ?_, (fun hl ↦ nomatch hl), ?_, ?_⟩
          · simp only [List.map_cons, List.flatten_cons, List.map_append, List.mem_append]
            exact Or.inl hx_c
          · simp only [List.map_cons, List.sum_cons]; omega
          · simp only [List.map_cons, List.sum_cons]; omega
          · simp only [List.map_cons, List.flatten_cons, updateEntries_append, hrest_upd]
            exact List.perm_append_comm.trans (List.Perm.append_right _ hent_c)
          · intro k0 hk0 hlt0 hk0_pk
            exact hmin_c k0 (fun p hp ↦ hk0 p (by simp [hp]))
              (fun _ hp ↦ (Option.some.inj hp) ▸ hk0_pk) hlt0
        | some c' =>
          rw [hst] at hstay
          obtain ⟨hc'_v, _, hc'_pk, _, hc'_deg, hsz_c, hmk_c, hent_c, hmin_c⟩ := hstay
          refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
          refine ⟨?_, hcuts_v, ?_, rankInvList_replace hrank (hc'_deg rfl),
            fun _ ↦ by simp, (fun hl ↦ nomatch hl), ?_, (fun hl ↦ nomatch hl), fun _ ↦ ?_, ?_, ?_⟩
          · simp only [List.map_cons, List.flatten_cons, List.map_append, List.mem_append]
            exact Or.inl hx_c
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact ⟨hc'_pk pk rfl, hc'_v⟩
            · exact hrest_v u hu
          · simp only [List.map_cons, List.sum_cons]; omega
          · simp only [List.map_cons, List.sum_cons]; omega
          · simp only [List.map_cons, List.flatten_cons, updateEntries_append, hrest_upd]
            have hp1 : (c'.entries ++ (rest.map FibTree.entries).flatten ++
                (r.cuts.map FibTree.entries).flatten).Perm
                ((c'.entries ++ (r.cuts.map FibTree.entries).flatten) ++
                  (rest.map FibTree.entries).flatten) := by
              rw [List.append_assoc, List.append_assoc]
              exact List.Perm.append_left _ List.perm_append_comm
            exact hp1.trans (List.Perm.append_right _ hent_c)
          · intro k0 hk0 hlt0 hk0_pk
            have hmem := hmin_c k0 (fun p hp ↦ hk0 p (by simp [hp]))
              (fun _ hp ↦ (Option.some.inj hp) ▸ hk0_pk) hlt0
            simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem
            · exfalso
              have hpk_le : pk ≤ c'.key := hc'_pk pk rfl
              have heqk : newKey = c'.key := (Prod.mk.inj heq).2
              exact not_lt_of_ge (hk0_pk.trans hpk_le) (heqk ▸ hlt0)
            · exact hmem

/-- Decrease key of `x` across a root forest, returning `(updatedRoots, cutRoots)`. -/
def decreaseInForest (x : α) (newKey : K) :
    List (FibTree α K) → List (FibTree α K) × List (FibTree α K)
  | [] => ([], [])
  | t :: rest =>
    let r := decreaseInTree x newKey none t
    if r.found then
      match r.stay with
      | some t' => (t' :: rest, r.cuts)
      | none => (rest, r.cuts)
    else
      let res := decreaseInForest x newKey rest
      (t :: res.1, res.2)

/-- Full validity, size, amortized potential, and entry-permutation specification for
`decreaseInForest`. -/
theorem decreaseInForest_spec (x : α) (newKey : K) (rs : List (FibTree α K))
    (hrs_v : ∀ t ∈ rs, t.Valid ∧ t.marked = false)
    (hnd : ((rs.map FibTree.entries).flatten.map Prod.fst).Nodup)
    (hdec : ∀ k', (x, k') ∈ (rs.map FibTree.entries).flatten → newKey ≤ k') :
    let res := decreaseInForest x newKey rs
    let rs' := res.2 ++ res.1
    (∀ t ∈ rs', t.Valid ∧ t.marked = false) ∧
    (rs'.map FibTree.size).sum = (rs.map FibTree.size).sum ∧
    rs'.length = rs.length + res.2.length ∧
    res.2.length + (rs'.length + 3 * (rs'.map FibTree.numMarked).sum) ≤
      (rs.length + 3 * (rs.map FibTree.numMarked).sum) + 5 ∧
    (rs'.map FibTree.entries).flatten.Perm
      (updateEntries x newKey (rs.map FibTree.entries).flatten) ∧
    (∀ e k, (e, k) ∈ rs.map (fun t ↦ (t.elem, t.key)) →
      (e ≠ x → (e, k) ∈ rs'.map (fun t ↦ (t.elem, t.key))) ∧
      (e = x → (e, newKey) ∈ rs'.map (fun t ↦ (t.elem, t.key)))) ∧
    (∀ k0, (∀ p ∈ (rs.map FibTree.entries).flatten, k0 ≤ p.2) →
      x ∈ (rs.map FibTree.entries).flatten.map Prod.fst →
      newKey < k0 → (x, newKey) ∈ rs'.map (fun t ↦ (t.elem, t.key))) := by
  induction rs with
  | nil =>
    refine ⟨by simp [decreaseInForest], by simp [decreaseInForest], by simp [decreaseInForest],
      by simp [decreaseInForest], by simp [decreaseInForest, updateEntries],
      (fun _ _ h ↦ nomatch h), (fun _ _ hx _ ↦ by simp at hx)⟩
  | cons t rest ih =>
    have ht_v : t.Valid ∧ t.marked = false := hrs_v t List.mem_cons_self
    have hrest_v : ∀ u ∈ rest, u.Valid ∧ u.marked = false :=
      fun u hu ↦ hrs_v u (List.mem_cons_of_mem t hu)
    have hnd_split : (t.entries.map Prod.fst).Nodup ∧
        ((rest.map FibTree.entries).flatten.map Prod.fst).Nodup ∧
        (∀ a ∈ t.entries.map Prod.fst, a ∉ (rest.map FibTree.entries).flatten.map Prod.fst) := by
      simp only [List.map_cons, List.flatten_cons, List.map_append] at hnd
      obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp hnd
      exact ⟨h1, h2, fun a ha hb ↦ h3 a ha a hb rfl⟩
    have hdec_t : ∀ k', (x, k') ∈ t.entries → newKey ≤ k' :=
      fun k' hk' ↦ hdec k' (by simp [hk'])
    have hdec_rest : ∀ k', (x, k') ∈ (rest.map FibTree.entries).flatten → newKey ≤ k' :=
      fun k' hk' ↦ hdec k' (by simp [hk'])
    have ht_spec := (decreaseInTree_and_children_spec x newKey).1 t none ht_v.1
      (fun _ ↦ ht_v.2) (fun _ h ↦ nomatch h) hnd_split.1 hdec_t
    simp only [decreaseInForest]
    set r := decreaseInTree x newKey none t
    cases hrf : r.found
    · obtain ⟨hx_not_t, _, _⟩ := ht_spec.1 hrf
      obtain ⟨hv_r, hsz_r, hlen_r, hpot_r, hent_r, hroot_r, hmin_r⟩ :=
        ih hrest_v hnd_split.2.1 hdec_rest
      have ht_upd : updateEntries x newKey t.entries = t.entries :=
        updateEntries_eq_of_not_mem hx_not_t
      simp only [Bool.false_eq_true, ↓reduceIte]
      set res := decreaseInForest x newKey rest
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | hu
        · exact hv_r u (List.mem_append_left _ hu)
        · exact ht_v
        · exact hv_r u (List.mem_append_right _ hu)
      · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsz_r ⊢
        omega
      · simp only [List.length_append, List.length_cons] at hlen_r ⊢
        omega
      · simp only [List.length_append, List.length_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons] at hpot_r ⊢
        omega
      · simp only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
          updateEntries_append, ht_upd] at hent_r ⊢
        have hp : ((res.2.map FibTree.entries).flatten ++
            (t.entries ++ (res.1.map FibTree.entries).flatten)).Perm
            (t.entries ++ ((res.2.map FibTree.entries).flatten ++
              (res.1.map FibTree.entries).flatten)) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        exact hp.trans (List.Perm.append_left t.entries hent_r)
      · intro e k hek
        simp only [List.map_cons, List.mem_cons] at hek
        rcases hek with hteq | hmem
        · have he_ne : e ≠ x := by
            intro h
            have h1 : t.elem = x := by rw [← h]; exact (Prod.mk.inj hteq).1.symm
            exact hx_not_t (List.mem_map.mpr ⟨(t.elem, t.key), t.root_mem_entries, h1⟩)
          refine ⟨fun _ ↦ ?_, fun h ↦ (he_ne h).elim⟩
          simp [hteq]
        · obtain ⟨h1, h2⟩ := hroot_r e k hmem
          refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
          · have hm := h1 hne
            simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at hm ⊢
            rcases hm with hm | hm <;> [exact Or.inl hm; exact Or.inr (Or.inr hm)]
          · have hm := h2 heq
            simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at hm ⊢
            rcases hm with hm | hm <;> [exact Or.inl hm; exact Or.inr (Or.inr hm)]
      · intro k0 hk0 hx_all hlt0
        have hx_rest : x ∈ (rest.map FibTree.entries).flatten.map Prod.fst := by
          simp only [List.map_cons, List.flatten_cons, List.map_append, List.mem_append] at hx_all
          exact hx_all.resolve_left hx_not_t
        have hm := hmin_r k0 (fun p hp ↦ hk0 p (by simp [hp])) hx_rest hlt0
        simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at hm ⊢
        rcases hm with hm | hm <;> [exact Or.inl hm; exact Or.inr (Or.inr hm)]
    · obtain ⟨hx_t, hcuts_v, hstay⟩ := ht_spec.2 hrf
      have hx_not_rest : x ∉ (rest.map FibTree.entries).flatten.map Prod.fst :=
        hnd_split.2.2 x hx_t
      have hrest_upd : updateEntries x newKey (rest.map FibTree.entries).flatten =
          (rest.map FibTree.entries).flatten :=
        updateEntries_eq_of_not_mem hx_not_rest
      simp only [↓reduceIte]
      cases hst : r.stay with
      | none =>
        rw [hst] at hstay
        have := hstay.1
        cases this
      | some t' =>
        rw [hst] at hstay
        obtain ⟨ht'_v, ht'_m, _, ⟨ht'_e, ht'_kne, ht'_keq⟩, _, hsz_t, hmk_t, hent_t, hmin_t⟩ :=
          hstay
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu
          simp only [List.mem_append, List.mem_cons] at hu
          rcases hu with hu | rfl | hu
          · exact hcuts_v u hu
          · exact ⟨ht'_v, ht'_m rfl⟩
          · exact hrest_v u hu
        · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          omega
        · simp only [List.length_append, List.length_cons]
          omega
        · simp only [List.length_append, List.length_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          omega
        · simp only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
            updateEntries_append, hrest_upd]
          have hp : ((r.cuts.map FibTree.entries).flatten ++
              (t'.entries ++ (rest.map FibTree.entries).flatten)).Perm
              ((t'.entries ++ (r.cuts.map FibTree.entries).flatten) ++
                (rest.map FibTree.entries).flatten) := by
            rw [← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          exact hp.trans (List.Perm.append_right _ hent_t)
        · intro e k hek
          simp only [List.map_cons, List.mem_cons] at hek
          rcases hek with hteq | hmem
          · have he : e = t.elem := (Prod.mk.inj hteq).1
            have hk : k = t.key := (Prod.mk.inj hteq).2
            refine ⟨fun hne ↦ ?_, fun hx ↦ ?_⟩
            · simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons]
              right; left
              exact Prod.ext (he.trans ht'_e.symm) (hk.trans (ht'_kne (he ▸ hne)).symm)
            · simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons]
              right; left
              exact Prod.ext (he.trans ht'_e.symm) (ht'_keq (he ▸ hx)).symm
          · have he_ne : e ≠ x := by
              intro h
              obtain ⟨u, hu, hue⟩ := List.mem_map.mp hmem
              have hu_e : u.elem = x := by rw [← h]; exact (Prod.mk.inj hue).1
              have hmem_f : (u.elem, u.key) ∈ (rest.map FibTree.entries).flatten :=
                List.mem_flatten.mpr ⟨u.entries, List.mem_map.mpr ⟨u, hu, rfl⟩, u.root_mem_entries⟩
              exact hx_not_rest (List.mem_map.mpr ⟨(u.elem, u.key), hmem_f, hu_e⟩)
            refine ⟨fun _ ↦ ?_, fun h ↦ (he_ne h).elim⟩
            simp [hmem]
        · intro k0 hk0 _ hlt0
          have hm := hmin_t k0 (fun p hp ↦ hk0 p (by simp [hp])) (fun _ h ↦ nomatch h) hlt0
          simp only [List.map_cons, List.mem_cons] at hm
          simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons]
          rcases hm with hm | hm
          · exact Or.inr (Or.inl hm)
          · exact Or.inl hm

end DecreaseKey

end Papers.arxiv_2504_17327
