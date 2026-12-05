module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring

/-!
# Cycle Embeddings, Arc Walks, Chordlessness, and Corona Subgraphs

This module extracts `ZMod g`-indexed cycle embeddings from graph cycles, defines cycle arc walks
`cycleArcWalk`, establishes cycle closure when appending an external return path, proves
chordlessness of cycles at girth, and defines the corona subgraph `cycleCoronaSubgraph` used in the
formalization of `arXiv:2506.05861v1`.

## Main declarations

- `Papers.«arxiv-2506.05861».exists_cycleMap_of_isCycle`: extracts an injective `ZMod g`-indexed
  cycle map from any `G.Walk a a` satisfying `IsCycle`.
- `Papers.«arxiv-2506.05861».cycleArcWalk`,
  `Papers.«arxiv-2506.05861».cycleArcWalk_length`,
  `Papers.«arxiv-2506.05861».cycleArcWalk_getVert`,
  `Papers.«arxiv-2506.05861».mem_support_cycleArcWalk`,
  `Papers.«arxiv-2506.05861».cycleArcWalk_isPath`: traversal API for sub-arcs of a `ZMod g`-cycle.
- `Papers.«arxiv-2506.05861».isCycle_cycleArcWalk_append`: forms a cycle by closing a strict sub-arc
  with an externally-disjoint return path.
- `Papers.«arxiv-2506.05861».exists_arc_le_half_of_ne`: shorter cyclic arc (`2 * k ≤ g`) between two
  distinct elements of `ZMod g`.
- `Papers.«arxiv-2506.05861».cycle_adj_iff_of_egirth`: chordlessness of a `ZMod g`-cycle when
  `g ≤ G.egirth`.
- `Papers.«arxiv-2506.05861».cycleCoronaSubgraph`: the corona subgraph `Cor(C)` associated with a
  cycle `u` and pendant vertices `v`.

## Source correspondence

- `outline.tex` (`\cor{C}`): `cycleCoronaSubgraph`.
- `hardpart.tex` (`9-14`): `exists_cycleMap_of_isCycle`, `cycle_adj_iff_of_egirth`,
  `cycleCoronaSubgraph`.

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

section CycleWalks

variable {V : Type*}

/-- Extract an injective `ZMod g`-indexed cycle embedding (`g = c.length ≥ 3`) from any graph
cycle `c : G.Walk a a`. -/
theorem exists_cycleMap_of_isCycle {G : SimpleGraph V} {a : V} {c : G.Walk a a}
    (hc : c.IsCycle) :
    ∃ (h3 : 3 ≤ c.length) (u : ZMod c.length → V),
      let : NeZero c.length := ⟨by omega⟩
      Function.Injective u ∧ ∀ i : ZMod c.length, G.Adj (u i) (u (i + 1)) := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  let u : ZMod c.length → V := fun i ↦ c.getVert i.val
  refine ⟨h3, u, ?_, ?_⟩
  · intro i j hij
    have hnd : c.support.dropLast.Nodup := hc.nodup_dropLast_support
    have hlen : c.support.dropLast.length = c.length := by
      simp [SimpleGraph.Walk.length_support]
    have hi_lt : i.val < c.support.dropLast.length := by rw [hlen]; exact ZMod.val_lt i
    have hj_lt : j.val < c.support.dropLast.length := by rw [hlen]; exact ZMod.val_lt j
    have helem : ∀ k : ZMod c.length, ∀ hk : k.val < c.support.dropLast.length,
        c.support.dropLast[k.val]'hk = u k := fun k hk ↦ by
      rw [List.getElem_dropLast]
      exact (c.getVert_eq_support_getElem (ZMod.val_lt k).le).symm
    have hget : c.support.dropLast[i.val]'hi_lt = c.support.dropLast[j.val]'hj_lt := by
      rw [helem i hi_lt, helem j hj_lt, hij]
    have hinj_get := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨i.val, hi_lt⟩ : Fin c.support.dropLast.length) = ⟨j.val, hj_lt⟩ :=
      hinj_get hget
    exact ZMod.val_injective c.length (congrArg Fin.val hfin)
  · intro i
    have hi : i.val < c.length := ZMod.val_lt i
    have hadj := c.adj_getVert_succ hi
    have h1val : (1 : ZMod c.length).val = 1 := ZMod.val_one'' (by omega)
    by_cases hlast : i.val + 1 = c.length
    · have h0 : (i + 1).val = 0 := by
        rw [ZMod.val_add, h1val, hlast, Nat.mod_self]
      have hstart : c.getVert (i.val + 1) = c.getVert 0 := by
        rw [hlast, c.getVert_length, c.getVert_zero]
      simpa [u, h0, hstart] using hadj
    · have hsuc : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add_of_lt (by rw [h1val]; omega), h1val]
      simpa [u, hsuc] using hadj

/-- Walk of length `k` along a `ZMod g`-indexed cycle starting at `u i`. -/
def cycleArcWalk {G : SimpleGraph V} {g : ℕ} [NeZero g] (u : ZMod g → V)
    (hu : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) :
    (k : ℕ) → G.Walk (u i) (u (i + (k : ZMod g)))
  | 0 => SimpleGraph.Walk.copy .nil rfl (by simp)
  | k + 1 =>
    (cycleArcWalk u hu i k).concat (by
      have h := hu (i + (k : ZMod g))
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h)

/-- The length of `cycleArcWalk u hu i k` is `k`. -/
@[simp]
theorem cycleArcWalk_length {G : SimpleGraph V} {g : ℕ} [NeZero g] (u : ZMod g → V)
    (hu : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) (k : ℕ) :
    (cycleArcWalk u hu i k).length = k := by
  induction k with
  | zero => simp [cycleArcWalk]
  | succ k ih => simp [cycleArcWalk, ih]

/-- The `m`-th vertex along `cycleArcWalk u hu i k` (`m ≤ k`) is `u (i + m)`. -/
theorem cycleArcWalk_getVert {G : SimpleGraph V} {g : ℕ} [NeZero g] (u : ZMod g → V)
    (hu : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) (k m : ℕ) (hm : m ≤ k) :
    (cycleArcWalk u hu i k).getVert m = u (i + (m : ZMod g)) := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp [cycleArcWalk]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hmk
    · calc (cycleArcWalk u hu i (k + 1)).getVert (k + 1)
          = (cycleArcWalk u hu i (k + 1)).getVert (cycleArcWalk u hu i (k + 1)).length := by
            rw [cycleArcWalk_length]
        _ = u (i + ((k + 1 : ℕ) : ZMod g)) := SimpleGraph.Walk.getVert_length _
    · rw [cycleArcWalk, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
      split_ifs with hlt
      · exact ih m (Nat.le_of_lt_succ hmk)
      · rw [cycleArcWalk_length] at hlt
        omega

/-- Every vertex in the support of `cycleArcWalk u hu i k` has the form `u (i + m)` for `m ≤ k`. -/
theorem mem_support_cycleArcWalk {G : SimpleGraph V} {g : ℕ} [NeZero g] (u : ZMod g → V)
    (hu : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) (k : ℕ) {z : V}
    (hz : z ∈ (cycleArcWalk u hu i k).support) :
    ∃ m ≤ k, z = u (i + (m : ZMod g)) := by
  induction k with
  | zero =>
    simp only [cycleArcWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hz
    exact ⟨0, le_rfl, by simpa using hz⟩
  | succ k ih =>
    simp only [cycleArcWalk, SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨m, hm, rfl⟩ := ih hz
      exact ⟨m, Nat.le_succ_of_le hm, rfl⟩
    · exact ⟨k + 1, le_rfl, rfl⟩

/-- Any strict sub-arc `k < g` of an injective `ZMod g`-cycle is a path. -/
theorem cycleArcWalk_isPath {G : SimpleGraph V} {g : ℕ} [NeZero g] (u : ZMod g → V)
    (hu : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (hinj : Function.Injective u)
    (i : ZMod g) {k : ℕ} (hk : k < g) :
    (cycleArcWalk u hu i k).IsPath := by
  induction k with
  | zero =>
    simp [cycleArcWalk]
  | succ k ih =>
    refine (ih (Nat.lt_of_succ_lt hk)).concat (fun hmem ↦ ?_) _
    obtain ⟨m, hm, heq⟩ := mem_support_cycleArcWalk u hu i k hmem
    have hmod : ((m : ZMod g)) = ((k + 1 : ℕ) : ZMod g) :=
      add_left_cancel (hinj heq.symm)
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hk] at hval
    omega

private lemma eq_of_walk_nil {G : SimpleGraph V} {a b : V} {q : G.Walk a b} (hq : q.Nil) :
    a = b := by
  cases hq; rfl

private lemma mem_support_tail_split_last {G : SimpleGraph V} {a b : V} {q : G.Walk a b}
    (hq_nil : ¬ q.Nil) {z : V} (hz : z ∈ q.support.tail) :
    z ∈ q.support.tail.dropLast ∨ z = b := by
  cases q with
  | nil => exact (hq_nil .nil).elim
  | cons _ q' =>
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hz ⊢
    rw [← q'.dropLast_support_concat, List.mem_append, List.mem_singleton] at hz
    exact hz

/-- Appending a return path `q : G.Walk (u (i + k)) (u i)` whose internal vertices lie outside
`Set.range u` (with `q.length = 1 → 2 ≤ k`) to `cycleArcWalk u hu i k` (`1 ≤ k < g`) yields a
cycle of length `k + q.length`. -/
theorem isCycle_cycleArcWalk_append {G : SimpleGraph V} {g : ℕ} [NeZero g] (u : ZMod g → V)
    (hu : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (hinj : Function.Injective u)
    (i : ZMod g) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < g)
    (q : G.Walk (u (i + (k : ZMod g))) (u i)) (hq : q.IsPath)
    (hq_ext : ∀ z ∈ q.support.tail.dropLast, z ∉ Set.range u)
    (hq_short : q.length = 1 → 2 ≤ k) :
    (cycleArcWalk u hu i k |>.append q).IsCycle ∧
      (cycleArcWalk u hu i k |>.append q).length = k + q.length := by
  let p := cycleArcWalk u hu i k
  have hp : p.IsPath := cycleArcWalk_isPath u hu hinj i hk
  have hp_len : p.length = k := cycleArcWalk_length u hu i k
  have hp_nil : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hq_nil : ¬ q.Nil := by
    intro hnil
    have heq : u (i + (k : ZMod g)) = u (i + 0) := by
      simpa using eq_of_walk_nil hnil
    have hmod : (k : ZMod g) = 0 := add_left_cancel (hinj heq)
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt hk, ZMod.val_zero] at hval
    omega
  have hq_pos : 1 ≤ q.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hq_nil
  have hdisj : p.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro z hzp hzq
    have hz_ne_ui : z ≠ u i := by
      have hnd := hp.support_nodup
      rw [← SimpleGraph.Walk.cons_support_tail hp_nil, List.nodup_cons,
        SimpleGraph.Walk.support_tail_of_not_nil p hp_nil] at hnd
      exact fun heq ↦ hnd.1 (heq ▸ hzp)
    have hz_in_p : z ∈ p.support := List.mem_of_mem_tail hzp
    obtain ⟨m, _, rfl⟩ := mem_support_cycleArcWalk u hu i k hz_in_p
    rcases mem_support_tail_split_last hq_nil hzq with hdrop | hlast
    · exact hq_ext _ hdrop ⟨_, rfl⟩
    · exact hz_ne_ui hlast
  have hlen_gt : 1 < p.length ∨ 1 < q.length := by
    rcases Nat.eq_or_lt_of_le hq_pos with hq1 | hq2
    · left; have := hq_short hq1.symm; omega
    · exact Or.inr hq2
  exact ⟨hp.isCycle_append hq hdisj hlen_gt, by simp⟩

/-- Any two distinct elements `i ≠ j` in `ZMod g` are joined by a cyclic arc of length `k`
satisfying `1 ≤ k` and `2 * k ≤ g`. -/
theorem exists_arc_le_half_of_ne {g : ℕ} [NeZero g] (i j : ZMod g) (hij : i ≠ j) :
    ∃ (a b : ZMod g) (k : ℕ), (a = i ∧ b = j ∨ a = j ∧ b = i) ∧
      1 ≤ k ∧ 2 * k ≤ g ∧ b = a + (k : ZMod g) := by
  have hk1_pos : 0 < (j - i).val := by
    rw [ZMod.val_pos]; exact sub_ne_zero.mpr hij.symm
  have hk2_pos : 0 < (i - j).val := by
    rw [ZMod.val_pos]; exact sub_ne_zero.mpr hij
  have hsum_zero : ((j - i).val + (i - j).val) % g = 0 := by
    have h0 : (j - i) + (i - j) = (0 : ZMod g) := by ring
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_add, ZMod.val_zero] at hv
    exact hv
  have hsum_lt : (j - i).val + (i - j).val < 2 * g := by
    have hlt := add_lt_add (ZMod.val_lt (j - i)) (ZMod.val_lt (i - j))
    omega
  have hsum : (j - i).val + (i - j).val = g := by
    by_cases hlt : (j - i).val + (i - j).val < g
    · rw [Nat.mod_eq_of_lt hlt] at hsum_zero
      omega
    · have hsub : ((j - i).val + (i - j).val) - g < g := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hsum_zero
      omega
  rcases le_total (j - i).val (i - j).val with hle | hle
  · refine ⟨i, j, (j - i).val, Or.inl ⟨rfl, rfl⟩, hk1_pos, by omega, ?_⟩
    simp
  · refine ⟨j, i, (i - j).val, Or.inr ⟨rfl, rfl⟩, hk2_pos, by omega, ?_⟩
    simp

private lemma not_adj_cycle_of_egirth {G : SimpleGraph V} {g : ℕ} [NeZero g]
    (hgirth : (g : ℕ∞) ≤ G.egirth) (u : ZMod g → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1)))
    {i j : ZMod g} (hadj : G.Adj (u i) (u j)) (hp : j ≠ i + 1) (hm : i ≠ j + 1) : False := by
  obtain ⟨a, b, k, hpair, hk1, hk2, rfl⟩ :=
    exists_arc_le_half_of_ne i j (fun h ↦ hadj.ne (congrArg u h))
  have hk_ne_one : k ≠ 1 := by
    rintro rfl
    rcases hpair with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact hp (by simpa using hb.symm)
    · exact hm (by simpa using ha.symm)
  have hadj_ba : G.Adj (u (a + (k : ZMod g))) (u a) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, ha⟩
    · exact hadj.symm
    · rw [ha]; exact hadj
  have hk_lt : k < g := by have := NeZero.pos g; omega
  let q : G.Walk (u (a + (k : ZMod g))) (u a) := .cons hadj_ba .nil
  have hcyc := isCycle_cycleArcWalk_append u hu_adj hu_inj a hk1 hk_lt q
    (by simp [q, SimpleGraph.Walk.isPath_def, hadj_ba.ne])
    (by simp [q]) (fun _ ↦ by omega)
  have hle := hcyc.1.egirth_le_length
  rw [hcyc.2] at hle
  have hg : k + q.length < g := by simp [q]; omega
  have : ((k + q.length : ℕ) : ℕ∞) < (g : ℕ∞) := Nat.cast_lt.mpr hg
  exact absurd (hgirth.trans hle) (not_le_of_gt this)

/-- Any `ZMod g`-cycle in a graph of extended girth `≥ g` has no chords: two cycle vertices `u i`
and `u j` are adjacent iff `j = i + 1` or `j = i - 1`. -/
theorem cycle_adj_iff_of_egirth {G : SimpleGraph V} {g : ℕ} [NeZero g]
    (hgirth : (g : ℕ∞) ≤ G.egirth) (u : ZMod g → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1)))
    (i j : ZMod g) :
    G.Adj (u i) (u j) ↔ j = i + 1 ∨ j = i - 1 := by
  constructor
  · intro hadj
    by_contra hnot
    push Not at hnot
    exact not_adj_cycle_of_egirth hgirth u hu_inj hu_adj hadj hnot.1
      (fun h ↦ hnot.2 (eq_sub_iff_add_eq.mpr h.symm))
  · rintro (rfl | rfl)
    · exact hu_adj i
    · simpa [sub_add_cancel] using (hu_adj (i - 1)).symm

/-- The corona subgraph $\mathrm{Cor}(C)$ associated with a `ZMod g`-cycle `u` and pendant
neighbors `v` (`v_i ~ u_i`). -/
def cycleCoronaSubgraph {G : SimpleGraph V} {g : ℕ} (u v : ZMod g → V)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1)))
    (hv_adj : ∀ t : ZMod g, G.Adj (u t) (v t)) : G.Subgraph where
  verts := Set.range u ∪ Set.range v
  Adj x y :=
    (∃ t : ZMod g, (x = u t ∧ y = u (t + 1)) ∨ (x = u (t + 1) ∧ y = u t)) ∨
    (∃ t : ZMod g, (x = u t ∧ y = v t) ∨ (x = v t ∧ y = u t))
  adj_sub h := by
    rcases h with ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hu_adj t
    · exact (hu_adj t).symm
    · exact hv_adj t
    · exact (hv_adj t).symm
  edge_vert h := by
    rcases h with ⟨t, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨t, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inl ⟨t + 1, rfl⟩
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨t, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨t, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact Or.inl ⟨t, Or.inr ⟨hy, hx⟩⟩
    · exact Or.inl ⟨t, Or.inl ⟨hy, hx⟩⟩
    · exact Or.inr ⟨t, Or.inr ⟨hy, hx⟩⟩
    · exact Or.inr ⟨t, Or.inl ⟨hy, hx⟩⟩⟩

/-- Vertex set characterization of `cycleCoronaSubgraph`. -/
@[simp, grind =]
theorem cycleCoronaSubgraph_verts {G : SimpleGraph V} {g : ℕ} (u v : ZMod g → V)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1)))
    (hv_adj : ∀ t : ZMod g, G.Adj (u t) (v t)) :
    (cycleCoronaSubgraph u v hu_adj hv_adj).verts = Set.range u ∪ Set.range v := rfl

/-- Adjacency characterization of `cycleCoronaSubgraph`. -/
@[simp, grind =]
theorem cycleCoronaSubgraph_adj {G : SimpleGraph V} {g : ℕ} (u v : ZMod g → V)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1)))
    (hv_adj : ∀ t : ZMod g, G.Adj (u t) (v t)) (x y : V) :
    (cycleCoronaSubgraph u v hu_adj hv_adj).Adj x y ↔
      (∃ t : ZMod g, (x = u t ∧ y = u (t + 1)) ∨ (x = u (t + 1) ∧ y = u t)) ∨
      (∃ t : ZMod g, (x = u t ∧ y = v t) ∨ (x = v t ∧ y = u t)) := Iff.rfl

end CycleWalks

end Papers.arxiv_2506_05861
