module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hamrick, Gary Hu, "Lower Bounds on
   Intersection Families for Certain Graphs", arXiv:2510.18064 (v2),
   https://arxiv.org/abs/2510.18064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Perm.Basic

/-!
# Catalan BFS Spanning-Tree Canonicalization of 6-Vertex Host Graphs

This module formalizes 15-bit edge-mask simple graphs on `Fin 6`, proves a greedy Catalan
breadth-first spanning-tree ordering lemma for arbitrary finite connected 6-vertex simple graphs,
and canonicalizes every connected 6-vertex graph with 7 or 8 edges up to graph isomorphism onto
the 19 (resp. 22) canonical 15-bit host masks.

## Main declarations

* `Papers.«arxiv-2510.18064».pairBitIdx`, `Papers.«arxiv-2510.18064».maskAdjBool`,
  `Papers.«arxiv-2510.18064».graphOfMask`, `Papers.«arxiv-2510.18064».maskOfGraph`: 15-bit mask
  encoding and decoding of simple graphs on `Fin 6`.
* `Papers.«arxiv-2510.18064».canonMasks7`, `Papers.«arxiv-2510.18064».canonMasks8`: canonical
  isomorphism-class representatives for connected 6-vertex graphs with 7 and 8 edges.
* `Papers.«arxiv-2510.18064».exists_iso_canonSevenMask`,
  `Papers.«arxiv-2510.18064».exists_iso_canonEightMask`: every connected 6-vertex graph with 7
  (resp. 8) edges is isomorphic to `graphOfMask cm` for some `cm ∈ canonMasks7` (`canonMasks8`).

## Source correspondence

* Section 5 (`arXiv:2510.18064v2`, `main3.tex`, lines 275–281,
  Theorem 5.3): reduction of connected 6-vertex host graphs with 7 or 8 edges up to graph
  isomorphism.
-/

public section

namespace Papers.arxiv_2510_18064

open Finset SimpleGraph

/-! ### 15-Bit Edge-Mask Graphs on `Fin 6` -/

/-- Lexicographic bit index `0..14` assigned to an unordered pair of distinct vertices in
`Fin 6`. -/
@[expose] def pairBitIdx (u v : Fin 6) : ℕ :=
  let a : ℕ := min u.1 v.1; let b : ℕ := max u.1 v.1
  a * (11 - a) / 2 + b - a - 1

/-- `pairBitIdx` is symmetric in its two vertex arguments. -/
theorem pairBitIdx_comm (u v : Fin 6) : pairBitIdx u v = pairBitIdx v u := by
  simp only [pairBitIdx, Nat.min_comm, Nat.max_comm]

private def allEdgesVec : Vector (Fin 6 × Fin 6) 15 :=
  #v[(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
     (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

private def edgePair (i : Fin 15) : Fin 6 × Fin 6 := allEdgesVec.get i
private lemma edgePair_lt (i : Fin 15) : (edgePair i).1 < (edgePair i).2 := by revert i; decide
private lemma pairBitIdx_lt (u v : Fin 6) : pairBitIdx u v < 15 := by revert u v; decide
private lemma pairBitIdx_edgePair (i : Fin 15) :
    pairBitIdx (edgePair i).1 (edgePair i).2 = i.1 := by revert i; decide
private lemma edgePair_pairBitIdx {u v : Fin 6} (h : u < v) :
    edgePair ⟨pairBitIdx u v, pairBitIdx_lt u v⟩ = (u, v) := by revert u v h; decide

/-- Boolean adjacency predicate on `Fin 6` encoded by the lower 15 bits of `m`. -/
@[expose] def maskAdjBool (m : ℕ) (u v : Fin 6) : Bool := (u != v) && m.testBit (pairBitIdx u v)

/-- Characterizes `maskAdjBool m u v = true` in terms of inequality and bit testing. -/
theorem maskAdjBool_eq_true_iff (m : ℕ) (u v : Fin 6) :
    maskAdjBool m u v = true ↔ u ≠ v ∧ m.testBit (pairBitIdx u v) = true := by
  simp [maskAdjBool]

@[simp] theorem maskAdjBool_self (m : ℕ) (u : Fin 6) : maskAdjBool m u u = false := by
  simp [maskAdjBool]

/-- `maskAdjBool` is symmetric in its vertex arguments. -/
theorem maskAdjBool_comm (m : ℕ) (u v : Fin 6) : maskAdjBool m u v = maskAdjBool m v u := by
  have hne : (u != v) = (v != u) := by revert u v; decide
  rw [maskAdjBool, maskAdjBool, hne, pairBitIdx_comm]

@[simp] theorem maskAdjBool_and (m₁ m₂ : ℕ) (u v : Fin 6) :
    maskAdjBool (m₁ &&& m₂) u v = (maskAdjBool m₁ u v && maskAdjBool m₂ u v) := by
  simp only [maskAdjBool, Nat.testBit_and]; cases u != v <;> simp

/-- Simple graph on `Fin 6` whose edges are determined by the lower 15 bits of `m`. -/
def graphOfMask (m : ℕ) : SimpleGraph (Fin 6) where
  Adj u v := maskAdjBool m u v = true
  symm := ⟨fun _ _ h ↦ by rwa [maskAdjBool_comm] at h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Decidability of adjacency in `graphOfMask m`. -/
scoped instance instDecidableRelGraphOfMaskAdj (m : ℕ) : DecidableRel (graphOfMask m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (maskAdjBool m u v = true))

@[simp] theorem graphOfMask_adj (m : ℕ) (u v : Fin 6) :
    (graphOfMask m).Adj u v ↔ maskAdjBool m u v = true := Iff.rfl

@[simp] theorem graphOfMask_and (m₁ m₂ : ℕ) :
    graphOfMask (m₁ &&& m₂) = graphOfMask m₁ ⊓ graphOfMask m₂ := by
  ext u v; simp [Bool.and_eq_true]

private def bitMaskOf (p : Fin 15 → Bool) : ℕ :=
  (List.finRange 15).foldr (fun i acc ↦ if p i then (1 <<< i.1) ||| acc else acc) 0

private lemma bitMaskOf_lt (p : Fin 15 → Bool) : bitMaskOf p < 32768 := by
  suffices ∀ l : List (Fin 15),
      l.foldr (fun i acc ↦ if p i then (1 <<< i.1) ||| acc else acc) 0 < 2 ^ 15 from
    this (List.finRange 15)
  intro l; induction l with
  | nil => simp
  | cons i _ ih =>
    simp only [List.foldr_cons]; split_ifs
    · exact Nat.or_lt_two_pow
        (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) i.2) ih
    · exact ih

private lemma testBit_bitMaskOf (p : Fin 15 → Bool) (i : Fin 15) :
    (bitMaskOf p).testBit i.1 = p i := by
  suffices ∀ l : List (Fin 15),
      (l.foldr (fun j acc ↦ if p j then (1 <<< j.1) ||| acc else acc) 0).testBit i.1 = true ↔
        ∃ j ∈ l, j.1 = i.1 ∧ p j = true by
    apply Bool.eq_iff_iff.mpr; rw [bitMaskOf, this]
    exact ⟨fun ⟨j, _, hj, hp⟩ ↦ Fin.ext hj ▸ hp, fun hp ↦ ⟨i, List.mem_finRange i, rfl, hp⟩⟩
  intro l; induction l with
  | nil => simp
  | cons j _ ih =>
    simp only [List.foldr_cons, List.mem_cons]; split_ifs with hpj
    · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, ih]
      exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨j, Or.inl rfl, heq, hpj⟩)
          (fun ⟨q, hq, heq, hp⟩ ↦ ⟨q, Or.inr hq, heq, hp⟩),
        fun ⟨q, hq, heq, hp⟩ ↦ hq.elim (fun hqj ↦ Or.inl (hqj ▸ heq))
          (fun hqm ↦ Or.inr ⟨q, hqm, heq, hp⟩)⟩
    · rw [ih]
      exact ⟨fun ⟨q, hq, heq, hp⟩ ↦ ⟨q, Or.inr hq, heq, hp⟩,
        fun ⟨q, hq, heq, hp⟩ ↦ hq.elim (fun hqj ↦ absurd (hqj ▸ hp) hpj)
          (fun hqm ↦ ⟨q, hqm, heq, hp⟩)⟩

private lemma testBit_eq_false_of_lt_32768 {m k : ℕ} (hm : m < 32768) (hk : 15 ≤ k) :
    m.testBit k = false := by
  have hpow : (32768 : ℕ) ≤ 2 ^ k := by
    change 2 ^ 15 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by decide) hk
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow)

/-- Canonical 15-bit integer `< 32768` encoding a simple graph on `Fin 6`. -/
noncomputable def maskOfGraph (G : SimpleGraph (Fin 6)) : ℕ := by
  classical exact bitMaskOf (fun i ↦ decide (G.Adj (edgePair i).1 (edgePair i).2))

/-- Every graph mask produced by `maskOfGraph` is strictly less than `32768 = 2 ^ 15`. -/
theorem maskOfGraph_lt (G : SimpleGraph (Fin 6)) : maskOfGraph G < 32768 := by
  classical exact bitMaskOf_lt _

private lemma testBit_maskOfGraph (G : SimpleGraph (Fin 6)) (i : Fin 15) :
    (maskOfGraph G).testBit i.1 = true ↔ G.Adj (edgePair i).1 (edgePair i).2 := by
  classical simp only [maskOfGraph, testBit_bitMaskOf, decide_eq_true_eq]

@[simp]
theorem graphOfMask_maskOfGraph (G : SimpleGraph (Fin 6)) : graphOfMask (maskOfGraph G) = G := by
  ext u v; simp only [graphOfMask_adj, maskAdjBool, Bool.and_eq_true, bne_iff_ne]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · let idx : Fin 15 := ⟨pairBitIdx u v, pairBitIdx_lt u v⟩
    rw [show pairBitIdx u v = idx.1 from rfl, testBit_maskOfGraph, edgePair_pairBitIdx huv]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt huv, h⟩⟩
  · simp
  · let idx : Fin 15 := ⟨pairBitIdx v u, pairBitIdx_lt v u⟩
    rw [pairBitIdx_comm, show pairBitIdx v u = idx.1 from rfl, testBit_maskOfGraph,
      edgePair_pairBitIdx hvu, adj_comm]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt hvu, h⟩⟩

/-- Decoding and re-encoding any 15-bit mask `< 32768` recovers the mask. -/
theorem maskOfGraph_graphOfMask {m : ℕ} (hm : m < 32768) : maskOfGraph (graphOfMask m) = m := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 15
  · let i : Fin 15 := ⟨k, hk⟩; apply Bool.eq_iff_iff.mpr
    rw [show k = i.1 from rfl, testBit_maskOfGraph, graphOfMask_adj, maskAdjBool,
      Bool.and_eq_true, bne_iff_ne, pairBitIdx_edgePair]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt (edgePair_lt i), h⟩⟩
  · rw [testBit_eq_false_of_lt_32768 (maskOfGraph_lt _) (by omega),
      testBit_eq_false_of_lt_32768 hm (by omega)]

/-- `maskOfGraph` is injective on `SimpleGraph (Fin 6)`. -/
theorem maskOfGraph_injective : Function.Injective maskOfGraph :=
  Function.LeftInverse.injective graphOfMask_maskOfGraph

/-- If `G ≤ graphOfMask m`, then `maskOfGraph G` is a bitwise submask of `m`. -/
theorem maskOfGraph_and_eq_self_of_le {G : SimpleGraph (Fin 6)} {m : ℕ}
    (h : G ≤ graphOfMask m) : maskOfGraph G &&& m = maskOfGraph G := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
  cases hgk : (maskOfGraph G).testBit k
  · simp
  · by_cases hk : k < 15
    · let i : Fin 15 := ⟨k, hk⟩
      have hmadj := h ((testBit_maskOfGraph G i).mp hgk)
      rw [graphOfMask_adj, maskAdjBool, Bool.and_eq_true, pairBitIdx_edgePair] at hmadj
      exact hmadj.2
    · rw [testBit_eq_false_of_lt_32768 (maskOfGraph_lt G) (by omega)] at hgk; cases hgk

@[simp]
theorem maskOfGraph_inf (G₁ G₂ : SimpleGraph (Fin 6)) :
    maskOfGraph (G₁ ⊓ G₂) = maskOfGraph G₁ &&& maskOfGraph G₂ := by
  have hlt : maskOfGraph G₁ &&& maskOfGraph G₂ < 32768 :=
    lt_of_le_of_lt Nat.and_le_left (maskOfGraph_lt G₁)
  rw [← maskOfGraph_graphOfMask hlt, graphOfMask_and, graphOfMask_maskOfGraph,
    graphOfMask_maskOfGraph]

/-- Every subgraph of `graphOfMask m` is represented by a 15-bit submask of `m`. -/
theorem exists_mask_of_le_graphOfMask {G : SimpleGraph (Fin 6)} {m : ℕ} (h : G ≤ graphOfMask m) :
    ∃ m' < 32768, m' &&& m = m' ∧ G = graphOfMask m' :=
  ⟨maskOfGraph G, maskOfGraph_lt G, maskOfGraph_and_eq_self_of_le h,
    (graphOfMask_maskOfGraph G).symm⟩

private def edgeSym2 (i : Fin 15) : Sym2 (Fin 6) := s((edgePair i).1, (edgePair i).2)
private lemma nodup_map_edgeSym2 : ((List.finRange 15).map edgeSym2).Nodup := by decide

/-- The edge count of `graphOfMask m` equals the number of set bits among `0..14`. -/
theorem card_edgeFinset_graphOfMask (m : ℕ) :
    #(graphOfMask m).edgeFinset = ((List.range 15).filter m.testBit).length := by
  let L := ((List.finRange 15).filter (fun i ↦ m.testBit i.1)).map edgeSym2
  have hnodup : L.Nodup := nodup_map_edgeSym2.sublist (List.filter_sublist.map edgeSym2)
  have heq : (graphOfMask m).edgeFinset = L.toFinset := by
    ext e; rw [mem_edgeFinset, List.mem_toFinset]
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [mem_edgeSet, graphOfMask_adj, maskAdjBool, Bool.and_eq_true, bne_iff_ne,
        L, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      refine ⟨fun ⟨hne, hbit⟩ ↦ ?_, fun ⟨i, hbit, he⟩ ↦ ?_⟩
      · rcases lt_or_gt_of_ne hne with huv | hvu
        · exact ⟨⟨pairBitIdx u v, pairBitIdx_lt u v⟩, hbit,
            by simp [edgeSym2, edgePair_pairBitIdx huv]⟩
        · rw [pairBitIdx_comm] at hbit
          exact ⟨⟨pairBitIdx v u, pairBitIdx_lt v u⟩, hbit,
            by simp [edgeSym2, edgePair_pairBitIdx hvu, Sym2.eq_swap]⟩
      · have hlt := edgePair_lt i; have hp := pairBitIdx_edgePair i
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ne_of_lt hlt, hp.symm ▸ hbit⟩
        · rw [pairBitIdx_comm]; exact ⟨ne_of_gt hlt, hp.symm ▸ hbit⟩
  have hrange : List.range 15 = (List.finRange 15).map Fin.val := by decide
  rw [heq, List.toFinset_card_of_nodup hnodup, hrange, List.filter_map, List.length_map,
    List.length_map]; rfl

/-! ### Catalan BFS Ordering Lemma on Connected 6-Vertex Graphs -/

private lemma exists_frontier_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Finset V} {v₀ : V} (hv₀ : v₀ ∈ S) (hcard : #S < Fintype.card V) :
    ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
  classical
  have ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra h; push Not at h
    exact ne_of_lt hcard (by rw [Finset.eq_univ_iff_forall.mpr h, Finset.card_univ])
  have walk_step : ∀ {x z : V}, G.Walk x z → x ∈ S → z ∉ S → ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
    intro x z p hx hz; induction p with
    | nil => exact absurd hx hz
    | @cons a b _ hab _ ih => exact if hb : b ∈ S then ih hb hz else ⟨a, hx, b, hb, hab⟩
  exact walk_step (hconn v₀ y).some hv₀ hy

private structure BfsPrefix {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  v : ℕ → V
  inj : ∀ ⦃a b : ℕ⦄, a < k → b < k → v a = v b → a = b
  p : ℕ → ℕ
  p_lt : ∀ i, 0 < i → i < k → p i < i
  adj_parent : ∀ i, 0 < i → i < k → G.Adj (v (p i)) (v i)
  no_earlier_out : ∀ i, 0 < i → i < k → ∀ j < p i, ∀ w : V, (∀ m < i, w ≠ v m) → ¬ G.Adj (v j) w
  p_mono : ∀ i j, 0 < i → i ≤ j → j < k → p i ≤ p j

private noncomputable def bfsPrefixOne {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) : BfsPrefix G 1 :=
  { v := fun _ ↦ hconn.nonempty.some, inj := fun _ _ ha hb _ ↦ (by omega)
    p := fun _ ↦ 0, p_lt := fun _ hi hk ↦ (by omega), adj_parent := fun _ hi hk ↦ (by omega)
    no_earlier_out := fun _ hi hk ↦ (by omega), p_mono := fun _ _ hi _ hj ↦ (by omega) }

private noncomputable def bfsPrefixStep {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk1 : 1 ≤ k) (hklt : k < Fintype.card V)
    (P : BfsPrefix G k) : BfsPrefix G (k + 1) := by
  classical
  let S : Finset V := (Finset.range k).image P.v
  have hScard : #S = k := by
    rw [Finset.card_image_of_injOn fun a ha b hb h ↦
      P.inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h, Finset.card_range]
  have hv0 : P.v 0 ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk1)
  have hex : ∃ n : ℕ, n < k ∧ ∃ w ∉ S, G.Adj (P.v n) w := by
    obtain ⟨u, huS, w, hwS, hadj⟩ := exists_frontier_edge hconn hv0 (hScard ▸ hklt)
    rcases Finset.mem_image.mp huS with ⟨n, hn, rfl⟩
    exact ⟨n, Finset.mem_range.mp hn, w, hwS, hadj⟩
  let p_new : ℕ := Nat.find hex; have hp_lt : p_new < k := (Nat.find_spec hex).1
  let w_new : V := (Nat.find_spec hex).2.choose
  have hw_notMem : w_new ∉ S := (Nat.find_spec hex).2.choose_spec.1
  have hadj_new : G.Adj (P.v p_new) w_new := (Nat.find_spec hex).2.choose_spec.2
  have hw_ne : ∀ m < k, w_new ≠ P.v m := fun m hm h ↦
    hw_notMem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm))
  refine {
    v := fun n ↦ if n = k then w_new else P.v n
    inj := fun a b ha hb hab ↦ ?_
    p := fun n ↦ if n = k then p_new else P.p n
    p_lt := fun i hi hik ↦ if hi' : i = k then by simpa [hi'] using hp_lt
      else by simpa [hi'] using P.p_lt i hi (by omega)
    adj_parent := fun i hi hik ↦ ?_
    no_earlier_out := fun i hi hik j hj w hw ↦ ?_
    p_mono := fun i j hi hij hjk ↦ ?_ }
  · by_cases ha' : a = k <;> by_cases hb' : b = k
    · omega
    · simp only [ha', hb', ↓reduceIte] at hab; exact absurd hab (hw_ne b (by omega))
    · simp only [ha', hb', ↓reduceIte] at hab; exact absurd hab.symm (hw_ne a (by omega))
    · simp only [ha', hb', ↓reduceIte] at hab; exact P.inj (by omega) (by omega) hab
  · by_cases hi' : i = k
    · subst hi'; simp [ne_of_lt hp_lt, hadj_new]
    · have hik' : i < k := by omega
      simpa [hi', ne_of_lt (lt_trans (P.p_lt i hi hik') hik')] using P.adj_parent i hi hik'
  · by_cases hi' : i = k
    · subst hi'; simp only [↓reduceIte] at hj; simp only [ne_of_lt (lt_trans hj hp_lt), ↓reduceIte]
      have hwS : w ∉ S := fun hwS ↦ by
        rcases Finset.mem_image.mp hwS with ⟨m, hm, rfl⟩
        exact hw m (Finset.mem_range.mp hm) (by simp [ne_of_lt (Finset.mem_range.mp hm)])
      exact fun hadjw ↦ Nat.find_min hex hj ⟨lt_trans hj hp_lt, w, hwS, hadjw⟩
    · have hik' : i < k := (by omega); simp only [hi', ↓reduceIte] at hj
      simp only [ne_of_lt (lt_trans hj (lt_trans (P.p_lt i hi hik') hik')), ↓reduceIte]
      exact P.no_earlier_out i hi hik' j hj w fun m hmi ↦ by
        simpa [ne_of_lt (lt_trans hmi hik')] using hw m hmi
  · by_cases hj' : j = k
    · subst hj'; by_cases hi' : i = j
      · simp [hi']
      · simp only [hi', ↓reduceIte]; by_contra hlt; push Not at hlt
        exact P.no_earlier_out i hi (by omega) p_new hlt w_new
          (fun m hm ↦ hw_ne m (lt_trans hm (by omega))) hadj_new
    · simpa [show i ≠ k by omega, hj'] using P.p_mono i j hi hij (by omega)

private noncomputable def bfsPrefixSix {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : Fintype.card V = 6) (hconn : G.Connected) : BfsPrefix G 6 :=
  bfsPrefixStep hconn (by omega) (by omega) <| bfsPrefixStep hconn (by omega) (by omega) <|
  bfsPrefixStep hconn (by omega) (by omega) <| bfsPrefixStep hconn (by omega) (by omega) <|
  bfsPrefixStep hconn (by omega) (by omega) (bfsPrefixOne hconn)

/-! ### Enumeration of Catalan Candidate Host Masks and Lookup Verification -/

private abbrev ParentTuple := Fin 1 × Fin 2 × Fin 3 × Fin 4 × Fin 5
private def isMonoTuple (t : ParentTuple) : Bool :=
  let (p1, p2, p3, p4, p5) := t
  (p1.1 ≤ p2.1) && (p2.1 ≤ p3.1) && (p3.1 ≤ p4.1) && (p4.1 ≤ p5.1)
private def allParentTuples : List ParentTuple :=
  (List.finRange 1).flatMap fun p1 ↦ (List.finRange 2).flatMap fun p2 ↦
  (List.finRange 3).flatMap fun p3 ↦ (List.finRange 4).flatMap fun p4 ↦
  (List.finRange 5).map fun p5 ↦ (p1, p2, p3, p4, p5)
private def catalanTrees : List ParentTuple := allParentTuples.filter isMonoTuple

private lemma mem_catalanTrees_of_isMonoTuple (t : ParentTuple) (h : isMonoTuple t = true) :
    t ∈ catalanTrees := by
  refine List.mem_filter.mpr ⟨?_, h⟩
  rcases t with ⟨p1, p2, p3, p4, p5⟩; simp [allParentTuples, List.mem_finRange]

private def parentAt (t : ParentTuple) : Fin 6 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => t.1.1 | ⟨2, _⟩ => t.2.1.1
  | ⟨3, _⟩ => t.2.2.1.1 | ⟨4, _⟩ => t.2.2.2.1.1 | ⟨5, _⟩ => t.2.2.2.2.1
private def edgesBySecondIdx : List (Fin 15) :=
  [0, 1, 5, 2, 6, 9, 3, 7, 10, 12, 4, 8, 11, 13, 14]
private def treeMask (t : ParentTuple) : ℕ :=
  bitMaskOf fun i ↦ (edgePair i).1.1 == parentAt t (edgePair i).2
private def allowedExtra (t : ParentTuple) : List (Fin 15) :=
  edgesBySecondIdx.filter fun i ↦ decide (parentAt t (edgePair i).2 < (edgePair i).1.1)

private def chooseMasks : ℕ → List (Fin 15) → List ℕ
  | 0, _ => [0] | _ + 1, [] => []
  | r + 1, b :: bs =>
    (chooseMasks r bs).map (fun x ↦ (1 <<< b.1) ||| x) ++ chooseMasks (r + 1) bs
private def submaskOn (m : ℕ) : List (Fin 15) → ℕ
  | [] => 0
  | b :: bs => if m.testBit b.1 then (1 <<< b.1) ||| submaskOn m bs else submaskOn m bs
private def countOn (m : ℕ) (bs : List (Fin 15)) : ℕ := (bs.filter fun b ↦ m.testBit b.1).length

private lemma submaskOn_eq_zero_of_countOn_zero (m : ℕ) :
    ∀ bs : List (Fin 15), countOn m bs = 0 → submaskOn m bs = 0
  | [], _ => rfl
  | b :: bs, h => by
    have hb : m.testBit b.1 = false := Bool.eq_false_iff.mpr fun htb ↦ by simp [countOn, htb] at h
    simp [submaskOn, hb, submaskOn_eq_zero_of_countOn_zero m bs (by simpa [countOn, hb] using h)]

private lemma submaskOn_mem_chooseMasks (m : ℕ) :
    ∀ bs : List (Fin 15), submaskOn m bs ∈ chooseMasks (countOn m bs) bs
  | [] => by simp [countOn, submaskOn, chooseMasks]
  | b :: bs => by
    simp only [countOn, List.filter_cons, submaskOn]; split_ifs with hb
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, submaskOn_mem_chooseMasks m bs, rfl⟩)
    · cases hcnt : (bs.filter fun x ↦ m.testBit x.1).length with
      | zero => simp [submaskOn_eq_zero_of_countOn_zero m bs hcnt, chooseMasks]
      | succ _ =>
        exact List.mem_append_right _
          (by simpa [countOn, hcnt] using submaskOn_mem_chooseMasks m bs)

private lemma testBit_submaskOn (m : ℕ) (bs : List (Fin 15)) (i : Fin 15) :
    (submaskOn m bs).testBit i.1 = true ↔ i ∈ bs ∧ m.testBit i.1 = true := by
  induction bs with
  | nil => simp [submaskOn]
  | cons b bs ih =>
    simp only [submaskOn, List.mem_cons]; split_ifs with hb
    · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, ih]
      exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨Or.inl (Fin.ext heq).symm, heq ▸ hb⟩)
          (fun ⟨hm, hk⟩ ↦ ⟨Or.inr hm, hk⟩),
        fun ⟨hm, hk⟩ ↦ hm.elim (fun heq ↦ Or.inl (congrArg Fin.val heq.symm))
          (fun hm' ↦ Or.inr ⟨hm', hk⟩)⟩
    · rw [ih]
      exact ⟨fun ⟨hm, hk⟩ ↦ ⟨Or.inr hm, hk⟩,
        fun ⟨hm, hk⟩ ↦ hm.elim (fun heq ↦ absurd (heq ▸ hk) hb) (fun hm' ↦ ⟨hm', hk⟩)⟩

private lemma submaskOn_lt (m : ℕ) (bs : List (Fin 15)) : submaskOn m bs < 32768 := by
  suffices submaskOn m bs < 2 ^ 15 from this
  induction bs with
  | nil => simp [submaskOn]
  | cons b _ ih =>
    simp only [submaskOn]; split_ifs
    · exact Nat.or_lt_two_pow
        (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) b.2) ih
    · exact ih

private lemma edgesBySecondIdx_perm : List.Perm edgesBySecondIdx (List.finRange 15) := by decide
private lemma treeEdges_length_all :
    (allParentTuples.all fun t ↦
      (edgesBySecondIdx.filter fun i ↦ (edgePair i).1.1 == parentAt t (edgePair i).2).length ==
        5) = true := Eq.refl true
private def candidatesOfTree (extraCount : ℕ) (t : ParentTuple) : List ℕ :=
  (chooseMasks extraCount (allowedExtra t)).map (fun em ↦ treeMask t ||| em)

private lemma mask_mem_candidatesOfTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hV : Fintype.card V = 6) (hconn : G.Connected) :
    ∃ t ∈ catalanTrees, ∃ m : ℕ,
      Nonempty (G ≃g graphOfMask m) ∧ 5 ≤ #G.edgeFinset ∧
      m ∈ candidatesOfTree (#G.edgeFinset - 5) t := by
  let P := bfsPrefixSix hV hconn
  let vf : Fin 6 → V := fun i ↦ P.v i.1
  have hbij : Function.Bijective vf := (Fintype.bijective_iff_injective_and_card vf).mpr
    ⟨fun a b h ↦ Fin.ext (P.inj a.2 b.2 h), by simp [hV]⟩
  let e : Fin 6 ≃ V := Equiv.ofBijective vf hbij
  let G₀ : SimpleGraph (Fin 6) := G.comap e; let m : ℕ := maskOfGraph G₀
  have hiso : G ≃g graphOfMask m := (SimpleGraph.Iso.comap e G).symm.trans
    ((graphOfMask_maskOfGraph G₀).symm ▸ SimpleGraph.Iso.refl)
  let t : ParentTuple :=
    (⟨P.p 1, P.p_lt 1 (by decide) (by decide)⟩, ⟨P.p 2, P.p_lt 2 (by decide) (by decide)⟩,
     ⟨P.p 3, P.p_lt 3 (by decide) (by decide)⟩, ⟨P.p 4, P.p_lt 4 (by decide) (by decide)⟩,
     ⟨P.p 5, P.p_lt 5 (by decide) (by decide)⟩)
  have ht_mem : t ∈ catalanTrees := mem_catalanTrees_of_isMonoTuple t <| by
    simp only [isMonoTuple, Bool.and_eq_true, decide_eq_true_eq, t]
    exact ⟨⟨⟨P.p_mono 1 2 (by decide) (by decide) (by decide),
             P.p_mono 2 3 (by decide) (by decide) (by decide)⟩,
             P.p_mono 3 4 (by decide) (by decide) (by decide)⟩,
             P.p_mono 4 5 (by decide) (by decide) (by decide)⟩
  have hparent : ∀ b : Fin 6, 0 < b.1 → parentAt t b = P.p b.1 := fun b hpos ↦
    match b with
    | ⟨0, _⟩ => by simp at hpos
    | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
    | ⟨_ + 6, hb⟩ => by omega
  have hbit_tree : ∀ i : Fin 15, (edgePair i).1.1 = parentAt t (edgePair i).2 →
      m.testBit i.1 = true := fun i heq ↦ by
    have hb0 : 0 < (edgePair i).2.1 := lt_of_le_of_lt (Nat.zero_le _) (edgePair_lt i)
    refine (testBit_maskOfGraph G₀ i).mpr ?_
    change G.Adj (P.v (edgePair i).1.1) (P.v (edgePair i).2.1)
    rw [heq, hparent _ hb0]; exact P.adj_parent _ hb0 (edgePair i).2.2
  have hbit_forbid : ∀ i : Fin 15, (edgePair i).1.1 < parentAt t (edgePair i).2 →
      m.testBit i.1 = false := fun i hlt ↦ by
    have hb0 : 0 < (edgePair i).2.1 := lt_of_le_of_lt (Nat.zero_le _) (edgePair_lt i)
    rw [hparent _ hb0] at hlt
    refine Bool.eq_false_iff.mpr fun ht ↦ ?_
    have hadj : G.Adj (P.v (edgePair i).1.1) (P.v (edgePair i).2.1) :=
      (testBit_maskOfGraph G₀ i).mp ht
    exact P.no_earlier_out _ hb0 (edgePair i).2.2 _ hlt _
      (fun q hqb hc ↦ ne_of_gt hqb (P.inj (edgePair i).2.2 (lt_trans hqb (edgePair i).2.2) hc))
      hadj
  have hm_decomp : m = treeMask t ||| submaskOn m (allowedExtra t) := by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_or]
    by_cases hk : k < 15
    · let i : Fin 15 := ⟨k, hk⟩
      rw [show k = i.1 from rfl, show (treeMask t).testBit i.1 = _ from testBit_bitMaskOf _ i]
      rcases lt_trichotomy (edgePair i).1.1 (parentAt t (edgePair i).2) with hlt | heq | hgt
      · have hm0 := hbit_forbid i hlt
        have hna : (submaskOn m (allowedExtra t)).testBit i.1 = false := Bool.eq_false_iff.mpr
          fun h ↦ by rw [testBit_submaskOn, hm0] at h; exact Bool.noConfusion h.2
        simp [beq_false_of_ne (ne_of_lt hlt), hm0, hna]
      · simp [heq, hbit_tree i heq]
      · have ha : i ∈ allowedExtra t := List.mem_filter.mpr
          ⟨edgesBySecondIdx_perm.mem_iff.mpr (List.mem_finRange i), decide_eq_true hgt⟩
        rw [beq_false_of_ne (ne_of_gt hgt), Bool.false_or]
        apply Bool.eq_iff_iff.mpr; rw [testBit_submaskOn]
        exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩
    · have ht_lt : treeMask t < 32768 := bitMaskOf_lt _
      rw [testBit_eq_false_of_lt_32768 (maskOfGraph_lt G₀) (by omega),
        testBit_eq_false_of_lt_32768 ht_lt (by omega),
        testBit_eq_false_of_lt_32768 (submaskOn_lt m _) (by omega)]; rfl
  have hcard_eq : #G.edgeFinset = 5 + countOn m (allowedExtra t) := by
    have hrange : List.range 15 = (List.finRange 15).map Fin.val := by decide
    rw [SimpleGraph.Iso.card_edgeFinset_eq hiso, card_edgeFinset_graphOfMask, hrange,
      List.filter_map, List.length_map,
      (edgesBySecondIdx_perm.symm.filter (m.testBit ∘ Fin.val)).length_eq]
    change (edgesBySecondIdx.filter fun i ↦ m.testBit i.1).length = _
    have hsplit : ∀ l : List (Fin 15),
        (l.filter fun i ↦ m.testBit i.1).length =
          (l.filter fun i ↦ (edgePair i).1.1 == parentAt t (edgePair i).2).length +
          ((l.filter fun i ↦ decide (parentAt t (edgePair i).2 < (edgePair i).1.1)).filter
            fun i ↦ m.testBit i.1).length := by
      intro l; induction l with
      | nil => simp
      | cons i _ ih =>
        rcases lt_trichotomy (edgePair i).1.1 (parentAt t (edgePair i).2) with hlt | heq | hgt
        · simp [hbit_forbid i hlt, beq_false_of_ne (ne_of_lt hlt),
            show ¬ parentAt t (edgePair i).2 < (edgePair i).1.1 by omega, ih]
        · simp [hbit_tree i heq, heq, ih]; omega
        · simp only [List.filter_cons, beq_false_of_ne (ne_of_gt hgt), decide_eq_true hgt,
            ↓reduceIte]
          cases m.testBit i.1 <;> simp [ih]; omega
    rw [hsplit edgesBySecondIdx]
    have ht_all : t ∈ allParentTuples := (List.mem_filter.mp ht_mem).1
    exact congrArg (· + countOn m (allowedExtra t))
      (beq_iff_eq.mp (List.all_eq_true.mp treeEdges_length_all t ht_all))
  refine ⟨t, ht_mem, m, ⟨hiso⟩, by omega, ?_⟩
  rw [show #G.edgeFinset - 5 = countOn m (allowedExtra t) by omega, candidatesOfTree, List.mem_map]
  exact ⟨submaskOn m (allowedExtra t), submaskOn_mem_chooseMasks m (allowedExtra t), hm_decomp.symm⟩

/-! ### Lehmer Permutation Decoding and Canonical Mask Lookup Tables -/

/-- The 19 canonical 15-bit masks representing all isomorphism classes of connected 6-vertex
simple graphs with 7 edges. -/
@[expose] def canonMasks7 : List ℕ :=
  [127, 247, 254, 635, 671, 695, 701, 758, 761, 762, 923, 926, 954, 956, 1749, 1780, 1881, 1884,
   5907]

/-- The 22 canonical 15-bit masks representing all isomorphism classes of connected 6-vertex
simple graphs with 8 edges. -/
@[expose] def canonMasks8 : List ℕ :=
  [255, 510, 639, 703, 759, 763, 766, 927, 955, 957, 958, 1751, 1781, 1788, 1883, 1885, 1916,
   2012, 5873, 5911, 5941, 5948]

private def lehmerStep : List ℕ → ℕ → List (Fin 6) → List (Fin 6)
  | [], _, _ => [] | _ :: _, _, [] => []
  | f :: fs, r, x :: xs =>
    let q := (r / f) % (x :: xs).length
    ((x :: xs)[q]'(Nat.mod_lt _ (by simp))) :: lehmerStep fs (r % f) ((x :: xs).eraseIdx q)

private def lehmerList (idx : ℕ) : List (Fin 6) :=
  lehmerStep [120, 24, 6, 2, 1, 1] idx [0, 1, 2, 3, 4, 5]

private lemma perm_cons_eraseIdx {α : Type*} :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), List.Perm (l[i]'hi :: l.eraseIdx i) l
  | [], _, hi => by simp at hi | _ :: _, 0, _ => List.Perm.refl _
  | x :: xs, i + 1, hi =>
    (List.Perm.swap x _ _).trans ((perm_cons_eraseIdx xs i (Nat.lt_of_succ_lt_succ hi)).cons x)

private lemma lehmerStep_perm :
    ∀ (fs : List ℕ) (r : ℕ) (pool : List (Fin 6)),
      fs.length = pool.length → List.Perm (lehmerStep fs r pool) pool
  | [], _, [], _ => List.Perm.refl _
  | [], _, _ :: _, h => by simp at h | _ :: _, _, [], h => by simp at h
  | f :: fs, r, x :: xs, h => by
    simp only [lehmerStep]; set q := (r / f) % (x :: xs).length
    have hq : q < (x :: xs).length := Nat.mod_lt _ (by simp)
    have hlen : fs.length = ((x :: xs).eraseIdx q).length := by
      rw [List.length_eraseIdx_of_lt hq]; simp only [List.length_cons] at h ⊢; omega
    exact ((lehmerStep_perm fs (r % f) _ hlen).cons _).trans (perm_cons_eraseIdx (x :: xs) q hq)

private def lehmerFn (idx : ℕ) (u : Fin 6) : Fin 6 := ((lehmerList idx)[u.1]?).getD 0

private lemma lehmerFn_bijective (idx : ℕ) : Function.Bijective (lehmerFn idx) := by
  rw [Fintype.bijective_iff_surjective_and_card]; refine ⟨fun y ↦ ?_, rfl⟩
  have hy_base : y ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by revert y; decide
  have hperm := lehmerStep_perm [120, 24, 6, 2, 1, 1] idx [0, 1, 2, 3, 4, 5] rfl
  have hlen6 : (lehmerList idx).length = 6 := hperm.length_eq
  rcases List.mem_iff_getElem.mp (hperm.mem_iff.mpr hy_base) with ⟨i, hi, rfl⟩
  exact ⟨⟨i, hlen6 ▸ hi⟩, by simp [lehmerFn, lehmerList, List.getElem?_eq_getElem hi]⟩

private def permPullMask (m : ℕ) (f : Fin 6 → Fin 6) : ℕ :=
  bitMaskOf fun i ↦ maskAdjBool m (f (edgePair i).1) (f (edgePair i).2)

private lemma graphOfMask_permPullMask (m : ℕ) (e : Fin 6 ≃ Fin 6) :
    graphOfMask (permPullMask m e) = (graphOfMask m).comap e := by
  ext u v; simp only [graphOfMask_adj, comap_adj]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · let idx : Fin 15 := ⟨pairBitIdx u v, pairBitIdx_lt u v⟩
    rw [maskAdjBool, bne_iff_ne.mpr (ne_of_lt huv), Bool.true_and,
      show pairBitIdx u v = idx.1 from rfl, permPullMask, testBit_bitMaskOf,
      edgePair_pairBitIdx huv]
  · simp
  · let idx : Fin 15 := ⟨pairBitIdx v u, pairBitIdx_lt v u⟩
    rw [maskAdjBool, bne_iff_ne.mpr (ne_of_gt hvu), Bool.true_and, pairBitIdx_comm,
      show pairBitIdx v u = idx.1 from rfl, permPullMask, testBit_bitMaskOf,
      edgePair_pairBitIdx hvu, maskAdjBool_comm]

private def checkLookupPairs (canonMasks : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | c :: cs, p :: ps =>
    let ci := p / 1024
    (ci < canonMasks.length) &&
      (permPullMask ((canonMasks[ci]?).getD 0) (lehmerFn (p % 1024)) == c) &&
      checkLookupPairs canonMasks cs ps
  | _, _ => false

private lemma exists_iso_of_checkLookupPairs {canonMasks : List ℕ} :
    ∀ {cands codes : List ℕ}, checkLookupPairs canonMasks cands codes = true →
      ∀ m ∈ cands, ∃ cm ∈ canonMasks, Nonempty (graphOfMask m ≃g graphOfMask cm)
  | [], [], _, _, hm => by simp at hm
  | _ :: _, [], h, _, _ => by simp [checkLookupPairs] at h
  | [], _ :: _, h, _, _ => by simp [checkLookupPairs] at h
  | c :: cs, p :: ps, h, m, hm => by
    simp only [checkLookupPairs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases List.mem_cons.mp hm with rfl | hmem
    · rcases h.1 with ⟨hlt, hpull⟩
      rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hpull
      let cm := canonMasks[p / 1024]'hlt
      let eqv : Fin 6 ≃ Fin 6 := Equiv.ofBijective _ (lehmerFn_bijective (p % 1024))
      have hg : graphOfMask m = (graphOfMask cm).comap eqv :=
        hpull ▸ graphOfMask_permPullMask cm eqv
      exact ⟨cm, List.getElem_mem hlt, ⟨hg ▸ SimpleGraph.Iso.comap eqv (graphOfMask cm)⟩⟩
    · exact exists_iso_of_checkLookupPairs h.2 m hmem

private def checkLookupSlice (extraCount : ℕ) (canonMasks : List ℕ) (table : List (List ℕ))
    (start len : ℕ) : Bool :=
  ((catalanTrees.drop start).take len).zip ((table.drop start).take len) |>.all fun (t, codes) ↦
    checkLookupPairs canonMasks (candidatesOfTree extraCount t) codes

private lemma checkLookupSlice_sound {extraCount : ℕ} {canonMasks : List ℕ}
    {table : List (List ℕ)} {start len : ℕ} (hlen : table.length = catalanTrees.length)
    (hok : checkLookupSlice extraCount canonMasks table start len = true)
    {i : ℕ} (hi_ge : start ≤ i) (hi_lt : i < start + len) (hi_cat : i < catalanTrees.length)
    {m : ℕ} (hm : m ∈ candidatesOfTree extraCount (catalanTrees[i]'hi_cat)) :
    ∃ cm ∈ canonMasks, Nonempty (graphOfMask m ≃g graphOfMask cm) := by
  simp only [checkLookupSlice, List.all_eq_true] at hok
  let subT := (catalanTrees.drop start).take len; let subL := (table.drop start).take len
  have hi_sub : i - start < subT.length := by simp [subT]; omega
  have hi_subL : i - start < subL.length := by simp [subL, hlen]; omega
  have hlen_zip : i - start < (subT.zip subL).length := by simp [hi_sub, hi_subL]
  have hmem_zip : (subT[i - start]'hi_sub, subL[i - start]'hi_subL) ∈ subT.zip subL := by
    have := List.getElem_mem hlen_zip; rwa [List.getElem_zip] at this
  have ht_eq : subT[i - start]'hi_sub = catalanTrees[i]'hi_cat := by
    simp [subT, Nat.add_sub_of_le hi_ge]
  exact exists_iso_of_checkLookupPairs (ht_eq ▸ hok _ hmem_zip) m hm

private def catLookup7 : List (List ℕ) := [
  [0,24,2,26,4108,3,27,4109,4112,30,12,4098,36,13,4099,37,4118,4096,72,78,4097,73,79,4196,32,38,16,
  4101,4115,40,80,4100,76,4193,82,4114,4192,90,92,33,39,41,81,83,93],[1025,5121,1028,5124,8324,
  3075,6159,6161,5127,1042,8314,5138,6153,3085,6167,8312,10267,10277,6195,6205,11345,5130,5140,
  6155,6165,3088,10280,6197,11347,6208,11357,6211,6214,2081,2083,2093],[5145,1049,5148,1052,8384,
  6219,6221,5169,10243,8336,10319,6229,11303,8338,1120,5216,3145,6245,5172,10322,11305,6232,5218,
  6243,3148,6253,6256,2153],[5151,5175,10253,10313,8342,11297,1055,5162,8390,1066,6235,8348,5222,
  1126,6259,10332,5186,6238,5228,6262,3162],[10256,10316,5154,5178,8344,10330,5164,8350,5188,8392,
  5224,5230,1058,1068,1128],[120,3192,5242,6276,5243,6277,8208,3198,6266,5252,6267,5253,8214,9456,
  9462,9457,9463,18460,12328,12528,17473,9256,17472,12534,9262,12329,9257,9263],[5361,5384,5266,
  14506,14465,14347,7409,9480,15744,14471,16401,6290,14530,15721,16460,12370,17497,9298,17503,
  13400,13377],[5367,7415,15750,9486,16407,5390,14516,5276,14357,14540,6300,16474,12380,13406,
  9308],[10376,15536,7202,9368,15542,9374,7212,9416,9422,2200],[3216,144,6336,6337,8268,3240,9504,
  9505,18436,5312,5313,8292,12576,9322,9323],[7457,5409,9510,16485,5414,6342,16498,5318,14435,
  9332],[15512,10436,9392,15566,9398,7272],[3222,3246,18450,150,8282,8306],[15518,15560,10450],
  [240,242,4228,243,4229,4232,2288,6510,2289,6511,11748,6512,2292,11745,6514,11744,10486,10488,
  6513,6515,10489],[1265,1268,8696,6627,6629,2312,9720,9697,13797,9722,13795,9700,16775,16778,
  13585],[5487,10721,8462,11513,12769,6414,17594,14636,17596,15426],[10724,5490,8464,12772,14638,
  6416],[264,6648,6649,8676,6552,6553,11772,13606,16800,16801],[5529,9630,16989,6438,17636,16686],
  [10748,9608,14662],[3462,18570,11474],[15872],[4288,4289,4292,10528,10530,10531],[8486,11555,
  15468],[8488],[18648],[],[480,486,481,487,4700,488,484,4697,490,4696,498,500,489,491,501],[1528,
  5720,3553,6749,5722,6747,3556,6757,6760,2657],[5726,1534,6763,5732,6766,3570],[5728,5734,1536],
  [5624,5625,8796,12696,9826,9827],[5630,14939,9836],[7680],[8810],[],[10648,10650,10651],[15972],
  [],[],[]]

private def catLookup8 : List (List ℕ) := [
  [2048,0,3074,3084,1,3075,3085,7184,3072,24,3126,3073,25,3127,7244,2050,3086,4,3077,7181,3088,
  3128,3076,28,7241,3130,7180,7240,7198,7200,2051,3087,3089,3129,3131,7201,3078,3120,30,3079,3121,
  31,7258,3080,2060,18,7171,3091,3094,3134,7170,7192,7246,7206,3090,7247,42,3140,3081,2061,3095,
  3135,7207,3141,3122,3132,7168,7194,7204,7248,2120,7195,96,3169,3172,7205,3168,102,3182,3123,3133,
  7249,2121,3173,3183,32,3082,3124,7260,34,3092,7250,3138,44,3083,3093,2064,7209,3137,3143,7208,
  3170,3180,104,3125,7251,3136,3171,2124,3185,7261,3139,3142,3181,3184,2138,33,35,45,105],[4097,
  120,5242,5252,5123,5133,9233,5240,8219,12414,5147,11271,15413,4100,5254,5125,9231,5136,12416,
  5149,15411,11274,19487,14355,14358,6177,6179,10273,5246,12408,8229,11265,5157,15427,5248,4114,
  9225,5139,5142,12422,14341,19481,14352,15421,5163,11284,6183,10279,6189,12410,12420,14339,14349,
  19484,18552,9267,15435,15437,15445,9277,15451,6225,10321,10327,8232,11268,15430,5160,15424,11282,
  5166,10281,6185,6191,15448,15454,9280,10323,6227,10329,10333,10335,6237,1057],[4121,8195,5264,
  12456,11313,15371,5266,144,5312,5193,9293,4124,12458,15369,11316,5314,9291,5196,14415,14418,
  10297,12432,5288,8271,5199,15469,12434,18576,15375,15377,12480,14409,19460,9301,15475,10303,5290,
  12482,19457,14412,4192,5217,5220,5223,11362,6249,8274,15472,5202,15478,9304,10305,11360,5226,
  6251,6261],[4127,8205,12462,5270,15381,12438,8265,5294,15459,18582,12444,15383,12486,15461,19474,
  5276,5318,150,9307,12468,4138,11330,5324,14428,5210,12492,5300,14426,4198,11372,5234,8284,9310,
  5212,5236],[18584,8208,12440,12446,12464,8268,12488,4130,5272,5296,12470,12494,8282,5278,4140,
  5302,5320,5326,4200,152],[2168,3194,3204,3195,3205,7304,5360,6390,5361,6391,19704,11392,8432,
  15721,12298,15720,10486,14476,11393,12299,14477,6384,5366,6385,5367,19710,11398,10480,15726,
  14466,15727,8438,12308,11399,14467,12309,13672,10504,16745,20532,16744,10510,20546,13673,20533,
  20547,17472,17478,10400,17473,13376,16449,17479,16448,13382,10401],[4337,5384,12672,11625,15491,
  3218,11648,12649,15532,11434,15745,12340,16775,16562,16539,6408,12696,12655,21873,13696,16769,
  20490,15751,21575,16549,11458,15768,14508,15774,16608,21616,17520,10442,16473,16479],[4343,12678,
  5390,15501,12702,6414,21879,13702,21569,20500,11654,3228,15546,11444,16572,12354,11468,16614,
  14522,10452],[18704,12560,12566,12584,13488,6296,13494,12590,6302,6344],[2192,6432,6433,19746,
  3264,3265,7364,10528,14554,14555,5408,5409,19770,10534,20588,20589,8480,12386,12387,13424],[4385,
  6438,21939,5414,15579,20578,3270,15588,14564,12396],[18728,13464,12608,12614],[2198,19756,19780,
  7378],[18734],[240,3438,241,3439,7652,3440,244,7649,3442,7648,7414,7416,3441,3443,7417,6624,1264,
  10721,10724,10720,9486,15848,6625,10725,15849,10722,15846,9488,10723,6628,15851,15847,15850,
  18450,9489],[264,5624,5601,9701,5626,9699,5604,14823,14826,10609,6648,10745,10748,14727,16914,
  16873,16912,14730,16875,21669],[8673,5510,15963,12798,15965,19594,11774,17708,15660,15662],[8676,
  12800,5512,11776],[3480,3481,7676,10648,14866,14867,9510,15890,15891,21726],[5534,15987,21022,
  15684],[12824],[19996],[],[7456,7458,7459,18528],[19672],[],[],[],[2528,600,3673,3676,3672,606,
  3686,2529,3677,3687,3674,3684,608,3675,2532,3689,3685,3688,2546,609],[4600,5721,5724,5727,11866,
  6753,11864,5730,6755,6765],[4606,11876,5738,5740],[4608],[8600,12890,12891,13928],[12900],[],[],
  [],[19032],[],[],[],[]]

private lemma catalanTrees_len : catalanTrees.length = 42 := by decide
private lemma catLookup7_len : catLookup7.length = catalanTrees.length := by decide
private lemma catLookup8_len : catLookup8.length = catalanTrees.length := by decide
private lemma lookup7_slice_0 : checkLookupSlice 2 canonMasks7 catLookup7 0 9 = true := rfl
private lemma lookup7_slice_1 : checkLookupSlice 2 canonMasks7 catLookup7 9 33 = true := rfl
private lemma lookup8_slice_0 : checkLookupSlice 3 canonMasks8 catLookup8 0 2 = true := rfl
private lemma lookup8_slice_1 : checkLookupSlice 3 canonMasks8 catLookup8 2 5 = true := rfl
private lemma lookup8_slice_2 : checkLookupSlice 3 canonMasks8 catLookup8 7 35 = true := rfl

/-- Every connected 6-vertex simple graph with 7 edges is isomorphic to `graphOfMask cm` for one
of the 19 canonical masks `cm ∈ canonMasks7`. -/
theorem exists_iso_canonSevenMask {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hV : Fintype.card V = 6) (hconn : G.Connected)
    (hedges : #G.edgeFinset = 7) :
    ∃ cm ∈ canonMasks7, Nonempty (G ≃g graphOfMask cm) := by
  obtain ⟨t, ht_mem, m, ⟨hiso⟩, _, hm_cand⟩ := mask_mem_candidatesOfTree hV hconn
  rw [hedges] at hm_cand
  rcases List.mem_iff_getElem.mp ht_mem with ⟨i, hi, rfl⟩
  have hi42 : i < 42 := catalanTrees_len ▸ hi
  have ⟨cm, hcm, ⟨hiso_m⟩⟩ : ∃ cm ∈ canonMasks7, Nonempty (graphOfMask m ≃g graphOfMask cm) :=
    if h9 : i < 9 then
      checkLookupSlice_sound catLookup7_len lookup7_slice_0 (Nat.zero_le i) h9 hi hm_cand
    else
      checkLookupSlice_sound catLookup7_len lookup7_slice_1 (by omega) (by omega) hi hm_cand
  exact ⟨cm, hcm, ⟨hiso.trans hiso_m⟩⟩

/-- Every connected 6-vertex simple graph with 8 edges is isomorphic to `graphOfMask cm` for one
of the 22 canonical masks `cm ∈ canonMasks8`. -/
theorem exists_iso_canonEightMask {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hV : Fintype.card V = 6) (hconn : G.Connected)
    (hedges : #G.edgeFinset = 8) :
    ∃ cm ∈ canonMasks8, Nonempty (G ≃g graphOfMask cm) := by
  obtain ⟨t, ht_mem, m, ⟨hiso⟩, _, hm_cand⟩ := mask_mem_candidatesOfTree hV hconn
  rw [hedges] at hm_cand
  rcases List.mem_iff_getElem.mp ht_mem with ⟨i, hi, rfl⟩
  have hi42 : i < 42 := catalanTrees_len ▸ hi
  have ⟨cm, hcm, ⟨hiso_m⟩⟩ : ∃ cm ∈ canonMasks8, Nonempty (graphOfMask m ≃g graphOfMask cm) :=
    if h2 : i < 2 then
      checkLookupSlice_sound catLookup8_len lookup8_slice_0 (Nat.zero_le i) h2 hi hm_cand
    else if h7 : i < 7 then
      checkLookupSlice_sound catLookup8_len lookup8_slice_1 (by omega) h7 hi hm_cand
    else
      checkLookupSlice_sound catLookup8_len lookup8_slice_2 (by omega) (by omega) hi hm_cand
  exact ⟨cm, hcm, ⟨hiso.trans hiso_m⟩⟩

end Papers.arxiv_2510_18064
