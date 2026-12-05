module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.CycleEmbedding
public import Papers.arxiv_2511_09732.ShortLoopInterchangeability

import Mathlib.Tactic.Linarith

/-!
# Pairwise Cycle Intersections and Cyclic Decompositions

This module formalizes the cyclic path-stitching machinery and intersection decomposition
framework for Section 5.2 and Appendix B.2 of Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `modFin`, `cycNext`, `cycPrev`, `shiftFin`, `stitchPrefix`, `stitchWalk`, `isCycle_stitchWalk`,
  `isCycle_append_of_disjoint`: modular indexing and cyclic concatenation of alternating shared
  and separating walks into simple cycles.
* `IntersectsOverSinglePath`, `intersectsOverSinglePath_symm`,
  `intersectsOverSinglePath_nonempty`: predicate asserting that two cycles share a nonempty single
  simple path containing all shared vertices and shared edges.
* `CycleIntersectionDecomp`, `CycleIntersectionDecomp.symm`, `CycleIntersectionDecomp.shift`,
  `CycleIntersectionDecomp.Q_union_isCycle`,
  `CycleIntersectionDecomp.intersectsOverSinglePath_of_k_eq_one`: cyclic `k`-path intersection
  decomposition of two distinct intersecting cycles into `k ≥ 1` shared paths `P_i` alternating
  with `k` separating path pairs `(Q_i^{(1)}, Q_i^{(2)})` in the same cyclic order and
  orientation.
-/

@[expose] public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section CyclicWalkStitching

variable {V : Type*} {G : SimpleGraph V}

private lemma pairwise_rel_of_ne {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ ⦃a b⦄, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, hp, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at hp
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · exact hp.1 b hb
    · exact hsymm (hp.1 a ha)
    · exact pairwise_rel_of_ne hsymm hp.2 ha hb hne

private lemma exists_mem_edges_of_mem_support {u v : V} {w : G.Walk u v} (hnil : ¬ w.Nil)
    {x : V} (hx : x ∈ w.support) : ∃ e ∈ w.edges, x ∈ e := by
  classical
  obtain ⟨n, hnx, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hpos : 0 < w.length := Walk.not_nil_iff_lt_length.mp hnil
  by_cases hn : n < w.length
  · refine ⟨s(w.getVert n, w.getVert (n + 1)),
      (Walk.mk_mem_edges_iff_exists w).mpr ⟨n, hn, rfl⟩, ?_⟩
    rw [← hnx]; exact Sym2.mem_mk_left _ _
  · have hne : n = w.length := by omega
    subst hne
    refine ⟨s(w.getVert (w.length - 1), w.getVert w.length),
      (Walk.mk_mem_edges_iff_exists w).mpr
        ⟨w.length - 1, by omega, by rw [Nat.sub_add_cancel hpos]⟩, ?_⟩
    rw [← hnx]; exact Sym2.mem_mk_right _ _

/-- Modular index in `Fin k` for `0 < k`. -/
def modFin {k : ℕ} (hk : 0 < k) (m : ℕ) : Fin k :=
  ⟨m % k, Nat.mod_lt m hk⟩

/-- Cyclic successor on `Fin k` for `0 < k`. -/
def cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic predecessor on `Fin k` for `0 < k`. -/
def cycPrev {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ hk⟩

lemma cycNext_modFin {k : ℕ} (hk : 0 < k) (m : ℕ) :
    cycNext hk (modFin hk m) = modFin hk (m + 1) := by
  apply Fin.ext
  change (m % k + 1) % k = (m + 1) % k
  simp [Nat.add_mod]

lemma cycPrev_cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycPrev hk (cycNext hk i) = i := by
  apply Fin.ext
  change ((i.val + 1) % k + (k - 1)) % k = i.val
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have h1 : 1 + (k - 1) = k := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma cycNext_cycPrev {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycNext hk (cycPrev hk i) = i := by
  apply Fin.ext
  change ((i.val + (k - 1)) % k + 1) % k = i.val
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have h1 : k - 1 + 1 = k := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma cycNext_injective {k : ℕ} (hk : 0 < k) : Function.Injective (cycNext hk) :=
  fun _ _ h ↦ by simpa [cycPrev_cycNext] using congrArg (cycPrev hk) h

lemma cycPrev_injective {k : ℕ} (hk : 0 < k) : Function.Injective (cycPrev hk) :=
  fun _ _ h ↦ by simpa [cycNext_cycPrev] using congrArg (cycNext hk) h

lemma cycNext_ne_self {k : ℕ} (hk : 0 < k) (hk1 : 1 < k) (i : Fin k) :
    cycNext hk i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  change (i.val + 1) % k = i.val at hv
  by_cases hi : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have hi' : i.val + 1 = k := by omega
    rw [hi', Nat.mod_self] at hv; omega

lemma modFin_zero {k : ℕ} (hk : 0 < k) : modFin hk 0 = ⟨0, hk⟩ := by
  ext; simp [modFin]

lemma modFin_self {k : ℕ} (hk : 0 < k) : modFin hk k = ⟨0, hk⟩ := by
  ext; simp [modFin]

lemma modFin_lt {k : ℕ} (hk : 0 < k) {m : ℕ} (hm : m < k) :
    modFin hk m = ⟨m, hm⟩ := by
  ext; exact Nat.mod_eq_of_lt hm

/-- Cyclic index shift by `r : Fin k`. -/
def shiftFin {k : ℕ} (hk : 0 < k) (r i : Fin k) : Fin k :=
  ⟨(i.val + r.val) % k, Nat.mod_lt _ hk⟩

lemma shiftFin_injective {k : ℕ} (hk : 0 < k) (r : Fin k) :
    Function.Injective (shiftFin hk r) := by
  intro i j h
  have hv := congrArg Fin.val h
  change (i.val + r.val) % k = (j.val + r.val) % k at hv
  apply Fin.ext
  have hsub := congrArg (fun t ↦ (t + (k - r.val)) % k) hv
  rw [Nat.mod_add_mod, Nat.mod_add_mod, add_assoc, add_assoc] at hsub
  have hrk : r.val + (k - r.val) = k := by omega
  rw [hrk, Nat.add_mod_right, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hsub
  exact hsub

lemma shiftFin_surjective {k : ℕ} (hk : 0 < k) (r : Fin k) :
    Function.Surjective (shiftFin hk r) :=
  Finite.injective_iff_surjective.mp (shiftFin_injective hk r)

lemma cycNext_shiftFin {k : ℕ} (hk : 0 < k) (r i : Fin k) :
    cycNext hk (shiftFin hk r i) = shiftFin hk r (cycNext hk i) := by
  apply Fin.ext
  change ((i.val + r.val) % k + 1) % k = ((i.val + 1) % k + r.val) % k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod ((i.val + 1) % k), Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

/-- Partial concatenation of alternating walks `P i` and `Q i` for `0 ≤ i < m`. -/
def stitchPrefix {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) :
    (m : ℕ) → m ≤ k → G.Walk (a ⟨0, hk⟩) (a (modFin hk m))
  | 0, _ => Walk.copy Walk.nil rfl (by rw [modFin_zero])
  | m + 1, hm =>
    let prev := stitchPrefix hk P Q m (Nat.le_of_succ_le hm)
    let im : Fin k := ⟨m, hm⟩
    have hprev : modFin hk m = im := modFin_lt hk hm
    have hnext : cycNext hk im = modFin hk (m + 1) := by
      rw [← hprev, cycNext_modFin]
    (prev.copy rfl (congrArg a hprev)).append
      ((P im).append ((Q im).copy rfl (congrArg a hnext)))

/-- Closed walk obtained by concatenating `(P i)` and `(Q i)` over `i = 0, ..., k - 1`. -/
def stitchWalk {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) :
    G.Walk (a ⟨0, hk⟩) (a ⟨0, hk⟩) :=
  (stitchPrefix hk P Q k le_rfl).copy rfl (congrArg a (modFin_self hk))

private lemma take_finRange_succ {k m : ℕ} (hm : m + 1 ≤ k) :
    (List.finRange k).take (m + 1) = (List.finRange k).take m ++ [⟨m, hm⟩] := by
  have hlen : m < (List.finRange k).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hlen]
  simp [List.getElem_finRange]

private lemma length_stitchPrefix {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) (m : ℕ) (hm : m ≤ k) :
    (stitchPrefix hk P Q m hm).length =
      ∑ i ∈ (List.finRange k).take m |>.toFinset, ((P i).length + (Q i).length) := by
  classical
  induction m with
  | zero => simp [stitchPrefix]
  | succ m ih =>
    rw [stitchPrefix, Walk.length_append, Walk.length_copy, Walk.length_append, Walk.length_copy,
      ih (Nat.le_of_succ_le hm)]
    have htake := take_finRange_succ hm
    have hnodup : ((List.finRange k).take (m + 1)).Nodup := (List.nodup_finRange k).take
    rw [htake, List.nodup_append] at hnodup
    have hnot : (⟨m, hm⟩ : Fin k) ∉ ((List.finRange k).take m).toFinset := by
      rw [List.mem_toFinset]
      exact fun hmem ↦ hnodup.2.2 _ hmem _ (List.mem_singleton_self _) rfl
    rw [htake, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.union_comm, Finset.sum_union (Finset.disjoint_singleton_left.mpr hnot),
      Finset.sum_singleton, add_comm]

/-- Length of `stitchWalk hk P Q` equals the sum of all `(P i).length + (Q i).length`. -/
theorem length_stitchWalk {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) :
    (stitchWalk hk P Q).length = ∑ i : Fin k, ((P i).length + (Q i).length) := by
  classical
  rw [stitchWalk, Walk.length_copy, length_stitchPrefix]
  have hfull : ((List.finRange k).take k).toFinset = Finset.univ := by
    rw [List.take_of_length_le (by simp)]
    ext i; simp
  rw [hfull]

lemma edges_stitchPrefix {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) (m : ℕ) (hm : m ≤ k) :
    (stitchPrefix hk P Q m hm).edges =
      ((List.finRange k).take m).flatMap (fun i ↦ (P i).edges ++ (Q i).edges) := by
  induction m with
  | zero => simp [stitchPrefix]
  | succ m ih =>
    rw [stitchPrefix, Walk.edges_append, Walk.edges_copy, Walk.edges_append, Walk.edges_copy,
      ih (Nat.le_of_succ_le hm), take_finRange_succ hm, List.flatMap_append,
      List.flatMap_singleton]

/-- Exact edge list of `stitchWalk hk P Q`. -/
theorem edges_stitchWalk {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) :
    (stitchWalk hk P Q).edges =
      (List.finRange k).flatMap (fun i ↦ (P i).edges ++ (Q i).edges) := by
  rw [stitchWalk, Walk.edges_copy, edges_stitchPrefix, List.take_of_length_le (by simp)]

lemma mem_edges_stitchWalk_iff {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) (e : Sym2 V) :
    e ∈ (stitchWalk hk P Q).edges ↔ ∃ i : Fin k, e ∈ (P i).edges ∨ e ∈ (Q i).edges := by
  rw [edges_stitchWalk, List.mem_flatMap]
  simp [List.mem_finRange]

lemma support_tail_stitchPrefix {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) (m : ℕ) (hm : m ≤ k) :
    (stitchPrefix hk P Q m hm).support.tail =
      ((List.finRange k).take m).flatMap (fun i ↦ (P i).support.tail ++ (Q i).support.tail) := by
  induction m with
  | zero => simp [stitchPrefix]
  | succ m ih =>
    rw [stitchPrefix, Walk.tail_support_append, Walk.support_copy,
      Walk.tail_support_append, Walk.support_copy, ih (Nat.le_of_succ_le hm),
      take_finRange_succ hm, List.flatMap_append, List.flatMap_singleton]

/-- Tail support list of `stitchWalk hk P Q`. -/
theorem support_tail_stitchWalk {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) :
    (stitchWalk hk P Q).support.tail =
      (List.finRange k).flatMap (fun i ↦ (P i).support.tail ++ (Q i).support.tail) := by
  rw [stitchWalk, Walk.support_copy, support_tail_stitchPrefix, List.take_of_length_le (by simp)]

lemma mem_support_stitchPrefix_iff {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) (m : ℕ) (hm : m ≤ k) (x : V) :
    x ∈ (stitchPrefix hk P Q m hm).support ↔
      x = a ⟨0, hk⟩ ∨ ∃ i : Fin k, i.val < m ∧ (x ∈ (P i).support ∨ x ∈ (Q i).support) := by
  induction m with
  | zero =>
    simp [stitchPrefix]
  | succ m ih =>
    rw [stitchPrefix, Walk.mem_support_append_iff, Walk.support_copy, Walk.mem_support_append_iff,
      Walk.support_copy, ih (Nat.le_of_succ_le hm)]
    constructor
    · rintro ((rfl | ⟨i, him, hi⟩) | (hp | hq))
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt him, hi⟩
      · exact Or.inr ⟨⟨m, hm⟩, Nat.lt_succ_self m, Or.inl hp⟩
      · exact Or.inr ⟨⟨m, hm⟩, Nat.lt_succ_self m, Or.inr hq⟩
    · rintro (rfl | ⟨i, him, hi⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases hlt : i.val < m
        · exact Or.inl (Or.inr ⟨i, hlt, hi⟩)
        · have him' : i.val = m := by omega
          have heq : i = ⟨m, hm⟩ := Fin.ext him'
          subst heq
          exact Or.inr hi

lemma mem_support_stitchWalk_iff {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))) (x : V) :
    x ∈ (stitchWalk hk P Q).support ↔ ∃ i : Fin k, x ∈ (P i).support ∨ x ∈ (Q i).support := by
  rw [stitchWalk, Walk.support_copy, mem_support_stitchPrefix_iff]
  constructor
  · rintro (rfl | ⟨i, _, hi⟩)
    · exact ⟨⟨0, hk⟩, Or.inl (P ⟨0, hk⟩).start_mem_support⟩
    · exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact Or.inr ⟨i, i.isLt, hi⟩

/-- `stitchWalk` forms a simple cycle whenever each piece is a trail (with `P i` a path and
`Q i` having positive length and nodup tail support) and the edge and tail-support segments are
pairwise disjoint. -/
theorem isCycle_stitchWalk {k : ℕ} (hk : 0 < k) {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i)))
    (hP_path : ∀ i : Fin k, (P i).IsPath)
    (hQ_pos : ∀ i : Fin k, 0 < (Q i).length)
    (hQ_trail : ∀ i : Fin k, (Q i).IsTrail)
    (hQ_tail : ∀ i : Fin k, (Q i).support.tail.Nodup)
    (he_inner : ∀ i : Fin k, (P i).edges.Disjoint (Q i).edges)
    (he_outer : ∀ i j : Fin k, i ≠ j →
      ((P i).edges ++ (Q i).edges).Disjoint ((P j).edges ++ (Q j).edges))
    (ht_inner : ∀ i : Fin k, (P i).support.tail.Disjoint (Q i).support.tail)
    (ht_outer : ∀ i j : Fin k, i ≠ j →
      ((P i).support.tail ++ (Q i).support.tail).Disjoint
        ((P j).support.tail ++ (Q j).support.tail)) :
    (stitchWalk hk P Q).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, edges_stitchWalk, List.nodup_flatMap]
    refine ⟨fun i _ ↦ List.nodup_append.mpr ⟨(hP_path i).isTrail.edges_nodup,
      (hQ_trail i).edges_nodup, fun e he1 e' he2 heq ↦ he_inner i he1 (heq ▸ he2)⟩,
      (List.nodup_finRange k).imp fun {i j} hij ↦ he_outer i j hij⟩
  · intro hnil
    have hlen : 0 < (stitchWalk hk P Q).length := by
      rw [length_stitchWalk]
      have h0 := Finset.single_le_sum (f := fun i : Fin k ↦ (P i).length + (Q i).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hk⟩)
      have hpos := hQ_pos ⟨0, hk⟩
      omega
    rw [hnil, Walk.length_nil] at hlen
    omega
  · rw [support_tail_stitchWalk, List.nodup_flatMap]
    refine ⟨fun i _ ↦ List.nodup_append.mpr ⟨(hP_path i).support_nodup.tail,
      hQ_tail i, fun x hx1 y hy2 hxy ↦ ht_inner i hx1 (hxy ▸ hy2)⟩,
      (List.nodup_finRange k).imp fun {i j} hij ↦ ht_outer i j hij⟩

/-- Concatenation of two internally vertex-disjoint and edge-disjoint simple paths between
distinct vertices `u ≠ v` forms a simple cycle. -/
theorem isCycle_append_of_disjoint {u v : V} (huv : u ≠ v) (p : G.Walk u v) (q : G.Walk v u)
    (hp : p.IsPath) (hq : q.IsPath)
    (hdj_v : ∀ x : V, x ∈ p.support → x ∈ q.support → x = u ∨ x = v)
    (hdj_e : p.edges.Disjoint q.edges) :
    (p.append q).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨(Walk.isTrail_append _ _).mpr ⟨hp.isTrail, hq.isTrail, hdj_e⟩, ?_, ?_⟩
  · intro hnil
    have hlen := congrArg Walk.length hnil
    rw [Walk.length_append, Walk.length_nil] at hlen
    have hp_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
    omega
  · rw [Walk.tail_support_append, List.nodup_append]
    refine ⟨hp.support_nodup.tail, hq.support_nodup.tail, fun x hxp y hxq hxy ↦ ?_⟩
    subst hxy
    rcases hdj_v x (List.mem_of_mem_tail hxp) (List.mem_of_mem_tail hxq) with rfl | rfl
    · have hnd := hp.support_nodup
      rw [← List.cons_head_tail p.support_ne_nil, List.nodup_cons] at hnd
      exact hnd.1 (by simpa using hxp)
    · have hnd := hq.support_nodup
      rw [← List.cons_head_tail q.support_ne_nil, List.nodup_cons] at hnd
      exact hnd.1 (by simpa using hxq)

end CyclicWalkStitching

section SinglePathAndDecomp

variable {V : Type*}

/-- Two cycles `C₁, C₂ : G.cycleSpace` intersect over a single path if there exists a simple path
`p : G.Walk u v` whose vertex support equals `cycleVerts C₁ ∩ cycleVerts C₂` and whose edge list
equals `cycleEdges C₁ ∩ cycleEdges C₂` (as sets). -/
def IntersectsOverSinglePath [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] [Fintype V]
    (C₁ C₂ : G.cycleSpace) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
    (∀ x : V, x ∈ p.support ↔ x ∈ cycleVerts C₁ ∧ x ∈ cycleVerts C₂) ∧
    (∀ e : Sym2 V, e ∈ p.edges ↔ e ∈ cycleEdges C₁ ∧ e ∈ cycleEdges C₂)

lemma intersectsOverSinglePath_def [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype V] (C₁ C₂ : G.cycleSpace) :
    IntersectsOverSinglePath G C₁ C₂ ↔
      ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
        (∀ x : V, x ∈ p.support ↔ x ∈ cycleVerts C₁ ∧ x ∈ cycleVerts C₂) ∧
        (∀ e : Sym2 V, e ∈ p.edges ↔ e ∈ cycleEdges C₁ ∧ e ∈ cycleEdges C₂) :=
  Iff.rfl

lemma intersectsOverSinglePath_symm [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype V] {C₁ C₂ : G.cycleSpace} (h : IntersectsOverSinglePath G C₁ C₂) :
    IntersectsOverSinglePath G C₂ C₁ := by
  rcases h with ⟨u, v, p, hp, hv, he⟩
  refine ⟨u, v, p, hp, fun x ↦ ?_, fun e ↦ ?_⟩
  · rw [hv x, and_comm]
  · rw [he e, and_comm]

lemma intersectsOverSinglePath_nonempty [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype V] {C₁ C₂ : G.cycleSpace} (h : IntersectsOverSinglePath G C₁ C₂) :
    (cycleVerts C₁ ∩ cycleVerts C₂).Nonempty := by
  rcases h with ⟨u, _, p, _, hv, _⟩
  exact ⟨u, Finset.mem_inter.mpr ((hv u).mp p.start_mem_support)⟩

/-- Cyclic `k`-path intersection decomposition of two distinct intersecting cycles `γ₁, γ₂`:
circulations `w₁, w₂` start at `a 0` and traverse `k ≥ 1` shared paths `P_i : a_i → b_i` in the
same cyclic order and orientation, alternating with `k` separating path pairs
`Q₁ i, Q₂ i : b_i → a_{i+1}` covering all edges and vertices of `γ₁, γ₂`, with no shared vertices
or edges outside `⋃ P_i`. -/
structure CycleIntersectionDecomp (G : SimpleGraph V) (γ₁ γ₂ : SimpleCycle G) where
  /-- Number of shared paths (`k ≥ 1`). -/
  k : ℕ
  /-- Positivity of `k`. -/
  hk : 0 < k
  /-- Starting vertex of each shared path `P i`. -/
  a : Fin k → V
  /-- Ending vertex of each shared path `P i`. -/
  b : Fin k → V
  /-- Shared paths `P i` appearing in the same cyclic order and orientation in `w₁` and `w₂`. -/
  P : ∀ i : Fin k, G.Walk (a i) (b i)
  /-- Separating segments `Q₁ i` in `γ₁` from `b i` to `a (i + 1)`. -/
  Q₁ : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))
  /-- Separating segments `Q₂ i` in `γ₂` from `b i` to `a (i + 1)`. -/
  Q₂ : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i))
  /-- Closed cycle walk representing `γ₁`. -/
  w₁ : G.Walk (a ⟨0, hk⟩) (a ⟨0, hk⟩)
  /-- Closed cycle walk representing `γ₂`. -/
  w₂ : G.Walk (a ⟨0, hk⟩) (a ⟨0, hk⟩)
  /-- `w₁` is a simple cycle walk. -/
  hw₁ : w₁.IsCycle
  /-- `w₂` is a simple cycle walk. -/
  hw₂ : w₂.IsCycle
  /-- `w₁` represents `γ₁`. -/
  hγ₁ : SimpleCycle.ofWalk w₁ hw₁ = γ₁
  /-- `w₂` represents `γ₂`. -/
  hγ₂ : SimpleCycle.ofWalk w₂ hw₂ = γ₂
  /-- `w₁` is the cyclic concatenation of `(P i)` and `(Q₁ i)`. -/
  w₁_eq : w₁ = stitchWalk hk P Q₁
  /-- `w₂` is the cyclic concatenation of `(P i)` and `(Q₂ i)`. -/
  w₂_eq : w₂ = stitchWalk hk P Q₂
  /-- Each shared segment `P i` is a simple path. -/
  P_isPath : ∀ i : Fin k, (P i).IsPath
  /-- Each separating segment `Q₁ i` has positive length. -/
  Q₁_pos : ∀ i : Fin k, 0 < (Q₁ i).length
  /-- Each separating segment `Q₂ i` has positive length. -/
  Q₂_pos : ∀ i : Fin k, 0 < (Q₂ i).length
  /-- When `k > 1` or `a 0 ≠ b 0`, each `Q₁ i` is a simple path. -/
  Q₁_isPath : 1 < k ∨ a ⟨0, hk⟩ ≠ b ⟨0, hk⟩ → ∀ i : Fin k, (Q₁ i).IsPath
  /-- When `k > 1` or `a 0 ≠ b 0`, each `Q₂ i` is a simple path. -/
  Q₂_isPath : 1 < k ∨ a ⟨0, hk⟩ ≠ b ⟨0, hk⟩ → ∀ i : Fin k, (Q₂ i).IsPath
  /-- Every shared vertex lies on some `P i`. -/
  shared_vert : ∀ x : V, x ∈ w₁.support → x ∈ w₂.support → ∃ i : Fin k, x ∈ (P i).support
  /-- Every shared edge lies on some `P i`. -/
  shared_edge : ∀ e : Sym2 V, e ∈ w₁.edges → e ∈ w₂.edges → ∃ i : Fin k, e ∈ (P i).edges

namespace CycleIntersectionDecomp

variable {G : SimpleGraph V} {γ₁ γ₂ : SimpleCycle G}

/-- Total length identity along `γ₁`: `∑ |P_i| + ∑ |Q_i^{(1)}| = |γ₁|`. -/
theorem sum_lengths_left (d : CycleIntersectionDecomp G γ₁ γ₂) :
    (∑ i : Fin d.k, (d.P i).length) + (∑ i : Fin d.k, (d.Q₁ i).length) = γ₁.length := by
  have hlen : d.w₁.length = γ₁.length := by
    rw [← SimpleCycle.length_ofWalk d.w₁ d.hw₁, d.hγ₁]
  rw [← hlen, d.w₁_eq, length_stitchWalk, Finset.sum_add_distrib]

/-- Total length identity along `γ₂`: `∑ |P_i| + ∑ |Q_i^{(2)}| = |γ₂|`. -/
theorem sum_lengths_right (d : CycleIntersectionDecomp G γ₁ γ₂) :
    (∑ i : Fin d.k, (d.P i).length) + (∑ i : Fin d.k, (d.Q₂ i).length) = γ₂.length := by
  have hlen : d.w₂.length = γ₂.length := by
    rw [← SimpleCycle.length_ofWalk d.w₂ d.hw₂, d.hγ₂]
  rw [← hlen, d.w₂_eq, length_stitchWalk, Finset.sum_add_distrib]

lemma mem_edges_left_iff (d : CycleIntersectionDecomp G γ₁ γ₂) (e : Sym2 V) :
    e ∈ γ₁.edges ↔ e ∈ d.w₁.edges := by
  have h : (SimpleCycle.ofWalk d.w₁ d.hw₁).edges = γ₁.edges := congrArg SimpleCycle.edges d.hγ₁
  rw [← h, SimpleCycle.mem_edges_ofWalk_iff]

lemma mem_edges_right_iff (d : CycleIntersectionDecomp G γ₁ γ₂) (e : Sym2 V) :
    e ∈ γ₂.edges ↔ e ∈ d.w₂.edges := by
  have h : (SimpleCycle.ofWalk d.w₂ d.hw₂).edges = γ₂.edges := congrArg SimpleCycle.edges d.hγ₂
  rw [← h, SimpleCycle.mem_edges_ofWalk_iff]

lemma mem_support_left_iff (d : CycleIntersectionDecomp G γ₁ γ₂) (x : V) :
    x ∈ d.w₁.support ↔ ∃ e ∈ γ₁.edges, x ∈ e := by
  constructor
  · intro hx
    obtain ⟨e, hew, hxe⟩ := exists_mem_edges_of_mem_support d.hw₁.not_nil hx
    exact ⟨e, (d.mem_edges_left_iff e).mpr hew, hxe⟩
  · rintro ⟨e, he, hxe⟩
    exact d.w₁.mem_support_of_mem_edges ((d.mem_edges_left_iff e).mp he) hxe

lemma mem_support_right_iff (d : CycleIntersectionDecomp G γ₁ γ₂) (x : V) :
    x ∈ d.w₂.support ↔ ∃ e ∈ γ₂.edges, x ∈ e := by
  constructor
  · intro hx
    obtain ⟨e, hew, hxe⟩ := exists_mem_edges_of_mem_support d.hw₂.not_nil hx
    exact ⟨e, (d.mem_edges_right_iff e).mpr hew, hxe⟩
  · rintro ⟨e, he, hxe⟩
    exact d.w₂.mem_support_of_mem_edges ((d.mem_edges_right_iff e).mp he) hxe

private lemma edges_left_nodup_flat (d : CycleIntersectionDecomp G γ₁ γ₂) :
    ((List.finRange d.k).flatMap fun i ↦ (d.P i).edges ++ (d.Q₁ i).edges).Nodup := by
  rw [← edges_stitchWalk, ← d.w₁_eq]
  exact d.hw₁.isTrail.edges_nodup

private lemma edges_right_nodup_flat (d : CycleIntersectionDecomp G γ₁ γ₂) :
    ((List.finRange d.k).flatMap fun i ↦ (d.P i).edges ++ (d.Q₂ i).edges).Nodup := by
  rw [← edges_stitchWalk, ← d.w₂_eq]
  exact d.hw₂.isTrail.edges_nodup

private lemma support_tail_left_nodup_flat (d : CycleIntersectionDecomp G γ₁ γ₂) :
    ((List.finRange d.k).flatMap
      fun i ↦ (d.P i).support.tail ++ (d.Q₁ i).support.tail).Nodup := by
  rw [← support_tail_stitchWalk, ← d.w₁_eq]
  exact d.hw₁.support_nodup

private lemma support_tail_right_nodup_flat (d : CycleIntersectionDecomp G γ₁ γ₂) :
    ((List.finRange d.k).flatMap
      fun i ↦ (d.P i).support.tail ++ (d.Q₂ i).support.tail).Nodup := by
  rw [← support_tail_stitchWalk, ← d.w₂_eq]
  exact d.hw₂.support_nodup

lemma P_edges_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂) {i j : Fin d.k} (hij : i ≠ j) :
    (d.P i).edges.Disjoint (d.P j).edges := by
  have hp := (List.nodup_flatMap.mp d.edges_left_nodup_flat).2
  have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hp
    (List.mem_finRange i) (List.mem_finRange j) hij
  exact fun e h1 h2 ↦ hd (List.mem_append_left _ h1) (List.mem_append_left _ h2)

lemma Q₁_edges_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂) {i j : Fin d.k} (hij : i ≠ j) :
    (d.Q₁ i).edges.Disjoint (d.Q₁ j).edges := by
  have hp := (List.nodup_flatMap.mp d.edges_left_nodup_flat).2
  have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hp
    (List.mem_finRange i) (List.mem_finRange j) hij
  exact fun e h1 h2 ↦ hd (List.mem_append_right _ h1) (List.mem_append_right _ h2)

lemma Q₂_edges_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂) {i j : Fin d.k} (hij : i ≠ j) :
    (d.Q₂ i).edges.Disjoint (d.Q₂ j).edges := by
  have hp := (List.nodup_flatMap.mp d.edges_right_nodup_flat).2
  have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hp
    (List.mem_finRange i) (List.mem_finRange j) hij
  exact fun e h1 h2 ↦ hd (List.mem_append_right _ h1) (List.mem_append_right _ h2)

lemma P_Q₁_edges_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂) (i j : Fin d.k) :
    (d.P i).edges.Disjoint (d.Q₁ j).edges := by
  have hnd := List.nodup_flatMap.mp d.edges_left_nodup_flat
  by_cases hij : i = j
  · subst hij
    have hd := (List.nodup_append.mp (hnd.1 i (List.mem_finRange i))).2.2
    exact fun e h1 h2 ↦ hd e h1 e h2 rfl
  · have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hnd.2
      (List.mem_finRange i) (List.mem_finRange j) hij
    exact fun e h1 h2 ↦ hd (List.mem_append_left _ h1) (List.mem_append_right _ h2)

lemma P_Q₂_edges_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂) (i j : Fin d.k) :
    (d.P i).edges.Disjoint (d.Q₂ j).edges := by
  have hnd := List.nodup_flatMap.mp d.edges_right_nodup_flat
  by_cases hij : i = j
  · subst hij
    have hd := (List.nodup_append.mp (hnd.1 i (List.mem_finRange i))).2.2
    exact fun e h1 h2 ↦ hd e h1 e h2 rfl
  · have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hnd.2
      (List.mem_finRange i) (List.mem_finRange j) hij
    exact fun e h1 h2 ↦ hd (List.mem_append_left _ h1) (List.mem_append_right _ h2)

lemma Q₁_edges_notMem_right (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k)
    {e : Sym2 V} (he : e ∈ (d.Q₁ i).edges) : e ∉ d.w₂.edges := by
  intro he2
  have he1 : e ∈ d.w₁.edges := by
    rw [d.w₁_eq, mem_edges_stitchWalk_iff]; exact ⟨i, Or.inr he⟩
  obtain ⟨j, hj⟩ := d.shared_edge e he1 he2
  exact d.P_Q₁_edges_disjoint j i hj he

lemma Q₂_edges_notMem_left (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k)
    {e : Sym2 V} (he : e ∈ (d.Q₂ i).edges) : e ∉ d.w₁.edges := by
  intro he1
  have he2 : e ∈ d.w₂.edges := by
    rw [d.w₂_eq, mem_edges_stitchWalk_iff]; exact ⟨i, Or.inr he⟩
  obtain ⟨j, hj⟩ := d.shared_edge e he1 he2
  exact d.P_Q₂_edges_disjoint j i hj he

lemma Q₁_Q₂_edges_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂) (i j : Fin d.k) :
    (d.Q₁ i).edges.Disjoint (d.Q₂ j).edges := by
  intro e h1 h2
  apply d.Q₁_edges_notMem_right i h1
  rw [d.w₂_eq, mem_edges_stitchWalk_iff]
  exact ⟨j, Or.inr h2⟩

lemma P_edges_subset_left (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k) :
    ∀ e ∈ (d.P i).edges, e ∈ γ₁.edges := fun e he ↦ by
  rw [d.mem_edges_left_iff, d.w₁_eq, mem_edges_stitchWalk_iff]; exact ⟨i, Or.inl he⟩

lemma P_edges_subset_right (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k) :
    ∀ e ∈ (d.P i).edges, e ∈ γ₂.edges := fun e he ↦ by
  rw [d.mem_edges_right_iff, d.w₂_eq, mem_edges_stitchWalk_iff]; exact ⟨i, Or.inl he⟩

lemma Q₁_edges_subset_left (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k) :
    ∀ e ∈ (d.Q₁ i).edges, e ∈ γ₁.edges := fun e he ↦ by
  rw [d.mem_edges_left_iff, d.w₁_eq, mem_edges_stitchWalk_iff]; exact ⟨i, Or.inr he⟩

lemma Q₂_edges_subset_right (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k) :
    ∀ e ∈ (d.Q₂ i).edges, e ∈ γ₂.edges := fun e he ↦ by
  rw [d.mem_edges_right_iff, d.w₂_eq, mem_edges_stitchWalk_iff]; exact ⟨i, Or.inr he⟩

lemma Q₁_isTrail (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k) :
    (d.Q₁ i).IsTrail := by
  rw [Walk.isTrail_def]
  have hnd := (List.nodup_flatMap.mp d.edges_left_nodup_flat).1 i (List.mem_finRange i)
  exact (List.nodup_append.mp hnd).2.1

lemma Q₂_isTrail (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k) :
    (d.Q₂ i).IsTrail := by
  rw [Walk.isTrail_def]
  have hnd := (List.nodup_flatMap.mp d.edges_right_nodup_flat).1 i (List.mem_finRange i)
  exact (List.nodup_append.mp hnd).2.1

lemma Q₁_support_tail_nodup (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k) :
    (d.Q₁ i).support.tail.Nodup :=
  (List.nodup_append.mp
    ((List.nodup_flatMap.mp d.support_tail_left_nodup_flat).1 i (List.mem_finRange i))).2.1

lemma Q₂_support_tail_nodup (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k) :
    (d.Q₂ i).support.tail.Nodup :=
  (List.nodup_append.mp
    ((List.nodup_flatMap.mp d.support_tail_right_nodup_flat).1 i (List.mem_finRange i))).2.1

private lemma P_support_tail_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂)
    {i j : Fin d.k} (hij : i ≠ j) :
    (d.P i).support.tail.Disjoint (d.P j).support.tail := by
  have hp := (List.nodup_flatMap.mp d.support_tail_left_nodup_flat).2
  have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hp
    (List.mem_finRange i) (List.mem_finRange j) hij
  exact fun x h1 h2 ↦ hd (List.mem_append_left _ h1) (List.mem_append_left _ h2)

private lemma Q₁_support_tail_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂)
    {i j : Fin d.k} (hij : i ≠ j) :
    (d.Q₁ i).support.tail.Disjoint (d.Q₁ j).support.tail := by
  have hp := (List.nodup_flatMap.mp d.support_tail_left_nodup_flat).2
  have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hp
    (List.mem_finRange i) (List.mem_finRange j) hij
  exact fun x h1 h2 ↦ hd (List.mem_append_right _ h1) (List.mem_append_right _ h2)

private lemma Q₂_support_tail_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂)
    {i j : Fin d.k} (hij : i ≠ j) :
    (d.Q₂ i).support.tail.Disjoint (d.Q₂ j).support.tail := by
  have hp := (List.nodup_flatMap.mp d.support_tail_right_nodup_flat).2
  have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hp
    (List.mem_finRange i) (List.mem_finRange j) hij
  exact fun x h1 h2 ↦ hd (List.mem_append_right _ h1) (List.mem_append_right _ h2)

private lemma P_Q₁_support_tail_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂) (i j : Fin d.k) :
    (d.P i).support.tail.Disjoint (d.Q₁ j).support.tail := by
  have hnd := List.nodup_flatMap.mp d.support_tail_left_nodup_flat
  by_cases hij : i = j
  · subst hij
    have hd := (List.nodup_append.mp (hnd.1 i (List.mem_finRange i))).2.2
    exact fun x h1 h2 ↦ hd x h1 x h2 rfl
  · have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hnd.2
      (List.mem_finRange i) (List.mem_finRange j) hij
    exact fun x h1 h2 ↦ hd (List.mem_append_left _ h1) (List.mem_append_right _ h2)

private lemma P_Q₂_support_tail_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂) (i j : Fin d.k) :
    (d.P i).support.tail.Disjoint (d.Q₂ j).support.tail := by
  have hnd := List.nodup_flatMap.mp d.support_tail_right_nodup_flat
  by_cases hij : i = j
  · subst hij
    have hd := (List.nodup_append.mp (hnd.1 i (List.mem_finRange i))).2.2
    exact fun x h1 h2 ↦ hd x h1 x h2 rfl
  · have hd := pairwise_rel_of_ne (fun _ _ h ↦ h.symm) hnd.2
      (List.mem_finRange i) (List.mem_finRange j) hij
    exact fun x h1 h2 ↦ hd (List.mem_append_left _ h1) (List.mem_append_right _ h2)

private lemma mem_support_tail_Q₁_start_P (d : CycleIntersectionDecomp G γ₁ γ₂) (r : Fin d.k) :
    d.a r ∈ (d.Q₁ (cycPrev d.hk r)).support.tail := by
  have hnil : ¬ (d.Q₁ (cycPrev d.hk r)).Nil :=
    Walk.not_nil_iff_lt_length.mpr (d.Q₁_pos (cycPrev d.hk r))
  have hend := (d.Q₁ (cycPrev d.hk r)).end_mem_tail_support hnil
  have hveq : d.a (cycNext d.hk (cycPrev d.hk r)) = d.a r := congrArg d.a (cycNext_cycPrev d.hk r)
  exact (congrArg (· ∈ (d.Q₁ (cycPrev d.hk r)).support.tail) hveq).mp hend

private lemma mem_support_tail_Q₂_start_P (d : CycleIntersectionDecomp G γ₁ γ₂) (r : Fin d.k) :
    d.a r ∈ (d.Q₂ (cycPrev d.hk r)).support.tail := by
  have hnil : ¬ (d.Q₂ (cycPrev d.hk r)).Nil :=
    Walk.not_nil_iff_lt_length.mpr (d.Q₂_pos (cycPrev d.hk r))
  have hend := (d.Q₂ (cycPrev d.hk r)).end_mem_tail_support hnil
  have hveq : d.a (cycNext d.hk (cycPrev d.hk r)) = d.a r := congrArg d.a (cycNext_cycPrev d.hk r)
  exact (congrArg (· ∈ (d.Q₂ (cycPrev d.hk r)).support.tail) hveq).mp hend

/-- Distinct shared segments `P i` and `P j` (`i ≠ j`) are vertex-disjoint. -/
theorem P_support_disjoint (d : CycleIntersectionDecomp G γ₁ γ₂) {i j : Fin d.k} (hij : i ≠ j) :
    (d.P i).support.Disjoint (d.P j).support := by
  intro x hxi hxj
  have hsi : x = d.a i ∨ x ∈ (d.P i).support.tail := by
    have hcons := List.cons_head_tail (d.P i).support_ne_nil
    rw [← hcons, List.mem_cons] at hxi
    simpa using hxi
  have hsj : x = d.a j ∨ x ∈ (d.P j).support.tail := by
    have hcons := List.cons_head_tail (d.P j).support_ne_nil
    rw [← hcons, List.mem_cons] at hxj
    simpa using hxj
  rcases hsi with rfl | hti <;> rcases hsj with heq | htj
  · have h1 := d.mem_support_tail_Q₁_start_P i
    have h2 := d.mem_support_tail_Q₁_start_P j
    rw [← heq] at h2
    exact d.Q₁_support_tail_disjoint (fun h ↦ hij (cycPrev_injective d.hk h)) h1 h2
  · exact d.P_Q₁_support_tail_disjoint j (cycPrev d.hk i) htj
      (d.mem_support_tail_Q₁_start_P i)
  · have h1 := d.mem_support_tail_Q₁_start_P j
    rw [← heq] at h1
    exact d.P_Q₁_support_tail_disjoint i (cycPrev d.hk j) hti h1
  · exact d.P_support_tail_disjoint hij hti htj

lemma a_injective (d : CycleIntersectionDecomp G γ₁ γ₂) : Function.Injective d.a := by
  intro i j heq
  by_contra hij
  have hmem : d.a i ∈ (d.P j).support := by rw [heq]; exact (d.P j).start_mem_support
  exact d.P_support_disjoint hij (d.P i).start_mem_support hmem

lemma b_ne_a_cycNext (d : CycleIntersectionDecomp G γ₁ γ₂) (hk1 : 1 < d.k) (i : Fin d.k) :
    d.b i ≠ d.a (cycNext d.hk i) := by
  intro h
  have hmem : d.b i ∈ (d.P (cycNext d.hk i)).support := by
    rw [h]; exact (d.P (cycNext d.hk i)).start_mem_support
  exact d.P_support_disjoint (cycNext_ne_self d.hk hk1 i).symm
    (d.P i).end_mem_support hmem

lemma Q₁_internal_notMem_right (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k)
    {x : V} (hx : x ∈ (d.Q₁ i).support) (hxb : x ≠ d.b i)
    (hxa : x ≠ d.a (cycNext d.hk i)) : x ∉ d.w₂.support := by
  intro hx2
  have hx1 : x ∈ d.w₁.support := by
    rw [d.w₁_eq, mem_support_stitchWalk_iff]; exact ⟨i, Or.inr hx⟩
  obtain ⟨j, hj⟩ := d.shared_vert x hx1 hx2
  have hxtail : x ∈ (d.Q₁ i).support.tail := by
    have hcons := List.cons_head_tail (d.Q₁ i).support_ne_nil
    rw [← hcons, List.mem_cons] at hx
    exact hx.resolve_left (by simpa using hxb)
  have hj_split : x = d.a j ∨ x ∈ (d.P j).support.tail := by
    have hcons := List.cons_head_tail (d.P j).support_ne_nil
    rw [← hcons, List.mem_cons] at hj
    simpa using hj
  rcases hj_split with rfl | hjt
  · have hmem := d.mem_support_tail_Q₁_start_P j
    by_cases hij : cycPrev d.hk j = i
    · have hjeq : j = cycNext d.hk i := by rw [← hij, cycNext_cycPrev]
      exact hxa (congrArg d.a hjeq)
    · exact d.Q₁_support_tail_disjoint hij hmem hxtail
  · exact d.P_Q₁_support_tail_disjoint j i hjt hxtail

lemma Q₂_internal_notMem_left (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k)
    {x : V} (hx : x ∈ (d.Q₂ i).support) (hxb : x ≠ d.b i)
    (hxa : x ≠ d.a (cycNext d.hk i)) : x ∉ d.w₁.support := by
  intro hx1
  have hx2 : x ∈ d.w₂.support := by
    rw [d.w₂_eq, mem_support_stitchWalk_iff]; exact ⟨i, Or.inr hx⟩
  obtain ⟨j, hj⟩ := d.shared_vert x hx1 hx2
  have hxtail : x ∈ (d.Q₂ i).support.tail := by
    have hcons := List.cons_head_tail (d.Q₂ i).support_ne_nil
    rw [← hcons, List.mem_cons] at hx
    exact hx.resolve_left (by simpa using hxb)
  have hj_split : x = d.a j ∨ x ∈ (d.P j).support.tail := by
    have hcons := List.cons_head_tail (d.P j).support_ne_nil
    rw [← hcons, List.mem_cons] at hj
    simpa using hj
  rcases hj_split with rfl | hjt
  · have hmem := d.mem_support_tail_Q₂_start_P j
    by_cases hij : cycPrev d.hk j = i
    · have hjeq : j = cycNext d.hk i := by rw [← hij, cycNext_cycPrev]
      exact hxa (congrArg d.a hjeq)
    · exact d.Q₂_support_tail_disjoint hij hmem hxtail
  · exact d.P_Q₂_support_tail_disjoint j i hjt hxtail

lemma Q₁_Q₂_support_inter (d : CycleIntersectionDecomp G γ₁ γ₂) {i j : Fin d.k}
    {x : V} (h1 : x ∈ (d.Q₁ i).support) (h2 : x ∈ (d.Q₂ j).support) :
    (x = d.b i ∨ x = d.a (cycNext d.hk i)) ∧ (x = d.b j ∨ x = d.a (cycNext d.hk j)) := by
  refine ⟨?_, ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    apply d.Q₁_internal_notMem_right i h1 hnot.1 hnot.2
    rw [d.w₂_eq, mem_support_stitchWalk_iff]; exact ⟨j, Or.inr h2⟩
  · by_contra hnot
    rw [not_or] at hnot
    apply d.Q₂_internal_notMem_left j h2 hnot.1 hnot.2
    rw [d.w₁_eq, mem_support_stitchWalk_iff]; exact ⟨i, Or.inr h1⟩

/-- The union `Q₁ i ∪ Q₂ i` forms a simple cycle whenever `b i ≠ a (i + 1)`. -/
theorem Q_union_isCycle (d : CycleIntersectionDecomp G γ₁ γ₂) (i : Fin d.k)
    (hne : d.b i ≠ d.a (cycNext d.hk i)) :
    ((d.Q₁ i).append (d.Q₂ i).reverse).IsCycle := by
  have h1k : 1 < d.k ∨ d.a ⟨0, d.hk⟩ ≠ d.b ⟨0, d.hk⟩ := by
    by_cases hk1 : 1 < d.k
    · exact Or.inl hk1
    · have hkv : d.k = 1 := by have := d.hk; omega
      have hi0 : i = ⟨0, d.hk⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi0
      have hnxt : cycNext d.hk ⟨0, d.hk⟩ = ⟨0, d.hk⟩ := by
        apply Fin.ext
        change (0 + 1) % d.k = 0
        simp [hkv]
      rw [hnxt] at hne
      exact Or.inr hne.symm
  refine isCycle_append_of_disjoint hne (d.Q₁ i) (d.Q₂ i).reverse
    (d.Q₁_isPath h1k i) (d.Q₂_isPath h1k i).reverse ?_ ?_
  · intro x hx1 hx2
    rw [Walk.support_reverse, List.mem_reverse] at hx2
    exact (d.Q₁_Q₂_support_inter hx1 hx2).1
  · rw [Walk.edges_reverse]
    intro e h1 h2
    exact d.Q₁_Q₂_edges_disjoint i i h1 (List.mem_reverse.mp h2)

/-- Swap the roles of `γ₁` and `γ₂` in a `CycleIntersectionDecomp`. -/
def symm (d : CycleIntersectionDecomp G γ₁ γ₂) : CycleIntersectionDecomp G γ₂ γ₁ where
  k := d.k
  hk := d.hk
  a := d.a
  b := d.b
  P := d.P
  Q₁ := d.Q₂
  Q₂ := d.Q₁
  w₁ := d.w₂
  w₂ := d.w₁
  hw₁ := d.hw₂
  hw₂ := d.hw₁
  hγ₁ := d.hγ₂
  hγ₂ := d.hγ₁
  w₁_eq := d.w₂_eq
  w₂_eq := d.w₁_eq
  P_isPath := d.P_isPath
  Q₁_pos := d.Q₂_pos
  Q₂_pos := d.Q₁_pos
  Q₁_isPath := d.Q₂_isPath
  Q₂_isPath := d.Q₁_isPath
  shared_vert x hx2 hx1 := d.shared_vert x hx1 hx2
  shared_edge e he2 he1 := d.shared_edge e he1 he2

/-- Cyclic index rotation of a `CycleIntersectionDecomp` starting at segment `r`. -/
def shift (d : CycleIntersectionDecomp G γ₁ γ₂) (r : Fin d.k) :
    CycleIntersectionDecomp G γ₁ γ₂ :=
  let a' : Fin d.k → V := fun i ↦ d.a (shiftFin d.hk r i)
  let b' : Fin d.k → V := fun i ↦ d.b (shiftFin d.hk r i)
  let P' : ∀ i : Fin d.k, G.Walk (a' i) (b' i) := fun i ↦ d.P (shiftFin d.hk r i)
  let Q₁' : ∀ i : Fin d.k, G.Walk (b' i) (a' (cycNext d.hk i)) := fun i ↦
    (d.Q₁ (shiftFin d.hk r i)).copy rfl (congrArg d.a (cycNext_shiftFin d.hk r i))
  let Q₂' : ∀ i : Fin d.k, G.Walk (b' i) (a' (cycNext d.hk i)) := fun i ↦
    (d.Q₂ (shiftFin d.hk r i)).copy rfl (congrArg d.a (cycNext_shiftFin d.hk r i))
  let w₁' := stitchWalk d.hk P' Q₁'
  let w₂' := stitchWalk d.hk P' Q₂'
  have hP'_path : ∀ i : Fin d.k, (P' i).IsPath := fun i ↦ d.P_isPath (shiftFin d.hk r i)
  have hQ₁'_pos : ∀ i : Fin d.k, 0 < (Q₁' i).length := fun i ↦ by
    simpa [Q₁'] using d.Q₁_pos (shiftFin d.hk r i)
  have hQ₂'_pos : ∀ i : Fin d.k, 0 < (Q₂' i).length := fun i ↦ by
    simpa [Q₂'] using d.Q₂_pos (shiftFin d.hk r i)
  have h1k_iff : 1 < d.k ∨ a' ⟨0, d.hk⟩ ≠ b' ⟨0, d.hk⟩ →
      1 < d.k ∨ d.a ⟨0, d.hk⟩ ≠ d.b ⟨0, d.hk⟩ := by
    rintro (hk1 | hne)
    · exact Or.inl hk1
    · by_cases hk1 : 1 < d.k
      · exact Or.inl hk1
      · have hkv : d.k = 1 := by have := d.hk; omega
        have hr0 : r.val = 0 := by have := r.isLt; omega
        have hsr : shiftFin d.hk r ⟨0, d.hk⟩ = ⟨0, d.hk⟩ := by
          apply Fin.ext
          change (0 + r.val) % d.k = 0
          simp [hr0, hkv]
        exact Or.inr (by simpa [a', b', hsr] using hne)
  have hw₁' : w₁'.IsCycle := by
    refine isCycle_stitchWalk d.hk P' Q₁' hP'_path hQ₁'_pos
      (fun i ↦ by simpa [Q₁'] using d.Q₁_isTrail (shiftFin d.hk r i))
      (fun i ↦ by simpa [Q₁'] using d.Q₁_support_tail_nodup (shiftFin d.hk r i))
      (fun i ↦ by
        simpa [P', Q₁'] using d.P_Q₁_edges_disjoint (shiftFin d.hk r i) (shiftFin d.hk r i))
      (fun i j hij ↦ by
        have hsij : shiftFin d.hk r i ≠ shiftFin d.hk r j :=
          fun h ↦ hij (shiftFin_injective d.hk r h)
        intro e h1 h2
        simp only [P', Q₁', List.mem_append, Walk.edges_copy] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact d.P_edges_disjoint hsij h1 h2
        · exact d.P_Q₁_edges_disjoint _ _ h1 h2
        · exact d.P_Q₁_edges_disjoint _ _ h2 h1
        · exact d.Q₁_edges_disjoint hsij h1 h2)
      (fun i ↦ by
        simpa [P', Q₁'] using
          d.P_Q₁_support_tail_disjoint (shiftFin d.hk r i) (shiftFin d.hk r i))
      (fun i j hij ↦ by
        have hsij : shiftFin d.hk r i ≠ shiftFin d.hk r j :=
          fun h ↦ hij (shiftFin_injective d.hk r h)
        intro x h1 h2
        simp only [P', Q₁', List.mem_append, Walk.support_copy] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact d.P_support_tail_disjoint hsij h1 h2
        · exact d.P_Q₁_support_tail_disjoint _ _ h1 h2
        · exact d.P_Q₁_support_tail_disjoint _ _ h2 h1
        · exact d.Q₁_support_tail_disjoint hsij h1 h2)
  have hw₂' : w₂'.IsCycle := by
    refine isCycle_stitchWalk d.hk P' Q₂' hP'_path hQ₂'_pos
      (fun i ↦ by simpa [Q₂'] using d.Q₂_isTrail (shiftFin d.hk r i))
      (fun i ↦ by simpa [Q₂'] using d.Q₂_support_tail_nodup (shiftFin d.hk r i))
      (fun i ↦ by
        simpa [P', Q₂'] using d.P_Q₂_edges_disjoint (shiftFin d.hk r i) (shiftFin d.hk r i))
      (fun i j hij ↦ by
        have hsij : shiftFin d.hk r i ≠ shiftFin d.hk r j :=
          fun h ↦ hij (shiftFin_injective d.hk r h)
        intro e h1 h2
        simp only [P', Q₂', List.mem_append, Walk.edges_copy] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact d.P_edges_disjoint hsij h1 h2
        · exact d.P_Q₂_edges_disjoint _ _ h1 h2
        · exact d.P_Q₂_edges_disjoint _ _ h2 h1
        · exact d.Q₂_edges_disjoint hsij h1 h2)
      (fun i ↦ by
        simpa [P', Q₂'] using
          d.P_Q₂_support_tail_disjoint (shiftFin d.hk r i) (shiftFin d.hk r i))
      (fun i j hij ↦ by
        have hsij : shiftFin d.hk r i ≠ shiftFin d.hk r j :=
          fun h ↦ hij (shiftFin_injective d.hk r h)
        intro x h1 h2
        simp only [P', Q₂', List.mem_append, Walk.support_copy] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact d.P_support_tail_disjoint hsij h1 h2
        · exact d.P_Q₂_support_tail_disjoint _ _ h1 h2
        · exact d.P_Q₂_support_tail_disjoint _ _ h2 h1
        · exact d.Q₂_support_tail_disjoint hsij h1 h2)
  have he1 : ∀ e : Sym2 V, e ∈ w₁'.edges ↔ e ∈ d.w₁.edges := fun e ↦ by
    rw [mem_edges_stitchWalk_iff, d.w₁_eq, mem_edges_stitchWalk_iff]
    constructor
    · rintro ⟨i, h⟩; exact ⟨shiftFin d.hk r i, by simpa [P', Q₁'] using h⟩
    · rintro ⟨j, h⟩
      obtain ⟨i, rfl⟩ := shiftFin_surjective d.hk r j
      exact ⟨i, by simpa [P', Q₁'] using h⟩
  have he2 : ∀ e : Sym2 V, e ∈ w₂'.edges ↔ e ∈ d.w₂.edges := fun e ↦ by
    rw [mem_edges_stitchWalk_iff, d.w₂_eq, mem_edges_stitchWalk_iff]
    constructor
    · rintro ⟨i, h⟩; exact ⟨shiftFin d.hk r i, by simpa [P', Q₂'] using h⟩
    · rintro ⟨j, h⟩
      obtain ⟨i, rfl⟩ := shiftFin_surjective d.hk r j
      exact ⟨i, by simpa [P', Q₂'] using h⟩
  { k := d.k
    hk := d.hk
    a := a'
    b := b'
    P := P'
    Q₁ := Q₁'
    Q₂ := Q₂'
    w₁ := w₁'
    w₂ := w₂'
    hw₁ := hw₁'
    hw₂ := hw₂'
    hγ₁ := by
      have hed : γ₁.edges = (SimpleCycle.ofWalk d.w₁ d.hw₁).edges :=
        (congrArg SimpleCycle.edges d.hγ₁).symm
      apply SimpleCycle.ext; ext e
      rw [hed, SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff, he1 e]
    hγ₂ := by
      have hed : γ₂.edges = (SimpleCycle.ofWalk d.w₂ d.hw₂).edges :=
        (congrArg SimpleCycle.edges d.hγ₂).symm
      apply SimpleCycle.ext; ext e
      rw [hed, SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff, he2 e]
    w₁_eq := rfl
    w₂_eq := rfl
    P_isPath := hP'_path
    Q₁_pos := hQ₁'_pos
    Q₂_pos := hQ₂'_pos
    Q₁_isPath := fun h i ↦ by simpa [Q₁'] using d.Q₁_isPath (h1k_iff h) (shiftFin d.hk r i)
    Q₂_isPath := fun h i ↦ by simpa [Q₂'] using d.Q₂_isPath (h1k_iff h) (shiftFin d.hk r i)
    shared_vert := fun x hx1 hx2 ↦ by
      have hx1' : x ∈ d.w₁.support := by
        rw [d.w₁_eq, mem_support_stitchWalk_iff]
        rw [mem_support_stitchWalk_iff] at hx1
        obtain ⟨i, hi⟩ := hx1
        exact ⟨shiftFin d.hk r i, by simpa [P', Q₁'] using hi⟩
      have hx2' : x ∈ d.w₂.support := by
        rw [d.w₂_eq, mem_support_stitchWalk_iff]
        rw [mem_support_stitchWalk_iff] at hx2
        obtain ⟨i, hi⟩ := hx2
        exact ⟨shiftFin d.hk r i, by simpa [P', Q₂'] using hi⟩
      obtain ⟨j, hj⟩ := d.shared_vert x hx1' hx2'
      obtain ⟨i, rfl⟩ := shiftFin_surjective d.hk r j
      exact ⟨i, hj⟩
    shared_edge := fun e he1' he2' ↦ by
      obtain ⟨j, hj⟩ := d.shared_edge e ((he1 e).mp he1') ((he2 e).mp he2')
      obtain ⟨i, rfl⟩ := shiftFin_surjective d.hk r j
      exact ⟨i, hj⟩ }

/-- Length of `Q₁ i` under cyclic rotation `d.shift r`. -/
lemma shift_Q₁_length (d : CycleIntersectionDecomp G γ₁ γ₂) (r i : Fin d.k) :
    ((d.shift r).Q₁ i).length = (d.Q₁ (shiftFin d.hk r i)).length := by
  dsimp only [shift]; exact Walk.length_copy _ _ _

/-- Length of `Q₂ i` under cyclic rotation `d.shift r`. -/
lemma shift_Q₂_length (d : CycleIntersectionDecomp G γ₁ γ₂) (r i : Fin d.k) :
    ((d.shift r).Q₂ i).length = (d.Q₂ (shiftFin d.hk r i)).length := by
  dsimp only [shift]; exact Walk.length_copy _ _ _

/-- A `k = 1` decomposition certifies `IntersectsOverSinglePath`. -/
theorem intersectsOverSinglePath_of_k_eq_one [DecidableEq V] [Fintype V] [Fintype G.edgeSet]
    (d : CycleIntersectionDecomp G γ₁ γ₂) (hk1 : d.k = 1) :
    IntersectsOverSinglePath G γ₁.toCycleSpace γ₂.toCycleSpace := by
  let i0 : Fin d.k := ⟨0, d.hk⟩
  refine ⟨d.a i0, d.b i0, d.P i0, d.P_isPath i0, ?_, ?_⟩
  · intro x
    simp only [mem_cycleVerts_iff, cycleEdges_simpleCycle]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · have hmem : x ∈ d.w₁.support := by
          rw [d.w₁_eq, mem_support_stitchWalk_iff]; exact ⟨i0, Or.inl hx⟩
        exact (d.mem_support_left_iff x).mp hmem
      · have hmem : x ∈ d.w₂.support := by
          rw [d.w₂_eq, mem_support_stitchWalk_iff]; exact ⟨i0, Or.inl hx⟩
        exact (d.mem_support_right_iff x).mp hmem
    · rintro ⟨hx1, hx2⟩
      obtain ⟨j, hj⟩ := d.shared_vert x
        ((d.mem_support_left_iff x).mpr hx1) ((d.mem_support_right_iff x).mpr hx2)
      have hj0 : j = i0 := Fin.ext (by have := j.isLt; omega)
      rwa [hj0] at hj
  · intro e
    simp only [cycleEdges_simpleCycle]
    constructor
    · intro he
      exact ⟨d.P_edges_subset_left i0 e he, d.P_edges_subset_right i0 e he⟩
    · rintro ⟨he1, he2⟩
      obtain ⟨j, hj⟩ := d.shared_edge e
        ((d.mem_edges_left_iff e).mp he1) ((d.mem_edges_right_iff e).mp he2)
      have hj0 : j = i0 := Fin.ext (by have := j.isLt; omega)
      rwa [hj0] at hj

end CycleIntersectionDecomp

end SinglePathAndDecomp

end Papers.arxiv_2511_09732
