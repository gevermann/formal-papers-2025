module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarCollarAndGrid

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Planar 3-Lane Ribbon Inflation into Triangular-Grid Boxes

This module proves `isPlanarGraph_ribbonInflate`, which replaces every vertex `v` of a planar graph
`G` by a `triGrid M N` disk box and every edge of `G` by a `3`-lane parallel ribbon attached in
opposite local cyclic orders (`Fin.rev`) at strictly decreasing perimeter slots of each box. This
provides the exact topological engine for planar bilinearization (`Lemma lemma:bil`,
`planar-circuit.tex:16-54`).

## Main definitions

* `triGridPerimPoint`: maps a perimeter index `p : Fin (2 * (M - 1) + 2 * (N - 1))` to its grid
  vertex in `Fin (M * N)`.
* `ribbonInflateGraph`: the simple graph on `Fin (s * (M * N))` combining one `triGrid M N` box
  per vertex of `G` and `3`-lane ribbons matching `(arm u iu).reverse = arm v iv`.

## Main results

* `isPlanarGraph_ribbonInflate`: `ribbonInflateGraph` is a planar graph whenever `G` admits a
  genus-zero rotation system and the ribbon slots around each vertex are strictly decreasing along
  `triGridPerimVerts M N`.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity
open Cslib.Complexity.Graph
open Cslib.Complexity.Graph.RotationCertificate
open Cslib.Complexity.Graph.RotationSystem

/-! ### 1. Perimeter Points and Strictly Decreasing Face Splits -/

/-- Perimeter vertex of `triGrid M N` at clockwise index `p : Fin (2 * (M - 1) + 2 * (N - 1))`. -/
@[expose]
def triGridPerimPoint (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (p : Fin (2 * (M - 1) + 2 * (N - 1))) : Fin (M * N) :=
  ⟨(triGridPerimVerts M N)[p.val]'(by rw [triGridPerimVerts_length]; exact p.isLt),
    triGridPerimVerts_lt M N hM hN (List.getElem_mem _)⟩

lemma triGridPerimPoint_val (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (p : Fin (2 * (M - 1) + 2 * (N - 1))) :
    (triGridPerimPoint M N hM hN p).val =
      (triGridPerimVerts M N)[p.val]'(by rw [triGridPerimVerts_length]; exact p.isLt) := rfl

lemma triGridPerimPoint_injective (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) :
    Function.Injective (triGridPerimPoint M N hM hN) := by
  intro a b hab
  have hval : (triGridPerimVerts M N)[a.val]'(by rw [triGridPerimVerts_length]; exact a.isLt) =
      (triGridPerimVerts M N)[b.val]'(by rw [triGridPerimVerts_length]; exact b.isLt) :=
    congrArg Fin.val hab
  exact Fin.ext ((List.Nodup.getElem_inj_iff (triGridPerimVerts_nodup M N hM hN)).mp hval)

private lemma list_split_strictMono {α : Type*} (L : List α) (k : ℕ) (hk : 1 ≤ k)
    (off : Fin k → ℕ) (hoff0 : off ⟨0, by omega⟩ = 0)
    (hoff_lt : ∀ i : Fin k, off i < L.length)
    (hoff_mono : ∀ i j : Fin k, i < j → off i < off j) :
    ((List.finRange k).flatMap fun i =>
      L[off i]'(hoff_lt i) ::
        (L.take (if h : i.val + 1 < k then off ⟨i.val + 1, h⟩ else L.length)).drop
          (off i + 1)) = L := by
  let seg (i : Fin k) : List α :=
    (L.take (if h : i.val + 1 < k then off ⟨i.val + 1, h⟩ else L.length)).drop (off i + 1)
  have hpref : ∀ (m : ℕ), 1 ≤ m → ∀ (hmk : m ≤ k),
      ((List.finRange m).flatMap fun i => L[off ⟨i.val, by omega⟩]'(hoff_lt _) ::
        seg ⟨i.val, by omega⟩) =
      L.take (if h : m < k then off ⟨m, h⟩ else L.length) := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmk
      by_cases hm0 : m = 0
      · subst hm0
        simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, seg]
        let B := if h : 1 < k then off ⟨1, h⟩ else L.length
        have hB_pos : 0 < B := by
          dsimp only [B]; split_ifs with h1
          · have := hoff_mono ⟨0, by omega⟩ ⟨1, h1⟩ (by simp [Fin.lt_def])
            omega
          · have := hoff_lt ⟨0, by omega⟩; omega
        have hB_le : B ≤ L.length := by
          dsimp only [B]; split_ifs with h1
          · exact le_of_lt (hoff_lt _)
          · exact le_rfl
        have hlenB : (L.take B).length = B := by rw [List.length_take]; omega
        have hhead : (L.take B)[0]'(by omega) = L[off ⟨0, by omega⟩]'(hoff_lt _) := by
          rw [List.getElem_take]; congr 1; exact hoff0.symm
        have hdrop0 : (L.take B).drop 0 = (L.take B)[0]'(by omega) :: (L.take B).drop 1 :=
          List.drop_eq_getElem_cons (by omega)
        simp only [Fin.val_zero]
        have hdrop1 : (L.take B).drop (off ⟨0, by omega⟩ + 1) = (L.take B).drop 1 := by rw [hoff0]
        change L[off ⟨0, by omega⟩]'(hoff_lt _) :: (L.take B).drop (off ⟨0, by omega⟩ + 1) =
          L.take B
        rw [hdrop1, ← hhead, ← hdrop0, List.drop_zero]
      · have hm1' : 1 ≤ m := by omega
        have hih := ih hm1' (by omega)
        have hmlt : m < k := by omega
        rw [dite_eq_left hmlt] at hih
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        change ((List.finRange m).flatMap fun i =>
            L[off ⟨i.val, by omega⟩]'(hoff_lt _) :: seg ⟨i.val, by omega⟩) ++
            (L[off ⟨m, hmlt⟩]'(hoff_lt _) :: seg ⟨m, hmlt⟩) = _
        rw [hih]
        let B := if h : m + 1 < k then off ⟨m + 1, h⟩ else L.length
        have hm_lt_B : off ⟨m, hmlt⟩ < B := by
          dsimp only [B]; split_ifs with h1
          · exact hoff_mono ⟨m, hmlt⟩ ⟨m + 1, h1⟩ (by simp [Fin.lt_def])
          · exact hoff_lt ⟨m, hmlt⟩
        have hB_le : B ≤ L.length := by
          dsimp only [B]; split_ifs with h1
          · exact le_of_lt (hoff_lt _)
          · exact le_rfl
        have hlenB : (L.take B).length = B := by rw [List.length_take]; omega
        have htake_eq : L.take (off ⟨m, hmlt⟩) = (L.take B).take (off ⟨m, hmlt⟩) := by
          rw [List.take_take, Nat.min_eq_left (le_of_lt hm_lt_B)]
        have hdrop_eq : (L.take B).drop (off ⟨m, hmlt⟩) =
            (L.take B)[off ⟨m, hmlt⟩]'(by omega) :: (L.take B).drop (off ⟨m, hmlt⟩ + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hget : (L.take B)[off ⟨m, hmlt⟩]'(by omega) = L[off ⟨m, hmlt⟩]'(hoff_lt _) :=
          List.getElem_take
        change L.take (off ⟨m, hmlt⟩) ++
            (L[off ⟨m, hmlt⟩]'(hoff_lt _) :: (L.take B).drop (off ⟨m, hmlt⟩ + 1)) = L.take B
        rw [htake_eq, ← hget, ← hdrop_eq, List.take_append_drop]
  have hfull := hpref k hk le_rfl
  rw [dite_eq_right (lt_irrefl k), List.take_length] at hfull
  exact hfull

private lemma isFaceCycle_split_strictAnti {H : Graph} {s : RotationSystem H}
    {L : List (Dart H)} (hfc : IsFaceCycle s L) (k : ℕ) (hk : 1 ≤ k)
    (pos : Fin k → Fin L.length)
    (hanti : ∀ i j : Fin k, i < j → (pos j).val < (pos i).val) :
    let h : Fin k → Dart H := fun i => L[(pos i).val]'(pos i).isLt
    ∃ segH : Fin k → List (Dart H),
      IsFaceCycle s (h ⟨0, by omega⟩ :: segH ⟨0, by omega⟩ ++
        ((List.finRange (k - 1)).reverse).flatMap fun i =>
          h ⟨i.val + 1, by omega⟩ :: segH ⟨i.val + 1, by omega⟩) := by
  let p0 := (pos ⟨0, by omega⟩).val
  have hp0_lt : p0 < L.length := (pos ⟨0, by omega⟩).isLt
  let L' : List (Dart H) := L.drop p0 ++ L.take p0
  have hL'_len : L'.length = L.length := by
    simp only [L', List.length_append, List.length_drop, List.length_take]; omega
  have hfc' : IsFaceCycle s L' := by
    have hsplit : L = L.take p0 ++ L.drop p0 := (List.take_append_drop p0 L).symm
    rw [hsplit] at hfc
    exact isFaceCycle_rotate_append hfc
  let off : Fin k → ℕ := fun t =>
    if ht : t.val = 0 then 0 else (L.length - p0) + (pos ⟨k - t.val, by omega⟩).val
  have hoff0 : off ⟨0, by omega⟩ = 0 := by simp [off]
  have hoff_lt : ∀ t : Fin k, off t < L'.length := by
    intro t; dsimp only [off]; split_ifs with ht
    · rw [hL'_len]; omega
    · have hlt : (pos ⟨k - t.val, by omega⟩).val < p0 :=
        hanti ⟨0, by omega⟩ ⟨k - t.val, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      rw [hL'_len]; omega
  have hoff_mono : ∀ t₁ t₂ : Fin k, t₁ < t₂ → off t₁ < off t₂ := by
    intro t₁ t₂ hlt
    dsimp only [off]
    split_ifs with h1 h2
    · exfalso; have := Fin.lt_def.mp hlt; omega
    · omega
    · exfalso; have := Fin.lt_def.mp hlt; omega
    · have hlt' : (⟨k - t₂.val, by omega⟩ : Fin k) < ⟨k - t₁.val, by omega⟩ := by
        simp only [Fin.lt_def]; have := Fin.lt_def.mp hlt; omega
      have := hanti _ _ hlt'
      omega
  have hL'_get : ∀ t : Fin k, L'[off t]'(hoff_lt t) =
      if ht : t.val = 0 then L[p0]'hp0_lt
      else L[(pos ⟨k - t.val, by omega⟩).val]'(pos _).isLt := by
    intro t; dsimp only [off]
    split_ifs with ht
    · dsimp only [L']
      rw [List.getElem_append_left (by rw [List.length_drop]; omega), List.getElem_drop]
      rfl
    · dsimp only [L']
      have hdrop_len : (L.drop p0).length = L.length - p0 := List.length_drop
      rw [List.getElem_append_right (by omega), List.getElem_take]
      congr 1; omega
  let segRaw (t : Fin k) : List (Dart H) :=
    (L'.take (if h : t.val + 1 < k then off ⟨t.val + 1, h⟩ else L'.length)).drop (off t + 1)
  have hflat := list_split_strictMono L' k hk off hoff0 hoff_lt hoff_mono
  let segH : Fin k → List (Dart H) := fun i =>
    if hi : i.val = 0 then segRaw ⟨0, by omega⟩ else segRaw ⟨k - i.val, by omega⟩
  refine ⟨segH, ?_⟩
  -- Show the target list equals the `list_split_strictMono` flatMap (= `L'`)!
  have heq_list : (L[p0]'hp0_lt :: segH ⟨0, by omega⟩ ++
      ((List.finRange (k - 1)).reverse).flatMap fun i =>
        L[(pos ⟨i.val + 1, by omega⟩).val]'(pos _).isLt :: segH ⟨i.val + 1, by omega⟩) = L' := by
    rw [← hflat]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have hhead : L'[(off ⟨0, by omega⟩)]'(hoff_lt _) :: segRaw ⟨0, by omega⟩ =
        L[p0]'hp0_lt :: segH ⟨0, by omega⟩ := by
      rw [hL'_get ⟨0, by omega⟩]; simp [segH]
    change L[p0]'hp0_lt :: segH ⟨0, by omega⟩ ++ _ =
      L'[off ⟨0, by omega⟩]'(hoff_lt _) :: segRaw ⟨0, by omega⟩ ++ _
    rw [hhead]
    congr 1
    -- Compare the two `flatMap` tails by `List.ext_getElem` after mapping to `List (List _)`!
    have hmap_eq : ((List.finRange m).reverse.map fun i =>
        L[(pos ⟨i.val + 1, by omega⟩).val]'(pos _).isLt :: segH ⟨i.val + 1, by omega⟩) =
      ((List.finRange m).map fun t =>
        L'[off t.succ]'(hoff_lt _) :: segRaw t.succ) := by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      have hidx : idx < m := by simpa using h1
      rw [List.getElem_map, List.getElem_reverse, List.getElem_finRange,
        List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk, Fin.succ_mk]
      have hlen : (List.finRange m).length = m := List.length_finRange
      have hpos_eq : (⟨(List.finRange m).length - 1 - idx + 1, by omega⟩ : Fin (m + 1)) =
          ⟨m + 1 - (idx + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hL'_get ⟨idx + 1, by omega⟩, dite_eq_right (by dsimp; omega)]
      have hseg_eq : segH ⟨(List.finRange m).length - 1 - idx + 1, by omega⟩ =
          segRaw ⟨idx + 1, by omega⟩ := by
        dsimp only [segH]; rw [dite_eq_right (by omega)]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hseg_eq]
      congr 2
      · exact congrArg (fun q => (pos q).val) hpos_eq
    have hfm : ∀ (l : List (Fin m)) (f : Fin m → List (Dart H)),
        l.flatMap f = (l.map f).flatten := fun l f => by induction l <;> simp [*]
    change ((List.finRange m).reverse.flatMap _) = ((List.finRange m).flatMap _)
    rw [hfm (List.finRange m).reverse _, hfm (List.finRange m) _]
    exact congrArg List.flatten hmap_eq
  rwa [heq_list]

/-! ### 2. Main Ribbon-Inflation Planarity Theorem -/

/-- The `3`-lane ribbon-inflated graph of `G` on `Fin (s * (M * N))`, placing one `triGrid M N`
box at each vertex `v : Fin s` and connecting opposite darts `(arm u iu).reverse = arm v iv`
via `3` parallel lanes `j ↔ Fin.rev j` at the designated perimeter slots. -/
def ribbonInflateGraph {s : ℕ} (G : SimpleGraph (Fin s))
    (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (deg : Fin s → ℕ) (arm : ∀ v : Fin s, Fin (deg v) → Dart (toListedGraph G))
    (slot : ∀ v : Fin s, Fin (deg v) → Fin 3 → Fin (2 * (M - 1) + 2 * (N - 1))) :
    SimpleGraph (Fin (s * (M * N))) :=
  SimpleGraph.fromRel fun a b =>
    let pa := finProdFinEquiv.symm a
    let pb := finProdFinEquiv.symm b
    (pa.1 = pb.1 ∧ (triGrid M N).Adj pa.2 pb.2) ∨
    (∃ (iu : Fin (deg pa.1)) (iv : Fin (deg pb.1)) (j : Fin 3),
      (arm pa.1 iu).reverse = arm pb.1 iv ∧
      pa.2 = triGridPerimPoint M N hM hN (slot pa.1 iu j) ∧
      pb.2 = triGridPerimPoint M N hM hN (slot pb.1 iv (Fin.rev j)))

lemma ribbonInflateGraph_adj_iff {s : ℕ} (G : SimpleGraph (Fin s))
    (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (deg : Fin s → ℕ) (arm : ∀ v : Fin s, Fin (deg v) → Dart (toListedGraph G))
    (slot : ∀ v : Fin s, Fin (deg v) → Fin 3 → Fin (2 * (M - 1) + 2 * (N - 1)))
    (a b : Fin (s * (M * N))) :
    (ribbonInflateGraph G M N hM hN deg arm slot).Adj a b ↔
      a ≠ b ∧
      let pa := finProdFinEquiv.symm a
      let pb := finProdFinEquiv.symm b
      ((pa.1 = pb.1 ∧ (triGrid M N).Adj pa.2 pb.2) ∨
       (∃ (iu : Fin (deg pa.1)) (iv : Fin (deg pb.1)) (j : Fin 3),
         (arm pa.1 iu).reverse = arm pb.1 iv ∧
         pa.2 = triGridPerimPoint M N hM hN (slot pa.1 iu j) ∧
         pb.2 = triGridPerimPoint M N hM hN (slot pb.1 iv (Fin.rev j)))) := by
  rw [ribbonInflateGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨fun h => ?_, Or.inl⟩
  rcases h with h | h
  · exact h
  · rcases h with ⟨h1, h2⟩ | ⟨iv, iu, j, hrev, hpb, hpa⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · refine Or.inr ⟨iu, iv, Fin.rev j, ?_, ?_, ?_⟩
      · rw [← hrev, Dart.reverse_reverse]
      · simpa using hpa
      · simpa using hpb

private lemma mem_edges_of_dart_inf {H : Graph} (d : Dart H) :
    (d.vertex, d.reverse.vertex) ∈ H.edges ∨ (d.reverse.vertex, d.vertex) ∈ H.edges := by
  rcases d with ⟨⟨idx, hidx⟩, b⟩
  have hmem : H.edges[idx] ∈ H.edges := List.getElem_mem hidx
  have h1 : Dart.vertex (G := H) (⟨idx, hidx⟩, false) = (H.edges[idx]).1 := by
    change (H.edges.getD idx (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ hidx]
  have h2 : Dart.vertex (G := H) (⟨idx, hidx⟩, true) = (H.edges[idx]).2 := by
    change (H.edges.getD idx (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ hidx]
  cases b
  · left
    have hr : Dart.reverse (G := H) (⟨idx, hidx⟩, false) = (⟨idx, hidx⟩, true) := rfl
    rw [h1, hr, h2]
    exact hmem
  · right
    have hr : Dart.reverse (G := H) (⟨idx, hidx⟩, true) = (⟨idx, hidx⟩, false) := rfl
    rw [hr, h1, h2]
    exact hmem

private lemma isFaceCycle_map_emb {G H : Graph} {r : RotationSystem G} {s : RotationSystem H}
    {L : List (Dart G)} (hfc : IsFaceCycle r L) (f : Dart G ↪ Dart H)
    (hfn : ∀ d ∈ L, s.faceNext (f d) = f (r.faceNext d)) :
    IsFaceCycle s (L.map f) := by
  obtain ⟨hne, hnd, hstep⟩ := (isFaceCycle_iff r L).mp hfc
  refine (isFaceCycle_iff s (L.map f)).mpr
    ⟨by simpa using hne, hnd.map f.injective, fun idx => ?_⟩
  have hi : idx.val < L.length := by simpa using idx.isLt
  have hmod : (idx.val + 1) % (L.map f).length = (idx.val + 1) % L.length := by simp
  rw [List.getElem_map, hfn (L[idx.val]'hi) (List.getElem_mem hi), hstep ⟨idx.val, hi⟩]
  symm
  refine (List.getElem_map _).trans ?_
  congr 2

/-- **Ribbon-Inflation Planarity Theorem**: replacing every vertex of a planar graph `G` by a
`triGrid M N` disk box and every edge by `3` parallel ribbon lanes attached at strictly decreasing
perimeter slots yields a planar graph. -/
theorem isPlanarGraph_ribbonInflate {s : ℕ} (G : SimpleGraph (Fin s))
    (r : RotationSystem (toListedGraph G)) (hr : r.NumericalGenusZero)
    (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (deg : Fin s → ℕ)
    (arm : ∀ v : Fin s, Fin (deg v) → Dart (toListedGraph G))
    (harm_inj : ∀ v, Function.Injective (arm v))
    (harm_fib : ∀ v (d : Dart (toListedGraph G)), d.vertex = v.val ↔ ∃ i, d = arm v i)
    (harm_rot : ∀ v (i : Fin (deg v)),
      r.rotate (arm v i) = arm v ⟨(i.val + 1) % deg v,
        Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩)
    (slot : ∀ v : Fin s, Fin (deg v) → Fin 3 → Fin (2 * (M - 1) + 2 * (N - 1)))
    (hslot_anti : ∀ (v : Fin s) (i₁ i₂ : Fin (deg v)) (j₁ j₂ : Fin 3),
      3 * i₁.val + j₁.val < 3 * i₂.val + j₂.val → (slot v i₂ j₂).val < (slot v i₁ j₁).val) :
    IsPlanarGraph (ribbonInflateGraph G M N hM hN deg arm slot) := by
  classical
  let LG := toListedGraph G
  have hLG_decl := toListedGraph_endpoints_declared G
  have hLG_nl : ∀ d : Dart LG, d.vertex ≠ d.reverse.vertex := by
    rintro ⟨e, b⟩
    have hmem : LG.edges[e.val] ∈ LG.edges := List.getElem_mem e.isLt
    obtain ⟨_, _, hord, _⟩ := (mem_toListedGraph_edges G _).mp hmem
    have hv0 : Dart.vertex (G := LG) (e, false) = (LG.edges[e.val]).1 := by
      change (LG.edges.getD e.val (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ e.isLt]
    have hv1 : Dart.vertex (G := LG) (e, true) = (LG.edges[e.val]).2 := by
      change (LG.edges.getD e.val (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ e.isLt]
    cases b
    · change Dart.vertex (G := LG) (e, false) ≠ Dart.vertex (G := LG) (e, true)
      rw [hv0, hv1]; omega
    · change Dart.vertex (G := LG) (e, true) ≠ Dart.vertex (G := LG) (e, false)
      rw [hv0, hv1]; omega
  -- Step 1: Triple every edge of `LG` via `tripleEdges_rotation`.
  obtain ⟨H0, r0, e0, hH0v, hH0decl, hr0, he0_v, he0_rev, he0_r0, he0_r1, he0_r2⟩ :=
    tripleEdges_rotation r hLG_decl hr hLG_nl
  have hH0v_lt : ∀ u, u ∈ H0.vertices → u < s := fun u hu =>
    (mem_toListedGraph_vertices G u).mp (hH0v ▸ hu)
  let P := 2 * (M - 1) + 2 * (N - 1)
  have hdeg_le : ∀ v : Fin s, 3 * deg v ≤ P := by
    intro v
    by_cases h0 : deg v = 0
    · omega
    · have hlt : ∀ t : Fin (3 * deg v),
          (slot v ⟨t.val / 3, by omega⟩ ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩).val < P :=
        fun t => (slot v _ _).isLt
      have hinj : Function.Injective (fun t : Fin (3 * deg v) =>
          slot v ⟨t.val / 3, by omega⟩ ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩) := by
        intro a b hab
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
        · have h1 := hslot_anti v ⟨a.val / 3, by omega⟩ ⟨b.val / 3, by omega⟩
            ⟨a.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨b.val % 3, Nat.mod_lt _ (by omega)⟩
            (by dsimp; omega)
          have h2 := congrArg Fin.val hab; dsimp at h2; omega
        · have h1 := hslot_anti v ⟨b.val / 3, by omega⟩ ⟨a.val / 3, by omega⟩
            ⟨b.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨a.val % 3, Nat.mod_lt _ (by omega)⟩
            (by dsimp; omega)
          have h2 := congrArg Fin.val hab; dsimp at h2; omega
      have := Fintype.card_le_of_injective _ hinj
      simpa using this
  -- Fresh collar vertex IDs: `colId v idx = s + v.val * P + idx.val` (`idx < 3 * deg v`).
  let colId (v : Fin s) (idx : Fin (3 * deg v)) : ℕ := s + v.val * P + idx.val
  have hcolId_ge : ∀ v idx, s ≤ colId v idx := fun v idx => by dsimp [colId]; omega
  have hcolId_inj : ∀ {v₁ v₂ : Fin s} {i₁ : Fin (3 * deg v₁)} {i₂ : Fin (3 * deg v₂)},
      colId v₁ i₁ = colId v₂ i₂ → v₁ = v₂ ∧ i₁.val = i₂.val := by
    intro v₁ v₂ i₁ i₂ h
    dsimp [colId] at h
    have hi1 : i₁.val < P := lt_of_lt_of_le i₁.isLt (hdeg_le v₁)
    have hi2 : i₂.val < P := lt_of_lt_of_le i₂.isLt (hdeg_le v₂)
    have hq : v₁.val = v₂.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : (v₁.val + 1) * P ≤ v₂.val * P := Nat.mul_le_mul_right P (by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      · have : (v₂.val + 1) * P ≤ v₁.val * P := Nat.mul_le_mul_right P (by omega)
        rw [Nat.add_mul, one_mul] at this; omega
    exact ⟨Fin.ext hq, by rw [hq] at h; omega⟩
  -- For each `v : Fin s` with `1 ≤ deg v`, list the `3 * deg v` darts of `H0` at `v` in `r0.rotate`
  -- cyclic order: `t ↦ e0 (arm v (t / 3), t % 3)`.
  let arm0 (v : Fin s) (t : Fin (3 * deg v)) : Dart H0 :=
    e0 (arm v ⟨t.val / 3, by omega⟩, ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩)
  have harm0_inj : ∀ v : Fin s, Function.Injective (arm0 v) := fun v a b hab => by
    have hpeq := e0.injective hab
    have h1 := congrArg Fin.val (harm_inj v (congrArg Prod.fst hpeq))
    have h2 := congrArg Fin.val (congrArg Prod.snd hpeq)
    dsimp at h1 h2; exact Fin.ext (by omega)
  have harm0_fib : ∀ (v : Fin s) (d : Dart H0),
      d.vertex = v.val ↔ ∃ t, d = arm0 v t := fun v d => by
    obtain ⟨⟨d0, j⟩, rfl⟩ := e0.surjective d
    rw [he0_v, harm_fib v d0]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨3 * i.val + j.val, by omega⟩, ?_⟩
      dsimp only [arm0]
      exact congrArg e0 (Prod.ext (congrArg (arm v) (Fin.ext (by dsimp; omega)))
        (Fin.ext (by dsimp; omega)))
    · rintro ⟨t, ht⟩
      have := congrArg Prod.fst (e0.injective ht)
      exact ⟨⟨t.val / 3, by omega⟩, this⟩
  have harm0_rot : ∀ (v : Fin s) (hv : 1 ≤ deg v) (t : Fin (3 * deg v)),
      r0.rotate (arm0 v t) = arm0 v ⟨(t.val + 1) % (3 * deg v), Nat.mod_lt _ (by omega)⟩ := by
    intro v hv t
    dsimp only [arm0]
    have hmod : t.val % 3 = 0 ∨ t.val % 3 = 1 ∨ t.val % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hj : (⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = 0 := Fin.ext h0
      rw [hj, he0_r0]
      refine congrArg e0 (Prod.ext (congrArg (arm v) ?_) ?_)
      · apply Fin.ext; dsimp
        have hlt : t.val + 1 < 3 * deg v := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      · apply Fin.ext; dsimp
        have hlt : t.val + 1 < 3 * deg v := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
    · have hj : (⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = 1 := Fin.ext h1
      rw [hj, he0_r1]
      refine congrArg e0 (Prod.ext (congrArg (arm v) ?_) ?_)
      · apply Fin.ext; dsimp
        have hlt : t.val + 1 < 3 * deg v := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      · apply Fin.ext; dsimp
        have hlt : t.val + 1 < 3 * deg v := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
    · have hj : (⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = 2 := Fin.ext h2
      rw [hj, he0_r2, harm_rot v ⟨t.val / 3, by omega⟩]
      refine congrArg e0 (Prod.ext (congrArg (arm v) ?_) ?_)
      · apply Fin.ext; dsimp
        by_cases hlt : t.val + 1 < 3 * deg v
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : t.val + 1 = 3 * deg v := by omega
          rw [heq, Nat.mod_self, Nat.zero_div]
          have : t.val / 3 + 1 = deg v := by omega
          rw [this, Nat.mod_self]
      · apply Fin.ext; dsimp
        by_cases hlt : t.val + 1 < 3 * deg v
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq : t.val + 1 = 3 * deg v := by omega
          rw [heq, Nat.mod_self]
  -- Step 2: Inductively expand every vertex `v < t` (with `1 ≤ deg v`) into its collar face!
  have hstep2 : ∀ t : ℕ, t ≤ s →
      ∃ (H : Graph) (rH : RotationSystem H) (emb : Dart H0 ↪ Dart H)
        (collar : ∀ v : Fin s, v.val < t → 1 ≤ deg v → Fin (3 * deg v) → Dart H),
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
        rH.NumericalGenusZero ∧
        (∀ u, u ∈ H.vertices ↔ u ∈ H0.vertices ∨
          ∃ (v : Fin s) (_ : v.val < t) (j : Fin (3 * deg v)), u = colId v j) ∧
        (∀ d : Dart H0, (emb d).reverse = emb d.reverse) ∧
        (∀ (v : Fin s) (hv : v.val < t) (j : Fin (3 * deg v)),
          (emb (arm0 v j)).vertex = colId v j) ∧
        (∀ d : Dart H0, t ≤ d.vertex → (emb d).vertex = d.vertex) ∧
        (∀ d : Dart H0, t ≤ d.vertex → rH.rotate (emb d) = emb (r0.rotate d)) ∧
        (∀ (v : Fin s) (hv : v.val < t) (hd : 1 ≤ deg v),
          IsFaceCycle rH ((List.finRange (3 * deg v)).map (collar v hv hd)) ∧
          (∀ j : Fin (3 * deg v), (collar v hv hd j).vertex = colId v j)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨H0, r0, Function.Embedding.refl _, fun _ hv => absurd hv (Nat.not_lt_zero _),
        hH0decl, hr0, fun u => by simp, fun _ => rfl, fun _ hv => absurd hv (Nat.not_lt_zero _),
        fun _ _ => rfl, fun _ _ => rfl, fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro hts
      obtain ⟨H, rH, emb, collar, hHdecl, hrH, hHv, hemb_rev, hemb_lt, hemb_ge, hrot_ge, hcol⟩ :=
        ih (by omega)
      let vt : Fin s := ⟨t, hts⟩
      by_cases hdeg0 : deg vt = 0
      · refine ⟨H, rH, emb,
          fun v hv hd => collar v (by
            by_cases hvt : v.val = t
            · exfalso; have hveq : v = vt := Fin.ext hvt; rw [hveq] at hd; omega
            · omega) hd,
          hHdecl, hrH,
          fun u => by
            rw [hHv]; refine or_congr_right ⟨?_, ?_⟩
            · rintro ⟨v, hv, j, rfl⟩; exact ⟨v, by omega, j, rfl⟩
            · rintro ⟨v, hv, j, rfl⟩
              by_cases hvt : v.val = t
              · exfalso; have hveq : v = vt := Fin.ext hvt; rw [hveq] at j; have := j.isLt; omega
              · exact ⟨v, by omega, j, rfl⟩,
          hemb_rev,
          fun v hv j => by
            by_cases hvt : v.val = t
            · exfalso; have hveq : v = vt := Fin.ext hvt; rw [hveq] at j; have := j.isLt; omega
            · exact hemb_lt v (by omega) j,
          fun d hd => hemb_ge d (by omega),
          fun d hd => hrot_ge d (by omega),
          fun v hv hd => by
            by_cases hvt : v.val = t
            · exfalso; have hveq : v = vt := Fin.ext hvt; rw [hveq] at hd; omega
            · exact hcol v (by omega) hd⟩
      · have hdeg1 : 1 ≤ deg vt := by omega
        let k := 3 * deg vt
        let aH : Fin k → Dart H := fun j => emb (arm0 vt j)
        have haH_inj : Function.Injective aH := emb.injective.comp (harm0_inj vt)
        have haH_v : ∀ j : Fin k, (aH j).vertex = t := fun j => by
          have hv0 : (arm0 vt j).vertex = t := (harm0_fib vt _).mpr ⟨j, rfl⟩
          exact (hemb_ge _ (by omega)).trans hv0
        have haH_rot : ∀ j : Fin k,
            rH.rotate (aH j) = aH ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun j => by
          have hv0 : (arm0 vt j).vertex = t := (harm0_fib vt _).mpr ⟨j, rfl⟩
          exact (hrot_ge _ (by omega)).trans (congrArg emb (harm0_rot vt hdeg1 j))
        have haH_pow : ∀ m : ℕ, (rH.rotate ^ m) (aH ⟨0, by omega⟩) =
            aH ⟨m % k, Nat.mod_lt _ (by omega)⟩ := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply, ihm, haH_rot]
            congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_add_mod])
        have haH_fib : ∀ d : Dart H, d.vertex = t ↔ ∃ j : Fin k, d = aH j := fun d => by
          constructor
          · intro hdv
            have hpow := rH.pow_rotationDistance (aH ⟨0, by omega⟩) d ((haH_v _).trans hdv.symm)
            rw [haH_pow] at hpow
            exact ⟨⟨(rH.rotationDistance (aH ⟨0, by omega⟩) d) % k, Nat.mod_lt _ (by omega)⟩,
              hpow.symm⟩
          · rintro ⟨j, rfl⟩; exact haH_v j
        have hp_fresh : ∀ j : Fin k, colId vt j ∉ H.vertices := fun j hm => by
          rw [hHv] at hm
          rcases hm with h0 | ⟨v', hv', j', heq⟩
          · have := hH0v_lt _ h0; have := hcolId_ge vt j; omega
          · have hv_eq := (hcolId_inj heq).1; rw [← hv_eq] at hv'; dsimp [vt] at hv'; omega
        have hp_inj : Function.Injective (colId vt) := fun i j hij =>
          Fin.ext (hcolId_inj hij).2
        obtain ⟨H', rH', embStep, colNew, hH'decl, hrH', hH'v, hembS_rev, hembS_a, hembS_nv,
          hembS_rot, hembS_fn, hcolNew_fc, hcolNew_v⟩ :=
          expandVertex_collar rH hHdecl hrH t k (by omega) aH haH_inj haH_fib haH_rot
            (colId vt) hp_fresh hp_inj
        let emb' : Dart H0 ↪ Dart H' := emb.trans embStep
        let collar' : ∀ v : Fin s, v.val < t + 1 → 1 ≤ deg v → Fin (3 * deg v) → Dart H' :=
          fun v hv hd =>
            if hlt : v.val < t then fun j => embStep (collar v hlt hd j)
            else
              have hveq : v = vt := Fin.ext (by dsimp [vt]; omega)
              fun j => colNew ⟨j.val, by dsimp only [k]; rw [← hveq]; exact j.isLt⟩
        refine ⟨H', rH', emb', collar', hH'decl, hrH', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u
          rw [hH'v, hHv]
          constructor
          · rintro ((h0 | ⟨v, hv, j, rfl⟩) | ⟨j, rfl⟩)
            · exact Or.inl h0
            · exact Or.inr ⟨v, by omega, j, rfl⟩
            · exact Or.inr ⟨vt, by dsimp [vt]; omega, j, rfl⟩
          · rintro (h0 | ⟨v, hv, j, rfl⟩)
            · exact Or.inl (Or.inl h0)
            · by_cases hlt : v.val < t
              · exact Or.inl (Or.inr ⟨v, hlt, j, rfl⟩)
              · have hveq : v = vt := Fin.ext (by dsimp [vt]; omega)
                subst hveq; exact Or.inr ⟨j, rfl⟩
        · intro d; exact (hembS_rev (emb d)).trans (congrArg embStep (hemb_rev d))
        · intro v hv j
          by_cases hlt : v.val < t
          · have hne : (emb (arm0 v j)).vertex ≠ t := by
              rw [hemb_lt v hlt j]; have := hcolId_ge v j; omega
            exact (hembS_nv _ hne).trans (hemb_lt v hlt j)
          · have hveq : v = vt := Fin.ext (by dsimp [vt]; omega)
            subst hveq; exact hembS_a j
        · intro d hd
          have hne : (emb d).vertex ≠ t := by rw [hemb_ge d (by omega)]; omega
          exact (hembS_nv _ hne).trans (hemb_ge d (by omega))
        · intro d hd
          have hne : (emb d).vertex ≠ t := by rw [hemb_ge d (by omega)]; omega
          exact (hembS_rot _ hne).trans (congrArg embStep (hrot_ge d (by omega)))
        · intro v hv hd
          dsimp only [collar']
          by_cases hlt : v.val < t
          · rw [dite_eq_left hlt]
            obtain ⟨hfc_v, hcv_v⟩ := hcol v hlt hd
            refine ⟨?_, fun j => ?_⟩
            · rw [show ((List.finRange (3 * deg v)).map fun j => embStep (collar v hlt hd j)) =
                  ((List.finRange (3 * deg v)).map (collar v hlt hd)).map embStep by
                  rw [List.map_map]; rfl]
              refine isFaceCycle_map_emb hfc_v embStep fun d hd_mem => ?_
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd_mem
              have hne1 : (collar v hlt hd j).vertex ≠ t := by
                rw [hcv_v j]; have := hcolId_ge v j; omega
              have hne2 : (collar v hlt hd j).reverse.vertex ≠ t := by
                have hstep := ((isFaceCycle_iff rH _).mp hfc_v).2.2
                  ⟨j.val, by simp [j.isLt]⟩
                have hfn_eq : rH.faceNext (collar v hlt hd j) =
                    collar v hlt hd ⟨(j.val + 1) % (3 * deg v), Nat.mod_lt _ (by omega)⟩ := by
                  simpa [List.getElem_map, List.getElem_finRange] using hstep
                have hrv : (collar v hlt hd j).reverse.vertex =
                    (rH.faceNext (collar v hlt hd j)).vertex := by
                  change (collar v hlt hd j).reverse.vertex =
                    (rH.rotate.symm (collar v hlt hd j).reverse).vertex
                  have := rH.vertex_rotate (rH.rotate.symm (collar v hlt hd j).reverse)
                  rw [rH.rotate.apply_symm_apply] at this; exact this
                rw [hrv, hfn_eq, hcv_v]
                have := hcolId_ge v ⟨(j.val + 1) % (3 * deg v), Nat.mod_lt _ (by omega)⟩; omega
              exact hembS_fn _ hne1 hne2
            · have hne : (collar v hlt hd j).vertex ≠ t := by
                rw [hcv_v j]; have := hcolId_ge v j; omega
              exact (hembS_nv _ hne).trans (hcv_v j)
          · rw [dite_eq_right hlt]
            have hveq : v = vt := Fin.ext (by dsimp [vt]; omega)
            subst hveq
            exact ⟨hcolNew_fc, hcolNew_v⟩
  -- Extract Step 2 at `t = s`:
  obtain ⟨H1, r1, emb1, collar1_raw, hH1decl, hr1, _, hemb1_rev, hemb1_v, _, _, hcol1_raw⟩ :=
    hstep2 s le_rfl
  let collar1 (v : Fin s) (hd : 1 ≤ deg v) : Fin (3 * deg v) → Dart H1 :=
    collar1_raw v v.isLt hd
  have hcol1_fc : ∀ (v : Fin s) (hd : 1 ≤ deg v),
      IsFaceCycle r1 ((List.finRange (3 * deg v)).map (collar1 v hd)) := fun v hd =>
    (hcol1_raw v v.isLt hd).1
  have hcol1_v : ∀ (v : Fin s) (hd : 1 ≤ deg v) (j : Fin (3 * deg v)),
      (collar1 v hd j).vertex = colId v j := fun v hd => (hcol1_raw v v.isLt hd).2
  -- Build the reusable `triGrid M N` outer-face rotation system once.
  obtain ⟨TG, rTG, perim, hTGdecl, hrTG, hTGv, hTGadj, hTGfc, hTGmap⟩ :=
    triGrid_outerFace_rotation M N hM hN
  have hperim_len : perim.length = P := by
    have := congrArg List.length hTGmap
    rw [List.length_map, triGridPerimVerts_length] at this
    exact this
  have hperim_v : ∀ p : Fin P,
      (perim[p.val]'(by omega)).vertex = (triGridPerimPoint M N hM hN p).val := fun p => by
    have h1 : (perim.map Dart.vertex)[p.val]'(by rw [List.length_map]; omega) =
        (triGridPerimVerts M N)[p.val]'(by rw [triGridPerimVerts_length]; exact p.isLt) := by
      simp only [hTGmap]
    rw [List.getElem_map] at h1
    exact h1
  -- Step 3: Inductively glue `TG` into box `v` for `v = 0, ..., s - 1`!
  have hstep3 : ∀ t : ℕ, t ≤ s →
      ∃ (H : Graph) (rH : RotationSystem H) (embH1 : Dart H1 ↪ Dart H)
        (φ : ∀ v : Fin s, v.val < t → Fin (M * N) → ℕ),
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
        rH.NumericalGenusZero ∧
        (∀ d : Dart H1, (embH1 d).reverse = embH1 d.reverse) ∧
        (∀ d : Dart H1, (embH1 d).vertex = 2 ^ t * d.vertex) ∧
        (∀ (v : Fin s) (hv : t ≤ v.val) (hd : 1 ≤ deg v),
          IsFaceCycle rH ((List.finRange (3 * deg v)).map (fun j => embH1 (collar1 v hd j)))) ∧
        (∀ (v₁ : Fin s) (hv₁ : v₁.val < t) (x₁ : Fin (M * N))
           (v₂ : Fin s) (hv₂ : v₂.val < t) (x₂ : Fin (M * N)),
          φ v₁ hv₁ x₁ = φ v₂ hv₂ x₂ → v₁ = v₂ ∧ x₁ = x₂) ∧
        (∀ (v₁ : Fin s) (hv₁ : v₁.val < t) (x₁ : Fin (M * N))
           (v₂ : Fin s) (hv₂ : t ≤ v₂.val) (j : Fin (3 * deg v₂)),
          φ v₁ hv₁ x₁ ≠ 2 ^ t * colId v₂ j) ∧
        (∀ (v : Fin s) (hv : v.val < t) (x y : Fin (M * N)), (triGrid M N).Adj x y →
          (φ v hv x, φ v hv y) ∈ H.edges ∨ (φ v hv y, φ v hv x) ∈ H.edges) ∧
        (∀ (v : Fin s) (hv : v.val < t) (i : Fin (deg v)) (j : Fin 3),
          φ v hv (triGridPerimPoint M N hM hN (slot v i j)) =
            2 ^ t * colId v ⟨3 * i.val + j.val, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨H1, r1, Function.Embedding.refl _, fun _ hv => absurd hv (Nat.not_lt_zero _),
        hH1decl, hr1, fun _ => rfl, fun _ => by simp, fun v _ hd => hcol1_fc v hd,
        fun _ hv => absurd hv (Nat.not_lt_zero _), fun _ hv => absurd hv (Nat.not_lt_zero _),
        fun _ hv => absurd hv (Nat.not_lt_zero _), fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro hts
      obtain ⟨H, rH, embH1, φ, hHdecl, hrH, hemb_rev, hemb_v, hrem_fc, hφ_inj, hφ_av, hφ_grid,
        hφ_port⟩ := ih (by omega)
      let vt : Fin s := ⟨t, hts⟩
      have hpow_pos : 0 < 2 ^ t := Nat.two_pow_pos t
      have hpow_succ : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, Nat.mul_comm]
      by_cases hdeg0 : deg vt = 0
      · -- Disjoint union with `TG` (box `vt` has no external ribbon wires).
        let H' := H.disjointUnion TG
        let rH' := rH.disjointUnion rTG
        let eU := disjointDartEquiv H TG
        have hH'decl := endpoints_declared_disjointUnion H TG hHdecl hTGdecl
        have hrH' := numericalGenusZero_disjointUnion rH rTG hHdecl hTGdecl hrH hrTG
        let embH1' : Dart H1 ↪ Dart H' :=
          embH1.trans ⟨fun d => eU (Sum.inl d), fun a b hab => Sum.inl.inj (eU.injective hab)⟩
        let φ' : ∀ v : Fin s, v.val < t + 1 → Fin (M * N) → ℕ := fun v hv x =>
          if hlt : v.val < t then 2 * φ v hlt x else 2 * x.val + 1
        refine ⟨H', rH', embH1', φ', hH'decl, hrH', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro d
          exact (reverse_disjointDartEquiv H TG (Sum.inl (embH1 d))).trans
            (congrArg (fun x => eU (Sum.inl x)) (hemb_rev d))
        · intro d
          change (eU (Sum.inl (embH1 d))).vertex = _
          rw [vertex_disjointDartEquiv_inl, hemb_v, hpow_succ, Nat.mul_assoc]
        · intro v hv hd
          have hfc_prev := hrem_fc v (by omega) hd
          let eInl : Dart H ↪ Dart H' :=
            ⟨fun d => eU (Sum.inl d), fun a b hab => Sum.inl.inj (eU.injective hab)⟩
          rw [show ((List.finRange (3 * deg v)).map fun j => embH1' (collar1 v hd j)) =
              ((List.finRange (3 * deg v)).map fun j => embH1 (collar1 v hd j)).map eInl
              by rw [List.map_map]; rfl]
          refine isFaceCycle_map_emb hfc_prev eInl fun d _ => ?_
          exact faceNext_disjointUnion rH rTG (Sum.inl d)
        · intro v₁ hv₁ x₁ v₂ hv₂ x₂ heq
          dsimp only [φ'] at heq
          split_ifs at heq with h1 h2
          · exact hφ_inj v₁ h1 x₁ v₂ h2 x₂ (by omega)
          · omega
          · omega
          · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · intro v₁ hv₁ x₁ v₂ hv₂ j heq
          dsimp only [φ'] at heq
          split_ifs at heq with h1
          · rw [hpow_succ, Nat.mul_assoc] at heq
            exact hφ_av v₁ h1 x₁ v₂ (by omega) j (by omega)
          · rw [hpow_succ, Nat.mul_assoc] at heq; omega
        · intro v hv x y hxy
          dsimp only [φ']
          split_ifs with hlt
          · have hcov := hφ_grid v hlt x y hxy
            have hone : ∀ a b : ℕ, (a, b) ∈ H.edges →
                (2 * a, 2 * b) ∈ H'.edges ∨ (2 * b, 2 * a) ∈ H'.edges := fun a b hab => by
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hab
              let d : Dart H := (⟨idx, hidx⟩, false)
              have h1 : d.vertex = a := by
                change (H.edges.getD idx (0, 0)).1 = a; rw [List.getD_eq_getElem _ _ hidx, hget]
              have h2 : d.reverse.vertex = b := by
                change (H.edges.getD idx (0, 0)).2 = b; rw [List.getD_eq_getElem _ _ hidx, hget]
              have hm := mem_edges_of_dart_inf (eU (Sum.inl d))
              dsimp only [eU] at hm
              rwa [vertex_disjointDartEquiv_inl, ← reverse_disjointDartEquiv, Sum.map_inl,
                vertex_disjointDartEquiv_inl, h1, h2] at hm
            rcases hcov with h | h
            · exact hone _ _ h
            · exact (hone _ _ h).symm
          · have hcov := hTGadj x y hxy
            have hone : ∀ a b : ℕ, (a, b) ∈ TG.edges →
                (2 * a + 1, 2 * b + 1) ∈ H'.edges ∨ (2 * b + 1, 2 * a + 1) ∈ H'.edges :=
              fun a b hab => by
                obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hab
                let d : Dart TG := (⟨idx, hidx⟩, false)
                have h1 : d.vertex = a := by
                  change (TG.edges.getD idx (0, 0)).1 = a; rw [List.getD_eq_getElem _ _ hidx, hget]
                have h2 : d.reverse.vertex = b := by
                  change (TG.edges.getD idx (0, 0)).2 = b; rw [List.getD_eq_getElem _ _ hidx, hget]
                have hm := mem_edges_of_dart_inf (eU (Sum.inr d))
                dsimp only [eU] at hm
                rwa [vertex_disjointDartEquiv_inr, ← reverse_disjointDartEquiv, Sum.map_inr,
                  vertex_disjointDartEquiv_inr, h1, h2] at hm
            rcases hcov with h | h
            · exact hone _ _ h
            · exact (hone _ _ h).symm
        · intro v hv i j
          have hlt : v.val < t := by
            by_contra hge
            have : v = vt := Fin.ext (by dsimp [vt]; omega)
            rw [this] at i; have := i.isLt; omega
          dsimp only [φ']; rw [dite_eq_left hlt, hφ_port v hlt i j, hpow_succ, Nat.mul_assoc]
      · -- Glue `TG` into collar of `vt` via `glueAlongFace_rotation_other`!
        have hdeg1 : 1 ≤ deg vt := by omega
        let k := 3 * deg vt
        let g : Fin k → Dart H := fun idx => embH1 (collar1 vt hdeg1 idx)
        have hg_v : ∀ idx : Fin k, (g idx).vertex = 2 ^ t * colId vt idx := fun idx =>
          (hemb_v _).trans (congrArg (2 ^ t * ·) (hcol1_v vt hdeg1 idx))
        have hg_inj : Function.Injective fun idx => (g idx).vertex := fun a b hab => by
          dsimp only at hab; rw [hg_v, hg_v] at hab
          exact Fin.ext (hcolId_inj (Nat.eq_of_mul_eq_mul_left hpow_pos hab)).2
        have hfcG : IsFaceCycle rH ((List.finRange k).flatMap fun idx => g idx :: []) := by
          have h1 : ((List.finRange k).flatMap fun idx => g idx :: []) =
              (List.finRange k).map g := by
            induction List.finRange k with
            | nil => rfl
            | cons x xs ih => simp [ih]
          rw [h1]; exact hrem_fc vt le_rfl hdeg1
        let pos : Fin k → Fin perim.length := fun idx =>
          ⟨(slot vt ⟨idx.val / 3, by omega⟩ ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩).val, by
            rw [hperim_len]; exact (slot vt _ _).isLt⟩
        have hanti : ∀ a b : Fin k, a < b → (pos b).val < (pos a).val := fun a b hab => by
          have hab' : a.val < b.val := Fin.lt_def.mp hab
          exact hslot_anti vt ⟨a.val / 3, by omega⟩ ⟨b.val / 3, by omega⟩
            ⟨a.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨b.val % 3, Nat.mod_lt _ (by omega)⟩
            (by dsimp; omega)
        let h : Fin k → Dart TG := fun idx => perim[(pos idx).val]'(pos idx).isLt
        have hh_v : ∀ idx : Fin k, (h idx).vertex =
            (triGridPerimPoint M N hM hN
              (slot vt ⟨idx.val / 3, by omega⟩ ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩)).val :=
          fun idx => hperim_v (slot vt _ _)
        have hh_inj : Function.Injective fun idx => (h idx).vertex := fun a b hab => by
          dsimp only at hab; rw [hh_v, hh_v] at hab
          have hslot_eq := triGridPerimPoint_injective M N hM hN (Fin.ext hab)
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
          · have := hanti a b (Fin.lt_def.mpr hlt')
            have h2 := congrArg Fin.val hslot_eq; dsimp [pos] at this; omega
          · have := hanti b a (Fin.lt_def.mpr hgt')
            have h2 := congrArg Fin.val hslot_eq; dsimp [pos] at this; omega
        obtain ⟨segH, hfcH⟩ := isFaceCycle_split_strictAnti hTGfc k (by omega) pos hanti
        obtain ⟨H', rH', eGlue, hH'decl, hrH', heG_rev, heG_vL, heG_vR, heG_fnL⟩ :=
          glueAlongFace_rotation_other rH rTG hHdecl hTGdecl hrH hrTG k (by omega)
            g (fun _ => []) h segH hfcG hfcH hg_inj hh_inj
        let embH1' : Dart H1 ↪ Dart H' :=
          embH1.trans ⟨fun d => eGlue (Sum.inl d), fun a b hab => Sum.inl.inj (eGlue.injective hab)⟩
        let φ' : ∀ v : Fin s, v.val < t + 1 → Fin (M * N) → ℕ := fun v hv x =>
          if hlt : v.val < t then 2 * φ v hlt x
          else if hx : ∃ idx : Fin k, x.val = (h idx).vertex then
            2 * (g hx.choose).vertex
          else 2 * x.val + 1
        refine ⟨H', rH', embH1', φ', hH'decl, hrH', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro d
          exact (heG_rev (Sum.inl (embH1 d))).trans
            (congrArg (fun x => eGlue (Sum.inl x)) (hemb_rev d))
        · intro d
          exact (heG_vL (embH1 d)).trans (by rw [hemb_v, hpow_succ, Nat.mul_assoc])
        · intro v hv hd
          have hfc_prev := hrem_fc v (by omega) hd
          let eInlG : Dart H ↪ Dart H' :=
            ⟨fun d => eGlue (Sum.inl d), fun a b hab => Sum.inl.inj (eGlue.injective hab)⟩
          rw [show ((List.finRange (3 * deg v)).map fun j => embH1' (collar1 v hd j)) =
              ((List.finRange (3 * deg v)).map fun j => embH1 (collar1 v hd j)).map eInlG
              by rw [List.map_map]; rfl]
          refine isFaceCycle_map_emb hfc_prev eInlG fun d hd_mem => ?_
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd_mem
          refine heG_fnL (embH1 (collar1 v hd j)) fun idx heq => ?_
          have hstep := ((isFaceCycle_iff rH _).mp hfc_prev).2.2
            ⟨j.val, by simp [j.isLt]⟩
          have hfn_eq : rH.faceNext (embH1 (collar1 v hd j)) =
              embH1 (collar1 v hd ⟨(j.val + 1) % (3 * deg v), Nat.mod_lt _ (by omega)⟩) := by
            simpa [List.getElem_map, List.getElem_finRange] using hstep
          have hv_eq := congrArg Dart.vertex (hfn_eq.symm.trans heq)
          rw [hemb_v, hcol1_v, hg_v] at hv_eq
          have hvv := (hcolId_inj (Nat.eq_of_mul_eq_mul_left hpow_pos hv_eq)).1
          have := congrArg Fin.val hvv; dsimp [vt] at this; omega
        · -- Injectivity of `φ'`:
          intro v₁ hv₁ x₁ v₂ hv₂ x₂ heq
          dsimp only [φ'] at heq
          by_cases h1 : v₁.val < t <;> by_cases h2 : v₂.val < t
          · rw [dite_eq_left h1, dite_eq_left h2] at heq
            exact hφ_inj v₁ h1 x₁ v₂ h2 x₂ (by omega)
          · rw [dite_eq_left h1, dite_eq_right h2] at heq
            exfalso
            by_cases hx2 : ∃ idx : Fin k, x₂.val = (h idx).vertex
            · rw [dite_eq_left hx2, hg_v] at heq
              exact hφ_av v₁ h1 x₁ vt le_rfl hx2.choose (by omega)
            · rw [dite_eq_right hx2] at heq; omega
          · rw [dite_eq_right h1, dite_eq_left h2] at heq
            exfalso
            by_cases hx1 : ∃ idx : Fin k, x₁.val = (h idx).vertex
            · rw [dite_eq_left hx1, hg_v] at heq
              exact hφ_av v₂ h2 x₂ vt le_rfl hx1.choose (by omega)
            · rw [dite_eq_right hx1] at heq; omega
          · rw [dite_eq_right h1, dite_eq_right h2] at heq
            refine ⟨Fin.ext (by omega), ?_⟩
            by_cases hx1 : ∃ idx : Fin k, x₁.val = (h idx).vertex <;>
              by_cases hx2 : ∃ idx : Fin k, x₂.val = (h idx).vertex
            · rw [dite_eq_left hx1, dite_eq_left hx2] at heq
              have hch : hx1.choose = hx2.choose := hg_inj (by dsimp only; omega)
              exact Fin.ext (hx1.choose_spec.trans (hch ▸ hx2.choose_spec.symm))
            · rw [dite_eq_left hx1, dite_eq_right hx2] at heq; omega
            · rw [dite_eq_right hx1, dite_eq_left hx2] at heq; omega
            · rw [dite_eq_right hx1, dite_eq_right hx2] at heq; exact Fin.ext (by omega)
        · -- Avoidance of unglued collars (`t + 1 ≤ v₂.val`):
          intro v₁ hv₁ x₁ v₂ hv₂ j heq
          dsimp only [φ'] at heq
          by_cases h1 : v₁.val < t
          · rw [dite_eq_left h1, hpow_succ, Nat.mul_assoc] at heq
            exact hφ_av v₁ h1 x₁ v₂ (by omega) j (by omega)
          · rw [dite_eq_right h1, hpow_succ, Nat.mul_assoc] at heq
            by_cases hx1 : ∃ idx : Fin k, x₁.val = (h idx).vertex
            · rw [dite_eq_left hx1, hg_v] at heq
              have hmul_eq : 2 ^ t * colId vt hx1.choose = 2 ^ t * colId v₂ j := by omega
              have hvv := (hcolId_inj (Nat.eq_of_mul_eq_mul_left hpow_pos hmul_eq)).1
              have := congrArg Fin.val hvv; dsimp only [vt] at this; omega
            · rw [dite_eq_right hx1] at heq; omega
        · -- Box `triGrid` edge coverage:
          intro v hv x y hxy
          dsimp only [φ']
          by_cases hlt : v.val < t
          · rw [dite_eq_left hlt, dite_eq_left hlt]
            have hcov := hφ_grid v hlt x y hxy
            have hone : ∀ a b : ℕ, (a, b) ∈ H.edges →
                (2 * a, 2 * b) ∈ H'.edges ∨ (2 * b, 2 * a) ∈ H'.edges := fun a b hab => by
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hab
              let d : Dart H := (⟨idx, hidx⟩, false)
              have h1 : d.vertex = a := by
                change (H.edges.getD idx (0, 0)).1 = a; rw [List.getD_eq_getElem _ _ hidx, hget]
              have h2 : d.reverse.vertex = b := by
                change (H.edges.getD idx (0, 0)).2 = b; rw [List.getD_eq_getElem _ _ hidx, hget]
              have hm := mem_edges_of_dart_inf (eGlue (Sum.inl d))
              rwa [heG_vL, heG_rev, Sum.map_inl, heG_vL, h1, h2] at hm
            rcases hcov with h1 | h1
            · exact hone _ _ h1
            · exact (hone _ _ h1).symm
          · rw [dite_eq_right hlt, dite_eq_right hlt]
            have hcov := hTGadj x y hxy
            let mapR (a : ℕ) : ℕ :=
              if hx : ∃ idx : Fin k, a = (h idx).vertex then 2 * (g hx.choose).vertex
              else 2 * a + 1
            have hone : ∀ a b : ℕ, (a, b) ∈ TG.edges →
                (mapR a, mapR b) ∈ H'.edges ∨ (mapR b, mapR a) ∈ H'.edges := fun a b hab => by
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hab
              let d : Dart TG := (⟨idx, hidx⟩, false)
              have h1 : d.vertex = a := by
                change (TG.edges.getD idx (0, 0)).1 = a; rw [List.getD_eq_getElem _ _ hidx, hget]
              have h2 : d.reverse.vertex = b := by
                change (TG.edges.getD idx (0, 0)).2 = b; rw [List.getD_eq_getElem _ _ hidx, hget]
              have hm := mem_edges_of_dart_inf (eGlue (Sum.inr d))
              rwa [heG_vR, heG_rev, Sum.map_inr, heG_vR, h1, h2] at hm
            rcases hcov with h1 | h1
            · exact hone _ _ h1
            · exact (hone _ _ h1).symm
        · -- Ribbon port alignment:
          intro v hv i j
          dsimp only [φ']
          by_cases hlt : v.val < t
          · rw [dite_eq_left hlt, hφ_port v hlt i j, hpow_succ, Nat.mul_assoc]
          · rw [dite_eq_right hlt]
            have hveq : v = vt := Fin.ext (by dsimp [vt]; omega)
            subst hveq
            let idx0 : Fin k := ⟨3 * i.val + j.val, by omega⟩
            have hidx_v : (triGridPerimPoint M N hM hN (slot vt i j)).val = (h idx0).vertex := by
              rw [hh_v idx0]; congr 3
              · exact Fin.ext (by dsimp [idx0]; omega)
              · exact Fin.ext (by dsimp [idx0]; omega)
            have hex : ∃ idx : Fin k,
                (triGridPerimPoint M N hM hN (slot vt i j)).val = (h idx).vertex :=
              ⟨idx0, hidx_v⟩
            rw [dite_eq_left hex, hg_v, hpow_succ, Nat.mul_assoc]
            have hch : hex.choose = idx0 := hh_inj (hex.choose_spec.symm.trans hidx_v)
            rw [hch]
  -- Step 4: Extract at `t = s` and invoke `isPlanarGraph_of_listed_supergraph`!
  obtain ⟨Hf, rHf, embH1, φf, hHfdecl, hrHf, hemb_rev, hemb_v, _, hφ_inj, _, hφ_grid, hφ_port⟩ :=
    hstep3 s le_rfl
  let φEmb : Fin (s * (M * N)) ↪ ℕ :=
    ⟨fun z => let p := finProdFinEquiv.symm z; φf p.1 p.1.isLt p.2,
      fun a b hab => by
        dsimp only at hab
        have ⟨h1, h2⟩ := hφ_inj _ _ _ _ _ _ hab
        exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)⟩
  refine isPlanarGraph_of_listed_supergraph _ Hf φEmb hHfdecl ⟨rHf, hrHf⟩ fun a b hab => ?_
  rw [ribbonInflateGraph_adj_iff] at hab
  rcases hab.2 with ⟨hveq, hgrid⟩ | ⟨iu, iv, j, hrev, hpa, hpb⟩
  · -- Internal `triGrid M N` edge inside a single box!
    have ha_eq : φEmb a = φf (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).1.isLt
        (finProdFinEquiv.symm a).2 := rfl
    have hb_eq : φEmb b = φf (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).1.isLt
        (finProdFinEquiv.symm b).2 := by
      change φf (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).1.isLt
          (finProdFinEquiv.symm b).2 = _
      exact (congrArg (fun u : Fin s => φf u u.isLt (finProdFinEquiv.symm b).2) hveq).symm
    rw [ha_eq, hb_eq]
    exact hφ_grid _ _ _ _ hgrid
  · -- Inter-box `3`-lane ribbon edge via `embH1 (emb1 (e0 (arm u iu, j)))`!
    let u := (finProdFinEquiv.symm a).1
    let v := (finProdFinEquiv.symm b).1
    have hiu_lt : iu.val < deg u := iu.isLt
    have hiv_lt : iv.val < deg v := iv.isLt
    let dH : Dart Hf := embH1 (emb1 (e0 (arm u iu, j)))
    have hdH_v : dH.vertex = φEmb a := by
      have ha' : φEmb a = φf u u.isLt (triGridPerimPoint M N hM hN (slot u iu j)) := by
        change φf u u.isLt (finProdFinEquiv.symm a).2 = _; rw [hpa]
      rw [ha', hφ_port u u.isLt iu j, hemb_v]
      have harm_eq : e0 (arm u iu, j) = arm0 u ⟨3 * iu.val + j.val, by omega⟩ := by
        dsimp only [arm0]
        exact congrArg e0 (Prod.ext (congrArg (arm u) (Fin.ext (by dsimp; omega)))
          (Fin.ext (by dsimp; omega)))
      rw [harm_eq, hemb1_v u u.isLt ⟨3 * iu.val + j.val, by omega⟩]
    have hdH_rv : dH.reverse.vertex = φEmb b := by
      have hb' : φEmb b = φf v v.isLt (triGridPerimPoint M N hM hN (slot v iv (Fin.rev j))) := by
        change φf v v.isLt (finProdFinEquiv.symm b).2 = _; rw [hpb]
      rw [hb', hφ_port v v.isLt iv (Fin.rev j)]
      have hrev_eq : dH.reverse = embH1 (emb1 (e0 (arm v iv, Fin.rev j))) := by
        dsimp only [dH]
        rw [hemb_rev, hemb1_rev, he0_rev, hrev]
      rw [hrev_eq, hemb_v]
      have harm_eq : e0 (arm v iv, Fin.rev j) =
          arm0 v ⟨3 * iv.val + (Fin.rev j).val, by omega⟩ := by
        dsimp only [arm0]
        exact congrArg e0 (Prod.ext (congrArg (arm v) (Fin.ext (by dsimp; omega)))
          (Fin.ext (by dsimp; omega)))
      rw [harm_eq, hemb1_v v v.isLt ⟨3 * iv.val + (Fin.rev j).val, by omega⟩]
    have hm := mem_edges_of_dart_inf dH
    rwa [hdH_v, hdH_rv] at hm

end Papers.arxiv_2509_11322
