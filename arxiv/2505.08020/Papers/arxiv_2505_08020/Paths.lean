module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2505_08020.KeyLemma

import Mathlib.Data.Finset.Card
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Path List Colouring Reconfiguration (`path-lem`)

Formalizes Lemma `path-lem` from Section 4.1 of `arXiv:2505.08020`:
- `pathGraph_exists_seq`: for `n ≥ 3`, if `L` is a `+1`-list assignment for `pathGraph n`
  with `|⋃ v, L v| ≥ 4`, any two unfrozen `L`-colourings are connected by an `L`-recolouring
  sequence of length at most `3 * n ^ 2 + 10 * n`.
- `pathGraph_equiv`: `ListRecoloringEquiv (pathGraph n) L a b` under the same hypotheses.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Lemma `\label{path-lem}` (lines 1009-1036): `pathGraph_exists_seq`, `pathGraph_equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section PathLemma

variable {V α : Type*}

private lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ : 0 < s₁.length := List.length_pos_of_ne_nil h₁
  have hp₂ : 0 < s₂.length := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]
  omega

private lemma recolor_step_from_unfrozen {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V)
    (hu : IsVertexUnfrozen G L a u) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u ≠ a u ∧
      (∀ z : V, z ≠ u → c z = a z) ∧
      seq.length = 2 := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  let c := a.recolorVertex u col hcolnbr
  exact ⟨c, [a, c], IsListRecoloringSeqFrom.of_recolorVertex ha u col hcolnbr hcolL,
    by simpa [c] using hcolne, fun z hz ↦ a.recolorVertex_of_ne u col hcolnbr hz, rfl⟩

private lemma recolor_step_to_target {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (col : α)
    (hcolL : col ∈ L u) (hnbr : ∀ z : V, G.Adj u z → a z ≠ col) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u = col ∧
      (∀ z : V, z ≠ u → c z = a z) ∧
      seq.length - 1 ≤ 1 := by
  classical
  by_cases hau : a u = col
  · exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, hau, fun _ _ ↦ rfl, by simp⟩
  · let c := a.recolorVertex u col hnbr
    exact ⟨c, [a, c], IsListRecoloringSeqFrom.of_recolorVertex ha u col hnbr hcolL,
      by simp [c], fun z hz ↦ a.recolorVertex_of_ne u col hnbr hz, by simp⟩

private lemma exists_mem_notMem_finset {S T : Finset α} (h : T.card < S.card) :
    ∃ x ∈ S, x ∉ T := by
  classical
  by_contra hno
  push Not at hno
  exact absurd (Finset.card_le_card (Finset.subset_iff.mpr hno)) (by omega)

private lemma degree_induce_le_sub_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Set V} [Fintype W] [DecidableRel (G.induce W).Adj] {v : V} (hv : v ∈ W)
    {w : V} (hvw : G.Adj v w) (hw : w ∉ W) :
    (G.induce W).degree ⟨v, hv⟩ + 1 ≤ G.degree v := by
  classical
  have hsub : ((G.induce W).neighborFinset ⟨v, hv⟩).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      (G.neighborFinset v).erase w := by
    intro u hu
    obtain ⟨⟨u', hu'⟩, hmem, rfl⟩ := Finset.mem_map.mp hu
    have hadj : G.Adj v u' := ((G.induce W).mem_neighborFinset ⟨v, hv⟩ ⟨u', hu'⟩).mp hmem
    exact Finset.mem_erase.mpr ⟨fun h ↦ hw (h ▸ hu'), (G.mem_neighborFinset v u').mpr hadj⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map, (G.induce W).card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem ((G.mem_neighborFinset v w).mpr hvw),
    G.card_neighborFinset_eq_degree] at hle
  have hpos : 0 < (G.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
  rw [G.card_neighborFinset_eq_degree] at hpos
  omega

private lemma pathGraph_degree_le_two {n : ℕ} (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hn : 0 < n := v.pos
  have hsub : (pathGraph n).neighborFinset v ⊆
      {⟨v.val - 1, by omega⟩, ⟨min (n - 1) (v.val + 1), by omega⟩} := by
    intro u hu; rw [mem_neighborFinset, pathGraph_adj] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma pathGraph_degree_interior {n : ℕ} {v : Fin n} (h0 : 0 < v.val)
    (h1 : v.val + 1 < n) : (pathGraph n).degree v = 2 := by
  have hle := pathGraph_degree_le_two v
  have hge : 2 ≤ (pathGraph n).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let u₁ : Fin n := ⟨v.val - 1, by omega⟩
    let u₂ : Fin n := ⟨v.val + 1, h1⟩
    have hne : u₁ ≠ u₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [u₁, u₂] at this; omega
    have hsub : {u₁, u₂} ⊆ (pathGraph n).neighborFinset v := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [mem_neighborFinset, pathGraph_adj]; right; dsimp [u₁]; omega
      · rw [Finset.mem_singleton.mp hx', mem_neighborFinset, pathGraph_adj]; left; dsimp [u₂]
    exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
  omega

private lemma pathGraph_degree_endpoint {n : ℕ} (hn : 2 ≤ n) {v : Fin n}
    (hv : v.val = 0 ∨ v.val + 1 = n) : (pathGraph n).degree v = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases hv with h0 | hlast
  · have heq : (pathGraph n).neighborFinset v = {⟨1, by omega⟩} := by
      ext u
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [heq, Finset.card_singleton]
  · have heq : (pathGraph n).neighborFinset v = {⟨n - 2, by omega⟩} := by
      ext u
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [heq, Finset.card_singleton]

private def revColoring {n : ℕ} (c : (pathGraph n).Coloring α) : (pathGraph n).Coloring α :=
  Coloring.mk (fun k ↦ c (TauCeti.pathGraphRevIso n k)) fun {_ _} huv ↦
    c.valid ((TauCeti.pathGraphRevIso n).map_adj_iff.mpr huv)

private lemma revColoring_apply {n : ℕ} (c : (pathGraph n).Coloring α) (k : Fin n) :
    revColoring c k = c (TauCeti.pathGraphRevIso n k) := rfl

private lemma revColoring_revColoring {n : ℕ} (c : (pathGraph n).Coloring α) :
    revColoring (revColoring c) = c := by
  ext k
  simp only [revColoring_apply, TauCeti.pathGraphRevIso_apply, Fin.rev_rev]

private lemma revColoring_respectsList {n : ℕ} {L : Fin n → Finset α}
    {c : (pathGraph n).Coloring α}
    (hc : c.RespectsList (fun k ↦ L (TauCeti.pathGraphRevIso n k))) :
    (revColoring c).RespectsList L := fun k ↦ by
  have hk := hc (TauCeti.pathGraphRevIso n k)
  simpa only [revColoring_apply, TauCeti.pathGraphRevIso_apply, Fin.rev_rev] using hk

private lemma revColoring_seq {n : ℕ} {L : Fin n → Finset α}
    {a b : (pathGraph n).Coloring α} {seq : List ((pathGraph n).Coloring α)}
    (hseq : IsListRecoloringSeqFrom (fun k ↦ L (TauCeti.pathGraphRevIso n k))
      (revColoring a) (revColoring b) seq) :
    IsListRecoloringSeqFrom L a b (seq.map revColoring) := by
  let φ := TauCeti.pathGraphRevIso n
  refine ⟨⟨?_, ?_, ?_⟩, fun d hd ↦ ?_⟩
  · rw [isRecoloringSeq_iff, List.isChain_map]
    exact hseq.1.1.imp fun c₁ c₂ ⟨v, hv⟩ ↦ ⟨φ v, fun w hw ↦ by
      have hne : φ w ≠ v := fun h ↦ hw (by
        have := congrArg φ h
        simpa only [φ, TauCeti.pathGraphRevIso_apply, Fin.rev_rev] using this)
      exact hv (φ w) hne⟩
  · rw [List.head?_map, hseq.1.2.1]; exact congrArg some (revColoring_revColoring a)
  · rw [List.getLast?_map, hseq.1.2.2]; exact congrArg some (revColoring_revColoring b)
  · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hd
    exact revColoring_respectsList (hseq.2 c hc_mem)

private lemma exists_non_subset_pair [DecidableEq α] {n : ℕ} (hn : 3 ≤ n) {L : Fin n → Finset α}
    (hplus : IsPlusList (pathGraph n) L 1)
    (hno2 : ∀ v : Fin n, ¬ IsPlusListAt (pathGraph n) L 2 v)
    (hcard : 4 ≤ (Finset.univ.biUnion L).card) :
    ∃ (i : ℕ) (hi : i + 1 < n),
      ¬ L ⟨i, by omega⟩ ⊆ L ⟨i + 1, hi⟩ ∧ ¬ L ⟨i + 1, hi⟩ ⊆ L ⟨i, by omega⟩ := by
  classical
  have hint : ∀ v : Fin n, 0 < v.val → v.val + 1 < n → (L v).card = 3 := fun v h0 h1 ↦ by
    have hge := hplus v; have hlt := hno2 v
    rw [isPlusListAt_iff, pathGraph_degree_interior h0 h1] at hge hlt; omega
  have hend : ∀ v : Fin n, v.val = 0 ∨ v.val + 1 = n → (L v).card = 2 := fun v hv ↦ by
    have hge := hplus v; have hlt := hno2 v
    rw [isPlusListAt_iff, pathGraph_degree_endpoint (by omega) hv] at hge hlt; omega
  by_contra hno
  push Not at hno
  have hcomp : ∀ (k : ℕ) (hk : k + 1 < n),
      L ⟨k, by omega⟩ ⊆ L ⟨k + 1, hk⟩ ∨ L ⟨k + 1, hk⟩ ⊆ L ⟨k, by omega⟩ := fun k hk ↦
    if h : L ⟨k, by omega⟩ ⊆ L ⟨k + 1, hk⟩ then Or.inl h else Or.inr (hno k hk h)
  have heq_int : ∀ (k : ℕ) (_ : 1 ≤ k) (hk2 : k + 1 < n),
      L ⟨k, by omega⟩ = L ⟨1, by omega⟩ := by
    intro k; induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk1 hk2
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · have heq := ih (by omega) (by omega)
        have hc1 := hint ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hc2 := hint ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [← heq]
        rcases hcomp k (by omega) with hs | hs
        · exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm
        · exact Finset.eq_of_subset_of_card_le hs (by omega)
  have hall_sub : ∀ v : Fin n, L v ⊆ L ⟨1, by omega⟩ := fun v ↦ by
    by_cases h0 : v.val = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext h0]
      rcases hcomp 0 (by omega) with hs | hs
      · exact hs
      · have := hend ⟨0, by omega⟩ (Or.inl rfl)
        have := hint ⟨0 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have := Finset.card_le_card hs; omega
    · by_cases hlast : v.val + 1 = n
      · rw [show v = ⟨(n - 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
          ← heq_int (n - 2) (by omega) (by omega)]
        rcases hcomp (n - 2) (by omega) with hs | hs
        · have := hint ⟨n - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have := hend ⟨(n - 2) + 1, by omega⟩ (Or.inr (by dsimp; omega))
          have := Finset.card_le_card hs; omega
        · exact hs
      · rw [show v = ⟨v.val, v.isLt⟩ from Fin.ext rfl, heq_int v.val (by omega) (by omega)]
  have hsub : Finset.univ.biUnion L ⊆ L ⟨1, by omega⟩ :=
    Finset.biUnion_subset.mpr fun v _ ↦ hall_sub v
  have hle := Finset.card_le_card hsub
  have hc1 := hint ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  omega

private lemma connected_pathGraph_ge {n r : ℕ} (hr : r < n) :
    ((pathGraph n).induce {k : Fin n | r ≤ k.val}).Connected := by
  let S : Set (Fin n) := {k : Fin n | r ≤ k.val}
  let f : pathGraph (n - r) →g (pathGraph n).induce S :=
    { toFun := fun j ↦ ⟨⟨r + j.val, by omega⟩, by change r ≤ r + j.val; omega⟩
      map_rel' := fun {a b} hab ↦ by
        rw [pathGraph_adj] at hab; change (pathGraph n).Adj ⟨r + a.val, _⟩ ⟨r + b.val, _⟩
        rw [pathGraph_adj]; dsimp; omega }
  have hsurj : Function.Surjective f := fun ⟨k, hk⟩ ↦
    ⟨⟨k.val - r, by change r ≤ k.val at hk; omega⟩, Subtype.ext (Fin.ext (by
      change r + (k.val - r) = k.val; change r ≤ k.val at hk; omega))⟩
  exact {
    preconnected := fun u v ↦ by
      obtain ⟨ku, rfl⟩ := hsurj u; obtain ⟨kv, rfl⟩ := hsurj v
      obtain ⟨w⟩ := (connected_pathGraph.mpr (by omega : n - r ≠ 0)).preconnected ku kv
      exact ⟨w.map f⟩
    nonempty := ⟨f ⟨0, by omega⟩⟩ }

private lemma card_fin_ge {n r : ℕ} (hr : r ≤ n) :
    Fintype.card ({k : Fin n | r ≤ k.val} : Set (Fin n)) = n - r := by
  let e : Fin (n - r) ≃ ({k : Fin n | r ≤ k.val} : Set (Fin n)) :=
    { toFun := fun j ↦ ⟨⟨r + j.val, by omega⟩, by change r ≤ r + j.val; omega⟩
      invFun := fun k ↦ ⟨k.1.val - r, by have hk : r ≤ k.1.val := k.2; omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun k ↦
        Subtype.ext (Fin.ext (by have hk : r ≤ k.1.val := k.2; dsimp; omega)) }
  rw [← Fintype.card_congr e, Fintype.card_fin]

private lemma pathGraph_fix_suffix {n i : ℕ} (hi1 : i + 1 < n)
    {L : Fin n → Finset α} (hplus : IsPlusList (pathGraph n) L 1)
    {c a' : (pathGraph n).Coloring α} (hc : c.RespectsList L) (ha' : a'.RespectsList L)
    (hc0 : c ⟨i, by omega⟩ ∉ L ⟨i + 1, hi1⟩) :
    ∃ (c₁ : (pathGraph n).Coloring α) (seq : List ((pathGraph n).Coloring α)),
      IsListRecoloringSeqFrom L c c₁ seq ∧
      (∀ k : Fin n, k.val ≤ i + 1 → c₁ k = c k) ∧
      (∀ k : Fin n, i + 3 ≤ k.val → c₁ k = a' k) ∧
      seq.length - 1 ≤ (3 * (n - (i + 1)) ^ 2 + 5 * (n - (i + 1))) / 2 := by
  classical
  by_cases hi3 : n ≤ i + 3
  · exact ⟨c, [c], IsListRecoloringSeqFrom.refl hc, fun _ _ ↦ rfl, fun k hk ↦ by omega, by simp⟩
  · have hi3' : i + 3 < n := by omega
    let R : Set (Fin n) := {k : Fin n | i + 1 ≤ k.val}
    have hconnR := connected_pathGraph_ge (n := n) hi1
    have hplusR : IsPlusList ((pathGraph n).induce R) (listRestrict (pathGraph n) L c R) 1 :=
      fun u ↦ isPlusListAt_listRestrict c R (hplus u.1)
    let vi : Fin n := ⟨i, by omega⟩
    let vi1 : Fin n := ⟨i + 1, hi1⟩
    let vi2 : Fin n := ⟨i + 2, by omega⟩
    let vi3 : Fin n := ⟨i + 3, hi3'⟩
    have hvi1R : vi1 ∈ R := by change i + 1 ≤ i + 1; omega
    have hdeg_le := degree_induce_le_sub_one hvi1R
      (show (pathGraph n).Adj vi1 vi by rw [pathGraph_adj]; right; dsimp [vi, vi1])
      (show vi ∉ R by change ¬ i + 1 ≤ i; omega)
    have hplus2 : IsPlusListAt ((pathGraph n).induce R)
        (listRestrict (pathGraph n) L c R) 2 ⟨vi1, hvi1R⟩ := by
      rw [isPlusListAt_iff]
      have hsub : L vi1 ⊆ listRestrict (pathGraph n) L c R ⟨vi1, hvi1R⟩ := fun col hcolL ↦ by
        rw [mem_listRestrict_iff]
        refine ⟨hcolL, fun w hwu hwR ↦ ?_⟩
        rw [pathGraph_adj] at hwu
        have hwi : w = vi := Fin.ext (by
          change ¬ i + 1 ≤ w.val at hwR; dsimp [vi, vi1] at *; omega)
        subst hwi; exact fun heq ↦ hc0 (heq ▸ hcolL)
      have h1 := hplus vi1; rw [isPlusListAt_iff] at h1
      have := Finset.card_le_card hsub; omega
    have hL2 : 3 ≤ (L vi2).card := by
      have := hplus vi2
      rw [isPlusListAt_iff, pathGraph_degree_interior (by dsimp [vi2]; omega)
        (by dsimp [vi2]; omega)] at this
      exact this
    obtain ⟨col₂, hcol₂L, hcol₂_not⟩ := exists_mem_notMem_finset
      (S := L vi2) (T := {c vi1, a' vi3}) (Finset.card_le_two.trans_lt hL2)
    have hcol₂_ne1 : col₂ ≠ c vi1 := fun h ↦ hcol₂_not (h ▸ Finset.mem_insert_self _ _)
    have hcol₂_ne3 : col₂ ≠ a' vi3 :=
      fun h ↦ hcol₂_not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
    let fR : R → α := fun u ↦
      if u.1.val = i + 1 then c vi1 else if u.1.val = i + 2 then col₂ else a' u.1
    have hfR_valid : ∀ {u v : R}, ((pathGraph n).induce R).Adj u v → fR u ≠ fR v := by
      intro u v huv_adj
      have huv : u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
        change (pathGraph n).Adj u.1 v.1 at huv_adj
        rwa [pathGraph_adj] at huv_adj
      have huR : i + 1 ≤ u.1.val := u.2; have hvR : i + 1 ≤ v.1.val := v.2
      dsimp only [fR]
      split_ifs with hu1 hu2 hv1 hv2 hv1' hv2'
      · omega
      · exact hcol₂_ne1.symm
      · omega
      · exact hcol₂_ne1
      · omega
      · rw [show v.1 = vi3 from Fin.ext (by dsimp [vi3]; omega)]
        exact hcol₂_ne3
      · omega
      · rw [show u.1 = vi3 from Fin.ext (by dsimp [vi3]; omega)]
        exact hcol₂_ne3.symm
      · exact a'.valid huv_adj
    let tR : ((pathGraph n).induce R).Coloring α := Coloring.mk fR hfR_valid
    have htR_list : tR.RespectsList (listRestrict (pathGraph n) L c R) := fun u ↦ by
      rw [mem_listRestrict_iff]; have huR : i + 1 ≤ u.1.val := u.2
      refine ⟨?_, fun w huw hwR ↦ ?_⟩
      · change fR u ∈ L u.1; dsimp only [fR]; split_ifs with h1 h2
        · rw [show u.1 = vi1 from Fin.ext h1]; exact hc vi1
        · rw [show u.1 = vi2 from Fin.ext h2]; exact hcol₂L
        · exact ha' u.1
      · rw [pathGraph_adj] at huw
        have hwi : w = vi := Fin.ext (by change ¬ i + 1 ≤ w.val at hwR; dsimp [vi]; omega)
        have hu1 : u.1.val = i + 1 := by change ¬ i + 1 ≤ w.val at hwR; omega
        subst hwi; change c vi ≠ fR u; simp only [fR, hu1, ↓reduceIte]
        exact fun heq ↦ hc0 (heq.symm ▸ hc vi1)
    obtain ⟨seqR, hseqR, hlenR⟩ := keyLemma_exists_seq hconnR hplusR ⟨⟨vi1, hvi1R⟩, hplus2⟩
      (induce_respectsList_listRestrict hc R) htR_list
    obtain ⟨htR', seq, hseq, hlen, _⟩ := lift_listRecoloringSeq_of_induce hc hseqR
    refine ⟨overrideColoring c R tR htR', seq, hseq, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · by_cases hkR : k ∈ R
      · have hk1 : k.val = i + 1 := by change i + 1 ≤ k.val at hkR; omega
        rw [overrideColoring_apply_mem c tR htR' hkR]
        change fR ⟨k, hkR⟩ = c k
        simp only [fR, hk1, ↓reduceIte]
        exact congrArg c (Fin.ext hk1.symm)
      · exact overrideColoring_apply_notMem c tR htR' hkR
    · have hkR : k ∈ R := by change i + 1 ≤ k.val; omega
      rw [overrideColoring_apply_mem c tR htR' hkR]
      change fR ⟨k, hkR⟩ = a' k
      simp only [fR, show k.val ≠ i + 1 by omega, show k.val ≠ i + 2 by omega, ↓reduceIte]
    · rw [card_fin_ge (by omega : i + 1 ≤ n)] at hlenR; omega

private lemma pathGraph_finish_four {n i : ℕ} (hi1 : i + 1 < n)
    {L : Fin n → Finset α} (hplus : IsPlusList (pathGraph n) L 1)
    {a' c₂ : (pathGraph n).Coloring α} (ha' : a'.RespectsList L) (hc₂ : c₂.RespectsList L)
    (hunf : IsVertexUnfrozen (pathGraph n) L a' ⟨i, by omega⟩)
    (hc20 : c₂ ⟨i, by omega⟩ ∉ L ⟨i + 1, hi1⟩)
    (hagree : ∀ k : Fin n, k.val + 2 ≤ i ∨ i + 3 ≤ k.val → c₂ k = a' k) :
    ∃ seq : List ((pathGraph n).Coloring α),
      IsListRecoloringSeqFrom L a' c₂ seq ∧ seq.length - 1 ≤ 7 := by
  classical
  let vi : Fin n := ⟨i, by omega⟩
  let vi1 : Fin n := ⟨i + 1, hi1⟩
  have hvi_nbr : ∀ (d : (pathGraph n).Coloring α), d.RespectsList L →
      (∀ z : Fin n, z.val + 1 = i → d z ≠ c₂ vi) →
      ∀ z : Fin n, (pathGraph n).Adj vi z → d z ≠ c₂ vi := by
    intro d hd hz_left z hviz heq
    rw [pathGraph_adj] at hviz
    rcases hviz with h | h
    · rw [show z = vi1 from Fin.ext (by dsimp [vi, vi1] at *; omega)] at heq
      exact hc20 (heq ▸ hd vi1)
    · exact hz_left z h heq
  have hd1 : ∃ (d₁ : (pathGraph n).Coloring α) (seq₁ : List ((pathGraph n).Coloring α)),
      IsListRecoloringSeqFrom L a' d₁ seq₁ ∧ d₁ vi = c₂ vi ∧
      (∀ k : Fin n, k.val + 2 ≤ i ∨ i + 1 ≤ k.val → d₁ k = a' k) ∧
      seq₁.length - 1 ≤ 3 := by
    by_cases hi0 : i = 0
    · obtain ⟨d₁, s₁, hs₁, hd₁i, hd₁_o, hl₁⟩ :=
        recolor_step_to_target ha' vi (c₂ vi) (hc₂ vi) (hvi_nbr a' ha' fun z hz ↦ by omega)
      exact ⟨d₁, s₁, hs₁, hd₁i, fun k hk ↦ hd₁_o k fun h ↦ by subst h; dsimp [vi] at hk; omega,
        hl₁.trans (by omega)⟩
    · let vim1 : Fin n := ⟨i - 1, by omega⟩
      have hadj_m1 : (pathGraph n).Adj vi vim1 := by
        rw [pathGraph_adj]; right; dsimp [vi, vim1]; omega
      by_cases ha_m1 : a' vim1 ≠ c₂ vi
      · obtain ⟨d₁, s₁, hs₁, hd₁i, hd₁_o, hl₁⟩ :=
          recolor_step_to_target ha' vi (c₂ vi) (hc₂ vi)
            (hvi_nbr a' ha' fun z hz ↦ by
              rw [show z = vim1 from Fin.ext (by dsimp [vim1]; omega)]; exact ha_m1)
        exact ⟨d₁, s₁, hs₁, hd₁i,
          fun k hk ↦ hd₁_o k fun h ↦ by subst h; dsimp [vi] at hk; omega,
          hl₁.trans (by omega)⟩
      · push Not at ha_m1
        by_cases hm1_unf : IsVertexUnfrozen (pathGraph n) L a' vim1
        · obtain ⟨d₀, s₀, hs₀, hd₀_ne, hd₀_o, hl₀⟩ := recolor_step_from_unfrozen ha' vim1 hm1_unf
          have hd₀L := hs₀.2 d₀ (List.mem_of_getLast? hs₀.1.2.2)
          obtain ⟨d₁, s₁, hs₁, hd₁i, hd₁_o, hl₁⟩ :=
            recolor_step_to_target hd₀L vi (c₂ vi) (hc₂ vi)
              (hvi_nbr d₀ hd₀L fun z hz ↦ by
                rw [show z = vim1 from Fin.ext (by dsimp [vim1]; omega), ← ha_m1]; exact hd₀_ne)
          refine ⟨d₁, s₀ ++ s₁.tail, hs₀.append hs₁, hd₁i, fun k hk ↦ ?_, ?_⟩
          · rw [hd₁_o k (fun h ↦ by subst h; dsimp [vi] at hk; omega),
              hd₀_o k (fun h ↦ by subst h; dsimp [vim1] at hk; omega)]
          · rw [append_length_sub_one hs₀.1.ne_nil hs₁.1.ne_nil]; omega
        · obtain ⟨d₀, s₀, hs₀, hd₀_ne, hd₀_o, hl₀⟩ := recolor_step_from_unfrozen ha' vi hunf
          have hd₀L := hs₀.2 d₀ (List.mem_of_getLast? hs₀.1.2.2)
          have hm1_unf' :=
            isVertexUnfrozen_of_recolor_neighbor (hplus vim1) hadj_m1 hm1_unf hd₀_ne hd₀_o
          obtain ⟨d₀', s₀', hs₀', hd₀'_ne, hd₀'_o, hl₀'⟩ :=
            recolor_step_from_unfrozen hd₀L vim1 hm1_unf'
          have hd₀'L := hs₀'.2 d₀' (List.mem_of_getLast? hs₀'.1.2.2)
          have hvine : vim1 ≠ vi := fun h ↦ by
            have := congrArg Fin.val h; dsimp [vim1, vi] at this; omega
          obtain ⟨d₁, s₁, hs₁, hd₁i, hd₁_o, hl₁⟩ :=
            recolor_step_to_target hd₀'L vi (c₂ vi) (hc₂ vi)
              (hvi_nbr d₀' hd₀'L fun z hz ↦ by
                rw [show z = vim1 from Fin.ext (by dsimp [vim1]; omega),
                  ← ha_m1, ← hd₀_o vim1 hvine]; exact hd₀'_ne)
          refine ⟨d₁, (s₀ ++ s₀'.tail) ++ s₁.tail, (hs₀.append hs₀').append hs₁, hd₁i,
            fun k hk ↦ ?_, ?_⟩
          · rw [hd₁_o k (fun h ↦ by subst h; dsimp [vi] at hk; omega),
              hd₀'_o k (fun h ↦ by subst h; dsimp [vim1] at hk; omega),
              hd₀_o k (fun h ↦ by subst h; dsimp [vi] at hk; omega)]
          · rw [append_length_sub_one (hs₀.append hs₀').1.ne_nil hs₁.1.ne_nil,
              append_length_sub_one hs₀.1.ne_nil hs₀'.1.ne_nil]; omega
  obtain ⟨d₁, seq₁, hseq₁, hd₁i, hd₁_agree, hlen₁⟩ := hd1
  have hd₁L := hseq₁.2 d₁ (List.mem_of_getLast? hseq₁.1.2.2)
  have hd2 : ∃ (d₂ : (pathGraph n).Coloring α) (seq₂ : List ((pathGraph n).Coloring α)),
      IsListRecoloringSeqFrom L d₁ d₂ seq₂ ∧ (∀ k : Fin n, k.val ≤ i → d₂ k = c₂ k) ∧
      (∀ k : Fin n, i + 1 ≤ k.val → d₂ k = d₁ k) ∧ seq₂.length - 1 ≤ 1 := by
    by_cases hi0 : i = 0
    · exact ⟨d₁, [d₁], IsListRecoloringSeqFrom.refl hd₁L,
        fun k hk ↦ by rw [show k = vi from Fin.ext (by dsimp [vi]; omega), hd₁i],
        fun _ _ ↦ rfl, by simp⟩
    · let vim1 : Fin n := ⟨i - 1, by omega⟩
      have hnbr_m1 : ∀ z : Fin n, (pathGraph n).Adj vim1 z → d₁ z ≠ c₂ vim1 :=
        fun z hzm1 heq ↦ by
          rw [pathGraph_adj] at hzm1
          rcases hzm1 with h | h
          · rw [show z = vi from Fin.ext (by dsimp [vim1, vi] at *; omega), hd₁i] at heq
            exact c₂.valid (by rw [pathGraph_adj]; left; dsimp [vim1, vi]; omega) heq.symm
          · have hz_lt : z.val + 2 ≤ i := by dsimp [vim1] at h; omega
            rw [(hd₁_agree z (Or.inl hz_lt)).trans (hagree z (Or.inl hz_lt)).symm] at heq
            exact c₂.valid (by rw [pathGraph_adj]; right; exact h) heq.symm
      obtain ⟨d₂, s₂, hs₂, hd₂m1, hd₂_o, hl₂⟩ :=
        recolor_step_to_target hd₁L vim1 (c₂ vim1) (hc₂ vim1) hnbr_m1
      refine ⟨d₂, s₂, hs₂, fun k hk ↦ ?_,
        fun k hk ↦ hd₂_o k fun h ↦ by subst h; dsimp [vim1] at hk; omega, hl₂⟩
      rcases (by omega : k.val + 2 ≤ i ∨ k.val = i - 1 ∨ k.val = i) with hk_lt | hkm1 | hki
      · rw [hd₂_o k fun h ↦ by subst h; dsimp [vim1] at hk_lt; omega,
          hd₁_agree k (Or.inl hk_lt), ← hagree k (Or.inl hk_lt)]
      · rw [show k = vim1 from Fin.ext hkm1, hd₂m1]
      · rw [show k = vi from Fin.ext hki, hd₂_o vi fun h ↦ by
          have := congrArg Fin.val h; dsimp [vi, vim1] at this; omega, hd₁i]
  obtain ⟨d₂, seq₂, hseq₂, hd₂_left, hd₂_right, hlen₂⟩ := hd2
  have hd₂L := hseq₂.2 d₂ (List.mem_of_getLast? hseq₂.1.2.2)
  have hd₂i : d₂ vi = c₂ vi := hd₂_left vi (by dsimp [vi]; omega)
  have hvi1_free : ∀ (d : (pathGraph n).Coloring α), d.RespectsList L →
      d vi = c₂ vi → (∀ z : Fin n, z.val = i + 2 → d z ≠ c₂ vi1) →
      ∀ z : Fin n, (pathGraph n).Adj vi1 z → d z ≠ c₂ vi1 := by
    intro d _ hdi hz2 z h1z heq
    rw [pathGraph_adj] at h1z
    rcases h1z with h | h
    · exact hz2 z (by dsimp [vi1] at h; exact h.symm) heq
    · rw [show z = vi from Fin.ext (by dsimp [vi1, vi] at *; omega), hdi] at heq
      exact hc20 (heq ▸ hc₂ vi1)
  have hd3 : ∃ seq₃ : List ((pathGraph n).Coloring α),
      IsListRecoloringSeqFrom L d₂ c₂ seq₃ ∧ seq₃.length - 1 ≤ 3 := by
    by_cases hi2 : i + 2 < n
    · let vi2 : Fin n := ⟨i + 2, hi2⟩
      have hL1 : 3 ≤ (L vi1).card := by
        have := hplus vi1
        rw [isPlusListAt_iff, pathGraph_degree_interior (by dsimp [vi1]; omega)
          (by dsimp [vi1]; omega)] at this
        exact this
      obtain ⟨w, hwL, hw_not⟩ := exists_mem_notMem_finset
        (S := L vi1) (T := {d₂ vi2, c₂ vi2}) (Finset.card_le_two.trans_lt hL1)
      have hwd2 : w ≠ d₂ vi2 := fun h ↦ hw_not (h ▸ Finset.mem_insert_self _ _)
      have hwc2 : w ≠ c₂ vi2 :=
        fun h ↦ hw_not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
      obtain ⟨e₁, s₁, hs₁, he₁_1, he₁_o, hl₁⟩ :=
        recolor_step_to_target hd₂L vi1 w hwL fun z h1z heq ↦ by
          rw [pathGraph_adj] at h1z
          rcases h1z with h | h
          · have hz : z = vi2 := Fin.ext (by dsimp [vi1, vi2] at *; omega)
            rw [hz] at heq
            exact hwd2 heq.symm
          · rw [show z = vi from Fin.ext (by dsimp [vi1, vi] at *; omega), hd₂i] at heq
            exact hc20 (heq ▸ hwL)
      have he₁L := hs₁.2 e₁ (List.mem_of_getLast? hs₁.1.2.2)
      obtain ⟨e₂, s₂, hs₂, he₂_2, he₂_o, hl₂⟩ :=
        recolor_step_to_target he₁L vi2 (c₂ vi2) (hc₂ vi2) fun z h2z heq ↦ by
          rw [pathGraph_adj] at h2z
          rcases h2z with h | h
          · have hz3 : i + 3 ≤ z.val := by dsimp [vi2] at h; omega
            have he₁z : e₁ z = c₂ z := by
              rw [he₁_o z (fun eq ↦ by subst eq; dsimp [vi1, vi2] at h; omega),
                hd₂_right z (by omega), hd₁_agree z (Or.inr (by omega)),
                ← hagree z (Or.inr hz3)]
            rw [he₁z] at heq; exact c₂.valid (by rw [pathGraph_adj]; left; exact h) heq.symm
          · rw [show z = vi1 from Fin.ext (by dsimp [vi2, vi1] at *; omega), he₁_1] at heq
            exact hwc2 heq
      have he₂L := hs₂.2 e₂ (List.mem_of_getLast? hs₂.1.2.2)
      have he₂_i : e₂ vi = c₂ vi := by
        rw [he₂_o vi (fun h ↦ by have := congrArg Fin.val h; dsimp [vi, vi2] at this; omega),
          he₁_o vi (fun h ↦ by have := congrArg Fin.val h; dsimp [vi, vi1] at this; omega),
          hd₂i]
      obtain ⟨e₃, s₃, hs₃, he₃_1, he₃_o, hl₃⟩ :=
        recolor_step_to_target he₂L vi1 (c₂ vi1) (hc₂ vi1)
          (hvi1_free e₂ he₂L he₂_i fun z hz ↦ by
            rw [show z = vi2 from Fin.ext hz, he₂_2]
            exact fun heq ↦ c₂.valid (by rw [pathGraph_adj]; right; dsimp [vi1, vi2]) heq)
      have he₃_eq : e₃ = c₂ := by
        ext k
        rcases (by omega : k.val ≤ i ∨ k.val = i + 1 ∨ k.val = i + 2 ∨ i + 3 ≤ k.val) with
          hkl | hk1 | hk2 | hkr
        · rw [he₃_o k (fun h ↦ by subst h; dsimp [vi1] at hkl; omega),
            he₂_o k (fun h ↦ by subst h; dsimp [vi2] at hkl; omega),
            he₁_o k (fun h ↦ by subst h; dsimp [vi1] at hkl; omega), hd₂_left k hkl]
        · rw [show k = vi1 from Fin.ext hk1, he₃_1]
        · rw [show k = vi2 from Fin.ext hk2, he₃_o vi2 (fun h ↦ by
            have := congrArg Fin.val h; dsimp [vi2, vi1] at this; omega), he₂_2]
        · rw [he₃_o k (fun h ↦ by subst h; dsimp [vi1] at hkr; omega),
            he₂_o k (fun h ↦ by subst h; dsimp [vi2] at hkr; omega),
            he₁_o k (fun h ↦ by subst h; dsimp [vi1] at hkr; omega),
            hd₂_right k (by omega), hd₁_agree k (Or.inr (by omega)), ← hagree k (Or.inr hkr)]
      rw [he₃_eq] at hs₃
      refine ⟨(s₁ ++ s₂.tail) ++ s₃.tail, (hs₁.append hs₂).append hs₃, ?_⟩
      rw [append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
        append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega
    · obtain ⟨e₃, s₃, hs₃, he₃_1, he₃_o, hl₃⟩ :=
        recolor_step_to_target hd₂L vi1 (c₂ vi1) (hc₂ vi1)
          (hvi1_free d₂ hd₂L hd₂i fun z hz ↦ by omega)
      have he₃_eq : e₃ = c₂ := by
        ext k
        rcases (by omega : k.val ≤ i ∨ k.val = i + 1) with hkl | hk1
        · rw [he₃_o k (fun h ↦ by subst h; dsimp [vi1] at hkl; omega), hd₂_left k hkl]
        · rw [show k = vi1 from Fin.ext hk1, he₃_1]
      rw [he₃_eq] at hs₃
      exact ⟨s₃, hs₃, hl₃.trans (by omega)⟩
  obtain ⟨seq₃, hseq₃, hlen₃⟩ := hd3
  refine ⟨(seq₁ ++ seq₂.tail) ++ seq₃.tail, (hseq₁.append hseq₂).append hseq₃, ?_⟩
  rw [append_length_sub_one (hseq₁.append hseq₂).1.ne_nil hseq₃.1.ne_nil,
    append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]; omega

private lemma path_quad_bound (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = n) :
    (3 * q ^ 2 + 5 * q) / 2 + (3 * p ^ 2 + 5 * p) / 2 ≤ (3 * n ^ 2 - n + 6) / 2 := by
  have hn2 : n ≤ 3 * n ^ 2 := by nlinarith
  have hsum : 3 * q ^ 2 + 5 * q + (3 * p ^ 2 + 5 * p) ≤ 3 * n ^ 2 - n + 6 := by
    zify [hn2]
    have h1 : (0 : ℤ) ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  omega

private lemma pathGraph_to_anchor {n i : ℕ} (hi1 : i + 1 < n)
    {L : Fin n → Finset α} (hplus : IsPlusList (pathGraph n) L 1)
    {a c : (pathGraph n).Coloring α} (ha : a.RespectsList L) (hc : c.RespectsList L)
    (hua : IsColoringUnfrozen (pathGraph n) L a)
    (hc0 : c ⟨i, by omega⟩ ∉ L ⟨i + 1, hi1⟩) (hc1 : c ⟨i + 1, hi1⟩ ∉ L ⟨i, by omega⟩) :
    ∃ seq : List ((pathGraph n).Coloring α),
      IsListRecoloringSeqFrom L a c seq ∧
      seq.length - 1 ≤ (n - 1) + (3 * n ^ 2 - n + 6) / 2 + 7 := by
  let φ := TauCeti.pathGraphRevIso n
  have hconn := connected_pathGraph.mpr (by omega : n ≠ 0)
  obtain ⟨a', seq₀, hseq₀, hunf', hlen₀⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua ⟨i, by omega⟩
  have ha'L := hseq₀.2 a' (List.mem_of_getLast? hseq₀.1.2.2)
  rw [Fintype.card_fin] at hlen₀
  obtain ⟨c₁, seq₁, hseq₁, hc₁_left, hc₁_right, hlen₁⟩ :=
    pathGraph_fix_suffix hi1 hplus hc ha'L hc0
  have hc₁L := hseq₁.2 c₁ (List.mem_of_getLast? hseq₁.1.2.2)
  let i' := n - 2 - i
  have hi'1 : i' + 1 < n := by dsimp [i']; omega
  let L' : Fin n → Finset α := fun k ↦ L (φ k)
  have hplus' : IsPlusList (pathGraph n) L' 1 := fun k ↦ by
    have h := hplus (φ k)
    rw [isPlusListAt_iff] at h ⊢
    rw [φ.degree_eq k] at h
    exact h
  have hφ_i' : φ ⟨i', by omega⟩ = ⟨i + 1, hi1⟩ :=
    Fin.ext (by simp only [φ, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; dsimp [i']; omega)
  have hφ_i'1 : φ ⟨i' + 1, hi'1⟩ = ⟨i, by omega⟩ :=
    Fin.ext (by simp only [φ, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; dsimp [i']; omega)
  have hc₁_rev0 : (revColoring c₁) ⟨i', by omega⟩ ∉ L' ⟨i' + 1, hi'1⟩ := by
    change c₁ (φ ⟨i', by omega⟩) ∉ L (φ ⟨i' + 1, hi'1⟩)
    rw [hφ_i', hφ_i'1, hc₁_left ⟨i + 1, hi1⟩ (by dsimp; omega)]
    exact hc1
  have hc₁'L : (revColoring c₁).RespectsList L' := fun k ↦ hc₁L (φ k)
  have ha''L : (revColoring a').RespectsList L' := fun k ↦ ha'L (φ k)
  obtain ⟨c₂', seq₂', hseq₂', hc₂'_left, hc₂'_right, hlen₂⟩ :=
    pathGraph_fix_suffix hi'1 hplus' hc₁'L ha''L hc₁_rev0
  let c₂ := revColoring c₂'
  have hseq₂ : IsListRecoloringSeqFrom L c₁ c₂ (seq₂'.map revColoring) := by
    have h := hseq₂'
    rw [← revColoring_revColoring c₂'] at h
    exact revColoring_seq h
  have hc₂L := hseq₂.2 c₂ (List.mem_of_getLast? hseq₂.1.2.2)
  have hc₂_right : ∀ k : Fin n, i ≤ k.val → c₂ k = c₁ k := fun k hk ↦ by
    have h1 := hc₂'_left (φ k) (by
      simp only [φ, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; dsimp [i']; omega)
    rw [revColoring_apply c₂' k, h1, revColoring_apply c₁ (φ k)]
    simp only [φ, TauCeti.pathGraphRevIso_apply, Fin.rev_rev]
  have hc₂_left : ∀ k : Fin n, k.val + 2 ≤ i → c₂ k = a' k := fun k hk ↦ by
    have h1 := hc₂'_right (φ k) (by
      simp only [φ, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; dsimp [i']; omega)
    rw [revColoring_apply c₂' k, h1, revColoring_apply a' (φ k)]
    simp only [φ, TauCeti.pathGraphRevIso_apply, Fin.rev_rev]
  have hc₂0 : c₂ ⟨i, by omega⟩ ∉ L ⟨i + 1, hi1⟩ := by
    rw [hc₂_right ⟨i, by omega⟩ (by dsimp; omega), hc₁_left ⟨i, by omega⟩ (by dsimp; omega)]
    exact hc0
  have hagree : ∀ k : Fin n, k.val + 2 ≤ i ∨ i + 3 ≤ k.val → c₂ k = a' k := fun k hk ↦
    hk.elim (hc₂_left k) fun hkr ↦ (hc₂_right k (by omega)).trans (hc₁_right k hkr)
  obtain ⟨seq₃, hseq₃, hlen₃⟩ := pathGraph_finish_four hi1 hplus ha'L hc₂L hunf' hc₂0 hagree
  let seq₂ := seq₂'.map revColoring
  let seq₁₂ := seq₁ ++ seq₂.tail
  have hseq₁₂ := hseq₁.append hseq₂
  refine ⟨(seq₀ ++ seq₃.tail) ++ seq₁₂.reverse.tail,
    (hseq₀.append hseq₃).append hseq₁₂.reverse, ?_⟩
  rw [append_length_sub_one (hseq₀.append hseq₃).1.ne_nil hseq₁₂.reverse.1.ne_nil,
    append_length_sub_one hseq₀.1.ne_nil hseq₃.1.ne_nil, List.length_reverse,
    append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil, List.length_map]
  have heq_sub : n - (i' + 1) = i + 1 := by dsimp [i']; omega
  rw [heq_sub] at hlen₂
  have hdiv := path_quad_bound (i + 1) (n - (i + 1)) n (by omega) (by omega) (by omega)
  omega

/-- Lemma `path-lem`: for `n ≥ 3`, if `L` is a `+1`-list assignment for `pathGraph n` with
`|(⋃ v, L v)| ≥ 4`, any two unfrozen `L`-colourings are connected by an `L`-recolouring sequence
of length at most `3 * n ^ 2 + 10 * n`. -/
theorem pathGraph_exists_seq [DecidableEq α] {n : ℕ} (hn : 3 ≤ n) {L : Fin n → Finset α}
    (hplus : IsPlusList (pathGraph n) L 1)
    (hcard : 4 ≤ (Finset.univ.biUnion L).card)
    {a b : (pathGraph n).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (pathGraph n) L a) (hub : IsColoringUnfrozen (pathGraph n) L b) :
    ∃ seq : List ((pathGraph n).Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 3 * n ^ 2 + 10 * n := by
  classical
  by_cases h2 : ∃ v : Fin n, IsPlusListAt (pathGraph n) L 2 v
  · obtain ⟨seq, hseq, hlen⟩ :=
      keyLemma_exists_seq (connected_pathGraph.mpr (by omega)) hplus h2 ha hb
    rw [Fintype.card_fin] at hlen
    exact ⟨seq, hseq, hlen.trans ((Nat.div_le_self _ 2).trans (by omega))⟩
  · push Not at h2
    obtain ⟨i, hi1, hsub0, hsub1⟩ := exists_non_subset_pair hn hplus h2 hcard
    let vi : Fin n := ⟨i, by omega⟩
    let vi1 : Fin n := ⟨i + 1, hi1⟩
    obtain ⟨col₀, hcol₀L, hcol₀_not⟩ := Finset.not_subset.mp hsub0
    obtain ⟨col₁, hcol₁L, hcol₁_not⟩ := Finset.not_subset.mp hsub1
    have hne01 : col₀ ≠ col₁ := fun h ↦ hcol₁_not (h ▸ hcol₀L)
    have hvi_ne : vi1 ≠ vi := fun h ↦ by
      have := congrArg Fin.val h; dsimp [vi, vi1] at this; omega
    let S : Finset (Fin n) := {vi, vi1}
    let c₀ : ((pathGraph n).induce (S : Set (Fin n))).Coloring α :=
      Coloring.mk (fun u ↦ if u.1 = vi then col₀ else col₁) fun {u v} huv ↦ by
        change (pathGraph n).Adj u.1 v.1 at huv
        rcases Finset.mem_insert.mp u.2 with hu0 | hu1 <;>
          rcases Finset.mem_insert.mp v.2 with hv0 | hv1
        · rw [hu0, hv0] at huv; exact ((pathGraph n).irrefl huv).elim
        · have hv1' : v.1 = vi1 := Finset.mem_singleton.mp hv1
          simp only [hu0, hv1', hvi_ne, ↓reduceIte]
          exact hne01
        · have hu1' : u.1 = vi1 := Finset.mem_singleton.mp hu1
          simp only [hu1', hv0, hvi_ne, ↓reduceIte]
          exact hne01.symm
        · rw [Finset.mem_singleton.mp hu1, Finset.mem_singleton.mp hv1] at huv
          exact ((pathGraph n).irrefl huv).elim
    have hc₀L : c₀.RespectsList (fun u ↦ L u.1) := fun u ↦ by
      rcases Finset.mem_insert.mp u.2 with hu0 | hu1
      · change (if u.1 = vi then col₀ else col₁) ∈ L u.1
        simp only [hu0, ↓reduceIte]
        exact hcol₀L
      · have hu1' : u.1 = vi1 := Finset.mem_singleton.mp hu1
        change (if u.1 = vi then col₀ else col₁) ∈ L u.1
        simp only [hu1', hvi_ne, ↓reduceIte]
        exact hcol₁L
    obtain ⟨c, hcL, hcext⟩ := exists_respectsList_extending S c₀ hc₀L fun v _ ↦ hplus v
    have hc_vi : c vi = col₀ := by
      have h := hcext ⟨vi, Finset.mem_insert_self vi _⟩
      change c vi = (if vi = vi then col₀ else col₁) at h
      simpa using h
    have hc_vi1 : c vi1 = col₁ := by
      have h := hcext ⟨vi1, Finset.mem_insert_of_mem (Finset.mem_singleton_self vi1)⟩
      change c vi1 = (if vi1 = vi then col₀ else col₁) at h
      simpa [hvi_ne] using h
    have hc0 : c vi ∉ L vi1 := hc_vi ▸ hcol₀_not
    have hc1 : c vi1 ∉ L vi := hc_vi1 ▸ hcol₁_not
    obtain ⟨seq₁, hseq₁, hlen₁⟩ := pathGraph_to_anchor hi1 hplus ha hcL hua hc0 hc1
    obtain ⟨seq₂, hseq₂, hlen₂⟩ := pathGraph_to_anchor hi1 hplus hb hcL hub hc0 hc1
    refine ⟨seq₁ ++ seq₂.reverse.tail, hseq₁.append hseq₂.reverse, ?_⟩
    rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.reverse.1.ne_nil, List.length_reverse]
    have h2div : (3 * n ^ 2 - n + 6) / 2 + (3 * n ^ 2 - n + 6) / 2 ≤
        3 * n ^ 2 - n + 6 := by omega
    have hn_le : n ≤ 3 * n ^ 2 := by nlinarith
    omega

/-- Equivalence form of Lemma `path-lem`: under the hypotheses of `pathGraph_exists_seq`,
`ListRecoloringEquiv (pathGraph n) L a b` holds. -/
theorem pathGraph_equiv [DecidableEq α] {n : ℕ} (hn : 3 ≤ n) {L : Fin n → Finset α}
    (hplus : IsPlusList (pathGraph n) L 1)
    (hcard : 4 ≤ (Finset.univ.biUnion L).card)
    {a b : (pathGraph n).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (pathGraph n) L a) (hub : IsColoringUnfrozen (pathGraph n) L b) :
    ListRecoloringEquiv (pathGraph n) L a b :=
  let ⟨_, hseq, _⟩ := pathGraph_exists_seq hn hplus hcard ha hb hua hub
  hseq.equiv

end PathLemma

end Papers.arxiv_2505_08020
