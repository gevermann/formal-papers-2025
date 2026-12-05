module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Ida Kantor,
   "Minimum blocking sets for families of partitions", arXiv:2505.15362,
   https://arxiv.org/abs/2505.15362. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15362.RedSubgraph

import Mathlib.Tactic.Ring

/-!
# Minimum Blocking Sets for Families of Partitions: Cases `n ≡ 0` and `n ≡ 1 (mod 3)`

This module establishes that the `n`-vertex `3`-uniform hypergraph `(constrGround n,
constrTriples n)` is a `3`-blocking set whenever `n % 3 = 0` or `n % 3 = 1`, matching the ceiling
lower bound `φ_3(n) = ⌈n(n - 2) / 3⌉` in both residue classes, from Guillermo Gamboa Quintero and
Ida Kantor, *Minimum blocking sets for families of partitions* (`arXiv:2505.15362`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_15362.linkGraph_constrTriples_connected_of_mod_eq_zero_aux`: connectedness of
  the link graph `G_E(X)` for `n % 3 = 0` in the two exceptional configurations where the red link
  subgraph alone is disconnected (either a unique `A_i ⊆ X` with `A_{i+1} ∩ X = ∅`, or no
  `A_c ⊆ X` and a unique `A_i` meeting `X`).
* `Papers.arxiv_2505_15362.isBlockingSet_constrTriples_of_mod_eq_zero`,
  `Papers.arxiv_2505_15362.minBlockingSize_three_eq_ceil_of_mod_eq_zero`, and
  `Papers.arxiv_2505_15362.minBlockingSize_three_of_mod_eq_zero`: `constrTriples n` is a
  `3`-blocking set on `constrGround n` for all `n ≡ 0 (mod 3)` (including `n = 0`), yielding
  `φ_3(n) = ⌈n(n - 2) / 3⌉`.
* `Papers.arxiv_2505_15362.exists_adj_inftyVert`,
  `Papers.arxiv_2505_15362.exists_adj_inftyVert_of_ssubset_coreGround`, and
  `Papers.arxiv_2505_15362.inftycon_counterexample_empty_set`: existence of a blue edge in
  `G_E(X)` joining `∞` to `(A_0 ∪ A_1 ∪ A_2) \ X` whenever `n % 3 = 1`, `∞ ∉ X`, and `X` meets
  `A_0 ∪ A_1 ∪ A_2` without containing it, together with the `n = 4`, `X = ∅` witness showing that
  `X.Nonempty` is necessary.
* `Papers.arxiv_2505_15362.linkGraph_constrTriples_connected_of_mod_eq_one_aux`: connectedness of
  `G_E(X)` for `n % 3 = 1` in the two exceptional core configurations, proved uniformly across all
  `i : Fin 3` via `blueShiftEquiv`.
* `Papers.arxiv_2505_15362.isBlockingSet_constrTriples_of_mod_eq_one`,
  `Papers.arxiv_2505_15362.minBlockingSize_three_eq_ceil_of_mod_eq_one`, and
  `Papers.arxiv_2505_15362.minBlockingSize_three_of_mod_eq_one`: `constrTriples n` is a
  `3`-blocking set on `constrGround n` for all `n ≡ 1 (mod 3)` (including `n = 1`, and directly
  covering `X = {∞}` via the spanning blue `3k`-cycle), yielding `φ_3(n) = ⌈n(n - 2) / 3⌉`.

## Source correspondence

* Section 8 (`Spanning_Turan_250721.tex`, lines 475–501):
  `isBlockingSet_constrTriples_of_mod_eq_zero` (`\label{thm:main3k}`, lines 478–483) and
  `linkGraph_constrTriples_connected_of_mod_eq_zero_aux` (`\label{lemma:connected2}`, lines
  485–500).
* Section 9 (`Spanning_Turan_250721.tex`, lines 510–561): `exists_adj_inftyVert` and
  `exists_adj_inftyVert_of_ssubset_coreGround` (`\label{lemma:inftycon}`, lines 515–522),
  `linkGraph_constrTriples_connected_of_mod_eq_one_aux` (`\label{lemma:2,3k+1}`, lines 528–548), and
  `isBlockingSet_constrTriples_of_mod_eq_one` (`\label{theorem:main3k+1}`, lines 550–560, with the
  singleton case `X = {∞}` where `(A_0 ∪ A_1 ∪ A_2) ∩ X = ∅` discharged via the `3k`-cycle of blue
  triples).

## Formalization Notes

* In `\label{lemma:inftycon}` (`Spanning_Turan_250721.tex`, lines 515–518, `arXiv:2505.15362`), the
  statement quantifies over all `X ⊊ A_0 ∪ A_1 ∪ A_2` without requiring `X ≠ ∅`, whereas the proof
  at line 521 uses that some element of the circular sequence belongs to `X`. For `n = 4` and
  `X = ∅`, `∅ ⊂ coreGround 4` holds while `G_E(∅)` is edgeless, so `∞` has no neighbor in
  `coreGround 4 \ ∅` (`inftycon_counterexample_empty_set`). Adding `X.Nonempty` yields the sharp
  statement `exists_adj_inftyVert_of_ssubset_coreGround` (and `exists_adj_inftyVert` for general
  `X ⊆ V` with `∞ ∉ X`).
-/

public section

namespace Papers.arxiv_2505_15362

/-! ### Shared reachability helpers for core parts and bipartite subgraphs -/

section SharedHelpers

private lemma three_le_of_partSet_nonempty {n : ℕ} {c : Fin 3} (h : (partSet n c).Nonempty) :
    3 ≤ n := by
  have hpos : 0 < (partSet n c).card := h.card_pos
  rw [card_partSet] at hpos
  omega

private lemma mem_partSet_cyclic_cases {n : ℕ} {v : ConstrVert n} (hv : v ∈ coreGround n)
    (i : Fin 3) : v ∈ partSet n i ∨ v ∈ partSet n (i + 1) ∨ v ∈ partSet n (i + 2) := by
  obtain ⟨c, idx, rfl⟩ := mem_coreGround.1 hv
  have hc : Sum.inl (c, idx) ∈ partSet n c := mem_partSet.2 ⟨idx, rfl⟩
  rcases (by fin_cases i <;> fin_cases c <;> decide : c = i ∨ c = i + 1 ∨ c = i + 2) with
    rfl | rfl | rfl
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

private lemma exists_partEmb_of_mem_partSet {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {u : ConstrVert n} (hu : u ∈ partSet n c) :
    ∃ t : ZMod (n / 3), partEmb n c t = u := by
  rw [← map_univ_partEmb] at hu
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hu
  exact ⟨t, rfl⟩

private lemma notMem_of_mem_partSet_of_inter_eq_empty {n : ℕ} {c : Fin 3}
    {X : Finset (ConstrVert n)} (hemp : partSet n c ∩ X = ∅) {u : ConstrVert n}
    (hu : u ∈ partSet n c) : u ∉ X := fun huX ↦ by
  have hmem : u ∈ partSet n c ∩ X := Finset.mem_inter.2 ⟨hu, huX⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty u hmem

private lemma partEmb_notMem_of_inter_eq_empty {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {X : Finset (ConstrVert n)} (hemp : partSet n c ∩ X = ∅) (t : ZMod (n / 3)) :
    partEmb n c t ∉ X :=
  notMem_of_mem_partSet_of_inter_eq_empty hemp (partEmb_mem_partSet_iff.2 rfl)

private lemma mem_constrGround_sdiff {n : ℕ} {X : Finset (ConstrVert n)} {u : ConstrVert n}
    (hu : u ∉ X) : u ∈ constrGround n \ X :=
  Finset.mem_sdiff.2 ⟨mem_constrGround n u, hu⟩

private lemma insert_swap_triple {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {y, x, z} := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma insert_rot_triple {α : Type*} [DecidableEq α] (x y z : α) :
    ({z, x, y} : Finset α) = {x, y, z} := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma connected_of_forall_reachable {V : Type*} {G : SimpleGraph V} (v₀ : V)
    (hall : ∀ w : V, G.Reachable w v₀) : G.Connected :=
  (SimpleGraph.connected_iff G).2 ⟨fun w₁ w₂ ↦ (hall w₁).trans (hall w₂).symm, ⟨v₀⟩⟩

private lemma constr_reachable_of_bip_reachable {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {X : Finset (ConstrVert n)} {u v : ConstrVert n}
    (hu_bip : u ∈ (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X)
    (hv_bip : v ∈ (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X)
    (hu_mem : u ∈ constrGround n \ X) (hv_mem : v ∈ constrGround n \ X)
    (hr : (linkGraph (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1)))
        (bipHypergraph (partEmb n c) (partEmb n (c + 1))) X).Reachable
      ⟨u, hu_bip⟩ ⟨v, hv_bip⟩) :
    (linkGraph (constrGround n) (constrTriples n) X).Reachable ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ :=
  linkGraph_reachable_of_subset (fun w _ ↦ mem_constrGround n w)
    ((bipHypergraph_partEmb_subset_redTriples n c).trans (redTriples_subset_constrTriples n))
    hu_bip hv_bip hu_mem hv_mem hr

private lemma constr_reachable_partSet_of_disjoint {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {X : Finset (ConstrVert n)} (hAX : partSet n c ∩ X = ∅)
    (hBX : (partSet n (c + 1) ∩ X).Nonempty)
    {u v : ConstrVert n} (hu : u ∈ partSet n c) (hv : v ∈ partSet n c)
    (hu_mem : u ∈ constrGround n \ X) (hv_mem : v ∈ constrGround n \ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Reachable ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ := by
  have hAX' : Finset.univ.map (partEmb n c) ∩ X = ∅ := by rwa [map_univ_partEmb]
  have hBX' : (Finset.univ.map (partEmb n (c + 1)) ∩ X).Nonempty := by rwa [map_univ_partEmb]
  have hconn := bipHypergraph_induce_left_connected_of_disjoint (a := partEmb n c) hBX' hAX'
  have hu' : u ∈ Finset.univ.map (partEmb n c) := by rwa [map_univ_partEmb]
  have hv' : v ∈ Finset.univ.map (partEmb n c) := by rwa [map_univ_partEmb]
  have hu_bip : u ∈
      (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X :=
    Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hu', (Finset.mem_sdiff.1 hu_mem).2⟩
  have hv_bip : v ∈
      (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X :=
    Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hv', (Finset.mem_sdiff.1 hv_mem).2⟩
  exact constr_reachable_of_bip_reachable hu_bip hv_bip hu_mem hv_mem
    (bipHypergraph_reachable_of_induce_left_preconnected hconn.preconnected hu' hv')

private lemma constr_reachable_union_of_disjoint_right {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {X : Finset (ConstrVert n)} (hAX : (partSet n c ∩ X).Nonempty)
    (hAnX : (partSet n c \ X).Nonempty) (hBX : partSet n (c + 1) ∩ X = ∅)
    {u v : ConstrVert n} (hu : u ∈ partSet n c ∪ partSet n (c + 1))
    (hv : v ∈ partSet n c ∪ partSet n (c + 1))
    (hu_mem : u ∈ constrGround n \ X) (hv_mem : v ∈ constrGround n \ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Reachable ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ := by
  have hAB : Disjoint (Finset.univ.map (partEmb n c))
      (Finset.univ.map (partEmb n (c + 1))) := by
    rw [map_univ_partEmb, map_univ_partEmb]
    exact disjoint_partSet (by fin_cases c <;> decide)
  have hAX' : (Finset.univ.map (partEmb n c) ∩ X).Nonempty := by rwa [map_univ_partEmb]
  have hAnX' : (Finset.univ.map (partEmb n c) \ X).Nonempty := by rwa [map_univ_partEmb]
  have hBX' : Finset.univ.map (partEmb n (c + 1)) ∩ X = ∅ := by rwa [map_univ_partEmb]
  have hconn := bipHypergraph_connected_of_disjoint_right hAB hAX' hAnX' hBX'
  have hu_bip : u ∈
      (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X := by
    rw [map_univ_partEmb, map_univ_partEmb]
    exact Finset.mem_sdiff.2 ⟨hu, (Finset.mem_sdiff.1 hu_mem).2⟩
  have hv_bip : v ∈
      (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X := by
    rw [map_univ_partEmb, map_univ_partEmb]
    exact Finset.mem_sdiff.2 ⟨hv, (Finset.mem_sdiff.1 hv_mem).2⟩
  exact constr_reachable_of_bip_reachable hu_bip hv_bip hu_mem hv_mem
    (hconn.preconnected ⟨u, hu_bip⟩ ⟨v, hv_bip⟩)

end SharedHelpers

/-! ### Case `n ≡ 0 (mod 3)` -/

section ModZero

private lemma perm_blue_triple_eq {n : ℕ} [NeZero (n / 3)] {c₁ c₂ c₃ : Fin 3}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (t : ZMod (n / 3)) :
    ({partEmb n c₁ t, partEmb n c₂ t, partEmb n c₃ t} : Finset (ConstrVert n)) =
      {partEmb n 0 t, partEmb n 1 t, partEmb n 2 t} := by
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> simp at h12 h13 h23 <;>
    (ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

private lemma blue_adj_of_mod_eq_zero {n : ℕ} [NeZero (n / 3)] (h0 : n % 3 = 0)
    {X : Finset (ConstrVert n)} {c₁ c₂ c₃ : Fin 3}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (t : ZMod (n / 3))
    (hc₁ : partEmb n c₁ t ∈ X)
    (hc₂_mem : partEmb n c₂ t ∈ constrGround n \ X)
    (hc₃_mem : partEmb n c₃ t ∈ constrGround n \ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      ⟨partEmb n c₂ t, hc₂_mem⟩ ⟨partEmb n c₃ t, hc₃_mem⟩ := by
  rw [linkGraph_adj]
  refine ⟨fun h ↦ h23 (partEmb_eq_partEmb_iff.1 h).1, partEmb n c₁ t, hc₁, ?_⟩
  rw [perm_blue_triple_eq h12 h13 h23 t]
  exact blueTriples_subset_constrTriples n (blue_triple_mem_of_mod_eq_zero h0 t)

private lemma connected_of_mod_eq_zero_unique_subset {n : ℕ} (h0 : n % 3 = 0)
    {X : Finset (ConstrVert n)} {i : Fin 3}
    (hiff : ∀ c : Fin 3, partSet n c ⊆ X ↔ c = i)
    (hi1_empty : partSet n (i + 1) ∩ X = ∅) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  have hi_sub : partSet n i ⊆ X := (hiff i).2 rfl
  have hi2_nsub : ¬ partSet n (i + 2) ⊆ X := (hiff (i + 2)).not.2 (by fin_cases i <;> decide)
  obtain ⟨u₀, hu₀⟩ := Finset.sdiff_nonempty.2 hi2_nsub
  have h3 : 3 ≤ n := three_le_of_partSet_nonempty ⟨u₀, (Finset.mem_sdiff.1 hu₀).1⟩
  have : NeZero (n / 3) := ⟨by omega⟩
  have hcore_eq : coreGround n = constrGround n := coreGround_eq_constrGround_of_mod_eq_zero h0
  have hsucc12 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have hsucc20 : i + 2 + 1 = i := by fin_cases i <;> decide
  have hne01 : i ≠ i + 1 := by fin_cases i <;> decide
  have hne02 : i ≠ i + 2 := by fin_cases i <;> decide
  have hne12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  by_cases hi2_ne : (partSet n (i + 2) ∩ X).Nonempty
  · have hi11_ne : (partSet n (i + 1 + 1) ∩ X).Nonempty := by rwa [hsucc12]
    have hv₀_mem : partEmb n (i + 1) 0 ∈ constrGround n \ X :=
      mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi1_empty 0)
    refine connected_of_forall_reachable ⟨partEmb n (i + 1) 0, hv₀_mem⟩ fun ⟨w, hw⟩ ↦ ?_
    obtain ⟨hw_ground, hw_notX⟩ := Finset.mem_sdiff.1 hw
    rcases mem_partSet_cyclic_cases (hcore_eq.symm ▸ hw_ground) i with hwi | hwi1 | hwi2
    · exact absurd (hi_sub hwi) hw_notX
    · exact constr_reachable_partSet_of_disjoint hi1_empty hi11_ne hwi1
        (partEmb_mem_partSet_iff.2 rfl) hw hv₀_mem
    · obtain ⟨t, rfl⟩ := exists_partEmb_of_mem_partSet hwi2
      have ht_i : partEmb n i t ∈ X := hi_sub (partEmb_mem_partSet_iff.2 rfl)
      have ht_i1 : partEmb n (i + 1) t ∈ constrGround n \ X :=
        mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi1_empty t)
      have hadj := blue_adj_of_mod_eq_zero h0 hne02 hne01 hne12.symm t ht_i hw ht_i1
      exact hadj.reachable.trans (constr_reachable_partSet_of_disjoint hi1_empty hi11_ne
        (partEmb_mem_partSet_iff.2 rfl) (partEmb_mem_partSet_iff.2 rfl) ht_i1 hv₀_mem)
  · have hi2_empty : partSet n (i + 2) ∩ X = ∅ := Finset.not_nonempty_iff_eq_empty.1 hi2_ne
    have hi_ne : (partSet n (i + 2 + 1) ∩ X).Nonempty := by
      rw [hsucc20]
      exact ⟨partEmb n i 0, Finset.mem_inter.2
        ⟨partEmb_mem_partSet_iff.2 rfl, hi_sub (partEmb_mem_partSet_iff.2 rfl)⟩⟩
    have hv₀_mem : partEmb n (i + 2) 0 ∈ constrGround n \ X :=
      mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi2_empty 0)
    refine connected_of_forall_reachable ⟨partEmb n (i + 2) 0, hv₀_mem⟩ fun ⟨w, hw⟩ ↦ ?_
    obtain ⟨hw_ground, hw_notX⟩ := Finset.mem_sdiff.1 hw
    rcases mem_partSet_cyclic_cases (hcore_eq.symm ▸ hw_ground) i with hwi | hwi1 | hwi2
    · exact absurd (hi_sub hwi) hw_notX
    · obtain ⟨t, rfl⟩ := exists_partEmb_of_mem_partSet hwi1
      have ht_i : partEmb n i t ∈ X := hi_sub (partEmb_mem_partSet_iff.2 rfl)
      have ht_i2 : partEmb n (i + 2) t ∈ constrGround n \ X :=
        mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi2_empty t)
      have hadj := blue_adj_of_mod_eq_zero h0 hne01 hne02 hne12 t ht_i hw ht_i2
      exact hadj.reachable.trans (constr_reachable_partSet_of_disjoint hi2_empty hi_ne
        (partEmb_mem_partSet_iff.2 rfl) (partEmb_mem_partSet_iff.2 rfl) ht_i2 hv₀_mem)
    · exact constr_reachable_partSet_of_disjoint hi2_empty hi_ne hwi2
        (partEmb_mem_partSet_iff.2 rfl) hw hv₀_mem

private lemma connected_of_mod_eq_zero_unique_inter {n : ℕ} (h0 : n % 3 = 0)
    {X : Finset (ConstrVert n)} (hnone : ∀ c : Fin 3, ¬ partSet n c ⊆ X) {i : Fin 3}
    (hi_ne : (partSet n i ∩ X).Nonempty)
    (huniq : ∀ c : Fin 3, (partSet n c ∩ X).Nonempty → c = i) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  obtain ⟨x₀, hx₀⟩ := id hi_ne
  obtain ⟨hx₀_part, hx₀_X⟩ := Finset.mem_inter.1 hx₀
  have h3 : 3 ≤ n := three_le_of_partSet_nonempty ⟨x₀, hx₀_part⟩
  have : NeZero (n / 3) := ⟨by omega⟩
  obtain ⟨t₀, rfl⟩ := exists_partEmb_of_mem_partSet hx₀_part
  have hcore_eq : coreGround n = constrGround n := coreGround_eq_constrGround_of_mod_eq_zero h0
  have hi_nX : (partSet n i \ X).Nonempty := Finset.sdiff_nonempty.2 (hnone i)
  have hi1_empty : partSet n (i + 1) ∩ X = ∅ := Finset.not_nonempty_iff_eq_empty.1
    fun hne ↦ absurd (huniq (i + 1) hne) (by fin_cases i <;> decide)
  have hi2_empty : partSet n (i + 2) ∩ X = ∅ := Finset.not_nonempty_iff_eq_empty.1
    fun hne ↦ absurd (huniq (i + 2) hne) (by fin_cases i <;> decide)
  have hsucc20 : i + 2 + 1 = i := by fin_cases i <;> decide
  have hi21_ne : (partSet n (i + 2 + 1) ∩ X).Nonempty := by rwa [hsucc20]
  have hu₁_mem : partEmb n (i + 1) t₀ ∈ constrGround n \ X :=
    mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi1_empty t₀)
  have hu₂_mem : partEmb n (i + 2) t₀ ∈ constrGround n \ X :=
    mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi2_empty t₀)
  have hadj_bridge := blue_adj_of_mod_eq_zero h0
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    t₀ hx₀_X hu₁_mem hu₂_mem
  refine connected_of_forall_reachable ⟨partEmb n (i + 1) t₀, hu₁_mem⟩ fun ⟨w, hw⟩ ↦ ?_
  obtain ⟨hw_ground, -⟩ := Finset.mem_sdiff.1 hw
  rcases mem_partSet_cyclic_cases (hcore_eq.symm ▸ hw_ground) i with hwi | hwi1 | hwi2
  · exact constr_reachable_union_of_disjoint_right hi_ne hi_nX hi1_empty
      (Finset.mem_union_left _ hwi) (Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl))
      hw hu₁_mem
  · exact constr_reachable_union_of_disjoint_right hi_ne hi_nX hi1_empty
      (Finset.mem_union_right _ hwi1) (Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl))
      hw hu₁_mem
  · exact (constr_reachable_partSet_of_disjoint hi2_empty hi21_ne hwi2
      (partEmb_mem_partSet_iff.2 rfl) hw hu₂_mem).trans hadj_bridge.symm.reachable

/-- When `n % 3 = 0` and either (1) a unique part `A_i` among `A_0, A_1, A_2` is contained in `X`
with `A_{i+1} ∩ X = ∅`, or (2) none of `A_0, A_1, A_2` is contained in `X` and a unique part `A_i`
intersects `X`, the link graph `linkGraph (constrGround n) (constrTriples n) X` is connected. -/
theorem linkGraph_constrTriples_connected_of_mod_eq_zero_aux {n : ℕ} (h0 : n % 3 = 0)
    {X : Finset (ConstrVert n)}
    (h : (∃ i : Fin 3, (∀ c : Fin 3, partSet n c ⊆ X ↔ c = i) ∧ partSet n (i + 1) ∩ X = ∅) ∨
      ((∀ c : Fin 3, ¬ partSet n c ⊆ X) ∧
        ∃ i : Fin 3, (partSet n i ∩ X).Nonempty ∧
          ∀ c : Fin 3, (partSet n c ∩ X).Nonempty → c = i)) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  rcases h with ⟨i, hiff, hi1⟩ | ⟨hnone, i, hi_ne, huniq⟩
  · exact connected_of_mod_eq_zero_unique_subset h0 hiff hi1
  · exact connected_of_mod_eq_zero_unique_inter h0 hnone hi_ne huniq

/-- For every `n : ℕ` with `n % 3 = 0` (including `n = 0`), `constrTriples n` is a `3`-blocking set
on `constrGround n`. -/
theorem isBlockingSet_constrTriples_of_mod_eq_zero {n : ℕ} (h0 : n % 3 = 0) :
    IsBlockingSet 3 (constrGround n) (constrTriples n) := by
  rw [isBlockingSet_three_iff_linkGraph_connected (constrTriples_subset_powersetCard n)]
  intro X hX_sub hX_ne hX_ssub
  have hcore_eq : coreGround n = constrGround n := coreGround_eq_constrGround_of_mod_eq_zero h0
  have hne : (coreGround n ∩ X).Nonempty := by
    rwa [hcore_eq, Finset.inter_eq_right.2 hX_sub]
  have hnot_sub : ¬ coreGround n ⊆ X := by
    rw [hcore_eq]
    exact hX_ssub.not_ge
  rcases coreGround_subset_dichotomy hne hnot_sub with hred | hcase1 | hcase2
  · exact linkGraph_constrTriples_connected_of_redGraph_connected (by rw [hcore_eq]) hred
  · exact linkGraph_constrTriples_connected_of_mod_eq_zero_aux h0 (Or.inl hcase1)
  · exact linkGraph_constrTriples_connected_of_mod_eq_zero_aux h0 (Or.inr hcase2)

/-- Exact ceiling value `(φ_3(n) : ℤ) = ⌈n(n - 2) / 3⌉` for all `n ≡ 0 (mod 3)`. -/
theorem minBlockingSize_three_eq_ceil_of_mod_eq_zero {n : ℕ} (h0 : n % 3 = 0) :
    (minBlockingSize 3 n : ℤ) = ⌈((n : ℚ) * ((n : ℚ) - 2)) / 3⌉ := by
  apply le_antisymm
  · have hle := minBlockingSize_le_card (isBlockingSet_constrTriples_of_mod_eq_zero h0)
    rw [card_constrGround] at hle
    exact (Int.ofNat_le.2 hle).trans_eq (card_constrTriples_eq_ceil n)
  · exact ceil_le_minBlockingSize_three n

/-- Exact natural-number value `φ_3(n) = (n * (n - 2) + 2) / 3` for all `n ≡ 0 (mod 3)`. -/
theorem minBlockingSize_three_of_mod_eq_zero {n : ℕ} (h0 : n % 3 = 0) :
    minBlockingSize 3 n = (n * (n - 2) + 2) / 3 := by
  have heq : (minBlockingSize 3 n : ℤ) = ((constrTriples n).card : ℤ) :=
    (minBlockingSize_three_eq_ceil_of_mod_eq_zero h0).trans (card_constrTriples_eq_ceil n).symm
  exact (Int.ofNat_inj.1 heq).trans (card_constrTriples n)

end ModZero

/-! ### Case `n ≡ 1 (mod 3)`: `3k`-cycle, adjacency to `∞`, and empty-set counterexample -/

section ModOneCycle

/-- Circular enumeration `(u_0, v_0, w_0, u_1, v_1, w_1, ..., u_{k-1}, v_{k-1}, w_{k-1})` of
`coreGround n` indexed periodically by `m : ℕ` when `n / 3 ≠ 0`. -/
private def coreCycleNat (n : ℕ) [NeZero (n / 3)] (m : ℕ) : ConstrVert n :=
  partEmb n ⟨m % 3, by omega⟩ ((m / 3 : ℕ) : ZMod (n / 3))

private lemma coreCycleNat_mem_coreGround (n : ℕ) [NeZero (n / 3)] (m : ℕ) :
    coreCycleNat n m ∈ coreGround n :=
  partEmb_mem_coreGround n _ _

private lemma coreCycleNat_add_period (n : ℕ) [NeZero (n / 3)] (m : ℕ) :
    coreCycleNat n (m + 3 * (n / 3)) = coreCycleNat n m := by
  have hmod : (m + 3 * (n / 3)) % 3 = m % 3 := by omega
  have hdiv : (m + 3 * (n / 3)) / 3 = m / 3 + n / 3 := by omega
  have hfin : (⟨(m + 3 * (n / 3)) % 3, by omega⟩ : Fin 3) = ⟨m % 3, by omega⟩ := Fin.ext hmod
  simp only [coreCycleNat, hfin, hdiv, Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma coreCycleNat_add_mul_period (n : ℕ) [NeZero (n / 3)] (m r : ℕ) :
    coreCycleNat n (m + r * (3 * (n / 3))) = coreCycleNat n m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have heq : m + (r + 1) * (3 * (n / 3)) = (m + r * (3 * (n / 3))) + 3 * (n / 3) := by ring
    rw [heq, coreCycleNat_add_period, ih]

private lemma exists_coreCycleNat_eq_of_mem_coreGround {n : ℕ} [NeZero (n / 3)]
    {v : ConstrVert n} (hv : v ∈ coreGround n) :
    ∃ m : ℕ, coreCycleNat n m = v := by
  obtain ⟨c, i, rfl⟩ := mem_coreGround.1 hv
  refine ⟨3 * i.val + c.val, ?_⟩
  have hmod : (3 * i.val + c.val) % 3 = c.val := by omega
  have hdiv : (3 * i.val + c.val) / 3 = i.val := by omega
  have hfin : (⟨(3 * i.val + c.val) % 3, by omega⟩ : Fin 3) = c := Fin.ext hmod
  simp only [coreCycleNat, hfin, hdiv]
  rw [partEmb_apply]
  congr 1
  exact Prod.ext rfl (Fin.ext (ZMod.val_natCast_of_lt i.isLt))

private lemma coreCycleNat_ne_succ (n : ℕ) [NeZero (n / 3)] (m : ℕ) :
    coreCycleNat n m ≠ coreCycleNat n (m + 1) := by
  intro heq
  have hc := (partEmb_eq_partEmb_iff.1 heq).1
  have hval : m % 3 = (m + 1) % 3 := congrArg Fin.val hc
  omega

private lemma blue_triple_infty_coreCycleNat_mem {n : ℕ} [NeZero (n / 3)] (h1 : n % 3 = 1)
    (m : ℕ) :
    ({inftyVert h1, coreCycleNat n m, coreCycleNat n (m + 1)} :
      Finset (ConstrVert n)) ∈ blueTriples n := by
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hr | hr | hr
  · have hm1_mod : (m + 1) % 3 = 1 := by omega
    have hm1_div : (m + 1) / 3 = m / 3 := by omega
    have hc0 : (⟨m % 3, by omega⟩ : Fin 3) = 0 := Fin.ext hr
    have hc1 : (⟨(m + 1) % 3, by omega⟩ : Fin 3) = (0 : Fin 3) + 1 := Fin.ext hm1_mod
    simpa only [coreCycleNat, hc0, hc1, hm1_div, blueShiftEquiv_zero] using
      blueShift_triple_mem_blueTriples h1 0 ((m / 3 : ℕ) : ZMod (n / 3))
  · have hm1_mod : (m + 1) % 3 = 2 := by omega
    have hm1_div : (m + 1) / 3 = m / 3 := by omega
    have hc1 : (⟨m % 3, by omega⟩ : Fin 3) = 1 := Fin.ext hr
    have hc2 : (⟨(m + 1) % 3, by omega⟩ : Fin 3) = (1 : Fin 3) + 1 := Fin.ext hm1_mod
    simpa only [coreCycleNat, hc1, hc2, hm1_div, blueShiftEquiv_one] using
      blueShift_triple_mem_blueTriples h1 1 ((m / 3 : ℕ) : ZMod (n / 3))
  · have hm1_mod : (m + 1) % 3 = 0 := by omega
    have hm1_div : (m + 1) / 3 = m / 3 + 1 := by omega
    have hc2 : (⟨m % 3, by omega⟩ : Fin 3) = 2 := Fin.ext hr
    have hc0 : (⟨(m + 1) % 3, by omega⟩ : Fin 3) = (2 : Fin 3) + 1 := Fin.ext hm1_mod
    simpa only [coreCycleNat, hc2, hc0, hm1_div, Nat.cast_add, Nat.cast_one,
      blueShiftEquiv_two] using
      blueShift_triple_mem_blueTriples h1 2 ((m / 3 : ℕ) : ZMod (n / 3))

/-- When `n % 3 = 1`, `inftyVert h1 ∉ X`, `(coreGround n ∩ X).Nonempty`, and `¬ coreGround n ⊆ X`,
`inftyVert h1` is adjacent in `linkGraph (constrGround n) (constrTriples n) X` to at least one
vertex `a ∈ coreGround n \ X`. -/
theorem exists_adj_inftyVert {n : ℕ} (h1 : n % 3 = 1) {X : Finset (ConstrVert n)}
    (hinf : inftyVert h1 ∉ X) (hne : (coreGround n ∩ X).Nonempty)
    (hnot_sub : ¬ coreGround n ⊆ X) :
    ∃ a : ConstrVert n, ∃ ha : a ∈ coreGround n \ X,
      (linkGraph (constrGround n) (constrTriples n) X).Adj
        ⟨inftyVert h1, Finset.mem_sdiff.2 ⟨mem_constrGround n _, hinf⟩⟩
        ⟨a, Finset.mem_sdiff.2 ⟨mem_constrGround n _, (Finset.mem_sdiff.1 ha).2⟩⟩ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hx₀_core, hx₀_X⟩ := Finset.mem_inter.1 hx₀
  obtain ⟨y₀, hy₀⟩ := Finset.sdiff_nonempty.2 hnot_sub
  obtain ⟨hy₀_core, hy₀_notX⟩ := Finset.mem_sdiff.1 hy₀
  have hpos : 0 < (coreGround n).card := Finset.card_pos.2 ⟨x₀, hx₀_core⟩
  rw [card_coreGround] at hpos
  have : NeZero (n / 3) := ⟨by omega⟩
  obtain ⟨m₀, rfl⟩ := exists_coreCycleNat_eq_of_mem_coreGround hx₀_core
  obtain ⟨m₁, rfl⟩ := exists_coreCycleNat_eq_of_mem_coreGround hy₀_core
  have hex : ∃ d : ℕ, coreCycleNat n (m₀ + d) ∉ X := by
    have hper_pos : 1 ≤ 3 * (n / 3) := by omega
    have hgt : m₀ ≤ m₁ + (m₀ + 1) * (3 * (n / 3)) :=
      calc m₀ ≤ (m₀ + 1) * 1 := by omega
        _ ≤ (m₀ + 1) * (3 * (n / 3)) := Nat.mul_le_mul_left (m₀ + 1) hper_pos
        _ ≤ m₁ + (m₀ + 1) * (3 * (n / 3)) := Nat.le_add_left _ _
    refine ⟨m₁ + (m₀ + 1) * (3 * (n / 3)) - m₀, ?_⟩
    rw [Nat.add_sub_of_le hgt, coreCycleNat_add_mul_period]
    exact hy₀_notX
  let d₀ := Nat.find hex
  have hd₀_notX : coreCycleNat n (m₀ + d₀) ∉ X := Nat.find_spec hex
  have hd₀_pos : 1 ≤ d₀ := Nat.one_le_iff_ne_zero.2 fun h0 ↦
    hd₀_notX (by simpa [d₀, h0] using hx₀_X)
  let m := m₀ + (d₀ - 1)
  have hm_X : coreCycleNat n m ∈ X := by
    by_contra hm_notX
    exact Nat.find_min hex (by omega : d₀ - 1 < d₀) hm_notX
  have hm1_eq : m + 1 = m₀ + d₀ := by omega
  have hm1_notX : coreCycleNat n (m + 1) ∉ X := hm1_eq ▸ hd₀_notX
  have ha : coreCycleNat n (m + 1) ∈ coreGround n \ X :=
    Finset.mem_sdiff.2 ⟨coreCycleNat_mem_coreGround n (m + 1), hm1_notX⟩
  refine ⟨coreCycleNat n (m + 1), ha, ?_⟩
  rw [linkGraph_adj]
  refine ⟨inftyVert_ne_partEmb h1 _ _, coreCycleNat n m, hm_X, ?_⟩
  rw [insert_swap_triple]
  exact blueTriples_subset_constrTriples n (blue_triple_infty_coreCycleNat_mem h1 m)

/-- For every nonempty proper subset `X ⊂ coreGround n` when `n % 3 = 1`, there is a vertex
`a ∈ coreGround n \ X` adjacent to `inftyVert h1` in
`linkGraph (constrGround n) (constrTriples n) X`. -/
theorem exists_adj_inftyVert_of_ssubset_coreGround {n : ℕ} (h1 : n % 3 = 1)
    {X : Finset (ConstrVert n)} (hX_ne : X.Nonempty) (hX_ssub : X ⊂ coreGround n) :
    ∃ a : ConstrVert n, ∃ ha : a ∈ coreGround n \ X,
      (linkGraph (constrGround n) (constrTriples n) X).Adj
        ⟨inftyVert h1, Finset.mem_sdiff.2
          ⟨mem_constrGround n _, fun hm ↦ inftyVert_notMem_coreGround h1 (hX_ssub.subset hm)⟩⟩
        ⟨a, Finset.mem_sdiff.2 ⟨mem_constrGround n _, (Finset.mem_sdiff.1 ha).2⟩⟩ :=
  exists_adj_inftyVert h1 (fun hm ↦ inftyVert_notMem_coreGround h1 (hX_ssub.subset hm))
    (by rwa [Finset.inter_eq_right.2 hX_ssub.subset]) hX_ssub.not_ge

/-- Counterexample showing that `X.Nonempty` cannot be omitted from
`exists_adj_inftyVert_of_ssubset_coreGround`: for `n = 4` (`4 % 3 = 1`), `∅ ⊂ coreGround 4`, yet
`linkGraph (constrGround 4) (constrTriples 4) ∅` has no edges incident to `inftyVert`. -/
theorem inftycon_counterexample_empty_set :
    let h1 : 4 % 3 = 1 := rfl
    (∅ : Finset (ConstrVert 4)) ⊂ coreGround 4 ∧
      ¬ ∃ a : ConstrVert 4, ∃ ha : a ∈ coreGround 4 \ ∅,
        (linkGraph (constrGround 4) (constrTriples 4) ∅).Adj
          ⟨inftyVert h1, Finset.mem_sdiff.2 ⟨mem_constrGround 4 _, Finset.notMem_empty _⟩⟩
          ⟨a, Finset.mem_sdiff.2 ⟨mem_constrGround 4 _, (Finset.mem_sdiff.1 ha).2⟩⟩ := by
  intro h1
  refine ⟨Finset.empty_ssubset.2 (Finset.card_pos.1 (by rw [card_coreGround]; decide)), ?_⟩
  rintro ⟨a, ha, hadj⟩
  simp at hadj

end ModOneCycle

/-! ### Case `n ≡ 1 (mod 3)`: exceptional configurations and blocking-set theorem -/

section ModOneBlocking

private lemma blue_adj_of_infty_mem {n : ℕ} [NeZero (n / 3)] (h1 : n % 3 = 1)
    {X : Finset (ConstrVert n)} (hinf : inftyVert h1 ∈ X) {c d : Fin 3} (hd : c + 1 = d)
    (t : ZMod (n / 3)) (hc_mem : partEmb n c t ∈ constrGround n \ X)
    (hd_mem : partEmb n d (blueShiftEquiv (n / 3) c t) ∈ constrGround n \ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      ⟨partEmb n c t, hc_mem⟩ ⟨partEmb n d (blueShiftEquiv (n / 3) c t), hd_mem⟩ := by
  subst hd
  have hne_c : c ≠ c + 1 := by fin_cases c <;> decide
  rw [linkGraph_adj]
  exact ⟨fun h ↦ hne_c (partEmb_eq_partEmb_iff.1 h).1, inftyVert h1, hinf,
    blueTriples_subset_constrTriples n (blueShift_triple_mem_blueTriples h1 c t)⟩

private lemma blue_adj_infty_right_of_left_mem {n : ℕ} [NeZero (n / 3)] (h1 : n % 3 = 1)
    {X : Finset (ConstrVert n)} {c d : Fin 3} (hd : c + 1 = d) (s : ZMod (n / 3))
    (hc_X : partEmb n c ((blueShiftEquiv (n / 3) c).symm s) ∈ X)
    (hinf_mem : inftyVert h1 ∈ constrGround n \ X)
    (hd_mem : partEmb n d s ∈ constrGround n \ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      ⟨inftyVert h1, hinf_mem⟩ ⟨partEmb n d s, hd_mem⟩ := by
  subst hd
  let t := (blueShiftEquiv (n / 3) c).symm s
  have hts : blueShiftEquiv (n / 3) c t = s := Equiv.apply_symm_apply _ s
  rw [linkGraph_adj]
  refine ⟨inftyVert_ne_partEmb h1 (c + 1) s, partEmb n c t, hc_X, ?_⟩
  dsimp only
  rw [insert_swap_triple, ← hts]
  exact blueTriples_subset_constrTriples n (blueShift_triple_mem_blueTriples h1 c t)

private lemma blue_adj_infty_left_of_right_mem {n : ℕ} [NeZero (n / 3)] (h1 : n % 3 = 1)
    {X : Finset (ConstrVert n)} {c d : Fin 3} (hd : c + 1 = d) (t : ZMod (n / 3))
    (hd_X : partEmb n d (blueShiftEquiv (n / 3) c t) ∈ X)
    (hinf_mem : inftyVert h1 ∈ constrGround n \ X)
    (hc_mem : partEmb n c t ∈ constrGround n \ X) :
    (linkGraph (constrGround n) (constrTriples n) X).Adj
      ⟨inftyVert h1, hinf_mem⟩ ⟨partEmb n c t, hc_mem⟩ := by
  subst hd
  rw [linkGraph_adj]
  refine ⟨inftyVert_ne_partEmb h1 c t, partEmb n (c + 1) (blueShiftEquiv (n / 3) c t), hd_X, ?_⟩
  rw [insert_rot_triple]
  exact blueTriples_subset_constrTriples n (blueShift_triple_mem_blueTriples h1 c t)

private lemma connected_of_mod_eq_one_unique_subset {n : ℕ} (h1 : n % 3 = 1)
    {X : Finset (ConstrVert n)} {i : Fin 3}
    (hiff : ∀ c : Fin 3, partSet n c ⊆ X ↔ c = i)
    (hi1_empty : partSet n (i + 1) ∩ X = ∅) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  have hi_sub : partSet n i ⊆ X := (hiff i).2 rfl
  have hi2_nsub : ¬ partSet n (i + 2) ⊆ X := (hiff (i + 2)).not.2 (by fin_cases i <;> decide)
  obtain ⟨u₀, hu₀⟩ := Finset.sdiff_nonempty.2 hi2_nsub
  have h3 : 3 ≤ n := three_le_of_partSet_nonempty ⟨u₀, (Finset.mem_sdiff.1 hu₀).1⟩
  have : NeZero (n / 3) := ⟨by omega⟩
  have hsucc12 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have hsucc20 : i + 2 + 1 = i := by fin_cases i <;> decide
  by_cases hinf : inftyVert h1 ∈ X
  · have hw_core : ∀ {w : ConstrVert n}, w ∉ X → w ∈ coreGround n := fun {w} hw_notX ↦ by
      by_contra hnot
      exact hw_notX ((notMem_coreGround_iff_of_mod_eq_one h1).1 hnot ▸ hinf)
    by_cases hi2_ne : (partSet n (i + 2) ∩ X).Nonempty
    · have hi11_ne : (partSet n (i + 1 + 1) ∩ X).Nonempty := by rwa [hsucc12]
      have hv₀_mem : partEmb n (i + 1) 0 ∈ constrGround n \ X :=
        mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi1_empty 0)
      refine connected_of_forall_reachable ⟨partEmb n (i + 1) 0, hv₀_mem⟩ fun ⟨w, hw⟩ ↦ ?_
      have hw_notX : w ∉ X := (Finset.mem_sdiff.1 hw).2
      rcases mem_partSet_cyclic_cases (hw_core hw_notX) i with hwi | hwi1 | hwi2
      · exact absurd (hi_sub hwi) hw_notX
      · exact constr_reachable_partSet_of_disjoint hi1_empty hi11_ne hwi1
          (partEmb_mem_partSet_iff.2 rfl) hw hv₀_mem
      · obtain ⟨s, rfl⟩ := exists_partEmb_of_mem_partSet hwi2
        let t := (blueShiftEquiv (n / 3) (i + 1)).symm s
        have ht_mem : partEmb n (i + 1) t ∈ constrGround n \ X :=
          mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi1_empty t)
        have hts : blueShiftEquiv (n / 3) (i + 1) t = s := Equiv.apply_symm_apply _ s
        have hs_mem : partEmb n (i + 2) (blueShiftEquiv (n / 3) (i + 1) t) ∈ constrGround n \ X :=
          hts.symm ▸ hw
        have hadj := blue_adj_of_infty_mem h1 hinf hsucc12 t ht_mem hs_mem
        have hw_eq : (⟨partEmb n (i + 2) (blueShiftEquiv (n / 3) (i + 1) t), hs_mem⟩ :
            ↥(constrGround n \ X)) = ⟨partEmb n (i + 2) s, hw⟩ :=
          Subtype.ext (congrArg (partEmb n (i + 2)) hts)
        rw [hw_eq] at hadj
        exact hadj.symm.reachable.trans (constr_reachable_partSet_of_disjoint hi1_empty hi11_ne
          (partEmb_mem_partSet_iff.2 rfl) (partEmb_mem_partSet_iff.2 rfl) ht_mem hv₀_mem)
    · have hi2_empty : partSet n (i + 2) ∩ X = ∅ := Finset.not_nonempty_iff_eq_empty.1 hi2_ne
      have hi_ne : (partSet n (i + 2 + 1) ∩ X).Nonempty := by
        rw [hsucc20]
        exact ⟨partEmb n i 0, Finset.mem_inter.2
          ⟨partEmb_mem_partSet_iff.2 rfl, hi_sub (partEmb_mem_partSet_iff.2 rfl)⟩⟩
      have hv₀_mem : partEmb n (i + 2) 0 ∈ constrGround n \ X :=
        mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi2_empty 0)
      refine connected_of_forall_reachable ⟨partEmb n (i + 2) 0, hv₀_mem⟩ fun ⟨w, hw⟩ ↦ ?_
      have hw_notX : w ∉ X := (Finset.mem_sdiff.1 hw).2
      rcases mem_partSet_cyclic_cases (hw_core hw_notX) i with hwi | hwi1 | hwi2
      · exact absurd (hi_sub hwi) hw_notX
      · obtain ⟨t, rfl⟩ := exists_partEmb_of_mem_partSet hwi1
        have hs_mem : partEmb n (i + 2) (blueShiftEquiv (n / 3) (i + 1) t) ∈ constrGround n \ X :=
          mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi2_empty _)
        have hadj := blue_adj_of_infty_mem h1 hinf hsucc12 t hw hs_mem
        exact hadj.reachable.trans (constr_reachable_partSet_of_disjoint hi2_empty hi_ne
          (partEmb_mem_partSet_iff.2 rfl) (partEmb_mem_partSet_iff.2 rfl) hs_mem hv₀_mem)
      · exact constr_reachable_partSet_of_disjoint hi2_empty hi_ne hwi2
          (partEmb_mem_partSet_iff.2 rfl) hw hv₀_mem
  · have hinf_mem : inftyVert h1 ∈ constrGround n \ X := mem_constrGround_sdiff hinf
    refine connected_of_forall_reachable ⟨inftyVert h1, hinf_mem⟩ fun ⟨w, hw⟩ ↦ ?_
    by_cases hw_core : w ∈ coreGround n
    · have hw_notX : w ∉ X := (Finset.mem_sdiff.1 hw).2
      rcases mem_partSet_cyclic_cases hw_core i with hwi | hwi1 | hwi2
      · exact absurd (hi_sub hwi) hw_notX
      · obtain ⟨s, rfl⟩ := exists_partEmb_of_mem_partSet hwi1
        exact (blue_adj_infty_right_of_left_mem h1 rfl s
          (hi_sub (partEmb_mem_partSet_iff.2 rfl)) hinf_mem hw).symm.reachable
      · obtain ⟨t, rfl⟩ := exists_partEmb_of_mem_partSet hwi2
        exact (blue_adj_infty_left_of_right_mem h1 hsucc20 t
          (hi_sub (partEmb_mem_partSet_iff.2 rfl)) hinf_mem hw).symm.reachable
    · have hw_eq : w = inftyVert h1 := (notMem_coreGround_iff_of_mod_eq_one h1).1 hw_core
      subst hw_eq
      exact SimpleGraph.Reachable.rfl

private lemma connected_of_mod_eq_one_unique_inter {n : ℕ} (h1 : n % 3 = 1)
    {X : Finset (ConstrVert n)} (hnone : ∀ c : Fin 3, ¬ partSet n c ⊆ X) {i : Fin 3}
    (hi_ne : (partSet n i ∩ X).Nonempty)
    (huniq : ∀ c : Fin 3, (partSet n c ∩ X).Nonempty → c = i) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  obtain ⟨x₀, hx₀⟩ := id hi_ne
  obtain ⟨hx₀_part, hx₀_X⟩ := Finset.mem_inter.1 hx₀
  have h3 : 3 ≤ n := three_le_of_partSet_nonempty ⟨x₀, hx₀_part⟩
  have : NeZero (n / 3) := ⟨by omega⟩
  obtain ⟨t₀, rfl⟩ := exists_partEmb_of_mem_partSet hx₀_part
  have hi_nX : (partSet n i \ X).Nonempty := Finset.sdiff_nonempty.2 (hnone i)
  have hi1_empty : partSet n (i + 1) ∩ X = ∅ := Finset.not_nonempty_iff_eq_empty.1
    fun hne ↦ absurd (huniq (i + 1) hne) (by fin_cases i <;> decide)
  have hi2_empty : partSet n (i + 2) ∩ X = ∅ := Finset.not_nonempty_iff_eq_empty.1
    fun hne ↦ absurd (huniq (i + 2) hne) (by fin_cases i <;> decide)
  have hsucc12 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have hsucc20 : i + 2 + 1 = i := by fin_cases i <;> decide
  have hi21_ne : (partSet n (i + 2 + 1) ∩ X).Nonempty := by rwa [hsucc20]
  by_cases hinf : inftyVert h1 ∈ X
  · have hu₁_mem : partEmb n (i + 1) 0 ∈ constrGround n \ X :=
      mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi1_empty 0)
    have hu₂_mem : partEmb n (i + 2) (blueShiftEquiv (n / 3) (i + 1) 0) ∈ constrGround n \ X :=
      mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi2_empty _)
    have hadj_bridge := blue_adj_of_infty_mem h1 hinf hsucc12 0 hu₁_mem hu₂_mem
    refine connected_of_forall_reachable ⟨partEmb n (i + 1) 0, hu₁_mem⟩ fun ⟨w, hw⟩ ↦ ?_
    have hw_core : w ∈ coreGround n := by
      by_contra hnot
      exact (Finset.mem_sdiff.1 hw).2 ((notMem_coreGround_iff_of_mod_eq_one h1).1 hnot ▸ hinf)
    rcases mem_partSet_cyclic_cases hw_core i with hwi | hwi1 | hwi2
    · exact constr_reachable_union_of_disjoint_right hi_ne hi_nX hi1_empty
        (Finset.mem_union_left _ hwi) (Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl))
        hw hu₁_mem
    · exact constr_reachable_union_of_disjoint_right hi_ne hi_nX hi1_empty
        (Finset.mem_union_right _ hwi1) (Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl))
        hw hu₁_mem
    · exact (constr_reachable_partSet_of_disjoint hi2_empty hi21_ne hwi2
        (partEmb_mem_partSet_iff.2 rfl) hw hu₂_mem).trans hadj_bridge.symm.reachable
  · have hinf_mem : inftyVert h1 ∈ constrGround n \ X := mem_constrGround_sdiff hinf
    let s₁ := blueShiftEquiv (n / 3) i t₀
    have hu₁_mem : partEmb n (i + 1) s₁ ∈ constrGround n \ X :=
      mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi1_empty s₁)
    have hadj₁ : (linkGraph (constrGround n) (constrTriples n) X).Adj
        ⟨inftyVert h1, hinf_mem⟩ ⟨partEmb n (i + 1) s₁, hu₁_mem⟩ :=
      blue_adj_infty_right_of_left_mem h1 rfl s₁
        (by simpa [s₁] using hx₀_X) hinf_mem hu₁_mem
    let t₂ := (blueShiftEquiv (n / 3) (i + 2)).symm t₀
    have hu₂_mem : partEmb n (i + 2) t₂ ∈ constrGround n \ X :=
      mem_constrGround_sdiff (partEmb_notMem_of_inter_eq_empty hi2_empty t₂)
    have hadj₂ : (linkGraph (constrGround n) (constrTriples n) X).Adj
        ⟨inftyVert h1, hinf_mem⟩ ⟨partEmb n (i + 2) t₂, hu₂_mem⟩ :=
      blue_adj_infty_left_of_right_mem h1 hsucc20 t₂
        (by simpa [t₂] using hx₀_X) hinf_mem hu₂_mem
    refine connected_of_forall_reachable ⟨inftyVert h1, hinf_mem⟩ fun ⟨w, hw⟩ ↦ ?_
    by_cases hw_core : w ∈ coreGround n
    · rcases mem_partSet_cyclic_cases hw_core i with hwi | hwi1 | hwi2
      · exact (constr_reachable_union_of_disjoint_right hi_ne hi_nX hi1_empty
          (Finset.mem_union_left _ hwi)
          (Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl))
          hw hu₁_mem).trans hadj₁.symm.reachable
      · exact (constr_reachable_union_of_disjoint_right hi_ne hi_nX hi1_empty
          (Finset.mem_union_right _ hwi1)
          (Finset.mem_union_right _ (partEmb_mem_partSet_iff.2 rfl))
          hw hu₁_mem).trans hadj₁.symm.reachable
      · exact (constr_reachable_partSet_of_disjoint hi2_empty hi21_ne hwi2
          (partEmb_mem_partSet_iff.2 rfl) hw hu₂_mem).trans hadj₂.symm.reachable
    · have hw_eq : w = inftyVert h1 := (notMem_coreGround_iff_of_mod_eq_one h1).1 hw_core
      subst hw_eq
      exact SimpleGraph.Reachable.rfl

/-- When `n % 3 = 1` and either (1) a unique part `A_i` among `A_0, A_1, A_2` is contained in `X`
with `A_{i+1} ∩ X = ∅`, or (2) none of `A_0, A_1, A_2` is contained in `X` and a unique part `A_i`
intersects `X`, the link graph `linkGraph (constrGround n) (constrTriples n) X` is connected. -/
theorem linkGraph_constrTriples_connected_of_mod_eq_one_aux {n : ℕ} (h1 : n % 3 = 1)
    {X : Finset (ConstrVert n)}
    (h : (∃ i : Fin 3, (∀ c : Fin 3, partSet n c ⊆ X ↔ c = i) ∧ partSet n (i + 1) ∩ X = ∅) ∨
      ((∀ c : Fin 3, ¬ partSet n c ⊆ X) ∧
        ∃ i : Fin 3, (partSet n i ∩ X).Nonempty ∧
          ∀ c : Fin 3, (partSet n c ∩ X).Nonempty → c = i)) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  rcases h with ⟨i, hiff, hi1⟩ | ⟨hnone, i, hi_ne, huniq⟩
  · exact connected_of_mod_eq_one_unique_subset h1 hiff hi1
  · exact connected_of_mod_eq_one_unique_inter h1 hnone hi_ne huniq

private lemma connected_of_mod_eq_one_coreGround_disjoint {n : ℕ} (h1 : n % 3 = 1)
    {X : Finset (ConstrVert n)} (hX_ne : X.Nonempty) (hnot_sub : ¬ coreGround n ⊆ X)
    (hdisj : coreGround n ∩ X = ∅) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  obtain ⟨u₀, hu₀⟩ := Finset.sdiff_nonempty.2 hnot_sub
  have hpos : 0 < (coreGround n).card := Finset.card_pos.2 ⟨u₀, (Finset.mem_sdiff.1 hu₀).1⟩
  rw [card_coreGround] at hpos
  have : NeZero (n / 3) := ⟨by omega⟩
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hx₀_not_core : x₀ ∉ coreGround n := fun hcore ↦ by
    have hmem : x₀ ∈ coreGround n ∩ X := Finset.mem_inter.2 ⟨hcore, hx₀⟩
    rw [hdisj] at hmem
    exact Finset.notMem_empty x₀ hmem
  have hinf_X : inftyVert h1 ∈ X :=
    (notMem_coreGround_iff_of_mod_eq_one h1).1 hx₀_not_core ▸ hx₀
  have hcyc_mem : ∀ m : ℕ, coreCycleNat n m ∈ constrGround n \ X := fun m ↦
    mem_constrGround_sdiff fun hmX ↦ by
      have hmem : coreCycleNat n m ∈ coreGround n ∩ X :=
        Finset.mem_inter.2 ⟨coreCycleNat_mem_coreGround n m, hmX⟩
      rw [hdisj] at hmem
      exact Finset.notMem_empty _ hmem
  have hstep : ∀ m : ℕ,
      (linkGraph (constrGround n) (constrTriples n) X).Adj
        ⟨coreCycleNat n m, hcyc_mem m⟩ ⟨coreCycleNat n (m + 1), hcyc_mem (m + 1)⟩ := fun m ↦ by
    rw [linkGraph_adj]
    exact ⟨coreCycleNat_ne_succ n m, inftyVert h1, hinf_X,
      blueTriples_subset_constrTriples n (blue_triple_infty_coreCycleNat_mem h1 m)⟩
  have hreach_zero : ∀ m : ℕ,
      (linkGraph (constrGround n) (constrTriples n) X).Reachable
        ⟨coreCycleNat n m, hcyc_mem m⟩ ⟨coreCycleNat n 0, hcyc_mem 0⟩ := by
    intro m
    induction m with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ m ih => exact (hstep m).symm.reachable.trans ih
  refine connected_of_forall_reachable ⟨coreCycleNat n 0, hcyc_mem 0⟩ fun ⟨w, hw⟩ ↦ ?_
  have hw_core : w ∈ coreGround n := by
    by_contra hnot
    exact (Finset.mem_sdiff.1 hw).2 ((notMem_coreGround_iff_of_mod_eq_one h1).1 hnot ▸ hinf_X)
  obtain ⟨m, rfl⟩ := exists_coreCycleNat_eq_of_mem_coreGround hw_core
  exact hreach_zero m

/-- For every `n : ℕ` with `n % 3 = 1` (including `n = 1`), `constrTriples n` is a `3`-blocking set
on `constrGround n`. -/
theorem isBlockingSet_constrTriples_of_mod_eq_one {n : ℕ} (h1 : n % 3 = 1) :
    IsBlockingSet 3 (constrGround n) (constrTriples n) := by
  rw [isBlockingSet_three_iff_linkGraph_connected (constrTriples_subset_powersetCard n)]
  intro X _ hX_ne hX_ssub
  by_cases hcore_sub : coreGround n ⊆ X
  · have hne_sdiff : (constrGround n \ X).Nonempty := Finset.sdiff_nonempty.2 hX_ssub.not_ge
    have hsub : Subsingleton ↥(constrGround n \ X) := ⟨fun a b ↦ Subtype.ext <| by
      have ha : (a : ConstrVert n) = inftyVert h1 :=
        (notMem_coreGround_iff_of_mod_eq_one h1).1
          fun hc ↦ (Finset.mem_sdiff.1 a.2).2 (hcore_sub hc)
      have hb : (b : ConstrVert n) = inftyVert h1 :=
        (notMem_coreGround_iff_of_mod_eq_one h1).1
          fun hc ↦ (Finset.mem_sdiff.1 b.2).2 (hcore_sub hc)
      exact ha.trans hb.symm⟩
    exact (SimpleGraph.connected_iff _).2 ⟨SimpleGraph.Preconnected.of_subsingleton,
      hne_sdiff.coe_sort⟩
  · by_cases hcore_inter : (coreGround n ∩ X).Nonempty
    · rcases coreGround_subset_dichotomy hcore_inter hcore_sub with hred | hcase1 | hcase2
      · by_cases hinf : inftyVert h1 ∈ X
        · refine linkGraph_constrTriples_connected_of_redGraph_connected (fun v hv ↦ ?_) hred
          obtain ⟨-, hv_notX⟩ := Finset.mem_sdiff.1 hv
          have hv_core : v ∈ coreGround n := by
            by_contra hnot
            exact hv_notX ((notMem_coreGround_iff_of_mod_eq_one h1).1 hnot ▸ hinf)
          exact Finset.mem_sdiff.2 ⟨hv_core, hv_notX⟩
        · obtain ⟨a, ha, hadj⟩ := exists_adj_inftyVert h1 hinf hcore_inter hcore_sub
          have hinf_mem : inftyVert h1 ∈ constrGround n \ X := mem_constrGround_sdiff hinf
          refine connected_of_forall_reachable ⟨inftyVert h1, hinf_mem⟩ fun ⟨w, hw⟩ ↦ ?_
          by_cases hw_core : w ∈ coreGround n
          · have hw_sdiff : w ∈ coreGround n \ X :=
              Finset.mem_sdiff.2 ⟨hw_core, (Finset.mem_sdiff.1 hw).2⟩
            have hr := redGraph_reachable_to_constrTriples (hred.preconnected ⟨w, hw_sdiff⟩ ⟨a, ha⟩)
            have hw_eq : redGraphToConstrHom n X ⟨w, hw_sdiff⟩ = ⟨w, hw⟩ :=
              Subtype.ext (coe_redGraphToConstrHom_apply n X _)
            have ha_eq : redGraphToConstrHom n X ⟨a, ha⟩ =
                ⟨a, Finset.mem_sdiff.2 ⟨mem_constrGround n _, (Finset.mem_sdiff.1 ha).2⟩⟩ :=
              Subtype.ext (coe_redGraphToConstrHom_apply n X _)
            rw [hw_eq, ha_eq] at hr
            exact hr.trans hadj.symm.reachable
          · have hw_eq : w = inftyVert h1 := (notMem_coreGround_iff_of_mod_eq_one h1).1 hw_core
            subst hw_eq
            exact SimpleGraph.Reachable.rfl
      · exact linkGraph_constrTriples_connected_of_mod_eq_one_aux h1 (Or.inl hcase1)
      · exact linkGraph_constrTriples_connected_of_mod_eq_one_aux h1 (Or.inr hcase2)
    · exact connected_of_mod_eq_one_coreGround_disjoint h1 hX_ne hcore_sub
        (Finset.not_nonempty_iff_eq_empty.1 hcore_inter)

/-- Exact ceiling value `(φ_3(n) : ℤ) = ⌈n(n - 2) / 3⌉` for all `n ≡ 1 (mod 3)`. -/
theorem minBlockingSize_three_eq_ceil_of_mod_eq_one {n : ℕ} (h1 : n % 3 = 1) :
    (minBlockingSize 3 n : ℤ) = ⌈((n : ℚ) * ((n : ℚ) - 2)) / 3⌉ := by
  apply le_antisymm
  · have hle := minBlockingSize_le_card (isBlockingSet_constrTriples_of_mod_eq_one h1)
    rw [card_constrGround] at hle
    exact (Int.ofNat_le.2 hle).trans_eq (card_constrTriples_eq_ceil n)
  · exact ceil_le_minBlockingSize_three n

/-- Exact natural-number value `φ_3(n) = (n * (n - 2) + 2) / 3` for all `n ≡ 1 (mod 3)`. -/
theorem minBlockingSize_three_of_mod_eq_one {n : ℕ} (h1 : n % 3 = 1) :
    minBlockingSize 3 n = (n * (n - 2) + 2) / 3 := by
  have heq : (minBlockingSize 3 n : ℤ) = ((constrTriples n).card : ℤ) :=
    (minBlockingSize_three_eq_ceil_of_mod_eq_one h1).trans (card_constrTriples_eq_ceil n).symm
  exact (Int.ofNat_inj.1 heq).trans (card_constrTriples n)

end ModOneBlocking

end Papers.arxiv_2505_15362
