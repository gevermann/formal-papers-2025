module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Goedgebeur, Jorik Jooken, Michiel
   Provoost, Carol T. Zamfirescu, "On a conjecture of Faudree and Schelp", arXiv:2506.09667,
   https://arxiv.org/abs/2506.09667v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09667.PlanarHamiltonianInfra

/-!
# Lemma 2 Inductive Step: Parts 1 and 2 (`arXiv:2506.09667`)

This helper module proves Parts 1 and 2 of the inductive step for Lemma 2:
constructing spanning simple path segments in `HGraph (k + 1)` when both endpoints lie in
`HVert k` (`hamSeg_part1`), or when one endpoint is in `HExtVert` and the other lies in
`HVert k \ {a, b, c}` (`hamSeg_part2`).

## Main declarations

* `Papers.arxiv_2506_09667.PlanarHam.hamSeg_part1`
* `Papers.arxiv_2506_09667.PlanarHam.hamSeg_part2`

## Source correspondence

* Section 2.1, proof of Lemma 2, Cases 1–2 (`\label{lem:HamConnH}`, `revision.tex:357-460`).

## Formalization Notes

* Section 2.1, proof of Lemma 2, Case 2 (`revision.tex:417`, third formula,
  `arXiv:2506.09667v1`): the displayed path `b'c'c''b''a''a'cdP_{fg}aP_{bv}` omits the reversal
  arrow over `P_{fg}`; since `d` is adjacent to `g` (not `f`, `not_hGraph_adj_hD_hF`) and `f`
  is adjacent to `a` (not `g`, `not_hGraph_adj_hG_hA`), the valid Hamiltonian walk traverses
  `\overleftarrow{P_{fg}}` from `g` to `f`, matching the remaining three formulas on
  `revision.tex:418`.
-/

public section

namespace Papers.arxiv_2506_09667.PlanarHam

open Finset Function SimpleGraph

/-! ### 3. Part 1: Both Endpoints in `HVert k` (`u = .inl u₀`, `v = .inl v₀`) -/

private lemma exists_triangle_edge_in_seg {k : ℕ} {u₀ v₀ : HVert k} {L : List (HVert k)}
    (hseg : Seg (HGraph k) u₀ v₀ L) (hlen : L.length = Fintype.card (HVert k)) :
    s(hA k, hB k) ∈ consecPairs L ∨
      s(hA k, hC k) ∈ consecPairs L ∨
      s(hB k, hC k) ∈ consecPairs L := by
  have hAB : hA k ≠ hB k := hT_ne k 0 1
  have hAC : hA k ≠ hC k := hT_ne k 0 2
  have hBC : hB k ≠ hC k := hT_ne k 1 2
  have hint : (hA k ≠ u₀ ∧ hA k ≠ v₀) ∨ (hB k ≠ u₀ ∧ hB k ≠ v₀) ∨
      (hC k ≠ u₀ ∧ hC k ≠ v₀) := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    by_cases ha : hA k = u₀
    · have ha' := h2 (fun hb ↦ hAB (ha.trans hb.symm))
      have ha'' := h3 (fun hc ↦ hAC (ha.trans hc.symm))
      exact hBC (ha'.trans ha''.symm)
    · have ha' := h1 ha
      have hb' : hB k = u₀ := by
        by_contra hb; exact hAB (ha'.trans (h2 hb).symm)
      have hc' : hC k = u₀ := by
        by_contra hc; exact hAC (ha'.trans (h3 hc).symm)
      exact hBC (hb'.trans hc'.symm)
  rcases hint with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · obtain ⟨p, q, hpq, hadjp, hadjq, hmp, hmq⟩ := internal_neighbors_of_seg hseg hlen hu hv
    rcases (hGraph_adj_hA_iff k p).mp hadjp with rfl | rfl | rfl
    · exact .inl hmp
    · exact .inr (.inl hmp)
    · rcases (hGraph_adj_hA_iff k q).mp hadjq with rfl | rfl | rfl
      · exact .inl hmq
      · exact .inr (.inl hmq)
      · exact (hpq rfl).elim
  · obtain ⟨p, q, hpq, hadjp, hadjq, hmp, hmq⟩ := internal_neighbors_of_seg hseg hlen hu hv
    rcases (hGraph_adj_hB_iff k p).mp hadjp with rfl | rfl | rfl
    · rw [Sym2.eq_swap] at hmp; exact .inl hmp
    · exact .inr (.inr hmp)
    · rcases (hGraph_adj_hB_iff k q).mp hadjq with rfl | rfl | rfl
      · rw [Sym2.eq_swap] at hmq; exact .inl hmq
      · exact .inr (.inr hmq)
      · exact (hpq rfl).elim
  · obtain ⟨p, q, hpq, hadjp, hadjq, hmp, hmq⟩ := internal_neighbors_of_seg hseg hlen hu hv
    rcases (hGraph_adj_hC_iff k p).mp hadjp with rfl | rfl | rfl
    · rw [Sym2.eq_swap] at hmp; exact .inr (.inl hmp)
    · rw [Sym2.eq_swap] at hmp; exact .inr (.inr hmp)
    · rcases (hGraph_adj_hC_iff k q).mp hadjq with rfl | rfl | rfl
      · rw [Sym2.eq_swap] at hmq; exact .inr (.inl hmq)
      · rw [Sym2.eq_swap] at hmq; exact .inr (.inr hmq)
      · exact (hpq rfl).elim

private lemma inl_mem_locMap_of_allowed (k : ℕ) {r : List (Fin 13)} {forbid : List (Fin 7)}
    (hall : allowedInl r forbid = true) {w : HVert k} (hw : .inl w ∈ r.map (locMap k)) :
    ∃ j ∈ forbid, w = hTupleMap k j := by
  by_contra h
  push Not at h
  exact disjoint_locMap_inl k (P := [w]) (fun j hj hm ↦ h j hj (List.mem_singleton.mp hm).symm)
    hall (.inl w) hw (by simp)

private lemma part1_one_edge (k : ℕ) {u₀ v₀ : HVert k} {L : List (HVert k)}
    (hseg : Seg (HGraph k) u₀ v₀ L) (hlen : L.length = Fintype.card (HVert k))
    (ix iy : Fin 7) (r : List (Fin 13)) (lx ly : Fin 13)
    (hlx : locMap k lx = .inl (hTupleMap k ix) := by rfl)
    (hly : locMap k ly = .inl (hTupleMap k iy) := by rfl)
    (hr_head : r.head? = some lx := by rfl)
    (hr_last : r.getLast? = some ly := by rfl)
    (hr_ch : locChain r = true := by decide)
    (hr_nd : locNodup r = true := by decide)
    (hr_all : allowedInl r [ix, iy] = true := by decide)
    (hr_len : r.length = 8 := by rfl)
    (hmem : s(hTupleMap k ix, hTupleMap k iy) ∈ consecPairs L)
    (hother : ∀ e ∈ consecPairs L, e ≠ s(hTupleMap k ix, hTupleMap k iy) →
      e ≠ s(hA k, hC k) ∧ e ≠ s(hB k, hC k)) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) (.inl u₀) (.inl v₀) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  obtain ⟨l₁, x, y, l₂, rfl, hxy⟩ := eq_append_of_mem_consecPairs hmem
  have hsp : l₁ ++ x :: y :: l₂ = l₁ ++ [x, y] ++ l₂ := by simp
  have hseg' : Seg (HGraph k) u₀ v₀ (l₁ ++ [x, y] ++ l₂) := hsp ▸ hseg
  have hnd_sp :=
    List.nodup_append.mp (show ((l₁ ++ [x]) ++ (y :: l₂)).Nodup by simpa using hseg.2.2.2)
  have hy_not_l : y ∉ l₁ ++ [x] := fun hm ↦ hnd_sp.2.2 y hm y List.mem_cons_self rfl
  have hx_not_r : x ∉ y :: l₂ := fun hm ↦ hnd_sp.2.2 x (by simp) x hm rfl
  have hsxy : s(x, y) = s(hTupleMap k ix, hTupleMap k iy) := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have havoid_l : ∀ e ∈ consecPairs (l₁ ++ [x]), e ≠ s(hA k, hC k) ∧ e ≠ s(hB k, hC k) := by
    intro e he
    have heL : e ∈ consecPairs (l₁ ++ x :: y :: l₂) := by
      rw [consecPairs_append_cons]
      exact List.mem_append_left _ he
    refine hother e heL (fun heq ↦ ?_)
    rw [← hsxy] at heq
    exact hy_not_l (mem_of_mem_consecPairs (heq ▸ he)).2
  have havoid_r : ∀ e ∈ consecPairs (y :: l₂), e ≠ s(hA k, hC k) ∧ e ≠ s(hB k, hC k) := by
    intro e he
    have heL : e ∈ consecPairs (l₁ ++ x :: y :: l₂) := by
      rw [consecPairs_append_cons]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
    refine hother e heL (fun heq ↦ ?_)
    rw [← hsxy] at heq
    exact hx_not_r (mem_of_mem_consecPairs (heq ▸ he)).1
  have hR₀ : Seg (HGraph (k + 1)) (.inl (hTupleMap k ix)) (.inl (hTupleMap k iy))
      (r.map (locMap k)) := by
    rw [← hlx, ← hly]
    exact seg_locMap k r lx ly hr_head hr_last hr_ch hr_nd
  have hinl₀ : ∀ w : HVert k, .inl w ∈ r.map (locMap k) →
      w ∈ ([hTupleMap k ix, hTupleMap k iy] : List (HVert k)) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := inl_mem_locMap_of_allowed k hr_all hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    exact hj.imp (congrArg _) (congrArg _)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨l₁.map Sum.inl ++ r.map (locMap k) ++ l₂.map Sum.inl,
      replace_block hseg' rfl rfl havoid_l havoid_r hR₀ hinl₀, ?_⟩
    rw [card_hVert_succ, ← hlen]
    simp only [List.length_append, List.length_map, List.length_cons, hr_len]; omega
  · refine ⟨l₁.map Sum.inl ++ (r.map (locMap k)).reverse ++ l₂.map Sum.inl,
      replace_block hseg' rfl rfl havoid_l havoid_r hR₀.reverse (fun w hw ↦ ?_), ?_⟩
    · have hw' := hinl₀ w (List.mem_reverse.mp hw)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw' ⊢
      exact hw'.symm
    · rw [card_hVert_succ, ← hlen]
      simp only [List.length_append, List.length_reverse, List.length_map,
        List.length_cons, hr_len]; omega

private lemma part1_two_edges (k : ℕ) {u₀ v₀ : HVert k} {l₁ l₂ : List (HVert k)}
    (ix im iz : Fin 7) (r : List (Fin 13)) (lx lz : Fin 13)
    (hperm : ∀ j ∈ ([0, 1, 2] : List (Fin 7)), j ∈ ([ix, im, iz] : List (Fin 7)) := by decide)
    (hforb : allowedInl r [ix, im, iz] = true := by decide)
    (hlx : locMap k lx = .inl (hTupleMap k ix) := by rfl)
    (hlz : locMap k lz = .inl (hTupleMap k iz) := by rfl)
    (hr_head : r.head? = some lx := by rfl)
    (hr_last : r.getLast? = some lz := by rfl)
    (hr_ch : locChain r = true := by decide)
    (hr_nd : locNodup r = true := by decide)
    (hr_len : r.length = 9 := by rfl)
    (hseg : Seg (HGraph k) u₀ v₀
      (l₁ ++ [hTupleMap k ix, hTupleMap k im, hTupleMap k iz] ++ l₂) ∨
     Seg (HGraph k) u₀ v₀
      (l₁ ++ [hTupleMap k iz, hTupleMap k im, hTupleMap k ix] ++ l₂))
    (hlen : (l₁ ++ hTupleMap k ix :: hTupleMap k im :: hTupleMap k iz :: l₂).length =
        Fintype.card (HVert k) ∨
      (l₁ ++ hTupleMap k iz :: hTupleMap k im :: hTupleMap k ix :: l₂).length =
        Fintype.card (HVert k)) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) (.inl u₀) (.inl v₀) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  let x := hTupleMap k ix
  let m := hTupleMap k im
  let z := hTupleMap k iz
  have hlen' : l₁.length + 3 + l₂.length = Fintype.card (HVert k) := by
    rcases hlen with h | h <;> simp only [List.length_append, List.length_cons] at h <;> omega
  have hR₀ : Seg (HGraph (k + 1)) (.inl x) (.inl z) (r.map (locMap k)) := by
    rw [← hlx, ← hlz]
    exact seg_locMap k r lx lz hr_head hr_last hr_ch hr_nd
  have hinl₀ : ∀ w : HVert k, .inl w ∈ r.map (locMap k) → w ∈ ([x, m, z] : List (HVert k)) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := inl_mem_locMap_of_allowed k hforb hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with rfl | rfl | rfl <;> simp [x, m, z]
  have hABC_sub :
      ∀ v ∈ ([hA k, hB k, hC k] : List (HVert k)), v ∈ ([x, m, z] : List (HVert k)) := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have mem_of : ∀ i ∈ ([0, 1, 2] : List (Fin 7)), hTupleMap k i ∈ [x, m, z] := by
      intro i hi
      have hp := hperm i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [x, m, z]
    rcases hv with rfl | rfl | rfl
    · exact mem_of 0 (by simp)
    · exact mem_of 1 (by simp)
    · exact mem_of 2 (by simp)
  have hAC_ne : hA k ≠ hC k := hT_ne k 0 2
  have hBC_ne : hB k ≠ hC k := hT_ne k 1 2
  have havoid_of_two_not : ∀ {S : List (HVert k)} {p q r₀ : HVert k},
      (∀ v ∈ ([hA k, hB k, hC k] : List (HVert k)), v ∈ ([p, q, r₀] : List (HVert k))) →
      q ∉ S → r₀ ∉ S →
      ∀ e ∈ consecPairs S, e ≠ s(hA k, hC k) ∧ e ≠ s(hB k, hC k) := by
    intro S p q r₀ hsub hq hr₀ e he
    have hex : ∀ u w : HVert k, u ≠ w →
        u ∈ ([hA k, hB k, hC k] : List (HVert k)) →
        w ∈ ([hA k, hB k, hC k] : List (HVert k)) → e ≠ s(u, w) := by
      intro u w huw hu hw heq
      have hmem := mem_of_mem_consecPairs (heq ▸ he)
      have hu' := hsub u hu
      have hw' := hsub w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu' hw'
      rcases hu' with rfl | rfl | rfl
      · rcases hw' with rfl | rfl | rfl
        · exact huw rfl
        · exact hq hmem.2
        · exact hr₀ hmem.2
      · exact hq hmem.1
      · exact hr₀ hmem.1
    exact ⟨hex _ _ hAC_ne (by simp) (by simp), hex _ _ hBC_ne (by simp) (by simp)⟩
  rcases hseg with hseg1 | hseg2
  · have hnd_sp := List.nodup_append.mp
      (show ((l₁ ++ [x]) ++ (m :: z :: l₂)).Nodup by simpa using hseg1.2.2.2)
    have hm_not_l : m ∉ l₁ ++ [x] := fun hm ↦ hnd_sp.2.2 m hm m List.mem_cons_self rfl
    have hz_not_l : z ∉ l₁ ++ [x] := fun hz ↦
      hnd_sp.2.2 z hz z (List.mem_cons_of_mem m List.mem_cons_self) rfl
    have hx_not_r : x ∉ z :: l₂ := fun hx ↦
      hnd_sp.2.2 x (by simp) x (List.mem_cons_of_mem m hx) rfl
    have hm_not_r : m ∉ z :: l₂ := (List.nodup_cons.mp hnd_sp.2.1).1
    have havoid_l := havoid_of_two_not hABC_sub hm_not_l hz_not_l
    have havoid_r := havoid_of_two_not (p := z) (q := x) (r₀ := m)
      (fun v hv ↦ by have h := hABC_sub v hv; simp at h ⊢; tauto) hx_not_r hm_not_r
    refine ⟨l₁.map Sum.inl ++ r.map (locMap k) ++ l₂.map Sum.inl,
      replace_block hseg1 rfl rfl havoid_l havoid_r hR₀ hinl₀, ?_⟩
    rw [card_hVert_succ, ← hlen']
    simp only [List.length_append, List.length_map, hr_len]; omega
  · have hnd_sp := List.nodup_append.mp
      (show ((l₁ ++ [z]) ++ (m :: x :: l₂)).Nodup by simpa using hseg2.2.2.2)
    have hm_not_l : m ∉ l₁ ++ [z] := fun hm ↦ hnd_sp.2.2 m hm m List.mem_cons_self rfl
    have hx_not_l : x ∉ l₁ ++ [z] := fun hx ↦
      hnd_sp.2.2 x hx x (List.mem_cons_of_mem m List.mem_cons_self) rfl
    have hz_not_r : z ∉ x :: l₂ := fun hz ↦
      hnd_sp.2.2 z (by simp) z (List.mem_cons_of_mem m hz) rfl
    have hm_not_r : m ∉ x :: l₂ := (List.nodup_cons.mp hnd_sp.2.1).1
    have havoid_l := havoid_of_two_not (p := z) (q := m) (r₀ := x)
      (fun v hv ↦ by have h := hABC_sub v hv; simp at h ⊢; tauto) hm_not_l hx_not_l
    have havoid_r := havoid_of_two_not (p := x) (q := z) (r₀ := m)
      (fun v hv ↦ by have h := hABC_sub v hv; simp at h ⊢; tauto) hz_not_r hm_not_r
    refine ⟨l₁.map Sum.inl ++ (r.map (locMap k)).reverse ++ l₂.map Sum.inl,
      replace_block hseg2 rfl rfl havoid_l havoid_r hR₀.reverse (fun w hw ↦ ?_), ?_⟩
    · have hw' := hinl₀ w (List.mem_reverse.mp hw)
      simp at hw' ⊢; tauto
    · rw [card_hVert_succ, ← hlen']
      simp only [List.length_append, List.length_reverse, List.length_map, hr_len]; omega

lemma hamSeg_part1 {k : ℕ} (ih : (HGraph k).IsHamiltonianConnected)
    {u₀ v₀ : HVert k} (huv : u₀ ≠ v₀) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) (.inl u₀) (.inl v₀) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  obtain ⟨L, hseg, hlen⟩ := exists_hamSeg_of_ih ih huv
  by_cases hab : s(hA k, hB k) ∈ consecPairs L <;>
    by_cases hac : s(hA k, hC k) ∈ consecPairs L <;>
    by_cases hbc : s(hB k, hC k) ∈ consecPairs L
  · exact (not_triangle_consecPairs hseg.2.2.2 hab hbc hac (hT_ne k 0 2)).elim
  · have hac' : s(hC k, hA k) ∈ consecPairs L := by rwa [Sym2.eq_swap]
    have hab' : s(hB k, hA k) ∈ consecPairs L := by rwa [Sym2.eq_swap]
    obtain ⟨l₁, l₂, rfl | rfl⟩ := consecPairs_around_unique hseg.2.2.2 hac' hab' (hT_ne k 2 1)
    · exact part1_two_edges k 2 0 1 [2, 11, 9, 10, 12, 8, 7, 0, 1] 2 1
        (hseg := .inl (by simpa using hseg)) (hlen := .inl hlen)
    · exact part1_two_edges k 2 0 1 [2, 11, 9, 10, 12, 8, 7, 0, 1] 2 1
        (hseg := .inr (by simpa using hseg)) (hlen := .inr hlen)
  · have hbc' : s(hC k, hB k) ∈ consecPairs L := by rwa [Sym2.eq_swap]
    obtain ⟨l₁, l₂, rfl | rfl⟩ := consecPairs_around_unique hseg.2.2.2 hab hbc' (hT_ne k 0 2)
    · exact part1_two_edges k 0 1 2 [0, 1, 9, 11, 12, 10, 8, 7, 2] 0 2
        (hseg := .inl (by simpa using hseg)) (hlen := .inl hlen)
    · exact part1_two_edges k 0 1 2 [0, 1, 9, 11, 12, 10, 8, 7, 2] 0 2
        (hseg := .inr (by simpa using hseg)) (hlen := .inr hlen)
  · exact part1_one_edge k hseg hlen 0 1 [0, 7, 8, 10, 12, 11, 9, 1] 0 1
      (hmem := hab) (hother := fun e he _ ↦ ⟨fun h ↦ hac (h ▸ he), fun h ↦ hbc (h ▸ he)⟩)
  · obtain ⟨l₁, l₂, rfl | rfl⟩ := consecPairs_around_unique hseg.2.2.2 hbc hac (hT_ne k 1 0)
    · exact part1_two_edges k 1 2 0 [1, 9, 10, 8, 12, 11, 2, 7, 0] 1 0
        (hseg := .inl (by simpa using hseg)) (hlen := .inl hlen)
    · exact part1_two_edges k 1 2 0 [1, 9, 10, 8, 12, 11, 2, 7, 0] 1 0
        (hseg := .inr (by simpa using hseg)) (hlen := .inr hlen)
  · exact part1_one_edge k hseg hlen 0 2 [0, 7, 8, 12, 10, 9, 11, 2] 0 2
      (hmem := hac) (hother := fun e he hne ↦ ⟨hne, fun h ↦ hbc (h ▸ he)⟩)
  · exact part1_one_edge k hseg hlen 1 2 [1, 9, 11, 12, 10, 8, 7, 2] 1 2
      (hmem := hbc) (hother := fun e he hne ↦ ⟨fun h ↦ hac (h ▸ he), hne⟩)
  · rcases exists_triangle_edge_in_seg hseg hlen with h | h | h
    · exact (hab h).elim
    · exact (hac h).elim
    · exact (hbc h).elim

/-! ### 4. Part 2: `u = .inr y₀` and `v = .inl v₀` with `v₀ ∉ {a, b, c}` -/

private lemma part2_of_bac {k : ℕ} (y₀ : HExtVert) {v₀ : HVert k} {Q : List (HVert k)}
    (hseg : Seg (HGraph k) (hB k) v₀ (hB k :: hA k :: hC k :: Q))
    (hlen : (hB k :: hA k :: hC k :: Q).length = Fintype.card (HVert k)) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) (.inr y₀) (.inl v₀) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  have hsp : hB k :: hA k :: hC k :: Q = [hB k, hA k] ++ (hC k :: Q) ++ [] := by simp
  have hlast_cQ : (hC k :: Q).getLast? = some v₀ := by
    have h2 := hseg.2.1
    rwa [List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h2
  obtain ⟨hseg_cQ, hnot, hlen_sp⟩ := seg_extract_mid (hsp ▸ hseg) rfl hlast_cQ
  have hA_not : hA k ∉ hC k :: Q := hnot _ (by simp)
  have hB_not : hB k ∉ hC k :: Q := hnot _ (by simp)
  have hseg_cQ' : Seg (HGraph (k + 1)) (locMap k 2) (.inl v₀) ((hC k :: Q).map Sum.inl) :=
    hseg_cQ.inl_of_notMem_hAB hA_not hB_not
  have hforb : ∀ j ∈ ([0, 1] : List (Fin 7)), hTupleMap k j ∉ hC k :: Q := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> assumption
  have hlen_cQ :
      ((hC k :: Q).map (Sum.inl : HVert k → HVert (k + 1))).length + 8 =
        Fintype.card (HVert (k + 1)) := by
    rw [card_hVert_succ, ← hlen, List.length_map]
    simp only [List.length_cons] at hlen ⊢
  cases y₀
  · exact ⟨_, assemble_prefix k hseg_cQ' (fun _ h ↦ h) hforb
      [7, 0, 1, 9, 10, 8, 12, 11] 7, by simpa using hlen_cQ⟩
  · exact ⟨_, assemble_prefix k hseg_cQ' (fun _ h ↦ h) hforb
      [8, 10, 12, 11, 9, 1, 0, 7] 8, by simpa using hlen_cQ⟩
  · exact ⟨_, assemble_prefix k hseg_cQ' (fun _ h ↦ h) hforb
      [9, 1, 0, 7, 8, 10, 12, 11] 9, by simpa using hlen_cQ⟩
  · exact ⟨_, assemble_prefix k hseg_cQ' (fun _ h ↦ h) hforb
      [10, 9, 1, 0, 7, 8, 12, 11] 10, by simpa using hlen_cQ⟩
  · exact ⟨_, assemble_prefix k hseg_cQ' (fun _ h ↦ h) hforb
      [11, 12, 8, 10, 9, 1, 0, 7] 11, by simpa using hlen_cQ⟩
  · exact ⟨_, assemble_prefix k hseg_cQ' (fun _ h ↦ h) hforb
      [12, 10, 8, 7, 0, 1, 9, 11] 12, by simpa using hlen_cQ⟩

private lemma reroute_to_bac {k : ℕ} (y₀ : HExtVert) {v₀ x y : HVert k}
    {S₁ S₂ : List (HVert k)}
    (hS₁ : Seg (HGraph k) (hE k) x S₁) (hS₂ : Seg (HGraph k) y v₀ S₂)
    (hadj_xy : (HGraph k).Adj x y) (hdisj : ∀ z ∈ S₁, z ∉ S₂)
    (hnot₁ : ∀ z ∈ ([hB k, hA k, hC k, hD k] : List (HVert k)), z ∉ S₁)
    (hnot₂ : ∀ z ∈ ([hB k, hA k, hC k, hD k] : List (HVert k)), z ∉ S₂)
    (hlen : 4 + S₁.length + S₂.length = Fintype.card (HVert k)) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) (.inr y₀) (.inl v₀) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  have hbacd : Seg (HGraph k) (hB k) (hD k) [hB k, hA k, hC k, hD k] :=
    seg_hTuple k [1, 0, 2, 3] 1 3
  have hS₁₂ := hS₁.append hS₂ hadj_xy hdisj
  have hfull := hbacd.append hS₁₂ (hGraph_adj_hD_hE k) (fun z hz hz₁₂ ↦
    (List.mem_append.mp hz₁₂).elim (hnot₁ z hz) (hnot₂ z hz))
  exact part2_of_bac (Q := hD k :: (S₁ ++ S₂)) y₀ (by simpa using hfull)
    (by simp only [List.length_cons, List.length_append]; omega)

private lemma part2_of_bca_d {k : ℕ} (y₀ : HExtVert) {rest : List (HVert k)}
    (hseg : Seg (HGraph k) (hB k) (hD k) (hB k :: hC k :: hA k :: rest))
    (hlen : (hB k :: hC k :: hA k :: rest).length = Fintype.card (HVert k)) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) (.inr y₀) (.inl (hD k)) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  have hbe_not : s(hE k, hB k) ∉ consecPairs (hB k :: hC k :: hA k :: rest) := by
    rw [Sym2.eq_swap, head_unique_consecPair hseg.2.2.2]
    exact hT_ne k 4 2
  have hed_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hB_hE k).symm
    (hGraph_adj_hD_hE k).symm hbe_not (hT_ne k 4 1) (hT_ne k 4 3) (hT_ne k 1 3)
  have hlast_ar : (hA k :: rest).getLast? = some (hD k) := by
    have h2 := hseg.2.1
    rwa [List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h2
  obtain ⟨P_ae, hP_eq⟩ := exists_append_singleton_of_getLast? hlast_ar
  have hP_ne : P_ae ≠ [] := fun hnil ↦ by
    rw [hnil, List.nil_append, List.cons.injEq] at hP_eq
    exact (hT_ne k 0 3) hP_eq.1
  obtain ⟨w, hw⟩ := exists_getLast?_of_ne_nil hP_ne
  obtain ⟨p₀, hp₀⟩ := exists_append_singleton_of_getLast? hw
  have hL_eq : hB k :: hC k :: hA k :: rest = ([hB k, hC k] ++ p₀) ++ [w, hD k] := by
    rw [hP_eq, hp₀]; simp
  have hw_eq : w = hE k := ((last_unique_consecPair (hL_eq ▸ hseg.2.2.2)).mp
    (by rw [← hL_eq, Sym2.eq_swap]; exact hed_mem)).symm
  subst hw_eq
  have hP_head : P_ae.head? = some (hA k) := by
    have h1 : (P_ae ++ [hD k]).head? = some (hA k) := by rw [← hP_eq]; rfl
    rwa [List.head?_append_of_ne_nil _ hP_ne] at h1
  have hL_sp : hB k :: hC k :: hA k :: rest = [hB k, hC k] ++ P_ae ++ [hD k] := by
    rw [hP_eq]; simp
  obtain ⟨hseg_ae, hnot, hlen_sp⟩ := seg_extract_mid (hL_sp ▸ hseg) hP_head hw
  have hC_not : hC k ∉ P_ae := hnot _ (by simp)
  have hforb : ∀ j ∈ ([1, 2, 3] : List (Fin 7)), hTupleMap k j ∉ P_ae := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hnot _ (by simp)
    · exact hC_not
    · exact hnot _ (by simp)
  have hseg_ae' : Seg (HGraph (k + 1)) (locMap k 0) (locMap k 4) (P_ae.map Sum.inl) :=
    hseg_ae.inl_of_notMem_hC hC_not
  have hlen_ae : P_ae.length + 9 = Fintype.card (HVert (k + 1)) := by
    rw [card_hVert_succ, ← hlen, hL_sp, ← hlen_sp]
    simp only [List.length_cons, List.length_nil]; omega
  cases y₀
  · exact ⟨_, assemble_sandwich k hseg_ae' (fun _ h ↦ h) hforb
      [7, 2, 11, 12, 8, 10, 9, 1] [3] 7 3, by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega⟩
  · exact ⟨_, assemble_sandwich k hseg_ae' (fun _ h ↦ h) hforb
      [8, 7, 2, 11, 12, 10, 9, 1] [3] 8 3, by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega⟩
  · exact ⟨_, assemble_sandwich k hseg_ae'.reverse (fun _ h ↦ List.mem_reverse.mp h) hforb
      [9, 1] [7, 8, 10, 12, 11, 2, 3] 9 3, by
        simp only [List.length_append, List.length_reverse, List.length_map,
          List.length_cons, List.length_nil]
        omega⟩
  · exact ⟨_, assemble_sandwich k hseg_ae' (fun _ h ↦ h) hforb
      [10, 12, 8, 7, 2, 11, 9, 1] [3] 10 3, by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega⟩
  · exact ⟨_, assemble_sandwich k hseg_ae' (fun _ h ↦ h) hforb
      [11, 2, 7, 8, 12, 10, 9, 1] [3] 11 3, by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega⟩
  · exact ⟨_, assemble_sandwich k hseg_ae' (fun _ h ↦ h) hforb
      [12, 11, 2, 7, 8, 10, 9, 1] [3] 12 3, by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega⟩

private lemma assemble_double (k : ℕ) {s₀ s₁ : Fin 13} {v₀ : HVert k}
    {fgSeg : List (HVert (k + 1))} {P_fg P_ev : List (HVert k)}
    (hfg : Seg (HGraph (k + 1)) (locMap k s₀) (locMap k s₁) fgSeg)
    (hmem_fg : ∀ z ∈ fgSeg, z ∈ P_fg.map Sum.inl)
    (hev : Seg (HGraph (k + 1)) (locMap k 4) (.inl v₀) (P_ev.map Sum.inl))
    (hdisj_fgev : ∀ w ∈ P_fg, w ∉ P_ev)
    (hforb_fg : ∀ j ∈ ([0, 1, 2, 3] : List (Fin 7)), hTupleMap k j ∉ P_fg)
    (hforb_ev : ∀ j ∈ ([0, 1, 2, 3] : List (Fin 7)), hTupleMap k j ∉ P_ev)
    (pref mid : List (Fin 13)) (u m₀ : Fin 13)
    (hu : pref.head? = some u := by rfl)
    (hm₀ : mid.head? = some m₀ := by rfl)
    (hch_p : locChain (pref ++ [s₀]) = true := by decide)
    (hadj_sm : locAdj s₁ m₀ = true := by decide)
    (hch_m : locChain (mid ++ [4]) = true := by decide)
    (hnd : locNodup (pref ++ mid) = true := by decide)
    (hall : allowedInl (pref ++ mid) [0, 1, 2, 3] = true := by decide) :
    Seg (HGraph (k + 1)) (locMap k u) (.inl v₀)
      ((pref.map (locMap k) ++ fgSeg) ++ (mid.map (locMap k) ++ P_ev.map Sum.inl)) := by
  have hnd_pm := List.nodup_append.mp (locNodup_iff.mp hnd)
  have hall_p : allowedInl pref [0, 1, 2, 3] = true :=
    List.all_eq_true.mpr fun i hi ↦ List.all_eq_true.mp hall i (List.mem_append_left _ hi)
  have hall_m : allowedInl mid [0, 1, 2, 3] = true :=
    List.all_eq_true.mpr fun i hi ↦ List.all_eq_true.mp hall i (List.mem_append_right _ hi)
  have hleft := assemble_prefix k hfg hmem_fg hforb_fg pref u hu hch_p
    (locNodup_iff.mpr hnd_pm.1) hall_p
  have hright := assemble_prefix k hev (fun _ h ↦ h) hforb_ev mid m₀ hm₀ hch_m
    (locNodup_iff.mpr hnd_pm.2.1) hall_m
  have hdisj_p_ev := disjoint_locMap_inl k hforb_ev hall_p
  have hdisj_m_fg := disjoint_locMap_inl k hforb_fg hall_m
  refine hleft.append hright ((locMap_adj_iff k s₁ m₀).mpr hadj_sm) (fun z hz₁ hz₂ ↦ ?_)
  rcases List.mem_append.mp hz₁ with hzp | hzfg <;>
    rcases List.mem_append.mp hz₂ with hzm | hzev
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hzp
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hzm
    exact hnd_pm.2.2 i hi j hj (locMap_injective k heq.symm)
  · exact hdisj_p_ev z hzp hzev
  · exact hdisj_m_fg z hzm (hmem_fg z hzfg)
  · obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp (hmem_fg z hzfg)
    obtain ⟨w₂, hw₂, heq⟩ := List.mem_map.mp hzev
    exact hdisj_fgev w₁ hw₁ (Sum.inl.inj heq ▸ hw₂)

private lemma part2_of_bca_ne_d {k : ℕ} (y₀ : HExtVert) {v₀ : HVert k} {rest₂ : List (HVert k)}
    (hseg : Seg (HGraph k) (hB k) v₀ (hB k :: hC k :: hA k :: rest₂))
    (hlen : (hB k :: hC k :: hA k :: rest₂).length = Fintype.card (HVert k))
    (hvd : v₀ ≠ hD k) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) (.inr y₀) (.inl v₀) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  have hlen_ge : 16 ≤ (hB k :: hC k :: hA k :: rest₂).length := by rw [hlen, card_hVert]; omega
  rcases rest₂ with _ | ⟨u₃, rest₃⟩
  · simp at hlen_ge
  have hnd_b := List.nodup_cons.mp hseg.2.2.2
  have hnd_c := List.nodup_cons.mp hnd_b.2
  have hu₃_eq : u₃ = hF k := by
    rcases (hGraph_adj_hA_iff k u₃).mp hseg.2.2.1.2.2.1 with rfl | rfl | rfl
    · exact (hnd_b.1 (by simp)).elim
    · exact (hnd_c.1 (by simp)).elim
    · rfl
  subst hu₃_eq
  have hcd_not : s(hD k, hC k) ∉ consecPairs (hB k :: hC k :: hA k :: hF k :: rest₃) := by
    intro hcd
    rw [Sym2.eq_swap] at hcd
    obtain ⟨_, heq⟩ := next_of_prefix_consecPair (p := []) hseg.2.2.2 (hT_ne k 3 1) hcd
    exact (hT_ne k 0 3) (List.cons.inj heq).1
  have hde_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hC_hD k).symm
    (hGraph_adj_hD_hE k) hcd_not (hT_ne k 3 1) (Ne.symm hvd) (hT_ne k 2 4)
  have hdg_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hC_hD k).symm
    (hGraph_adj_hD_hG k) hcd_not (hT_ne k 3 1) (Ne.symm hvd) (hT_ne k 2 6)
  let M := hF k :: rest₃
  have hM_nd : M.Nodup := (List.nodup_cons.mp hnd_c.2).2
  have hd_drop : ∀ w, w ≠ hB k → w ≠ hC k → w ≠ hA k →
      s(w, hD k) ∈ consecPairs (hB k :: hC k :: hA k :: M) → s(w, hD k) ∈ consecPairs M :=
    fun w h1 h2 h3 hm ↦ mem_consecPairs_drop_prefix (p := [hB k, hC k, hA k])
      (fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨h1.symm, hT_ne k 1 3⟩
        · exact ⟨h2.symm, hT_ne k 2 3⟩
        · exact ⟨h3.symm, hT_ne k 0 3⟩) hm
  have hed_M : s(hE k, hD k) ∈ consecPairs M :=
    hd_drop (hE k) (hT_ne k 4 1) (hT_ne k 4 2) (hT_ne k 4 0)
      (by rwa [Sym2.eq_swap] at hde_mem)
  have hgd_M : s(hG k, hD k) ∈ consecPairs M :=
    hd_drop (hG k) (hT_ne k 6 1) (hT_ne k 6 2) (hT_ne k 6 0)
      (by rwa [Sym2.eq_swap] at hdg_mem)
  have hM_last : M.getLast? = some v₀ := by
    have h2 := hseg.2.1
    rwa [List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h2
  obtain ⟨m₁, m₂, hM_eq | hM_eq⟩ :=
    consecPairs_around_unique hM_nd hed_M hgd_M (hT_ne k 4 6)
  · -- Subcase `M = m₁ ++ e :: d :: g :: m₂`: reroute to Case 1
    let P_fe := m₁ ++ [hE k]
    let P_gv := hG k :: m₂
    have hM_sp : M = P_fe ++ [hD k] ++ P_gv := by simp [hM_eq, P_fe, P_gv]
    have hfe_head : P_fe.head? = some (hF k) := by
      have h1 : M.head? = some (hF k) := rfl
      rwa [hM_sp, List.append_assoc, List.head?_append_of_ne_nil _ (by simp [P_fe])] at h1
    have hgv_last : P_gv.getLast? = some v₀ := by
      rwa [hM_sp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hM_last
    have hL_sp1 : hB k :: hC k :: hA k :: M = [hB k, hC k, hA k] ++ P_fe ++ ([hD k] ++ P_gv) :=
      by simp [hM_sp]
    have hL_sp2 : hB k :: hC k :: hA k :: M =
        ([hB k, hC k, hA k] ++ P_fe ++ [hD k]) ++ P_gv ++ [] := by simp [hM_sp]
    obtain ⟨hseg_fe, hnot_fe, hlen1⟩ :=
      seg_extract_mid (s := hF k) (t := hE k) (hL_sp1 ▸ hseg) hfe_head (by simp [P_fe])
    obtain ⟨hseg_gv, hnot_gv, _⟩ := seg_extract_mid (hL_sp2 ▸ hseg) rfl hgv_last
    have hnd_a1 := List.nodup_append.mp (hL_sp1 ▸ hseg.2.2.2)
    have hdisj : ∀ z ∈ P_fe.reverse, z ∉ P_gv := fun z hz hzg ↦
      hnd_a1.2.2 z (List.mem_append_right _ (List.mem_reverse.mp hz))
        z (List.mem_cons_of_mem _ hzg) rfl
    have hnot1 : ∀ z ∈ ([hB k, hA k, hC k, hD k] : List (HVert k)), z ∉ P_fe.reverse :=
      fun z hz hzr ↦ hnot_fe z (by simp at hz ⊢; tauto) (List.mem_reverse.mp hzr)
    have hnot2 : ∀ z ∈ ([hB k, hA k, hC k, hD k] : List (HVert k)), z ∉ P_gv :=
      fun z hz hzg ↦ hnot_gv z (by simp at hz ⊢; tauto) hzg
    exact reroute_to_bac y₀ hseg_fe.reverse hseg_gv (hGraph_adj_hF_hG k) hdisj hnot1 hnot2
      (by have hlen' : ([hB k, hC k, hA k] ++ P_fe ++ ([hD k] ++ P_gv)).length =
            Fintype.card (HVert k) := by rw [← hL_sp1]; exact hlen
          rw [← hlen1] at hlen'
          simp only [List.length_cons, List.length_append, List.length_reverse,
            List.length_nil] at hlen' ⊢
          omega)
  · -- Subcase `M = m₁ ++ g :: d :: e :: m₂`
    let P_fg := m₁ ++ [hG k]
    let P_ev := hE k :: m₂
    have hM_sp : M = P_fg ++ [hD k] ++ P_ev := by simp [hM_eq, P_fg, P_ev]
    have hfg_head : P_fg.head? = some (hF k) := by
      have h1 : M.head? = some (hF k) := rfl
      rwa [hM_sp, List.append_assoc, List.head?_append_of_ne_nil _ (by simp [P_fg])] at h1
    have hev_last : P_ev.getLast? = some v₀ := by
      rwa [hM_sp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hM_last
    have hL_sp1 : hB k :: hC k :: hA k :: M = [hB k, hC k, hA k] ++ P_fg ++ ([hD k] ++ P_ev) :=
      by simp [hM_sp]
    have hL_sp2 : hB k :: hC k :: hA k :: M =
        ([hB k, hC k, hA k] ++ P_fg ++ [hD k]) ++ P_ev ++ [] := by simp [hM_sp]
    obtain ⟨hseg_fg, hnot_fg, hlen1⟩ :=
      seg_extract_mid (s := hF k) (t := hG k) (hL_sp1 ▸ hseg) hfg_head (by simp [P_fg])
    obtain ⟨hseg_ev, hnot_ev, _⟩ := seg_extract_mid (hL_sp2 ▸ hseg) rfl hev_last
    have hnd_a1 := List.nodup_append.mp (hL_sp1 ▸ hseg.2.2.2)
    have hdisj_fgev : ∀ w ∈ P_fg, w ∉ P_ev := fun w hw1 hw2 ↦
      hnd_a1.2.2 w (List.mem_append_right _ hw1) w (List.mem_cons_of_mem _ hw2) rfl
    have hforb_fg : ∀ j ∈ ([0, 1, 2, 3] : List (Fin 7)), hTupleMap k j ∉ P_fg := fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> exact hnot_fg _ (by simp)
    have hforb_ev : ∀ j ∈ ([0, 1, 2, 3] : List (Fin 7)), hTupleMap k j ∉ P_ev := fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> exact hnot_ev _ (by simp)
    have hfg' : Seg (HGraph (k + 1)) (locMap k 5) (locMap k 6) (P_fg.map Sum.inl) :=
      hseg_fg.inl_of_notMem_hC (hforb_fg 2 (by simp))
    have hev' : Seg (HGraph (k + 1)) (locMap k 4) (.inl v₀) (P_ev.map Sum.inl) :=
      hseg_ev.inl_of_notMem_hC (hforb_ev 2 (by simp))
    have hlen_sum : P_fg.length + P_ev.length + 10 = Fintype.card (HVert (k + 1)) := by
      have hlen' : ([hB k, hC k, hA k] ++ P_fg ++ ([hD k] ++ P_ev)).length =
          Fintype.card (HVert k) := by rw [← hL_sp1]; exact hlen
      rw [card_hVert_succ, ← hlen', ← hlen1]
      simp only [List.length_cons, List.length_append, List.length_nil, P_ev]; omega
    cases y₀
    · exact ⟨_, assemble_double k hfg' (fun _ h ↦ h) hev' hdisj_fgev hforb_fg hforb_ev
        [7, 0] [3, 2, 11, 12, 8, 10, 9, 1] 7 3, by
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
          omega⟩
    · exact ⟨_, assemble_double k hfg' (fun _ h ↦ h) hev' hdisj_fgev hforb_fg hforb_ev
        [8, 7, 0] [3, 2, 11, 12, 10, 9, 1] 8 3, by
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
          omega⟩
    · exact ⟨_, assemble_double k hfg'.reverse (fun _ h ↦ List.mem_reverse.mp h)
        hev' hdisj_fgev hforb_fg hforb_ev
        [9, 11, 12, 10, 8, 7, 2, 3] [0, 1] 9 0, by
          simp only [List.length_append, List.length_reverse, List.length_map,
            List.length_cons, List.length_nil]
          omega⟩
    · exact ⟨_, assemble_double k hfg'.reverse (fun _ h ↦ List.mem_reverse.mp h)
        hev' hdisj_fgev hforb_fg hforb_ev
        [10, 9, 11, 12, 8, 7, 2, 3] [0, 1] 10 0, by
          simp only [List.length_append, List.length_reverse, List.length_map,
            List.length_cons, List.length_nil]
          omega⟩
    · exact ⟨_, assemble_double k hfg'.reverse (fun _ h ↦ List.mem_reverse.mp h)
        hev' hdisj_fgev hforb_fg hforb_ev
        [11, 9, 10, 12, 8, 7, 2, 3] [0, 1] 11 0, by
          simp only [List.length_append, List.length_reverse, List.length_map,
            List.length_cons, List.length_nil]
          omega⟩
    · exact ⟨_, assemble_double k hfg'.reverse (fun _ h ↦ List.mem_reverse.mp h)
        hev' hdisj_fgev hforb_fg hforb_ev
        [12, 11, 9, 10, 8, 7, 2, 3] [0, 1] 12 0, by
          simp only [List.length_append, List.length_reverse, List.length_map,
            List.length_cons, List.length_nil]
          omega⟩

private lemma part2_of_be {k : ℕ} (y₀ : HExtVert) {v₀ : HVert k} {rest₁ : List (HVert k)}
    (hseg : Seg (HGraph k) (hB k) v₀ (hB k :: hE k :: rest₁))
    (hlen : (hB k :: hE k :: rest₁).length = Fintype.card (HVert k))
    (hvA : v₀ ≠ hA k) (hvC : v₀ ≠ hC k)
    (hac_mem : s(hA k, hC k) ∈ consecPairs (hB k :: hE k :: rest₁)) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) (.inr y₀) (.inl v₀) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  have hab_not : s(hA k, hB k) ∉ consecPairs (hB k :: hE k :: rest₁) := by
    rw [Sym2.eq_swap, head_unique_consecPair hseg.2.2.2]; exact hT_ne k 0 4
  have hcb_not : s(hC k, hB k) ∉ consecPairs (hB k :: hE k :: rest₁) := by
    rw [Sym2.eq_swap, head_unique_consecPair hseg.2.2.2]; exact hT_ne k 2 4
  have haf_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hB k)
    (hGraph_adj_hA_hF k) hab_not (hT_ne k 0 1) hvA.symm (hT_ne k 1 5)
  have hcd_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hB_hC k).symm
    (hGraph_adj_hC_hD k) hcb_not (hT_ne k 2 1) hvC.symm (hT_ne k 1 3)
  let M := hE k :: rest₁
  have hM_nd : M.Nodup := (List.nodup_cons.mp hseg.2.2.2).2
  have hM_last : M.getLast? = some v₀ := by
    have h2 := hseg.2.1; rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h2
  have hmem_M : ∀ x y : HVert k, x ≠ hB k → y ≠ hB k →
      s(x, y) ∈ consecPairs (hB k :: M) → s(x, y) ∈ consecPairs M :=
    fun x y hx hy hm ↦ mem_consecPairs_drop_prefix (p := [hB k])
      (fun a ha ↦ by simp only [List.mem_singleton] at ha; subst ha; exact ⟨hx.symm, hy.symm⟩) hm
  have hfa_M : s(hF k, hA k) ∈ consecPairs M :=
    hmem_M (hF k) (hA k) (hT_ne k 5 1) (hT_ne k 0 1) (by rwa [Sym2.eq_swap] at haf_mem)
  have hca_M : s(hC k, hA k) ∈ consecPairs M :=
    hmem_M (hC k) (hA k) (hT_ne k 2 1) (hT_ne k 0 1) (by rwa [Sym2.eq_swap] at hac_mem)
  have hcd_M : s(hC k, hD k) ∈ consecPairs M :=
    hmem_M (hC k) (hD k) (hT_ne k 2 1) (hT_ne k 3 1) hcd_mem
  have hblock : (∃ m₁ m₂, M = m₁ ++ hF k :: hA k :: hC k :: hD k :: m₂) ∨
      (∃ m₁ m₂, M = m₁ ++ hD k :: hC k :: hA k :: hF k :: m₂) := by
    obtain ⟨m₁, m₂, hM_eq | hM_eq⟩ := consecPairs_around_unique hM_nd hfa_M hca_M (hT_ne k 5 2)
    · have hsp : M = (m₁ ++ [hF k]) ++ hA k :: hC k :: m₂ := by simp [hM_eq]
      obtain ⟨m₂', rfl⟩ := next_of_prefix_consecPair (hsp ▸ hM_nd) (hT_ne k 3 0) (hsp ▸ hcd_M)
      exact .inl ⟨m₁, m₂', hM_eq⟩
    · have hsp : M = m₁ ++ hC k :: hA k :: (hF k :: m₂) := by simp [hM_eq]
      obtain ⟨m₁', rfl⟩ := prev_of_suffix_consecPair (hsp ▸ hM_nd) (hT_ne k 3 0) (hsp ▸ hcd_M)
      exact .inr ⟨m₁', m₂, by simp [hM_eq]⟩
  by_cases hvd : v₀ = hD k
  · subst hvd
    rcases hblock with ⟨m₁, m₂, hM_eq⟩ | ⟨m₁, m₂, hM_eq⟩
    · have hm₂ : m₂ = [] := nil_of_mem_prefix_getLast? (x := hD k)
        (show ((m₁ ++ [hF k, hA k, hC k, hD k]) ++ m₂).Nodup by simpa using hM_eq ▸ hM_nd)
        (by simp) (by simpa [← hM_eq] using hM_last)
      subst hm₂
      have hm₁_ne : m₁ ≠ [] := fun hnil ↦ by
        rw [hnil, List.nil_append, List.cons.injEq] at hM_eq
        exact (hT_ne k 4 5) hM_eq.1
      have hL_eq : hB k :: M = ((hB k :: m₁) ++ [hF k, hA k]) ++ [hC k, hD k] := by simp [hM_eq]
      have hgd_not : s(hG k, hD k) ∉ consecPairs (hB k :: M) := by
        rw [hL_eq, Sym2.eq_swap, last_unique_consecPair (hL_eq ▸ hseg.2.2.2)]
        exact hT_ne k 6 2
      have hgf_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hD_hG k).symm
        (hGraph_adj_hF_hG k).symm hgd_not (hT_ne k 6 1) (hT_ne k 6 3) (hT_ne k 3 5)
      have hL_sp : hB k :: M = (hB k :: m₁) ++ hF k :: hA k :: [hC k, hD k] := by simp [hM_eq]
      obtain ⟨init', hinit'⟩ := prev_of_suffix_consecPair (hL_sp ▸ hseg.2.2.2) (hT_ne k 6 0)
        (by change s(hF k, hG k) ∈ consecPairs (hB k :: m₁ ++ [hF k, hA k, hC k, hD k])
            rwa [← hL_sp, Sym2.eq_swap])
      rw [hTupleMap_six] at hinit'
      have hm₁_last : m₁.getLast? = some (hG k) := by
        have h1 : (hB k :: m₁).getLast? = some (hG k) := by rw [hinit']; simp
        rwa [List.getLast?_cons_of_ne_nil hm₁_ne] at h1
      have hm₁_head : m₁.head? = some (hE k) := by
        have h1 : M.head? = some (hE k) := rfl
        rwa [hM_eq, List.head?_append_of_ne_nil _ hm₁_ne] at h1
      have hL_mid : hB k :: M = [hB k] ++ m₁ ++ [hF k, hA k, hC k, hD k] := by simp [hM_eq]
      obtain ⟨hseg_eg, hnot_eg, hlen1⟩ :=
        seg_extract_mid (s := hE k) (t := hG k) (hL_mid ▸ hseg) hm₁_head hm₁_last
      have hbcaf : Seg (HGraph k) (hB k) (hF k) [hB k, hC k, hA k, hF k] :=
        seg_hTuple k [1, 2, 0, 5] 1 5
      have hseg_d : Seg (HGraph k) (hD k) (hD k) [hD k] :=
        ⟨rfl, rfl, trivial, List.nodup_singleton _⟩
      have h12 := hbcaf.append hseg_eg.reverse (hGraph_adj_hF_hG k) fun z hz hzeg ↦
        hnot_eg z (by simp at hz ⊢; tauto) (List.mem_reverse.mp hzeg)
      have hfull := h12.append hseg_d (hGraph_adj_hD_hE k).symm fun z hz hzd ↦ by
        simp only [List.mem_singleton] at hzd; subst hzd
        rcases List.mem_append.mp hz with hzl | hzr
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzl
          rcases hzl with h | h | h | h
          exacts [(hT_ne k 3 1) h, (hT_ne k 3 2) h, (hT_ne k 3 0) h, (hT_ne k 3 5) h]
        · exact hnot_eg _ (by simp) (List.mem_reverse.mp hzr)
      exact part2_of_bca_d (rest := hF k :: (m₁.reverse ++ [hD k])) y₀
        (by simpa using hfull) (by
          rw [← hL_mid, hlen] at hlen1
          simp only [List.length_cons, List.length_append, List.length_reverse,
            List.length_nil] at hlen1 ⊢
          omega)
    · exact absurd (nil_of_mem_prefix_getLast? (x := hD k)
        (show ((m₁ ++ [hD k]) ++ (hC k :: hA k :: hF k :: m₂)).Nodup by
          simpa using hM_eq ▸ hM_nd)
        (by simp) (by simpa [← hM_eq] using hM_last)) (List.cons_ne_nil _ _)
  · -- `v₀ ≠ d` in Case 3
    rcases hblock with ⟨m₁, m₂, hM_eq⟩ | ⟨m₁, m₂, hM_eq⟩
    · rcases m₂ with _ | ⟨w, m₂'⟩
      · rw [hM_eq] at hM_last
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_cons_of_ne_nil (by simp : [hA k, hC k, hD k] ≠ []),
          List.getLast?_cons_of_ne_nil (by simp : [hC k, hD k] ≠ []),
          List.getLast?_cons_of_ne_nil (by simp : [hD k] ≠ []),
          List.getLast?_singleton, Option.some.injEq] at hM_last
        exact (hvd hM_last.symm).elim
      · have hm₁_ne : m₁ ≠ [] := fun hnil ↦ by
          rw [hnil, List.nil_append, List.cons.injEq] at hM_eq
          exact (hT_ne k 4 5) hM_eq.1
        have hm₁_head : m₁.head? = some (hE k) := by
          have h1 : M.head? = some (hE k) := rfl
          rwa [hM_eq, List.head?_append_of_ne_nil _ hm₁_ne] at h1
        have hdw_sp : hB k :: M =
            (hB k :: m₁ ++ [hF k, hA k, hC k]) ++ [hD k, w] ++ m₂' := by simp [hM_eq]
        have hadj_dw : (HGraph k).Adj (hD k) w := (hdw_sp ▸ hseg.2.2.1).of_sublist.1
        have hnd_m := List.nodup_append.mp (hM_eq ▸ hM_nd)
        have hw_eq : w = hG k := by
          rcases (hGraph_adj_hD_iff k w).mp hadj_dw with rfl | rfl | rfl
          · exact ((List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
              hnd_m.2.1).2).2).1 (by simp)).elim
          · obtain ⟨t', ht'⟩ := exists_cons_of_head? hm₁_head
            exact (hnd_m.2.2 (hE k) (ht' ▸ List.mem_cons_self) (hE k) (by simp) rfl).elim
          · rfl
        subst hw_eq
        let P_ef := m₁ ++ [hF k]
        let P_gv := hG k :: m₂'
        have hL_sp1 : hB k :: M = [hB k] ++ P_ef ++ ([hA k, hC k, hD k] ++ P_gv) := by
          simp [hM_eq, P_ef, P_gv]
        have hL_sp2 : hB k :: M =
            ([hB k] ++ P_ef ++ [hA k, hC k, hD k]) ++ P_gv ++ [] := by simp [hM_eq, P_ef, P_gv]
        have hef_head : P_ef.head? = some (hE k) := by
          rwa [List.head?_append_of_ne_nil _ hm₁_ne]
        have hgv_last : P_gv.getLast? = some v₀ := by
          have h := hM_last
          rwa [hM_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_cons_of_ne_nil (by simp),
            List.getLast?_cons_of_ne_nil (by simp),
            List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h
        obtain ⟨hseg_ef, hnot_ef, hlen1⟩ :=
          seg_extract_mid (s := hE k) (t := hF k) (hL_sp1 ▸ hseg) hef_head (by simp [P_ef])
        obtain ⟨hseg_gv, hnot_gv, _⟩ := seg_extract_mid (hL_sp2 ▸ hseg) rfl hgv_last
        have hnd_a1 := List.nodup_append.mp (hL_sp1 ▸ hseg.2.2.2)
        have hdisj : ∀ z ∈ P_ef, z ∉ P_gv := fun z hz1 hz2 ↦
          hnd_a1.2.2 z (List.mem_append_right _ hz1) z (by simp [hz2]) rfl
        have hnot1 : ∀ z ∈ ([hB k, hA k, hC k, hD k] : List (HVert k)), z ∉ P_ef :=
          fun z hz hze ↦ hnot_ef z (by simp at hz ⊢; tauto) hze
        have hnot2 : ∀ z ∈ ([hB k, hA k, hC k, hD k] : List (HVert k)), z ∉ P_gv :=
          fun z hz hzg ↦ hnot_gv z (by simp at hz ⊢; tauto) hzg
        exact reroute_to_bac y₀ hseg_ef hseg_gv (hGraph_adj_hF_hG k) hdisj hnot1 hnot2
          (by rw [← hL_sp1, hlen] at hlen1
              simp only [List.length_cons, List.length_append, List.length_nil] at hlen1 ⊢
              omega)
    · have hm₁_ne : m₁ ≠ [] := fun hnil ↦ by
        rw [hnil, List.nil_append, List.cons.injEq] at hM_eq
        exact (hT_ne k 4 3) hM_eq.1
      have hm₁_head : m₁.head? = some (hE k) := by
        have h1 : M.head? = some (hE k) := rfl
        rwa [hM_eq, List.head?_append_of_ne_nil _ hm₁_ne] at h1
      obtain ⟨w, hw⟩ := exists_getLast?_of_ne_nil hm₁_ne
      obtain ⟨m₀, hm₀⟩ := exists_append_singleton_of_getLast? hw
      have hwd_sp : hB k :: M =
          (hB k :: m₀) ++ [w, hD k] ++ (hC k :: hA k :: hF k :: m₂) := by simp [hM_eq, hm₀]
      have hadj_dw : (HGraph k).Adj (hD k) w := ((hwd_sp ▸ hseg.2.2.1).of_sublist.1).symm
      have hnd_m := List.nodup_append.mp (hM_eq ▸ hM_nd)
      rcases (hGraph_adj_hD_iff k w).mp hadj_dw with rfl | rfl | rfl
      · exact (hnd_m.2.2 (hC k) (by simp [hm₀]) (hC k) (by simp) rfl).elim
      · -- `w = e`: `m₀ = []`, so `L = b :: e :: d :: c :: P_av`
        rcases m₀ with _ | ⟨z₀, m₀'⟩
        · let P_av := hA k :: hF k :: m₂
          have hL_eq : hB k :: M = [hB k, hE k, hD k, hC k] ++ P_av ++ [] := by
            simp [hM_eq, hm₀, P_av]
          have hav_last : P_av.getLast? = some v₀ := by
            have h := hM_last
            rw [hM_eq, hm₀, List.nil_append, List.singleton_append,
              List.getLast?_cons_of_ne_nil (by simp),
              List.getLast?_cons_of_ne_nil (by simp),
              List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h
            exact h
          obtain ⟨hseg_av, hnot_av, hlen1⟩ := seg_extract_mid (hL_eq ▸ hseg) rfl hav_last
          have hforb : ∀ j ∈ ([1, 2, 3, 4] : List (Fin 7)), hTupleMap k j ∉ P_av := fun j hj ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl | rfl <;> exact hnot_av _ (by simp)
          have hav' : Seg (HGraph (k + 1)) (locMap k 0) (.inl v₀) (P_av.map Sum.inl) :=
            hseg_av.inl_of_notMem_hC (hforb 2 (by simp))
          have hlen_av :
              (P_av.map (Sum.inl : HVert k → HVert (k + 1))).length + 10 =
                Fintype.card (HVert (k + 1)) := by
            rw [card_hVert_succ, ← hlen, show hB k :: hE k :: rest₁ = hB k :: M from rfl,
              hL_eq, ← hlen1]
            simp only [List.length_map, List.length_cons, List.length_nil] at hlen1 ⊢; omega
          cases y₀
          · exact ⟨_, assemble_prefix k hav' (fun _ h ↦ h) hforb
              [7, 8, 12, 10, 9, 11, 2, 3, 4, 1] 7, by simpa using hlen_av⟩
          · exact ⟨_, assemble_prefix k hav' (fun _ h ↦ h) hforb
              [8, 10, 12, 11, 9, 1, 4, 3, 2, 7] 8, by simpa using hlen_av⟩
          · exact ⟨_, assemble_prefix k hav' (fun _ h ↦ h) hforb
              [9, 11, 12, 10, 8, 7, 2, 3, 4, 1] 9, by simpa using hlen_av⟩
          · exact ⟨_, assemble_prefix k hav' (fun _ h ↦ h) hforb
              [10, 8, 12, 11, 9, 1, 4, 3, 2, 7] 10, by simpa using hlen_av⟩
          · exact ⟨_, assemble_prefix k hav' (fun _ h ↦ h) hforb
              [11, 2, 3, 4, 1, 9, 10, 12, 8, 7] 11, by simpa using hlen_av⟩
          · exact ⟨_, assemble_prefix k hav' (fun _ h ↦ h) hforb
              [12, 11, 2, 3, 4, 1, 9, 10, 8, 7] 12, by simpa using hlen_av⟩
        · have hz₀ : z₀ = hE k := by
            rw [hm₀, List.cons_append, List.head?_cons, Option.some.injEq] at hm₁_head
            exact hm₁_head
          subst hz₀
          exact ((List.nodup_cons.mp (hm₀ ▸ hnd_m.1)).1 (by simp)).elim
      · -- `w = g`: reroute `[b, a, c, d] ++ m₁ ++ (f :: m₂)` to Case 1
        let P_fv := hF k :: m₂
        have hL_sp1 : hB k :: M = [hB k] ++ m₁ ++ ([hD k, hC k, hA k] ++ P_fv) := by
          simp [hM_eq, P_fv]
        have hL_sp2 : hB k :: M =
            ([hB k] ++ m₁ ++ [hD k, hC k, hA k]) ++ P_fv ++ [] := by simp [hM_eq, P_fv]
        have hfv_last : P_fv.getLast? = some v₀ := by
          have h := hM_last
          rwa [hM_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_cons_of_ne_nil (by simp),
            List.getLast?_cons_of_ne_nil (by simp),
            List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h
        obtain ⟨hseg_eg, hnot_eg, hlen1⟩ := seg_extract_mid (hL_sp1 ▸ hseg) hm₁_head hw
        obtain ⟨hseg_fv, hnot_fv, _⟩ := seg_extract_mid (hL_sp2 ▸ hseg) rfl hfv_last
        have hnd_a1 := List.nodup_append.mp (hL_sp1 ▸ hseg.2.2.2)
        have hdisj : ∀ z ∈ m₁, z ∉ P_fv := fun z hz1 hz2 ↦
          hnd_a1.2.2 z (List.mem_append_right _ hz1) z (by simp [hz2]) rfl
        have hnot1 : ∀ z ∈ ([hB k, hA k, hC k, hD k] : List (HVert k)), z ∉ m₁ := fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> exact hnot_eg _ (by simp)
        have hnot2 : ∀ z ∈ ([hB k, hA k, hC k, hD k] : List (HVert k)), z ∉ P_fv := fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> exact hnot_fv _ (by simp)
        exact reroute_to_bac y₀ hseg_eg hseg_fv (hGraph_adj_hF_hG k).symm hdisj hnot1 hnot2
          (by rw [← hL_sp1, hlen] at hlen1
              simp only [List.length_cons, List.length_append, List.length_nil] at hlen1 ⊢
              omega)

lemma hamSeg_part2 {k : ℕ} (ih : (HGraph k).IsHamiltonianConnected)
    (y₀ : HExtVert) {v₀ : HVert k}
    (hvA : v₀ ≠ hA k) (hvB : v₀ ≠ hB k) (hvC : v₀ ≠ hC k) :
    ∃ L' : List (HVert (k + 1)), Seg (HGraph (k + 1)) (.inr y₀) (.inl v₀) L' ∧
      L'.length = Fintype.card (HVert (k + 1)) := by
  obtain ⟨L, hseg, hlen⟩ := exists_hamSeg_of_ih ih hvB.symm
  have hlen_ge : 16 ≤ L.length := by rw [hlen, card_hVert]; omega
  obtain ⟨tail₀, hL₀⟩ := exists_cons_of_head? hseg.1
  rcases tail₀ with _ | ⟨u₁, rest₁⟩
  · rw [hL₀] at hlen_ge; simp at hlen_ge
  rw [hL₀] at hseg hlen hlen_ge
  have hac_mem : s(hA k, hC k) ∈ consecPairs (hB k :: u₁ :: rest₁) := by
    by_contra hac_not
    have hab_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hC k)
      (hGraph_adj_hA_hB k) hac_not (hT_ne k 0 1) hvA.symm (hT_ne k 2 1)
    have hcb_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hC k).symm
      (hGraph_adj_hB_hC k).symm (by rwa [Sym2.eq_swap]) (hT_ne k 2 1) hvC.symm (hT_ne k 0 1)
    rw [Sym2.eq_swap] at hab_mem hcb_mem
    rw [head_unique_consecPair hseg.2.2.2] at hab_mem hcb_mem
    exact (hT_ne k 0 2) (hab_mem.trans hcb_mem.symm)
  rcases (hGraph_adj_hB_iff k u₁).mp hseg.2.2.1.1 with rfl | rfl | rfl
  · -- Case 1: L starts with `b :: a`
    have hsp : hB k :: hA k :: rest₁ = [] ++ hB k :: hA k :: rest₁ := rfl
    obtain ⟨Q, rfl⟩ := next_of_prefix_consecPair (hsp ▸ hseg.2.2.2) (hT_ne k 2 1) hac_mem
    exact part2_of_bac y₀ hseg hlen
  · -- Case 2: L starts with `b :: c`
    have hca_mem : s(hC k, hA k) ∈ consecPairs ([] ++ hB k :: hC k :: rest₁) := by
      rwa [Sym2.eq_swap]
    obtain ⟨rest₂, rfl⟩ := next_of_prefix_consecPair hseg.2.2.2 (hT_ne k 0 1) hca_mem
    by_cases hvd : v₀ = hD k
    · subst hvd
      exact part2_of_bca_d y₀ hseg hlen
    · exact part2_of_bca_ne_d y₀ hseg hlen hvd
  · -- Case 3: L starts with `b :: e`
    exact part2_of_be y₀ hseg hlen hvA hvC hac_mem


end Papers.arxiv_2506_09667.PlanarHam
