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
# Lemma 2 Inductive Step: Outer-Segment Extraction for Part 3 (`arXiv:2506.09667`)

This helper module constructs the three spanning exterior segments `P_ge`, `P_fe`, and `P_gf`
in `HGraph k` avoiding `{a, b, c, d, f}`, `{a, b, c, d, g}`, and `{a, b, c, d, e}`, respectively,
used in Part 3 of the inductive step for Lemma 2.

## Main declarations

* `Papers.arxiv_2506_09667.PlanarHam.seg_outer_ge`
* `Papers.arxiv_2506_09667.PlanarHam.seg_outer_fe`
* `Papers.arxiv_2506_09667.PlanarHam.seg_outer_gf`

## Source correspondence

* Section 2.1, proof of Lemma 2, Case 3 (`\label{lem:HamConnH}`, `revision.tex:461-530`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09667.PlanarHam

open Finset Function SimpleGraph

/-! ### 5. Part 3: Both Endpoints in `{a, a', a'', b, b', b'', c, c', c''}` -/

private lemma next_of_prefix' {α : Type*} {p rest : List α} {prev cur nxt : α}
    (hnd : (p ++ prev :: cur :: rest).Nodup)
    (hmem : s(cur, nxt) ∈ consecPairs (p ++ prev :: cur :: rest))
    (hne : nxt ≠ prev) : ∃ rest', rest = nxt :: rest' :=
  next_of_prefix_consecPair hnd hne hmem

private lemma prev_of_suffix' {α : Type*} {init s : List α} {prv cur next : α}
    (hnd : (init ++ cur :: next :: s).Nodup)
    (hmem : s(cur, prv) ∈ consecPairs (init ++ cur :: next :: s))
    (hne : prv ≠ next) : ∃ init', init = init' ++ [prv] :=
  prev_of_suffix_consecPair hnd hne hmem

private lemma list_end_at_of_getLast? {α : Type*} {p q : List α} {v : α}
    (hlast : (p ++ q).getLast? = some v) (hq : q ≠ []) : q.getLast? = some v := by
  rwa [List.getLast?_append_of_ne_nil _ hq] at hlast

lemma seg_outer_ge {k : ℕ} (ih : (HGraph k).IsHamiltonianConnected) :
    ∃ P : List (HVert k), Seg (HGraph k) (hG k) (hE k) P ∧
      P.length + 5 = Fintype.card (HVert k) ∧
      ∀ j ∈ ([0, 1, 2, 3, 5] : List (Fin 7)), hTupleMap k j ∉ P := by
  obtain ⟨L, hseg, hlen⟩ := exists_hamSeg_of_ih ih (u := hF k) (w := hD k) (hT_ne k 5 3)
  have hlen_ge : 16 ≤ L.length := by rw [hlen, card_hVert]; omega
  obtain ⟨tail₀, hL₀⟩ := exists_cons_of_head? hseg.1
  rcases tail₀ with _ | ⟨u₁, rest₁⟩
  · rw [hL₀] at hlen_ge; simp at hlen_ge
  rw [hL₀] at hseg hlen hlen_ge
  have hA_int : hA k ≠ hF k ∧ hA k ≠ hD k := ⟨hT_ne k 0 5, hT_ne k 0 3⟩
  have hB_int : hB k ≠ hF k ∧ hB k ≠ hD k := ⟨hT_ne k 1 5, hT_ne k 1 3⟩
  have hC_int : hC k ≠ hF k ∧ hC k ≠ hD k := ⟨hT_ne k 2 5, hT_ne k 2 3⟩
  have hbe_mem : s(hB k, hE k) ∈ consecPairs (hF k :: u₁ :: rest₁) := by
    by_contra hbe
    have hba := hGraph_force_consecPair hseg hlen (hGraph_adj_hB_hE k)
      (hGraph_adj_hA_hB k).symm hbe hB_int.1 hB_int.2 (hT_ne k 4 0)
    have hbc := hGraph_force_consecPair hseg hlen (hGraph_adj_hB_hE k)
      (hGraph_adj_hB_hC k) hbe hB_int.1 hB_int.2 (hT_ne k 4 2)
    have haf : s(hA k, hF k) ∈ consecPairs (hF k :: u₁ :: rest₁) := by
      by_contra haf
      have hac := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hF k)
        (hGraph_adj_hA_hC k) haf hA_int.1 hA_int.2 (hT_ne k 5 2)
      exact not_triangle_consecPairs hseg.2.2.2 (by rwa [Sym2.eq_swap] at hba) hbc hac (hT_ne k 0 2)
    have hcd : s(hC k, hD k) ∈ consecPairs (hF k :: u₁ :: rest₁) := by
      by_contra hcd
      have hca := hGraph_force_consecPair hseg hlen (hGraph_adj_hC_hD k)
        (hGraph_adj_hA_hC k).symm hcd hC_int.1 hC_int.2 (hT_ne k 3 0)
      rw [Sym2.eq_swap] at hba hca
      exact not_triangle_consecPairs hseg.2.2.2 hba hbc hca (hT_ne k 0 2)
    obtain ⟨m₁, m₂, hL | hL⟩ := consecPairs_around_unique hseg.2.2.2
        (by rwa [Sym2.eq_swap] at hba) (by rwa [Sym2.eq_swap] at hbc) (hT_ne k 0 2)
    · simp only [hTupleMap_zero, hTupleMap_two] at hL
      have hu₁ := (head_unique_consecPair hseg.2.2.2).mp (by rwa [Sym2.eq_swap] at haf)
      subst hu₁
      have hm₁ : m₁ = [hF k] := eq_singleton_of_head_consecPair hL hseg.2.2.2
        (by rwa [Sym2.eq_swap] at haf)
      subst hm₁
      have hsp : hF k :: hA k :: rest₁ = [hF k, hA k] ++ hB k :: hC k :: m₂ := by simpa using hL
      obtain ⟨m₂', rfl⟩ := next_of_prefix' (hsp ▸ hseg.2.2.2) (hsp ▸ hcd) (hT_ne k 3 1)
      have hL' : hF k :: hA k :: rest₁ = [hF k, hA k, hB k, hC k, hD k] ++ m₂' := by
        simpa using hL
      have hm₂' : m₂' = [] := nil_of_mem_prefix_getLast? (x := hD k)
        (hL' ▸ hseg.2.2.2) (by simp) (hL' ▸ hseg.2.1)
      subst hm₂'
      have h := congrArg List.length hL'
      simp only [List.length_cons, List.length_append, List.length_nil] at h hlen_ge
      omega
    · simp only [hTupleMap_zero, hTupleMap_two] at hL
      have hm₂ := eq_singleton_of_last_consecPair (by simpa using hL) hseg.2.2.2 hseg.2.1
        (by rwa [Sym2.eq_swap] at hcd)
      simp at hm₂
  have hex_split : (s(hA k, hF k) ∉ consecPairs (hF k :: u₁ :: rest₁) ∧
      s(hC k, hD k) ∈ consecPairs (hF k :: u₁ :: rest₁)) ∨
      (s(hA k, hF k) ∈ consecPairs (hF k :: u₁ :: rest₁) ∧
      s(hC k, hD k) ∉ consecPairs (hF k :: u₁ :: rest₁)) := by
    by_cases haf : s(hA k, hF k) ∈ consecPairs (hF k :: u₁ :: rest₁) <;>
      by_cases hcd : s(hC k, hD k) ∈ consecPairs (hF k :: u₁ :: rest₁)
    · exfalso
      have hu₁ := (head_unique_consecPair hseg.2.2.2).mp (by rwa [Sym2.eq_swap] at haf)
      subst hu₁
      rcases rest₁ with _ | ⟨u₂, rest₂⟩
      · simp at hlen_ge
      rcases (hGraph_adj_hA_iff k u₂).mp hseg.2.2.1.2.1 with rfl | rfl | rfl
      · have hca_not := not_mem_consecPairs_of_degree2_at hseg.2.2.2 List.mem_cons_self
          (by rw [Sym2.eq_swap]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (hT_ne k 5 1) (hT_ne k 2 5) (hT_ne k 2 1)
        have hcb_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hC k).symm
          (hGraph_adj_hB_hC k).symm hca_not hC_int.1 hC_int.2 (hT_ne k 0 1)
        obtain ⟨r₃, rfl⟩ := next_of_prefix' (p := [hF k]) hseg.2.2.2
          (by rwa [Sym2.eq_swap] at hcb_mem) (hT_ne k 2 0)
        obtain ⟨r₄, rfl⟩ := next_of_prefix' (p := [hF k, hA k]) hseg.2.2.2 hcd (hT_ne k 3 1)
        have hr₄ : r₄ = [] := nil_of_mem_prefix_getLast? (p := [hF k, hA k, hB k, hC k, hD k])
          (q := r₄) (x := hD k) hseg.2.2.2 (by simp) hseg.2.1
        subst hr₄; simp at hlen_ge
      · have hba_not := not_mem_consecPairs_of_degree2_at hseg.2.2.2 List.mem_cons_self
          (by rw [Sym2.eq_swap]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (hT_ne k 5 2) (hT_ne k 1 5) (hT_ne k 1 2)
        have hbc_mem := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hB k).symm
          (hGraph_adj_hB_hC k) hba_not hB_int.1 hB_int.2 (hT_ne k 0 2)
        exact not_mem_consecPairs_of_degree2_at hseg.2.2.2
          (List.mem_cons_of_mem _ List.mem_cons_self) (by rwa [Sym2.eq_swap] at hcd)
          (hT_ne k 0 3) (hT_ne k 1 0) (hT_ne k 1 3) hbc_mem
      · exact ((List.nodup_cons.mp hseg.2.2.2).1
          (List.mem_cons_of_mem _ List.mem_cons_self)).elim
    · exact .inr ⟨haf, hcd⟩
    · exact .inl ⟨haf, hcd⟩
    · exfalso
      have hab := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hF k) (hGraph_adj_hA_hB k)
        haf hA_int.1 hA_int.2 (hT_ne k 5 1)
      have hac := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hF k) (hGraph_adj_hA_hC k)
        haf hA_int.1 hA_int.2 (hT_ne k 5 2)
      have hbc := hGraph_force_consecPair hseg hlen (hGraph_adj_hC_hD k) (hGraph_adj_hB_hC k).symm
        hcd hC_int.1 hC_int.2 (hT_ne k 3 1)
      exact not_triangle_consecPairs hseg.2.2.2 hab (by rwa [Sym2.eq_swap] at hbc) hac (hT_ne k 0 2)
  rcases hex_split with ⟨haf_not, hcd_mem⟩ | ⟨haf_mem, hcd_not⟩
  · have hab := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hF k) (hGraph_adj_hA_hB k)
      haf_not hA_int.1 hA_int.2 (hT_ne k 5 1)
    have hac := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hF k) (hGraph_adj_hA_hC k)
      haf_not hA_int.1 hA_int.2 (hT_ne k 5 2)
    obtain ⟨m₁, m₂, hL | hL⟩ := consecPairs_around_unique hseg.2.2.2
        (by rwa [Sym2.eq_swap] at hab) (by rwa [Sym2.eq_swap] at hac) (hT_ne k 1 2)
    · simp only [hTupleMap_one, hTupleMap_two] at hL
      have hsp1 : hF k :: u₁ :: rest₁ = m₁ ++ hB k :: hA k :: hC k :: m₂ := by simpa using hL
      obtain ⟨m₁', rfl⟩ := prev_of_suffix' (hsp1 ▸ hseg.2.2.2) (hsp1 ▸ hbe_mem) (hT_ne k 4 0)
      have hsp2 : hF k :: u₁ :: rest₁ = (m₁' ++ [hE k, hB k]) ++ hA k :: hC k :: m₂ := by
        simpa using hL
      obtain ⟨m₂', rfl⟩ := next_of_prefix' (hsp2 ▸ hseg.2.2.2) (hsp2 ▸ hcd_mem) (hT_ne k 3 0)
      have hL2 : hF k :: u₁ :: rest₁ = (m₁' ++ [hE k, hB k, hA k, hC k, hD k]) ++ m₂' := by
        simpa using hL
      have hm₂' : m₂' = [] := nil_of_mem_prefix_getLast? (x := hD k)
        (hL2 ▸ hseg.2.2.2) (by simp) (hL2 ▸ hseg.2.1)
      subst hm₂'
      have hL_end : hF k :: u₁ :: rest₁ = (m₁' ++ [hE k, hB k, hA k]) ++ [hC k, hD k] := by
        simpa using hL2
      have hgd_not : s(hG k, hD k) ∉ consecPairs (hF k :: u₁ :: rest₁) := by
        rw [hL_end, Sym2.eq_swap, last_unique_consecPair (hL_end ▸ hseg.2.2.2)]
        exact hT_ne k 6 2
      have hgf := hGraph_force_consecPair hseg hlen (hGraph_adj_hD_hG k).symm
        (hGraph_adj_hF_hG k).symm hgd_not (hT_ne k 6 5) (hT_ne k 6 3) (hT_ne k 3 5)
      have hu₁ := (head_unique_consecPair hseg.2.2.2).mp (by rwa [Sym2.eq_swap] at hgf)
      rcases m₁' with _ | ⟨x, m₁''⟩
      · exact ((hT_ne k 5 4) (by simpa using congrArg List.head? hL2)).elim
      · have hx : hF k = x := (List.cons.inj (by simpa using hL2)).1
        subst hx
        let P := m₁'' ++ [hE k]
        have hL_sp : hF k :: u₁ :: rest₁ = [hF k] ++ P ++ [hB k, hA k, hC k, hD k] := by
          simpa [P] using hL2
        have hP_hd : P.head? = some (hG k) := by
          have h2 : (hF k :: u₁ :: rest₁).tail.head? = some u₁ := rfl
          rw [hL_sp, ← hu₁] at h2
          simpa [List.head?_append_of_ne_nil _ (by simp [P] : P ≠ [])] using h2
        obtain ⟨hseg_P, hnot, hlen_sp⟩ :=
          seg_extract_mid (s := hG k) (t := hE k) (hL_sp ▸ hseg) hP_hd (by simp [P])
        refine ⟨P, hseg_P, ?_, fun j hj ↦ ?_⟩
        · rw [← hlen, hL_sp, ← hlen_sp]; simp only [List.length_cons, List.length_nil]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hnot _ (by simp)
    · exfalso
      simp only [hTupleMap_one, hTupleMap_two] at hL
      have hsp1 : hF k :: u₁ :: rest₁ = (m₁ ++ [hC k]) ++ hA k :: hB k :: m₂ := by simpa using hL
      obtain ⟨m₂', rfl⟩ := next_of_prefix' (hsp1 ▸ hseg.2.2.2) (hsp1 ▸ hbe_mem) (hT_ne k 4 0)
      have hsp2 : hF k :: u₁ :: rest₁ = m₁ ++ hC k :: hA k :: (hB k :: hE k :: m₂') := by
        simpa using hL
      obtain ⟨m₁', rfl⟩ := prev_of_suffix' (hsp2 ▸ hseg.2.2.2) (hsp2 ▸ hcd_mem) (hT_ne k 3 0)
      have hL2 : hF k :: u₁ :: rest₁ = (m₁' ++ [hD k, hC k, hA k, hB k, hE k]) ++ m₂' := by
        simpa using hL
      have hm₂' : m₂' = [] := nil_of_mem_prefix_getLast? (x := hD k)
        (hL2 ▸ hseg.2.2.2) (by simp) (hL2 ▸ hseg.2.1)
      subst hm₂'
      have hlast := hL2 ▸ hseg.2.1
      rw [List.append_nil, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact (hT_ne k 4 3) hlast
  · have hu₁ := (head_unique_consecPair hseg.2.2.2).mp (by rwa [Sym2.eq_swap] at haf_mem)
    subst hu₁
    have hca := hGraph_force_consecPair hseg hlen (hGraph_adj_hC_hD k) (hGraph_adj_hA_hC k).symm
      hcd_not hC_int.1 hC_int.2 (hT_ne k 3 0)
    have hcb := hGraph_force_consecPair hseg hlen (hGraph_adj_hC_hD k) (hGraph_adj_hB_hC k).symm
      hcd_not hC_int.1 hC_int.2 (hT_ne k 3 1)
    obtain ⟨m₁, m₂, hL | hL⟩ := consecPairs_around_unique hseg.2.2.2
        (by rwa [Sym2.eq_swap] at hca) (by rwa [Sym2.eq_swap] at hcb) (hT_ne k 0 1)
    · simp only [hTupleMap_zero, hTupleMap_one] at hL
      have hm₁ : m₁ = [hF k] := eq_singleton_of_head_consecPair hL hseg.2.2.2
        (by rwa [Sym2.eq_swap] at haf_mem)
      subst hm₁
      have hsp1 : hF k :: hA k :: rest₁ = [hF k, hA k] ++ hC k :: hB k :: m₂ := by simpa using hL
      obtain ⟨m₂', rfl⟩ := next_of_prefix' (hsp1 ▸ hseg.2.2.2) (hsp1 ▸ hbe_mem) (hT_ne k 4 2)
      have hfg_not : s(hF k, hG k) ∉ consecPairs (hF k :: hA k :: rest₁) := by
        rw [head_unique_consecPair hseg.2.2.2]; exact hT_ne k 6 0
      have hgd := hGraph_force_consecPair hseg hlen (hGraph_adj_hF_hG k).symm
        (hGraph_adj_hD_hG k).symm (by rwa [Sym2.eq_swap]) (hT_ne k 6 5) (hT_ne k 6 3) (hT_ne k 5 3)
      have hm₂'_ne : m₂' ≠ [] := by
        intro hnil; rw [hnil] at hL
        have h := congrArg List.length hL
        simp only [List.length_cons, List.length_append, List.length_nil] at h hlen_ge
        omega
      have hlast_m : (hE k :: m₂').getLast? = some (hD k) := by
        have := hseg.2.1; rw [hL] at this
        simpa using list_end_at_of_getLast? (p := [hF k, hA k, hC k, hB k])
          (q := hE k :: m₂') (by simpa using this) (List.cons_ne_nil _ _)
      have hL_m : hF k :: hA k :: rest₁ =
          [hF k, hA k, hC k, hB k] ++ (hE k :: m₂') ++ [] := by simpa using hL
      have hseg_m := (seg_extract_mid (hL_m ▸ hseg) rfl hlast_m).1
      obtain ⟨e_init, g_c, hP_end⟩ := exists_last_prev_of_seg hseg_m (by
        rcases m₂' with _ | ⟨_, _⟩
        · exact (hm₂'_ne rfl).elim
        · simp)
      have hL_end : hF k :: hA k :: rest₁ =
          ([hF k, hA k, hC k, hB k] ++ e_init) ++ [g_c, hD k] := by
        simpa [hP_end.1] using hL
      have hg_eq : g_c = hG k := ((last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp
        (by rw [← hL_end, Sym2.eq_swap]; exact hgd)).symm
      subst hg_eq
      let P_eg := e_init ++ [hG k]
      have hL_fin : hF k :: hA k :: rest₁ = [hF k, hA k, hC k, hB k] ++ P_eg ++ [hD k] := by
        simpa [P_eg] using hL_end
      have hP_hd : P_eg.head? = some (hE k) := by
        have h1 : (hE k :: m₂').head? = some (hE k) := rfl
        rw [hP_end.1, show e_init ++ [hG k, hD k] = P_eg ++ [hD k] by simp [P_eg],
          List.head?_append_of_ne_nil _ (by simp [P_eg])] at h1
        exact h1
      obtain ⟨hseg_eg, hnot, hlen_sp⟩ :=
        seg_extract_mid (s := hE k) (t := hG k) (hL_fin ▸ hseg) hP_hd (by simp [P_eg])
      refine ⟨P_eg.reverse, hseg_eg.reverse, ?_, fun j hj h ↦ ?_⟩
      · rw [← hlen, hL_fin, ← hlen_sp]
        simp only [List.length_reverse, List.length_cons, List.length_nil]; omega
      · rw [List.mem_reverse] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hnot _ (by simp) h
    · exfalso
      simp only [hTupleMap_zero, hTupleMap_one] at hL
      have hsp1 : hF k :: hA k :: rest₁ = m₁ ++ hB k :: hC k :: hA k :: m₂ := by simpa using hL
      obtain ⟨m₁', rfl⟩ := prev_of_suffix' (hsp1 ▸ hseg.2.2.2) (hsp1 ▸ hbe_mem) (hT_ne k 4 2)
      have hsp2 : hF k :: hA k :: rest₁ = (m₁' ++ [hE k, hB k]) ++ hC k :: hA k :: m₂ := by
        simpa using hL
      obtain ⟨m₂', rfl⟩ := next_of_prefix' (hsp2 ▸ hseg.2.2.2) (hsp2 ▸ haf_mem) (hT_ne k 5 2)
      have hL2 : hF k :: hA k :: rest₁ = (m₁' ++ [hE k, hB k, hC k, hA k]) ++ (hF k :: m₂') := by
        simpa using hL
      have hnd := List.nodup_append.mp (hL2 ▸ hseg.2.2.2)
      rcases m₁' with _ | ⟨x, _⟩
      · exact (hT_ne k 5 4) (by simpa using congrArg List.head? hL2)
      · have hx : hF k = x := (List.cons.inj (by simpa using hL2)).1
        subst hx; exact hnd.2.2 (hF k) (by simp) (hF k) List.mem_cons_self rfl

lemma seg_outer_fe {k : ℕ} (ih : (HGraph k).IsHamiltonianConnected) :
    ∃ P : List (HVert k), Seg (HGraph k) (hF k) (hE k) P ∧
      P.length + 5 = Fintype.card (HVert k) ∧
      ∀ j ∈ ([0, 1, 2, 3, 6] : List (Fin 7)), hTupleMap k j ∉ P := by
  obtain ⟨L, hseg, hlen⟩ := exists_hamSeg_of_ih ih (u := hG k) (w := hA k) (hT_ne k 6 0)
  have hlen_ge : 16 ≤ L.length := by rw [hlen, card_hVert]; omega
  obtain ⟨tail₀, hL₀⟩ := exists_cons_of_head? hseg.1
  rcases tail₀ with _ | ⟨u₁, rest₁⟩
  · rw [hL₀] at hlen_ge; simp at hlen_ge
  rw [hL₀] at hseg hlen hlen_ge
  have hB_int : hB k ≠ hG k ∧ hB k ≠ hA k := ⟨hT_ne k 1 6, hT_ne k 1 0⟩
  have hC_int : hC k ≠ hG k ∧ hC k ≠ hA k := ⟨hT_ne k 2 6, hT_ne k 2 0⟩
  have hD_int : hD k ≠ hG k ∧ hD k ≠ hA k := ⟨hT_ne k 3 6, hT_ne k 3 0⟩
  obtain ⟨i0, w_end, hL_end, hadj_aw, hmem_aw⟩ :=
    exists_last_prev_of_seg hseg (by simp at hlen_ge ⊢)
  have ha_prev : w_end = hB k ∨ w_end = hC k ∨ w_end = hF k := by
    have := (hGraph_adj_hA_iff k w_end).mp hadj_aw; tauto
  by_cases hbe : s(hB k, hE k) ∈ consecPairs (hG k :: u₁ :: rest₁)
  · by_cases haf : s(hA k, hF k) ∈ consecPairs (hG k :: u₁ :: rest₁)
    · have hw_f : w_end = hF k :=
        ((last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp (by rwa [← hL_end])).symm
      subst hw_f
      have hba_not : s(hB k, hA k) ∉ consecPairs (hG k :: u₁ :: rest₁) := fun h ↦ by
        have heq : hB k = hF k := (last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp
          (by rwa [← hL_end, Sym2.eq_swap])
        exact (hT_ne k 1 5) heq
      have hca_not : s(hC k, hA k) ∉ consecPairs (hG k :: u₁ :: rest₁) := fun h ↦ by
        have heq : hC k = hF k := (last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp
          (by rwa [← hL_end, Sym2.eq_swap])
        exact (hT_ne k 2 5) heq
      have hbc := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hB k).symm
        (hGraph_adj_hB_hC k) hba_not hB_int.1 hB_int.2 (hT_ne k 0 2)
      have hcd := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hC k).symm
        (hGraph_adj_hC_hD k) hca_not hC_int.1 hC_int.2 (hT_ne k 0 3)
      obtain ⟨m₁, m₂, hL | hL⟩ := consecPairs_around_unique hseg.2.2.2
          hbc (by rwa [Sym2.eq_swap] at hcd) (hT_ne k 1 3)
      · simp only [hTupleMap_three] at hL
        obtain ⟨m₁', rfl⟩ := prev_of_suffix' (hL ▸ hseg.2.2.2) (hL ▸ hbe) (hT_ne k 4 2)
        rcases m₂ with _ | ⟨z, m₂'⟩
        · have hL2 : hG k :: u₁ :: rest₁ = m₁' ++ [hE k, hB k, hC k, hD k] := by simpa using hL
          have hlast := hL2 ▸ hseg.2.1
          rw [List.getLast?_append_of_ne_nil _ (by simp)] at hlast
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
          exact ((hT_ne k 3 0) hlast).elim
        · have hL2 : hG k :: u₁ :: rest₁ = (m₁' ++ [hE k, hB k, hC k]) ++ [hD k, z] ++ m₂' := by
            simpa using hL
          have hadj_dz : (HGraph k).Adj (hD k) z := (hL2 ▸ hseg.2.2.1).of_sublist.1
          have hL3 : hG k :: u₁ :: rest₁ = (m₁' ++ [hE k, hB k, hC k, hD k]) ++ (z :: m₂') := by
            simpa using hL
          have hnd := List.nodup_append.mp (hL3 ▸ hseg.2.2.2)
          rcases (hGraph_adj_hD_iff k z).mp hadj_dz with rfl | rfl | rfl
          · exact (hnd.2.2 (hC k) (by simp) (hC k) List.mem_cons_self rfl).elim
          · exact (hnd.2.2 (hE k) (by simp) (hE k) List.mem_cons_self rfl).elim
          · rcases m₁' with _ | ⟨x, _⟩
            · exact ((hT_ne k 6 4) (by simpa using congrArg List.head? hL3)).elim
            · have hx : hG k = x := (List.cons.inj (by simpa using hL3)).1
              subst hx; exact (hnd.2.2 (hG k) (by simp) (hG k) List.mem_cons_self rfl).elim
      · simp only [hTupleMap_three] at hL
        have hsp1 : hG k :: u₁ :: rest₁ = (m₁ ++ [hD k]) ++ hC k :: hB k :: m₂ := by simpa using hL
        obtain ⟨m₂', rfl⟩ := next_of_prefix' (hsp1 ▸ hseg.2.2.2) (hsp1 ▸ hbe) (hT_ne k 4 2)
        rcases m₁ with _ | ⟨x, m₁_t⟩
        · exact ((hT_ne k 6 3) (by simpa using congrArg List.head? hL)).elim
        · have hx : hG k = x := (List.cons.inj (by simpa using hL)).1
          subst hx
          have hadj_d_last : m₁_t = [] := by
            rcases m₁_t with _ | ⟨y, m₁_t'⟩
            · rfl
            · obtain ⟨w_d, hw_d⟩ := exists_getLast?_of_ne_nil (List.cons_ne_nil y m₁_t')
              obtain ⟨m₁', hm₁'⟩ := exists_append_singleton_of_getLast? hw_d
              have hsp_wd : hG k :: u₁ :: rest₁ =
                  (hG k :: m₁') ++ [w_d, hD k] ++ (hC k :: hB k :: hE k :: m₂') := by
                simpa [hm₁'] using hL
              have hadj_dw : (HGraph k).Adj (hD k) w_d :=
                (hsp_wd ▸ hseg.2.2.1).of_sublist.1.symm
              have hL_nd : hG k :: u₁ :: rest₁ =
                  (hG k :: m₁' ++ [w_d]) ++ (hD k :: hC k :: hB k :: hE k :: m₂') := by
                simpa [hm₁'] using hL
              have hnd_b := List.nodup_append.mp (hL_nd ▸ hseg.2.2.2)
              rcases (hGraph_adj_hD_iff k w_d).mp hadj_dw with rfl | rfl | rfl
              · exact (hnd_b.2.2 (hC k) (by simp) (hC k) (by simp) rfl).elim
              · exact (hnd_b.2.2 (hE k) (by simp) (hE k) (by simp) rfl).elim
              · exact ((List.nodup_cons.mp hnd_b.1).1 (by simp)).elim
          subst hadj_d_last
          have hm₂'_ne : m₂' ≠ [] := by
            intro hnil; rw [hnil] at hL
            have h := congrArg List.length hL
            simp only [List.length_cons, List.length_append, List.length_nil] at h hlen_ge
            omega
          have hlast_em : (hE k :: m₂').getLast? = some (hA k) := by
            have := hseg.2.1; rw [hL] at this
            simpa using list_end_at_of_getLast? (p := [hG k, hD k, hC k, hB k])
              (q := hE k :: m₂') (by simpa using this) (List.cons_ne_nil _ _)
          have hL_m : hG k :: u₁ :: rest₁ =
              [hG k, hD k, hC k, hB k] ++ (hE k :: m₂') ++ [] := by simpa using hL
          have hseg_e := (seg_extract_mid (hL_m ▸ hseg) rfl hlast_em).1
          obtain ⟨p_tail, f_c, hE_end, _, _⟩ := exists_last_prev_of_seg hseg_e (by
            rcases m₂' with _ | ⟨_, _⟩
            · exact (hm₂'_ne rfl).elim
            · simp)
          have hL_fa : hG k :: u₁ :: rest₁ =
              ([hG k, hD k, hC k, hB k] ++ p_tail) ++ [f_c, hA k] := by
            simpa [hE_end] using hL
          have hf_eq : f_c = hF k := ((last_unique_consecPair (hL_fa ▸ hseg.2.2.2)).mp
            (by rw [← hL_fa]; exact haf)).symm
          subst hf_eq
          let P_ef := p_tail ++ [hF k]
          have hL_fin : hG k :: u₁ :: rest₁ = [hG k, hD k, hC k, hB k] ++ P_ef ++ [hA k] := by
            simpa [P_ef] using hL_fa
          have hP_hd : P_ef.head? = some (hE k) := by
            have h1 : (hE k :: m₂').head? = some (hE k) := rfl
            rw [hE_end, show p_tail ++ [hF k, hA k] = P_ef ++ [hA k] by simp [P_ef],
              List.head?_append_of_ne_nil _ (by simp [P_ef])] at h1
            exact h1
          obtain ⟨hseg_ef, hnot, hlen_sp⟩ :=
            seg_extract_mid (s := hE k) (t := hF k) (hL_fin ▸ hseg) hP_hd (by simp [P_ef])
          refine ⟨P_ef.reverse, hseg_ef.reverse, ?_, fun j hj hp ↦ ?_⟩
          · rw [← hlen, hL_fin, ← hlen_sp]
            simp only [List.length_reverse, List.length_cons, List.length_nil]; omega
          · rw [List.mem_reverse] at hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hnot _ (by simp) hp
    · exfalso
      have ha_bc : w_end = hB k ∨ w_end = hC k := by
        rcases ha_prev with rfl | rfl | rfl
        exacts [.inl rfl, .inr rfl, (haf hmem_aw).elim]
      rcases ha_bc with rfl | rfl
      · have hba_mem : s(hB k, hA k) ∈ consecPairs (hG k :: u₁ :: rest₁) := by
          rwa [Sym2.eq_swap] at hmem_aw
        have hbc_not := not_mem_consecPairs_of_degree2_at hseg.2.2.2
          (by rwa [Sym2.eq_swap] at hba_mem) (by rwa [Sym2.eq_swap] at hbe) (hT_ne k 0 4)
          (hT_ne k 2 0) (hT_ne k 2 4)
        have hca := hGraph_force_consecPair hseg hlen (hGraph_adj_hB_hC k).symm
          (hGraph_adj_hA_hC k).symm hbc_not hC_int.1 hC_int.2 (hT_ne k 1 0)
        have hcb_eq : hC k = hB k := (last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp
          (by rwa [← hL_end, Sym2.eq_swap])
        exact (hT_ne k 2 1) hcb_eq
      · have hca_mem : s(hC k, hA k) ∈ consecPairs (hG k :: u₁ :: rest₁) := by
          rwa [Sym2.eq_swap] at hmem_aw
        have hba_not : s(hB k, hA k) ∉ consecPairs (hG k :: u₁ :: rest₁) := fun h ↦ by
          have heq : hB k = hC k := (last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp
            (by rwa [← hL_end, Sym2.eq_swap])
          exact (hT_ne k 1 2) heq
        have hbc := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hB k).symm
          (hGraph_adj_hB_hC k) hba_not hB_int.1 hB_int.2 (hT_ne k 0 2)
        have hcd_not := not_mem_consecPairs_of_degree2_at hseg.2.2.2
          (by rwa [Sym2.eq_swap] at hca_mem) hbc (hT_ne k 0 1) (hT_ne k 3 0) (hT_ne k 3 1)
        have hde := hGraph_force_consecPair hseg hlen (hGraph_adj_hC_hD k).symm
          (hGraph_adj_hD_hE k) hcd_not hD_int.1 hD_int.2 (hT_ne k 2 4)
        have hdg := hGraph_force_consecPair hseg hlen (hGraph_adj_hC_hD k).symm
          (hGraph_adj_hD_hG k) hcd_not hD_int.1 hD_int.2 (hT_ne k 2 6)
        obtain ⟨m₁, m₂, hL | hL⟩ := consecPairs_around_unique hseg.2.2.2
          (by rwa [Sym2.eq_swap] at hde) (by rwa [Sym2.eq_swap] at hdg) (hT_ne k 4 6)
        · simp only [hTupleMap_four, hTupleMap_six] at hL
          rcases m₁ with _ | ⟨y, m₁'⟩
          · exact (hT_ne k 6 4) (by simpa using congrArg List.head? hL)
          · have hy : hG k = y := (List.cons.inj (by simpa using hL)).1
            subst hy
            have hL2 : hG k :: u₁ :: rest₁ =
                (hG k :: m₁' ++ [hE k, hD k]) ++ (hG k :: m₂) := by simpa using hL
            have hnd := List.nodup_append.mp (hL2 ▸ hseg.2.2.2)
            exact hnd.2.2 (hG k) List.mem_cons_self (hG k) List.mem_cons_self rfl
        · simp only [hTupleMap_four, hTupleMap_six] at hL
          rcases m₁ with _ | ⟨y, m₁'⟩
          · have hsp1 : hG k :: u₁ :: rest₁ = [hG k] ++ hD k :: hE k :: m₂ := by simpa using hL
            obtain ⟨m₂', rfl⟩ := next_of_prefix' (hsp1 ▸ hseg.2.2.2)
              (by simp only [hTupleMap_one, hTupleMap_three]; rw [← hsp1, Sym2.eq_swap]; exact hbe)
              (hT_ne k 1 3)
            have hsp2 : hG k :: u₁ :: rest₁ = [hG k, hD k] ++ hE k :: hB k :: m₂' := by
              simpa using hL
            obtain ⟨m₂'', rfl⟩ := next_of_prefix' (hsp2 ▸ hseg.2.2.2) (hsp2 ▸ hbc) (hT_ne k 2 4)
            have hsp3 : hG k :: u₁ :: rest₁ = [hG k, hD k, hE k] ++ hB k :: hC k :: m₂'' := by
              simpa using hL
            obtain ⟨m₂''', rfl⟩ := next_of_prefix' (hsp3 ▸ hseg.2.2.2)
              (hsp3 ▸ hca_mem) (hT_ne k 0 1)
            have hL2 : hG k :: u₁ :: rest₁ = [hG k, hD k, hE k, hB k, hC k, hA k] ++ m₂''' := by
              simpa using hL
            have hm₂''' : m₂''' = [] := nil_of_mem_prefix_getLast? (x := hA k)
              (hL2 ▸ hseg.2.2.2) (by simp) (hL2 ▸ hseg.2.1)
            subst hm₂'''
            have h := congrArg List.length hL2
            simp only [List.length_cons, List.length_append, List.length_nil] at h hlen_ge
            omega
          · have hy : hG k = y := (List.cons.inj (by simpa using hL)).1
            subst hy
            have hL2 : hG k :: u₁ :: rest₁ =
                (hG k :: m₁') ++ (hG k :: hD k :: hE k :: m₂) := by simpa using hL
            have hnd := List.nodup_append.mp (hL2 ▸ hseg.2.2.2)
            exact hnd.2.2 (hG k) List.mem_cons_self (hG k) List.mem_cons_self rfl
  · -- `be ∉ L`
    have hba := hGraph_force_consecPair hseg hlen (hGraph_adj_hB_hE k)
      (hGraph_adj_hA_hB k).symm hbe hB_int.1 hB_int.2 (hT_ne k 4 0)
    have hbc := hGraph_force_consecPair hseg hlen (hGraph_adj_hB_hE k)
      (hGraph_adj_hB_hC k) hbe hB_int.1 hB_int.2 (hT_ne k 4 2)
    have hba_last : w_end = hB k := by
      rcases ha_prev with rfl | rfl | rfl
      · rfl
      · have heq : hB k = hC k := (last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp
          (by rw [← hL_end, Sym2.eq_swap]; exact hba)
        exact ((hT_ne k 1 2) heq).elim
      · have heq : hB k = hF k := (last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp
          (by rw [← hL_end, Sym2.eq_swap]; exact hba)
        exact ((hT_ne k 1 5) heq).elim
    subst hba_last
    have haf_not : s(hA k, hF k) ∉ consecPairs (hG k :: u₁ :: rest₁) := fun h ↦ by
      have heq : hF k = hB k := (last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp
        (by rwa [← hL_end])
      exact (hT_ne k 5 1) heq
    have hca_not : s(hC k, hA k) ∉ consecPairs (hG k :: u₁ :: rest₁) := fun h ↦ by
      have heq : hC k = hB k := (last_unique_consecPair (hL_end ▸ hseg.2.2.2)).mp
        (by rwa [← hL_end, Sym2.eq_swap])
      exact (hT_ne k 2 1) heq
    have hcd := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hC k).symm
      (hGraph_adj_hC_hD k) hca_not hC_int.1 hC_int.2 (hT_ne k 0 3)
    obtain ⟨m₁, m₂, hL | hL⟩ := consecPairs_around_unique hseg.2.2.2
        (by rwa [Sym2.eq_swap] at hba) (by rwa [Sym2.eq_swap] at hbc) (hT_ne k 0 2)
    · exfalso
      simp only [hTupleMap_zero, hTupleMap_two] at hL
      have hL2 : hG k :: u₁ :: rest₁ = (m₁ ++ [hA k]) ++ (hB k :: hC k :: m₂) := by simpa using hL
      exact absurd (nil_of_mem_prefix_getLast? (x := hA k) (hL2 ▸ hseg.2.2.2)
        (by simp) (hL2 ▸ hseg.2.1)) (List.cons_ne_nil _ _)
    · simp only [hTupleMap_zero, hTupleMap_two] at hL
      have hL2 : hG k :: u₁ :: rest₁ = (m₁ ++ [hC k, hB k, hA k]) ++ m₂ := by simpa using hL
      have hm₂ : m₂ = [] := nil_of_mem_prefix_getLast? (x := hA k)
        (hL2 ▸ hseg.2.2.2) (by simp) (hL2 ▸ hseg.2.1)
      subst hm₂
      have hsp1 : hG k :: u₁ :: rest₁ = m₁ ++ hC k :: hB k :: [hA k] := by simpa using hL2
      obtain ⟨m₁', rfl⟩ := prev_of_suffix' (hsp1 ▸ hseg.2.2.2) (hsp1 ▸ hcd) (hT_ne k 3 1)
      have hdg_not : s(hG k, hD k) ∉ consecPairs (hG k :: u₁ :: rest₁) := by
        intro hgd
        have hsp2 : hG k :: u₁ :: rest₁ = m₁' ++ hD k :: hC k :: [hB k, hA k] := by
          simpa using hL2
        obtain ⟨m₁'', hm₁''⟩ := prev_of_suffix' (hsp2 ▸ hseg.2.2.2)
          (by simp only [hTupleMap_six, hTupleMap_two]; rw [← hsp2, Sym2.eq_swap]; exact hgd)
          (hT_ne k 6 2)
        rcases m₁'' with _ | ⟨x, m₁'''⟩
        · have hL3 : hG k :: u₁ :: rest₁ =
              [hG k, hD k, hC k, hB k, hA k] := by simpa [hm₁''] using hL2
          have h := congrArg List.length hL3
          simp only [List.length_cons, List.length_nil] at h hlen_ge
          omega
        · have hL3 : hG k :: u₁ :: rest₁ =
              (x :: m₁''') ++ (hG k :: [hD k, hC k, hB k, hA k]) := by simpa [hm₁''] using hL2
          have hx : hG k = x := (List.cons.inj (by simpa using hL3)).1
          subst hx
          have hnd := List.nodup_append.mp (hL3 ▸ hseg.2.2.2)
          exact hnd.2.2 (hG k) List.mem_cons_self (hG k) List.mem_cons_self rfl
      have hde := hGraph_force_consecPair hseg hlen (hGraph_adj_hD_hG k)
        (hGraph_adj_hD_hE k) (by rwa [Sym2.eq_swap]) hD_int.1 hD_int.2 (hT_ne k 6 4)
      have hgf := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hF k).symm
        (hGraph_adj_hF_hG k) (by rwa [Sym2.eq_swap]) (hT_ne k 5 6) (hT_ne k 5 0) (hT_ne k 0 6)
      have hu₁ := (head_unique_consecPair hseg.2.2.2).mp (by rwa [Sym2.eq_swap] at hgf)
      have hsp2 : hG k :: u₁ :: rest₁ = m₁' ++ hD k :: hC k :: [hB k, hA k] := by simpa using hL2
      obtain ⟨m₁'', rfl⟩ := prev_of_suffix' (hsp2 ▸ hseg.2.2.2) (hsp2 ▸ hde) (hT_ne k 4 2)
      rcases m₁'' with _ | ⟨x, m₁'''⟩
      · exact ((hT_ne k 6 4) (by simpa using congrArg List.head? hL2)).elim
      · have hx : hG k = x := (List.cons.inj (by simpa using hL2)).1
        subst hx
        let P_fe := m₁''' ++ [hE k]
        have hL_fin : hG k :: u₁ :: rest₁ = [hG k] ++ P_fe ++ [hD k, hC k, hB k, hA k] := by
          simpa [P_fe] using hL2
        have hP_hd : P_fe.head? = some (hF k) := by
          have h2 : (hG k :: u₁ :: rest₁).tail.head? = some u₁ := rfl
          rw [hL_fin, ← hu₁] at h2
          simpa [List.head?_append_of_ne_nil _ (by simp [P_fe] : P_fe ≠ [])] using h2
        obtain ⟨hseg_fe, hnot, hlen_sp⟩ :=
          seg_extract_mid (s := hF k) (t := hE k) (hL_fin ▸ hseg) hP_hd (by simp [P_fe])
        refine ⟨P_fe, hseg_fe, ?_, fun j hj hp ↦ ?_⟩
        · rw [← hlen, hL_fin, ← hlen_sp]; simp only [List.length_cons, List.length_nil]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hnot _ (by simp) hp

lemma seg_outer_gf {k : ℕ} (ih : (HGraph k).IsHamiltonianConnected) :
    ∃ P : List (HVert k), Seg (HGraph k) (hG k) (hF k) P ∧
      P.length + 5 = Fintype.card (HVert k) ∧
      ∀ j ∈ ([0, 1, 2, 3, 4] : List (Fin 7)), hTupleMap k j ∉ P := by
  obtain ⟨L, hseg, hlen⟩ := exists_hamSeg_of_ih ih (u := hE k) (w := hC k) (hT_ne k 4 2)
  have hlen_ge : 16 ≤ L.length := by rw [hlen, card_hVert]; omega
  obtain ⟨tail₀, hL₀⟩ := exists_cons_of_head? hseg.1
  rcases tail₀ with _ | ⟨u₁, rest₁⟩
  · rw [hL₀] at hlen_ge; simp at hlen_ge
  rw [hL₀] at hseg hlen hlen_ge
  have hA_int : hA k ≠ hE k ∧ hA k ≠ hC k := ⟨hT_ne k 0 4, hT_ne k 0 2⟩
  have hB_int : hB k ≠ hE k ∧ hB k ≠ hC k := ⟨hT_ne k 1 4, hT_ne k 1 2⟩
  have hD_int : hD k ≠ hE k ∧ hD k ≠ hC k := ⟨hT_ne k 3 4, hT_ne k 3 2⟩
  have hab_mem : s(hA k, hB k) ∈ consecPairs (hE k :: u₁ :: rest₁) := by
    by_contra hab
    have hac := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hB k)
      (hGraph_adj_hA_hC k) hab hA_int.1 hA_int.2 (hT_ne k 1 2)
    have hbc := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hB k).symm
      (hGraph_adj_hB_hC k) (by rwa [Sym2.eq_swap]) hB_int.1 hB_int.2 (hT_ne k 0 2)
    have hbe := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hB k).symm
      (hGraph_adj_hB_hE k) (by rwa [Sym2.eq_swap]) hB_int.1 hB_int.2 (hT_ne k 0 4)
    obtain ⟨m₁, m₂, hL | hL⟩ := consecPairs_around_unique hseg.2.2.2
        (by rwa [Sym2.eq_swap] at hbc) (by rwa [Sym2.eq_swap] at hbe) (hT_ne k 2 4)
    · simp only [hTupleMap_two, hTupleMap_four] at hL
      have hL2 : hE k :: u₁ :: rest₁ = (m₁ ++ [hC k, hB k, hE k]) ++ m₂ := by simpa using hL
      have hm₂ : m₂ = [] := nil_of_mem_prefix_getLast? (x := hC k)
        (hL2 ▸ hseg.2.2.2) (by simp) (hL2 ▸ hseg.2.1)
      subst hm₂
      have hlast := hL2 ▸ hseg.2.1
      rw [List.append_nil, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact (hT_ne k 4 2) hlast
    · simp only [hTupleMap_two, hTupleMap_four] at hL
      rcases m₁ with _ | ⟨x, m₁_t⟩
      · have hL2 : hE k :: u₁ :: rest₁ = [hE k, hB k, hC k] ++ m₂ := by simpa using hL
        have hm₂ : m₂ = [] := nil_of_mem_prefix_getLast? (x := hC k)
          (hL2 ▸ hseg.2.2.2) (by simp) (hL2 ▸ hseg.2.1)
        subst hm₂
        have h := congrArg List.length hL2
        simp only [List.length_cons, List.length_append, List.length_nil] at h hlen_ge
        omega
      · have hx : hE k = x := (List.cons.inj (by simpa using hL)).1
        subst hx
        have hL2 : hE k :: u₁ :: rest₁ = (hE k :: m₁_t) ++ (hE k :: hB k :: hC k :: m₂) := by
          simpa using hL
        have hnd := List.nodup_append.mp (hL2 ▸ hseg.2.2.2)
        exact hnd.2.2 (hE k) List.mem_cons_self (hE k) List.mem_cons_self rfl
  by_cases hbc : s(hB k, hC k) ∈ consecPairs (hE k :: u₁ :: rest₁)
  · -- `b` uses `{a, c}` -> `L = [e, d] ++ P_gf ++ [a, b, c]`
    obtain ⟨m₁, m₂, hL | hL⟩ := consecPairs_around_unique hseg.2.2.2
        hab_mem (by rwa [Sym2.eq_swap] at hbc) (hT_ne k 0 2)
    · simp only [hTupleMap_two] at hL
      have hL2 : hE k :: u₁ :: rest₁ = (m₁ ++ [hA k, hB k, hC k]) ++ m₂ := by simpa using hL
      have hm₂ : m₂ = [] := nil_of_mem_prefix_getLast? (x := hC k)
        (hL2 ▸ hseg.2.2.2) (by simp) (hL2 ▸ hseg.2.1)
      subst hm₂
      have hL' : hE k :: u₁ :: rest₁ = (m₁ ++ [hA k]) ++ [hB k, hC k] := by simpa using hL2
      have hac_not : s(hA k, hC k) ∉ consecPairs (hE k :: u₁ :: rest₁) := fun hac ↦ by
        have heq : hA k = hB k := (last_unique_consecPair (hL' ▸ hseg.2.2.2)).mp
          (by rw [← hL', Sym2.eq_swap]; exact hac)
        exact (hT_ne k 0 1) heq
      have hcd_not : s(hD k, hC k) ∉ consecPairs (hE k :: u₁ :: rest₁) := fun hcd ↦ by
        have heq : hD k = hB k := (last_unique_consecPair (hL' ▸ hseg.2.2.2)).mp
          (by rw [← hL', Sym2.eq_swap]; exact hcd)
        exact (hT_ne k 3 1) heq
      have haf := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hC k)
        (hGraph_adj_hA_hF k) hac_not hA_int.1 hA_int.2 (hT_ne k 2 5)
      have hde := hGraph_force_consecPair hseg hlen (hGraph_adj_hC_hD k).symm
        (hGraph_adj_hD_hE k) hcd_not hD_int.1 hD_int.2 (hT_ne k 2 4)
      have hu₁ := (head_unique_consecPair hseg.2.2.2).mp (by rwa [Sym2.eq_swap] at hde)
      subst hu₁
      have hL3 : hE k :: hD k :: rest₁ = m₁ ++ hA k :: hB k :: [hC k] := by simpa using hL2
      obtain ⟨m₁', rfl⟩ := prev_of_suffix' (hL3 ▸ hseg.2.2.2) (hL3 ▸ haf) (hT_ne k 5 1)
      rcases m₁' with _ | ⟨x, _ | ⟨y, m₁'''⟩⟩
      · exact ((hT_ne k 4 5) (by simpa using congrArg List.head? hL3)).elim
      · have h := congrArg List.length hL3
        simp only [List.length_cons, List.length_append, List.length_nil] at h hlen_ge
        omega
      · have hx : hE k = x := (by simpa using hL3 : hE k = x ∧ _).1
        subst hx
        have hy : hD k = y := (by simpa using hL3 : hD k = y ∧ _).1
        subst hy
        have hL_sp : hE k :: hD k :: rest₁ =
            [hE k] ++ hD k :: (m₁''' ++ [hF k, hA k, hB k, hC k]) := by simpa using hL3
        rcases m₁''' with _ | ⟨g₀, m₁''⟩
        · have hchain : IsEdgeChain (HGraph k) [hE k, hD k, hF k, hA k, hB k, hC k] := by
            have := hseg.2.2.1; rw [hL_sp] at this; simpa using this
          exact (not_hGraph_adj_hD_hF k hchain.2.1).elim
        · have hnd_e := (List.nodup_cons.mp (hL_sp ▸ hseg.2.2.2)).1
          have hL_a : hE k :: hD k :: rest₁ =
              ([hE k, hD k] ++ (g₀ :: m₁'' ++ [hF k])) ++ [hA k, hB k, hC k] := by
            simpa using hL_sp
          have hnd_a := List.nodup_append.mp (hL_a ▸ hseg.2.2.2)
          have hg₀ : g₀ = hG k := by
            have hL_dg : hE k :: hD k :: rest₁ =
                [hE k] ++ [hD k, g₀] ++ (m₁'' ++ [hF k, hA k, hB k, hC k]) := by
              simpa using hL_sp
            have hadj_dg : (HGraph k).Adj (hD k) g₀ := (hL_dg ▸ hseg.2.2.1).of_sublist.1
            rcases (hGraph_adj_hD_iff k g₀).mp hadj_dg with rfl | rfl | rfl
            · exact (hnd_a.2.2 (hC k) (by simp) (hC k) (by simp) rfl).elim
            · exact (hnd_e (by simp)).elim
            · rfl
          subst hg₀
          let P_gf := hG k :: m₁'' ++ [hF k]
          have hL_fin : hE k :: hD k :: rest₁ = [hE k, hD k] ++ P_gf ++ [hA k, hB k, hC k] := by
            simpa [P_gf] using hL_sp
          obtain ⟨hseg_gf, hnot, hlen_sp⟩ :=
            seg_extract_mid (s := hG k) (t := hF k) (hL_fin ▸ hseg) rfl
              (by dsimp only [P_gf]
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
          refine ⟨P_gf, hseg_gf, ?_, fun j hj hp ↦ ?_⟩
          · rw [← hlen, hL_fin, ← hlen_sp]; simp only [List.length_cons, List.length_nil]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hnot _ (by simp) hp
    · exfalso
      simp only [hTupleMap_two] at hL
      rcases m₁ with _ | ⟨x, m₁_t⟩
      · exact (hT_ne k 4 2) (by simpa using congrArg List.head? hL)
      · have hx : hE k = x := (List.cons.inj (by simpa using hL)).1
        subst hx
        have hL2 : hE k :: u₁ :: rest₁ = (hE k :: m₁_t ++ [hC k, hB k, hA k]) ++ m₂ := by
          simpa using hL
        have hm₂ : m₂ = [] := nil_of_mem_prefix_getLast? (x := hC k)
          (hL2 ▸ hseg.2.2.2) (by simp) (hL2 ▸ hseg.2.1)
        subst hm₂
        have hlast := hL2 ▸ hseg.2.1
        rw [List.append_nil, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        exact (hT_ne k 0 2) hlast
  · -- `bc ∉ L`: `b` uses `{a, e}` -> `L = [e, b, a] ++ P_fg ++ [d, c]`
    have hbe := hGraph_force_consecPair hseg hlen (hGraph_adj_hB_hC k)
      (hGraph_adj_hB_hE k) hbc hB_int.1 hB_int.2 (hT_ne k 2 4)
    obtain ⟨m₁, m₂, hL | hL⟩ := consecPairs_around_unique hseg.2.2.2
        (by rwa [Sym2.eq_swap] at hbe) hab_mem (hT_ne k 4 0)
    · simp only [hTupleMap_four] at hL
      have hm₁ : m₁ = [] := by
        rcases m₁ with _ | ⟨x, m₁_t⟩
        · rfl
        · have hx : hE k = x := (List.cons.inj (by simpa using hL)).1
          subst hx
          have hL2 : hE k :: u₁ :: rest₁ = (hE k :: m₁_t) ++ (hE k :: hB k :: hA k :: m₂) := by
            simpa using hL
          have hnd := List.nodup_append.mp (hL2 ▸ hseg.2.2.2)
          exact (hnd.2.2 (hE k) List.mem_cons_self (hE k) List.mem_cons_self rfl).elim
      subst hm₁
      have hac_not : s(hA k, hC k) ∉ consecPairs (hE k :: u₁ :: rest₁) := by
        intro hac
        have hsp : hE k :: u₁ :: rest₁ = [hE k] ++ hB k :: hA k :: m₂ := by simpa using hL
        obtain ⟨m₂', hm₂'⟩ := next_of_prefix' (hsp ▸ hseg.2.2.2) (hsp ▸ hac) (hT_ne k 2 1)
        have hL2 : hE k :: u₁ :: rest₁ = [hE k, hB k, hA k, hC k] ++ m₂' := by
          simpa [hm₂'] using hL
        have hm₂'_nil : m₂' = [] := nil_of_mem_prefix_getLast? (x := hC k)
          (hL2 ▸ hseg.2.2.2) (by simp) (hL2 ▸ hseg.2.1)
        subst hm₂'_nil
        have h := congrArg List.length hL2
        simp only [List.length_cons, List.length_append, List.length_nil] at h hlen_ge
        omega
      have haf := hGraph_force_consecPair hseg hlen (hGraph_adj_hA_hC k)
        (hGraph_adj_hA_hF k) hac_not hA_int.1 hA_int.2 (hT_ne k 2 5)
      have hsp1 : hE k :: u₁ :: rest₁ = [hE k] ++ hB k :: hA k :: m₂ := by simpa using hL
      obtain ⟨m₂', rfl⟩ := next_of_prefix' (hsp1 ▸ hseg.2.2.2) (hsp1 ▸ haf) (hT_ne k 5 1)
      have hm₂'_ne : m₂' ≠ [] := by
        intro hnil; rw [hnil] at hL
        have h := congrArg List.length hL
        simp only [List.length_cons, List.length_append, List.length_nil] at h hlen_ge
        omega
      have hL_m : hE k :: u₁ :: rest₁ = [hE k, hB k, hA k] ++ (hF k :: m₂') ++ [] := by
        simpa using hL
      have hseg_m := (seg_extract_mid (hL_m ▸ hseg) rfl
        (by have := hseg.2.1; rw [hL] at this
            simpa using list_end_at_of_getLast? (p := [hE k, hB k, hA k])
              (q := hF k :: m₂') (by simpa using this) (List.cons_ne_nil _ _))).1
      obtain ⟨f_init, d_c, hM_end, hadj_cd, hmem_cd⟩ := exists_last_prev_of_seg hseg_m (by
        rcases m₂' with _ | ⟨_, _⟩
        · exact (hm₂'_ne rfl).elim
        · simp)
      have hd_eq : d_c = hD k := by
        rcases (hGraph_adj_hC_iff k d_c).mp hadj_cd with rfl | rfl | rfl
        · exact (hac_not <| by
            rw [hL_m, List.append_nil]
            exact mem_consecPairs_append_right (by rwa [Sym2.eq_swap])).elim
        · exact (hbc <| by
            rw [hL_m, List.append_nil]
            exact mem_consecPairs_append_right (by rwa [Sym2.eq_swap])).elim
        · rfl
      subst hd_eq
      have hde_not : s(hD k, hE k) ∉ consecPairs (hE k :: u₁ :: rest₁) := by
        intro hde
        rw [Sym2.eq_swap, head_unique_consecPair hseg.2.2.2] at hde
        have h2 : u₁ = hB k := (by simpa using hL : u₁ = hB k ∧ _).1
        exact (hT_ne k 1 3) (h2.symm.trans hde.symm)
      have hdg := hGraph_force_consecPair hseg hlen (hGraph_adj_hD_hE k)
        (hGraph_adj_hD_hG k) hde_not hD_int.1 hD_int.2 (hT_ne k 4 6)
      have hsp_gd : hE k :: u₁ :: rest₁ =
          ([hE k, hB k, hA k] ++ f_init) ++ hD k :: [hC k] := by simpa [hM_end] using hL
      obtain ⟨p_init, hp_init⟩ := prev_of_suffix' (hsp_gd ▸ hseg.2.2.2)
        (by rw [hTupleMap_six, hTupleMap_two, ← hsp_gd]; exact hdg) (hT_ne k 6 2)
      rw [hTupleMap_six] at hp_init
      have hf_ne : f_init ≠ [] := fun h ↦ by
        rw [h, List.nil_append, List.cons.injEq] at hM_end
        exact (hT_ne k 5 3) hM_end.1
      have hf_init_last : f_init.getLast? = some (hG k) := by
        have h1 := congrArg List.getLast? hp_init
        rw [List.getLast?_append_of_ne_nil _ hf_ne,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h1
        simpa using h1
      have hf_init_hd : f_init.head? = some (hF k) := by
        have h1 : (hF k :: m₂').head? = some (hF k) := rfl
        rwa [hM_end, List.head?_append_of_ne_nil _ hf_ne] at h1
      have hL_fin : hE k :: u₁ :: rest₁ = [hE k, hB k, hA k] ++ f_init ++ [hD k, hC k] := by
        simpa [hM_end] using hL
      obtain ⟨hseg_fg, hnot, hlen_sp⟩ :=
        seg_extract_mid (s := hF k) (t := hG k) (hL_fin ▸ hseg) hf_init_hd hf_init_last
      refine ⟨f_init.reverse, hseg_fg.reverse, ?_, fun j hj hp ↦ ?_⟩
      · rw [← hlen, hL_fin, ← hlen_sp]
        simp only [List.length_reverse, List.length_cons, List.length_nil]; omega
      · rw [List.mem_reverse] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hnot _ (by simp) hp
    · exfalso
      simp only [hTupleMap_four] at hL
      rcases m₁ with _ | ⟨x, m₁_t⟩
      · exact ((hT_ne k 4 0) (by simpa using congrArg List.head? hL)).elim
      · have hx : hE k = x := (List.cons.inj (by simpa using hL)).1
        subst hx
        have hL2 : hE k :: u₁ :: rest₁ = (hE k :: m₁_t) ++ (hA k :: hB k :: hE k :: m₂) := by
          simpa using hL
        have hnd := List.nodup_append.mp (hL2 ▸ hseg.2.2.2)
        exact hnd.2.2 (hE k) List.mem_cons_self (hE k) (by simp) rfl


end Papers.arxiv_2506_09667.PlanarHam
