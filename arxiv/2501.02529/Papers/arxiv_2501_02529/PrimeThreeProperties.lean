module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shamik Ghosh, "Prime Multiple Missing Graphs", arXiv:2501.02529,
https://arxiv.org/abs/2501.02529 (published in Intelligent Computing, CompCom 2025, LNNS vol. 1423,
Springer, 2025, DOI: 10.1007/978-3-031-92602-0_11). Original paper copyright (c) 2025 Shamik Ghosh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_02529.PrimeThreeStructure

import Mathlib.Tactic.Ring

/-!
# Diameter, Cycle Structure, and Hamiltonicity of `G(3, n)`

Formalization of Section 4 and Appendix Table 5 of Shamik Ghosh, *Prime Multiple Missing Graphs*
(`arXiv:2501.02529`,
`PMMG_ArXive_new.tex`).

## Main declarations

* `Papers.arxiv_2501_02529.connected_primeMultipleMissingGraph_three`,
  `Papers.arxiv_2501_02529.ediam_primeMultipleMissingGraph_three_le`,
  `Papers.arxiv_2501_02529.diam_primeMultipleMissingGraph_three_le`:
  connectedness and diameter bound `≤ 3`.
* `Papers.arxiv_2501_02529.egirth_primeMultipleMissingGraph_three`,
  `Papers.arxiv_2501_02529.girth_primeMultipleMissingGraph_three`,
  `Papers.arxiv_2501_02529.exists_four_cycle_mem_support_primeMultipleMissingGraph_three`,
  `Papers.arxiv_2501_02529.hasInducedCycle_six_primeMultipleMissingGraph_three`,
  `Papers.arxiv_2501_02529.not_hasInducedCycle_primeMultipleMissingGraph_three_of_six_lt`:
  girth `4`, `4`-cycle coverage, induced `6`-cycles, and absence of induced `r`-cycles (`r > 6`).
* `Papers.arxiv_2501_02529.isHamiltonian_primeMultipleMissingGraph_three`,
  `Papers.arxiv_2501_02529.hasHamiltonianPath_primeMultipleMissingGraph_three`,
  `Papers.arxiv_2501_02529.pmmgAdjBool`,
  `Papers.arxiv_2501_02529.checkClosedHamCyclePmmg`,
  `Papers.arxiv_2501_02529.isHamiltonian_of_checkClosedHamCyclePmmg_eq_true`,
  `Papers.arxiv_2501_02529.table5ClosedCycleG3`,
  `Papers.arxiv_2501_02529.checkClosedHamCyclePmmg_table5ClosedCycleG3`:
  Hamiltonicity (`Even n`, `2 < n`), Hamiltonian paths (`1 ≤ n`), decidable closed-cycle
  verification for `G(p, n)`, and explicit cycle verification (`4 ≤ n ≤ 40`) for `G(3, n)`.

## Source correspondence

* `\label{thmg3nd}`: `connected_primeMultipleMissingGraph_three`,
  `ediam_primeMultipleMissingGraph_three_le`, `diam_primeMultipleMissingGraph_three_le`.
* `\label{lemcy1}`: `egirth_primeMultipleMissingGraph_three`,
  `girth_primeMultipleMissingGraph_three`.
* `\label{lemcy2}`: `exists_four_cycle_mem_support_primeMultipleMissingGraph_three`.
* `\label{lemcy3}`: `hasInducedCycle_six_primeMultipleMissingGraph_three`.
* `\label{lemcy5}`: `not_hasInducedCycle_primeMultipleMissingGraph_three_of_six_lt`.
* `\label{hamg3n}`: `isHamiltonian_primeMultipleMissingGraph_three`,
  `hasHamiltonianPath_primeMultipleMissingGraph_three`.
* Appendix Tables 5–6 (`\label{thamcycleg3n}`, lines 1000–1069):
  `pmmgAdjBool`, `checkClosedHamCyclePmmg`, `isHamiltonian_of_checkClosedHamCyclePmmg_eq_true`,
  `table5ClosedCycleG3`, `checkClosedHamCyclePmmg_table5ClosedCycleG3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02529

open SimpleGraph

section ConnectedDiamThree

private lemma edist_le_three_of_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.length ≤ 3) : G.edist u v ≤ 3 :=
  w.edist_le.trans (by exact_mod_cast hw)

private lemma g3V3_exists_adj_opp {n : ℕ} (hn : 2 ≤ n) {u : evenVertexSet n} (hu : u ∈ g3V3 n) :
    ∃ w ∈ g3V3 n, (primeMultipleMissingGraph 3 n).Adj u w ∧
      (u ∈ evenPartX n → w ∈ evenPartY n) ∧ (u ∈ evenPartY n → w ∈ evenPartX n) := by
  let e := (g3V3PathIsoAux n).symm
  let m := (n + 1) / 3 + (n + 2) / 3
  have hm : 2 ≤ m := by omega
  let k := e.symm ⟨u, hu⟩
  have hk_eq : (e k).1 = u := by simp [k, e]
  let k' : Fin m := if k.val = 0 then ⟨1, by omega⟩ else ⟨k.val - 1, by omega⟩
  have hk_adj : (pathGraph m).Adj k k' := by
    rw [pathGraph_adj]
    by_cases h0 : k.val = 0
    · left; simp [k', h0]
    · right; simp [k', h0]; omega
  have hadj : (primeMultipleMissingGraph 3 n).Adj u (e k').1 := by
    rw [← hk_eq]; exact e.map_adj_iff.mpr hk_adj
  have hbip := isBipartiteWith_primeMultipleMissingGraph 3 n
  exact ⟨(e k').1, (e k').2, hadj, fun hX ↦ hbip.mem_of_mem_adj hX hadj,
    fun hY ↦ hbip.symm.mem_of_mem_adj hY hadj⟩

private lemma g3_adj_two_four {n : ℕ} (hn : 2 ≤ n) :
    let v2 : evenVertexSet n := ⟨2, (mem_evenVertexSet_iff n 2).mpr ⟨by decide, by omega, by omega⟩⟩
    let v4 : evenVertexSet n := ⟨4, (mem_evenVertexSet_iff n 4).mpr ⟨by decide, by omega, by omega⟩⟩
    (primeMultipleMissingGraph 3 n).Adj v2 v4 := by
  intro v2 v4
  rw [primeMultipleMissingGraph_adj_iff_mod4, isNonTrivialMultiple_iff_dvd_and_lt (by decide),
    isNonTrivialMultiple_iff_dvd_and_lt (by decide)]
  dsimp [v2, v4]; decide

private lemma g3_edist_le_three {n : ℕ} (u v : evenVertexSet n) :
    (primeMultipleMissingGraph 3 n).edist u v ≤ 3 := by
  let G := primeMultipleMissingGraph 3 n
  have hmem_part : ∀ z : evenVertexSet n, z ∈ evenPartX n ∨ z ∈ evenPartY n := fun z ↦
    (Set.mem_union _ _ _).mp ((Set.ext_iff.mp (evenPartX_union_evenPartY n) z).mpr trivial)
  by_cases hn6 : 6 ≤ n
  · let v10 : evenVertexSet n := ⟨12, (mem_evenVertexSet_iff n 12).mpr ⟨by decide, by omega⟩⟩
    let v20 : evenVertexSet n := ⟨6, (mem_evenVertexSet_iff n 6).mpr ⟨by decide, by omega⟩⟩
    let v2 : evenVertexSet n := ⟨2, (mem_evenVertexSet_iff n 2).mpr ⟨by decide, by omega⟩⟩
    let v4 : evenVertexSet n := ⟨4, (mem_evenVertexSet_iff n 4).mpr ⟨by decide, by omega⟩⟩
    have hv10_mem : v10 ∈ g3V1 n := by rw [mem_g3V1_iff]; dsimp [v10]
    have hv20_mem : v20 ∈ g3V2 n := by rw [mem_g3V2_iff]; dsimp [v20]
    have hv2_mem : v2 ∈ g3V3 n ∩ evenPartY n :=
      ⟨by rw [mem_g3V3_iff]; dsimp [v2]; decide, by rw [mem_evenPartY_iff]; dsimp [v2]⟩
    have hv4_mem : v4 ∈ g3V3 n ∩ evenPartX n :=
      ⟨by rw [mem_g3V3_iff]; dsimp [v4]; decide, by rw [mem_evenPartX_iff]; dsimp [v4]⟩
    have h24 : G.Adj v2 v4 := g3_adj_two_four (by omega)
    have h_v1_any : ∀ x ∈ g3V1 n, ∀ z : evenVertexSet n, G.edist x z ≤ 3 := fun x hx z ↦ by
      rcases (Set.mem_union _ _ _).mp
          ((Set.ext_iff.mp (g3V1_union_g3V2_union_g3V3 n) z).mpr trivial) with (hz1 | hz2) | hz3
      · exact edist_le_three_of_walk (Walk.cons (g3_adj_v3_v1 hv2_mem hx).symm
          (Walk.cons (g3_adj_v3_v1 hv2_mem hz1) Walk.nil)) (by simp)
      · exact edist_le_three_of_walk (Walk.cons (g3_adj_v3_v1 hv2_mem hx).symm
          (Walk.cons h24 (Walk.cons (g3_adj_v3_v2 hv4_mem hz2) Walk.nil))) (by simp)
      · rcases hmem_part z with hzX | hzY
        · obtain ⟨w, hw3, hzw, hwY, _⟩ := g3V3_exists_adj_opp (by omega) hz3
          exact edist_le_three_of_walk (Walk.cons (g3_adj_v3_v1 ⟨hw3, hwY hzX⟩ hx).symm
            (Walk.cons hzw.symm Walk.nil)) (by simp)
        · exact edist_le_three_of_walk
            (Walk.cons (g3_adj_v3_v1 ⟨hz3, hzY⟩ hx).symm Walk.nil) (by simp)
    have h_v2_any : ∀ y ∈ g3V2 n, ∀ z : evenVertexSet n, G.edist y z ≤ 3 := fun y hy z ↦ by
      rcases (Set.mem_union _ _ _).mp
          ((Set.ext_iff.mp (g3V1_union_g3V2_union_g3V3 n) z).mpr trivial) with (hz1 | hz2) | hz3
      · rw [edist_comm]; exact h_v1_any z hz1 y
      · exact edist_le_three_of_walk (Walk.cons (g3_adj_v3_v2 hv4_mem hy).symm
          (Walk.cons (g3_adj_v3_v2 hv4_mem hz2) Walk.nil)) (by simp)
      · rcases hmem_part z with hzX | hzY
        · exact edist_le_three_of_walk
            (Walk.cons (g3_adj_v3_v2 ⟨hz3, hzX⟩ hy).symm Walk.nil) (by simp)
        · obtain ⟨w, hw3, hzw, _, hwX⟩ := g3V3_exists_adj_opp (by omega) hz3
          exact edist_le_three_of_walk (Walk.cons (g3_adj_v3_v2 ⟨hw3, hwX hzY⟩ hy).symm
            (Walk.cons hzw.symm Walk.nil)) (by simp)
    rcases (Set.mem_union _ _ _).mp
        ((Set.ext_iff.mp (g3V1_union_g3V2_union_g3V3 n) u).mpr trivial) with (hu1 | hu2) | hu3
    · exact h_v1_any u hu1 v
    · exact h_v2_any u hu2 v
    · rcases (Set.mem_union _ _ _).mp
          ((Set.ext_iff.mp (g3V1_union_g3V2_union_g3V3 n) v).mpr trivial) with (hv1 | hv2) | hv3
      · rw [edist_comm]; exact h_v1_any v hv1 u
      · rw [edist_comm]; exact h_v2_any v hv2 u
      · rcases hmem_part u with huX | huY <;> rcases hmem_part v with hvX | hvY
        · exact edist_le_three_of_walk (Walk.cons (g3_adj_v3_v2 ⟨hu3, huX⟩ hv20_mem)
            (Walk.cons (g3_adj_v3_v2 ⟨hv3, hvX⟩ hv20_mem).symm Walk.nil)) (by simp)
        · obtain ⟨w, hw3, huw, hwY, _⟩ := g3V3_exists_adj_opp (by omega) hu3
          exact edist_le_three_of_walk (Walk.cons huw
            (Walk.cons (g3_adj_v3_v1 ⟨hw3, hwY huX⟩ hv10_mem)
              (Walk.cons (g3_adj_v3_v1 ⟨hv3, hvY⟩ hv10_mem).symm Walk.nil))) (by simp)
        · obtain ⟨w, hw3, huw, _, hwX⟩ := g3V3_exists_adj_opp (by omega) hu3
          exact edist_le_three_of_walk (Walk.cons huw
            (Walk.cons (g3_adj_v3_v2 ⟨hw3, hwX huY⟩ hv20_mem)
              (Walk.cons (g3_adj_v3_v2 ⟨hv3, hvX⟩ hv20_mem).symm Walk.nil))) (by simp)
        · exact edist_le_three_of_walk (Walk.cons (g3_adj_v3_v1 ⟨hu3, huY⟩ hv10_mem)
            (Walk.cons (g3_adj_v3_v1 ⟨hv3, hvY⟩ hv10_mem).symm Walk.nil)) (by simp)
  · rcases lt_or_ge n 2 with hn2 | hn2
    · have hu_ev := (mem_evenVertexSet_iff n u.1).mp u.2
      have hv_ev := (mem_evenVertexSet_iff n v.1).mp v.2
      rw [show u = v from Subtype.ext (by omega), edist_self]; exact bot_le
    · let v2 : evenVertexSet n :=
        ⟨2, (mem_evenVertexSet_iff n 2).mpr ⟨by decide, by omega, by omega⟩⟩
      let v4 : evenVertexSet n :=
        ⟨4, (mem_evenVertexSet_iff n 4).mpr ⟨by decide, by omega, by omega⟩⟩
      have hadj24 : G.Adj v2 v4 := g3_adj_two_four hn2
      have hadj_x2 : ∀ x ∈ evenPartX n, G.Adj x v2 := fun x hx ↦ by
        have hx4 := (mem_evenPartX_iff n x).mp hx
        have hx_ev := (mem_evenVertexSet_iff n x.1).mp x.2
        rw [primeMultipleMissingGraph_adj_iff_mod4, isNonTrivialMultiple_iff_dvd_and_lt (by decide),
          isNonTrivialMultiple_iff_dvd_and_lt (by decide)]
        dsimp [v2]; rw [Nat.dist_eq_sub_of_le_right hx_ev.2.1]; omega
      have hadj_y4 : ∀ y ∈ evenPartY n, G.Adj y v4 := fun y hy ↦ by
        have hy4 := (mem_evenPartY_iff n y).mp hy
        have hy_ev := (mem_evenVertexSet_iff n y.1).mp y.2
        rw [primeMultipleMissingGraph_adj_iff_mod4, isNonTrivialMultiple_iff_dvd_and_lt (by decide),
          isNonTrivialMultiple_iff_dvd_and_lt (by decide)]
        dsimp [v4]
        rcases le_total y.1 4 with h | h
        · rw [Nat.dist_eq_sub_of_le h]; omega
        · rw [Nat.dist_eq_sub_of_le_right h]; omega
      rcases hmem_part u with huX | huY <;> rcases hmem_part v with hvX | hvY
      · exact edist_le_three_of_walk
          (Walk.cons (hadj_x2 u huX) (Walk.cons (hadj_x2 v hvX).symm Walk.nil)) (by simp)
      · exact edist_le_three_of_walk (Walk.cons (hadj_x2 u huX)
          (Walk.cons hadj24 (Walk.cons (hadj_y4 v hvY).symm Walk.nil))) (by simp)
      · exact edist_le_three_of_walk (Walk.cons (hadj_y4 u huY)
          (Walk.cons hadj24.symm (Walk.cons (hadj_x2 v hvX).symm Walk.nil))) (by simp)
      · exact edist_le_three_of_walk
          (Walk.cons (hadj_y4 u huY) (Walk.cons (hadj_y4 v hvY).symm Walk.nil)) (by simp)

/-- The extended diameter of `G(3, n)` is at most `3` for every `n : ℕ`. -/
theorem ediam_primeMultipleMissingGraph_three_le (n : ℕ) :
    (primeMultipleMissingGraph 3 n).ediam ≤ 3 :=
  ediam_le_of_edist_le fun u v ↦ g3_edist_le_three u v

/-- The diameter of `G(3, n)` is at most `3` for every `n : ℕ`. -/
theorem diam_primeMultipleMissingGraph_three_le (n : ℕ) :
    (primeMultipleMissingGraph 3 n).diam ≤ 3 := by
  rw [diam]
  exact ENat.toNat_le_of_le_natCast (ediam_primeMultipleMissingGraph_three_le n)

/-- The prime multiple missing graph `G(3, n)` is connected for every `n ≥ 1`. -/
theorem connected_primeMultipleMissingGraph_three {n : ℕ} (hn : 1 ≤ n) :
    (primeMultipleMissingGraph 3 n).Connected := by
  have : Nonempty (evenVertexSet n) :=
    ⟨⟨2, (mem_evenVertexSet_iff n 2).mpr ⟨by decide, by omega, by omega⟩⟩⟩
  exact connected_of_ediam_ne_top
    (ne_of_lt ((ediam_primeMultipleMissingGraph_three_le n).trans_lt (by decide)))

end ConnectedDiamThree

section CyclesThree

private lemma walk_four_isCycle {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ w : G.Walk a a, w.IsCycle ∧ w.length = 4 := by
  let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  refine ⟨w, ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.cons_isPath_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.nil, by simp [hda.ne]⟩
      · simp [hcd.ne, hac.symm]
    · simp [hbc.ne, hbd, hab.ne']
  · intro hmem
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2 | h3
    · rcases Sym2.eq_iff.mp h1 with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact hab.ne h1'
      · exact hac h1'
    · rcases Sym2.eq_iff.mp h2 with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact hac h1'
      · exact hda.ne h1'.symm
    · rcases Sym2.eq_iff.mp h3 with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact hda.ne h1'.symm
      · exact hbd h2'

/-- The extended girth of `G(3, n)` equals `4` for every `n ≥ 4`. -/
theorem egirth_primeMultipleMissingGraph_three {n : ℕ} (hn : 4 ≤ n) :
    (primeMultipleMissingGraph 3 n).egirth = 4 := by
  let G := primeMultipleMissingGraph 3 n
  apply le_antisymm
  · let e := primeMultipleMissingGraphInducedEmb (p := 3) hn
    have h24 : G.Adj (e ⟨2, by decide⟩) (e ⟨4, by decide⟩) := e.map_adj_iff.mpr (by decide)
    have h46 : G.Adj (e ⟨4, by decide⟩) (e ⟨6, by decide⟩) := e.map_adj_iff.mpr (by decide)
    have h68 : G.Adj (e ⟨6, by decide⟩) (e ⟨8, by decide⟩) := e.map_adj_iff.mpr (by decide)
    have h82 : G.Adj (e ⟨8, by decide⟩) (e ⟨2, by decide⟩) := e.map_adj_iff.mpr (by decide)
    obtain ⟨w, hw, hlen⟩ := walk_four_isCycle h24 h46 h68 h82
      (fun h ↦ by have := congrArg Subtype.val h; dsimp [e] at this; omega)
      (fun h ↦ by have := congrArg Subtype.val h; dsimp [e] at this; omega)
    exact hw.egirth_le_length.trans (by exact_mod_cast le_of_eq hlen)
  · rw [le_egirth]
    intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := by
      intro hlen
      have hbip := isBipartiteWith_primeMultipleMissingGraph 3 n
      have hadj01 : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
      have hadj12 : G.Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
      have hadj23 : G.Adj (w.getVert 2) (w.getVert (2 + 1)) := w.adj_getVert_succ (by omega)
      have hget3 : w.getVert (2 + 1) = a :=
        (congrArg w.getVert hlen.symm).trans (Walk.getVert_length w)
      rw [Walk.getVert_zero] at hadj01; rw [hget3] at hadj23
      rcases (Set.mem_union _ _ _).mp
          ((Set.ext_iff.mp (evenPartX_union_evenPartY n) a).mpr trivial) with haX | haY
      · exact Set.disjoint_left.mp hbip.disjoint haX
          (hbip.mem_of_mem_adj (hbip.mem_of_mem_adj' (hbip.mem_of_mem_adj haX hadj01) hadj12.symm)
            hadj23)
      · exact Set.disjoint_right.mp hbip.disjoint haY
          (hbip.mem_of_mem_adj' (hbip.mem_of_mem_adj (hbip.mem_of_mem_adj' haY hadj01.symm) hadj12)
            hadj23.symm)
    exact_mod_cast (by omega : 4 ≤ w.length)

/-- The girth of `G(3, n)` equals `4` for every `n ≥ 4`. -/
theorem girth_primeMultipleMissingGraph_three {n : ℕ} (hn : 4 ≤ n) :
    (primeMultipleMissingGraph 3 n).girth = 4 := by
  rw [girth, egirth_primeMultipleMissingGraph_three hn]; rfl

private lemma path_bipartite_parity {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) {m : ℕ} {s : Set V}
    (e : pathGraph m ≃g G.induce s) (hm : 0 < m) :
    ((e ⟨0, hm⟩).1 ∈ X → ∀ k : Fin m, (k.val % 2 = 0 → (e k).1 ∈ X) ∧
      (k.val % 2 = 1 → (e k).1 ∈ Y)) ∧
      ((e ⟨0, hm⟩).1 ∈ Y → ∀ k : Fin m, (k.val % 2 = 0 → (e k).1 ∈ Y) ∧
        (k.val % 2 = 1 → (e k).1 ∈ X)) := by
  have step : ∀ k (hk : k < m),
      ((e ⟨0, hm⟩).1 ∈ X → (k % 2 = 0 → (e ⟨k, hk⟩).1 ∈ X) ∧
        (k % 2 = 1 → (e ⟨k, hk⟩).1 ∈ Y)) ∧
      ((e ⟨0, hm⟩).1 ∈ Y → (k % 2 = 0 → (e ⟨k, hk⟩).1 ∈ Y) ∧
        (k % 2 = 1 → (e ⟨k, hk⟩).1 ∈ X)) := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨fun hX ↦ ⟨fun _ ↦ hX, fun h1 ↦ by omega⟩,
        fun hY ↦ ⟨fun _ ↦ hY, fun h1 ↦ by omega⟩⟩
    | succ k ih =>
      intro hk; obtain ⟨ihX, ihY⟩ := ih (by omega)
      have hadj : G.Adj (e ⟨k, by omega⟩).1 (e ⟨k + 1, hk⟩).1 :=
        e.map_adj_iff.mpr ((pathGraph_adj).mpr (Or.inl rfl))
      exact ⟨fun h0 ↦ ⟨fun _ ↦ hB.mem_of_mem_adj' ((ihX h0).2 (by omega)) hadj.symm,
          fun _ ↦ hB.mem_of_mem_adj ((ihX h0).1 (by omega)) hadj⟩,
        fun h0 ↦ ⟨fun _ ↦ hB.mem_of_mem_adj ((ihY h0).2 (by omega)) hadj,
          fun _ ↦ hB.mem_of_mem_adj' ((ihY h0).1 (by omega)) hadj.symm⟩⟩
  exact ⟨fun hX k ↦ (step k.val k.isLt).1 hX, fun hY k ↦ (step k.val k.isLt).2 hY⟩

/-- Every vertex of `G(3, n)` (`6 ≤ n`) belongs to a `4`-cycle. -/
theorem exists_four_cycle_mem_support_primeMultipleMissingGraph_three {n : ℕ} (hn : 6 ≤ n)
    (v : evenVertexSet n) :
    ∃ c : (primeMultipleMissingGraph 3 n).Walk v v, c.IsCycle ∧ c.length = 4 := by
  let G := primeMultipleMissingGraph 3 n
  let e := (g3V3PathIsoAux n).symm
  let m := (n + 1) / 3 + (n + 2) / 3
  have hm_pos : 0 < m := by omega
  have hm4 : 4 ≤ m := by omega
  have hpar := path_bipartite_parity (isBipartiteWith_primeMultipleMissingGraph 3 n) e hm_pos
  have hbip := isBipartiteWith_primeMultipleMissingGraph 3 n
  have h_chain : ∀ (hnot3 : v ∉ g3V3 n) (a : ℕ) (ha : a + 2 < m),
      G.Adj v (e ⟨a, by omega⟩).1 → G.Adj (e ⟨a + 2, ha⟩).1 v →
      ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 4 := fun hnot3 a ha hv0 h2v ↦
    walk_four_isCycle hv0 (e.map_adj_iff.mpr ((pathGraph_adj).mpr (Or.inl rfl)))
      (e.map_adj_iff.mpr ((pathGraph_adj).mpr (Or.inl rfl))) h2v
      (fun h ↦ hnot3 (h ▸ (e ⟨a + 1, by omega⟩).2))
      (fun h ↦ by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega)
  have h0_part := (Set.ext_iff.mp (evenPartX_union_evenPartY n) (e ⟨0, hm_pos⟩).1).mpr trivial
  rcases (Set.mem_union _ _ _).mp
      ((Set.ext_iff.mp (g3V1_union_g3V2_union_g3V3 n) v).mpr trivial) with (hv1 | hv2) | hv3
  · have hn3 := Set.disjoint_left.mp (disjoint_g3V1_g3V3 n) hv1
    rcases (Set.mem_union _ _ _).mp h0_part with h0X | h0Y
    · exact h_chain hn3 1 (by omega)
        (g3_adj_v3_v1 ⟨(e _).2, (hpar.1 h0X ⟨1, by omega⟩).2 (by dsimp)⟩ hv1).symm
        (g3_adj_v3_v1 ⟨(e _).2, (hpar.1 h0X ⟨3, by omega⟩).2 (by dsimp)⟩ hv1)
    · exact h_chain hn3 0 (by omega)
        (g3_adj_v3_v1 ⟨(e _).2, (hpar.2 h0Y ⟨0, hm_pos⟩).1 (by dsimp)⟩ hv1).symm
        (g3_adj_v3_v1 ⟨(e _).2, (hpar.2 h0Y ⟨2, by omega⟩).1 (by dsimp)⟩ hv1)
  · have hn3 := Set.disjoint_left.mp (disjoint_g3V2_g3V3 n) hv2
    rcases (Set.mem_union _ _ _).mp h0_part with h0X | h0Y
    · exact h_chain hn3 0 (by omega)
        (g3_adj_v3_v2 ⟨(e _).2, (hpar.1 h0X ⟨0, hm_pos⟩).1 (by dsimp)⟩ hv2).symm
        (g3_adj_v3_v2 ⟨(e _).2, (hpar.1 h0X ⟨2, by omega⟩).1 (by dsimp)⟩ hv2)
    · exact h_chain hn3 1 (by omega)
        (g3_adj_v3_v2 ⟨(e _).2, (hpar.2 h0Y ⟨1, by omega⟩).2 (by dsimp)⟩ hv2).symm
        (g3_adj_v3_v2 ⟨(e _).2, (hpar.2 h0Y ⟨3, by omega⟩).2 (by dsimp)⟩ hv2)
  · let k := e.symm ⟨v, hv3⟩
    have hk_eq : (e k).1 = v := by simp [k, e]
    obtain ⟨k1, k2, hk1, hk2, hne_02⟩ :
        ∃ k1 k2 : Fin m, (pathGraph m).Adj k k1 ∧ (pathGraph m).Adj k1 k2 ∧ k ≠ k2 := by
      have hk_lt : k.val < m := k.isLt
      by_cases hlt : k.val + 2 < m
      · exact ⟨⟨k.val + 1, by omega⟩, ⟨k.val + 2, hlt⟩, (pathGraph_adj).mpr (Or.inl rfl),
          (pathGraph_adj).mpr (Or.inl rfl),
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨k.val - 1, by omega⟩, ⟨k.val - 2, by omega⟩,
          (pathGraph_adj).mpr (Or.inr (by dsimp; omega)),
          (pathGraph_adj).mpr (Or.inr (by dsimp; omega)),
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    have hvk1 : G.Adj v (e k1).1 := by rw [← hk_eq]; exact e.map_adj_iff.mpr hk1
    have hk12 : G.Adj (e k1).1 (e k2).1 := e.map_adj_iff.mpr hk2
    have hvk2_ne : v ≠ (e k2).1 := fun h ↦ hne_02 (e.injective (Subtype.ext (hk_eq ▸ h)))
    rcases (Set.mem_union _ _ _).mp
        ((Set.ext_iff.mp (evenPartX_union_evenPartY n) v).mpr trivial) with hvX | hvY
    · obtain ⟨u, hu⟩ := g3V2_nonempty (by omega : 3 ≤ n)
      exact walk_four_isCycle hvk1 hk12
        (g3_adj_v3_v2 ⟨(e k2).2, hbip.symm.mem_of_mem_adj (hbip.mem_of_mem_adj hvX hvk1) hk12⟩ hu)
        (g3_adj_v3_v2 ⟨hv3, hvX⟩ hu).symm hvk2_ne
        fun h ↦ Set.disjoint_right.mp (disjoint_g3V2_g3V3 n) (h ▸ (e k1).2) hu
    · obtain ⟨u, hu⟩ := g3V1_nonempty hn
      exact walk_four_isCycle hvk1 hk12
        (g3_adj_v3_v1 ⟨(e k2).2, hbip.mem_of_mem_adj (hbip.symm.mem_of_mem_adj hvY hvk1) hk12⟩ hu)
        (g3_adj_v3_v1 ⟨hv3, hvY⟩ hu).symm hvk2_ne
        fun h ↦ Set.disjoint_right.mp (disjoint_g3V1_g3V3 n) (h ▸ (e k1).2) hu

/-- For every `n ≥ 8`, `G(3, n)` contains an induced `6`-cycle (`(2, 8, 6, 16, 10, 12)`). -/
theorem hasInducedCycle_six_primeMultipleMissingGraph_three {n : ℕ} (hn : 8 ≤ n) :
    (primeMultipleMissingGraph 3 n).HasInducedCycle 6 := by
  let v : Fin 6 → evenVertexSet 8
    | 0 => ⟨2, by decide⟩ | 1 => ⟨8, by decide⟩ | 2 => ⟨6, by decide⟩
    | 3 => ⟨16, by decide⟩ | 4 => ⟨10, by decide⟩ | 5 => ⟨12, by decide⟩
  have h8 : (primeMultipleMissingGraph 3 8).HasInducedCycle 6 :=
    ⟨⟨⟨v, by decide⟩, (by decide : ∀ i j : Fin 6,
      (primeMultipleMissingGraph 3 8).Adj (v i) (v j) ↔ (cycleGraph 6).Adj i j) _ _⟩⟩
  exact h8.of_embedding (primeMultipleMissingGraphInducedEmb hn)

private lemma cycleGraph_even_bipartite_counts {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (hB : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    {r : ℕ} (hr_even : Even r) (hr3 : 3 ≤ r) (e : cycleGraph r ↪g G) :
    (Finset.univ.filter fun i : Fin r ↦ e i ∈ X).card = r / 2 ∧
    (Finset.univ.filter fun i : Fin r ↦ e i ∈ Y).card = r / 2 := by
  have hstep : ∀ k (hk : k < r),
      (e ⟨0, by omega⟩ ∈ X → (k % 2 = 0 → e ⟨k, hk⟩ ∈ X) ∧ (k % 2 = 1 → e ⟨k, hk⟩ ∈ Y)) ∧
      (e ⟨0, by omega⟩ ∈ Y → (k % 2 = 0 → e ⟨k, hk⟩ ∈ Y) ∧ (k % 2 = 1 → e ⟨k, hk⟩ ∈ X)) := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨fun hX ↦ ⟨fun _ ↦ hX, fun h1 ↦ by omega⟩,
        fun hY ↦ ⟨fun _ ↦ hY, fun h1 ↦ by omega⟩⟩
    | succ k ih =>
      intro hk; obtain ⟨ihX, ihY⟩ := ih (by omega)
      have hcadj : (cycleGraph r).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        rw [cycleGraph_adj']; right
        rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (Nat.le_succ k))]; simp
      have hadj := e.map_adj_iff.mpr hcadj
      refine ⟨fun h0 ↦ ⟨fun _ ↦ hB.mem_of_mem_adj' ((ihX h0).2 (by omega)) hadj.symm,
        fun _ ↦ hB.mem_of_mem_adj ((ihX h0).1 (by omega)) hadj⟩,
        fun h0 ↦ ⟨fun _ ↦ hB.mem_of_mem_adj ((ihY h0).2 (by omega)) hadj,
        fun _ ↦ hB.mem_of_mem_adj' ((ihY h0).1 (by omega)) hadj.symm⟩⟩
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hr_even
  have hcard_par : ∀ rem : ℕ, rem < 2 →
      (Finset.univ.filter fun i : Fin r ↦ i.val % 2 = rem).card = m := fun rem hrem ↦ by
    rw [← Fintype.card_fin m]
    refine Finset.card_bij (fun i _ ↦ ⟨i.val / 2, by have := i.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ hi₁ _ hi₂ heq ↦ by
        rw [Finset.mem_filter] at hi₁ hi₂
        have h1 := congrArg Fin.val heq; dsimp at h1; exact Fin.ext (by omega))
      fun j _ ↦ ⟨⟨2 * j.val + rem, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
  have hdisj := Set.disjoint_left.mp hB.disjoint
  have mkEq : ∀ (P Q : Fin r → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ i, P i ↔ Q i) →
      (Finset.univ.filter P).card = (Finset.univ.filter Q).card := fun P Q _ _ hPQ ↦ by
    congr 1; ext i; simp [hPQ i]
  rcases (Set.mem_union _ _ _).mp ((Set.ext_iff.mp hcov (e ⟨0, by omega⟩)).mpr trivial) with
    h0X | h0Y
  · rw [mkEq (fun i ↦ e i ∈ X) (fun i ↦ i.val % 2 = 0) fun i ↦
        ⟨fun hiX ↦ by by_contra h1; exact hdisj hiX ((hstep i.val i.isLt).1 h0X |>.2 (by omega)),
         fun h0 ↦ (hstep i.val i.isLt).1 h0X |>.1 h0⟩,
      mkEq (fun i ↦ e i ∈ Y) (fun i ↦ i.val % 2 = 1) fun i ↦
        ⟨fun hiY ↦ by by_contra h0; exact hdisj ((hstep i.val i.isLt).1 h0X |>.1 (by omega)) hiY,
         fun h1 ↦ (hstep i.val i.isLt).1 h0X |>.2 h1⟩,
      hcard_par 0 (by omega), hcard_par 1 (by omega), hm, Nat.mul_div_right _ zero_lt_two]
    exact ⟨rfl, rfl⟩
  · rw [mkEq (fun i ↦ e i ∈ X) (fun i ↦ i.val % 2 = 1) fun i ↦
        ⟨fun hiX ↦ by by_contra h0; exact hdisj hiX ((hstep i.val i.isLt).2 h0Y |>.1 (by omega)),
         fun h1 ↦ (hstep i.val i.isLt).2 h0Y |>.2 h1⟩,
      mkEq (fun i ↦ e i ∈ Y) (fun i ↦ i.val % 2 = 0) fun i ↦
        ⟨fun hiY ↦ by by_contra h1; exact hdisj ((hstep i.val i.isLt).2 h0Y |>.2 (by omega)) hiY,
         fun h0 ↦ (hstep i.val i.isLt).2 h0Y |>.1 h0⟩,
      hcard_par 1 (by omega), hcard_par 0 (by omega), hm, Nat.mul_div_right _ zero_lt_two]
    exact ⟨rfl, rfl⟩

private lemma fin_sub_one_val {r : ℕ} [NeZero r] (hr : 2 ≤ r) (x : Fin r) :
    (x - 1).val = if x.val = 0 then r - 1 else x.val - 1 := by
  have h1val : (1 : Fin r).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  by_cases h0 : x.val = 0
  · simp only [h0, ↓reduceIte]
    have hlt : x < 1 := by rw [Fin.lt_def, h0, h1val]; exact zero_lt_one
    rw [Fin.coe_sub_iff_lt.mpr hlt, h0, h1val]; omega
  · simp only [h0, ↓reduceIte]
    have hle : (1 : Fin r) ≤ x := by rw [Fin.le_def, h1val]; omega
    rw [Fin.sub_val_of_le hle, h1val]

private lemma fin_add_one_val {r : ℕ} [NeZero r] (hr : 2 ≤ r) (x : Fin r) :
    (x + 1).val = if x.val + 1 = r then 0 else x.val + 1 := by
  have h1val : (1 : Fin r).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1val]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

private lemma cycleGraph_pair_eq_imp {r : ℕ} [NeZero r] (hr : 5 ≤ r) {a b : Fin r}
    (h : ({a - 1, a + 1} : Finset (Fin r)) = {b - 1, b + 1}) : a = b := by
  have hm1 : a - 1 ∈ ({b - 1, b + 1} : Finset (Fin r)) := h ▸ by simp
  have hp1 : a + 1 ∈ ({b - 1, b + 1} : Finset (Fin r)) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hp1
  have ha_lt := a.isLt; have hb_lt := b.isLt
  have ham := fin_sub_one_val (by omega) a; have hap := fin_add_one_val (by omega) a
  have hbm := fin_sub_one_val (by omega) b; have hbp := fin_add_one_val (by omega) b
  rcases hm1 with hm1 | hm1
  · have hval := congrArg Fin.val hm1; rw [ham, hbm] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  · rcases hp1 with hp1 | hp1
    · exfalso
      have h1 := congrArg Fin.val hm1; have h2 := congrArg Fin.val hp1
      rw [ham, hbp] at h1; rw [hap, hbm] at h2
      split_ifs at h1 h2 <;> omega
    · have hval := congrArg Fin.val hp1; rw [hap, hbp] at hval
      split_ifs at hval <;> exact Fin.ext (by omega)

/-- For every `r > 6` and every `n : ℕ`, `G(3, n)` contains no induced `r`-cycle. -/
theorem not_hasInducedCycle_primeMultipleMissingGraph_three_of_six_lt {n r : ℕ} (hr : 6 < r) :
    ¬ (primeMultipleMissingGraph 3 n).HasInducedCycle r := by
  classical
  rintro ⟨e⟩
  let G := primeMultipleMissingGraph 3 n
  have hr_even : Even r := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨m, hm⟩ : ∃ m, r = 2 * m + 3 := ⟨(r - 3) / 2, by have := Nat.odd_iff.mp hodd; omega⟩
    exact (isBipartite_primeMultipleMissingGraph 3 n).not_hasInducedCycle_odd m ⟨hm ▸ e⟩
  have hr8 : 8 ≤ r := by obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hr_even; omega
  have : NeZero r := ⟨by omega⟩
  obtain ⟨hcX, hcY⟩ := cycleGraph_even_bipartite_counts
    (isBipartiteWith_primeMultipleMissingGraph 3 n) (evenPartX_union_evenPartY n)
    hr_even (by omega) e
  let S1 := Finset.univ.filter fun i : Fin r ↦ e i ∈ g3V1 n
  let S2 := Finset.univ.filter fun i : Fin r ↦ e i ∈ g3V2 n
  let S3X := Finset.univ.filter fun i : Fin r ↦ e i ∈ g3V3 n ∩ evenPartX n
  let S3Y := Finset.univ.filter fun i : Fin r ↦ e i ∈ g3V3 n ∩ evenPartY n
  have hcov_fn : ∀ v, v ∈ g3V1 n ∨ v ∈ g3V2 n ∨ v ∈ g3V3 n := fun v ↦ by
    rcases (Set.mem_union _ _ _).mp
        ((Set.ext_iff.mp (g3V1_union_g3V2_union_g3V3 n) v).mpr trivial) with (h1 | h2) | h3
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr h3)
  have hcardX : S1.card + S3X.card = r / 2 := by
    rw [← hcX, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦
      Set.disjoint_left.mp (disjoint_g3V1_g3V3 n) h1 h3.1)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hiX ↦ ?_⟩
    · rintro (h1 | ⟨_, hiX⟩)
      · exact g3V1_subset_evenPartX n h1
      · exact hiX
    · rcases hcov_fn (e i) with h1 | h2 | h3
      · exact .inl h1
      · exact (Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n) hiX
          (g3V2_subset_evenPartY n h2)).elim
      · exact .inr ⟨h3, hiX⟩
  have hcardY : S2.card + S3Y.card = r / 2 := by
    rw [← hcY, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦
      Set.disjoint_left.mp (disjoint_g3V2_g3V3 n) h2 h3.1)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hiY ↦ ?_⟩
    · rintro (h2 | ⟨_, hiY⟩)
      · exact g3V2_subset_evenPartY n h2
      · exact hiY
    · rcases hcov_fn (e i) with h1 | h2 | h3
      · exact (Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n)
          (g3V1_subset_evenPartX n h1) hiY).elim
      · exact .inl h2
      · exact .inr ⟨h3, hiY⟩
  have hns : ∀ i : Fin r, (cycleGraph r).neighborSet i = {i - 1, i + 1} := fun i ↦ by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    exact cycleGraph_neighborSet
  have hS3_nbr : ∀ {A P : Set (evenVertexSet n)} (SA SP : Finset (Fin r)),
      (∀ i, i ∈ SA ↔ e i ∈ A) → (∀ j, j ∈ SP ↔ e j ∈ g3V3 n ∩ P) → A ⊆ g3V1 n ∪ g3V2 n →
      (∀ u ∈ A, ∀ w, G.Adj u w → w ∈ P) → (∀ u ∈ A, ∀ w ∈ g3V3 n ∩ P, G.Adj u w) →
      ∀ i ∈ SA, SP = {i - 1, i + 1} := by
    intro A P SA SP hSA hSP hA12 hopp hadj_all i hi
    have hiA : e i ∈ A := (hSA i).mp hi
    ext j; rw [hSP j]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · have hadj := e.map_adj_iff.mp (hadj_all (e i) hiA (e j) hj)
      rwa [← mem_neighborSet, hns] at hadj
    · have hadj_g : G.Adj (e i) (e j) :=
        e.map_adj_iff.mpr (by rw [← mem_neighborSet, hns]; exact hj)
      rcases hcov_fn (e j) with h1 | h2 | h3
      · exact (g3V1_union_g3V2_isIndepSet n (hA12 hiA) (.inl h1) hadj_g.ne hadj_g).elim
      · exact (g3V1_union_g3V2_isIndepSet n (hA12 hiA) (.inr h2) hadj_g.ne hadj_g).elim
      · exact ⟨h3, hopp (e i) hiA (e j) hadj_g⟩
  have hbip := isBipartiteWith_primeMultipleMissingGraph 3 n
  have hS3Y_eq : ∀ i ∈ S1, S3Y = {i - 1, i + 1} :=
    hS3_nbr S1 S3Y (fun _ ↦ by simp [S1]) (fun _ ↦ by simp [S3Y]) Set.subset_union_left
      (fun _ hu _ h ↦ hbip.mem_of_mem_adj (g3V1_subset_evenPartX n hu) h)
      (fun _ hu _ hw ↦ (g3_adj_v3_v1 hw hu).symm)
  have hS3X_eq : ∀ i ∈ S2, S3X = {i - 1, i + 1} :=
    hS3_nbr S2 S3X (fun _ ↦ by simp [S2]) (fun _ ↦ by simp [S3X]) Set.subset_union_right
      (fun _ hu _ h ↦ hbip.symm.mem_of_mem_adj (g3V2_subset_evenPartY n hu) h)
      (fun _ hu _ hw ↦ (g3_adj_v3_v2 hw hu).symm)
  have hS1_card_le : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    cycleGraph_pair_eq_imp (by omega) ((hS3Y_eq a ha).symm.trans (hS3Y_eq b hb))
  have hS2_card_le : S2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    cycleGraph_pair_eq_imp (by omega) ((hS3X_eq a ha).symm.trans (hS3X_eq b hb))
  by_cases h1 : S1.Nonempty
  · obtain ⟨i₁, hi₁⟩ := h1
    have hS3Y_le : S3Y.card ≤ 2 := by rw [hS3Y_eq i₁ hi₁]; exact Finset.card_le_two
    obtain ⟨i₂, hi₂⟩ : S2.Nonempty := Finset.card_pos.mp (by omega)
    have hS3X_le : S3X.card ≤ 2 := by rw [hS3X_eq i₂ hi₂]; exact Finset.card_le_two
    omega
  · by_cases h2 : S2.Nonempty
    · obtain ⟨i₂, hi₂⟩ := h2
      have hS3X_le : S3X.card ≤ 2 := by rw [hS3X_eq i₂ hi₂]; exact Finset.card_le_two
      exact h1 (Finset.card_pos.mp (by omega))
    · have h_all_V3 : ∀ i : Fin r, e i ∈ g3V3 n := fun i ↦ by
        rcases hcov_fn (e i) with hi1 | hi2 | hi3
        · exact (h1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩⟩).elim
        · exact (h2 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩⟩).elim
        · exact hi3
      let embPath : cycleGraph r ↪g pathGraph ((n + 1) / 3 + (n + 2) / 3) :=
        { toFun := fun i ↦ g3V3PathIsoAux n ⟨e i, h_all_V3 i⟩
          inj' := fun i j hij ↦
            e.injective (congrArg Subtype.val ((g3V3PathIsoAux n).injective hij))
          map_rel_iff' := fun {i j} ↦
            ((g3V3PathIsoAux n).map_rel_iff' (a := ⟨e i, h_all_V3 i⟩)
              (b := ⟨e j, h_all_V3 j⟩)).trans e.map_adj_iff }
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
      exact isAcyclic_pathGraph ((n + 1) / 3 + (n + 2) / 3)
        ((cycleGraph.cycle r').map embPath.toHom) (cycleGraph.isCycle_cycle.map embPath.injective)

end CyclesThree

section HamiltonianThree

private def isG3CyclicList (n : ℕ) (L : List (evenVertexSet n)) : Prop :=
  L.length = n ∧ L.Nodup ∧
    L.IsChain (primeMultipleMissingGraph 3 n).Adj ∧
    ∃ (v x : evenVertexSet n) (hne : L ≠ []),
      L.head hne = v ∧ v ∈ g3V2 n ∧
      L.getLast hne = x ∧ x ∈ g3V3 n ∧ x ∈ evenPartX n ∧
      (primeMultipleMissingGraph 3 n).Adj x v

private lemma g3_base_four : ∃ L, isG3CyclicList 4 L :=
  ⟨[⟨6, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩],
    rfl, by decide, by decide, ⟨6, by decide⟩, ⟨8, by decide⟩, List.cons_ne_nil _ _,
    rfl, by decide, rfl, by decide, by rw [mem_evenPartX_iff]; decide, by decide⟩

private lemma g3_base_six : ∃ L, isG3CyclicList 6 L :=
  ⟨[⟨6, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩,
    ⟨2, by decide⟩, ⟨8, by decide⟩],
    rfl, by decide, by decide, ⟨6, by decide⟩, ⟨8, by decide⟩, List.cons_ne_nil _ _,
    rfl, by decide, rfl, by decide, by rw [mem_evenPartX_iff]; decide, by decide⟩

private lemma g3_base_eight : ∃ L, isG3CyclicList 8 L :=
  ⟨[⟨6, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩,
    ⟨14, by decide⟩, ⟨12, by decide⟩, ⟨10, by decide⟩, ⟨16, by decide⟩],
    rfl, by decide, by decide, ⟨6, by decide⟩, ⟨16, by decide⟩, List.cons_ne_nil _ _,
    rfl, by decide, rfl, by decide, by rw [mem_evenPartX_iff]; decide, by decide⟩

private lemma g3_adj_consec_six_pair {n : ℕ} {a b : evenVertexSet n}
    (hmod4 : (a.1 + b.1) % 4 = 2) (h3 : a.1 % 6 ≠ 0) (hdist : Nat.dist a.1 b.1 = 6) :
    (primeMultipleMissingGraph 3 n).Adj a b := by
  have ha_ev := Nat.even_iff.mp ((mem_evenVertexSet_iff n a.1).mp a.2).1
  rw [primeMultipleMissingGraph_adj_iff_mod4, isNonTrivialMultiple_iff_dvd_and_lt (by decide),
    isNonTrivialMultiple_iff_dvd_and_lt (by decide)]
  refine ⟨hmod4, fun ⟨⟨k, hk⟩, _⟩ ↦ ?_, ?_⟩
  · rcases le_total a.1 b.1 with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hdist; omega
    · rw [Nat.dist_eq_sub_of_le_right h] at hdist; omega
  · rw [hdist]; decide

private def g3NewVert {n : ℕ} (d : Fin 6) : evenVertexSet (n + 6) :=
  ⟨2 * n + 2 * (d.val + 1), (mem_evenVertexSet_iff (n + 6) (2 * n + 2 * (d.val + 1))).mpr
    ⟨by rw [show 2 * n + 2 * (d.val + 1) = 2 * (n + d.val + 1) by ring]; exact even_two_mul _,
     by omega, by omega⟩⟩

private lemma g3NewVert_nodup_and_gt {n : ℕ} {d1 d2 d3 d4 d5 d6 : Fin 6}
    (hnd : ([d1, d2, d3, d4, d5, d6] : List (Fin 6)).Nodup) :
    let P := ([d1, d2, d3, d4, d5, d6] : List (Fin 6)).map (g3NewVert (n := n))
    (∀ z ∈ P, 2 * n < z.1) ∧ P.Nodup := by
  have hinj : Function.Injective (g3NewVert (n := n)) := fun a b h ↦ by
    have hv := congrArg Subtype.val h; change 2 * n + _ = 2 * n + _ at hv
    exact Fin.ext (by omega)
  refine ⟨fun z hz ↦ ?_, hnd.map hinj⟩
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz
  change 2 * n < 2 * n + 2 * (d.val + 1); omega

private lemma g3_six_new_block {n : ℕ} (heven : Even n) :
    ∃ (vn un x1 y1 x2 y2 : evenVertexSet (n + 6)),
      let P : List (evenVertexSet (n + 6)) := [vn, x2, y2, un, y1, x1]
      (∀ z ∈ P, 2 * n < z.1) ∧ P.Nodup ∧
      vn ∈ g3V2 (n + 6) ∧ un ∈ g3V1 (n + 6) ∧
      x2 ∈ g3V3 (n + 6) ∩ evenPartX (n + 6) ∧ y2 ∈ g3V3 (n + 6) ∩ evenPartY (n + 6) ∧
      y1 ∈ g3V3 (n + 6) ∩ evenPartY (n + 6) ∧ x1 ∈ g3V3 (n + 6) ∩ evenPartX (n + 6) ∧
      Nat.dist x2.1 y2.1 = 6 ∧ Nat.dist y1.1 x1.1 = 6 := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp heven
  have hdist_add : ∀ a b : ℕ, Nat.dist (2 * n + a) (2 * n + b) = Nat.dist a b := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le (by omega), Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.dist_eq_sub_of_le_right h]; omega
  have hrem : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by omega
  rcases hrem with h0 | h2 | h4
  · obtain ⟨hgt, hnd⟩ := g3NewVert_nodup_and_gt (n := n)
      (by decide : ([2, 1, 4, 5, 0, 3] : List (Fin 6)).Nodup)
    exact ⟨_, _, _, _, _, _, hgt, hnd,
      by rw [mem_g3V2_iff]; change (2 * n + 6) % 12 = 6; omega,
      by rw [mem_g3V1_iff]; change (2 * n + 12) % 12 = 0; omega,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 4) % 6 ≠ 0; omega,
       by rw [mem_evenPartX_iff]; change (2 * n + 4) % 4 = 0; omega⟩,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 10) % 6 ≠ 0; omega,
       by rw [mem_evenPartY_iff]; change (2 * n + 10) % 4 = 2; omega⟩,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 2) % 6 ≠ 0; omega,
       by rw [mem_evenPartY_iff]; change (2 * n + 2) % 4 = 2; omega⟩,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 8) % 6 ≠ 0; omega,
       by rw [mem_evenPartX_iff]; change (2 * n + 8) % 4 = 0; omega⟩,
      (hdist_add 4 10).trans (by decide), (hdist_add 2 8).trans (by decide)⟩
  · obtain ⟨hgt, hnd⟩ := g3NewVert_nodup_and_gt (n := n)
      (by decide : ([0, 5, 2, 3, 4, 1] : List (Fin 6)).Nodup)
    exact ⟨_, _, _, _, _, _, hgt, hnd,
      by rw [mem_g3V2_iff]; change (2 * n + 2) % 12 = 6; omega,
      by rw [mem_g3V1_iff]; change (2 * n + 8) % 12 = 0; omega,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 12) % 6 ≠ 0; omega,
       by rw [mem_evenPartX_iff]; change (2 * n + 12) % 4 = 0; omega⟩,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 6) % 6 ≠ 0; omega,
       by rw [mem_evenPartY_iff]; change (2 * n + 6) % 4 = 2; omega⟩,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 10) % 6 ≠ 0; omega,
       by rw [mem_evenPartY_iff]; change (2 * n + 10) % 4 = 2; omega⟩,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 4) % 6 ≠ 0; omega,
       by rw [mem_evenPartX_iff]; change (2 * n + 4) % 4 = 0; omega⟩,
      (hdist_add 12 6).trans (by decide), (hdist_add 10 4).trans (by decide)⟩
  · obtain ⟨hgt, hnd⟩ := g3NewVert_nodup_and_gt (n := n)
      (by decide : ([4, 3, 0, 1, 2, 5] : List (Fin 6)).Nodup)
    exact ⟨_, _, _, _, _, _, hgt, hnd,
      by rw [mem_g3V2_iff]; change (2 * n + 10) % 12 = 6; omega,
      by rw [mem_g3V1_iff]; change (2 * n + 4) % 12 = 0; omega,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 8) % 6 ≠ 0; omega,
       by rw [mem_evenPartX_iff]; change (2 * n + 8) % 4 = 0; omega⟩,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 2) % 6 ≠ 0; omega,
       by rw [mem_evenPartY_iff]; change (2 * n + 2) % 4 = 2; omega⟩,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 6) % 6 ≠ 0; omega,
       by rw [mem_evenPartY_iff]; change (2 * n + 6) % 4 = 2; omega⟩,
      ⟨by rw [mem_g3V3_iff]; change (2 * n + 12) % 6 ≠ 0; omega,
       by rw [mem_evenPartX_iff]; change (2 * n + 12) % 4 = 0; omega⟩,
      (hdist_add 8 2).trans (by decide), (hdist_add 6 12).trans (by decide)⟩

private lemma isChain_map_emb {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) :
    ∀ l : List α, l.IsChain r → (l.map f).IsChain s
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    simpa [List.isChain_cons_cons] using ⟨hf a b h.1, isChain_map_emb f hf (b :: t) h.2⟩

private lemma g3_step_six {n : ℕ} (heven : Even n) (L : List (evenVertexSet n))
    (hL : isG3CyclicList n L) :
    ∃ L', isG3CyclicList (n + 6) L' := by
  obtain ⟨hlen, hnd, hchainL, v₀, x₀, hne, hhead, hv₀, hlast, hx₀3, hx₀X, _⟩ := hL
  obtain ⟨vn, un, x1, y1, x2, y2, hgt, hndP, hvn, hun, hx2, hy2, hy1, hx1, hd2, hd1⟩ :=
    g3_six_new_block heven
  let incl := primeMultipleMissingGraphInducedEmb (p := 3) (by omega : n ≤ n + 6)
  let L_lift := L.map incl
  have hdisj : ∀ a ∈ ([vn, x2, y2, un, y1, x1] : List (evenVertexSet (n + 6))),
      ∀ b ∈ L_lift, a ≠ b := by
    intro a ha b hb heq
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
    have hw_le := ((mem_evenVertexSet_iff n w.1).mp w.2).2.2
    have ha_gt := hgt a ha
    rw [heq] at ha_gt
    change 2 * n < w.1 at ha_gt; omega
  have hadj01 : (primeMultipleMissingGraph 3 (n + 6)).Adj vn x2 := (g3_adj_v3_v2 hx2 hvn).symm
  have hadj12 : (primeMultipleMissingGraph 3 (n + 6)).Adj x2 y2 := by
    have hx2_4 := (mem_evenPartX_iff _ x2).mp hx2.2
    have hy2_4 := (mem_evenPartY_iff _ y2).mp hy2.2
    exact g3_adj_consec_six_pair (by omega) ((mem_g3V3_iff _ x2).mp hx2.1) hd2
  have hadj23 : (primeMultipleMissingGraph 3 (n + 6)).Adj y2 un := g3_adj_v3_v1 hy2 hun
  have hadj34 : (primeMultipleMissingGraph 3 (n + 6)).Adj un y1 := (g3_adj_v3_v1 hy1 hun).symm
  have hadj45 : (primeMultipleMissingGraph 3 (n + 6)).Adj y1 x1 := by
    have hy1_4 := (mem_evenPartY_iff _ y1).mp hy1.2
    have hx1_4 := (mem_evenPartX_iff _ x1).mp hx1.2
    exact g3_adj_consec_six_pair (by omega) ((mem_g3V3_iff _ y1).mp hy1.1) hd1
  have hv₀_lift : incl v₀ ∈ g3V2 (n + 6) := (mem_g3V2_iff n v₀).mp hv₀
  have hx₀3_lift : incl x₀ ∈ g3V3 (n + 6) := (mem_g3V3_iff n x₀).mp hx₀3
  have hx₀X_lift : incl x₀ ∈ evenPartX (n + 6) := (mem_evenPartX_iff n x₀).mp hx₀X
  cases L with
  | nil => exact (hne rfl).elim
  | cons u₀ rest =>
    have hu₀_eq : u₀ = v₀ := hhead
    subst hu₀_eq
    have hchain_lift : (incl u₀ :: rest.map incl).IsChain
        (primeMultipleMissingGraph 3 (n + 6)).Adj :=
      isChain_map_emb incl (fun _ _ h ↦ incl.map_adj_iff.mpr h) (u₀ :: rest) hchainL
    have hadj56 : (primeMultipleMissingGraph 3 (n + 6)).Adj x1 (incl u₀) :=
      g3_adj_v3_v2 hx1 hv₀_lift
    let L' := vn :: x2 :: y2 :: un :: y1 :: x1 :: incl u₀ :: rest.map incl
    have hL'_eq : L' = [vn, x2, y2, un, y1, x1] ++ L_lift := rfl
    have hnd' : L'.Nodup := by
      rw [hL'_eq, List.nodup_append]
      exact ⟨hndP, hnd.map incl.injective, hdisj⟩
    have hchain' : L'.IsChain (primeMultipleMissingGraph 3 (n + 6)).Adj := by
      simp only [L', List.isChain_cons_cons]
      exact ⟨hadj01, hadj12, hadj23, hadj34, hadj45, hadj56, hchain_lift⟩
    have hlen' : L'.length = n + 6 := by
      rw [hL'_eq, List.length_append, List.length_map, hlen]; dsimp; omega
    have hne_lift : L_lift ≠ [] := List.cons_ne_nil _ _
    have hlast' : L'.getLast (List.cons_ne_nil _ _) = incl x₀ := by
      change ([vn, x2, y2, un, y1, x1] ++ L_lift).getLast _ = incl x₀
      rw [List.getLast_append_of_ne_nil _ hne_lift]
      change ((u₀ :: rest).map incl).getLast hne_lift = incl x₀
      rw [List.getLast_map hne_lift, hlast]
    exact ⟨L', hlen', hnd', hchain', vn, incl x₀, List.cons_ne_nil _ _, rfl, hvn, hlast',
      hx₀3_lift, hx₀X_lift, g3_adj_v3_v2 ⟨hx₀3_lift, hx₀X_lift⟩ hvn⟩

private lemma exists_g3CyclicList_of_even : ∀ k : ℕ, ∃ L, isG3CyclicList (2 * k + 4) L
  | 0 => g3_base_four
  | 1 => g3_base_six
  | 2 => g3_base_eight
  | k + 3 => by
    obtain ⟨L, hL⟩ := exists_g3CyclicList_of_even k
    have hev : Even (2 * k + 4) := ⟨k + 2, by ring⟩
    obtain ⟨L', hL'⟩ := g3_step_six hev L hL
    have heq : 2 * k + 4 + 6 = 2 * (k + 3) + 4 := by ring
    exact heq ▸ ⟨L', hL'⟩

private lemma isChain_getElem_adj {V : Type*} {r : V → V → Prop} {l : List V}
    (h : l.IsChain r) {i : ℕ} (hi : i + 1 < l.length) :
    r l[i] l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t' =>
      rw [List.isChain_cons_cons] at h
      cases i with
      | zero => exact h.1
      | succ j => exact ih h.2 (by simpa using hi)

private lemma isHamiltonian_of_g3CyclicList {n : ℕ} (hn : 3 ≤ n) (L : List (evenVertexSet n))
    (hL : isG3CyclicList n L) :
    (primeMultipleMissingGraph 3 n).IsHamiltonian := by
  obtain ⟨hlen, hnd, hchain, v, x, hne, hhead, _, hlast, _, _, hadj_xv⟩ := hL
  rw [isHamiltonian_iff_cycleGraph_isContained (by rw [card_evenVertexSet]; exact hn),
    card_evenVertexSet]
  let f : Fin n → evenVertexSet n := fun i ↦ L[i.val]'(by omega)
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hclose : (primeMultipleMissingGraph 3 n).Adj (L[n - 1]'(by omega)) (L[0]'(by omega)) := by
    have h0 : L[0]'(by omega) = v := by rw [← List.head_eq_getElem hne]; exact hhead
    have hn1 : L[n - 1]'(by omega) = x := by
      have hgl := List.getLast_eq_getElem hne
      simp only [hlen] at hgl
      rw [← hgl]; exact hlast
    rw [hn1, h0]; exact hadj_xv
  have hstep : ∀ {a b : Fin n}, (b - a).val = 1 →
      (primeMultipleMissingGraph 3 n).Adj (f a) (f b) := by
    intro a b hab
    by_cases ha : a.val + 1 < n
    · have hle : a ≤ b := by
        by_contra! hlt
        rw [Fin.coe_sub_iff_lt.mpr hlt] at hab; omega
      rw [Fin.sub_val_of_le hle] at hab
      have hb : b.val = a.val + 1 := by omega
      dsimp [f]; simp_rw [hb]
      exact isChain_getElem_adj hchain (by omega)
    · have ha_eq : a.val = n - 1 := by omega
      have hlt : b < a := by
        by_contra! hle
        rw [Fin.sub_val_of_le hle] at hab; omega
      rw [Fin.coe_sub_iff_lt.mpr hlt] at hab
      have hb_eq : b.val = 0 := by omega
      dsimp [f]; simp_rw [ha_eq, hb_eq]
      exact hclose
  refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, hf_inj⟩⟩
  rw [cycleGraph_adj'] at hij
  rcases hij with h | h
  · exact (hstep h).symm
  · exact hstep h

/-- For every even `n > 2`, the prime multiple missing graph `G(3, n)` is Hamiltonian. -/
theorem isHamiltonian_primeMultipleMissingGraph_three {n : ℕ} (heven : Even n) (hn : 2 < n) :
    (primeMultipleMissingGraph 3 n).IsHamiltonian := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp heven
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have heq : 2 * (k + 2) = 2 * k + 4 := by ring
  rw [heq]
  obtain ⟨L, hL⟩ := exists_g3CyclicList_of_even k
  exact isHamiltonian_of_g3CyclicList (by omega) L hL

/-- For every `n ≥ 1`, the prime multiple missing graph `G(3, n)` has a Hamiltonian path. -/
theorem hasHamiltonianPath_primeMultipleMissingGraph_three {n : ℕ} (hn : 1 ≤ n) :
    (primeMultipleMissingGraph 3 n).HasHamiltonianPath := by
  by_cases hn1 : n = 1
  · subst hn1
    have : Unique (evenVertexSet 1) := (evenVertexEquivFin 1).unique
    exact hasHamiltonianPath_of_unique _
  · by_cases hn2 : n = 2
    · subst hn2
      obtain ⟨e⟩ := g3_two_iso_completeGraph
      exact e.hasHamiltonianPath_iff.mpr hasHamiltonianPath_top
    · rcases Nat.even_or_odd n with heven | hodd
      · exact (isHamiltonian_primeMultipleMissingGraph_three heven (by omega)).hasHamiltonianPath
      · exact hasHamiltonianPath_of_isHamiltonian_succ
          (G := fun k ↦ primeMultipleMissingGraph 3 k)
          (fun k ↦ primeMultipleMissingGraphInducedEmb (Nat.le_succ k))
          (fun k v ↦ primeMultipleMissingGraphInducedEmb_apply_val (Nat.le_succ k) v)
          hn (isHamiltonian_primeMultipleMissingGraph_three hodd.add_one (by omega))

/-- Boolean adjacency predicate on `ℕ` matching `primeMultipleMissingGraph p n` on
`evenVertexSet n` for `0 < p`. -/
def pmmgAdjBool (p a b : ℕ) : Bool :=
  (a + b) % 4 == 2 &&
    ((a + b) / 2 % p != 0 || decide ((a + b) / 2 ≤ p)) &&
    (Nat.dist a b / 2 % p != 0 || decide (Nat.dist a b / 2 ≤ p))

/-- Definitional expansion of `pmmgAdjBool`. -/
theorem pmmgAdjBool_def (p a b : ℕ) :
    pmmgAdjBool p a b =
      ((a + b) % 4 == 2 &&
        ((a + b) / 2 % p != 0 || decide ((a + b) / 2 ≤ p)) &&
        (Nat.dist a b / 2 % p != 0 || decide (Nat.dist a b / 2 ≤ p))) :=
  rfl

/-- Characterization of adjacency in `primeMultipleMissingGraph p n` via `pmmgAdjBool`. -/
theorem adj_primeMultipleMissingGraph_iff_pmmgAdjBool {p n : ℕ} (hp : 0 < p)
    (a b : evenVertexSet n) :
    (primeMultipleMissingGraph p n).Adj a b ↔ pmmgAdjBool p a.1 b.1 = true := by
  rw [primeMultipleMissingGraph_adj_iff_mod4,
    isNonTrivialMultiple_iff_dvd_and_lt hp, isNonTrivialMultiple_iff_dvd_and_lt hp,
    Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, pmmgAdjBool_def]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    not_and, not_lt]
  constructor
  · rintro ⟨hmod, hs, hd⟩
    refine ⟨⟨hmod, ?_⟩, ?_⟩
    · exact if h : (a.1 + b.1) / 2 % p = 0 then Or.inr (hs h) else Or.inl h
    · exact if h : Nat.dist a.1 b.1 / 2 % p = 0 then Or.inr (hd h) else Or.inl h
  · rintro ⟨⟨hmod, hs⟩, hd⟩
    exact ⟨hmod, fun h ↦ hs.elim (fun hne ↦ (hne h).elim) id,
      fun h ↦ hd.elim (fun hne ↦ (hne h).elim) id⟩

/-- Boolean predicate testing whether `x : ℕ` lies in `evenVertexSet n`. -/
def pmmgEvenVertBool (n x : ℕ) : Bool :=
  x % 2 == 0 && decide (2 ≤ x) && decide (x ≤ 2 * n)

/-- Logical characterization of `pmmgEvenVertBool`. -/
@[simp]
theorem pmmgEvenVertBool_eq_true (n x : ℕ) :
    pmmgEvenVertBool n x = true ↔ x ∈ evenVertexSet n := by
  simp [pmmgEvenVertBool, mem_evenVertexSet_iff, Nat.even_iff, and_assoc]

/-- Boolean predicate testing whether a `List ℕ` has no duplicate elements. -/
def pmmgNodupBool : List ℕ → Bool
  | [] => true
  | a :: t => !(t.elem a) && pmmgNodupBool t

/-- Logical characterization of `pmmgNodupBool`. -/
@[simp]
theorem pmmgNodupBool_eq_true (l : List ℕ) : pmmgNodupBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [pmmgNodupBool]
  | cons a t ih =>
    simp only [pmmgNodupBool, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.elem_eq_contains, List.contains_iff_mem, List.nodup_cons, ih]

/-- Boolean predicate testing whether consecutive elements of a `List ℕ` satisfy `r`. -/
def pmmgChainBool (r : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => r a b && pmmgChainBool r (b :: t)

/-- Logical characterization of `pmmgChainBool`. -/
@[simp]
theorem pmmgChainBool_eq_true (r : ℕ → ℕ → Bool) (l : List ℕ) :
    pmmgChainBool r l = true ↔ l.IsChain (fun a b ↦ r a b = true) := by
  match l with
  | [] => simp [pmmgChainBool]
  | [a] => simp [pmmgChainBool]
  | a :: b :: t =>
    simp only [pmmgChainBool, Bool.and_eq_true, List.isChain_cons_cons,
      pmmgChainBool_eq_true r (b :: t)]

/-- Decidable verifier testing whether a closed vertex sequence `L = [x₀, x₁, ..., x_{n-1}, x₀]`
of length `n + 1` represents a Hamiltonian cycle of `primeMultipleMissingGraph p n` (`3 ≤ n`). -/
def checkClosedHamCyclePmmg (p n : ℕ) (L : List ℕ) : Bool :=
  decide (3 ≤ n) &&
    match L with
    | [] => false
    | a :: t =>
      (a :: t).length == n + 1 &&
        (a :: t).getLast (List.cons_ne_nil a t) == a &&
        pmmgNodupBool ((a :: t).take n) &&
        (a :: t).all (pmmgEvenVertBool n) &&
        pmmgChainBool (pmmgAdjBool p) (a :: t)

/-- Definitional expansion of `checkClosedHamCyclePmmg`. -/
theorem checkClosedHamCyclePmmg_def (p n : ℕ) (L : List ℕ) :
    checkClosedHamCyclePmmg p n L =
      (decide (3 ≤ n) &&
        match L with
        | [] => false
        | a :: t =>
          (a :: t).length == n + 1 &&
            (a :: t).getLast (List.cons_ne_nil a t) == a &&
            pmmgNodupBool ((a :: t).take n) &&
            (a :: t).all (pmmgEvenVertBool n) &&
            pmmgChainBool (pmmgAdjBool p) (a :: t)) :=
  rfl

/-- Soundness of `checkClosedHamCyclePmmg`: if `0 < p` and `checkClosedHamCyclePmmg p n L = true`,
then `primeMultipleMissingGraph p n` is Hamiltonian. -/
theorem isHamiltonian_of_checkClosedHamCyclePmmg_eq_true {p n : ℕ} (hp : 0 < p) {L : List ℕ}
    (h : checkClosedHamCyclePmmg p n L = true) :
    (primeMultipleMissingGraph p n).IsHamiltonian := by
  rw [checkClosedHamCyclePmmg_def] at h
  cases L with
  | nil => simp at h
  | cons a t =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, pmmgNodupBool_eq_true,
      List.all_eq_true, pmmgEvenVertBool_eq_true, pmmgChainBool_eq_true] at h
    obtain ⟨hn3, ⟨⟨⟨⟨hlen, hlast⟩, hnd⟩, hmem⟩, hchain⟩⟩ := h
    rw [isHamiltonian_iff_cycleGraph_isContained (by rw [card_evenVertexSet]; exact hn3),
      card_evenVertexSet]
    let f : Fin n → evenVertexSet n := fun i ↦
      ⟨(a :: t)[i.val]'(by omega), hmem _ (List.getElem_mem _)⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hval : (a :: t)[i.val]'(by omega) = (a :: t)[j.val]'(by omega) :=
        congrArg Subtype.val hij
      have hlen_take : ((a :: t).take n).length = n := by rw [List.length_take]; omega
      have hval' : ((a :: t).take n)[i.val]'(by omega) = ((a :: t).take n)[j.val]'(by omega) := by
        rwa [List.getElem_take, List.getElem_take]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval')
    have hlast_eq : (a :: t)[n]'(by omega) = (a :: t)[0]'(by omega) := by
      have hgl := List.getLast_eq_getElem (List.cons_ne_nil a t)
      simp only [hlen, Nat.add_sub_cancel] at hgl
      exact hgl.symm.trans hlast
    have hstep : ∀ {u v : Fin n}, (v - u).val = 1 →
        (primeMultipleMissingGraph p n).Adj (f u) (f v) := fun {u v} huv ↦ by
      rw [adj_primeMultipleMissingGraph_iff_pmmgAdjBool hp]
      by_cases hu : u.val + 1 < n
      · have hle : u ≤ v := by
          by_contra! hlt; rw [Fin.coe_sub_iff_lt.mpr hlt] at huv; omega
        rw [Fin.sub_val_of_le hle] at huv
        have hv : v.val = u.val + 1 := by omega
        change pmmgAdjBool p (a :: t)[u.val] (a :: t)[v.val] = true
        simp_rw [hv]
        exact isChain_getElem_adj hchain (by omega)
      · have hu_eq : u.val = n - 1 := by omega
        have hlt : v < u := by
          by_contra! hle; rw [Fin.sub_val_of_le hle] at huv; omega
        rw [Fin.coe_sub_iff_lt.mpr hlt] at huv
        have hv_eq : v.val = 0 := by omega
        change pmmgAdjBool p (a :: t)[u.val] (a :: t)[v.val] = true
        simp_rw [hu_eq, hv_eq, ← hlast_eq]
        have hch := isChain_getElem_adj hchain (i := n - 1) (by omega)
        simpa only [show n - 1 + 1 = n by omega] using hch
    refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩⟩
    rw [cycleGraph_adj'] at huv
    exact huv.elim (fun h1 ↦ (hstep h1).symm) hstep

/-- Explicit closed Hamiltonian cycle listings `(2, ..., 2)` for `G(3, n)` over all even
`4 ≤ n ≤ 40`. -/
def table5ClosedCycleG3 : ℕ → List ℕ
  | 4 => [2, 8, 6, 4, 2]
  | 6 => [2, 8, 6, 4, 10, 12, 2]
  | 8 => [2, 8, 14, 12, 10, 16, 6, 4, 2]
  | 10 => [2, 8, 6, 20, 14, 12, 10, 16, 18, 4, 2]
  | 12 => [2, 8, 6, 20, 14, 12, 22, 16, 18, 4, 10, 24, 2]
  | 14 => [2, 8, 14, 12, 26, 20, 6, 28, 22, 24, 10, 16, 18, 4, 2]
  | 16 => [2, 8, 6, 20, 14, 12, 26, 32, 18, 28, 22, 24, 10, 16, 30, 4, 2]
  | 18 => [2, 8, 6, 20, 14, 12, 26, 32, 18, 28, 34, 24, 22, 16, 30, 4, 10, 36, 2]
  | 20 => [2, 8, 14, 12, 26, 20, 6, 32, 38, 24, 34, 40, 18, 28, 22, 36, 10, 16, 30, 4, 2]
  | 22 => [2, 8, 6, 20, 14, 12, 26, 32, 18, 44, 38, 24, 34, 40, 30, 28, 22, 36, 10, 16, 42, 4, 2]
  | 24 => [2, 8, 6, 20, 14, 12, 26, 32, 18, 44, 38, 24, 46, 40, 30, 28, 34, 36, 22, 16, 42, 4,
           10, 48, 2]
  | 26 => [2, 8, 14, 12, 26, 20, 6, 32, 38, 24, 50, 44, 18, 52, 46, 36, 34, 40, 30, 28, 22, 48,
           10, 16, 42, 4, 2]
  | 28 => [2, 8, 6, 20, 14, 12, 26, 32, 18, 44, 38, 24, 50, 56, 30, 52, 46, 36, 34, 40, 42, 28,
           22, 48, 10, 16, 54, 4, 2]
  | 30 => [2, 8, 6, 20, 14, 12, 26, 32, 18, 44, 38, 24, 50, 56, 30, 52, 58, 36, 46, 40, 42, 28,
           34, 48, 22, 16, 54, 4, 10, 60, 2]
  | 32 => [2, 8, 14, 12, 26, 20, 6, 32, 38, 24, 50, 44, 18, 56, 62, 36, 58, 64, 30, 52, 46, 48,
           34, 40, 42, 28, 22, 60, 10, 16, 54, 4, 2]
  | 34 => [2, 8, 6, 20, 14, 12, 26, 32, 18, 44, 38, 24, 50, 56, 30, 68, 62, 36, 58, 64, 42, 52,
           46, 48, 34, 40, 54, 28, 22, 60, 10, 16, 66, 4, 2]
  | 36 => [2, 8, 6, 20, 14, 12, 26, 32, 18, 44, 38, 24, 50, 56, 30, 68, 62, 36, 70, 64, 42, 52,
           58, 48, 46, 40, 54, 28, 34, 60, 22, 16, 66, 4, 10, 72, 2]
  | 38 => [2, 8, 14, 12, 26, 20, 6, 32, 38, 24, 50, 44, 18, 56, 62, 36, 74, 68, 30, 76, 70, 48,
           58, 64, 42, 52, 46, 60, 34, 40, 54, 28, 22, 72, 10, 16, 66, 4, 2]
  | 40 => [2, 8, 6, 20, 14, 12, 26, 32, 18, 44, 38, 24, 50, 56, 30, 68, 62, 36, 74, 80, 42, 76,
           70, 48, 58, 64, 54, 52, 46, 60, 34, 40, 66, 28, 22, 72, 10, 16, 78, 4, 2]
  | _ => []

/-- Every closed cycle `table5ClosedCycleG3 n` (`n = 2 * k + 4`, `k < 19`, i.e. even `4 ≤ n ≤ 40`)
passes `checkClosedHamCyclePmmg 3 n` and therefore witnesses Hamiltonicity of `G(3, n)`. -/
theorem checkClosedHamCyclePmmg_table5ClosedCycleG3 (k : Fin 19) :
    checkClosedHamCyclePmmg 3 (2 * k.val + 4) (table5ClosedCycleG3 (2 * k.val + 4)) = true ∧
      (primeMultipleMissingGraph 3 (2 * k.val + 4)).IsHamiltonian := by
  have hchk :
      checkClosedHamCyclePmmg 3 (2 * k.val + 4) (table5ClosedCycleG3 (2 * k.val + 4)) = true := by
    revert k; decide
  exact ⟨hchk, isHamiltonian_of_checkClosedHamCyclePmmg_eq_true (by decide) hchk⟩

end HamiltonianThree

end Papers.arxiv_2501_02529
