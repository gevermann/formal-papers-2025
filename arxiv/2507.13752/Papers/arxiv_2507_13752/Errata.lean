module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Xueliang Li, "On the local
   metric dimension of $K_5$-free graphs", arXiv:2507.13752, https://arxiv.org/abs/2507.13752.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13752.FiveProcesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Counterexample to Literal Step `(5.2)` of Process 5

This module constructs an explicit `7`-vertex connected `K_5`-free graph
`counterexampleGraph52` (`ω = 4`, `7 ≥ 5`) refuting the bound `|S_lit| ≤ (2/3) |V|` for the
literal `(5.2)` step `S = S ∪ H_7(G)` in `DA18483R1.tex`
(arXiv:2507.13752, lines 351 and 361).

In `counterexampleGraph52`, vertices `{0, 1, 2, 3}` induce `K_4`, and vertices `4, 5, 6` are
pendant leaves adjacent only to `0`. Every sequential greedy decomposition `d` has
`d.packs 0 = []`, `d.packs 1 = []`, a single `H_3` copy in `d.packs 2` covering `{0, 1, 2, 3}`
plus one leaf, `d.packs 3 = d.packs 4 = d.packs 5 = []`, and `|V_7| = 2`. Consequently, every
literal `(5.2)` result `S_lit` has cardinality `5 > (2/3) * 7`, whereas the repaired output `S`
has cardinality `3 ≤ (2/3) * 7`.

## Main declarations

* `Papers.arxiv_2507_13752.counterexampleGraph52`,
  `Papers.arxiv_2507_13752.counterexampleGraph52_adj`,
  `Papers.arxiv_2507_13752.counterexampleGraph52_standing`.
* `Papers.arxiv_2507_13752.greedyDecomp_counterexampleGraph52_packs_zero`,
  `Papers.arxiv_2507_13752.greedyDecomp_counterexampleGraph52_packs_one`,
  `Papers.arxiv_2507_13752.greedyDecomp_counterexampleGraph52_packs_two`,
  `Papers.arxiv_2507_13752.greedyDecomp_counterexampleGraph52_active_three`,
  `Papers.arxiv_2507_13752.greedyDecomp_counterexampleGraph52_packs_three_to_five`.
* `Papers.arxiv_2507_13752.literal_process5_not_two_thirds_bound`,
  `Papers.arxiv_2507_13752.exists_literal_vs_repaired_witness`.

## Source correspondence

* `DA18483R1.tex:351, 361` (`arXiv:2507.13752`): literal `(5.2)` step `S = S ∪ H_7(G)` and the
  claimed cardinality bound `|S| ≤ (2/3) n(G)`.

## Formalization Notes

* `DA18483R1.tex:351, 361`: `literal_process5_not_two_thirds_bound` proves under standard Lean
  axioms that appending `V_7` in `(5.2)` violates `|S_lit| ≤ (2/3) |V|` on
  `counterexampleGraph52`, while `exists_literal_vs_repaired_witness` exhibits both the literal
  counterexample `S_lit` (`|S_lit| = 5`) and the repaired set `S` (`|S| = 3 ≤ (2/3) * 7`).
-/

public section

namespace Papers.arxiv_2507_13752

open SimpleGraph

/-! ### 1. Counterexample graph and standing hypotheses -/

section CounterexampleGraph

/-- Explicit `7`-vertex connected `K_5`-free graph (`ω = 4`) whose clique `{0, 1, 2, 3}` is
joined to three pendant leaves `4, 5, 6` adjacent only to `0`. -/
def counterexampleGraph52 : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (u = 0 ∧ 4 ≤ v.val) ∨ (v = 0 ∧ 4 ≤ u.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem counterexampleGraph52_adj (u v : Fin 7) :
    counterexampleGraph52.Adj u v ↔
      u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (u = 0 ∧ 4 ≤ v.val) ∨ (v = 0 ∧ 4 ≤ u.val)) :=
  Iff.rfl

private lemma counterexampleGraph52_adj_zero {v : Fin 7} (hv : v ≠ 0) :
    counterexampleGraph52.Adj 0 v := by
  rw [counterexampleGraph52_adj]
  refine ⟨hv.symm, ?_⟩
  by_cases hv3 : v.val ≤ 3
  · exact Or.inl ⟨by decide, hv3⟩
  · exact Or.inr (Or.inl ⟨rfl, by omega⟩)

private lemma counterexampleGraph52_eq_zero_of_adj {u v : Fin 7} (hu : 4 ≤ u.val)
    (huv : counterexampleGraph52.Adj u v) : v = 0 := by
  rw [counterexampleGraph52_adj] at huv
  rcases huv.2 with ⟨hu3, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · omega
  · exact absurd hu (by decide)
  · rfl

private lemma counterexampleGraph52_not_adj_of_four_le {u v : Fin 7} (hu : 4 ≤ u.val)
    (hv : 4 ≤ v.val) : ¬ counterexampleGraph52.Adj u v := by
  intro huv
  have hv0 := counterexampleGraph52_eq_zero_of_adj hu huv
  subst hv0
  exact absurd hv (by decide)

private lemma counterexampleGraph52_clique_card_le_four {s : Finset (Fin 7)}
    (hs : counterexampleGraph52.IsClique (s : Set (Fin 7))) : s.card ≤ 4 := by
  by_cases hbig : ∃ v ∈ s, 4 ≤ v.val
  · obtain ⟨v, hv, hv4⟩ := hbig
    have hsub : s ⊆ ({0, v} : Finset (Fin 7)) := by
      intro u hu
      by_cases huv : u = v
      · simp [huv]
      · have hu0 : u = 0 :=
          counterexampleGraph52_eq_zero_of_adj hv4 (hs hv hu (Ne.symm huv))
        simp [hu0]
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · push Not at hbig
    have hsub : s ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := by
      intro u hu
      have hu4 := hbig u hu
      fin_cases u <;> simp_all
    have hcard4 : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
    exact (Finset.card_le_card hsub).trans_eq hcard4

private lemma counterexampleGraph52_isNClique_four :
    counterexampleGraph52.IsNClique 4 ({0, 1, 2, 3} : Finset (Fin 7)) := by
  refine ⟨fun u hu v hv huv ↦ ?_, by decide⟩
  rw [counterexampleGraph52_adj]
  refine ⟨huv, Or.inl ⟨?_, ?_⟩⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> decide
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- The `7`-vertex graph `counterexampleGraph52` is connected, has order `7 ≥ 5`, and
satisfies `cliqueNum = 4` and `CliqueFree 5`. -/
theorem counterexampleGraph52_standing :
    counterexampleGraph52.Connected ∧
      5 ≤ Fintype.card (Fin 7) ∧
      counterexampleGraph52.cliqueNum = 4 ∧
      counterexampleGraph52.CliqueFree 5 := by
  have hconn : counterexampleGraph52.Connected := by
    have hreach : ∀ v : Fin 7, counterexampleGraph52.Reachable 0 v := fun v ↦ by
      by_cases hv : v = 0
      · subst hv; rfl
      · exact (counterexampleGraph52_adj_zero hv).reachable
    exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨0⟩ }
  have hcf : counterexampleGraph52.CliqueFree 5 := by
    intro s hs
    have hle := counterexampleGraph52_clique_card_le_four hs.isClique
    rw [hs.card_eq] at hle
    omega
  have hclq : counterexampleGraph52.cliqueNum = 4 := by
    obtain ⟨s, hs⟩ := counterexampleGraph52.exists_isNClique_cliqueNum
    have hle : counterexampleGraph52.cliqueNum ≤ 4 :=
      hs.card_eq ▸ counterexampleGraph52_clique_card_le_four hs.isClique
    have hge : 4 ≤ counterexampleGraph52.cliqueNum := by
      have h := counterexampleGraph52_isNClique_four.isClique.card_le_cliqueNum
      rw [counterexampleGraph52_isNClique_four.card_eq] at h
      exact h
    omega
  refine ⟨hconn, ?_, hclq, hcf⟩
  rw [Fintype.card_fin]
  omega

end CounterexampleGraph

/-! ### 2. Structural decomposition of `counterexampleGraph52` -/

section GreedyStructure

private lemma exists_two_adj_graphH1 (i : Fin 5) :
    ∃ j₁ j₂ : Fin 5, j₁ ≠ j₂ ∧ graphH1.Adj i j₁ ∧ graphH1.Adj i j₂ := by
  fin_cases i
  · exact ⟨1, 2, by decide, by simp, by simp⟩
  · exact ⟨0, 2, by decide, by simp, by simp⟩
  · exact ⟨0, 1, by decide, by simp, by simp⟩
  · exact ⟨0, 1, by decide, by simp, by simp⟩
  · exact ⟨0, 1, by decide, by simp, by simp⟩

private lemma exists_two_adj_graphH2 (i : Fin 5) :
    ∃ j₁ j₂ : Fin 5, j₁ ≠ j₂ ∧ graphH2.Adj i j₁ ∧ graphH2.Adj i j₂ := by
  fin_cases i
  · exact ⟨1, 2, by decide, by simp, by simp⟩
  · exact ⟨0, 2, by decide, by simp, by simp⟩
  · exact ⟨0, 1, by decide, by simp, by simp⟩
  · exact ⟨0, 1, by decide, by simp, by simp⟩
  · exact ⟨0, 1, by decide, by simp, by simp⟩

private lemma not_exists_embedding_five_of_two_adj {G : SimpleGraph (Fin 5)}
    (hdeg : ∀ i : Fin 5, ∃ j₁ j₂ : Fin 5, j₁ ≠ j₂ ∧ G.Adj i j₁ ∧ G.Adj i j₂)
    (f : G ↪g counterexampleGraph52) : False := by
  have hex : ∃ i : Fin 5, 4 ≤ (f i).val := by
    by_contra! hle
    have hsub : Finset.univ.image f ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hi := hle i
      generalize f i = y at hi
      fin_cases y <;> simp_all
    have hcard : (Finset.univ.image f).card ≤ ({0, 1, 2, 3} : Finset (Fin 7)).card :=
      Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
      Fintype.card_fin] at hcard
    have h4 : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
    omega
  obtain ⟨i, hi⟩ := hex
  obtain ⟨j₁, j₂, hj, h1, h2⟩ := hdeg i
  have h01 := counterexampleGraph52_eq_zero_of_adj hi (f.map_adj_iff.mpr h1)
  have h02 := counterexampleGraph52_eq_zero_of_adj hi (f.map_adj_iff.mpr h2)
  exact hj (f.injective (h01.trans h02.symm))

/-- Every greedy decomposition of `counterexampleGraph52` packs no copy of `H_1`. -/
theorem greedyDecomp_counterexampleGraph52_packs_zero
    (d : GreedyDecomp counterexampleGraph52) : d.packs 0 = [] := by
  by_contra hne
  obtain ⟨f, _⟩ := List.exists_mem_of_ne_nil (d.packs 0) hne
  let f' : graphH1 ↪g counterexampleGraph52 :=
    { toFun := f
      inj' := f.injective
      map_rel_iff' := by rw [← graphH_zero]; exact f.map_rel_iff' }
  exact not_exists_embedding_five_of_two_adj exists_two_adj_graphH1 f'

/-- Every greedy decomposition of `counterexampleGraph52` packs no copy of `H_2`. -/
theorem greedyDecomp_counterexampleGraph52_packs_one
    (d : GreedyDecomp counterexampleGraph52) : d.packs 1 = [] := by
  by_contra hne
  obtain ⟨f, _⟩ := List.exists_mem_of_ne_nil (d.packs 1) hne
  let f' : graphH2 ↪g counterexampleGraph52 :=
    { toFun := f
      inj' := f.injective
      map_rel_iff' := by rw [← graphH_one]; exact f.map_rel_iff' }
  exact not_exists_embedding_five_of_two_adj exists_two_adj_graphH2 f'

private def explicitH3Embedding : graphH 2 ↪g counterexampleGraph52 :=
  let v : Fin 5 → Fin 7 := fun i ↦ ⟨i.val, by omega⟩
  have hv_inj : Function.Injective v := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hv_adj : ∀ i j : Fin 5, graphH3.Adj i j → counterexampleGraph52.Adj (v i) (v j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v]
  let emb := mkEmbeddingH3 v hv_inj hv_adj (by simp [v]) (by simp [v]) (by simp [v])
  { toFun := emb
    inj' := emb.injective
    map_rel_iff' := by rw [graphH_two]; exact emb.map_rel_iff' }

private lemma activeVerts_succ_eq_of_nil {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (packs : ∀ k : Fin 6, List (graphH k ↪g G)) (k : Fin 6)
    (hk : packs k = []) :
    activeVerts packs k.succ = activeVerts packs k.castSucc := by
  rw [activeVerts_succ, hk, unionVerts_nil, Finset.sdiff_empty]

private lemma activeVerts_two_eq_univ (d : GreedyDecomp counterexampleGraph52) :
    activeVerts d.packs 2 = Finset.univ := by
  have h0 := greedyDecomp_counterexampleGraph52_packs_zero d
  have h1 := greedyDecomp_counterexampleGraph52_packs_one d
  have hact1 : activeVerts d.packs 1 = Finset.univ := by
    rw [show (1 : Fin 7) = (0 : Fin 6).succ from rfl, activeVerts_succ_eq_of_nil _ 0 h0,
      show (0 : Fin 6).castSucc = (0 : Fin 7) from rfl, activeVerts_zero]
  rw [show (2 : Fin 7) = (1 : Fin 6).succ from rfl, activeVerts_succ_eq_of_nil _ 1 h1,
    show (1 : Fin 6).castSucc = (1 : Fin 7) from rfl, hact1]

/-- Every greedy decomposition of `counterexampleGraph52` packs exactly one copy of `H_3`. -/
theorem greedyDecomp_counterexampleGraph52_packs_two
    (d : GreedyDecomp counterexampleGraph52) :
    ∃ H : graphH 2 ↪g counterexampleGraph52, d.packs 2 = [H] := by
  have hact2 := activeVerts_two_eq_univ d
  have hvalid_single :
      ValidPacking counterexampleGraph52 (activeVerts d.packs 2) 2 [explicitH3Embedding] :=
    (validPacking_nil _ _ _).cons (by rw [hact2]; exact Finset.subset_univ _)
      (by rw [unionVerts_nil]; exact Finset.disjoint_empty_right _)
  have hge : 1 ≤ (d.packs 2).length :=
    ((isMaxPacking_def _ _ _ _).mp (d.isMax 2)).2 [explicitH3Embedding] hvalid_single
  have hcard_u : (unionVerts (d.packs 2)).card ≤ 7 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (unionVerts (d.packs 2))
  have hcard_p : (unionVerts (d.packs 2)).card = (d.packs 2).length * 5 :=
    (d.validPacking 2).card_unionVerts.trans (congrArg _ modelOrder_two)
  have hlen : (d.packs 2).length = 1 := by omega
  exact List.length_eq_one_iff.mp hlen

private lemma graphH3_castSucc_adj {a b : Fin 4} (hab : a ≠ b) :
    graphH3.Adj a.castSucc b.castSucc := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma exists_two_ne_fin4 (a : Fin 4) :
    ∃ b₁ b₂ : Fin 4, b₁ ≠ b₂ ∧ a ≠ b₁ ∧ a ≠ b₂ := by
  fin_cases a
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma emb_H3_castSucc_le_three (H : graphH 2 ↪g counterexampleGraph52)
    (a : Fin 4) : (H a.castSucc).val ≤ 3 := by
  by_contra! hgt
  obtain ⟨b₁, b₂, hb, ha1, ha2⟩ := exists_two_ne_fin4 a
  have hadj1 : counterexampleGraph52.Adj (H a.castSucc) (H b₁.castSucc) :=
    H.map_adj_iff.mpr (by rw [graphH_two]; exact graphH3_castSucc_adj ha1)
  have hadj2 : counterexampleGraph52.Adj (H a.castSucc) (H b₂.castSucc) :=
    H.map_adj_iff.mpr (by rw [graphH_two]; exact graphH3_castSucc_adj ha2)
  have h01 := counterexampleGraph52_eq_zero_of_adj hgt hadj1
  have h02 := counterexampleGraph52_eq_zero_of_adj hgt hadj2
  exact hb (Fin.castSucc_injective 4 (H.injective (h01.trans h02.symm)))

private lemma k4_subset_embVerts_of_H3 (H : graphH 2 ↪g counterexampleGraph52) :
    ({0, 1, 2, 3} : Finset (Fin 7)) ⊆ embVerts H := by
  let S4 : Finset (Fin 7) := Finset.univ.image (fun a : Fin 4 ↦ H a.castSucc)
  have hsub_k4 : S4 ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    have ha3 := emb_H3_castSucc_le_three H a
    generalize H a.castSucc = y at ha3
    fin_cases y <;> simp_all
  have hcard_s4 : S4.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.castSucc_injective 4 (H.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have heq : S4 = ({0, 1, 2, 3} : Finset (Fin 7)) :=
    Finset.eq_of_subset_of_card_le hsub_k4 (by rw [hcard_s4]; decide)
  rw [← heq]
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact apply_mem_embVerts H a.castSucc

/-- In any greedy decomposition of `counterexampleGraph52`, every vertex remaining in
`activeVerts d.packs 3` is a leaf `≥ 4`, and there are exactly `2` such vertices. -/
theorem greedyDecomp_counterexampleGraph52_active_three
    (d : GreedyDecomp counterexampleGraph52) :
    (∀ v ∈ activeVerts d.packs 3, 4 ≤ v.val) ∧ (activeVerts d.packs 3).card = 2 := by
  obtain ⟨H, h2⟩ := greedyDecomp_counterexampleGraph52_packs_two d
  have hact2 := activeVerts_two_eq_univ d
  have hact3 : activeVerts d.packs 3 = Finset.univ \ embVerts H := by
    rw [show (3 : Fin 7) = (2 : Fin 6).succ from rfl, activeVerts_succ,
      show (2 : Fin 6).castSucc = (2 : Fin 7) from rfl, hact2, h2, unionVerts_cons,
      unionVerts_nil, Finset.union_empty]
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · rw [hact3, Finset.mem_sdiff] at hv
    have hnot : v ∉ ({0, 1, 2, 3} : Finset (Fin 7)) := fun hmem ↦
      hv.2 (k4_subset_embVerts_of_H3 H hmem)
    fin_cases v <;> simp_all
  · have hsum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 7)) (embVerts H)
    have hcard_emb : (embVerts H).card = 5 := (card_embVerts H).trans modelOrder_two
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hcard_emb] at hsum
    rw [hact3]
    omega

/-- Every greedy decomposition of `counterexampleGraph52` has empty packings for `H_4, H_5, H_6`
and `|V_7| = 2`. -/
theorem greedyDecomp_counterexampleGraph52_packs_three_to_five
    (d : GreedyDecomp counterexampleGraph52) :
    d.packs 3 = [] ∧ d.packs 4 = [] ∧ d.packs 5 = [] ∧ (activeVerts d.packs 6).card = 2 := by
  obtain ⟨hge4, hcard3⟩ := greedyDecomp_counterexampleGraph52_active_three d
  have h3 : d.packs 3 = [] := by
    by_contra hne
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (d.packs 3) hne
    have hf0 := hge4 _ (d.embVerts_subset_active hf (apply_mem_embVerts f (0 : Fin 4)))
    have hf1 := hge4 _ (d.embVerts_subset_active hf (apply_mem_embVerts f (1 : Fin 4)))
    have hadj : counterexampleGraph52.Adj (f (0 : Fin 4)) (f (1 : Fin 4)) :=
      f.map_adj_iff.mpr (by rw [graphH_three, graphH4_adj]; decide)
    exact counterexampleGraph52_not_adj_of_four_le hf0 hf1 hadj
  have hact4 : activeVerts d.packs 4 = activeVerts d.packs 3 := by
    rw [show (4 : Fin 7) = (3 : Fin 6).succ from rfl, activeVerts_succ_eq_of_nil _ 3 h3,
      show (3 : Fin 6).castSucc = (3 : Fin 7) from rfl]
  have h4 : d.packs 4 = [] := by
    by_contra hne
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (d.packs 4) hne
    have hf0 := hge4 _ (hact4 ▸ d.embVerts_subset_active hf (apply_mem_embVerts f (0 : Fin 3)))
    have hf1 := hge4 _ (hact4 ▸ d.embVerts_subset_active hf (apply_mem_embVerts f (1 : Fin 3)))
    have hadj : counterexampleGraph52.Adj (f (0 : Fin 3)) (f (1 : Fin 3)) :=
      f.map_adj_iff.mpr (by rw [graphH_four, graphH5_adj]; decide)
    exact counterexampleGraph52_not_adj_of_four_le hf0 hf1 hadj
  have hact5 : activeVerts d.packs 5 = activeVerts d.packs 3 := by
    rw [show (5 : Fin 7) = (4 : Fin 6).succ from rfl, activeVerts_succ_eq_of_nil _ 4 h4,
      show (4 : Fin 6).castSucc = (4 : Fin 7) from rfl, hact4]
  have h5 : d.packs 5 = [] := by
    by_contra hne
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (d.packs 5) hne
    have hf0 := hge4 _ (hact5 ▸ d.embVerts_subset_active hf (apply_mem_embVerts f (0 : Fin 2)))
    have hf1 := hge4 _ (hact5 ▸ d.embVerts_subset_active hf (apply_mem_embVerts f (1 : Fin 2)))
    have hadj : counterexampleGraph52.Adj (f (0 : Fin 2)) (f (1 : Fin 2)) :=
      f.map_adj_iff.mpr (by rw [graphH_five, graphH6_adj]; decide)
    exact counterexampleGraph52_not_adj_of_four_le hf0 hf1 hadj
  have hact6 : activeVerts d.packs 6 = activeVerts d.packs 3 := by
    rw [show (6 : Fin 7) = (5 : Fin 6).succ from rfl, activeVerts_succ_eq_of_nil _ 5 h5,
      show (5 : Fin 6).castSucc = (5 : Fin 7) from rfl, hact5]
  exact ⟨h3, h4, h5, by rw [hact6, hcard3]⟩

end GreedyStructure

/-! ### 3. Disproof of literal `(5.2)` bound and non-vacuity comparison witness -/

section DisproofAndWitness

/-- Every literal five-process outcome `S_lit` on `counterexampleGraph52` satisfies
`|S_lit| = 5`, violating both `3 * |S_lit| ≤ 2 * |V|` and `|S_lit| ≤ (2/3) * |V|`. -/
theorem literal_process5_not_two_thirds_bound
    (d : GreedyDecomp counterexampleGraph52) (S_lit : Finset (Fin 7))
    (hlit : IsLiteralFiveProcessResult d S_lit) :
    S_lit.card = 5 ∧
      ¬ (3 * S_lit.card ≤ 2 * Fintype.card (Fin 7)) ∧
      ¬ ((S_lit.card : ℝ) ≤ (2 / 3 : ℝ) * (Fintype.card (Fin 7) : ℝ)) := by
  have h0 := greedyDecomp_counterexampleGraph52_packs_zero d
  have h1 := greedyDecomp_counterexampleGraph52_packs_one d
  obtain ⟨H, h2⟩ := greedyDecomp_counterexampleGraph52_packs_two d
  obtain ⟨h3, h4, h5, hv7⟩ := greedyDecomp_counterexampleGraph52_packs_three_to_five d
  have hcard : S_lit.card = 5 := by
    rw [hlit.card_eq_three_add_v7_of_single_H3 h0 h1 h2 h3 h4 h5, hv7]
  refine ⟨hcard, ?_, ?_⟩
  · rw [hcard, Fintype.card_fin]
    omega
  · intro hreal
    rw [hcard, Fintype.card_fin] at hreal
    norm_num at hreal

/-- Non-vacuity witness on `counterexampleGraph52`: there exist a greedy decomposition `d`,
a repaired five-process set `S` with `|S| = 3` and `3 * |S| ≤ 2 * |V|`, and a literal `(5.2)`
set `S_lit` with `|S_lit| = 5` violating `3 * |S_lit| ≤ 2 * |V|`. -/
theorem exists_literal_vs_repaired_witness :
    ∃ (d : GreedyDecomp counterexampleGraph52) (S : Finset (Fin 7))
      (XFinal : Finset (graphH 3 ↪g counterexampleGraph52)) (S_lit : Finset (Fin 7)),
      IsRepairedFiveProcessResult d S XFinal ∧
        IsLiteralFiveProcessResult d S_lit ∧
        S.card = 3 ∧
        3 * S.card ≤ 2 * Fintype.card (Fin 7) ∧
        S_lit.card = 5 ∧
        ¬ (3 * S_lit.card ≤ 2 * Fintype.card (Fin 7)) := by
  obtain ⟨d⟩ := exists_greedyDecomp counterexampleGraph52
  have hcf : counterexampleGraph52.CliqueFree 5 := counterexampleGraph52_standing.2.2.2
  obtain ⟨S, XFinal, hrep⟩ := exists_repairedFiveProcessResult d hcf
  obtain ⟨S_lit, hlit⟩ := exists_literalFiveProcessResult d hcf
  have h0 := greedyDecomp_counterexampleGraph52_packs_zero d
  have h1 := greedyDecomp_counterexampleGraph52_packs_one d
  obtain ⟨H, h2⟩ := greedyDecomp_counterexampleGraph52_packs_two d
  obtain ⟨h3, h4, h5, _⟩ := greedyDecomp_counterexampleGraph52_packs_three_to_five d
  have hS_card : S.card = 3 := hrep.card_eq_three_of_single_H3 h0 h1 h2 h3 h4 h5
  have hS_le : 3 * S.card ≤ 2 * Fintype.card (Fin 7) := by
    rw [hS_card, Fintype.card_fin]
    omega
  obtain ⟨hSlit_card, hSlit_not, _⟩ := literal_process5_not_two_thirds_bound d S_lit hlit
  exact ⟨d, S, XFinal, S_lit, hrep, hlit, hS_card, hS_le, hSlit_card, hSlit_not⟩

end DisproofAndWitness

end Papers.arxiv_2507_13752
