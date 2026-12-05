module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09453.ConnectedRTD
public import Papers.arxiv_2502_09453.StarConcepts
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Connected-Set Examples (Section 3.2, `ex:con` and Fig. 2)

Formalizes all concrete graph families and Examples `ex:con` of Section 3.2 of `arXiv:2502.09453`:
- Paths $P_n$ ($n \ge 2$): $(\ell, \mathrm{RTD}, \mathrm{VCD})$-triple $(2, 2, 2)$,
- 4-cycle $C_4$: $(\ell, \mathrm{RTD}, \mathrm{VCD})$-triple $(2, 3, 3)$ with
  $|\mathcal{C}_{\mathrm{con}}(C_4)| = 14$ and $|\mathcal{C}_{\mathrm{con}}(C_4) \setminus
  \{\emptyset\}| = 13$,
- 7-vertex graph `figConGraph` (Fig. 2, `fig:con`): $(\ell, \mathrm{RTD}, \mathrm{VCD})$-triple
  $(4, 4, 5)$,
- Complete graphs $K_n$: $(\ell, \mathrm{RTD}, \mathrm{VCD})$-triple $(n - 1, n, n)$ for $n \ge 3$
  (under $\emptyset \in \mathcal{C}_{\mathrm{con}}$), public refutation of the literal
  $(n - 1, n - 1, n - 1)$ claim at $K_3$ under $\emptyset \in \mathcal{C}_{\mathrm{con}}$, and
  exact $(n - 1, n - 1, n - 1)$ for $\mathcal{C}_{\mathrm{con}}(K_n) \setminus \{\emptyset\}$
  ($n \ge 3$),
- Non-degenerate joint-hypothesis witness for the maximal-opponent theorems (`lem:opponents`).
-/

public section

namespace Papers.arxiv_2502_09453

section ExamplesCon

/-- Example `ex:con` (`main.tex:1186-1191`): for every $n \ge 2$, the path graph $P_n$ has
$(\ell, \mathrm{RTD}, \mathrm{VCD})$-triple $(2, 2, 2)$. -/
theorem conTriple_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    maxLeafConnected (SimpleGraph.pathGraph n) = 2 ∧
    rtd (conConcepts (SimpleGraph.pathGraph n)) = 2 ∧
    (conConcepts (SimpleGraph.pathGraph n)).vcDim = 2 := by
  have htree : (SimpleGraph.pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.2 (by omega)
  have hleaves_eq : treeLeaves (SimpleGraph.pathGraph n) =
      ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) := by
    ext v
    rw [mem_treeLeaves_iff_card, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hle
      by_contra hnot
      push Not at hnot
      have hv0 : v.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
      have hvn : v.val ≠ n - 1 := fun h ↦ hnot.2 (Fin.ext h)
      let vL : Fin n := ⟨v.val - 1, by omega⟩
      let vR : Fin n := ⟨v.val + 1, by omega⟩
      have hLR : vL ≠ vR := fun h ↦ by
        have := congrArg Fin.val h; dsimp [vL, vR] at this; omega
      have hpair : ({vL, vR} : Finset (Fin n)) ⊆ openNeighborhood (SimpleGraph.pathGraph n) v := by
        intro w hw
        rw [mem_openNeighborhood, SimpleGraph.pathGraph_adj]
        rcases Finset.mem_insert.1 hw with rfl | hw'
        · right; dsimp [vL]; omega
        · rw [Finset.mem_singleton.1 hw']; left; rfl
      have hge2 := Finset.card_le_card hpair
      rw [Finset.card_pair hLR] at hge2
      omega
    · rintro (rfl | rfl)
      · have hsub : openNeighborhood (SimpleGraph.pathGraph n) ⟨0, by omega⟩ ⊆
            {⟨1, by omega⟩} := by
          intro w hw
          have hadj := SimpleGraph.pathGraph_adj.1 (mem_openNeighborhood.1 hw)
          dsimp only at hadj
          exact Finset.mem_singleton.2 (Fin.ext (by dsimp only; omega))
        exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton _))
      · have hsub : openNeighborhood (SimpleGraph.pathGraph n) ⟨n - 1, by omega⟩ ⊆
            {⟨n - 2, by omega⟩} := by
          intro w hw
          have hadj := SimpleGraph.pathGraph_adj.1 (mem_openNeighborhood.1 hw)
          dsimp only at hadj
          exact Finset.mem_singleton.2 (Fin.ext (by dsimp only; omega))
        exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton _))
  have hnum : numTreeLeaves (SimpleGraph.pathGraph n) = 2 := by
    rw [numTreeLeaves_eq_card, hleaves_eq, Finset.card_pair]
    intro h
    have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [maxLeafConnected_of_isTree htree, hnum]
  · rw [rtd_conConcepts_of_isTree htree, hnum]
  · rw [vcDim_conConcepts_of_isTree htree, hnum]

private theorem cycleGraph_four_adj_iff (a b : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 3)) ∨
      (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
      (a = 2 ∧ (b = 1 ∨ b = 3)) ∨
      (a = 3 ∧ (b = 0 ∨ b = 2)) := by
  rw [SimpleGraph.cycleGraph_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- Example `ex:con` (`main.tex:1192-1199`): the 4-cycle $C_4$ has
$\mathcal{C}_{\mathrm{con}}(C_4) = 2^{\mathrm{Fin}\, 4} \setminus \{\{0, 2\}, \{1, 3\}\}$ of size
$14$ (and $13$ excluding $\emptyset$), and $(\ell, \mathrm{RTD}, \mathrm{VCD})$-triple $(2, 3, 3)$.
-/
theorem conTriple_cycleGraph_four :
    maxLeafConnected (SimpleGraph.cycleGraph 4) = 2 ∧
    (conConcepts (SimpleGraph.cycleGraph 4)).card = 14 ∧
    ((conConcepts (SimpleGraph.cycleGraph 4)).erase ∅).card = 13 ∧
    rtd (conConcepts (SimpleGraph.cycleGraph 4)) = 3 ∧
    (conConcepts (SimpleGraph.cycleGraph 4)).vcDim = 3 := by
  classical
  have hconn : (SimpleGraph.cycleGraph 4).Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ x : Fin 4, (SimpleGraph.cycleGraph 4).Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((cycleGraph_four_adj_iff 0 1).2 (by decide))
      · exact (SimpleGraph.Adj.reachable (v := (1 : Fin 4))
          ((cycleGraph_four_adj_iff 0 1).2 (by decide))).trans
          (SimpleGraph.Adj.reachable ((cycleGraph_four_adj_iff 1 2).2 (by decide)))
      · exact SimpleGraph.Adj.reachable ((cycleGraph_four_adj_iff 0 3).2 (by decide))
    exact (h0 a).symm.trans (h0 b)
  have hdeg2 : ∀ v : Fin 4, (openNeighborhood (SimpleGraph.cycleGraph 4) v).card = 2 := by
    intro v
    fin_cases v
    · have h : openNeighborhood (SimpleGraph.cycleGraph 4) 0 = {1, 3} := by
        ext w; rw [mem_openNeighborhood, cycleGraph_four_adj_iff]; fin_cases w <;> decide
      change (openNeighborhood (SimpleGraph.cycleGraph 4) 0).card = 2; rw [h]; decide
    · have h : openNeighborhood (SimpleGraph.cycleGraph 4) 1 = {0, 2} := by
        ext w; rw [mem_openNeighborhood, cycleGraph_four_adj_iff]; fin_cases w <;> decide
      change (openNeighborhood (SimpleGraph.cycleGraph 4) 1).card = 2; rw [h]; decide
    · have h : openNeighborhood (SimpleGraph.cycleGraph 4) 2 = {1, 3} := by
        ext w; rw [mem_openNeighborhood, cycleGraph_four_adj_iff]; fin_cases w <;> decide
      change (openNeighborhood (SimpleGraph.cycleGraph 4) 2).card = 2; rw [h]; decide
    · have h : openNeighborhood (SimpleGraph.cycleGraph 4) 3 = {0, 2} := by
        ext w; rw [mem_openNeighborhood, cycleGraph_four_adj_iff]; fin_cases w <;> decide
      change (openNeighborhood (SimpleGraph.cycleGraph 4) 3).card = 2; rw [h]; decide
  have hell : maxLeafConnected (SimpleGraph.cycleGraph 4) = 2 := by
    apply le_antisymm
    · rw [maxLeafConnected_le_iff]
      intro T hTG hT
      have hsum : ∑ x : Fin 4, T.degree x = 6 := by
        rw [T.sum_degrees_eq_twice_card_edges]
        have hE := hT.card_edgeFinset
        have h4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
        omega
      let L := treeLeaves T
      let I := Finset.univ \ L
      have hLI : L.card + I.card = 4 := by
        have h1 : I.card = (Finset.univ : Finset (Fin 4)).card - L.card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ L)
        have hU : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
        have hL4 : L.card ≤ 4 := by simpa [hU] using Finset.card_le_univ L
        omega
      have hsplit : ∑ x : Fin 4, T.degree x =
          (∑ x ∈ L, T.degree x) + (∑ x ∈ I, T.degree x) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext x; simp
      have hsL : ∑ x ∈ L, T.degree x ≤ L.card := by
        calc ∑ x ∈ L, T.degree x ≤ ∑ _ ∈ L, (1 : ℕ) := Finset.sum_le_sum fun x hx ↦ by
              rw [← card_openNeighborhood]; exact mem_treeLeaves_iff_card.1 hx
          _ = L.card := by simp
      have hsI : ∑ x ∈ I, T.degree x ≤ 2 * I.card := by
        calc ∑ x ∈ I, T.degree x ≤ ∑ _ ∈ I, (2 : ℕ) := Finset.sum_le_sum fun x _ ↦ by
              rw [← card_openNeighborhood]
              have h1 : (openNeighborhood T x).card ≤
                  (openNeighborhood (SimpleGraph.cycleGraph 4) x).card :=
                Finset.card_le_card fun y hy ↦
                  mem_openNeighborhood.2 (hTG (mem_openNeighborhood.1 hy))
              rw [hdeg2 x] at h1; exact h1
          _ = 2 * I.card := by simp [mul_comm]
      rw [numTreeLeaves_eq_card]
      change L.card ≤ 2
      omega
    · have hle : SimpleGraph.pathGraph 4 ≤ SimpleGraph.cycleGraph 4 := by
        intro u v h
        rw [SimpleGraph.pathGraph_adj] at h
        rw [cycleGraph_four_adj_iff]
        fin_cases u <;> fin_cases v <;> simp at h ⊢
      have hptree : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph.2 (by decide)
      have hp2 := (conTriple_pathGraph (n := 4) (by decide)).1
      rw [maxLeafConnected_of_isTree hptree] at hp2
      exact hp2 ▸ numTreeLeaves_le_maxLeafConnected hle hptree
  have hcon_eq : conConcepts (SimpleGraph.cycleGraph 4) =
      (Finset.univ : Finset (Finset (Fin 4))) \
        ({({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4))) := by
    ext C
    rw [mem_conConcepts, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro hC
      refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
      · subst hEq
        obtain ⟨p⟩ := hC ⟨0, by simp⟩ ⟨2, by simp⟩
        cases p with
        | @cons _ b _ h0b _ =>
          have hb := Finset.mem_coe.1 b.2
          rcases b with ⟨b, _⟩
          have hadj : (SimpleGraph.cycleGraph 4).Adj 0 b := h0b
          rw [cycleGraph_four_adj_iff] at hadj
          fin_cases b <;> simp at hb hadj
      · subst hEq
        obtain ⟨p⟩ := hC ⟨1, by simp⟩ ⟨3, by simp⟩
        cases p with
        | @cons _ b _ h1b _ =>
          have hb := Finset.mem_coe.1 b.2
          rcases b with ⟨b, _⟩
          have hadj : (SimpleGraph.cycleGraph 4).Adj 1 b := h1b
          rw [cycleGraph_four_adj_iff] at hadj
          fin_cases b <;> simp at hb hadj
    · rintro ⟨hne02, hne13⟩
      intro a b
      by_cases hab : a = b
      · rw [hab]
      · by_cases hadj : (SimpleGraph.cycleGraph 4).Adj a.1 b.1
        · exact SimpleGraph.Adj.reachable hadj
        · have hex_mid : ∃ c : Fin 4, c ∈ C ∧ (SimpleGraph.cycleGraph 4).Adj a.1 c ∧
              (SimpleGraph.cycleGraph 4).Adj c b.1 := by
            rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
            have haC : a ∈ C := Finset.mem_coe.1 ha
            have hbC : b ∈ C := Finset.mem_coe.1 hb
            have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
            have hcases :
                (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
              rw [cycleGraph_four_adj_iff] at hadj
              fin_cases a <;> fin_cases b <;> simp at hab' hadj ⊢
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · by_cases h1 : (1 : Fin 4) ∈ C
              · exact ⟨1, h1, (cycleGraph_four_adj_iff 0 1).2 (by decide),
                  (cycleGraph_four_adj_iff 1 2).2 (by decide)⟩
              · by_cases h3 : (3 : Fin 4) ∈ C
                · exact ⟨3, h3, (cycleGraph_four_adj_iff 0 3).2 (by decide),
                    (cycleGraph_four_adj_iff 3 2).2 (by decide)⟩
                · exfalso; apply hne02; ext x; fin_cases x <;> simp [haC, hbC, h1, h3]
            · by_cases h1 : (1 : Fin 4) ∈ C
              · exact ⟨1, h1, (cycleGraph_four_adj_iff 2 1).2 (by decide),
                  (cycleGraph_four_adj_iff 1 0).2 (by decide)⟩
              · by_cases h3 : (3 : Fin 4) ∈ C
                · exact ⟨3, h3, (cycleGraph_four_adj_iff 2 3).2 (by decide),
                    (cycleGraph_four_adj_iff 3 0).2 (by decide)⟩
                · exfalso; apply hne02; ext x; fin_cases x <;> simp [haC, hbC, h1, h3]
            · by_cases h0 : (0 : Fin 4) ∈ C
              · exact ⟨0, h0, (cycleGraph_four_adj_iff 1 0).2 (by decide),
                  (cycleGraph_four_adj_iff 0 3).2 (by decide)⟩
              · by_cases h2 : (2 : Fin 4) ∈ C
                · exact ⟨2, h2, (cycleGraph_four_adj_iff 1 2).2 (by decide),
                    (cycleGraph_four_adj_iff 2 3).2 (by decide)⟩
                · exfalso; apply hne13; ext x; fin_cases x <;> simp [haC, hbC, h0, h2]
            · by_cases h0 : (0 : Fin 4) ∈ C
              · exact ⟨0, h0, (cycleGraph_four_adj_iff 3 0).2 (by decide),
                  (cycleGraph_four_adj_iff 0 1).2 (by decide)⟩
              · by_cases h2 : (2 : Fin 4) ∈ C
                · exact ⟨2, h2, (cycleGraph_four_adj_iff 3 2).2 (by decide),
                    (cycleGraph_four_adj_iff 2 1).2 (by decide)⟩
                · exfalso; apply hne13; ext x; fin_cases x <;> simp [haC, hbC, h0, h2]
          obtain ⟨c, hcC, hac, hcb⟩ := hex_mid
          exact (SimpleGraph.Adj.reachable (v := (⟨c, Finset.mem_coe.2 hcC⟩ : (C : Set (Fin 4))))
            hac).trans (SimpleGraph.Adj.reachable hcb)
  have hcard14 : (conConcepts (SimpleGraph.cycleGraph 4)).card = 14 := by
    rw [hcon_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    decide
  have hcard13 : ((conConcepts (SimpleGraph.cycleGraph 4)).erase ∅).card = 13 := by
    rw [Finset.card_erase_of_mem (empty_mem_conConcepts _), hcard14]
  have hrtd_gt2 : 2 < rtd (conConcepts (SimpleGraph.cycleGraph 4)) := by
    apply lt_rtd_of_sum_choose_lt_card
    rw [hcard14, Fintype.card_fin]
    decide
  have hchain := conConcepts_chain_of_connected hconn
  refine ⟨hell, hcard14, hcard13, by omega, by omega⟩

/-- The 7-vertex graph of Fig. 2 (`fig:con`, `main.tex:1200-1292`), with vertices
`0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = f, 6 = g`: a complete binary tree of height 2 plus the
four bipartite edges `{3, 4} × {5, 6}`. -/
@[expose]
def figConGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 5 ∨ v = 6)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 5 ∨ v = 6)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 5 ∨ v = 6)) ∨
    (u = 5 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 6 ∧ (v = 2 ∨ v = 3 ∨ v = 4))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

private def figConAdjBool (u v : Fin 7) : Bool :=
  (u == 0 && (v == 1 || v == 2)) ||
  (u == 1 && (v == 0 || v == 3 || v == 4)) ||
  (u == 2 && (v == 0 || v == 5 || v == 6)) ||
  (u == 3 && (v == 1 || v == 5 || v == 6)) ||
  (u == 4 && (v == 1 || v == 5 || v == 6)) ||
  (u == 5 && (v == 2 || v == 3 || v == 4)) ||
  (u == 6 && (v == 2 || v == 3 || v == 4))

private theorem figConGraph_adj_iff_bool (u v : Fin 7) :
    figConGraph.Adj u v ↔ figConAdjBool u v = true := by
  fin_cases u <;> fin_cases v <;> simp [figConGraph, figConAdjBool]

/-- The complete binary spanning tree of height 2 inside `figConGraph` (edges
`0-1, 0-2, 1-3, 1-4, 2-5, 2-6`). -/
private def figConSpanTree : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 5 ∨ v = 6)) ∨
    (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 1) ∨ (u = 5 ∧ v = 2) ∨ (u = 6 ∧ v = 2)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

private theorem figConSpanTree_le : figConSpanTree ≤ figConGraph := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [figConSpanTree, figConGraph]

private def figConIndepOutside (u v : Fin 7) : Bool :=
  (List.finRange 7).all fun a ↦
    (List.finRange 7).all fun b ↦
      if a != u && a != v && !figConAdjBool u a && !figConAdjBool v a &&
         b != u && b != v && !figConAdjBool u b && !figConAdjBool v b
      then !figConAdjBool a b else true

private theorem figConIndepOutside_all :
    (List.finRange 7).all (fun u ↦ (List.finRange 7).all fun v ↦
      !figConAdjBool u v || figConIndepOutside u v) = true := by
  decide

/-- Helper: every edge `X = {u, v}` of `figConGraph` has $|N^o(X)| \le 4$ and its complement
outside $N[X]$ is an independent set (matching the table in `main.tex:1236-1249`). -/
private theorem figConGraph_edge_props {u v : Fin 7} (huv : figConGraph.Adj u v) :
    (setOpenNeighborhood figConGraph {u, v}).card ≤ 4 ∧
    ∀ a b : Fin 7, a ∉ setClosedNeighborhood figConGraph {u, v} →
      b ∉ setClosedNeighborhood figConGraph {u, v} → ¬ figConGraph.Adj a b := by
  have h1 : ∀ u v : Fin 7, figConAdjBool u v = true →
      (Finset.univ.filter fun w : Fin 7 ↦
        w ≠ u ∧ w ≠ v ∧ (figConAdjBool u w = true ∨ figConAdjBool v w = true)).card ≤ 4 := by
    decide
  have huvb : figConAdjBool u v = true := (figConGraph_adj_iff_bool u v).1 huv
  refine ⟨?_, ?_⟩
  · have hEq : setOpenNeighborhood figConGraph {u, v} =
        Finset.univ.filter fun w : Fin 7 ↦
          w ≠ u ∧ w ≠ v ∧ (figConAdjBool u w = true ∨ figConAdjBool v w = true) := by
      ext w
      rw [mem_setOpenNeighborhood, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or,
        exists_eq_or_imp, exists_eq_left, figConGraph_adj_iff_bool, and_assoc]
    rw [hEq]
    exact h1 u v huvb
  · intro a b ha hb hab
    rw [mem_setClosedNeighborhood] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      not_or, figConGraph_adj_iff_bool] at ha hb
    have hstep1 := (List.all_eq_true.1 figConIndepOutside_all) u (List.mem_finRange u)
    have hstep2 := (List.all_eq_true.1 hstep1) v (List.mem_finRange v)
    simp only [huvb, Bool.not_true, Bool.false_or] at hstep2
    have hstep3 := (List.all_eq_true.1 hstep2) a (List.mem_finRange a)
    have hstep4 := (List.all_eq_true.1 hstep3) b (List.mem_finRange b)
    have hcond : (a != u && a != v && !figConAdjBool u a && !figConAdjBool v a &&
        b != u && b != v && !figConAdjBool u b && !figConAdjBool v b) = true := by
      simp [ha.1.1, ha.1.2, ha.2.1, ha.2.2, hb.1.1, hb.1.2, hb.2.1, hb.2.2]
    simp [hcond, (figConGraph_adj_iff_bool a b).1 hab] at hstep4

/-- Helper: any two distinct leaves `v, w ∈ {3, 4, 5, 6}` of `figConSpanTree` are connected in
`figConGraph` by a path avoiding `0` and all other leaves. -/
private theorem figConGraph_leaf_paths (v w : Fin 7)
    (hv : v ∈ ({3, 4, 5, 6} : Finset (Fin 7))) (hw : w ∈ ({3, 4, 5, 6} : Finset (Fin 7)))
    (hvw : v ≠ w) :
    ∃ p : figConGraph.Walk v w, (0 : Fin 7) ∉ p.support ∧
      ∀ z ∈ ({3, 4, 5, 6} : Finset (Fin 7)), z ≠ v → z ≠ w → z ∉ p.support := by
  by_cases hadj : figConGraph.Adj v w
  · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      constructor <;> rintro rfl <;> simp at hv hw,
      fun z _ hzv hzw ↦ by simp [hzv, hzw]⟩
  · have hcases : (v = 3 ∧ w = 4) ∨ (v = 4 ∧ w = 3) ∨ (v = 5 ∧ w = 6) ∨ (v = 6 ∧ w = 5) := by
      rw [figConGraph_adj_iff_bool] at hadj
      fin_cases v <;> fin_cases w <;> simp [figConAdjBool] at hv hw hvw hadj ⊢
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨SimpleGraph.Walk.cons (v := (1 : Fin 7))
        ((figConGraph_adj_iff_bool 3 1).2 rfl)
        (SimpleGraph.Walk.cons ((figConGraph_adj_iff_bool 1 4).2 rfl) SimpleGraph.Walk.nil),
        by simp, fun z hz hzv hzw ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      exact ⟨hzv, fun h ↦ by subst h; simp at hz, hzw⟩
    · refine ⟨SimpleGraph.Walk.cons (v := (1 : Fin 7))
        ((figConGraph_adj_iff_bool 4 1).2 rfl)
        (SimpleGraph.Walk.cons ((figConGraph_adj_iff_bool 1 3).2 rfl) SimpleGraph.Walk.nil),
        by simp, fun z hz hzv hzw ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      exact ⟨hzv, fun h ↦ by subst h; simp at hz, hzw⟩
    · refine ⟨SimpleGraph.Walk.cons (v := (2 : Fin 7))
        ((figConGraph_adj_iff_bool 5 2).2 rfl)
        (SimpleGraph.Walk.cons ((figConGraph_adj_iff_bool 2 6).2 rfl) SimpleGraph.Walk.nil),
        by simp, fun z hz hzv hzw ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      exact ⟨hzv, fun h ↦ by subst h; simp at hz, hzw⟩
    · refine ⟨SimpleGraph.Walk.cons (v := (2 : Fin 7))
        ((figConGraph_adj_iff_bool 6 2).2 rfl)
        (SimpleGraph.Walk.cons ((figConGraph_adj_iff_bool 2 5).2 rfl) SimpleGraph.Walk.nil),
        by simp, fun z hz hzv hzw ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      exact ⟨hzv, fun h ↦ by subst h; simp at hz, hzw⟩

/-- Example `ex:con` (`main.tex:1200-1292`): the 7-vertex graph `figConGraph` (Fig. 2, `fig:con`)
is connected and has $(\ell, \mathrm{RTD}, \mathrm{VCD})$-triple $(4, 4, 5)$. -/
theorem conTriple_figCon :
    figConGraph.Connected ∧
    maxLeafConnected figConGraph = 4 ∧
    rtd (conConcepts figConGraph) = 4 ∧
    (conConcepts figConGraph).vcDim = 5 := by
  classical
  have hT₀_conn : figConSpanTree.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ x : Fin 7, figConSpanTree.Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [figConSpanTree])
      · exact SimpleGraph.Adj.reachable (by simp [figConSpanTree])
      · exact (SimpleGraph.Adj.reachable (v := (1 : Fin 7)) (by simp [figConSpanTree])).trans
          (SimpleGraph.Adj.reachable (by simp [figConSpanTree]))
      · exact (SimpleGraph.Adj.reachable (v := (1 : Fin 7)) (by simp [figConSpanTree])).trans
          (SimpleGraph.Adj.reachable (by simp [figConSpanTree]))
      · exact (SimpleGraph.Adj.reachable (v := (2 : Fin 7)) (by simp [figConSpanTree])).trans
          (SimpleGraph.Adj.reachable (by simp [figConSpanTree]))
      · exact (SimpleGraph.Adj.reachable (v := (2 : Fin 7)) (by simp [figConSpanTree])).trans
          (SimpleGraph.Adj.reachable (by simp [figConSpanTree]))
    exact (h0 a).symm.trans (h0 b)
  have hconn : figConGraph.Connected := hT₀_conn.mono figConSpanTree_le
  have hdeg_le3 : ∀ x : Fin 7, (openNeighborhood figConGraph x).card ≤ 3 := by
    have hbool : ∀ x : Fin 7,
        (Finset.univ.filter fun w : Fin 7 ↦ figConAdjBool x w = true).card ≤ 3 := by decide
    intro x
    have hEq : openNeighborhood figConGraph x =
        Finset.univ.filter fun w : Fin 7 ↦ figConAdjBool x w = true := by
      ext w; rw [mem_openNeighborhood, Finset.mem_filter]
      simp [figConGraph_adj_iff_bool]
    rw [hEq]; exact hbool x
  have hT₀_deg : ∀ x : Fin 7,
      (openNeighborhood figConSpanTree x).card =
        if x = 0 then 2 else if x = 1 ∨ x = 2 then 3 else 1 := by
    intro x
    fin_cases x
    · have h : openNeighborhood figConSpanTree 0 = {1, 2} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figConSpanTree]
      change (openNeighborhood figConSpanTree 0).card = _; rw [h]; decide
    · have h : openNeighborhood figConSpanTree 1 = {0, 3, 4} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figConSpanTree]
      change (openNeighborhood figConSpanTree 1).card = _; rw [h]; decide
    · have h : openNeighborhood figConSpanTree 2 = {0, 5, 6} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figConSpanTree]
      change (openNeighborhood figConSpanTree 2).card = _; rw [h]; decide
    · have h : openNeighborhood figConSpanTree 3 = {1} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figConSpanTree]
      change (openNeighborhood figConSpanTree 3).card = _; rw [h]; decide
    · have h : openNeighborhood figConSpanTree 4 = {1} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figConSpanTree]
      change (openNeighborhood figConSpanTree 4).card = _; rw [h]; decide
    · have h : openNeighborhood figConSpanTree 5 = {2} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figConSpanTree]
      change (openNeighborhood figConSpanTree 5).card = _; rw [h]; decide
    · have h : openNeighborhood figConSpanTree 6 = {2} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figConSpanTree]
      change (openNeighborhood figConSpanTree 6).card = _; rw [h]; decide
  have hT₀_tree : figConSpanTree.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT₀_conn, ?_⟩
    have hsum : ∑ x : Fin 7, figConSpanTree.degree x = 12 := by
      have hEq : ∑ x : Fin 7, figConSpanTree.degree x =
          ∑ x : Fin 7, (if x = 0 then 2 else if x = 1 ∨ x = 2 then 3 else 1) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← card_openNeighborhood, hT₀_deg x]
      rw [hEq]; decide
    have h2e := figConSpanTree.sum_degrees_eq_twice_card_edges
    have hcardE : figConSpanTree.edgeFinset.card = 6 := by omega
    have hnc : Nat.card figConSpanTree.edgeSet = figConSpanTree.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    rw [hnc, hcardE, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hT₀_leaves_eq : treeLeaves figConSpanTree = {3, 4, 5, 6} := by
    ext x; rw [mem_treeLeaves_iff_card, hT₀_deg x]; fin_cases x <;> decide
  have hT₀_leaves : numTreeLeaves figConSpanTree = 4 := by
    rw [numTreeLeaves_eq_card, hT₀_leaves_eq]; decide
  have hell : maxLeafConnected figConGraph = 4 := by
    apply le_antisymm
    · rw [maxLeafConnected_le_iff]
      intro T hTG hT
      let L := treeLeaves T
      let I := Finset.univ \ L
      have hLI : L.card + I.card = 7 := by
        have h1 : I.card = (Finset.univ : Finset (Fin 7)).card - L.card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ L)
        have hU : (Finset.univ : Finset (Fin 7)).card = 7 := by decide
        have hL7 : L.card ≤ 7 := by simpa [hU] using Finset.card_le_univ L
        omega
      have hsum : ∑ x : Fin 7, T.degree x = 12 := by
        rw [T.sum_degrees_eq_twice_card_edges]
        have hE := hT.card_edgeFinset
        have h7 : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
        omega
      have hsplit : ∑ x : Fin 7, T.degree x =
          (∑ x ∈ L, T.degree x) + (∑ x ∈ I, T.degree x) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext x; simp
      have hsL : ∑ x ∈ L, T.degree x ≤ L.card := by
        calc ∑ x ∈ L, T.degree x ≤ ∑ _ ∈ L, (1 : ℕ) := Finset.sum_le_sum fun x hx ↦ by
              rw [← card_openNeighborhood]; exact mem_treeLeaves_iff_card.1 hx
          _ = L.card := by simp
      have hsI : ∑ x ∈ I, T.degree x ≤ 3 * I.card := by
        calc ∑ x ∈ I, T.degree x ≤ ∑ _ ∈ I, (3 : ℕ) := Finset.sum_le_sum fun x _ ↦ by
              rw [← card_openNeighborhood]
              have h1 : (openNeighborhood T x).card ≤ (openNeighborhood figConGraph x).card :=
                Finset.card_le_card fun y hy ↦
                  mem_openNeighborhood.2 (hTG (mem_openNeighborhood.1 hy))
              exact h1.trans (hdeg_le3 x)
          _ = 3 * I.card := by simp [mul_comm]
      rw [numTreeLeaves_eq_card]
      change L.card ≤ 4
      omega
    · exact hT₀_leaves ▸ numTreeLeaves_le_maxLeafConnected figConSpanTree_le hT₀_tree
  have hvcd : (conConcepts figConGraph).vcDim = 5 := by
    apply le_antisymm
    · have := vcDim_conConcepts_le_maxLeafConnected_add_one hconn; omega
    · have h0_int : (0 : Fin 7) ∉ treeLeaves figConSpanTree := by rw [hT₀_leaves_eq]; decide
      have hpaths : ∀ v w : Fin 7,
          v ∈ treeLeaves figConSpanTree → w ∈ treeLeaves figConSpanTree → v ≠ w →
          ∃ p : figConGraph.Walk v w, (0 : Fin 7) ∉ p.support ∧
            ∀ z ∈ treeLeaves figConSpanTree, z ≠ v → z ≠ w → z ∉ p.support := by
        intro v w hv hw hvw
        rw [hT₀_leaves_eq] at hv hw ⊢
        exact figConGraph_leaf_paths v w hv hw hvw
      obtain ⟨Tsub, u, hTsub, hsubL, hu_int, hsub_paths⟩ :=
        exists_tree_leaf_paths_of_spanningTree figConSpanTree figConSpanTree_le hT₀_tree
          (hT₀_leaves.trans hell.symm) 0 h0_int hpaths
      have hge := vcDim_conConcepts_ge_of_tree_leaf_paths Tsub hTsub u hu_int hsub_paths
      omega
  have hrtd : rtd (conConcepts figConGraph) = 4 := by
    apply le_antisymm
    · let tier : Finset (Fin 7) → ℕ := fun X ↦ if 2 ≤ X.card then 2 else if X = ∅ then 1 else 0
      let r : Finset (Fin 7) → Finset (Fin 7) → Prop := fun a b ↦
        tier a < tier b ∨ (tier a = tier b ∧ a.card < b.card)
      have hr : IsPreferenceRel (conConcepts figConGraph) r := by
        refine ⟨fun c _ hrc ↦ ?_, fun a _ b _ c _ hab hbc ↦ ?_⟩
        · rcases hrc with h | ⟨_, h⟩ <;> omega
        · rcases hab with h1 | ⟨he1, hs1⟩ <;> rcases hbc with h2 | ⟨he2, hs2⟩
          · exact Or.inl (lt_trans h1 h2)
          · exact Or.inl (he2 ▸ h1)
          · exact Or.inl (he1.symm ▸ h2)
          · exact Or.inr ⟨he1.trans he2, lt_trans hs1 hs2⟩
      let T : Finset (Fin 7) → Finset (Fin 7) := fun X ↦
        if hne : X.Nonempty then
          if X.card = 1 then closedNeighborhood figConGraph hne.choose
          else if X.card = 2 then setOpenNeighborhood figConGraph X
          else Finset.univ \ X
        else {1, 2, 3, 4}
      have hpb : IsPBTeacher (conConcepts figConGraph) T r := by
        refine ⟨hr, fun X hX C hC hne hnr ↦ ?_⟩
        by_contra hno
        push Not at hno
        by_cases hXne : X.Nonempty
        · by_cases hX1 : X.card = 1
          · have hTX : T X = closedNeighborhood figConGraph hXne.choose := by
              simp [T, hXne, hX1]
            rw [hTX] at hno
            let u := hXne.choose
            have huX : u ∈ X := hXne.choose_spec
            have hXeq : X = {u} := Finset.card_eq_one.1 hX1 |> fun ⟨v, hv⟩ ↦ by
              have huv : u = v := Finset.mem_singleton.1 (hv ▸ huX)
              exact huv ▸ hv
            have huC : u ∈ C := (hno u (self_mem_closedNeighborhood _ u)).to_iff.mp huX
            have hdisj : Disjoint C (setOpenNeighborhood figConGraph X) := by
              rw [Finset.disjoint_left]
              intro z hzC hzN
              obtain ⟨hzX, x, hxX, hxz⟩ := mem_setOpenNeighborhood.1 hzN
              have hxu : x = u := Finset.mem_singleton.1 (hXeq ▸ hxX)
              have hzCl : z ∈ closedNeighborhood figConGraph u :=
                mem_closedNeighborhood.2 (Or.inr (hxu ▸ hxz))
              exact hzX ((hno z hzCl).to_iff.mpr hzC)
            have hsub : C ⊆ X :=
              subset_of_isConnectedSet_of_disjoint_setOpenNeighborhood (mem_conConcepts.1 hC)
                huX huC hdisj
            have hCeq : C = X := Finset.eq_of_subset_of_card_le hsub (by
              have : 1 ≤ C.card := Finset.card_pos.2 ⟨u, huC⟩; omega)
            exact hne hCeq
          · by_cases hX2 : X.card = 2
            · have hTX : T X = setOpenNeighborhood figConGraph X := by simp [T, hXne, hX2]
              rw [hTX] at hno
              have htierX : tier X = 2 := by simp [tier, hX2]
              have hdisj : Disjoint C (setOpenNeighborhood figConGraph X) := by
                rw [Finset.disjoint_left]
                intro z hzC hzN
                have hzX : z ∈ X := (hno z hzN).to_iff.mpr hzC
                exact (mem_setOpenNeighborhood.1 hzN).1 hzX
              by_cases hC_le1 : C.card ≤ 1
              · have htierC : tier C ≤ 1 := by
                  dsimp only [tier]; split_ifs <;> omega
                exact hnr (Or.inl (by omega))
              · exfalso
                by_cases hinter : (C ∩ X).Nonempty
                · obtain ⟨u, hu⟩ := hinter
                  rcases Finset.mem_inter.1 hu with ⟨huC, huX⟩
                  have hsub : C ⊆ X :=
                    subset_of_isConnectedSet_of_disjoint_setOpenNeighborhood (mem_conConcepts.1 hC)
                      huX huC hdisj
                  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
                · obtain ⟨u, v, huv_ne, hXpair⟩ := Finset.card_eq_two.1 hX2
                  have huv : figConGraph.Adj u v := by
                    obtain ⟨p⟩ := (mem_conConcepts.1 hX)
                      ⟨u, hXpair.symm ▸ Finset.mem_insert_self u {v}⟩
                      ⟨v, hXpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
                    cases p with
                    | nil => exact (huv_ne rfl).elim
                    | @cons _ b _ hub _ =>
                      have hb : b.1 ∈ ({u, v} : Finset (Fin 7)) := hXpair ▸ Finset.mem_coe.1 b.2
                      rcases Finset.mem_insert.1 hb with h1 | h2
                      · exact (hub.ne (Subtype.ext h1.symm)).elim
                      · exact (Finset.mem_singleton.1 h2) ▸ hub
                  have hind := (figConGraph_edge_props huv).2
                  obtain ⟨a, haC, b, hbC, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < C.card)
                  obtain ⟨p⟩ := (mem_conConcepts.1 hC) ⟨a, haC⟩ ⟨b, hbC⟩
                  cases p with
                  | nil => exact hab rfl
                  | @cons _ d _ had _ =>
                    have hC_out : ∀ z ∈ C, z ∉ setClosedNeighborhood figConGraph {u, v} := by
                      intro z hzC hzCl
                      rw [← hXpair] at hzCl
                      rcases mem_setClosedNeighborhood.1 hzCl with hzX | ⟨x, hxX, hxz⟩
                      · exact hinter ⟨z, Finset.mem_inter.2 ⟨hzC, hzX⟩⟩
                      · by_cases hzX : z ∈ X
                        · exact hinter ⟨z, Finset.mem_inter.2 ⟨hzC, hzX⟩⟩
                        · exact Finset.disjoint_left.1 hdisj hzC
                            (mem_setOpenNeighborhood.2 ⟨hzX, x, hxX, hxz⟩)
                    exact hind a d.1 (hC_out a haC) (hC_out d.1 (Finset.mem_coe.1 d.2)) had
            · have hTX : T X = Finset.univ \ X := by simp [T, hXne, hX1, hX2]
              rw [hTX] at hno
              have hCX : C ⊆ X := by
                intro x hxC
                by_contra hxX
                have hEq := hno x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxX⟩)
                simp [hxX, hxC] at hEq
              have hlt : C.card < X.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hCX, hne⟩)
              have hXge3 : 3 ≤ X.card := by
                have := Finset.card_pos.2 hXne; omega
              have htierX : tier X = 2 := by simp [tier, show 2 ≤ X.card by omega]
              have htierC_le : tier C ≤ 2 := by dsimp only [tier]; split_ifs <;> omega
              by_cases ht : tier C < 2
              · exact hnr (Or.inl (by omega))
              · exact hnr (Or.inr ⟨by omega, hlt⟩)
        · have hXe : X = ∅ := Finset.not_nonempty_iff_eq_empty.1 hXne
          subst hXe
          have hTX : T ∅ = {1, 2, 3, 4} := by simp [T]
          rw [hTX] at hno
          have hC_sub_056 : C ⊆ {0, 5, 6} := by
            intro x hxC
            have hx_not : x ∉ ({1, 2, 3, 4} : Finset (Fin 7)) := fun h ↦ by
              have hEq := hno x h; simp [hxC] at hEq
            fin_cases x <;> simp at hx_not ⊢
          have hC_le1 : C.card ≤ 1 := by
            by_contra hgt
            obtain ⟨a, haC, b, hbC, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < C.card)
            obtain ⟨p⟩ := (mem_conConcepts.1 hC) ⟨a, haC⟩ ⟨b, hbC⟩
            cases p with
            | nil => exact hab rfl
            | @cons _ d _ had _ =>
              have ha' := hC_sub_056 haC
              have hd' := hC_sub_056 (Finset.mem_coe.1 d.2)
              rcases d with ⟨d, _⟩
              have had' : figConGraph.Adj a d := had
              rw [figConGraph_adj_iff_bool] at had'
              fin_cases a <;> fin_cases d <;> simp [figConAdjBool] at ha' hd' had'
          have htierC : tier C = 0 := by simp [tier, show ¬ 2 ≤ C.card by omega, hne]
          have htierX : tier ∅ = 1 := by simp [tier]
          exact hnr (Or.inl (by omega))
      refine rtd_le_of_isPBTeacher hpb fun X hX ↦ ?_
      by_cases hXne : X.Nonempty
      · by_cases hX1 : X.card = 1
        · have hTX : T X = closedNeighborhood figConGraph hXne.choose := by simp [T, hXne, hX1]
          rw [hTX]
          let u := hXne.choose
          have hEq :
              closedNeighborhood figConGraph u = insert u (openNeighborhood figConGraph u) := by
            ext w; rw [mem_closedNeighborhood, Finset.mem_insert, mem_openNeighborhood]
          rw [hEq]
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdeg_le3 u) 1)
        · by_cases hX2 : X.card = 2
          · have hTX : T X = setOpenNeighborhood figConGraph X := by simp [T, hXne, hX2]
            rw [hTX]
            obtain ⟨u, v, huv_ne, hXpair⟩ := Finset.card_eq_two.1 hX2
            have huv : figConGraph.Adj u v := by
              obtain ⟨p⟩ := (mem_conConcepts.1 hX)
                ⟨u, hXpair.symm ▸ Finset.mem_insert_self u {v}⟩
                ⟨v, hXpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
              cases p with
              | nil => exact (huv_ne rfl).elim
              | @cons _ b _ hub _ =>
                have hb : b.1 ∈ ({u, v} : Finset (Fin 7)) := hXpair ▸ Finset.mem_coe.1 b.2
                rcases Finset.mem_insert.1 hb with h1 | h2
                · exact (hub.ne (Subtype.ext h1.symm)).elim
                · exact (Finset.mem_singleton.1 h2) ▸ hub
            rw [hXpair]
            exact (figConGraph_edge_props huv).1
          · have hTX : T X = Finset.univ \ X := by simp [T, hXne, hX1, hX2]
            rw [hTX, Finset.card_sdiff_of_subset (Finset.subset_univ X)]
            have hU : (Finset.univ : Finset (Fin 7)).card = 7 := by decide
            have hX3 : 3 ≤ X.card := by
              have := Finset.card_pos.2 hXne; omega
            omega
      · have hTX : T X = {1, 2, 3, 4} := by simp [T, hXne]
        rw [hTX]; decide
    · rw [← hell]
      exact maxLeafConnected_le_rtd_conConcepts hconn
  exact ⟨hconn, hell, hrtd, hvcd⟩

/-- Every subset of `Fin n` is connected in the complete graph `⊤ : SimpleGraph (Fin n)`. -/
theorem conConcepts_top (n : ℕ) :
    conConcepts (⊤ : SimpleGraph (Fin n)) = Finset.univ := by
  ext C
  simp only [mem_conConcepts, Finset.mem_univ, iff_true]
  intro a b
  by_cases hab : a = b
  · rw [hab]
  · exact SimpleGraph.Adj.reachable (show (⊤ : SimpleGraph (Fin n)).Adj a.1 b.1 from
      fun h ↦ hab (Subtype.ext h))

/-- Excluding the empty set from `conConcepts (⊤ : SimpleGraph (Fin n))` recovers
`starConcepts (⊤ : SimpleGraph (Fin n))` (`main.tex:1182`). -/
theorem conConcepts_top_erase_empty (n : ℕ) :
    (conConcepts (⊤ : SimpleGraph (Fin n))).erase ∅ = starConcepts (⊤ : SimpleGraph (Fin n)) := by
  ext C
  rw [Finset.mem_erase, conConcepts_top, mem_starConcepts]
  simp only [Finset.mem_univ, and_true]
  constructor
  · intro hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    refine ⟨x, hx, fun y _ ↦ ?_⟩
    by_cases hxy : y = x
    · subst hxy; exact self_mem_closedNeighborhood _ y
    · exact mem_closedNeighborhood.2 (Or.inr (Ne.symm hxy))
  · rintro ⟨x, hx, _⟩ hEq
    exact Finset.notMem_empty x (hEq ▸ hx)

/-- For every `3 ≤ n`, `maxLeafConnected (⊤ : SimpleGraph (Fin n)) = n - 1` (`main.tex:1181`). -/
theorem maxLeafConnected_top {n : ℕ} (hn : 3 ≤ n) :
    maxLeafConnected (⊤ : SimpleGraph (Fin n)) = n - 1 := by
  classical
  apply le_antisymm
  · rw [maxLeafConnected_le_iff]
    intro T _ hT
    obtain ⟨u, hu⟩ := exists_interior_of_isTree hT (by simpa using hn)
    have hsub : treeLeaves T ⊆ Finset.univ.erase u := fun v hv ↦
      Finset.mem_erase.2 ⟨fun h ↦ hu (h ▸ hv), Finset.mem_univ v⟩
    rw [numTreeLeaves_eq_card]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  · let starT : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ (u.val = 0 ∧ v.val ≠ 0) ∨ (u.val ≠ 0 ∧ v.val = 0)
        symm := ⟨fun _ _ h ↦
          h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) (fun ⟨h1, h2⟩ ↦ h1 h2)⟩ }
    have hle : starT ≤ (⊤ : SimpleGraph (Fin n)) := fun u v h hEq ↦ by
      subst hEq; exact starT.loopless.irrefl u h
    have hconn : starT.Connected := by
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      have h0 : ∀ x : Fin n, starT.Reachable ⟨0, by omega⟩ x := fun x ↦ by
        by_cases hx : x.val = 0
        · have : x = ⟨0, by omega⟩ := Fin.ext hx; rw [this]
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hx⟩)
      exact (h0 a).symm.trans (h0 b)
    have hdeg_pos : ∀ x : Fin n, x.val ≠ 0 →
        openNeighborhood starT x = {⟨0, by omega⟩} := fun x hx ↦ by
      ext w; rw [mem_openNeighborhood, Finset.mem_singleton]
      exact ⟨fun h ↦ Fin.ext (h.elim (fun ⟨h1, _⟩ ↦ (hx h1).elim) (fun ⟨_, h2⟩ ↦ h2)),
        fun h ↦ Or.inr ⟨hx, congrArg Fin.val h⟩⟩
    have hdeg_zero : openNeighborhood starT ⟨0, by omega⟩ =
        (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ := by
      ext w; rw [mem_openNeighborhood, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true]
      exact ⟨fun h hw ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 (congrArg Fin.val hw)) (fun ⟨h1, _⟩ ↦ h1 rfl),
        fun hw ↦ Or.inl ⟨rfl, fun h ↦ hw (Fin.ext h)⟩⟩
    have htree : starT.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      have hsum : ∑ x : Fin n, starT.degree x = 2 * (n - 1) := by
        rw [← Finset.add_sum_erase Finset.univ (fun x ↦ starT.degree x)
          (Finset.mem_univ ⟨0, by omega⟩)]
        have h0d : starT.degree ⟨0, by omega⟩ = n - 1 := by
          rw [← card_openNeighborhood, hdeg_zero, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        have hrest : ∑ x ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩, starT.degree x =
            n - 1 := by
          calc ∑ x ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩, starT.degree x
              = ∑ _ ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩, (1 : ℕ) :=
                Finset.sum_congr rfl fun x hx ↦ by
                  rw [← card_openNeighborhood,
                    hdeg_pos x (fun h ↦ (Finset.ne_of_mem_erase hx) (Fin.ext h)),
                    Finset.card_singleton]
            _ = n - 1 := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ _), Fintype.card_fin]
        omega
      have h2e := starT.sum_degrees_eq_twice_card_edges
      have hnc : Nat.card starT.edgeSet = starT.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
      rw [hnc, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    have hleaves : numTreeLeaves starT = n - 1 := by
      rw [numTreeLeaves_eq_card]
      have hEq : treeLeaves starT = (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ := by
        ext x
        rw [mem_treeLeaves_iff_card, Finset.mem_erase]
        simp only [Finset.mem_univ, and_true]
        by_cases hx : x.val = 0
        · have hx0 : x = ⟨0, by omega⟩ := Fin.ext hx
          rw [hx0, hdeg_zero, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
          simp; omega
        · rw [hdeg_pos x hx, Finset.card_singleton]
          exact ⟨fun _ h ↦ hx (congrArg Fin.val h), fun _ ↦ le_rfl⟩
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact hleaves ▸ numTreeLeaves_le_maxLeafConnected hle htree

/-- Example `ex:con` for complete graphs $K_n$ (`n ≥ 3`) under `∅ ∈ conConcepts`
(`main.tex:1181-1185`): $\ell(K_n) = n - 1$, while
$\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(K_n)) = \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(K_n))
= n$ (because $\mathcal{C}_{\mathrm{con}}(K_n) = 2^{\mathrm{Fin}\, n}$). -/
theorem conTriple_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    maxLeafConnected (⊤ : SimpleGraph (Fin n)) = n - 1 ∧
    rtd (conConcepts (⊤ : SimpleGraph (Fin n))) = n ∧
    (conConcepts (⊤ : SimpleGraph (Fin n))).vcDim = n := by
  refine ⟨maxLeafConnected_top hn, ?_, ?_⟩
  · rw [conConcepts_top, rtd_univ, Fintype.card_fin]
  · rw [conConcepts_top, vcDim_univ, Fintype.card_fin]

/-- Public refutation of the literal $(n - 1, n - 1, n - 1)$ claim of Example `ex:con` on $K_3$
(`main.tex:1181-1185`) when $\emptyset \in \mathcal{C}_{\mathrm{con}}(K_3)$:
$\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(K_3)) = \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(K_3))
= 3 \neq 2$. -/
theorem conTriple_completeGraph_three_refutation :
    maxLeafConnected (⊤ : SimpleGraph (Fin 3)) = 2 ∧
    rtd (conConcepts (⊤ : SimpleGraph (Fin 3))) = 3 ∧
    (conConcepts (⊤ : SimpleGraph (Fin 3))).vcDim = 3 :=
  conTriple_completeGraph (n := 3) (by decide)

/-- Exact $(\ell, \mathrm{RTD}, \mathrm{VCD})$-triple $(n - 1, n - 1, n - 1)$ for
$\mathcal{C}_{\mathrm{con}}(K_n) \setminus \{\emptyset\}$ (`n ≥ 3`, matching `main.tex:1182-1185`).
-/
theorem conTriple_completeGraph_erase_empty {n : ℕ} (hn : 3 ≤ n) :
    maxLeafConnected (⊤ : SimpleGraph (Fin n)) = n - 1 ∧
    rtd ((conConcepts (⊤ : SimpleGraph (Fin n))).erase ∅) = n - 1 ∧
    ((conConcepts (⊤ : SimpleGraph (Fin n))).erase ∅).vcDim = n - 1 := by
  rw [conConcepts_top_erase_empty]
  have hstar := starTriple_completeGraph n
  exact ⟨maxLeafConnected_top hn, hstar.2.1, hstar.2.2⟩

/-- Non-degenerate joint-hypothesis witness for the opponent theorems (`lem:opponents` and the
Claim in `th:con-rtd-vcd`): in the path graph $P_4$, $\{0\}$ is a nonempty connected set and
$\{2, 3\}$ is a maximal opponent of $\{0\}$ with
$N_{P_4}^o(\{2, 3\}) = \{1\} \subseteq N_{P_4}^o(\{0\})$. -/
theorem witness_maximalOpponent_pathGraph_four :
    IsMaximalOpponent (SimpleGraph.pathGraph 4) {0} {2, 3} ∧
    setOpenNeighborhood (SimpleGraph.pathGraph 4) {2, 3} ⊆
      setOpenNeighborhood (SimpleGraph.pathGraph 4) {0} := by
  have h0con : ({0} : Finset (Fin 4)) ∈ conConcepts (SimpleGraph.pathGraph 4) := by
    rw [mem_conConcepts]
    intro a b
    have ha : a.1 = 0 := Finset.mem_singleton.1 (Finset.mem_coe.1 a.2)
    have hb : b.1 = 0 := Finset.mem_singleton.1 (Finset.mem_coe.1 b.2)
    have : a = b := Subtype.ext (ha.trans hb.symm)
    rw [this]
  have hcl : setClosedNeighborhood (SimpleGraph.pathGraph 4) {0} = {0, 1} := by
    ext x; rw [mem_setClosedNeighborhood]
    simp only [Finset.mem_singleton, exists_eq_left, SimpleGraph.pathGraph_adj]
    fin_cases x <;> decide
  have h2out :
      (2 : Fin 4) ∈ ((setClosedNeighborhood (SimpleGraph.pathGraph 4) {0})ᶜ : Set (Fin 4)) := by
    rw [hcl]; simp
  have h3out :
      (3 : Fin 4) ∈ ((setClosedNeighborhood (SimpleGraph.pathGraph 4) {0})ᶜ : Set (Fin 4)) := by
    rw [hcl]; simp
  let c := ((SimpleGraph.pathGraph 4).induce
      ((setClosedNeighborhood (SimpleGraph.pathGraph 4) {0})ᶜ : Set (Fin 4))).connectedComponentMk
      ⟨2, h2out⟩
  have hmax : IsMaximalOpponent (SimpleGraph.pathGraph 4) {0} {2, 3} := by
    refine ⟨h0con, ⟨0, Finset.mem_singleton_self 0⟩, c, fun y ↦ ?_⟩
    constructor
    · intro hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact ⟨h2out, rfl⟩
      · rw [Finset.mem_singleton.1 hy']
        refine ⟨h3out, SimpleGraph.ConnectedComponent.eq.2 ?_⟩
        exact SimpleGraph.Adj.reachable (show ((SimpleGraph.pathGraph 4).induce _).Adj
          ⟨3, h3out⟩ ⟨2, h2out⟩ from by
            change (SimpleGraph.pathGraph 4).Adj 3 2
            rw [SimpleGraph.pathGraph_adj]; decide)
    · rintro ⟨hyOut, _⟩
      have hy01 : y ∉ ({0, 1} : Finset (Fin 4)) := by
        intro h; exact hyOut (hcl.symm ▸ Finset.mem_coe.2 h)
      fin_cases y <;> simp at hy01 ⊢
  exact ⟨hmax, setOpenNeighborhood_maximalOpponent_subset hmax⟩

end ExamplesCon

end Papers.arxiv_2502_09453
