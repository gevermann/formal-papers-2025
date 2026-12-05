module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O.
   Andriantiana, "On the average size of $1$-nearly independent vertex sets in graphs",
   arXiv:2510.23670, https://arxiv.org/abs/2510.23670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23670.ExtremalGraphs
public import Papers.arxiv_2510_23670.ExtremalTrees
public import Papers.arxiv_2510_23670.FurtherBounds

/-!
# Counterexamples and Non-Vacuity Witnesses

This module proves explicit counterexamples on genuine `SimpleGraph` carriers to the mathematical
discrepancies recorded in `README.md#formalization-notes`, and verifies joint intended-domain
non-vacuity for the main theorem families of Dossou-Olory and Andriantiana, *On the average size
of $1$-nearly independent vertex sets in graphs* (`arXiv:2510.23670`).

## Main declarations

- `counterexample_av1Instance_repeated_edge`: disproof on $P_4$ of the literal repeated-index
  inequality in Lemma `\label{av_1Instance}` (`nearly_vertex.tex:327`).
- `counterexample_tree_corollary_pathGraph_four`: disproof on $P_4$ of the literal equality claim
  for $T = P_4$ in the Section 4 Corollary (`nearly_vertex.tex:926`).
- `counterexample_lem_help_substep_pathGraph_two`: disproof on $K_2 \simeq P_2$ of the
  intermediate decomposition equality `(G - N[v]) - N[u] = G - (N[v] ∪ N[u])` vs
  `σ₀((G - N[v]) - u) + σ₀((G - N[v]) - N[u])` in the proof of `\label{lem:help}`
  (`nearly_vertex.tex:1114--1115`).
- `witness_subdividedStar_nine`, `witness_singleEdgeGraph_six`,
  `witness_goodGraph_top_three`, `witness_oneThird_nonPathTwo`: non-vacuity checks showing all main
  theorem hypothesis bundles are jointly inhabited on genuine non-degenerate graphs.
-/

public section

namespace Papers.arxiv_2510_23670

open Finset SimpleGraph

section ErrataCounterexamples

private lemma avgSize_zero_pathGraph_four_edge (e : Sym2 (Fin 4))
    (he : e ∈ (SimpleGraph.pathGraph 4).edgeFinset) :
    avgSize (deleteVerts (SimpleGraph.pathGraph 4)
      (edgeNeighborFinset (SimpleGraph.pathGraph 4) e)) 0 = 1 / 2 ∨
    avgSize (deleteVerts (SimpleGraph.pathGraph 4)
      (edgeNeighborFinset (SimpleGraph.pathGraph 4) e)) 0 = 0 := by
  have hedges : (SimpleGraph.pathGraph 4).edgeFinset =
      {s((0 : Fin 4), 1), s(1, 2), s(2, 3)} := by decide
  rw [hedges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · have hN : edgeNeighborFinset (SimpleGraph.pathGraph 4) s((0 : Fin 4), 1) = {0, 1, 2} := by
      ext x; rw [edgeNeighborFinset_mk]; fin_cases x <;> decide
    have hc : Fintype.card ↥((edgeNeighborFinset (SimpleGraph.pathGraph 4)
        s((0 : Fin 4), 1) : Set (Fin 4))ᶜ) = 1 := by
      rw [card_compl_finset, hN, Fintype.card_fin]; decide
    have hbot : deleteVerts (SimpleGraph.pathGraph 4)
        (edgeNeighborFinset (SimpleGraph.pathGraph 4) s((0 : Fin 4), 1)) = ⊥ := by
      ext a b; have : a = b := Fintype.card_le_one_iff.mp (by omega) a b; subst this; simp
    left; rw [hbot, avgSize_zero_bot, hc]; norm_num
  · have hN : edgeNeighborFinset (SimpleGraph.pathGraph 4) s((1 : Fin 4), 2) = {0, 1, 2, 3} := by
      ext x; rw [edgeNeighborFinset_mk]; fin_cases x <;> decide
    have hc : Fintype.card ↥((edgeNeighborFinset (SimpleGraph.pathGraph 4)
        s((1 : Fin 4), 2) : Set (Fin 4))ᶜ) = 0 := by
      rw [card_compl_finset, hN, Fintype.card_fin]; decide
    have hemp : IsEmpty ↥((edgeNeighborFinset (SimpleGraph.pathGraph 4)
        s((1 : Fin 4), 2) : Set (Fin 4))ᶜ) := Fintype.card_eq_zero_iff.mp hc
    right; exact avgSize_zero_of_isEmpty _
  · have hN : edgeNeighborFinset (SimpleGraph.pathGraph 4) s((2 : Fin 4), 3) = {1, 2, 3} := by
      ext x; rw [edgeNeighborFinset_mk]; fin_cases x <;> decide
    have hc : Fintype.card ↥((edgeNeighborFinset (SimpleGraph.pathGraph 4)
        s((2 : Fin 4), 3) : Set (Fin 4))ᶜ) = 1 := by
      rw [card_compl_finset, hN, Fintype.card_fin]; decide
    have hbot : deleteVerts (SimpleGraph.pathGraph 4)
        (edgeNeighborFinset (SimpleGraph.pathGraph 4) s((2 : Fin 4), 3)) = ⊥ := by
      ext a b; have : a = b := Fintype.card_le_one_iff.mp (by omega) a b; subst this; simp
    left; rw [hbot, avgSize_zero_bot, hc]; norm_num

/-- Counterexample on $P_4$ to the literal repeated-index inequality in Lemma `\label{av_1Instance}`
(`nearly_vertex.tex:327`): $P_4$ is non-edgeless, yet no edge $e_1 = u_1 v_1 \in E(P_4)$ satisfies
$2 + av_0(P_4 - (N(v_1) \cup N(u_1))) \le av_1(P_4) \le 2 + av_0(P_4 - (N(v_1) \cup N(u_1)))$
because $av_1(P_4) = 12/5$ while $2 + av_0(P_4 - (N(v) \cup N(u))) \in \{2, 5/2\}$. -/
theorem counterexample_av1Instance_repeated_edge :
    SimpleGraph.pathGraph 4 ≠ ⊥ ∧
      ¬ ∃ e₁ ∈ (SimpleGraph.pathGraph 4).edgeFinset,
        2 + avgSize (deleteVerts (SimpleGraph.pathGraph 4)
          (edgeNeighborFinset (SimpleGraph.pathGraph 4) e₁)) 0 ≤
            avgSize (SimpleGraph.pathGraph 4) 1 ∧
        avgSize (SimpleGraph.pathGraph 4) 1 ≤
          2 + avgSize (deleteVerts (SimpleGraph.pathGraph 4)
            (edgeNeighborFinset (SimpleGraph.pathGraph 4) e₁)) 0 := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hadj : (SimpleGraph.pathGraph 4).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  · rintro ⟨e₁, he₁, hlo, hhi⟩
    have hval := avgSize_zero_pathGraph_four_edge e₁ he₁
    have hp4 := avgSize_one_pathGraph_four
    rcases hval with h | h <;> linarith

/-- Counterexample on $P_4$ to the Section 4 Corollary equality claim (`nearly_vertex.tex:926`):
$P_4$ is a $4$-vertex tree, yet $av_1(P_4) = 12/5 < 5/2 = 2 + \max(4 - 3, 0)/2$. -/
theorem counterexample_tree_corollary_pathGraph_four :
    (SimpleGraph.pathGraph 4).IsTree ∧
      Fintype.card (Fin 4) = 4 ∧
      avgSize (SimpleGraph.pathGraph 4) 1 = 12 / 5 ∧
      avgSize (SimpleGraph.pathGraph 4) 1 < 2 + max ((Fintype.card (Fin 4) : ℚ) - 3) 0 / 2 := by
  refine ⟨SimpleGraph.isTree_pathGraph.mpr (by decide), Fintype.card_fin 4,
    avgSize_one_pathGraph_four, ?_⟩
  rw [avgSize_one_pathGraph_four, Fintype.card_fin]
  norm_num

/-- Counterexample on $K_2 \simeq P_2$ showing that in the proof of `\label{lem:help}`
(`nearly_vertex.tex:1114--1115`), applying the deletion recursion at $u \in N(v)$ to $G - N[v]$
fails because $u$ is already deleted from $G - N[v]$: for $G = P_2$ and edge $0 \sim 1$,
$\sigma_0(G - N[1]) = 1$ whereas $\sigma_0(G - N[1]) + \sigma_0(G - (N[1] \cup N[0])) = 2$. -/
theorem counterexample_lem_help_substep_pathGraph_two :
    let G := SimpleGraph.pathGraph 2
    let u : Fin 2 := 0
    let v : Fin 2 := 1
    G.Adj u v ∧
      sigma (deleteVerts G (G.closedNeighborFinset v)) 0 ≠
        sigma (deleteVerts G (G.closedNeighborFinset v)) 0 +
          sigma (deleteVerts G (G.closedNeighborFinset v ∪ G.closedNeighborFinset u)) 0 := by
  intro G u v
  refine ⟨by decide, ?_⟩
  have hNv : G.closedNeighborFinset v = Finset.univ := by
    ext x; fin_cases x <;> simp [G, v, SimpleGraph.pathGraph_adj]
  have hNu : G.closedNeighborFinset u = Finset.univ := by
    ext x; fin_cases x <;> simp [G, u, SimpleGraph.pathGraph_adj]
  have h1 : sigma (deleteVerts G (G.closedNeighborFinset v)) 0 = 1 := by
    rw [hNv]
    have : IsEmpty ↥(((Finset.univ : Finset (Fin 2)) : Set (Fin 2))ᶜ) :=
      ⟨fun ⟨_, hx⟩ ↦ hx (by simp)⟩
    exact sigma_zero_of_isEmpty _
  have h2 : sigma (deleteVerts G (G.closedNeighborFinset v ∪ G.closedNeighborFinset u)) 0 = 1 := by
    rw [hNv, hNu, Finset.union_idempotent]
    have : IsEmpty ↥(((Finset.univ : Finset (Fin 2)) : Set (Fin 2))ᶜ) :=
      ⟨fun ⟨_, hx⟩ ↦ hx (by simp)⟩
    exact sigma_zero_of_isEmpty _
  rw [h1, h2]
  omega

end ErrataCounterexamples

section JointNonVacuityWitnesses

/-- Non-vacuity witness for Section 4 (`\label{Eq:Minfn}` and Theorem for $n > 8$):
`subdividedStar 9` is a $9$-vertex tree strictly above $9/2$ and strictly below $10/2$. -/
theorem witness_subdividedStar_nine :
    (subdividedStar 9).IsTree ∧
      Fintype.card (Fin 9) = 9 ∧
      (9 : ℚ) / 2 < avgSize (subdividedStar 9) 1 ∧
      avgSize (subdividedStar 9) 1 < (10 : ℚ) / 2 := by
  refine ⟨isTree_subdividedStar (by decide), Fintype.card_fin 9, ?_, ?_⟩
  · exact (avgSize_one_subdividedStar_gt_half_iff (by decide)).mpr (by decide)
  · exact_mod_cast avgSize_one_subdividedStar_lt_half_add_one (n := 9) (by decide)

/-- Non-vacuity witness for Section 3 (`\label{Th:GenMax}`): `singleEdgeGraph 6` has $6$ vertices,
is not edgeless, and attains $av_1 = 6/2 + 1 = 4$. -/
theorem witness_singleEdgeGraph_six :
    Fintype.card (Fin 2 ⊕ Fin (6 - 2)) = 6 ∧
      singleEdgeGraph 6 ≠ ⊥ ∧
      avgSize (singleEdgeGraph 6) 1 = (6 : ℚ) / 2 + 1 := by
  refine ⟨card_singleEdgeGraph (by decide), ?_, avgSize_one_singleEdgeGraph (by decide)⟩
  intro hbot
  have h0 := avgSize_one_eq_zero_of_eq_bot (singleEdgeGraph 6) hbot
  have h4 := avgSize_one_singleEdgeGraph (by decide : 2 ≤ 6)
  linarith

/-- Non-vacuity witness for Section 3 (`\label{Thm:ngraph}`): $K_3$ is a non-star good graph
with $3$ vertices attaining $av_1(K_3) = 2$. -/
theorem witness_goodGraph_top_three :
    IsGoodGraph (⊤ : SimpleGraph (Fin 3)) ∧
      Fintype.card (Fin 3) ≠ 1 ∧
      avgSize (⊤ : SimpleGraph (Fin 3)) 1 = 2 :=
  ⟨isGoodGraph_top, by decide, avgSize_one_top (by decide)⟩

/-- Non-vacuity witness for Section 5 (`\label{prop:1sur3}`): $P_3$ has no isolated vertices,
maximum degree $2$, and satisfies $\sigma_1(P_3)/\sigma_0(P_3) = 2/5 > 1/3$. -/
theorem witness_oneThird_nonPathTwo :
    (∀ v : Fin 3, 0 < (SimpleGraph.pathGraph 3).degree v) ∧
      (∀ v : Fin 3, (SimpleGraph.pathGraph 3).degree v ≤ 2) ∧
      (sigma (SimpleGraph.pathGraph 3) 1 : ℚ) / (sigma (SimpleGraph.pathGraph 3) 0 : ℚ) >
        1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · rw [sigma_ratio_pathGraph_three]; norm_num

end JointNonVacuityWitnesses

end Papers.arxiv_2510_23670
