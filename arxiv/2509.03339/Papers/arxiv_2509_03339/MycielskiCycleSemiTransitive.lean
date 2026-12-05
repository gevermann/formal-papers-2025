module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khyodeno Mozhui, Tithi Dwary, K. V.
   Krishna, "Line Graphs of Non-Word-Representable Graphs are Not Always
   Non-Word-Representable", arXiv:2509.03339, https://arxiv.org/abs/2509.03339. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03339.MycielskiCycleDefs
public import Papers.arxiv_2509_03339.SmallGraphs

import PaperLib.Combinatorics.SimpleGraph.Mycielski.Coloring
import PaperLib.Combinatorics.WordRepresentable.Characterization
import Mathlib.Tactic.FinCases

/-!
# Semi-Transitivity of $L(\mu(C_{2n+1}))$ and Word-Representable Line Graphs

This module completes Section 3 and the main results of Mozhui, Dwary, and Krishna
(`arXiv:2509.03339v1`), proving under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that for every $n \ge 2$, the three-part orientation $D$ of $L(\mu(C_{2n+1}))$ is
semi-transitive and hence $L(\mu(C_{2n+1}))$ is word-representable while $\mu(C_{2n+1})$ itself is
non-word-representable.

## Main declarations

* `graphAIsoMycielskiCycleThree`: explicit graph isomorphism $A \simeq_g \mu(C_3)$ (`Fig. \ref{A}`,
  `Fig. \ref{muc_3}`).
* `graphW5Prime_isContained_mycielski_cycleGraph_three`,
  `not_isWordRepresentable_lineGraph_mycielski_cycleGraph_three`:
  subgraph containment $W_5' \subseteq \mu(C_3)$ (`Fig. \ref{muc_3}`) and
  non-word-representability of $L(\mu(C_3))$.
* `isIndContained_mycielski`, `mycielski_isContained_of_isContained`,
  `not_isWordRepresentable_lineGraph_mycielski_of_isContained_cycleGraph_three`:
  `Remark \ref{con_2}`, proving that $G \le_i \mu(G)$ and that $C_3 \subseteq G$ forces
  $L(\mu(G))$ to be non-word-representable.
* `rem_step1_i`, `rem_step1_ii`, `rem_step1_iii`, `counterexample_rem_step1_iv`,
  `counterexample_rem_step1_iv_from_non_apex`, `rem_step1_iv_repaired`:
  `Remark \ref{rem:step1}` directed non-reachability in $L(B_{2n+1})$, together with the apex-row
  counterexamples and exact non-apex repair for part (iv).
* `rem_path_edgeCStep`, `rem_path_levelL_to_edgeCStep`, `rem_path_levelL_to_edgeCWrap`:
  `Remark \ref{path}` directed reachability into $L(C_{2n+1})$.
* `rem_step3_no_path_cycle_to_bipartite`, `levelL_zero_closed`, `rem_step3_i`, `rem_step3_ii`,
  `rem_step3_iii`, `rem_step3_iv_repaired`:
  `Remark \ref{rem:step3}` extending Step I non-reachability to the full orientation $D$.
* `mycielskiOddCycleLineOrientation_isAcyclic`: `Lemma \ref{acyclic}`, directed acyclicity of $D$.
* `lemma_semi_claim`, `mycielskiOddCycleLineOrientation_isShortcutFree`:
  `Lemma \ref{semi}` and its internal `Claim`, shortcut-freeness of $D$ for $n \ge 2$ via
  exhaustive analysis of Cases 1–4 (`Figs. \ref{ind_sub_1}–\ref{ind_sub_21}`).
* `mycielskiOddCycleLineOrientation_isSemiTransitiveOrientationOf`,
  `isWordRepresentable_lineGraph_mycielski_odd_cycle`,
  `not_isWordRepresentable_and_lineGraph_isWordRepresentable_mycielski_odd_cycle`,
  `exists_not_isWordRepresentable_and_lineGraph_isWordRepresentable`:
  `Theorem \ref{mu_cn}` and the unconditional negative resolution of Problem 1.

## Source correspondence

* Section 3, p. 6 (`Fig. \ref{muc_3}`, `L(\mu(C_3))`, `Remark \ref{con_2}`, lines 372–376 and
  441–471): `graphAIsoMycielskiCycleThree`,
  `graphW5Prime_isContained_mycielski_cycleGraph_three`,
  `not_isWordRepresentable_lineGraph_mycielski_cycleGraph_three`,
  `isIndContained_mycielski`,
  `not_isWordRepresentable_lineGraph_mycielski_of_isContained_cycleGraph_three`.
* Section 3, p. 9 (`Remark \ref{rem:step1}`, `Remark \ref{path}`, `Remark \ref{rem:step3}`,
  lines 803–820): `rem_step1_i`, `rem_step1_ii`, `rem_step1_iii`, `rem_step1_iv_repaired`,
  `rem_path_edgeCStep`, `rem_path_levelL_to_edgeCStep`, `rem_path_levelL_to_edgeCWrap`,
  `rem_step3_no_path_cycle_to_bipartite`, `rem_step3_i`, `rem_step3_ii`, `rem_step3_iii`,
  `rem_step3_iv_repaired`.
* Section 3, pp. 10–13 (`Lemma \ref{acyclic}`, `Lemma \ref{semi}`, `Claim`, `Theorem \ref{mu_cn}`,
  lines 967–1128) & Section 4, p. 13 (lines 1130–1141):
  `mycielskiOddCycleLineOrientation_isAcyclic`, `lemma_semi_claim`,
  `mycielskiOddCycleLineOrientation_isShortcutFree`,
  `mycielskiOddCycleLineOrientation_isSemiTransitiveOrientationOf`,
  `isWordRepresentable_lineGraph_mycielski_odd_cycle`,
  `cliqueFree_three_mycielski_odd_cycle`,
  `not_isWordRepresentable_and_lineGraph_isWordRepresentable_mycielski_odd_cycle`,
  `exists_not_isWordRepresentable_and_lineGraph_isWordRepresentable`.

## Formalization Notes

* `Remark \ref{rem:step1}`(iv) (`Line_Graphs_arxiv.tex`, line 809) omits the exclusion of the apex
  row $L_0$: along $L_0$, $\overrightarrow{a_{0j'} a_{0(j+1)'}}$ goes from $L_j'$ to $L_{j+1}'$
  (`counterexample_rem_step1_iv`), and $a_{21'} \to a_{01'} \to a_{02'}$ goes from
  $L_1' \setminus L_0$ to $L_2' \cap L_0$ (`counterexample_rem_step1_iv_from_non_apex`). Restricting
  the target to $L_{j+1}' \setminus L_0$ (`rem_step1_iv_repaired`, `rem_step3_iv_repaired`) holds
  for all $n \ge 2$ and suffices for every application in `Lemma \ref{semi}` (since no edge in
  $L_0$ is incident to a cycle edge). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_03339

open SimpleGraph Relation
open PaperLib.SimpleGraph

/-! ### 1. `μ(C_3)`, Isomorphism with `graphA`, `W_5' ⊆ μ(C_3)`, and `Remark \ref{con_2}` -/

private def graphAToMycielskiCycleThree : Fin 7 → MycielskiVert (Fin 3)
  | ⟨0, _⟩ => .apex
  | ⟨1, _⟩ => .shadow 1
  | ⟨2, _⟩ => .orig 2
  | ⟨3, _⟩ => .orig 1
  | ⟨4, _⟩ => .shadow 2
  | ⟨5, _⟩ => .shadow 0
  | ⟨6, _⟩ => .orig 0

private def mycielskiCycleThreeToGraphA : MycielskiVert (Fin 3) → Fin 7
  | .orig ⟨0, _⟩ => 6
  | .orig ⟨1, _⟩ => 3
  | .orig ⟨2, _⟩ => 2
  | .shadow ⟨0, _⟩ => 5
  | .shadow ⟨1, _⟩ => 1
  | .shadow ⟨2, _⟩ => 4
  | .apex => 0

/-- Explicit graph isomorphism $A \simeq_g \mu(C_3)$ identifying the 7-vertex, 12-edge graph
`graphA` with `(cycleGraph 3).mycielski`. -/
def graphAIsoMycielskiCycleThree : graphA ≃g (cycleGraph 3).mycielski where
  toFun := graphAToMycielskiCycleThree
  invFun := mycielskiCycleThreeToGraphA
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by
    rcases y with v | v | _
    · fin_cases v <;> rfl
    · fin_cases v <;> rfl
    · rfl
  map_rel_iff' {x y} := by fin_cases x <;> fin_cases y <;> decide

/-- `graphW5Prime` ($W_5'$) is contained as a subgraph in `(cycleGraph 3).mycielski`, mapping the
5-cycle `0 - 1 - 2 - 3 - 4 - 0` to `.shadow 1 - .orig 2 - .orig 1 - .shadow 2 - .apex - .shadow 1`
and the degree-4 hub `5` to `.orig 0`. -/
theorem graphW5Prime_isContained_mycielski_cycleGraph_three :
    graphW5Prime ⊑ (cycleGraph 3).mycielski := by
  let f : Fin 6 → MycielskiVert (Fin 3)
    | ⟨0, _⟩ => .shadow 1
    | ⟨1, _⟩ => .orig 2
    | ⟨2, _⟩ => .orig 1
    | ⟨3, _⟩ => .shadow 2
    | ⟨4, _⟩ => .apex
    | ⟨5, _⟩ => .orig 0
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hadj; fin_cases i <;> fin_cases j <;> revert hadj <;> decide

/-- The line graph $L(\mu(C_3))$ of the Mycielski graph of $C_3$ is non-word-representable,
since $W_5' \subseteq \mu(C_3)$ implies $L(W_5') \le_i L(\mu(C_3))$. -/
theorem not_isWordRepresentable_lineGraph_mycielski_cycleGraph_three :
    ¬ (cycleGraph 3).mycielski.lineGraph.IsWordRepresentable :=
  fun hwr ↦ not_isWordRepresentable_lineGraph_graphW5Prime
    (hwr.of_isIndContained
      graphW5Prime_isContained_mycielski_cycleGraph_three.isIndContained_lineGraph)

/-- Every graph $G$ is an induced subgraph of its Mycielskian $\mu(G)$. -/
theorem isIndContained_mycielski {V : Type*} (G : SimpleGraph V) :
    G ⊴ G.mycielski :=
  ⟨mycielskiOrigEmbedding G⟩

/-- Subgraph containment lifts functorially to Mycielski graphs: if $H \subseteq G$, then
$\mu(H) \subseteq \mu(G)$. -/
theorem mycielski_isContained_of_isContained {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (h : H ⊑ G) :
    H.mycielski ⊑ G.mycielski := by
  rcases h with ⟨f⟩
  let g : MycielskiVert W → MycielskiVert V
    | .orig w => .orig (f w)
    | .shadow w => .shadow (f w)
    | .apex => .apex
  have hinj : Function.Injective g := by
    rintro (w₁ | w₁ | _) (w₂ | w₂ | _) hge <;> simp only [g, MycielskiVert.orig.injEq,
      MycielskiVert.shadow.injEq, reduceCtorEq] at hge ⊢
    · exact f.injective hge
    · exact f.injective hge
  refine ⟨⟨⟨g, ?_⟩, hinj⟩⟩
  rintro (w₁ | w₁ | _) (w₂ | w₂ | _) hadj <;> simp only [g] at hadj ⊢
  · exact mycielski_adj_orig_orig.mpr (f.toHom.map_adj (mycielski_adj_orig_orig.mp hadj))
  · exact mycielski_adj_orig_shadow.mpr (f.toHom.map_adj (mycielski_adj_orig_shadow.mp hadj))
  · exact (not_mycielski_adj_orig_apex hadj).elim
  · exact mycielski_adj_shadow_orig.mpr (f.toHom.map_adj (mycielski_adj_shadow_orig.mp hadj))
  · exact (not_mycielski_adj_shadow_shadow hadj).elim
  · exact mycielski_adj_shadow_apex
  · exact (not_mycielski_adj_apex_orig hadj).elim
  · exact mycielski_adj_apex_shadow
  · exact (not_mycielski_adj_apex_apex hadj).elim

/-- If a graph $G$ contains $C_3$ as a subgraph, then the line graph $L(\mu(G))$ of its
Mycielskian is non-word-representable. -/
theorem not_isWordRepresentable_lineGraph_mycielski_of_isContained_cycleGraph_three
    {V : Type*} {G : SimpleGraph V} (h : cycleGraph 3 ⊑ G) :
    ¬ G.mycielski.lineGraph.IsWordRepresentable := by
  intro hwr
  have hsub : graphW5Prime ⊑ G.mycielski :=
    graphW5Prime_isContained_mycielski_cycleGraph_three.trans
      (mycielski_isContained_of_isContained h)
  exact not_isWordRepresentable_lineGraph_graphW5Prime
    (hwr.of_isIndContained hsub.isIndContained_lineGraph)

/-! ### 2. Odd-Cycle Arithmetic Helpers and Grid Coordinate Monotonicity -/

private lemma fin_val_one_odd {n : ℕ} (hn1 : 1 ≤ n) : (1 : Fin (2 * n + 1)).val = 1 := by
  rcases n with _ | n
  · omega
  · exact Fin.val_one (2 * n + 1)

private lemma fin_val_one_even {n : ℕ} : (1 : Fin (2 * n + 2)).val = 1 :=
  Fin.val_one (2 * n)

private lemma cycleGraph_odd_adj_val_iff {n : ℕ} (hn : 2 ≤ n) (x y : Fin (2 * n + 1)) :
    (cycleGraph (2 * n + 1)).Adj x y ↔
      x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
        (x.val = 0 ∧ y.val = 2 * n) ∨ (x.val = 2 * n ∧ y.val = 0) := by
  rw [cycleGraph_adj']
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  simp only [Fin.val_sub]
  have hmod1 : (2 * n + 1 - y + x) % (2 * n + 1) =
      if y ≤ x then x - y else 2 * n + 1 - y + x := by
    split_ifs with hyx
    · have heq : 2 * n + 1 - y + x = (2 * n + 1) + (x - y) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (2 * n + 1 - x + y) % (2 * n + 1) =
      if x ≤ y then y - x else 2 * n + 1 - x + y := by
    split_ifs with hxy
    · have heq : 2 * n + 1 - x + y = (2 * n + 1) + (y - x) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hmod1, hmod2]
  split_ifs <;> omega

private lemma not_cycleGraph_odd_common_neighbor_succ {n : ℕ} (hn : 2 ≤ n)
    {a : ℕ} (ha : a + 1 < 2 * n + 1) (w : Fin (2 * n + 1))
    (h1 : (cycleGraph (2 * n + 1)).Adj ⟨a, by omega⟩ w)
    (h2 : (cycleGraph (2 * n + 1)).Adj ⟨a + 1, ha⟩ w) : False := by
  rw [cycleGraph_odd_adj_val_iff hn] at h1 h2
  have hw := w.2
  simp only at h1 h2
  omega

/-- For $n \ge 2$, the odd cycle $C_{2n+1}$ is triangle-free. -/
theorem cliqueFree_three_cycleGraph_odd {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph (2 * n + 1)).CliqueFree 3 := by
  rw [cliqueFree_iff_isEmpty_copy_top_fin]
  refine ⟨fun f ↦ ?_⟩
  have h01 := (cycleGraph_odd_adj_val_iff hn (f 0) (f 1)).mp (f.toHom.map_adj (by decide))
  have h12 := (cycleGraph_odd_adj_val_iff hn (f 1) (f 2)).mp (f.toHom.map_adj (by decide))
  have h02 := (cycleGraph_odd_adj_val_iff hn (f 0) (f 2)).mp (f.toHom.map_adj (by decide))
  have hv0 := (f 0).2; have hv1 := (f 1).2; have hv2 := (f 2).2
  omega

/-- For $n \ge 2$, the Mycielski graph $\mu(C_{2n+1})$ is triangle-free. -/
theorem cliqueFree_three_mycielski_odd_cycle {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph (2 * n + 1)).mycielski.CliqueFree 3 :=
  mycielski_cliqueFree_three_iff.mpr (cliqueFree_three_cycleGraph_odd hn)

private lemma mem_levelL_iff_grid_fst (n : ℕ) (x : {e // IsBipartiteEdge n e})
    (r : Fin (2 * n + 2)) :
    x.1 ∈ levelL n r ↔ (bipartiteEdgeToGrid n x).1 = r := by
  rcases x with ⟨e, he⟩
  rcases exists_edgeA_of_isBipartiteEdge n he with ⟨r₀, j₀, h₀, rfl⟩
  simp only [mem_levelL_iff, edgeA_eq_edgeA_iff, bipartiteEdgeToGrid_edgeA]
  exact ⟨fun ⟨_, _, hr, _⟩ ↦ hr, fun hr ↦ ⟨j₀, hr ▸ h₀, hr, rfl⟩⟩

private lemma mem_levelLPrime_iff_grid_snd (n : ℕ) (x : {e // IsBipartiteEdge n e})
    (j : Fin (2 * n + 1)) :
    x.1 ∈ levelLPrime n j ↔ (bipartiteEdgeToGrid n x).2 = j := by
  rcases x with ⟨e, he⟩
  rcases exists_edgeA_of_isBipartiteEdge n he with ⟨r₀, j₀, h₀, rfl⟩
  simp only [mem_levelLPrime_iff, edgeA_eq_edgeA_iff, bipartiteEdgeToGrid_edgeA]
  exact ⟨fun ⟨_, _, _, hj⟩ ↦ hj, fun hj ↦ ⟨r₀, hj ▸ h₀, rfl, hj⟩⟩

private lemma bipartitePairAdj_of_grid (n : ℕ) (x : {e // IsBipartiteEdge n e}) :
    BipartitePairAdj n (bipartiteEdgeToGrid n x).1 (bipartiteEdgeToGrid n x).2 := by
  rcases x with ⟨e, he⟩
  rcases exists_edgeA_of_isBipartiteEdge n he with ⟨r, j, h, rfl⟩
  simpa only [bipartiteEdgeToGrid_edgeA] using h

private lemma grid_step_of_induce_bipartite_adj {n : ℕ}
    {x y : {e // IsBipartiteEdge n e}}
    (hadj : ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj x y) :
    ((bipartiteEdgeToGrid n x).1 = (bipartiteEdgeToGrid n y).1 ∧
        (bipartiteEdgeToGrid n x).2 < (bipartiteEdgeToGrid n y).2) ∨
      ((bipartiteEdgeToGrid n x).2 = (bipartiteEdgeToGrid n y).2 ∧
        (bipartiteEdgeToGrid n y).1 < (bipartiteEdgeToGrid n x).1) := by
  rcases x with ⟨e₁, he₁⟩
  rcases y with ⟨e₂, he₂⟩
  rcases exists_edgeA_of_isBipartiteEdge n he₁ with ⟨r₁, j₁, h₁, rfl⟩
  rcases exists_edgeA_of_isBipartiteEdge n he₂ with ⟨r₂, j₂, h₂, rfl⟩
  rw [Digraph.induce_adj, mycielskiOddCycleLineOrientation_adj_edgeA_edgeA] at hadj
  simpa only [bipartiteEdgeToGrid_edgeA] using hadj

private lemma grid_mono_of_induce_bipartite_reflTransGen {n : ℕ} {x y : {e // IsBipartiteEdge n e}}
    (hpath :
      ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
        x y) :
    (bipartiteEdgeToGrid n y).1 ≤ (bipartiteEdgeToGrid n x).1 ∧
      (bipartiteEdgeToGrid n x).2 ≤ (bipartiteEdgeToGrid n y).2 := by
  induction hpath with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @tail z w _ hzw ih =>
    rcases grid_step_of_induce_bipartite_adj hzw with ⟨hr, hj⟩ | ⟨hj, hr⟩
    · exact ⟨hr ▸ ih.1, ih.2.trans hj.le⟩
    · exact ⟨hr.le.trans ih.1, hj ▸ ih.2⟩

/-! ### 3. `Remark \ref{rem:step1}` (`Line_Graphs_arxiv.tex:803–811`) -/

/-- In the orientation $D$ restricted to $L(B_{2n+1})$, there is no directed walk from any
vertex of $L_{r_1}$ to any vertex of $L_{r_2}$ when $r_1 < r_2$. -/
theorem rem_step1_i (n : ℕ) {r₁ r₂ : Fin (2 * n + 2)} (hr : r₁ < r₂)
    {x y : {e // IsBipartiteEdge n e}} (hx : x.1 ∈ levelL n r₁) (hy : y.1 ∈ levelL n r₂) :
    ¬ ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
        x y := by
  intro hpath
  have hmono := (grid_mono_of_induce_bipartite_reflTransGen hpath).1
  rw [(mem_levelL_iff_grid_fst n x r₁).mp hx, (mem_levelL_iff_grid_fst n y r₂).mp hy] at hmono
  exact not_lt_of_ge hmono hr

/-- For $n \ge 2$ and $2 \le r \le 2n+1$, there is no directed walk in $L(B_{2n+1})$ from any
vertex of $L_r$ to any vertex of $L_{r-1}$. -/
theorem rem_step1_ii {n : ℕ} (hn : 2 ≤ n) {r : Fin (2 * n + 2)} (hr : 2 ≤ r.val)
    {x y : {e // IsBipartiteEdge n e}} (hx : x.1 ∈ levelL n r)
    (hy : y.1 ∈ levelL n ⟨r.val - 1, by omega⟩) :
    ¬ ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
        x y := by
  intro hpath
  have haux : ∀ {u v : {e // IsBipartiteEdge n e}},
      ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
        u v → (bipartiteEdgeToGrid n u).1 = r →
      (bipartiteEdgeToGrid n v).1 = ⟨r.val - 1, by omega⟩ → False := by
    intro u v huv
    induction huv using ReflTransGen.head_induction_on with
    | refl => intro hu hv; have h := congrArg Fin.val (hu.symm.trans hv); dsimp at h; omega
    | @head a b hab hbv ih =>
      intro ha hv
      have hmono := (grid_mono_of_induce_bipartite_reflTransGen hbv).1
      rcases grid_step_of_induce_bipartite_adj hab with ⟨hab_r, _⟩ | ⟨hab_j, hab_r⟩
      · exact ih (hab_r.symm.trans ha) hv
      · have hb_eq : (bipartiteEdgeToGrid n b).1 = ⟨r.val - 1, by omega⟩ := by
          have ha_v := congrArg Fin.val ha; have hv_v := congrArg Fin.val hv; dsimp at hv_v
          have h1 : (bipartiteEdgeToGrid n b).1.val < (bipartiteEdgeToGrid n a).1.val := hab_r
          have h2 : (bipartiteEdgeToGrid n v).1.val ≤ (bipartiteEdgeToGrid n b).1.val := hmono
          exact Fin.ext (by simp only; omega)
        let j := (bipartiteEdgeToGrid n a).2
        have hadj_a : BipartitePairAdj n r j := ha ▸ bipartitePairAdj_of_grid n a
        have hadj_b : BipartitePairAdj n ⟨r.val - 1, by omega⟩ j := by
          have hb := bipartitePairAdj_of_grid n b; rwa [hb_eq, ← hab_j] at hb
        have hr1 : r = (⟨r.val - 1, by omega⟩ : Fin (2 * n + 1)).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have hr2 : (⟨r.val - 1, by omega⟩ : Fin (2 * n + 2)) =
            (⟨r.val - 2, by omega⟩ : Fin (2 * n + 1)).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hr1, bipartitePairAdj_succ] at hadj_a
        rw [hr2, bipartitePairAdj_succ] at hadj_b
        have ha_eq : (⟨r.val - 2 + 1, by omega⟩ : Fin (2 * n + 1)) = ⟨r.val - 1, by omega⟩ :=
          Fin.ext (by simp only; omega)
        rw [← ha_eq] at hadj_a
        exact not_cycleGraph_odd_common_neighbor_succ hn (a := r.val - 2) (by omega) j
          hadj_b hadj_a
  exact haux hpath ((mem_levelL_iff_grid_fst n x r).mp hx)
    ((mem_levelL_iff_grid_fst n y ⟨r.val - 1, by omega⟩).mp hy)

/-- In the orientation $D$ restricted to $L(B_{2n+1})$, there is no directed walk from any
vertex of $L_{j_1}'$ to any vertex of $L_{j_2}'$ when $j_2 < j_1$. -/
theorem rem_step1_iii (n : ℕ) {j₁ j₂ : Fin (2 * n + 1)} (hj : j₂ < j₁)
    {x y : {e // IsBipartiteEdge n e}}
    (hx : x.1 ∈ levelLPrime n j₁) (hy : y.1 ∈ levelLPrime n j₂) :
    ¬ ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
        x y := by
  intro hpath
  have hmono := (grid_mono_of_induce_bipartite_reflTransGen hpath).2
  rw [(mem_levelLPrime_iff_grid_snd n x j₁).mp hx,
    (mem_levelLPrime_iff_grid_snd n y j₂).mp hy] at hmono
  exact not_lt_of_ge hmono hj

/-- For every $n$ and $j$ with $j + 1 < 2n + 1$, the apex-row edge $a_{0j'} \in L_j'$ has a
direct horizontal arc in $L(B_{2n+1})$ to $a_{0(j+1)'} \in L_{j+1}'$. -/
theorem counterexample_rem_step1_iv {n j : ℕ} (hj : j + 1 < 2 * n + 1) :
    let e₁ := edgeA n 0 ⟨j, by omega⟩ (bipartitePairAdj_zero_of_all n ⟨j, by omega⟩)
    let e₂ := edgeA n 0 ⟨j + 1, hj⟩ (bipartitePairAdj_zero_of_all n ⟨j + 1, hj⟩)
    e₁ ∈ levelLPrime n ⟨j, by omega⟩ ∧
      e₂ ∈ levelLPrime n ⟨j + 1, hj⟩ ∧
      ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
        ⟨e₁, isBipartiteEdge_edgeA n _ _ _⟩ ⟨e₂, isBipartiteEdge_edgeA n _ _ _⟩ := by
  refine ⟨⟨0, bipartitePairAdj_zero_of_all n _, rfl⟩,
    ⟨0, bipartitePairAdj_zero_of_all n _, rfl⟩, ?_⟩
  rw [Digraph.induce_adj, mycielskiOddCycleLineOrientation_adj_edgeA_edgeA]
  exact Or.inl ⟨rfl, Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)⟩

/-- For every $n \ge 2$, $a_{21'} \in L_1' \setminus L_0$ reaches $a_{02'} \in L_2'$ in two
directed steps $a_{21'} \to a_{01'} \to a_{02'}$ inside $L(B_{2n+1})$. -/
theorem counterexample_rem_step1_iv_from_non_apex {n : ℕ} (hn : 2 ≤ n) :
    ∃ (x y : {e // IsBipartiteEdge n e}),
      x.1 ∈ levelLPrime n ⟨0, by omega⟩ ∧ x.1 ∉ levelL n 0 ∧
        y.1 ∈ levelLPrime n ⟨1, by omega⟩ ∧
        TransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
          x y := by
  have hadj20 : BipartitePairAdj n (⟨2, by omega⟩ : Fin (2 * n + 2)) ⟨0, by omega⟩ := by
    have h2 : (⟨2, by omega⟩ : Fin (2 * n + 2)) = (⟨1, by omega⟩ : Fin (2 * n + 1)).succ := rfl
    rw [h2, bipartitePairAdj_succ, cycleGraph_odd_adj_val_iff hn]
    exact Or.inr (Or.inl rfl)
  let x : {e // IsBipartiteEdge n e} :=
    ⟨edgeA n ⟨2, by omega⟩ ⟨0, by omega⟩ hadj20, isBipartiteEdge_edgeA n _ _ _⟩
  let z : {e // IsBipartiteEdge n e} :=
    ⟨edgeA n 0 ⟨0, by omega⟩ (bipartitePairAdj_zero_of_all n _), isBipartiteEdge_edgeA n _ _ _⟩
  let y : {e // IsBipartiteEdge n e} :=
    ⟨edgeA n 0 ⟨1, by omega⟩ (bipartitePairAdj_zero_of_all n _), isBipartiteEdge_edgeA n _ _ _⟩
  refine ⟨x, y, ⟨⟨2, by omega⟩, hadj20, rfl⟩, ?_,
    ⟨0, bipartitePairAdj_zero_of_all n _, rfl⟩, ?_⟩
  · rw [mem_levelL_iff_grid_fst]
    simp only [x, bipartiteEdgeToGrid_edgeA, Fin.ext_iff, Fin.val_zero]; omega
  · refine (TransGen.single (b := z) ?_).tail ?_
    · dsimp only [x, z]
      rw [Digraph.induce_adj, mycielskiOddCycleLineOrientation_adj_edgeA_edgeA]
      exact Or.inr ⟨rfl, by rw [Fin.lt_def, Fin.val_zero]; dsimp; omega⟩
    · dsimp only [z, y]
      rw [Digraph.induce_adj, mycielskiOddCycleLineOrientation_adj_edgeA_edgeA]
      exact Or.inl ⟨rfl, Fin.mk_lt_mk.mpr (by omega)⟩

/-- For $n \ge 2$ and $j + 1 < 2n + 1$, there is no directed walk in $L(B_{2n+1})$ from any
vertex of $L_j'$ to any vertex of $L_{j+1}' \setminus L_0$. -/
theorem rem_step1_iv_repaired {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j + 1 < 2 * n + 1)
    {x y : {e // IsBipartiteEdge n e}}
    (hx : x.1 ∈ levelLPrime n ⟨j, by omega⟩)
    (hy : y.1 ∈ levelLPrime n ⟨j + 1, hj⟩) (hy0 : y.1 ∉ levelL n 0) :
    ¬ ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
        x y := by
  intro hpath
  have hy_pos : 1 ≤ (bipartiteEdgeToGrid n y).1.val := by
    rw [mem_levelL_iff_grid_fst, Fin.ext_iff, Fin.val_zero] at hy0; omega
  have haux : ∀ {u v : {e // IsBipartiteEdge n e}},
      ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
        u v → (bipartiteEdgeToGrid n u).2 = ⟨j, by omega⟩ →
      (bipartiteEdgeToGrid n v).2 = ⟨j + 1, hj⟩ →
      1 ≤ (bipartiteEdgeToGrid n v).1.val → False := by
    intro u v huv
    induction huv using ReflTransGen.head_induction_on with
    | refl => intro hu hv _; have h := congrArg Fin.val (hu.symm.trans hv); dsimp at h; omega
    | @head a b hab hbv ih =>
      intro ha hv hv1
      have hmono := grid_mono_of_induce_bipartite_reflTransGen hbv
      have hb1 : 1 ≤ (bipartiteEdgeToGrid n b).1.val := le_trans hv1 hmono.1
      rcases grid_step_of_induce_bipartite_adj hab with ⟨hab_r, hab_j⟩ | ⟨hab_j, _⟩
      · have hb_eq : (bipartiteEdgeToGrid n b).2 = ⟨j + 1, hj⟩ := by
          have ha_v := congrArg Fin.val ha; have hv_v := congrArg Fin.val hv; dsimp at ha_v hv_v
          have h1 : (bipartiteEdgeToGrid n a).2.val < (bipartiteEdgeToGrid n b).2.val := hab_j
          have h2 : (bipartiteEdgeToGrid n b).2.val ≤ (bipartiteEdgeToGrid n v).2.val := hmono.2
          exact Fin.ext (by simp only; omega)
        let r := (bipartiteEdgeToGrid n b).1
        have hadj_a : BipartitePairAdj n r ⟨j, by omega⟩ := by
          have hadj := bipartitePairAdj_of_grid n a; rwa [hab_r, ha] at hadj
        have hadj_b : BipartitePairAdj n r ⟨j + 1, hj⟩ := by
          have hadj := bipartitePairAdj_of_grid n b; rwa [hb_eq] at hadj
        have hr_succ : r = (⟨r.val - 1, by omega⟩ : Fin (2 * n + 1)).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hr_succ, bipartitePairAdj_succ] at hadj_a hadj_b
        exact not_cycleGraph_odd_common_neighbor_succ hn hj ⟨r.val - 1, by omega⟩
          hadj_a.symm hadj_b.symm
      · exact ih (hab_j.symm.trans ha) hv hv1
  exact haux hpath ((mem_levelLPrime_iff_grid_snd n x ⟨j, by omega⟩).mp hx)
    ((mem_levelLPrime_iff_grid_snd n y ⟨j + 1, hj⟩).mp hy) hy_pos

/-! ### 4. `Remark \ref{path}` and `Remark \ref{rem:step3}` (`Line_Graphs_arxiv.tex:815–820`) -/

private lemma reflTransGen_edgeCStep_of_le (n : ℕ) {k₁ k₂ : Fin (2 * n)} (hk : k₂ ≤ k₁) :
    ReflTransGen (mycielskiOddCycleLineOrientation n).Adj (edgeCStep n k₁) (edgeCStep n k₂) := by
  rcases k₁ with ⟨v₁, hv₁⟩
  rcases k₂ with ⟨v₂, hv₂⟩
  have hle : v₂ ≤ v₁ := hk
  clear hk
  induction v₁, hle using Nat.le_induction with
  | base => exact .refl
  | succ m _ ih =>
    have hstep : (mycielskiOddCycleLineOrientation n).Adj
        (edgeCStep n ⟨m + 1, hv₁⟩) (edgeCStep n ⟨m, by omega⟩) := by
      rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep]
    exact ReflTransGen.head hstep (ih (by omega))

/-- For any $k_2 < k_1$ in `Fin (2 * n)` (corresponding to $1 \le j < i \le 2n$), there is a
positive-length directed path in $D$ from `edgeCStep n k₁` ($c_{i(i+1)}$) to `edgeCStep n k₂`
($c_{j(j+1)}$). -/
theorem rem_path_edgeCStep (n : ℕ) {k₁ k₂ : Fin (2 * n)} (hk : k₂ < k₁) :
    TransGen (mycielskiOddCycleLineOrientation n).Adj (edgeCStep n k₁) (edgeCStep n k₂) := by
  let k_prev : Fin (2 * n) := ⟨k₁.val - 1, by omega⟩
  have hlt : k₂.val < k₁.val := hk
  have hstep : (mycielskiOddCycleLineOrientation n).Adj (edgeCStep n k₁) (edgeCStep n k_prev) := by
    rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep]; dsimp only [k_prev]; omega
  exact TransGen.head' hstep
    (reflTransGen_edgeCStep_of_le n (show k₂ ≤ k_prev by change k₂.val ≤ k₁.val - 1; omega))

/-- For any `k : Fin (2 * n)` ($c_{i(i+1)}$ with $i = k + 1$) and any row `r : Fin (2 * n + 2)`
with `k.val + 1 ≤ r.val` ($j \ge i$), every $a \in L_r$ has a directed path in $D$ to
`edgeCStep n k`. -/
theorem rem_path_levelL_to_edgeCStep (n : ℕ) {r : Fin (2 * n + 2)} {k : Fin (2 * n)}
    (hrk : k.val + 1 ≤ r.val) {e : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (he : e ∈ levelL n r) :
    TransGen (mycielskiOddCycleLineOrientation n).Adj e (edgeCStep n k) := by
  rcases (mem_levelL_iff n r e).mp he with ⟨j, hadj, rfl⟩
  have hr_bound := r.2; have hk_bound := k.2
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr_bound) with hr_lt | hr_top
  · let k' : Fin (2 * n) := ⟨r.val - 1, by omega⟩
    have hstep : (mycielskiOddCycleLineOrientation n).Adj (edgeA n r j hadj) (edgeCStep n k') := by
      rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]
      exact Or.inl (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, k']; omega))
    exact TransGen.head' hstep
      (reflTransGen_edgeCStep_of_le n (show k ≤ k' by change k.val ≤ r.val - 1; omega))
  · let k' : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
    have hstep : (mycielskiOddCycleLineOrientation n).Adj (edgeA n r j hadj) (edgeCStep n k') := by
      rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]
      exact Or.inr (Fin.ext (by simp only [Fin.val_succ, k']; omega))
    exact TransGen.head' hstep
      (reflTransGen_edgeCStep_of_le n (show k ≤ k' by change k.val ≤ 2 * n - 1; omega))

/-- For $n \ge 1$ and $r \in \{1, 2n, 2n+1\}$, every $a \in L_r$ has a directed path in $D$ to
`edgeCWrap n hn` ($c_{1(2n+1)}$). -/
theorem rem_path_levelL_to_edgeCWrap {n : ℕ} (hn : 1 ≤ n) {r : Fin (2 * n + 2)}
    (hr : r.val = 1 ∨ r.val = 2 * n ∨ r.val = 2 * n + 1)
    {e : (cycleGraph (2 * n + 1)).mycielski.edgeSet} (he : e ∈ levelL n r) :
    TransGen (mycielskiOddCycleLineOrientation n).Adj e (edgeCWrap n hn) := by
  rcases (mem_levelL_iff n r e).mp he with ⟨j, hadj, rfl⟩
  rcases hr with hr1 | hr2n | hrtop
  · refine .single ?_
    rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap]
    exact Or.inl (Fin.ext (by rw [hr1, fin_val_one_even]))
  · let k' : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
    have h1 : (mycielskiOddCycleLineOrientation n).Adj (edgeA n r j hadj) (edgeCStep n k') := by
      rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]
      exact Or.inl (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, k']; omega))
    have h2 : (mycielskiOddCycleLineOrientation n).Adj (edgeCStep n k') (edgeCWrap n hn) := by
      rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCWrap]; dsimp only [k']; omega
    exact (TransGen.single h1).tail h2
  · refine .single ?_
    rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap]
    exact Or.inr (Fin.ext (by rw [hrtop, Fin.val_last]))

private lemma isCycleEdge_of_adj_of_isCycleEdge {n : ℕ}
    {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (hc : IsCycleEdge n e₁) (hadj : (mycielskiOddCycleLineOrientation n).Adj e₁ e₂) :
    IsCycleEdge n e₂ :=
  (isBipartiteEdge_or_isCycleEdge n e₂).resolve_left fun hb ↦
    not_mycielskiOddCycleLineOrientation_adj_of_isCycleEdge_of_isBipartiteEdge hc hb hadj

private lemma isCycleEdge_of_reflTransGen_of_isCycleEdge {n : ℕ}
    {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (hc : IsCycleEdge n e₁) (hpath : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj e₁ e₂) :
    IsCycleEdge n e₂ := by
  induction hpath with
  | refl => exact hc
  | tail _ hadj ih => exact isCycleEdge_of_adj_of_isCycleEdge ih hadj

/-- There is no directed walk in $D$ from any cycle edge in $L(C_{2n+1})$ to any bipartite edge
in $L(B_{2n+1})$. -/
theorem rem_step3_no_path_cycle_to_bipartite {n : ℕ}
    {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (hc : IsCycleEdge n e₁) (hb : IsBipartiteEdge n e₂) :
    ¬ ReflTransGen (mycielskiOddCycleLineOrientation n).Adj e₁ e₂ :=
  fun hpath ↦
    not_isBipartiteEdge_and_isCycleEdge n e₂
      ⟨hb, isCycleEdge_of_reflTransGen_of_isCycleEdge hc hpath⟩

/-- Every outgoing arc in $D$ from an apex-row edge $e_1 \in L_0$ stays inside $L_0$. -/
theorem levelL_zero_closed {n : ℕ} {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (he₁ : e₁ ∈ levelL n 0) (hadj : (mycielskiOddCycleLineOrientation n).Adj e₁ e₂) :
    e₂ ∈ levelL n 0 := by
  rcases (mem_levelL_iff n 0 e₁).mp he₁ with ⟨j₁, h₁, rfl⟩
  rcases isBipartiteEdge_or_isCycleEdge n e₂ with hb₂ | hc₂
  · rcases exists_edgeA_of_isBipartiteEdge n hb₂ with ⟨r₂, j₂, h₂, rfl⟩
    rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeA] at hadj
    rcases hadj with ⟨hr, _⟩ | ⟨_, hr⟩
    · subst hr; exact ⟨j₂, h₂, rfl⟩
    · exact (Nat.not_lt_zero r₂.val hr).elim
  · rcases exists_edgeC_of_isCycleEdge n hc₂ with ⟨k, rfl⟩ | ⟨hn1, rfl⟩
    · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep] at hadj
      rcases hadj with h | h <;> exact (Fin.succ_ne_zero _ h.symm).elim
    · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap] at hadj
      rcases hadj with h | h
      · have hval := congrArg Fin.val h; rw [Fin.val_zero, fin_val_one_even] at hval; omega
      · have hval := congrArg Fin.val h; rw [Fin.val_zero, Fin.val_last] at hval; omega

private lemma mem_levelL_zero_of_reflTransGen {n : ℕ}
    {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (he₁ : e₁ ∈ levelL n 0) (hpath : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj e₁ e₂) :
    e₂ ∈ levelL n 0 := by
  induction hpath with
  | refl => exact he₁
  | tail _ hadj ih => exact levelL_zero_closed ih hadj

private lemma reflTransGen_induce_bipartite_iff (n : ℕ) (x y : {e // IsBipartiteEdge n e}) :
    ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj x y ↔
      ReflTransGen (mycielskiOddCycleLineOrientation n).Adj x.1 y.1 := by
  constructor
  · intro hpath
    induction hpath with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)
  · rcases x with ⟨e₁, hb₁⟩
    rcases y with ⟨e₂, hb₂⟩
    intro hpath
    have haux : ∀ {u v : (cycleGraph (2 * n + 1)).mycielski.edgeSet},
        ReflTransGen (mycielskiOddCycleLineOrientation n).Adj u v →
        ∀ (hu : IsBipartiteEdge n u) (hv : IsBipartiteEdge n v),
        ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj
          ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v huv
      induction huv with
      | refl => exact fun _ _ ↦ .refl
      | @tail z w _ hzw ih =>
        intro hu hw
        have hz : IsBipartiteEdge n z :=
          (isBipartiteEdge_or_isCycleEdge n z).resolve_right fun hcz ↦
            not_mycielskiOddCycleLineOrientation_adj_of_isCycleEdge_of_isBipartiteEdge hcz hw hzw
        exact (ih hu hz).tail (Digraph.induce_adj.mpr hzw)
    exact haux hpath hb₁ hb₂

private lemma transGen_induce_bipartite_iff (n : ℕ) (x y : {e // IsBipartiteEdge n e}) :
    TransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Adj x y ↔
      TransGen (mycielskiOddCycleLineOrientation n).Adj x.1 y.1 := by
  constructor
  · intro hpath
    induction hpath with
    | single hadj => exact .single (Digraph.induce_adj.mp hadj)
    | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)
  · rcases x with ⟨e₁, hb₁⟩
    rcases y with ⟨e₂, hb₂⟩
    intro hpath
    rcases TransGen.tail'_iff.mp hpath with ⟨z, he₁z, hze₂⟩
    have hz : IsBipartiteEdge n z :=
      (isBipartiteEdge_or_isCycleEdge n z).resolve_right fun hcz ↦
        not_mycielskiOddCycleLineOrientation_adj_of_isCycleEdge_of_isBipartiteEdge hcz hb₂ hze₂
    exact TransGen.tail'
      ((reflTransGen_induce_bipartite_iff n ⟨e₁, hb₁⟩ ⟨z, hz⟩).mpr he₁z)
      (Digraph.induce_adj.mpr hze₂)

private lemma transGen_induce_cycle_iff (n : ℕ) (x y : {e // IsCycleEdge n e}) :
    TransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsCycleEdge n e}).Adj x y ↔
      TransGen (mycielskiOddCycleLineOrientation n).Adj x.1 y.1 := by
  constructor
  · intro hpath
    induction hpath with
    | single hadj => exact .single (Digraph.induce_adj.mp hadj)
    | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)
  · rcases x with ⟨e₁, hc₁⟩
    rcases y with ⟨e₂, hc₂⟩
    intro hpath
    rcases TransGen.tail'_iff.mp hpath with ⟨z, he₁z, hze₂⟩
    have haux : ∀ {u v : (cycleGraph (2 * n + 1)).mycielski.edgeSet},
        ReflTransGen (mycielskiOddCycleLineOrientation n).Adj u v →
        ∀ (hu : IsCycleEdge n u) (hv : IsCycleEdge n v),
        ReflTransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsCycleEdge n e}).Adj
          ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v huv
      induction huv with
      | refl => exact fun _ _ ↦ .refl
      | @tail p q hpq hstep ih =>
        intro hu _
        exact (ih hu (isCycleEdge_of_reflTransGen_of_isCycleEdge hu hpq)).tail
          (Digraph.induce_adj.mpr hstep)
    have hz : IsCycleEdge n z := isCycleEdge_of_reflTransGen_of_isCycleEdge hc₁ he₁z
    exact TransGen.tail' (haux he₁z hc₁ hz) (Digraph.induce_adj.mpr hze₂)

/-- In the full orientation $D$ of $L(\mu(C_{2n+1}))$, there is no directed walk from $L_{r_1}$
to $L_{r_2}$ when $r_1 < r_2$. -/
theorem rem_step3_i (n : ℕ) {r₁ r₂ : Fin (2 * n + 2)} (hr : r₁ < r₂)
    {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (he₁ : e₁ ∈ levelL n r₁) (he₂ : e₂ ∈ levelL n r₂) :
    ¬ ReflTransGen (mycielskiOddCycleLineOrientation n).Adj e₁ e₂ :=
  fun hpath ↦ rem_step1_i n hr (x := ⟨e₁, isBipartiteEdge_of_mem_levelL he₁⟩)
    (y := ⟨e₂, isBipartiteEdge_of_mem_levelL he₂⟩) he₁ he₂
    ((reflTransGen_induce_bipartite_iff n _ _).mpr hpath)

/-- For $n \ge 2$ and $2 \le r \le 2n+1$, there is no directed walk in $D$ from $L_r$ to
$L_{r-1}$. -/
theorem rem_step3_ii {n : ℕ} (hn : 2 ≤ n) {r : Fin (2 * n + 2)} (hr : 2 ≤ r.val)
    {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (he₁ : e₁ ∈ levelL n r) (he₂ : e₂ ∈ levelL n ⟨r.val - 1, by omega⟩) :
    ¬ ReflTransGen (mycielskiOddCycleLineOrientation n).Adj e₁ e₂ :=
  fun hpath ↦ rem_step1_ii hn hr (x := ⟨e₁, isBipartiteEdge_of_mem_levelL he₁⟩)
    (y := ⟨e₂, isBipartiteEdge_of_mem_levelL he₂⟩) he₁ he₂
    ((reflTransGen_induce_bipartite_iff n _ _).mpr hpath)

/-- In the full orientation $D$, there is no directed walk from $L_{j_1}'$ to $L_{j_2}'$ when
$j_2 < j_1$. -/
theorem rem_step3_iii (n : ℕ) {j₁ j₂ : Fin (2 * n + 1)} (hj : j₂ < j₁)
    {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (he₁ : e₁ ∈ levelLPrime n j₁) (he₂ : e₂ ∈ levelLPrime n j₂) :
    ¬ ReflTransGen (mycielskiOddCycleLineOrientation n).Adj e₁ e₂ :=
  fun hpath ↦ rem_step1_iii n hj (x := ⟨e₁, isBipartiteEdge_of_mem_levelLPrime he₁⟩)
    (y := ⟨e₂, isBipartiteEdge_of_mem_levelLPrime he₂⟩) he₁ he₂
    ((reflTransGen_induce_bipartite_iff n _ _).mpr hpath)

/-- For $n \ge 2$ and $j + 1 < 2n + 1$, there is no directed walk in $D$ from $L_j'$ to
$L_{j+1}' \setminus L_0$. -/
theorem rem_step3_iv_repaired {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j + 1 < 2 * n + 1)
    {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (he₁ : e₁ ∈ levelLPrime n ⟨j, by omega⟩)
    (he₂ : e₂ ∈ levelLPrime n ⟨j + 1, hj⟩) (he₂0 : e₂ ∉ levelL n 0) :
    ¬ ReflTransGen (mycielskiOddCycleLineOrientation n).Adj e₁ e₂ :=
  fun hpath ↦ rem_step1_iv_repaired hn hj (x := ⟨e₁, isBipartiteEdge_of_mem_levelLPrime he₁⟩)
    (y := ⟨e₂, isBipartiteEdge_of_mem_levelLPrime he₂⟩) he₁ he₂ he₂0
    ((reflTransGen_induce_bipartite_iff n _ _).mpr hpath)

/-! ### 5. `Lemma \ref{acyclic}` (`Line_Graphs_arxiv.tex:967–978`) -/

/-- The orientation $D$ of $L(\mu(C_{2n+1}))$ is acyclic for all $n \in \mathbb{N}$. -/
theorem mycielskiOddCycleLineOrientation_isAcyclic (n : ℕ) :
    (mycielskiOddCycleLineOrientation n).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro e hcycle
  rcases isBipartiteEdge_or_isCycleEdge n e with hb | hc
  · exact (mycielskiOddCycleLineOrientation_induce_bipartite_isSemiTransitive n).isAcyclic ⟨e, hb⟩
      ((transGen_induce_bipartite_iff n ⟨e, hb⟩ ⟨e, hb⟩).mpr hcycle)
  · exact (mycielskiOddCycleLineOrientation_induce_cycle_isSemiTransitive n).isAcyclic ⟨e, hc⟩
      ((transGen_induce_cycle_iff n ⟨e, hc⟩ ⟨e, hc⟩).mpr hcycle)

/-! ### 6. `Lemma \ref{semi}` (`Line_Graphs_arxiv.tex:982–1122`) -/

private lemma reflTransGen_of_chain {V : Type*} {D : Digraph V} {m : ℕ} {a : Fin m → V}
    (hchain : ∀ (t : ℕ) (ht : t + 1 < m), D.Adj (a ⟨t, by omega⟩) (a ⟨t + 1, ht⟩))
    {s t : Fin m} (hst : s ≤ t) :
    ReflTransGen D.Adj (a s) (a t) := by
  rcases s with ⟨sv, hs⟩
  rcases t with ⟨tv, ht⟩
  have hle : sv ≤ tv := hst
  clear hst
  induction tv, hle using Nat.le_induction with
  | base => exact .refl
  | succ k _ ih => exact (ih (by omega)).tail (hchain k ht)

private lemma transGen_of_chain {V : Type*} {D : Digraph V} {m : ℕ} {a : Fin m → V}
    (hchain : ∀ (t : ℕ) (ht : t + 1 < m), D.Adj (a ⟨t, by omega⟩) (a ⟨t + 1, ht⟩))
    {s t : Fin m} (hst : s < t) :
    TransGen D.Adj (a s) (a t) := by
  have hlt : s.val < t.val := hst
  exact TransGen.head' (hchain s.val (by omega))
    (reflTransGen_of_chain hchain (show (⟨s.val + 1, by omega⟩ : Fin m) ≤ t by
      change s.val + 1 ≤ t.val; omega))

/-- Along any directed path $a_0 \to a_1 \to \cdots \to a_{m-1}$ in $D$ containing both a
bipartite edge and a cycle edge, there exists a split index $1 \le i < m$ such that
$a_t \in L(B_{2n+1})$ for all $t < i$ and $a_t \in L(C_{2n+1})$ for all $t \ge i$. -/
theorem lemma_semi_claim {n m : ℕ} {a : Fin m → (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (hchain : ∀ (t : ℕ) (ht : t + 1 < m),
      (mycielskiOddCycleLineOrientation n).Adj (a ⟨t, by omega⟩) (a ⟨t + 1, ht⟩))
    (hb : ∃ t : Fin m, IsBipartiteEdge n (a t))
    (hc : ∃ t : Fin m, IsCycleEdge n (a t)) :
    ∃ i : Fin m, 1 ≤ i.val ∧
      (∀ t : Fin m, t < i → IsBipartiteEdge n (a t)) ∧
      (∀ t : Fin m, i ≤ t → IsCycleEdge n (a t)) := by
  classical
  rcases hb with ⟨tB, htB⟩
  rcases hc with ⟨tC, htC⟩
  have hm_pos : 0 < m := Nat.zero_le tB.val |>.trans_lt tB.2
  have hb0 : IsBipartiteEdge n (a ⟨0, hm_pos⟩) := by
    refine (isBipartiteEdge_or_isCycleEdge n (a ⟨0, hm_pos⟩)).resolve_right fun hc0 ↦ ?_
    exact rem_step3_no_path_cycle_to_bipartite hc0 htB
      (reflTransGen_of_chain hchain (Fin.mk_le_mk.mpr (Nat.zero_le tB.val)))
  have hex : ∃ idx : ℕ, ∃ h : idx < m, IsCycleEdge n (a ⟨idx, h⟩) := ⟨tC.val, tC.2, htC⟩
  let idx := Nat.find hex
  obtain ⟨hidx, hc_idx⟩ := Nat.find_spec hex
  have hidx_pos : 1 ≤ idx := by
    by_contra h0
    have h0_eq : (⟨idx, hidx⟩ : Fin m) = ⟨0, hm_pos⟩ := Fin.ext (by simp only; omega)
    exact not_isBipartiteEdge_and_isCycleEdge n (a ⟨0, hm_pos⟩) ⟨hb0, h0_eq ▸ hc_idx⟩
  refine ⟨⟨idx, hidx⟩, hidx_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (isBipartiteEdge_or_isCycleEdge n (a t)).resolve_right fun hct ↦
      Nat.find_min hex ht ⟨t.2, hct⟩
  · exact isCycleEdge_of_reflTransGen_of_isCycleEdge hc_idx (reflTransGen_of_chain hchain ht)

private lemma false_of_prefix_mem_pair_and_suffix_eq {α : Type*} {m : ℕ} (hm : 4 ≤ m)
    {a : Fin m → α} (hinj : Function.Injective a) {i : Fin m} {v₀ v₁ c₀ : α}
    (hpref : ∀ q : Fin m, q < i → a q ∈ ({v₀, v₁} : Set α))
    (hsuff : ∀ q : Fin m, i ≤ q → a q = c₀) : False := by
  classical
  have hsub : Finset.univ.image a ⊆ ({v₀, v₁, c₀} : Finset α) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, -, rfl⟩
    rcases lt_or_ge q i with hlt | hge
    · rcases hpref q hlt with rfl | rfl <;> simp
    · rw [hsuff q hge]; simp
  have hc1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le v₀ {v₁, c₀})
  have hc2 := Finset.card_insert_le v₁ ({c₀} : Finset α)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc1
  rw [Finset.card_singleton] at hc2
  omega

private lemma adj_of_forall_mem_four_transitive {V : Type*} {D : Digraph V}
    (hacyc : D.IsAcyclic) {m : ℕ} {a : Fin m → V} (hinj : Function.Injective a)
    (hchain : ∀ (t : ℕ) (ht : t + 1 < m), D.Adj (a ⟨t, by omega⟩) (a ⟨t + 1, ht⟩))
    {v₀ v₁ v₂ v₃ : V}
    (h01 : D.Adj v₀ v₁) (h02 : D.Adj v₀ v₂) (h03 : D.Adj v₀ v₃)
    (h12 : D.Adj v₁ v₂) (h13 : D.Adj v₁ v₃) (h23 : D.Adj v₂ v₃)
    (hmem : ∀ t : Fin m, a t = v₀ ∨ a t = v₁ ∨ a t = v₂ ∨ a t = v₃)
    {s t : Fin m} (hst : s < t) :
    D.Adj (a s) (a t) := by
  have hpath : TransGen D.Adj (a s) (a t) := transGen_of_chain hchain hst
  have hne : a s ≠ a t := fun heq ↦ hst.ne (hinj heq)
  have hnot_back : ¬ D.Adj (a t) (a s) := fun hts ↦ hacyc (a s) (hpath.tail hts)
  rcases hmem s with hs | hs | hs | hs <;>
    rcases hmem t with ht | ht | ht | ht <;>
    rw [hs, ht] at hne hnot_back ⊢ <;>
    first | exact (hne rfl).elim | exact h01 | exact h02 | exact h03 | exact h12 | exact h13
          | exact h23 | exact (hnot_back h01).elim | exact (hnot_back h02).elim
          | exact (hnot_back h03).elim | exact (hnot_back h12).elim
          | exact (hnot_back h13).elim | exact (hnot_back h23).elim

private lemma cycle_outgoing_of_edgeCStep_zero {n : ℕ}
    {e : (cycleGraph (2 * n + 1)).mycielski.edgeSet} (hk : 0 < 2 * n)
    (hpath : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj
      (edgeCStep n ⟨0, hk⟩) e) :
    e = edgeCStep n ⟨0, hk⟩ := by
  rcases reflTransGen_iff_eq_or_transGen.mp hpath with rfl | htg
  · rfl
  · exfalso
    obtain ⟨z, hadj, -⟩ := TransGen.head'_iff.mp htg
    have hc_z : IsCycleEdge n z :=
      isCycleEdge_of_adj_of_isCycleEdge (isCycleEdge_edgeCStep n ⟨0, hk⟩) hadj
    rcases exists_edgeC_of_isCycleEdge n hc_z with ⟨kz, rfl⟩ | ⟨_, rfl⟩
    · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep] at hadj
      simp only at hadj; omega
    · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCWrap] at hadj
      simp only at hadj; omega

private lemma cycle_outgoing_of_edgeCWrap {n : ℕ} (hn1 : 1 ≤ n)
    {e : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (hpath : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj (edgeCWrap n hn1) e) :
    e = edgeCWrap n hn1 ∨ e = edgeCStep n ⟨0, by omega⟩ := by
  rcases reflTransGen_iff_eq_or_transGen.mp hpath with rfl | htg
  · exact Or.inl rfl
  · obtain ⟨z, hadj, hze⟩ := TransGen.head'_iff.mp htg
    have hc_z : IsCycleEdge n z :=
      isCycleEdge_of_adj_of_isCycleEdge (isCycleEdge_edgeCWrap n hn1) hadj
    rcases exists_edgeC_of_isCycleEdge n hc_z with ⟨kz, rfl⟩ | ⟨_, rfl⟩
    · rw [mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCStep] at hadj
      have hk0 : 0 < 2 * n := by omega
      have hkz : kz = ⟨0, hk0⟩ := Fin.ext hadj
      subst hkz
      exact Or.inr (cycle_outgoing_of_edgeCStep_zero hk0 hze)
    · exact (not_mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCWrap n hn1 hadj).elim

private lemma cycle_outgoing_of_edgeCStep_one {n : ℕ} (hn : 2 ≤ n)
    {e : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (hpath : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj
      (edgeCStep n ⟨1, by omega⟩) e) :
    e = edgeCStep n ⟨1, by omega⟩ ∨ e = edgeCStep n ⟨0, by omega⟩ := by
  rcases reflTransGen_iff_eq_or_transGen.mp hpath with rfl | htg
  · exact Or.inl rfl
  · obtain ⟨z, hadj, hze⟩ := TransGen.head'_iff.mp htg
    have hc_z : IsCycleEdge n z :=
      isCycleEdge_of_adj_of_isCycleEdge (isCycleEdge_edgeCStep n ⟨1, by omega⟩) hadj
    rcases exists_edgeC_of_isCycleEdge n hc_z with ⟨kz, rfl⟩ | ⟨_, rfl⟩
    · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep] at hadj
      have hk0 : 0 < 2 * n := by omega
      have hkz : kz = ⟨0, hk0⟩ := Fin.ext (by simp only at hadj ⊢; omega)
      subst hkz
      exact Or.inr (cycle_outgoing_of_edgeCStep_zero hk0 hze)
    · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCWrap] at hadj
      simp only at hadj; omega

private lemma cycle_incoming_to_edgeCStep_pos {n : ℕ} {k₀ : Fin (2 * n)} (hk₀ : 1 ≤ k₀.val)
    {c : (cycleGraph (2 * n + 1)).mycielski.edgeSet} (hc : IsCycleEdge n c)
    (hpath : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj c (edgeCStep n k₀)) :
    ∃ k : Fin (2 * n), k₀.val ≤ k.val ∧ c = edgeCStep n k := by
  have haux : ∀ {u v : (cycleGraph (2 * n + 1)).mycielski.edgeSet},
      ReflTransGen (mycielskiOddCycleLineOrientation n).Adj u v →
      IsCycleEdge n u → v = edgeCStep n k₀ →
      ∃ k : Fin (2 * n), k₀.val ≤ k.val ∧ u = edgeCStep n k := by
    intro u v huv
    induction huv using ReflTransGen.head_induction_on with
    | refl => exact fun _ hv ↦ ⟨k₀, le_rfl, hv⟩
    | @head p q hpq _ ih =>
      intro hp hv
      obtain ⟨kq, hkq_le, rfl⟩ := ih (isCycleEdge_of_adj_of_isCycleEdge hp hpq) hv
      rcases exists_edgeC_of_isCycleEdge n hp with ⟨kp, rfl⟩ | ⟨_, rfl⟩
      · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep] at hpq
        exact ⟨kp, by omega, rfl⟩
      · rw [mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCStep] at hpq; omega
  exact haux hpath hc rfl

private lemma cycle_incoming_to_edgeCWrap {n : ℕ} (hn : 2 ≤ n) (hn1 : 1 ≤ n)
    {c : (cycleGraph (2 * n + 1)).mycielski.edgeSet} (hc : IsCycleEdge n c)
    (hpath : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj c (edgeCWrap n hn1)) :
    c = edgeCStep n ⟨2 * n - 1, by omega⟩ ∨ c = edgeCWrap n hn1 := by
  have haux : ∀ {u v : (cycleGraph (2 * n + 1)).mycielski.edgeSet},
      ReflTransGen (mycielskiOddCycleLineOrientation n).Adj u v →
      IsCycleEdge n u → v = edgeCWrap n hn1 →
      u = edgeCStep n ⟨2 * n - 1, by omega⟩ ∨ u = edgeCWrap n hn1 := by
    intro u v huv
    induction huv using ReflTransGen.head_induction_on with
    | refl => exact fun _ hv ↦ Or.inr hv
    | @head p q hpq _ ih =>
      intro hp hv
      rcases ih (isCycleEdge_of_adj_of_isCycleEdge hp hpq) hv with rfl | rfl
      · exfalso
        rcases exists_edgeC_of_isCycleEdge n hp with ⟨kp, rfl⟩ | ⟨_, rfl⟩
        · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep] at hpq
          have hkp := kp.2; simp only at hpq; omega
        · rw [mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCStep] at hpq
          simp only at hpq; omega
      · rcases exists_edgeC_of_isCycleEdge n hp with ⟨kp, rfl⟩ | ⟨hn1', rfl⟩
        · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCWrap] at hpq
          exact Or.inl (congrArg (edgeCStep n) (Fin.ext (by simp only; omega)))
        · exact (not_mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCWrap n hn1' hpq).elim
  exact haux hpath hc rfl

private lemma eq_of_le_of_not_sub_one {n : ℕ} (hn : 2 ≤ n)
    {r₀ r_pre : Fin (2 * n + 2)}
    {e₀ e_pre : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (hr₀ : 2 ≤ r₀.val) (he₀ : e₀ ∈ levelL n r₀) (he_pre : e_pre ∈ levelL n r_pre)
    (hpath : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj e₀ e_pre)
    (hge : r₀.val ≤ r_pre.val + 1) :
    r_pre = r₀ := by
  have hle : r_pre ≤ r₀ := by
    by_contra hgt
    exact rem_step3_i n (not_le.mp hgt) he₀ he_pre hpath
  have hv_le : r_pre.val ≤ r₀.val := hle
  rcases eq_or_lt_of_le hv_le with heq | hlt
  · exact Fin.ext heq
  · exfalso
    have hr_sub : r_pre = ⟨r₀.val - 1, by omega⟩ := Fin.ext (by simp only; omega)
    exact rem_step3_ii hn hr₀ he₀ (hr_sub ▸ he_pre) hpath

private lemma bipartitePairAdj_last_zero {n : ℕ} (hn1 : 1 ≤ n) :
    BipartitePairAdj n (Fin.last (2 * n + 1)) 0 := by
  have hlast0 : Fin.last (2 * n) + (1 : Fin (2 * n + 1)) = 0 := by
    ext
    rw [Fin.val_add, Fin.val_last, fin_val_one_odd hn1, Fin.val_zero, Nat.mod_self]
  have h := bipartitePairAdj_succ_add_one hn1 (Fin.last (2 * n))
  rwa [Fin.succ_last, hlast0] at h

private lemma not_path_levelL_last_to_one {n : ℕ} (hn : 2 ≤ n)
    {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (he₁ : e₁ ∈ levelL n (Fin.last (2 * n + 1))) (he₂ : e₂ ∈ levelL n 1) :
    ¬ ReflTransGen (mycielskiOddCycleLineOrientation n).Adj e₁ e₂ := by
  have hn1 : 1 ≤ n := by omega
  intro hpath
  have he₂_not0 : e₂ ∉ levelL n 0 := by
    rintro ⟨j₀, h₀, heq⟩
    rcases (mem_levelL_iff n 1 e₂).mp he₂ with ⟨j₁, h₁, rfl⟩
    have hr := ((edgeA_eq_edgeA_iff n 1 0 j₁ j₀ h₁ h₀).mp heq).1
    have hval := congrArg Fin.val hr
    rw [fin_val_one_even, Fin.val_zero] at hval; omega
  have hcol_2n_minus_1 : ∀ {u : (cycleGraph (2 * n + 1)).mycielski.edgeSet},
      u ∈ levelLPrime n (Fin.last (2 * n) - 1) →
      ¬ ReflTransGen (mycielskiOddCycleLineOrientation n).Adj u e₂ := by
    intro u hu hu_path
    have hval_col : (Fin.last (2 * n) - 1 : Fin (2 * n + 1)).val = 2 * n - 1 := by
      have h1 := fin_val_one_odd hn1
      rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, Fin.val_last, h1]; omega), Fin.val_last, h1]
    have hcol_eq : (Fin.last (2 * n) - 1 : Fin (2 * n + 1)) = ⟨2 * n - 1, by omega⟩ :=
      Fin.ext hval_col
    have hu_prime : u ∈ levelLPrime n ⟨2 * n - 1, by omega⟩ := hcol_eq ▸ hu
    have he₂_cases := he₂
    rw [levelL_one_eq hn] at he₂_cases
    rcases he₂_cases with he₂_eq | he₂_eq
    · have he₂_prime : e₂ ∈ levelLPrime n 1 := he₂_eq ▸ ⟨1, _, rfl⟩
      have hlt : (1 : Fin (2 * n + 1)) < ⟨2 * n - 1, by omega⟩ := by
        rw [Fin.lt_def, fin_val_one_odd hn1]; dsimp only; omega
      exact rem_step3_iii n hlt hu_prime he₂_prime hu_path
    · have hj_last : (Fin.last (2 * n) : Fin (2 * n + 1)) = ⟨2 * n - 1 + 1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      have he₂_prime0 : e₂ ∈ levelLPrime n (Fin.last (2 * n)) := he₂_eq ▸ ⟨1, _, rfl⟩
      exact rem_step3_iv_repaired hn (by omega) hu_prime (hj_last ▸ he₂_prime0) he₂_not0 hu_path
  have he₁_cases := he₁
  rw [levelL_last_eq hn] at he₁_cases
  rcases he₁_cases with he₁_eq | he₁_eq
  · have he₁_zero : e₁ = edgeA n (Fin.last (2 * n + 1)) 0 (bipartitePairAdj_last_zero hn1) :=
      he₁_eq
    subst he₁_zero
    let x₀ : {e // IsBipartiteEdge n e} :=
      ⟨edgeA n (Fin.last (2 * n + 1)) 0 (bipartitePairAdj_last_zero hn1),
        isBipartiteEdge_edgeA n _ _ _⟩
    let y₁ : {e // IsBipartiteEdge n e} := ⟨e₂, isBipartiteEdge_of_mem_levelL he₂⟩
    have hx₀_grid : bipartiteEdgeToGrid n x₀ = (Fin.last (2 * n + 1), 0) :=
      bipartiteEdgeToGrid_edgeA n _ _ _
    have hpathB := (reflTransGen_induce_bipartite_iff n x₀ y₁).mpr hpath
    rcases reflTransGen_iff_eq_or_transGen.mp hpathB with hxy_eq | htgB
    · have hr := (mem_levelL_iff_grid_fst n x₀ 1).mp (congrArg Subtype.val hxy_eq ▸ he₂)
      have hval := congrArg Fin.val ((congrArg Prod.fst hx₀_grid).symm.trans hr)
      rw [Fin.val_last, fin_val_one_even] at hval; omega
    · obtain ⟨z, hxz, hzy⟩ := TransGen.head'_iff.mp htgB
      have hz_path : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj z.1 e₂ :=
        (reflTransGen_induce_bipartite_iff n z y₁).mp hzy
      have hz_not0 : z.1 ∉ levelL n 0 := fun hz0 ↦
        he₂_not0 (mem_levelL_zero_of_reflTransGen hz0 hz_path)
      rcases grid_step_of_induce_bipartite_adj hxz with ⟨hz_r, hz_j⟩ | ⟨hz_j, hz_r⟩
      · have hz_mem_last : z.1 ∈ levelL n (Fin.last (2 * n + 1)) := by
          rw [mem_levelL_iff_grid_fst, ← hz_r, hx₀_grid]
        rw [levelL_last_eq hn] at hz_mem_last
        rcases hz_mem_last with hz_eq | hz_eq
        · have hj0 : (bipartiteEdgeToGrid n z).2 = 0 := by rcases z with ⟨_, _⟩; subst hz_eq; simp
          rw [hx₀_grid, hj0] at hz_j; exact (lt_irrefl _ hz_j).elim
        · exact hcol_2n_minus_1 (hz_eq ▸ ⟨Fin.last (2 * n + 1), _, rfl⟩) hz_path
      · have hz_col0 : z.1 ∈ levelLPrime n 0 := by
          rw [mem_levelLPrime_iff_grid_snd, ← hz_j, hx₀_grid]
        rw [levelLPrime_eq hn 0] at hz_col0
        rcases hz_col0 with hz_eq | hz_eq | hz_eq
        · exact hz_not0 (hz_eq ▸ ⟨0, trivial, rfl⟩)
        · have hr_z : (bipartiteEdgeToGrid n z).1 = (0 - 1 : Fin (2 * n + 1)).succ := by
            rcases z with ⟨_, _⟩; subst hz_eq; simp
          have h0_sub : (0 - 1 : Fin (2 * n + 1)).succ = Fin.last (2 * n + 1) := by
            ext; have h1 := fin_val_one_odd hn1
            rw [Fin.val_succ, Fin.coe_sub_iff_lt.mpr (by rw [Fin.lt_def, Fin.val_zero, h1]; omega),
              Fin.val_zero, h1, Fin.val_last]; omega
          rw [hr_z, h0_sub, hx₀_grid] at hz_r; exact (lt_irrefl _ hz_r).elim
        · have hr2_eq : (0 + 1 : Fin (2 * n + 1)).succ = ⟨2, by omega⟩ :=
            Fin.ext (by rw [Fin.val_succ, zero_add, fin_val_one_odd hn1])
          have hz_mem2 : z.1 ∈ levelL n ⟨2, by omega⟩ := hr2_eq ▸ (hz_eq ▸ ⟨0, _, rfl⟩)
          have hr1_eq : (1 : Fin (2 * n + 2)) =
              ⟨(⟨2, by omega⟩ : Fin (2 * n + 2)).val - 1, by omega⟩ := Fin.ext fin_val_one_even
          exact rem_step3_ii hn (r := ⟨2, by omega⟩) (by simp) hz_mem2 (hr1_eq ▸ he₂) hz_path
  · exact hcol_2n_minus_1 (he₁_eq ▸ ⟨Fin.last (2 * n + 1), _, rfl⟩) hpath

private lemma shortcut_from_levelL_one {n m : ℕ} (hn : 2 ≤ n)
    {a : Fin m → (cycleGraph (2 * n + 1)).mycielski.edgeSet} (hinj : Function.Injective a)
    (hchain : ∀ (t : ℕ) (ht : t + 1 < m),
      (mycielskiOddCycleLineOrientation n).Adj (a ⟨t, by omega⟩) (a ⟨t + 1, ht⟩))
    {i : Fin m} (hi1 : 1 ≤ i.val)
    (hb_lt : ∀ t : Fin m, t < i → IsBipartiteEdge n (a t))
    (hc_ge : ∀ t : Fin m, i ≤ t → IsCycleEdge n (a t))
    (ha0 : a ⟨0, by omega⟩ ∈ levelL n 1)
    {s t : Fin m} (hst : s < t) :
    (mycielskiOddCycleLineOrientation n).Adj (a s) (a t) := by
  have hn1 : 1 ≤ n := by omega
  have hall_L1 : ∀ q : Fin m, q < i → a q ∈ levelL n 1 := by
    intro q hqi
    rcases exists_edgeA_of_isBipartiteEdge n (hb_lt q hqi) with ⟨rq, jq, hq, heq⟩
    have hq_mem : a q ∈ levelL n rq := ⟨jq, hq, heq⟩
    have hrq_ne0 : rq ≠ 0 := by
      intro hr0; subst hr0
      exact not_isBipartiteEdge_and_isCycleEdge n (a i)
        ⟨isBipartiteEdge_of_mem_levelL
          (mem_levelL_zero_of_reflTransGen hq_mem (reflTransGen_of_chain hchain hqi.le)),
          hc_ge i le_rfl⟩
    have hrq_le1 : rq ≤ 1 := by
      by_contra hgt
      exact rem_step3_i n (not_le.mp hgt) ha0 hq_mem
        (reflTransGen_of_chain hchain (Fin.mk_le_mk.mpr (Nat.zero_le q.val)))
    have hrq_eq1 : rq = 1 := by
      have hv0 : rq.val ≠ 0 := fun h ↦ hrq_ne0 (Fin.ext (by rw [Fin.val_zero]; exact h))
      have hv1 : rq.val ≤ 1 := by
        have hle : rq.val ≤ (1 : Fin (2 * n + 2)).val := hrq_le1
        rwa [fin_val_one_even] at hle
      exact Fin.ext (by rw [fin_val_one_even]; omega)
    exact hrq_eq1 ▸ hq_mem
  have hai_mem : a i = edgeCWrap n hn1 ∨ a i = edgeCStep n ⟨0, by omega⟩ := by
    let p : Fin m := ⟨i.val - 1, by omega⟩
    rcases (mem_levelL_iff n 1 (a p)).mp (hall_L1 p (Fin.mk_lt_mk.mpr (by omega))) with
      ⟨jp, hjp, hep⟩
    have hp_lt : p.val + 1 < m := by have := i.2; dsimp only [p]; omega
    have hp_eq : (⟨p.val + 1, hp_lt⟩ : Fin m) = i := Fin.ext (by dsimp only [p]; omega)
    have htrans : (mycielskiOddCycleLineOrientation n).Adj (a p) (a i) :=
      hp_eq ▸ hchain p.val hp_lt
    rw [hep] at htrans
    rcases exists_edgeC_of_isCycleEdge n (hc_ge i le_rfl) with ⟨ki, hei⟩ | ⟨_, hei⟩
    · rw [hei, mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep] at htrans
      rcases htrans with hr | hr
      · have hv := congrArg Fin.val hr
        rw [fin_val_one_even, Fin.val_succ, Fin.val_castSucc] at hv
        exact Or.inr (hei.trans (congrArg (edgeCStep n) (Fin.ext (by simp only; omega))))
      · exfalso
        have hv := congrArg Fin.val hr; rw [fin_val_one_even, Fin.val_succ, Fin.val_succ] at hv
        omega
    · exact Or.inl hei
  have h11_adj : BipartitePairAdj n (1 : Fin (2 * n + 2)) (1 : Fin (2 * n + 1)) := by
    have h01 : (0 : Fin (2 * n + 1)) + 1 = 1 := by abel
    have h := bipartitePairAdj_succ_add_one hn1 0; rwa [h01] at h
  have h1last_adj : BipartitePairAdj n (1 : Fin (2 * n + 2)) (Fin.last (2 * n)) := by
    have h1 : (1 : Fin (2 * n + 2)) = (0 : Fin (2 * n + 1)).succ := Fin.ext fin_val_one_even
    have hlast : (0 : Fin (2 * n + 1)) - 1 = Fin.last (2 * n) := by
      ext; have hv1 := fin_val_one_odd hn1
      rw [Fin.coe_sub_iff_lt.mpr (by rw [Fin.lt_def, Fin.val_zero, hv1]; omega),
        Fin.val_zero, hv1, Fin.val_last]; omega
    rw [h1, ← hlast]; exact bipartitePairAdj_succ_sub_one hn1 0
  let v₀ := edgeA n 1 1 h11_adj
  let v₁ := edgeA n 1 (Fin.last (2 * n)) h1last_adj
  let v₂ := edgeCWrap n hn1
  let v₃ := edgeCStep n ⟨0, by omega⟩
  have hmem4 : ∀ q : Fin m, a q = v₀ ∨ a q = v₁ ∨ a q = v₂ ∨ a q = v₃ := by
    intro q
    rcases lt_or_ge q i with hlt | hge
    · have hq1 := hall_L1 q hlt
      rw [levelL_one_eq hn] at hq1
      exact hq1.elim Or.inl (Or.inr ∘ Or.inl)
    · have hpath_iq := reflTransGen_of_chain hchain hge
      rcases hai_mem with hai | hai
      · rw [hai] at hpath_iq
        exact (cycle_outgoing_of_edgeCWrap hn1 hpath_iq).elim
          (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
      · rw [hai] at hpath_iq
        exact Or.inr (Or.inr (Or.inr (cycle_outgoing_of_edgeCStep_zero (by omega) hpath_iq)))
  refine adj_of_forall_mem_four_transitive (mycielskiOddCycleLineOrientation_isAcyclic n)
    hinj hchain (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) ?_ ?_ ?_ ?_ ?_ ?_ hmem4 hst
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeA]
    exact Or.inl ⟨rfl, by rw [Fin.lt_def, fin_val_one_odd hn1, Fin.val_last]; omega⟩
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap]; exact Or.inl rfl
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]
    exact Or.inl (Fin.ext (by rw [fin_val_one_even, Fin.val_succ, Fin.val_castSucc]))
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap]; exact Or.inl rfl
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]
    exact Or.inl (Fin.ext (by rw [fin_val_one_even, Fin.val_succ, Fin.val_castSucc]))
  · rw [mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCStep]

private lemma shortcut_from_interior_succ_succ {n m : ℕ} (hn : 2 ≤ n)
    {a : Fin m → (cycleGraph (2 * n + 1)).mycielski.edgeSet} (hinj : Function.Injective a)
    (hchain : ∀ (t : ℕ) (ht : t + 1 < m),
      (mycielskiOddCycleLineOrientation n).Adj (a ⟨t, by omega⟩) (a ⟨t + 1, ht⟩))
    {i : Fin m} {k₀ : Fin (2 * n)} (hk0_2 : k₀.val + 2 ≤ 2 * n)
    (hall_L : ∀ q : Fin m, q < i → a q ∈ levelL n k₀.succ.succ)
    (hall_C : ∀ q : Fin m, i ≤ q →
      a q = edgeCStep n ⟨k₀.val + 1, by omega⟩ ∨ a q = edgeCStep n k₀)
    {s t : Fin m} (hst : s < t) :
    (mycielskiOddCycleLineOrientation n).Adj (a s) (a t) := by
  have hn1 : 1 ≤ n := by omega
  let k₁ : Fin (2 * n) := ⟨k₀.val + 1, by omega⟩
  let v₀ := edgeA n k₀.succ.succ (k₀.succ - 1) (bipartitePairAdj_succ_sub_one hn1 k₀.succ)
  let v₁ := edgeA n k₀.succ.succ (k₀.succ + 1) (bipartitePairAdj_succ_add_one hn1 k₀.succ)
  let v₂ := edgeCStep n k₁
  let v₃ := edgeCStep n k₀
  have hmem4 : ∀ q : Fin m, a q = v₀ ∨ a q = v₁ ∨ a q = v₂ ∨ a q = v₃ := by
    intro q
    rcases lt_or_ge q i with hlt | hge
    · have hqu := hall_L q hlt
      rw [levelL_interior_eq hn k₀.succ] at hqu
      exact hqu.elim Or.inl (Or.inr ∘ Or.inl)
    · exact (hall_C q hge).elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
  refine adj_of_forall_mem_four_transitive (mycielskiOddCycleLineOrientation_isAcyclic n)
    hinj hchain (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) ?_ ?_ ?_ ?_ ?_ ?_ hmem4 hst
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeA]
    refine Or.inl ⟨rfl, ?_⟩
    have h1_u := fin_val_one_odd hn1
    have hu_ge : (1 : Fin (2 * n + 1)) ≤ k₀.succ := by
      rw [Fin.le_def, h1_u, Fin.val_succ]; omega
    rw [Fin.lt_def, Fin.coe_sub_iff_le.mpr hu_ge, Fin.val_add, Fin.val_succ, h1_u,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]
    exact Or.inl (Fin.ext (by simp [k₁]))
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]; exact Or.inr rfl
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]
    exact Or.inl (Fin.ext (by simp [k₁]))
  · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]; exact Or.inr rfl
  · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep]

/-- For every $n \ge 2$, the orientation `mycielskiOddCycleLineOrientation n` of
$L(\mu(C_{2n+1}))$ is shortcut-free. -/
theorem mycielskiOddCycleLineOrientation_isShortcutFree {n : ℕ} (hn : 2 ≤ n) :
    (mycielskiOddCycleLineOrientation n).IsShortcutFree := by
  have hn1 : 1 ≤ n := by omega
  rw [Digraph.isShortcutFree_iff]
  intro m hm a hinj hchain hshort s t hst
  by_cases hallB : ∀ q : Fin m, IsBipartiteEdge n (a q)
  · let aB : Fin m → {e // IsBipartiteEdge n e} := fun q ↦ ⟨a q, hallB q⟩
    have hinjB : Function.Injective aB := fun x y hxy ↦ hinj (congrArg Subtype.val hxy)
    exact Digraph.induce_adj.mp <|
      (mycielskiOddCycleLineOrientation_induce_bipartite_isSemiTransitive n).isShortcutFree
        m hm aB hinjB (fun q hq ↦ Digraph.induce_adj.mpr (hchain q hq))
        (Digraph.induce_adj.mpr hshort) s t hst
  · by_cases hallC : ∀ q : Fin m, IsCycleEdge n (a q)
    · let aC : Fin m → {e // IsCycleEdge n e} := fun q ↦ ⟨a q, hallC q⟩
      have hinjC : Function.Injective aC := fun x y hxy ↦ hinj (congrArg Subtype.val hxy)
      exact Digraph.induce_adj.mp <|
        (mycielskiOddCycleLineOrientation_induce_cycle_isSemiTransitive n).isShortcutFree
          m hm aC hinjC (fun q hq ↦ Digraph.induce_adj.mpr (hchain q hq))
          (Digraph.induce_adj.mpr hshort) s t hst
    · push Not at hallB hallC
      obtain ⟨q₀, hnq₀⟩ := hallB
      obtain ⟨q₁, hnq₁⟩ := hallC
      obtain ⟨i, hi1, hb_lt, hc_ge⟩ := lemma_semi_claim hchain
        ⟨q₁, (isBipartiteEdge_or_isCycleEdge n (a q₁)).resolve_right hnq₁⟩
        ⟨q₀, (isCycleEdge_iff_not_isBipartiteEdge n (a q₀)).mpr hnq₀⟩
      let q_first : Fin m := ⟨0, by omega⟩
      let q_last : Fin m := ⟨m - 1, by omega⟩
      let q_pre : Fin m := ⟨i.val - 1, by omega⟩
      have hb0 : IsBipartiteEdge n (a q_first) := hb_lt q_first (Fin.mk_lt_mk.mpr (by omega))
      have hb_pre : IsBipartiteEdge n (a q_pre) := hb_lt q_pre (Fin.mk_lt_mk.mpr (by omega))
      have hcm : IsCycleEdge n (a q_last) := hc_ge q_last (Fin.mk_le_mk.mpr (by omega))
      have hq_pre_lt : q_pre.val + 1 < m := by have := i.2; dsimp only [q_pre]; omega
      have hq_pre_eq : (⟨q_pre.val + 1, hq_pre_lt⟩ : Fin m) = i :=
        Fin.ext (by dsimp only [q_pre]; omega)
      have htrans_pre : (mycielskiOddCycleLineOrientation n).Adj (a q_pre) (a i) :=
        hq_pre_eq ▸ hchain q_pre.val hq_pre_lt
      rcases exists_edgeA_of_isBipartiteEdge n hb0 with ⟨r₀, j₀, hr₀, ha0_eq⟩
      rcases exists_edgeA_of_isBipartiteEdge n hb_pre with ⟨r_pre, j_pre, hr_pre, hapre_eq⟩
      have ha0_mem : a q_first ∈ levelL n r₀ := ⟨j₀, hr₀, ha0_eq⟩
      have hapre_mem : a q_pre ∈ levelL n r_pre := ⟨j_pre, hr_pre, hapre_eq⟩
      have hpath_0_pre : ReflTransGen (mycielskiOddCycleLineOrientation n).Adj
          (a q_first) (a q_pre) :=
        reflTransGen_of_chain hchain (Fin.mk_le_mk.mpr (Nat.zero_le q_pre.val))
      have hall_row_eq_of_eq : r_pre = r₀ → ∀ q : Fin m, q < i → a q ∈ levelL n r₀ := by
        intro hreq q hqi
        rcases exists_edgeA_of_isBipartiteEdge n (hb_lt q hqi) with ⟨rq, jq, hq, heq⟩
        have hq_mem : a q ∈ levelL n rq := ⟨jq, hq, heq⟩
        have hle1 : rq ≤ r₀ := by
          by_contra hgt
          exact rem_step3_i n (not_le.mp hgt) ha0_mem hq_mem
            (reflTransGen_of_chain hchain (Fin.mk_le_mk.mpr (Nat.zero_le q.val)))
        have hle2 : r_pre ≤ rq := by
          by_contra hgt
          have hqp : q ≤ q_pre := by
            change q.val ≤ i.val - 1; have : q.val < i.val := hqi; omega
          exact rem_step3_i n (not_le.mp hgt) hq_mem hapre_mem (reflTransGen_of_chain hchain hqp)
        exact (le_antisymm hle1 (hreq ▸ hle2)) ▸ hq_mem
      rcases exists_edgeC_of_isCycleEdge n hcm with ⟨k₀, hlast_eq⟩ | ⟨_, hlast_eq⟩
      · -- `a q_last = edgeCStep n k₀` (Cases 1, 2, and 4)
        rcases Nat.eq_zero_or_pos k₀.val with hk0_zero | hk0_pos
        · -- Case 1: `k₀ = 0` (`b_k = c_{12}`, `Line_Graphs_arxiv.tex:1003–1057`)
          have hk0_lt : 0 < 2 * n := by omega
          have hk₀_eq : k₀ = ⟨0, hk0_lt⟩ := Fin.ext hk0_zero
          subst hk₀_eq
          have hshort' := hshort
          rw [ha0_eq, hlast_eq, mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep] at hshort'
          rcases hshort' with hr₀_1 | hr₀_2
          · have hr₀_eq1 : r₀ = 1 :=
              hr₀_1.trans (Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc, fin_val_one_even]))
            exact shortcut_from_levelL_one hn hinj hchain hi1 hb_lt hc_ge
              (hr₀_eq1 ▸ ha0_mem) hst
          · -- Subcases 1.3 & 1.4: `r₀ = (0 : Fin (2 * n)).succ.succ = 2` (`Fig. \ref{ind_sub_12}`)
            have hr₀_val : r₀.val = 2 := by rw [hr₀_2, Fin.val_succ, Fin.val_succ]
            have hr_pre_ne0 : r_pre ≠ 0 := by
              intro hr0; subst hr0
              exact not_isBipartiteEdge_and_isCycleEdge n (a i)
                ⟨isBipartiteEdge_of_mem_levelL
                  (mem_levelL_zero_of_reflTransGen hapre_mem (.single htrans_pre)),
                  hc_ge i le_rfl⟩
            have hr_pre_pos : 1 ≤ r_pre.val := by
              have hv0 : r_pre.val ≠ 0 := fun h ↦ hr_pre_ne0 (Fin.ext h); omega
            have hr_pre_eq : r_pre = r₀ :=
              eq_of_le_of_not_sub_one hn (by omega) ha0_mem hapre_mem hpath_0_pre (by omega)
            have hall_L2 := hall_row_eq_of_eq hr_pre_eq
            have hai_mem : a i = edgeCStep n ⟨1, by omega⟩ ∨ a i = edgeCStep n ⟨0, hk0_lt⟩ := by
              have ht := htrans_pre
              rw [hapre_eq] at ht
              rcases exists_edgeC_of_isCycleEdge n (hc_ge i le_rfl) with ⟨ki, hei⟩ | ⟨_, hei⟩
              · rw [hei, mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep, hr_pre_eq] at ht
                rcases ht with h1 | h2
                · have hv := congrArg Fin.val h1
                  rw [hr₀_val, Fin.val_succ, Fin.val_castSucc] at hv
                  exact Or.inl (hei.trans (congrArg (edgeCStep n) (Fin.ext (by simp only; omega))))
                · have hv := congrArg Fin.val h2
                  rw [hr₀_val, Fin.val_succ, Fin.val_succ] at hv
                  exact Or.inr (hei.trans (congrArg (edgeCStep n) (Fin.ext (by simp only; omega))))
              · rw [hei, mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap, hr_pre_eq] at ht
                exfalso
                rcases ht with h1 | h2
                · have hv := congrArg Fin.val h1; rw [hr₀_val, fin_val_one_even] at hv; omega
                · have hv := congrArg Fin.val h2; rw [hr₀_val, Fin.val_last] at hv; omega
            exact shortcut_from_interior_succ_succ hn hinj hchain (k₀ := ⟨0, hk0_lt⟩) (by omega)
              (fun q hlt ↦ hr₀_2 ▸ hall_L2 q hlt)
              (fun q hge ↦ by
                have hpath_iq := reflTransGen_of_chain hchain hge
                rcases hai_mem with hai | hai
                · rw [hai] at hpath_iq
                  exact cycle_outgoing_of_edgeCStep_one hn hpath_iq
                · rw [hai] at hpath_iq
                  exact Or.inr (cycle_outgoing_of_edgeCStep_zero hk0_lt hpath_iq)) hst
        · -- `1 ≤ k₀.val`: Case 2 (`k₀.val + 2 ≤ 2 * n`) and Case 4 (`k₀.val = 2 * n - 1`)
          have hk₀_bound := k₀.2
          have hcycle_ge : ∀ q : Fin m, i ≤ q →
              ∃ kq : Fin (2 * n), k₀.val ≤ kq.val ∧ a q = edgeCStep n kq := fun q hqi ↦
            cycle_incoming_to_edgeCStep_pos hk0_pos (hc_ge q hqi)
              (hlast_eq ▸ reflTransGen_of_chain hchain (Fin.mk_le_mk.mpr (by omega)))
          obtain ⟨ki, hki_ge, hai_eq⟩ := hcycle_ge i le_rfl
          have hcycle_le_ki : ∀ q : Fin m, i ≤ q →
              ∃ kq : Fin (2 * n), k₀.val ≤ kq.val ∧ kq.val ≤ ki.val ∧ a q = edgeCStep n kq := by
            intro q hge
            obtain ⟨kq, hkq_ge, hkq_eq⟩ := hcycle_ge q hge
            obtain ⟨km, hkm_ge, hkm_eq⟩ :=
              cycle_incoming_to_edgeCStep_pos (by omega) (isCycleEdge_edgeCStep n ki)
                (hai_eq ▸ hkq_eq ▸ reflTransGen_of_chain hchain hge)
            obtain rfl : ki = km := (edgeCStep_eq_edgeCStep_iff n ki km).mp hkm_eq
            exact ⟨kq, hkq_ge, hkm_ge, hkq_eq⟩
          have ht_pre := htrans_pre
          rw [hapre_eq, hai_eq, mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep] at ht_pre
          have hr_pre_ge : k₀.val + 1 ≤ r_pre.val := by
            rcases ht_pre with h1 | h2
            · have hv := congrArg Fin.val h1
              simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
            · have hv := congrArg Fin.val h2; simp only [Fin.val_succ] at hv; omega
          have hr_pre_le_r₀ : r_pre ≤ r₀ := by
            by_contra hgt; exact rem_step3_i n (not_le.mp hgt) ha0_mem hapre_mem hpath_0_pre
          have hv_pre_le_r₀ : r_pre.val ≤ r₀.val := hr_pre_le_r₀
          have hshort' := hshort
          rw [ha0_eq, hlast_eq, mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep] at hshort'
          rcases le_or_gt (k₀.val + 2) (2 * n) with hk0_case2 | hk0_case4
          · -- Case 2: `1 ≤ k₀.val` and `k₀.val + 2 ≤ 2 * n` (`Line_Graphs_arxiv.tex:1059–1090`)
            rcases hshort' with hr₀_1 | hr₀_2
            · -- Subcases 2.1 & 2.2: `r₀ = k₀.castSucc.succ` (size-3 impossibility)
              have hr₀_val : r₀.val = k₀.val + 1 := by rw [hr₀_1, Fin.val_succ, Fin.val_castSucc]
              have hr_pre_eq : r_pre = r₀ := Fin.ext (by omega)
              have hki_val : ki.val = k₀.val := by
                rcases ht_pre with h1 | h2
                · have hv := congrArg Fin.val h1
                  rw [hr_pre_eq, hr₀_val, Fin.val_succ, Fin.val_castSucc] at hv; omega
                · have hv := congrArg Fin.val h2
                  rw [hr_pre_eq, hr₀_val, Fin.val_succ, Fin.val_succ] at hv; omega
              have hall_Lr₀ := hall_row_eq_of_eq hr_pre_eq
              exact (false_of_prefix_mem_pair_and_suffix_eq hm hinj
                (fun q hlt ↦ by
                  have hqu : a q ∈ levelL n k₀.castSucc.succ := hr₀_1 ▸ hall_Lr₀ q hlt
                  rwa [levelL_interior_eq hn k₀.castSucc] at hqu)
                (fun q hge ↦ by
                  obtain ⟨kq, hkq_ge, hkq_le, hkq_eq⟩ := hcycle_le_ki q hge
                  exact hkq_eq.trans (congrArg (edgeCStep n) (Fin.ext (by omega) : kq = k₀)))).elim
            · -- Subcases 2.3 & 2.4: `r₀ = k₀.succ.succ` (`Fig. \ref{ind_sub_22}`)
              have hr₀_val : r₀.val = k₀.val + 2 := by rw [hr₀_2, Fin.val_succ, Fin.val_succ]
              have hr_pre_eq : r_pre = r₀ :=
                eq_of_le_of_not_sub_one hn (by omega) ha0_mem hapre_mem hpath_0_pre (by omega)
              have hki_le : ki.val ≤ k₀.val + 1 := by
                rcases ht_pre with h1 | h2
                · have hv := congrArg Fin.val h1
                  rw [hr_pre_eq, hr₀_val, Fin.val_succ, Fin.val_castSucc] at hv; omega
                · have hv := congrArg Fin.val h2
                  rw [hr_pre_eq, hr₀_val, Fin.val_succ, Fin.val_succ] at hv; omega
              have hall_Lr₀ := hall_row_eq_of_eq hr_pre_eq
              exact shortcut_from_interior_succ_succ hn hinj hchain hk0_case2
                (fun q hlt ↦ hr₀_2 ▸ hall_Lr₀ q hlt)
                (fun q hge ↦ by
                  obtain ⟨kq, hkq_ge, hkq_le, hkq_eq⟩ := hcycle_le_ki q hge
                  rcases (by omega : kq.val = k₀.val + 1 ∨ kq.val = k₀.val) with h1 | h0
                  · exact Or.inl (hkq_eq.trans (congrArg (edgeCStep n) (Fin.ext h1)))
                  · exact Or.inr (hkq_eq.trans (congrArg (edgeCStep n) (Fin.ext h0)))) hst
          · -- Case 4: `k₀.val = 2 * n - 1` (`b_k = c_{(2n)(2n+1)}`, `Line_Graphs_arxiv.tex:1118`)
            have hk₀_val : k₀.val = 2 * n - 1 := by omega
            have hall_C_eq : ∀ q : Fin m, i ≤ q → a q = edgeCStep n k₀ := by
              intro q hge
              obtain ⟨kq, hkq_ge, hkq_eq⟩ := hcycle_ge q hge
              have hkq_bound := kq.2
              exact hkq_eq.trans (congrArg (edgeCStep n) (Fin.ext (by omega)))
            rcases hshort' with hr₀_1 | hr₀_2
            · have hr₀_val : r₀.val = 2 * n := by rw [hr₀_1, Fin.val_succ, Fin.val_castSucc]; omega
              have hall_Lr₀ := hall_row_eq_of_eq (Fin.ext (by omega))
              exact (false_of_prefix_mem_pair_and_suffix_eq hm hinj
                (fun q hlt ↦ by
                  have hqu : a q ∈ levelL n k₀.castSucc.succ := hr₀_1 ▸ hall_Lr₀ q hlt
                  rwa [levelL_interior_eq hn k₀.castSucc] at hqu)
                hall_C_eq).elim
            · have hr₀_last : r₀ = Fin.last (2 * n + 1) :=
                Fin.ext (by rw [hr₀_2, Fin.val_succ, Fin.val_succ, Fin.val_last]; omega)
              have hr₀_val : r₀.val = 2 * n + 1 := by rw [hr₀_last, Fin.val_last]
              have hr_pre_eq : r_pre = r₀ :=
                eq_of_le_of_not_sub_one hn (by omega) ha0_mem hapre_mem hpath_0_pre (by omega)
              have hall_Lr₀ := hall_row_eq_of_eq hr_pre_eq
              exact (false_of_prefix_mem_pair_and_suffix_eq hm hinj
                (fun q hlt ↦ by
                  have hqlast : a q ∈ levelL n (Fin.last (2 * n + 1)) :=
                    hr₀_last ▸ hall_Lr₀ q hlt
                  rwa [levelL_last_eq hn] at hqlast) hall_C_eq).elim
      · -- Case 3: `a q_last = edgeCWrap n _` (`b_k = c_{1(2n+1)}`, `Line_Graphs_arxiv.tex:1092`)
        have hlast_wrap : a q_last = edgeCWrap n hn1 := hlast_eq
        have hshort' := hshort
        rw [ha0_eq, hlast_wrap, mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap] at hshort'
        rcases hshort' with hr₀_1 | hr₀_last
        · exact shortcut_from_levelL_one hn hinj hchain hi1 hb_lt hc_ge
            (hr₀_1 ▸ ha0_mem) hst
        · -- `r₀ = Fin.last (2 * n + 1)` (`Fig. \ref{ind_sub_21}`)
          have hr₀_val : r₀.val = 2 * n + 1 := by rw [hr₀_last, Fin.val_last]
          have hcycle_wrap : ∀ q : Fin m, i ≤ q →
              a q = edgeCStep n ⟨2 * n - 1, by omega⟩ ∨ a q = edgeCWrap n hn1 := fun q hge ↦
            cycle_incoming_to_edgeCWrap hn hn1 (hc_ge q hge)
              (hlast_wrap ▸ reflTransGen_of_chain hchain (Fin.mk_le_mk.mpr (by omega)))
          have hr_pre_cases : r_pre = 1 ∨ r_pre.val = 2 * n ∨ r_pre = Fin.last (2 * n + 1) := by
            have ht := htrans_pre
            rw [hapre_eq] at ht
            rcases hcycle_wrap i le_rfl with hai | hai
            · rw [hai, mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep] at ht
              rcases ht with h1 | h2
              · exact Or.inr (Or.inl (by rw [h1, Fin.val_succ, Fin.val_castSucc]; dsimp; omega))
              · exact Or.inr (Or.inr (Fin.ext
                  (by rw [h2, Fin.val_succ, Fin.val_succ, Fin.val_last]; dsimp; omega)))
            · rw [hai, mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap] at ht
              exact ht.elim Or.inl (Or.inr ∘ Or.inr)
          have hr_pre_eq : r_pre = r₀ := by
            rcases hr_pre_cases with hr1 | hr2n | hrlast
            · exact (not_path_levelL_last_to_one hn (hr₀_last ▸ ha0_mem) (hr1 ▸ hapre_mem)
                hpath_0_pre).elim
            · exact eq_of_le_of_not_sub_one hn (by omega) ha0_mem hapre_mem hpath_0_pre (by omega)
            · exact hrlast.trans hr₀_last.symm
          have hall_Llast := hall_row_eq_of_eq hr_pre_eq
          let v₀ := edgeA n (Fin.last (2 * n + 1)) 0 (bipartitePairAdj_last_zero hn1)
          let v₁ := edgeA n (Fin.last (2 * n + 1)) (Fin.last (2 * n) - 1)
            (bipartitePairAdj_succ_sub_one hn1 (Fin.last (2 * n)))
          let v₂ := edgeCStep n ⟨2 * n - 1, by omega⟩
          let v₃ := edgeCWrap n hn1
          have hmem4 : ∀ q : Fin m, a q = v₀ ∨ a q = v₁ ∨ a q = v₂ ∨ a q = v₃ := by
            intro q
            rcases lt_or_ge q i with hlt | hge
            · have hqlast : a q ∈ levelL n (Fin.last (2 * n + 1)) :=
                hr₀_last ▸ hall_Llast q hlt
              rw [levelL_last_eq hn] at hqlast
              exact hqlast.elim Or.inl (Or.inr ∘ Or.inl)
            · exact (hcycle_wrap q hge).elim
                (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
          refine adj_of_forall_mem_four_transitive (mycielskiOddCycleLineOrientation_isAcyclic n)
            hinj hchain (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
            ?_ ?_ ?_ ?_ ?_ ?_ hmem4 hst
          · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeA]
            refine Or.inl ⟨rfl, ?_⟩
            have h1_u := fin_val_one_odd hn1
            rw [Fin.lt_def, Fin.val_zero,
              Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, Fin.val_last, h1_u]; omega),
              Fin.val_last, h1_u]
            omega
          · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]
            exact Or.inr (Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega))
          · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap]; exact Or.inr rfl
          · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep]
            exact Or.inr (Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega))
          · rw [mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap]; exact Or.inr rfl
          · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCWrap]; dsimp only; omega

/-! ### 7. `Theorem \ref{mu_cn}` and Negative Resolution of Problem 1 (`L1126–1141`) -/

/-- For every $n \ge 2$, `mycielskiOddCycleLineOrientation n` is a semi-transitive digraph. -/
theorem mycielskiOddCycleLineOrientation_isSemiTransitive {n : ℕ} (hn : 2 ≤ n) :
    (mycielskiOddCycleLineOrientation n).IsSemiTransitive :=
  ⟨mycielskiOddCycleLineOrientation_isAcyclic n, mycielskiOddCycleLineOrientation_isShortcutFree hn⟩

/-- For every $n \ge 2$, `mycielskiOddCycleLineOrientation n` is a semi-transitive orientation of
`(cycleGraph (2 * n + 1)).mycielski.lineGraph`. -/
theorem mycielskiOddCycleLineOrientation_isSemiTransitiveOrientationOf {n : ℕ} (hn : 2 ≤ n) :
    (mycielskiOddCycleLineOrientation n).IsSemiTransitiveOrientationOf
      (cycleGraph (2 * n + 1)).mycielski.lineGraph :=
  ⟨mycielskiOddCycleLineOrientation_isOrientationOf hn,
    mycielskiOddCycleLineOrientation_isSemiTransitive hn⟩

/-- For every $n \ge 2$, the line graph $L(\mu(C_{2n+1}))$ is word-representable. -/
theorem isWordRepresentable_lineGraph_mycielski_odd_cycle {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.IsWordRepresentable :=
  SemiTransitivelyOrientable.isWordRepresentable
    ⟨mycielskiOddCycleLineOrientation n,
      mycielskiOddCycleLineOrientation_isSemiTransitiveOrientationOf hn⟩

/-- For every $n \ge 2$, $\mu(C_{2n+1})$ is non-word-representable while its line graph
$L(\mu(C_{2n+1}))$ is word-representable. -/
theorem not_isWordRepresentable_and_lineGraph_isWordRepresentable_mycielski_odd_cycle
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ (cycleGraph (2 * n + 1)).mycielski.IsWordRepresentable ∧
      (cycleGraph (2 * n + 1)).mycielski.lineGraph.IsWordRepresentable :=
  ⟨not_isWordRepresentable_mycielski_odd_cycle (by omega),
    isWordRepresentable_lineGraph_mycielski_odd_cycle hn⟩

/-- There exists a finite simple graph (witnessed by $\mu(C_5)$ on 11 vertices) that is
non-word-representable while its line graph is word-representable. -/
theorem exists_not_isWordRepresentable_and_lineGraph_isWordRepresentable :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      ¬ G.IsWordRepresentable ∧ G.lineGraph.IsWordRepresentable :=
  ⟨MycielskiVert (Fin 5), inferInstance, (cycleGraph 5).mycielski,
    not_isWordRepresentable_and_lineGraph_isWordRepresentable_mycielski_odd_cycle
      (n := 2) (by omega)⟩

end Papers.arxiv_2509_03339
