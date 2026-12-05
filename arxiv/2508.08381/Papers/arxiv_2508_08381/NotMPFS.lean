module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Benjamin Moseley, Kirk
   Pruhs, Marc Uetz, "Competitive Online Transportation Simplified", arXiv:2508.08381,
   https://arxiv.org/abs/2508.08381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2508_08381.AlgorithmA
public import Papers.arxiv_2508_08381.AlgorithmB
public import Papers.arxiv_2508_08381.AlgorithmC
public import Papers.arxiv_2508_08381.AnalysisA
public import Papers.arxiv_2508_08381.CarRoute
public import Papers.arxiv_2508_08381.Defs
public import Papers.arxiv_2508_08381.TreeMetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 3 Non-MPFS Separation for Algorithm C (`main.tex:563-586`, Figure 1)

Formalizes the Section 3 observation of Arndt, Moseley, Pruhs, and Uetz,
*Competitive Online Transportation Simplified* (`arXiv:2508.08381`), showing that Algorithm `C`
does **not** satisfy the Most Preferred Free Servers (MPFS) property. Because the companion figure
`NotMPFS.pdf` is omitted from the arXiv source bundle, the 5-vertex unit-capacity power-of-two
star tree (`g₅` adjacent to `g₁` with weight `1 = 2^0` and to `g₂, g₃, g₄` with weight `2 = 2^1`)
is reconstructed directly from the prose of `main.tex:563-586`.

## Main definitions

* `Papers.arxiv_2508_08381.notMPFSGraph`, `notMPFSTree`, `notMPFSCfg`, `notMPFSTours`:
  the 5-vertex unit-capacity power-of-two star tree and explicit valid Eulerian tour family.

## Main results

* `Papers.arxiv_2508_08381.algorithmC_not_hasMPFS`: proves
  `¬ (algorithmCOfInjective notMPFSCfg (by omega) notMPFSCfg_injective notMPFSTours).HasMPFS`.
-/

public section

namespace Papers.arxiv_2508_08381

/-- 5-vertex star tree (`g₅ = 4` adjacent to `g₁ = 0`, `g₂ = 1`, `g₃ = 2`, `g₄ = 3`)
reconstructed from Section 3 (`main.tex:563-586`, Figure 1). -/
def notMPFSGraph : SimpleGraph (Fin 5) where
  Adj u v := (u = 4 ∧ v ≠ 4) ∨ (v = 4 ∧ u ≠ 4)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private instance instDecidableRelNotMPFSGraph : DecidableRel notMPFSGraph.Adj :=
  fun u v ↦ by
    unfold notMPFSGraph
    dsimp only
    infer_instance

lemma notMPFSGraph_isTree : notMPFSGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have hto4 : ∀ w : Fin 5, notMPFSGraph.Reachable w 4 := by
      intro w
      by_cases hw : w = 4
      · subst hw; exact SimpleGraph.Reachable.refl 4
      · exact SimpleGraph.Adj.reachable (.inr ⟨rfl, hw⟩)
    exact (hto4 u).trans (hto4 v).symm
  · have hcard : Nat.card notMPFSGraph.edgeSet = 4 := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      decide
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Edge exponents of the 5-vertex counterexample tree: weight `1 = 2^0` on `(g₁, g₅) = (0, 4)`
and weight `2 = 2^1` on `(g₂, g₅), (g₃, g₅), (g₄, g₅)`. -/
def notMPFSExp (e : Sym2 (Fin 5)) : ℕ :=
  if e = s((0 : Fin 5), 4) then 0 else 1

/-- Power-of-two tree metric for the Section 3 non-MPFS counterexample. -/
def notMPFSTree : PowerOfTwoTree 5 where
  graph := notMPFSGraph
  isTree := notMPFSGraph_isTree
  exp := notMPFSExp

/-- Unit-capacity garage configuration on `TreeMetricPoint notMPFSTree`. -/
def notMPFSCfg :
    GarageConfig (TreeMetricPoint notMPFSTree.toWeightedTree
      notMPFSTree.toWeightedTree_weight_pos) 5 :=
  treeGarageConfig notMPFSTree (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)

lemma notMPFSCfg_garage (i : Fin 5) : notMPFSCfg.garage i = ⟨i⟩ :=
  treeGarageConfig_garage notMPFSTree (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) i

lemma notMPFSCfg_cap (i : Fin 5) : notMPFSCfg.cap i = 1 :=
  treeGarageConfig_cap notMPFSTree (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) i

lemma notMPFSCfg_injective : Function.Injective notMPFSCfg.garage := by
  intro u v h
  rw [notMPFSCfg_garage, notMPFSCfg_garage] at h
  exact congrArg TreeMetricPoint.val h

private lemma notMPFS_dist_eq (u v : Fin 5) :
    dist (notMPFSCfg.garage u) (notMPFSCfg.garage v) =
      if u = v then 0
      else if s(u, v) = s((0 : Fin 5), 4) then 1
      else if u = 4 ∨ v = 4 then 2
      else if u = 0 ∨ v = 0 then 3
      else 4 := by
  rw [notMPFSCfg_garage, notMPFSCfg_garage]
  change notMPFSTree.toWeightedTree.treeDist u v = _
  by_cases huv : u = v
  · subst huv; simp [WeightedTree.treeDist_self]
  · by_cases hadj : notMPFSGraph.Adj u v
    · rw [notMPFSTree.toWeightedTree.treeDist_adj hadj]
      change notMPFSTree.edgeWeight s(u, v) = _
      rw [PowerOfTwoTree.edgeWeight_eq]
      change (2 : ℝ) ^ notMPFSExp s(u, v) = _
      unfold notMPFSExp
      rcases hadj with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · by_cases hv0 : v = 0
        · subst hv0; simp [Sym2.eq_swap]
        · have hne04 : s((4 : Fin 5), v) ≠ s((0 : Fin 5), 4) := by
            intro h
            have h0 : (0 : Fin 5) ∈ s((4 : Fin 5), v) := by rw [h]; simp
            simp only [Sym2.mem_iff] at h0
            rcases h0 with h0 | h0
            · exact absurd h0 (by decide)
            · exact hv0 h0.symm
          simp [huv, hne04]
      · by_cases hu0 : u = 0
        · subst hu0; simp
        · have hne04 : s(u, (4 : Fin 5)) ≠ s((0 : Fin 5), 4) := by
            intro h
            have h0 : (0 : Fin 5) ∈ s(u, (4 : Fin 5)) := by rw [h]; simp
            simp only [Sym2.mem_iff] at h0
            rcases h0 with h0 | h0
            · exact hu0 h0.symm
            · exact absurd h0 (by decide)
          simp [huv, hne04]
    · have hu4 : u ≠ 4 := fun h ↦ hadj (.inl ⟨h, fun hv ↦ huv (h.trans hv.symm)⟩)
      have hv4 : v ≠ 4 := fun h ↦ hadj (.inr ⟨h, fun hu ↦ huv (hu.trans h.symm)⟩)
      have h1 : notMPFSTree.toWeightedTree.graph.Adj u 4 := .inr ⟨rfl, hu4⟩
      have h2 : notMPFSTree.toWeightedTree.graph.Adj 4 v := .inl ⟨rfl, hv4⟩
      let p : notMPFSTree.toWeightedTree.graph.Walk u v :=
        SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
      have hp : p.IsPath := by
        refine SimpleGraph.Walk.IsPath.cons
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hv4.symm])) ?_
        simp [hu4, huv]
      have hup := (notMPFSTree.toWeightedTree.eq_uniquePath_of_isPath hp).symm
      rw [WeightedTree.treeDist_eq_walkWeight, hup, WeightedTree.walkWeight_cons,
        WeightedTree.walkWeight_cons, WeightedTree.walkWeight_nil, add_zero]
      change notMPFSTree.edgeWeight s(u, 4) + notMPFSTree.edgeWeight s(4, v) = _
      rw [PowerOfTwoTree.edgeWeight_eq, PowerOfTwoTree.edgeWeight_eq]
      change (2 : ℝ) ^ notMPFSExp s(u, 4) + (2 : ℝ) ^ notMPFSExp s(4, v) = _
      have hne04 : s(u, v) ≠ s((0 : Fin 5), 4) := by
        intro h
        have h4 : (4 : Fin 5) ∈ s(u, v) := by rw [h]; simp
        simp only [Sym2.mem_iff] at h4
        rcases h4 with h4 | h4
        · exact hu4 h4.symm
        · exact hv4 h4.symm
      fin_cases u <;> fin_cases v <;>
        simp [notMPFSExp, Sym2.eq_swap] at * <;> norm_num

private lemma notMPFS_minGarageDist :
    minGarageDist notMPFSCfg (by omega) notMPFSCfg_injective = 1 := by
  have hle : minGarageDist notMPFSCfg (by omega) notMPFSCfg_injective ≤ 1 := by
    have h := minGarageDist_le_dist notMPFSCfg (by omega) notMPFSCfg_injective
      (u := 0) (v := 4) (by decide)
    rw [notMPFS_dist_eq] at h
    simpa using h
  have hge : 1 ≤ minGarageDist notMPFSCfg (by omega) notMPFSCfg_injective := by
    apply le_minGarageDist_of_forall_dist notMPFSCfg (by omega) notMPFSCfg_injective le_rfl
    intro u v huv
    rw [notMPFS_dist_eq]
    simp only [huv, ite_false]
    split_ifs <;> norm_num
  exact le_antisymm hle hge

private lemma notMPFS_mstGraph : mstGraph notMPFSCfg (by omega) = notMPFSGraph := by
  classical
  let H := mstGraph notMPFSCfg (by omega)
  have hMST : SimpleGraph.IsMST (⊤ : SimpleGraph (Fin 5)) (garageWeight notMPFSCfg) H :=
    mstGraph_isMST notMPFSCfg (by omega)
  have hHtree : H.IsTree := hMST.1.2
  have hHcard : H.edgeFinset.card = 4 := by
    have := hHtree.card_edgeFinset
    simp only [Fintype.card_fin] at this
    omega
  have hScard : notMPFSGraph.edgeFinset.card = 4 := by decide
  have hw_star : SimpleGraph.edgeWeightSum notMPFSGraph (garageWeight notMPFSCfg) = 7 := by
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hfin : notMPFSGraph.edgeFinset =
        {s((0 : Fin 5), 4), s((1 : Fin 5), 4), s((2 : Fin 5), 4), s((3 : Fin 5), 4)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> decide
    rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [garageWeight_mk, notMPFS_dist_eq]
    have h04 : (0 : Fin 5) ≠ 4 := by decide
    have h14 : (1 : Fin 5) ≠ 4 := by decide
    have h24 : (2 : Fin 5) ≠ 4 := by decide
    have h34 : (3 : Fin 5) ≠ 4 := by decide
    have hs1 : s((1 : Fin 5), 4) ≠ s((0 : Fin 5), 4) := by decide
    have hs2 : s((2 : Fin 5), 4) ≠ s((0 : Fin 5), 4) := by decide
    have hs3 : s((3 : Fin 5), 4) ≠ s((0 : Fin 5), 4) := by decide
    simp only [h04, h14, h24, h34, hs1, hs2, hs3, ite_false, ite_true, or_true]
    norm_num
  have hHle : SimpleGraph.edgeWeightSum H (garageWeight notMPFSCfg) ≤ 7 := by
    rw [← hw_star]
    exact hMST.2 notMPFSGraph ⟨le_top, notMPFSGraph_isTree⟩
  have hsub : H.edgeFinset ⊆ notMPFSGraph.edgeFinset := by
    intro e he
    by_contra hnot
    have he_notdiag : ¬ e.IsDiag := H.not_isDiag_of_mem_edgeSet (H.mem_edgeFinset.mp he)
    have hge3 : (3 : ℝ) ≤ garageWeight notMPFSCfg e := by
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hnot
        have hab : a ≠ b := fun h ↦ by subst h; exact he_notdiag rfl
        have ha4 : a ≠ 4 := fun h ↦ hnot (.inl ⟨h, fun hb ↦ hab (h.trans hb.symm)⟩)
        have hb4 : b ≠ 4 := fun h ↦ hnot (.inr ⟨h, fun ha ↦ hab (ha.trans h.symm)⟩)
        have hne04 : s(a, b) ≠ s((0 : Fin 5), 4) := by
          intro h
          have h4 : (4 : Fin 5) ∈ s(a, b) := by rw [h]; simp
          simp only [Sym2.mem_iff] at h4
          rcases h4 with h4 | h4
          · exact ha4 h4.symm
          · exact hb4 h4.symm
        rw [garageWeight_mk, notMPFS_dist_eq]
        simp only [hab, hne04, ha4, hb4, or_self, ite_false]
        split_ifs <;> norm_num
    have hge1 : ∀ x ∈ H.edgeFinset, (1 : ℝ) ≤ garageWeight notMPFSCfg x := by
      intro x hx
      have hnd := H.not_isDiag_of_mem_edgeSet (H.mem_edgeFinset.mp hx)
      induction x using Sym2.ind with
      | _ a b =>
        rw [garageWeight_mk, notMPFS_dist_eq]
        have hab : a ≠ b := fun h ↦ by subst h; exact hnd rfl
        simp only [hab, ite_false]
        split_ifs <;> norm_num
    have hge2 :
        ∀ x ∈ H.edgeFinset, x ≠ s((0 : Fin 5), 4) → (2 : ℝ) ≤ garageWeight notMPFSCfg x := by
      intro x hx hne04
      have hnd := H.not_isDiag_of_mem_edgeSet (H.mem_edgeFinset.mp hx)
      induction x using Sym2.ind with
      | _ a b =>
        rw [garageWeight_mk, notMPFS_dist_eq]
        have hab : a ≠ b := fun h ↦ by subst h; exact hnd rfl
        simp only [hab, hne04, ite_false]
        split_ifs <;> norm_num
    have hsum_gt : (7 : ℝ) < SimpleGraph.edgeWeightSum H (garageWeight notMPFSCfg) := by
      rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, ← Finset.add_sum_erase _ _ he]
      let rest := H.edgeFinset.erase e
      have hrest_card : rest.card = 3 := by rw [Finset.card_erase_of_mem he, hHcard]
      by_cases h04 : s((0 : Fin 5), 4) ∈ rest
      · rw [← Finset.add_sum_erase _ _ h04]
        let rest2 := rest.erase s((0 : Fin 5), 4)
        have hrest2_card : rest2.card = 2 := by rw [Finset.card_erase_of_mem h04, hrest_card]
        have hsum2 : (4 : ℝ) ≤ ∑ x ∈ rest2, garageWeight notMPFSCfg x := by
          calc
            (4 : ℝ) = ∑ _x ∈ rest2, (2 : ℝ) := by simp [hrest2_card]; norm_num
            _ ≤ ∑ x ∈ rest2, garageWeight notMPFSCfg x :=
              Finset.sum_le_sum fun x hx ↦
                hge2 x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
                  (Finset.ne_of_mem_erase hx)
        have h04_ge : (1 : ℝ) ≤ garageWeight notMPFSCfg s((0 : Fin 5), 4) :=
          hge1 _ (Finset.mem_of_mem_erase h04)
        linarith
      · have hsum1 : (6 : ℝ) ≤ ∑ x ∈ rest, garageWeight notMPFSCfg x := by
          calc
            (6 : ℝ) = ∑ _x ∈ rest, (2 : ℝ) := by simp [hrest_card]; norm_num
            _ ≤ ∑ x ∈ rest, garageWeight notMPFSCfg x :=
              Finset.sum_le_sum fun x hx ↦
                hge2 x (Finset.mem_of_mem_erase hx) (fun h ↦ h04 (h ▸ hx))
        linarith
    linarith
  have heq_fin : H.edgeFinset = notMPFSGraph.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hHcard, hScard])
  ext u v
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, heq_fin,
    SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]

private lemma notMPFS_roundedTree_exp_eq {u v : Fin 5} (hadj : notMPFSGraph.Adj u v) :
    (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).exp s(u, v) =
      notMPFSExp s(u, v) := by
  rw [roundedTree_exp]
  have h1 : ∀ (δ : ℝ) (hδ : 0 < δ), δ = 1 → ∀ x : ℝ,
      ceilPowTwoExp δ x hδ = ceilPowTwoExp 1 x zero_lt_one := by
    rintro _ _ rfl _; rfl
  rw [h1 _ _ notMPFS_minGarageDist, garageWeight_mk, notMPFS_dist_eq]
  fin_cases u <;> fin_cases v
  all_goals
    first
    | exact absurd hadj (by decide)
    | (simp only [notMPFSExp, Sym2.eq_swap];
       first
       | (simp; simpa using ceilPowTwoExp_two_pow 0)
       | (simp; simpa using ceilPowTwoExp_two_pow 1))

private lemma notMPFS_roundedTree_levelGraph (j : ℕ) :
    (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph j =
      notMPFSTree.levelGraph j := by
  ext u v
  rw [PowerOfTwoTree.levelGraph_adj, PowerOfTwoTree.levelGraph_adj, roundedTree_graph,
    notMPFS_mstGraph]
  constructor
  · rintro ⟨hadj, hexp⟩
    refine ⟨hadj, ?_⟩
    rw [notMPFS_roundedTree_exp_eq hadj] at hexp
    exact hexp
  · rintro ⟨hadj, hexp⟩
    refine ⟨hadj, ?_⟩
    rw [notMPFS_roundedTree_exp_eq hadj]
    exact hexp

private lemma notMPFS_roundedTree_maxLevel_ge :
    2 ≤ (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).maxLevel := by
  let T := roundedTree notMPFSCfg (by omega) notMPFSCfg_injective
  have h1 : T.exp s((1 : Fin 5), 4) = 1 := by
    rw [notMPFS_roundedTree_exp_eq (.inr ⟨rfl, by decide⟩)]
    unfold notMPFSExp
    simp [show s((1 : Fin 5), 4) ≠ s((0 : Fin 5), 4) by decide]
  have hle : 1 ≤ T.maxExp := h1 ▸ T.exp_le_maxExp s((1 : Fin 5), 4)
  dsimp only [T] at hle
  rw [PowerOfTwoTree.maxLevel_eq]
  omega

private lemma notMPFS_adj_level1_04 :
    ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 1).Adj 0 4 := by
  rw [notMPFS_roundedTree_levelGraph, PowerOfTwoTree.levelGraph_adj]
  exact ⟨.inr ⟨rfl, by decide⟩, by simp [notMPFSTree, notMPFSExp]⟩

private lemma notMPFS_adj_level2 {u v : Fin 5} (h : notMPFSGraph.Adj u v) :
    ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 2).Adj u v := by
  rw [notMPFS_roundedTree_levelGraph, PowerOfTwoTree.levelGraph_adj]
  refine ⟨h, ?_⟩
  change notMPFSExp s(u, v) < 2
  unfold notMPFSExp
  split_ifs <;> omega

private def notMPFSWalk10 :
    ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 1).Walk 0 0 :=
  SimpleGraph.Walk.cons notMPFS_adj_level1_04
    (SimpleGraph.Walk.cons notMPFS_adj_level1_04.symm SimpleGraph.Walk.nil)

private def notMPFSWalk20 :
    ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 2).Walk 0 0 :=
  SimpleGraph.Walk.cons (v := (4 : Fin 5)) (notMPFS_adj_level2 (.inr ⟨rfl, by decide⟩))
    (SimpleGraph.Walk.cons (v := (3 : Fin 5)) (notMPFS_adj_level2 (.inl ⟨rfl, by decide⟩))
      (SimpleGraph.Walk.cons (v := (4 : Fin 5)) (notMPFS_adj_level2 (.inr ⟨rfl, by decide⟩))
        (SimpleGraph.Walk.cons (v := (2 : Fin 5)) (notMPFS_adj_level2 (.inl ⟨rfl, by decide⟩))
          (SimpleGraph.Walk.cons (v := (4 : Fin 5)) (notMPFS_adj_level2 (.inr ⟨rfl, by decide⟩))
            (SimpleGraph.Walk.cons (v := (1 : Fin 5)) (notMPFS_adj_level2 (.inl ⟨rfl, by decide⟩))
              (SimpleGraph.Walk.cons (v := (4 : Fin 5)) (notMPFS_adj_level2 (.inr ⟨rfl, by decide⟩))
                (SimpleGraph.Walk.cons (v := (0 : Fin 5))
                  (notMPFS_adj_level2 (.inl ⟨rfl, by decide⟩))
                  (SimpleGraph.Walk.nil (u := (0 : Fin 5))))))))))

private def notMPFSWalk22 :
    ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 2).Walk 2 2 :=
  SimpleGraph.Walk.cons (v := (4 : Fin 5)) (notMPFS_adj_level2 (.inr ⟨rfl, by decide⟩))
    (SimpleGraph.Walk.cons (v := (1 : Fin 5)) (notMPFS_adj_level2 (.inl ⟨rfl, by decide⟩))
      (SimpleGraph.Walk.cons (v := (4 : Fin 5)) (notMPFS_adj_level2 (.inr ⟨rfl, by decide⟩))
        (SimpleGraph.Walk.cons (v := (3 : Fin 5)) (notMPFS_adj_level2 (.inl ⟨rfl, by decide⟩))
          (SimpleGraph.Walk.cons (v := (4 : Fin 5)) (notMPFS_adj_level2 (.inr ⟨rfl, by decide⟩))
            (SimpleGraph.Walk.cons (v := (0 : Fin 5)) (notMPFS_adj_level2 (.inl ⟨rfl, by decide⟩))
              (SimpleGraph.Walk.cons (v := (4 : Fin 5)) (notMPFS_adj_level2 (.inr ⟨rfl, by decide⟩))
                (SimpleGraph.Walk.cons (v := (2 : Fin 5))
                  (notMPFS_adj_level2 (.inl ⟨rfl, by decide⟩))
                  (SimpleGraph.Walk.nil (u := (2 : Fin 5))))))))))

private lemma notMPFSWalk20_support :
    notMPFSWalk20.support = [(0 : Fin 5), 4, 3, 4, 2, 4, 1, 4, 0] := by
  rfl

private lemma notMPFSWalk22_support :
    notMPFSWalk22.support = [(2 : Fin 5), 4, 1, 4, 3, 4, 0, 4, 2] := by
  rfl

private lemma notMPFSWalk10_isEulerian :
    IsEulerianTreeTour ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 1)
      0 notMPFSWalk10 := by
  rw [isEulerianTreeTour_iff]
  let G := (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 1
  have hadj_iff : ∀ a b : Fin 5, G.Adj a b ↔ s(a, b) = s((0 : Fin 5), 4) := by
    intro a b
    dsimp only [G]
    rw [notMPFS_roundedTree_levelGraph, PowerOfTwoTree.levelGraph_adj]
    fin_cases a <;> fin_cases b <;> simp [notMPFSTree, notMPFSGraph, notMPFSExp, Sym2.eq_swap]
  have hwalk_stay : ∀ {x y : Fin 5}, G.Walk x y → (x = 0 ∨ x = 4) → (y = 0 ∨ y = 4) := by
    intro x y w hx
    induction w with
    | nil => exact hx
    | @cons a b c hadj _ ih =>
      have h04 := (hadj_iff a b).mp hadj
      have hb : b = 0 ∨ b = 4 := by
        fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
      exact ih hb
  have hreach_iff : ∀ v : Fin 5, G.Reachable 0 v ↔ v = 0 ∨ v = 4 := by
    intro v
    constructor
    · rintro ⟨w⟩; exact hwalk_stay w (.inl rfl)
    · rintro (rfl | rfl)
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable notMPFS_adj_level1_04
  have hedges : notMPFSWalk10.edges = [s((0 : Fin 5), 4), s((4 : Fin 5), 0)] := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [hreach_iff]
    change v = 0 ∨ v = 4 ↔ v ∈ [(0 : Fin 5), 4, 0]
    fin_cases v <;> decide
  · intro e ⟨he, _⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab := (hadj_iff a b).mp (G.mem_edgeSet.mp he)
      rw [hedges, hab]
      decide
  · intro e hnot
    induction e using Sym2.ind with
    | _ a b =>
      have hne : s(a, b) ≠ s((0 : Fin 5), 4) := by
        intro hab
        apply hnot
        refine ⟨G.mem_edgeSet.mpr ((hadj_iff a b).mpr hab), 0, ?_, SimpleGraph.Reachable.refl 0⟩
        rw [hab]; simp
      have hne' : s(a, b) ≠ s((4 : Fin 5), 0) := by simpa [Sym2.eq_swap] using hne
      rw [hedges]
      simp [hne.symm, hne'.symm]

private lemma notMPFSWalk12_isEulerian :
    IsEulerianTreeTour ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 1)
      2 SimpleGraph.Walk.nil := by
  rw [isEulerianTreeTour_iff]
  let G := (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 1
  have hno_adj2 : ∀ v : Fin 5, ¬ G.Adj 2 v := by
    intro v h
    dsimp only [G] at h
    rw [notMPFS_roundedTree_levelGraph, PowerOfTwoTree.levelGraph_adj] at h
    fin_cases v <;> simp [notMPFSTree, notMPFSGraph, notMPFSExp, Sym2.eq_swap] at h
  have hreach2 : ∀ v : Fin 5, G.Reachable 2 v ↔ v = 2 := by
    intro v
    constructor
    · rintro ⟨w⟩
      cases w with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hno_adj2 _)
    · rintro rfl; exact SimpleGraph.Reachable.refl 2
  refine ⟨fun v ↦ by rw [hreach2]; simp, ?_, fun _ _ ↦ by simp⟩
  rintro e ⟨he, u, hue, hru⟩
  have hu2 : u = 2 := (hreach2 u).mp hru
  subst hu2
  induction e using Sym2.ind with
  | _ a b =>
    have hadj := G.mem_edgeSet.mp he
    simp only [Sym2.mem_iff] at hue
    rcases hue with rfl | rfl
    · exact absurd hadj (hno_adj2 b)
    · exact absurd hadj.symm (hno_adj2 a)

private lemma notMPFSWalk20_isEulerian :
    IsEulerianTreeTour ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 2)
      0 notMPFSWalk20 := by
  rw [isEulerianTreeTour_iff]
  have hG :
      (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 2 = notMPFSGraph := by
    ext a b
    rw [notMPFS_roundedTree_levelGraph, PowerOfTwoTree.levelGraph_adj]
    fin_cases a <;> fin_cases b <;> simp [notMPFSTree, notMPFSGraph, notMPFSExp, Sym2.eq_swap]
  have hreach : ∀ v : Fin 5,
      ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 2).Reachable 0 v := by
    intro v; rw [hG]; exact notMPFSGraph_isTree.connected 0 v
  have hedges : notMPFSWalk20.edges =
      [s((0 : Fin 5), 4), s((4 : Fin 5), 3), s((3 : Fin 5), 4), s((4 : Fin 5), 2),
       s((2 : Fin 5), 4), s((4 : Fin 5), 1), s((1 : Fin 5), 4), s((4 : Fin 5), 0)] := rfl
  refine ⟨fun v ↦ ?_, fun e ⟨he, _⟩ ↦ ?_, fun e hnot ↦ ?_⟩
  · rw [notMPFSWalk20_support]
    have hmem : v ∈ [(0 : Fin 5), 4, 3, 4, 2, 4, 1, 4, 0] := by fin_cases v <;> decide
    exact ⟨fun _ ↦ hmem, fun _ ↦ hreach v⟩
  · rw [hG] at he
    rw [hedges]
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : notMPFSGraph.Adj a b := notMPFSGraph.mem_edgeSet.mp he
      fin_cases a <;> fin_cases b <;> simp [notMPFSGraph] at hadj <;> decide
  · rw [hedges]
    induction e using Sym2.ind with
    | _ a b =>
      have hna : ¬ notMPFSGraph.Adj a b := fun hadj ↦
        hnot ⟨by rw [hG]; exact notMPFSGraph.mem_edgeSet.mpr hadj, a, by simp, hreach a⟩
      fin_cases a <;> fin_cases b <;> simp [notMPFSGraph] at hna <;> decide

private lemma notMPFSWalk22_isEulerian :
    IsEulerianTreeTour ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 2)
      2 notMPFSWalk22 := by
  rw [isEulerianTreeTour_iff]
  have hG :
      (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 2 = notMPFSGraph := by
    ext a b
    rw [notMPFS_roundedTree_levelGraph, PowerOfTwoTree.levelGraph_adj]
    fin_cases a <;> fin_cases b <;> simp [notMPFSTree, notMPFSGraph, notMPFSExp, Sym2.eq_swap]
  have hreach : ∀ v : Fin 5,
      ((roundedTree notMPFSCfg (by omega) notMPFSCfg_injective).levelGraph 2).Reachable 2 v := by
    intro v; rw [hG]; exact notMPFSGraph_isTree.connected 2 v
  have hedges : notMPFSWalk22.edges =
      [s((2 : Fin 5), 4), s((4 : Fin 5), 1), s((1 : Fin 5), 4), s((4 : Fin 5), 3),
       s((3 : Fin 5), 4), s((4 : Fin 5), 0), s((0 : Fin 5), 4), s((4 : Fin 5), 2)] := rfl
  refine ⟨fun v ↦ ?_, fun e ⟨he, _⟩ ↦ ?_, fun e hnot ↦ ?_⟩
  · rw [notMPFSWalk22_support]
    have hmem : v ∈ [(2 : Fin 5), 4, 1, 4, 3, 4, 0, 4, 2] := by fin_cases v <;> decide
    exact ⟨fun _ ↦ hmem, fun _ ↦ hreach v⟩
  · rw [hG] at he
    rw [hedges]
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : notMPFSGraph.Adj a b := notMPFSGraph.mem_edgeSet.mp he
      fin_cases a <;> fin_cases b <;> simp [notMPFSGraph] at hadj <;> decide
  · rw [hedges]
    induction e using Sym2.ind with
    | _ a b =>
      have hna : ¬ notMPFSGraph.Adj a b := fun hadj ↦
        hnot ⟨by rw [hG]; exact notMPFSGraph.mem_edgeSet.mpr hadj, a, by simp, hreach a⟩
      fin_cases a <;> fin_cases b <;> simp [notMPFSGraph] at hna <;> decide

/-- Explicit valid `TourFamily` on `roundedTree notMPFSCfg` matching the Section 3 walk ordering:
`W_2(g₁)` visits `g₄ = 3` before `g₂ = 1`, while `W_2(g₃)` visits `g₅ = 4` then `g₂ = 1` before
`g₄ = 3`. -/
noncomputable def notMPFSTours :
    TourFamily (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective) where
  walk j i :=
    if hj1 : j = 1 then
      if hi0 : i = 0 then
        hj1 ▸ hi0 ▸ notMPFSWalk10
      else if hi2 : i = 2 then
        hj1 ▸ hi2 ▸ SimpleGraph.Walk.nil
      else
        (exists_eulerianTreeTour _ (PowerOfTwoTree.levelGraph_isAcyclic _ j) i).choose
    else if hj2 : j = 2 then
      if hi0 : i = 0 then
        hj2 ▸ hi0 ▸ notMPFSWalk20
      else if hi2 : i = 2 then
        hj2 ▸ hi2 ▸ notMPFSWalk22
      else
        (exists_eulerianTreeTour _ (PowerOfTwoTree.levelGraph_isAcyclic _ j) i).choose
    else
      (exists_eulerianTreeTour _ (PowerOfTwoTree.levelGraph_isAcyclic _ j) i).choose
  isEulerian j i := by
    split_ifs with hj1 hi0 hi2 hj2 hi0' hi2'
    · subst hj1 hi0; exact notMPFSWalk10_isEulerian
    · subst hj1 hi2; exact notMPFSWalk12_isEulerian
    · exact (exists_eulerianTreeTour _ (PowerOfTwoTree.levelGraph_isAcyclic _ j) i).choose_spec
    · subst hj2 hi0'; exact notMPFSWalk20_isEulerian
    · subst hj2 hi2'; exact notMPFSWalk22_isEulerian
    · exact (exists_eulerianTreeTour _ (PowerOfTwoTree.levelGraph_isAcyclic _ j) i).choose_spec
    · exact (exists_eulerianTreeTour _ (PowerOfTwoTree.levelGraph_isAcyclic _ j) i).choose_spec

private lemma notMPFS_route0_prefix :
    ∃ rest : List (ℕ × Fin 5),
      carRoute (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective) notMPFSTours 0 =
        [(0, 0), (1, 0), (1, 4), (1, 0), (2, 0), (2, 4), (2, 3), (2, 4), (2, 2), (2, 4),
          (2, 1), (2, 4), (2, 0)] ++ rest := by
  let T := roundedTree notMPFSCfg (by omega) notMPFSCfg_injective
  have hmax : 3 ≤ T.maxLevel + 1 := Nat.succ_le_succ notMPFS_roundedTree_maxLevel_ge
  obtain ⟨rest, hrest⟩ := carRoute_eq_prefix_append T notMPFSTours 0 hmax
  refine ⟨rest, ?_⟩
  rw [hrest, carRoutePrefix_succ, carRoutePrefix_succ, carRoutePrefix_succ, carRoutePrefix_zero,
    List.nil_append, levelSegment_zero, levelSegment_eq, levelSegment_eq]
  have hw1 : notMPFSTours.walk 1 0 = notMPFSWalk10 := rfl
  have hw2 : notMPFSTours.walk 2 0 = notMPFSWalk20 := rfl
  rw [hw1, hw2, notMPFSWalk20_support]
  rfl

private lemma notMPFS_route2_prefix :
    ∃ rest : List (ℕ × Fin 5),
      carRoute (roundedTree notMPFSCfg (by omega) notMPFSCfg_injective) notMPFSTours 2 =
        [(0, 2), (1, 2), (2, 2), (2, 4), (2, 1), (2, 4), (2, 3), (2, 4), (2, 0), (2, 4),
          (2, 2)] ++ rest := by
  let T := roundedTree notMPFSCfg (by omega) notMPFSCfg_injective
  have hmax : 3 ≤ T.maxLevel + 1 := Nat.succ_le_succ notMPFS_roundedTree_maxLevel_ge
  obtain ⟨rest, hrest⟩ := carRoute_eq_prefix_append T notMPFSTours 2 hmax
  refine ⟨rest, ?_⟩
  rw [hrest, carRoutePrefix_succ, carRoutePrefix_succ, carRoutePrefix_succ, carRoutePrefix_zero,
    List.nil_append, levelSegment_zero, levelSegment_eq, levelSegment_eq]
  have hw1 : notMPFSTours.walk 1 2 = SimpleGraph.Walk.nil := rfl
  have hw2 : notMPFSTours.walk 2 2 = notMPFSWalk22 := rfl
  rw [hw1, hw2, notMPFSWalk22_support]
  rfl

private lemma stepCarAux_unit_cont {m t : ℕ} (T : PowerOfTwoTree m) (tours : TourFamily T)
    (a : Fin (t + 1) → Fin m) (fuel' : ℕ) (pos : Fin (t + 1) → ℕ) (act v : Fin (t + 1))
    (hP_eq : parkedIn T tours a pos act (carGar T tours a pos act) = {v})
    (hlvl : carLvl T tours a pos v ≤ carLvl T tours a pos act) :
    let pos' := Function.update pos act (pos act + 1)
    let res := stepCarAux T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a fuel' pos' act
    stepCarAux T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a (fuel' + 1) pos act =
      ⟨res.pos, (act, carGar T tours a pos' act) :: res.moves, res.parkedGar⟩ := by
  have hcard : (parkedIn T tours a pos act (carGar T tours a pos act)).card = 1 := by
    rw [hP_eq, Finset.card_singleton]
  have hfull : ¬ (parkedIn T tours a pos act (carGar T tours a pos act)).card < 1 := by omega
  have hP : (parkedIn T tours a pos act (carGar T tours a pos act)).Nonempty := by
    rw [hP_eq]; exact Finset.singleton_nonempty v
  have hmax : maxLevelCar (carLvl T tours a pos)
      (parkedIn T tours a pos act (carGar T tours a pos act)) hP = v := by
    have hmem : maxLevelCar (carLvl T tours a pos)
        (parkedIn T tours a pos act (carGar T tours a pos act)) hP ∈ ({v} : Finset _) :=
      hP_eq ▸ maxLevelCar_mem (carLvl T tours a pos) _ hP
    exact Finset.mem_singleton.mp hmem
  have hjb : ¬ carLvl T tours a pos act < carLvl T tours a pos
      (maxLevelCar (carLvl T tours a pos)
        (parkedIn T tours a pos act (carGar T tours a pos act)) hP) := by
    rw [hmax]; omega
  exact stepCarAux_succ_cont T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a fuel' pos act hfull hP hjb

private lemma stepCarAux_unit_eject {m t : ℕ} (T : PowerOfTwoTree m) (tours : TourFamily T)
    (a : Fin (t + 1) → Fin m) (fuel' : ℕ) (pos : Fin (t + 1) → ℕ) (act v : Fin (t + 1))
    (hP_eq : parkedIn T tours a pos act (carGar T tours a pos act) = {v})
    (hlvl : carLvl T tours a pos act < carLvl T tours a pos v) :
    let pos' := Function.update pos v (pos v + 1)
    let res := stepCarAux T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a fuel' pos' v
    stepCarAux T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a (fuel' + 1) pos act =
      ⟨res.pos, (v, carGar T tours a pos' v) :: res.moves, res.parkedGar⟩ := by
  have hcard : (parkedIn T tours a pos act (carGar T tours a pos act)).card = 1 := by
    rw [hP_eq, Finset.card_singleton]
  have hfull : ¬ (parkedIn T tours a pos act (carGar T tours a pos act)).card < 1 := by omega
  have hP : (parkedIn T tours a pos act (carGar T tours a pos act)).Nonempty := by
    rw [hP_eq]; exact Finset.singleton_nonempty v
  have hmax : maxLevelCar (carLvl T tours a pos)
      (parkedIn T tours a pos act (carGar T tours a pos act)) hP = v := by
    have hmem : maxLevelCar (carLvl T tours a pos)
        (parkedIn T tours a pos act (carGar T tours a pos act)) hP ∈ ({v} : Finset _) :=
      hP_eq ▸ maxLevelCar_mem (carLvl T tours a pos) _ hP
    exact Finset.mem_singleton.mp hmem
  have hjb : carLvl T tours a pos act < carLvl T tours a pos
      (maxLevelCar (carLvl T tours a pos)
        (parkedIn T tours a pos act (carGar T tours a pos act)) hP) := by
    rw [hmax]; exact hlvl
  have hstep := stepCarAux_succ_eject T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a fuel' pos act
    hfull hP hjb
  simpa only [hmax] using hstep

private lemma stepCarAux_unit_park {m t : ℕ} (T : PowerOfTwoTree m) (tours : TourFamily T)
    (a : Fin (t + 1) → Fin m) (fuel : ℕ) (pos : Fin (t + 1) → ℕ) (act : Fin (t + 1))
    (hP_eq : parkedIn T tours a pos act (carGar T tours a pos act) = ∅) :
    stepCarAux T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a fuel pos act =
      ⟨pos, [], carGar T tours a pos act⟩ := by
  apply stepCarAux_of_lt
  rw [hP_eq, Finset.card_empty]
  exact Nat.one_pos

/-- **Section 3 non-MPFS separation** (`main.tex:563-586`, Figure 1): on the 5-vertex unit-capacity
power-of-two star tree `notMPFSCfg` with Eulerian tour family `notMPFSTours`, Algorithm `C` does
not have the Most Preferred Free Servers (MPFS) property: prefixes `[g₁, g₃, g₅]` and
`[g₁, g₃, g₃]` leave the exact same set `{g₂, g₄}` of unfull garages, yet Algorithm `C` assigns a
fourth car arriving at `g₁` to `g₄` after `[g₁, g₃, g₅]` and to `g₂` after `[g₁, g₃, g₃]`. -/
theorem algorithmC_not_hasMPFS :
    ¬ (algorithmCOfInjective notMPFSCfg (by omega) notMPFSCfg_injective notMPFSTours).HasMPFS := by
  let T := roundedTree notMPFSCfg (by omega) notMPFSCfg_injective
  let tours := notMPFSTours
  let algC := algorithmCOfInjective notMPFSCfg (by omega) notMPFSCfg_injective tours
  let cap : Fin 5 → ℕ := fun _ ↦ 1
  let hcap : ∀ i : Fin 5, 0 < cap i := fun _ ↦ Nat.one_pos
  let p (i : Fin 5) : TreeMetricPoint notMPFSTree.toWeightedTree
      notMPFSTree.toWeightedTree_weight_pos := ⟨i⟩
  have hng : ∀ i : Fin 5, nearestGarage notMPFSCfg (by omega) (p i) = i := fun i ↦ by
    have h := nearestGarage_garage_of_injective notMPFSCfg (by omega) notMPFSCfg_injective i
    rwa [notMPFSCfg_garage] at h
  obtain ⟨rest0, hroute0⟩ := notMPFS_route0_prefix
  obtain ⟨rest2, hroute2⟩ := notMPFS_route2_prefix
  let pref0 : List (ℕ × Fin 5) :=
    [(0, 0), (1, 0), (1, 4), (1, 0), (2, 0), (2, 4), (2, 3), (2, 4),
      (2, 2), (2, 4), (2, 1), (2, 4), (2, 0)]
  let pref2 : List (ℕ × Fin 5) :=
    [(0, 2), (1, 2), (2, 2), (2, 4), (2, 1), (2, 4), (2, 3), (2, 4),
      (2, 0), (2, 4), (2, 2)]
  have hlen0 : 13 ≤ (carRoute T tours 0).length := by rw [hroute0]; simp
  have hlen2 : 11 ≤ (carRoute T tours 2).length := by rw [hroute2]; simp
  have hent0 : ∀ k (hk : k < 13), (carRoute T tours 0)[k]'(by omega) = pref0[k]'hk := by
    intro k hk
    have h0 : carRoute T tours 0 = pref0 ++ rest0 := hroute0
    have hget :
        (carRoute T tours 0)[k]'(by omega) = (pref0 ++ rest0)[k]'(by simp [pref0]; omega) := by
      congr 1
    exact hget.trans (List.getElem_append_left hk)
  have hent2 : ∀ k (hk : k < 11), (carRoute T tours 2)[k]'(by omega) = pref2[k]'hk := by
    intro k hk
    have h2 : carRoute T tours 2 = pref2 ++ rest2 := hroute2
    have hget :
        (carRoute T tours 2)[k]'(by omega) = (pref2 ++ rest2)[k]'(by simp [pref2]; omega) := by
      congr 1
    exact hget.trans (List.getElem_append_left hk)
  have hce0 : ∀ {n : ℕ} (a : Fin n → Fin 5) (pos : Fin n → ℕ) (u : Fin n) (k : ℕ) (hk : k < 13),
      a u = 0 → pos u = k → carEntry T tours a pos u = pref0[k]'hk := by
    intro n a pos u k hk ha hp
    have hlt : pos u < (carRoute T tours (a u)).length := by rw [ha, hp]; omega
    rw [carEntry_of_lt T tours a pos u hlt]
    have heq : (carRoute T tours (a u))[pos u]'hlt = (carRoute T tours 0)[k]'(by omega) := by
      congr 1
      exact congrArg (carRoute T tours) ha
    rw [heq, hent0 k hk]
  have hce2 : ∀ {n : ℕ} (a : Fin n → Fin 5) (pos : Fin n → ℕ) (u : Fin n) (k : ℕ) (hk : k < 11),
      a u = 2 → pos u = k → carEntry T tours a pos u = pref2[k]'hk := by
    intro n a pos u k hk ha hp
    have hlt : pos u < (carRoute T tours (a u)).length := by rw [ha, hp]; omega
    rw [carEntry_of_lt T tours a pos u hlt]
    have heq : (carRoute T tours (a u))[pos u]'hlt = (carRoute T tours 2)[k]'(by omega) := by
      congr 1
      exact congrArg (carRoute T tours) ha
    rw [heq, hent2 k hk]
  -- Evaluate `runAlgA` on `[0]`, `[0, 2]`, `[0, 2, 4]`, and `[0, 2, 2]`.
  have hrun0 : runAlgA T tours cap hcap [0] = fun _ ↦ 0 := by
    have h := runAlgA_concat_eq_stepCar T tours cap hcap [] 0
    funext x
    have hx : runAlgA T tours cap hcap [0] x =
        (runAlgA T tours cap hcap ([] ++ [0]) ∘
          Fin.cast (by simp : ([] : List (Fin 5)).length + 1 = ([] ++ [0]).length))
          (Fin.cast (by simp : ([0] : List (Fin 5)).length = ([] : List (Fin 5)).length + 1) x) :=
      rfl
    rw [hx, congrFun h _, stepCar_eq_stepCarAux]
    let a : Fin 1 → Fin 5 := Fin.snoc ([] : List (Fin 5)).get 0
    let pos0 : Fin 1 → ℕ := Fin.snoc (runAlgA T tours cap hcap []) 0
    have hP : parkedIn T tours a pos0 (Fin.last 0) (carGar T tours a pos0 (Fin.last 0)) = ∅ := by
      ext u; fin_cases u; simp [mem_parkedIn]
    change (stepCarAux T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a (stepFuel T tours a) pos0
      (Fin.last 0)).pos _ = 0
    rw [stepCarAux_unit_park T tours a _ pos0 (Fin.last 0) hP]
    fin_cases x; rfl
  have hrun02 : runAlgA T tours cap hcap [0, 2] = fun _ ↦ 0 := by
    have h := runAlgA_concat_eq_stepCar T tours cap hcap [0] 2
    funext x
    have hx : runAlgA T tours cap hcap [0, 2] x =
        (runAlgA T tours cap hcap ([0] ++ [2]) ∘
          Fin.cast (by simp : ([0] : List (Fin 5)).length + 1 = ([0] ++ [2]).length))
          (Fin.cast (by simp : ([0, 2] : List (Fin 5)).length = ([0] : List (Fin 5)).length + 1)
            x) :=
      rfl
    rw [hx, congrFun h _, stepCar_eq_stepCarAux]
    let a : Fin 2 → Fin 5 := Fin.snoc ([0] : List (Fin 5)).get 2
    let pos0 : Fin 2 → ℕ := Fin.snoc (runAlgA T tours cap hcap [0]) 0
    have hpos0 : pos0 = fun _ ↦ 0 := by
      funext u
      dsimp only [pos0]
      rw [hrun0]
      fin_cases u <;> rfl
    have hgar0 : carGar T tours a pos0 0 = 0 := by
      rw [carGar_eq_snd, carEntry_zero T tours a pos0 0 (by rw [hpos0])]; rfl
    have hgar1 : carGar T tours a pos0 1 = 2 := by
      rw [carGar_eq_snd, carEntry_zero T tours a pos0 1 (by rw [hpos0])]; rfl
    have hP : parkedIn T tours a pos0 (Fin.last 1) (carGar T tours a pos0 (Fin.last 1)) = ∅ := by
      ext u
      rw [mem_parkedIn]
      fin_cases u
      · simp [hgar0, hgar1]
      · simp
    change (stepCarAux T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a (stepFuel T tours a) pos0
      (Fin.last 1)).pos _ = 0
    rw [stepCarAux_unit_park T tours a _ pos0 (Fin.last 1) hP]
    change pos0 _ = 0
    rw [hpos0]
  have hrun024 : runAlgA T tours cap hcap [0, 2, 4] = fun _ ↦ 0 := by
    have h := runAlgA_concat_eq_stepCar T tours cap hcap [0, 2] 4
    funext x
    have hx : runAlgA T tours cap hcap [0, 2, 4] x =
        (runAlgA T tours cap hcap ([0, 2] ++ [4]) ∘
          Fin.cast (by simp : ([0, 2] : List (Fin 5)).length + 1 = ([0, 2] ++ [4]).length))
          (Fin.cast (by simp : ([0, 2, 4] : List (Fin 5)).length =
            ([0, 2] : List (Fin 5)).length + 1) x) :=
      rfl
    rw [hx, congrFun h _, stepCar_eq_stepCarAux]
    let a : Fin 3 → Fin 5 := Fin.snoc ([0, 2] : List (Fin 5)).get 4
    let pos0 : Fin 3 → ℕ := Fin.snoc (runAlgA T tours cap hcap [0, 2]) 0
    have hpos0 : pos0 = fun _ ↦ 0 := by
      funext u
      dsimp only [pos0]
      rw [hrun02]
      fin_cases u <;> rfl
    have hgar0 : carGar T tours a pos0 0 = 0 := by
      rw [carGar_eq_snd, carEntry_zero T tours a pos0 0 (by rw [hpos0])]; rfl
    have hgar1 : carGar T tours a pos0 1 = 2 := by
      rw [carGar_eq_snd, carEntry_zero T tours a pos0 1 (by rw [hpos0])]; rfl
    have hgar2 : carGar T tours a pos0 2 = 4 := by
      rw [carGar_eq_snd, carEntry_zero T tours a pos0 2 (by rw [hpos0])]; rfl
    have hP : parkedIn T tours a pos0 (Fin.last 2) (carGar T tours a pos0 (Fin.last 2)) = ∅ := by
      ext u
      rw [mem_parkedIn]
      fin_cases u
      · simp [hgar0, hgar2]
      · simp [hgar1, hgar2]
      · simp
    change (stepCarAux T tours (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) a (stepFuel T tours a) pos0
      (Fin.last 2)).pos _ = 0
    rw [stepCarAux_unit_park T tours a _ pos0 (Fin.last 2) hP]
    change pos0 _ = 0
    rw [hpos0]
  have hrun022 : runAlgA T tours cap hcap [0, 2, 2] = ![0, 0, 3] := by
    have h := runAlgA_concat_eq_stepCar T tours cap hcap [0, 2] 2
    let a : Fin 3 → Fin 5 := Fin.snoc ([0, 2] : List (Fin 5)).get 2
    have ha0 : a 0 = 0 := rfl
    have ha1 : a 1 = 2 := rfl
    have ha2 : a 2 = 2 := rfl
    let pos0 : Fin 3 → ℕ := Fin.snoc (runAlgA T tours cap hcap [0, 2]) 0
    have hpos0 : pos0 = ![0, 0, 0] := by
      funext u
      dsimp only [pos0]
      rw [hrun02]
      fin_cases u <;> rfl
    have hfuel : 3 ≤ stepFuel T tours a := by
      rw [stepFuel_eq_sum]
      calc
        3 ≤ (carRoute T tours (a 2)).length := by rw [ha2]; omega
        _ ≤ ∑ u : Fin 3, (carRoute T tours (a u)).length :=
          Finset.single_le_sum (f := fun u : Fin 3 ↦ (carRoute T tours (a u)).length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (2 : Fin 3))
    obtain ⟨f, hf⟩ : ∃ f, stepFuel T tours a = f + 3 := ⟨stepFuel T tours a - 3, by omega⟩
    have hstep_val : (stepCar T tours cap hcap a (runAlgA T tours cap hcap [0, 2])).pos =
        ![0, 0, 3] := by
      rw [stepCar_eq_stepCarAux, hf]
      change (stepCarAux T tours cap hcap a (f + 3) pos0 2).pos = ![0, 0, 3]
      rw [hpos0]
      have hmk_gar0 : ∀ k, carGar T tours a ![0, 0, k] 0 = 0 := fun k ↦ by
        rw [carGar_eq_snd, carEntry_zero T tours a ![0, 0, k] 0 rfl, ha0]
      have hmk_gar1 : ∀ k, carGar T tours a ![0, 0, k] 1 = 2 := fun k ↦ by
        rw [carGar_eq_snd, carEntry_zero T tours a ![0, 0, k] 1 rfl, ha1]
      have hmk_lvl1 : ∀ k, carLvl T tours a ![0, 0, k] 1 = 0 := fun k ↦ by
        rw [carLvl_eq_fst, carEntry_zero T tours a ![0, 0, k] 1 rfl]
      have hupd : ∀ k : ℕ,
          Function.update (![0, 0, k] : Fin 3 → ℕ) 2 ((![0, 0, k] : Fin 3 → ℕ) 2 + 1) =
            ![0, 0, k + 1] := by
        intro k; funext u; fin_cases u <;> rfl
      have hs0 : (stepCarAux T tours cap hcap a (f + 3) ![0, 0, 0] 2).pos =
          (stepCarAux T tours cap hcap a (f + 2) ![0, 0, 1] 2).pos := by
        have hg2 : carGar T tours a ![0, 0, 0] 2 = 2 := by
          rw [carGar_eq_snd, hce2 a ![0, 0, 0] 2 0 (by omega) ha2 rfl]; rfl
        have hP : parkedIn T tours a ![0, 0, 0] 2 (carGar T tours a ![0, 0, 0] 2) = {1} := by
          ext u; rw [mem_parkedIn, hg2, Finset.mem_singleton]
          fin_cases u <;> simp [hmk_gar0, hmk_gar1]
        have hs := stepCarAux_unit_cont T tours a (f + 2) ![0, 0, 0] 2 1 hP
          (by rw [hmk_lvl1]; exact Nat.zero_le _)
        simpa only [hupd] using congrArg StepCarOut.pos hs
      have hs1 : (stepCarAux T tours cap hcap a (f + 2) ![0, 0, 1] 2).pos =
          (stepCarAux T tours cap hcap a (f + 1) ![0, 0, 2] 2).pos := by
        have hg2 : carGar T tours a ![0, 0, 1] 2 = 2 := by
          rw [carGar_eq_snd, hce2 a ![0, 0, 1] 2 1 (by omega) ha2 rfl]; rfl
        have hP : parkedIn T tours a ![0, 0, 1] 2 (carGar T tours a ![0, 0, 1] 2) = {1} := by
          ext u; rw [mem_parkedIn, hg2, Finset.mem_singleton]
          fin_cases u <;> simp [hmk_gar0, hmk_gar1]
        have hs := stepCarAux_unit_cont T tours a (f + 1) ![0, 0, 1] 2 1 hP
          (by rw [hmk_lvl1]; exact Nat.zero_le _)
        simpa only [hupd] using congrArg StepCarOut.pos hs
      have hs2 : (stepCarAux T tours cap hcap a (f + 1) ![0, 0, 2] 2).pos =
          (stepCarAux T tours cap hcap a f ![0, 0, 3] 2).pos := by
        have hg2 : carGar T tours a ![0, 0, 2] 2 = 2 := by
          rw [carGar_eq_snd, hce2 a ![0, 0, 2] 2 2 (by omega) ha2 rfl]; rfl
        have hP : parkedIn T tours a ![0, 0, 2] 2 (carGar T tours a ![0, 0, 2] 2) = {1} := by
          ext u; rw [mem_parkedIn, hg2, Finset.mem_singleton]
          fin_cases u <;> simp [hmk_gar0, hmk_gar1]
        have hs := stepCarAux_unit_cont T tours a f ![0, 0, 2] 2 1 hP
          (by rw [hmk_lvl1]; exact Nat.zero_le _)
        simpa only [hupd] using congrArg StepCarOut.pos hs
      have hs3 : (stepCarAux T tours cap hcap a f ![0, 0, 3] 2).pos = ![0, 0, 3] := by
        have hg2 : carGar T tours a ![0, 0, 3] 2 = 4 := by
          rw [carGar_eq_snd, hce2 a ![0, 0, 3] 2 3 (by omega) ha2 rfl]; rfl
        have hP : parkedIn T tours a ![0, 0, 3] 2 (carGar T tours a ![0, 0, 3] 2) = ∅ := by
          ext u; rw [mem_parkedIn, hg2]
          fin_cases u <;> simp [hmk_gar0, hmk_gar1]
        rw [stepCarAux_unit_park T tours a f ![0, 0, 3] 2 hP]
      rw [hs0, hs1, hs2, hs3]
    funext x
    have hx : runAlgA T tours cap hcap [0, 2, 2] x =
        (runAlgA T tours cap hcap ([0, 2] ++ [2]) ∘
          Fin.cast (by simp : ([0, 2] : List (Fin 5)).length + 1 = ([0, 2] ++ [2]).length))
          (Fin.cast (by simp : ([0, 2, 2] : List (Fin 5)).length =
            ([0, 2] : List (Fin 5)).length + 1) x) :=
      rfl
    rw [hx, congrFun h _, hstep_val]
    rfl
  -- Two prefixes `prev₁ = [p 0, p 2, p 4]` and `prev₂ = [p 0, p 2, p 2]`.
  let prev₁ := [p 0, p 2, p 4]
  let prev₂ := [p 0, p 2, p 2]
  have hmap₁ : prev₁.map (nearestGarage notMPFSCfg (by omega)) = [0, 2, 4] := by
    simp [prev₁, hng]
  have hmap₂ : prev₂.map (nearestGarage notMPFSCfg (by omega)) = [0, 2, 2] := by
    simp [prev₂, hng]
  have htot5 : notMPFSCfg.totalCap = 5 := by
    simp [GarageConfig.totalCap_eq_sum, notMPFSCfg_cap]
  have hlen₁ : prev₁.length < notMPFSCfg.totalCap := by rw [htot5]; simp [prev₁]
  have hlen₂ : prev₂.length < notMPFSCfg.totalCap := by rw [htot5]; simp [prev₂]
  have hcap_eq : notMPFSCfg.cap = cap := funext notMPFSCfg_cap
  -- Both prefixes yield identical `unfullGarages` (namely `{1, 3}`).
  have hunfull : algC.unfullGarages prev₁ = algC.unfullGarages prev₂ := by
    ext g
    rw [OnlineTransportationAlg.mem_unfullGarages_iff,
      OnlineTransportationAlg.mem_unfullGarages_iff,
      algorithmCOfInjective_occupancy_eq notMPFSCfg (by omega) notMPFSCfg_injective tours
        prev₁ (le_of_lt hlen₁) g,
      algorithmCOfInjective_occupancy_eq notMPFSCfg (by omega) notMPFSCfg_injective tours
        prev₂ (le_of_lt hlen₂) g,
      algorithmBOfInjective_finalAssign, algorithmBOfInjective_finalAssign]
    have hocc_eq : ∀ (l : List (TreeMetricPoint notMPFSTree.toWeightedTree
        notMPFSTree.toWeightedTree_weight_pos)) (l' : List (Fin 5))
        (hl : l.map (nearestGarage notMPFSCfg (by omega)) = l'),
        assignedCount (algAAssign T tours notMPFSCfg.cap notMPFSCfg.cap_pos
          (l.map (nearestGarage notMPFSCfg (by omega))) ∘
          Fin.cast (by simp : l.length = (l.map (nearestGarage notMPFSCfg (by omega))).length)) g =
        assignedCount (algAAssign T tours cap hcap l') g := by
      intro l l' hl
      have hc := assignedCount_comp_cast
        (by simp : l.length = (l.map (nearestGarage notMPFSCfg (by omega))).length)
        (algAAssign T tours notMPFSCfg.cap notMPFSCfg.cap_pos
          (l.map (nearestGarage notMPFSCfg (by omega)))) g
      change assignedCount (fun t ↦ algAAssign T tours notMPFSCfg.cap notMPFSCfg.cap_pos
        (l.map (nearestGarage notMPFSCfg (by omega)))
        (Fin.cast (by simp : l.length = (l.map (nearestGarage notMPFSCfg (by omega))).length) t))
        g = _
      rw [hc]
      cases hl
      have hcap_rew : ∀ (c₁ c₂ : Fin 5 → ℕ) (hc₁ : ∀ i, 0 < c₁ i) (hc₂ : ∀ i, 0 < c₂ i),
          c₁ = c₂ →
          assignedCount
            (algAAssign T tours c₁ hc₁ (l.map (nearestGarage notMPFSCfg (by omega)))) g =
          assignedCount
            (algAAssign T tours c₂ hc₂ (l.map (nearestGarage notMPFSCfg (by omega)))) g := by
        rintro _ _ _ _ rfl; rfl
      exact hcap_rew notMPFSCfg.cap cap notMPFSCfg.cap_pos hcap hcap_eq
    rw [hocc_eq prev₁ [0, 2, 4] hmap₁, hocc_eq prev₂ [0, 2, 2] hmap₂]
    have hAsg₁ : algAAssign T tours cap hcap [0, 2, 4] = ![0, 2, 4] := by
      funext u
      rw [algAAssign_eq, hrun024, carGar_eq_snd, carEntry_zero T tours _ _ u rfl]
      fin_cases u <;> rfl
    have hAsg₂ : algAAssign T tours cap hcap [0, 2, 2] = ![0, 2, 4] := by
      funext u
      rw [algAAssign_eq, hrun022]
      fin_cases u
      · rw [carGar_eq_snd, carEntry_zero T tours _ _ _ rfl]; rfl
      · rw [carGar_eq_snd, carEntry_zero T tours _ _ _ rfl]; rfl
      · rw [carGar_eq_snd, hce2 _ _ _ 3 (by omega) rfl rfl]; rfl
    rw [hAsg₁, hAsg₂]
  have hstep_cap_rew : ∀ (c₁ c₂ : Fin 5 → ℕ) (hc₁ : ∀ i, 0 < c₁ i) (hc₂ : ∀ i, 0 < c₂ i)
      (a : Fin 4 → Fin 5) (l : List (Fin 5)) (h3 : 3 = l.length),
      c₁ = c₂ →
      (stepCar T tours c₁ hc₁ a (runAlgA T tours c₁ hc₁ l ∘ Fin.cast h3)).parkedGar =
      (stepCar T tours c₂ hc₂ a (runAlgA T tours c₂ hc₂ l ∘ Fin.cast h3)).parkedGar := by
    rintro _ _ _ _ _ _ _ rfl; rfl
  -- Compute `algC.choose prev₁ (p 0) = 3`.
  have hchoose₁ : algC.choose prev₁ (p 0) = 3 := by
    rw [algorithmCOfInjective_choose, algorithmBOfInjectiveStepGar_eq]
    rw [hstep_cap_rew notMPFSCfg.cap cap notMPFSCfg.cap_pos hcap _ _ _ hcap_eq]
    let a₁ : Fin 4 → Fin 5 := Fin.snoc (α := fun _ ↦ Fin 5)
      (fun t : Fin 3 ↦ nearestGarage notMPFSCfg (by omega) (prev₁.get t))
      (nearestGarage notMPFSCfg (by omega) (p 0))
    have ha₁_eq : a₁ = ![0, 2, 4, 0] := by
      funext u
      have hp_get : (fun t : Fin 3 ↦ nearestGarage notMPFSCfg (by omega) (prev₁.get t)) =
          ![0, 2, 4] := by
        funext t; fin_cases t <;> simp [prev₁, hng]
      dsimp only [a₁]
      rw [hp_get, hng 0]
      fin_cases u <;> rfl
    let pp₁ : Fin 3 → ℕ :=
      runAlgA T tours cap hcap (prev₁.map (nearestGarage notMPFSCfg (by omega))) ∘
        Fin.cast (by simp [prev₁] : 3 = (prev₁.map (nearestGarage notMPFSCfg (by omega))).length)
    have hpp₁_eq : pp₁ = ![0, 0, 0] := by
      funext u
      have hcast : ∀ {l₁ l₂ : List (Fin 5)} (hl : l₁ = l₂) (i : Fin 3) (h₁ : 3 = l₁.length)
          (h₂ : 3 = l₂.length),
          runAlgA T tours cap hcap l₁ (Fin.cast h₁ i) =
            runAlgA T tours cap hcap l₂ (Fin.cast h₂ i) := by
        rintro _ _ rfl _ _ _; rfl
      change runAlgA T tours cap hcap (prev₁.map (nearestGarage notMPFSCfg (by omega)))
        (Fin.cast _ u) = _
      rw [hcast hmap₁ u _ rfl, hrun024]
      fin_cases u <;> rfl
    change (stepCar T tours cap hcap a₁ pp₁).parkedGar = 3
    rw [ha₁_eq, hpp₁_eq, stepCar_eq_stepCarAux]
    have hsnoc : Fin.snoc (α := fun _ ↦ ℕ) (![0, 0, 0] : Fin 3 → ℕ) 0 = ![0, 0, 0, 0] := by
      funext u; refine Fin.lastCases ?_ ?_ u
      · simp
      · intro s; fin_cases s <;> simp
    rw [hsnoc]
    have hfuel : 6 ≤ stepFuel T tours ![0, 2, 4, 0] := by
      rw [stepFuel_eq_sum]
      calc
        6 ≤ (carRoute T tours (![0, 2, 4, 0] (3 : Fin 4))).length := by
          change 6 ≤ (carRoute T tours 0).length; omega
        _ ≤ ∑ u : Fin 4, (carRoute T tours (![0, 2, 4, 0] u)).length :=
          Finset.single_le_sum (f := fun u : Fin 4 ↦ (carRoute T tours (![0, 2, 4, 0] u)).length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (3 : Fin 4))
    obtain ⟨f, hf⟩ : ∃ f, stepFuel T tours ![0, 2, 4, 0] = f + 6 :=
      ⟨stepFuel T tours ![0, 2, 4, 0] - 6, by omega⟩
    rw [hf]
    change (stepCarAux T tours cap hcap ![0, 2, 4, 0] (f + 6) ![0, 0, 0, 0] 3).parkedGar = 3
    have hg0 : ∀ k, carGar T tours ![0, 2, 4, 0] ![0, 0, 0, k] 0 = 0 := fun k ↦ by
      rw [carGar_eq_snd, carEntry_zero T tours _ _ 0 rfl]; rfl
    have hg1 : ∀ k, carGar T tours ![0, 2, 4, 0] ![0, 0, 0, k] 1 = 2 := fun k ↦ by
      rw [carGar_eq_snd, carEntry_zero T tours _ _ 1 rfl]; rfl
    have hg2 : ∀ k, carGar T tours ![0, 2, 4, 0] ![0, 0, 0, k] 2 = 4 := fun k ↦ by
      rw [carGar_eq_snd, carEntry_zero T tours _ _ 2 rfl]; rfl
    have hl0 : ∀ k, carLvl T tours ![0, 2, 4, 0] ![0, 0, 0, k] 0 = 0 := fun k ↦ by
      rw [carLvl_eq_fst, carEntry_zero T tours _ _ 0 rfl]
    have hl2 : ∀ k, carLvl T tours ![0, 2, 4, 0] ![0, 0, 0, k] 2 = 0 := fun k ↦ by
      rw [carLvl_eq_fst, carEntry_zero T tours _ _ 2 rfl]
    have hupd : ∀ k : ℕ,
        Function.update (![0, 0, 0, k] : Fin 4 → ℕ) 3 ((![0, 0, 0, k] : Fin 4 → ℕ) 3 + 1) =
          ![0, 0, 0, k + 1] := by
      intro k; funext u; fin_cases u <;> rfl
    have hcont : ∀ (k : ℕ) (f' : ℕ) (v : Fin 4) (g₀ : Fin 5),
        carGar T tours ![0, 2, 4, 0] ![0, 0, 0, k] 3 = g₀ →
        parkedIn T tours ![0, 2, 4, 0] ![0, 0, 0, k] 3 g₀ = {v} →
        carLvl T tours ![0, 2, 4, 0] ![0, 0, 0, k] v = 0 →
        (stepCarAux T tours cap hcap ![0, 2, 4, 0] (f' + 1) ![0, 0, 0, k] 3).parkedGar =
        (stepCarAux T tours cap hcap ![0, 2, 4, 0] f' ![0, 0, 0, k + 1] 3).parkedGar := by
      intro k f' v g₀ hg3 hP hlv
      have hs := stepCarAux_unit_cont T tours ![0, 2, 4, 0] f' ![0, 0, 0, k] 3 v
        (by rw [hg3]; exact hP) (by rw [hlv]; exact Nat.zero_le _)
      simpa only [hupd] using congrArg StepCarOut.parkedGar hs
    have hP0 : ∀ k, parkedIn T tours ![0, 2, 4, 0] ![0, 0, 0, k] 3 0 = {0} := fun k ↦ by
      ext u; rw [mem_parkedIn, Finset.mem_singleton]; fin_cases u <;> simp [hg0, hg1, hg2]
    have hP4 : ∀ k, parkedIn T tours ![0, 2, 4, 0] ![0, 0, 0, k] 3 4 = {2} := fun k ↦ by
      ext u; rw [mem_parkedIn, Finset.mem_singleton]; fin_cases u <;> simp [hg0, hg1, hg2]
    rw [hcont 0 (f + 5) 0 0
      (by rw [carGar_eq_snd, hce0 _ _ 3 0 (by omega) rfl rfl]; rfl) (hP0 0) (hl0 0)]
    rw [hcont 1 (f + 4) 0 0
      (by rw [carGar_eq_snd, hce0 _ _ 3 1 (by omega) rfl rfl]; rfl) (hP0 1) (hl0 1)]
    rw [hcont 2 (f + 3) 2 4
      (by rw [carGar_eq_snd, hce0 _ _ 3 2 (by omega) rfl rfl]; rfl) (hP4 2) (hl2 2)]
    rw [hcont 3 (f + 2) 0 0
      (by rw [carGar_eq_snd, hce0 _ _ 3 3 (by omega) rfl rfl]; rfl) (hP0 3) (hl0 3)]
    rw [hcont 4 (f + 1) 0 0
      (by rw [carGar_eq_snd, hce0 _ _ 3 4 (by omega) rfl rfl]; rfl) (hP0 4) (hl0 4)]
    rw [hcont 5 f 2 4
      (by rw [carGar_eq_snd, hce0 _ _ 3 5 (by omega) rfl rfl]; rfl) (hP4 5) (hl2 5)]
    have hg3_6 : carGar T tours ![0, 2, 4, 0] ![0, 0, 0, 6] 3 = 3 := by
      rw [carGar_eq_snd, hce0 _ _ 3 6 (by omega) rfl rfl]; rfl
    have hP3 : parkedIn T tours ![0, 2, 4, 0] ![0, 0, 0, 6] 3
        (carGar T tours ![0, 2, 4, 0] ![0, 0, 0, 6] 3) = ∅ := by
      ext u; rw [mem_parkedIn, hg3_6]; fin_cases u <;> simp [hg0, hg1, hg2]
    rw [stepCarAux_unit_park T tours _ f _ 3 hP3]
    exact hg3_6
  -- Compute `algC.choose prev₂ (p 0) = 1`.
  have hchoose₂ : algC.choose prev₂ (p 0) = 1 := by
    rw [algorithmCOfInjective_choose, algorithmBOfInjectiveStepGar_eq]
    rw [hstep_cap_rew notMPFSCfg.cap cap notMPFSCfg.cap_pos hcap _ _ _ hcap_eq]
    let a₂ : Fin 4 → Fin 5 := Fin.snoc (α := fun _ ↦ Fin 5)
      (fun t : Fin 3 ↦ nearestGarage notMPFSCfg (by omega) (prev₂.get t))
      (nearestGarage notMPFSCfg (by omega) (p 0))
    have ha₂_eq : a₂ = ![0, 2, 2, 0] := by
      funext u
      have hp_get : (fun t : Fin 3 ↦ nearestGarage notMPFSCfg (by omega) (prev₂.get t)) =
          ![0, 2, 2] := by
        funext t; fin_cases t <;> simp [prev₂, hng]
      dsimp only [a₂]
      rw [hp_get, hng 0]
      fin_cases u <;> rfl
    let pp₂ : Fin 3 → ℕ :=
      runAlgA T tours cap hcap (prev₂.map (nearestGarage notMPFSCfg (by omega))) ∘
        Fin.cast (by simp [prev₂] : 3 = (prev₂.map (nearestGarage notMPFSCfg (by omega))).length)
    have hpp₂_eq : pp₂ = ![0, 0, 3] := by
      funext u
      have hcast : ∀ {l₁ l₂ : List (Fin 5)} (hl : l₁ = l₂) (i : Fin 3) (h₁ : 3 = l₁.length)
          (h₂ : 3 = l₂.length),
          runAlgA T tours cap hcap l₁ (Fin.cast h₁ i) =
            runAlgA T tours cap hcap l₂ (Fin.cast h₂ i) := by
        rintro _ _ rfl _ _ _; rfl
      change runAlgA T tours cap hcap (prev₂.map (nearestGarage notMPFSCfg (by omega)))
        (Fin.cast _ u) = _
      rw [hcast hmap₂ u _ rfl, hrun022]
      fin_cases u <;> rfl
    change (stepCar T tours cap hcap a₂ pp₂).parkedGar = 1
    rw [ha₂_eq, hpp₂_eq, stepCar_eq_stepCarAux]
    have hsnoc : Fin.snoc (α := fun _ ↦ ℕ) (![0, 0, 3] : Fin 3 → ℕ) 0 = ![0, 0, 3, 0] := by
      funext u; refine Fin.lastCases ?_ ?_ u
      · simp
      · intro s; fin_cases s <;> simp
    rw [hsnoc]
    have hfuel : 3 ≤ stepFuel T tours ![0, 2, 2, 0] := by
      rw [stepFuel_eq_sum]
      calc
        3 ≤ (carRoute T tours (![0, 2, 2, 0] (3 : Fin 4))).length := by
          change 3 ≤ (carRoute T tours 0).length; omega
        _ ≤ ∑ u : Fin 4, (carRoute T tours (![0, 2, 2, 0] u)).length :=
          Finset.single_le_sum (f := fun u : Fin 4 ↦ (carRoute T tours (![0, 2, 2, 0] u)).length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (3 : Fin 4))
    obtain ⟨f, hf⟩ : ∃ f, stepFuel T tours ![0, 2, 2, 0] = f + 3 :=
      ⟨stepFuel T tours ![0, 2, 2, 0] - 3, by omega⟩
    rw [hf]
    change (stepCarAux T tours cap hcap ![0, 2, 2, 0] (f + 3) ![0, 0, 3, 0] 3).parkedGar = 1
    have hg0 : ∀ r k, carGar T tours ![0, 2, 2, 0] ![0, 0, r, k] 0 = 0 := fun r k ↦ by
      rw [carGar_eq_snd, carEntry_zero T tours _ _ 0 rfl]; rfl
    have hg1 : ∀ r k, carGar T tours ![0, 2, 2, 0] ![0, 0, r, k] 1 = 2 := fun r k ↦ by
      rw [carGar_eq_snd, carEntry_zero T tours _ _ 1 rfl]; rfl
    have hg2_3 : ∀ k, carGar T tours ![0, 2, 2, 0] ![0, 0, 3, k] 2 = 4 := fun k ↦ by
      rw [carGar_eq_snd, hce2 _ _ 2 3 (by omega) rfl rfl]; rfl
    have hl0 : ∀ r k, carLvl T tours ![0, 2, 2, 0] ![0, 0, r, k] 0 = 0 := fun r k ↦ by
      rw [carLvl_eq_fst, carEntry_zero T tours _ _ 0 rfl]
    have hl2_3 : ∀ k, carLvl T tours ![0, 2, 2, 0] ![0, 0, 3, k] 2 = 2 := fun k ↦ by
      rw [carLvl_eq_fst, hce2 _ _ 2 3 (by omega) rfl rfl]; rfl
    have hupd3 : ∀ k : ℕ,
        Function.update (![0, 0, 3, k] : Fin 4 → ℕ) 3 ((![0, 0, 3, k] : Fin 4 → ℕ) 3 + 1) =
          ![0, 0, 3, k + 1] := by
      intro k; funext u; fin_cases u <;> rfl
    have hupd2 :
        Function.update (![0, 0, 3, 2] : Fin 4 → ℕ) 2 ((![0, 0, 3, 2] : Fin 4 → ℕ) 2 + 1) =
          ![0, 0, 4, 2] := by
      funext u; fin_cases u <;> rfl
    have hs0 : (stepCarAux T tours cap hcap ![0, 2, 2, 0] (f + 3) ![0, 0, 3, 0] 3).parkedGar =
        (stepCarAux T tours cap hcap ![0, 2, 2, 0] (f + 2) ![0, 0, 3, 1] 3).parkedGar := by
      have hg3 : carGar T tours ![0, 2, 2, 0] ![0, 0, 3, 0] 3 = 0 := by
        rw [carGar_eq_snd, hce0 _ _ 3 0 (by omega) rfl rfl]; rfl
      have hP : parkedIn T tours ![0, 2, 2, 0] ![0, 0, 3, 0] 3
          (carGar T tours ![0, 2, 2, 0] ![0, 0, 3, 0] 3) = {0} := by
        ext u; rw [mem_parkedIn, hg3, Finset.mem_singleton]
        fin_cases u <;> simp [hg0, hg1, hg2_3]
      simpa only [hupd3] using congrArg StepCarOut.parkedGar
        (stepCarAux_unit_cont T tours ![0, 2, 2, 0] (f + 2) ![0, 0, 3, 0] 3 0 hP
          (by rw [hl0]; exact Nat.zero_le _))
    have hs1 : (stepCarAux T tours cap hcap ![0, 2, 2, 0] (f + 2) ![0, 0, 3, 1] 3).parkedGar =
        (stepCarAux T tours cap hcap ![0, 2, 2, 0] (f + 1) ![0, 0, 3, 2] 3).parkedGar := by
      have hg3 : carGar T tours ![0, 2, 2, 0] ![0, 0, 3, 1] 3 = 0 := by
        rw [carGar_eq_snd, hce0 _ _ 3 1 (by omega) rfl rfl]; rfl
      have hP : parkedIn T tours ![0, 2, 2, 0] ![0, 0, 3, 1] 3
          (carGar T tours ![0, 2, 2, 0] ![0, 0, 3, 1] 3) = {0} := by
        ext u; rw [mem_parkedIn, hg3, Finset.mem_singleton]
        fin_cases u <;> simp [hg0, hg1, hg2_3]
      simpa only [hupd3] using congrArg StepCarOut.parkedGar
        (stepCarAux_unit_cont T tours ![0, 2, 2, 0] (f + 1) ![0, 0, 3, 1] 3 0 hP
          (by rw [hl0]; exact Nat.zero_le _))
    have hs2 : (stepCarAux T tours cap hcap ![0, 2, 2, 0] (f + 1) ![0, 0, 3, 2] 3).parkedGar =
        (stepCarAux T tours cap hcap ![0, 2, 2, 0] f ![0, 0, 4, 2] 2).parkedGar := by
      have hg3 : carGar T tours ![0, 2, 2, 0] ![0, 0, 3, 2] 3 = 4 := by
        rw [carGar_eq_snd, hce0 _ _ 3 2 (by omega) rfl rfl]; rfl
      have hl3 : carLvl T tours ![0, 2, 2, 0] ![0, 0, 3, 2] 3 = 1 := by
        rw [carLvl_eq_fst, hce0 _ _ 3 2 (by omega) rfl rfl]; rfl
      have hP : parkedIn T tours ![0, 2, 2, 0] ![0, 0, 3, 2] 3
          (carGar T tours ![0, 2, 2, 0] ![0, 0, 3, 2] 3) = {2} := by
        ext u; rw [mem_parkedIn, hg3, Finset.mem_singleton]
        fin_cases u <;> simp [hg0, hg1, hg2_3]
      simpa only [hupd2] using congrArg StepCarOut.parkedGar
        (stepCarAux_unit_eject T tours ![0, 2, 2, 0] f ![0, 0, 3, 2] 3 2 hP
          (by rw [hl3, hl2_3]; omega))
    have hs3 : (stepCarAux T tours cap hcap ![0, 2, 2, 0] f ![0, 0, 4, 2] 2).parkedGar = 1 := by
      have hg2_4 : carGar T tours ![0, 2, 2, 0] ![0, 0, 4, 2] 2 = 1 := by
        rw [carGar_eq_snd, hce2 _ _ 2 4 (by omega) rfl rfl]; rfl
      have hg3_2 : carGar T tours ![0, 2, 2, 0] ![0, 0, 4, 2] 3 = 4 := by
        rw [carGar_eq_snd, hce0 _ _ 3 2 (by omega) rfl rfl]; rfl
      have hP : parkedIn T tours ![0, 2, 2, 0] ![0, 0, 4, 2] 2
          (carGar T tours ![0, 2, 2, 0] ![0, 0, 4, 2] 2) = ∅ := by
        ext u; rw [mem_parkedIn, hg2_4]
        fin_cases u <;> simp [hg0, hg1, hg3_2]
      rw [stepCarAux_unit_park T tours _ f _ 2 hP]
      exact hg2_4
    rw [hs0, hs1, hs2, hs3]
  intro hmpfs
  rw [OnlineTransportationAlg.hasMPFS_iff] at hmpfs
  have heq := hmpfs prev₁ prev₂ hlen₁ hlen₂ hunfull (p 0)
  rw [hchoose₁, hchoose₂] at heq
  exact absurd heq (by decide)

end Papers.arxiv_2508_08381
