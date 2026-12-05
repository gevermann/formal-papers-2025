module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2511_06564.DecisionTree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Levels of OPT and Basic Bounds (Section 2.1, 2.3 & Appendix D.1)

This module formalizes all five foundational lemmas of Section 2 of Michał Szyfelbein's
*Approximating the Average-Case Graph Search Problem with Non-Uniform Costs* (`arXiv:2511.06564`):

## Main definitions

* `candidateFamily`: the laminar family `ℛ_D(G)` of candidate sets (`main.tex:338`).
* `optLevel`: the `k`-th level `ℒ_k^*` of maximal candidate sets of weight `≤ k` (`main.tex:343`).
* `levelSeparator`: the level separator `S_k^* = V(G) \ ⋃_{H ∈ ℒ_k^*} H` (`main.tex:348`).
* `PartialDecisionTree.isAncestor`: ancestor-descendant relation in a partial decision tree.

## Main results

* `cost_eq_sum_candidateSet`: Lemma 1 (`\label{contributionLemma}`, `main.tex:303-307`).
* `PartialDecisionTree.graft_costOn`: exact additive cost identity for grafting subtrees.
* `optCost_eq_sum_levelSeparator`: Levels-of-OPT identity (`main.tex:357-365`).
* `sum_levelSeparator_half_le_two_mul_optCost`: Lemma 2 (`\label{lb_opt}`, `main.tex:368-372`).
* `splitting_bound_real`, `splitting_bound_nat`: Lemma 3 (`\label{splitting}`, `main.tex:375-385`).
* `neighborsPath_atMostOneChild`, `neighborsPath_totallyOrdered`: Lemma 4
  (`\label{neighborsPathLemma}`, `main.tex:389-394`, Appendix `main.tex:1020-1027`).
-/

public section

namespace Papers.arxiv_2511_06564

section ContributionAndGraft

variable {V : Type*}

/-- **Lemma 1 (`contributionLemma`, `main.tex:303-307`) on any connected subset `U`**:
the weighted search cost equals `∑ v ∈ U, w(G_{D, v}) · c(v)`. -/
theorem DecisionTreeOn.costOn_eq_sum_candidateSet {G : SimpleGraph V} {U : Finset V}
    (c w : V → ℕ) (D : DecisionTreeOn G U) :
    D.costOn c w = ∑ v ∈ U, setWeight w (D.candidateSet v) * c v := by
  classical
  rw [DecisionTreeOn.costOn_eq_sum]
  have hrow : ∀ x ∈ U, w x * ((D.querySeq x).map c).sum =
      ∑ v ∈ U, if x ∈ D.candidateSet v then w x * c v else 0 := by
    intro x _
    have hsum : ((D.querySeq x).map c).sum =
        ∑ v ∈ (D.querySeq x).toFinset, c v := by
      rw [List.sum_toFinset c (D.nodup_querySeq x)]
    rw [hsum, Finset.mul_sum]
    have hsub : (D.querySeq x).toFinset ⊆ U := by
      intro q hq
      exact D.mem_of_mem_querySeq (List.mem_toFinset.mp hq)
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext v
      simp only [Finset.mem_filter, List.mem_toFinset, D.mem_querySeq_iff_mem_candidateSet]
      constructor
      · intro hv
        exact ⟨D.mem_of_mem_querySeq (D.mem_querySeq_iff_mem_candidateSet.mpr hv), hv⟩
      · exact And.right
    · intro _ _
      rfl
  calc ∑ x ∈ U, w x * ((D.querySeq x).map c).sum
      = ∑ x ∈ U, ∑ v ∈ U, if x ∈ D.candidateSet v then w x * c v else 0 :=
        Finset.sum_congr rfl hrow
    _ = ∑ v ∈ U, ∑ x ∈ U, if x ∈ D.candidateSet v then w x * c v else 0 :=
        Finset.sum_comm
    _ = ∑ v ∈ U, setWeight w (D.candidateSet v) * c v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [setWeight_eq_sum, Finset.sum_mul, ← Finset.sum_filter]
        apply Finset.sum_congr
        · ext x
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hx => D.candidateSet_subset v hx
        · intro _ _
          rfl

/-- **Lemma 1 (`contributionLemma`, `main.tex:303-307`)**:
`c_G(D) = ∑ v ∈ V(G), w(G_{D, v}) · c(v)`. -/
theorem cost_eq_sum_candidateSet [Fintype V] {G : SimpleGraph V} (c w : V → ℕ)
    (D : DecisionTree G) :
    cost G c w D = ∑ v : V, setWeight w (D.candidateSet v) * c v :=
  D.costOn_eq_sum_candidateSet c w

/-- Recursive cost formula for a `DecisionTreeOn.node`. -/
theorem DecisionTreeOn.costOn_node {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, DecisionTreeOn G C) (c w : V → ℕ) :
    (DecisionTreeOn.node hU r hr children).costOn c w =
      setWeight w U * c r +
        ∑ C ∈ (componentsAfterDelete G U {r}).attach, (children C.1 C.2).costOn c w := by
  classical
  rw [DecisionTreeOn.costOn_eq_sum_candidateSet]
  have hpart : U = insert r ((componentsAfterDelete G U {r}).biUnion id) := by
    rw [biUnion_componentsAfterDelete G U {r}]
    ext v
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hv
      by_cases hvr : v = r
      · exact Or.inl hvr
      · exact Or.inr ⟨hv, hvr⟩
    · rintro (rfl | ⟨hv, _⟩)
      · exact hr
      · exact hv
  have hr_notMem : r ∉ (componentsAfterDelete G U {r}).biUnion id := by
    rw [biUnion_componentsAfterDelete G U {r}]
    simp
  rw [Finset.sum_congr hpart (fun _ _ => rfl), Finset.sum_insert hr_notMem,
    Finset.sum_biUnion (pairwiseDisjoint_componentsAfterDelete G U {r})]
  rw [DecisionTreeOn.candidateSet_root]
  congr 1
  rw [← Finset.sum_attach (componentsAfterDelete G U {r})]
  apply Finset.sum_congr rfl
  intro C _
  rw [(children C.1 C.2).costOn_eq_sum_candidateSet]
  apply Finset.sum_congr rfl
  intro v hv
  rw [DecisionTreeOn.candidateSet_child hU r hr children C.2 hv]

/-- If `w(U) = 0`, every decision tree on `U` has zero cost. -/
theorem DecisionTreeOn.costOn_eq_zero_of_weight_zero {G : SimpleGraph V} {U : Finset V}
    (c w : V → ℕ) (D : DecisionTreeOn G U) (hw : setWeight w U = 0) :
    D.costOn c w = 0 := by
  rw [D.costOn_eq_sum_candidateSet]
  apply Finset.sum_eq_zero
  intro v _
  have hle : setWeight w (D.candidateSet v) ≤ setWeight w U :=
    setWeight_mono w (D.candidateSet_subset v)
  have h0 : setWeight w (D.candidateSet v) = 0 := Nat.le_zero.mp (hw ▸ hle)
  simp [h0]

/-- The unexpanded `.stop` leaves of a partial decision tree are pairwise disjoint. -/
theorem PartialDecisionTree.pairwiseDisjoint_stopLeaves {G : SimpleGraph V} {U : Finset V}
    (D : PartialDecisionTree G U) :
    (D.stopLeaves : Set (Finset V)).PairwiseDisjoint id := by
  induction D with
  | stop _ =>
    simp [PartialDecisionTree.stopLeaves_stop]
  | @node U hU r hr children ih =>
    intro H₁ hH₁ H₂ hH₂ hne
    rw [Finset.mem_coe, PartialDecisionTree.mem_stopLeaves_node_iff] at hH₁ hH₂
    obtain ⟨C₁, hC₁, hH₁C₁⟩ := hH₁
    obtain ⟨C₂, hC₂, hH₂C₂⟩ := hH₂
    by_cases hEq : C₁ = C₂
    · subst hEq
      exact ih C₁ hC₁ hH₁C₁ hH₂C₂ hne
    · exact Disjoint.mono ((children C₁ hC₁).subset_of_mem_stopLeaves hH₁C₁)
        ((children C₂ hC₂).subset_of_mem_stopLeaves hH₂C₂)
        (pairwiseDisjoint_componentsAfterDelete G U {r} hC₁ hC₂ hEq)

/-- Exact cost decomposition when grafting full decision trees onto the unexpanded `.stop` leaves
of a partial decision tree. -/
theorem PartialDecisionTree.graft_costOn {G : SimpleGraph V} {U : Finset V}
    (c w : V → ℕ) (D : PartialDecisionTree G U)
    (f : ∀ H ∈ D.stopLeaves, DecisionTreeOn G H) :
    (D.graft f).costOn c w =
      D.partialCostOn c w +
        ∑ H ∈ D.stopLeaves.attach, (f H.1 H.2).costOn c w := by
  induction D with
  | @stop U hU =>
    rw [PartialDecisionTree.graft_stop, PartialDecisionTree.partialCostOn_stop, zero_add]
    have hmem : U ∈ (PartialDecisionTree.stop hU).stopLeaves := by
      rw [PartialDecisionTree.stopLeaves_stop]
      exact Finset.mem_singleton_self U
    let u : {H // H ∈ (PartialDecisionTree.stop hU).stopLeaves} := ⟨U, hmem⟩
    symm
    exact Finset.sum_eq_single u
      (fun H _ hne => by
        exfalso
        rcases H with ⟨Hval, hH⟩
        rw [PartialDecisionTree.stopLeaves_stop, Finset.mem_singleton] at hH
        exact hne (Subtype.ext hH))
      (fun hnot => absurd (Finset.mem_attach _ _) hnot)
  | @node U hU r hr children ih =>
    classical
    rw [PartialDecisionTree.graft_node, PartialDecisionTree.partialCostOn_node,
      DecisionTreeOn.costOn_node]
    have hih : ∀ C : {C // C ∈ componentsAfterDelete G U {r}},
        ((children C.1 C.2).graft fun H hH =>
            f H ((PartialDecisionTree.mem_stopLeaves_node_iff hU r hr children).mpr
              ⟨C.1, C.2, hH⟩)).costOn c w =
          (children C.1 C.2).partialCostOn c w +
            ∑ H ∈ (children C.1 C.2).stopLeaves.attach,
              (f H.1 ((PartialDecisionTree.mem_stopLeaves_node_iff hU r hr children).mpr
                ⟨C.1, C.2, H.2⟩)).costOn c w :=
      fun C => ih C.1 C.2 _
    have hsum := Finset.sum_congr (s₁ := (componentsAfterDelete G U {r}).attach) rfl
      (fun C _ => hih C)
    rw [hsum, Finset.sum_add_distrib, ← Nat.add_assoc]
    congr 1
    let g : Finset V → ℕ := fun H =>
      if hH : H ∈ (PartialDecisionTree.node hU r hr children).stopLeaves then
        (f H hH).costOn c w
      else 0
    have hLHS : ∀ C ∈ (componentsAfterDelete G U {r}).attach,
        (∑ H ∈ (children C.1 C.2).stopLeaves.attach,
          (f H.1 ((PartialDecisionTree.mem_stopLeaves_node_iff hU r hr children).mpr
            ⟨C.1, C.2, H.2⟩)).costOn c w) =
          ∑ H ∈ (children C.1 C.2).stopLeaves, g H := by
      intro C _
      rw [← Finset.sum_attach (children C.1 C.2).stopLeaves g]
      apply Finset.sum_congr rfl
      intro H _
      have hmem : H.1 ∈ (PartialDecisionTree.node hU r hr children).stopLeaves :=
        (PartialDecisionTree.mem_stopLeaves_node_iff hU r hr children).mpr ⟨C.1, C.2, H.2⟩
      simp [g, hmem]
    have hRHS : (∑ H ∈ (PartialDecisionTree.node hU r hr children).stopLeaves.attach,
        (f H.1 H.2).costOn c w) =
        ∑ H ∈ (PartialDecisionTree.node hU r hr children).stopLeaves, g H := by
      rw [← Finset.sum_attach (PartialDecisionTree.node hU r hr children).stopLeaves g]
      apply Finset.sum_congr rfl
      intro H _
      simp [g, H.2]
    rw [Finset.sum_congr rfl hLHS, hRHS]
    have hdisj : ((componentsAfterDelete G U {r}).attach :
        Set {C // C ∈ componentsAfterDelete G U {r}}).PairwiseDisjoint
        (fun C => (children C.1 C.2).stopLeaves) := by
      intro C₁ _ C₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro H hH₁ hH₂
      obtain ⟨v, hv⟩ := ((children C₁.1 C₁.2).isConnectedSubset_of_mem_stopLeaves hH₁).nonempty
      have hv₁ := (children C₁.1 C₁.2).subset_of_mem_stopLeaves hH₁ hv
      have hv₂ := (children C₂.1 C₂.2).subset_of_mem_stopLeaves hH₂ hv
      have hne' : C₁.1 ≠ C₂.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_componentsAfterDelete G U {r} C₁.2 C₂.2 hne') hv₁ hv₂
    rw [PartialDecisionTree.stopLeaves_node_eq_biUnion, Finset.sum_biUnion hdisj]

/-- Cost upper bound for grafting full decision trees onto a partial decision tree. -/
theorem PartialDecisionTree.graft_costOn_le {G : SimpleGraph V} {U : Finset V}
    (c w : V → ℕ) (D : PartialDecisionTree G U)
    (f : ∀ H ∈ D.stopLeaves, DecisionTreeOn G H) :
    (D.graft f).costOn c w ≤
      setWeight w U * setCost c D.queriedSet +
        ∑ H ∈ D.stopLeaves.attach, (f H.1 H.2).costOn c w := by
  rw [D.graft_costOn c w f]
  exact Nat.add_le_add_right (D.partialCostOn_le c w) _

end ContributionAndGraft

section LevelsOfOpt

variable {V : Type*}

/-- If `v ∈ D.candidateSet u`, then `D.candidateSet v ⊆ D.candidateSet u`. -/
theorem DecisionTreeOn.candidateSet_subset_of_mem {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) {u v : V} (hv : v ∈ D.candidateSet u) :
    D.candidateSet v ⊆ D.candidateSet u := by
  induction D with
  | @node U hU r hr children ih =>
    by_cases huU : u ∈ U
    · by_cases hur : u = r
      · subst hur
        rw [DecisionTreeOn.candidateSet_root] at hv ⊢
        exact (DecisionTreeOn.node hU u hr children).candidateSet_subset v
      · obtain ⟨Cu, ⟨hCu, huCu⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) huU (Finset.notMem_singleton.mpr hur)
        rw [DecisionTreeOn.candidateSet_child hU r hr children hCu huCu] at hv ⊢
        have hvCu : v ∈ Cu := (children Cu hCu).candidateSet_subset u hv
        rw [DecisionTreeOn.candidateSet_child hU r hr children hCu hvCu]
        exact ih Cu hCu hv
    · rw [DecisionTreeOn.candidateSet_of_notMem _ huU] at hv
      simp at hv

/-- Laminarity of candidate sets (`main.tex:352-354`): if two candidate sets intersect, one is
contained in the other. -/
theorem DecisionTreeOn.candidateSet_laminar {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) {u v : V}
    (hinter : ∃ x, x ∈ D.candidateSet u ∧ x ∈ D.candidateSet v) :
    D.candidateSet u ⊆ D.candidateSet v ∨ D.candidateSet v ⊆ D.candidateSet u := by
  induction D with
  | @node U hU r hr children ih =>
    obtain ⟨x, hxu, hxv⟩ := hinter
    by_cases hur : u = r
    · subst hur
      right
      rw [DecisionTreeOn.candidateSet_root]
      exact (DecisionTreeOn.node hU u hr children).candidateSet_subset v
    · by_cases hvr : v = r
      · subst hvr
        left
        rw [DecisionTreeOn.candidateSet_root]
        exact (DecisionTreeOn.node hU v hr children).candidateSet_subset u
      · have huU : u ∈ U := by
          by_contra huNot
          rw [DecisionTreeOn.candidateSet_of_notMem _ huNot] at hxu
          simp at hxu
        have hvU : v ∈ U := by
          by_contra hvNot
          rw [DecisionTreeOn.candidateSet_of_notMem _ hvNot] at hxv
          simp at hxv
        obtain ⟨Cu, ⟨hCu, huCu⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) huU (Finset.notMem_singleton.mpr hur)
        obtain ⟨Cv, ⟨hCv, hvCv⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) hvU (Finset.notMem_singleton.mpr hvr)
        rw [DecisionTreeOn.candidateSet_child hU r hr children hCu huCu] at hxu ⊢
        rw [DecisionTreeOn.candidateSet_child hU r hr children hCv hvCv] at hxv ⊢
        have hxCu : x ∈ Cu := (children Cu hCu).candidateSet_subset u hxu
        have hxCv : x ∈ Cv := (children Cv hCv).candidateSet_subset v hxv
        have hEq : Cu = Cv := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (pairwiseDisjoint_componentsAfterDelete G U {r} hCu hCv hne) hxCu hxCv
        subst hEq
        exact ih Cu hCu ⟨x, hxu, hxv⟩

/-- Disjoint candidate sets have no edge between them in `G`. -/
theorem DecisionTreeOn.not_adj_of_disjoint_candidateSet {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) {u v : V}
    (hdisj : Disjoint (D.candidateSet u) (D.candidateSet v))
    {x y : V} (hx : x ∈ D.candidateSet u) (hy : y ∈ D.candidateSet v) : ¬G.Adj x y := by
  induction D with
  | @node U hU r hr children ih =>
    have huU : u ∈ U := by
      by_contra h
      rw [DecisionTreeOn.candidateSet_of_notMem _ h] at hx
      simp at hx
    have hvU : v ∈ U := by
      by_contra h
      rw [DecisionTreeOn.candidateSet_of_notMem _ h] at hy
      simp at hy
    by_cases hur : u = r
    · subst hur
      rw [DecisionTreeOn.candidateSet_root] at hdisj
      exact False.elim (Finset.disjoint_left.mp hdisj
        ((DecisionTreeOn.node hU u hr children).candidateSet_subset v hy) hy)
    · by_cases hvr : v = r
      · subst hvr
        rw [DecisionTreeOn.candidateSet_root] at hdisj
        exact False.elim (Finset.disjoint_right.mp hdisj
          ((DecisionTreeOn.node hU v hr children).candidateSet_subset u hx) hx)
      · obtain ⟨Cu, ⟨hCu, huCu⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) huU (Finset.notMem_singleton.mpr hur)
        obtain ⟨Cv, ⟨hCv, hvCv⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) hvU (Finset.notMem_singleton.mpr hvr)
        rw [DecisionTreeOn.candidateSet_child hU r hr children hCu huCu] at hx hdisj
        rw [DecisionTreeOn.candidateSet_child hU r hr children hCv hvCv] at hy hdisj
        by_cases hEq : Cu = Cv
        · subst hEq
          exact ih Cu hCu hdisj hx hy
        · exact not_adj_of_mem_componentsAfterDelete_ne hCu hCv hEq
            ((children Cu hCu).candidateSet_subset u hx)
            ((children Cv hCv).candidateSet_subset v hy)

/-- The family `ℛ_D(G) = {V(G_{D, v}) | v ∈ V(G)}` of all candidate subsets (`main.tex:338`). -/
noncomputable def candidateFamily [Fintype V] {G : SimpleGraph V} (D : DecisionTree G) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.image D.candidateSet

/-- The `k`-th level `ℒ_k^*` of a decision tree `D` (`main.tex:343-346`): the subfamily of
maximal elements `H ∈ ℛ_D(G)` with `w(H) ≤ k`. -/
noncomputable def optLevel [Fintype V] {G : SimpleGraph V} (D : DecisionTree G)
    (w : V → ℕ) (k : ℕ) : Finset (Finset V) := by
  classical
  exact (candidateFamily D).filter fun H =>
    setWeight w H ≤ k ∧ ∀ H' ∈ candidateFamily D, H ⊂ H' → k < setWeight w H'

/-- The level separator `S_k^* = V(G) \ ⋃_{H ∈ ℒ_k^*} H` (`main.tex:348`). -/
noncomputable def levelSeparator [Fintype V] {G : SimpleGraph V} (D : DecisionTree G)
    (w : V → ℕ) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ \ (optLevel D w k).biUnion id

/-- Distinct candidate sets in the same level `ℒ_k^*` are pairwise disjoint. -/
theorem pairwiseDisjoint_optLevel [Fintype V] {G : SimpleGraph V} (D : DecisionTree G)
    (w : V → ℕ) (k : ℕ) : (optLevel D w k : Set (Finset V)).PairwiseDisjoint id := by
  classical
  intro H₁ hH₁ H₂ hH₂ hne
  simp only [Finset.mem_coe, optLevel, Finset.mem_filter, candidateFamily,
    Finset.mem_image, Finset.mem_univ, true_and] at hH₁ hH₂
  obtain ⟨⟨u, rfl⟩, hw₁, hmax₁⟩ := hH₁
  obtain ⟨⟨v, rfl⟩, hw₂, hmax₂⟩ := hH₂
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro x hxu hxv
  rcases D.candidateSet_laminar ⟨x, hxu, hxv⟩ with hsub | hsub
  · have hss : D.candidateSet u ⊂ D.candidateSet v := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hlt := hmax₁ (D.candidateSet v) ⟨v, rfl⟩ hss
    omega
  · have hss : D.candidateSet v ⊂ D.candidateSet u :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
    have hlt := hmax₂ (D.candidateSet u) ⟨u, rfl⟩ hss
    omega

/-- Exact characterization of `S_k^*` (`main.tex:361`): `v ∈ S_k^* ↔ k < w(G_{D, v})`. -/
theorem mem_levelSeparator_iff [Fintype V] {G : SimpleGraph V} (D : DecisionTree G)
    (w : V → ℕ) (k : ℕ) (v : V) :
    v ∈ levelSeparator D w k ↔ k < setWeight w (D.candidateSet v) := by
  classical
  simp only [levelSeparator, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    id_eq, not_exists, not_and]
  constructor
  · intro hnot
    by_contra hle
    push Not at hle
    let cand := (candidateFamily D).filter fun H => D.candidateSet v ⊆ H ∧ setWeight w H ≤ k
    have hcand_ne : cand.Nonempty := by
      refine ⟨D.candidateSet v, Finset.mem_filter.mpr ⟨?_, Finset.Subset.refl _, hle⟩⟩
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    obtain ⟨H, hHcand, hHmax⟩ := Finset.exists_max_image cand Finset.card hcand_ne
    have hHfam : H ∈ candidateFamily D := (Finset.mem_filter.mp hHcand).1
    have hsub : D.candidateSet v ⊆ H := (Finset.mem_filter.mp hHcand).2.1
    have hHw : setWeight w H ≤ k := (Finset.mem_filter.mp hHcand).2.2
    have hHlevel : H ∈ optLevel D w k := by
      simp only [optLevel, Finset.mem_filter]
      refine ⟨hHfam, hHw, ?_⟩
      intro H' hH'fam hHH'
      by_contra hH'le
      push Not at hH'le
      have hH'cand : H' ∈ cand :=
        Finset.mem_filter.mpr ⟨hH'fam, hsub.trans hHH'.subset, hH'le⟩
      have hcard := hHmax H' hH'cand
      have hlt := Finset.card_lt_card hHH'
      omega
    exact hnot H hHlevel (hsub (D.self_mem_candidateSet (Finset.mem_univ v)))
  · intro hlt H hHlevel hvH
    simp only [optLevel, Finset.mem_filter, candidateFamily, Finset.mem_image,
      Finset.mem_univ, true_and] at hHlevel
    obtain ⟨⟨u, rfl⟩, hwu, _⟩ := hHlevel
    have hsub : D.candidateSet v ⊆ D.candidateSet u := D.candidateSet_subset_of_mem hvH
    have hle : setWeight w (D.candidateSet v) ≤ setWeight w (D.candidateSet u) :=
      setWeight_mono w hsub
    omega

/-- Monotonicity of level separators (`main.tex:384`): as `k` decreases, more vertices belong to
`S_k^*`. -/
theorem levelSeparator_antitone [Fintype V] {G : SimpleGraph V} (D : DecisionTree G)
    (w : V → ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    levelSeparator D w k₂ ⊆ levelSeparator D w k₁ := by
  intro v hv
  rw [mem_levelSeparator_iff] at hv ⊢
  omega

/-- Every level separator `S_k^*` is a `k`-bounded separator of `G` (`main.tex:351`). -/
theorem levelSeparator_isWeightBoundedSeparator [Fintype V] {G : SimpleGraph V}
    (D : DecisionTree G) (w : V → ℕ) (k : ℕ) :
    IsWeightBoundedSeparator G w k (levelSeparator D w k) := by
  classical
  rw [isWeightBoundedSeparator_iff]
  intro C hC
  obtain ⟨v₀, hv₀C⟩ := (isConnectedSubset_of_mem_componentsAfterDelete hC).nonempty
  have hv₀NotS : v₀ ∉ levelSeparator D w k :=
    (mem_and_notMem_of_mem_componentsAfterDelete hC hv₀C).2
  have hv₀InUnion : v₀ ∈ (optLevel D w k).biUnion id := by
    by_contra hnot
    exact hv₀NotS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hnot⟩)
  obtain ⟨H, hHlevel, hv₀H⟩ := Finset.mem_biUnion.mp hv₀InUnion
  have hH_info := hHlevel
  simp only [optLevel, Finset.mem_filter, candidateFamily, Finset.mem_image,
    Finset.mem_univ, true_and] at hH_info
  obtain ⟨⟨u, rfl⟩, hwu, _⟩ := hH_info
  have hCH : C ⊆ D.candidateSet u := by
    by_contra hnot
    have hex : ∃ b ∈ C, b ∉ D.candidateSet u := by
      rw [Finset.not_subset] at hnot
      exact hnot
    have hInter_ne : (C ∩ D.candidateSet u).Nonempty :=
      ⟨v₀, Finset.mem_inter.mpr ⟨hv₀C, hv₀H⟩⟩
    have hex' : ∃ b ∈ C, b ∉ C ∩ D.candidateSet u := by
      obtain ⟨b, hbC, hbNot⟩ := hex
      exact ⟨b, hbC, fun h => hbNot (Finset.mem_inter.mp h).2⟩
    obtain ⟨a, ha, b, hbC, hbNot, hadj⟩ :=
      (isConnectedSubset_of_mem_componentsAfterDelete hC).exists_adj_crossing
        Finset.inter_subset_left hInter_ne hex'
    have haH : a ∈ D.candidateSet u := (Finset.mem_inter.mp ha).2
    have hbNotH : b ∉ D.candidateSet u := fun h => hbNot (Finset.mem_inter.mpr ⟨hbC, h⟩)
    have hbNotS : b ∉ levelSeparator D w k :=
      (mem_and_notMem_of_mem_componentsAfterDelete hC hbC).2
    have hbInUnion : b ∈ (optLevel D w k).biUnion id := by
      by_contra hnot'
      exact hbNotS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hnot'⟩)
    obtain ⟨Hb, hHblevel, hbHb⟩ := Finset.mem_biUnion.mp hbInUnion
    have hHb_info := hHblevel
    simp only [optLevel, Finset.mem_filter, candidateFamily, Finset.mem_image,
      Finset.mem_univ, true_and] at hHb_info
    obtain ⟨⟨ub, rfl⟩, _, _⟩ := hHb_info
    have hne : D.candidateSet u ≠ D.candidateSet ub := fun hEq => hbNotH (hEq ▸ hbHb)
    have hdisj := pairwiseDisjoint_optLevel D w k hHlevel hHblevel hne
    exact D.not_adj_of_disjoint_candidateSet hdisj haH hbHb hadj
  exact (setWeight_mono w hCH).trans hwu

/-- Restriction of `S_k^*` to any subset `U ⊆ V` yields a `k`-bounded separator on `U`. -/
theorem levelSeparator_inter_component_weight_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : DecisionTree G) (w : V → ℕ) (k : ℕ) (U : Finset V) {H : Finset V}
    (hH : H ∈ componentsAfterDelete G U (levelSeparator D w k ∩ U)) :
    setWeight w H ≤ k := by
  obtain ⟨C, hC, hHC⟩ := exists_superset_componentsAfterDelete_of_subset
    (U₂ := Finset.univ) (S₂ := levelSeparator D w k)
    (fun v hvU hvNot => ⟨Finset.mem_univ v, fun hvS => hvNot (Finset.mem_inter.mpr ⟨hvS, hvU⟩)⟩) hH
  exact (setWeight_mono w hHC).trans
    ((isWeightBoundedSeparator_iff.mp (levelSeparator_isWeightBoundedSeparator D w k)) C hC)

/-- **Levels-of-OPT identity (`main.tex:357-365`)** for any decision tree `D`:
`c_G(D) = ∑ k ∈ range (w(G)), c(S_k^*)`. -/
theorem cost_eq_sum_levelSeparator [Fintype V] {G : SimpleGraph V} (c w : V → ℕ)
    (D : DecisionTree G) :
    cost G c w D = ∑ k ∈ Finset.range (totalWeight w), setCost c (levelSeparator D w k) := by
  classical
  rw [cost_eq_sum_candidateSet]
  have hrhs : ∑ k ∈ Finset.range (totalWeight w), setCost c (levelSeparator D w k) =
      ∑ k ∈ Finset.range (totalWeight w),
        ∑ v : V, if k < setWeight w (D.candidateSet v) then c v else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [setCost_eq_sum, ← Finset.sum_filter]
    apply Finset.sum_congr
    · ext v
      simp [mem_levelSeparator_iff]
    · intro _ _
      rfl
  rw [hrhs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hle : setWeight w (D.candidateSet v) ≤ totalWeight w :=
    setWeight_le_totalWeight w (D.candidateSet v)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (totalWeight w)).filter (· < setWeight w (D.candidateSet v)) =
      Finset.range (setWeight w (D.candidateSet v)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Levels-of-OPT Lemma (`main.tex:357-359`)** for an optimal decision tree `D*`:
`OPT(G) = ∑_{k=0}^{w(G)-1} c(S_k^*)`. -/
theorem optCost_eq_sum_levelSeparator [Fintype V] {G : SimpleGraph V} (c w : V → ℕ)
    {D : DecisionTree G} (hopt : cost G c w D = optCost G c w) :
    optCost G c w = ∑ k ∈ Finset.range (totalWeight w), setCost c (levelSeparator D w k) :=
  hopt ▸ cost_eq_sum_levelSeparator c w D

/-- **Lemma 2 (`lb_opt`, `main.tex:368-372`)** for any decision tree `D`:
`∑_{k=0}^{w(G)} c(S_{⌊k/2⌋}^*) ≤ 2 · c_G(D)`. -/
theorem sum_levelSeparator_half_le_two_mul_cost [Fintype V] {G : SimpleGraph V} (c w : V → ℕ)
    (D : DecisionTree G) :
    ∑ k ∈ Finset.range (totalWeight w + 1), setCost c (levelSeparator D w (k / 2)) ≤
      2 * cost G c w D := by
  rw [cost_eq_sum_levelSeparator]
  cases hW : totalWeight w with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.zero_div,
      Finset.range_zero, Finset.sum_empty, mul_zero]
    have hempty : levelSeparator D w 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [mem_levelSeparator_iff] at hv
      have hle := setWeight_le_totalWeight w (D.candidateSet v)
      omega
    simp [hempty]
  | succ W =>
    have hsplit : ∀ m : ℕ,
        ∑ k ∈ Finset.range (2 * m), setCost c (levelSeparator D w (k / 2)) =
          2 * ∑ j ∈ Finset.range m, setCost c (levelSeparator D w j) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, Nat.mul_add]
        have h1 : (2 * m) / 2 = m := by omega
        have h2 : (2 * m + 1) / 2 = m := by omega
        rw [h1, h2]
        omega
    have hle : W + 1 + 1 ≤ 2 * (W + 1) := by omega
    calc ∑ k ∈ Finset.range (W + 1 + 1), setCost c (levelSeparator D w (k / 2))
        ≤ ∑ k ∈ Finset.range (2 * (W + 1)), setCost c (levelSeparator D w (k / 2)) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hle)
      _ = 2 * ∑ j ∈ Finset.range (W + 1), setCost c (levelSeparator D w j) := hsplit (W + 1)

/-- **Lemma 2 (`lb_opt`, `main.tex:368-372`)** for an optimal decision tree `D*`:
`∑_{k=0}^{w(G)} c(S_{⌊k/2⌋}^*) ≤ 2 · OPT(G)`. -/
theorem sum_levelSeparator_half_le_two_mul_optCost [Fintype V] {G : SimpleGraph V} (c w : V → ℕ)
    {D : DecisionTree G} (hopt : cost G c w D = optCost G c w) :
    ∑ k ∈ Finset.range (totalWeight w + 1), setCost c (levelSeparator D w (k / 2)) ≤
      2 * optCost G c w :=
  hopt ▸ sum_levelSeparator_half_le_two_mul_cost c w D

/-- **Lemma 3 (`splitting`, `main.tex:375-385`) — integer lower endpoint form**:
for any subgraph `U` and `a ≤ w(U)`,
`(w(U) - a) · c(S_{⌊w(U)/2⌋}^* ∩ U) ≤ ∑_{k = a + 1}^{w(U)} c(S_{⌊k/2⌋}^* ∩ U)`. -/
theorem splitting_bound_nat [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : DecisionTree G) (c w : V → ℕ) (U : Finset V) (a : ℕ) :
    (setWeight w U - a) * setCost c (levelSeparator D w (setWeight w U / 2) ∩ U) ≤
      ∑ k ∈ Finset.Icc (a + 1) (setWeight w U),
        setCost c (levelSeparator D w (k / 2) ∩ U) := by
  have hterm : ∀ k ∈ Finset.Icc (a + 1) (setWeight w U),
      setCost c (levelSeparator D w (setWeight w U / 2) ∩ U) ≤
        setCost c (levelSeparator D w (k / 2) ∩ U) := by
    intro k hk
    have hk_le : k ≤ setWeight w U := (Finset.mem_Icc.mp hk).2
    have hdiv : k / 2 ≤ setWeight w U / 2 := Nat.div_le_div_right hk_le
    exact setCost_mono c (Finset.inter_subset_inter_right (levelSeparator_antitone D w hdiv))
  calc (setWeight w U - a) * setCost c (levelSeparator D w (setWeight w U / 2) ∩ U)
      = (Finset.Icc (a + 1) (setWeight w U)).card *
          setCost c (levelSeparator D w (setWeight w U / 2) ∩ U) := by
        rw [Nat.card_Icc]
        congr 1
        omega
    _ = ∑ _k ∈ Finset.Icc (a + 1) (setWeight w U),
          setCost c (levelSeparator D w (setWeight w U / 2) ∩ U) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc (a + 1) (setWeight w U),
          setCost c (levelSeparator D w (k / 2) ∩ U) :=
        Finset.sum_le_sum hterm

/-- **Lemma 3 (`splitting`, `main.tex:375-385`) — real `β ∈ [0, 1]` form**:
for any subgraph `U` and `0 ≤ β ≤ 1`,
`β · w(U) · c(S_{⌊w(U)/2⌋}^* ∩ U) ≤ ∑_{k = ⌊(1-β)w(U)⌋ + 1}^{w(U)} c(S_{⌊k/2⌋}^* ∩ U)`. -/
theorem splitting_bound_real [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : DecisionTree G) (c w : V → ℕ) (U : Finset V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    β * (setWeight w U : ℝ) *
        (setCost c (levelSeparator D w (setWeight w U / 2) ∩ U) : ℝ) ≤
      ∑ k ∈ Finset.Icc (⌊(1 - β) * (setWeight w U : ℝ)⌋₊ + 1) (setWeight w U),
        (setCost c (levelSeparator D w (k / 2) ∩ U) : ℝ) := by
  let a := ⌊(1 - β) * (setWeight w U : ℝ)⌋₊
  have h1mβ : 0 ≤ 1 - β := by linarith
  have ha_le_real : (a : ℝ) ≤ (1 - β) * (setWeight w U : ℝ) :=
    Nat.floor_le (by positivity)
  have ha_le : a ≤ setWeight w U := by
    have h1 : (1 - β) * (setWeight w U : ℝ) ≤ (setWeight w U : ℝ) := by nlinarith
    exact Nat.cast_le.mp (ha_le_real.trans h1)
  have hnat := splitting_bound_nat D c w U a
  have hcast : ((setWeight w U - a : ℕ) : ℝ) *
      (setCost c (levelSeparator D w (setWeight w U / 2) ∩ U) : ℝ) ≤
      ∑ k ∈ Finset.Icc (a + 1) (setWeight w U),
        (setCost c (levelSeparator D w (k / 2) ∩ U) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_sum] using h
  have hcoeff : β * (setWeight w U : ℝ) ≤ ((setWeight w U - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha_le]
    linarith
  have hcost_nn : 0 ≤ (setCost c (levelSeparator D w (setWeight w U / 2) ∩ U) : ℝ) :=
    Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hcoeff hcost_nn).trans hcast

end LevelsOfOpt

section NeighborsPath

variable {V : Type*}

/-- Ancestor-descendant relation in a partial decision tree `D`: `D.isAncestor a b` holds when
`a` is queried on the unique path from the root of `D` to the node querying `b` (reflexive on
`D.queriedSet`). -/
def PartialDecisionTree.isAncestor {G : SimpleGraph V} :
    {U : Finset V} → PartialDecisionTree G U → V → V → Prop
  | _, .stop _, _, _ => False
  | U, .node hU r hr children, a, b =>
    (a = r ∧ b ∈ (PartialDecisionTree.node hU r hr children).queriedSet) ∨
      ∃ (C : Finset V) (hC : C ∈ componentsAfterDelete G U {r}),
        isAncestor (children C hC) a b

/-- Clean unfolding of `PartialDecisionTree.isAncestor` at a `.node`. -/
theorem PartialDecisionTree.isAncestor_node_iff {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, PartialDecisionTree G C) (a b : V) :
    (PartialDecisionTree.node hU r hr children).isAncestor a b ↔
      (a = r ∧ b ∈ (PartialDecisionTree.node hU r hr children).queriedSet) ∨
      ∃ (C : Finset V) (hC : C ∈ componentsAfterDelete G U {r}),
        (children C hC).isAncestor a b :=
  Iff.rfl

/-- At a root query `r ∉ H` on a connected subset `H ⊆ U`, every neighbor of `H` in `U \ {r}`
lies in the same connected component of `G[U \ {r}]` as `H`. -/
private theorem neighbor_in_same_component_as_subgraph {G : SimpleGraph V} {U H : Finset V}
    (hH : IsConnectedSubset G H) (hHU : H ⊆ U) {r : V} (hrNotH : r ∉ H) :
    ∃ C ∈ componentsAfterDelete G U {r},
      H ⊆ C ∧ ∀ x ∈ U, x ≠ r → (∃ u ∈ H, G.Adj x u) → x ∈ C := by
  have hHdisj : Disjoint H {r} := Finset.disjoint_singleton_right.mpr hrNotH
  obtain ⟨C, ⟨hC, hHC⟩, _⟩ := existsUnique_superset_componentsAfterDelete hH hHU hHdisj
  refine ⟨C, hC, hHC, ?_⟩
  intro x hxU hxr ⟨u, huH, hadj⟩
  obtain ⟨Cx, ⟨hCx, hxCx⟩, _⟩ :=
    existsUnique_mem_componentsAfterDelete (G := G) hxU (Finset.notMem_singleton.mpr hxr)
  by_cases hEq : C = Cx
  · rwa [hEq]
  · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hCx hC (Ne.symm hEq) hxCx (hHC huH))

/-- **Lemma 4 (`neighborsPathLemma`, `main.tex:389-394`, Appendix `main.tex:1020-1027`), step 1**:
in a partial decision tree `D` on `U` avoiding a connected subgraph `H ⊆ U`, at the root query `r`
there is at most one child component `C ∈ G[U \ {r}]` whose subtree contains a query to
`N_G(H)`. -/
theorem neighborsPath_atMostOneChild [Fintype V] {G : SimpleGraph V} {U H : Finset V}
    (hH : IsConnectedSubset G H) (hHU : H ⊆ U)
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, PartialDecisionTree G C)
    (hAvoid : Disjoint H (PartialDecisionTree.node hU r hr children).queriedSet)
    {C₁ C₂ : Finset V} (hC₁ : C₁ ∈ componentsAfterDelete G U {r})
    (hC₂ : C₂ ∈ componentsAfterDelete G U {r})
    (hQ₁ : ∃ q ∈ (children C₁ hC₁).queriedSet, q ∈ subgraphNeighbors G H)
    (hQ₂ : ∃ q ∈ (children C₂ hC₂).queriedSet, q ∈ subgraphNeighbors G H) :
    C₁ = C₂ := by
  have hrNotH : r ∉ H := by
    intro hrH
    exact Finset.disjoint_left.mp hAvoid hrH
      (PartialDecisionTree.root_mem_queriedSet hU r hr children)
  obtain ⟨Cstar, hCstar, _, hAll⟩ := neighbor_in_same_component_as_subgraph hH hHU hrNotH
  obtain ⟨q₁, hq₁Q, hq₁N⟩ := hQ₁
  obtain ⟨q₂, hq₂Q, hq₂N⟩ := hQ₂
  have hq₁C₁ : q₁ ∈ C₁ := (children C₁ hC₁).queriedSet_subset hq₁Q
  have hq₂C₂ : q₂ ∈ C₂ := (children C₂ hC₂).queriedSet_subset hq₂Q
  obtain ⟨hq₁U, hq₁NotR⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC₁ hq₁C₁
  obtain ⟨hq₂U, hq₂NotR⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC₂ hq₂C₂
  have hq₁InStar : q₁ ∈ Cstar :=
    hAll q₁ hq₁U (Finset.notMem_singleton.mp hq₁NotR) (mem_subgraphNeighbors.mp hq₁N).2
  have hq₂InStar : q₂ ∈ Cstar :=
    hAll q₂ hq₂U (Finset.notMem_singleton.mp hq₂NotR) (mem_subgraphNeighbors.mp hq₂N).2
  have hEq₁ : C₁ = Cstar := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (pairwiseDisjoint_componentsAfterDelete G U {r} hC₁ hCstar hne) hq₁C₁ hq₁InStar
  have hEq₂ : C₂ = Cstar := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (pairwiseDisjoint_componentsAfterDelete G U {r} hC₂ hCstar hne) hq₂C₂ hq₂InStar
  exact hEq₁.trans hEq₂.symm

/-- **Lemma 4 (`neighborsPathLemma`, `main.tex:389-394`, Appendix `main.tex:1020-1027`)**:
Let `H` be a connected subgraph of `G` and `D` a partial decision tree on `U` (`H ⊆ U`) having no
queries to vertices of `H`. Then the set `Q` of all queries in `D` to vertices of `N_G(H)` is
totally ordered under `D.isAncestor`, so the minimal subtree `D⟨Q⟩` forms a path in `D`. -/
theorem neighborsPath_totallyOrdered [Fintype V] {G : SimpleGraph V} {U H : Finset V}
    (hH : IsConnectedSubset G H) (hHU : H ⊆ U)
    (D : PartialDecisionTree G U) (hAvoid : Disjoint H D.queriedSet)
    {q₁ q₂ : V} (hq₁Q : q₁ ∈ D.queriedSet) (hq₁N : q₁ ∈ subgraphNeighbors G H)
    (hq₂Q : q₂ ∈ D.queriedSet) (hq₂N : q₂ ∈ subgraphNeighbors G H) :
    D.isAncestor q₁ q₂ ∨ D.isAncestor q₂ q₁ := by
  induction D with
  | stop hU =>
    rw [PartialDecisionTree.queriedSet_stop] at hq₁Q
    exact absurd hq₁Q (Finset.notMem_empty _)
  | @node U hU r hr children ih =>
    by_cases h1 : q₁ = r
    · left
      exact Or.inl ⟨h1, hq₂Q⟩
    · by_cases h2 : q₂ = r
      · right
        exact Or.inl ⟨h2, hq₁Q⟩
      · rw [PartialDecisionTree.mem_queriedSet_node_iff] at hq₁Q hq₂Q
        obtain ⟨C₁, hC₁, hq₁C₁⟩ := hq₁Q.resolve_left h1
        obtain ⟨C₂, hC₂, hq₂C₂⟩ := hq₂Q.resolve_left h2
        have hEq : C₁ = C₂ := neighborsPath_atMostOneChild hH hHU hU r hr children hAvoid
          hC₁ hC₂ ⟨q₁, hq₁C₁, hq₁N⟩ ⟨q₂, hq₂C₂, hq₂N⟩
        subst hEq
        have hrNotH : r ∉ H := by
          intro hrH
          exact Finset.disjoint_left.mp hAvoid hrH
            (PartialDecisionTree.root_mem_queriedSet hU r hr children)
        obtain ⟨Cstar, hCstar, hHsub, hAll⟩ :=
          neighbor_in_same_component_as_subgraph hH hHU hrNotH
        have hq₁InC₁ : q₁ ∈ C₁ := (children C₁ hC₁).queriedSet_subset hq₁C₁
        obtain ⟨hq₁U, hq₁NotR⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC₁ hq₁InC₁
        have hq₁Star :=
          hAll q₁ hq₁U (Finset.notMem_singleton.mp hq₁NotR) (mem_subgraphNeighbors.mp hq₁N).2
        have hC₁Eq : C₁ = Cstar := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (pairwiseDisjoint_componentsAfterDelete G U {r} hC₁ hCstar hne) hq₁InC₁ hq₁Star
        have hHC₁ : H ⊆ C₁ := hC₁Eq ▸ hHsub
        have hAvoidC₁ : Disjoint H (children C₁ hC₁).queriedSet := by
          rw [Finset.disjoint_left]
          intro v hvH hvQ
          have hvRootQ : v ∈ (PartialDecisionTree.node hU r hr children).queriedSet :=
            (PartialDecisionTree.mem_queriedSet_node_iff hU r hr children).mpr
              (Or.inr ⟨C₁, hC₁, hvQ⟩)
          exact Finset.disjoint_left.mp hAvoid hvH hvRootQ
        rcases ih C₁ hC₁ hHC₁ hAvoidC₁ hq₁C₁ hq₂C₂ with hA | hA
        · exact Or.inl (Or.inr ⟨C₁, hC₁, hA⟩)
        · exact Or.inr (Or.inr ⟨C₁, hC₁, hA⟩)

end NeighborsPath

end Papers.arxiv_2511_06564
