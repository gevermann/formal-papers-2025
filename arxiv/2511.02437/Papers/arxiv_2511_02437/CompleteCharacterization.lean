/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. M. D. Chan, D. T. Crommelin, M. R. H.
   Mandjes, "Asymptotic behavior for a general class of spreading models", arXiv:2511.02437
   (v1), https://arxiv.org/abs/2511.02437v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Kernel
public import Papers.arxiv_2511_02437.IntegrabilityInterdependence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Complete Asymptotic Characterization, Equivalent DAG Models, and Initial-State Sensitivity

This module formalizes Section 3.2.4 (Proposition 1 and Corollary 1) and Appendix A (reverse
topological kernel uniqueness proof of Corollary 1) of K. M. D. Chan, D. T. Crommelin, and
M. R. H. Mandjes, *"Asymptotic behavior for a general class of spreading models"*
(`arXiv:2511.02437v1`), together with the 3-state mutual-annihilation counterexample showing how
initial-state sensitivity arises when a dependency cycle's persistent successor lies inside the
cycle.

## Main declarations

- `Papers.arxiv_2511_02437.isStepKernel_one_reverse_setOf_iff`,
  `Papers.arxiv_2511_02437.setOf_eq_reverse_acyclicKernel_of_forall_iff`,
  `Papers.arxiv_2511_02437.eq_of_forall_iff_forall_adj_not`
- `Papers.arxiv_2511_02437.DispersionModel.reducedDependencyGraph`,
  `Papers.arxiv_2511_02437.DispersionModel.sinkReducedDependencyGraph`,
  `Papers.arxiv_2511_02437.DispersionModel.restrictDependencyGraph`
- Inside `Papers.arxiv_2511_02437.DispersionModel.IsSolution`:
  `exists_equivalent_dag_model`, `exists_equivalent_dag_model_of_acyclic_subdigraph`,
  `isPersistent_iff_acyclicKernel_reducedDependencyGraph`,
  `isPersistent_iff_acyclicKernel_sinkReducedDependencyGraph`
- `Papers.arxiv_2511_02437.asymptotic_characterization_eq_of_common_dag`,
  `Papers.arxiv_2511_02437.asymptotic_characterization_eq_of_dependencyGraph_eq_of_isAcyclic`,
  `Papers.arxiv_2511_02437.asymptotic_characterization_eq_of_sinkReducedDependencyGraph_eq`
- `Papers.arxiv_2511_02437.mutualCycleModel`,
  `Papers.arxiv_2511_02437.exists_mutualCycleModel_solutions_opposite_characterization`, and
  `exists_mutualCycleModel_same_support_same_init_opposite_characterization`

## Source correspondence

- `main.tex`:
  - Section 3.2.4, Proposition 1 (`\label{prop:equivalent_model}`, lines 837–873):
    `DispersionModel.IsSolution.exists_equivalent_dag_model`,
    `DispersionModel.IsSolution.exists_equivalent_dag_model_of_acyclic_subdigraph`,
    `DispersionModel.reducedDependencyGraph`, `DispersionModel.isAcyclic_reducedDependencyGraph`,
    `not_isAcyclic_of_transitionGraph_eq_of_dependencyGraph_le_mutualCycleModel`.
  - Section 3.2.4, Corollary 1 (`\label{cor:complete_char}`, lines 877–881) & Appendix A proof
    (lines 1842–1860): `Digraph.acyclicKernel`, `Digraph.IsAcyclic.existsUnique_isStepKernel_one`,
    `setOf_eq_reverse_acyclicKernel_of_forall_iff`, `eq_of_forall_iff_forall_adj_not`,
    `DispersionModel.IsSolution.isPersistent_iff_acyclicKernel_reducedDependencyGraph`,
    `DispersionModel.IsSolution.isPersistent_iff_acyclicKernel_sinkReducedDependencyGraph`,
    `asymptotic_characterization_eq_of_common_dag`,
    `asymptotic_characterization_eq_of_dependencyGraph_eq_of_isAcyclic`,
    `asymptotic_characterization_eq_of_sinkReducedDependencyGraph_eq`,
    `exists_mutualCycleModel_solutions_opposite_characterization`,
    `exists_mutualCycleModel_same_support_same_init_opposite_characterization`.

## Formalization Notes

- **Section 3.2.4, Corollary 1 (`\label{cor:complete_char}`, `main.tex` lines 880–881; cf.
  Proposition 1 Case 1 proof, lines 853 & 863–864)**:
  1. Proposition 1's existence statement holds unconditionally
     (`IsSolution.exists_equivalent_dag_model`), although in Case 1 ($s'_C \in C$) of the proof's
     edge-removal construction, purely deleting dependency arcs cannot turn a non-sink $s'_C$ into
     a dependency sink while keeping the same transition graph
     (`not_isAcyclic_of_transitionGraph_eq_of_dependencyGraph_le_mutualCycleModel`); rerouting
     outgoing interactions via the three-layer construction in
     `IsSolution.exists_equivalent_dag_model` resolves Case 1 unconditionally, while Case 2
     ($s'_C \notin C$) is realized directly by edge deletion (`restrictDependencyGraph`).
  2. In Corollary 1's second paragraph (lines 880–881), initial-state and rate-magnitude
     independence holds whenever the cycle-breaking persistent successors yield a common reduced
     DAG (`asymptotic_characterization_eq_of_common_dag`,
     `asymptotic_characterization_eq_of_sinkReducedDependencyGraph_eq`), whereas when a cycle's
     persistent successor lies inside the cycle ($s'_C \in C$), which vertex persists can depend
     both on $y(0) \in (0, 1)^V$ (`exists_mutualCycleModel_solutions_opposite_characterization`)
     and on the positive rate magnitudes at identical $y(0) = (1/3, 1/3, 1/3)$
     (`exists_mutualCycleModel_same_support_same_init_opposite_characterization`).
-/

public section

namespace Papers.arxiv_2511_02437

open Digraph Filter Finset Function Relation Topology

/-! ### Reverse-topological kernel uniqueness on finite DAGs via `Digraph.acyclicKernel` -/

section KernelUniqueness
variable {V : Type*}

/-- If `D.induce S` is acyclic and every arc leaving `Sᶜ` enters a sink of `D`, then `D` is
acyclic. -/
theorem isAcyclic_of_induce_of_forall_adj_isSink {D : Digraph V} {S : Set V}
    (hS : (D.induce S).IsAcyclic) (hsink : ∀ u ∉ S, ∀ v : V, D.Adj u v → D.IsSink v) :
    D.IsAcyclic := by
  have hmem : ∀ {a b c : V}, D.Adj a b → D.Adj b c → a ∈ S := fun {a b c} hab hbc ↦ by
    by_contra ha; exact hsink a ha b hab c hbc
  have hlift : ∀ {a b : V}, TransGen D.Adj a b → (∃ c : V, D.Adj b c) →
      ∃ ha : a ∈ S, ∀ hb : b ∈ S, TransGen (D.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab; induction hab with
    | single hab =>
      rintro ⟨c, hbc⟩; exact ⟨hmem hab hbc, fun _ ↦ .single (Digraph.induce_adj.mpr hab)⟩
    | @tail x y _ hxy ih =>
      rintro ⟨c, hyc⟩; obtain ⟨ha, htr⟩ := ih ⟨y, hxy⟩
      exact ⟨ha, fun _ ↦ (htr (hmem hxy hyc)).tail (Digraph.induce_adj.mpr hxy)⟩
  intro v hvv; obtain ⟨c, hvc, _⟩ := TransGen.head'_iff.mp hvv
  obtain ⟨hv, htr⟩ := hlift hvv ⟨c, hvc⟩; exact hS ⟨v, hv⟩ (htr hv)

/-- A predicate `P : V → Prop` satisfies the outgoing-neighbor recursion
`∀ i, P i ↔ ∀ j, D.Adj i j → ¬ P j` if and only if `{i : V | P i}` is a `1`-kernel of the converse
digraph `D.reverse`. -/
theorem isStepKernel_one_reverse_setOf_iff {D : Digraph V} {P : V → Prop} :
    D.reverse.IsStepKernel 1 {i : V | P i} ↔
      ∀ i : V, P i ↔ ∀ j : V, D.Adj i j → ¬ P j := by
  refine ⟨fun hK i ↦ by simpa only [Set.mem_ofPred, reverse_adj] using hK.mem_iff_of_one,
    fun hP ↦ isStepKernel_one_iff.mpr ⟨fun j hj i hi hji ↦ (hP i).mp hi j hji hj,
      Set.eq_univ_iff_forall.mpr fun i ↦ ?_⟩⟩
  by_cases hi : P i
  · exact .inl hi
  · have hnot : ¬ ∀ j : V, D.Adj i j → ¬ P j := mt (hP i).mpr hi
    push Not at hnot
    obtain ⟨j, hij, hj⟩ := hnot
    exact mem_closedOutImage_iff.mpr (.inr ⟨j, hj, hij⟩)

/-- On a finite acyclic digraph `D`, any predicate `P : V → Prop` satisfying
`∀ i, P i ↔ ∀ j, D.Adj i j → ¬ P j` coincides with membership in `D.reverse.acyclicKernel`. -/
theorem setOf_eq_reverse_acyclicKernel_of_forall_iff [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {P : V → Prop} (hP : ∀ i : V, P i ↔ ∀ j : V, D.Adj i j → ¬ P j) :
    {i : V | P i} = D.reverse.acyclicKernel :=
  hD.reverse.eq_acyclicKernel_of_isStepKernel_one (isStepKernel_one_reverse_setOf_iff.mpr hP)

/-- On a finite acyclic digraph `D`, at most one predicate satisfies
`P i ↔ ∀ j, D.Adj i j → ¬ P j`. -/
theorem eq_of_forall_iff_forall_adj_not [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    {P₁ P₂ : V → Prop} (h₁ : ∀ i : V, P₁ i ↔ ∀ j : V, D.Adj i j → ¬ P₁ j)
    (h₂ : ∀ i : V, P₂ i ↔ ∀ j : V, D.Adj i j → ¬ P₂ j) : P₁ = P₂ := by
  funext i
  have hset : ({x : V | P₁ x} : Set V) = {x : V | P₂ x} :=
    (setOf_eq_reverse_acyclicKernel_of_forall_iff hD h₁).trans
      (setOf_eq_reverse_acyclicKernel_of_forall_iff hD h₂).symm
  exact propext (Set.ext_iff.mp hset i)

end KernelUniqueness

/-! ### Reduced dependency graphs, Proposition 1, and Corollary 1 -/

namespace DispersionModel
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reduced dependency digraph constructed by removing all outgoing dependency edges from
persistent states and all outgoing dependency edges except `w u` from states `u` having a
persistent dependency successor. -/
def reducedDependencyGraph (M : DispersionModel V) (y : ℝ → V → ℝ) (w : V → V) : Digraph V where
  Adj u v := ¬ IsPersistent y u ∧ M.dependencyGraph.Adj u v ∧
    (M.HasPersistentDependencySuccessor y u → v = w u)

lemma reducedDependencyGraph_def (M : DispersionModel V) (y : ℝ → V → ℝ) (w : V → V) :
    M.reducedDependencyGraph y w = ⟨fun u v ↦ ¬ IsPersistent y u ∧ M.dependencyGraph.Adj u v ∧
      (M.HasPersistentDependencySuccessor y u → v = w u)⟩ := by rfl

@[simp, grind =] theorem reducedDependencyGraph_adj (M : DispersionModel V) (y : ℝ → V → ℝ)
    (w : V → V) (u v : V) : (M.reducedDependencyGraph y w).Adj u v ↔
      ¬ IsPersistent y u ∧ M.dependencyGraph.Adj u v ∧
        (M.HasPersistentDependencySuccessor y u → v = w u) := by rfl

/-- `M.reducedDependencyGraph y w` is a spanning subdigraph of `M.dependencyGraph`. -/
theorem reducedDependencyGraph_le (M : DispersionModel V) (y : ℝ → V → ℝ) (w : V → V) :
    M.reducedDependencyGraph y w ≤ M.dependencyGraph := by
  intro u v h
  exact ((M.reducedDependencyGraph_adj y w u v).mp h).2.1

/-- Under `M.IsDagMinus y`, if `w u` selects a persistent dependency successor of `u` whenever `u`
has one, then `M.reducedDependencyGraph y w` is acyclic. -/
theorem isAcyclic_reducedDependencyGraph (M : DispersionModel V) {y : ℝ → V → ℝ} {w : V → V}
    (hdagm : M.IsDagMinus y)
    (hw : ∀ u : V, M.HasPersistentDependencySuccessor y u →
      M.dependencyGraph.Adj u (w u) ∧ IsPersistent y (w u)) :
    (M.reducedDependencyGraph y w).IsAcyclic := by
  let S : Set V := {u : V | ¬ M.HasPersistentDependencySuccessor y u}
  have hle : (M.reducedDependencyGraph y w).induce S ≤ M.dependencyGraph.induce S :=
    fun _ _ h ↦ Digraph.induce_adj.mpr
      ((M.reducedDependencyGraph_adj y w _ _).mp (Digraph.induce_adj.mp h)).2.1
  refine isAcyclic_of_induce_of_forall_adj_isSink
    (((M.isDagMinus_iff_isAcyclic_induce y).mp hdagm).anti hle) fun u hu v huv z hvz ↦ ?_
  have hpers : M.HasPersistentDependencySuccessor y u := not_not.mp hu
  have huv' := (M.reducedDependencyGraph_adj y w u v).mp huv
  have hvz' := (M.reducedDependencyGraph_adj y w v z).mp hvz
  exact hvz'.1 (huv'.2.2 hpers ▸ (hw u hpers).2)

/-- The sink-reduced dependency digraph of `M`, obtained by removing outgoing dependency edges to
non-sinks from every state that has a dependency edge to a sink. -/
def sinkReducedDependencyGraph (M : DispersionModel V) : Digraph V where
  Adj u v := M.dependencyGraph.Adj u v ∧
    ((∃ k : V, M.dependencyGraph.Adj u k ∧ M.dependencyGraph.IsSink k) → M.dependencyGraph.IsSink v)

lemma sinkReducedDependencyGraph_def (M : DispersionModel V) :
    M.sinkReducedDependencyGraph = ⟨fun u v ↦ M.dependencyGraph.Adj u v ∧
      ((∃ k : V, M.dependencyGraph.Adj u k ∧ M.dependencyGraph.IsSink k) →
        M.dependencyGraph.IsSink v)⟩ := by rfl

@[simp, grind =] theorem sinkReducedDependencyGraph_adj (M : DispersionModel V) (u v : V) :
    M.sinkReducedDependencyGraph.Adj u v ↔ M.dependencyGraph.Adj u v ∧
      ((∃ k : V, M.dependencyGraph.Adj u k ∧ M.dependencyGraph.IsSink k) →
        M.dependencyGraph.IsSink v) := by rfl

/-- `M.sinkReducedDependencyGraph` is a spanning subdigraph of `M.dependencyGraph`. -/
theorem sinkReducedDependencyGraph_le (M : DispersionModel V) :
    M.sinkReducedDependencyGraph ≤ M.dependencyGraph := by
  intro u v h
  exact ((M.sinkReducedDependencyGraph_adj u v).mp h).1

/-- `M.sinkReducedDependencyGraph` has the exact same sinks as `M.dependencyGraph`. -/
theorem isSink_sinkReducedDependencyGraph_iff (M : DispersionModel V) (u : V) :
    M.sinkReducedDependencyGraph.IsSink u ↔ M.dependencyGraph.IsSink u := by
  refine ⟨fun h v huv ↦ ?_, Digraph.IsSink.anti M.sinkReducedDependencyGraph_le⟩
  by_cases hex : ∃ k : V, M.dependencyGraph.Adj u k ∧ M.dependencyGraph.IsSink k
  · obtain ⟨k, huk, hsink⟩ := hex
    exact h k ((M.sinkReducedDependencyGraph_adj u k).mpr ⟨huk, fun _ ↦ hsink⟩)
  · exact h v ((M.sinkReducedDependencyGraph_adj u v).mpr ⟨huv, fun h' ↦ (hex h').elim⟩)

/-- `M.sinkReducedDependencyGraph` is acyclic if and only if the subdigraph of `M.dependencyGraph`
induced on states without a dependency edge to a sink is acyclic. -/
theorem isAcyclic_sinkReducedDependencyGraph_iff (M : DispersionModel V) :
    M.sinkReducedDependencyGraph.IsAcyclic ↔
      (M.dependencyGraph.induce
        {j : V | ¬ ∃ k : V, M.dependencyGraph.Adj j k ∧ M.dependencyGraph.IsSink k}).IsAcyclic := by
  let S : Set V := {j : V | ¬ ∃ k : V, M.dependencyGraph.Adj j k ∧ M.dependencyGraph.IsSink k}
  refine ⟨fun hacyc ↦ ?_, fun hacycS ↦ ?_⟩
  · let ι : (M.dependencyGraph.induce S).Hom M.sinkReducedDependencyGraph :=
      ⟨Subtype.val, fun {x y} hxy ↦ (M.sinkReducedDependencyGraph_adj x.1 y.1).mpr
        ⟨Digraph.induce_adj.mp hxy, fun hex ↦ (x.2 hex).elim⟩⟩
    exact ι.isAcyclic_of_codomain hacyc
  · have hle : M.sinkReducedDependencyGraph.induce S ≤ M.dependencyGraph.induce S :=
      fun _ _ h ↦ Digraph.induce_adj.mpr
        ((M.sinkReducedDependencyGraph_adj _ _).mp (Digraph.induce_adj.mp h)).1
    exact isAcyclic_of_induce_of_forall_adj_isSink (hacycS.anti hle) fun u hu v huv z hvz ↦ by
      have huv' := (M.sinkReducedDependencyGraph_adj u v).mp huv
      have hvz' := (M.sinkReducedDependencyGraph_adj v z).mp hvz
      exact (huv'.2 (not_not.mp hu)) z hvz'.1

/-- Construct a modified `DispersionModel V` restricting `M.dependencyGraph` to `G'` while
preserving `M.transitionGraph` whenever `G'` creates no new dependency sinks. -/
noncomputable def restrictDependencyGraph (M : DispersionModel V) (G' : Digraph V) :
    DispersionModel V :=
  have : DecidableRel G'.Adj := Classical.decRel G'.Adj
  ofOffDiag (fun v u m ↦ if G'.Adj u m then ∑ k : V, M.rate v u k else 0)
    fun v u _ _ ↦ by split_ifs <;> [exact sum_nonneg fun k _ ↦ M.rate_nonneg v u k; exact le_rfl]

/-- For any spanning subdigraph `G' ≤ M.dependencyGraph`,
`(M.restrictDependencyGraph G').dependencyGraph = G'`. -/
@[simp] theorem dependencyGraph_restrictDependencyGraph (M : DispersionModel V) {G' : Digraph V}
    (hG' : G' ≤ M.dependencyGraph) : (M.restrictDependencyGraph G').dependencyGraph = G' := by
  classical
  ext u m; rw [dependencyGraph_adj, (M.restrictDependencyGraph G').diag_rate_pos_iff]
  dsimp [restrictDependencyGraph]
  refine ⟨fun ⟨v, hvu, hpos⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · rw [ofOffDiag_rate_of_ne _ _ m hvu] at hpos
    by_contra hnot; simp [hnot] at hpos
  · obtain ⟨v, hvu, hpos⟩ := M.diag_rate_pos_iff.mp ((M.dependencyGraph_adj u m).mp (hG' hadj))
    refine ⟨v, hvu, ?_⟩; rw [ofOffDiag_rate_of_ne _ _ m hvu]; simp only [hadj, ↓reduceIte]
    exact sum_pos' (fun k _ ↦ M.rate_nonneg v u k) ⟨m, mem_univ m, hpos⟩

/-- For any `G'` whose sinks are sinks of `M.dependencyGraph`,
`(M.restrictDependencyGraph G').transitionGraph = M.transitionGraph`. -/
@[simp] theorem transitionGraph_restrictDependencyGraph (M : DispersionModel V) {G' : Digraph V}
    (hsink : ∀ u : V, G'.IsSink u → M.dependencyGraph.IsSink u) :
    (M.restrictDependencyGraph G').transitionGraph = M.transitionGraph := by
  classical
  ext u v; simp only [transitionGraph_adj]
  dsimp [restrictDependencyGraph]
  refine and_congr_right fun huv ↦ ⟨fun ⟨m, hpos⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [ofOffDiag_rate_of_ne _ _ m (Ne.symm huv)] at hpos
    split_ifs at hpos with hadj
    · obtain ⟨k, _, hk⟩ := (sum_pos_iff_of_nonneg fun k _ ↦ M.rate_nonneg v u k).mp hpos
      exact ⟨k, hk⟩
    · exact (lt_irrefl 0 hpos).elim
  · have hnot_sink_M : ¬ M.dependencyGraph.IsSink u := by
      rw [M.isSink_dependencyGraph_iff_isSink_transitionGraph u, not_isSink_iff]
      exact ⟨v, M.transitionGraph_adj u v |>.mpr ⟨huv, k, hk⟩⟩
    obtain ⟨m, hadj⟩ := not_isSink_iff.mp fun hs ↦ hnot_sink_M (hsink u hs)
    refine ⟨m, ?_⟩; rw [ofOffDiag_rate_of_ne _ _ m (Ne.symm huv)]; simp only [hadj, ↓reduceIte]
    exact sum_pos' (fun l _ ↦ M.rate_nonneg v u l) ⟨k, mem_univ k, hk⟩

namespace IsSolution
variable {M : DispersionModel V} {y : ℝ → V → ℝ}

/-- Persistence along `y` satisfies the kernel recursion on `M.reducedDependencyGraph y w`. -/
theorem isPersistent_iff_forall_reducedDependencyGraph_adj_isVanishing (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (hdagm : M.IsDagMinus y) {w : V → V}
    (hw : ∀ u : V, M.HasPersistentDependencySuccessor y u →
      M.dependencyGraph.Adj u (w u) ∧ IsPersistent y (w u)) (i : V) :
    IsPersistent y i ↔ ∀ j : V, (M.reducedDependencyGraph y w).Adj i j → IsVanishing y j := by
  refine ⟨fun hp j hadj ↦ (((M.reducedDependencyGraph_adj y w i j).mp hadj).1 hp).elim,
    fun hall ↦ (hy.not_isVanishing_iff_isPersistent hacyc i).mp fun hvan ↦ ?_⟩
  have hpers := (hy.isVanishing_iff_hasPersistentDependencySuccessor hacyc hdagm i).mp hvan
  exact (hw i hpers).2.not_isVanishing
    (hall (w i) ((M.reducedDependencyGraph_adj y w i (w i)).mpr
      ⟨hvan.not_isPersistent, (hw i hpers).1, fun _ ↦ rfl⟩))

/-- Under `M.transitionGraph.IsAcyclic` and `M.IsDagMinus y`, for any persistent-successor selector
`w`, persistence of every state `i` coincides with membership in the canonical DAG kernel
`(M.reducedDependencyGraph y w).reverse.acyclicKernel`. -/
theorem isPersistent_iff_acyclicKernel_reducedDependencyGraph (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (hdagm : M.IsDagMinus y) {w : V → V}
    (hw : ∀ u : V, M.HasPersistentDependencySuccessor y u →
      M.dependencyGraph.Adj u (w u) ∧ IsPersistent y (w u)) (i : V) :
    IsPersistent y i ↔ i ∈ (M.reducedDependencyGraph y w).reverse.acyclicKernel := by
  have hG' := M.isAcyclic_reducedDependencyGraph hdagm hw
  have hrec : ∀ u : V, IsPersistent y u ↔
      ∀ j : V, (M.reducedDependencyGraph y w).Adj u j → ¬ IsPersistent y j := fun u ↦
    (hy.isPersistent_iff_forall_reducedDependencyGraph_adj_isVanishing hacyc hdagm hw u).trans
      (forall_congr' fun j ↦ imp_congr_right fun _ ↦
        (hy.not_isPersistent_iff_isVanishing hacyc j).symm)
  exact Set.ext_iff.mp (setOf_eq_reverse_acyclicKernel_of_forall_iff hG' hrec) i

/-- When `M.transitionGraph` is acyclic and `M.sinkReducedDependencyGraph` is acyclic, persistence
along `y` satisfies the kernel recursion on `M.sinkReducedDependencyGraph`. -/
theorem isPersistent_iff_forall_sinkReducedDependencyGraph_adj_isVanishing (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic)
    (hsink_acyc : M.sinkReducedDependencyGraph.IsAcyclic) (i : V) :
    IsPersistent y i ↔ ∀ j : V, M.sinkReducedDependencyGraph.Adj i j → IsVanishing y j := by
  have hdagm := hy.isDagMinus_of_isAcyclic_induce_not_adj_isSink hacyc
    (M.isAcyclic_sinkReducedDependencyGraph_iff.mp hsink_acyc)
  refine ⟨fun hp j hadj ↦ hy.isVanishing_of_isPersistent_of_dependencyGraph_adj hacyc hp
    ((M.sinkReducedDependencyGraph_adj i j).mp hadj).1, fun hall ↦ ?_⟩
  by_cases hex : ∃ k : V, M.dependencyGraph.Adj i k ∧ M.dependencyGraph.IsSink k
  · obtain ⟨k, hik, hsink⟩ := hex
    exact ((hy.isPersistent_of_isSink_dependencyGraph hacyc hsink).not_isVanishing
      (hall k ((M.sinkReducedDependencyGraph_adj i k).mpr ⟨hik, fun _ ↦ hsink⟩))).elim
  · rw [hy.isPersistent_iff_forall_dependencyGraph_adj_isVanishing hacyc hdagm i]
    exact fun j hij ↦
      hall j ((M.sinkReducedDependencyGraph_adj i j).mpr ⟨hij, fun h' ↦ (hex h').elim⟩)

/-- When `M.transitionGraph` and `M.sinkReducedDependencyGraph` are both acyclic, persistence of
every state `i` coincides with membership in the canonical DAG kernel
`M.sinkReducedDependencyGraph.reverse.acyclicKernel`, independently of the trajectory `y`. -/
theorem isPersistent_iff_acyclicKernel_sinkReducedDependencyGraph (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic)
    (hsink_acyc : M.sinkReducedDependencyGraph.IsAcyclic) (i : V) :
    IsPersistent y i ↔ i ∈ M.sinkReducedDependencyGraph.reverse.acyclicKernel := by
  have hrec : ∀ u : V, IsPersistent y u ↔
      ∀ j : V, M.sinkReducedDependencyGraph.Adj u j → ¬ IsPersistent y j := fun u ↦
    (hy.isPersistent_iff_forall_sinkReducedDependencyGraph_adj_isVanishing hacyc
      hsink_acyc u).trans
      (forall_congr' fun j ↦ imp_congr_right fun _ ↦
        (hy.not_isPersistent_iff_isVanishing hacyc j).symm)
  exact Set.ext_iff.mp (setOf_eq_reverse_acyclicKernel_of_forall_iff hsink_acyc hrec) i

/-- Spanning-subdigraph form of the equivalent-model reduction: if `G' ≤ M.dependencyGraph` is
acyclic, creates no new sinks, and preserves the persistence recursion of `y`, then
`M.restrictDependencyGraph G'` has identical transition graph, dependency graph `G'`, and identical
asymptotic characterization on all of its solutions. -/
theorem exists_equivalent_dag_model_of_acyclic_subdigraph (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {G' : Digraph V} (hG'_le : G' ≤ M.dependencyGraph)
    (hG'_acyc : G'.IsAcyclic) (hsink : ∀ u : V, G'.IsSink u → M.dependencyGraph.IsSink u)
    (hrec : ∀ i : V, IsPersistent y i ↔ ∀ j : V, G'.Adj i j → IsVanishing y j) :
    ∃ M' : DispersionModel V, M'.transitionGraph = M.transitionGraph ∧
      M'.dependencyGraph = G' ∧ M'.dependencyGraph.IsAcyclic ∧
      ∀ (y' : ℝ → V → ℝ), M'.IsSolution y' →
        (∀ i : V, IsPersistent y' i ↔ IsPersistent y i) ∧
          (∀ i : V, IsVanishing y' i ↔ IsVanishing y i) := by
  let M' := M.restrictDependencyGraph G'
  have htrans : M'.transitionGraph = M.transitionGraph :=
    M.transitionGraph_restrictDependencyGraph hsink
  have hdep : M'.dependencyGraph = G' := M.dependencyGraph_restrictDependencyGraph hG'_le
  have hacyc' : M'.transitionGraph.IsAcyclic := htrans.symm ▸ hacyc
  have hdep_acyc' : M'.dependencyGraph.IsAcyclic := hdep.symm ▸ hG'_acyc
  refine ⟨M', htrans, hdep, hdep_acyc', fun y' hy' ↦ ?_⟩
  have hdagm' : M'.IsDagMinus y' := M'.isDagMinus_of_isAcyclic_dependencyGraph y' hdep_acyc'
  have hrec_y : ∀ i : V, IsPersistent y i ↔ ∀ j : V, G'.Adj i j → ¬ IsPersistent y j := fun i ↦
    (hrec i).trans (forall_congr' fun j ↦ imp_congr_right fun _ ↦
      (hy.not_isPersistent_iff_isVanishing hacyc j).symm)
  have hrec_y' : ∀ i : V, IsPersistent y' i ↔ ∀ j : V, G'.Adj i j → ¬ IsPersistent y' j := by
    intro i
    rw [← hdep, hy'.isPersistent_iff_forall_dependencyGraph_adj_isVanishing hacyc' hdagm' i]
    exact forall_congr' fun j ↦ imp_congr_right fun _ ↦
      (hy'.not_isPersistent_iff_isVanishing hacyc' j).symm
  have hEq : IsPersistent y' = IsPersistent y :=
    eq_of_forall_iff_forall_adj_not hG'_acyc hrec_y' hrec_y
  have hpers_iff : ∀ i : V, IsPersistent y' i ↔ IsPersistent y i :=
    fun i ↦ (congrFun hEq i).to_iff
  refine ⟨hpers_iff, fun i ↦ ?_⟩
  rw [← hy'.not_isPersistent_iff_isVanishing hacyc' i,
    ← hy.not_isPersistent_iff_isVanishing hacyc i, hpers_iff i]

/-- Existence of an equivalent dispersion model with acyclic dependency graph: for any solution `y`
of `M` satisfying `M.transitionGraph.IsAcyclic` (including whenever `M.IsDagMinus y` also holds),
there exists an interaction-driven dispersion model `M'` with
`M'.transitionGraph = M.transitionGraph`, acyclic dependency graph `M'.dependencyGraph`, and
identical asymptotic characterization on every solution `y'` of `M'`. -/
theorem exists_equivalent_dag_model (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) :
    ∃ M' : DispersionModel V, M'.transitionGraph = M.transitionGraph ∧
      M'.dependencyGraph.IsAcyclic ∧
      ∀ (y' : ℝ → V → ℝ), M'.IsSolution y' →
        (∀ i : V, IsPersistent y' i ↔ IsPersistent y i) ∧
          (∀ i : V, IsVanishing y' i ↔ IsVanishing y i) := by
  classical
  have hne : Nonempty V := by
    by_contra! hempty
    have hsum := hy.sum_init
    simp at hsum
  obtain ⟨s₀, hs₀⟩ := hacyc.exists_isSink
  have hs₀_pers : IsPersistent y s₀ := hy.isPersistent_of_isSink hacyc hs₀
  by_cases hexZ : ∃ z : V, IsVanishing y z
  · obtain ⟨z₀, hz₀⟩ := hexZ
    have hz₀_not_sink : ¬ M.transitionGraph.IsSink z₀ :=
      fun hs ↦ hz₀.not_isPersistent (hy.isPersistent_of_isSink hacyc hs)
    let partner : V → V := fun u ↦ if IsVanishing y u then s₀ else z₀
    let M' : DispersionModel V :=
      ofOffDiag (fun v u m ↦ if m = partner u then ∑ l : V, M.rate v u l else 0) fun v u _ _ ↦ by
        split_ifs <;> [exact sum_nonneg fun l _ ↦ M.rate_nonneg v u l; exact le_rfl]
    have htrans : M'.transitionGraph = M.transitionGraph := by
      ext u v; simp only [transitionGraph_adj]
      refine and_congr_right fun huv ↦ ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨l, hl⟩ ↦ ⟨partner u, ?_⟩⟩
      · dsimp [M'] at hm; rw [ofOffDiag_rate_of_ne _ _ m (Ne.symm huv)] at hm
        split_ifs at hm with hmp
        · obtain ⟨l, _, hl⟩ := (sum_pos_iff_of_nonneg fun l _ ↦ M.rate_nonneg v u l).mp hm
          exact ⟨l, hl⟩
        · exact (lt_irrefl 0 hm).elim
      · dsimp [M']; rw [ofOffDiag_rate_of_ne _ _ (partner u) (Ne.symm huv)]
        simp only [↓reduceIte]
        exact sum_pos' (fun j _ ↦ M.rate_nonneg v u j) ⟨l, mem_univ l, hl⟩
    have hdep_adj : ∀ u m : V, M'.dependencyGraph.Adj u m ↔
        m = partner u ∧ ¬ M.transitionGraph.IsSink u := fun u m ↦ by
      rw [dependencyGraph_adj, M'.diag_rate_pos_iff]
      refine ⟨fun ⟨v, hvu, hpos⟩ ↦ ?_, fun ⟨hm, hns⟩ ↦ ?_⟩
      · dsimp [M'] at hpos; rw [ofOffDiag_rate_of_ne _ _ m hvu] at hpos
        split_ifs at hpos with hmp
        · obtain ⟨l, _, hl⟩ := (sum_pos_iff_of_nonneg fun l _ ↦ M.rate_nonneg v u l).mp hpos
          exact ⟨hmp, not_isSink_iff.mpr ⟨v, (M.transitionGraph_adj u v).mpr ⟨hvu.symm, l, hl⟩⟩⟩
        · exact (lt_irrefl 0 hpos).elim
      · obtain ⟨v, huv⟩ := not_isSink_iff.mp hns
        obtain ⟨huv_ne, l, hl⟩ := (M.transitionGraph_adj u v).mp huv
        refine ⟨v, huv_ne.symm, ?_⟩
        dsimp [M']; rw [ofOffDiag_rate_of_ne _ _ m huv_ne.symm]; simp only [hm, ↓reduceIte]
        exact sum_pos' (fun j _ ↦ M.rate_nonneg v u j) ⟨l, mem_univ l, hl⟩
    let lvl : V → ℕ := fun u ↦
      if M.transitionGraph.IsSink u then 2 else if IsVanishing y u then 1 else 0
    have hlvl_lt : ∀ {u m : V}, M'.dependencyGraph.Adj u m → lvl u < lvl m := fun {u m} hadj ↦ by
      obtain ⟨rfl, hns⟩ := (hdep_adj u m).mp hadj
      by_cases hvan : IsVanishing y u
      · simp only [lvl, partner, hns, hvan, hs₀, ↓reduceIte]; omega
      · simp only [lvl, partner, hns, hvan, hz₀_not_sink, hz₀, ↓reduceIte]; omega
    have htr_lt : ∀ {u v : V}, TransGen M'.dependencyGraph.Adj u v → lvl u < lvl v := by
      intro u v huv; induction huv with
      | single h => exact hlvl_lt h
      | tail _ h ih => exact ih.trans (hlvl_lt h)
    have hM'_acyc : M'.dependencyGraph.IsAcyclic := fun u hu ↦ Nat.lt_irrefl _ (htr_lt hu)
    refine ⟨M', htrans, hM'_acyc, fun y' hy' ↦ ?_⟩
    have hacyc' : M'.transitionGraph.IsAcyclic := htrans.symm ▸ hacyc
    have hdagm' : M'.IsDagMinus y' := M'.isDagMinus_of_isAcyclic_dependencyGraph y' hM'_acyc
    have hs₀_pers' : IsPersistent y' s₀ :=
      hy'.isPersistent_of_isSink hacyc' (htrans.symm ▸ hs₀)
    have hz₀_adj_s₀ : M'.dependencyGraph.Adj z₀ s₀ :=
      (hdep_adj z₀ s₀).mpr ⟨by simp only [partner, hz₀, ↓reduceIte], hz₀_not_sink⟩
    have hz₀_van' : IsVanishing y' z₀ :=
      (hy'.isVanishing_iff_hasPersistentDependencySuccessor hacyc' hdagm' z₀).mpr
        (hasPersistentDependencySuccessor_iff.mpr ⟨s₀, hz₀_adj_s₀, hs₀_pers'⟩)
    have hpers_iff : ∀ i : V, IsPersistent y' i ↔ IsPersistent y i := fun i ↦ by
      by_cases hsink_i : M.transitionGraph.IsSink i
      · exact iff_of_true (hy'.isPersistent_of_isSink hacyc' (htrans.symm ▸ hsink_i))
          (hy.isPersistent_of_isSink hacyc hsink_i)
      · by_cases hvan_i : IsVanishing y i
        · have hadj_s₀ : M'.dependencyGraph.Adj i s₀ :=
            (hdep_adj i s₀).mpr ⟨by simp only [partner, hvan_i, ↓reduceIte], hsink_i⟩
          have hvan_i' : IsVanishing y' i :=
            (hy'.isVanishing_iff_hasPersistentDependencySuccessor hacyc' hdagm' i).mpr
              (hasPersistentDependencySuccessor_iff.mpr ⟨s₀, hadj_s₀, hs₀_pers'⟩)
          exact iff_of_false hvan_i'.not_isPersistent hvan_i.not_isPersistent
        · have hpers_i : IsPersistent y i := (hy.not_isVanishing_iff_isPersistent hacyc i).mp hvan_i
          have hpers_i' : IsPersistent y' i := by
            rw [hy'.isPersistent_iff_forall_dependencyGraph_adj_isVanishing hacyc' hdagm' i]
            intro j hij
            obtain ⟨rfl, -⟩ := (hdep_adj i j).mp hij
            have hpart : partner i = z₀ := by simp only [partner, hvan_i, ↓reduceIte]
            exact hpart ▸ hz₀_van'
          exact iff_of_true hpers_i' hpers_i
    refine ⟨hpers_iff, fun i ↦ ?_⟩
    rw [← hy'.not_isPersistent_iff_isVanishing hacyc' i,
      ← hy.not_isPersistent_iff_isVanishing hacyc i, hpers_iff i]
  · push Not at hexZ
    have hall_pers : ∀ i : V, IsPersistent y i :=
      fun i ↦ (hy.not_isVanishing_iff_isPersistent hacyc i).mp (hexZ i)
    have hno_edge : ∀ u v : V, ¬ M.dependencyGraph.Adj u v := fun u v huv ↦
      hexZ v (hy.isVanishing_of_isPersistent_of_dependencyGraph_adj hacyc (hall_pers u) huv)
    have hM_acyc : M.dependencyGraph.IsAcyclic := fun u hu ↦ by
      obtain ⟨v, huv, _⟩ := TransGen.head'_iff.mp hu
      exact hno_edge u v huv
    refine ⟨M, rfl, hM_acyc, fun y' hy' ↦ ?_⟩
    have hall_pers' : ∀ i : V, IsPersistent y' i := fun i ↦
      hy'.isPersistent_of_isSink_dependencyGraph hacyc (fun v ↦ hno_edge i v)
    refine ⟨fun i ↦ iff_of_true (hall_pers' i) (hall_pers i), fun i ↦ ?_⟩
    exact iff_of_false (hall_pers' i).not_isVanishing (hall_pers i).not_isVanishing

end IsSolution
end DispersionModel

/-- Complete asymptotic characterization and parameter/initial-state invariance on a common reduced
DAG `G'`: any two dispersion-model solutions sharing the kernel recursion on a finite DAG `G'` have
identical persistent and vanishing states, given by `G'.reverse.acyclicKernel`. -/
theorem asymptotic_characterization_eq_of_common_dag {V : Type*} [Fintype V] [DecidableEq V]
    {M₁ M₂ : DispersionModel V} {y₁ y₂ : ℝ → V → ℝ} {G' : Digraph V}
    (hy₁ : M₁.IsSolution y₁) (hacyc₁ : M₁.transitionGraph.IsAcyclic)
    (hy₂ : M₂.IsSolution y₂) (hacyc₂ : M₂.transitionGraph.IsAcyclic) (hG' : G'.IsAcyclic)
    (hrec₁ : ∀ i : V, IsPersistent y₁ i ↔ ∀ j : V, G'.Adj i j → IsVanishing y₁ j)
    (hrec₂ : ∀ i : V, IsPersistent y₂ i ↔ ∀ j : V, G'.Adj i j → IsVanishing y₂ j) :
    (∀ i : V, IsPersistent y₁ i ↔ i ∈ G'.reverse.acyclicKernel) ∧
      (∀ i : V, IsPersistent y₁ i ↔ IsPersistent y₂ i) ∧
      (∀ i : V, IsVanishing y₁ i ↔ IsVanishing y₂ i) := by
  have hk₁ : ∀ i : V, IsPersistent y₁ i ↔ ∀ j : V, G'.Adj i j → ¬ IsPersistent y₁ j := fun i ↦
    (hrec₁ i).trans (forall_congr' fun j ↦ imp_congr_right fun _ ↦
      (hy₁.not_isPersistent_iff_isVanishing hacyc₁ j).symm)
  have hk₂ : ∀ i : V, IsPersistent y₂ i ↔ ∀ j : V, G'.Adj i j → ¬ IsPersistent y₂ j := fun i ↦
    (hrec₂ i).trans (forall_congr' fun j ↦ imp_congr_right fun _ ↦
      (hy₂.not_isPersistent_iff_isVanishing hacyc₂ j).symm)
  have hEq₁ := setOf_eq_reverse_acyclicKernel_of_forall_iff hG' hk₁
  have hEq₁₂ := eq_of_forall_iff_forall_adj_not hG' hk₁ hk₂
  have hpers : ∀ i : V, IsPersistent y₁ i ↔ IsPersistent y₂ i := fun i ↦ (congrFun hEq₁₂ i).to_iff
  refine ⟨fun i ↦ Set.ext_iff.mp hEq₁ i, hpers, fun i ↦ ?_⟩
  rw [← hy₁.not_isPersistent_iff_isVanishing hacyc₁ i,
    ← hy₂.not_isPersistent_iff_isVanishing hacyc₂ i, hpers i]

/-- Parameter and initial-state invariance for models with identical acyclic dependency graphs. -/
theorem asymptotic_characterization_eq_of_dependencyGraph_eq_of_isAcyclic {V : Type*} [Fintype V]
    [DecidableEq V] {M₁ M₂ : DispersionModel V} {y₁ y₂ : ℝ → V → ℝ}
    (hy₁ : M₁.IsSolution y₁) (hacyc₁ : M₁.transitionGraph.IsAcyclic)
    (hy₂ : M₂.IsSolution y₂) (hacyc₂ : M₂.transitionGraph.IsAcyclic)
    (hdep_eq : M₁.dependencyGraph = M₂.dependencyGraph)
    (hdep_acyc : M₁.dependencyGraph.IsAcyclic) :
    (∀ i : V, IsPersistent y₁ i ↔ IsPersistent y₂ i) ∧
      (∀ i : V, IsVanishing y₁ i ↔ IsVanishing y₂ i) := by
  have hdagm₁ := M₁.isDagMinus_of_isAcyclic_dependencyGraph y₁ hdep_acyc
  have hdagm₂ := M₂.isDagMinus_of_isAcyclic_dependencyGraph y₂ (hdep_eq ▸ hdep_acyc)
  have h := asymptotic_characterization_eq_of_common_dag hy₁ hacyc₁ hy₂ hacyc₂ hdep_acyc
    (hy₁.isPersistent_iff_forall_dependencyGraph_adj_isVanishing hacyc₁ hdagm₁)
    (fun i ↦ by
      rw [hdep_eq]
      exact hy₂.isPersistent_iff_forall_dependencyGraph_adj_isVanishing hacyc₂ hdagm₂ i)
  exact ⟨h.2.1, h.2.2⟩

/-- Parameter and initial-state invariance for models whose sink-reduced dependency graphs coincide
and are acyclic. -/
theorem asymptotic_characterization_eq_of_sinkReducedDependencyGraph_eq {V : Type*} [Fintype V]
    [DecidableEq V] {M₁ M₂ : DispersionModel V} {y₁ y₂ : ℝ → V → ℝ}
    (hy₁ : M₁.IsSolution y₁) (hacyc₁ : M₁.transitionGraph.IsAcyclic)
    (hy₂ : M₂.IsSolution y₂) (hacyc₂ : M₂.transitionGraph.IsAcyclic)
    (hsink_eq : M₁.sinkReducedDependencyGraph = M₂.sinkReducedDependencyGraph)
    (hsink_acyc : M₁.sinkReducedDependencyGraph.IsAcyclic) :
    (∀ i : V, IsPersistent y₁ i ↔ IsPersistent y₂ i) ∧
      (∀ i : V, IsVanishing y₁ i ↔ IsVanishing y₂ i) := by
  have h := asymptotic_characterization_eq_of_common_dag hy₁ hacyc₁ hy₂ hacyc₂ hsink_acyc
    (hy₁.isPersistent_iff_forall_sinkReducedDependencyGraph_adj_isVanishing hacyc₁ hsink_acyc)
    (fun i ↦ by
      rw [hsink_eq]
      exact hy₂.isPersistent_iff_forall_sinkReducedDependencyGraph_adj_isVanishing hacyc₂
        (hsink_eq ▸ hsink_acyc) i)
  exact ⟨h.2.1, h.2.2⟩

/-! ### Mutual-annihilation cycle counterexample to initial-state invariance when $s'_C \in C$ -/

section MutualCycleCounterexample

/-- Three-state mutual-annihilation cycle dispersion model on `Fin 3` with off-diagonal transition
rates $\beta^2_{0,1} = \alpha_1 > 0$ and $\beta^2_{1,0} = \alpha_2 > 0$. -/
def mutualCycleModel (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) : DispersionModel (Fin 3) :=
  DispersionModel.ofOffDiag
    (fun k i m ↦
      if k = 2 ∧ i = 0 ∧ m = 1 then α₁ else if k = 2 ∧ i = 1 ∧ m = 0 then α₂ else 0)
    fun _ _ _ _ ↦ by split_ifs <;> [exact h₁.le; exact h₂.le; exact le_rfl]

/-- Diagonal rate evaluation of `mutualCycleModel`. -/
theorem mutualCycleModel_rate_diag (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (i m : Fin 3) :
    (mutualCycleModel α₁ α₂ h₁ h₂).rate i i m =
      if i = 0 ∧ m = 1 then α₁ else if i = 1 ∧ m = 0 then α₂ else 0 := by
  dsimp [mutualCycleModel]
  rw [DispersionModel.ofOffDiag_rate_self, Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases m <;> simp

/-- The transition graph of `mutualCycleModel α₁ α₂ h₁ h₂` has directed edges `0 → 2` and `1 → 2`.
-/
theorem transitionGraph_mutualCycleModel_adj (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (u v : Fin 3) :
    (mutualCycleModel α₁ α₂ h₁ h₂).transitionGraph.Adj u v ↔ (u = 0 ∨ u = 1) ∧ v = 2 := by
  rw [DispersionModel.transitionGraph_adj]; constructor
  · rintro ⟨huv, k, hpos⟩
    dsimp [mutualCycleModel] at hpos
    rw [DispersionModel.ofOffDiag_rate_of_ne _ _ k huv.symm] at hpos
    split_ifs at hpos with h0 h1
    · exact ⟨.inl h0.2.1, h0.1⟩
    · exact ⟨.inr h1.2.1, h1.1⟩
    · exact (lt_irrefl 0 hpos).elim
  · rintro ⟨rfl | rfl, rfl⟩
    · refine ⟨by decide, 1, ?_⟩
      dsimp [mutualCycleModel]
      rw [DispersionModel.ofOffDiag_rate_of_ne _ _ 1 (by decide)]; simpa using h₁
    · refine ⟨by decide, 0, ?_⟩
      dsimp [mutualCycleModel]
      rw [DispersionModel.ofOffDiag_rate_of_ne _ _ 0 (by decide)]; simpa using h₂

/-- The transition graph of `mutualCycleModel α₁ α₂ h₁ h₂` is acyclic. -/
theorem isAcyclic_transitionGraph_mutualCycleModel (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    (mutualCycleModel α₁ α₂ h₁ h₂).transitionGraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]; refine ⟨inferInstance, fun u v huv ↦ ?_⟩
  rw [transitionGraph_mutualCycleModel_adj] at huv; rcases huv with ⟨rfl | rfl, rfl⟩ <;> decide

/-- The dependency graph of `mutualCycleModel α₁ α₂ h₁ h₂` is the 2-cycle `0 ↔ 1`. -/
theorem dependencyGraph_mutualCycleModel_adj (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (u v : Fin 3) : (mutualCycleModel α₁ α₂ h₁ h₂).dependencyGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rw [DispersionModel.dependencyGraph_adj, mutualCycleModel_rate_diag]
  fin_cases u <;> fin_cases v <;> simp [h₁, h₂]

/-- No dispersion model `M'` with the same transition graph as `mutualCycleModel` can make state `0`
or state `1` into a dependency-graph sink. -/
theorem not_isSink_dependencyGraph_of_transitionGraph_eq_mutualCycleModel {α₁ α₂ : ℝ}
    {h₁ : 0 < α₁} {h₂ : 0 < α₂} {M' : DispersionModel (Fin 3)}
    (htrans : M'.transitionGraph = (mutualCycleModel α₁ α₂ h₁ h₂).transitionGraph) :
    ¬ M'.dependencyGraph.IsSink 0 ∧ ¬ M'.dependencyGraph.IsSink 1 := by
  rw [M'.isSink_dependencyGraph_iff_isSink_transitionGraph 0,
    M'.isSink_dependencyGraph_iff_isSink_transitionGraph 1, htrans]
  refine ⟨fun h0 ↦ h0 2 ?_, fun h1 ↦ h1 2 ?_⟩ <;>
    rw [transitionGraph_mutualCycleModel_adj] <;> [exact ⟨.inl rfl, rfl⟩; exact ⟨.inr rfl, rfl⟩]

/-- Any dispersion model `M'` with the same transition graph as `mutualCycleModel` whose dependency
graph is a spanning subdigraph of `(mutualCycleModel α₁ α₂ h₁ h₂).dependencyGraph` is not acyclic.
-/
theorem not_isAcyclic_of_transitionGraph_eq_of_dependencyGraph_le_mutualCycleModel {α₁ α₂ : ℝ}
    {h₁ : 0 < α₁} {h₂ : 0 < α₂} {M' : DispersionModel (Fin 3)}
    (htrans : M'.transitionGraph = (mutualCycleModel α₁ α₂ h₁ h₂).transitionGraph)
    (hle : M'.dependencyGraph ≤ (mutualCycleModel α₁ α₂ h₁ h₂).dependencyGraph) :
    ¬ M'.dependencyGraph.IsAcyclic := by
  obtain ⟨h0, h1⟩ := not_isSink_dependencyGraph_of_transitionGraph_eq_mutualCycleModel htrans
  obtain ⟨v₀, hv₀⟩ := not_isSink_iff.mp h0
  obtain ⟨v₁, hv₁⟩ := not_isSink_iff.mp h1
  have h01 : M'.dependencyGraph.Adj 0 1 := by
    rcases (dependencyGraph_mutualCycleModel_adj α₁ α₂ h₁ h₂ 0 v₀).mp (hle hv₀) with
      ⟨_, rfl⟩ | ⟨h, _⟩ <;> [exact hv₀; nomatch h]
  have h10 : M'.dependencyGraph.Adj 1 0 := by
    rcases (dependencyGraph_mutualCycleModel_adj α₁ α₂ h₁ h₂ 1 v₁).mp (hle hv₁) with
      ⟨h, _⟩ | ⟨_, rfl⟩ <;> [nomatch h; exact hv₁]
  exact fun hacyc ↦ hacyc 0 ((TransGen.single h01).tail h10)

/-- Explicit evaluation of `netFlow` for `mutualCycleModel 1 1 zero_lt_one zero_lt_one`. -/
theorem mutualCycleModel_one_netFlow (y : Fin 3 → ℝ) (i : Fin 3) :
    (mutualCycleModel 1 1 zero_lt_one zero_lt_one).netFlow y i =
      match i with | 0 => -(y 0 * y 1) | 1 => -(y 1 * y 0) | 2 => 2 * (y 0 * y 1) := by
  rw [DispersionModel.netFlow_def, DispersionModel.inflow_def, DispersionModel.outflow_def,
    DispersionModel.unitOutflowRate_def, Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, mutualCycleModel_rate_diag]
  dsimp [mutualCycleModel]
  fin_cases i <;> simp; ring

/-- Closed-form trajectory for `mutualCycleModel 1 1` with initial state $(1/4, 1/2, 1/4)$. -/
noncomputable def mutualCycleTrajectory (t : ℝ) (i : Fin 3) : ℝ :=
  let y₀ := (4 * (2 * Real.exp (t / 4) - 1))⁻¹
  match i with | 0 => y₀ | 1 => y₀ + 1 / 4 | 2 => 3 / 4 - 2 * y₀

/-- Coordinate-swapped trajectory for `mutualCycleModel 1 1` with initial state $(1/2, 1/4, 1/4)$.
-/
noncomputable def mutualCycleSwapTrajectory (t : ℝ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => mutualCycleTrajectory t 1 | 1 => mutualCycleTrajectory t 0 | 2 => mutualCycleTrajectory t 2

private lemma one_le_two_mul_exp_div_four {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ 2 * Real.exp (t / 4) - 1 := by
  have : 1 ≤ Real.exp (t / 4) := Real.one_le_exp (by positivity); linarith

/-- `mutualCycleTrajectory` is a solution of `mutualCycleModel 1 1 zero_lt_one zero_lt_one`. -/
theorem isSolution_mutualCycleTrajectory :
    (mutualCycleModel 1 1 zero_lt_one zero_lt_one).IsSolution mutualCycleTrajectory where
  init_pos i := by fin_cases i <;> simp [mutualCycleTrajectory] <;> norm_num
  init_lt_one i := by fin_cases i <;> simp [mutualCycleTrajectory] <;> norm_num
  sum_init := by simp [Fin.sum_univ_three, mutualCycleTrajectory]; norm_num
  hasDerivAt_apply t ht i := by
    let E : ℝ := Real.exp (t / 4); let D : ℝ := 4 * (2 * E - 1)
    have hD_pos : 0 < D := by dsimp [D, E]; linarith [one_le_two_mul_exp_div_four ht]
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 4)) (E * (1 / 4)) t :=
      ((hasDerivAt_id t).div_const 4).exp
    have hd_D : HasDerivAt (fun s : ℝ ↦ 4 * (2 * Real.exp (s / 4) - 1)) (2 * E) t :=
      (((hd_exp.const_mul 2).sub_const 1).const_mul 4).congr_deriv (by ring)
    have hd_y₀ : HasDerivAt (fun s : ℝ ↦ (4 * (2 * Real.exp (s / 4) - 1))⁻¹)
        (-(2 * E) / D ^ 2) t := hd_D.inv hD_pos.ne'
    have hprod : -(2 * E) / D ^ 2 = -(D⁻¹ * (D⁻¹ + 1 / 4)) := by
      have h2E : 2 * E = D / 4 + 1 := by dsimp [D]; ring
      rw [h2E]; field_simp; ring
    rw [mutualCycleModel_one_netFlow]; fin_cases i
    · exact hd_y₀.congr_deriv (by simpa [mutualCycleTrajectory, D, E] using hprod)
    · exact (hd_y₀.add_const (1 / 4 : ℝ)).congr_deriv
        (by rw [hprod]; dsimp [mutualCycleTrajectory, D, E]; ring)
    · exact ((hasDerivAt_const t (3 / 4 : ℝ)).sub (hd_y₀.const_mul 2)).congr_deriv
        (by rw [hprod]; dsimp [mutualCycleTrajectory, D, E]; ring)

/-- `mutualCycleSwapTrajectory` is a solution of `mutualCycleModel 1 1 zero_lt_one zero_lt_one`. -/
theorem isSolution_mutualCycleSwapTrajectory :
    (mutualCycleModel 1 1 zero_lt_one zero_lt_one).IsSolution mutualCycleSwapTrajectory where
  init_pos i := by
    fin_cases i <;> simp [mutualCycleSwapTrajectory, mutualCycleTrajectory] <;> norm_num
  init_lt_one i := by
    fin_cases i <;> simp [mutualCycleSwapTrajectory, mutualCycleTrajectory] <;> norm_num
  sum_init := by
    have h := isSolution_mutualCycleTrajectory.sum_init
    simp only [Fin.sum_univ_three, mutualCycleSwapTrajectory] at h ⊢; linarith
  hasDerivAt_apply t ht i := by
    have hd := isSolution_mutualCycleTrajectory.hasDerivAt_apply t ht
    rw [mutualCycleModel_one_netFlow]; fin_cases i
    · have hd1 := hd 1; rw [mutualCycleModel_one_netFlow] at hd1; exact hd1
    · have hd0 := hd 0; rw [mutualCycleModel_one_netFlow] at hd0; exact hd0
    · have hd2 := hd 2; rw [mutualCycleModel_one_netFlow] at hd2
      exact hd2.congr_deriv (by dsimp [mutualCycleSwapTrajectory]; ring)

/-- Along `mutualCycleTrajectory`, state `0` is vanishing and state `1` is persistent. -/
theorem isVanishing_zero_and_isPersistent_one_mutualCycleTrajectory :
    IsVanishing mutualCycleTrajectory 0 ∧ IsPersistent mutualCycleTrajectory 1 := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t / 4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  have hD : Tendsto (fun t : ℝ ↦ 4 * (2 * Real.exp (t / 4) - 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      ((Tendsto.const_mul_atTop (by norm_num) hexp).atTop_add tendsto_const_nhds)
  have hy₀ : Tendsto (fun t : ℝ ↦ mutualCycleTrajectory t 0) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hD
  have hy₁ : Tendsto (fun t : ℝ ↦ mutualCycleTrajectory t 1) atTop (𝓝 (1 / 4)) := by
    change Tendsto (fun t : ℝ ↦ mutualCycleTrajectory t 0 + 1 / 4) atTop (𝓝 (1 / 4))
    simpa only [zero_add] using hy₀.add (tendsto_const_nhds (x := (1 / 4 : ℝ)))
  refine ⟨isVanishing_iff.mpr hy₀, ?_⟩
  rw [isPersistent_iff, asymptoticLimit_def, hy₁.limUnder_eq]; exact ⟨by norm_num, hy₁⟩

/-- Along `mutualCycleSwapTrajectory`, state `0` is persistent and state `1` is vanishing. -/
theorem isPersistent_zero_and_isVanishing_one_mutualCycleSwapTrajectory :
    IsPersistent mutualCycleSwapTrajectory 0 ∧ IsVanishing mutualCycleSwapTrajectory 1 := by
  obtain ⟨h0, h1⟩ := isVanishing_zero_and_isPersistent_one_mutualCycleTrajectory
  rw [isVanishing_iff] at h0 ⊢
  rw [isPersistent_iff, asymptoticLimit_def] at h1 ⊢
  exact ⟨h1, h0⟩

/-- Both `mutualCycleTrajectory` and `mutualCycleSwapTrajectory` satisfy `IsDagMinus`. -/
theorem isDagMinus_mutualCycleTrajectory_and_swap :
    (mutualCycleModel 1 1 zero_lt_one zero_lt_one).IsDagMinus mutualCycleTrajectory ∧
      (mutualCycleModel 1 1 zero_lt_one zero_lt_one).IsDagMinus mutualCycleSwapTrajectory := by
  let M := mutualCycleModel 1 1 zero_lt_one zero_lt_one
  have h0_succ : M.HasPersistentDependencySuccessor mutualCycleTrajectory 0 :=
    DispersionModel.hasPersistentDependencySuccessor_iff.mpr
      ⟨1, (dependencyGraph_mutualCycleModel_adj 1 1 zero_lt_one zero_lt_one 0 1).mpr
        (.inl ⟨rfl, rfl⟩), isVanishing_zero_and_isPersistent_one_mutualCycleTrajectory.2⟩
  have h1_swap_succ : M.HasPersistentDependencySuccessor mutualCycleSwapTrajectory 1 :=
    DispersionModel.hasPersistentDependencySuccessor_iff.mpr
      ⟨0, (dependencyGraph_mutualCycleModel_adj 1 1 zero_lt_one zero_lt_one 1 0).mpr
        (.inr ⟨rfl, rfl⟩), isPersistent_zero_and_isVanishing_one_mutualCycleSwapTrajectory.1⟩
  refine ⟨(M.isDagMinus_iff_isAcyclic_induce _).mpr ?_,
    (M.isDagMinus_iff_isAcyclic_induce _).mpr ?_⟩
  · intro v hvv; obtain ⟨u, hadj, _⟩ := TransGen.head'_iff.mp hvv
    rcases (dependencyGraph_mutualCycleModel_adj 1 1 zero_lt_one zero_lt_one v.1 u.1).mp
      (Digraph.induce_adj.mp hadj) with ⟨hv0, _⟩ | ⟨_, hu0⟩ <;>
      [exact v.2 (hv0 ▸ h0_succ); exact u.2 (hu0 ▸ h0_succ)]
  · intro v hvv; obtain ⟨u, hadj, _⟩ := TransGen.head'_iff.mp hvv
    rcases (dependencyGraph_mutualCycleModel_adj 1 1 zero_lt_one zero_lt_one v.1 u.1).mp
      (Digraph.induce_adj.mp hadj) with ⟨_, hu1⟩ | ⟨hv1, _⟩ <;>
      [exact u.2 (hu1 ▸ h1_swap_succ); exact v.2 (hv1 ▸ h1_swap_succ)]

/-- Counterexample to unconditional initial-state independence when a dependency cycle's persistent
successor lies inside the cycle: `mutualCycleModel 1 1` has acyclic transition graph and admits two
solutions in $(0, 1)^3$ summing to $1$, both satisfying `IsDagMinus`, that swap which cycle state
is persistent and which is vanishing. -/
theorem exists_mutualCycleModel_solutions_opposite_characterization :
    let M := mutualCycleModel 1 1 zero_lt_one zero_lt_one
    M.transitionGraph.IsAcyclic ∧ ∃ y₁ y₂ : ℝ → Fin 3 → ℝ,
      M.IsSolution y₁ ∧ M.IsSolution y₂ ∧ M.IsDagMinus y₁ ∧ M.IsDagMinus y₂ ∧
      IsVanishing y₁ 0 ∧ IsPersistent y₁ 1 ∧ IsPersistent y₂ 0 ∧ IsVanishing y₂ 1 :=
  ⟨isAcyclic_transitionGraph_mutualCycleModel 1 1 zero_lt_one zero_lt_one,
    mutualCycleTrajectory, mutualCycleSwapTrajectory, isSolution_mutualCycleTrajectory,
    isSolution_mutualCycleSwapTrajectory, isDagMinus_mutualCycleTrajectory_and_swap.1,
    isDagMinus_mutualCycleTrajectory_and_swap.2,
    isVanishing_zero_and_isPersistent_one_mutualCycleTrajectory.1,
    isVanishing_zero_and_isPersistent_one_mutualCycleTrajectory.2,
    isPersistent_zero_and_isVanishing_one_mutualCycleSwapTrajectory.1,
    isPersistent_zero_and_isVanishing_one_mutualCycleSwapTrajectory.2⟩

/-- Complete rate table of `mutualCycleModel α₁ α₂ h₁ h₂`. -/
@[simp, grind =] theorem mutualCycleModel_rate (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (k i m : Fin 3) :
    (mutualCycleModel α₁ α₂ h₁ h₂).rate k i m =
      if (k = 0 ∨ k = 2) ∧ i = 0 ∧ m = 1 then α₁
      else if (k = 1 ∨ k = 2) ∧ i = 1 ∧ m = 0 then α₂ else 0 := by
  by_cases hki : k = i
  · subst hki; rw [mutualCycleModel_rate_diag]; fin_cases k <;> fin_cases m <;> simp
  · dsimp [mutualCycleModel]; rw [DispersionModel.ofOffDiag_rate_of_ne _ _ m hki]
    fin_cases k <;> fin_cases i <;> fin_cases m <;> simp at hki ⊢

/-- Explicit evaluation of `netFlow` for general `mutualCycleModel α₁ α₂ h₁ h₂`. -/
theorem mutualCycleModel_netFlow (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (y : Fin 3 → ℝ)
    (i : Fin 3) :
    (mutualCycleModel α₁ α₂ h₁ h₂).netFlow y i =
      match i with
      | 0 => -(α₁ * y 0 * y 1)
      | 1 => -(α₂ * y 1 * y 0)
      | 2 => (α₁ + α₂) * (y 0 * y 1) := by
  rw [DispersionModel.netFlow_def, DispersionModel.inflow_def, DispersionModel.outflow_def,
    DispersionModel.unitOutflowRate_def, Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, mutualCycleModel_rate]
  fin_cases i <;> simp <;> ring

/-- Closed-form trajectory for `mutualCycleModel 1 2` with initial state $(1/3, 1/3, 1/3)$. -/
noncomputable def mutualCycleRateTrajectory (t : ℝ) (i : Fin 3) : ℝ :=
  let y₁ := (3 * (2 * Real.exp (t / 3) - 1))⁻¹
  match i with | 0 => y₁ / 2 + 1 / 6 | 1 => y₁ | 2 => 5 / 6 - 3 / 2 * y₁

/-- Coordinate-swapped trajectory for `mutualCycleModel 2 1` with the same initial state
$(1/3, 1/3, 1/3)$. -/
noncomputable def mutualCycleRateSwapTrajectory (t : ℝ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => mutualCycleRateTrajectory t 1
  | 1 => mutualCycleRateTrajectory t 0
  | 2 => mutualCycleRateTrajectory t 2

private lemma one_le_two_mul_exp_div_three {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ 2 * Real.exp (t / 3) - 1 := by
  have : 1 ≤ Real.exp (t / 3) := Real.one_le_exp (by positivity); linarith

/-- `mutualCycleRateTrajectory` is a solution of `mutualCycleModel 1 2 zero_lt_one zero_lt_two`. -/
theorem isSolution_mutualCycleRateTrajectory :
    (mutualCycleModel 1 2 zero_lt_one zero_lt_two).IsSolution mutualCycleRateTrajectory where
  init_pos i := by fin_cases i <;> simp [mutualCycleRateTrajectory] <;> norm_num
  init_lt_one i := by fin_cases i <;> simp [mutualCycleRateTrajectory] <;> norm_num
  sum_init := by simp [Fin.sum_univ_three, mutualCycleRateTrajectory]; norm_num
  hasDerivAt_apply t ht i := by
    let E : ℝ := Real.exp (t / 3); let D : ℝ := 3 * (2 * E - 1)
    have hD_pos : 0 < D := by dsimp [D, E]; linarith [one_le_two_mul_exp_div_three ht]
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 3)) (E * (1 / 3)) t :=
      ((hasDerivAt_id t).div_const 3).exp
    have hd_D : HasDerivAt (fun s : ℝ ↦ 3 * (2 * Real.exp (s / 3) - 1)) (2 * E) t :=
      (((hd_exp.const_mul 2).sub_const 1).const_mul 3).congr_deriv (by ring)
    have hd_y₁ : HasDerivAt (fun s : ℝ ↦ (3 * (2 * Real.exp (s / 3) - 1))⁻¹)
        (-(2 * E) / D ^ 2) t := hd_D.inv hD_pos.ne'
    have hprod : -(2 * E) / D ^ 2 = -(2 * (D⁻¹ / 2 + 1 / 6) * D⁻¹) := by
      have h2E : 2 * E = D / 3 + 1 := by dsimp [D]; ring
      rw [h2E]; field_simp; ring
    rw [mutualCycleModel_netFlow]; fin_cases i
    · exact ((hd_y₁.div_const 2).add_const (1 / 6 : ℝ)).congr_deriv
        (by rw [hprod]; dsimp [mutualCycleRateTrajectory, D, E]; ring)
    · exact hd_y₁.congr_deriv (by rw [hprod]; dsimp [mutualCycleRateTrajectory, D, E]; ring)
    · exact ((hasDerivAt_const t (5 / 6 : ℝ)).sub (hd_y₁.const_mul (3 / 2))).congr_deriv
        (by rw [hprod]; dsimp [mutualCycleRateTrajectory, D, E]; ring)

/-- `mutualCycleRateSwapTrajectory` is a solution of `mutualCycleModel 2 1`. -/
theorem isSolution_mutualCycleRateSwapTrajectory :
    (mutualCycleModel 2 1 zero_lt_two zero_lt_one).IsSolution mutualCycleRateSwapTrajectory where
  init_pos i := by
    fin_cases i <;> simp [mutualCycleRateSwapTrajectory, mutualCycleRateTrajectory] <;> norm_num
  init_lt_one i := by
    fin_cases i <;> simp [mutualCycleRateSwapTrajectory, mutualCycleRateTrajectory] <;> norm_num
  sum_init := by
    have h := isSolution_mutualCycleRateTrajectory.sum_init
    simp only [Fin.sum_univ_three, mutualCycleRateSwapTrajectory] at h ⊢; linarith
  hasDerivAt_apply t ht i := by
    have hd := isSolution_mutualCycleRateTrajectory.hasDerivAt_apply t ht
    rw [mutualCycleModel_netFlow]; fin_cases i
    · have hd1 := hd 1; rw [mutualCycleModel_netFlow] at hd1
      exact hd1.congr_deriv (by dsimp [mutualCycleRateSwapTrajectory])
    · have hd0 := hd 0; rw [mutualCycleModel_netFlow] at hd0
      exact hd0.congr_deriv (by dsimp [mutualCycleRateSwapTrajectory])
    · have hd2 := hd 2; rw [mutualCycleModel_netFlow] at hd2
      exact hd2.congr_deriv (by dsimp [mutualCycleRateSwapTrajectory]; ring)

/-- Along `mutualCycleRateTrajectory`, state `0` is persistent and state `1` is vanishing. -/
theorem isPersistent_zero_and_isVanishing_one_mutualCycleRateTrajectory :
    IsPersistent mutualCycleRateTrajectory 0 ∧ IsVanishing mutualCycleRateTrajectory 1 := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t / 3)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  have hD : Tendsto (fun t : ℝ ↦ 3 * (2 * Real.exp (t / 3) - 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      ((Tendsto.const_mul_atTop (by norm_num) hexp).atTop_add tendsto_const_nhds)
  have hy₁ : Tendsto (fun t : ℝ ↦ mutualCycleRateTrajectory t 1) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hD
  have hy₀ : Tendsto (fun t : ℝ ↦ mutualCycleRateTrajectory t 0) atTop (𝓝 (1 / 6)) := by
    change Tendsto (fun t : ℝ ↦ mutualCycleRateTrajectory t 1 / 2 + 1 / 6) atTop (𝓝 (1 / 6))
    simpa only [zero_div, zero_add] using
      (hy₁.div_const (2 : ℝ)).add (tendsto_const_nhds (x := (1 / 6 : ℝ)))
  refine ⟨?_, isVanishing_iff.mpr hy₁⟩
  rw [isPersistent_iff, asymptoticLimit_def, hy₀.limUnder_eq]; exact ⟨by norm_num, hy₀⟩

/-- Along `mutualCycleRateSwapTrajectory`, state `0` is vanishing and state `1` is persistent. -/
theorem isVanishing_zero_and_isPersistent_one_mutualCycleRateSwapTrajectory :
    IsVanishing mutualCycleRateSwapTrajectory 0 ∧
      IsPersistent mutualCycleRateSwapTrajectory 1 := by
  obtain ⟨h0, h1⟩ := isPersistent_zero_and_isVanishing_one_mutualCycleRateTrajectory
  rw [isVanishing_iff] at h1 ⊢
  rw [isPersistent_iff, asymptoticLimit_def] at h0 ⊢
  exact ⟨h1, h0⟩

/-- Both `mutualCycleRateTrajectory` and `mutualCycleRateSwapTrajectory` satisfy `IsDagMinus`. -/
theorem isDagMinus_mutualCycleRateTrajectory_and_swap :
    (mutualCycleModel 1 2 zero_lt_one zero_lt_two).IsDagMinus mutualCycleRateTrajectory ∧
      (mutualCycleModel 2 1 zero_lt_two zero_lt_one).IsDagMinus
        mutualCycleRateSwapTrajectory := by
  let M₁ := mutualCycleModel 1 2 zero_lt_one zero_lt_two
  let M₂ := mutualCycleModel 2 1 zero_lt_two zero_lt_one
  have h1_succ : M₁.HasPersistentDependencySuccessor mutualCycleRateTrajectory 1 :=
    DispersionModel.hasPersistentDependencySuccessor_iff.mpr
      ⟨0, (dependencyGraph_mutualCycleModel_adj 1 2 zero_lt_one zero_lt_two 1 0).mpr
        (.inr ⟨rfl, rfl⟩), isPersistent_zero_and_isVanishing_one_mutualCycleRateTrajectory.1⟩
  have h0_swap_succ : M₂.HasPersistentDependencySuccessor mutualCycleRateSwapTrajectory 0 :=
    DispersionModel.hasPersistentDependencySuccessor_iff.mpr
      ⟨1, (dependencyGraph_mutualCycleModel_adj 2 1 zero_lt_two zero_lt_one 0 1).mpr
        (.inl ⟨rfl, rfl⟩),
        isVanishing_zero_and_isPersistent_one_mutualCycleRateSwapTrajectory.2⟩
  refine ⟨(M₁.isDagMinus_iff_isAcyclic_induce _).mpr ?_,
    (M₂.isDagMinus_iff_isAcyclic_induce _).mpr ?_⟩
  · intro v hvv; obtain ⟨u, hadj, _⟩ := TransGen.head'_iff.mp hvv
    rcases (dependencyGraph_mutualCycleModel_adj 1 2 zero_lt_one zero_lt_two v.1 u.1).mp
      (Digraph.induce_adj.mp hadj) with ⟨_, hu1⟩ | ⟨hv1, _⟩ <;>
      [exact u.2 (hu1 ▸ h1_succ); exact v.2 (hv1 ▸ h1_succ)]
  · intro v hvv; obtain ⟨u, hadj, _⟩ := TransGen.head'_iff.mp hvv
    rcases (dependencyGraph_mutualCycleModel_adj 2 1 zero_lt_two zero_lt_one v.1 u.1).mp
      (Digraph.induce_adj.mp hadj) with ⟨hv0, _⟩ | ⟨_, hu0⟩ <;>
      [exact v.2 (hv0 ▸ h0_swap_succ); exact u.2 (hu0 ▸ h0_swap_succ)]

/-- Counterexample to unconditional rate-magnitude independence from an identical initial state when
a dependency cycle's persistent successor lies inside the cycle: `mutualCycleModel 1 2` and
`mutualCycleModel 2 1` have identical rate positivity support, identical acyclic transition graphs,
and identical dependency graphs, yet admit solutions from the same initial state $(1/3, 1/3, 1/3)$
satisfying `IsDagMinus` that swap which cycle state is persistent and which is vanishing. -/
theorem exists_mutualCycleModel_same_support_same_init_opposite_characterization :
    let M₁ := mutualCycleModel 1 2 zero_lt_one zero_lt_two
    let M₂ := mutualCycleModel 2 1 zero_lt_two zero_lt_one
    (∀ k i m : Fin 3, 0 < M₁.rate k i m ↔ 0 < M₂.rate k i m) ∧
    M₁.transitionGraph = M₂.transitionGraph ∧
    M₁.dependencyGraph = M₂.dependencyGraph ∧
    M₁.transitionGraph.IsAcyclic ∧
    ∃ y₁ y₂ : ℝ → Fin 3 → ℝ,
      y₁ 0 = y₂ 0 ∧
      M₁.IsSolution y₁ ∧ M₂.IsSolution y₂ ∧
      M₁.IsDagMinus y₁ ∧ M₂.IsDagMinus y₂ ∧
      IsPersistent y₁ 0 ∧ IsVanishing y₁ 1 ∧
      IsVanishing y₂ 0 ∧ IsPersistent y₂ 1 := by
  refine ⟨fun k i m ↦ ?_, ?_, ?_, isAcyclic_transitionGraph_mutualCycleModel 1 2 _ _,
    mutualCycleRateTrajectory, mutualCycleRateSwapTrajectory, ?_,
    isSolution_mutualCycleRateTrajectory, isSolution_mutualCycleRateSwapTrajectory,
    isDagMinus_mutualCycleRateTrajectory_and_swap.1,
    isDagMinus_mutualCycleRateTrajectory_and_swap.2,
    isPersistent_zero_and_isVanishing_one_mutualCycleRateTrajectory.1,
    isPersistent_zero_and_isVanishing_one_mutualCycleRateTrajectory.2,
    isVanishing_zero_and_isPersistent_one_mutualCycleRateSwapTrajectory.1,
    isVanishing_zero_and_isPersistent_one_mutualCycleRateSwapTrajectory.2⟩
  · fin_cases k <;> fin_cases i <;> fin_cases m <;> simp
  · ext u v; simp only [transitionGraph_mutualCycleModel_adj]
  · ext u v; simp only [dependencyGraph_mutualCycleModel_adj]
  · funext i; fin_cases i <;> simp [mutualCycleRateSwapTrajectory, mutualCycleRateTrajectory] <;>
      norm_num

end MutualCycleCounterexample
end Papers.arxiv_2511_02437
