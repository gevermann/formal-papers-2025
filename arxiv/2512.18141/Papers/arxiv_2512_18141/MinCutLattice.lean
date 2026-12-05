module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Streit, Vijay K. Garg, "Constrained
   Cuts, Flows, and Lattice-Linearity", arXiv:2512.18141, https://arxiv.org/abs/2512.18141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2512_18141.LatticeLinearity
public import Papers.arxiv_2512_18141.RingOfSets

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Min-Cut Lattice, Regularity, Advancement, and Constrained Min-Cut LLP Algorithms

Formalizes Sections 3.2, 4, 4.1, and 4.2 of Robert Streit and Vijay K. Garg, *"Constrained Cuts,
Flows, and Lattice-Linearity"* (`arXiv:2512.18141`), built directly on the upstream flow-network
carriers `Cslib.Algorithms.Lean.MaxFlow.Network` (integral capacities) and
`Cslib.WeightedCut.cutWeight` / `Cslib.Algorithms.Lean.MaxFlow.realNetOut` (linearly ordered field
capacities, e.g. `ℝ`).

## Main definitions

* `Papers.arxiv_2512_18141.NonTerm`, `cutOfNonTerm`, `nonTermOfCut`, `cutToNonTermIso`:
  order isomorphism `(C(s, t), ≤) ≃o (2^{V \ {s, t}}, ⊆)` (`main.tex:685-694`).
* `Papers.arxiv_2512_18141.IsTerminalNetwork`: terminal source/sink condition (`main.tex:610`).
* `Papers.arxiv_2512_18141.implicationalCut`, `implicationalCutAdv`: implicational cut
  predicates and strong advancement (`main.tex:701-710`).
* `Papers.arxiv_2512_18141.IsUniformlyDirectedCut`: uniformly directed `(s, t)`-cuts with no
  positive-capacity edges from `T` to `S` (`main.tex:715-737`).
* `Papers.arxiv_2512_18141.alg1RawForbidden`, `alg1Forbidden`: 1-hop residual edge check from
  Algorithm 1 (`alg:forbidden`, `main.tex:784-810`, with `f*(u, v) ≠ 0` corrected).
* `Papers.arxiv_2512_18141.strongMinCutAdv`: exact residual-reachability strong advancement for
  the min-cut predicate `B_MC`.
* `Papers.arxiv_2512_18141.llpConstrainedMinCut`, `llpConstrainedMinCutStrong`: Algorithm 2
  (`alg:constrained-cuts`, `main.tex:936-964`) instantiated with 1-hop and strong advancement.

## Main results

* `Papers.arxiv_2512_18141.isStrongAdv_implicationalCutAdv`,
  `isKTransition_two_implicationalCut`, `isRegularFinset_implicationalCut_singleton`,
  `isRegularFinset_uniformlyDirectedCut`, `isUniformlyDirectedCut_iff_conj_implicational`:
  implicational and uniformly directed cut examples (`main.tex:701-737`).
* `Papers.arxiv_2512_18141.isMinCut_iff_saturated_and_zero_backward` and
  `isMinRealCut_iff_saturated_and_zero_backward` (Lemma `lem:forbidden-characterization`,
  `main.tex:757-768`): complementary-slackness characterization of min-cuts over `ℕ` and any
  linearly ordered field `K`.
* `Papers.arxiv_2512_18141.isRegularFinset_minCut`, `isRegularFinset_minRealCut`,
  `isProgressAdv_alg1Forbidden`, `isStrongAdv_strongMinCutAdv` (Theorem `thm:min-cuts-ll`,
  `main.tex:811-836`): regularity of `B_MC`, progress of 1-hop Algorithm 1, and exact strong
  advancement via residual-graph reachability.
* `Papers.arxiv_2512_18141.llpConstrainedMinCut_correct`,
  `llpConstrainedMinCutStrong_correct`, `thm_k_trans_strong_advancement` (Algorithm 2 and
  Theorem `thm:k-trans`, `main.tex:936-1044`): exact least-min-cut soundness/completeness and
  sharp `≤ k + 1` round bound under strong advancement of both `B_MC` and `B`.
-/

public section

namespace Papers.arxiv_2512_18141

open Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

/-! ### `(s, t)`-Cut Lattice and Isomorphism with `2^{V \ {s, t}}` (`main.tex:608-698`) -/

section CutLattice

variable {V : Type*}

/-- Non-terminal vertices `V \ {s, t}` of a flow network `N`. -/
abbrev NonTerm (N : Network V) : Type _ := {v : V // v ≠ N.s ∧ v ≠ N.t}

/-- A flow network `N` is *terminal* (`main.tex:610`) when `s` has no positive-capacity incoming
edges and `t` has no positive-capacity outgoing edges. -/
@[expose] def IsTerminalNetwork (N : Network V) : Prop :=
  (∀ u : V, N.cap u N.s = 0) ∧ (∀ v : V, N.cap N.t v = 0)

/-- The `(s, t)`-cut `S = {s} ∪ X` corresponding to a non-terminal subset `X ⊆ V \ {s, t}`
(`main.tex:686`). -/
@[expose] def cutOfNonTerm [DecidableEq V] (N : Network V) (X : Finset (NonTerm N)) : Finset V :=
  insert N.s (X.map ⟨Subtype.val, Subtype.val_injective⟩)

/-- The non-terminal part `S \ {s}` of an `(s, t)`-cut `S` (`main.tex:686`). -/
@[expose] def nonTermOfCut [Fintype V] [DecidableEq V] (N : Network V) (S : Finset V) :
    Finset (NonTerm N) :=
  Finset.univ.filter fun u : NonTerm N ↦ u.val ∈ S

/-- Lift a cut predicate `B : Finset V → Prop` to `Finset (NonTerm N)` via `cutOfNonTerm`. -/
@[expose] def cutPred [DecidableEq V] (N : Network V) (B : Finset V → Prop) :
    Finset (NonTerm N) → Prop :=
  fun X ↦ B (cutOfNonTerm N X)

/-- Semantic characterization of `cutPred`. -/
theorem cutPred_iff [DecidableEq V] (N : Network V) (B : Finset V → Prop)
    (X : Finset (NonTerm N)) :
    cutPred N B X ↔ B (cutOfNonTerm N X) := Iff.rfl

/-- Computable decidability of the min-cut predicate lifted to `Finset (NonTerm N)`. -/
instance instDecidablePredCutPredMinCut [Fintype V] [DecidableEq V] (N : Network V) :
    DecidablePred (cutPred N N.IsMinCut) := fun X ↦ by
  unfold cutPred Network.IsMinCut
  infer_instance

section CutBasic

variable [DecidableEq V] (N : Network V)

/-- Membership in `cutOfNonTerm N X`. -/
theorem mem_cutOfNonTerm_iff (X : Finset (NonTerm N)) (v : V) :
    v ∈ cutOfNonTerm N X ↔ v = N.s ∨ ∃ hv : v ≠ N.s ∧ v ≠ N.t, ⟨v, hv⟩ ∈ X := by
  simp only [cutOfNonTerm, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (rfl | ⟨⟨w, hw⟩, hmem, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hw, hmem⟩
  · rintro (rfl | ⟨hv, hmem⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨v, hv⟩, hmem, rfl⟩

/-- A non-terminal vertex `u` belongs to `cutOfNonTerm N X` iff `u ∈ X`. -/
@[simp] theorem mem_cutOfNonTerm_nonTerm (X : Finset (NonTerm N)) (u : NonTerm N) :
    u.val ∈ cutOfNonTerm N X ↔ u ∈ X := by
  rw [mem_cutOfNonTerm_iff]
  constructor
  · rintro (heq | ⟨_, hmem⟩)
    · exact absurd heq u.2.1
    · exact hmem
  · intro hu
    exact Or.inr ⟨u.2, hu⟩

/-- Source `N.s` always belongs to `cutOfNonTerm N X`. -/
theorem source_mem_cutOfNonTerm (X : Finset (NonTerm N)) : N.s ∈ cutOfNonTerm N X :=
  Finset.mem_insert_self _ _

/-- Sink `N.t` never belongs to `cutOfNonTerm N X` when `N.s ≠ N.t`. -/
theorem sink_not_mem_cutOfNonTerm (hst : N.s ≠ N.t) (X : Finset (NonTerm N)) :
    N.t ∉ cutOfNonTerm N X := by
  rw [mem_cutOfNonTerm_iff]
  rintro (heq | ⟨ht, _⟩)
  · exact hst heq.symm
  · exact ht.2 rfl

/-- `cutOfNonTerm N X` is always a valid `(s, t)`-cut when `N.s ≠ N.t`. -/
theorem isCut_cutOfNonTerm (hst : N.s ≠ N.t) (X : Finset (NonTerm N)) :
    N.IsCut (cutOfNonTerm N X) :=
  ⟨source_mem_cutOfNonTerm N X, sink_not_mem_cutOfNonTerm N hst X⟩

/-- `cutOfNonTerm` preserves subset order (`main.tex:685-686`). -/
theorem cutOfNonTerm_subset_iff {X Y : Finset (NonTerm N)} :
    cutOfNonTerm N X ⊆ cutOfNonTerm N Y ↔ X ⊆ Y := by
  constructor
  · intro h u hu
    exact (mem_cutOfNonTerm_nonTerm N Y u).mp (h ((mem_cutOfNonTerm_nonTerm N X u).mpr hu))
  · intro h v hv
    rcases (mem_cutOfNonTerm_iff N X v).mp hv with rfl | ⟨hv', hmem⟩
    · exact source_mem_cutOfNonTerm N Y
    · exact (mem_cutOfNonTerm_iff N Y v).mpr (Or.inr ⟨hv', h hmem⟩)

/-- `cutOfNonTerm` preserves binary intersection (`main.tex:693`). -/
theorem cutOfNonTerm_inter (X Y : Finset (NonTerm N)) :
    cutOfNonTerm N (X ∩ Y) = cutOfNonTerm N X ∩ cutOfNonTerm N Y := by
  ext v
  simp only [Finset.mem_inter, mem_cutOfNonTerm_iff]
  constructor
  · rintro (rfl | ⟨hv, hmem⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr ⟨hv, hmem.1⟩, Or.inr ⟨hv, hmem.2⟩⟩
  · rintro ⟨rfl | ⟨hv, hX⟩, h2⟩
    · exact Or.inl rfl
    · rcases h2 with rfl | ⟨_, hY⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hv, hX, hY⟩

/-- `cutOfNonTerm` preserves binary union (`main.tex:689`). -/
theorem cutOfNonTerm_union (X Y : Finset (NonTerm N)) :
    cutOfNonTerm N (X ∪ Y) = cutOfNonTerm N X ∪ cutOfNonTerm N Y := by
  ext v
  simp only [Finset.mem_union, mem_cutOfNonTerm_iff]
  constructor
  · rintro (rfl | ⟨hv, hX | hY⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨hv, hX⟩)
    · exact Or.inr (Or.inr ⟨hv, hY⟩)
  · rintro ((rfl | ⟨hv, hX⟩) | (rfl | ⟨hv, hY⟩))
    · exact Or.inl rfl
    · exact Or.inr ⟨hv, Or.inl hX⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hv, Or.inr hY⟩

/-- The bottom cut `{s}` corresponds to `∅` (`main.tex:686`). -/
@[simp] theorem cutOfNonTerm_empty : cutOfNonTerm N ∅ = {N.s} := by
  simp [cutOfNonTerm]

/-- The top cut `V \ {t}` corresponds to `Finset.univ` (`main.tex:686`). -/
theorem cutOfNonTerm_univ [Fintype V] (hst : N.s ≠ N.t) :
    cutOfNonTerm N Finset.univ = Finset.univ.erase N.t := by
  ext v
  simp only [mem_cutOfNonTerm_iff, Finset.mem_univ, Finset.mem_erase, and_true]
  by_cases hvs : v = N.s
  · subst hvs; simp [hst]
  · simp [hvs]

/-- Round-trip `nonTermOfCut (cutOfNonTerm N X) = X`. -/
@[simp] theorem nonTermOfCut_cutOfNonTerm [Fintype V] (X : Finset (NonTerm N)) :
    nonTermOfCut N (cutOfNonTerm N X) = X := by
  ext u
  simp [nonTermOfCut]

/-- Round-trip `cutOfNonTerm (nonTermOfCut N S) = S` for any `(s, t)`-cut `S`. -/
theorem cutOfNonTerm_nonTermOfCut [Fintype V] {S : Finset V} (hS : N.IsCut S) :
    cutOfNonTerm N (nonTermOfCut N S) = S := by
  ext v
  simp only [mem_cutOfNonTerm_iff, nonTermOfCut, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨_, hvS⟩)
    · exact hS.1
    · exact hvS
  · intro hvS
    by_cases hvs : v = N.s
    · exact Or.inl hvs
    · exact Or.inr ⟨⟨hvs, fun hvt ↦ hS.2 (hvt ▸ hvS)⟩, hvS⟩

/-- **Order isomorphism `(C(s, t), ≤) ≃o (2^{V \ {s, t}}, ⊆)`** (`main.tex:685-694`). -/
@[expose] def cutToNonTermIso [Fintype V] (hst : N.s ≠ N.t) :
    {S : Finset V // N.IsCut S} ≃o Finset (NonTerm N) where
  toFun S := nonTermOfCut N S.val
  invFun X := ⟨cutOfNonTerm N X, isCut_cutOfNonTerm N hst X⟩
  left_inv S := Subtype.ext (cutOfNonTerm_nonTermOfCut N S.2)
  right_inv X := nonTermOfCut_cutOfNonTerm N X
  map_rel_iff' := by
    intro S T
    change nonTermOfCut N S.val ⊆ nonTermOfCut N T.val ↔ S.val ⊆ T.val
    rw [← cutOfNonTerm_subset_iff N, cutOfNonTerm_nonTermOfCut N S.2,
      cutOfNonTerm_nonTermOfCut N T.2]

end CutBasic

end CutLattice

/-! ### Implicational Cuts and Uniformly Directed Cuts (`main.tex:701-737`) -/

section ExamplesNoDec

variable {V : Type*}

/-- **Implicational cut predicate** (`main.tex:701-706`): `B_{X ⇒ u}(S) ≜ (X ⊆ S → u ∈ S)`. -/
@[expose] def implicationalCut {N : Network V} (X : Finset (NonTerm N)) (u : NonTerm N) :
    Finset (NonTerm N) → Prop :=
  fun S ↦ X ⊆ S → u ∈ S

/-- Semantic characterization of `implicationalCut`. -/
theorem implicationalCut_iff {N : Network V} (X : Finset (NonTerm N)) (u : NonTerm N)
    (S : Finset (NonTerm N)) :
    implicationalCut X u S ↔ (X ⊆ S → u ∈ S) := Iff.rfl

instance instDecidablePredImplicationalCut [DecidableEq V] {N : Network V}
    (X : Finset (NonTerm N)) (u : NonTerm N) :
    DecidablePred (implicationalCut X u) :=
  fun S ↦ inferInstanceAs (Decidable (X ⊆ S → u ∈ S))

/-- Exact characterization of forbidden vertices of an implicational cut predicate
(`main.tex:704-706`): `v` is forbidden in `S` iff `X ⊆ S`, `u ∉ S`, and `v = u`. -/
theorem isForbiddenFinset_implicationalCut_iff {N : Network V} {X : Finset (NonTerm N)}
    {u : NonTerm N} (S : Finset (NonTerm N)) (v : NonTerm N) :
    IsForbiddenFinset (implicationalCut X u) S v ↔ X ⊆ S ∧ u ∉ S ∧ v = u := by
  classical
  constructor
  · intro hforb
    by_cases hsat : X ⊆ S ∧ u ∉ S
    · refine ⟨hsat.1, hsat.2, ?_⟩
      by_contra hvu
      have hT : implicationalCut X u (insert u S) := fun _ ↦ Finset.mem_insert_self u S
      have hiff : v ∈ S ↔ v ∈ insert u S := by simp [hvu]
      exact hforb (insert u S) (Finset.subset_insert u S) hiff hT
    · exfalso
      have hS : implicationalCut X u S := by
        intro hXS
        by_contra huS
        exact hsat ⟨hXS, huS⟩
      exact hforb S Finset.Subset.rfl Iff.rfl hS
  · rintro ⟨hXS, huS, hvu⟩ T hST hiff hBT
    subst hvu
    have huT : v ∈ T := hBT (hXS.trans hST)
    exact huS (hiff.mpr huT)

/-- Every implicational cut predicate `B_{X ⇒ u}` is lattice-linear (`main.tex:701-706`). -/
theorem isLatticeLinearFinset_implicationalCut {N : Network V} (X : Finset (NonTerm N))
    (u : NonTerm N) : IsLatticeLinearFinset (implicationalCut X u) := by
  intro S hS
  have hnot : X ⊆ S ∧ u ∉ S := by
    unfold implicationalCut at hS
    push Not at hS
    exact hS
  exact ⟨u, (isForbiddenFinset_implicationalCut_iff S u).mpr ⟨hnot.1, hnot.2, rfl⟩⟩

/-- Every implicational cut predicate `B_{X ⇒ u}` is a $2$-transition predicate
(`main.tex:1003`). -/
theorem isKTransition_two_implicationalCut {N : Network V} (X : Finset (NonTerm N))
    (u : NonTerm N) : IsKTransition (implicationalCut X u) 2 := by
  classical
  have h : IsKTransition (fun S : Finset (NonTerm N) ↦ ¬ (X ⊆ S) ∨ u ∈ S) 2 :=
    isKTransition_two_of_antitone_or_monotone
      (fun S T hST hT hXS ↦ hT (hXS.trans hST))
      (fun S T hST huS ↦ hST huS)
  intro m x hx
  have heq : chainTransitions (implicationalCut X u) x =
      chainTransitions (fun S : Finset (NonTerm N) ↦ ¬ (X ⊆ S) ∨ u ∈ S) x := by
    rw [chainTransitions_eq_card_filter, chainTransitions_eq_card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, implicationalCut, imp_iff_not_or]
  rw [heq]
  exact h m x hx

/-- The inclusion constraint `B_{∅ ⇒ u}(S) ↔ u ∈ S` (used in Algorithm 3) is $1$-transition
(`main.tex:1005, 1133-1144`). -/
theorem isKTransition_one_implicationalCut_empty {N : Network V} (u : NonTerm N) :
    IsKTransition (implicationalCut ∅ u) 1 :=
  isKTransition_one_of_monotone fun _ _ hST hS _ ↦ hST (hS (Finset.empty_subset _))

/-- Single-premise implicational cuts `B_{{u} ⇒ v}` are regular (`main.tex:731-733`). -/
theorem isRegularFinset_implicationalCut_singleton {N : Network V} (u v : NonTerm N) :
    IsRegularFinset (implicationalCut {u} v) := by
  refine ⟨isLatticeLinearFinset_implicationalCut {u} v, fun S hS ↦ ?_⟩
  have hnot : u ∈ S ∧ v ∉ S := by
    unfold implicationalCut at hS
    simpa [Finset.singleton_subset_iff] using hS
  refine ⟨u, fun T hTS hiff hBT ↦ ?_⟩
  have huT : u ∈ T := hiff.mpr hnot.1
  have hvT : v ∈ T := hBT (Finset.singleton_subset_iff.mpr huT)
  exact hnot.2 (hTS hvT)

/-- Empty-premise implicational cuts `B_{∅ ⇒ u}` are regular. -/
theorem isRegularFinset_implicationalCut_empty {N : Network V} (u : NonTerm N) :
    IsRegularFinset (implicationalCut ∅ u) := by
  refine ⟨isLatticeLinearFinset_implicationalCut ∅ u, fun S hS ↦ ?_⟩
  have huS : u ∉ S := fun hu ↦ hS fun _ ↦ hu
  refine ⟨u, fun T _ hiff hBT ↦ huS (hiff.mp (hBT (Finset.empty_subset _)))⟩

/-- **Uniformly directed `(s, t)`-cut** (`main.tex:715`): an `(s, t)`-cut `(S, T)` with no
positive-capacity edge directed from `T = V \ S` into `S`. -/
@[expose] def IsUniformlyDirectedCut (N : Network V) (S : Finset V) : Prop :=
  ∀ u v : V, 0 < N.cap u v → u ∉ S → v ∉ S

end ExamplesNoDec

section ExamplesDec

variable {V : Type*} [DecidableEq V]

/-- Strong advancement operator for the implicational cut predicate `B_{X ⇒ u}`
(`main.tex:708-710`): advances `{u}` when `X ⊆ S` and `u ∉ S`, and `∅` otherwise. -/
@[expose] def implicationalCutAdv {N : Network V} (X : Finset (NonTerm N)) (u : NonTerm N)
    (S : Finset (NonTerm N)) : Finset (NonTerm N) :=
  if X ⊆ S ∧ u ∉ S then {u} else ∅

/-- `implicationalCutAdv` is a strong advancement operator for `B_{X ⇒ u}` (`main.tex:708-710`). -/
theorem isStrongAdv_implicationalCutAdv [Fintype V] {N : Network V} (X : Finset (NonTerm N))
    (u : NonTerm N) :
    IsStrongAdv (implicationalCut X u) (implicationalCutAdv X u) := by
  refine
    { sound := fun S v hv ↦ ?_
      progress := fun S hS _ ↦ ?_
      empty_of_sat := fun S hS ↦ ?_
      sat_of_exists := fun S _ ↦ ?_
      univ_of_infeasible := fun S hinfeas ↦ ?_ }
  · unfold implicationalCutAdv at hv
    split_ifs at hv with hcond
    · rw [Finset.mem_singleton.mp hv]
      exact ⟨hcond.2, (isForbiddenFinset_implicationalCut_iff S u).mpr ⟨hcond.1, hcond.2, rfl⟩⟩
    · exact absurd hv (Finset.notMem_empty _)
  · have hcond : X ⊆ S ∧ u ∉ S := by
      unfold implicationalCut at hS
      push Not at hS
      exact hS
    exact ⟨u, by simp [implicationalCutAdv, hcond]⟩
  · unfold implicationalCutAdv
    split_ifs with hcond
    · exact absurd (hS hcond.1) hcond.2
    · rfl
  · unfold implicationalCut implicationalCutAdv
    split_ifs with hcond
    · intro _
      exact Finset.mem_union_right _ (Finset.mem_singleton_self u)
    · intro hX
      rw [Finset.union_empty] at hX ⊢
      by_contra huS
      exact hcond ⟨hX, huS⟩
  · exfalso
    exact hinfeas ⟨Finset.univ, Finset.subset_univ S, fun _ ↦ Finset.mem_univ u⟩

/-- **Repaired Example `ex:udc`** (`main.tex:722-734`): on a terminal `(s, t)`-flow network, an
`(s, t)`-cut `S` is uniformly directed if and only if it satisfies the conjunction
`⋀_{(u, v) ∈ E} B_{{v} ⇒ u}` (correcting the `S`/`T` transposition in `main.tex:723`). -/
theorem isUniformlyDirectedCut_iff_conj_implicational (N : Network V) (hst : N.s ≠ N.t)
    (hterm : IsTerminalNetwork N) (X : Finset (NonTerm N)) :
    cutPred N (IsUniformlyDirectedCut N) X ↔
      ∀ u v : NonTerm N, 0 < N.cap u.val v.val → implicationalCut {v} u X := by
  constructor
  · intro hudc u v hcap hvX
    have hvS : v.val ∈ cutOfNonTerm N X :=
      (mem_cutOfNonTerm_nonTerm N X v).mpr (Finset.singleton_subset_iff.mp hvX)
    by_contra huX
    have huS : u.val ∉ cutOfNonTerm N X := by
      rwa [mem_cutOfNonTerm_nonTerm]
    exact hudc u.val v.val hcap huS hvS
  · intro himp u v hcap huS hvS
    have hus : u ≠ N.s := fun h ↦ huS (h ▸ source_mem_cutOfNonTerm N X)
    have hut : u ≠ N.t := fun h ↦ by
      have h0 : N.cap u v = 0 := h ▸ hterm.2 v
      omega
    have hvt : v ≠ N.t := fun h ↦ sink_not_mem_cutOfNonTerm N hst X (h ▸ hvS)
    have hvs : v ≠ N.s := fun h ↦ by
      have h0 : N.cap u v = 0 := h ▸ hterm.1 u
      omega
    let u' : NonTerm N := ⟨u, hus, hut⟩
    let v' : NonTerm N := ⟨v, hvs, hvt⟩
    have hv'X : v' ∈ X := (mem_cutOfNonTerm_nonTerm N X v').mp hvS
    have hu'X : u' ∈ X := himp u' v' hcap (Finset.singleton_subset_iff.mpr hv'X)
    exact huS ((mem_cutOfNonTerm_nonTerm N X u').mpr hu'X)

/-- The uniformly directed cut predicate is regular on `(C(s, t), ≤)` for every terminal
`(s, t)`-flow network (`main.tex:722-734`). -/
theorem isRegularFinset_uniformlyDirectedCut (N : Network V) (hst : N.s ≠ N.t)
    (hterm : IsTerminalNetwork N) :
    IsRegularFinset (cutPred N (IsUniformlyDirectedCut N)) := by
  have heq : cutPred N (IsUniformlyDirectedCut N) =
      fun X ↦ ∀ u v : NonTerm N, 0 < N.cap u.val v.val → implicationalCut {v} u X := by
    funext X
    exact propext (isUniformlyDirectedCut_iff_conj_implicational N hst hterm X)
  rw [heq]
  constructor
  · intro X hX
    push Not at hX
    obtain ⟨u, v, hcap, hnot⟩ := hX
    obtain ⟨w, hw⟩ := (isRegularFinset_implicationalCut_singleton v u).1 X hnot
    exact ⟨w, fun T hXT hiff hT ↦ hw T hXT hiff (hT u v hcap)⟩
  · intro X hX
    push Not at hX
    obtain ⟨u, v, hcap, hnot⟩ := hX
    obtain ⟨w, hw⟩ := (isRegularFinset_implicationalCut_singleton v u).2 X hnot
    exact ⟨w, fun T hTX hiff hT ↦ hw T hTX hiff (hT u v hcap)⟩

end ExamplesDec

/-! ### Lemma `lem:forbidden-characterization` (Integral and Real Capacities, `main.tex:757-768`) -/

section ForbiddenCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma `lem:forbidden-characterization` (integral capacities)** (`main.tex:757-768`):
for a max-flow `f` on `N` (`N.s ≠ N.t`) and any `(s, t)`-cut `S`, `S` is a min-cut iff every
forward edge across `S` is saturated (`f u v = N.cap u v`) and every backward edge across `S`
carries zero flow (`f v u = 0`). -/
theorem isMinCut_iff_saturated_and_zero_backward {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {S : Finset V} (hS : N.IsCut S) :
    N.IsMinCut S ↔
      (∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f u v = N.cap u v) ∧
        (∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f v u = 0) := by
  constructor
  · intro hmin
    obtain ⟨S₀, hS₀, hval₀⟩ := (f.isMaxFlow_iff_exists_cut_value_eq hst).mp hf
    have hcap_le : N.cutCapacity S ≤ N.cutCapacity S₀ := hmin.2 S₀ hS₀
    have hval_le : f.value ≤ (N.cutCapacity S : ℤ) := f.value_le_cutCapacity hS
    have hval_eq : f.value = (N.cutCapacity S : ℤ) := by omega
    rw [f.value_eq_netFlow_across_cut hS] at hval_eq
    have hfwd_le :
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v : ℤ)) ≤
          ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (N.cap u v : ℤ) :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
        exact_mod_cast f.le_cap u v
    have hbwd_nn : 0 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f v u : ℤ) :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Int.natCast_nonneg _
    have hcast : (N.cutCapacity S : ℤ) =
        ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (N.cap u v : ℤ) := by
      simp only [Network.cutCapacity, Nat.cast_sum]
    have hfwd_eq :
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v : ℤ)) =
          ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (N.cap u v : ℤ) := by omega
    have hbwd_eq : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f v u : ℤ)) = 0 := by omega
    constructor
    · intro u hu v hv
      have hdiff_zero :
          (∑ x ∈ S, ∑ y ∈ Finset.univ \ S, ((N.cap x y : ℤ) - (f x y : ℤ))) = 0 := by
        simp only [Finset.sum_sub_distrib, hfwd_eq, sub_self]
      have houter :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          Finset.sum_nonneg fun y _ ↦ by
            have := f.le_cap x y
            omega).mp hdiff_zero u hu
      have hinner :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
          have := f.le_cap u y
          omega).mp houter v hv
      omega
    · intro u hu v hv
      have houter :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          Finset.sum_nonneg fun y _ ↦ Int.natCast_nonneg (f y x)).mp hbwd_eq u hu
      have hinner :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ Int.natCast_nonneg (f y u)).mp houter v hv
      omega
  · rintro ⟨hsat, hzero⟩
    have hres0 : ∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f.resCap u v = 0 := by
      intro u hu v hv
      unfold Network.Flow.resCap
      rw [hsat u hu v hv, hzero u hu v hv]
      simp
    exact f.isMinCut_of_value_eq_cutCapacity hS (f.value_eq_cutCapacity_of_resCap_eq_zero hS hres0)

/-- Compact residual-capacity form of Lemma `lem:forbidden-characterization`: `S` is a min-cut
iff no arc leaving `S` has positive residual capacity under `f`. -/
theorem isMinCut_iff_resCap_eq_zero {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {S : Finset V} (hS : N.IsCut S) :
    N.IsMinCut S ↔ ∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f.resCap u v = 0 := by
  rw [isMinCut_iff_saturated_and_zero_backward hst hf hS]
  constructor
  · rintro ⟨hsat, hzero⟩ u hu v hv
    unfold Network.Flow.resCap
    rw [hsat u hu v hv, hzero u hu v hv]
    simp
  · intro h0
    refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
    · have hz := h0 u hu v hv
      unfold Network.Flow.resCap at hz
      have hle := f.le_cap u v
      omega
    · have hz := h0 u hu v hv
      unfold Network.Flow.resCap at hz
      omega

/-- **Lemma `lem:forbidden-characterization` (real / linearly ordered field capacities)**
(`main.tex:757-768`): over any linearly ordered field `K` (e.g. `ℝ`), for any feasible flow `f`
achieving maximum flow value `minRealCutBetween W s t`, an `(s, t)`-cut `S` is a min-cut iff
every forward edge across `S` is saturated and every backward edge across `S` has zero flow. -/
theorem isMinRealCut_iff_saturated_and_zero_backward {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {W : V → V → K} {s t : V} (hst : s ≠ t)
    {f : V × V → K} (hnn : ∀ u v, 0 ≤ f (u, v)) (hcap : ∀ u v, f (u, v) ≤ W u v)
    (hcons : ∀ v, v ≠ s → v ≠ t → ∑ u, f (u, v) = ∑ w, f (v, w))
    (hval_min : realNetOut f s = minRealCutBetween W s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    (∀ T : Finset V, s ∈ T → t ∉ T → cutWeight W S ≤ cutWeight W T) ↔
      (∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f (u, v) = W u v) ∧
        (∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f (v, u) = 0) := by
  have hnet_eq : ∀ x : V, realNetOut f x = ∑ w, f (x, w) - ∑ u, f (u, x) := by
    intro x
    have hdecomp : f = ∑ e : V × V, Pi.single e (f e) := by
      ext e
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : ∀ (A : Finset (V × V)),
        realNetOut (∑ e ∈ A, Pi.single e (f e)) x =
          ∑ e ∈ A, realNetOut (Pi.single e (f e)) x := by
      intro A
      induction A using Finset.cons_induction with
      | empty =>
        have hz : realNetOut (0 : V × V → K) x = 0 := by
          have := realNetOut_smul (0 : K) (0 : V × V → K) x
          simpa using this
        simpa using hz
      | cons a A ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, realNetOut_add, ih]
    conv_lhs => rw [hdecomp, hlin]
    simp only [realNetOut_single, Finset.sum_sub_distrib, Fintype.sum_prod_type]
    congr 1
    · rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [Ne.symm ha]) (by simp)]
      simp
    · simp
  have hnet_zero : ∀ {v : V}, v ≠ s → v ≠ t → realNetOut f v = 0 := by
    intro v hvs hvt
    rw [hnet_eq v, hcons v hvs hvt, sub_self]
  have hnet_sub : ∀ {X : Finset V}, s ∈ X → t ∉ X →
      realNetOut f s =
        ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, f (u, v) - ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, f (v, u) := by
    intro X hsX htX
    have hsplit (x : V) : realNetOut f x =
        (∑ v ∈ Finset.univ \ X, f (x, v) - ∑ v ∈ Finset.univ \ X, f (v, x)) +
          (∑ v ∈ X, f (x, v) - ∑ v ∈ X, f (v, x)) := by
      rw [hnet_eq, ← Finset.sum_sdiff (Finset.subset_univ X) (f := fun v ↦ f (x, v)),
        ← Finset.sum_sdiff (Finset.subset_univ X) (f := fun v ↦ f (v, x))]
      ring
    rw [← Finset.sum_eq_single_of_mem s hsX
        (fun x hx hxs ↦ hnet_zero hxs fun h ↦ htX (h ▸ hx)),
      Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_comm (s := X) (t := X) (f := fun x v ↦ f (v, x)),
      sub_self, add_zero]
  constructor
  · intro hmin
    obtain ⟨S₀, hs₀, ht₀, hS₀eq⟩ := exists_cutWeight_eq_minRealCutBetween W hst
    have hcap_le : cutWeight W S ≤ minRealCutBetween W s t := hS₀eq ▸ hmin S₀ hs₀ ht₀
    have hcap_ge : minRealCutBetween W s t ≤ cutWeight W S := minRealCutBetween_le_cutWeight W hs ht
    have hval_eq : realNetOut f s = cutWeight W S := hval_min.trans (le_antisymm hcap_ge hcap_le)
    rw [hnet_sub hs ht, cutWeight] at hval_eq
    have hfwd_le :
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f (u, v)) ≤
          ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, W u v :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hcap u v
    have hbwd_nn : 0 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f (v, u) :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnn v u
    have hfwd_eq :
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f (u, v)) =
          ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, W u v := by linarith
    have hbwd_eq : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f (v, u)) = 0 := by linarith
    constructor
    · intro u hu v hv
      have hdiff_zero :
          (∑ x ∈ S, ∑ y ∈ Finset.univ \ S, (W x y - f (x, y))) = 0 := by
        simp only [Finset.sum_sub_distrib, hfwd_eq, sub_self]
      have houter :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          Finset.sum_nonneg fun y _ ↦ sub_nonneg.mpr (hcap x y)).mp hdiff_zero u hu
      have hinner :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
          sub_nonneg.mpr (hcap u y)).mp houter v hv
      linarith
    · intro u hu v hv
      have houter :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          Finset.sum_nonneg fun y _ ↦ hnn y x).mp hbwd_eq u hu
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y u).mp houter v hv
  · rintro ⟨hsat, hzero⟩ T hsT htT
    have hval_eq : realNetOut f s = cutWeight W S := by
      rw [hnet_sub hs ht, cutWeight,
        Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hsat u hu v hv,
        Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ hzero u hu v hv, sub_zero]
    rw [← hval_eq, hnet_sub hsT htT, cutWeight]
    linarith [Finset.sum_le_sum (s := T) fun u _ ↦ Finset.sum_le_sum (s := Finset.univ \ T)
        fun v _ ↦ hcap u v,
      Finset.sum_nonneg (s := T) fun u _ ↦ Finset.sum_nonneg (s := Finset.univ \ T)
        fun v _ ↦ hnn v u]

end ForbiddenCharacterization

/-! ### Regularity of Min-Cuts, Algorithm 1, and Strong Advancement (`main.tex:784-836`) -/

section MinCutRegularityAndAdvancement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The intersection of two min-cuts is a min-cut (`main.tex:695, 811-836`). -/
theorem isMinCut_inter {N : Network V} (hst : N.s ≠ N.t) {S₁ S₂ : Finset V}
    (h₁ : N.IsMinCut S₁) (h₂ : N.IsMinCut S₂) : N.IsMinCut (S₁ ∩ S₂) := by
  obtain ⟨f, _, hf, _, _⟩ := N.exists_maxFlow_eq_minCut hst
  have hcut : N.IsCut (S₁ ∩ S₂) :=
    ⟨Finset.mem_inter.mpr ⟨h₁.1.1, h₂.1.1⟩, fun h ↦ h₁.1.2 (Finset.mem_inter.mp h).1⟩
  rw [isMinCut_iff_resCap_eq_zero hst hf hcut]
  intro u hu v hv
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_inter.mp hu
  have hvnot : v ∉ S₁ ∩ S₂ := (Finset.mem_sdiff.mp hv).2
  by_cases hv₁ : v ∈ S₁
  · have hv₂ : v ∉ S₂ := fun h ↦ hvnot (Finset.mem_inter.mpr ⟨hv₁, h⟩)
    exact (isMinCut_iff_resCap_eq_zero hst hf h₂.1).mp h₂ u hu₂ v
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv₂⟩)
  · exact (isMinCut_iff_resCap_eq_zero hst hf h₁.1).mp h₁ u hu₁ v
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv₁⟩)

/-- The union of two min-cuts is a min-cut (`main.tex:695, 811-836`). -/
theorem isMinCut_union {N : Network V} (hst : N.s ≠ N.t) {S₁ S₂ : Finset V}
    (h₁ : N.IsMinCut S₁) (h₂ : N.IsMinCut S₂) : N.IsMinCut (S₁ ∪ S₂) := by
  obtain ⟨f, _, hf, _, _⟩ := N.exists_maxFlow_eq_minCut hst
  have hcut : N.IsCut (S₁ ∪ S₂) :=
    ⟨Finset.mem_union_left _ h₁.1.1, fun h ↦
      (Finset.mem_union.mp h).elim h₁.1.2 h₂.1.2⟩
  rw [isMinCut_iff_resCap_eq_zero hst hf hcut]
  intro u hu v hv
  have hvnot : v ∉ S₁ ∪ S₂ := (Finset.mem_sdiff.mp hv).2
  have hv₁ : v ∉ S₁ := fun h ↦ hvnot (Finset.mem_union_left _ h)
  have hv₂ : v ∉ S₂ := fun h ↦ hvnot (Finset.mem_union_right _ h)
  rcases Finset.mem_union.mp hu with hu₁ | hu₂
  · exact (isMinCut_iff_resCap_eq_zero hst hf h₁.1).mp h₁ u hu₁ v
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv₁⟩)
  · exact (isMinCut_iff_resCap_eq_zero hst hf h₂.1).mp h₂ u hu₂ v
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv₂⟩)

/-- **Theorem `thm:min-cuts-ll` (regularity part)** (`main.tex:811-836`): the min-cut predicate
`B_MC` is regular (both lattice-linear and dual lattice-linear) over `(C(s, t), ≤) ≃ 2^{V \ {s, t}}`
for every `(s, t)`-flow network with `N.s ≠ N.t`. -/
theorem isRegularFinset_minCut (N : Network V) (hst : N.s ≠ N.t) :
    IsRegularFinset (cutPred N N.IsMinCut) := by
  by_cases hne : Nonempty (NonTerm N)
  · rw [isRegularFinset_iff_sublattice]
    refine ⟨fun X Y hX hY ↦ ?_, fun X Y hX hY ↦ ?_⟩
    · unfold cutPred at hX hY ⊢
      rw [cutOfNonTerm_inter]
      exact isMinCut_inter hst hX hY
    · unfold cutPred at hX hY ⊢
      rw [cutOfNonTerm_union]
      exact isMinCut_union hst hX hY
  · have hall : ∀ X : Finset (NonTerm N), cutPred N N.IsMinCut X := by
      intro X
      refine ⟨isCut_cutOfNonTerm N hst X, fun T hT ↦ ?_⟩
      have hTeq : T = cutOfNonTerm N X := by
        ext v
        by_cases hvs : v = N.s
        · subst hvs; simp [hT.1, source_mem_cutOfNonTerm]
        · by_cases hvt : v = N.t
          · subst hvt; simp [hT.2, sink_not_mem_cutOfNonTerm N hst X]
          · exact False.elim (hne ⟨⟨v, hvs, hvt⟩⟩)
      rw [hTeq]
    exact ⟨fun X hX ↦ absurd (hall X) hX, fun X hX ↦ absurd (hall X) hX⟩

/-- Regularity of the real-capacity min-cut predicate over any linearly ordered field `K` (e.g.
`ℝ`, `main.tex:615, 811-836`), proved via submodularity of `Cslib.WeightedCut.cutWeight`. -/
theorem isRegularFinset_minRealCut {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : V → V → K) (hW : ∀ u v, 0 ≤ W u v) (s t : V) (hst : s ≠ t) :
    let N₀ : Network V := ⟨fun _ _ ↦ 0, s, t⟩
    IsRegularFinset (cutPred N₀ fun S ↦
      s ∈ S ∧ t ∉ S ∧ ∀ T : Finset V, s ∈ T → t ∉ T → cutWeight W S ≤ cutWeight W T) := by
  let N₀ : Network V := ⟨fun _ _ ↦ 0, s, t⟩
  by_cases hne : Nonempty (NonTerm N₀)
  · rw [isRegularFinset_iff_sublattice]
    have hboth : ∀ X Y : Finset (NonTerm N₀),
        cutPred N₀ (fun S ↦ s ∈ S ∧ t ∉ S ∧
          ∀ T : Finset V, s ∈ T → t ∉ T → cutWeight W S ≤ cutWeight W T) X →
        cutPred N₀ (fun S ↦ s ∈ S ∧ t ∉ S ∧
          ∀ T : Finset V, s ∈ T → t ∉ T → cutWeight W S ≤ cutWeight W T) Y →
        cutWeight W (cutOfNonTerm N₀ X ∩ cutOfNonTerm N₀ Y) ≤
          cutWeight W (cutOfNonTerm N₀ X) ∧
        cutWeight W (cutOfNonTerm N₀ X ∪ cutOfNonTerm N₀ Y) ≤
          cutWeight W (cutOfNonTerm N₀ X) := by
      intro X Y hX hY
      have hsI : s ∈ cutOfNonTerm N₀ X ∩ cutOfNonTerm N₀ Y :=
        Finset.mem_inter.mpr ⟨hX.1, hY.1⟩
      have htI : t ∉ cutOfNonTerm N₀ X ∩ cutOfNonTerm N₀ Y :=
        fun h ↦ hX.2.1 (Finset.mem_inter.mp h).1
      have hsU : s ∈ cutOfNonTerm N₀ X ∪ cutOfNonTerm N₀ Y :=
        Finset.mem_union_left _ hX.1
      have htU : t ∉ cutOfNonTerm N₀ X ∪ cutOfNonTerm N₀ Y :=
        fun h ↦ (Finset.mem_union.mp h).elim hX.2.1 hY.2.1
      have hsub := cutWeight_union_add_cutWeight_inter_le_of_nonneg W hW
        (cutOfNonTerm N₀ X) (cutOfNonTerm N₀ Y)
      have hXYeq : cutWeight W (cutOfNonTerm N₀ Y) = cutWeight W (cutOfNonTerm N₀ X) :=
        le_antisymm (hY.2.2 _ hX.1 hX.2.1) (hX.2.2 _ hY.1 hY.2.1)
      have hIge : cutWeight W (cutOfNonTerm N₀ X) ≤
          cutWeight W (cutOfNonTerm N₀ X ∩ cutOfNonTerm N₀ Y) := hX.2.2 _ hsI htI
      have hUge : cutWeight W (cutOfNonTerm N₀ X) ≤
          cutWeight W (cutOfNonTerm N₀ X ∪ cutOfNonTerm N₀ Y) := hX.2.2 _ hsU htU
      constructor <;> linarith
    refine ⟨fun X Y hX hY ↦ ?_, fun X Y hX hY ↦ ?_⟩
    · unfold cutPred at hX hY ⊢
      rw [cutOfNonTerm_inter]
      refine ⟨Finset.mem_inter.mpr ⟨hX.1, hY.1⟩,
        fun h ↦ hX.2.1 (Finset.mem_inter.mp h).1, fun T hsT htT ↦ ?_⟩
      exact (hboth X Y hX hY).1.trans (hX.2.2 T hsT htT)
    · unfold cutPred at hX hY ⊢
      rw [cutOfNonTerm_union]
      refine ⟨Finset.mem_union_left _ hX.1,
        fun h ↦ (Finset.mem_union.mp h).elim hX.2.1 hY.2.1, fun T hsT htT ↦ ?_⟩
      exact (hboth X Y hX hY).2.trans (hX.2.2 T hsT htT)
  · have hall : ∀ X : Finset (NonTerm N₀),
        cutPred N₀ (fun S ↦
          s ∈ S ∧ t ∉ S ∧ ∀ T : Finset V, s ∈ T → t ∉ T → cutWeight W S ≤ cutWeight W T) X := by
      intro X
      have hs0 : s ∈ cutOfNonTerm N₀ X := source_mem_cutOfNonTerm N₀ X
      have ht0 : t ∉ cutOfNonTerm N₀ X := sink_not_mem_cutOfNonTerm N₀ hst X
      refine ⟨hs0, ht0, fun T hsT htT ↦ ?_⟩
      have hTeq : T = cutOfNonTerm N₀ X := by
        ext v
        by_cases hvs : v = s
        · subst hvs; exact iff_of_true hsT hs0
        · by_cases hvt : v = t
          · subst hvt; exact iff_of_false htT ht0
          · exact False.elim (hne ⟨⟨v, hvs, hvt⟩⟩)
      rw [hTeq]
    exact ⟨fun X hX ↦ absurd (hall X) hX, fun X hX ↦ absurd (hall X) hX⟩

/-- The finite ring of sets formed by all min-cuts of `N` satisfying a regular predicate `B`
(`main.tex:695, 1101-1108`). -/
@[expose] def constrainedMinCutsRing (N : Network V) (hst : N.s ≠ N.t)
    (B : Finset (NonTerm N) → Prop) [DecidablePred B]
    (hB_inter : ∀ X Y, B X → B Y → B (X ∩ Y))
    (hB_union : ∀ X Y, B X → B Y → B (X ∪ Y)) : RingOfSets (NonTerm N) where
  carrier := Finset.univ.filter fun X ↦ cutPred N N.IsMinCut X ∧ B X
  union_mem := by
    intro X hX Y hY
    obtain ⟨hXmc, hXB⟩ := (Finset.mem_filter.mp hX).2
    obtain ⟨hYmc, hYB⟩ := (Finset.mem_filter.mp hY).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hB_union X Y hXB hYB⟩
    unfold cutPred at hXmc hYmc ⊢
    rw [cutOfNonTerm_union]
    exact isMinCut_union hst hXmc hYmc
  inter_mem := by
    intro X hX Y hY
    obtain ⟨hXmc, hXB⟩ := (Finset.mem_filter.mp hX).2
    obtain ⟨hYmc, hYB⟩ := (Finset.mem_filter.mp hY).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hB_inter X Y hXB hYB⟩
    unfold cutPred at hXmc hYmc ⊢
    rw [cutOfNonTerm_inter]
    exact isMinCut_inter hst hXmc hYmc

/-- Membership characterization of `constrainedMinCutsRing`. -/
theorem mem_constrainedMinCutsRing_iff (N : Network V) (hst : N.s ≠ N.t)
    (B : Finset (NonTerm N) → Prop) [DecidablePred B]
    (hB_inter : ∀ X Y, B X → B Y → B (X ∩ Y))
    (hB_union : ∀ X Y, B X → B Y → B (X ∪ Y)) (X : Finset (NonTerm N)) :
    X ∈ (constrainedMinCutsRing N hst B hB_inter hB_union).carrier ↔
      cutPred N N.IsMinCut X ∧ B X := by
  simp [constrainedMinCutsRing]

/-! #### Algorithm 1 (1-hop residual edge check, `main.tex:784-810`) -/

/-- Raw vertex set returned by Algorithm 1 (`alg:forbidden`, `main.tex:784-810`, with the index
typo `f*(v, u) ≠ 0` on `main.tex:799` corrected to `f*(u, v) ≠ 0`): every vertex `w ∈ V \ S`
receiving a positive-residual-capacity arc from some `u ∈ S`. Note that `N.t` can appear here
when an unsaturated arc enters `N.t`. -/
@[expose] def alg1RawForbidden (N : Network V) (f : N.Flow) (S : Finset V) : Finset V :=
  Finset.univ.filter fun w ↦ w ∉ S ∧ ∃ u ∈ S, 0 < f.resCap u w

/-- Non-terminal vertices returned by Algorithm 1 (`alg:forbidden`) for cut `X`. -/
@[expose] def alg1Forbidden (N : Network V) (f : N.Flow) (X : Finset (NonTerm N)) :
    Finset (NonTerm N) :=
  Finset.univ.filter fun w : NonTerm N ↦
    w ∉ X ∧ ∃ u ∈ cutOfNonTerm N X, 0 < f.resCap u w.val

/-- Membership characterization of `alg1Forbidden`. -/
theorem mem_alg1Forbidden_iff (N : Network V) (f : N.Flow) (X : Finset (NonTerm N))
    (w : NonTerm N) :
    w ∈ alg1Forbidden N f X ↔ w ∉ X ∧ ∃ u ∈ cutOfNonTerm N X, 0 < f.resCap u w.val := by
  simp [alg1Forbidden]

/-- If `w ∈ alg1RawForbidden N f S`, then no min-cut `T ⊇ S` can exclude `w`
(`main.tex:820-829`). -/
theorem mem_minCut_of_mem_alg1RawForbidden {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {S T : Finset V} {w : V}
    (hw : w ∈ alg1RawForbidden N f S) (hST : S ⊆ T) (hT : N.IsMinCut T) : w ∈ T := by
  obtain ⟨_, u, huS, hres⟩ := (Finset.mem_filter.mp hw).2
  by_contra hwT
  have h0 := (isMinCut_iff_resCap_eq_zero hst hf hT.1).mp hT u (hST huS) w
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩)
  omega

/-- If Algorithm 1 flags the sink `N.t`, then no min-cut refines `S`. -/
theorem not_exists_minCut_of_sink_mem_alg1Raw {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {S : Finset V}
    (ht : N.t ∈ alg1RawForbidden N f S) : ¬ ∃ T, S ⊆ T ∧ N.IsMinCut T := by
  rintro ⟨T, hST, hT⟩
  exact hT.1.2 (mem_minCut_of_mem_alg1RawForbidden hst hf ht hST hT)

/-- Soundness of Algorithm 1: every non-terminal vertex returned by `alg1Forbidden N f X` is
genuinely forbidden for `B_MC` in `X` (`main.tex:820-829`). -/
theorem alg1Forbidden_sound {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) (X : Finset (NonTerm N)) (w : NonTerm N)
    (hw : w ∈ alg1Forbidden N f X) :
    w ∉ X ∧ IsForbiddenFinset (cutPred N N.IsMinCut) X w := by
  obtain ⟨hwX, u, huS, hres⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨hwX, fun Y hXY hiff hYmc ↦ ?_⟩
  have hraw : w.val ∈ alg1RawForbidden N f (cutOfNonTerm N X) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [mem_cutOfNonTerm_nonTerm], u, huS, hres⟩
  have hsub : cutOfNonTerm N X ⊆ cutOfNonTerm N Y := (cutOfNonTerm_subset_iff N).mpr hXY
  have hwInY : w.val ∈ cutOfNonTerm N Y :=
    mem_minCut_of_mem_alg1RawForbidden hst hf hraw hsub hYmc
  exact hwX (hiff.mpr ((mem_cutOfNonTerm_nonTerm N Y w).mp hwInY))

/-- **Algorithm 1 provides efficient (progress) advancement for `B_MC`**: it returns only
forbidden vertices outside `X`, and returns a nonempty subset whenever `X` is not a min-cut and
some min-cut refines `X`. (It does *not* return all forbidden vertices in general; see
`alg1Forbidden_not_strong_advancement` in `MinCutExamples.lean`.) -/
theorem isProgressAdv_alg1Forbidden {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) :
    IsProgressAdv (cutPred N N.IsMinCut) (alg1Forbidden N f) where
  sound := alg1Forbidden_sound hst hf
  progress := by
    intro X hnotmc ⟨Y, hXY, hYmc⟩
    have hcutX : N.IsCut (cutOfNonTerm N X) := isCut_cutOfNonTerm N hst X
    have hnotall : ¬ ∀ u ∈ cutOfNonTerm N X, ∀ v ∈ Finset.univ \ cutOfNonTerm N X,
        f.resCap u v = 0 := by
      rwa [← isMinCut_iff_resCap_eq_zero hst hf hcutX]
    push Not at hnotall
    obtain ⟨u, huS, v, hvT, hres⟩ := hnotall
    have hres_pos : 0 < f.resCap u v := Nat.pos_of_ne_zero hres
    have hvnotS : v ∉ cutOfNonTerm N X := (Finset.mem_sdiff.mp hvT).2
    have hvs : v ≠ N.s := fun h ↦ hvnotS (h ▸ source_mem_cutOfNonTerm N X)
    have hraw : v ∈ alg1RawForbidden N f (cutOfNonTerm N X) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvnotS, u, huS, hres_pos⟩
    have hvInY : v ∈ cutOfNonTerm N Y :=
      mem_minCut_of_mem_alg1RawForbidden hst hf hraw ((cutOfNonTerm_subset_iff N).mpr hXY) hYmc
    have hvt : v ≠ N.t := fun h ↦ hYmc.1.2 (h ▸ hvInY)
    let w : NonTerm N := ⟨v, hvs, hvt⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_, u, huS, hres_pos⟩⟩
    rwa [← mem_cutOfNonTerm_nonTerm N X w]

/-! #### Exact Strong Advancement of `B_MC` via Residual-Graph Reachability -/

/-- Vertex `v` is residually reachable from some vertex in `S` under max-flow `f`. -/
@[expose] def ResReachFromSet {N : Network V} (f : N.Flow) (S : Finset V) (v : V) : Prop :=
  ∃ u ∈ S, f.ResReachable u v

/-- Residual closure of `S` under max-flow `f`: all vertices reachable from `S` along
positive-residual-capacity arcs. -/
noncomputable def residualClosure {N : Network V} (f : N.Flow) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ ResReachFromSet f S v

omit [DecidableEq V] in
/-- Membership characterization of `residualClosure`. -/
theorem mem_residualClosure_iff {N : Network V} (f : N.Flow) (S : Finset V) (v : V) :
    v ∈ residualClosure f S ↔ ResReachFromSet f S v := by
  classical
  simp [residualClosure]

omit [DecidableEq V] in
/-- Every set `S` is contained in its residual closure. -/
theorem subset_residualClosure {N : Network V} (f : N.Flow) (S : Finset V) :
    S ⊆ residualClosure f S := fun u hu ↦
  (mem_residualClosure_iff f S u).mpr ⟨u, hu, Relation.ReflTransGen.refl⟩

/-- Every min-cut `T ⊇ S` contains the entire residual closure of `S` under any max-flow `f`. -/
theorem residualClosure_subset_minCut {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {S T : Finset V} (hST : S ⊆ T) (hT : N.IsMinCut T) :
    residualClosure f S ⊆ T := by
  intro v hv
  obtain ⟨u, huS, hreach⟩ := (mem_residualClosure_iff f S v).mp hv
  have huT : u ∈ T := hST huS
  clear hv
  induction hreach with
  | refl => exact huT
  | @tail a b _ hab ih =>
    by_contra hbT
    have h0 := (isMinCut_iff_resCap_eq_zero hst hf hT.1).mp hT a ih b
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbT⟩)
    omega

/-- When `N.t` is not residually reachable from `S` (`N.s ∈ S`), `residualClosure f S` is a
min-cut (in fact, the unique least min-cut refining `S`). -/
theorem isMinCut_residualClosure {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {S : Finset V} (hs : N.s ∈ S)
    (ht : ¬ ResReachFromSet f S N.t) : N.IsMinCut (residualClosure f S) := by
  have hcut : N.IsCut (residualClosure f S) :=
    ⟨subset_residualClosure f S hs, by rwa [mem_residualClosure_iff]⟩
  rw [isMinCut_iff_resCap_eq_zero hst hf hcut]
  intro u hu v hv
  by_contra hne
  have hpos : 0 < f.resCap u v := Nat.pos_of_ne_zero hne
  obtain ⟨w, hwS, hwu⟩ := (mem_residualClosure_iff f S u).mp hu
  have hv_in : v ∈ residualClosure f S :=
    (mem_residualClosure_iff f S v).mpr ⟨w, hwS, hwu.tail hpos⟩
  exact (Finset.mem_sdiff.mp hv).2 hv_in

/-- Exact feasibility criterion for min-cuts refining `S`: a min-cut `T ⊇ S` exists iff `N.t` is
not residually reachable from `S`. -/
theorem exists_minCut_superset_iff_not_resReachable_sink {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {S : Finset V} (hs : N.s ∈ S) :
    (∃ T, S ⊆ T ∧ N.IsMinCut T) ↔ ¬ ResReachFromSet f S N.t := by
  constructor
  · rintro ⟨T, hST, hT⟩ ht
    have htInT : N.t ∈ T :=
      residualClosure_subset_minCut hst hf hST hT ((mem_residualClosure_iff f S N.t).mpr ht)
    exact hT.1.2 htInT
  · intro hnot
    exact ⟨residualClosure f S, subset_residualClosure f S,
      isMinCut_residualClosure hst hf hs hnot⟩

/-- **True strong advancement operator for `B_MC`** (repaired Theorem `thm:min-cuts-ll`):
given a max-flow `f`, if `N.t` is residually reachable from `cutOfNonTerm N X`, all remaining
non-terminal vertices are vacuously forbidden and returned (`Finset.univ \ X`); otherwise,
precisely the non-terminal vertices outside `X` residually reachable from `cutOfNonTerm N X`
are returned, immediately advancing `X` to the least min-cut refining `X`. -/
noncomputable def strongMinCutAdv (N : Network V) (f : N.Flow) (X : Finset (NonTerm N)) :
    Finset (NonTerm N) := by
  classical
  exact if ResReachFromSet f (cutOfNonTerm N X) N.t then Finset.univ \ X
  else Finset.univ.filter fun w : NonTerm N ↦
    w ∉ X ∧ ResReachFromSet f (cutOfNonTerm N X) w.val

/-- **`strongMinCutAdv` satisfies `IsStrongAdv` for `B_MC`** (exact strong advancement of
min-cuts via residual-graph reachability). -/
theorem isStrongAdv_strongMinCutAdv {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) :
    IsStrongAdv (cutPred N N.IsMinCut) (strongMinCutAdv N f) := by
  classical
  have hfeas_iff : ∀ X : Finset (NonTerm N),
      (∃ Y, X ⊆ Y ∧ cutPred N N.IsMinCut Y) ↔ ¬ ResReachFromSet f (cutOfNonTerm N X) N.t := by
    intro X
    rw [← exists_minCut_superset_iff_not_resReachable_sink hst hf (source_mem_cutOfNonTerm N X)]
    constructor
    · rintro ⟨Y, hXY, hY⟩
      exact ⟨cutOfNonTerm N Y, (cutOfNonTerm_subset_iff N).mpr hXY, hY⟩
    · rintro ⟨T, hST, hT⟩
      refine ⟨nonTermOfCut N T, ?_, ?_⟩
      · rw [← cutOfNonTerm_subset_iff N, cutOfNonTerm_nonTermOfCut N hT.1]
        exact hST
      · unfold cutPred
        rwa [cutOfNonTerm_nonTermOfCut N hT.1]
  have hunion_eq : ∀ X : Finset (NonTerm N),
      ¬ ResReachFromSet f (cutOfNonTerm N X) N.t →
      cutOfNonTerm N (X ∪ strongMinCutAdv N f X) = residualClosure f (cutOfNonTerm N X) := by
    intro X hnot
    ext v
    rw [mem_cutOfNonTerm_iff, mem_residualClosure_iff]
    constructor
    · rintro (rfl | ⟨hv, hmem⟩)
      · exact ⟨N.s, source_mem_cutOfNonTerm N X, Relation.ReflTransGen.refl⟩
      · rcases Finset.mem_union.mp hmem with hvX | hvAdv
        · exact ⟨v, (mem_cutOfNonTerm_nonTerm N X ⟨v, hv⟩).mpr hvX, Relation.ReflTransGen.refl⟩
        · simp only [strongMinCutAdv, hnot, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
            true_and] at hvAdv
          exact hvAdv.2
    · intro hreach
      by_cases hvs : v = N.s
      · exact Or.inl hvs
      · have hvt : v ≠ N.t := fun h ↦ hnot (h ▸ hreach)
        right
        refine ⟨⟨hvs, hvt⟩, ?_⟩
        by_cases hvX : (⟨v, hvs, hvt⟩ : NonTerm N) ∈ X
        · exact Finset.mem_union_left _ hvX
        · apply Finset.mem_union_right
          simp only [strongMinCutAdv, hnot, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨hvX, hreach⟩
  refine
    { sound := fun X w hw ↦ ?_
      progress := fun X hnotmc hex ↦ ?_
      empty_of_sat := fun X hmc ↦ ?_
      sat_of_exists := fun X hex ↦ ?_
      univ_of_infeasible := fun X hinfeas ↦ ?_ }
  · unfold strongMinCutAdv at hw
    split_ifs at hw with ht
    · have hinfeas : ¬ ∃ Y, X ⊆ Y ∧ cutPred N N.IsMinCut Y :=
        fun h ↦ ((hfeas_iff X).mp h) ht
      exact ⟨(Finset.mem_sdiff.mp hw).2, fun Y hXY _ hYmc ↦ hinfeas ⟨Y, hXY, hYmc⟩⟩
    · obtain ⟨hwX, hreach⟩ := (Finset.mem_filter.mp hw).2
      refine ⟨hwX, fun Y hXY hiff hYmc ↦ ?_⟩
      have hwInY : w.val ∈ cutOfNonTerm N Y :=
        residualClosure_subset_minCut hst hf ((cutOfNonTerm_subset_iff N).mpr hXY) hYmc
          ((mem_residualClosure_iff f _ _).mpr hreach)
      exact hwX (hiff.mpr ((mem_cutOfNonTerm_nonTerm N Y w).mp hwInY))
  · have hnot : ¬ ResReachFromSet f (cutOfNonTerm N X) N.t := (hfeas_iff X).mp hex
    have hmc : cutPred N N.IsMinCut (X ∪ strongMinCutAdv N f X) := by
      unfold cutPred
      rw [hunion_eq X hnot]
      exact isMinCut_residualClosure hst hf (source_mem_cutOfNonTerm N X) hnot
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.union_empty] at hmc
    exact hnotmc hmc
  · have hnot : ¬ ResReachFromSet f (cutOfNonTerm N X) N.t :=
      (hfeas_iff X).mp ⟨X, Finset.Subset.rfl, hmc⟩
    ext w
    simp only [strongMinCutAdv, hnot, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro hwX hreach
    have hwInX : w.val ∈ cutOfNonTerm N X :=
      residualClosure_subset_minCut hst hf Finset.Subset.rfl hmc
        ((mem_residualClosure_iff f _ _).mpr hreach)
    exact hwX ((mem_cutOfNonTerm_nonTerm N X w).mp hwInX)
  · have hnot : ¬ ResReachFromSet f (cutOfNonTerm N X) N.t := (hfeas_iff X).mp hex
    unfold cutPred
    rw [hunion_eq X hnot]
    exact isMinCut_residualClosure hst hf (source_mem_cutOfNonTerm N X) hnot
  · have ht : ResReachFromSet f (cutOfNonTerm N X) N.t := by
      by_contra hnot
      exact hinfeas ((hfeas_iff X).mpr hnot)
    simp [strongMinCutAdv, ht]

/-- Advancing `X` by `strongMinCutAdv N f X` produces the exact least min-cut refining `X`
whenever one exists (`main.tex:548, 811-836`). -/
theorem isLeast_minCut_union_strongMinCutAdv {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {X : Finset (NonTerm N)}
    (hex : ∃ Y, X ⊆ Y ∧ cutPred N N.IsMinCut Y) :
    let Xstar := X ∪ strongMinCutAdv N f X
    X ⊆ Xstar ∧ cutPred N N.IsMinCut Xstar ∧
      ∀ Y, X ⊆ Y → cutPred N N.IsMinCut Y → Xstar ⊆ Y := by
  have hadv := isStrongAdv_strongMinCutAdv hst hf
  refine ⟨Finset.subset_union_left, hadv.sat_of_exists X hex, fun Y hXY hYmc ↦ ?_⟩
  refine Finset.union_subset hXY fun w hw ↦ ?_
  obtain ⟨hwX, hforb⟩ := hadv.sound X w hw
  exact mem_of_isForbiddenFinset hforb hwX hXY hYmc

end MinCutRegularityAndAdvancement

/-! ### Algorithm 2 (`alg:constrained-cuts`) and Theorem `thm:k-trans` (`main.tex:936-1044`) -/

section ConstrainedMinCutAlgorithms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Algorithm 2 (`alg:constrained-cuts`) with 1-hop `alg1Forbidden`** (`main.tex:936-983`):
starting from the bottom cut `∅` (representing `{s}`), iteratively advances forbidden vertices for
`B_MC` (via `alg1Forbidden`) and `B` (via `advB`), returning `(result, rounds)`. -/
@[expose] def llpConstrainedMinCut (N : Network V) (f : N.Flow)
    (B : Finset (NonTerm N) → Prop) [DecidablePred B]
    (advB : Finset (NonTerm N) → Finset (NonTerm N)) :
    Option (Finset (NonTerm N)) × ℕ :=
  llpSolve (cutPred N N.IsMinCut) B (alg1Forbidden N f) advB ∅

/-- Expresses `llpConstrainedMinCut` directly in terms of `llpSolve`. -/
theorem llpConstrainedMinCut_eq (N : Network V) (f : N.Flow)
    (B : Finset (NonTerm N) → Prop) [DecidablePred B]
    (advB : Finset (NonTerm N) → Finset (NonTerm N)) :
    llpConstrainedMinCut N f B advB =
      llpSolve (cutPred N N.IsMinCut) B (alg1Forbidden N f) advB ∅ := rfl

/-- **Algorithm 2 (`alg:constrained-cuts`) with true strong advancement `strongMinCutAdv`**
(`main.tex:936-1044`): uses residual-reachability strong advancement for `B_MC` together with
`advB` for `B`, returning `(result, rounds)`. -/
noncomputable def llpConstrainedMinCutStrong (N : Network V) (f : N.Flow)
    (B : Finset (NonTerm N) → Prop) [DecidablePred B]
    (advB : Finset (NonTerm N) → Finset (NonTerm N)) :
    Option (Finset (NonTerm N)) × ℕ :=
  llpSolve (cutPred N N.IsMinCut) B (strongMinCutAdv N f) advB ∅

/-- Exact correctness and `≤ |V \ {s, t}|` round bound of `llpConstrainedMinCut`
(`main.tex:966-983`): finds the unique least min-cut satisfying `B` if one exists, else `none`, in
at most `Fintype.card (NonTerm N)` rounds. -/
theorem llpConstrainedMinCut_correct {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {B : Finset (NonTerm N) → Prop} [DecidablePred B]
    {advB : Finset (NonTerm N) → Finset (NonTerm N)} (hadvB : IsProgressAdv B advB) :
    (∀ Xstar, (llpConstrainedMinCut N f B advB).1 = some Xstar →
      cutPred N N.IsMinCut Xstar ∧ B Xstar ∧
        ∀ Y, cutPred N N.IsMinCut Y → B Y → Xstar ⊆ Y) ∧
    ((llpConstrainedMinCut N f B advB).1 = none → ¬ ∃ Y, cutPred N N.IsMinCut Y ∧ B Y) ∧
    (llpConstrainedMinCut N f B advB).2 ≤ Fintype.card (NonTerm N) := by
  obtain ⟨hSome, hNone, hRounds⟩ :=
    llpSolve_correct (isProgressAdv_alg1Forbidden hst hf) hadvB ∅
  refine ⟨fun Xstar h ↦ ?_, fun h ⟨Y, hYmc, hYB⟩ ↦ ?_, ?_⟩
  · obtain ⟨_, hmc, hB, hleast⟩ := hSome Xstar h
    exact ⟨hmc, hB, fun Y hYmc hYB ↦ hleast Y (Finset.empty_subset Y) hYmc hYB⟩
  · exact hNone h ⟨Y, Finset.empty_subset Y, hYmc, hYB⟩
  · simpa [llpConstrainedMinCut] using hRounds

/-- Exact correctness of `llpConstrainedMinCutStrong`: finds the unique least min-cut satisfying
`B` if one exists, else `none`. -/
theorem llpConstrainedMinCutStrong_correct {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {B : Finset (NonTerm N) → Prop} [DecidablePred B]
    {advB : Finset (NonTerm N) → Finset (NonTerm N)} (hadvB : IsProgressAdv B advB) :
    (∀ Xstar, (llpConstrainedMinCutStrong N f B advB).1 = some Xstar →
      cutPred N N.IsMinCut Xstar ∧ B Xstar ∧
        ∀ Y, cutPred N N.IsMinCut Y → B Y → Xstar ⊆ Y) ∧
    ((llpConstrainedMinCutStrong N f B advB).1 = none → ¬ ∃ Y, cutPred N N.IsMinCut Y ∧ B Y) := by
  obtain ⟨hSome, hNone, _⟩ :=
    llpSolve_correct (isStrongAdv_strongMinCutAdv hst hf).toIsProgressAdv hadvB ∅
  refine ⟨fun Xstar h ↦ ?_, fun h ⟨Y, hYmc, hYB⟩ ↦ ?_⟩
  · obtain ⟨_, hmc, hB, hleast⟩ := hSome Xstar h
    exact ⟨hmc, hB, fun Y hYmc hYB ↦ hleast Y (Finset.empty_subset Y) hYmc hYB⟩
  · exact hNone h ⟨Y, Finset.empty_subset Y, hYmc, hYB⟩

/-- **Repaired Theorem `thm:k-trans`** (`main.tex:1010-1044`): when `B_MC` uses true strong
advancement (`strongMinCutAdv`, via residual-graph reachability) and `B` is a $k$-transition
lattice-linear predicate with strong advancement `advB`, `llpConstrainedMinCutStrong` terminates
in at most `k + 1` rounds (and outputs the unique least min-cut satisfying `B`, or `none`). -/
theorem thm_k_trans_strong_advancement {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) {B : Finset (NonTerm N) → Prop} [DecidablePred B]
    {advB : Finset (NonTerm N) → Finset (NonTerm N)} (hadvB : IsStrongAdv B advB)
    {k : ℕ} (hk : IsKTransition B k) :
    (llpConstrainedMinCutStrong N f B advB).2 ≤ k + 1 :=
  llpLoop_rounds_le_of_kTransition (isStrongAdv_strongMinCutAdv hst hf) hadvB hk _ ∅

end ConstrainedMinCutAlgorithms

end Papers.arxiv_2512_18141
