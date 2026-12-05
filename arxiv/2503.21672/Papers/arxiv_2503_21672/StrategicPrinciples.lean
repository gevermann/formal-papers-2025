module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.DisjointUnion
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Strategic Principles, Super Lemma, and Section 2 Examples

Monotonicity Principle, Super Lemma (reduction of indistinguishable vertices), the four outcome
examples from Figure `\ref{fig:second_player_wins}`, and the converse counterexamples to
Proposition `\ref{prop:lastmove}` (`Figure \ref{fig:counterexamples}`) for `arXiv:2503.21672v1`.

## Main declarations

- `Papers.arxiv_2503_21672.prop_monotonicity_enforcerWinsLast`,
  `Papers.arxiv_2503_21672.prop_monotonicity_enforcerWinsSecondLast`,
  `Papers.arxiv_2503_21672.avoiderWinsLast_of_isSubhypergraph`,
  `Papers.arxiv_2503_21672.avoiderWinsSecondLast_of_isSubhypergraph`
- `Papers.arxiv_2503_21672.enforcerWins_iff_of_indistinguishable`,
  `Papers.arxiv_2503_21672.avoiderWins_iff_of_indistinguishable`,
  `Papers.arxiv_2503_21672.prop_reduced`
- `Papers.arxiv_2503_21672.figSecondPlayerAvoiderHypergraph`,
  `Papers.arxiv_2503_21672.figSecondPlayerSecondHypergraph`,
  `Papers.arxiv_2503_21672.figSecondPlayerFirstHypergraph`,
  `Papers.arxiv_2503_21672.figSecondPlayerEnforcerHypergraph`
- `Papers.arxiv_2503_21672.outcome_pathGraph_four`,
  `Papers.arxiv_2503_21672.outcome_cycleGraph_five`,
  `Papers.arxiv_2503_21672.counterexampleSecondLastMoveHypergraph`,
  `Papers.arxiv_2503_21672.counterexample_converse_lastmove_avoider`,
  `Papers.arxiv_2503_21672.counterexample_converse_lastmove_enforcer`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, Section `\ref{sec:general}`,
  lines 178–230, 272–280, 426–466): Figure `\ref{fig:second_player_wins}`, converse
  counterexamples for Proposition `\ref{prop:lastmove}` (Figure `\ref{fig:counterexamples}`),
  Proposition `\ref{prop:monotonicity}`, and Proposition `\ref{prop:reduced}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section Monotonicity

variable {V : Type*}

private lemma union_trivialOn_sdiff_vertexSet {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) :
    V(hypergraphUnion H' (Hypergraph.trivialOn (V(H) \ V(H')))) = V(H) := by
  rw [hypergraphUnion_vertexSet, Hypergraph.trivialOn_vertexSet,
    Set.union_sdiff_cancel (Hypergraph.isSubhypergraph_iff.mp hsub).1]

private lemma union_trivialOn_sdiff_edgeSet {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) :
    E(hypergraphUnion H' (Hypergraph.trivialOn (V(H) \ V(H')))) ⊆ E(H) := by
  rw [hypergraphUnion_edgeSet, Hypergraph.trivialOn_edgeSet, Set.union_empty]
  exact (Hypergraph.isSubhypergraph_iff.mp hsub).2

/-- Proposition `\ref{prop:monotonicity}` (Monotonicity Principle, last-player half): if
`H'` is a subhypergraph of a finite hypergraph `H` and Enforcer wins on `H'` as last player,
then Enforcer wins on `H` as last player. -/
theorem prop_monotonicity_enforcerWinsLast {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) (hV : V(H).Finite) (hwin : EnforcerWinsLast H') :
    EnforcerWinsLast H := by
  let H₀ := hypergraphUnion H' (Hypergraph.trivialOn (V(H) \ V(H')))
  have hadd : outcome H₀ = outcome H' :=
    coro_isolated_add hwin.finite hV.sdiff disjoint_sdiff_self_right
  have hwin₀ : EnforcerWinsLast H₀ :=
    outcome_eq_enforcer_iff.mp (hadd.trans (outcome_eq_enforcer_iff.mpr hwin))
  exact hwin₀.mono_edges (union_trivialOn_sdiff_vertexSet hsub)
    (union_trivialOn_sdiff_edgeSet hsub)

/-- Proposition `\ref{prop:monotonicity}` (Monotonicity Principle, second-to-last-player half):
if `H'` is a subhypergraph of a finite hypergraph `H` and Enforcer wins on `H'` as
second-to-last player, then Enforcer wins on `H` as second-to-last player. -/
theorem prop_monotonicity_enforcerWinsSecondLast {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) (hV : V(H).Finite) (hwin : EnforcerWinsSecondLast H') :
    EnforcerWinsSecondLast H := by
  let H₀ := hypergraphUnion H' (Hypergraph.trivialOn (V(H) \ V(H')))
  have hV' := hwin.finite
  have hadd : outcome H₀ = outcome H' :=
    coro_isolated_add hV' hV.sdiff disjoint_sdiff_self_right
  have hne' : outcome H' ≠ .avoider := by
    rw [Ne, outcome_eq_avoider_iff, avoiderWinsLast_iff_not_enforcerWinsSecondLast hV',
      Classical.not_not]
    exact hwin
  have hV₀ : V(H₀) = V(H) := union_trivialOn_sdiff_vertexSet hsub
  have hwin₀ : EnforcerWinsSecondLast H₀ := by
    rw [← Classical.not_not (a := EnforcerWinsSecondLast H₀),
      ← avoiderWinsLast_iff_not_enforcerWinsSecondLast (hV₀ ▸ hV), ← outcome_eq_avoider_iff, hadd]
    exact hne'
  exact hwin₀.mono_edges hV₀ (union_trivialOn_sdiff_edgeSet hsub)

/-- Antitonicity of `AvoiderWinsLast` under subhypergraphs. -/
theorem avoiderWinsLast_of_isSubhypergraph {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) (hwin : AvoiderWinsLast H) : AvoiderWinsLast H' := by
  have hV := hwin.finite
  have hV' := hV.subset (Hypergraph.isSubhypergraph_iff.mp hsub).1
  rw [avoiderWinsLast_iff_not_enforcerWinsSecondLast hV']
  exact fun hE' ↦ (avoiderWinsLast_iff_not_enforcerWinsSecondLast hV).mp hwin
    (prop_monotonicity_enforcerWinsSecondLast hsub hV hE')

/-- Antitonicity of `AvoiderWinsSecondLast` under subhypergraphs. -/
theorem avoiderWinsSecondLast_of_isSubhypergraph {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) (hwin : AvoiderWinsSecondLast H) :
    AvoiderWinsSecondLast H' := by
  have hV := hwin.finite
  have hV' := hV.subset (Hypergraph.isSubhypergraph_iff.mp hsub).1
  rw [← Classical.not_not (a := AvoiderWinsSecondLast H'),
    ← enforcerWinsLast_iff_not_avoiderWinsSecondLast hV']
  exact fun hE' ↦ (enforcerWinsLast_iff_not_avoiderWinsSecondLast hV).mp
    (prop_monotonicity_enforcerWinsLast hsub hV hE') hwin

/-- Subhypergraph monotonicity for outcome `.enforcer`. -/
theorem outcome_eq_enforcer_of_isSubhypergraph {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) (hV : V(H).Finite) (hwin : outcome H' = .enforcer) :
    outcome H = .enforcer :=
  outcome_eq_enforcer_iff.mpr
    (prop_monotonicity_enforcerWinsLast hsub hV (outcome_eq_enforcer_iff.mp hwin))

/-- Subhypergraph antitonicity for outcome `.avoider`. -/
theorem outcome_eq_avoider_of_isSubhypergraph {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) (hwin : outcome H = .avoider) : outcome H' = .avoider :=
  outcome_eq_avoider_iff.mpr
    (avoiderWinsLast_of_isSubhypergraph hsub (outcome_eq_avoider_iff.mp hwin))

/-- Subhypergraph monotonicity for outcome `≠ .avoider` (`EnforcerWinsSecondLast`). -/
theorem outcome_ne_avoider_of_isSubhypergraph {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) (hV : V(H).Finite) (hwin : outcome H' ≠ .avoider) :
    outcome H ≠ .avoider := by
  have hV' := hV.subset (Hypergraph.isSubhypergraph_iff.mp hsub).1
  rw [Ne, outcome_eq_avoider_iff, avoiderWinsLast_iff_not_enforcerWinsSecondLast hV,
    Classical.not_not]
  refine prop_monotonicity_enforcerWinsSecondLast hsub hV ?_
  rwa [← Classical.not_not (a := EnforcerWinsSecondLast H'),
    ← avoiderWinsLast_iff_not_enforcerWinsSecondLast hV', ← outcome_eq_avoider_iff]

/-- Subhypergraph antitonicity for outcome `≠ .enforcer` (`AvoiderWinsSecondLast`). -/
theorem outcome_ne_enforcer_of_isSubhypergraph {H H' : Hypergraph V}
    (hsub : H'.IsSubhypergraph H) (hV : V(H).Finite) (hwin : outcome H ≠ .enforcer) :
    outcome H' ≠ .enforcer := by
  have hV' := hV.subset (Hypergraph.isSubhypergraph_iff.mp hsub).1
  rw [Ne, outcome_eq_enforcer_iff, enforcerWinsLast_iff_not_avoiderWinsSecondLast hV',
    Classical.not_not]
  refine avoiderWinsSecondLast_of_isSubhypergraph hsub ?_
  rwa [← Classical.not_not (a := AvoiderWinsSecondLast H),
    ← enforcerWinsLast_iff_not_avoiderWinsSecondLast hV, ← outcome_eq_enforcer_iff]

end Monotonicity

section SuperLemma

variable {V : Type*}

private lemma mem_del_iff' {H : Hypergraph V} {x y : V} :
    x ∈ V(deleteVertex H y) ↔ x ∈ V(H) ∧ x ≠ y := by simp
private lemma mem_con_iff' {H : Hypergraph V} {x y : V} :
    x ∈ V(contractVertex H y) ↔ x ∈ V(H) ∧ x ≠ y := by simp
private lemma ind_fst {H : Hypergraph V} {x y : V} (h : AreIndistinguishable H x y) : x ∈ V(H) :=
  ((areIndistinguishable_def H x y).mp h).1
private lemma ind_snd {H : Hypergraph V} {x y : V} (h : AreIndistinguishable H x y) : y ∈ V(H) :=
  ((areIndistinguishable_def H x y).mp h).2.1
private lemma ind_ne {H : Hypergraph V} {x y : V} (h : AreIndistinguishable H x y) : x ≠ y :=
  ((areIndistinguishable_def H x y).mp h).2.2.1
private lemma ind_fwd {H : Hypergraph V} {x y : V} (h : AreIndistinguishable H x y) :
    ∀ e ∈ E(H), x ∈ e → y ∉ e → insert y (e \ {x}) ∈ E(H) :=
  ((areIndistinguishable_def H x y).mp h).2.2.2.1
private lemma ind_bwd {H : Hypergraph V} {x y : V} (h : AreIndistinguishable H x y) :
    ∀ e ∈ E(H), y ∈ e → x ∉ e → insert x (e \ {y}) ∈ E(H) :=
  ((areIndistinguishable_def H x y).mp h).2.2.2.2
private lemma enf_false_step' {H : Hypergraph V} (hf : EnforcerWins false H) {x : V}
    (hx : x ∈ V(H)) : EnforcerWins true (contractVertex H x) :=
  ((enforcerWins_false_iff H).mp hf).elim (fun ⟨h0, _⟩ ↦ (Set.notMem_empty x (h0 ▸ hx)).elim)
    fun ⟨_, hnext⟩ ↦ hnext x hx

private lemma areIndistinguishable_deleteVertex {H : Hypergraph V} {x y z : V}
    (hind : AreIndistinguishable H x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    AreIndistinguishable (deleteVertex H z) x y := by
  rw [areIndistinguishable_def]
  refine ⟨mem_del_iff'.mpr ⟨ind_fst hind, hzx.symm⟩, mem_del_iff'.mpr ⟨ind_snd hind, hzy.symm⟩,
    ind_ne hind, fun e he hxe hye ↦ ?_, fun e he hye hxe ↦ ?_⟩
  · rw [mem_deleteVertex_edgeSet_iff] at he ⊢
    refine ⟨ind_fwd hind e he.1 hxe hye, fun hm ↦ ?_⟩
    rcases hm with rfl | hm
    · exact hzy rfl
    · exact he.2 hm.1
  · rw [mem_deleteVertex_edgeSet_iff] at he ⊢
    refine ⟨ind_bwd hind e he.1 hye hxe, fun hm ↦ ?_⟩
    rcases hm with rfl | hm
    · exact hzx rfl
    · exact he.2 hm.1

private lemma areIndistinguishable_contractVertex {H : Hypergraph V} {x y w : V}
    (hind : AreIndistinguishable H x y) (hwx : w ≠ x) (hwy : w ≠ y) :
    AreIndistinguishable (contractVertex H w) x y := by
  rw [areIndistinguishable_def]
  refine ⟨mem_con_iff'.mpr ⟨ind_fst hind, hwx.symm⟩, mem_con_iff'.mpr ⟨ind_snd hind, hwy.symm⟩,
    ind_ne hind, fun e he hxe hye ↦ ?_, fun e he hye hxe ↦ ?_⟩
  · rw [mem_contractVertex_edgeSet_iff] at he ⊢; rcases he with ⟨e₀, he₀, rfl⟩
    refine ⟨insert y (e₀ \ {x}), ind_fwd hind e₀ he₀ hxe.1 (fun h ↦ hye ⟨h, hwy.symm⟩), ?_⟩
    ext v; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
  · rw [mem_contractVertex_edgeSet_iff] at he ⊢; rcases he with ⟨e₀, he₀, rfl⟩
    refine ⟨insert x (e₀ \ {y}), ind_bwd hind e₀ he₀ hye.1 (fun h ↦ hxe ⟨h, hwx.symm⟩), ?_⟩
    ext v; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind

private lemma areIndistinguishable_hypergraphDual {H : Hypergraph V} {x y : V}
    (hind : AreIndistinguishable H x y) : AreIndistinguishable (hypergraphDual H) x y := by
  have aux : ∀ {a b : V}, AreIndistinguishable H a b →
      ∀ T ∈ E(hypergraphDual H), a ∈ T → b ∉ T → insert b (T \ {a}) ∈ E(hypergraphDual H) := by
    intro a b hab T hT haT hbT
    rw [mem_hypergraphDual_edgeSet_iff, Hypergraph.isVertexCover_iff] at hT ⊢
    refine ⟨Set.insert_subset (ind_snd hab) (Set.sdiff_subset.trans hT.1), fun e he ↦ ?_⟩
    by_cases hae : a ∈ e <;> by_cases hbe : b ∈ e
    · exact ⟨b, hbe, Set.mem_insert b _⟩
    · obtain ⟨v, hv, hvT⟩ := hT.2 _ (ind_fwd hab e he hae hbe)
      rw [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | ⟨hve, hva⟩
      · exact False.elim (hbT hvT)
      · exact ⟨v, hve, Set.mem_insert_of_mem b ⟨hvT, hva⟩⟩
    · obtain ⟨v, hv, hvT⟩ := hT.2 _ (ind_bwd hab e he hbe hae)
      rw [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | ⟨hve, _⟩
      · exact ⟨b, hbe, Set.mem_insert b _⟩
      · exact ⟨v, hve, Set.mem_insert_of_mem b
          ⟨hvT, fun h ↦ hae (Set.mem_singleton_iff.mp h ▸ hve)⟩⟩
    · obtain ⟨v, hve, hvT⟩ := hT.2 e he
      exact ⟨v, hve, Set.mem_insert_of_mem b
        ⟨hvT, fun h ↦ hae (Set.mem_singleton_iff.mp h ▸ hve)⟩⟩
  rw [areIndistinguishable_def]
  exact ⟨by simpa using ind_fst hind, by simpa using ind_snd hind, ind_ne hind,
    aux hind, aux hind.symm⟩

private theorem enforcerWins_of_indistinguishable_aux : ∀ n : ℕ, ∀ {H : Hypergraph V},
    V(H).Finite → H.order ≤ n → ∀ {x y : V}, AreIndistinguishable H x y →
    ∀ b : Bool, EnforcerWins b (deleteVertex (contractVertex H x) y) → EnforcerWins b H := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hV hord x y hind b hwin
    let H' := deleteVertex (contractVertex H x) y
    have hxy : x ≠ y := ind_ne hind
    have hH'_eq : deleteVertex (contractVertex H y) x = H' :=
      contractVertex_deleteVertex_eq_of_indistinguishable hind.symm
    cases b with
    | true =>
      rcases (enforcerWins_true_iff H').mp hwin with ⟨hV0, hemp⟩ | ⟨z, hz, hfz⟩
      · rw [mem_deleteVertex_edgeSet_iff, mem_contractVertex_edgeSet_iff] at hemp
        rcases hemp with ⟨⟨e₀, he₀, hes⟩, _⟩
        have he₀_sub : e₀ ⊆ {x} := fun v hv ↦ by
          by_contra hvx; exact Set.notMem_empty v (hes ▸ (⟨hv, hvx⟩ : v ∈ e₀ \ {x}))
        by_cases hxe₀ : x ∈ e₀
        · have hye' : {y} ∈ E(H) := by
            have := ind_fwd hind {x} (Set.Subset.antisymm he₀_sub
              (Set.singleton_subset_iff.mpr hxe₀) ▸ he₀) (Set.mem_singleton x)
              fun h ↦ hxy (Set.mem_singleton_iff.mp h).symm
            simpa using this
          refine .enfStep x (ind_fst hind)
            (.avoStep ⟨y, mem_del_iff'.mpr ⟨ind_snd hind, hxy.symm⟩⟩ fun w hw ↦ ?_)
          obtain ⟨hwV, hwx⟩ := mem_del_iff'.mp hw
          have hwy : w = y := by
            by_contra hne
            exact Set.notMem_empty w (hV0 ▸ mem_del_iff'.mpr ⟨mem_con_iff'.mpr ⟨hwV, hwx⟩, hne⟩)
          rcases hwy with rfl
          have hVw0 : V(contractVertex (deleteVertex H x) w) = ∅ := by
            ext v; simp only [contractVertex_vertexSet, deleteVertex_vertexSet, Set.mem_sdiff,
              Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨hvV, hvx⟩, hvw⟩
            exact Set.notMem_empty v (hV0 ▸ mem_del_iff'.mpr ⟨mem_con_iff'.mpr ⟨hvV, hvx⟩, hvw⟩)
          exact .base true hVw0 (mem_contractVertex_edgeSet_iff.mpr ⟨{w},
            mem_deleteVertex_edgeSet_iff.mpr ⟨hye', fun h ↦ hxy (Set.mem_singleton_iff.mp h)⟩,
            Set.sdiff_self⟩)
        · have he₀eq : e₀ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
            hxe₀ ((Set.mem_singleton_iff.mp (he₀_sub hv)) ▸ hv)
          exact enforcerWins_of_empty_mem hV (he₀eq ▸ he₀) true
      · obtain ⟨hz_con, hzy⟩ := mem_del_iff'.mp hz
        obtain ⟨hzV, hzx⟩ := mem_con_iff'.mp hz_con
        refine .enfStep z hzV
          (.avoStep ⟨x, mem_del_iff'.mpr ⟨ind_fst hind, hzx.symm⟩⟩ fun w hw ↦ ?_)
        obtain ⟨hwV, hwz⟩ := mem_del_iff'.mp hw
        by_cases hwx : w = x
        · rcases hwx with rfl
          refine .enfStep y (mem_con_iff'.mpr
            ⟨mem_del_iff'.mpr ⟨ind_snd hind, hzy.symm⟩, hxy.symm⟩) ?_
          rwa [← contractVertex_deleteVertex_comm H hzx.symm,
            deleteVertex_comm (contractVertex H w) z y]
        · by_cases hwy : w = y
          · rcases hwy with rfl
            refine .enfStep x (mem_con_iff'.mpr
              ⟨mem_del_iff'.mpr ⟨ind_fst hind, hzx.symm⟩, hxy⟩) ?_
            rw [← contractVertex_deleteVertex_comm H hzy.symm,
              deleteVertex_comm (contractVertex H w) z x]
            rwa [hH'_eq]
          · have hw' : w ∈ V(deleteVertex H' z) :=
              mem_del_iff'.mpr ⟨mem_del_iff'.mpr ⟨mem_con_iff'.mpr ⟨hwV, hwx⟩, hwy⟩, hwz⟩
            let G := contractVertex (deleteVertex H z) w
            have hGord : G.order < n := by
              have h1 := order_deleteVertex_of_mem hV hzV
              have h2 := order_contractVertex_of_mem (finite_vertexSet_deleteVertex hV z) hw
              dsimp only [G]; omega
            have hGeq :
                deleteVertex (contractVertex G x) y = contractVertex (deleteVertex H' z) w := by
              dsimp only [G, H']
              rw [contractVertex_comm,
                contractVertex_deleteVertex_comm (contractVertex (deleteVertex H z) x) hwy,
                ← contractVertex_deleteVertex_comm H hzx.symm,
                deleteVertex_comm (contractVertex H x) z y]
            exact ih _ hGord
              (finite_vertexSet_contractVertex (finite_vertexSet_deleteVertex hV z) w)
              (Nat.le_refl _) (areIndistinguishable_contractVertex
                (areIndistinguishable_deleteVertex hind hzx hzy) hwx hwy)
              true (hGeq ▸ enf_false_step' hfz hw')
    | false =>
      refine .avoStep ⟨x, ind_fst hind⟩ fun w hwV ↦ ?_
      by_cases hwx : w = x
      · rcases hwx with rfl; exact .enfStep y (mem_con_iff'.mpr ⟨ind_snd hind, hxy.symm⟩) hwin
      · by_cases hwy : w = y
        · rcases hwy with rfl
          exact .enfStep x (mem_con_iff'.mpr ⟨ind_fst hind, hxy⟩) (hH'_eq.symm ▸ hwin)
        · have hw' : w ∈ V(H') := mem_del_iff'.mpr ⟨mem_con_iff'.mpr ⟨hwV, hwx⟩, hwy⟩
          let G := contractVertex H w
          have hGord : G.order < n := by
            have := order_contractVertex_of_mem hV hwV; dsimp only [G]; omega
          have hGeq : deleteVertex (contractVertex G x) y = contractVertex H' w := by
            dsimp only [G, H']
            rw [contractVertex_comm, contractVertex_deleteVertex_comm (contractVertex H x) hwy]
          exact ih _ hGord (finite_vertexSet_contractVertex hV w) (Nat.le_refl _)
            (areIndistinguishable_contractVertex hind hwx hwy) true
            (hGeq ▸ enf_false_step' hwin hw')

private theorem enforcerWins_of_indistinguishable {H : Hypergraph V} (hV : V(H).Finite)
    {x y : V} (hind : AreIndistinguishable H x y) (b : Bool)
    (hwin : EnforcerWins b (deleteVertex (contractVertex H x) y)) : EnforcerWins b H :=
  enforcerWins_of_indistinguishable_aux H.order hV (Nat.le_refl _) hind b hwin

private theorem avoiderWins_of_indistinguishable {H : Hypergraph V} (hV : V(H).Finite)
    {x y : V} (hind : AreIndistinguishable H x y) (b : Bool)
    (hwin : AvoiderWins b (deleteVertex (contractVertex H x) y)) : AvoiderWins b H := by
  rw [obs_dual_avoiderWins_iff] at hwin ⊢
  have hdual : deleteVertex (contractVertex (hypergraphDual H) x) y =
      hypergraphDual (deleteVertex (contractVertex H x) y) := by
    rw [contractVertex_hypergraphDual, deleteVertex_hypergraphDual,
      ← contractVertex_deleteVertex_comm H (ind_ne hind).symm,
      contractVertex_deleteVertex_eq_of_indistinguishable hind.symm]
  rw [← hdual] at hwin
  exact enforcerWins_of_indistinguishable (by simpa [hypergraphDual_vertexSet] using hV)
    (areIndistinguishable_hypergraphDual hind) b hwin

/-- Super Lemma (Enforcer turn-indexed equivalence): if `x` and `y` are indistinguishable in a
finite hypergraph `H`, then Enforcer wins on `H` iff Enforcer wins on $H^{+x-y}$. -/
theorem enforcerWins_iff_of_indistinguishable {H : Hypergraph V} (hV : V(H).Finite)
    {x y : V} (hind : AreIndistinguishable H x y) (b : Bool) :
    EnforcerWins b H ↔ EnforcerWins b (deleteVertex (contractVertex H x) y) := by
  have hV' := finite_vertexSet_deleteVertex (finite_vertexSet_contractVertex hV x) y
  refine ⟨fun hH ↦ ?_, enforcerWins_of_indistinguishable hV hind b⟩
  by_contra hne
  exact (enforcerWins_iff_not_avoiderWins hV b).mp hH (avoiderWins_of_indistinguishable hV hind (!b)
    ((avoiderWins_iff_not_enforcerWins hV' (!b)).mpr (by simpa using hne)))

/-- Super Lemma (Avoider turn-indexed equivalence): if `x` and `y` are indistinguishable in a
finite hypergraph `H`, then Avoider wins on `H` iff Avoider wins on $H^{+x-y}$. -/
theorem avoiderWins_iff_of_indistinguishable {H : Hypergraph V} (hV : V(H).Finite)
    {x y : V} (hind : AreIndistinguishable H x y) (b : Bool) :
    AvoiderWins b H ↔ AvoiderWins b (deleteVertex (contractVertex H x) y) := by
  have hV' := finite_vertexSet_deleteVertex (finite_vertexSet_contractVertex hV x) y
  rw [avoiderWins_iff_not_enforcerWins hV b, avoiderWins_iff_not_enforcerWins hV' b,
    enforcerWins_iff_of_indistinguishable hV hind (!b)]

/-- Proposition `\ref{prop:reduced}` (Super Lemma): if `x` and `y` are indistinguishable in a
finite hypergraph `H`, then $o(H) = o(H^{+x-y})$. -/
theorem prop_reduced {H : Hypergraph V} (hV : V(H).Finite) {x y : V}
    (hind : AreIndistinguishable H x y) :
    outcome H = outcome (deleteVertex (contractVertex H x) y) := by
  let H' := deleteVertex (contractVertex H x) y
  have hycon : y ∈ V(contractVertex H x) := mem_con_iff'.mpr ⟨ind_snd hind, (ind_ne hind).symm⟩
  have hev : IsEven H ↔ IsEven H' := by
    rw [isEven_deleteVertex_iff (finite_vertexSet_contractVertex hV x) hycon,
      isOdd_contractVertex_iff hV (ind_fst hind)]
  have hodd : IsOdd H ↔ IsOdd H' := by
    rw [isOdd_deleteVertex_iff (finite_vertexSet_contractVertex hV x) hycon,
      isEven_contractVertex_iff hV (ind_fst hind)]
  have hAL : AvoiderWinsLast H ↔ AvoiderWinsLast H' := by
    rw [avoiderWinsLast_def, avoiderWinsLast_def, hev, hodd]
    dsimp only [H']; simp only [avoiderWins_iff_of_indistinguishable hV hind]
  have hEL : EnforcerWinsLast H ↔ EnforcerWinsLast H' := by
    rw [enforcerWinsLast_def, enforcerWinsLast_def, hev, hodd]
    dsimp only [H']; simp only [enforcerWins_iff_of_indistinguishable hV hind]
  rcases h1 : outcome H with _ | _ | _
  · exact (outcome_eq_avoider_iff.mpr (hAL.mp (outcome_eq_avoider_iff.mp h1))).symm
  · rcases h2 : outcome H' with _ | _ | _
    · have hA : outcome H = .avoider :=
        outcome_eq_avoider_iff.mpr (hAL.mpr (outcome_eq_avoider_iff.mp h2))
      simp [h1] at hA
    · rfl
    · have hE : outcome H = .enforcer :=
        outcome_eq_enforcer_iff.mpr (hEL.mpr (outcome_eq_enforcer_iff.mp h2))
      simp [h1] at hE
  · exact (outcome_eq_enforcer_iff.mpr (hEL.mp (outcome_eq_enforcer_iff.mp h1))).symm

end SuperLemma

section EndgameHelpers

variable {V : Type*}

private lemma isEven_fin {n : ℕ} (hn : Even n) (H : Hypergraph (Fin n)) (hV : V(H) = Set.univ) :
    IsEven H := (isEven_def _).mpr ⟨Set.toFinite _, by simp [Hypergraph.order_def, hV, hn]⟩

private lemma isOdd_fin {n : ℕ} (hn : Odd n) (H : Hypergraph (Fin n)) (hV : V(H) = Set.univ) :
    IsOdd H := (isOdd_def _).mpr ⟨Set.toFinite _, by simp [Hypergraph.order_def, hV, hn]⟩

private lemma avoiderWins_false_of_unique_hit {K : Hypergraph V} (a : V)
    (hV : V(K) = {a}) (hhit : ∀ e ∈ E(K), a ∈ e) : AvoiderWins false K :=
  .enfStep ⟨a, hV ▸ Set.mem_singleton a⟩ fun y hy ↦ by
    rw [hV, Set.mem_singleton_iff] at hy
    subst hy
    exact .base true (by simp [hV]) fun hemp ↦
      (mem_deleteVertex_edgeSet_iff.mp hemp).2 (hhit _ (mem_deleteVertex_edgeSet_iff.mp hemp).1)

private lemma enforcerWins_false_of_singleton_edge {K : Hypergraph V} (a : V)
    (hV : V(K) = {a}) (he : {a} ∈ E(K)) : EnforcerWins false K :=
  .avoStep ⟨a, hV ▸ Set.mem_singleton a⟩ fun x hx ↦ by
    rw [hV, Set.mem_singleton_iff] at hx
    subst hx
    exact .base true (by simp [hV]) (mem_contractVertex_edgeSet_iff.mpr ⟨{x}, he, Set.sdiff_self⟩)

private lemma vs_con_del_three {K : Hypergraph V} {a b c : V} (hbc : b ≠ c) (hac : a ≠ c)
    (hV : V(K) = {a, b, c}) : V(contractVertex (deleteVertex K a) b) = {c} := by
  ext v; simp only [contractVertex_vertexSet, deleteVertex_vertexSet, hV, Set.mem_sdiff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; grind

private lemma vs_del_con_three {K : Hypergraph V} {a b c : V} (hbc : b ≠ c) (hac : a ≠ c)
    (hV : V(K) = {a, b, c}) : V(deleteVertex (contractVertex K a) b) = {c} := by
  ext v; simp only [deleteVertex_vertexSet, contractVertex_vertexSet, hV, Set.mem_sdiff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; grind

private lemma avoiderWins_false_of_three_avoid {K : Hypergraph V} (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hV : V(K) = {a, b, c})
    (hcond : ∀ e ∈ E(K), c ∈ e ∨ ∃ u ∈ e, ∃ v ∈ e, u ≠ v) : AvoiderWins false K := by
  refine .enfStep ⟨a, hV ▸ Set.mem_insert a _⟩ fun y hy ↦ ?_
  have hitTwo : ∀ {y₀ x₁ x₂ : V}, y₀ ≠ x₁ → x₁ ≠ x₂ → y₀ ≠ x₂ → V(K) = {y₀, x₁, x₂} →
      (∀ e ∈ E(K), y₀ ∉ e → x₂ ∈ e) → AvoiderWins true (deleteVertex K y₀) :=
    fun {y₀ x₁ x₂} h1 h2 h3 hVy₀ hx₂ ↦
      .avoStep x₁ (by simp [hVy₀, h1.symm]) (avoiderWins_false_of_unique_hit x₂
        (vs_con_del_three h2 h3 hVy₀) fun f hf ↦ by
          rcases mem_contractVertex_edgeSet_iff.mp hf with ⟨e, he, rfl⟩
          have ⟨heK, hye⟩ := mem_deleteVertex_edgeSet_iff.mp he
          exact ⟨hx₂ e heK hye, h2.symm⟩)
  have htwo : ∀ {y₀ x₁ x₂ : V} (e : Set V), e ∈ E(K) → y₀ ∉ e → V(K) = {y₀, x₁, x₂} →
      (∃ u ∈ e, ∃ v ∈ e, u ≠ v) → x₂ ∈ e :=
    fun e he hye hVy₀ ⟨u, hue, v, hve, huv⟩ ↦ by
      have hu := hVy₀ ▸ K.mem_vertexSet_of_mem_edgeSet he hue
      have hv := hVy₀ ▸ K.mem_vertexSet_of_mem_edgeSet he hve
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv; grind
  rcases (by simpa [hV] using hy : y = a ∨ y = b ∨ y = c) with hya | hyb | hyc
  · rw [hya]; exact hitTwo hab hbc hac hV fun e he hye ↦ (hcond e he).elim id (htwo e he hye hV)
  · have hV' : V(K) = {b, a, c} := by rw [hV]; ext v; simp [Set.mem_insert_iff]; tauto
    rw [hyb]; exact hitTwo hab.symm hac hbc hV'
      fun e he hye ↦ (hcond e he).elim id (htwo e he hye hV')
  · have hV' : V(K) = {c, a, b} := by rw [hV]; ext v; simp [Set.mem_insert_iff]; tauto
    rw [hyc]; exact hitTwo hac.symm hab hbc.symm hV'
      fun e he hye ↦ (hcond e he).elim (fun hc ↦ (hye hc).elim) (htwo e he hye hV')

private lemma enforcerWins_false_of_three_singleton {K : Hypergraph V} (hVfin : V(K).Finite)
    (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hV : V(K) = {a, b, c})
    (hc : {c} ∈ E(K)) : EnforcerWins false K := by
  refine .avoStep ⟨a, hV ▸ Set.mem_insert a _⟩ fun x hx ↦ ?_
  rcases (by simpa [hV] using hx : x = a ∨ x = b ∨ x = c) with hxa | hxb | hxc
  · rw [hxa]
    exact .enfStep b (by simp [hV, hab.symm]) (enforcerWins_false_of_singleton_edge c
      (vs_del_con_three hbc hac hV) (mem_deleteVertex_edgeSet_iff.mpr
        ⟨mem_contractVertex_edgeSet_iff.mpr ⟨{c}, hc, by ext v; simp [hac]⟩, by simp [hbc]⟩))
  · rw [hxb]
    have hV' : V(K) = {b, a, c} := by rw [hV]; ext v; simp [Set.mem_insert_iff]; tauto
    exact .enfStep a (by simp [hV, hab]) (enforcerWins_false_of_singleton_edge c
      (vs_del_con_three hac hbc hV') (mem_deleteVertex_edgeSet_iff.mpr
        ⟨mem_contractVertex_edgeSet_iff.mpr ⟨{c}, hc, by ext v; simp [hbc]⟩, by simp [hac]⟩))
  · rw [hxc]
    exact enforcerWins_of_empty_mem (finite_vertexSet_contractVertex hVfin c)
      (mem_contractVertex_edgeSet_iff.mpr ⟨{c}, hc, Set.sdiff_self⟩) true

private lemma enforcerWins_false_of_three_path {K : Hypergraph V} (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hV : V(K) = {a, b, c})
    (he₁ : {a, b} ∈ E(K)) (he₂ : {b, c} ∈ E(K)) : EnforcerWins false K := by
  have step : ∀ {x₀ y₀ z₀ : V}, x₀ ≠ z₀ → z₀ ≠ y₀ → x₀ ≠ y₀ → V(K) = {x₀, z₀, y₀} →
      {x₀, y₀} ∈ E(K) → EnforcerWins true (contractVertex K x₀) := fun {x₀ y₀ z₀} h1 h2 h3 hVK he ↦
    .enfStep z₀ (by simp [hVK, h1.symm]) (enforcerWins_false_of_singleton_edge y₀
      (vs_del_con_three h2 h3 hVK) (mem_deleteVertex_edgeSet_iff.mpr
        ⟨mem_contractVertex_edgeSet_iff.mpr ⟨{x₀, y₀}, he, by ext v; simp; grind⟩, by simp [h2]⟩))
  refine .avoStep ⟨a, hV ▸ Set.mem_insert a _⟩ fun x hx ↦ ?_
  rcases (by simpa [hV] using hx : x = a ∨ x = b ∨ x = c) with hxa | hxb | hxc
  · rw [hxa]; exact step hac hbc.symm hab
      (by rw [hV]; ext v; simp [Set.mem_insert_iff]; tauto) he₁
  · rw [hxb]; exact step hbc hac.symm hab.symm
      (by rw [hV]; ext v; simp [Set.mem_insert_iff]; tauto) (Set.pair_comm a b ▸ he₁)
  · rw [hxc]; exact step hac.symm hab hbc.symm
      (by rw [hV]; ext v; simp [Set.mem_insert_iff]; tauto) (Set.pair_comm b c ▸ he₂)

end EndgameHelpers

section SecondPlayerWinsExamples

/-- First hypergraph in Figure `\ref{fig:second_player_wins}`: two vertices `{0, 1}` with single
edge `{0, 1}`, where Avoider wins as both first and second player. -/
def figSecondPlayerAvoiderHypergraph : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {({0, 1} : Set (Fin 2))}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `figSecondPlayerAvoiderHypergraph`. -/
lemma figSecondPlayerAvoiderHypergraph_def :
    figSecondPlayerAvoiderHypergraph =
      { vertexSet := Set.univ
        edgeSet := {({0, 1} : Set (Fin 2))}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem figSecondPlayerAvoiderHypergraph_vertexSet :
    V(figSecondPlayerAvoiderHypergraph) = Set.univ := by rfl

@[simp] theorem figSecondPlayerAvoiderHypergraph_edgeSet :
    E(figSecondPlayerAvoiderHypergraph) = {({0, 1} : Set (Fin 2))} := by rfl

/-- Outcome of `figSecondPlayerAvoiderHypergraph` is `.avoider`. -/
theorem outcome_figSecondPlayerAvoiderHypergraph :
    outcome figSecondPlayerAvoiderHypergraph = .avoider := by
  refine prop_pairing (Set.toFinite _) (P := {({0, 1} : Set (Fin 2))})
    ((isPairing_def _ _).mpr ⟨?_, Set.pairwiseDisjoint_singleton _ _, ?_⟩)
  · rintro _ rfl; exact ⟨Set.subset_univ _, Set.ncard_pair (by decide)⟩
  · rintro _ rfl; exact ⟨{0, 1}, rfl, Subset.rfl⟩

/-- Avoider wins as first player on `figSecondPlayerAvoiderHypergraph`. -/
theorem avoiderWinsFirst_figSecondPlayerAvoiderHypergraph :
    AvoiderWinsFirst figSecondPlayerAvoiderHypergraph :=
  ((outcome_eq_avoider_iff_first_and_second (Set.toFinite _)).mp
    outcome_figSecondPlayerAvoiderHypergraph).1

/-- Avoider wins as second player on `figSecondPlayerAvoiderHypergraph`. -/
theorem avoiderWinsSecond_figSecondPlayerAvoiderHypergraph :
    AvoiderWinsSecond figSecondPlayerAvoiderHypergraph :=
  ((outcome_eq_avoider_iff_first_and_second (Set.toFinite _)).mp
    outcome_figSecondPlayerAvoiderHypergraph).2

/-- Second hypergraph in Figure `\ref{fig:second_player_wins}`: one vertex `{0}` with singleton
edge `{0}`, where the second player wins. -/
def figSecondPlayerSecondHypergraph : Hypergraph (Fin 1) where
  vertexSet := Set.univ
  edgeSet := {({0} : Set (Fin 1))}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `figSecondPlayerSecondHypergraph`. -/
lemma figSecondPlayerSecondHypergraph_def :
    figSecondPlayerSecondHypergraph =
      { vertexSet := Set.univ
        edgeSet := {({0} : Set (Fin 1))}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem figSecondPlayerSecondHypergraph_vertexSet :
    V(figSecondPlayerSecondHypergraph) = Set.univ := by rfl

@[simp] theorem figSecondPlayerSecondHypergraph_edgeSet :
    E(figSecondPlayerSecondHypergraph) = {({0} : Set (Fin 1))} := by rfl

/-- Outcome of `figSecondPlayerSecondHypergraph` is `.secondLast`. -/
theorem outcome_figSecondPlayerSecondHypergraph :
    outcome figSecondPlayerSecondHypergraph = .secondLast := by
  have hV : V(figSecondPlayerSecondHypergraph).Finite := Set.toFinite _
  have h0 : ({0} : Set (Fin 1)) ∈ E(figSecondPlayerSecondHypergraph) := rfl
  have hAs : AvoiderWinsSecondLast figSecondPlayerSecondHypergraph := by
    rw [prop_one_edge_avoiderWinsSecondLast_iff h0, ← outcome_eq_avoider_iff]
    have hE0 : E(deleteVertex figSecondPlayerSecondHypergraph 0) = ∅ := by
      ext e; simp only [mem_deleteVertex_edgeSet_iff, figSecondPlayerSecondHypergraph_edgeSet,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; simp
    exact (outcome_eq_avoider_iff_first_and_second (finite_vertexSet_deleteVertex hV 0)).mpr
      ⟨avoiderWins_of_edgeSet_empty (finite_vertexSet_deleteVertex hV 0) hE0 true,
        avoiderWins_of_edgeSet_empty (finite_vertexSet_deleteVertex hV 0) hE0 false⟩
  exact (outcome_eq_secondLast_iff hV).mpr ⟨hAs, prop_one_edge_enforcerWinsSecondLast hV h0⟩

/-- Avoider wins as second player on `figSecondPlayerSecondHypergraph`. -/
theorem avoiderWinsSecond_figSecondPlayerSecondHypergraph :
    AvoiderWinsSecond figSecondPlayerSecondHypergraph := by
  have ho := isOdd_fin ⟨0, rfl⟩ figSecondPlayerSecondHypergraph rfl
  rcases (avoiderWinsSecondLast_def _).mp ((outcome_eq_secondLast_iff ho.finite).mp
    outcome_figSecondPlayerSecondHypergraph).1 with ⟨he, _⟩ | ⟨_, hf⟩
  · exact (not_isEven_and_isOdd ⟨he, ho⟩).elim
  · exact hf

/-- Enforcer wins as second player on `figSecondPlayerSecondHypergraph`. -/
theorem enforcerWinsSecond_figSecondPlayerSecondHypergraph :
    EnforcerWinsSecond figSecondPlayerSecondHypergraph := by
  have ho := isOdd_fin ⟨0, rfl⟩ figSecondPlayerSecondHypergraph rfl
  rcases (enforcerWinsSecondLast_def _).mp ((outcome_eq_secondLast_iff ho.finite).mp
    outcome_figSecondPlayerSecondHypergraph).2 with ⟨he, _⟩ | ⟨_, hf⟩
  · exact (not_isEven_and_isOdd ⟨he, ho⟩).elim
  · exact hf

/-- Third hypergraph in Figure `\ref{fig:second_player_wins}`: four-vertex star on `Fin 4` with
center `0` and edges `{0, 1}, {0, 2}, {0, 3}`, where the first player wins. -/
def figSecondPlayerFirstHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {({0, 1} : Set (Fin 4)), {0, 2}, {0, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `figSecondPlayerFirstHypergraph`. -/
lemma figSecondPlayerFirstHypergraph_def :
    figSecondPlayerFirstHypergraph =
      { vertexSet := Set.univ
        edgeSet := {({0, 1} : Set (Fin 4)), {0, 2}, {0, 3}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem figSecondPlayerFirstHypergraph_vertexSet :
    V(figSecondPlayerFirstHypergraph) = Set.univ := by rfl

@[simp] theorem figSecondPlayerFirstHypergraph_edgeSet :
    E(figSecondPlayerFirstHypergraph) = {({0, 1} : Set (Fin 4)), {0, 2}, {0, 3}} := by rfl

/-- Avoider wins as first player on `figSecondPlayerFirstHypergraph`. -/
theorem avoiderWinsFirst_figSecondPlayerFirstHypergraph :
    AvoiderWinsFirst figSecondPlayerFirstHypergraph := by
  refine .avoStep 1 (Set.mem_univ _) (avoiderWins_false_of_three_avoid 2 3 0
    (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp) fun e he ↦ ?_)
  rw [mem_contractVertex_edgeSet_iff, figSecondPlayerFirstHypergraph_edgeSet] at he
  rcases he with ⟨_, rfl | rfl | rfl, rfl⟩ <;> exact Or.inl (by simp)

/-- Enforcer wins as first player on `figSecondPlayerFirstHypergraph`. -/
theorem enforcerWinsFirst_figSecondPlayerFirstHypergraph :
    EnforcerWinsFirst figSecondPlayerFirstHypergraph := by
  refine .enfStep 1 (Set.mem_univ _) (enforcerWins_false_of_three_path 2 0 3
    (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp) ?_ ?_)
  · exact mem_deleteVertex_edgeSet_iff.mpr ⟨by simp [Set.pair_comm], by decide⟩
  · exact mem_deleteVertex_edgeSet_iff.mpr ⟨by simp, by decide⟩

/-- Outcome of `figSecondPlayerFirstHypergraph` is `.secondLast` (first player wins on even
order 4). -/
theorem outcome_figSecondPlayerFirstHypergraph :
    outcome figSecondPlayerFirstHypergraph = .secondLast := by
  have he := isEven_fin ⟨2, rfl⟩ figSecondPlayerFirstHypergraph rfl
  exact (outcome_eq_secondLast_iff he.finite).mpr
    ⟨(avoiderWinsSecondLast_def _).mpr
        (Or.inl ⟨he, avoiderWinsFirst_figSecondPlayerFirstHypergraph⟩),
      (enforcerWinsSecondLast_def _).mpr
        (Or.inl ⟨he, enforcerWinsFirst_figSecondPlayerFirstHypergraph⟩)⟩

/-- Fourth hypergraph in Figure `\ref{fig:second_player_wins}`: the 4-cycle on `Fin 4` with
edges `{0, 1}, {1, 2}, {2, 3}, {3, 0}`, where Enforcer wins in both parity roles. -/
def figSecondPlayerEnforcerHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {({0, 1} : Set (Fin 4)), {1, 2}, {2, 3}, {3, 0}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `figSecondPlayerEnforcerHypergraph`. -/
lemma figSecondPlayerEnforcerHypergraph_def :
    figSecondPlayerEnforcerHypergraph =
      { vertexSet := Set.univ
        edgeSet := {({0, 1} : Set (Fin 4)), {1, 2}, {2, 3}, {3, 0}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem figSecondPlayerEnforcerHypergraph_vertexSet :
    V(figSecondPlayerEnforcerHypergraph) = Set.univ := by rfl

@[simp] theorem figSecondPlayerEnforcerHypergraph_edgeSet :
    E(figSecondPlayerEnforcerHypergraph) =
      {({0, 1} : Set (Fin 4)), {1, 2}, {2, 3}, {3, 0}} := by rfl

/-- Outcome of `figSecondPlayerEnforcerHypergraph` is `.enforcer`. -/
theorem outcome_figSecondPlayerEnforcerHypergraph :
    outcome figSecondPlayerEnforcerHypergraph = .enforcer := by
  have he := isEven_fin ⟨2, rfl⟩ figSecondPlayerEnforcerHypergraph rfl
  refine outcome_eq_enforcer_iff.mpr
    ((enforcerWinsLast_def _).mpr (Or.inl ⟨he, .avoStep ⟨0, Set.mem_univ _⟩ fun x _ ↦ ?_⟩))
  have hdiff : ∀ a b : Fin 4, ({a, b} : Set (Fin 4)) ∈ E(figSecondPlayerEnforcerHypergraph) →
      a ≠ b → ({b} : Set (Fin 4)) ∈ E(contractVertex figSecondPlayerEnforcerHypergraph a) :=
    fun a b hab hne ↦ mem_contractVertex_edgeSet_iff.mpr ⟨{a, b}, hab, by ext v; simp; grind⟩
  have h1 : ({x + 1} : Set (Fin 4)) ∈ E(contractVertex figSecondPlayerEnforcerHypergraph x) :=
    hdiff x (x + 1) (by
      fin_cases x <;> first
        | exact Set.mem_insert _ _
        | exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        | exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        | exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by ext v; fin_cases v <;> simp)))))
      (by fin_cases x <;> decide)
  have h3 : ({x + 3} : Set (Fin 4)) ∈ E(contractVertex figSecondPlayerEnforcerHypergraph x) :=
    hdiff x (x + 3) (by
      fin_cases x <;>
        simp only [figSecondPlayerEnforcerHypergraph_edgeSet, Set.mem_insert_iff,
          Set.mem_singleton_iff]
      · refine Or.inr (Or.inr (Or.inr (Set.ext fun v ↦ ?_)))
        fin_cases v <;> simp
      · refine Or.inl (Set.ext fun v ↦ ?_)
        fin_cases v <;> simp
      · refine Or.inr (Or.inl (Set.ext fun v ↦ ?_))
        fin_cases v <;> simp
      · refine Or.inr (Or.inr (Or.inl (Set.ext fun v ↦ ?_)))
        fin_cases v <;> simp)
      (by fin_cases x <;> decide)
  refine .enfStep (x + 2) (by simp)
    (.avoStep ⟨x + 1, by simp⟩ fun w hw ↦ ?_)
  have hmem : w = x + 1 ∨ w = x + 3 := by
    simp only [deleteVertex_vertexSet, contractVertex_vertexSet,
      figSecondPlayerEnforcerHypergraph_vertexSet, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and] at hw
    fin_cases x <;> fin_cases w <;> simp_all
  refine enforcerWins_of_empty_mem (Set.toFinite _) ?_ true
  rcases hmem with rfl | rfl
  · exact mem_contractVertex_edgeSet_iff.mpr ⟨{x + 1},
      mem_deleteVertex_edgeSet_iff.mpr ⟨h1, by fin_cases x <;> decide⟩, Set.sdiff_self⟩
  · exact mem_contractVertex_edgeSet_iff.mpr ⟨{x + 3},
      mem_deleteVertex_edgeSet_iff.mpr ⟨h3, by fin_cases x <;> decide⟩, Set.sdiff_self⟩

/-- Enforcer wins as first player on `figSecondPlayerEnforcerHypergraph`. -/
theorem enforcerWinsFirst_figSecondPlayerEnforcerHypergraph :
    EnforcerWinsFirst figSecondPlayerEnforcerHypergraph :=
  ((outcome_eq_enforcer_iff_first_and_second (Set.toFinite _)).mp
    outcome_figSecondPlayerEnforcerHypergraph).1

/-- Enforcer wins as second player on `figSecondPlayerEnforcerHypergraph`. -/
theorem enforcerWinsSecond_figSecondPlayerEnforcerHypergraph :
    EnforcerWinsSecond figSecondPlayerEnforcerHypergraph :=
  ((outcome_eq_enforcer_iff_first_and_second (Set.toFinite _)).mp
    outcome_figSecondPlayerEnforcerHypergraph).2

end SecondPlayerWinsExamples

section Counterexamples

private lemma pair_mem_pathGraph_four {u v : Fin 4}
    (h : u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) :
    ({u, v} : Set (Fin 4)) ∈ E((SimpleGraph.pathGraph 4).toHypergraph) :=
  SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (SimpleGraph.pathGraph_adj.mpr h)

/-- Outcome of the 4-vertex path $P_4$: $o(P_4) = \mathcal{SL}$. -/
theorem outcome_pathGraph_four :
    outcome (SimpleGraph.pathGraph 4).toHypergraph = .secondLast := by
  let P4 := (SimpleGraph.pathGraph 4).toHypergraph
  have he := isEven_fin ⟨2, rfl⟩ P4 rfl
  have hAs : AvoiderWinsSecondLast P4 := by
    refine (avoiderWinsSecondLast_def _).mpr (Or.inl ⟨he, .avoStep 0 (Set.mem_univ _)
      (avoiderWins_false_of_three_avoid 2 3 1 (by decide) (by decide) (by decide)
        (by ext v; fin_cases v <;> simp [P4]) fun e he' ↦ ?_)⟩)
    rw [mem_contractVertex_edgeSet_iff] at he'
    rcases he' with ⟨e₀, he₀, rfl⟩
    rcases (SimpleGraph.toHypergraph_edgeSet _ ▸ he₀) with ⟨u, v, huv, rfl⟩
    rw [SimpleGraph.pathGraph_adj] at huv
    by_cases hu1 : u = 1
    · exact Or.inl ⟨by simp [hu1], by decide⟩
    · by_cases hv1 : v = 1
      · exact Or.inl ⟨by simp [hv1], by decide⟩
      · exact Or.inr ⟨u, ⟨by simp, by rintro rfl; exact hv1 (Fin.ext (by omega))⟩,
          v, ⟨by simp, by rintro rfl; exact hu1 (Fin.ext (by omega))⟩, by omega⟩
  have hEs : EnforcerWinsSecondLast P4 := by
    refine (enforcerWinsSecondLast_def _).mpr (Or.inl ⟨he, .enfStep 0 (Set.mem_univ _)
      (enforcerWins_false_of_three_path 1 2 3 (by decide) (by decide) (by decide)
        (by ext v; fin_cases v <;> simp [P4]) ?_ ?_)⟩)
    · exact mem_deleteVertex_edgeSet_iff.mpr ⟨pair_mem_pathGraph_four (Or.inl rfl), by decide⟩
    · exact mem_deleteVertex_edgeSet_iff.mpr ⟨pair_mem_pathGraph_four (Or.inl rfl), by decide⟩
  exact (outcome_eq_secondLast_iff he.finite).mpr ⟨hAs, hEs⟩

private lemma fin5_cycle_right_inv :
    ∀ y v : Fin 5, v ≠ y → y + ⟨(v - y).val - 1 + 1, by omega⟩ = v := by decide

private def pathFourIsoInduceCycleFive (y : Fin 5) :
    SimpleGraph.pathGraph 4 ≃g (SimpleGraph.cycleGraph 5).induce {v : Fin 5 | v ≠ y} where
  toFun i := ⟨y + ⟨i.1 + 1, by omega⟩, by
    intro h; have h0 := sub_eq_zero.mpr h; rw [add_sub_cancel_left] at h0
    have hval := congrArg Fin.val h0; simp only [Fin.val_zero] at hval; omega⟩
  invFun v := ⟨(v.1 - y).val - 1, by
    have hne : v.1 - y ≠ 0 := sub_ne_zero.mpr v.2
    have hpos : 0 < (v.1 - y).val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
    have hlt : (v.1 - y).val < 5 := (v.1 - y).isLt; omega⟩
  left_inv i := by ext; simp
  right_inv v := Subtype.ext (fin5_cycle_right_inv y v.1 v.2)
  map_rel_iff' {a b} := by
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.cycleGraph_adj,
      SimpleGraph.pathGraph_adj]
    simpa [SimpleGraph.cycleGraph_adj, Fin.val_sub] using
      (by revert y a b; decide : ∀ y : Fin 5, ∀ a b : Fin 4,
        ((y + ⟨a.val + 1, by omega⟩ - (y + ⟨b.val + 1, by omega⟩) = (1 : Fin 5) ∨
          y + ⟨b.val + 1, by omega⟩ - (y + ⟨a.val + 1, by omega⟩) = (1 : Fin 5)) ↔
          (a.val + 1 = b.val ∨ b.val + 1 = a.val))) y a b

private lemma outcome_deleteVertex_cycleGraph_five (y : Fin 5) :
    outcome (deleteVertex (SimpleGraph.cycleGraph 5).toHypergraph y) = .secondLast :=
  (iso_outcome_eq (deleteVertexToHypergraphIso (SimpleGraph.cycleGraph 5) y)).trans
    ((iso_outcome_eq (isoToHypergraphIso (pathFourIsoInduceCycleFive y))).symm.trans
      outcome_pathGraph_four)

/-- Outcome of the 5-cycle $C_5$: $o(C_5) = \mathcal{SL}$. -/
theorem outcome_cycleGraph_five :
    outcome (SimpleGraph.cycleGraph 5).toHypergraph = .secondLast := by
  let C5 := (SimpleGraph.cycleGraph 5).toHypergraph
  have ho := isOdd_fin ⟨2, rfl⟩ C5 rfl
  have hAs : AvoiderWinsSecondLast C5 := by
    refine (avoiderWinsSecondLast_def _).mpr
      (Or.inr ⟨ho, .enfStep ⟨0, Set.mem_univ _⟩ fun y _ ↦ ?_⟩)
    have he_del := (isEven_deleteVertex_iff ho.finite (Set.mem_univ y)).mpr ho
    rcases (avoiderWinsSecondLast_def _).mp ((outcome_eq_secondLast_iff he_del.finite).mp
      (outcome_deleteVertex_cycleGraph_five y)).1 with ⟨_, ht⟩ | ⟨ho', _⟩
    · exact ht
    · exact (not_isEven_and_isOdd ⟨he_del, ho'⟩).elim
  have hEs : EnforcerWinsSecondLast C5 := by
    refine (enforcerWinsSecondLast_def _).mpr
      (Or.inr ⟨ho, .avoStep ⟨0, Set.mem_univ _⟩ fun x _ ↦ ?_⟩)
    have h1 : ({x + 1} : Set (Fin 5)) ∈ E(contractVertex C5 x) :=
      mem_contractVertex_edgeSet_iff.mpr ⟨{x, x + 1},
        SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr
          (by rw [SimpleGraph.cycleGraph_adj]; right; simp),
        by ext v; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
           exact ⟨fun ⟨h, hnx⟩ ↦ h.elim (fun h1 ↦ (hnx h1).elim) id,
             fun h ↦ ⟨Or.inr h, h ▸ (by fin_cases x <;> decide)⟩⟩⟩
    refine .enfStep (x + 2) (by simp [C5])
      (enforcerWins_false_of_three_singleton (Set.toFinite _) (x + 3) (x + 4) (x + 1)
        (by fin_cases x <;> decide) (by fin_cases x <;> decide) (by fin_cases x <;> decide) ?_ ?_)
    · ext v; simp only [deleteVertex_vertexSet, contractVertex_vertexSet,
        SimpleGraph.toHypergraph_vertexSet, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and, Set.mem_insert_iff, C5]
      fin_cases x <;> fin_cases v <;> simp
    · exact mem_deleteVertex_edgeSet_iff.mpr ⟨h1, by fin_cases x <;> decide⟩
  exact (outcome_eq_secondLast_iff ho.finite).mpr ⟨hAs, hEs⟩

/-- First counterexample to the converse of Proposition `\ref{prop:lastmove}` (Figure
`\ref{fig:counterexamples}`, left): on $C_5$, Avoider wins as second-to-last player, yet Avoider
does not win as last player on $C_5^{-y}$ for any $y \in V(C_5)$. -/
theorem counterexample_converse_lastmove_avoider :
    ∃ H : Hypergraph (Fin 5),
      AvoiderWinsSecondLast H ∧ ∀ y ∈ V(H), ¬ AvoiderWinsLast (deleteVertex H y) := by
  let C5 := (SimpleGraph.cycleGraph 5).toHypergraph
  have ho := isOdd_fin ⟨2, rfl⟩ C5 rfl
  refine ⟨C5, ((outcome_eq_secondLast_iff ho.finite).mp outcome_cycleGraph_five).1, fun y _ hA ↦ ?_⟩
  have hdel := outcome_deleteVertex_cycleGraph_five y
  rw [← outcome_eq_avoider_iff] at hA
  simp [C5, hA] at hdel

/-- Negation of the universal converse of the first assertion of Proposition
`\ref{prop:lastmove}`. -/
theorem not_converse_prop_lastmove_avoider :
    ¬ ∀ H : Hypergraph (Fin 5),
      AvoiderWinsSecondLast H → ∃ y ∈ V(H), AvoiderWinsLast (deleteVertex H y) := fun hall ↦ by
  obtain ⟨H, hAs, hno⟩ := counterexample_converse_lastmove_avoider
  obtain ⟨y, hy, hAy⟩ := hall H hAs
  exact hno y hy hAy

/-- Second counterexample in Figure `\ref{fig:counterexamples}` (right): hypergraph on `Fin 5`
with edges `{0, 1, 2}`, `{2, 3, 4}`, and `{0, 4}`. -/
def counterexampleSecondLastMoveHypergraph : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {({0, 1, 2} : Set (Fin 5)), {2, 3, 4}, {0, 4}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `counterexampleSecondLastMoveHypergraph`. -/
lemma counterexampleSecondLastMoveHypergraph_def :
    counterexampleSecondLastMoveHypergraph =
      { vertexSet := Set.univ
        edgeSet := {({0, 1, 2} : Set (Fin 5)), {2, 3, 4}, {0, 4}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem counterexampleSecondLastMoveHypergraph_vertexSet :
    V(counterexampleSecondLastMoveHypergraph) = Set.univ := by rfl

@[simp] theorem counterexampleSecondLastMoveHypergraph_edgeSet :
    E(counterexampleSecondLastMoveHypergraph) =
      {({0, 1, 2} : Set (Fin 5)), {2, 3, 4}, {0, 4}} := by rfl

private lemma avoiderWins_con_cex (x : Fin 5) :
    AvoiderWins true (contractVertex counterexampleSecondLastMoveHypergraph x) := by
  let H := counterexampleSecondLastMoveHypergraph
  have step : ∀ {p a b c : Fin 5}, p ≠ x → a ≠ b → b ≠ c → a ≠ c →
      V(contractVertex (contractVertex H x) p) = {a, b, c} →
      (∀ e₀ ∈ E(H), c ∈ (e₀ \ {x}) \ {p} ∨
        ∃ u ∈ (e₀ \ {x}) \ {p}, ∃ v ∈ (e₀ \ {x}) \ {p}, u ≠ v) →
      AvoiderWins true (contractVertex H x) := fun {p a b c} hpx hab hbc hac hV hcond ↦
    .avoStep p (by simp [H, hpx]) (avoiderWins_false_of_three_avoid a b c hab hbc hac hV
      fun e he ↦ by
        rcases mem_contractVertex_edgeSet_iff.mp he with ⟨_, he₁, rfl⟩
        rcases mem_contractVertex_edgeSet_iff.mp he₁ with ⟨e₀, he₀, rfl⟩
        exact hcond e₀ he₀)
  fin_cases x <;> dsimp only
  · refine step (p := 3) (a := 1) (b := 2) (c := 4)
      (by decide) (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_
    rintro e₀ (rfl | rfl | rfl)
    · exact Or.inr ⟨1, by simp, 2, by simp, by decide⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  · refine step (p := 3) (a := 0) (b := 2) (c := 4)
      (by decide) (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_
    rintro e₀ (rfl | rfl | rfl)
    · exact Or.inr ⟨0, by simp, 2, by simp, by decide⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  · refine step (p := 3) (a := 0) (b := 1) (c := 4)
      (by decide) (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_
    rintro e₀ (rfl | rfl | rfl)
    · exact Or.inr ⟨0, by simp, 1, by simp, by decide⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  · refine step (p := 1) (a := 2) (b := 4) (c := 0)
      (by decide) (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_
    rintro e₀ (rfl | rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨2, by simp, 4, by simp, by decide⟩
    · exact Or.inl (by simp)
  · refine step (p := 1) (a := 2) (b := 3) (c := 0)
      (by decide) (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_
    rintro e₀ (rfl | rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨2, by simp, 3, by simp, by decide⟩
    · exact Or.inl (by simp)

/-- Second counterexample to the converse of Proposition `\ref{prop:lastmove}` (Figure
`\ref{fig:counterexamples}`, right): on `counterexampleSecondLastMoveHypergraph`, Enforcer wins
as second-to-last player, yet Enforcer does not win as last player on $H^{+x}$ for any
$x \in V(H)$. -/
theorem counterexample_converse_lastmove_enforcer :
    ∃ H : Hypergraph (Fin 5),
      EnforcerWinsSecondLast H ∧ ∀ x ∈ V(H), ¬ EnforcerWinsLast (contractVertex H x) := by
  let H := counterexampleSecondLastMoveHypergraph
  have ho := isOdd_fin ⟨2, rfl⟩ H rfl
  have hEs : EnforcerWinsSecondLast H := by
    refine (enforcerWinsSecondLast_def _).mpr
      (Or.inr ⟨ho, .avoStep ⟨0, Set.mem_univ _⟩ fun x _ ↦ ?_⟩)
    fin_cases x <;> dsimp only
    · refine .enfStep 2 (by simp [H]) (enforcerWins_false_of_three_singleton (Set.toFinite _)
        1 3 4 (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_)
      exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
        ⟨{0, 4}, by simp [H], by ext v; fin_cases v <;> simp⟩, by decide⟩
    · refine .enfStep 3 (by simp [H]) (enforcerWins_false_of_three_path 2 0 4
        (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_ ?_)
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{0, 1, 2}, by simp [H], by ext v; fin_cases v <;> simp⟩, by decide⟩
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{0, 4}, by simp [H], by ext v; fin_cases v <;> simp⟩, by decide⟩
    · refine .enfStep 1 (by simp [H]) (enforcerWins_false_of_three_path 0 4 3
        (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_ ?_)
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{0, 4}, by simp [H], by ext v; fin_cases v <;> simp⟩, by decide⟩
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{2, 3, 4}, by simp [H], by ext v; fin_cases v <;> simp⟩, by decide⟩
    · refine .enfStep 1 (by simp [H]) (enforcerWins_false_of_three_path 2 4 0
        (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_ ?_)
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{2, 3, 4}, by simp [H], by ext v; fin_cases v <;> simp⟩, by decide⟩
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{0, 4}, by simp [H], by ext v; fin_cases v <;> simp⟩, by decide⟩
    · refine .enfStep 2 (by simp [H]) (enforcerWins_false_of_three_singleton (Set.toFinite _)
        1 3 0 (by decide) (by decide) (by decide) (by ext v; fin_cases v <;> simp [H]) ?_)
      exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
        ⟨{0, 4}, by simp [H], by ext v; fin_cases v <;> simp⟩, by decide⟩
  refine ⟨H, hEs, fun x _ hEx ↦ ?_⟩
  have he_x : IsEven (contractVertex H x) :=
    (isEven_contractVertex_iff ho.finite (Set.mem_univ x)).mpr ho
  have hEf : EnforcerWins false (contractVertex H x) := by
    rcases (enforcerWinsLast_def _).mp hEx with ⟨_, hf⟩ | ⟨ho', _⟩
    · exact hf
    · exact (not_isEven_and_isOdd ⟨he_x, ho'⟩).elim
  exact (enforcerWins_iff_not_avoiderWins he_x.finite false).mp hEf (avoiderWins_con_cex x)

/-- Negation of the universal converse of the second assertion of Proposition
`\ref{prop:lastmove}`. -/
theorem not_converse_prop_lastmove_enforcer :
    ¬ ∀ H : Hypergraph (Fin 5),
      EnforcerWinsSecondLast H → ∃ x ∈ V(H), EnforcerWinsLast (contractVertex H x) := fun hall ↦ by
  obtain ⟨H, hEs, hno⟩ := counterexample_converse_lastmove_enforcer
  obtain ⟨x, hx, hEx⟩ := hall H hEs
  exact hno x hx hEx

end Counterexamples

end Papers.arxiv_2503_21672
