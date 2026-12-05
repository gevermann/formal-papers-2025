module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Dvarishkis, Josephine Reynes, Lucas
   J. Rusnak, "Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer
   matrices", arXiv:2506.12271, https://arxiv.org/abs/2506.12271. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12271.TotalMinorPoly
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.Quiver.Arborescence
public import Mathlib.Order.BooleanAlgebra.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin

/-!
# Contributor Equivalence, Boolean Lattices, $k$-Arborescences, and Stirling Counts

Formalizes Section 2.1 of `arXiv:2506.12271` (`OHMonic.tex`, lines 270–308) under standard Lean
axioms: tail/head equivalence and unique all-backstep representatives, reversal duality, the
Boolean lattice theorem (`\cite{OHMTT}`), the $k$-arborescences theorem (`\cite{IH2}`), and the
single-edge hypergraph Stirling lemma.

## Main declarations

- `Contributor.tailSetoid`, `Contributor.headSetoid`, `Contributor.existsUnique_tailBackstep`,
  `Contributor.existsUnique_headBackstep`, `Contributor.rev`, `Contributor.tailQuotEquivHeadQuot`,
  `Contributor.csgn_rev`.
- `TailClass.eq_of_components_eq`, `tailClassOrderIso`, `tailClassBooleanAlgebra`,
  `tailClassOrderIso_bidirected`, `tailClassBooleanAlgebra_bidirected`.
- `UnpackedForest`, `UnpackedForest.componentArborescence`, `UnpackedForest.IsPathCompatible`,
  `singletonTailReducedEquivUnpackedForest`, `singletonTailDiagEquivUnpackedForest`.
- `singleEdgeHypergraph`, `singleEdgeContributorEquiv`, `card_contributor_singleEdgeHypergraph`,
  `cycleCount`, `card_perm_filter_cycleCount`,
  `card_contributor_singleEdgeHypergraph_filter_cycleCount`.

## Source correspondence
- `OHMonic.tex` lines 270–274: `tailSetoid`, `headSetoid`, `existsUnique_tailBackstep`,
  `existsUnique_headBackstep`, `Contributor.rev`, `tailQuotEquivHeadQuot`.
- `OHMonic.tex` lines 278–286: `tailClassOrderIso`, `tailClassBooleanAlgebra`, `UnpackedForest`,
  `componentArborescence`, `singletonTailReducedEquivUnpackedForest`,
  `singletonTailDiagEquivUnpackedForest`.
- `OHMonic.tex` lines 306–308: `singleEdgeHypergraph`,
  `card_contributor_singleEdgeHypergraph_filter_cycleCount`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2506_12271
open scoped Finset
open SignedIncidenceHypergraph (P1Map)
open Equiv (Perm swap)
open Function (iterate_succ_apply iterate_succ_apply' iterate_add_apply)
open Finset (mem_filter mem_univ mem_image mem_sdiff mem_insert mem_singleton mem_range mem_erase
  card_erase_add_one notMem_empty disjoint_left)
open Equiv.Perm (mem_support notMem_support apply_mem_support mem_cycleFactorsFinset_iff
  mem_cycleFactorsFinset_support_le mem_support_cycleOf_iff' cycleOf_mem_cycleFactorsFinset_iff
  cycleFactorsFinset_pairwise_disjoint)
variable {V E I : Type*}

/-! ### Tail/Head Equivalence Relations, Unique Representatives, and Reversal Duality -/
namespace Contributor
variable {G : SignedIncidenceHypergraph V E I}
/-- `Contributor.TailEquiv` is an equivalence relation. -/
theorem tailEquiv_equivalence (G : SignedIncidenceHypergraph V E I) : Equivalence (TailEquiv (G :=
    G)) :=
  ⟨fun _ _ ↦ rfl, fun h v ↦ (h v).symm, fun h₁ h₂ v ↦ (h₁ v).trans (h₂ v)⟩
/-- `Contributor.HeadEquiv` is an equivalence relation. -/
theorem headEquiv_equivalence (G : SignedIncidenceHypergraph V E I) : Equivalence (HeadEquiv (G :=
    G)) :=
  ⟨fun _ _ ↦ rfl, fun h w ↦ (h w).symm, fun h₁ h₂ w ↦ (h₁ w).trans (h₂ w)⟩
/-- Setoid on `Contributor G` induced by tail-equivalence. -/
@[expose] def tailSetoid (G : SignedIncidenceHypergraph V E I) : Setoid (Contributor G) :=
  ⟨TailEquiv, tailEquiv_equivalence G⟩
/-- Characterization of `(tailSetoid G).r`. -/
@[simp, grind =] theorem tailSetoid_r (c₁ c₂ : Contributor G) :
    (tailSetoid G).r c₁ c₂ ↔ c₁.TailEquiv c₂ := by rfl
/-- Fintype instance on `Quotient (Contributor.tailSetoid G)`. -/
noncomputable instance instFintypeQuotientTailSetoid [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq E] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    Fintype (Quotient (tailSetoid G)) :=
  @Quotient.fintype (Contributor G) _ (tailSetoid G) Contributor.instDecidableTailEquiv
/-- Setoid on `Contributor G` induced by head-equivalence. -/
@[expose] def headSetoid (G : SignedIncidenceHypergraph V E I) : Setoid (Contributor G) :=
  ⟨HeadEquiv, headEquiv_equivalence G⟩
/-- Characterization of `(headSetoid G).r`. -/
@[simp, grind =] theorem headSetoid_r (c₁ c₂ : Contributor G) :
    (headSetoid G).r c₁ c₂ ↔ c₁.HeadEquiv c₂ := by rfl
/-- Two contributors are tail-equivalent iff the ranges of their `tailInc` maps agree. -/
theorem tailEquiv_iff_range_eq (c₁ c₂ : Contributor G) : c₁.TailEquiv c₂ ↔
    Set.range (fun v ↦ (c₁.step v).tailInc) = Set.range (fun v ↦ (c₂.step v).tailInc) := by
  refine ⟨fun h ↦ by ext i; simp [Set.mem_range, h _], fun h v ↦ ?_⟩
  obtain ⟨u, hu⟩ : (c₁.step v).tailInc ∈ Set.range (fun u ↦ (c₂.step u).tailInc) := h ▸ ⟨v, rfl⟩
  have huv : u = v := by
    simpa only [← P1Map.tailVertex_def, c₁.tail_port, c₂.tail_port] using congrArg G.port hu
  exact hu.symm.trans (congrArg (fun x ↦ (c₂.step x).tailInc) huv)
/-- Two contributors are head-equivalent iff the ranges of their `headInc` maps agree. -/
theorem headEquiv_iff_range_eq (c₁ c₂ : Contributor G) : c₁.HeadEquiv c₂ ↔
    Set.range (fun v ↦ (c₁.step v).headInc) = Set.range (fun v ↦ (c₂.step v).headInc) := by
  refine ⟨fun h ↦ by ext i; simp only [Set.mem_range]; exact
    ⟨fun ⟨v, hv⟩ ↦ ⟨c₂.perm.symm (c₁.perm v), hv ▸ (h _).symm.trans (by simp)⟩,
     fun ⟨v, hv⟩ ↦ ⟨c₁.perm.symm (c₂.perm v), hv ▸ (h _).trans (by simp)⟩⟩, fun h w ↦ ?_⟩
  obtain ⟨u, hu⟩ : (c₁.step (c₁.perm.symm w)).headInc ∈
      Set.range (fun u ↦ (c₂.step u).headInc) := h ▸ ⟨c₁.perm.symm w, rfl⟩
  have huw : u = c₂.perm.symm w := c₂.perm.injective <| by
    have hp := congrArg G.port hu
    rw [← P1Map.headVertex_def, ← P1Map.headVertex_def, ← c₁.perm_apply, ← c₂.perm_apply] at hp
    simpa using hp
  exact hu.symm.trans (congrArg (fun x ↦ (c₂.step x).headInc) huw)
/-- Any contributor consisting exclusively of backsteps has `perm = 1`. -/
theorem perm_eq_one_of_forall_isBackstep {c : Contributor G} (h : ∀ v, (c.step v).IsBackstep) :
    c.perm = 1 := by
  ext v; rw [perm_apply, P1Map.headVertex_def, ← P1Map.isBackstep_iff.mp (h v),
    ← P1Map.tailVertex_def, c.tail_port]; rfl
/-- When `G` has no loops, `c.perm = 1` iff every step of `c` is a backstep. -/
theorem perm_eq_one_iff_forall_isBackstep_of_no_loops (hnl : ∀ m : G.P1Map, ¬ m.IsLoop)
    (c : Contributor G) : c.perm = 1 ↔ ∀ v, (c.step v).IsBackstep :=
  ⟨fun hp v ↦ by_contra fun hn ↦ hnl (c.step v)
    ⟨hn, by rw [c.tail_port v, ← c.perm_apply v, hp]; rfl⟩, perm_eq_one_of_forall_isBackstep⟩
/-- Canonical all-backsteps representative in the tail-equivalence class of `c`. -/
def tailBackstepRep (c : Contributor G) : Contributor G :=
  ⟨fun v ↦ ⟨(c.step v).tailInc, (c.step v).tailInc, rfl⟩, c.tail_port, by
    rw [show (fun v ↦ (⟨(c.step v).tailInc, (c.step v).tailInc, rfl⟩ : G.P1Map).headVertex) = id
      from funext c.tail_port]; exact Function.bijective_id⟩
/-- Unfolding lemma for `Contributor.tailBackstepRep` steps. -/
@[simp, grind =] theorem tailBackstepRep_step (c : Contributor G) (v : V) :
    c.tailBackstepRep.step v = ⟨(c.step v).tailInc, (c.step v).tailInc, rfl⟩ := by rfl
/-- `c.tailBackstepRep` is tail-equivalent to `c`. -/
theorem tailBackstepRep_tailEquiv (c : Contributor G) :
    c.tailBackstepRep.TailEquiv c := fun _ ↦ rfl
/-- Every step of `c.tailBackstepRep` is a backstep. -/
theorem tailBackstepRep_isBackstep (c : Contributor G) (v : V) :
    (c.tailBackstepRep.step v).IsBackstep := by rfl
/-- `c.tailBackstepRep` has identity permutation `1`. -/
@[simp, grind =] theorem tailBackstepRep_perm (c : Contributor G) : c.tailBackstepRep.perm = 1 :=
  perm_eq_one_of_forall_isBackstep c.tailBackstepRep_isBackstep
/-- Every tail-equivalence class has a unique all-backsteps representative (with `perm = 1`). -/
theorem existsUnique_tailBackstep (c : Contributor G) :
    ∃! r : Contributor G, r.TailEquiv c ∧ ∀ v, (r.step v).IsBackstep :=
  ⟨c.tailBackstepRep, ⟨c.tailBackstepRep_tailEquiv, c.tailBackstepRep_isBackstep⟩,
    fun _ ⟨ht, hbs⟩ ↦ by ext v; exacts [ht v, (hbs v).symm.trans (ht v)]⟩
/-- Reverse every $P_1$-step of a contributor `c` along `(c.step (c.perm.symm v)).rev`. -/
noncomputable def rev (c : Contributor G) : Contributor G :=
  ⟨fun v ↦ (c.step (c.perm.symm v)).rev,
   fun v ↦ by rw [P1Map.rev_tailVertex, ← perm_apply, Equiv.apply_symm_apply],
   by rw [show (fun v ↦ (c.step (c.perm.symm v)).rev.headVertex) = c.perm.symm from funext fun v ↦
        (P1Map.rev_headVertex _).trans (c.tail_port _)]; exact c.perm.symm.bijective⟩
/-- Unfolding lemma for `Contributor.rev` steps. -/
@[simp, grind =] theorem rev_step (c : Contributor G) (v : V) :
    c.rev.step v = (c.step (c.perm.symm v)).rev := by rfl
/-- Reversing a contributor inverts its underlying permutation: `c.rev.perm = c.perm⁻¹`. -/
@[simp, grind =] theorem rev_perm (c : Contributor G) : c.rev.perm = c.perm⁻¹ := by
  ext v; rw [perm_apply, rev_step, P1Map.rev_headVertex, c.tail_port]; rfl
/-- Reversing a contributor twice recovers the original contributor. -/
@[simp, grind =] theorem rev_rev (c : Contributor G) : c.rev.rev = c := by
  ext v <;> simp [rev_step, rev_perm, Perm.inv_def]
/-- Reversal gives an involution equivalence on `Contributor G`. -/
noncomputable def revEquiv (G : SignedIncidenceHypergraph V E I) : Contributor G ≃ Contributor G :=
  ⟨rev, rev, rev_rev, rev_rev⟩
/-- Canonical all-backsteps representative in the head-equivalence class of `c`. -/
noncomputable def headBackstepRep (c : Contributor G) : Contributor G := c.rev.tailBackstepRep
/-- Unfolding lemma for `Contributor.headBackstepRep` steps. -/
@[simp, grind =] theorem headBackstepRep_step (c : Contributor G) (v : V) :
    c.headBackstepRep.step v =
      ⟨(c.step (c.perm.symm v)).headInc, (c.step (c.perm.symm v)).headInc, rfl⟩ := by rfl
/-- Every step of `c.headBackstepRep` is a backstep. -/
theorem headBackstepRep_isBackstep (c : Contributor G) (v : V) :
    (c.headBackstepRep.step v).IsBackstep := by rfl
/-- `c.headBackstepRep` has identity permutation `1`. -/
@[simp, grind =] theorem headBackstepRep_perm (c : Contributor G) : c.headBackstepRep.perm = 1 :=
  c.rev.tailBackstepRep_perm
/-- `c.headBackstepRep` is head-equivalent to `c`. -/
theorem headBackstepRep_headEquiv (c : Contributor G) : c.headBackstepRep.HeadEquiv c :=
  fun _ ↦ by rw [← Perm.inv_def, c.headBackstepRep_perm, inv_one, Perm.coe_one, id]; rfl
/-- Every head-equivalence class has a unique all-backsteps representative (with `perm = 1`). -/
theorem existsUnique_headBackstep (c : Contributor G) :
    ∃! r : Contributor G, r.HeadEquiv c ∧ ∀ v, (r.step v).IsBackstep := by
  refine ⟨c.headBackstepRep, ⟨c.headBackstepRep_headEquiv, c.headBackstepRep_isBackstep⟩, ?_⟩
  rintro r ⟨hh, hbs⟩; have h1 v : (r.step v).headInc = (c.step (c.perm.symm v)).headInc := by
    simpa [← Perm.inv_def, perm_eq_one_of_forall_isBackstep hbs] using hh v
  ext v; exacts [(hbs v).trans (h1 v), h1 v]
/-- Two contributors are tail-equivalent iff their reversals are head-equivalent. -/
theorem tailEquiv_iff_rev_headEquiv (c₁ c₂ : Contributor G) :
    c₁.TailEquiv c₂ ↔ c₁.rev.HeadEquiv c₂.rev := by
  simp only [tailEquiv_iff, headEquiv_iff, rev_perm, rev_step, P1Map.rev_headInc, Perm.inv_def,
    Equiv.symm_symm, Equiv.symm_apply_apply]
/-- Two contributors are head-equivalent iff their reversals are tail-equivalent. -/
theorem headEquiv_iff_rev_tailEquiv (c₁ c₂ : Contributor G) :
    c₁.HeadEquiv c₂ ↔ c₁.rev.TailEquiv c₂.rev := by
  rw [tailEquiv_iff_rev_headEquiv, rev_rev, rev_rev]
/-- Canonical bijection between tail-equivalence classes and head-equivalence classes. -/
noncomputable def tailQuotEquivHeadQuot (G : SignedIncidenceHypergraph V E I) :
    Quotient (tailSetoid G) ≃ Quotient (headSetoid G) :=
  ⟨Quotient.map rev fun _ _ h ↦
    (headSetoid_r _ _).mpr ((tailEquiv_iff_rev_headEquiv _ _).mp ((tailSetoid_r _ _).mp h)),
   Quotient.map rev fun _ _ h ↦
    (tailSetoid_r _ _).mpr ((headEquiv_iff_rev_tailEquiv _ _).mp ((headSetoid_r _ _).mp h)),
   fun q ↦ Quotient.inductionOn q fun _ ↦ by simp [rev_rev],
   fun q ↦ Quotient.inductionOn q fun _ ↦ by simp [rev_rev]⟩
/-- Reversing a contributor preserves `csgn`. -/
@[grind =] theorem csgn_rev [Fintype V] [DecidableEq V] [DecidableEq I]
    (c : Contributor G) : c.rev.csgn = c.csgn := by
  rw [csgn_eq_perm_sign_mul_prod, csgn_eq_perm_sign_mul_prod, rev_perm, Perm.sign_inv]
  congr 1; simp_rw [rev_step, P1Map.stepSign_rev]
  exact Fintype.prod_equiv c.perm.symm _ _ fun _ ↦ rfl
end Contributor

namespace ReducedContributor
variable [DecidableEq V] (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V)
/-- `ReducedContributor.TailEquiv` is an equivalence relation. -/
theorem tailEquiv_equivalence : Equivalence (TailEquiv (G := G) (S := S)) :=
  ⟨fun _ _ ↦ rfl, fun h v ↦ (h v).symm, fun h₁ h₂ v ↦ (h₁ v).trans (h₂ v)⟩
/-- `ReducedContributor.HeadEquiv` is an equivalence relation. -/
theorem headEquiv_equivalence : Equivalence (HeadEquiv (G := G) (S := S)) :=
  ⟨fun _ _ ↦ rfl, fun h w ↦ (h w).symm, fun h₁ h₂ w ↦ (h₁ w).trans (h₂ w)⟩
/-- Setoid on `ReducedContributor G S` induced by tail-equivalence. -/
@[expose] def tailSetoid : Setoid (ReducedContributor G S) :=
  ⟨TailEquiv, tailEquiv_equivalence G S⟩
/-- Characterization of `(ReducedContributor.tailSetoid G S).r`. -/
@[simp, grind =] theorem tailSetoid_r {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c₁ c₂ : ReducedContributor G S) : (tailSetoid G S).r c₁ c₂ ↔ c₁.TailEquiv c₂ := by rfl
/-- Setoid on `ReducedContributor G S` induced by head-equivalence. -/
@[expose] def headSetoid : Setoid (ReducedContributor G S) :=
  ⟨HeadEquiv, headEquiv_equivalence G S⟩
/-- Characterization of `(ReducedContributor.headSetoid G S).r`. -/
@[simp, grind =] theorem headSetoid_r {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c₁ c₂ : ReducedContributor G S) : (headSetoid G S).r c₁ c₂ ↔ c₁.HeadEquiv c₂ := by rfl
end ReducedContributor

namespace ZeroLoadedReduced
variable [DecidableEq V] (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V)
/-- `ZeroLoadedReduced.TailEquiv` is an equivalence relation. -/
theorem tailEquiv_equivalence : Equivalence (TailEquiv (G := G) (S := S)) :=
  ⟨fun _ _ ↦ rfl, fun h v ↦ (h v).symm, fun h₁ h₂ v ↦ (h₁ v).trans (h₂ v)⟩
/-- `ZeroLoadedReduced.HeadEquiv` is an equivalence relation. -/
theorem headEquiv_equivalence : Equivalence (HeadEquiv (G := G) (S := S)) :=
  ⟨fun _ _ ↦ rfl, fun h w ↦ (h w).symm, fun h₁ h₂ w ↦ (h₁ w).trans (h₂ w)⟩
/-- Setoid on `ZeroLoadedReduced G S` induced by tail-equivalence. -/
@[expose] def tailSetoid : Setoid (ZeroLoadedReduced G S) :=
  ⟨TailEquiv, tailEquiv_equivalence G S⟩
/-- Setoid on `ZeroLoadedReduced G S` induced by head-equivalence. -/
@[expose] def headSetoid : Setoid (ZeroLoadedReduced G S) :=
  ⟨HeadEquiv, headEquiv_equivalence G S⟩
end ZeroLoadedReduced

/-! ### Boolean Lattice Theorem -/
section BooleanLattice
private theorem existsUnique_weakOtherInc [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I}
    (i : I) (h : G.edgeSize (G.attach i) = 2) : ∃! j : I, j ≠ i ∧ G.attach j = G.attach i := by
  classical
  let S := Finset.univ.filter fun j : I ↦ G.attach j = G.attach i
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, rfl⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hi,
    show S.card = 2 by simpa [S, SignedIncidenceHypergraph.edgeSize_def] using h])
  have hm := mem_erase.mp (ha ▸ Finset.mem_singleton_self a)
  exact ⟨a, ⟨hm.1, (mem_filter.mp hm.2).2⟩, fun j hj ↦ by
    rw [← mem_singleton, ← ha]; exact mem_erase.mpr ⟨hj.1, mem_filter.mpr ⟨mem_univ _, hj.2⟩⟩⟩
private noncomputable def weakOtherInc [Fintype I] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I)
    (i : I) (h : G.edgeSize (G.attach i) = 2) : I := (existsUnique_weakOtherInc i h).choose
private theorem eq_weakOtherInc_of_ne [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I}
    (hG : G.IsWeakBidirected) {i j : I} (hne : j ≠ i) (hatt : G.attach j = G.attach i) :
    ∃ h : G.edgeSize (G.attach i) = 2, j = weakOtherInc G i h := by
  classical
  have h2 : G.edgeSize (G.attach i) = 2 := le_antisymm (hG _) <| by
    rw [SignedIncidenceHypergraph.edgeSize_def, ← Finset.card_pair hne.symm]
    exact Finset.card_le_card fun k hk ↦ mem_filter.mpr ⟨mem_univ _, by
      rcases mem_insert.mp hk with rfl | hk'; exacts [rfl, (mem_singleton.mp hk') ▸ hatt]⟩
  exact ⟨h2, (existsUnique_weakOtherInc i h2).choose_spec.2 j ⟨hne, hatt⟩⟩
private theorem perm_eq_of_bs {G : SignedIncidenceHypergraph V E I} (c : Contributor G) {v : V}
    (h : (c.step v).IsBackstep) : c.perm v = v := by
  rw [c.perm_apply, P1Map.headVertex_def, ← P1Map.isBackstep_iff.mp h,
    ← P1Map.tailVertex_def, c.tail_port]

section CompHelpers
variable [Fintype V] [DecidableEq V] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
/-- Membership characterization for `Contributor.components`. -/
theorem Contributor.mem_components_iff (c : Contributor G) (k : ComponentKey V) :
    k ∈ c.components ↔ (∃ v : V, (c.step v).IsLoop ∧ k = ComponentKey.loop v) ∨
      (∃ γ ∈ c.perm.cycleFactorsFinset, k = ComponentKey.cycle γ) := by
  rw [Contributor.components_def, ReducedContributor.mem_components]
  simp only [MinorSpec.bot_colSet, MinorSpec.bot_rowSet, sdiff_self,
    Contributor.equivReducedBot_unreducedPerm]
  exact ⟨by rintro (⟨v, hv, rfl⟩ | ⟨γ, hγ, _, rfl⟩ | ⟨w, hw, _⟩)
            exacts [Or.inl ⟨v.1, hv, rfl⟩, Or.inr ⟨γ, hγ, rfl⟩, False.elim (notMem_empty w hw)],
         by rintro (⟨v, hv, rfl⟩ | ⟨γ, hγ, rfl⟩)
            exacts [Or.inl ⟨⟨v, notMem_empty v⟩, hv, rfl⟩,
              Or.inr (Or.inl ⟨γ, hγ, fun _ _ ↦ notMem_empty _, rfl⟩)]⟩
/-- Non-backsteps in a contributor are witnessed directly by `c.components`. -/
theorem Contributor.not_isBackstep_iff_mem_components (c : Contributor G) (v : V) :
    ¬ (c.step v).IsBackstep ↔ ComponentKey.loop v ∈ c.components ∨
      ∃ γ : Perm V, ComponentKey.cycle γ ∈ c.components ∧ v ∈ γ.support := by
  refine ⟨fun hnbs ↦ ?_, fun h hbs ↦ ?_⟩
  · by_cases hfix : c.perm v = v
    · exact Or.inl ((c.mem_components_iff _).mpr
        (Or.inl ⟨v, ⟨hnbs, by rw [c.tail_port v, ← c.perm_apply v, hfix]⟩, rfl⟩))
    · exact Or.inr ⟨c.perm.cycleOf v, (c.mem_components_iff _).mpr (Or.inr ⟨c.perm.cycleOf v,
        cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hfix), rfl⟩),
        (mem_support_cycleOf_iff' hfix).mpr .rfl⟩
  · rcases h with hl | ⟨γ, hc, hv⟩
    · rcases (c.mem_components_iff _).mp hl with ⟨u, hu, heq⟩ | ⟨_, _, heq⟩ <;>
        cases heq; exact hu.1 hbs
    · rcases (c.mem_components_iff _).mp hc with ⟨_, _, heq⟩ | ⟨γ', hγ', heq⟩ <;> cases heq
      exact (mem_support.mp (mem_cycleFactorsFinset_support_le hγ' hv)) (perm_eq_of_bs c hbs)
/-- A contributor has empty `components` iff all of its steps are backsteps. -/
theorem Contributor.components_eq_empty_iff (c : Contributor G) :
    c.components = ∅ ↔ ∀ v, (c.step v).IsBackstep := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h v ↦ by_contra fun hnbs ↦ ?_, fun hbs k hk ↦ ?_⟩
  · rcases (c.not_isBackstep_iff_mem_components v).mp hnbs with hl | ⟨γ, hc, _⟩ <;> exact h _ ‹_›
  · rcases (c.mem_components_iff k).mp hk with ⟨v, hv, _⟩ | ⟨γ, hγ, _⟩
    · exact hv.1 (hbs v)
    · obtain ⟨v, hv⟩ := (mem_cycleFactorsFinset_iff.mp hγ).1.nonempty_support
      exact (mem_support.mp (mem_cycleFactorsFinset_support_le hγ hv)) (perm_eq_of_bs c (hbs v))
end CompHelpers

/-- Tail-equivalence class of a contributor `c₀ : Contributor G`. -/
abbrev TailClass {G : SignedIncidenceHypergraph V E I} (c₀ : Contributor G) : Type _ :=
  {c : Contributor G // c.TailEquiv c₀}
/-- In a tail-equivalence class, `c₁.components ⊆ c₂.components` propagates non-backsteps. -/
theorem TailClass.not_isBackstep_of_components_subset [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {c₀ : Contributor G} {c₁ c₂ : TailClass c₀}
    (hsub : c₁.1.components ⊆ c₂.1.components) {v : V} (hnbs : ¬ (c₁.1.step v).IsBackstep) :
    ¬ (c₂.1.step v).IsBackstep := by
  rw [Contributor.not_isBackstep_iff_mem_components] at hnbs ⊢
  rcases hnbs with h | ⟨γ, h, hv⟩; exacts [Or.inl (hsub h), Or.inr ⟨γ, hsub h, hv⟩]
/-- In a weakly bidirected tail-equivalence class, contributors are determined by `components`. -/
theorem TailClass.eq_of_components_eq [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E]
    [DecidableEq I] {G : SignedIncidenceHypergraph V E I} (hG : G.IsWeakBidirected)
    {c₀ : Contributor G} {c₁ c₂ : TailClass c₀} (heq : c₁.1.components = c₂.1.components) :
    c₁ = c₂ := by
  refine Subtype.ext (Contributor.ext (funext fun v ↦ ?_))
  have ht : (c₁.1.step v).tailInc = (c₂.1.step v).tailInc := (c₁.2 v).trans (c₂.2 v).symm
  refine P1Map.ext ht ?_; by_cases hbs₁ : (c₁.1.step v).IsBackstep
  · have hbs₂ : (c₂.1.step v).IsBackstep := by_contra fun hn₂ ↦
      (TailClass.not_isBackstep_of_components_subset heq.symm.subset hn₂) hbs₁
    exact hbs₁.symm.trans (ht.trans hbs₂)
  · have hn₂ := TailClass.not_isBackstep_of_components_subset heq.subset hbs₁
    obtain ⟨_, heq₁⟩ := eq_weakOtherInc_of_ne hG (Ne.symm hbs₁) (c₁.1.step v).attach_eq.symm
    obtain ⟨_, heq₂⟩ := eq_weakOtherInc_of_ne hG (Ne.symm hn₂) (c₂.1.step v).attach_eq.symm
    rw [heq₁, heq₂]; congr 1
/-- Predicate identifying a toggleable loop vertex of a tail-equivalence class `c₀`. -/
def IsAtomLoop [Fintype I] [DecidableEq E] {G : SignedIncidenceHypergraph V E I}
    (c₀ : Contributor G) (v : V) : Prop :=
  ∃ h : G.edgeSize (G.attach (c₀.step v).tailInc) = 2,
    G.port (weakOtherInc G (c₀.step v).tailInc h) = v
/-- Predicate identifying a toggleable directed cycle of length `≥ 2` in `TailClass c₀`. -/
def IsAtomCycle [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c₀ : Contributor G) (γ : Perm V) : Prop :=
  γ.IsCycle ∧ ∀ x ∈ γ.support, ∃ h : G.edgeSize (G.attach (c₀.step x).tailInc) = 2,
    G.port (weakOtherInc G (c₀.step x).tailInc h) = γ x
/-- Predicate characterizing component keys that act as Boolean atoms in `TailClass c₀`. -/
def IsClassAtom [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c₀ : Contributor G) : ComponentKey V → Prop
  | .loop v => IsAtomLoop c₀ v | .cycle γ => IsAtomCycle c₀ γ | .path _ => False
/-- Finite type of toggleable circle atoms of the tail-equivalence class `TailClass c₀`. -/
abbrev ClassAtom [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c₀ : Contributor G) : Type _ :=
  {k : ComponentKey V // IsClassAtom c₀ k}
/-- Finiteness of `ComponentKey V` for finite `V`. -/
instance ComponentKey.instFintype [Fintype V] [DecidableEq V] : Fintype (ComponentKey V) :=
  Fintype.ofEquiv (V ⊕ Perm V ⊕ V)
    ⟨fun | .inl v => .loop v | .inr (.inl γ) => .cycle γ | .inr (.inr w) => .path w,
     fun | .loop v => .inl v | .cycle γ => .inr (.inl γ) | .path w => .inr (.inr w),
     fun x ↦ by rcases x with _ | _ | _ <;> rfl, fun k ↦ by cases k <;> rfl⟩
/-- Finiteness of `ClassAtom c₀` for finite vertex and incidence types. -/
noncomputable instance ClassAtom.instFintype [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (c₀ : Contributor G) :
    Fintype (ClassAtom c₀) := by classical exact Subtype.fintype (IsClassAtom c₀)

section AtomBijection
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E]
private theorem isAtomCycle_eq {G : SignedIncidenceHypergraph V E I} {c₀ : Contributor G}
    {γ₁ γ₂ : Perm V} (h₁ : IsAtomCycle c₀ γ₁) (h₂ : IsAtomCycle c₀ γ₂) {x : V}
    (hx₁ : x ∈ γ₁.support) (hx₂ : x ∈ γ₂.support) : γ₁ = γ₂ := by
  have hpow n : (γ₁ ^ n) x ∈ γ₁.support ∧ (γ₂ ^ n) x ∈ γ₂.support ∧ (γ₁ ^ n) x = (γ₂ ^ n) x := by
    induction n with | zero => exact ⟨hx₁, hx₂, rfl⟩ | succ n ih =>
      obtain ⟨a, b, e⟩ := ih; obtain ⟨_, p₁⟩ := h₁.2 _ a; obtain ⟨_, p₂⟩ := h₂.2 _ b
      exact ⟨by simpa [pow_succ'] using a, by simpa [pow_succ'] using b,
        by simpa [pow_succ'] using p₁.symm.trans (by simp [e, p₂])⟩
  ext y; by_cases hy : y ∈ γ₁.support
  · obtain ⟨n, hn⟩ := (h₁.1.sameCycle (mem_support.mp hx₁) (mem_support.mp hy)).exists_nat_pow_eq
    have h2 := (hpow (n + 1)).2.2
    rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← (hpow n).2.2, hn] at h2; exact h2
  · have hy₂ : y ∉ γ₂.support := fun hy₂ ↦ by
      obtain ⟨n, hn⟩ := (h₂.1.sameCycle (mem_support.mp hx₂) (mem_support.mp hy₂)).exists_nat_pow_eq
      exact hy (hn ▸ (hpow n).2.2 ▸ (hpow n).1)
    rw [notMem_support.mp hy, notMem_support.mp hy₂]
private def atomCov {G : SignedIncidenceHypergraph V E I} {c₀ : Contributor G}
    (A : Finset (ClassAtom c₀)) (v : V) : Prop :=
  ∃ a ∈ A, match a.1 with | .loop u => u = v | .cycle γ => v ∈ γ.support | .path _ => False
private theorem edgeSize_of_atomCov {G : SignedIncidenceHypergraph V E I} {c₀ : Contributor G}
    {A : Finset (ClassAtom c₀)} {v : V} (h : atomCov A v) :
    G.edgeSize (G.attach (c₀.step v).tailInc) = 2 := by
  obtain ⟨a, _, ha⟩ := h; rcases hk : a.1 with u | γ | w <;> rw [hk] at ha
  · subst ha; exact (by have h := a.2; rw [hk] at h; exact h : IsAtomLoop c₀ u).choose
  · exact ((by have h := a.2; rw [hk] at h; exact h : IsAtomCycle c₀ γ).2 v ha).choose
  · exact False.elim ha
private noncomputable def atomsToStep {G : SignedIncidenceHypergraph V E I} {c₀ : Contributor G}
    (A : Finset (ClassAtom c₀)) (v : V) : G.P1Map :=
  @dite _ (atomCov A v) (Classical.propDecidable _)
    (fun h ↦ ⟨(c₀.step v).tailInc, weakOtherInc G (c₀.step v).tailInc (edgeSize_of_atomCov h),
      (existsUnique_weakOtherInc _ (edgeSize_of_atomCov h)).choose_spec.1.2.symm⟩)
    (fun _ ↦ ⟨(c₀.step v).tailInc, (c₀.step v).tailInc, rfl⟩)
private theorem atomsToStep_head_cycle {G : SignedIncidenceHypergraph V E I} {c₀ : Contributor G}
    {A : Finset (ClassAtom c₀)} {v : V} {a : ClassAtom c₀} (ha : a ∈ A)
    {γ : Perm V} (hγ : a.1 = ComponentKey.cycle γ) (hv : v ∈ γ.support) :
    (atomsToStep A v).headVertex = γ v := by
  rw [P1Map.headVertex_def, atomsToStep, dite_eq_left ⟨a, ha, by rw [hγ]; exact hv⟩]
  exact ((by have h := a.2; rw [hγ] at h; exact h : IsAtomCycle c₀ γ).2 v hv).choose_spec
private theorem atomsToStep_head_not_cycle {G : SignedIncidenceHypergraph V E I}
    {c₀ : Contributor G}
    {A : Finset (ClassAtom c₀)} {v : V}
    (hc : ¬ ∃ a ∈ A, ∃ γ : Perm V, a.1 = ComponentKey.cycle γ ∧ v ∈ γ.support) :
    (atomsToStep A v).headVertex = v := by
  by_cases h : atomCov A v
  · obtain ⟨a, ha, hac⟩ := h; rcases hk : a.1 with u | γ | w <;> rw [hk] at hac
    · subst hac; rw [P1Map.headVertex_def, atomsToStep, dite_eq_left ⟨a, ha, by rw [hk]⟩]
      exact (by have h := a.2; rw [hk] at h; exact h : IsAtomLoop c₀ u).choose_spec
    exacts [False.elim (hc ⟨a, ha, γ, hk, hac⟩), False.elim hac]
  · rw [P1Map.headVertex_def, atomsToStep, dite_eq_right h]; exact c₀.tail_port v
private noncomputable def atomsToTailClass {G : SignedIncidenceHypergraph V E I}
    (c₀ : Contributor G)
    (A : Finset (ClassAtom c₀)) : TailClass c₀ :=
  have hti v : (atomsToStep A v).tailInc = (c₀.step v).tailInc := by
    by_cases h : atomCov A v <;> simp [atomsToStep, h]
  ⟨⟨atomsToStep A, fun v ↦ by rw [P1Map.tailVertex_def, hti v, ← P1Map.tailVertex_def,
      c₀.tail_port], (Finite.injective_iff_bijective).mp fun u v huv ↦ by
    by_cases hcu : ∃ a ∈ A, ∃ γ : Perm V, a.1 = .cycle γ ∧ u ∈ γ.support <;>
      by_cases hcv : ∃ b ∈ A, ∃ γ : Perm V, b.1 = .cycle γ ∧ v ∈ γ.support
    · obtain ⟨au, hau, γu, hγu, hu⟩ := hcu; obtain ⟨av, hav, γv, hγv, hv⟩ := hcv
      rw [atomsToStep_head_cycle hau hγu hu, atomsToStep_head_cycle hav hγv hv] at huv
      have heq := isAtomCycle_eq (by have h := au.2; rw [hγu] at h; exact h)
        (by have h := av.2; rw [hγv] at h; exact h) (apply_mem_support.mpr hu)
        (huv ▸ apply_mem_support.mpr hv)
      subst heq; exact γu.injective huv
    · obtain ⟨au, hau, γu, hγu, hu⟩ := hcu
      rw [atomsToStep_head_cycle hau hγu hu, atomsToStep_head_not_cycle hcv] at huv
      exact False.elim (hcv ⟨au, hau, γu, hγu, huv ▸ apply_mem_support.mpr hu⟩)
    · obtain ⟨av, hav, γv, hγv, hv⟩ := hcv
      rw [atomsToStep_head_not_cycle hcu, atomsToStep_head_cycle hav hγv hv] at huv
      exact False.elim (hcu ⟨av, hav, γv, hγv, huv.symm ▸ apply_mem_support.mpr hv⟩)
    · rwa [atomsToStep_head_not_cycle hcu, atomsToStep_head_not_cycle hcv] at huv⟩, hti⟩
omit [Fintype V] [DecidableEq V] in
private theorem isAtom_step_of_ne {G : SignedIncidenceHypergraph V E I} (hG : G.IsWeakBidirected)
    {c₀ c : Contributor G} (ht : c.TailEquiv c₀) {v : V}
    (hne : (c.step v).headInc ≠ (c.step v).tailInc) :
    ∃ h : G.edgeSize (G.attach (c₀.step v).tailInc) = 2,
      G.port (weakOtherInc G (c₀.step v).tailInc h) = (c.step v).headVertex := by
  obtain ⟨h2, heq⟩ := eq_weakOtherInc_of_ne hG hne (c.step v).attach_eq.symm
  have h2' : G.edgeSize (G.attach (c₀.step v).tailInc) = 2 := (ht v) ▸ h2
  exact ⟨h2', by rw [show weakOtherInc G (c₀.step v).tailInc h2' = (c.step v).headInc from by
    rw [heq]; congr 1; exact (ht v).symm]; rfl⟩
variable [DecidableEq I]
private theorem mem_components_isClassAtom {G : SignedIncidenceHypergraph V E I}
    (hG : G.IsWeakBidirected)
    {c₀ : Contributor G} (c : TailClass c₀) {k : ComponentKey V} (hk : k ∈ c.1.components) :
    IsClassAtom c₀ k := by
  rcases (c.1.mem_components_iff k).mp hk with ⟨v, hv, rfl⟩ | ⟨γ, hγ, rfl⟩
  · obtain ⟨_, hp⟩ := isAtom_step_of_ne hG c.2 (Ne.symm hv.1)
    exact ⟨_, (hp.trans hv.2.symm).trans (c.1.tail_port v)⟩
  · refine ⟨(mem_cycleFactorsFinset_iff.mp hγ).1, fun x hx ↦ ?_⟩
    have hperm : c.1.perm x = γ x := ((mem_cycleFactorsFinset_iff.mp hγ).2 x hx).symm
    have hnbs : (c.1.step x).headInc ≠ (c.1.step x).tailInc := fun heq ↦ (mem_support.mp hx)
      (by rw [← hperm, c.1.perm_apply, P1Map.headVertex_def, heq,
        ← P1Map.tailVertex_def, c.1.tail_port])
    obtain ⟨_, hp⟩ := isAtom_step_of_ne hG c.2 hnbs
    exact ⟨_, (hp.trans (c.1.perm_apply x).symm).trans hperm⟩
private noncomputable def tailClassToAtoms {G : SignedIncidenceHypergraph V E I}
    {c₀ : Contributor G}
    (c : TailClass c₀) : Finset (ClassAtom c₀) :=
  @Finset.filter (ClassAtom c₀) (fun a ↦ a.1 ∈ c.1.components) (Classical.decPred _) Finset.univ
private theorem mem_tailClassToAtoms {G : SignedIncidenceHypergraph V E I} {c₀ : Contributor G}
    (c : TailClass c₀) (a : ClassAtom c₀) : a ∈ tailClassToAtoms c ↔ a.1 ∈ c.1.components := by
  dsimp only [tailClassToAtoms]
  rw [@Finset.mem_filter (ClassAtom c₀) _ (Classical.decPred _), and_iff_right (mem_univ _)]
private theorem mem_components_atomsToTailClass {G : SignedIncidenceHypergraph V E I}
    (c₀ : Contributor G) (A : Finset (ClassAtom c₀)) (k : ComponentKey V) :
    k ∈ (atomsToTailClass c₀ A).1.components ↔ ∃ a ∈ A, a.1 = k := by
  rw [Contributor.mem_components_iff]; constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨γ, hγ, rfl⟩)
    · by_contra hna; by_cases hcov : atomCov A v
      · obtain ⟨b, hb, hbc⟩ := hcov; rcases hbk : b.1 with u | γ | w <;> rw [hbk] at hbc
        · exact hna ⟨b, hb, hbk.trans (congrArg ComponentKey.loop hbc)⟩
        · exact (mem_support.mp hbc) ((atomsToStep_head_cycle hb hbk hbc).symm.trans
            (hv.2.symm.trans ((atomsToTailClass c₀ A).1.tail_port v)))
        · exact False.elim hbc
      · apply hv.1; change (atomsToStep A v).tailInc = (atomsToStep A v).headInc
        simp [atomsToStep, hcov]
    · obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hγ).1.nonempty_support
      have hx_fix : (atomsToTailClass c₀ A).1.perm x ≠ x :=
        mem_support.mp (mem_cycleFactorsFinset_support_le hγ hx)
      obtain ⟨b, hb, γ', hγb, hxγ'⟩ : ∃ b ∈ A, ∃ γ' : Perm V, b.1 = .cycle γ' ∧ x ∈ γ'.support :=
        by_contra fun hnc ↦ hx_fix (atomsToStep_head_not_cycle hnc)
      have hγ'_in : γ' ∈ (atomsToTailClass c₀ A).1.perm.cycleFactorsFinset :=
        mem_cycleFactorsFinset_iff.mpr
          ⟨(by have h := b.2; rw [hγb] at h; exact h : IsAtomCycle c₀ γ').1,
           fun y hy ↦ (atomsToStep_head_cycle hb hγb hy).symm⟩
      have heq_γ : γ = γ' := by_contra fun hne ↦ (cycleFactorsFinset_pairwise_disjoint _
        hγ hγ'_in hne x).elim (mem_support.mp hx) (mem_support.mp hxγ')
      exact ⟨b, hb, hγb.trans (congrArg ComponentKey.cycle heq_γ.symm)⟩
  · rintro ⟨a, ha, rfl⟩; rcases hk : a.1 with v | γ | w
    · refine Or.inl ⟨v, ⟨fun hbs ↦ ?_, ?_⟩, rfl⟩
      · have hcov : atomCov A v := ⟨a, ha, by rw [hk]⟩
        change (atomsToStep A v).tailInc = (atomsToStep A v).headInc at hbs
        rw [atomsToStep, dite_eq_left hcov] at hbs
        exact (existsUnique_weakOtherInc (c₀.step v).tailInc
          (edgeSize_of_atomCov hcov)).choose_spec.1.1 hbs.symm
      · rw [(atomsToTailClass c₀ A).1.tail_port v]; change _ = (atomsToStep A v).headVertex
        rw [P1Map.headVertex_def, atomsToStep, dite_eq_left ⟨a, ha, by rw [hk]⟩]
        exact ((by have h := a.2; rw [hk] at h; exact h : IsAtomLoop c₀ v).choose_spec).symm
    · exact Or.inr ⟨γ, mem_cycleFactorsFinset_iff.mpr
        ⟨(by have h := a.2; rw [hk] at h; exact h : IsAtomCycle c₀ γ).1,
          fun y hy ↦ (atomsToStep_head_cycle ha hk hy).symm⟩, rfl⟩
    · have hf := a.2; rw [hk] at hf; exact False.elim hf
/-- Partial order on `TailClass c₀` given by `c₁.1.components ⊆ c₂.1.components`. -/
@[instance_reducible] noncomputable def tailClassPartialOrder {G : SignedIncidenceHypergraph V E I}
    (hG : G.IsWeakBidirected) (c₀ : Contributor G) : PartialOrder (TailClass c₀) where
  le c₁ c₂ := c₁.1.components ⊆ c₂.1.components
  le_refl _ := Finset.Subset.rfl; le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁₂ h₂₁ := TailClass.eq_of_components_eq hG (Finset.Subset.antisymm h₁₂ h₂₁)
/-- Order isomorphism `TailClass c₀ ≃o Finset (ClassAtom c₀)` for weakly bidirected `G`. -/
noncomputable def tailClassOrderIso {G : SignedIncidenceHypergraph V E I} (hG : G.IsWeakBidirected)
    (c₀ : Contributor G) : @OrderIso (TailClass c₀) (Finset (ClassAtom c₀))
      (tailClassPartialOrder hG c₀).toLE inferInstance where
  toFun := tailClassToAtoms; invFun := atomsToTailClass c₀
  left_inv c := TailClass.eq_of_components_eq hG <| by
    ext k; rw [mem_components_atomsToTailClass]
    exact ⟨fun ⟨a, ha, hak⟩ ↦ hak ▸ (mem_tailClassToAtoms c a).mp ha,
      fun hk ↦ ⟨⟨k, mem_components_isClassAtom hG c hk⟩, (mem_tailClassToAtoms c _).mpr hk, rfl⟩⟩
  right_inv A := by
    ext a; rw [mem_tailClassToAtoms, mem_components_atomsToTailClass]
    exact ⟨fun ⟨b, hb, hba⟩ ↦ Subtype.ext hba ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  map_rel_iff' {c₁ c₂} := ⟨fun h k hk ↦ (mem_tailClassToAtoms c₂ ⟨k, _⟩).mp
      (h ((mem_tailClassToAtoms c₁ ⟨k, mem_components_isClassAtom hG c₁ hk⟩).mpr hk)),
    fun h a ha ↦ (mem_tailClassToAtoms c₂ a).mpr (h ((mem_tailClassToAtoms c₁ a).mp ha))⟩
/-- **Boolean Lattice Theorem**: every tail-equivalence class `TailClass c₀` of a weakly
bidirected hypergraph carries a `BooleanAlgebra` ordered by circle containment. -/
@[instance_reducible] noncomputable def tailClassBooleanAlgebra
    {G : SignedIncidenceHypergraph V E I}
    (hG : G.IsWeakBidirected) (c₀ : Contributor G) : BooleanAlgebra (TailClass c₀) :=
  let e := (tailClassOrderIso hG c₀).toEquiv
  let _ : Max (TailClass c₀) := Equiv.max e; let _ : Min (TailClass c₀) := Equiv.min e
  let _ : PartialOrder (TailClass c₀) := tailClassPartialOrder hG c₀
  let _ : Top (TailClass c₀) := Equiv.top e; let _ : Bot (TailClass c₀) := Equiv.bot e
  let _ : Compl (TailClass c₀) := Equiv.compl e; let _ : SDiff (TailClass c₀) := Equiv.sdiff e
  let _ : HImp (TailClass c₀) := Equiv.himp e
  e.injective.booleanAlgebra e (fun {_ _} ↦ (tailClassOrderIso hG c₀).map_rel_iff)
    (fun {_ _} ↦ (tailClassOrderIso hG c₀).lt_iff_lt) (fun _ _ ↦ e.apply_symm_apply _)
    (fun _ _ ↦ e.apply_symm_apply _) (e.apply_symm_apply _) (e.apply_symm_apply _)
    (fun _ ↦ e.apply_symm_apply _) (fun _ _ ↦ e.apply_symm_apply _) (fun _ _ ↦ e.apply_symm_apply _)
/-- Compatibility of `tailClassBooleanAlgebra` with circle containment. -/
theorem tailClass_le_iff_components_subset {G : SignedIncidenceHypergraph V E I}
    (hG : G.IsWeakBidirected)
    (c₀ : Contributor G) (c₁ c₂ : TailClass c₀) :
    @LE.le (TailClass c₀) (tailClassBooleanAlgebra hG c₀).toLE c₁ c₂ ↔
      c₁.1.components ⊆ c₂.1.components := by rfl
/-- Specialization of `tailClassOrderIso` to bidirected graphs (`G.IsBidirected`). -/
noncomputable def tailClassOrderIso_bidirected {G : SignedIncidenceHypergraph V E I}
    (hG : G.IsBidirected) (c₀ : Contributor G) : @OrderIso (TailClass c₀)
      (Finset (ClassAtom c₀)) (tailClassPartialOrder hG.isWeakBidirected c₀).toLE inferInstance :=
  tailClassOrderIso hG.isWeakBidirected c₀
/-- Specialization of `tailClassBooleanAlgebra` to bidirected graphs (`G.IsBidirected`). -/
@[instance_reducible] noncomputable def tailClassBooleanAlgebra_bidirected
    {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected) (c₀ : Contributor G) :
    BooleanAlgebra (TailClass c₀) := tailClassBooleanAlgebra hG.isWeakBidirected c₀
end AtomBijection
end BooleanLattice

/-! ### $k$-Arborescences Theorem -/
section KArborescences
private theorem iterate_mod_eq {α : Type*} (f : α → α) {u : α} {d : ℕ} (hd : f^[d] u = u)
    (m : ℕ) : f^[m] u = f^[m % d] u := by
  have h : ∀ q r, f^[q * d + r] u = f^[r] u := fun q r ↦ by
    induction q with | zero => simp | succ q ih =>
      rw [Nat.succ_mul, add_right_comm, iterate_add_apply, hd, ih]
  conv_lhs => rw [← Nat.div_add_mod' m d]; exact h (m / d) (m % d)

/-- Unpacked functional target `G.port (G.otherInc hG (c.step v).tailInc)` at `v ∉ S.rowSet`. -/
noncomputable def ReducedContributor.unpackTarget [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected) {S : MinorSpec V}
    (c : ReducedContributor G S) (v : {v : V // v ∉ S.rowSet}) : V :=
  G.port (G.otherInc hG (c.step v).tailInc)
/-- Unfolding lemma for `ReducedContributor.unpackTarget`. -/
theorem ReducedContributor.unpackTarget_def [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected) {S : MinorSpec V}
    (c : ReducedContributor G S) (v : {v : V // v ∉ S.rowSet}) :
    c.unpackTarget hG v = G.port (G.otherInc hG (c.step v).tailInc) := by rfl
/-- Totalized functional step on `V` fixing `R` and unpacking outside `R`. -/
noncomputable def unpackedStep [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (hG : G.IsBidirected) (R : Finset V)
    (tailInc : {v : V // v ∉ R} → I) (v : V) : V :=
  if hv : v ∈ R then v else G.port (G.otherInc hG (tailInc ⟨v, hv⟩))
/-- Equivalence between reaching `R` and having no directed cycle outside `R`. -/
theorem hits_root_iff_no_cycle [Finite V] (R : Finset V) (f : V → V) :
    (∀ v : V, ∃ n : ℕ, f^[n] v ∈ R) ↔
      ∀ (v : V) (n : ℕ), 0 < n → (∀ k < n, f^[k] v ∉ R) → f^[n] v ≠ v := by
  let _ := Fintype.ofFinite V
  refine ⟨fun hh v n hn hnot hcyc ↦ ?_, fun hno v ↦ by_contra fun hnh ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hh v; exact hnot _ (Nat.mod_lt m hn) (iterate_mod_eq f hcyc m ▸ hm)
  · push Not at hnh
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card V + 1) ↦ f^[k.1] v) (by simp)
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this b a hab.symm heq.symm
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hab.symm))
    exact hno (f^[a.1] v) (b.1 - a.1) (by omega)
      (fun k _ ↦ by rw [← iterate_add_apply]; exact hnh _)
      (by rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, heq])

/-- An `R`-rooted $k$-arborescence (`k = R.card`) unpacked from tail incidences outside `R`. -/
@[ext] structure UnpackedForest [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (hG : G.IsBidirected) (R : Finset V) where
  /-- Tail incidence assigned at each non-root vertex `v ∉ R`. -/ tailInc : {v : V // v ∉ R} → I
  /-- Each assigned tail incidence attaches to `v.1`. -/ tail_port : ∀ v, G.port (tailInc v) = v.1
  /-- Every vertex eventually reaches `R` under `unpackedStep`. -/
  hits_root : ∀ v : V, ∃ n : ℕ, (unpackedStep G hG R tailInc)^[n] v ∈ R

namespace UnpackedForest
variable [Fintype I] [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I}
  {hG : G.IsBidirected} {R : Finset V}
/-- Functional transition `v ↦ G.port (G.otherInc hG (F.tailInc v))` outside `R`, fixing `R`. -/
noncomputable def next (F : UnpackedForest G hG R) (v : V) : V := unpackedStep G hG R F.tailInc v
/-- `F.next v = v` when `v ∈ R`. -/
@[simp, grind =] theorem next_of_mem (F : UnpackedForest G hG R) {v : V} (hv : v ∈ R) :
    F.next v = v := dite_eq_left hv
/-- `F.next v` equals `G.port (G.otherInc hG (F.tailInc ⟨v, hv⟩))` when `v ∉ R`. -/
@[simp, grind =] theorem next_of_notMem (F : UnpackedForest G hG R) {v : V} (hv : v ∉ R) :
    F.next v = G.port (G.otherInc hG (F.tailInc ⟨v, hv⟩)) := dite_eq_right hv
/-- Distance (step count) from `v` to its unique root in `R`. -/
noncomputable def rootDist (F : UnpackedForest G hG R) (v : V) : ℕ :=
  @Nat.find _ (Classical.decPred _) (F.hits_root v)
/-- `F.rootDist v = 0` iff `v ∈ R`. -/
theorem rootDist_eq_zero_iff (F : UnpackedForest G hG R) (v : V) : F.rootDist v = 0 ↔ v ∈ R :=
  ⟨fun h ↦ by have hs := @Nat.find_spec _ (Classical.decPred _) (F.hits_root v)
              change F.next^[F.rootDist v] v ∈ R at hs; rwa [h] at hs,
   fun hv ↦ Nat.eq_zero_of_le_zero (@Nat.find_min' _ (Classical.decPred _) (F.hits_root v) 0 hv)⟩
/-- Outside `R`, `F.rootDist` drops by `1` along `F.next`. -/
theorem rootDist_next (F : UnpackedForest G hG R) {v : V} (hv : v ∉ R) :
    F.rootDist v = F.rootDist (F.next v) + 1 := by
  have hne : F.rootDist v ≠ 0 := (F.rootDist_eq_zero_iff v).not.mpr hv
  have hle : F.rootDist (F.next v) ≤ F.rootDist v - 1 := @Nat.find_min' _ (Classical.decPred _)
    (F.hits_root (F.next v)) _ (by
      change F.next^[F.rootDist v - 1] (F.next v) ∈ R
      rw [← iterate_succ_apply, show (F.rootDist v - 1).succ = F.rootDist v by omega]
      exact @Nat.find_spec _ (Classical.decPred _) (F.hits_root v))
  have hge : F.rootDist v ≤ F.rootDist (F.next v) + 1 := @Nat.find_min' _ (Classical.decPred _)
    (F.hits_root v) _ (by
      change F.next^[F.rootDist (F.next v) + 1] v ∈ R
      rw [iterate_succ_apply]; exact @Nat.find_spec _ (Classical.decPred _) (F.hits_root _))
  omega
/-- Unique root in `R` reached by following `F.next` from `v`. -/
noncomputable def root (F : UnpackedForest G hG R) (v : V) : V := F.next^[F.rootDist v] v
/-- `F.root v` lies in `R`. -/
theorem root_mem (F : UnpackedForest G hG R) (v : V) : F.root v ∈ R :=
  @Nat.find_spec _ (Classical.decPred _) (F.hits_root v)
/-- `F.root v = v` for `v ∈ R`. -/
theorem root_of_mem (F : UnpackedForest G hG R) {v : V} (hv : v ∈ R) : F.root v = v := by
  rw [root, (F.rootDist_eq_zero_iff v).mpr hv]; rfl
/-- `F.root` is invariant under `F.next`. -/
theorem root_next (F : UnpackedForest G hG R) (v : V) : F.root (F.next v) = F.root v := by
  by_cases hv : v ∈ R; · rw [F.next_of_mem hv]
  · rw [root, root, F.rootDist_next hv, iterate_succ_apply]
private theorem root_iter (F : UnpackedForest G hG R) (j : ℕ) (w : V) :
    F.root (F.next^[j] w) = F.root w := by
  induction j with | zero => rfl | succ j ih => rw [iterate_succ_apply', F.root_next, ih]
private theorem rootDist_iter (F : UnpackedForest G hG R) {w : V} {j : ℕ}
    (hj : j ≤ F.rootDist w) : F.rootDist (F.next^[j] w) + j = F.rootDist w := by
  induction j with | zero => simp | succ j ih =>
    have hlt : j < F.rootDist w := by omega
    have hnm : F.next^[j] w ∉ R := @Nat.find_min _ (Classical.decPred _) (F.hits_root w) j hlt
    rw [iterate_succ_apply']; have := F.rootDist_next hnm; have := ih hlt.le; omega
/-- Connected component of vertices in `F` draining into root `r`. -/
@[ext] structure RootComponent (F : UnpackedForest G hG R) (r : V) where
  /-- Underlying vertex in `V`. -/ val : V
  /-- Witness that `F.root val = r`. -/ root_eq : F.root val = r
/-- Directed quiver on `F.RootComponent r` with parent-to-child arrows `F.next b = a`. -/
instance RootComponent.instQuiver (F : UnpackedForest G hG R) (r : V) :
    Quiver.{0} (F.RootComponent r) :=
  ⟨fun a b ↦ PLift (∃ _ : b.val ∉ R, F.next b.val = a.val)⟩
/-- Every root component `F.RootComponent r` (`r ∈ R`) realizes a `Quiver.Arborescence`. -/
@[instance_reducible] noncomputable def componentArborescence (F : UnpackedForest G hG R)
    {r : V} (hr : r ∈ R) : Quiver.Arborescence (F.RootComponent r) :=
  Quiver.arborescenceMk ⟨r, F.root_of_mem hr⟩ (fun b ↦ F.rootDist b.val)
    (fun _ _ ⟨⟨hb, hn⟩⟩ ↦ by rw [← hn, F.rootDist_next hb]; omega)
    (fun _ _ _ ⟨⟨_, h1⟩⟩ ⟨⟨_, h2⟩⟩ ↦ by
      cases RootComponent.ext (h1.symm.trans h2); exact ⟨rfl, .rfl⟩)
    (fun b ↦ if hb : b.val ∈ R then
      Or.inl (RootComponent.ext ((F.root_of_mem hb).symm.trans b.root_eq))
      else Or.inr ⟨⟨F.next b.val, (F.root_next b.val).trans b.root_eq⟩, ⟨⟨⟨hb, rfl⟩⟩⟩⟩)
/-- Vertices along the open path of `F` starting at `w` prior to hitting `R`. -/
noncomputable def pathVerts (F : UnpackedForest G hG R) (w : V) : Finset V :=
  (Finset.range (F.rootDist w)).image fun j ↦ F.next^[j] w
/-- Membership characterization for `F.pathVerts w`. -/
theorem mem_pathVerts (F : UnpackedForest G hG R) (w x : V) :
    x ∈ F.pathVerts w ↔ ∃ j < F.rootDist w, F.next^[j] w = x := by simp [pathVerts]
/-- Every vertex in `F.pathVerts w` lies outside `R`. -/
theorem notMem_of_mem_pathVerts (F : UnpackedForest G hG R) {w x : V} (hx : x ∈ F.pathVerts w) :
    x ∉ R := by
  obtain ⟨j, hj, rfl⟩ := (F.mem_pathVerts w x).mp hx
  exact @Nat.find_min _ (Classical.decPred _) (F.hits_root w) j hj
/-- Path compatibility of `F : UnpackedForest G hG S.rowSet` with an arbitrary minor spec `S`. -/
def IsPathCompatible {S : MinorSpec V} (F : UnpackedForest G hG S.rowSet) : Prop :=
  ((S.colSet \ S.rowSet : Finset V) : Set V).PairwiseDisjoint F.pathVerts ∧
    (∀ w ∈ S.colSet \ S.rowSet, F.root w ∈ S.rowSet \ S.colSet) ∧
    ((S.colSet \ S.rowSet : Finset V) : Set V).InjOn F.root
end UnpackedForest

/-- Quiver on `V` induced by `unpackedStep` outside `R`. -/
@[instance_reducible] def unpackedQuiver [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (hG : G.IsBidirected) (R : Finset V)
    (tailInc : {v : V // v ∉ R} → I) : Quiver.{0} V :=
  ⟨fun a b ↦ PLift (∃ _ : b ∉ R, unpackedStep G hG R tailInc b = a)⟩
/-- Acyclicity outside `R` is equivalent to every vertex having a directed path from `R`. -/
theorem hits_root_iff_forall_exists_root_path [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (hG : G.IsBidirected) (R : Finset V)
    (tailInc : {v : V // v ∉ R} → I) :
    (∀ v : V, ∃ n : ℕ, (unpackedStep G hG R tailInc)^[n] v ∈ R) ↔
      ∀ v : V, ∃ r ∈ R, Nonempty (@Quiver.Path V (unpackedQuiver G hG R tailInc) r v) := by
  let _ := unpackedQuiver G hG R tailInc; refine ⟨fun hhits v ↦ ?_, fun hpath v ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hhits v
    induction n generalizing v with | zero => exact ⟨v, hn, ⟨.nil⟩⟩ | succ n ih =>
      by_cases hv : v ∈ R; · exact ⟨v, hv, ⟨.nil⟩⟩
      · obtain ⟨r, hr, ⟨p⟩⟩ := ih _ (by simpa [iterate_succ_apply] using hn)
        exact ⟨r, hr, ⟨p.cons ⟨⟨hv, rfl⟩⟩⟩⟩
  · obtain ⟨r, hr, ⟨p⟩⟩ := hpath v
    suffices ∀ {a b : V} (q : Quiver.Path a b), a ∈ R →
        ∃ n : ℕ, (unpackedStep G hG R tailInc)^[n] b ∈ R from this p hr
    intro a b q ha; induction q with | nil => exact ⟨0, ha⟩ | @cons _ _ _ e ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by rwa [iterate_succ_apply, e.down.2]⟩

section SingletonToForest
private noncomputable def mkReducedOfHeadInj [Finite V] [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (step : {v : V // v ∉ S.rowSet} →
      G.P1Map)
    (ht : ∀ v, (step v).tailVertex = v.1) (hh : ∀ v, (step v).headVertex ∉ S.colSet)
    (hi : Function.Injective fun v ↦ (step v).headVertex) : ReducedContributor G S :=
  let _ := Fintype.ofFinite V
  ⟨step, ht, hh, (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦ hi (congrArg
    Subtype.val h), by rw [Fintype.card_subtype_compl (p := fun v ↦ v ∈ S.rowSet),
      Fintype.card_subtype_compl (p := fun w ↦ w ∈ S.colSet),
      Fintype.card_coe, Fintype.card_coe, S.rowSet_card, S.colSet_card]⟩⟩
private theorem step_eq_of_subsingleton_tail [Finite V] [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {c : ReducedContributor G S}
    (hc : Subsingleton {c' : ReducedContributor G S // c'.TailEquiv c})
    (step : {v : V // v ∉ S.rowSet} → G.P1Map) (ht : ∀ v, (step v).tailInc = (c.step v).tailInc)
    (hh : ∀ v, (step v).headVertex ∉ S.colSet)
    (hi : Function.Injective fun v ↦ (step v).headVertex) (v) : step v = c.step v := by
  let c' := mkReducedOfHeadInj step
    (fun u ↦ by rw [P1Map.tailVertex_def, ht u, ← P1Map.tailVertex_def, c.tail_port]) hh hi
  exact congrArg (fun z ↦ z.1.step v) (Subsingleton.elim
    (⟨c', ht⟩ : {c' : ReducedContributor G S // c'.TailEquiv c}) ⟨c, fun _ ↦ rfl⟩)
private theorem unreducedPerm_eq_self_of_isBackstep [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
    {v : {v : V // v ∉ S.rowSet}} (hbs : (c.step v).IsBackstep) : c.unreducedPerm v.1 = v.1 := by
  rw [c.unreducedPerm_apply_of_notMem v.2, P1Map.headVertex_def,
    ← P1Map.isBackstep_iff.mp hbs, ← P1Map.tailVertex_def, c.tail_port]
private theorem unreducedPerm_eq_unpackedStep [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected) {S : MinorSpec V}
    (c : ReducedContributor G S) {v : {v : V // v ∉ S.rowSet}} (hnbs : ¬ (c.step v).IsBackstep) :
    c.unreducedPerm v.1 = unpackedStep G hG S.rowSet (fun u ↦ (c.step u).tailInc) v.1 := by
  rw [c.unreducedPerm_apply_of_notMem v.2, P1Map.headVertex_def, unpackedStep, dite_eq_right v.2]
  rcases G.eq_or_eq_otherInc hG (c.step v).attach_eq.symm with h | h
  exacts [False.elim (hnbs h.symm), by rw [h]]
/-- A reduced contributor with a singleton tail-equivalence class has no loops. -/
theorem ReducedContributor.no_loop_of_subsingleton_tailClass [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {c : ReducedContributor G S}
    (hc : Subsingleton {c' : ReducedContributor G S // c'.TailEquiv c})
    (v : {v : V // v ∉ S.rowSet}) : ¬ (c.step v).IsLoop := fun hl ↦ by
  classical
  let s u := if u = v then ⟨(c.step v).tailInc, (c.step v).tailInc, rfl⟩ else c.step u
  have hh u : (s u).headVertex = (c.step u).headVertex := by
    dsimp [s]; split_ifs with h; exacts [h ▸ hl.2, rfl]
  let c' : ReducedContributor G S := ⟨s, fun u ↦ by
      dsimp [s]; split_ifs with h; exacts [h ▸ c.tail_port v, c.tail_port u],
    fun u ↦ hh u ▸ c.head_notMem u, by
      rw [show (fun u ↦ (⟨(s u).headVertex, hh u ▸ c.head_notMem u⟩ : {w // w ∉ S.colSet})) =
        fun u ↦ ⟨(c.step u).headVertex, c.head_notMem u⟩ from funext fun u ↦ Subtype.ext (hh u)]
      exact c.bijective_head⟩
  have heq := congrArg (fun x ↦ (x.1.step v).headInc) (Subsingleton.elim
    (⟨c', fun u ↦ by dsimp [c', s]; split_ifs with h; exacts [h ▸ rfl, rfl]⟩ :
      {c' : ReducedContributor G S // c'.TailEquiv c}) ⟨c, fun _ ↦ rfl⟩)
  change (s v).headInc = (c.step v).headInc at heq
  simp only [s, ↓reduceIte] at heq; exact hl.1 heq
/-- A reduced contributor with a singleton tail-equivalence class has no closed cycles. -/
theorem ReducedContributor.cycleKeys_eq_empty_of_subsingleton_tailClass [Fintype V]
    [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
      {c : ReducedContributor G S}
    (hc : Subsingleton {c' : ReducedContributor G S // c'.TailEquiv c}) : c.cycleKeys = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro k hk
  obtain ⟨γ, hγm, _⟩ := mem_image.mp hk; obtain ⟨hγ, hsub⟩ := mem_filter.mp hγm
  obtain ⟨hcyc, hag⟩ := mem_cycleFactorsFinset_iff.mp hγ; obtain ⟨x, hx⟩ := hcyc.nonempty_support
  have hs z : z ∈ γ.support ↔ γ.symm z ∈ γ.support := by
    rw [mem_support, mem_support, ne_eq, ne_eq, Equiv.apply_symm_apply]
    exact not_congr (Equiv.eq_symm_apply γ).symm
  let φ (u : {v : V // v ∉ S.rowSet}) :=
    if hu : u.1 ∈ γ.support then ⟨γ.symm u.1, hsub _ ((hs _).mp hu)⟩ else u
  have hφ : Function.Injective φ := fun u₁ u₂ h ↦ Subtype.ext <| by
    dsimp [φ] at h; split_ifs at h with h1 h2 h2
    exacts [γ.symm.injective (congrArg Subtype.val h),
      False.elim (h2 ((congrArg Subtype.val h).symm ▸ (hs _).mp h1)),
      False.elim (h1 ((congrArg Subtype.val h) ▸ (hs _).mp h2)), congrArg Subtype.val h]
  let s u := if u.1 ∈ γ.support then ⟨(c.step u).tailInc, (c.step u).tailInc, rfl⟩ else c.step u
  have hh u : (s u).headVertex = (c.step (φ u)).headVertex := by
    dsimp [s, φ]; split_ifs with hu
    · rw [P1Map.headVertex_def, ← P1Map.tailVertex_def, c.tail_port,
        ← c.unreducedPerm_apply_of_notMem (hsub _ ((hs _).mp hu)),
        ← hag _ ((hs _).mp hu), Equiv.apply_symm_apply]
    · rfl
  have hst := congrArg P1Map.headVertex (step_eq_of_subsingleton_tail hc s
    (fun u ↦ by dsimp [s]; split_ifs <;> rfl) (fun u ↦ hh u ▸ c.head_notMem (φ u))
    (fun u₁ u₂ hv ↦
      hφ (c.headEquiv.injective (Subtype.ext ((hh u₁).symm.trans (hv.trans (hh u₂))))))
    ⟨x, hsub x hx⟩)
  dsimp [s] at hst; simp only [hx, ↓reduceIte] at hst
  exact (mem_support.mp hx) ((hag x hx).trans <| by
    rw [c.unreducedPerm_apply_of_notMem (hsub x hx)]; exact hst.symm.trans (c.tail_port _))
/-- A reduced contributor with a singleton tail class has an acyclic unpacking outside `S.rowSet`.
-/
theorem ReducedContributor.unpack_hits_root_of_subsingleton_tailClass [Finite V] [DecidableEq V]
    [Fintype I] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected)
    {S : MinorSpec V} {c : ReducedContributor G S}
    (hc : Subsingleton {c' : ReducedContributor G S // c'.TailEquiv c}) :
    ∀ v : V, ∃ n : ℕ, (unpackedStep G hG S.rowSet (fun u ↦ (c.step u).tailInc))^[n] v ∈
      S.rowSet := by
  let _ := Fintype.ofFinite V; let f := unpackedStep G hG S.rowSet (fun u ↦ (c.step u).tailInc)
  rw [hits_root_iff_no_cycle]; intro u d hd hnd hcd
  let C : Finset V := (Finset.range d).image fun k ↦ f^[k] u
  have hCr : ∀ x ∈ C, x ∉ S.rowSet := fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx; exact hnd k (mem_range.mp hk)
  have hfC : ∀ x ∈ C, f x ∈ C := fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [← iterate_succ_apply' f k u, iterate_mod_eq f hcd (k + 1)]
    exact mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt _ hd), rfl⟩
  have hinv : ∀ x ∈ C, f^[d - 1] (f x) = x := fun x hx ↦ by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    rw [← iterate_succ_apply f, Nat.succ_eq_add_one, Nat.sub_add_cancel hd,
      ← iterate_add_apply, add_comm d k, iterate_add_apply, hcd]
  have hfi : Set.InjOn f C := fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [← hinv x₁ hx₁, ← hinv x₂ hx₂, heq]
  by_cases hbs : ∀ x ∈ C, ∃ hx : x ∉ S.rowSet, (c.step ⟨x, hx⟩).IsBackstep
  · let s (w : {v : V // v ∉ S.rowSet}) := if w.1 ∈ C then
      ⟨(c.step w).tailInc, G.otherInc hG (c.step w).tailInc, (G.attach_otherInc hG _).symm⟩
      else c.step w
    have hh w : (s w).headVertex = if w.1 ∈ C then f w.1 else (c.step w).headVertex := by
      dsimp [s]; split_ifs with hw
      · rw [P1Map.headVertex_def]; dsimp [f, unpackedStep]; rw [dite_eq_right w.2]
      · rfl
    have hnC (w : {v : V // v ∉ S.rowSet}) (hw : w.1 ∉ C) :
        (c.step w).headVertex ∉ C := fun hm ↦ by
      have h1 : c.unreducedPerm (c.step w).headVertex = c.unreducedPerm w.1 := by
        rw [c.unreducedPerm_apply_of_notMem w.2]
        exact unreducedPerm_eq_self_of_isBackstep c (hbs _ hm).2
      exact hw (c.unreducedPerm.injective h1 ▸ hm)
    have huC : u ∈ C := mem_image.mpr ⟨0, mem_range.mpr hd, rfl⟩
    obtain ⟨hur, hb0⟩ := hbs u huC
    have hst := congrArg P1Map.headInc (step_eq_of_subsingleton_tail hc s
      (fun w ↦ by dsimp [s]; split_ifs <;> rfl)
      (fun w ↦ by rw [hh w]; split_ifs with hw
                  · obtain ⟨_, hb⟩ := hbs _ (hfC _ hw); have h0 := c.head_notMem ⟨_, ‹_›⟩
                    rwa [P1Map.headVertex_def, ← P1Map.isBackstep_iff.mp hb,
                      ← P1Map.tailVertex_def, c.tail_port] at h0
                  · exact c.head_notMem w)
      (fun w₁ w₂ hv ↦ Subtype.ext <| by
        dsimp only at hv; rw [hh w₁, hh w₂] at hv; split_ifs at hv with hw₁ hw₂ hw₂
        exacts [hfi hw₁ hw₂ hv, False.elim (hnC w₂ hw₂ (hv ▸ hfC _ hw₁)),
          False.elim (hnC w₁ hw₁ (hv.symm ▸ hfC _ hw₂)),
          congrArg Subtype.val (c.headEquiv.injective (Subtype.ext hv))]) ⟨u, hur⟩)
    dsimp [s] at hst; simp only [huC, ↓reduceIte] at hst
    exact G.otherInc_ne hG _ (hst.trans hb0.symm)
  · push Not at hbs; obtain ⟨x₀, hx₀, hn₀⟩ := hbs; obtain ⟨k₀, _, rfl⟩ := mem_image.mp hx₀
    have hxC m : f^[m] (f^[k₀] u) ∈ C := by
      rw [← iterate_add_apply, iterate_mod_eq f hcd (m + k₀)]
      exact mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt _ hd), rfl⟩
    have hind m : ∃ hx : f^[m] (f^[k₀] u) ∉ S.rowSet, ¬ (c.step ⟨_, hx⟩).IsBackstep ∧
        (c.unreducedPerm ^ m) (f^[k₀] u) = f^[m] (f^[k₀] u) := by
      induction m with
      | zero => exact ⟨hCr _ (hxC 0), hn₀ (hCr _ (hxC 0)), rfl⟩
      | succ m ih =>
        obtain ⟨hxm, hnb, hpm⟩ := ih; have hxs := hCr _ (hxC (m + 1))
        have hsm := (unreducedPerm_eq_unpackedStep hG c hnb).trans
          (iterate_succ_apply' f m (f^[k₀] u)).symm
        refine ⟨hxs, fun hb ↦ c.no_loop_of_subsingleton_tailClass hc ⟨_, hxm⟩ ⟨hnb, ?_⟩,
          by rw [pow_succ', Perm.mul_apply, hpm, hsm]⟩
        rw [c.tail_port, ← c.unreducedPerm_apply_of_notMem hxm, hsm]
        exact c.unreducedPerm.injective (hsm.trans (unreducedPerm_eq_self_of_isBackstep c hb).symm)
    have hfix : c.unreducedPerm (f^[k₀] u) ≠ f^[k₀] u := fun h ↦
      c.no_loop_of_subsingleton_tailClass hc ⟨_, (hind 0).1⟩ ⟨(hind 0).2.1, by
        rw [c.tail_port, ← c.unreducedPerm_apply_of_notMem (hind 0).1]; exact h.symm⟩
    have hmem : ComponentKey.cycle (c.unreducedPerm.cycleOf (f^[k₀] u)) ∈ c.cycleKeys :=
      mem_image.mpr ⟨_, mem_filter.mpr ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr
        (mem_support.mpr hfix), fun z hz ↦ by
          obtain ⟨m, hm⟩ := ((mem_support_cycleOf_iff' hfix).mp hz).exists_nat_pow_eq
          rw [← hm, (hind m).2.2]; exact hCr _ (hxC m)⟩, rfl⟩
    rw [c.cycleKeys_eq_empty_of_subsingleton_tailClass hc] at hmem; exact notMem_empty _ hmem
/-- Canonical unpacking of a singleton-tail-class reduced contributor to an `UnpackedForest`. -/
noncomputable def ReducedContributor.toUnpackedForest [Finite V] [DecidableEq V] [Fintype I]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected) {S : MinorSpec V}
    (c : ReducedContributor G S)
    (hc : Subsingleton {c' : ReducedContributor G S // c'.TailEquiv c}) :
    UnpackedForest G hG S.rowSet :=
  ⟨fun v ↦ (c.step v).tailInc, c.tail_port, c.unpack_hits_root_of_subsingleton_tailClass hG hc⟩
private theorem not_isBackstep_pow_of_sdiff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) {w : V} (hw : w ∈ S.colSet \ S.rowSet)
    {j : ℕ} (hj : (c.unreducedPerm ^ j) w ∉ S.rowSet) :
    ¬ (c.step ⟨(c.unreducedPerm ^ j) w, hj⟩).IsBackstep := fun hbs ↦ by
  have hp := unreducedPerm_eq_self_of_isBackstep c hbs
  rw [← Perm.mul_apply, ← (Commute.pow_self c.unreducedPerm j).eq, Perm.mul_apply] at hp
  exact (mem_sdiff.mp hw).2 ((c.unreducedPerm_mem_colSet_iff w).mp
    (((c.unreducedPerm ^ j).injective hp).symm ▸ (mem_sdiff.mp hw).1))
private theorem next_eq_unreducedPerm [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {hG : G.IsBidirected} {S : MinorSpec V}
    (c : ReducedContributor G S) (F : UnpackedForest G hG S.rowSet)
    (htc : ∀ u, F.tailInc u = (c.step u).tailInc) {x : V} (hx : x ∉ S.rowSet)
    (hnbs : ¬ (c.step ⟨x, hx⟩).IsBackstep) : F.next x = c.unreducedPerm x := by
  rw [unreducedPerm_eq_unpackedStep hG c hnbs]; dsimp [UnpackedForest.next, unpackedStep]
  rw [dite_eq_right hx, dite_eq_right hx, htc]
private theorem next_iter_eq_pow_of_perm [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {hG : G.IsBidirected} {S : MinorSpec V}
    (c : ReducedContributor G S) (F : UnpackedForest G hG S.rowSet)
    (htc : ∀ u, F.tailInc u = (c.step u).tailInc) {w : V} (hw : w ∈ S.colSet \ S.rowSet)
    (n : ℕ) (hnot : ∀ i < n, (c.unreducedPerm ^ i) w ∉ S.rowSet) :
    (∀ i < n, F.next^[i] w ∉ S.rowSet) ∧ F.next^[n] w = (c.unreducedPerm ^ n) w := by
  induction n with | zero => exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), rfl⟩ | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi ↦ hnot i (Nat.lt_succ_of_lt hi)
    have hn := hnot n (Nat.lt_succ_self n)
    refine ⟨fun i hi ↦ ?_, by rw [iterate_succ_apply', ih2, next_eq_unreducedPerm c F htc hn
      (not_isBackstep_pow_of_sdiff c hw hn), ← Perm.mul_apply, ← pow_succ']⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h; exacts [ih2 ▸ hn, ih1 i h]
private theorem next_iter_eq_pow_of_rootDist [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {hG : G.IsBidirected} {S : MinorSpec V}
    (c : ReducedContributor G S) (F : UnpackedForest G hG S.rowSet)
    (htc : ∀ u, F.tailInc u = (c.step u).tailInc) {w : V} (hw : w ∈ S.colSet \ S.rowSet)
    {n : ℕ} (hn : n ≤ F.rootDist w) : F.next^[n] w = (c.unreducedPerm ^ n) w := by
  induction n with | zero => rfl | succ n ih =>
    have hnr := @Nat.find_min _ (Classical.decPred _) (F.hits_root w) n hn
    have hnr' : (c.unreducedPerm ^ n) w ∉ S.rowSet := ih (Nat.le_of_succ_le hn) ▸ hnr
    rw [iterate_succ_apply', ih (Nat.le_of_succ_le hn), next_eq_unreducedPerm c F htc hnr'
      (not_isBackstep_pow_of_sdiff c hw hnr'), ← Perm.mul_apply, ← pow_succ']
/-- Uniqueness of reduced contributors sharing `tailInc` once `hits_root` holds. -/
theorem ReducedContributor.eq_of_tailEquiv_of_hits_root [Finite V] [DecidableEq V] [Fintype I]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected) {S : MinorSpec V}
    {c₁ c₂ : ReducedContributor G S} (htail : c₁.TailEquiv c₂)
    (hhits : ∀ v : V, ∃ n : ℕ,
      (unpackedStep G hG S.rowSet (fun u ↦ (c₁.step u).tailInc))^[n] v ∈ S.rowSet) :
    c₁ = c₂ := by
  classical
  let _ := Fintype.ofFinite V
  let F : UnpackedForest G hG S.rowSet := ⟨fun u ↦ (c₁.step u).tailInc, c₁.tail_port, hhits⟩
  have hchar (c : ReducedContributor G S) (htc : c.TailEquiv c₁) (v : {v : V // v ∉ S.rowSet}) :
      ¬ (c.step v).IsBackstep ↔ ∃ w ∈ S.colSet \ S.rowSet, v.1 ∈ F.pathVerts w := by
    have htc' : ∀ u, F.tailInc u = (c.step u).tailInc := fun u ↦ (htc u).symm
    refine ⟨fun hnbs ↦ ?_, fun ⟨w, hw, hv⟩ ↦ ?_⟩
    · by_cases hex : ∃ n : ℕ, (c.unreducedPerm⁻¹ ^ n) v.1 ∈ S.rowSet
      · let k := @Nat.find _ (Classical.decPred _) hex
        have hk_spec := @Nat.find_spec _ (Classical.decPred _) hex
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ v.2 (by
          change (c.unreducedPerm⁻¹ ^ k) v.1 ∈ S.rowSet at hk_spec
          rwa [h0, pow_zero, Perm.coe_one, id] at hk_spec)
        let w := (c.unreducedPerm⁻¹ ^ (k - 1)) v.1
        have hw : w ∈ S.colSet \ S.rowSet := mem_sdiff.mpr ⟨by
          rw [← c.unreducedPerm.apply_symm_apply w, c.unreducedPerm_mem_colSet_iff]
          dsimp [w]; rw [← Perm.inv_def, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk_pos]
          exact hk_spec, @Nat.find_min _ (Classical.decPred _) hex _ (Nat.sub_lt hk_pos one_pos)⟩
        have hpow i (hi : i ≤ k - 1) :
            (c.unreducedPerm ^ i) w = (c.unreducedPerm⁻¹ ^ (k - 1 - i)) v.1 := by
          dsimp [w]; conv_lhs =>
            rw [show k - 1 = i + (k - 1 - i) by omega, pow_add, Perm.mul_apply, ← Perm.mul_apply,
              inv_pow, mul_inv_cancel, Perm.coe_one, id]
        have hperm := next_iter_eq_pow_of_perm c F htc' hw (k - 1) fun i hi ↦
          hpow i hi.le ▸ @Nat.find_min _ (Classical.decPred _) hex _ (by omega)
        have hk_eq : F.next^[k - 1] w = v.1 := hperm.2.trans ((hpow _ le_rfl).trans (by simp))
        have hlt : k - 1 < F.rootDist w := by_contra fun hge ↦ by
          have hd := @Nat.find_spec _ (Classical.decPred _) (F.hits_root w)
          rcases (Nat.le_of_not_lt hge).eq_or_lt with h | h
          exacts [v.2 (hk_eq ▸ h ▸ hd), hperm.1 _ h hd]
        exact ⟨w, hw, (F.mem_pathVerts w v.1).mpr ⟨k - 1, hlt, hk_eq⟩⟩
      · obtain ⟨d, hd, hpow1⟩ := (isOfFinOrder_of_finite c.unreducedPerm).exists_pow_eq_one
        have hnr n : (c.unreducedPerm ^ n) v.1 ∉ S.rowSet := fun hm ↦ hex ⟨d * (n / d + 1) - n, by
          have heq : (c.unreducedPerm ^ n) v.1 =
              (c.unreducedPerm⁻¹ ^ (d * (n / d + 1) - n)) v.1 := by
            rw [inv_pow, Perm.inv_def]; apply (c.unreducedPerm ^ (d * (n / d + 1) - n)).injective
            rw [Equiv.apply_symm_apply, ← Perm.mul_apply, ← pow_add,
              show d * (n / d + 1) - n + n = d * (n / d + 1) by
                have := Nat.lt_mul_div_succ n hd; omega,
              pow_mul, hpow1, one_pow, Perm.coe_one, id]
          exact heq ▸ hm⟩
        have hit (n : ℕ) : F.next^[n] v.1 = (c.unreducedPerm ^ n) v.1 := by
          induction n with
          | zero => rfl
          | succ n ih =>
            have hnb : ¬ (c.step ⟨(c.unreducedPerm ^ n) v.1, hnr n⟩).IsBackstep := fun hbs ↦ by
              have hfx : c.unreducedPerm v.1 = v.1 := (c.unreducedPerm ^ n).injective <| by
                rw [← Perm.mul_apply, (Commute.pow_self c.unreducedPerm n).eq, Perm.mul_apply]
                exact unreducedPerm_eq_self_of_isBackstep c hbs
              have hp : ∀ m, (c.unreducedPerm ^ m) v.1 = v.1 :=
                Nat.rec rfl fun _ hk ↦ by rw [pow_succ', Perm.mul_apply, hk, hfx]
              exact hnbs (by
                rwa [show v = ⟨(c.unreducedPerm ^ n) v.1, hnr n⟩ from Subtype.ext (hp n).symm])
            rw [iterate_succ_apply', ih, next_eq_unreducedPerm c F htc' (hnr n) hnb,
              ← Perm.mul_apply, ← pow_succ']
        obtain ⟨n, hn⟩ := F.hits_root v.1; exact False.elim (hnr n (hit n ▸ hn))
    · obtain ⟨j, hj, hjeq⟩ := (F.mem_pathVerts w v.1).mp hv
      have hp : (c.unreducedPerm ^ j) w = v.1 :=
        (next_iter_eq_pow_of_rootDist c F htc' hw hj.le).symm.trans hjeq
      exact fun hbs ↦ not_isBackstep_pow_of_sdiff c hw (hp ▸ v.2) (by
        rw [show (⟨(c.unreducedPerm ^ j) w, _⟩ : {v : V // v ∉ S.rowSet}) = v from Subtype.ext hp]
        exact hbs)
  refine ReducedContributor.ext (funext fun v ↦ P1Map.ext (htail v) ?_)
  by_cases hbs₁ : (c₁.step v).IsBackstep
  · have hbs₂ : (c₂.step v).IsBackstep := by_contra fun hn₂ ↦
      (hchar c₁ (fun _ ↦ rfl) v).mpr ((hchar c₂ (fun u ↦ (htail u).symm) v).mp hn₂) hbs₁
    exact hbs₁.symm.trans ((htail v).trans hbs₂)
  · have hn₂ := (hchar c₂ (fun u ↦ (htail u).symm) v).mpr ((hchar c₁ (fun _ ↦ rfl) v).mp hbs₁)
    rcases G.eq_or_eq_otherInc hG (c₁.step v).attach_eq.symm with h | h1
    · exact False.elim (hbs₁ h.symm)
    · rcases G.eq_or_eq_otherInc hG (c₂.step v).attach_eq.symm with h | h2
      exacts [False.elim (hn₂ h.symm), by rw [h1, h2, htail v]]
/-- Diagonal reduced contributors with singleton tail class have only backsteps. -/
theorem ReducedContributor.forall_isBackstep_diag_of_subsingleton_tailClass [Finite V]
    [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {R : Finset V}
    {c : ReducedContributor G (MinorSpec.diag R)}
    (hc : Subsingleton {c' : ReducedContributor G (MinorSpec.diag R) // c'.TailEquiv c})
    (v : {v : V // v ∉ (MinorSpec.diag R).rowSet}) : (c.step v).IsBackstep := by
  classical
  let _ := Fintype.ofFinite V; by_contra hnbs
  by_cases hfix : c.unreducedPerm v.1 = v.1
  · exact c.no_loop_of_subsingleton_tailClass hc v
      ⟨hnbs, by rw [c.tail_port v, ← c.unreducedPerm_apply_of_notMem v.2, hfix]⟩
  · have hmem : ComponentKey.cycle (c.unreducedPerm.cycleOf v.1) ∈ c.cycleKeys :=
      mem_image.mpr ⟨_, mem_filter.mpr ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr
        (mem_support.mpr hfix), fun x hx ↦ by
          obtain ⟨n, rfl⟩ := ((mem_support_cycleOf_iff' hfix).mp hx).exists_nat_pow_eq
          have hind (k : ℕ) : (c.unreducedPerm ^ k) v.1 ∉ (MinorSpec.diag R).rowSet := by
            induction k with
            | zero => exact v.2
            | succ k ih =>
              rw [pow_succ', Perm.mul_apply]; simpa only [MinorSpec.diag_colSet,
                MinorSpec.diag_rowSet] using (c.unreducedPerm_mem_colSet_iff _).not.mpr
                  (by simpa [MinorSpec.diag_rowSet] using ih)
          exact hind n⟩, rfl⟩
    rw [c.cycleKeys_eq_empty_of_subsingleton_tailClass hc] at hmem; exact notMem_empty _ hmem
private theorem path_start_unique [Fintype V] [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) {w₁ w₂ v : V}
    (hw₁ : w₁ ∈ S.colSet \ S.rowSet) (hw₂ : w₂ ∈ S.colSet \ S.rowSet)
    {j₁ : ℕ} (hj₁ : j₁ < c.pathLength w₁) (heq₁ : (c.unreducedPerm ^ j₁) w₁ = v)
    {j₂ : ℕ} (hj₂ : j₂ < c.pathLength w₂) (heq₂ : (c.unreducedPerm ^ j₂) w₂ = v) : w₁ = w₂ := by
  wlog hle : j₁ ≤ j₂ generalizing w₁ w₂ j₁ j₂
  · exact (this hw₂ hw₁ hj₂ heq₂ hj₁ heq₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact (c.unreducedPerm ^ j₁).injective (heq₁.trans heq₂.symm)
  exfalso
  have heq : (c.unreducedPerm ^ (j₂ - j₁)) w₂ = w₁ := (c.unreducedPerm ^ j₁).injective <| by
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq₂, ← heq₁]
  have hstep : (c.unreducedPerm ^ (j₂ - j₁)) w₂ =
      c.unreducedPerm ((c.unreducedPerm ^ (j₂ - j₁ - 1)) w₂) := by
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
  have hnot : c.unreducedPerm ((c.unreducedPerm ^ (j₂ - j₁ - 1)) w₂) ∉ S.colSet := by
    rw [c.unreducedPerm_mem_colSet_iff]; exact c.pow_lt_pathLength_notMem hw₂ (by omega)
  exact hnot (hstep ▸ heq ▸ (mem_sdiff.mp hw₁).1)
/-- The unpacked forest of a singleton-tail-class reduced contributor is path-compatible with `S`.
-/
theorem ReducedContributor.isPathCompatible_toUnpackedForest [Finite V] [DecidableEq V]
    [Fintype I] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected)
    {S : MinorSpec V} (c : ReducedContributor G S)
    (hc : Subsingleton {c' : ReducedContributor G S // c'.TailEquiv c}) :
    (c.toUnpackedForest hG hc).IsPathCompatible := by
  classical
  let _ := Fintype.ofFinite V; let F := c.toUnpackedForest hG hc
  have hdist w (hw : w ∈ S.colSet \ S.rowSet) : F.rootDist w = c.pathLength w :=
    le_antisymm (@Nat.find_min' _ (Classical.decPred _) (F.hits_root w) _
      ((next_iter_eq_pow_of_perm c F (fun _ ↦ rfl) hw _
        fun _ h ↦ c.pow_lt_pathLength_notMem hw h).2.symm ▸ c.pow_pathLength_mem hw))
      (by_contra fun hge ↦ c.pow_lt_pathLength_notMem hw (Nat.lt_of_not_ge hge)
        ((next_iter_eq_pow_of_rootDist c F (fun _ ↦ rfl) hw le_rfl).symm ▸
          @Nat.find_spec _ (Classical.decPred _) (F.hits_root w)))
  have hpow w (hw : w ∈ S.colSet \ S.rowSet) {j} (hj : j ≤ c.pathLength w) :
      F.next^[j] w = (c.unreducedPerm ^ j) w :=
    next_iter_eq_pow_of_rootDist c F (fun _ ↦ rfl) hw (hdist w hw ▸ hj)
  refine ⟨fun w₁ hw₁ w₂ hw₂ hne ↦ disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
    fun w hw ↦ by
      rw [UnpackedForest.root, hdist w hw, hpow w hw le_rfl]; exact c.pow_pathLength_mem_sdiff hw,
    fun w₁ hw₁ w₂ hw₂ heq ↦ ?_⟩
  · obtain ⟨j₁, hj₁, hj₁_eq⟩ := (F.mem_pathVerts w₁ x).mp hx₁
    obtain ⟨j₂, hj₂, hj₂_eq⟩ := (F.mem_pathVerts w₂ x).mp hx₂
    rw [hdist w₁ hw₁] at hj₁; rw [hdist w₂ hw₂] at hj₂
    exact hne (path_start_unique c hw₁ hw₂ hj₁ ((hpow w₁ hw₁ hj₁.le).symm.trans hj₁_eq)
      hj₂ ((hpow w₂ hw₂ hj₂.le).symm.trans hj₂_eq))
  · rw [UnpackedForest.root, hdist w₁ hw₁, hpow w₁ hw₁ le_rfl,
      UnpackedForest.root, hdist w₂ hw₂, hpow w₂ hw₂ le_rfl] at heq
    have hl₁ := c.pathLength_pos hw₁; have hl₂ := c.pathLength_pos hw₂
    exact path_start_unique c hw₁ hw₂ (Nat.sub_lt hl₁ one_pos) rfl (Nat.sub_lt hl₂ one_pos)
      (c.unreducedPerm.injective (by
        rw [show c.pathLength w₁ = c.pathLength w₁ - 1 + 1 by omega, pow_succ', Perm.mul_apply,
          show c.pathLength w₂ = c.pathLength w₂ - 1 + 1 by omega, pow_succ',
          Perm.mul_apply] at heq; exact heq)).symm
private noncomputable def unpackedForestToReduced [Finite V] [DecidableEq V] [Fintype I]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected) {S : MinorSpec V}
    (F : UnpackedForest G hG S.rowSet) (hcomp : F.IsPathCompatible) :
    {c : ReducedContributor G S // Subsingleton {c' : ReducedContributor G S // c'.TailEquiv c}} :=
  let _ := Fintype.ofFinite V
  let onPath (v : V) : Prop := ∃ w ∈ S.colSet \ S.rowSet, v ∈ F.pathVerts w
  let step (v : {v : V // v ∉ S.rowSet}) : G.P1Map :=
    @dite _ (onPath v.1) (Classical.propDecidable _)
      (fun _ ↦ ⟨F.tailInc v, G.otherInc hG (F.tailInc v), (G.attach_otherInc hG _).symm⟩)
      (fun _ ↦ ⟨F.tailInc v, F.tailInc v, rfl⟩)
  let hcross {u₁ u₂ : {v : V // v ∉ S.rowSet}} (h₁ : onPath u₁.1) (h₂ : ¬ onPath u₂.1)
      (heq : G.port (G.otherInc hG (F.tailInc u₁)) = u₂.1) : False := by
    obtain ⟨w, hw, hu₁⟩ := h₁; obtain ⟨j, hj, hjeq⟩ := (F.mem_pathVerts w u₁.1).mp hu₁
    rw [← F.next_of_notMem u₁.2, ← hjeq, ← iterate_succ_apply' F.next, Nat.succ_eq_add_one] at heq
    by_cases hj1 : j + 1 = F.rootDist w
    exacts [u₂.2 (heq ▸ hj1 ▸ F.root_mem w),
      h₂ ⟨w, hw, (F.mem_pathVerts w u₂.1).mpr ⟨j + 1, Nat.lt_of_le_of_ne hj hj1, heq⟩⟩]
  let c := mkReducedOfHeadInj step
    (fun v ↦ by dsimp only [step, P1Map.tailVertex_def]; split_ifs <;> exact F.tail_port v)
    (fun v ↦ by
      dsimp only [step, P1Map.headVertex_def]; split_ifs with hv
      · obtain ⟨w, hw, hvw⟩ := hv; obtain ⟨j, hj, hjeq⟩ := (F.mem_pathVerts w v.1).mp hvw
        rw [← F.next_of_notMem v.2, ← hjeq, ← iterate_succ_apply' F.next, Nat.succ_eq_add_one]
        by_cases hj1 : j + 1 = F.rootDist w
        · rw [hj1]; exact (mem_sdiff.mp (hcomp.2.1 w hw)).2
        · intro hcol; have hlt := Nat.lt_of_le_of_ne hj hj1
          have heqw := hcomp.2.2 (Finset.mem_coe.mpr (mem_sdiff.mpr
            ⟨hcol, @Nat.find_min _ (Classical.decPred _) (F.hits_root w) (j + 1) hlt⟩))
            (Finset.mem_coe.mpr hw) (by rw [F.root_iter])
          have hd := F.rootDist_iter (Nat.succ_le_of_lt hj); rw [heqw] at hd; omega
      · intro hcol; rw [F.tail_port v] at hcol
        exact hv ⟨v.1, mem_sdiff.mpr ⟨hcol, v.2⟩, (F.mem_pathVerts v.1 v.1).mpr
          ⟨0, Nat.pos_of_ne_zero ((F.rootDist_eq_zero_iff v.1).not.mpr v.2), rfl⟩⟩)
    (fun v₁ v₂ hv ↦ Subtype.ext <| by
      dsimp only [step, P1Map.headVertex_def] at hv
      have hn (v : {v : V // v ∉ S.rowSet}) :
          G.port (G.otherInc hG (F.tailInc v)) = F.next v.1 := (F.next_of_notMem v.2).symm
      split_ifs at hv with h1 h2 h2
      · obtain ⟨w₁, hw₁, hv₁⟩ := h1; obtain ⟨w₂, hw₂, hv₂⟩ := h2
        obtain ⟨j₁, hj₁, hjeq₁⟩ := (F.mem_pathVerts w₁ v₁.1).mp hv₁
        obtain ⟨j₂, hj₂, hjeq₂⟩ := (F.mem_pathVerts w₂ v₂.1).mp hv₂; rw [hn, hn] at hv
        have hw := hcomp.2.2 (Finset.mem_coe.mpr hw₁) (Finset.mem_coe.mpr hw₂) (by
          rw [← F.root_iter j₁ w₁, hjeq₁, ← F.root_next v₁.1, hv, F.root_next,
            ← hjeq₂, F.root_iter])
        subst hw; have h1' := F.rootDist_next v₁.2; have h2' := F.rootDist_next v₂.2
        rw [hv] at h1'; have hd₁ := F.rootDist_iter hj₁.le; have hd₂ := F.rootDist_iter hj₂.le
        rw [hjeq₁] at hd₁; rw [hjeq₂] at hd₂; rw [← hjeq₁, ← hjeq₂, show j₁ = j₂ by omega]
      exacts [False.elim (hcross h1 h2 (hv.trans (F.tail_port v₂))),
        False.elim (hcross h2 h1 (hv.symm.trans (F.tail_port v₁))),
        by rwa [F.tail_port v₁, F.tail_port v₂] at hv])
  ⟨c, ⟨fun c₁ c₂ ↦ Subtype.ext <| ReducedContributor.eq_of_tailEquiv_of_hits_root hG
    (fun v ↦ (c₁.2 v).trans (c₂.2 v).symm) (fun v ↦ by
      have hti : (fun u ↦ (c₁.1.step u).tailInc) = F.tailInc := funext fun u ↦ by
        have hc1 := c₁.2 u; dsimp [c, mkReducedOfHeadInj, step] at hc1
        split_ifs at hc1 <;> exact hc1
      simpa only [hti] using F.hits_root v)⟩⟩
/-- **$k$-Arborescences Theorem** (general `S`): singleton-tail-class reduced contributors are
equivalent to path-compatible `S.rowSet`-rooted $k$-arborescences. -/
noncomputable def singletonTailReducedEquivUnpackedForest [Finite V] [DecidableEq V] [Fintype I]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected) (S : MinorSpec V) :
    {c : ReducedContributor G S // Subsingleton {c' : ReducedContributor G S // c'.TailEquiv c}} ≃
      {F : UnpackedForest G hG S.rowSet // F.IsPathCompatible} where
  toFun c := ⟨c.1.toUnpackedForest hG c.2, c.1.isPathCompatible_toUnpackedForest hG c.2⟩
  invFun F := unpackedForestToReduced hG F.1 F.2
  left_inv c := Subtype.ext (ReducedContributor.eq_of_tailEquiv_of_hits_root hG
    (fun u ↦ by dsimp [unpackedForestToReduced, mkReducedOfHeadInj]; split_ifs <;> rfl)
    (by have hti : (fun u ↦ ((unpackedForestToReduced hG (c.1.toUnpackedForest hG c.2)
            (c.1.isPathCompatible_toUnpackedForest hG c.2)).1.step u).tailInc) =
            fun u ↦ (c.1.step u).tailInc :=
          funext fun u ↦ by dsimp [unpackedForestToReduced, mkReducedOfHeadInj]; split_ifs <;> rfl
        simpa only [hti] using c.1.unpack_hits_root_of_subsingleton_tailClass hG c.2))
  right_inv F := Subtype.ext (UnpackedForest.ext (funext fun u ↦ by
    dsimp [unpackedForestToReduced, mkReducedOfHeadInj, ReducedContributor.toUnpackedForest]
    split_ifs <;> rfl))
/-- **$k$-Arborescences Theorem** (diagonal `MinorSpec.diag R`): singleton-tail-class $k$-reduced
contributors are unpacking equivalent to `R`-rooted $k$-arborescences. -/
noncomputable def singletonTailDiagEquivUnpackedForest [Finite V] [DecidableEq V] [Fintype I]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (hG : G.IsBidirected) (R : Finset V) :
    {c : ReducedContributor G (MinorSpec.diag R) //
      Subsingleton {c' : ReducedContributor G (MinorSpec.diag R) // c'.TailEquiv c}} ≃
      UnpackedForest G hG R :=
  have heq {R₁ R₂ : Finset V} (hR : R₁ = R₂) (t₁ : {v : V // v ∉ R₁} → I)
      (t₂ : {v : V // v ∉ R₂} → I) (ht : ∀ v h₁ h₂, t₁ ⟨v, h₁⟩ = t₂ ⟨v, h₂⟩) :
      unpackedStep G hG R₁ t₁ = unpackedStep G hG R₂ t₂ := by
    subst hR; funext v; dsimp [unpackedStep]; split_ifs with hv
    exacts [rfl, congrArg (fun i ↦ G.port (G.otherInc hG i)) (ht v hv hv)]
  (singletonTailReducedEquivUnpackedForest hG (MinorSpec.diag R)).trans
    ⟨fun F ↦ ⟨fun v ↦ F.1.tailInc ⟨v.1, by simpa using v.2⟩, fun v ↦ F.1.tail_port _, fun v ↦ by
        rw [← heq (MinorSpec.diag_rowSet R) F.1.tailInc _ (fun _ _ _ ↦ rfl)]
        simpa only [MinorSpec.diag_rowSet] using F.1.hits_root v⟩,
     fun F ↦ ⟨⟨fun v ↦ F.tailInc ⟨v.1, by simpa using v.2⟩, fun v ↦ F.tail_port _, fun v ↦ by
        rw [heq (MinorSpec.diag_rowSet R) _ F.tailInc (fun _ _ _ ↦ rfl)]
        simpa only [MinorSpec.diag_rowSet] using F.hits_root v⟩,
        by simp [UnpackedForest.IsPathCompatible, Set.PairwiseDisjoint, Set.InjOn]⟩,
      fun _ ↦ Subtype.ext (UnpackedForest.ext (funext fun _ ↦ rfl)),
      fun _ ↦ UnpackedForest.ext (funext fun _ ↦ rfl)⟩
end SingletonToForest
end KArborescences

/-! ### Single-Edge Hypergraph Stirling Lemma -/
section SingleEdgeStirling
/-- The canonical single-edge hypergraph $E_n$ on `Fin n`. -/
def singleEdgeHypergraph (n : ℕ) : SignedIncidenceHypergraph (Fin n) PUnit (Fin n) :=
  ⟨id, fun _ ↦ (), fun _ ↦ 1⟩
/-- Unfolding lemma for `(singleEdgeHypergraph n).port`. -/
@[simp, grind =] theorem singleEdgeHypergraph_port (n : ℕ) :
    (singleEdgeHypergraph n).port = id := by rfl
/-- Unfolding lemma for `(singleEdgeHypergraph n).attach`. -/
@[simp, grind =] theorem singleEdgeHypergraph_attach (n : ℕ) :
    (singleEdgeHypergraph n).attach = fun _ ↦ () := by rfl
/-- Unfolding lemma for `(singleEdgeHypergraph n).sign`. -/
@[simp, grind =] theorem singleEdgeHypergraph_sign (n : ℕ) :
    (singleEdgeHypergraph n).sign = fun _ ↦ 1 := by rfl
/-- The single-edge hypergraph `singleEdgeHypergraph n` is incidence-simple. -/
theorem singleEdgeHypergraph_isIncidenceSimple (n : ℕ) :
    (singleEdgeHypergraph n).IsIncidenceSimple := fun v _ ↦ by
  rw [show (Finset.univ.filter fun i : Fin n ↦ (singleEdgeHypergraph n).port i = v ∧
    (singleEdgeHypergraph n).attach i = ()) = {v} by ext i; simp, Finset.card_singleton]
/-- Bijection between `Contributor (singleEdgeHypergraph n)` and `Equiv.Perm (Fin n)`. -/
noncomputable def singleEdgeContributorEquiv (n : ℕ) :
    Contributor (singleEdgeHypergraph n) ≃ Perm (Fin n) :=
  ⟨fun c ↦ c.perm, fun π ↦ ⟨fun v ↦ ⟨v, π v, rfl⟩, fun _ ↦ rfl, π.bijective⟩,
   fun c ↦ Contributor.ext <| funext fun v ↦ P1Map.ext (c.tail_port v).symm (c.perm_apply v).symm,
   fun _ ↦ by ext _; rfl⟩
/-- Evaluation lemma for `singleEdgeContributorEquiv`. -/
@[simp, grind =] theorem singleEdgeContributorEquiv_apply (n : ℕ)
    (c : Contributor (singleEdgeHypergraph n)) : singleEdgeContributorEquiv n c = c.perm := by rfl
/-- `singleEdgeHypergraph n` has exactly `n!` contributors. -/
theorem card_contributor_singleEdgeHypergraph (n : ℕ) :
    Fintype.card (Contributor (singleEdgeHypergraph n)) = n.factorial := by
  rw [Fintype.card_congr (singleEdgeContributorEquiv n), Fintype.card_perm, Fintype.card_fin]
/-- Total number of algebraic cycles (including 1-cycles / fixed points) of a permutation `π`. -/
def cycleCount [Fintype V] [DecidableEq V] (π : Perm V) : ℕ :=
  π.cycleFactorsFinset.card + (Finset.univ.filter fun v ↦ π v = v).card
/-- Unfolding lemma for `cycleCount`. -/
theorem cycleCount_def [Fintype V] [DecidableEq V] (π : Perm V) :
    cycleCount π = π.cycleFactorsFinset.card + (Finset.univ.filter fun v ↦ π v = v).card := by rfl
/-- Every permutation on a nonempty finite type has at least one cycle. -/
theorem cycleCount_pos [Fintype V] [DecidableEq V] [Nonempty V] (π : Perm V) :
    0 < cycleCount π := by
  rw [cycleCount_def]; by_cases h1 : π = 1
  · obtain ⟨v⟩ := ‹Nonempty V›; exact Nat.add_pos_right _ (Finset.card_pos.mpr ⟨v, by simp [h1]⟩)
  · exact Nat.add_pos_left (Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (mt Perm.cycleFactorsFinset_eq_empty_iff.mp h1))) _
private theorem cycleCount_decomposeFin {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n)) :
    cycleCount (Perm.decomposeFin.symm (p, e)) = cycleCount e + if p = 0 then 1 else 0 := by
  let e0 := (Fin.succEmb n).toEquivRange; let σ : Perm (Fin (n + 1)) := e.extendDomain e0
  have hσ0 : σ 0 = 0 := Perm.extendDomain_apply_not_subtype _ _ (by simp)
  have hσs x : σ x.succ = (e x).succ := by
    have hx : x.succ ∈ Set.range (Fin.succEmb n) := ⟨x, rfl⟩
    rw [show σ x.succ = e.extendDomain e0 x.succ from rfl, Perm.extendDomain_apply_subtype _ _ hx,
      show (⟨x.succ, hx⟩ : Set.range (Fin.succEmb n)) = e0 x from rfl, Equiv.symm_apply_apply]; rfl
  have hdec : Perm.decomposeFin.symm (p, e) = swap 0 p * σ := by
    ext i; refine Fin.cases ?_ (fun x ↦ ?_) i <;> simp [hσ0, hσs]
  have hsc : σ.cycleFactorsFinset.card = e.cycleFactorsFinset.card := by
    simpa [σ, Perm.cycleType_def] using
      congrArg Multiset.card (Perm.cycleType_extendDomain e0 (g := e))
  have hfx : (Finset.univ.filter fun v ↦ σ v = v).card =
      (Finset.univ.filter fun x ↦ e x = x).card + 1 := by
    rw [show Finset.univ.filter (fun v ↦ σ v = v) = insert 0 ((Finset.univ.filter fun x ↦
          e x = x).image Fin.succ) by
        ext v; refine Fin.cases ?_ (fun x ↦ ?_) v <;> simp [hσ0, hσs, Fin.succ_ne_zero],
      Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
      Finset.card_image_of_injective _ (Fin.succ_injective n)]
  rw [hdec, cycleCount_def, cycleCount_def]; rcases eq_or_ne p 0 with rfl | hp
  · rw [Equiv.swap_self, ← Perm.one_def, one_mul, hsc, hfx]; simp only [↓reduceIte]; omega
  · have h0n : (0 : Fin (n + 1)) ∉ σ.support := notMem_support.mpr hσ0
    have hfs : Finset.univ.filter (fun v ↦ (swap 0 p * σ) v = v) =
        ((Finset.univ.filter fun v ↦ σ v = v).erase 0).erase p := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq]
      rw [Perm.mul_apply, ← (swap 0 p).eq_symm_apply, Equiv.symm_swap]
      rcases eq_or_ne v 0 with rfl | hv0; · simp [hσ0, hp.symm]
      rcases eq_or_ne v p with rfl | hvp
      · simp [show σ v ≠ 0 from fun h ↦ hp (σ.injective (h.trans hσ0.symm))]
      · simp [hv0, hvp, Equiv.swap_apply_of_ne_of_ne hv0 hvp]
    have h2 := card_erase_add_one (s := Finset.univ.filter fun v ↦ σ v = v)
      (mem_filter.mpr ⟨mem_univ 0, hσ0⟩)
    by_cases hfix : σ p = p
    · have hd : Perm.Disjoint (swap 0 p) σ := fun x ↦ if h0 : x = 0 then Or.inr (h0 ▸ hσ0)
        else if h1 : x = p then Or.inr (h1 ▸ hfix) else Or.inl (Equiv.swap_apply_of_ne_of_ne h0 h1)
      have hcf : (swap 0 p * σ).cycleFactorsFinset.card = σ.cycleFactorsFinset.card + 1 := by
        rw [hd.cycleFactorsFinset_mul_eq_union,
          (Perm.isCycle_swap hp.symm).cycleFactorsFinset_eq_singleton,
          Finset.singleton_union, Finset.card_insert_of_notMem fun hm ↦
            h0n (mem_cycleFactorsFinset_support_le hm (by simp [hp.symm])), add_comm]
      have h1 := card_erase_add_one (s := (Finset.univ.filter fun v ↦ σ v = v).erase 0)
        (mem_erase.mpr ⟨hp, mem_filter.mpr ⟨mem_univ p, hfix⟩⟩)
      rw [hcf, hfs, ite_eq_right hp]; omega
    · let γ := σ.cycleOf p
      have hγ : γ ∈ σ.cycleFactorsFinset :=
        cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hfix)
      have hpγ : p ∈ γ.support := (mem_support_cycleOf_iff' hfix).mpr .rfl
      have h0γ : (0 : Fin (n + 1)) ∉ γ.support :=
        fun h ↦ h0n (mem_cycleFactorsFinset_support_le hγ h)
      have hγ0 : γ 0 = 0 := notMem_support.mp h0γ
      have hγc : (swap 0 p * γ).IsCycle := ⟨0, by simp [hγ0, hp], fun x hx ↦ by
        by_cases hx0 : x = 0; · exact hx0 ▸ .rfl
        have hxγ : x ∈ γ.support := by_contra fun hnx ↦ hx <| by
          rw [Perm.mul_apply, notMem_support.mp hnx,
            Equiv.swap_apply_of_ne_of_ne hx0 fun h ↦ hnx (h ▸ hpγ)]
        obtain ⟨k, hk⟩ := ((mem_cycleFactorsFinset_iff.mp hγ).1.sameCycle
          (mem_support.mp hxγ) (mem_support.mp hpγ)).exists_nat_pow_eq
        have hsc : ∀ k y, y ∈ γ.support → (γ ^ k) y = p → (swap 0 p * γ).SameCycle 0 y :=
          Nat.rec (fun _ _ hy ↦ hy ▸ ⟨1, by simp [hγ0]⟩) fun _ ih y hy hyk ↦ by
            by_cases hyp : γ y = p; · exact .symm ⟨1, by simp [Perm.mul_apply, hyp]⟩
            · have hfy : (swap 0 p * γ) y = γ y := by
                rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
                  (fun (h : γ y = 0) ↦ h0γ (h ▸ apply_mem_support.mpr hy)) hyp]
              exact (ih _ (apply_mem_support.mpr hy)
                (by simpa [pow_succ, Perm.mul_apply] using hyk)).trans (.symm ⟨1, by simp [hfy]⟩)
        exact hsc k x hxγ hk⟩
      let τ := σ * γ⁻¹
      have hdγτ : γ.Disjoint τ := (Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hγ).symm
      have hdsw : (swap 0 p * γ).Disjoint τ := fun x ↦
        if hx0 : x = 0 then
          Or.inr (hx0 ▸ by rw [Perm.mul_apply, Perm.inv_eq_iff_eq.mpr hγ0.symm, hσ0])
        else if hxγ : x ∈ γ.support then Or.inr ((hdγτ x).resolve_left (mem_support.mp hxγ))
        else Or.inl (by rw [Perm.mul_apply, notMem_support.mp hxγ,
          Equiv.swap_apply_of_ne_of_ne hx0 fun h ↦ hxγ (h ▸ hpγ)])
      have hcf : (swap 0 p * σ).cycleFactorsFinset.card = σ.cycleFactorsFinset.card := by
        rw [show swap 0 p * σ = (swap 0 p * γ) * τ by
              rw [mul_assoc, hdγτ.commute.eq, inv_mul_cancel_right],
          hdsw.cycleFactorsFinset_mul_eq_union, hγc.cycleFactorsFinset_eq_singleton,
          Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hγ, Finset.singleton_union,
          Finset.card_insert_of_notMem fun hm ↦ h0n (mem_cycleFactorsFinset_support_le
            (mem_sdiff.mp hm).1 (by simp [hγ0, hp])),
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hγ), Finset.card_singleton]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨γ, hγ⟩)
      have hnp : p ∉ (Finset.univ.filter fun v ↦ σ v = v).erase 0 :=
        fun h ↦ hfix (mem_filter.mp (mem_erase.mp h).2).2
      rw [hcf, hfs, Finset.erase_eq_of_notMem hnp, ite_eq_right hp]; omega
/-- Counting permutations of `Fin n` with `cycleCount π = k` equals `Nat.stirlingFirst n k`. -/
theorem card_perm_filter_cycleCount (n k : ℕ) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ cycleCount π = k).card =
      Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero => cases k with
    | zero => rw [show (Finset.univ.filter fun π : Perm (Fin 0) ↦ cycleCount π = 0) = {1} by
        ext π; simp [Subsingleton.elim π 1, cycleCount_def], Finset.card_singleton,
        Nat.stirlingFirst_zero]
    | succ k => rw [show (Finset.univ.filter fun π : Perm (Fin 0) ↦ cycleCount π = k + 1) = ∅ by
        ext π; simp [Subsingleton.elim π 1, cycleCount_def], Finset.card_empty,
        Nat.stirlingFirst_zero_succ]
  | succ n ih => cases k with
    | zero => rw [show (Finset.univ.filter fun π : Perm (Fin (n + 1)) ↦ cycleCount π = 0) = ∅ by
        ext π; simp [(cycleCount_pos π).ne'], Finset.card_empty, Nat.stirlingFirst_succ_zero]
    | succ k =>
      let F (m : ℕ) := Finset.univ.filter fun e : Perm (Fin n) ↦ cycleCount e = m
      have hbij : (Finset.univ.filter fun π : Perm (Fin (n + 1)) ↦ cycleCount π = k + 1).card =
          (Finset.univ.filter fun q : Fin (n + 1) × Perm (Fin n) ↦
            cycleCount (Perm.decomposeFin.symm q) = k + 1).card :=
        Finset.card_bij (fun π _ ↦ Perm.decomposeFin π)
          (fun _ h ↦ mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp h).2⟩)
          (fun _ _ _ _ h ↦ Perm.decomposeFin.injective h)
          (fun q h ↦ ⟨Perm.decomposeFin.symm q, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
            Equiv.apply_symm_apply _ _⟩)
      have hsplit : Finset.univ.filter (fun q : Fin (n + 1) × Perm (Fin n) ↦
          cycleCount (Perm.decomposeFin.symm q) = k + 1) =
          ({(0 : Fin (n + 1))} ×ˢ F k) ∪ (Finset.univ.erase (0 : Fin (n + 1)) ×ˢ F (k + 1)) := by
        ext ⟨p, e⟩; simp only [F, mem_filter, mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, mem_singleton, mem_erase, ne_eq, cycleCount_decomposeFin]
        by_cases hp : p = 0 <;> simp [hp]
      rw [hbij, hsplit, Finset.card_union_of_disjoint (Finset.disjoint_product.mpr
          (Or.inl (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)))),
        Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, Nat.stirlingFirst_succ_succ, ih k, ih (k + 1), add_comm]
/-- **Single-Edge Hypergraph Stirling Lemma**: contributors of `singleEdgeHypergraph n` with
`k` total cycles are counted by `Nat.stirlingFirst n k`. -/
theorem card_contributor_singleEdgeHypergraph_filter_cycleCount (n k : ℕ) :
    (Finset.univ.filter fun c : Contributor (singleEdgeHypergraph n) ↦ cycleCount c.perm = k).card
      = Nat.stirlingFirst n k := by
  rw [← card_perm_filter_cycleCount n k]
  exact Finset.card_bij (fun c _ ↦ singleEdgeContributorEquiv n c)
    (fun _ hc ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
    (fun _ _ _ _ h ↦ (singleEdgeContributorEquiv n).injective h)
    (fun π hπ ↦ ⟨(singleEdgeContributorEquiv n).symm π, mem_filter.mpr ⟨mem_univ _, by
      rw [← singleEdgeContributorEquiv_apply, Equiv.apply_symm_apply]
      exact (mem_filter.mp hπ).2⟩, Equiv.apply_symm_apply _ _⟩)
end SingleEdgeStirling
end Papers.arxiv_2506_12271
