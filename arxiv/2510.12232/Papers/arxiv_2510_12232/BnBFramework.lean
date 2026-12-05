module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dransfeld, Marvin Künnemann, Mirza
   Redzic, Marcus Wunderlich, "Engineering Dominating Patterns: A Fine-grained Case Study",
   arXiv:2510.12232, https://arxiv.org/abs/2510.12232. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood
public import Papers.arxiv_2510_12232.Defs
public import Papers.arxiv_2510_12232.Heuristics

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

/-!
# General Branch-and-Bound Framework and Proto-BnB Solver

Formalizes the Branch-and-Bound solver framework (Algorithms 1 and 2, `alg:bnb-start`,
`alg:bnb-rec`, `main.tex:277-367`) and its general-pattern instantiation **Proto-BnB**
(Section 2.3.1, `sssec:proto-bnb`, `main.tex:370-399`) from
*Engineering Dominating Patterns: A Fine-grained Case Study* (`arXiv:2510.12232`).

## Main definitions

- `BnBStrategy`: the three blackbox callbacks (`initCands`, `extCands`, `bound`)
  instantiating Algorithms 1 and 2 (`main.tex:309,346,351`).
- `extendSolution`, `bnbSolve`: faithful recursive formalizations of Algorithms 2 and 1
  (`main.tex:301-360`).
- `IsSafeBnBStrategy`: safety conditions for branching and bounding rules (`main.tex:362-365`).
- `AreOrbitEquivalent`, `IsOrbitCover`: automorphism-orbit equivalence and orbit-representative
  sets (`main.tex:377-379`).
- `protoGuessSet`, `protoFilteredGuesses`, `protoBnBStrategyForOrder`, `protoBnBSolve`: Eq. (1)
  candidate sets (`main.tex:388`) and the full Proto-BnB solver (`main.tex:374-397`).

## Main results

- `bnbSolve_sound`, `bnbSolve_complete`, `bnbSolve_isSome_iff`: soundness and completeness of
  Algorithms 1 and 2 for any safe branching and bounding strategy.
- `threeScatteredBound_safe`: soundness of plugging the `3`-scattered set lower bound into
  `BnBStrategy.bound` (`main.tex:251-253,346`).
- `protoInitialCandidates_safe`: safety of orbit-reduced low-degree-dominator initial candidates
  `V' × N_G[v_min]` (`main.tex:377-379`).
- `protoGuessSet_eq_inter_sdiff_union`, `mem_protoFilteredGuesses_iff_isPartialEmbedding`:
  exactness of Eq. (1) (`main.tex:388-397`).
- `protoGuessSet_cache_step`: correctness of intermediate prefix caching across siblings
  (`main.tex:395`).
- `protoBnBSolve_isSome_iff`: end-to-end soundness and completeness of Proto-BnB.
-/

public section

namespace Papers.arxiv_2510_12232

open SimpleGraph SimpleGraph.CoreOps

section AbstractBnB

variable {V W : Type*}

/-- Blackbox callbacks instantiating the Branch-and-Bound framework of Algorithms 1 and 2
(`main.tex:301-360`): `initCands` (`InitialCandidates`), `extCands` (`ExtensionCandidates`),
and `bound` (`Bound`). -/
@[ext]
structure BnBStrategy (W V : Type*) where
  /-- Initial candidate pairs `(p, v)` extending the empty assignment (`main.tex:309`). -/
  initCands : List (W × V)
  /-- Extension candidate pairs `(p, v)` for a partial assignment `σ` (`main.tex:351`). -/
  extCands : PartialAssignment W V → List (W × V)
  /-- Pruning predicate returning `true` when `σ` cannot extend to a solution (`main.tex:346`). -/
  bound : PartialAssignment W V → Bool

/-- Recursive Branch-and-Bound procedure `extendSolution(σ, C)` (Algorithm 2, `main.tex:333-360`),
parameterized by recursion `fuel` bounding the remaining unassigned pattern vertices. -/
def extendSolution [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (strat : BnBStrategy W V) :
    ℕ → PartialAssignment W V → List (W × V) → Option (PartialAssignment W V)
  | fuel, σ, C =>
    if σ.IsComplete then
      if G.IsDominatingSet (σ.imgFinset : Set V) then some σ else none
    else if strat.bound σ then
      none
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        C.findSome? fun c ↦
          let σ' := σ.assign c.1 c.2
          extendSolution G strat fuel' σ' (strat.extCands σ')

/-- Top-level Branch-and-Bound solver framework (Algorithm 1, `main.tex:301-312`). -/
def bnbSolve [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (strat : BnBStrategy W V) : Option (PartialAssignment W V) :=
  extendSolution G strat (Fintype.card W) PartialAssignment.empty strat.initCands

/-- A strategy preserves the partial induced-embedding invariant if every candidate assigns a
previously unassigned pattern vertex while maintaining `IsPartialEmbedding`. -/
def PreservesPartialEmb [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (strat : BnBStrategy W V) : Prop :=
  (∀ c ∈ strat.initCands,
    (PartialAssignment.empty.assign c.1 c.2).IsPartialEmbedding G H) ∧
  (∀ σ : PartialAssignment W V, ¬ σ.IsComplete → σ.IsPartialEmbedding G H →
    ∀ c ∈ strat.extCands σ, σ c.1 = none ∧ (σ.assign c.1 c.2).IsPartialEmbedding G H)

/-- Safety conditions for a Branch-and-Bound strategy (`main.tex:362-365`):
1. candidate steps preserve `IsPartialEmbedding` and assign unassigned vertices,
2. `initCands` is safe for the empty assignment,
3. `extCands σ` is safe for every incomplete extendable partial assignment `σ`,
4. `bound` never prunes an extendable partial assignment. -/
def IsSafeBnBStrategy [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (strat : BnBStrategy W V) : Prop :=
  PreservesPartialEmb G H strat ∧
  (HasDominatingPattern G H →
    ∃ c ∈ strat.initCands, (PartialAssignment.empty.assign c.1 c.2).IsExtendable G H) ∧
  (∀ σ : PartialAssignment W V, ¬ σ.IsComplete → σ.IsExtendable G H →
    ∃ c ∈ strat.extCands σ, (σ.assign c.1 c.2).IsExtendable G H) ∧
  (∀ σ : PartialAssignment W V, σ.IsExtendable G H → strat.bound σ = false)

private lemma imgFinset_isDominating_of_complete_extendable [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {σ : PartialAssignment W V}
    (hcomp : σ.IsComplete) (hext : σ.IsExtendable G H) :
    G.IsDominatingSet (σ.imgFinset : Set V) := by
  obtain ⟨τ, hτdom, hτext⟩ := PartialAssignment.isExtendable_iff.1 hext
  have himg : (σ.imgFinset : Set V) = Set.range τ := by
    ext v
    simp only [Finset.mem_coe, PartialAssignment.mem_imgFinset_iff, Set.mem_range]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, PartialAssignment.extendsToEmb_iff.1 hτext u v hu⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (PartialAssignment.isComplete_iff.1 hcomp u)
      have hτu : τ u = w := PartialAssignment.extendsToEmb_iff.1 hτext u w hw
      exact ⟨u, hτu ▸ hw⟩
  rw [himg]
  exact isDominatingPatternEmb_iff.1 hτdom

private lemma extendSolution_sound [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    {strat : BnBStrategy W V}
    (hstep : ∀ σ : PartialAssignment W V, ¬ σ.IsComplete → σ.IsPartialEmbedding G H →
      ∀ c ∈ strat.extCands σ, (σ.assign c.1 c.2).IsPartialEmbedding G H) :
    ∀ (fuel : ℕ) (σ : PartialAssignment W V) (C : List (W × V)),
      σ.IsPartialEmbedding G H →
      (¬ σ.IsComplete → ∀ c ∈ C, (σ.assign c.1 c.2).IsPartialEmbedding G H) →
      ∀ σstar, extendSolution G strat fuel σ C = some σstar →
        σstar.IsComplete ∧ σstar.IsPartialEmbedding G H ∧
          G.IsDominatingSet (σstar.imgFinset : Set V) := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ C hσ _ σstar hres
    unfold extendSolution at hres
    by_cases hcomp : σ.IsComplete
    · simp only [hcomp, ↓reduceIte] at hres
      by_cases hdom : G.IsDominatingSet (σ.imgFinset : Set V)
      · simp only [hdom, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        exact ⟨hcomp, hσ, hdom⟩
      · simp only [hdom, ↓reduceIte] at hres
        cases hres
    · simp only [hcomp, ↓reduceIte, ite_self] at hres
      cases hres
  | succ fuel' ih =>
    intro σ C hσ hC σstar hres
    unfold extendSolution at hres
    by_cases hcomp : σ.IsComplete
    · simp only [hcomp, ↓reduceIte] at hres
      by_cases hdom : G.IsDominatingSet (σ.imgFinset : Set V)
      · simp only [hdom, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        exact ⟨hcomp, hσ, hdom⟩
      · simp only [hdom, ↓reduceIte] at hres
        cases hres
    · simp only [hcomp, ↓reduceIte] at hres
      by_cases hbound : strat.bound σ = true
      · simp only [hbound, ↓reduceIte] at hres
        cases hres
      · simp only [hbound] at hres
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        obtain ⟨l₁, c, l₂, hsplit, hrec, _⟩ := List.findSome?_eq_some_iff.1 hres
        have hcC : c ∈ C := by rw [hsplit]; simp
        have hσ' : (σ.assign c.1 c.2).IsPartialEmbedding G H := hC hcomp c hcC
        exact ih (σ.assign c.1 c.2) (strat.extCands (σ.assign c.1 c.2)) hσ'
          (fun hnc' ↦ hstep (σ.assign c.1 c.2) hnc' hσ') σstar hrec

/-- **Soundness of Algorithms 1 and 2 (`main.tex:301-365`)**: whenever `bnbSolve G strat` returns
`some σstar` under an embedding-preserving strategy, `σstar` defines a valid dominating
`H`-pattern embedding in `G`. -/
theorem bnbSolve_sound [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    {strat : BnBStrategy W V} (hpres : PreservesPartialEmb G H strat)
    {σstar : PartialAssignment W V} (hres : bnbSolve G strat = some σstar) :
    ∃ (hcomp : σstar.IsComplete) (hemb : σstar.IsPartialEmbedding G H),
      IsDominatingPatternEmb G H (σstar.toEmbedding hcomp hemb) := by
  have ⟨hcomp, hemb, hdom⟩ := extendSolution_sound
    (fun σ hnc hσ c hc ↦ (hpres.2 σ hnc hσ c hc).2)
    (Fintype.card W) PartialAssignment.empty strat.initCands
    (PartialAssignment.isPartialEmbedding_empty G H)
    (fun _ c hc ↦ hpres.1 c hc)
    σstar hres
  refine ⟨hcomp, hemb, ?_⟩
  rw [isDominatingPatternEmb_iff, PartialAssignment.range_toEmbedding,
    ← PartialAssignment.coe_imgFinset]
  exact hdom

private lemma extendSolution_complete [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    {strat : BnBStrategy W V} (hsafe : IsSafeBnBStrategy G H strat) :
    ∀ (fuel : ℕ) (σ : PartialAssignment W V) (C : List (W × V)),
      Fintype.card W - σ.domFinset.card ≤ fuel →
      σ.IsExtendable G H →
      (¬ σ.IsComplete →
        (∀ c ∈ C, σ c.1 = none) ∧
        ∃ c ∈ C, (σ.assign c.1 c.2).IsExtendable G H) →
      (extendSolution G strat fuel σ C).isSome = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ C hfuel hext _
    have hle : σ.domFinset.card ≤ Fintype.card W := by
      simpa using Finset.card_le_univ σ.domFinset
    have hcomp : σ.IsComplete := PartialAssignment.isComplete_iff_card_domFinset.2 (by omega)
    have hdom := imgFinset_isDominating_of_complete_extendable hcomp hext
    unfold extendSolution
    simp only [hcomp, ↓reduceIte, hdom, Option.isSome_some]
  | succ fuel' ih =>
    intro σ C hfuel hext hC
    unfold extendSolution
    by_cases hcomp : σ.IsComplete
    · have hdom := imgFinset_isDominating_of_complete_extendable hcomp hext
      simp only [hcomp, ↓reduceIte, hdom, Option.isSome_some]
    · have hbound : strat.bound σ = false := hsafe.2.2.2 σ hext
      simp only [hcomp, ↓reduceIte, hbound, Bool.false_eq_true]
      obtain ⟨hnone, c, hcC, hext'⟩ := hC hcomp
      have hcard' : (σ.assign c.1 c.2).domFinset.card = σ.domFinset.card + 1 :=
        PartialAssignment.card_domFinset_assign c.2 (hnone c hcC)
      have hsub_lt : σ.domFinset.card < Fintype.card W := by
        have hle : σ.domFinset.card ≤ Fintype.card W := by
          simpa using Finset.card_le_univ σ.domFinset
        exact lt_of_le_of_ne hle fun h ↦
          hcomp (PartialAssignment.isComplete_iff_card_domFinset.2 h)
      have hrec := ih (σ.assign c.1 c.2) (strat.extCands (σ.assign c.1 c.2)) (by omega) hext'
        (fun hnc' ↦ ⟨fun d hd ↦ (hsafe.1.2 _ hnc' hext'.isPartialEmbedding d hd).1,
          hsafe.2.2.1 _ hnc' hext'⟩)
      exact List.findSome?_isSome_iff.2 ⟨c, hcC, hrec⟩

/-- **Completeness of Algorithms 1 and 2 (`main.tex:301-365`)**: under a safe branching and
bounding strategy, if `G` has a dominating `H`-pattern then `bnbSolve G strat` finds one. -/
theorem bnbSolve_complete [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    {strat : BnBStrategy W V} (hsafe : IsSafeBnBStrategy G H strat)
    (hhas : HasDominatingPattern G H) :
    (bnbSolve G strat).isSome = true := by
  refine extendSolution_complete hsafe (Fintype.card W) PartialAssignment.empty strat.initCands
    (Nat.sub_le _ _) (PartialAssignment.isExtendable_empty_iff.2 hhas) ?_
  intro _
  exact ⟨fun c _ ↦ PartialAssignment.empty_apply c.1, hsafe.2.1 hhas⟩

/-- **Exact Correctness of Algorithms 1 and 2 (`main.tex:301-365`)**: under any safe strategy,
`bnbSolve G strat` succeeds iff `G` has a dominating `H`-pattern. -/
theorem bnbSolve_isSome_iff [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    {strat : BnBStrategy W V} (hsafe : IsSafeBnBStrategy G H strat) :
    (bnbSolve G strat).isSome = true ↔ HasDominatingPattern G H := by
  constructor
  · intro h
    obtain ⟨σstar, hres⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hcomp, hemb, hdom⟩ := bnbSolve_sound hsafe.1 hres
    exact hasDominatingPattern_iff_exists_emb.2 ⟨σstar.toEmbedding hcomp hemb, hdom⟩
  · exact bnbSolve_complete hsafe

/-- The computable `3`-scattered set pruning check (`main.tex:251-253,346`). -/
def threeScatteredBound [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (σ : PartialAssignment W V) : Bool :=
  decide (Fintype.card W < σ.imgFinset.card + (undominatedThreeScattered G S σ.imgFinset).card)

/-- Soundness of `threeScatteredBound`: whenever `S` is `3`-scattered, `threeScatteredBound`
never prunes an extendable partial assignment (`main.tex:251-253`). -/
theorem threeScatteredBound_safe [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} {S : Finset V}
    (hS : IsThreeScattered G (S : Set V)) {σ : PartialAssignment W V}
    (hext : σ.IsExtendable G H) :
    threeScatteredBound G S σ = false := by
  rw [threeScatteredBound, decide_eq_false_iff_not]
  intro hgt
  exact not_isExtendable_of_undominated_threeScattered_gt hS hgt hext

end AbstractBnB

section ProtoBnB

variable {V W : Type*}

/-- Two vertices `u₁, u₂` of `H` are **orbit-equivalent** if some automorphism `φ : H ≃g H`
maps `u₁` to `u₂` (`main.tex:379`). -/
def AreOrbitEquivalent (H : SimpleGraph W) (u₁ u₂ : W) : Prop :=
  ∃ φ : H ≃g H, φ u₁ = u₂

/-- Characterization of `AreOrbitEquivalent`. -/
theorem areOrbitEquivalent_iff {H : SimpleGraph W} {u₁ u₂ : W} :
    AreOrbitEquivalent H u₁ u₂ ↔ ∃ φ : H ≃g H, φ u₁ = u₂ := by
  rfl

/-- Orbit equivalence is an equivalence relation on `V(H)` (`main.tex:379`). -/
theorem areOrbitEquivalent_equivalence (H : SimpleGraph W) :
    Equivalence (AreOrbitEquivalent H) where
  refl u := ⟨RelIso.refl _, rfl⟩
  symm := fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, by rw [← hφ, RelIso.symm_apply_apply]⟩
  trans := fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₁.trans φ₂, by simp [h₁, h₂]⟩

/-- A list `V'` of pattern vertices is an **orbit cover** of `H` if it contains a representative
from every automorphism orbit of `H` (`main.tex:377-379`). -/
def IsOrbitCover (H : SimpleGraph W) (V' : List W) : Prop :=
  ∀ u : W, ∃ u' ∈ V', AreOrbitEquivalent H u' u

/-- Characterization of `IsOrbitCover`. -/
theorem isOrbitCover_iff {H : SimpleGraph W} {V' : List W} :
    IsOrbitCover H V' ↔ ∀ u : W, ∃ u' ∈ V', AreOrbitEquivalent H u' u := by
  rfl

/-- Initial candidate list `V' × nbrs` for Proto-BnB (`main.tex:377`). -/
def protoInitialCandidates (V' : List W) (nbrs : List V) : List (W × V) :=
  V'.flatMap fun u' ↦ nbrs.map (u', ·)

/-- **Orbit-Reduced Initial Candidate Safety (`main.tex:377-379`)**: for any vertex `v₀ : V`,
any list `nbrs` containing `N_G[v₀]`, and any orbit cover `V'` of `H`, the initial candidate set
`V' × nbrs` is safe for the empty partial assignment. -/
theorem protoInitialCandidates_safe [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {v₀ : V} {V' : List W} {nbrs : List V}
    (hcover : IsOrbitCover H V')
    (hnbrs : ∀ v : V, v ∈ closedNeighborSetOf G v₀ → v ∈ nbrs)
    (hhas : HasDominatingPattern G H) :
    ∃ c ∈ protoInitialCandidates V' nbrs,
      (PartialAssignment.empty.assign c.1 c.2).IsExtendable G H := by
  obtain ⟨τ, hτ⟩ := hasDominatingPattern_iff_exists_emb.1 hhas
  obtain ⟨u, huN⟩ := exists_mem_closedNeighbor_of_dominatingPattern hτ v₀
  obtain ⟨u', hu'V', φ, hφ⟩ := hcover u
  refine ⟨(u', τ u), ?_, ?_⟩
  · rw [protoInitialCandidates, List.mem_flatMap]
    exact ⟨u', hu'V', List.mem_map.2 ⟨τ u, hnbrs (τ u) huN, rfl⟩⟩
  · refine PartialAssignment.isExtendable_iff.2 ⟨τ.comp φ.toEmbedding,
      (isDominatingPatternEmb_comp_aut_iff τ φ).2 hτ, ?_⟩
    rw [PartialAssignment.assign_extendsToEmb_iff (PartialAssignment.empty_apply u')]
    refine ⟨PartialAssignment.empty_extendsToEmb _, ?_⟩
    change τ (φ u') = τ u
    rw [hφ]

/-- Every single-vertex assignment `(u, v)` from `empty` is a valid partial embedding. -/
theorem isPartialEmbedding_empty_assign [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (u : W) (v : V) :
    (PartialAssignment.empty.assign u v).IsPartialEmbedding G H := by
  rw [PartialAssignment.isPartialEmbedding_assign_iff
    (PartialAssignment.isPartialEmbedding_empty G H) (PartialAssignment.empty_apply u)]
  refine ⟨fun hv ↦ ?_, fun _ _ h ↦ by simp [PartialAssignment.empty_apply] at h⟩
  obtain ⟨w, hw⟩ := PartialAssignment.mem_img_iff.1 hv
  simp [PartialAssignment.empty_apply] at hw

/-- Pattern vertices preceding index `ℓ` in ordering `π` that are adjacent to `π ℓ`
(`N_{<ℓ}` in `main.tex:390`). -/
def protoNeighborsBefore {k : ℕ} (H : SimpleGraph W) [DecidableRel H.Adj]
    (π : Fin k ≃ W) (ℓ : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ i.val < ℓ.val ∧ H.Adj (π i) (π ℓ)

/-- Pattern vertices preceding index `ℓ` in ordering `π` that are non-adjacent to `π ℓ`
(`\overline{N_{<ℓ}}` in `main.tex:390`). -/
def protoNonNeighborsBefore {k : ℕ} (H : SimpleGraph W) [DecidableRel H.Adj]
    (π : Fin k ≃ W) (ℓ : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ i.val < ℓ.val ∧ ¬ H.Adj (π i) (π ℓ)

/-- Unfiltered Eq. (1) candidate set (`main.tex:388`) for pattern vertex `p_ℓ = π ℓ` given
partial assignment `σ`: vertices adjacent to `σ(p)` for all `p ∈ N_{<ℓ}` and non-adjacent to
`σ(p)` for all `p ∈ \overline{N_{<ℓ}}`. -/
def protoGuessSet [Fintype V] {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (π : Fin k ≃ W)
    (σ : PartialAssignment W V) (ℓ : Fin k) : Finset V :=
  Finset.univ.filter fun v ↦
    (∀ i ∈ protoNeighborsBefore H π ℓ, ∀ w, σ (π i) = some w → G.Adj w v) ∧
    (∀ i ∈ protoNonNeighborsBefore H π ℓ, ∀ w, σ (π i) = some w → ¬ G.Adj w v)

/-- Filtered Eq. (1) candidate set excluding already assigned target vertices (`main.tex:390`). -/
def protoFilteredGuesses [Fintype V] [Fintype W] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (π : Fin k ≃ W) (σ : PartialAssignment W V) (ℓ : Fin k) : Finset V :=
  protoGuessSet G H π σ ℓ \ σ.imgFinset

/-- Every index in `protoNeighborsBefore H π ℓ` strictly precedes `ℓ`. -/
theorem lt_of_mem_protoNeighborsBefore {k : ℕ} {H : SimpleGraph W} [DecidableRel H.Adj]
    {π : Fin k ≃ W} {ℓ i : Fin k} (hi : i ∈ protoNeighborsBefore H π ℓ) :
    i.val < ℓ.val :=
  (Finset.mem_filter.1 hi).2.1

/-- Explicit intersection/union form matching Equation (1) (`main.tex:388`): when `σ` assigns
every `π i` with `i < ℓ`, `v ∈ protoGuessSet G H π σ ℓ` iff `v` lies in the intersection of
open neighborhoods `N_G(σ(p))` for `p ∈ N_{<ℓ}` minus the union of `N_G(σ(p))` for
`p ∈ \overline{N_{<ℓ}}`. -/
theorem protoGuessSet_eq_inter_sdiff_union [Fintype V] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {π : Fin k ≃ W} {σ : PartialAssignment W V} {ℓ : Fin k}
    (hdom : ∀ i : Fin k, i.val < ℓ.val → (σ (π i)).isSome) :
    ∀ v : V, v ∈ protoGuessSet G H π σ ℓ ↔
      (∀ (i : Fin k) (hi : i ∈ protoNeighborsBefore H π ℓ),
        v ∈ G.neighborFinset ((σ (π i)).get (hdom i (lt_of_mem_protoNeighborsBefore hi)))) ∧
      v ∉ (protoNonNeighborsBefore H π ℓ).biUnion (fun i ↦
        (σ (π i)).toFinset.biUnion fun w ↦ G.neighborFinset w) := by
  intro v
  simp only [protoGuessSet, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Option.mem_toFinset, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi ↦ ?_, fun i hi w hw hadj ↦ h2 i hi w hw hadj⟩
    have hlt : i.val < ℓ.val := (Finset.mem_filter.1 hi).2.1
    exact h1 i hi _ (Option.some_get (hdom i hlt)).symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi w hw ↦ ?_, fun i hi w hw hadj ↦ h2 i hi w hw hadj⟩
    have hlt : i.val < ℓ.val := (Finset.mem_filter.1 hi).2.1
    have heq : (σ (π i)).get (hdom i hlt) = w := by simp [hw]
    simpa [heq] using h1 i hi

/-- **Exactness of Eq. (1) (`main.tex:388-397`)**: if `σ` is a valid partial embedding assigning
precisely `{π i | i < ℓ}`, then `v ∈ protoFilteredGuesses G H π σ ℓ` iff extending `σ` by
`π ℓ ↦ v` yields a valid partial embedding. -/
theorem mem_protoFilteredGuesses_iff_isPartialEmbedding [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {k : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {π : Fin k ≃ W} {σ : PartialAssignment W V} {ℓ : Fin k}
    (hemb : σ.IsPartialEmbedding G H)
    (hpref : ∀ i : Fin k, (σ (π i)).isSome ↔ i.val < ℓ.val) (v : V) :
    v ∈ protoFilteredGuesses G H π σ ℓ ↔
      (σ.assign (π ℓ) v).IsPartialEmbedding G H := by
  have hnone : σ (π ℓ) = none := by
    cases h : σ (π ℓ) with
    | none => rfl
    | some w =>
      have hlt : ℓ.val < ℓ.val := (hpref ℓ).1 (by simp [h])
      exact absurd hlt (Nat.lt_irrefl _)
  rw [PartialAssignment.isPartialEmbedding_assign_iff hemb hnone v]
  simp only [protoFilteredGuesses, Finset.mem_sdiff, protoGuessSet, Finset.mem_filter,
    Finset.mem_univ, true_and, PartialAssignment.mem_imgFinset_iff, PartialAssignment.mem_img_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnotimg⟩
    refine ⟨hnotimg, fun u' v' hu' ↦ ?_⟩
    let i := π.symm u'
    have hi_eq : π i = u' := π.apply_symm_apply u'
    have hilt : i.val < ℓ.val := (hpref i).1 (by simp [hi_eq, hu'])
    constructor
    · intro hgv
      by_contra hnh
      have hi_mem : i ∈ protoNonNeighborsBefore H π ℓ :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hilt, by
          rw [hi_eq, SimpleGraph.adj_comm]; exact hnh⟩
      exact h2 i hi_mem v' (hi_eq.symm ▸ hu') hgv.symm
    · intro hhu
      have hi_mem : i ∈ protoNeighborsBefore H π ℓ :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hilt, by
          rw [hi_eq, SimpleGraph.adj_comm]; exact hhu⟩
      exact (h1 i hi_mem v' (hi_eq.symm ▸ hu')).symm
  · rintro ⟨hnotimg, hadj⟩
    refine ⟨⟨?_, ?_⟩, hnotimg⟩
    · intro i hi w hw
      have hhi : H.Adj (π i) (π ℓ) := (Finset.mem_filter.1 hi).2.2
      exact ((hadj (π i) w hw).2 hhi.symm).symm
    · intro i hi w hw hgw
      have hnhi : ¬ H.Adj (π i) (π ℓ) := (Finset.mem_filter.1 hi).2.2
      exact hnhi ((hadj (π i) w hw).1 hgw.symm).symm

/-- Prefix candidate set up to depth `m` (used for sibling caching, `main.tex:395`). -/
def protoPrefixGuessSet [Fintype V] {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (π : Fin k ≃ W)
    (σ : PartialAssignment W V) (ℓ : Fin k) (m : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦
    (∀ i : Fin k, i.val < m → H.Adj (π i) (π ℓ) → ∀ w, σ (π i) = some w → G.Adj w v) ∧
    (∀ i : Fin k, i.val < m → ¬ H.Adj (π i) (π ℓ) → ∀ w, σ (π i) = some w → ¬ G.Adj w v)

/-- **Intermediate Cache Reuse Identity (`main.tex:395`)**: at depth `ℓ` with `0 < ℓ.val`,
`protoGuessSet` decomposes into the cached prefix `protoPrefixGuessSet ... (ℓ.val - 1)`
(independent of the vertex assigned to `p_{ℓ-1}`) intersected with or minus the neighbor finset
of `σ(p_{ℓ-1})`. -/
theorem protoGuessSet_cache_step [Fintype V] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {π : Fin k ≃ W} {σ : PartialAssignment W V} {ℓ : Fin k} (hℓ : 0 < ℓ.val)
    {w : V} (hw : σ (π ⟨ℓ.val - 1, by omega⟩) = some w) :
    protoGuessSet G H π σ ℓ =
      if H.Adj (π ⟨ℓ.val - 1, by omega⟩) (π ℓ) then
        protoPrefixGuessSet G H π σ ℓ (ℓ.val - 1) ∩ G.neighborFinset w
      else
        protoPrefixGuessSet G H π σ ℓ (ℓ.val - 1) \ G.neighborFinset w := by
  set prev : Fin k := ⟨ℓ.val - 1, by omega⟩
  have hprev_lt : prev.val < ℓ.val := by dsimp [prev]; omega
  ext v
  split_ifs with hadj
  · simp only [protoGuessSet, protoPrefixGuessSet, protoNeighborsBefore, protoNonNeighborsBefore,
      Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun i him hi x hx ↦ h1 i ⟨by omega, hi⟩ x hx,
        fun i him hi x hx ↦ h2 i ⟨by omega, hi⟩ x hx⟩,
        h1 prev ⟨hprev_lt, hadj⟩ w hw⟩
    · rintro ⟨⟨hp1, hp2⟩, hgw⟩
      refine ⟨fun i ⟨hil, hi⟩ x hx ↦ ?_, fun i ⟨hil, hi⟩ x hx ↦ ?_⟩
      · by_cases heq : i.val = ℓ.val - 1
        · have hfin : i = prev := Fin.ext heq
          rw [hfin, hw] at hx
          injection hx with hxw
          exact hxw ▸ hgw
        · exact hp1 i (by omega) hi x hx
      · by_cases heq : i.val = ℓ.val - 1
        · have hfin : i = prev := Fin.ext heq
          rw [hfin] at hi
          exact False.elim (hi hadj)
        · exact hp2 i (by omega) hi x hx
  · simp only [protoGuessSet, protoPrefixGuessSet, protoNeighborsBefore, protoNonNeighborsBefore,
      Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun i him hi x hx ↦ h1 i ⟨by omega, hi⟩ x hx,
        fun i him hi x hx ↦ h2 i ⟨by omega, hi⟩ x hx⟩,
        h2 prev ⟨hprev_lt, hadj⟩ w hw⟩
    · rintro ⟨⟨hp1, hp2⟩, hngw⟩
      refine ⟨fun i ⟨hil, hi⟩ x hx ↦ ?_, fun i ⟨hil, hi⟩ x hx ↦ ?_⟩
      · by_cases heq : i.val = ℓ.val - 1
        · have hfin : i = prev := Fin.ext heq
          rw [hfin] at hi
          exact False.elim (hadj hi)
        · exact hp1 i (by omega) hi x hx
      · by_cases heq : i.val = ℓ.val - 1
        · have hfin : i = prev := Fin.ext heq
          rw [hfin, hw] at hx
          injection hx with hxw
          exact hxw ▸ hngw
        · exact hp2 i (by omega) hi x hx

/-- The first unassigned index in ordering `π`, returning `none` iff `σ` is complete. -/
def firstUnassigned {k : ℕ} (π : Fin k ≃ W) (σ : PartialAssignment W V) : Option (Fin k) :=
  (List.finRange k).find? fun i ↦ (σ (π i)).isNone

/-- Proto-BnB extension candidates for a fixed ordering `π : Fin k ≃ W` (`main.tex:384-391`). -/
def protoExtCandsForOrder [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (π : Fin (Fintype.card W) ≃ W) (vsG : List V) (σ : PartialAssignment W V) : List (W × V) :=
  match firstUnassigned π σ with
  | none => []
  | some ℓ =>
    (vsG.filter fun v ↦ decide (v ∈ protoFilteredGuesses G H π σ ℓ)).map (π ℓ, ·)

/-- Branch-and-Bound strategy for a single orbit representative `u₀` with ordering `π` starting
at `u₀` (`π 0 = u₀`) and `3`-scattered set `S` (`main.tex:374-397`). -/
def protoBnBStrategyForOrder [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (π : Fin (Fintype.card W) ≃ W) (u₀ : W) (nbrs vsG : List V) (S : Finset V) :
    BnBStrategy W V where
  initCands := nbrs.map (u₀, ·)
  extCands := protoExtCandsForOrder G H π vsG
  bound := threeScatteredBound G S

/-- Full **Proto-BnB** solver (`main.tex:374-397`): loops over orbit representatives `u₀ ∈ V'`,
running Algorithm 1 with ordering `ord u₀` (satisfying `(ord u₀) 0 = u₀`), initial closed
neighborhood `nbrs` of `v₀`, and `3`-scattered bound `S`. -/
def protoBnBSolve [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (V' : List W) (ord : W → Fin (Fintype.card W) ≃ W) (nbrs vsG : List V) (S : Finset V) :
    Option (PartialAssignment W V) :=
  V'.findSome? fun u₀ ↦ bnbSolve G (protoBnBStrategyForOrder G H (ord u₀) u₀ nbrs vsG S)

private lemma firstUnassigned_spec {k : ℕ} {π : Fin k ≃ W} {σ : PartialAssignment W V}
    (hnc : ¬ σ.IsComplete) :
    ∃ ℓ : Fin k, firstUnassigned π σ = some ℓ ∧ σ (π ℓ) = none ∧
      ∀ j : Fin k, j.val < ℓ.val → (σ (π j)).isSome := by
  have hex : ∃ i ∈ List.finRange k, (σ (π i)).isNone = true := by
    by_contra hall
    push Not at hall
    apply hnc
    rw [PartialAssignment.isComplete_iff]
    intro u
    have h := hall (π.symm u) (List.mem_finRange _)
    rw [π.apply_symm_apply] at h
    cases hu : σ u with
    | none => simp [hu] at h
    | some _ => simp
  have hfind_some : (firstUnassigned π σ).isSome = true := by
    rw [firstUnassigned, List.find?_isSome]
    exact hex
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.1 hfind_some
  refine ⟨ℓ, hℓ, ?_, ?_⟩
  · have hpred := List.find?_some hℓ
    cases h : σ (π ℓ) with
    | none => rfl
    | some _ => simp [h] at hpred
  · intro j hjlt
    have hnot : (σ (π j)).isNone = false := by
      have hbef := List.find?_eq_some_iff_append.1 hℓ
      obtain ⟨_, l₁, l₂, heq, hnotl₁⟩ := hbef
      have hjmem : j ∈ l₁ := by
        have hget : ∀ m (hm : m < k), (List.finRange k)[m]'(by simp [hm]) = ⟨m, hm⟩ := by
          intro m hm; simp
        have hl₁len : l₁.length = ℓ.val := by
          have h1 : (List.finRange k)[l₁.length]'(by rw [heq]; simp) = ℓ := by
            simp [heq]
          have h2 : l₁.length < k := by
            have := congrArg List.length heq
            simp only [List.length_finRange, List.length_append, List.length_cons] at this
            omega
          have h3 := hget l₁.length h2
          rw [h1] at h3
          exact congrArg Fin.val h3.symm
        have hjget : l₁[j.val]'(by omega) = j := by
          have h1 : (List.finRange k)[j.val]'(by simp [j.isLt]) = l₁[j.val]'(by omega) := by
            simp [heq, List.getElem_append_left (by omega : j.val < l₁.length)]
          have h2 := hget j.val j.isLt
          rw [h1] at h2
          exact h2
        rw [← hjget]
        exact List.getElem_mem (by omega)
      have hfalse := hnotl₁ j hjmem
      simpa using hfalse
    cases h : σ (π j) with
    | none => simp [h] at hnot
    | some _ => simp

private lemma protoPrefix_preserved [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {π : Fin (Fintype.card W) ≃ W} {vsG : List V} {σ : PartialAssignment W V}
    (hpref : ∃ m ≤ Fintype.card W, ∀ i : Fin (Fintype.card W), (σ (π i)).isSome ↔ i.val < m)
    (hnc : ¬ σ.IsComplete) (hemb : σ.IsPartialEmbedding G H)
    {c : W × V} (hc : c ∈ protoExtCandsForOrder G H π vsG σ) :
    σ c.1 = none ∧ (σ.assign c.1 c.2).IsPartialEmbedding G H ∧
      ∃ m' ≤ Fintype.card W,
        ∀ i : Fin (Fintype.card W), ((σ.assign c.1 c.2) (π i)).isSome ↔ i.val < m' := by
  obtain ⟨ℓ, hℓ, hnone, hlt⟩ := firstUnassigned_spec hnc
  obtain ⟨m, hmle, hm⟩ := hpref
  have hℓm : ℓ.val = m := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · have hs := (hm ℓ).2 h1
      rw [hnone] at hs
      cases hs
    · set fm : Fin (Fintype.card W) := ⟨m, by omega⟩
      have hfm : fm.val = m := rfl
      have h1 := (hm fm).1 (hlt fm (by omega))
      omega
  have hprefℓ : ∀ i : Fin (Fintype.card W), (σ (π i)).isSome ↔ i.val < ℓ.val := by
    simpa [hℓm] using hm
  rw [protoExtCandsForOrder, hℓ] at hc
  obtain ⟨v, hvfilt, rfl⟩ := List.mem_map.1 hc
  have hvmem : v ∈ protoFilteredGuesses G H π σ ℓ :=
    of_decide_eq_true (List.mem_filter.1 hvfilt).2
  refine ⟨hnone, (mem_protoFilteredGuesses_iff_isPartialEmbedding hemb hprefℓ v).1 hvmem,
    ℓ.val + 1, by omega, fun i ↦ ?_⟩
  by_cases hi : i = ℓ
  · subst hi
    simp [PartialAssignment.assign_self]
  · have hne : π i ≠ π ℓ := fun h ↦ hi (π.injective h)
    rw [PartialAssignment.assign_of_ne σ hne, hprefℓ i]
    have hvalne : i.val ≠ ℓ.val := fun h ↦ hi (Fin.ext h)
    omega

/-- **Soundness and Completeness of Proto-BnB (`main.tex:374-397`)**: for any finite host graph
`G`, nonempty finite pattern `H`, vertex `v₀ : V`, orbit cover `V'` of `H`, family of vertex
orderings `ord` with `(ord u₀) 0 = u₀`, `3`-scattered set `S`, and lists `nbrs`/`vsG` covering
`N_G[v₀]` and `V`, `protoBnBSolve` returns a solution iff `G` has a dominating `H`-pattern. -/
theorem protoBnBSolve_isSome_iff [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {v₀ : V} {V' : List W} {ord : W → Fin (Fintype.card W) ≃ W}
    {nbrs vsG : List V} {S : Finset V}
    (hcover : IsOrbitCover H V')
    (hord : ∀ u₀ : W, (ord u₀) ⟨0, Fintype.card_pos⟩ = u₀)
    (hnbrs : ∀ v : V, v ∈ closedNeighborSetOf G v₀ → v ∈ nbrs)
    (hvsG : ∀ v : V, v ∈ vsG)
    (hS : IsThreeScattered G (S : Set V)) :
    (protoBnBSolve G H V' ord nbrs vsG S).isSome = true ↔ HasDominatingPattern G H := by
  have hprefix_sound : ∀ (u₀ : W) (fuel : ℕ) (σ : PartialAssignment W V) (C : List (W × V)),
      σ.IsPartialEmbedding G H →
      (∃ m ≤ Fintype.card W, ∀ i, (σ (ord u₀ i)).isSome ↔ i.val < m) →
      (¬ σ.IsComplete → ∀ c ∈ C,
        (σ.assign c.1 c.2).IsPartialEmbedding G H ∧
        ∃ m' ≤ Fintype.card W,
          ∀ i, ((σ.assign c.1 c.2) (ord u₀ i)).isSome ↔ i.val < m') →
      ∀ σstar,
        extendSolution G (protoBnBStrategyForOrder G H (ord u₀) u₀ nbrs vsG S) fuel σ C =
          some σstar →
        σstar.IsComplete ∧ σstar.IsPartialEmbedding G H ∧
          G.IsDominatingSet (σstar.imgFinset : Set V) := by
    intro u₀ fuel
    induction fuel with
    | zero =>
      intro σ C hσ _ _ σstar hres
      unfold extendSolution at hres
      by_cases hcomp : σ.IsComplete
      · simp only [hcomp, ↓reduceIte] at hres
        by_cases hdom : G.IsDominatingSet (σ.imgFinset : Set V)
        · simp only [hdom, ↓reduceIte, Option.some.injEq] at hres
          subst hres; exact ⟨hcomp, hσ, hdom⟩
        · simp only [hdom, ↓reduceIte] at hres; cases hres
      · simp only [hcomp, ↓reduceIte, ite_self] at hres
        cases hres
    | succ fuel' ih =>
      intro σ C hσ _ hC σstar hres
      unfold extendSolution at hres
      by_cases hcomp : σ.IsComplete
      · simp only [hcomp, ↓reduceIte] at hres
        by_cases hdom : G.IsDominatingSet (σ.imgFinset : Set V)
        · simp only [hdom, ↓reduceIte, Option.some.injEq] at hres
          subst hres; exact ⟨hcomp, hσ, hdom⟩
        · simp only [hdom, ↓reduceIte] at hres; cases hres
      · simp only [hcomp, ↓reduceIte] at hres
        by_cases hbound : (protoBnBStrategyForOrder G H (ord u₀) u₀ nbrs vsG S).bound σ = true
        · simp only [hbound, ↓reduceIte] at hres; cases hres
        · simp only [hbound] at hres
          simp only [Bool.false_eq_true, ↓reduceIte] at hres
          obtain ⟨_, c, _, hsplit, hrec, _⟩ := List.findSome?_eq_some_iff.1 hres
          have hcC : c ∈ C := by rw [hsplit]; simp
          obtain ⟨hσ', hpref'⟩ := hC hcomp c hcC
          exact ih (σ.assign c.1 c.2)
            (protoExtCandsForOrder G H (ord u₀) vsG (σ.assign c.1 c.2)) hσ' hpref'
            (fun hnc' d hd ↦
              let ⟨_, h1, h2⟩ := protoPrefix_preserved hpref' hnc' hσ' hd; ⟨h1, h2⟩)
            σstar hrec
  constructor
  · intro h
    obtain ⟨u₀, _, hu₀⟩ := List.findSome?_isSome_iff.1 h
    obtain ⟨σstar, hres⟩ := Option.isSome_iff_exists.1 hu₀
    have hinit : ∀ c ∈ (protoBnBStrategyForOrder G H (ord u₀) u₀ nbrs vsG S).initCands,
        (PartialAssignment.empty.assign c.1 c.2).IsPartialEmbedding G H ∧
        ∃ m' ≤ Fintype.card W,
          ∀ i, ((PartialAssignment.empty.assign c.1 c.2) (ord u₀ i)).isSome ↔ i.val < m' := by
      intro c hc
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hc
      refine ⟨isPartialEmbedding_empty_assign G H u₀ v, 1, Fintype.card_pos, fun i ↦ ?_⟩
      by_cases hi : i.val = 0
      · have h0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi
        rw [h0, hord u₀, PartialAssignment.assign_self]
        simp
      · have hne : ord u₀ i ≠ u₀ := by
          intro heq
          have : i = ⟨0, Fintype.card_pos⟩ := (ord u₀).injective (heq.trans (hord u₀).symm)
          exact hi (congrArg Fin.val this)
        rw [PartialAssignment.assign_of_ne _ hne, PartialAssignment.empty_apply]
        simp [hi]
    have ⟨hcomp, hemb, hdom⟩ := hprefix_sound u₀ (Fintype.card W) PartialAssignment.empty _
      (PartialAssignment.isPartialEmbedding_empty G H)
      ⟨0, Nat.zero_le _, fun _ ↦ by simp⟩
      (fun _ ↦ hinit) σstar hres
    refine hasDominatingPattern_iff_exists_emb.2 ⟨σstar.toEmbedding hcomp hemb, ?_⟩
    rw [isDominatingPatternEmb_iff, PartialAssignment.range_toEmbedding,
      ← PartialAssignment.coe_imgFinset]
    exact hdom
  · intro hhas
    obtain ⟨⟨u₀, v⟩, hmem, hext0⟩ := protoInitialCandidates_safe hcover hnbrs hhas
    rw [protoInitialCandidates, List.mem_flatMap] at hmem
    obtain ⟨u', hu'V', hmem'⟩ := hmem
    obtain ⟨v', hv'nbrs, hpair⟩ := List.mem_map.1 hmem'
    injection hpair with hu_eq hv_eq
    subst hu_eq; subst hv_eq
    rw [protoBnBSolve, List.findSome?_isSome_iff]
    refine ⟨u', hu'V', ?_⟩
    have hcomp_step : ∀ (fuel : ℕ) (σ : PartialAssignment W V) (C : List (W × V)),
        Fintype.card W - σ.domFinset.card ≤ fuel →
        σ.IsExtendable G H →
        (∃ m ≤ Fintype.card W, ∀ i, (σ (ord u' i)).isSome ↔ i.val < m) →
        (¬ σ.IsComplete →
          (∀ c ∈ C, σ c.1 = none) ∧
          ∃ c ∈ C, (σ.assign c.1 c.2).IsExtendable G H ∧
            ∃ m' ≤ Fintype.card W,
              ∀ i, ((σ.assign c.1 c.2) (ord u' i)).isSome ↔ i.val < m') →
        (extendSolution G (protoBnBStrategyForOrder G H (ord u') u' nbrs vsG S) fuel σ C).isSome =
          true := by
      intro fuel
      induction fuel with
      | zero =>
        intro σ C hfuel hext _ _
        have hle : σ.domFinset.card ≤ Fintype.card W := by
          simpa using Finset.card_le_univ σ.domFinset
        have hcomp : σ.IsComplete :=
          PartialAssignment.isComplete_iff_card_domFinset.2 (by omega)
        have hdom := imgFinset_isDominating_of_complete_extendable hcomp hext
        unfold extendSolution
        simp only [hcomp, ↓reduceIte, hdom, Option.isSome_some]
      | succ fuel' ih =>
        intro σ C hfuel hext _ hC
        unfold extendSolution
        by_cases hcomp : σ.IsComplete
        · have hdom := imgFinset_isDominating_of_complete_extendable hcomp hext
          simp only [hcomp, ↓reduceIte, hdom, Option.isSome_some]
        · have hbound : threeScatteredBound G S σ = false := threeScatteredBound_safe hS hext
          simp only [hcomp, ↓reduceIte, protoBnBStrategyForOrder, hbound, Bool.false_eq_true]
          obtain ⟨hnone, c, hcC, hext', hpref'⟩ := hC hcomp
          have hcard' : (σ.assign c.1 c.2).domFinset.card = σ.domFinset.card + 1 :=
            PartialAssignment.card_domFinset_assign c.2 (hnone c hcC)
          have hltW : σ.domFinset.card < Fintype.card W := by
            have hle : σ.domFinset.card ≤ Fintype.card W := by
              simpa using Finset.card_le_univ σ.domFinset
            exact lt_of_le_of_ne hle fun h ↦
              hcomp (PartialAssignment.isComplete_iff_card_domFinset.2 h)
          have hrec := ih (σ.assign c.1 c.2)
            (protoExtCandsForOrder G H (ord u') vsG (σ.assign c.1 c.2))
            (by omega) hext' hpref' (fun hnc' ↦ by
              obtain ⟨ℓ, hℓ, hℓnone, hℓlt⟩ := firstUnassigned_spec (π := ord u') hnc'
              obtain ⟨m', hm'le, hm'⟩ := hpref'
              have hℓm : ℓ.val = m' := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with h1 | h2
                · have hs := (hm' ℓ).2 h1; rw [hℓnone] at hs; cases hs
                · set fm' : Fin (Fintype.card W) := ⟨m', by omega⟩
                  have hfm' : fm'.val = m' := rfl
                  have h1 := (hm' fm').1 (hℓlt fm' (by omega))
                  omega
              have hprefℓ : ∀ i, ((σ.assign c.1 c.2) (ord u' i)).isSome ↔ i.val < ℓ.val := by
                simpa [hℓm] using hm'
              refine ⟨fun d hd ↦
                (protoPrefix_preserved ⟨m', hm'le, hm'⟩ hnc' hext'.isPartialEmbedding hd).1, ?_⟩
              obtain ⟨τ, hτdom, hτext⟩ := PartialAssignment.isExtendable_iff.1 hext'
              let vnext := τ (ord u' ℓ)
              have hext_next : ((σ.assign c.1 c.2).assign (ord u' ℓ) vnext).IsExtendable G H := by
                refine PartialAssignment.isExtendable_iff.2 ⟨τ, hτdom, ?_⟩
                rw [PartialAssignment.assign_extendsToEmb_iff hℓnone]
                exact ⟨hτext, rfl⟩
              have hvmem : vnext ∈ protoFilteredGuesses G H (ord u') (σ.assign c.1 c.2) ℓ :=
                (mem_protoFilteredGuesses_iff_isPartialEmbedding hext'.isPartialEmbedding hprefℓ
                  vnext).2 hext_next.isPartialEmbedding
              have hcmem : (ord u' ℓ, vnext) ∈
                  protoExtCandsForOrder G H (ord u') vsG (σ.assign c.1 c.2) := by
                rw [protoExtCandsForOrder, hℓ]
                exact List.mem_map.2
                  ⟨vnext, List.mem_filter.2 ⟨hvsG vnext, decide_eq_true hvmem⟩, rfl⟩
              exact ⟨(ord u' ℓ, vnext), hcmem, hext_next,
                (protoPrefix_preserved ⟨m', hm'le, hm'⟩ hnc' hext'.isPartialEmbedding hcmem).2.2⟩)
          exact List.findSome?_isSome_iff.2 ⟨c, hcC, hrec⟩
    refine hcomp_step (Fintype.card W) PartialAssignment.empty _ (Nat.sub_le _ _)
      (PartialAssignment.isExtendable_empty_iff.2 hhas) ⟨0, Nat.zero_le _, fun _ ↦ by simp⟩ ?_
    intro _
    refine ⟨fun c _ ↦ PartialAssignment.empty_apply c.1,
      (u', v'), List.mem_map.2 ⟨v', hv'nbrs, rfl⟩, hext0, 1, Fintype.card_pos, fun i ↦ ?_⟩
    by_cases hi : i.val = 0
    · have h0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi
      rw [h0, hord u', PartialAssignment.assign_self]
      simp
    · have hne : ord u' i ≠ u' := by
        intro heq
        have : i = ⟨0, Fintype.card_pos⟩ := (ord u').injective (heq.trans (hord u').symm)
        exact hi (congrArg Fin.val this)
      rw [PartialAssignment.assign_of_ne _ hne, PartialAssignment.empty_apply]
      simp [hi]

end ProtoBnB

end Papers.arxiv_2510_12232
