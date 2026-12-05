module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2504_06076.Concentration
public import Papers.arxiv_2504_06076.Defs
public import Papers.arxiv_2504_06076.Trajectory

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Semirandom $K_4^-$-Free Nibble Process, Filtration Events, and Stabilization Estimates

This module formalizes, in Lean with standard axioms, the semirandom $K_4^-$-free nibble process,
deterministic step invariants, and one-step Bernoulli coin probability space for Dhruv Mubayi and
Nicholas Spanier, *"$K_4^-$-free triple systems without large stars in the complement"*
(`arXiv:2504.06076v1`).

## Main declarations

- **Deterministic state and step operators**: `allTriples`, `NibbleState`, `initState`,
  `NibbleState.toHypergraph`, `badPairs`, `badTriples`, `badSets`, `isDisjointSubfamily`,
  `isMaximalDisjointSubfamily`, `selectDisjoint`, `sHat`, `closedOne`, `closedTwo`, `nextState`,
  `IsValidState`, `isValidState_initState`, `isValidState_nextState`.
- **One-step Bernoulli coin space**: `StepCoin`, `stepCoinParam`, `stepCoinMeasure`,
  `gammaFromCoin`, `yFromCoin`, `coinToNextState`, `gammaSubMeasure`, `subsetFromBool`,
  `integral_stepCoin_split_openEdges`, `integral_gammaFromCoin_eq_gammaSubMeasure`,
  `measureReal_gammaFromCoin_eq_gammaSubMeasure`, `indepFun_gammaFromCoin_inter_sdiff`,
  `measureReal_stepCoin_inter_le_of_cond_subset`.

## Source correspondence

- Section 2 (`main.tex` lines 134–216): `allTriples`, `NibbleState`, `initState`, `badPairs`,
  `badTriples`, `badSets`, `selectDisjoint`, `sHat`, `closedOne`, `closedTwo`, `nextState`,
  `IsValidState`, `isValidState_nextState`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Deterministic Nibble State, Bad Sets, Closure Operators, and Validity Invariant -/

section DeterministicStep

/-- All `3`-element subsets of `Fin N`. -/
def allTriples (N : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard 3

theorem allTriples_def (N : ℕ) :
    allTriples N = (Finset.univ : Finset (Fin N)).powersetCard 3 := rfl

@[simp, grind =]
theorem mem_allTriples_iff {N : ℕ} {e : Finset (Fin N)} :
    e ∈ allTriples N ↔ #e = 3 := by simp [allTriples_def, mem_powersetCard]

@[simp, grind =]
theorem card_allTriples (N : ℕ) : #(allTriples N) = N.choose 3 := by simp [allTriples_def]

/-- State `(E_i, H_i, O_i, Γ_i, Y_i)` of the semirandom $K_4^-$-free nibble process on `Fin N`. -/
@[ext]
structure NibbleState (N : ℕ) where
  /-- Cumulative set `E_i` of picked triples up to step `i`. -/
  picked : Finset (Finset (Fin N))
  /-- Cumulative $K_4^-$-free subcollection `H_i ⊆ E_i` of kept triples up to step `i`. -/
  kept : Finset (Finset (Fin N))
  /-- Remaining set `O_i` of open triples available at step `i`. -/
  openEdges : Finset (Finset (Fin N))
  /-- Set `Γ_i` of triples newly picked at step `i` (`Γ_0 = ∅`). -/
  lastGamma : Finset (Finset (Fin N))
  /-- Set `Y_i` of stabilization triples removed at step `i` (`Y_0 = ∅`). -/
  lastY : Finset (Finset (Fin N))
  deriving DecidableEq

/-- Canonical equivalence between `NibbleState N` and a 5-tuple of triple families. -/
def nibbleStateEquivTuple (N : ℕ) :
    NibbleState N ≃
      Finset (Finset (Fin N)) × Finset (Finset (Fin N)) × Finset (Finset (Fin N)) ×
        Finset (Finset (Fin N)) × Finset (Finset (Fin N)) where
  toFun st := (st.picked, st.kept, st.openEdges, st.lastGamma, st.lastY)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv st := by cases st; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

instance instFintypeNibbleState (N : ℕ) : Fintype (NibbleState N) :=
  Fintype.ofEquiv _ (nibbleStateEquivTuple N).symm

instance instMeasurableSpaceNibbleState (N : ℕ) : MeasurableSpace (NibbleState N) := ⊤

instance instDiscreteMeasurableSpaceNibbleState (N : ℕ) :
    DiscreteMeasurableSpace (NibbleState N) := ⟨fun _ ↦ trivial⟩

/-- Initial nibble state `(∅, ∅, allTriples N, ∅, ∅)` at step `0`. -/
def initState (N : ℕ) : NibbleState N := ⟨∅, ∅, allTriples N, ∅, ∅⟩

theorem initState_def (N : ℕ) : initState N = ⟨∅, ∅, allTriples N, ∅, ∅⟩ := rfl
@[simp, grind =] theorem initState_picked (N : ℕ) : (initState N).picked = ∅ := rfl
@[simp, grind =] theorem initState_kept (N : ℕ) : (initState N).kept = ∅ := rfl
@[simp, grind =] theorem initState_openEdges (N : ℕ) : (initState N).openEdges = allTriples N := rfl
@[simp, grind =] theorem initState_lastGamma (N : ℕ) : (initState N).lastGamma = ∅ := rfl
@[simp, grind =] theorem initState_lastY (N : ℕ) : (initState N).lastY = ∅ := rfl

/-- The `3`-uniform hypergraph on `Fin N` formed by the `3`-element members of `st.kept`. -/
def NibbleState.toHypergraph {N : ℕ} (st : NibbleState N) :
    TauCeti.UniformHypergraph 3 (Fin N) where
  edges := st.kept.filter (fun e ↦ #e = 3)
  edge_card := by intro e he; exact (mem_filter.mp he).2

export NibbleState (toHypergraph)

theorem NibbleState.toHypergraph_def {N : ℕ} (st : NibbleState N) :
    st.toHypergraph = ⟨st.kept.filter (fun e ↦ #e = 3), fun _ he ↦ (mem_filter.mp he).2⟩ := rfl

@[simp, grind =]
theorem NibbleState.edges_toHypergraph {N : ℕ} (st : NibbleState N) :
    st.toHypergraph.edges = st.kept.filter (fun e ↦ #e = 3) := rfl

theorem NibbleState.edges_toHypergraph_of_subset {N : ℕ} {st : NibbleState N}
    (h : st.kept ⊆ allTriples N) : st.toHypergraph.edges = st.kept :=
  filter_eq_self.mpr fun _ he ↦ mem_allTriples_iff.mp (h he)

/-- Pairs `{e, f} ⊆ Γ` of newly sampled triples completing a $K_4^-$ with some `g ∈ H`. -/
noncomputable def badPairs {N : ℕ} (H Γ : Finset (Finset (Fin N))) :
    Finset (Finset (Finset (Fin N))) := by
  classical
  exact ((Γ ×ˢ Γ).filter (fun p ↦ ∃ g ∈ H, IsK4MinusTriple p.1 p.2 g)).image
    (fun p ↦ ({p.1, p.2} : Finset (Finset (Fin N))))

theorem badPairs_def {N : ℕ} (H Γ : Finset (Finset (Fin N))) :
    badPairs H Γ = by
      classical
      exact ((Γ ×ˢ Γ).filter (fun p ↦ ∃ g ∈ H, IsK4MinusTriple p.1 p.2 g)).image
        (fun p ↦ ({p.1, p.2} : Finset (Finset (Fin N)))) := rfl

@[simp, grind =]
theorem mem_badPairs_iff {N : ℕ} {H Γ : Finset (Finset (Fin N))}
    {S : Finset (Finset (Fin N))} :
    S ∈ badPairs H Γ ↔
      ∃ e ∈ Γ, ∃ f ∈ Γ, (∃ g ∈ H, IsK4MinusTriple e f g) ∧ S = {e, f} := by
  classical
  rw [badPairs_def, mem_image]
  exact ⟨fun ⟨⟨e, f⟩, hp, hS⟩ ↦ by
      rcases mem_filter.mp hp with ⟨hpΓ, hg⟩; rcases mem_product.mp hpΓ with ⟨he, hf⟩
      exact ⟨e, he, f, hf, hg, hS.symm⟩,
    fun ⟨e, he, f, hf, hg, hS⟩ ↦
      ⟨(e, f), mem_filter.mpr ⟨mem_product.mpr ⟨he, hf⟩, hg⟩, hS.symm⟩⟩

theorem subset_and_card_of_mem_badPairs {N : ℕ} {H Γ : Finset (Finset (Fin N))}
    {S : Finset (Finset (Fin N))} (hS : S ∈ badPairs H Γ) : S ⊆ Γ ∧ #S = 2 := by
  rcases mem_badPairs_iff.mp hS with ⟨e, he, f, hf, ⟨_, _, htr⟩, rfl⟩
  exact ⟨insert_subset_iff.mpr ⟨he, singleton_subset_iff.mpr hf⟩,
    card_pair (isK4MinusTriple_iff.mp htr).2.2.2.1⟩

/-- Triples `{e, f, g} ⊆ Γ` of newly sampled triples forming a $K_4^-$. -/
noncomputable def badTriples {N : ℕ} (Γ : Finset (Finset (Fin N))) :
    Finset (Finset (Finset (Fin N))) := by
  classical
  exact ((Γ ×ˢ (Γ ×ˢ Γ)).filter (fun t ↦ IsK4MinusTriple t.1 t.2.1 t.2.2)).image
    (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Finset (Fin N))))

theorem badTriples_def {N : ℕ} (Γ : Finset (Finset (Fin N))) :
    badTriples Γ = by
      classical
      exact ((Γ ×ˢ (Γ ×ˢ Γ)).filter (fun t ↦ IsK4MinusTriple t.1 t.2.1 t.2.2)).image
        (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Finset (Fin N)))) := rfl

@[simp, grind =]
theorem mem_badTriples_iff {N : ℕ} {Γ : Finset (Finset (Fin N))}
    {S : Finset (Finset (Fin N))} :
    S ∈ badTriples Γ ↔
      ∃ e ∈ Γ, ∃ f ∈ Γ, ∃ g ∈ Γ, IsK4MinusTriple e f g ∧ S = {e, f, g} := by
  classical
  rw [badTriples_def, mem_image]
  exact ⟨fun ⟨⟨e, f, g⟩, ht, hS⟩ ↦ by
      rcases mem_filter.mp ht with ⟨htΓ, htr⟩
      rcases mem_product.mp htΓ with ⟨he, hfg⟩; rcases mem_product.mp hfg with ⟨hf, hg⟩
      exact ⟨e, he, f, hf, g, hg, htr, hS.symm⟩,
    fun ⟨e, he, f, hf, g, hg, htr, hS⟩ ↦
      ⟨(e, f, g), mem_filter.mpr ⟨mem_product.mpr ⟨he, mem_product.mpr ⟨hf, hg⟩⟩, htr⟩, hS.symm⟩⟩

theorem subset_and_card_of_mem_badTriples {N : ℕ} {Γ : Finset (Finset (Fin N))}
    {S : Finset (Finset (Fin N))} (hS : S ∈ badTriples Γ) : S ⊆ Γ ∧ #S = 3 := by
  rcases mem_badTriples_iff.mp hS with ⟨e, he, f, hf, g, hg, htr, rfl⟩
  rcases isK4MinusTriple_iff.mp htr with ⟨_, _, _, hef, heg, hfg, _⟩
  exact ⟨insert_subset_iff.mpr ⟨he, insert_subset_iff.mpr ⟨hf, singleton_subset_iff.mpr hg⟩⟩,
    by rw [← tripleEdge_def]; exact card_tripleEdge_eq_three_iff.mpr ⟨hef, heg, hfg⟩⟩

/-- Combined family `B_{i+1} = B^2_{i+1} ∪ B^3_{i+1}` of bad edge sets in `Γ`. -/
noncomputable def badSets {N : ℕ} (H Γ : Finset (Finset (Fin N))) :
    Finset (Finset (Finset (Fin N))) :=
  badPairs H Γ ∪ badTriples Γ

theorem badSets_def {N : ℕ} (H Γ : Finset (Finset (Fin N))) :
    badSets H Γ = badPairs H Γ ∪ badTriples Γ := rfl

@[simp, grind =]
theorem mem_badSets_iff {N : ℕ} {H Γ : Finset (Finset (Fin N))}
    {S : Finset (Finset (Fin N))} :
    S ∈ badSets H Γ ↔ S ∈ badPairs H Γ ∨ S ∈ badTriples Γ := mem_union

theorem subset_and_card_of_mem_badSets {N : ℕ} {H Γ : Finset (Finset (Fin N))}
    {S : Finset (Finset (Fin N))} (hS : S ∈ badSets H Γ) :
    S ⊆ Γ ∧ (#S = 2 ∨ #S = 3) := by
  rcases mem_badSets_iff.mp hS with h2 | h3
  · exact ⟨(subset_and_card_of_mem_badPairs h2).1, Or.inl (subset_and_card_of_mem_badPairs h2).2⟩
  · exact ⟨(subset_and_card_of_mem_badTriples h3).1,
      Or.inr (subset_and_card_of_mem_badTriples h3).2⟩

theorem nonempty_of_mem_badSets {N : ℕ} {H Γ : Finset (Finset (Fin N))}
    {S : Finset (Finset (Fin N))} (hS : S ∈ badSets H Γ) : S.Nonempty := by
  rcases (subset_and_card_of_mem_badSets hS).2 with hc | hc <;> exact card_pos.mp (by omega)

/-- Predicate that `D ⊆ B` is a pairwise-disjoint subcollection of `B`. -/
def isDisjointSubfamily {α : Type*} (B D : Finset (Finset α)) : Prop :=
  D ⊆ B ∧ (D : Set (Finset α)).PairwiseDisjoint id

theorem isDisjointSubfamily_def {α : Type*} (B D : Finset (Finset α)) :
    isDisjointSubfamily B D = (D ⊆ B ∧ (D : Set (Finset α)).PairwiseDisjoint id) := rfl

@[simp, grind =]
theorem isDisjointSubfamily_iff {α : Type*} {B D : Finset (Finset α)} :
    isDisjointSubfamily B D ↔ D ⊆ B ∧ (D : Set (Finset α)).PairwiseDisjoint id := Iff.rfl

/-- Predicate that `D ⊆ B` is a pairwise-disjoint subcollection meeting every member of `B`. -/
def isMaximalDisjointSubfamily {α : Type*} (B D : Finset (Finset α)) : Prop :=
  isDisjointSubfamily B D ∧ ∀ S ∈ B, ∃ T ∈ D, ¬ Disjoint S T

theorem isMaximalDisjointSubfamily_def {α : Type*} (B D : Finset (Finset α)) :
    isMaximalDisjointSubfamily B D =
      (isDisjointSubfamily B D ∧ ∀ S ∈ B, ∃ T ∈ D, ¬ Disjoint S T) := rfl

@[simp, grind =]
theorem isMaximalDisjointSubfamily_iff {α : Type*} {B D : Finset (Finset α)} :
    isMaximalDisjointSubfamily B D ↔
      isDisjointSubfamily B D ∧ ∀ S ∈ B, ∃ T ∈ D, ¬ Disjoint S T := Iff.rfl

theorem exists_max_card_disjointSubfamily {α : Type*} (B : Finset (Finset α)) :
    ∃ D : Finset (Finset α), isDisjointSubfamily B D ∧
      ∀ D' : Finset (Finset α), isDisjointSubfamily B D' → #D' ≤ #D := by
  classical
  let valid : Finset (Finset (Finset α)) :=
    B.powerset.filter (fun D ↦ (D : Set (Finset α)).PairwiseDisjoint id)
  obtain ⟨D, hD, hmax⟩ := exists_max_image valid Finset.card ⟨∅, by simp [valid]⟩
  rcases mem_filter.mp hD with ⟨hDB, hdisj⟩
  exact ⟨D, ⟨mem_powerset.mp hDB, hdisj⟩, fun D' hD' ↦
    hmax D' (mem_filter.mpr ⟨mem_powerset.mpr hD'.1, hD'.2⟩)⟩

/-- Canonical deterministic choice of a maximum-cardinality pairwise-disjoint subcollection
`D ⊆ B`. -/
noncomputable def selectDisjoint {α : Type*} (B : Finset (Finset α)) : Finset (Finset α) :=
  Classical.choose (exists_max_card_disjointSubfamily B)

theorem selectDisjoint_def {α : Type*} (B : Finset (Finset α)) :
    selectDisjoint B = Classical.choose (exists_max_card_disjointSubfamily B) := rfl

theorem isDisjointSubfamily_selectDisjoint {α : Type*} (B : Finset (Finset α)) :
    isDisjointSubfamily B (selectDisjoint B) :=
  (Classical.choose_spec (exists_max_card_disjointSubfamily B)).1

theorem selectDisjoint_subset {α : Type*} (B : Finset (Finset α)) :
    selectDisjoint B ⊆ B := (isDisjointSubfamily_selectDisjoint B).1

theorem pairwiseDisjoint_selectDisjoint {α : Type*} (B : Finset (Finset α)) :
    (selectDisjoint B : Set (Finset α)).PairwiseDisjoint id :=
  (isDisjointSubfamily_selectDisjoint B).2

theorem card_le_card_selectDisjoint {α : Type*} {B D : Finset (Finset α)}
    (hD : isDisjointSubfamily B D) : #D ≤ #(selectDisjoint B) :=
  (Classical.choose_spec (exists_max_card_disjointSubfamily B)).2 D hD

theorem isMaximalDisjointSubfamily_selectDisjoint {α : Type*}
    {B : Finset (Finset α)} (hB : ∀ S ∈ B, S.Nonempty) :
    isMaximalDisjointSubfamily B (selectDisjoint B) := by
  classical
  refine ⟨isDisjointSubfamily_selectDisjoint B, fun S hSB ↦ ?_⟩
  by_contra h_all; push Not at h_all
  have hS_notMem : S ∉ selectDisjoint B := fun hmem ↦
    (hB S hSB).ne_empty (disjoint_self.mp (h_all S hmem))
  have hcard := card_le_card_selectDisjoint ⟨insert_subset_iff.mpr ⟨hSB, selectDisjoint_subset B⟩,
    coe_insert S (selectDisjoint B) ▸
      (pairwiseDisjoint_selectDisjoint B).insert fun T hT _ ↦ h_all T hT⟩
  rw [card_insert_of_notMem hS_notMem] at hcard; omega

theorem exists_inter_nonempty_selectDisjoint_badSets {N : ℕ}
    {H Γ : Finset (Finset (Fin N))} {S : Finset (Finset (Fin N))} (hS : S ∈ badSets H Γ) :
    ∃ T ∈ selectDisjoint (badSets H Γ), (S ∩ T).Nonempty := by
  obtain ⟨T, hT, hnd⟩ :=
    (isMaximalDisjointSubfamily_selectDisjoint (fun _ ↦ nonempty_of_mem_badSets)).2 S hS
  exact ⟨T, hT, not_disjoint_iff_nonempty_inter.mp hnd⟩

/-- Open $K_4^-$-completion neighborhood
`\hat{S}_i(e) = {f ∈ O | ∃ g ∈ E, IsK4MinusTriple e f g}`. -/
noncomputable def sHat {N : ℕ} (E O : Finset (Finset (Fin N))) (e : Finset (Fin N)) :
    Finset (Finset (Fin N)) := by
  classical
  exact O.filter (fun f ↦ ∃ g ∈ E, IsK4MinusTriple e f g)

theorem sHat_def {N : ℕ} (E O : Finset (Finset (Fin N))) (e : Finset (Fin N)) :
    sHat E O e = by classical exact O.filter (fun f ↦ ∃ g ∈ E, IsK4MinusTriple e f g) := rfl

@[simp, grind =]
theorem mem_sHat_iff {N : ℕ} {E O : Finset (Finset (Fin N))} {e f : Finset (Fin N)} :
    f ∈ sHat E O e ↔ f ∈ O ∧ ∃ g ∈ E, IsK4MinusTriple e f g := by
  classical simp [sHat_def]

theorem sHat_subset {N : ℕ} (E O : Finset (Finset (Fin N))) (e : Finset (Fin N)) :
    sHat E O e ⊆ O := fun _ hf ↦ (mem_sHat_iff.mp hf).1

theorem notMem_sHat_self {N : ℕ} (E O : Finset (Finset (Fin N))) (e : Finset (Fin N)) :
    e ∉ sHat E O e := by
  rw [mem_sHat_iff]; rintro ⟨_, g, _, htr⟩; exact (isK4MinusTriple_iff.mp htr).2.2.2.1 rfl

theorem mem_sHat_comm {N : ℕ} {E O : Finset (Finset (Fin N))} {e f : Finset (Fin N)}
    (he : e ∈ O) (hf : f ∈ O) :
    f ∈ sHat E O e ↔ e ∈ sHat E O f := by
  simp only [mem_sHat_iff, he, hf, true_and]
  exact ⟨fun ⟨g, hg, htr⟩ ↦ ⟨g, hg, htr.comm12⟩, fun ⟨g, hg, htr⟩ ↦ ⟨g, hg, htr.comm12⟩⟩

/-- Newly closed open triples `C^1_{i+1} = {e ∈ O | (sHat E O e ∩ Γ).Nonempty}` of type `1`. -/
noncomputable def closedOne {N : ℕ} (E O Γ : Finset (Finset (Fin N))) :
    Finset (Finset (Fin N)) := by
  classical
  exact O.filter (fun e ↦ (sHat E O e ∩ Γ).Nonempty)

theorem closedOne_def {N : ℕ} (E O Γ : Finset (Finset (Fin N))) :
    closedOne E O Γ = by classical exact O.filter (fun e ↦ (sHat E O e ∩ Γ).Nonempty) := rfl

@[simp, grind =]
theorem mem_closedOne_iff {N : ℕ} {E O Γ : Finset (Finset (Fin N))} {e : Finset (Fin N)} :
    e ∈ closedOne E O Γ ↔ e ∈ O ∧ (sHat E O e ∩ Γ).Nonempty := by
  classical simp [closedOne_def]

/-- Newly closed open triples `C^2_{i+1} = {e ∈ O | ∃ f ∈ Γ, ∃ g ∈ Γ, IsK4MinusTriple e f g}`. -/
noncomputable def closedTwo {N : ℕ} (O Γ : Finset (Finset (Fin N))) :
    Finset (Finset (Fin N)) := by
  classical
  exact O.filter (fun e ↦ ∃ f ∈ Γ, ∃ g ∈ Γ, IsK4MinusTriple e f g)

theorem closedTwo_def {N : ℕ} (O Γ : Finset (Finset (Fin N))) :
    closedTwo O Γ = by
      classical exact O.filter (fun e ↦ ∃ f ∈ Γ, ∃ g ∈ Γ, IsK4MinusTriple e f g) := rfl

@[simp, grind =]
theorem mem_closedTwo_iff {N : ℕ} {O Γ : Finset (Finset (Fin N))} {e : Finset (Fin N)} :
    e ∈ closedTwo O Γ ↔ e ∈ O ∧ ∃ f ∈ Γ, ∃ g ∈ Γ, IsK4MinusTriple e f g := by
  classical simp [closedTwo_def]

/-- Deterministic one-step state transition `nextState st Γ Y`. -/
noncomputable def nextState {N : ℕ} (st : NibbleState N)
    (Γ Y : Finset (Finset (Fin N))) : NibbleState N where
  picked := st.picked ∪ (Γ ∩ st.openEdges)
  kept := st.kept ∪ ((Γ ∩ st.openEdges) \
    (selectDisjoint (badSets st.kept (Γ ∩ st.openEdges))).biUnion id)
  openEdges := st.openEdges \
    ((Γ ∩ st.openEdges) ∪ closedOne st.picked st.openEdges (Γ ∩ st.openEdges) ∪
      closedTwo st.openEdges (Γ ∩ st.openEdges) ∪ (Y ∩ st.openEdges))
  lastGamma := Γ ∩ st.openEdges
  lastY := Y ∩ st.openEdges

theorem nextState_def {N : ℕ} (st : NibbleState N) (Γ Y : Finset (Finset (Fin N))) :
    nextState st Γ Y =
      ⟨st.picked ∪ (Γ ∩ st.openEdges),
       st.kept ∪ ((Γ ∩ st.openEdges) \
         (selectDisjoint (badSets st.kept (Γ ∩ st.openEdges))).biUnion id),
       st.openEdges \
         ((Γ ∩ st.openEdges) ∪ closedOne st.picked st.openEdges (Γ ∩ st.openEdges) ∪
           closedTwo st.openEdges (Γ ∩ st.openEdges) ∪ (Y ∩ st.openEdges)),
       Γ ∩ st.openEdges, Y ∩ st.openEdges⟩ := rfl

@[simp, grind =]
theorem nextState_picked {N : ℕ} (st : NibbleState N) (Γ Y : Finset (Finset (Fin N))) :
    (nextState st Γ Y).picked = st.picked ∪ (Γ ∩ st.openEdges) := rfl

@[simp, grind =]
theorem nextState_kept {N : ℕ} (st : NibbleState N) (Γ Y : Finset (Finset (Fin N))) :
    (nextState st Γ Y).kept = st.kept ∪ ((Γ ∩ st.openEdges) \
      (selectDisjoint (badSets st.kept (Γ ∩ st.openEdges))).biUnion id) := rfl

@[simp, grind =]
theorem nextState_openEdges {N : ℕ} (st : NibbleState N) (Γ Y : Finset (Finset (Fin N))) :
    (nextState st Γ Y).openEdges = st.openEdges \
      ((Γ ∩ st.openEdges) ∪ closedOne st.picked st.openEdges (Γ ∩ st.openEdges) ∪
        closedTwo st.openEdges (Γ ∩ st.openEdges) ∪ (Y ∩ st.openEdges)) := rfl

@[simp, grind =]
theorem nextState_lastGamma {N : ℕ} (st : NibbleState N) (Γ Y : Finset (Finset (Fin N))) :
    (nextState st Γ Y).lastGamma = Γ ∩ st.openEdges := rfl

@[simp, grind =]
theorem nextState_lastY {N : ℕ} (st : NibbleState N) (Γ Y : Finset (Finset (Fin N))) :
    (nextState st Γ Y).lastY = Y ∩ st.openEdges := rfl

/-- Deterministic structural validity invariant of a `NibbleState N`: `3`-uniformity of all edge
components, `H_i ⊆ E_i`, disjointness of `E_i` and `O_i`, $K_4^-$-freeness of `H_i`, and absence
of $K_4^-$-triples with one edge in `O_i` and two edges in `E_i`. -/
def IsValidState (N : ℕ) (st : NibbleState N) : Prop :=
  (st.picked ⊆ allTriples N ∧ st.openEdges ⊆ allTriples N ∧
    st.lastGamma ⊆ allTriples N ∧ st.lastY ⊆ allTriples N) ∧
  st.kept ⊆ st.picked ∧
  Disjoint st.picked st.openEdges ∧
  IsK4MinusFree st.toHypergraph ∧
  ∀ e ∈ st.openEdges, ∀ f ∈ st.picked, ∀ g ∈ st.picked, ¬ IsK4MinusTriple e f g

theorem isValidState_def (N : ℕ) (st : NibbleState N) :
    IsValidState N st =
      ((st.picked ⊆ allTriples N ∧ st.openEdges ⊆ allTriples N ∧
        st.lastGamma ⊆ allTriples N ∧ st.lastY ⊆ allTriples N) ∧
      st.kept ⊆ st.picked ∧
      Disjoint st.picked st.openEdges ∧
      IsK4MinusFree st.toHypergraph ∧
      ∀ e ∈ st.openEdges, ∀ f ∈ st.picked, ∀ g ∈ st.picked, ¬ IsK4MinusTriple e f g) := rfl

theorem IsValidState.picked_subset {N : ℕ} {st : NibbleState N} (h : IsValidState N st) :
    st.picked ⊆ allTriples N := h.1.1

theorem IsValidState.openEdges_subset {N : ℕ} {st : NibbleState N} (h : IsValidState N st) :
    st.openEdges ⊆ allTriples N := h.1.2.1

theorem IsValidState.lastGamma_subset {N : ℕ} {st : NibbleState N} (h : IsValidState N st) :
    st.lastGamma ⊆ allTriples N := h.1.2.2.1

theorem IsValidState.lastY_subset {N : ℕ} {st : NibbleState N} (h : IsValidState N st) :
    st.lastY ⊆ allTriples N := h.1.2.2.2

theorem IsValidState.kept_subset_picked {N : ℕ} {st : NibbleState N} (h : IsValidState N st) :
    st.kept ⊆ st.picked := h.2.1

theorem IsValidState.kept_subset {N : ℕ} {st : NibbleState N} (h : IsValidState N st) :
    st.kept ⊆ allTriples N := h.kept_subset_picked.trans h.picked_subset

theorem IsValidState.disjoint_picked_openEdges {N : ℕ} {st : NibbleState N}
    (h : IsValidState N st) : Disjoint st.picked st.openEdges := h.2.2.1

theorem IsValidState.isK4MinusFree {N : ℕ} {st : NibbleState N} (h : IsValidState N st) :
    IsK4MinusFree st.toHypergraph := h.2.2.2.1

theorem IsValidState.not_isK4MinusTriple_openEdges {N : ℕ} {st : NibbleState N}
    (h : IsValidState N st) {e f g : Finset (Fin N)}
    (he : e ∈ st.openEdges) (hf : f ∈ st.picked) (hg : g ∈ st.picked) :
    ¬ IsK4MinusTriple e f g := h.2.2.2.2 e he f hf g hg

theorem IsValidState.edges_toHypergraph {N : ℕ} {st : NibbleState N} (h : IsValidState N st) :
    st.toHypergraph.edges = st.kept :=
  NibbleState.edges_toHypergraph_of_subset h.kept_subset

/-- The initial state `initState N` satisfies `IsValidState N`. -/
theorem isValidState_initState (N : ℕ) : IsValidState N (initState N) := by
  refine ⟨⟨empty_subset _, Subset.rfl, empty_subset _, empty_subset _⟩,
    Subset.rfl, disjoint_empty_left _, ?_, fun _ _ _ hf ↦ by simp at hf⟩
  rw [isK4MinusFree_iff_no_triple]
  rintro ⟨_, he₁, _⟩; simp [NibbleState.edges_toHypergraph] at he₁

/-- **Deterministic one-step preservation of `IsValidState`**. -/
theorem isValidState_nextState {N : ℕ} {st : NibbleState N} (hst : IsValidState N st)
    (Γ Y : Finset (Finset (Fin N))) : IsValidState N (nextState st Γ Y) := by
  set Γ' := Γ ∩ st.openEdges
  set D := selectDisjoint (badSets st.kept Γ')
  have hΓ'_open : Γ' ⊆ st.openEdges := inter_subset_right
  have hpicked_all : (nextState st Γ Y).picked ⊆ allTriples N :=
    union_subset hst.picked_subset (hΓ'_open.trans hst.openEdges_subset)
  have hkept_picked : (nextState st Γ Y).kept ⊆ (nextState st Γ Y).picked :=
    union_subset_union hst.kept_subset_picked sdiff_subset
  have hdisj_next : Disjoint (nextState st Γ Y).picked (nextState st Γ Y).openEdges :=
    disjoint_left.mpr fun e heP heO ↦ by
      rcases mem_sdiff.mp heO with ⟨he_open, he_not⟩
      rcases mem_union.mp heP with he_old | he_new
      · exact disjoint_left.mp hst.disjoint_picked_openEdges he_old he_open
      · exact he_not (subset_union_left (subset_union_left (subset_union_left he_new)))
  have href_pair : ∀ {a b c : Finset (Fin N)},
      a ∈ Γ' \ D.biUnion id → b ∈ Γ' \ D.biUnion id → c ∈ st.kept →
      ¬ IsK4MinusTriple a b c := fun {a b c} ha hb hc htr ↦ by
    obtain ⟨T, hTD, x, hx_inter⟩ := exists_inter_nonempty_selectDisjoint_badSets
      (mem_badSets_iff.mpr (Or.inl (mem_badPairs_iff.mpr
        ⟨a, (mem_sdiff.mp ha).1, b, (mem_sdiff.mp hb).1, ⟨c, hc, htr⟩, rfl⟩)))
    rcases mem_inter.mp hx_inter with ⟨hx_ab, hxT⟩
    have hx_biU : x ∈ D.biUnion id := mem_biUnion.mpr ⟨T, hTD, hxT⟩
    rcases mem_insert.mp hx_ab with rfl | hx_b
    · exact (mem_sdiff.mp ha).2 hx_biU
    · exact (mem_sdiff.mp hb).2 (mem_singleton.mp hx_b ▸ hx_biU)
  have hk4_free : IsK4MinusFree (nextState st Γ Y).toHypergraph := by
    rw [isK4MinusFree_iff_no_triple,
      NibbleState.edges_toHypergraph_of_subset (hkept_picked.trans hpicked_all)]
    rintro ⟨e₁, he₁, e₂, he₂, e₃, he₃, htr⟩
    rcases mem_union.mp he₁ with h1 | h1 <;>
      rcases mem_union.mp he₂ with h2 | h2 <;>
      rcases mem_union.mp he₃ with h3 | h3
    · have hno := isK4MinusFree_iff_no_triple.mp hst.isK4MinusFree
      rw [hst.edges_toHypergraph] at hno; exact hno ⟨e₁, h1, e₂, h2, e₃, h3, htr⟩
    · exact hst.not_isK4MinusTriple_openEdges (hΓ'_open (mem_sdiff.mp h3).1)
        (hst.kept_subset_picked h1) (hst.kept_subset_picked h2) htr.comm13.comm23
    · exact hst.not_isK4MinusTriple_openEdges (hΓ'_open (mem_sdiff.mp h2).1)
        (hst.kept_subset_picked h1) (hst.kept_subset_picked h3) htr.comm12
    · exact href_pair h2 h3 h1 htr.rotate
    · exact hst.not_isK4MinusTriple_openEdges (hΓ'_open (mem_sdiff.mp h1).1)
        (hst.kept_subset_picked h2) (hst.kept_subset_picked h3) htr
    · exact href_pair h1 h3 h2 htr.comm23
    · exact href_pair h1 h2 h3 htr
    · obtain ⟨T, hTD, x, hx_inter⟩ := exists_inter_nonempty_selectDisjoint_badSets
        (mem_badSets_iff.mpr (Or.inr (mem_badTriples_iff.mpr
          ⟨e₁, (mem_sdiff.mp h1).1, e₂, (mem_sdiff.mp h2).1, e₃, (mem_sdiff.mp h3).1, htr, rfl⟩)))
      rcases mem_inter.mp hx_inter with ⟨hx_abc, hxT⟩
      have hx_biU : x ∈ D.biUnion id := mem_biUnion.mpr ⟨T, hTD, hxT⟩
      simp only [mem_insert, mem_singleton] at hx_abc
      rcases hx_abc with rfl | rfl | rfl
      exacts [(mem_sdiff.mp h1).2 hx_biU, (mem_sdiff.mp h2).2 hx_biU, (mem_sdiff.mp h3).2 hx_biU]
  refine ⟨⟨hpicked_all, sdiff_subset.trans hst.openEdges_subset,
    hΓ'_open.trans hst.openEdges_subset, inter_subset_right.trans hst.openEdges_subset⟩,
    hkept_picked, hdisj_next, hk4_free, fun e heO f hfP g hgP htr ↦ ?_⟩
  rcases mem_sdiff.mp heO with ⟨he_open, he_not⟩
  rcases mem_union.mp hfP with hf_old | hf_new <;>
    rcases mem_union.mp hgP with hg_old | hg_new
  · exact hst.not_isK4MinusTriple_openEdges he_open hf_old hg_old htr
  · exact he_not (subset_union_left (subset_union_left (subset_union_right
      (mem_closedOne_iff.mpr ⟨he_open, g,
        mem_inter.mpr ⟨mem_sHat_iff.mpr ⟨hΓ'_open hg_new, f, hf_old, htr.comm23⟩, hg_new⟩⟩))))
  · exact he_not (subset_union_left (subset_union_left (subset_union_right
      (mem_closedOne_iff.mpr ⟨he_open, f,
        mem_inter.mpr ⟨mem_sHat_iff.mpr ⟨hΓ'_open hf_new, g, hg_old, htr⟩, hf_new⟩⟩))))
  · exact he_not (subset_union_left (subset_union_right
      (mem_closedTwo_iff.mpr ⟨he_open, f, hf_new, g, hg_new, htr⟩)))

end DeterministicStep

/-! ### 2. One-Step Bernoulli Coin Space, Pure-$\Gamma$ Marginals, and Open-Edge Splitting -/

section StepCoinSpace

/-- Clamps any real number `x` into `unitInterval` via `min (max x 0) 1`. -/
def clampUnitInterval (x : ℝ) : unitInterval :=
  ⟨min (max x 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩

theorem clampUnitInterval_def (x : ℝ) :
    clampUnitInterval x =
      ⟨min (max x 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ := rfl

@[simp, grind =]
theorem coe_clampUnitInterval_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnitInterval x : ℝ) = x := by
  simp [clampUnitInterval_def, max_eq_left hx.1, min_eq_left hx.2]

/-- Boolean product sample space `(↥st.openEdges ⊕ ↥st.openEdges) → Bool` for one nibble step. -/
abbrev StepCoin {N : ℕ} (st : NibbleState N) : Type :=
  (↥st.openEdges ⊕ ↥st.openEdges) → Bool

/-- Coordinate Bernoulli parameters on `StepCoin st` at step `i`. -/
noncomputable def stepCoinParam (N i : ℕ) (st : NibbleState N) :
    (↥st.openEdges ⊕ ↥st.openEdges) → unitInterval
  | Sum.inl _ => clampUnitInterval (probParam N)
  | Sum.inr e => clampUnitInterval (pHatParam N i #(sHat st.picked st.openEdges e.1))

theorem stepCoinParam_def (N i : ℕ) (st : NibbleState N)
    (j : ↥st.openEdges ⊕ ↥st.openEdges) :
    stepCoinParam N i st j =
      match j with
      | Sum.inl _ => clampUnitInterval (probParam N)
      | Sum.inr e => clampUnitInterval (pHatParam N i #(sHat st.picked st.openEdges e.1)) := rfl

@[simp, grind =]
theorem coe_stepCoinParam_inl {N : ℕ} (hN : 3 ≤ N) (i : ℕ) (st : NibbleState N)
    (e : ↥st.openEdges) :
    (stepCoinParam N i st (Sum.inl e) : ℝ) = probParam N :=
  coe_clampUnitInterval_of_mem ⟨probParam_nonneg N, probParam_le_one hN⟩

@[simp, grind =]
theorem coe_stepCoinParam_inr {N : ℕ} (hN : 3 ≤ N) (i : ℕ) (st : NibbleState N)
    (e : ↥st.openEdges) :
    (stepCoinParam N i st (Sum.inr e) : ℝ) =
      pHatParam N i #(sHat st.picked st.openEdges e.1) :=
  coe_clampUnitInterval_of_mem (pHatParam_mem_Icc hN i _)

/-- Product Bernoulli probability measure on `StepCoin st` at step `i`. -/
noncomputable def stepCoinMeasure (N i : ℕ) (st : NibbleState N) : Measure (StepCoin st) :=
  bernoulliPiMeasure (stepCoinParam N i st)

theorem stepCoinMeasure_def (N i : ℕ) (st : NibbleState N) :
    stepCoinMeasure N i st = bernoulliPiMeasure (stepCoinParam N i st) := rfl

instance instIsProbabilityMeasureStepCoinMeasure (N i : ℕ) (st : NibbleState N) :
    IsProbabilityMeasure (stepCoinMeasure N i st) := by
  rw [stepCoinMeasure_def]; infer_instance

/-- Decodes a Boolean assignment `u : ↥S → Bool` into `{e ∈ S | u ⟨e, he⟩ = true}`. -/
def subsetFromBool {α : Type*} (S : Finset α) (u : ↥S → Bool) : Finset α :=
  (S.attach.filter (fun e ↦ u e)).map (Function.Embedding.subtype _)

theorem subsetFromBool_def {α : Type*} (S : Finset α) (u : ↥S → Bool) :
    subsetFromBool S u = (S.attach.filter (fun e ↦ u e)).map (Function.Embedding.subtype _) := rfl

@[simp, grind =]
theorem mem_subsetFromBool_iff {α : Type*} {S : Finset α} {u : ↥S → Bool} {x : α} :
    x ∈ subsetFromBool S u ↔ ∃ hx : x ∈ S, u ⟨x, hx⟩ = true := by simp [subsetFromBool_def]

theorem mem_subsetFromBool_coe {α : Type*} {S : Finset α} (u : ↥S → Bool)
    (e : ↥S) : e.1 ∈ subsetFromBool S u ↔ u e = true := by simp [mem_subsetFromBool_iff, e.2]

theorem subsetFromBool_subset {α : Type*} (S : Finset α) (u : ↥S → Bool) :
    subsetFromBool S u ⊆ S := fun _ hx ↦ (mem_subsetFromBool_iff.mp hx).1

/-- Sampled subset `Γ_{i+1} ⊆ st.openEdges` read from left coordinates of `z : StepCoin st`. -/
def gammaFromCoin {N : ℕ} (st : NibbleState N) (z : StepCoin st) : Finset (Finset (Fin N)) :=
  subsetFromBool st.openEdges (fun e ↦ z (Sum.inl e))

theorem gammaFromCoin_def {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    gammaFromCoin st z = subsetFromBool st.openEdges (fun e ↦ z (Sum.inl e)) := rfl

@[simp, grind =]
theorem mem_gammaFromCoin_iff {N : ℕ} {st : NibbleState N} {z : StepCoin st}
    {e : Finset (Fin N)} :
    e ∈ gammaFromCoin st z ↔ ∃ he : e ∈ st.openEdges, z (Sum.inl ⟨e, he⟩) = true := by
  simp [gammaFromCoin_def]

theorem mem_gammaFromCoin_coe {N : ℕ} {st : NibbleState N} (z : StepCoin st)
    (e : ↥st.openEdges) : e.1 ∈ gammaFromCoin st z ↔ z (Sum.inl e) = true := by
  simp [gammaFromCoin_def]

theorem gammaFromCoin_subset {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    gammaFromCoin st z ⊆ st.openEdges := subsetFromBool_subset _ _

/-- Sampled stabilization subset `Y_{i+1} ⊆ st.openEdges` read from right coordinates of `z`. -/
def yFromCoin {N : ℕ} (st : NibbleState N) (z : StepCoin st) : Finset (Finset (Fin N)) :=
  subsetFromBool st.openEdges (fun e ↦ z (Sum.inr e))

theorem yFromCoin_def {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    yFromCoin st z = subsetFromBool st.openEdges (fun e ↦ z (Sum.inr e)) := rfl

@[simp, grind =]
theorem mem_yFromCoin_iff {N : ℕ} {st : NibbleState N} {z : StepCoin st}
    {e : Finset (Fin N)} :
    e ∈ yFromCoin st z ↔ ∃ he : e ∈ st.openEdges, z (Sum.inr ⟨e, he⟩) = true := by
  simp [yFromCoin_def]

theorem mem_yFromCoin_coe {N : ℕ} {st : NibbleState N} (z : StepCoin st)
    (e : ↥st.openEdges) : e.1 ∈ yFromCoin st z ↔ z (Sum.inr e) = true := by
  simp [yFromCoin_def]

theorem yFromCoin_subset {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    yFromCoin st z ⊆ st.openEdges := subsetFromBool_subset _ _

/-- Next nibble state produced from `st` by coin configuration `z : StepCoin st`. -/
noncomputable def coinToNextState {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    NibbleState N :=
  nextState st (gammaFromCoin st z) (yFromCoin st z)

theorem coinToNextState_def {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    coinToNextState st z = nextState st (gammaFromCoin st z) (yFromCoin st z) := rfl

@[simp, grind =]
theorem coinToNextState_picked {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    (coinToNextState st z).picked = st.picked ∪ gammaFromCoin st z := by
  simp [coinToNextState_def, inter_eq_left.mpr (gammaFromCoin_subset st z)]

@[simp, grind =]
theorem coinToNextState_kept {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    (coinToNextState st z).kept = st.kept ∪ (gammaFromCoin st z \
      (selectDisjoint (badSets st.kept (gammaFromCoin st z))).biUnion id) := by
  simp [coinToNextState_def, inter_eq_left.mpr (gammaFromCoin_subset st z)]

@[simp, grind =]
theorem coinToNextState_openEdges {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    (coinToNextState st z).openEdges = st.openEdges \
      (gammaFromCoin st z ∪ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪
        closedTwo st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z) := by
  simp [coinToNextState_def, inter_eq_left.mpr (gammaFromCoin_subset st z),
    inter_eq_left.mpr (yFromCoin_subset st z)]

@[simp, grind =]
theorem coinToNextState_lastGamma {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    (coinToNextState st z).lastGamma = gammaFromCoin st z := by
  simp [coinToNextState_def, inter_eq_left.mpr (gammaFromCoin_subset st z)]

@[simp, grind =]
theorem coinToNextState_lastY {N : ℕ} (st : NibbleState N) (z : StepCoin st) :
    (coinToNextState st z).lastY = yFromCoin st z := by
  simp [coinToNextState_def, inter_eq_left.mpr (yFromCoin_subset st z)]

/-- Homogeneous parameter `clampUnitInterval (probParam N)` on any triple subset `S`. -/
noncomputable def constProbParam (N : ℕ) (S : Finset (Finset (Fin N))) : ↥S → unitInterval :=
  fun _ ↦ clampUnitInterval (probParam N)

theorem constProbParam_def (N : ℕ) (S : Finset (Finset (Fin N))) (e : ↥S) :
    constProbParam N S e = clampUnitInterval (probParam N) := rfl

@[simp, grind =]
theorem coe_constProbParam {N : ℕ} (hN : 3 ≤ N) (S : Finset (Finset (Fin N))) (e : ↥S) :
    (constProbParam N S e : ℝ) = probParam N :=
  coe_clampUnitInterval_of_mem ⟨probParam_nonneg N, probParam_le_one hN⟩

/-- Homogeneous i.i.d. `Ber(probParam N)` product measure on `↥S → Bool`. -/
noncomputable def gammaSubMeasure (N : ℕ) (S : Finset (Finset (Fin N))) : Measure (↥S → Bool) :=
  bernoulliPiMeasure (constProbParam N S)

theorem gammaSubMeasure_def (N : ℕ) (S : Finset (Finset (Fin N))) :
    gammaSubMeasure N S = bernoulliPiMeasure (constProbParam N S) := rfl

instance instIsProbabilityMeasureGammaSubMeasure (N : ℕ) (S : Finset (Finset (Fin N))) :
    IsProbabilityMeasure (gammaSubMeasure N S) := by
  rw [gammaSubMeasure_def]; infer_instance

theorem iIndepFun_stepCoinCoord (N i : ℕ) (st : NibbleState N) :
    iIndepFun (bernoulliCoord (J := ↥st.openEdges ⊕ ↥st.openEdges)) (stepCoinMeasure N i st) := by
  rw [stepCoinMeasure_def]; exact iIndepFun_bernoulliCoord _

/-- Exact probability under `bernoulliPiMeasure p` that all coordinates in `K` equal `false`. -/
theorem bernoulliPiMeasure_real_forall_false {J : Type*} [Fintype J] (p : J → unitInterval)
    (K : Finset J) :
    (bernoulliPiMeasure p).real {z : J → Bool | ∀ j ∈ K, z j = false} =
      ∏ j ∈ K, (1 - (p j : ℝ)) := by
  classical
  have hind : ∀ (S : Finset J) (z : J → Bool),
      ({w : J → Bool | ∀ j ∈ S, w j = false} : Set (J → Bool)).indicator 1 z =
        ∏ j ∈ S, (1 - bernoulliCoord j z) := fun S z ↦ by
    by_cases hz : ∀ j ∈ S, z j = false
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      exact (Finset.prod_eq_one fun j hj ↦ by simp [bernoulliCoord_apply, hz j hj]).symm
    · rw [Set.indicator_of_notMem hz]; push Not at hz; rcases hz with ⟨j₀, hj₀, hzj₀⟩
      exact (Finset.prod_eq_zero hj₀
        (by simp [bernoulliCoord_apply, Bool.eq_true_of_not_eq_false hzj₀])).symm
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
  simp_rw [hind K]
  induction K using Finset.induction_on with
  | empty => simp [integral_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [integral_mul_of_disjoint_coords p ({a} : Set J)
      (fun _ _ h ↦ by simp [bernoulliCoord_apply, h a (Set.mem_singleton a)])
      (fun _ _ h ↦ Finset.prod_congr rfl fun j hj ↦ by
        simp [bernoulliCoord_apply, h j fun hja ↦ ha (hja ▸ hj)]),
      ih, integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_bernoulliCoord]

private def splitStepCoinEquiv {N : ℕ} (st : NibbleState N) (O₁ : Finset (Finset (Fin N))) :
    StepCoin st ≃
      (↥(st.openEdges ∩ O₁) → Bool) × (↥(st.openEdges \ O₁) → Bool) ×
        (↥st.openEdges → Bool) where
  toFun z :=
    (fun e ↦ z (Sum.inl ⟨e.1, (mem_inter.mp e.2).1⟩),
     fun e ↦ z (Sum.inl ⟨e.1, (mem_sdiff.mp e.2).1⟩),
     fun e ↦ z (Sum.inr e))
  invFun t j := match j with
    | Sum.inl e => if h : e.1 ∈ O₁ then t.1 ⟨e.1, mem_inter.mpr ⟨e.2, h⟩⟩
        else t.2.1 ⟨e.1, mem_sdiff.mpr ⟨e.2, h⟩⟩
    | Sum.inr e => t.2.2 e
  left_inv z := by
    ext (e | e)
    · by_cases h : e.1 ∈ O₁ <;> simp [h]
    · rfl
  right_inv := by
    rintro ⟨u₁, u₂, v⟩
    refine Prod.ext (funext fun e ↦ ?_) (Prod.ext (funext fun e ↦ ?_) rfl)
    · exact dite_eq_left_of_eq_true (eq_true (mem_inter.mp e.2).2)
    · exact dite_eq_right_of_eq_false (eq_false (mem_sdiff.mp e.2).2)

/-- **Iterated-expectation factorization of `gammaFromCoin` across `O₁` and
`st.openEdges \ O₁`**. -/
theorem integral_stepCoin_split_openEdges (N i : ℕ) (st : NibbleState N)
    (O₁ : Finset (Finset (Fin N)))
    (F : Finset (Finset (Fin N)) → Finset (Finset (Fin N)) → ℝ) :
    ∫ z, F (gammaFromCoin st z ∩ O₁) (gammaFromCoin st z \ O₁) ∂(stepCoinMeasure N i st) =
      ∫ u₁, (∫ u₂,
          F (subsetFromBool (st.openEdges ∩ O₁) u₁) (subsetFromBool (st.openEdges \ O₁) u₂)
            ∂(gammaSubMeasure N (st.openEdges \ O₁)))
        ∂(gammaSubMeasure N (st.openEdges ∩ O₁)) := by
  let E := splitStepCoinEquiv st O₁
  let p₁ := fun e : ↥(st.openEdges ∩ O₁) ↦ (constProbParam N (st.openEdges ∩ O₁) e : ℝ)
  let p₂ := fun e : ↥(st.openEdges \ O₁) ↦ (constProbParam N (st.openEdges \ O₁) e : ℝ)
  let pY := fun e : ↥st.openEdges ↦ (stepCoinParam N i st (Sum.inr e) : ℝ)
  have hmass : ∀ u₁ u₂ v,
      bernoulliMass (fun j ↦ (stepCoinParam N i st j : ℝ)) (E.symm (u₁, u₂, v)) =
        bernoulliMass p₁ u₁ * bernoulliMass p₂ u₂ * bernoulliMass pY v := fun u₁ u₂ v ↦ by
    classical
    rw [bernoulliMass_def, bernoulliMass_def, bernoulliMass_def, bernoulliMass_def,
      Fintype.prod_sum_type]
    congr 1
    let S₁ : Finset ↥st.openEdges := st.openEdges.attach.filter (fun e ↦ e.1 ∈ O₁)
    let S₂ : Finset ↥st.openEdges := st.openEdges.attach.filter (fun e ↦ e.1 ∉ O₁)
    have hunion : (Finset.univ : Finset ↥st.openEdges) = S₁ ∪ S₂ := by
      ext e; simp [S₁, S₂, em]
    have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun e h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_bij (fun e he ↦ ⟨e.1, mem_inter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩)
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, (mem_inter.mp b.2).1⟩,
          Finset.mem_filter.mpr ⟨mem_attach _ _, (mem_inter.mp b.2).2⟩, rfl⟩) fun e he ↦ ?_
      simp [E, splitStepCoinEquiv, (Finset.mem_filter.mp he).2, p₁, constProbParam_def,
        stepCoinParam_def]
    · refine Finset.prod_bij (fun e he ↦ ⟨e.1, mem_sdiff.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩)
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, (mem_sdiff.mp b.2).1⟩,
          Finset.mem_filter.mpr ⟨mem_attach _ _, (mem_sdiff.mp b.2).2⟩, rfl⟩) fun e he ↦ ?_
      simp [E, splitStepCoinEquiv, (Finset.mem_filter.mp he).2, p₂, constProbParam_def,
        stepCoinParam_def]
  have hset1 : ∀ u₁ u₂ v,
      gammaFromCoin st (E.symm (u₁, u₂, v)) ∩ O₁ = subsetFromBool (st.openEdges ∩ O₁) u₁ := by
    intro u₁ u₂ v; ext x
    simp only [mem_inter, mem_gammaFromCoin_iff, mem_subsetFromBool_iff, E, splitStepCoinEquiv]
    constructor
    · rintro ⟨⟨hxO, hval⟩, hx1⟩
      exact ⟨⟨hxO, hx1⟩, by simpa [hx1] using hval⟩
    · rintro ⟨⟨hxO, hx1⟩, hval⟩
      exact ⟨⟨hxO, by simpa [hx1] using hval⟩, hx1⟩
  have hset2 : ∀ u₁ u₂ v,
      gammaFromCoin st (E.symm (u₁, u₂, v)) \ O₁ = subsetFromBool (st.openEdges \ O₁) u₂ := by
    intro u₁ u₂ v; ext x
    simp only [mem_sdiff, mem_gammaFromCoin_iff, mem_subsetFromBool_iff, E, splitStepCoinEquiv]
    constructor
    · rintro ⟨⟨hxO, hval⟩, hx2⟩
      exact ⟨⟨hxO, hx2⟩, by simpa [hx2] using hval⟩
    · rintro ⟨⟨hxO, hx2⟩, hval⟩
      exact ⟨⟨hxO, by simpa [hx2] using hval⟩, hx2⟩
  have hsumY : ∑ v : ↥st.openEdges → Bool, bernoulliMass pY v = 1 := by
    have h1 : ∫ v, (1 : ℝ) ∂(bernoulliPiMeasure (fun e ↦ stepCoinParam N i st (Sum.inr e))) =
        1 := by simp
    rw [integral_bernoulliPiMeasure] at h1; simpa [pY] using h1
  rw [stepCoinMeasure_def, integral_bernoulliPiMeasure, ← Equiv.sum_comp E.symm]
  simp_rw [Fintype.sum_prod_type, hmass, hset1, hset2, gammaSubMeasure_def,
    integral_bernoulliPiMeasure]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hsumY, mul_one]; ring

/-- Pure-`Γ` expectation transfer from `stepCoinMeasure N i st` to `gammaSubMeasure`. -/
theorem integral_gammaFromCoin_eq_gammaSubMeasure (N i : ℕ) (st : NibbleState N)
    (G : Finset (Finset (Fin N)) → ℝ) :
    ∫ z, G (gammaFromCoin st z) ∂(stepCoinMeasure N i st) =
      ∫ u, G (subsetFromBool st.openEdges u) ∂(gammaSubMeasure N st.openEdges) := by
  have h := integral_stepCoin_split_openEdges N i st st.openEdges (fun Γ₁ _ ↦ G Γ₁)
  simp_rw [show ∀ z, gammaFromCoin st z ∩ st.openEdges = gammaFromCoin st z from
    fun z ↦ inter_eq_left.mpr (gammaFromCoin_subset st z), integral_const, probReal_univ,
    one_smul] at h
  rw [h]
  let e : ↥(st.openEdges ∩ st.openEdges) ≃ ↥st.openEdges :=
    Equiv.subtypeEquivRight fun _ ↦ mem_inter.trans and_self_iff
  let ePi : (↥(st.openEdges ∩ st.openEdges) → Bool) ≃ (↥st.openEdges → Bool) :=
    Equiv.piCongrLeft' (fun _ ↦ Bool) e
  rw [gammaSubMeasure_def, gammaSubMeasure_def, integral_bernoulliPiMeasure,
    integral_bernoulliPiMeasure, ← Equiv.sum_comp ePi]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  · rw [bernoulliMass_def, bernoulliMass_def]
    exact Fintype.prod_equiv e _ _ fun x ↦ by simp [ePi, constProbParam_def]
  · congr 1; ext x
    simp only [mem_subsetFromBool_iff, ePi, Equiv.piCongrLeft'_apply, e]
    constructor
    · rintro ⟨hx, hu⟩
      exact ⟨(mem_inter.mp hx).1, hu⟩
    · rintro ⟨hx, hu⟩
      exact ⟨mem_inter.mpr ⟨hx, hx⟩, hu⟩

/-- Pure-`Γ` event probability transfer from `stepCoinMeasure N i st` to `gammaSubMeasure`. -/
theorem measureReal_gammaFromCoin_eq_gammaSubMeasure (N i : ℕ) (st : NibbleState N)
    (P : Finset (Finset (Fin N)) → Prop) :
    (stepCoinMeasure N i st).real {z | P (gammaFromCoin st z)} =
      (gammaSubMeasure N st.openEdges).real {u | P (subsetFromBool st.openEdges u)} := by
  classical
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
    ← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
  simpa [Set.indicator_apply] using
    integral_gammaFromCoin_eq_gammaSubMeasure N i st (fun Γ ↦ if P Γ then (1 : ℝ) else 0)

/-- Independence of `gammaFromCoin st z ∩ O₁` and `gammaFromCoin st z \ O₁` under
`stepCoinMeasure N i st`. -/
theorem indepFun_gammaFromCoin_inter_sdiff (N i : ℕ) (st : NibbleState N)
    (O₁ : Finset (Finset (Fin N))) :
    IndepFun (fun z ↦ gammaFromCoin st z ∩ O₁) (fun z ↦ gammaFromCoin st z \ O₁)
      (stepCoinMeasure N i st) := by
  classical
  let S₁ : Finset (↥st.openEdges ⊕ ↥st.openEdges) :=
    (st.openEdges.attach.filter (fun e ↦ e.1 ∈ O₁)).map ⟨Sum.inl, Sum.inl_injective⟩
  let S₂ : Finset (↥st.openEdges ⊕ ↥st.openEdges) :=
    (st.openEdges.attach.filter (fun e ↦ e.1 ∉ O₁)).map ⟨Sum.inl, Sum.inl_injective⟩
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun j hj1 hj2 ↦ by
    rcases mem_map.mp hj1 with ⟨e₁, he₁, rfl⟩
    rcases mem_map.mp hj2 with ⟨e₂, he₂, hEq⟩
    cases Sum.inl.inj hEq; exact (mem_filter.mp he₂).2 (mem_filter.mp he₁).2
  have hInd := (iIndepFun_eval_bernoulliPiMeasure (stepCoinParam N i st)).indepFun_finset
    S₁ S₂ hdisj fun _ ↦ measurable_pi_apply _
  let g₁ : (↥S₁ → Bool) → Finset (Finset (Fin N)) := fun u ↦
    ((st.openEdges ∩ O₁).attach.filter (fun e ↦
      u ⟨Sum.inl ⟨e.1, (mem_inter.mp e.2).1⟩, mem_map.mpr
        ⟨⟨e.1, (mem_inter.mp e.2).1⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_inter.mp e.2).2⟩, rfl⟩⟩)).map
      (Function.Embedding.subtype _)
  let g₂ : (↥S₂ → Bool) → Finset (Finset (Fin N)) := fun u ↦
    ((st.openEdges \ O₁).attach.filter (fun e ↦
      u ⟨Sum.inl ⟨e.1, (mem_sdiff.mp e.2).1⟩, mem_map.mpr
        ⟨⟨e.1, (mem_sdiff.mp e.2).1⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_sdiff.mp e.2).2⟩, rfl⟩⟩)).map
      (Function.Embedding.subtype _)
  have heq1 : (fun z : StepCoin st ↦ gammaFromCoin st z ∩ O₁) =
      g₁ ∘ fun z (i : ↥S₁) ↦ z i.1 := by
    ext z x; simp only [Function.comp_apply, g₁, mem_inter, mem_gammaFromCoin_iff,
      mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨⟨hxO, hv⟩, hx1⟩; exact ⟨⟨hxO, hx1⟩, hv⟩
    · rintro ⟨⟨hxO, hx1⟩, hv⟩; exact ⟨⟨hxO, hv⟩, hx1⟩
  have heq2 : (fun z : StepCoin st ↦ gammaFromCoin st z \ O₁) =
      g₂ ∘ fun z (i : ↥S₂) ↦ z i.1 := by
    ext z x; simp only [Function.comp_apply, g₂, mem_sdiff, mem_gammaFromCoin_iff,
      mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨⟨hxO, hv⟩, hx2⟩; exact ⟨⟨hxO, hx2⟩, hv⟩
    · rintro ⟨⟨hxO, hx2⟩, hv⟩; exact ⟨⟨hxO, hv⟩, hx2⟩
  rw [stepCoinMeasure_def, heq1, heq2]
  exact hInd.comp Measurable.of_discrete Measurable.of_discrete

/-- **Conditional subset-split bound on `stepCoinMeasure`**. -/
theorem measureReal_stepCoin_inter_le_of_cond_subset (N i : ℕ) (st : NibbleState N)
    (O₁ : Finset (Finset (Fin N)))
    (A_event : Finset (Finset (Fin N)) → Prop)
    (B_event : Finset (Finset (Fin N)) → Finset (Finset (Fin N)) → Prop)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ Γ₁ : Finset (Finset (Fin N)), Γ₁ ⊆ st.openEdges ∩ O₁ → A_event Γ₁ →
      (gammaSubMeasure N (st.openEdges \ O₁)).real
        {u₂ | B_event Γ₁ (subsetFromBool (st.openEdges \ O₁) u₂)} ≤ ε) :
    (stepCoinMeasure N i st).real
        {z | A_event (gammaFromCoin st z ∩ O₁) ∧
          B_event (gammaFromCoin st z ∩ O₁) (gammaFromCoin st z \ O₁)} ≤
      ε * (stepCoinMeasure N i st).real {z | A_event (gammaFromCoin st z ∩ O₁)} ∧
    (stepCoinMeasure N i st).real
        {z | A_event (gammaFromCoin st z ∩ O₁) ∧
          B_event (gammaFromCoin st z ∩ O₁) (gammaFromCoin st z \ O₁)} ≤ ε := by
  classical
  have hmain : (stepCoinMeasure N i st).real
        {z | A_event (gammaFromCoin st z ∩ O₁) ∧
          B_event (gammaFromCoin st z ∩ O₁) (gammaFromCoin st z \ O₁)} ≤
      ε * (stepCoinMeasure N i st).real {z | A_event (gammaFromCoin st z ∩ O₁)} := by
    rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
      ← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
    have hpt1 : ∀ z : StepCoin st,
        ({w : StepCoin st | A_event (gammaFromCoin st w ∩ O₁) ∧
            B_event (gammaFromCoin st w ∩ O₁) (gammaFromCoin st w \ O₁)} : Set _).indicator 1 z =
          (if A_event (gammaFromCoin st z ∩ O₁) then (1 : ℝ) else 0) *
            (if B_event (gammaFromCoin st z ∩ O₁) (gammaFromCoin st z \ O₁) then 1 else 0) :=
      fun z ↦ by by_cases hA : A_event (gammaFromCoin st z ∩ O₁) <;>
        by_cases hB : B_event (gammaFromCoin st z ∩ O₁) (gammaFromCoin st z \ O₁) <;>
        simp [hA, hB]
    have hpt2 : ∀ z : StepCoin st,
        ({w : StepCoin st | A_event (gammaFromCoin st w ∩ O₁)} : Set _).indicator 1 z =
          if A_event (gammaFromCoin st z ∩ O₁) then (1 : ℝ) else 0 :=
      fun z ↦ by by_cases hA : A_event (gammaFromCoin st z ∩ O₁) <;> simp [hA]
    simp_rw [hpt1, hpt2]
    rw [integral_stepCoin_split_openEdges N i st O₁
      (fun Γ₁ Γ₂ ↦ (if A_event Γ₁ then (1 : ℝ) else 0) * (if B_event Γ₁ Γ₂ then 1 else 0)),
      integral_stepCoin_split_openEdges N i st O₁ (fun Γ₁ _ ↦ if A_event Γ₁ then (1 : ℝ) else 0),
      ← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun u₁ ↦ ?_
    dsimp only; rw [integral_const_mul, integral_const, probReal_univ, one_smul]
    by_cases hA : A_event (subsetFromBool (st.openEdges ∩ O₁) u₁)
    · simp only [hA, ↓reduceIte, one_mul, mul_one]
      have hprob : (∫ u₂, (if B_event (subsetFromBool (st.openEdges ∩ O₁) u₁)
            (subsetFromBool (st.openEdges \ O₁) u₂) then (1 : ℝ) else 0)
            ∂(gammaSubMeasure N (st.openEdges \ O₁))) =
          (gammaSubMeasure N (st.openEdges \ O₁)).real
            {u₂ | B_event (subsetFromBool (st.openEdges ∩ O₁) u₁)
              (subsetFromBool (st.openEdges \ O₁) u₂)} := by
        rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
        rfl
      exact hprob ▸ hcond _ (subsetFromBool_subset _ _) hA
    · simp [hA]
  exact ⟨hmain, hmain.trans (mul_le_of_le_one_right hε measureReal_le_one)⟩

end StepCoinSpace

end Papers.arxiv_2504_06076
