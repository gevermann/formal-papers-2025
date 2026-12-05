module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismar Volic, Leah Valentiner, "The topology
   of simple games", arXiv:2503.12578 (v1), https://arxiv.org/abs/2503.12578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12578.Correspondence
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import Mathlib.Tactic.FinCases

/-!
# Restrictions of Games, Compatible Coalitions, and Observability

This module formalizes Section 5 of Ismar Volic and Leah Valentiner,
*The topology of simple games* (`main.tex`, `arXiv:2503.12578v1`),
under standard Lean axioms.

## Main declarations

- `RestrictedSimpleGame`, `SimpleGame.restrictTo`, `RestrictedSimpleGame.restrict`,
  `SimpleGame.iRestricted`: simple games restricted to arbitrary coalition domains
  `D : Set (Finset ι)`, simplicial complexes `K`, and graph incompatibility complexes
  `I.indepComplex` (`I`-restricted games).
- `RestrictedSimpleGame.losingComplex`, `IsDoublyCompatible`: losing simplicial complex of a
  complex-restricted game and double compatibility (`W ⊆ K ∧ L ⊆ K`).
- `IsObservable`, `observableSet`, `observableWithVertices`,
  `isObservable_iff_mem_sdiff_alexanderDual`, `lowerSet_isObservable_iff_mem_sdiff_alexanderDual`:
  observability Definition `\label{def:observable coalition}`, Proposition `\label{P:Observable}`
  in both exact and vertex-retaining forms, Example `\label{Ex:AlexanderDual}`, the full-simplex
  special case, non-simplicial-complex counterexample, and restriction monotonicity.
- `hypergraphAlexanderDual`, `hypergraph_isObservable_iff`, `moderatorHypergraph`: hypergraph
  generalization of observability and Alexander duality (`main.tex:1329-1332`).
-/

@[expose] public section

namespace Papers.arxiv_2503_12578

section RestrictedGamesAndIncompatibility

variable {ι : Type*}

/-- A simple game restricted to a feasible domain `D : Set (Finset ι)`, retaining upward
monotonicity of winning coalitions within `D`. -/
@[ext]
structure RestrictedSimpleGame (D : Set (Finset ι)) where
  /-- Predicate deciding whether a feasible coalition wins. -/
  Wins : D → Prop
  /-- Upward monotonicity within the feasible domain `D`. -/
  wins_mono' : ∀ ⦃S T : D⦄, Wins S → S.1 ⊆ T.1 → Wins T

namespace RestrictedSimpleGame

/-- Upward monotonicity for `RestrictedSimpleGame`. -/
theorem wins_mono {D : Set (Finset ι)} (R : RestrictedSimpleGame D) ⦃S T : D⦄
    (hS : R.Wins S) (hST : S.1 ⊆ T.1) : R.Wins T :=
  R.wins_mono' hS hST

/-- A feasible coalition is losing in `R` if it does not win. -/
def IsLosing {D : Set (Finset ι)} (R : RestrictedSimpleGame D) (S : D) : Prop :=
  ¬ R.Wins S

lemma isLosing_def {D : Set (Finset ι)} (R : RestrictedSimpleGame D) :
    R.IsLosing = fun S ↦ ¬ R.Wins S :=
  rfl

@[simp, grind =]
lemma isLosing_iff {D : Set (Finset ι)} (R : RestrictedSimpleGame D) (S : D) :
    R.IsLosing S ↔ ¬ R.Wins S :=
  Iff.rfl

/-- Downward monotonicity of losing coalitions within `D`. -/
theorem isLosing_mono {D : Set (Finset ι)} (R : RestrictedSimpleGame D) ⦃S T : D⦄
    (hS : R.IsLosing S) (hTS : T.1 ⊆ S.1) : R.IsLosing T :=
  fun hT ↦ hS (R.wins_mono hT hTS)

/-- Restrict a domain game further from `D₂` to any sub-domain `D₁ ⊆ D₂`. -/
def restrict {D₁ D₂ : Set (Finset ι)} (R : RestrictedSimpleGame D₂) (h : D₁ ⊆ D₂) :
    RestrictedSimpleGame D₁ where
  Wins S := R.Wins ⟨S.1, h S.2⟩
  wins_mono' _ _ hS hST := R.wins_mono hS hST

lemma restrict_def {D₁ D₂ : Set (Finset ι)} (R : RestrictedSimpleGame D₂) (h : D₁ ⊆ D₂) :
    (R.restrict h).Wins = fun S ↦ R.Wins ⟨S.1, h S.2⟩ :=
  rfl

@[simp, grind =]
lemma restrict_wins_iff {D₁ D₂ : Set (Finset ι)} (R : RestrictedSimpleGame D₂) (h : D₁ ⊆ D₂)
    (S : D₁) : (R.restrict h).Wins S ↔ R.Wins ⟨S.1, h S.2⟩ :=
  Iff.rfl

/-- Characterization of losing coalitions under domain restriction. -/
lemma restrict_isLosing_iff {D₁ D₂ : Set (Finset ι)} (R : RestrictedSimpleGame D₂) (h : D₁ ⊆ D₂)
    (S : D₁) : (R.restrict h).IsLosing S ↔ R.IsLosing ⟨S.1, h S.2⟩ :=
  Iff.rfl

/-- The losing simplicial complex of a simple game restricted to a simplicial complex `K`. -/
def losingComplex (K : PreAbstractSimplicialComplex ι)
    (R : RestrictedSimpleGame (K : Set (Finset ι))) :
    PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | ∃ hσ : σ ∈ K, R.IsLosing ⟨σ, hσ⟩}
  isRelLowerSet_faces := fun {_} ⟨hσ, hL⟩ ↦
    ⟨(K.isRelLowerSet_faces hσ).1, fun {_} hτσ hτne ↦
      have hτK := (K.isRelLowerSet_faces hσ).2 hτσ hτne
      ⟨hτK, R.isLosing_mono hL hτσ⟩⟩

lemma losingComplex_def (K : PreAbstractSimplicialComplex ι)
    (R : RestrictedSimpleGame (K : Set (Finset ι))) :
    (R.losingComplex K).faces = {σ : Finset ι | ∃ hσ : σ ∈ K, R.IsLosing ⟨σ, hσ⟩} :=
  rfl

@[simp, grind =]
lemma mem_losingComplex_iff (K : PreAbstractSimplicialComplex ι)
    (R : RestrictedSimpleGame (K : Set (Finset ι))) {σ : Finset ι} :
    σ ∈ R.losingComplex K ↔ ∃ hσ : σ ∈ K, R.IsLosing ⟨σ, hσ⟩ :=
  Iff.rfl

/-- The losing complex of a `K`-restricted game is always a subcomplex of `K`. -/
theorem losingComplex_le (K : PreAbstractSimplicialComplex ι)
    (R : RestrictedSimpleGame (K : Set (Finset ι))) :
    R.losingComplex K ≤ K :=
  fun _ ⟨hσ, _⟩ ↦ hσ

/-- The winning coalition set of a `D`-restricted game inside `Finset ι`. -/
def winningSet {D : Set (Finset ι)} (R : RestrictedSimpleGame D) : Set (Finset ι) :=
  {σ : Finset ι | ∃ hσ : σ ∈ D, R.Wins ⟨σ, hσ⟩}

lemma winningSet_def {D : Set (Finset ι)} (R : RestrictedSimpleGame D) :
    R.winningSet = {σ : Finset ι | ∃ hσ : σ ∈ D, R.Wins ⟨σ, hσ⟩} :=
  rfl

@[simp, grind =]
lemma mem_winningSet_iff {D : Set (Finset ι)} (R : RestrictedSimpleGame D) {σ : Finset ι} :
    σ ∈ R.winningSet ↔ ∃ hσ : σ ∈ D, R.Wins ⟨σ, hσ⟩ :=
  Iff.rfl

end RestrictedSimpleGame

/-- Restrict an unrestricted simple game `G` to any feasible coalition domain `D`. -/
def SimpleGame.restrictTo (G : SimpleGame ι) (D : Set (Finset ι)) :
    RestrictedSimpleGame D where
  Wins S := G.Wins S.1
  wins_mono' _ _ hS hST := G.wins_mono hS hST

lemma SimpleGame.restrictTo_def (G : SimpleGame ι) (D : Set (Finset ι)) :
    (G.restrictTo D).Wins = fun S ↦ G.Wins S.1 :=
  rfl

@[simp, grind =]
lemma SimpleGame.restrictTo_wins_iff (G : SimpleGame ι) (D : Set (Finset ι)) (S : D) :
    (G.restrictTo D).Wins S ↔ G.Wins S.1 :=
  Iff.rfl

/-- Restricting a simple game `G` first to `D₂` and then to `D₁ ⊆ D₂` coincides with restricting
`G` directly to `D₁`. -/
theorem SimpleGame.restrictTo_restrict (G : SimpleGame ι) {D₁ D₂ : Set (Finset ι)}
    (h : D₁ ⊆ D₂) : (G.restrictTo D₂).restrict h = G.restrictTo D₁ :=
  rfl

/-- An `I`-restricted simple game: restrict `G` to coalitions of players containing no incompatible
pair (edge) of the simple graph `I`. -/
def SimpleGame.iRestricted (G : SimpleGame ι) (I : SimpleGraph ι) :
    RestrictedSimpleGame (I.indepComplex : Set (Finset ι)) :=
  G.restrictTo (I.indepComplex : Set (Finset ι))

lemma SimpleGame.iRestricted_def (G : SimpleGame ι) (I : SimpleGraph ι) :
    G.iRestricted I = G.restrictTo (I.indepComplex : Set (Finset ι)) :=
  rfl

@[simp, grind =]
lemma SimpleGame.iRestricted_wins_iff (G : SimpleGame ι) (I : SimpleGraph ι)
    (S : (I.indepComplex : Set (Finset ι))) :
    (G.iRestricted I).Wins S ↔ G.Wins S.1 :=
  Iff.rfl

/-- Equivalence between `I.indepComplex` and nonempty coalitions free of incompatible edges. -/
theorem mem_indepComplex_iff_forall_not_adj (I : SimpleGraph ι) {σ : Finset ι} :
    σ ∈ I.indepComplex ↔ σ.Nonempty ∧ ∀ ⦃u v : ι⦄, u ∈ σ → v ∈ σ → ¬ I.Adj u v := by
  rw [SimpleGraph.mem_indepComplex_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hind u v hu hv hadj
    exact hind (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hadj.ne hadj
  · intro hno u hu v hv _ hadj
    exact hno (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) hadj

/-- A coalition system with winning family `W` and losing family `L` is doubly compatible with
respect to a simplicial complex `K` of compatible players when both `W ⊆ K` and `L ⊆ K`. -/
def IsDoublyCompatible (K : PreAbstractSimplicialComplex ι)
    (W L : Set (Finset ι)) : Prop :=
  W ⊆ (K : Set (Finset ι)) ∧ L ⊆ (K : Set (Finset ι))

lemma isDoublyCompatible_def (K : PreAbstractSimplicialComplex ι)
    (W L : Set (Finset ι)) :
    IsDoublyCompatible K W L = (W ⊆ (K : Set (Finset ι)) ∧ L ⊆ (K : Set (Finset ι))) :=
  rfl

@[simp, grind =]
lemma isDoublyCompatible_iff (K : PreAbstractSimplicialComplex ι)
    (W L : Set (Finset ι)) :
    IsDoublyCompatible K W L ↔ W ⊆ (K : Set (Finset ι)) ∧ L ⊆ (K : Set (Finset ι)) :=
  Iff.rfl

/-- Any game defined on a feasibility complex `K` has both its winning coalitions and its losing
complex contained in `K` (doubly compatible with respect to `K`). -/
theorem RestrictedSimpleGame.isDoublyCompatible (K : PreAbstractSimplicialComplex ι)
    (R : RestrictedSimpleGame (K : Set (Finset ι))) :
    IsDoublyCompatible K R.winningSet (R.losingComplex K : Set (Finset ι)) :=
  ⟨fun _ ⟨hσ, _⟩ ↦ hσ, fun _ ⟨hσ, _⟩ ↦ hσ⟩

end RestrictedGamesAndIncompatibility

section ObservableCoalitions

variable {ι : Type*}

/-- A feasible coalition `σ ∈ K` is observable if its complement `σᶜ` is also feasible
(`σᶜ ∈ K`). -/
def IsObservable [Fintype ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : Prop :=
  σ ∈ K ∧ σᶜ ∈ K

lemma isObservable_def [Fintype ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    IsObservable K σ = (σ ∈ K ∧ σᶜ ∈ K) :=
  rfl

@[simp, grind =]
lemma isObservable_iff [Fintype ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    IsObservable K σ ↔ σ ∈ K ∧ σᶜ ∈ K :=
  Iff.rfl

/-- The set of literal observable coalitions of `K`. -/
def observableSet [Fintype ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) : Set (Finset ι) :=
  {σ : Finset ι | IsObservable K σ}

lemma observableSet_def [Fintype ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) :
    observableSet K = {σ : Finset ι | IsObservable K σ} :=
  rfl

@[simp, grind =]
lemma mem_observableSet_iff [Fintype ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    σ ∈ observableSet K ↔ σ ∈ K ∧ σᶜ ∈ K :=
  Iff.rfl

/-- Taking complements preserves literal observability. -/
theorem isObservable_compl_iff [Fintype ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    IsObservable K σᶜ ↔ IsObservable K σ := by
  rw [isObservable_iff, isObservable_iff, compl_compl, and_comm]

/-- Vertex-retaining difference retaining all singletons of `K` together with all faces of `K` not
belonging to `K.alexanderDual`. -/
def observableWithVertices (K : PreAbstractSimplicialComplex ι) : Set (Finset ι) :=
  {σ : Finset ι | σ ∈ K ∧ (σ.card = 1 ∨ σ ∉ K.alexanderDual)}

lemma observableWithVertices_def (K : PreAbstractSimplicialComplex ι) :
    observableWithVertices K =
      {σ : Finset ι | σ ∈ K ∧ (σ.card = 1 ∨ σ ∉ K.alexanderDual)} :=
  rfl

@[simp, grind =]
lemma mem_observableWithVertices_iff (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    σ ∈ observableWithVertices K ↔ σ ∈ K ∧ (σ.card = 1 ∨ σ ∉ K.alexanderDual) :=
  Iff.rfl

/-- Exact characterization of literal observability: a coalition `σ` is observable in `K` iff
`σ ∈ K`, `σ ∉ K.alexanderDual`, and `σ ≠ Finset.univ`. -/
theorem isObservable_iff_mem_sdiff_alexanderDual [Fintype ι]
    [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    IsObservable K σ ↔ σ ∈ K ∧ σ ∉ K.alexanderDual ∧ σ ≠ Finset.univ := by
  rw [isObservable_iff, PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff]
  constructor
  · rintro ⟨hσK, hσcK⟩
    refine ⟨hσK, fun ⟨_, _, hnot⟩ ↦ hnot hσcK, ?_⟩
    intro huniv
    have hc : σᶜ = ∅ := by simp [huniv]
    rw [hc] at hσcK
    exact (K.isRelLowerSet_faces hσcK).1.ne_empty rfl
  · rintro ⟨hσK, hnot, huniv⟩
    refine ⟨hσK, ?_⟩
    by_contra hσcK
    exact hnot ⟨(K.isRelLowerSet_faces hσK).1, huniv, hσcK⟩

/-- Unconditional lower-set observability characterization: for any `F : LowerSet (Set ι)`,
`S ∈ F ∧ Sᶜ ∈ F ↔ S ∈ F ∧ S ∉ F.alexanderDual`. -/
theorem lowerSet_isObservable_iff_mem_sdiff_alexanderDual (F : LowerSet (Set ι)) (S : Set ι) :
    (S ∈ F ∧ Sᶜ ∈ F) ↔ S ∈ F ∧ S ∉ F.alexanderDual := by
  rw [LowerSet.mem_alexanderDual_iff, not_not]

/-- Comparison with the vertex-retaining convention: on non-singleton, non-universal coalitions `σ`,
`σ ∈ observableWithVertices K ↔ IsObservable K σ`. -/
theorem mem_observableWithVertices_iff_isObservable [Fintype ι]
    [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) {σ : Finset ι}
    (h1 : σ.card ≠ 1) (hu : σ ≠ Finset.univ) :
    σ ∈ observableWithVertices K ↔ IsObservable K σ := by
  rw [mem_observableWithVertices_iff, isObservable_iff_mem_sdiff_alexanderDual]
  simp [h1, hu]

/-- Computation of the vertex-retaining difference `observableWithVertices` on `alexDualExample`:
its elements are `{0}, {1}, {2}, {3}, {0, 3}, {1, 2}`. -/
theorem alexDualExample_observableWithVertices_eq :
    observableWithVertices alexDualExample.toPreAbstractSimplicialComplex =
      (({{0}, {1}, {2}, {3}, {0, 3}, {1, 2}} :
        Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
  refine Set.ext fun σ ↦ ?_
  rw [mem_observableWithVertices_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_alexDualExample_iff,
    mem_alexDualExample_alexanderDual_iff, Finset.mem_coe]
  revert σ
  decide

/-- Literal observable coalitions of `alexDualExample`: only the complementary pair `{0, 3}` and
`{1, 2}` has both the coalition and its complement in `alexDualExample`. -/
theorem alexDualExample_observableSet_eq :
    observableSet alexDualExample.toPreAbstractSimplicialComplex =
      (({{0, 3}, {1, 2}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
  refine Set.ext fun σ ↦ ?_
  rw [mem_observableSet_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_alexDualExample_iff, mem_alexDualExample_iff, Finset.mem_coe]
  revert σ
  decide

/-- In `alexDualExample`, no singleton vertex coalition is literally observable because every
3-element subset lies outside `alexDualExample`. -/
theorem singleton_not_isObservable_alexDualExample (v : Fin 4) :
    ¬ IsObservable alexDualExample.toPreAbstractSimplicialComplex {v} := by
  rw [isObservable_iff, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_alexDualExample_iff, mem_alexDualExample_iff]
  fin_cases v <;> decide

private lemma mem_pre_top_iff' {σ : Finset ι} :
    σ ∈ (⊤ : PreAbstractSimplicialComplex ι) ↔ σ.Nonempty := by
  rw [← AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_top_iff]

/-- The Alexander dual of the full complex `⊤` is `⊥`. -/
theorem alexanderDual_top_eq_bot :
    (⊤ : PreAbstractSimplicialComplex ι).alexanderDual = ⊥ := by
  refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, False.elim⟩
  rw [PreAbstractSimplicialComplex.mem_alexanderDual_iff,
    PreAbstractSimplicialComplex.faceIdeal_top] at hσ
  exact hσ.2 LowerSet.mem_top

/-- `observableWithVertices ⊤` recovers all faces of `⊤`. -/
theorem observableWithVertices_top_eq :
    observableWithVertices (⊤ : PreAbstractSimplicialComplex ι) =
      ((⊤ : PreAbstractSimplicialComplex ι) : Set (Finset ι)) := by
  refine Set.ext fun σ ↦ ?_
  rw [mem_observableWithVertices_iff, alexanderDual_top_eq_bot]
  constructor
  · exact fun h ↦ h.1
  · intro hσ
    exact ⟨hσ, Or.inr False.elim⟩

/-- Exact literal observability on `⊤`: every nonempty proper coalition is literally observable. -/
theorem observableSet_top_eq [Fintype ι] [DecidableEq ι] :
    observableSet (⊤ : PreAbstractSimplicialComplex ι) =
      {σ : Finset ι | σ.Nonempty ∧ σ ≠ Finset.univ} := by
  refine Set.ext fun σ ↦ ?_
  rw [mem_observableSet_iff, mem_pre_top_iff', mem_pre_top_iff', Set.mem_ofPred_eq,
    Finset.nonempty_iff_ne_empty]
  simp [Finset.nonempty_iff_ne_empty]

/-- Even on `⊤` over any nonempty finite vertex set, the grand coalition `Finset.univ` belongs to
`observableWithVertices ⊤` while failing `IsObservable ⊤` (since `∅ ∉ ⊤`). -/
theorem top_univ_mem_observableWithVertices_not_isObservable [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    (Finset.univ : Finset ι) ∈ observableWithVertices (⊤ : PreAbstractSimplicialComplex ι) ∧
      ¬ IsObservable (⊤ : PreAbstractSimplicialComplex ι) Finset.univ := by
  rw [observableWithVertices_top_eq, SetLike.mem_coe, mem_pre_top_iff',
    isObservable_iff, mem_pre_top_iff', Finset.compl_univ]
  exact ⟨Finset.univ_nonempty, fun ⟨_, h⟩ ↦ Finset.not_nonempty_empty h⟩

/-- Counterexample showing that neither `observableSet K` nor `observableWithVertices K` need
form a simplicial complex: on `Fin 5`, for `K = Δ({0,1,2}) ⊔ Δ({3,4})`, `{0, 1, 2}` is observable
(complement `{3, 4} ∈ K`) while its subface `{0, 1}` is not (complement `{2, 3, 4} ∉ K`). -/
theorem not_isRelLowerSet_observable_example :
    let K : PreAbstractSimplicialComplex (Fin 5) :=
      PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 5)) ⊔
        PreAbstractSimplicialComplex.simplex ({3, 4} : Finset (Fin 5))
    ¬ IsRelLowerSet (observableSet K) Finset.Nonempty ∧
      ¬ IsRelLowerSet (observableWithVertices K) Finset.Nonempty := by
  intro K
  have hmem012 : ({0, 1, 2} : Finset (Fin 5)) ∈ K :=
    Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨by decide, Finset.Subset.rfl⟩)
  have hc012 : ({0, 1, 2} : Finset (Fin 5))ᶜ ∈ K :=
    Or.inr (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨by decide, by decide⟩)
  have hc01_not : ({0, 1} : Finset (Fin 5))ᶜ ∉ K := by
    intro hmem
    change ({0, 1} : Finset (Fin 5))ᶜ ∈
        PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 5)) ∨
      ({0, 1} : Finset (Fin 5))ᶜ ∈
        PreAbstractSimplicialComplex.simplex ({3, 4} : Finset (Fin 5)) at hmem
    rw [PreAbstractSimplicialComplex.mem_simplex, PreAbstractSimplicialComplex.mem_simplex] at hmem
    rcases hmem with ⟨_, hsub⟩ | ⟨_, hsub⟩
    · have h3 : (3 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) := hsub (by decide)
      revert h3; decide
    · have h2 : (2 : Fin 5) ∈ ({3, 4} : Finset (Fin 5)) := hsub (by decide)
      revert h2; decide
  have h01_dual : ({0, 1} : Finset (Fin 5)) ∈ K.alexanderDual := by
    rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff]
    exact ⟨by decide, by decide, hc01_not⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hbad : ({0, 1} : Finset (Fin 5)) ∈ observableSet K :=
      (h ⟨hmem012, hc012⟩).2 (by decide) (by decide)
    exact hc01_not hbad.2
  · have h012_in : ({0, 1, 2} : Finset (Fin 5)) ∈ observableWithVertices K := by
      refine ⟨hmem012, Or.inr fun hdu ↦ ?_⟩
      rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff] at hdu
      exact hdu.2.2 hc012
    have hbad : ({0, 1} : Finset (Fin 5)) ∈ observableWithVertices K :=
      (h h012_in).2 (by decide) (by decide)
    rcases hbad.2 with hcard | hnot
    · revert hcard; decide
    · exact hnot h01_dual

/-- Restricting a game `R` defined on `K` to the observable coalitions `observableSet K` yields a
monotone restricted game. -/
def RestrictedSimpleGame.restrictObservable [Fintype ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (R : RestrictedSimpleGame (K : Set (Finset ι))) :
    RestrictedSimpleGame (observableSet K) :=
  R.restrict fun _ hσ ↦ hσ.1

/-- Restricting a game `R` defined on `K` to `observableWithVertices K` yields a monotone
restricted game. -/
def RestrictedSimpleGame.restrictObservableWithVertices
    {K : PreAbstractSimplicialComplex ι} (R : RestrictedSimpleGame (K : Set (Finset ι))) :
    RestrictedSimpleGame (observableWithVertices K) :=
  R.restrict fun _ hσ ↦ hσ.1

end ObservableCoalitions

section HypergraphGeneralization

variable {ι : Type*}

/-- Combinatorial Alexander dual of a hypergraph `H`: edges are sets whose complements are not
edges of `H`. -/
def hypergraphAlexanderDual (H : Hypergraph ι) : Hypergraph ι where
  vertexSet := Set.univ
  edgeSet := {S : Set ι | Sᶜ ∉ H.edgeSet}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma hypergraphAlexanderDual_def (H : Hypergraph ι) :
    (hypergraphAlexanderDual H).edgeSet = {S : Set ι | Sᶜ ∉ H.edgeSet} :=
  rfl

@[simp, grind =]
lemma mem_hypergraphAlexanderDual_edgeSet_iff (H : Hypergraph ι) (S : Set ι) :
    S ∈ (hypergraphAlexanderDual H).edgeSet ↔ Sᶜ ∉ H.edgeSet :=
  Iff.rfl

/-- Double Alexander dual on a hypergraph recovers the original edge set. -/
@[simp]
theorem hypergraphAlexanderDual_edgeSet_involutive (H : Hypergraph ι) :
    (hypergraphAlexanderDual (hypergraphAlexanderDual H)).edgeSet = H.edgeSet := by
  ext S
  simp

/-- Hypergraph observability characterization: a feasible edge `S ∈ H.edgeSet` satisfies
`Sᶜ ∈ H.edgeSet` iff `S ∉ (hypergraphAlexanderDual H).edgeSet`. -/
theorem hypergraph_isObservable_iff (H : Hypergraph ι) (S : Set ι) :
    (S ∈ H.edgeSet ∧ Sᶜ ∈ H.edgeSet) ↔
      S ∈ H.edgeSet ∧ S ∉ (hypergraphAlexanderDual H).edgeSet := by
  rw [mem_hypergraphAlexanderDual_edgeSet_iff, not_not]

/-- Finite coalition set extracted from a hypergraph `H`. -/
def hypergraphCoalitionSet (H : Hypergraph ι) : Set (Finset ι) :=
  {σ : Finset ι | (σ : Set ι) ∈ H.edgeSet}

lemma hypergraphCoalitionSet_def (H : Hypergraph ι) :
    hypergraphCoalitionSet H = {σ : Finset ι | (σ : Set ι) ∈ H.edgeSet} :=
  rfl

@[simp, grind =]
lemma mem_hypergraphCoalitionSet_iff (H : Hypergraph ι) (σ : Finset ι) :
    σ ∈ hypergraphCoalitionSet H ↔ (σ : Set ι) ∈ H.edgeSet :=
  Iff.rfl

/-- Moderator hypergraph example: players `0` and `1` can only form a feasible coalition
`{0, 1, 2}` when moderator `2` is present, so `{0, 1}` is unfeasible while `{0, 1, 2}` is
feasible. -/
def moderatorHypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet :=
    ({({0} : Set (Fin 3)), {1}, {2}, {0, 2}, {1, 2}, Set.univ} : Set (Set (Fin 3)))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- `moderatorHypergraph` is genuinely a hypergraph rather than a simplicial complex because
`{0, 1, 2}` is feasible while `{0, 1}` is not. -/
theorem moderatorHypergraph_not_simplicial :
    ({0, 1, 2} : Finset (Fin 3)) ∈ hypergraphCoalitionSet moderatorHypergraph ∧
      ({0, 1} : Finset (Fin 3)) ∉ hypergraphCoalitionSet moderatorHypergraph ∧
      ¬ IsRelLowerSet (hypergraphCoalitionSet moderatorHypergraph) Finset.Nonempty := by
  have huniv : (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) = Set.univ := by
    ext x; fin_cases x <;> simp
  have h012 : ({0, 1, 2} : Finset (Fin 3)) ∈ hypergraphCoalitionSet moderatorHypergraph := by
    rw [mem_hypergraphCoalitionSet_iff, huniv]
    simp [moderatorHypergraph]
  have h01 : ({0, 1} : Finset (Fin 3)) ∉ hypergraphCoalitionSet moderatorHypergraph := by
    rw [mem_hypergraphCoalitionSet_iff]
    simp only [moderatorHypergraph, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h | h | h | h)
    · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) :=
        h ▸ (by simp : (1 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
      revert h1; simp
    · have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) :=
        h ▸ (by simp : (0 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
      revert h0; simp
    · have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) :=
        h ▸ (by simp : (0 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
      revert h0; simp
    · have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
        h ▸ (by simp : (1 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
      revert h1; simp
    · have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) :=
        h ▸ (by simp : (0 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
      revert h0; simp
    · have h2 : (2 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) :=
        h.symm ▸ Set.mem_univ 2
      revert h2; simp
  refine ⟨h012, h01, fun hrel ↦ h01 ((hrel h012).2 (by decide) (by decide))⟩

/-- Restricting a game on a hypergraph `H` to its observable coalitions preserves monotonicity. -/
def RestrictedSimpleGame.restrictHypergraphObservable [Fintype ι] [DecidableEq ι]
    {H : Hypergraph ι} (R : RestrictedSimpleGame (hypergraphCoalitionSet H)) :
    RestrictedSimpleGame
      {σ : Finset ι | σ ∈ hypergraphCoalitionSet H ∧ σᶜ ∈ hypergraphCoalitionSet H} :=
  R.restrict fun _ hσ ↦ hσ.1

end HypergraphGeneralization

end Papers.arxiv_2503_12578
