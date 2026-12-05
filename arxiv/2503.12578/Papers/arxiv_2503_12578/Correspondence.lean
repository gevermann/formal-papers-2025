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

public import Papers.arxiv_2503_12578.SimpleGames
public import Papers.arxiv_2503_12578.SimplicialDuality
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import Mathlib.Combinatorics.Hypergraph.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

import Mathlib.Tactic.FinCases

/-!
# Correspondence Between Simple Games and Simplicial Complexes

This module formalizes Section 4 (excluding Theorem 4.5) of Ismar Volic and Leah Valentiner,
*The topology of simple games* (`main.tex`, `arXiv:2503.12578v1`), under standard Lean axioms.

## Main declarations

- `SimpleGame.losingComplex`, `SimpleGame.losingAbstractComplex`,
  `SimpleGame.winningHypergraph`: the pre-abstract simplicial complex `K_L` of nonempty losing
  coalitions, its promotion to `AbstractSimplicialComplex` when no passers exist, and the
  hypergraph of winning coalitions.
- `SimpleGame.deletePlayer`, `SimpleGame.isCone_losingComplex_of_isDummy`,
  `SimpleGame.losingComplex_cone_equiv_of_isDummy`,
  `SimpleGame.isPasser_iff_notMem_singleton_losingComplex`,
  `SimpleGame.losingComplex_eq_simplex_erase_of_isDictator`: Proposition 4.1 on dummies, passers,
  and dictators.
- `SimpleGame.losingComplex_disjSum`, `SimpleGame.losingComplex_disjProd`: Proposition 4.2
  identifying disjoint game sums/products with joins and unions of joins.
- `SimpleGame.losingIdeal_dual`, `SimpleGame.losingComplex_dual`,
  `SimpleGame.dual_disjSum_via_losingComplex`, `SimpleGame.dual_disjProd_via_losingComplex`:
  Alexander duality correspondence `L^* = K_L^*` and topological recovery of Proposition 2.12.
- `isCone_alexanderDual_of_isCone`, `SimpleGame.isDummy_dual_iff`,
  `SimpleGame.isDummy_dual_of_isDummy_topological`: dual-cone lemma and dummy preservation under
  game duality.
- `SimpleGame.isStrong_iff_losingComplex_le_alexanderDual`,
  `SimpleGame.isProper_iff_alexanderDual_le_losingComplex`,
  `SimpleGame.isConstantSum_iff_losingComplex_alexanderDual_eq`: Proposition 4.4 (with explicit
  `[Nontrivial ι]` or `IsLosing ∅` guards).
- `SimpleGameHom.losingSimplicialMap`, `SimpleGameIso.losingSimplicialEquiv`,
  `SimpleGameIso.realizationHomeomorph`, `not_simplicialMap_of_simpleGameHom`,
  `exists_injective_simplicialMap_not_simpleGameHom`,
  `exists_surjective_simplicialMap_not_simpleGameHom`: simplicial maps, realization homeomorphisms
  for game isomorphisms, and counterexamples in both directions.

## Homomorphisms and simplicial maps

A simple game homomorphism per Definition 2.13 preserves winning coalitions but need not preserve
losing coalitions, and therefore need not induce a simplicial map `K_L → K_{L'}` (as demonstrated
by `not_simplicialMap_of_simpleGameHom`). The construction `SimpleGameHom.losingSimplicialMap`
produces the induced simplicial map under the additional hypothesis that losing coalitions are
preserved, and `SimpleGameIso.losingSimplicialEquiv` gives a simplicial equivalence for every
game isomorphism.
-/

@[expose] public section

namespace Papers.arxiv_2503_12578

private lemma compl_nonempty_iff_ne_univ {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Finset ι} :
    σᶜ.Nonempty ↔ σ ≠ Finset.univ := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]

section CorrespondenceBasics

variable {ι : Type*}

/-- The pre-abstract simplicial complex `K_L` of nonempty losing coalitions of a simple game. -/
def SimpleGame.losingComplex (G : SimpleGame ι) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ G.IsLosing σ}
  isRelLowerSet_faces := fun {_} ⟨hσne, hσL⟩ ↦
    ⟨hσne, fun {_} hτσ hτne ↦ ⟨hτne, G.isLosing_mono hσL hτσ⟩⟩

/-- Definitional unfolding lemma for `SimpleGame.losingComplex`. -/
lemma SimpleGame.losingComplex_def (G : SimpleGame ι) :
    G.losingComplex.faces = {σ : Finset ι | σ.Nonempty ∧ G.IsLosing σ} :=
  rfl

/-- Membership characterization for `SimpleGame.losingComplex`. -/
@[simp, grind =]
lemma SimpleGame.mem_losingComplex_iff {G : SimpleGame ι} {σ : Finset ι} :
    σ ∈ G.losingComplex ↔ σ.Nonempty ∧ G.IsLosing σ :=
  Iff.rfl

/-- `SimpleGame.losingComplex` is antitone in the winning-coalition predicate. -/
theorem SimpleGame.losingComplex_anti {G₁ G₂ : SimpleGame ι}
    (h : ∀ S : Finset ι, G₁.Wins S → G₂.Wins S) :
    G₂.losingComplex ≤ G₁.losingComplex :=
  fun _ ⟨hne, hL⟩ ↦ ⟨hne, fun hW ↦ hL (h _ hW)⟩

/-- Two simple games in which `∅` loses coincide iff their losing complexes coincide. -/
theorem SimpleGame.losingComplex_inj_of_isLosing_empty {G₁ G₂ : SimpleGame ι}
    (h₁ : G₁.IsLosing ∅) (h₂ : G₂.IsLosing ∅)
    (heq : G₁.losingComplex = G₂.losingComplex) : G₁ = G₂ := by
  ext S
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact iff_of_false h₁ h₂
  · have hmem : S ∈ G₁.losingComplex ↔ S ∈ G₂.losingComplex := by rw [heq]
    simp only [SimpleGame.mem_losingComplex_iff, hSne, true_and, SimpleGame.isLosing_iff] at hmem
    exact not_iff_not.mp hmem

/-- Every singleton wins in `G` iff `G.losingComplex` equals `⊥`. -/
theorem SimpleGame.losingComplex_eq_bot_iff (G : SimpleGame ι) :
    G.losingComplex = ⊥ ↔ ∀ v : ι, G.Wins {v} := by
  constructor
  · intro hbot v
    by_contra hv
    have hmem : ({v} : Finset ι) ∈ G.losingComplex := ⟨Finset.singleton_nonempty v, hv⟩
    rw [hbot] at hmem
    exact hmem
  · intro hwin
    refine SetLike.ext fun σ ↦ ?_
    rw [SimpleGame.mem_losingComplex_iff]
    exact ⟨fun ⟨⟨v, hv⟩, hL⟩ ↦ hL (G.wins_mono (hwin v) (Finset.singleton_subset_iff.mpr hv)),
      False.elim⟩

/-- Maximal simplices of `G.losingComplex` are precisely the nonempty maximal losing coalitions. -/
theorem SimpleGame.isMaximalSimplex_losingComplex_iff (G : SimpleGame ι) {σ : Finset ι} :
    IsMaximalSimplex G.losingComplex σ ↔ σ.Nonempty ∧ G.IsMaximalLosing σ := by
  rw [isMaximalSimplex_iff, SimpleGame.mem_losingComplex_iff, SimpleGame.isMaximalLosing_iff]
  constructor
  · rintro ⟨⟨hne, hL⟩, hmax⟩
    refine ⟨hne, hL, fun τ hστ ↦ ?_⟩
    by_contra hτL
    exact hmax hστ ⟨hne.mono hστ.subset, hτL⟩
  · rintro ⟨hne, hL, hmax⟩
    exact ⟨⟨hne, hL⟩, fun τ hστ ⟨_, hτL⟩ ↦ hτL (hmax hστ)⟩

/-- Over a finite player type, a coalition belongs to `G.losingComplex` iff it is nonempty and
contained in a maximal simplex of `G.losingComplex`. -/
theorem SimpleGame.mem_losingComplex_iff_exists_isMaximalSimplex [Finite ι] (G : SimpleGame ι)
    {σ : Finset ι} :
    σ ∈ G.losingComplex ↔ σ.Nonempty ∧ ∃ τ : Finset ι, IsMaximalSimplex G.losingComplex τ ∧ σ ⊆ τ :=
  mem_iff_exists_subset_isMaximalSimplex

/-- When a simple game has no passers, its losing coalitions form an `AbstractSimplicialComplex`
on the full player type `ι`. -/
def SimpleGame.losingAbstractComplex (G : SimpleGame ι) (hnp : ∀ p : ι, ¬ G.IsPasser p) :
    AbstractSimplicialComplex ι where
  toPreAbstractSimplicialComplex := G.losingComplex
  singleton_mem p := ⟨Finset.singleton_nonempty p, fun hW ↦
    hnp p ((G.isPasser_iff_wins_singleton p).mpr hW)⟩

/-- Definitional bridge from `SimpleGame.losingAbstractComplex` to `SimpleGame.losingComplex`. -/
@[simp]
lemma SimpleGame.losingAbstractComplex_toPreAbstractSimplicialComplex (G : SimpleGame ι)
    (hnp : ∀ p : ι, ¬ G.IsPasser p) :
    (G.losingAbstractComplex hnp).toPreAbstractSimplicialComplex = G.losingComplex :=
  rfl

/-- Membership characterization for `SimpleGame.losingAbstractComplex`. -/
@[simp, grind =]
lemma SimpleGame.mem_losingAbstractComplex_iff (G : SimpleGame ι) (hnp : ∀ p : ι, ¬ G.IsPasser p)
    {σ : Finset ι} :
    σ ∈ G.losingAbstractComplex hnp ↔ σ.Nonempty ∧ G.IsLosing σ :=
  Iff.rfl

/-- Equivalence between active vertices of `G.losingComplex` and non-passer players. -/
def SimpleGame.activePlayerEquiv (G : SimpleGame ι) :
    {v : ι // ({v} : Finset ι) ∈ G.losingComplex} ≃ {p : ι // ¬ G.IsPasser p} :=
  Equiv.subtypeEquivRight fun p ↦ by
    rw [SimpleGame.mem_losingComplex_iff, G.isPasser_iff_wins_singleton p,
      SimpleGame.isLosing_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.singleton_nonempty p, h⟩⟩

/-- When `G` has no passers, the active complex `G.losingComplex.activeComplex` is simplicially
equivalent to `G.losingAbstractComplex hnp`. -/
def SimpleGame.losingActiveSimplicialEquiv (G : SimpleGame ι) (hnp : ∀ p : ι, ¬ G.IsPasser p) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      G.losingComplex.activeComplex.toPreAbstractSimplicialComplex
      (G.losingAbstractComplex hnp).toPreAbstractSimplicialComplex where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, (G.losingAbstractComplex hnp).singleton_mem p⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_mem_iff' _ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGame.mem_losingAbstractComplex_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_activeComplex_iff]
    rfl

/-- The hypergraph of winning coalitions of a simple game `G` on `ι`. -/
def SimpleGame.winningHypergraph (G : SimpleGame ι) : Hypergraph ι where
  vertexSet := Set.univ
  edgeSet := {S : Set ι | ∃ σ : Finset ι, (σ : Set ι) = S ∧ G.Wins σ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Membership characterization for edges of `SimpleGame.winningHypergraph`. -/
@[simp, grind =]
lemma SimpleGame.mem_winningHypergraph_edgeSet_iff (G : SimpleGame ι) {σ : Finset ι} :
    (σ : Set ι) ∈ G.winningHypergraph.edgeSet ↔ G.Wins σ := by
  simp only [SimpleGame.winningHypergraph, Set.mem_ofPred_eq]
  exact ⟨fun ⟨τ, hτ, hW⟩ ↦ (Finset.coe_inj.mp hτ) ▸ hW, fun hW ↦ ⟨σ, rfl, hW⟩⟩

/-- For any nonempty coalition `σ`, `σ` belongs to `G.losingComplex` iff `(σ : Set ι)` is not
an edge of `G.winningHypergraph`. -/
theorem SimpleGame.mem_losingComplex_iff_notMem_winningHypergraph (G : SimpleGame ι)
    {σ : Finset ι} (hne : σ.Nonempty) :
    σ ∈ G.losingComplex ↔ (σ : Set ι) ∉ G.winningHypergraph.edgeSet := by
  rw [SimpleGame.mem_losingComplex_iff, SimpleGame.mem_winningHypergraph_edgeSet_iff,
    SimpleGame.isLosing_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩

end CorrespondenceBasics

section PropDummyDictatorPasser

variable {ι : Type*}

/-- Remove a single player `d` from a simple game `G`, yielding a game on `{p : ι // p ≠ d}` in
which `S` wins iff its image wins in `G`. -/
def SimpleGame.deletePlayer (G : SimpleGame ι) (d : ι) : SimpleGame {p : ι // p ≠ d} where
  Wins S := G.Wins (S.map (Function.Embedding.subtype _))
  wins_mono' _ _ hS hST := G.wins_mono hS (Finset.map_subset_map.mpr hST)

/-- Definitional unfolding lemma for `SimpleGame.deletePlayer`. -/
lemma SimpleGame.deletePlayer_def (G : SimpleGame ι) (d : ι) :
    (G.deletePlayer d).Wins = fun S ↦ G.Wins (S.map (Function.Embedding.subtype _)) :=
  rfl

/-- Winning characterization for `SimpleGame.deletePlayer`. -/
@[simp, grind =]
lemma SimpleGame.deletePlayer_wins_iff (G : SimpleGame ι) (d : ι)
    (S : Finset {p : ι // p ≠ d}) :
    (G.deletePlayer d).Wins S ↔ G.Wins (S.map (Function.Embedding.subtype _)) :=
  Iff.rfl

/-- Characterization of losing coalitions in `SimpleGame.deletePlayer`. -/
lemma SimpleGame.deletePlayer_isLosing_iff (G : SimpleGame ι) (d : ι)
    (S : Finset {p : ι // p ≠ d}) :
    (G.deletePlayer d).IsLosing S ↔ G.IsLosing (S.map (Function.Embedding.subtype _)) :=
  Iff.rfl

/-- Canonical bijection `{p : ι // p ≠ d} ⊕ PUnit ≃ ι` identifying the cone apex with `d`. -/
def deletePlayerSumPUnitEquiv [DecidableEq ι] (d : ι) : {p : ι // p ≠ d} ⊕ PUnit ≃ ι where
  toFun := Sum.elim Subtype.val (fun _ ↦ d)
  invFun p := if hp : p = d then Sum.inr PUnit.unit else Sum.inl ⟨p, hp⟩
  left_inv x := by
    rcases x with ⟨p, hp⟩ | ⟨_⟩
    · simp [hp]
    · simp
  right_inv p := by
    by_cases hp : p = d <;> simp [hp]

@[simp]
lemma deletePlayerSumPUnitEquiv_inl [DecidableEq ι] (d : ι) (x : {p : ι // p ≠ d}) :
    deletePlayerSumPUnitEquiv d (Sum.inl x) = x.1 :=
  rfl

@[simp]
lemma deletePlayerSumPUnitEquiv_inr [DecidableEq ι] (d : ι) (u : PUnit) :
    deletePlayerSumPUnitEquiv d (Sum.inr u) = d :=
  rfl

/-- If `d` is a dummy player and `∅` is losing in `G`, then `G.losingComplex` is a simplicial cone
with apex `d`. -/
theorem SimpleGame.isCone_losingComplex_of_isDummy [DecidableEq ι] {G : SimpleGame ι} {d : ι}
    (hd : G.IsDummy d) (h0 : G.IsLosing ∅) :
    PreAbstractSimplicialComplex.IsCone G.losingComplex d where
  apex_mem := by
    rw [SimpleGame.mem_losingComplex_iff]
    refine ⟨Finset.singleton_nonempty d, ?_⟩
    simpa using G.isLosing_insert_of_isDummy hd h0
  insert_mem σ hσ := by
    rw [SimpleGame.mem_losingComplex_iff] at hσ ⊢
    exact ⟨Finset.insert_nonempty d σ, G.isLosing_insert_of_isDummy hd hσ.2⟩

/-- If `d` is a dummy player and `∅` is losing in `G`, then `G.losingComplex` is simplicially
equivalent to the cone `((G.deletePlayer d).losingComplex).cone`. -/
def SimpleGame.losingComplex_cone_equiv_of_isDummy [DecidableEq ι] {G : SimpleGame ι} {d : ι}
    (hd : G.IsDummy d) (h0 : G.IsLosing ∅) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      (G.deletePlayer d).losingComplex.cone G.losingComplex where
  toEquiv := deletePlayerSumPUnitEquiv d
  map_mem_iff' σ := by
    rw [SimpleGame.mem_losingComplex_iff, PreAbstractSimplicialComplex.mem_cone_iff,
      Finset.map_nonempty]
    have hmap_erase : (σ.map (deletePlayerSumPUnitEquiv d).toEmbedding).erase d =
        σ.toLeft.map (Function.Embedding.subtype fun p : ι ↦ p ≠ d) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding,
        Finset.mem_toLeft, Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨hxd, ⟨⟨a, ha⟩ | ⟨_⟩, hy, rfl⟩⟩
        · exact ⟨a, ha, hy, rfl⟩
        · exact False.elim (hxd rfl)
      · rintro ⟨a, ha, hy, rfl⟩
        exact ⟨ha, Sum.inl ⟨a, ha⟩, hy, rfl⟩
    have hlosing : G.IsLosing (σ.map (deletePlayerSumPUnitEquiv d).toEmbedding) ↔
        G.IsLosing (σ.toLeft.map (Function.Embedding.subtype fun p : ι ↦ p ≠ d)) := by
      rw [← hmap_erase, SimpleGame.isLosing_iff, SimpleGame.isLosing_iff,
        not_iff_not, (G.isDummy_iff_wins_erase d).mp hd]
    rw [hlosing]
    constructor
    · rintro ⟨hne, hL⟩
      refine ⟨hne, ?_⟩
      by_cases hleft : σ.toLeft = ∅
      · exact Or.inl hleft
      · refine Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hleft, hL⟩
    · rintro ⟨hne, hleft | ⟨_, hL⟩⟩
      · refine ⟨hne, ?_⟩
        simpa [hleft] using h0
      · exact ⟨hne, hL⟩

/-- In the degenerate all-winning game (`G.Wins ∅`), every player is a dummy yet `G.losingComplex`
is `⊥` rather than a cone. -/
theorem SimpleGame.not_isCone_of_wins_empty [DecidableEq ι] {G : SimpleGame ι}
    (h0 : G.Wins ∅) (d : ι) :
    G.IsDummy d ∧ ¬ PreAbstractSimplicialComplex.IsCone G.losingComplex d := by
  refine ⟨fun S _ ↦ G.wins_mono h0 (Finset.empty_subset _), fun hcone ↦ ?_⟩
  have h1 := hcone.apex_mem
  rw [SimpleGame.mem_losingComplex_iff] at h1
  exact h1.2 (G.wins_mono h0 (Finset.empty_subset _))

/-- A player `p` is a passer iff `{p}` is not a vertex of `G.losingComplex` (and then no face of
`G.losingComplex` contains `p`). -/
theorem SimpleGame.isPasser_iff_notMem_singleton_losingComplex (G : SimpleGame ι) (p : ι) :
    G.IsPasser p ↔ ({p} : Finset ι) ∉ G.losingComplex := by
  rw [SimpleGame.mem_losingComplex_iff, G.isPasser_iff_wins_singleton p,
    SimpleGame.isLosing_iff]
  simp

/-- If `p` is a passer in `G`, then `p` does not belong to any face of `G.losingComplex`. -/
theorem SimpleGame.notMem_of_isPasser {G : SimpleGame ι} {p : ι} (hp : G.IsPasser p)
    {σ : Finset ι} (hσ : σ ∈ G.losingComplex) : p ∉ σ :=
  fun hpσ ↦ hσ.2 (hp hpσ)

/-- If `d` is a dictator in `G`, then `G.losingComplex` consists of all nonempty coalitions
avoiding `d`, i.e., the pushforward of the full simplex on `{p : ι // p ≠ d}`. -/
theorem SimpleGame.losingComplex_eq_map_top_of_isDictator [DecidableEq ι] {G : SimpleGame ι} {d : ι}
    (hd : G.IsDictator d) :
    (⊤ : PreAbstractSimplicialComplex {p : ι // p ≠ d}).map Subtype.val = G.losingComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, SimpleGame.mem_losingComplex_iff,
    SimpleGame.isLosing_iff, hd]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have hτne : τ.Nonempty := by
      rw [← AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_top_iff] at hτ
      exact hτ
    refine ⟨hτne.image Subtype.val, ?_⟩
    simp only [Finset.mem_image, Subtype.exists, not_exists, not_and]
    intro a ha _ heq
    exact ha heq
  · rintro ⟨hσne, hdσ⟩
    refine ⟨σ.attach.image (fun x ↦ ⟨x.1, fun heq ↦ hdσ (heq ▸ x.2)⟩), ?_, ?_⟩
    · rw [← AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_top_iff]
      exact (Finset.attach_nonempty_iff.mpr hσne).image _
    · ext y
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨fun ⟨a, _, ⟨b, hb, hab⟩, hay⟩ ↦ ?_, fun hy ↦ ?_⟩
      · have hba : b = a := congrArg Subtype.val hab
        exact hay ▸ hba ▸ hb
      · exact ⟨y, fun heq ↦ hdσ (heq ▸ hy), ⟨y, hy, rfl⟩, rfl⟩

/-- If `d` is a dictator in `G` on a finite player type `ι`, then
`G.losingComplex = simplex (Finset.univ.erase d)`, the standard `(n - 2)`-simplex on the
non-dictator players. -/
theorem SimpleGame.losingComplex_eq_simplex_erase_of_isDictator [Fintype ι] [DecidableEq ι]
    {G : SimpleGame ι} {d : ι} (hd : G.IsDictator d) :
    G.losingComplex = PreAbstractSimplicialComplex.simplex (Finset.univ.erase d) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [SimpleGame.mem_losingComplex_iff, PreAbstractSimplicialComplex.mem_simplex,
    SimpleGame.isLosing_iff, hd]
  refine and_congr Iff.rfl ⟨fun hdσ x hx ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hdσ (heq ▸ hx),
    Finset.mem_univ x⟩, fun hsub hdσ ↦ (Finset.mem_erase.mp (hsub hdσ)).1 rfl⟩

end PropDummyDictatorPasser

section SumProductAndDual

variable {α β ι : Type*}

private lemma mem_pre_sup_iff {A B : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ A ⊔ B ↔ σ ∈ A ∨ σ ∈ B :=
  Iff.rfl

private lemma mem_pre_top_iff {γ : Type*} {τ : Finset γ} :
    τ ∈ (⊤ : PreAbstractSimplicialComplex γ) ↔ τ.Nonempty := by
  rw [← AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_top_iff]

/-- Under the standing condition that `∅` loses in `G₁` and `G₂`, the losing complex of
`G₁.disjSum G₂` is `K_{L₁} ★ K_{L₂}`. -/
theorem SimpleGame.losingComplex_disjSum {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (h₁ : G₁.IsLosing ∅) (h₂ : G₂.IsLosing ∅) :
    (G₁.disjSum G₂).losingComplex = G₁.losingComplex.join G₂.losingComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [SimpleGame.mem_losingComplex_iff, SimpleGame.disjSum_isLosing_iff,
    PreAbstractSimplicialComplex.mem_join_iff, SimpleGame.mem_losingComplex_iff,
    SimpleGame.mem_losingComplex_iff]
  constructor
  · rintro ⟨hne, hL1, hL2⟩
    refine ⟨hne, ?_, ?_⟩
    · by_cases h1e : σ.toLeft = ∅
      · exact Or.inl h1e
      · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr h1e, hL1⟩
    · by_cases h2e : σ.toRight = ∅
      · exact Or.inl h2e
      · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr h2e, hL2⟩
  · rintro ⟨hne, hL | ⟨_, hL⟩, hR | ⟨_, hR⟩⟩
    · exact ⟨hne, hL ▸ h₁, hR ▸ h₂⟩
    · exact ⟨hne, hL ▸ h₁, hR⟩
    · exact ⟨hne, hL, hR ▸ h₂⟩
    · exact ⟨hne, hL, hR⟩

/-- Under the standing condition that `∅` loses in `G₁` and `G₂`, the losing complex of
`G₁.disjProd G₂` is `(K_{L₁} ★ P(N')) ∪ (P(N) ★ K_{L₂})`. -/
theorem SimpleGame.losingComplex_disjProd {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (h₁ : G₁.IsLosing ∅) (h₂ : G₂.IsLosing ∅) :
    (G₁.disjProd G₂).losingComplex =
      (G₁.losingComplex.join (⊤ : PreAbstractSimplicialComplex β)) ⊔
        ((⊤ : PreAbstractSimplicialComplex α).join G₂.losingComplex) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [SimpleGame.mem_losingComplex_iff, SimpleGame.disjProd_isLosing_iff, mem_pre_sup_iff,
    PreAbstractSimplicialComplex.mem_join_iff, PreAbstractSimplicialComplex.mem_join_iff,
    SimpleGame.mem_losingComplex_iff, SimpleGame.mem_losingComplex_iff]
  simp only [mem_pre_top_iff]
  constructor
  · rintro ⟨hne, hL1 | hL2⟩
    · refine Or.inl ⟨hne, ?_, σ.toRight.eq_empty_or_nonempty⟩
      by_cases h1e : σ.toLeft = ∅
      · exact Or.inl h1e
      · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr h1e, hL1⟩
    · refine Or.inr ⟨hne, σ.toLeft.eq_empty_or_nonempty, ?_⟩
      by_cases h2e : σ.toRight = ∅
      · exact Or.inl h2e
      · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr h2e, hL2⟩
  · rintro (⟨hne, h1 | ⟨_, h1⟩, _⟩ | ⟨hne, _, h2 | ⟨_, h2⟩⟩)
    · exact ⟨hne, Or.inl (h1 ▸ h₁)⟩
    · exact ⟨hne, Or.inl h1⟩
    · exact ⟨hne, Or.inr (h2 ▸ h₂)⟩
    · exact ⟨hne, Or.inr h2⟩

/-- In the lower-set ideal formulation, duality of simple games corresponds unconditionally to
Alexander duality (`L^* = (L)*`). -/
theorem SimpleGame.losingIdeal_dual [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.dual.losingIdeal = G.losingIdeal.alexanderDual := by
  classical
  refine SetLike.ext fun S ↦ ?_
  rw [LowerSet.mem_alexanderDual_iff, SimpleGame.mem_losingIdeal_iff,
    SimpleGame.mem_losingIdeal_iff]
  push Not
  constructor
  · intro h
    by_contra hfull
    push Not at hfull
    let T : Finset ι := Finset.univ.filter fun x ↦ x ∈ S
    have hTc_sub : ((Tᶜ : Finset ι) : Set ι) ⊆ Sᶜ := fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and, T] at hx
      exact hx
    have hT_sub : (T : Set ι) ⊆ S := fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T] at hx
      exact hx
    have hT_los : G.dual.IsLosing T := h hT_sub
    rw [SimpleGame.dual_isLosing_iff] at hT_los
    exact (hfull Tᶜ hTc_sub) hT_los
  · rintro ⟨σ, hσsub, hσW⟩ τ hτsub
    rw [SimpleGame.dual_isLosing_iff]
    rw [SimpleGame.not_isLosing_iff] at hσW
    refine G.wins_mono hσW fun x hx ↦ Finset.mem_compl.mpr fun hxτ ↦ ?_
    exact hσsub hx (hτsub hxτ)

/-- Under the standing assumption `G.IsLosing ∅`, the losing complex of the dual game equals the
Alexander dual of the losing complex (`K_{L^*} = K_L^*`). -/
theorem SimpleGame.losingComplex_dual [Fintype ι] [DecidableEq ι] {G : SimpleGame ι}
    (h0 : G.IsLosing ∅) :
    G.dual.losingComplex = G.losingComplex.alexanderDual := by
  refine SetLike.ext fun σ ↦ ?_
  rw [SimpleGame.mem_losingComplex_iff, SimpleGame.dual_isLosing_iff,
    PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff,
    SimpleGame.mem_losingComplex_iff, SimpleGame.isLosing_iff]
  constructor
  · rintro ⟨hne, hW⟩
    refine ⟨hne, fun huniv ↦ h0 (by simpa [huniv] using hW), fun ⟨_, hLc⟩ ↦ hLc hW⟩
  · rintro ⟨hne, huniv, hnot⟩
    refine ⟨hne, ?_⟩
    by_contra hLc
    exact hnot ⟨compl_nonempty_iff_ne_univ.mpr huniv, hLc⟩

/-- Over a nonempty finite player type, `Finset.univ ∉ G.losingComplex` iff `G.Wins Finset.univ`.
-/
theorem SimpleGame.univ_notMem_losingComplex_iff [Fintype ι] [Nonempty ι] (G : SimpleGame ι) :
    (Finset.univ : Finset ι) ∉ G.losingComplex ↔ G.Wins Finset.univ := by
  rw [SimpleGame.mem_losingComplex_iff, SimpleGame.isLosing_iff]
  simp [Finset.univ_nonempty]

/-- Auxiliary Alexander dual identity for `K.join ⊤` when `Finset.univ ∉ K`. -/
theorem alexanderDual_join_top_right [Fintype α] [Nonempty α]
    {K : PreAbstractSimplicialComplex α} (hK : (Finset.univ : Finset α) ∉ K) :
    (K.join (⊤ : PreAbstractSimplicialComplex β)).alexanderDual =
      K.alexanderDual.join (⊤ : PreAbstractSimplicialComplex β) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_alexanderDual_iff,
    PreAbstractSimplicialComplex.faceIdeal_join,
    PreAbstractSimplicialComplex.faceIdeal_top, LowerSet.mem_sumJoin_iff,
    PreAbstractSimplicialComplex.mem_join_iff, PreAbstractSimplicialComplex.mem_alexanderDual_iff,
    mem_pre_top_iff]
  have hinl : Sum.inl ⁻¹' (σ : Set (α ⊕ β))ᶜ = ((σ.toLeft : Finset α) : Set α)ᶜ := by
    ext x; simp
  have huniv_not : (Set.univ : Set α) ∉ K.faceIdeal := by
    rw [← Finset.coe_univ, PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
    rintro (he | hmem)
    · exact Finset.univ_nonempty.ne_empty he
    · exact hK hmem
  simp only [LowerSet.mem_top, and_true, hinl]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hnot
    refine ⟨?_, σ.toRight.eq_empty_or_nonempty⟩
    by_cases hle : σ.toLeft = ∅
    · exact Or.inl hle
    · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hle, hnot⟩
  · rintro ⟨hle | ⟨_, hnot⟩, _⟩
    · rw [hle, Finset.coe_empty, Set.compl_empty]
      exact huniv_not
    · exact hnot

/-- Auxiliary Alexander dual identity for `⊤.join L` when `Finset.univ ∉ L`. -/
theorem alexanderDual_join_top_left [Fintype β] [Nonempty β]
    {L : PreAbstractSimplicialComplex β} (hL : (Finset.univ : Finset β) ∉ L) :
    ((⊤ : PreAbstractSimplicialComplex α).join L).alexanderDual =
      (⊤ : PreAbstractSimplicialComplex α).join L.alexanderDual := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_alexanderDual_iff,
    PreAbstractSimplicialComplex.faceIdeal_join,
    PreAbstractSimplicialComplex.faceIdeal_top, LowerSet.mem_sumJoin_iff,
    PreAbstractSimplicialComplex.mem_join_iff, PreAbstractSimplicialComplex.mem_alexanderDual_iff,
    mem_pre_top_iff]
  have hinr : Sum.inr ⁻¹' (σ : Set (α ⊕ β))ᶜ = ((σ.toRight : Finset β) : Set β)ᶜ := by
    ext y; simp
  have huniv_not : (Set.univ : Set β) ∉ L.faceIdeal := by
    rw [← Finset.coe_univ, PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
    rintro (he | hmem)
    · exact Finset.univ_nonempty.ne_empty he
    · exact hL hmem
  simp only [LowerSet.mem_top, true_and, hinr]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hnot
    refine ⟨σ.toLeft.eq_empty_or_nonempty, ?_⟩
    by_cases hre : σ.toRight = ∅
    · exact Or.inl hre
    · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hre, hnot⟩
  · rintro ⟨_, hre | ⟨_, hnot⟩⟩
    · rw [hre, Finset.coe_empty, Set.compl_empty]
      exact huniv_not
    · exact hnot

private lemma toLeft_empty : (∅ : Finset (α ⊕ β)).toLeft = ∅ := by ext; simp

private lemma toRight_empty : (∅ : Finset (α ⊕ β)).toRight = ∅ := by ext; simp

/-- Topological recovery of `(G₁.disjSum G₂).dual = G₁.dual.disjProd G₂.dual` via Alexander
duality of joins under the standing non-degeneracy hypotheses (`∅` loses and `Finset.univ` wins). -/
theorem SimpleGame.dual_disjSum_via_losingComplex [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Nonempty α] [Nonempty β] {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (h10 : G₁.IsLosing ∅) (h20 : G₂.IsLosing ∅)
    (h1U : G₁.Wins Finset.univ) (h2U : G₂.Wins Finset.univ) :
    (G₁.disjSum G₂).dual = G₁.dual.disjProd G₂.dual := by
  have hsum0 : (G₁.disjSum G₂).IsLosing ∅ := by
    rw [SimpleGame.disjSum_isLosing_iff, toLeft_empty, toRight_empty]
    exact ⟨h10, h20⟩
  have hd10 : G₁.dual.IsLosing ∅ := by
    rw [SimpleGame.dual_isLosing_iff, Finset.compl_empty]; exact h1U
  have hd20 : G₂.dual.IsLosing ∅ := by
    rw [SimpleGame.dual_isLosing_iff, Finset.compl_empty]; exact h2U
  have hprod0 : (G₁.dual.disjProd G₂.dual).IsLosing ∅ := by
    rw [SimpleGame.disjProd_isLosing_iff, toLeft_empty]
    exact Or.inl hd10
  have hdual_sum0 : (G₁.disjSum G₂).dual.IsLosing ∅ := by
    rw [SimpleGame.dual_isLosing_iff, Finset.compl_empty, SimpleGame.disjSum_wins_iff,
      Finset.toLeft_univ]
    exact Or.inl h1U
  apply SimpleGame.losingComplex_inj_of_isLosing_empty hdual_sum0 hprod0
  rw [SimpleGame.losingComplex_dual hsum0,
    SimpleGame.losingComplex_disjSum h10 h20,
    alexanderDual_join,
    alexanderDual_join_top_right ((G₁.univ_notMem_losingComplex_iff).mpr h1U),
    alexanderDual_join_top_left ((G₂.univ_notMem_losingComplex_iff).mpr h2U),
    ← SimpleGame.losingComplex_dual h10, ← SimpleGame.losingComplex_dual h20,
    ← SimpleGame.losingComplex_disjProd hd10 hd20]

/-- Topological recovery of `(G₁.disjProd G₂).dual = G₁.dual.disjSum G₂.dual` via Alexander
duality of joins under the standing non-degeneracy hypotheses (`∅` loses and `Finset.univ` wins). -/
theorem SimpleGame.dual_disjProd_via_losingComplex [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Nonempty α] [Nonempty β] {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (h10 : G₁.IsLosing ∅) (h20 : G₂.IsLosing ∅)
    (h1U : G₁.Wins Finset.univ) (h2U : G₂.Wins Finset.univ) :
    (G₁.disjProd G₂).dual = G₁.dual.disjSum G₂.dual := by
  have hprod0 : (G₁.disjProd G₂).IsLosing ∅ := by
    rw [SimpleGame.disjProd_isLosing_iff, toLeft_empty]; exact Or.inl h10
  have hd10 : G₁.dual.IsLosing ∅ := by
    rw [SimpleGame.dual_isLosing_iff, Finset.compl_empty]; exact h1U
  have hd20 : G₂.dual.IsLosing ∅ := by
    rw [SimpleGame.dual_isLosing_iff, Finset.compl_empty]; exact h2U
  have hsum0 : (G₁.dual.disjSum G₂.dual).IsLosing ∅ := by
    rw [SimpleGame.disjSum_isLosing_iff, toLeft_empty, toRight_empty]
    exact ⟨hd10, hd20⟩
  have hdual_prod0 : (G₁.disjProd G₂).dual.IsLosing ∅ := by
    rw [SimpleGame.dual_isLosing_iff, Finset.compl_empty, SimpleGame.disjProd_wins_iff,
      Finset.toLeft_univ, Finset.toRight_univ]
    exact ⟨h1U, h2U⟩
  apply SimpleGame.losingComplex_inj_of_isLosing_empty hdual_prod0 hsum0
  rw [SimpleGame.losingComplex_dual hprod0,
    SimpleGame.losingComplex_disjProd h10 h20,
    ← alexanderDual_join_alexanderDual
      ((G₁.univ_notMem_losingComplex_iff).mpr h1U)
      ((G₂.univ_notMem_losingComplex_iff).mpr h2U),
    ← SimpleGame.losingComplex_dual h10, ← SimpleGame.losingComplex_dual h20,
    ← SimpleGame.losingComplex_disjSum hd10 hd20]

/-- Stanley–Reisner duality for cones: if `K` is a cone with apex `d` over a nontrivial finite
vertex set and `Finset.univ ∉ K`, then `K.alexanderDual` is also a cone with apex `d`. -/
theorem isCone_alexanderDual_of_isCone [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {K : PreAbstractSimplicialComplex ι} {d : ι}
    (hcone : PreAbstractSimplicialComplex.IsCone K d) (huniv : (Finset.univ : Finset ι) ∉ K) :
    PreAbstractSimplicialComplex.IsCone K.alexanderDual d where
  apex_mem := by
    rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff]
    refine ⟨Finset.singleton_nonempty d, ?_, fun hcomp ↦ huniv ?_⟩
    · intro h
      obtain ⟨x, hx⟩ := exists_ne d
      exact hx (Finset.mem_singleton.mp (h ▸ Finset.mem_univ x))
    · have hins : insert d ({d} : Finset ι)ᶜ = Finset.univ := by ext x; simp
      exact hins ▸ hcone.insert_mem hcomp
  insert_mem σ hσ := by
    rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff] at hσ ⊢
    refine ⟨Finset.insert_nonempty d σ, ?_, fun hmem ↦ hσ.2.2 ?_⟩
    · intro hins
      have hsub : ({d} : Finset ι)ᶜ ⊆ σ := fun x hx ↦ by
        have hxu : x ∈ insert d σ := hins ▸ Finset.mem_univ x
        exact (Finset.mem_insert.mp hxu).resolve_left
          (Finset.mem_singleton.not.mp (Finset.mem_compl.mp hx))
      rcases eq_or_ssubset_of_subset hsub with hEq | hss
      · have hcomp_eq : σᶜ = {d} := by rw [← hEq, compl_compl]
        exact hσ.2.2 (hcomp_eq ▸ hcone.apex_mem)
      · obtain ⟨y, hyσ, hyc⟩ := Finset.exists_of_ssubset hss
        have hyd : y = d := by simpa using hyc
        have heq_univ : σ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun z ↦
          if hz : z = d then hz ▸ hyd ▸ hyσ else hsub (Finset.mem_compl.mpr (by simpa using hz))
        exact hσ.2.1 heq_univ
    · have hins : (insert d σ)ᶜ = σᶜ.erase d := by ext x; simp
      rw [hins] at hmem
      by_cases hdσ : d ∈ σᶜ
      · simpa only [Finset.insert_erase hdσ] using hcone.insert_mem hmem
      · simpa only [Finset.erase_eq_of_notMem hdσ] using hmem

/-- A player `d` is a dummy in `G` iff `d` is a dummy in the dual game `G.dual`. -/
theorem SimpleGame.isDummy_dual_iff [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) (d : ι) :
    G.dual.IsDummy d ↔ G.IsDummy d := by
  have half : ∀ (H : SimpleGame ι), H.IsDummy d → H.dual.IsDummy d := by
    intro H hd S hS
    rw [SimpleGame.dual_wins_iff, SimpleGame.isLosing_iff] at hS ⊢
    have hcomp : (S.erase d)ᶜ = insert d Sᶜ := by ext x; simp
    rw [hcomp]
    exact H.isLosing_insert_of_isDummy hd hS
  exact ⟨fun h ↦ G.dual_dual ▸ half G.dual h, half G⟩

/-- Topological proof via `isCone_alexanderDual_of_isCone` that when `∅` loses and `Finset.univ`
wins over a nontrivial player set, every dummy player `d` of `G` is also a dummy player of
`G.dual`. -/
theorem SimpleGame.isDummy_dual_of_isDummy_topological [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {G : SimpleGame ι} {d : ι} (hd : G.IsDummy d)
    (h0 : G.IsLosing ∅) (hU : G.Wins Finset.univ) :
    G.dual.IsDummy d := by
  have hcone : PreAbstractSimplicialComplex.IsCone G.losingComplex d :=
    G.isCone_losingComplex_of_isDummy hd h0
  have hcone_dual : PreAbstractSimplicialComplex.IsCone G.dual.losingComplex d := by
    rw [G.losingComplex_dual h0]
    exact isCone_alexanderDual_of_isCone hcone ((G.univ_notMem_losingComplex_iff).mpr hU)
  intro S hS
  by_contra hL
  rcases (S.erase d).eq_empty_or_nonempty with hse | hsne
  · have hapex := hcone_dual.apex_mem
    rw [SimpleGame.mem_losingComplex_iff] at hapex
    have hLd : G.dual.IsLosing S := G.dual.isLosing_mono hapex.2 fun x hx ↦ by
      by_contra hxd
      have hmem : x ∈ S.erase d := Finset.mem_erase.mpr ⟨by simpa using hxd, hx⟩
      rw [hse] at hmem
      exact Finset.notMem_empty x hmem
    exact hLd hS
  · have hins := hcone_dual.insert_mem ⟨hsne, hL⟩
    rw [SimpleGame.mem_losingComplex_iff] at hins
    have hsub : S ⊆ insert d (S.erase d) := fun x hx ↦ by
      by_cases hxd : x = d <;> simp [hxd, hx]
    exact (G.dual.isLosing_mono hins.2 hsub) hS

end SumProductAndDual

section ProperStrongSimplicial

variable {ι : Type*}

/-- Over any nonempty finite player type, `G` is strong iff `K_L` is a subcomplex of `K_L^*`. -/
theorem SimpleGame.isStrong_iff_losingComplex_le_alexanderDual [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (G : SimpleGame ι) :
    G.IsStrong ↔ G.losingComplex ≤ G.losingComplex.alexanderDual := by
  constructor
  · intro hs σ hσ
    change σ ∈ G.losingComplex at hσ
    change σ ∈ G.losingComplex.alexanderDual
    rw [SimpleGame.mem_losingComplex_iff] at hσ
    rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff,
      SimpleGame.mem_losingComplex_iff, SimpleGame.isLosing_iff]
    refine ⟨hσ.1, ?_, fun ⟨_, hLc⟩ ↦ hLc (hs hσ.2)⟩
    intro huniv
    have hL : G.IsLosing Finset.univ := huniv ▸ hσ.2
    have hW0 : G.Wins ∅ := by simpa [huniv] using hs hσ.2
    exact hL (G.wins_mono hW0 (Finset.empty_subset _))
  · intro hle S hS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · by_contra hnu
      have hmem : (Finset.univ : Finset ι) ∈ G.losingComplex :=
        ⟨Finset.univ_nonempty, by simpa using hnu⟩
      exact PreAbstractSimplicialComplex.univ_notMem_alexanderDual _ (hle hmem)
    · have hmem : S ∈ G.losingComplex.alexanderDual := hle ⟨hSne, hS⟩
      rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff,
        SimpleGame.mem_losingComplex_iff, SimpleGame.isLosing_iff] at hmem
      by_contra hWc
      exact hmem.2.2 ⟨compl_nonempty_iff_ne_univ.mpr hmem.2.1, hWc⟩

/-- Over any finite player type, assuming `G.IsLosing ∅`, `G` is proper iff `K_L^* ≤ K_L`. -/
theorem SimpleGame.isProper_iff_alexanderDual_le_losingComplex_of_isLosing_empty [Fintype ι]
    [DecidableEq ι] {G : SimpleGame ι} (h0 : G.IsLosing ∅) :
    G.IsProper ↔ G.losingComplex.alexanderDual ≤ G.losingComplex := by
  constructor
  · intro hp σ hσ
    change σ ∈ G.losingComplex.alexanderDual at hσ
    change σ ∈ G.losingComplex
    rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff,
      SimpleGame.mem_losingComplex_iff, SimpleGame.isLosing_iff] at hσ
    refine ⟨hσ.1, ?_⟩
    by_contra hWc
    exact hσ.2.2 ⟨compl_nonempty_iff_ne_univ.mpr hσ.2.1,
      hp ((G.not_isLosing_iff _).mp hWc)⟩
  · intro hle S hS
    rcases (Sᶜ).eq_empty_or_nonempty with hce | hcne
    · rw [hce]; exact h0
    · have hmem : Sᶜ ∈ G.losingComplex.alexanderDual := by
        rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff,
          SimpleGame.mem_losingComplex_iff, SimpleGame.isLosing_iff]
        refine ⟨hcne, ?_, fun ⟨_, hL⟩ ↦ hL (by simpa using hS)⟩
        intro hcu
        have hSe : S = ∅ := by simpa using congrArg compl hcu
        exact h0 (hSe ▸ hS)
      exact (hle hmem).2

/-- Over any nontrivial finite player type, `G` is proper iff `K_L^* ≤ K_L`. -/
theorem SimpleGame.isProper_iff_alexanderDual_le_losingComplex [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (G : SimpleGame ι) :
    G.IsProper ↔ G.losingComplex.alexanderDual ≤ G.losingComplex := by
  constructor
  · intro hp σ hσ
    change σ ∈ G.losingComplex.alexanderDual at hσ
    change σ ∈ G.losingComplex
    rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff,
      SimpleGame.mem_losingComplex_iff, SimpleGame.isLosing_iff] at hσ
    refine ⟨hσ.1, ?_⟩
    by_contra hWc
    exact hσ.2.2 ⟨compl_nonempty_iff_ne_univ.mpr hσ.2.1,
      hp ((G.not_isLosing_iff _).mp hWc)⟩
  · intro hle
    have h0 : G.IsLosing ∅ := by
      intro hW0
      obtain ⟨v⟩ := ‹Nontrivial ι›.to_nonempty
      have hne_u : ({v} : Finset ι) ≠ Finset.univ := by
        intro heq
        obtain ⟨w, hw⟩ := exists_ne v
        exact hw (Finset.mem_singleton.mp (heq ▸ Finset.mem_univ w))
      have hmem : ({v} : Finset ι) ∈ G.losingComplex.alexanderDual := by
        rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff,
          SimpleGame.mem_losingComplex_iff, SimpleGame.isLosing_iff]
        exact ⟨Finset.singleton_nonempty v, hne_u, fun ⟨_, hL⟩ ↦
          hL (G.wins_mono hW0 (Finset.empty_subset _))⟩
      exact (hle hmem).2 (G.wins_mono hW0 (Finset.empty_subset _))
    exact (G.isProper_iff_alexanderDual_le_losingComplex_of_isLosing_empty h0).mpr hle

/-- Over any nonempty finite player type, assuming `G.IsLosing ∅`, `G` is constant sum iff `K_L` is
self-Alexander dual (`K_L = K_L^*`). -/
theorem SimpleGame.isConstantSum_iff_losingComplex_alexanderDual_eq_of_isLosing_empty
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {G : SimpleGame ι} (h0 : G.IsLosing ∅) :
    G.IsConstantSum ↔ G.losingComplex.alexanderDual = G.losingComplex := by
  rw [SimpleGame.isConstantSum_iff,
    G.isProper_iff_alexanderDual_le_losingComplex_of_isLosing_empty h0,
    G.isStrong_iff_losingComplex_le_alexanderDual]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.symm.le⟩⟩

/-- Over any nontrivial finite player type, `G` is constant sum iff `K_L` is self-Alexander dual
(`K_L = K_L^*`). -/
theorem SimpleGame.isConstantSum_iff_losingComplex_alexanderDual_eq [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (G : SimpleGame ι) :
    G.IsConstantSum ↔ G.losingComplex.alexanderDual = G.losingComplex := by
  rw [SimpleGame.isConstantSum_iff,
    G.isProper_iff_alexanderDual_le_losingComplex,
    G.isStrong_iff_losingComplex_le_alexanderDual]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.symm.le⟩⟩

end ProperStrongSimplicial

section MapsAndCounterexamples

variable {α β : Type*}

/-- Counterexample showing that a simple game homomorphism `φ : SimpleGameHom G₁ G₂` need not
preserve losing coalitions and therefore need not induce a simplicial map
`G₁.losingComplex → G₂.losingComplex`. -/
theorem not_simplicialMap_of_simpleGameHom :
    let G₁ : SimpleGame (Fin 2) :=
      ⟨fun S ↦ S = Finset.univ, fun _ _ h hST ↦ Finset.Subset.antisymm (Finset.subset_univ _)
        (h ▸ hST)⟩
    let G₂ : SimpleGame (Fin 2) :=
      ⟨fun S ↦ S.Nonempty, fun _ _ h hST ↦ h.mono hST⟩
    ∃ φ : SimpleGameHom G₁ G₂,
      ¬ (∀ ⦃σ : Finset (Fin 2)⦄, σ ∈ G₁.losingComplex → σ.image φ ∈ G₂.losingComplex) := by
  intro G₁ G₂
  refine ⟨⟨_root_.id, fun S hS ↦ by
    have hSu : S = Finset.univ := hS
    simp [G₂, hSu]⟩, ?_⟩
  intro hmap
  have hmem1 : ({0} : Finset (Fin 2)) ∈ G₁.losingComplex := by
    refine ⟨Finset.singleton_nonempty 0, fun hW ↦ ?_⟩
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hW ▸ Finset.mem_univ (1 : Fin 2)
    revert h1; decide
  have hmem2 := hmap hmem1
  simp only [Finset.image_id, SimpleGame.mem_losingComplex_iff, SimpleGame.isLosing_iff, G₂]
    at hmem2
  exact hmem2.2 (Finset.singleton_nonempty 0)

/-- Simplicial map induced by a simple game homomorphism `φ` that preserves losing coalitions
(equivalently, reflects winning coalitions on nonempty coalitions). -/
def SimpleGameHom.losingSimplicialMap [DecidableEq β] {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (φ : SimpleGameHom G₁ G₂) (hlos : ∀ ⦃S : Finset α⦄, G₁.IsLosing S → G₂.IsLosing (S.image φ)) :
    PreAbstractSimplicialComplex.SimplicialMap G₁.losingComplex G₂.losingComplex where
  toFun := φ
  map_face' _ hσ := ⟨hσ.1.image φ, hlos hσ.2⟩

/-- Characterization of when a game homomorphism `φ` induces a simplicial map on losing complexes.
-/
theorem SimpleGameHom.map_losingComplex_le_iff [DecidableEq β] {G₁ : SimpleGame α}
    {G₂ : SimpleGame β} (φ : SimpleGameHom G₁ G₂) :
    G₁.losingComplex.map φ ≤ G₂.losingComplex ↔
      ∀ ⦃S : Finset α⦄, S.Nonempty → G₁.IsLosing S → G₂.IsLosing (S.image φ) := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.map_le_iff]
  constructor
  · intro h S hSne hSL
    exact (h ⟨hSne, hSL⟩).2
  · intro h S hS
    exact ⟨hS.1.image φ, h hS.1 hS.2⟩

/-- An isomorphism of simple games induces a simplicial equivalence on losing complexes. -/
def SimpleGameIso.losingSimplicialEquiv {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (e : SimpleGameIso G₁ G₂) :
    PreAbstractSimplicialComplex.SimplicialEquiv G₁.losingComplex G₂.losingComplex where
  toEquiv := e.toEquiv
  map_mem_iff' σ := by
    rw [SimpleGame.mem_losingComplex_iff, SimpleGame.mem_losingComplex_iff,
      Finset.map_nonempty, e.map_isLosing_iff]

/-- An isomorphism of simple games restricts to a simplicial equivalence between the active losing
complexes (with vertices equal to the non-passer players). -/
def SimpleGameIso.activeComplexSimplicialEquiv {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (e : SimpleGameIso G₁ G₂) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      G₁.losingComplex.activeComplex.toPreAbstractSimplicialComplex
      G₂.losingComplex.activeComplex.toPreAbstractSimplicialComplex :=
  let eqv : {v : α // ({v} : Finset α) ∈ G₁.losingComplex} ≃
      {w : β // ({w} : Finset β) ∈ G₂.losingComplex} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, by
        rw [SimpleGame.mem_losingComplex_iff] at hv ⊢
        refine ⟨Finset.singleton_nonempty (e v), ?_⟩
        simpa [Finset.map_singleton] using (e.map_isLosing_iff {v}).mpr hv.2⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
        rw [SimpleGame.mem_losingComplex_iff] at hw ⊢
        refine ⟨Finset.singleton_nonempty _, ?_⟩
        simpa [Finset.map_singleton] using (e.symm.map_isLosing_iff {w}).mpr hw.2⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.toEquiv.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.toEquiv.apply_symm_apply w) }
  { toEquiv := eqv
    map_mem_iff' := fun σ ↦ by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        PreAbstractSimplicialComplex.mem_activeComplex_iff,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        PreAbstractSimplicialComplex.mem_activeComplex_iff,
        SimpleGame.mem_losingComplex_iff, SimpleGame.mem_losingComplex_iff,
        Finset.map_nonempty, Finset.map_nonempty]
      have hmap :
          (σ.map eqv.toEmbedding).map
              (Function.Embedding.subtype fun v : β ↦ ({v} : Finset β) ∈ G₂.losingComplex) =
            (σ.map
                (Function.Embedding.subtype fun v : α ↦ ({v} : Finset α) ∈ G₁.losingComplex)).map
              e.toEquiv.toEmbedding := by
        ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
          Subtype.exists]
        constructor
        · rintro ⟨b, _, ⟨a, ha, haσ, heq⟩, rfl⟩
          exact ⟨a, ⟨a, ha, haσ, rfl⟩, congrArg Subtype.val heq⟩
        · rintro ⟨a, ⟨a', ha', ha'σ, rfl⟩, rfl⟩
          refine ⟨e a', ?_, ⟨a', ha', ha'σ, rfl⟩, rfl⟩
          rw [SimpleGame.mem_losingComplex_iff] at ha' ⊢
          refine ⟨Finset.singleton_nonempty _, ?_⟩
          simpa [Finset.map_singleton] using (e.map_isLosing_iff {a'}).mpr ha'.2
      rw [hmap, e.map_isLosing_iff, Finset.map_nonempty] }

/-- An isomorphism of simple games with no passers induces a homeomorphism between the geometric
realizations of their losing complexes. -/
noncomputable def SimpleGameIso.realizationHomeomorph [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGame α} {G₂ : SimpleGame β} (e : SimpleGameIso G₁ G₂)
    (h1 : ∀ p : α, ¬ G₁.IsPasser p) (h2 : ∀ q : β, ¬ G₂.IsPasser q) :
    (G₁.losingAbstractComplex h1).Realization ≃ₜ (G₂.losingAbstractComplex h2).Realization :=
  let eqv : PreAbstractSimplicialComplex.SimplicialEquiv
      (G₁.losingAbstractComplex h1).toPreAbstractSimplicialComplex
      (G₂.losingAbstractComplex h2).toPreAbstractSimplicialComplex :=
    e.losingSimplicialEquiv
  PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    eqv.toSimplicialMap eqv.symm.toSimplicialMap
    (DFunLike.coe_injective (funext fun x ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialEquiv.toSimplicialMap_apply,
        PreAbstractSimplicialComplex.SimplicialEquiv.toSimplicialMap_apply,
        PreAbstractSimplicialComplex.SimplicialEquiv.symm_apply_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]))
    (DFunLike.coe_injective (funext fun x ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialEquiv.toSimplicialMap_apply,
        PreAbstractSimplicialComplex.SimplicialEquiv.toSimplicialMap_apply,
        PreAbstractSimplicialComplex.SimplicialEquiv.apply_symm_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]))

/-- Counterexample showing that an injective simplicial map between losing complexes need not be a
homomorphism of simple games (`K = {{0}, {1}}` to `K' = {{0}, {1}, {0, 1}}`). -/
theorem exists_injective_simplicialMap_not_simpleGameHom :
    let G₁ : SimpleGame (Fin 2) :=
      ⟨fun S ↦ S = Finset.univ, fun _ _ h hST ↦ Finset.Subset.antisymm (Finset.subset_univ _)
        (h ▸ hST)⟩
    let G₂ : SimpleGame (Fin 2) :=
      ⟨fun _ ↦ False, fun _ _ h _ ↦ h.elim⟩
    ∃ s : PreAbstractSimplicialComplex.SimplicialMap G₁.losingComplex G₂.losingComplex,
      Function.Injective s ∧ ¬ ∃ φ : SimpleGameHom G₁ G₂, (φ : Fin 2 → Fin 2) = s := by
  intro G₁ G₂
  refine ⟨{ toFun := _root_.id
            map_face' := fun σ hσ ↦ ⟨hσ.1.image _, False.elim⟩ }, Function.injective_id, ?_⟩
  rintro ⟨φ, hφ⟩
  have hwin : G₁.Wins Finset.univ := rfl
  exact φ.map_winning hwin

/-- Counterexample showing that for any simple game with a winning coalition over a nonempty player
set, the constant map to a single vertex is a surjective simplicial map to the full simplex on
`Fin 1`, yet cannot be a homomorphism to the 1-player all-losing game. -/
theorem exists_surjective_simplicialMap_not_simpleGameHom {ι : Type*} [Nonempty ι]
    (G : SimpleGame ι) (hwin : ∃ S : Finset ι, G.Wins S) :
    let G' : SimpleGame (Fin 1) := ⟨fun _ ↦ False, fun _ _ h _ ↦ h.elim⟩
    ∃ s : PreAbstractSimplicialComplex.SimplicialMap G.losingComplex G'.losingComplex,
      Function.Surjective s ∧ ¬ ∃ φ : SimpleGameHom G G', (φ : ι → Fin 1) = s := by
  intro G'
  refine ⟨{ toFun := fun _ ↦ (0 : Fin 1)
            map_face' := fun _ hσ ↦ ⟨hσ.1.image _, False.elim⟩ },
    fun y ↦ ⟨Classical.arbitrary ι, Subsingleton.elim _ y⟩, ?_⟩
  rintro ⟨φ, _⟩
  obtain ⟨S, hSW⟩ := hwin
  exact φ.map_winning hSW

end MapsAndCounterexamples

end Papers.arxiv_2503_12578
