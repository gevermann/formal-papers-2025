module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Hoyrup, "Local generation of
   languages", arXiv:2511.21226 (v1), https://arxiv.org/abs/2511.21226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Papers.arxiv_2511_21226.Defs
public import Papers.arxiv_2511_21226.Structural
public import Papers.arxiv_2511_21226.Irreducible
public import Papers.arxiv_2511_21226.Join
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Topology and Distributed Computing Reformulation

Formalizes Section 5 of `arXiv:2511.21226v1` (`distributed.tex:4-134`): chromatic labeled
simplicial complexes, output/input complexes `O_L` and `I_K(B)`, equivalence with surjective
chromatic simplicial maps, Section 5.3 examples (`K_3` vs `K_3 - e` on `card_{\le 1}` and `U_3`),
and Section 5.4 topological reformulations (joins, irreducibility, connectedness of `I_K(B)`, and
the constant-sequence language).

## Source correspondence

- `distributed.tex:15-21`: `activeVerts`, `activeComplex`, `IsConnectedActive`,
  `IsChromaticComplex`, `ChromaticSimplicialMap`.
- `distributed.tex:36-51`: `graphSimplex`, `familyComplex`, `outputComplex`, `localView`,
  `inputComplex`, `isSurjective_input_output_iff`, `generates_iff_exists_surjective_chromaticMap`.
- `distributed.tex:60-103`: `cardLeOne3`, `uniqueOne3`, `completeGraph3`,
  `pathGraph3`, `exists_surjective_chromaticMap_completeGraph3_cardLeOne3`,
  `generates_completeGraph3_cardLeOne3`, `not_generates_pathGraph3_cardLeOne3`,
  `not_exists_surjective_chromaticMap_pathGraph3_cardLeOne3`,
  `not_generates_completeGraph3_uniqueOne3`,
  `not_exists_surjective_chromaticMap_completeGraph3_uniqueOne3`,
  `not_generates_pathGraph3_uniqueOne3`.
- `distributed.tex:106-122`: `IsColorJoin`, `outputComplex_eq_map_join_iff`,
  `not_isIrreducibleLang_iff_exists_outputComplex_eq_join`,
  `inputComplex_binarySumComplex_eq_map_join`,
  `not_isConnectedComplex_iff_exists_inputComplex_isColorJoin`,
  `IsColorJoin.of_surjective_chromaticMap`, `not_isIrreducibleLang_of_generates_not_isConnected`,
  `IsConnectedActive.of_surjective_chromaticMap`, `isConnectedActive_inputComplex_of_ne_top`,
  `not_isConnectedActive_inputComplex_top`, `isConnectedActive_inputComplex_iff`,
  `not_isConnectedActive_outputComplex_constSeqLang`, `generates_constSeqLang_eq_top_of_topology`.

## Formalization Notes

None (tacit `[Nonempty I]`, `L.Nonempty`, `[Nonempty B]`, and `[Nontrivial B]` non-degeneracy
hypotheses are made explicit).
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set

section ChromaticFramework

/-- Active vertex set of a simplicial complex `K`: vertices appearing as singleton faces. -/
def activeVerts {α : Type*} (K : PreAbstractSimplicialComplex α) : Set α :=
  {v : α | ({v} : Finset α) ∈ K}

@[simp]
theorem mem_activeVerts_iff {α : Type*} (K : PreAbstractSimplicialComplex α) (v : α) :
    v ∈ activeVerts K ↔ ({v} : Finset α) ∈ K := Iff.rfl

theorem mem_activeVerts_of_mem_face {α : Type*} {K : PreAbstractSimplicialComplex α}
    {σ : Finset α} (hσ : σ ∈ K) {v : α} (hv : v ∈ σ) : v ∈ activeVerts K :=
  (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

/-- Restriction of a simplicial complex `K` to its active vertex set. -/
def activeComplex {α : Type*} (K : PreAbstractSimplicialComplex α) :
    PreAbstractSimplicialComplex (activeVerts K) :=
  restrictComplex K (activeVerts K)

@[simp]
theorem mem_activeComplex_iff {α : Type*} (K : PreAbstractSimplicialComplex α)
    (σ : Finset (activeVerts K)) :
    σ ∈ activeComplex K ↔ σ.map (Function.Embedding.subtype (· ∈ activeVerts K)) ∈ K := by
  rw [activeComplex, mem_restrictComplex_iff]

private theorem activeSubtype_map_eq {α : Type*} {K : PreAbstractSimplicialComplex α}
    {σ : Finset α} (hσ : σ ∈ K) [DecidablePred (· ∈ activeVerts K)] :
    (σ.subtype (· ∈ activeVerts K)).map (Function.Embedding.subtype (· ∈ activeVerts K)) = σ := by
  ext x; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨_, hx, h⟩ => h ▸ hx, fun hx => ⟨⟨x, mem_activeVerts_of_mem_face hσ hx⟩, hx, rfl⟩⟩

/-- Connectedness of `K` on its active vertex set `activeVerts K`. -/
def IsConnectedActive {α : Type*} (K : PreAbstractSimplicialComplex α) : Prop :=
  IsConnectedComplex (activeComplex K)

theorem isConnectedActive_iff {α : Type*} (K : PreAbstractSimplicialComplex α) :
    IsConnectedActive K ↔
      ¬∃ U₀ U₁ : Set α, Disjoint U₀ U₁ ∧ U₀ ∪ U₁ = activeVerts K ∧
        U₀.Nonempty ∧ U₁.Nonempty ∧ ∀ σ ∈ K, (σ : Set α) ⊆ U₀ ∨ (σ : Set α) ⊆ U₁ := by
  classical
  rw [IsConnectedActive, isConnectedComplex_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨V₀, V₁, hp, hsep⟩
    rcases (isPartition_iff V₀ V₁).mp hp with ⟨hd, hu, ⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩⟩
    refine ⟨Subtype.val '' V₀, Subtype.val '' V₁,
      Set.disjoint_left.mpr fun _ ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ =>
        hd.le_bot ⟨ha, Subtype.ext (h2.trans h1.symm) ▸ hb⟩,
      Set.ext fun x => ?_, ⟨v₀.1, v₀, hv₀, rfl⟩, ⟨v₁.1, v₁, hv₁, rfl⟩, fun σ hσ =>
        (hsep (σ.subtype (· ∈ activeVerts K)) ((mem_activeComplex_iff K _).mpr
          (by rw [activeSubtype_map_eq hσ]; exact hσ))).imp
          (fun h x hx => ⟨⟨x, mem_activeVerts_of_mem_face hσ hx⟩,
            h (Finset.mem_subtype.mpr hx), rfl⟩)
          (fun h x hx => ⟨⟨x, mem_activeVerts_of_mem_face hσ hx⟩,
            h (Finset.mem_subtype.mpr hx), rfl⟩)⟩
    simp only [Set.mem_union, Set.mem_image]
    refine ⟨by rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact a.2, fun hx =>
      (hu ▸ Set.mem_univ (⟨x, hx⟩ : activeVerts K)).elim
        (fun h => Or.inl ⟨⟨x, hx⟩, h, rfl⟩) (fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩)⟩
  · rintro ⟨U₀, U₁, hd, hu, ⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩, hs⟩
    refine ⟨{v : activeVerts K | v.1 ∈ U₀}, {v : activeVerts K | v.1 ∈ U₁},
      (isPartition_iff _ _).mpr ⟨Set.disjoint_left.mpr fun _ h0 h1 => hd.le_bot ⟨h0, h1⟩,
        Set.ext fun v => ⟨fun _ => Set.mem_univ v, fun _ => by
          change v.1 ∈ U₀ ∪ U₁; rw [hu]; exact v.2⟩,
        ⟨⟨x₀, hu ▸ Or.inl hx₀⟩, hx₀⟩, ⟨⟨x₁, hu ▸ Or.inr hx₁⟩, hx₁⟩⟩, fun τ hτ =>
      (hs _ ((mem_activeComplex_iff K τ).mp hτ)).imp
        (fun h v hv => h (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
        (fun h v hv => h (Finset.mem_map.mpr ⟨v, hv, rfl⟩))⟩

private theorem not_isConnectedActive_of_pred {α : Type*} {K : PreAbstractSimplicialComplex α}
    (P : α → Prop) {x₀ x₁ : α} (hx₀ : x₀ ∈ activeVerts K) (hx₁ : x₁ ∈ activeVerts K)
    (hP₀ : P x₀) (hP₁ : ¬P x₁)
    (hsep : ∀ σ ∈ K, (∀ v ∈ σ, P v) ∨ (∀ v ∈ σ, ¬P v)) : ¬IsConnectedActive K := by
  classical
  rw [isConnectedActive_iff, not_not]
  refine ⟨{v ∈ activeVerts K | P v}, {v ∈ activeVerts K | ¬P v},
    Set.disjoint_left.mpr fun _ h0 h1 => h1.2 h0.2,
    Set.ext fun v => ⟨by rintro (h | h) <;> exact h.1,
      fun hv => if h : P v then Or.inl ⟨hv, h⟩ else Or.inr ⟨hv, h⟩⟩,
    ⟨x₀, hx₀, hP₀⟩, ⟨x₁, hx₁, hP₁⟩, fun σ hσ => (hsep σ hσ).imp
      (fun h v hv => ⟨mem_activeVerts_of_mem_face hσ hv, h v hv⟩)
      (fun h v hv => ⟨mem_activeVerts_of_mem_face hσ hv, h v hv⟩)⟩

/-- A complex over `C × V` is chromatic if every simplex has pairwise distinct colors. -/
def IsChromaticComplex {C V : Type*} (K : PreAbstractSimplicialComplex (C × V)) : Prop :=
  ∀ σ ∈ K, (σ : Set (C × V)).InjOn Prod.fst

theorem isChromaticComplex_iff {C V : Type*} (K : PreAbstractSimplicialComplex (C × V)) :
    IsChromaticComplex K ↔ ∀ σ ∈ K, (σ : Set (C × V)).InjOn Prod.fst := Iff.rfl

/-- A chromatic simplicial map between chromatic complexes (`distributed.tex:18, 44`). -/
structure ChromaticSimplicialMap {C V₁ V₂ : Type*} [DecidableEq C] [DecidableEq V₂]
    (K₁ : PreAbstractSimplicialComplex (C × V₁))
    (K₂ : PreAbstractSimplicialComplex (C × V₂)) where
  /-- Underlying simplicial map on active vertices. -/
  toSimplicialMap :
    PreAbstractSimplicialComplex.SimplicialMap (activeComplex K₁) (activeComplex K₂)
  /-- Color preservation on active vertices. -/
  color_eq : ∀ v : activeVerts K₁, (toSimplicialMap v).1.1 = v.1.1

/-- Surjectivity of a chromatic simplicial map: every target face is the image of a source face. -/
def ChromaticSimplicialMap.IsSurjective {C V₁ V₂ : Type*} [DecidableEq C] [DecidableEq V₂]
    {K₁ : PreAbstractSimplicialComplex (C × V₁)} {K₂ : PreAbstractSimplicialComplex (C × V₂)}
    (F : ChromaticSimplicialMap K₁ K₂) : Prop :=
  (activeComplex K₁).map F.toSimplicialMap = activeComplex K₂

theorem ChromaticSimplicialMap.isSurjective_iff {C V₁ V₂ : Type*}
    [DecidableEq C] [DecidableEq V₂]
    {K₁ : PreAbstractSimplicialComplex (C × V₁)} {K₂ : PreAbstractSimplicialComplex (C × V₂)}
    (F : ChromaticSimplicialMap K₁ K₂) :
    F.IsSurjective ↔
      ∀ τ ∈ activeComplex K₂, ∃ σ ∈ activeComplex K₁, σ.image F.toSimplicialMap = τ :=
  ⟨fun h _ hτ => PreAbstractSimplicialComplex.mem_map_iff.mp (h.symm ▸ hτ),
   fun h => le_antisymm F.toSimplicialMap.map_le fun τ hτ =>
     PreAbstractSimplicialComplex.mem_map_iff.mpr (h τ hτ)⟩

end ChromaticFramework

section InputOutputComplexes

/-- Predicate for `S` being a maximal simplex of `K`. -/
def IsMaxSimplex {I : Type*} (K : PreAbstractSimplicialComplex I) (S : Finset I) : Prop :=
  S ∈ K ∧ ∀ T ∈ K, S ⊆ T → S = T

theorem isMaxSimplex_iff {I : Type*} (K : PreAbstractSimplicialComplex I) (S : Finset I) :
    IsMaxSimplex K S ↔ S ∈ K ∧ ∀ T ∈ K, S ⊆ T → S = T := by rw [IsMaxSimplex]

/-- The type of maximal simplices of a communication complex `K`. -/
abbrev MaxSimplex {I : Type*} (K : PreAbstractSimplicialComplex I) :=
  {S : Finset I // IsMaxSimplex K S}

private theorem exists_maxSimplex_superset {I : Type*} [Finite I]
    {K : PreAbstractSimplicialComplex I} {S : Finset I} (hS : S ∈ K) :
    ∃ M : MaxSimplex K, S ⊆ M.1 := by
  classical
  have : Fintype I := Fintype.ofFinite I
  let cands := Finset.univ.filter fun T : Finset I => T ∈ K ∧ S ⊆ T
  rcases Finset.exists_max_image cands Finset.card ⟨S, by simp [cands, hS]⟩ with ⟨T, hTc, hTmax⟩
  simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and] at hTc
  exact ⟨⟨T, (isMaxSimplex_iff K T).mpr ⟨hTc.1, fun U hUK hTU =>
    Finset.eq_of_subset_of_card_le hTU (hTmax U (by simp [cands, hUK, hTc.2.trans hTU]))⟩⟩, hTc.2⟩

/-- Graph simplex `{(i, y i) : i ∈ I}` of a function `y : I → V`. -/
noncomputable def graphSimplex {I V : Type*} [Finite I] (y : I → V) : Finset (I × V) :=
  (@Finset.univ I (Fintype.ofFinite I)).map ⟨fun i => (i, y i), fun _ _ h => (Prod.mk.inj h).1⟩

@[simp]
theorem mem_graphSimplex_iff {I V : Type*} [Finite I] (y : I → V) (p : I × V) :
    p ∈ graphSimplex y ↔ y p.1 = p.2 := by
  rcases p with ⟨i, a⟩
  simp only [graphSimplex, Finset.mem_map, @Finset.mem_univ _ (Fintype.ofFinite I), true_and]
  exact ⟨fun ⟨_, h⟩ => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl, fun h => ⟨i, Prod.ext rfl h⟩⟩

/-- Chromatic labeled simplicial complex generated by the graph simplices of `S ⊆ (I → V)`. -/
noncomputable def familyComplex {I V : Type*} [Finite I] (S : Set (I → V)) :
    PreAbstractSimplicialComplex (I × V) where
  faces := {σ : Finset (I × V) | σ.Nonempty ∧ ∃ y ∈ S, σ ⊆ graphSimplex y}
  isRelLowerSet_faces := fun _ ⟨hσne, y, hyS, hsub⟩ =>
    ⟨hσne, fun {_} hτσ hτne => ⟨hτne, y, hyS, hτσ.trans hsub⟩⟩

@[simp]
theorem mem_familyComplex_iff {I V : Type*} [Finite I] (S : Set (I → V)) (σ : Finset (I × V)) :
    σ ∈ familyComplex S ↔ σ.Nonempty ∧ ∃ y ∈ S, σ ⊆ graphSimplex y := Iff.rfl

theorem familyComplex_isChromatic {I V : Type*} [Finite I] (S : Set (I → V)) :
    IsChromaticComplex (familyComplex S) := fun _ hσ p hp q hq hpq => by
  rcases (mem_familyComplex_iff S _).mp hσ with ⟨_, y, _, hsub⟩
  exact Prod.ext hpq (((mem_graphSimplex_iff y p).mp (hsub hp)).symm.trans
    (by rw [hpq]; exact (mem_graphSimplex_iff y q).mp (hsub hq)))

theorem mem_activeVerts_familyComplex_iff {I V : Type*} [Finite I] (S : Set (I → V)) (p : I × V) :
    p ∈ activeVerts (familyComplex S) ↔ ∃ y ∈ S, y p.1 = p.2 := by
  simp [activeVerts, Finset.singleton_subset_iff]

theorem graphSimplex_mem_familyComplex {I V : Type*} [Finite I] [Nonempty I]
    {S : Set (I → V)} {y : I → V} (hy : y ∈ S) : graphSimplex y ∈ familyComplex S :=
  let ⟨i₀⟩ := ‹Nonempty I›
  ⟨⟨(i₀, y i₀), (mem_graphSimplex_iff y _).mpr rfl⟩, y, hy, Finset.Subset.rfl⟩

/-- Active-vertex form of `graphSimplex y` inside `activeComplex (familyComplex S)`. -/
noncomputable def activeGraphSimplex {I V : Type*} [Finite I] (S : Set (I → V)) (y : I → V) :
    Finset (activeVerts (familyComplex S)) :=
  @Finset.subtype _ (· ∈ activeVerts (familyComplex S)) (Classical.decPred _) (graphSimplex y)

private theorem mem_activeGraphSimplex_iff {I V : Type*} [Finite I] (S : Set (I → V)) (y : I → V)
    (w : activeVerts (familyComplex S)) : w ∈ activeGraphSimplex S y ↔ y w.1.1 = w.1.2 := by
  rw [activeGraphSimplex, @Finset.mem_subtype _ _ (Classical.decPred _), mem_graphSimplex_iff]

private theorem activeGraphSimplex_mem {I V : Type*} [Finite I] [Nonempty I] {S : Set (I → V)}
    {y : I → V} (hy : y ∈ S) : activeGraphSimplex S y ∈ activeComplex (familyComplex S) := by
  classical
  rw [mem_activeComplex_iff, activeGraphSimplex,
    activeSubtype_map_eq (graphSimplex_mem_familyComplex hy)]
  exact graphSimplex_mem_familyComplex hy

/-- The output complex `O_L` of a language `L ⊆ A^I` (`distributed.tex:36-37`). -/
noncomputable abbrev outputComplex {I A : Type*} [Finite I] (L : Set (I → A)) :
    PreAbstractSimplicialComplex (I × A) := familyComplex L

/-- Local view `x|_{W(i)} ∈ (Option B)^{MaxSimplex K}` of process `i` (`distributed.tex:40, 119`).
-/
def localView {I B : Type*} [DecidableEq I] (K : PreAbstractSimplicialComplex I)
    (x : MaxSimplex K → B) (i : I) : MaxSimplex K → Option B :=
  fun M => if i ∈ M.1 then some (x M) else none

@[simp]
theorem localView_apply {I B : Type*} [DecidableEq I] (K : PreAbstractSimplicialComplex I)
    (x : MaxSimplex K → B) (i : I) (M : MaxSimplex K) :
    localView K x i M = if i ∈ M.1 then some (x M) else none := by rw [localView]

private theorem eq_of_localView_eq {I B : Type*} [DecidableEq I]
    {K : PreAbstractSimplicialComplex I} {x₁ x₂ : MaxSimplex K → B} {i : I} {M : MaxSimplex K}
    (hiM : i ∈ M.1) (hloc : localView K x₁ i = localView K x₂ i) : x₁ M = x₂ M := by
  have h := congrFun hloc M; simp only [localView_apply, hiM, ↓reduceIte, Option.some.injEq] at h
  exact h

/-- The input complex `I_K(B)` associated to `K` and `B` (`distributed.tex:39-40`). -/
noncomputable abbrev inputComplex {I : Type*} [Finite I] [DecidableEq I]
    (K : PreAbstractSimplicialComplex I) (B : Type*) :
    PreAbstractSimplicialComplex (I × (MaxSimplex K → Option B)) :=
  familyComplex (Set.range (localView (B := B) K))

theorem mem_inputComplex_iff {I B : Type*} [Finite I] [DecidableEq I]
    (K : PreAbstractSimplicialComplex I) (σ : Finset (I × (MaxSimplex K → Option B))) :
    σ ∈ inputComplex K B ↔ σ.Nonempty ∧ ∃ x : MaxSimplex K → B, σ ⊆ graphSimplex (localView K x) :=
  by simp [inputComplex]

theorem mem_activeVerts_inputComplex_iff {I B : Type*} [Finite I] [DecidableEq I]
    (K : PreAbstractSimplicialComplex I) (p : I × (MaxSimplex K → Option B)) :
    p ∈ activeVerts (inputComplex K B) ↔ ∃ x : MaxSimplex K → B, localView K x p.1 = p.2 := by
  simp [inputComplex]

private theorem chromaticMap_inducedFun {I A B : Type*} [Finite I] [DecidableEq I] [Nonempty I]
    [DecidableEq A] {K : PreAbstractSimplicialComplex I} {L : Set (I → A)}
    (F : ChromaticSimplicialMap (inputComplex K B) (outputComplex L)) (x : MaxSimplex K → B) :
    let f : I → A := fun i => (F.toSimplicialMap
      ⟨(i, localView K x i), (mem_activeVerts_inputComplex_iff K _).mpr ⟨x, rfl⟩⟩).1.2
    f ∈ L ∧ (activeGraphSimplex _ (localView K x)).image F.toSimplicialMap =
      activeGraphSimplex L f := by
  intro f
  rcases (mem_familyComplex_iff L _).mp ((mem_activeComplex_iff _ _).mp
    (F.toSimplicialMap.map_face (activeGraphSimplex_mem (Set.mem_range_self x)))) with
    ⟨_, y, hyL, hsub⟩
  have hfeq : f = y := funext fun i => by
    let vi : activeVerts (inputComplex K B) :=
      ⟨(i, localView K x i), (mem_activeVerts_inputComplex_iff K _).mpr ⟨x, rfl⟩⟩
    have hp := (mem_graphSimplex_iff y (F.toSimplicialMap vi).1).mp (hsub
      (Finset.mem_map.mpr ⟨_, Finset.mem_image.mpr
        ⟨vi, (mem_activeGraphSimplex_iff _ _ vi).mpr rfl, rfl⟩, rfl⟩))
    rw [F.color_eq vi] at hp; exact hp.symm
  refine ⟨hfeq ▸ hyL, Finset.ext fun w => ?_⟩
  rw [mem_activeGraphSimplex_iff]
  refine ⟨fun hw => hfeq ▸ (mem_graphSimplex_iff y w.1).mp (hsub (Finset.mem_map.mpr ⟨w, hw, rfl⟩)),
    fun hfw => Finset.mem_image.mpr ⟨⟨(w.1.1, localView K x w.1.1),
      (mem_activeVerts_inputComplex_iff K _).mpr ⟨x, rfl⟩⟩,
      (mem_activeGraphSimplex_iff _ _ _).mpr rfl, Subtype.ext (Prod.ext (F.color_eq _) hfw)⟩⟩

/-- Surjectivity of `F : I_K(B) → O_L` is equivalent to `distributed.tex:44`: every output simplex
`y ∈ L` is the image of some input simplex `x ∈ B^J`. -/
theorem isSurjective_input_output_iff {I A B : Type*} [Finite I] [DecidableEq I] [Nonempty I]
    [DecidableEq A] {K : PreAbstractSimplicialComplex I} {L : Set (I → A)}
    (F : ChromaticSimplicialMap (inputComplex K B) (outputComplex L)) :
    F.IsSurjective ↔
      ∀ y ∈ L, ∃ x : MaxSimplex K → B,
        (activeGraphSimplex _ (localView K x)).image F.toSimplicialMap =
          activeGraphSimplex L y := by
  classical
  rw [F.isSurjective_iff]
  refine ⟨fun hsurj y hy => ?_, fun hsurj τ hτ => ?_⟩
  · rcases hsurj _ (activeGraphSimplex_mem hy) with ⟨σ, hσ, hσeq⟩
    rcases (mem_inputComplex_iff K _).mp ((mem_activeComplex_iff _ σ).mp hσ) with ⟨_, x, hxsub⟩
    have hsub : σ ⊆ activeGraphSimplex _ (localView K x) := fun v hv =>
      (mem_activeGraphSimplex_iff _ _ v).mpr
        ((mem_graphSimplex_iff _ v.1).mp (hxsub (Finset.mem_map.mpr ⟨v, hv, rfl⟩)))
    have hind := (chromaticMap_inducedFun F x).2
    have hfeq : (fun i => (F.toSimplicialMap ⟨(i, localView K x i),
        (mem_activeVerts_inputComplex_iff K _).mpr ⟨x, rfl⟩⟩).1.2) = y := funext fun i => by
      let wi : activeVerts (outputComplex L) :=
        ⟨(i, y i), (mem_activeVerts_familyComplex_iff L _).mpr ⟨y, hy, rfl⟩⟩
      exact (mem_activeGraphSimplex_iff L _ wi).mp (hind ▸ Finset.image_subset_image hsub
        (hσeq.symm ▸ (mem_activeGraphSimplex_iff L y wi).mpr rfl))
    exact ⟨x, hfeq ▸ hind⟩
  · rcases (mem_familyComplex_iff L _).mp ((mem_activeComplex_iff _ τ).mp hτ) with
      ⟨hτne, y, hyL, hτsub⟩
    rcases hsurj y hyL with ⟨x, hx⟩
    let σ := (activeGraphSimplex _ (localView K x)).filter fun v => F.toSimplicialMap v ∈ τ
    have hσeq : σ.image F.toSimplicialMap = τ := Finset.ext fun w => by
      simp only [σ, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hv⟩, h⟩ => h ▸ hv, fun hw => ?_⟩
      have hwy := (mem_graphSimplex_iff y w.1).mp (hτsub (Finset.mem_map.mpr ⟨w, hw, rfl⟩))
      rcases Finset.mem_image.mp (hx.symm ▸ (mem_activeGraphSimplex_iff L y w).mpr hwy) with
        ⟨v, hv, hFv⟩
      exact ⟨v, ⟨hv, hFv.symm ▸ hw⟩, hFv⟩
    refine ⟨σ, ((activeComplex (inputComplex K B)).isRelLowerSet_faces
      (activeGraphSimplex_mem (Set.mem_range_self x))).2 (Finset.filter_subset _ _) ?_, hσeq⟩
    rcases Finset.map_nonempty.mp hτne with ⟨w, hw⟩
    rcases Finset.mem_image.mp (hσeq.symm ▸ hw) with ⟨v, hv, _⟩
    exact ⟨v, hv⟩

private theorem chromaticMap_of_local_generator {I A B : Type*} [Finite I] [DecidableEq I]
    [DecidableEq A] {K : PreAbstractSimplicialComplex I} {L : Set (I → A)}
    (f : (MaxSimplex K → B) → (I → A)) (hrange : Set.range f = L)
    (hlocal : ∀ i x₁ x₂, localView K x₁ i = localView K x₂ i → f x₁ i = f x₂ i) :
    ∃ F : ChromaticSimplicialMap (inputComplex K B) (outputComplex L), F.IsSurjective := by
  classical
  let pickX : activeVerts (inputComplex K B) → (MaxSimplex K → B) :=
    fun v => Classical.choose ((mem_activeVerts_inputComplex_iff K v.1).mp v.2)
  have hpickX : ∀ v, localView K (pickX v) v.1.1 = v.1.2 :=
    fun v => Classical.choose_spec ((mem_activeVerts_inputComplex_iff K v.1).mp v.2)
  let toFun : activeVerts (inputComplex K B) → activeVerts (outputComplex L) := fun v =>
    ⟨(v.1.1, f (pickX v) v.1.1),
      (mem_activeVerts_familyComplex_iff L _).mpr ⟨f (pickX v), hrange ▸ Set.mem_range_self _, rfl⟩⟩
  let F : ChromaticSimplicialMap (inputComplex K B) (outputComplex L) :=
    ⟨⟨toFun, fun σ hσ => by
      rcases (mem_inputComplex_iff K _).mp ((mem_activeComplex_iff _ σ).mp hσ) with ⟨hσne, x, hsub⟩
      refine (mem_activeComplex_iff _ _).mpr ⟨((Finset.map_nonempty.mp hσne).image toFun).map,
        f x, hrange ▸ Set.mem_range_self x, fun p hp => ?_⟩
      rcases Finset.mem_map.mp hp with ⟨_, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨v, hvσ, rfl⟩
      have hvx := (mem_graphSimplex_iff _ v.1).mp (hsub (Finset.mem_map.mpr ⟨v, hvσ, rfl⟩))
      exact (mem_graphSimplex_iff (f x) _).mpr
        (hlocal v.1.1 (pickX v) x ((hpickX v).trans hvx.symm)).symm⟩, fun _ => rfl⟩
  refine ⟨F, (F.isSurjective_iff).mpr fun τ hτ => ?_⟩
  rcases (mem_familyComplex_iff L _).mp ((mem_activeComplex_iff _ τ).mp hτ) with
    ⟨hτne, y, hyL, hsub⟩
  rcases hrange.symm ▸ hyL with ⟨x, rfl⟩
  let lift : activeVerts (outputComplex L) → activeVerts (inputComplex K B) :=
    fun w => ⟨(w.1.1, localView K x w.1.1), (mem_activeVerts_inputComplex_iff K _).mpr ⟨x, rfl⟩⟩
  have hret : ∀ w ∈ τ, toFun (lift w) = w := fun w hw => Subtype.ext (Prod.ext rfl
    ((hlocal w.1.1 (pickX (lift w)) x (hpickX (lift w))).trans
      ((mem_graphSimplex_iff (f x) w.1).mp (hsub (Finset.mem_map.mpr ⟨w, hw, rfl⟩)))))
  refine ⟨τ.image lift, (mem_activeComplex_iff _ _).mpr
    ⟨((Finset.map_nonempty.mp hτne).image lift).map, localView K x, Set.mem_range_self x,
      fun p hp => by
        rcases Finset.mem_map.mp hp with ⟨_, hv, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩
        exact (mem_graphSimplex_iff _ _).mpr rfl⟩, Finset.ext fun w => by
    simp only [Finset.mem_image, F, PreAbstractSimplicialComplex.SimplicialMap.coe_mk]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ => h ▸ hret u hu ▸ hu,
      fun hw => ⟨lift w, ⟨w, hw, rfl⟩, hret w hw⟩⟩⟩

/-- Proposition (`distributed.tex:46-51`): a complex `K` generates a nonempty language `L` over
finite nonempty `I` and finite `A` iff there exist a finite alphabet `B` and a surjective
chromatic simplicial map `I_K(B) → O_L`. -/
theorem generates_iff_exists_surjective_chromaticMap
    {I A : Type*} [Finite I] [DecidableEq I] [Nonempty I] [Finite A] [DecidableEq A]
    (K : PreAbstractSimplicialComplex I) {L : Set (I → A)} (hL : L.Nonempty) :
    Generates K L ↔
      ∃ (B : Type) (_ : Fintype B)
        (F : ChromaticSimplicialMap (inputComplex K B) (outputComplex L)),
        F.IsSurjective := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : Fintype A := Fintype.ofFinite A
  have : Fintype L := Fintype.ofFinite L
  constructor
  · intro hgen; rw [generates_iff] at hgen
    rcases hgen with ⟨C, H, _, _, g, hgen_g, hKg⟩; rw [generatesFun_iff] at hgen_g
    choose z hz using (fun y : L => show ∃ z : H → C, g z = y.1 from hgen_g ▸ y.2)
    rcases hL with ⟨y₀val, hy₀mem⟩
    let n := Fintype.card L; let e : Fin n ≃ L := (Fintype.equivFin L).symm
    let pickMax : ∀ h : H, (dualWindow g h).Nonempty → MaxSimplex K := fun h hh =>
      Classical.choose (exists_maxSimplex_superset (hKg (dualWindow_mem_commComplex g hh)))
    have hpickMax : ∀ h hh, dualWindow g h ⊆ (pickMax h hh).1 := fun h hh =>
      Classical.choose_spec (exists_maxSimplex_superset (hKg (dualWindow_mem_commComplex g hh)))
    let φ : (MaxSimplex K → Fin n) → (H → C) := fun x h =>
      if hh : (dualWindow g h).Nonempty then z (e (x (pickMax h hh))) h else z ⟨y₀val, hy₀mem⟩ h
    have hrange : Set.range (g ∘ φ) = L := Set.ext fun w =>
      ⟨fun ⟨x, hx⟩ => hx ▸ hgen_g ▸ Set.mem_range_self (φ x), fun hw =>
        ⟨fun _ => e.symm ⟨w, hw⟩, funext fun i =>
          ((determines_iff g i _).mp (determines_inputWindow g i) _ (z ⟨w, hw⟩) fun h hh => by
            have hdw : (dualWindow g h).Nonempty := ⟨i, (mem_dualWindow_iff g h i).mpr hh⟩
            simp [φ, hdw]).trans (congrArg (fun u => u i) (hz ⟨w, hw⟩))⟩⟩
    have hlocal : ∀ i x₁ x₂, localView K x₁ i = localView K x₂ i → (g ∘ φ) x₁ i = (g ∘ φ) x₂ i :=
      fun i x₁ x₂ hloc => (determines_iff g i _).mp (determines_inputWindow g i) (φ x₁) (φ x₂)
        fun h hh => by
          have hdw : (dualWindow g h).Nonempty := ⟨i, (mem_dualWindow_iff g h i).mpr hh⟩
          have hiM := hpickMax h hdw ((mem_dualWindow_iff g h i).mpr hh)
          simp [φ, hdw, eq_of_localView_eq hiM hloc]
    rcases chromaticMap_of_local_generator (g ∘ φ) hrange hlocal with ⟨F, hF⟩
    exact ⟨Fin n, inferInstance, F, hF⟩
  · rintro ⟨B, _, F, hF⟩
    let f : (MaxSimplex K → B) → (I → A) := fun x i =>
      (F.toSimplicialMap
        ⟨(i, localView K x i), (mem_activeVerts_inputComplex_iff K _).mpr ⟨x, rfl⟩⟩).1.2
    refine Generates.of_finite f ((generatesFun_iff f L).mpr (Set.ext fun y =>
      ⟨fun ⟨x, hx⟩ => hx ▸ (chromaticMap_inducedFun F x).1, fun hyL => ?_⟩)) ?_
    · rcases (isSurjective_input_output_iff F).mp hF y hyL with ⟨x, hx⟩
      refine ⟨x, funext fun i => ?_⟩
      let wi : activeVerts (outputComplex L) :=
        ⟨(i, y i), (mem_activeVerts_familyComplex_iff L _).mpr ⟨y, hyL, rfl⟩⟩
      exact (mem_activeGraphSimplex_iff L (f x) wi).mp
        (((chromaticMap_inducedFun F x).2.symm.trans hx) ▸
          (mem_activeGraphSimplex_iff L y wi).mpr rfl)
    · intro _
      rw [commComplex_le_iff]; intro M hMne
      refine (K.isRelLowerSet_faces ((isMaxSimplex_iff K M.1).mp M.2).1).2 (fun i hi => ?_) hMne
      rcases (mem_inputWindow_iff_exists_diff f i M).mp ((mem_dualWindow_iff f M i).mp hi) with
        ⟨x₁, x₂, hx, hne⟩
      by_contra hiM
      have hloc : localView K x₁ i = localView K x₂ i := funext fun M' => by
        simp only [localView_apply]; split_ifs with hiM'
        · rw [hx M' (fun h => hiM (h ▸ hiM'))]
        · rfl
      exact hne (congrArg (fun v => (F.toSimplicialMap v).1.2)
        (Subtype.ext (Prod.ext rfl hloc) :
          (⟨(i, localView K x₁ i), (mem_activeVerts_inputComplex_iff K _).mpr ⟨x₁, rfl⟩⟩ :
            activeVerts (inputComplex K B)) =
          ⟨(i, localView K x₂ i), (mem_activeVerts_inputComplex_iff K _).mpr ⟨x₂, rfl⟩⟩))

end InputOutputComplexes

section ExamplesSection53

/-- The language `card_{\le 1}` on `{0, 1}^3` (`distributed.tex:60`). -/
def cardLeOne3 : Set (Fin 3 → Bool) :=
  {y | (Finset.univ.filter fun i : Fin 3 => y i = true).card ≤ 1}

/-- The language `U_3` on `{0, 1}^3` (`distributed.tex:60`). -/
def uniqueOne3 : Set (Fin 3 → Bool) :=
  {y | (Finset.univ.filter fun i : Fin 3 => y i = true).card = 1}

/-- The complete graph `K_3` on `Fin 3` (`distributed.tex:60`). -/
def completeGraph3 : PreAbstractSimplicialComplex (Fin 3) where
  faces := {S : Finset (Fin 3) | S.Nonempty ∧ S.card ≤ 2}
  isRelLowerSet_faces := fun _ ⟨hSne, hcard⟩ =>
    ⟨hSne, fun {_} hTS hTne => ⟨hTne, (Finset.card_le_card hTS).trans hcard⟩⟩

@[simp]
theorem mem_completeGraph3_iff (S : Finset (Fin 3)) :
    S ∈ completeGraph3 ↔ S.Nonempty ∧ S.card ≤ 2 := Iff.rfl

/-- The path graph `G = K_3 - {0, 2}` on `Fin 3` (`distributed.tex:60`). -/
def pathGraph3 : PreAbstractSimplicialComplex (Fin 3) :=
  twoMissingComplex (0 : Fin 3) (2 : Fin 3)

theorem pathGraph3_le_completeGraph3 : pathGraph3 ≤ completeGraph3 := fun S hS => by
  change S ∈ pathGraph3 at hS; change S ∈ completeGraph3
  rw [pathGraph3, mem_twoMissingComplex_iff (by decide : (0 : Fin 3) ≠ 2)] at hS
  refine ⟨hS.1, ?_⟩
  by_contra hgt
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by
    have := Finset.card_le_univ S; simp at this ⊢; omega)
  exact hS.2 ⟨hSu ▸ Finset.mem_univ 0, hSu ▸ Finset.mem_univ 2⟩

private theorem isMaxSimplex_completeGraph3_edge (a b : Fin 3) (hab : a ≠ b) :
    IsMaxSimplex completeGraph3 ({a, b} : Finset (Fin 3)) :=
  (isMaxSimplex_iff _ _).mpr ⟨⟨⟨a, by simp⟩, by rw [Finset.card_pair hab]⟩, fun T hT hsub =>
    Finset.eq_of_subset_of_card_le hsub (by have := hT.2; rw [Finset.card_pair hab]; omega)⟩

private theorem card_filter_le_one_ne_false {y : Fin 3 → Bool}
    (hy : (Finset.univ.filter fun i : Fin 3 => y i = true).card ≤ 1)
    {i j : Fin 3} (hij : i ≠ j) (hi : y i = true) : y j = false := by
  by_contra hj
  have hj' : y j = true := by cases h : y j <;> simp_all
  have h2 := Finset.card_le_card (show ({i, j} : Finset (Fin 3)) ⊆
    Finset.univ.filter fun k => y k = true from fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hi, hj'])
  rw [Finset.card_pair hij] at h2; omega

/-- Example (`distributed.tex:98`, Table 1): explicit surjective chromatic simplicial map
`I_{K_3}(Bool) → O_{card_{\le 1}}` using `B = Bool`. -/
theorem exists_surjective_chromaticMap_completeGraph3_cardLeOne3 :
    ∃ F : ChromaticSimplicialMap (inputComplex completeGraph3 Bool) (outputComplex cardLeOne3),
      F.IsSurjective := by
  let e01 : MaxSimplex completeGraph3 := ⟨{0, 1}, isMaxSimplex_completeGraph3_edge 0 1 (by decide)⟩
  let e12 : MaxSimplex completeGraph3 := ⟨{1, 2}, isMaxSimplex_completeGraph3_edge 1 2 (by decide)⟩
  let e02 : MaxSimplex completeGraph3 := ⟨{0, 2}, isMaxSimplex_completeGraph3_edge 0 2 (by decide)⟩
  have h01_12 : e01 ≠ e12 := fun h => absurd (congrArg Subtype.val h) (by decide)
  have h01_02 : e01 ≠ e02 := fun h => absurd (congrArg Subtype.val h) (by decide)
  have h12_02 : e12 ≠ e02 := fun h => absurd (congrArg Subtype.val h) (by decide)
  let f : (MaxSimplex completeGraph3 → Bool) → (Fin 3 → Bool) := fun x i =>
    match i with | 0 => (!x e01) && x e02 | 1 => x e01 && (!x e12) | 2 => x e12 && (!x e02)
  have hcard : ∀ a b c : Bool, (Finset.univ.filter fun i : Fin 3 =>
      (match i with | 0 => (!a) && c | 1 => a && (!b) | 2 => b && (!c)) = true).card ≤ 1 := by
    decide
  have hsurj : ∀ u v w : Bool,
      (Finset.univ.filter fun i : Fin 3 =>
        (match i with | 0 => u | 1 => v | 2 => w) = true).card ≤ 1 →
      ∃ a b c : Bool, ((!a) && c) = u ∧ (a && (!b)) = v ∧ (b && (!c)) = w := by decide
  refine chromaticMap_of_local_generator f (Set.ext fun y =>
    ⟨fun ⟨x, hx⟩ => hx ▸ hcard (x e01) (x e12) (x e02), fun hy => ?_⟩) (fun i x₁ x₂ hloc => ?_)
  · have hy' : (Finset.univ.filter fun i : Fin 3 =>
        (match i with | 0 => y 0 | 1 => y 1 | 2 => y 2) = true).card ≤ 1 := by
      have heq : (Finset.univ.filter fun i : Fin 3 =>
          (match i with | 0 => y 0 | 1 => y 1 | 2 => y 2) = true) =
          Finset.univ.filter fun i : Fin 3 => y i = true := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases i <;> rfl
      rw [heq]; exact hy
    rcases hsurj (y 0) (y 1) (y 2) hy' with ⟨a, b, c, ha, hb, hc⟩
    refine ⟨fun M => if M = e01 then a else if M = e12 then b else c, funext fun i => ?_⟩
    fin_cases i
    · change ((!if e01 = e01 then a else _) &&
        (if e02 = e01 then a else if e02 = e12 then b else c)) = y 0
      simpa [h01_02.symm, h12_02.symm] using ha
    · change ((if e01 = e01 then a else _) &&
        (!if e12 = e01 then a else if e12 = e12 then b else c)) = y 1
      simpa [h01_12.symm] using hb
    · change ((if e12 = e01 then a else if e12 = e12 then b else c) &&
        (!if e02 = e01 then a else if e02 = e12 then b else c)) = y 2
      simpa [h01_12.symm, h01_02.symm, h12_02.symm] using hc
  · fin_cases i
    · change ((!x₁ e01) && x₁ e02) = ((!x₂ e01) && x₂ e02)
      rw [eq_of_localView_eq (by decide : (0 : Fin 3) ∈ e01.1) hloc,
        eq_of_localView_eq (by decide : (0 : Fin 3) ∈ e02.1) hloc]
    · change (x₁ e01 && (!x₁ e12)) = (x₂ e01 && (!x₂ e12))
      rw [eq_of_localView_eq (by decide : (1 : Fin 3) ∈ e01.1) hloc,
        eq_of_localView_eq (by decide : (1 : Fin 3) ∈ e12.1) hloc]
    · change (x₁ e12 && (!x₁ e02)) = (x₂ e12 && (!x₂ e02))
      rw [eq_of_localView_eq (by decide : (2 : Fin 3) ∈ e12.1) hloc,
        eq_of_localView_eq (by decide : (2 : Fin 3) ∈ e02.1) hloc]

/-- Example (`distributed.tex:98`, Table 1): `K_3` generates `card_{\le 1}`. -/
theorem generates_completeGraph3_cardLeOne3 : Generates completeGraph3 cardLeOne3 := by
  have hne : cardLeOne3.Nonempty := ⟨fun _ => false, by
    change (Finset.univ.filter fun _ : Fin 3 => false = true).card ≤ 1; decide⟩
  rw [generates_iff_exists_surjective_chromaticMap completeGraph3 hne]
  exact ⟨Bool, inferInstance, exists_surjective_chromaticMap_completeGraph3_cardLeOne3⟩

/-- Example (`distributed.tex:100`, Table 1): `G = K_3 - {0, 2}` does not generate
`card_{\le 1}`. -/
theorem not_generates_pathGraph3_cardLeOne3 : ¬Generates pathGraph3 cardLeOne3 := by
  classical
  intro hgen; rw [generates_iff] at hgen
  rcases hgen with ⟨B, J, _, _, f, hf, hK⟩; rw [generatesFun_iff] at hf
  have hdisj : Disjoint (inputWindow f 0) (inputWindow f 2) :=
    Finset.disjoint_left.mpr fun j hj0 hj2 => by
      have hpath : ({0, 2} : Finset (Fin 3)) ∈ pathGraph3 := hK ((mem_commComplex_iff f _).mpr
        ⟨⟨0, by simp⟩, j, (mem_jointInputWindow_iff f _ j).mpr fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> assumption⟩)
      rw [pathGraph3, mem_twoMissingComplex_iff (by decide : (0 : Fin 3) ≠ 2)] at hpath
      exact hpath.2 ⟨by simp, by simp⟩
  rcases (hf.symm ▸ (by
    change (Finset.univ.filter fun i : Fin 3 => decide (i = 0) = true).card ≤ 1; decide) :
    (fun i : Fin 3 => decide (i = 0)) ∈ Set.range f) with ⟨x0, hx0⟩
  rcases (hf.symm ▸ (by
    change (Finset.univ.filter fun i : Fin 3 => decide (i = 2) = true).card ≤ 1; decide) :
    (fun i : Fin 3 => decide (i = 2)) ∈ Set.range f) with ⟨x2, hx2⟩
  let x : J → B := fun j => if j ∈ inputWindow f 0 then x0 j else x2 j
  have fx0 : f x 0 = true := ((determines_iff f 0 _).mp (determines_inputWindow f 0) x x0
    fun j hj => by rw [Finset.mem_coe] at hj; simp [x, hj]).trans (by rw [hx0]; decide)
  have fx2 : f x 2 = true := ((determines_iff f 2 _).mp (determines_inputWindow f 2) x x2
    fun j hj => by
      rw [Finset.mem_coe] at hj; simp [x, Finset.disjoint_right.mp hdisj hj]).trans
        (by rw [hx2]; decide)
  have hfx : f x ∈ cardLeOne3 := hf ▸ Set.mem_range_self x
  have h0 := card_filter_le_one_ne_false hfx (by decide : (0 : Fin 3) ≠ 2) fx0
  rw [fx2] at h0; exact Bool.noConfusion h0

/-- Example (`distributed.tex:100`): no finite `B` admits a surjective chromatic map
`I_G(B) → O_{card_{\le 1}}`. -/
theorem not_exists_surjective_chromaticMap_pathGraph3_cardLeOne3 :
    ¬∃ (B : Type) (_ : Fintype B)
      (F : ChromaticSimplicialMap (inputComplex pathGraph3 B) (outputComplex cardLeOne3)),
      F.IsSurjective := by
  have hne : cardLeOne3.Nonempty := ⟨fun _ => false, by
    change (Finset.univ.filter fun _ : Fin 3 => false = true).card ≤ 1; decide⟩
  rw [← generates_iff_exists_surjective_chromaticMap pathGraph3 hne]
  exact not_generates_pathGraph3_cardLeOne3

/-- Example (`distributed.tex:102`, Table 1): `K_3` does not generate `U_3`. -/
theorem not_generates_completeGraph3_uniqueOne3 : ¬Generates completeGraph3 uniqueOne3 := by
  classical
  intro hgen; rw [generates_iff] at hgen
  rcases hgen with ⟨B, J, _, _, f, hf, hK⟩; rw [generatesFun_iff] at hf
  have hnot3 : ∀ j : J, ¬(j ∈ inputWindow f 0 ∧ j ∈ inputWindow f 1 ∧ j ∈ inputWindow f 2) := by
    rintro j ⟨h0, h1, h2⟩
    have hk : (Finset.univ : Finset (Fin 3)) ∈ completeGraph3 := hK ((mem_commComplex_iff f _).mpr
      ⟨⟨0, Finset.mem_univ 0⟩, j, (mem_jointInputWindow_iff f _ j).mpr
        fun i _ => by fin_cases i <;> assumption⟩)
    have hcard : (Finset.univ : Finset (Fin 3)).card ≤ 2 := hk.2; simp at hcard
  have huniq : ∀ x (i j : Fin 3), f x i = true → i ≠ j → f x j = false := fun x i j hi hij => by
    have hmem : f x ∈ uniqueOne3 := hf ▸ Set.mem_range_self x
    exact card_filter_le_one_ne_false (le_of_eq hmem) hij hi
  rcases (hf.symm ▸ (by
    change (Finset.univ.filter fun i : Fin 3 => decide (i = 0) = true).card = 1; decide) :
    (fun i : Fin 3 => decide (i = 0)) ∈ Set.range f) with ⟨x0, hx0⟩
  rcases (hf.symm ▸ (by
    change (Finset.univ.filter fun i : Fin 3 => decide (i = 1) = true).card = 1; decide) :
    (fun i : Fin 3 => decide (i = 1)) ∈ Set.range f) with ⟨x1, hx1⟩
  rcases (hf.symm ▸ (by
    change (Finset.univ.filter fun i : Fin 3 => decide (i = 2) = true).card = 1; decide) :
    (fun i : Fin 3 => decide (i = 2)) ∈ Set.range f) with ⟨x2, hx2⟩
  let xstar : J → B := fun j =>
    if j ∈ inputWindow f 0 ∧ j ∈ inputWindow f 1 then x1 j
    else if j ∈ inputWindow f 1 ∧ j ∈ inputWindow f 2 then x2 j
    else if j ∈ inputWindow f 0 ∧ j ∈ inputWindow f 2 then x0 j
    else if j ∈ inputWindow f 0 then x1 j else if j ∈ inputWindow f 1 then x2 j else x0 j
  let yA : J → B := fun j => if j ∈ inputWindow f 1 then x1 j else xstar j
  let yB : J → B := fun j => if j ∈ inputWindow f 2 then x2 j else xstar j
  let yC : J → B := fun j => if j ∈ inputWindow f 0 then x0 j else xstar j
  have h0 : f xstar 0 = false := ((determines_iff f 0 _).mp (determines_inputWindow f 0) xstar yA
    fun j hj => by
      rw [Finset.mem_coe] at hj; by_cases hj1 : j ∈ inputWindow f 1
      · simp [yA, xstar, hj, hj1]
      · simp [yA, hj1]).trans (huniq yA 1 0 (((determines_iff f 1 _).mp
        (determines_inputWindow f 1) yA x1 fun j hj => by
          rw [Finset.mem_coe] at hj; simp [yA, hj]).trans (by rw [hx1]; decide)) (by decide))
  have h1 : f xstar 1 = false := ((determines_iff f 1 _).mp (determines_inputWindow f 1) xstar yB
    fun j hj => by
      rw [Finset.mem_coe] at hj; by_cases hj2 : j ∈ inputWindow f 2
      · simp [yB, xstar, show j ∉ inputWindow f 0 from fun h => hnot3 j ⟨h, hj, hj2⟩, hj, hj2]
      · simp [yB, hj2]).trans (huniq yB 2 1 (((determines_iff f 2 _).mp
        (determines_inputWindow f 2) yB x2 fun j hj => by
          rw [Finset.mem_coe] at hj; simp [yB, hj]).trans (by rw [hx2]; decide)) (by decide))
  have h2 : f xstar 2 = false := ((determines_iff f 2 _).mp (determines_inputWindow f 2) xstar yC
    fun j hj => by
      rw [Finset.mem_coe] at hj; by_cases hj0 : j ∈ inputWindow f 0
      · simp [yC, xstar, hj0, show j ∉ inputWindow f 1 from fun h => hnot3 j ⟨hj0, h, hj⟩, hj]
      · simp [yC, hj0]).trans (huniq yC 0 2 (((determines_iff f 0 _).mp
        (determines_inputWindow f 0) yC x0 fun j hj => by
          rw [Finset.mem_coe] at hj; simp [yC, hj]).trans (by rw [hx0]; decide)) (by decide))
  have hmem : f xstar ∈ uniqueOne3 := hf ▸ Set.mem_range_self xstar
  change (Finset.univ.filter fun i : Fin 3 => f xstar i = true).card = 1 at hmem
  have hem : (Finset.univ.filter fun i : Fin 3 => f xstar i = true) = ∅ := by
    ext i; fin_cases i <;> simp [h0, h1, h2]
  rw [hem] at hmem; simp at hmem

/-- Example (`distributed.tex:102`): no finite `B` admits a surjective chromatic map
`I_{K_3}(B) → O_{U_3}`. -/
theorem not_exists_surjective_chromaticMap_completeGraph3_uniqueOne3 :
    ¬∃ (B : Type) (_ : Fintype B)
      (F : ChromaticSimplicialMap (inputComplex completeGraph3 B) (outputComplex uniqueOne3)),
      F.IsSurjective := by
  have hne : uniqueOne3.Nonempty := ⟨fun i => decide (i = 0), by
    change (Finset.univ.filter fun i : Fin 3 => decide (i = 0) = true).card = 1; decide⟩
  rw [← generates_iff_exists_surjective_chromaticMap completeGraph3 hne]
  exact not_generates_completeGraph3_uniqueOne3

/-- Example (`distributed.tex:60-68`, Table 1): `G = K_3 - {0, 2}` does not generate `U_3`. -/
theorem not_generates_pathGraph3_uniqueOne3 : ¬Generates pathGraph3 uniqueOne3 :=
  fun h => not_generates_completeGraph3_uniqueOne3 (h.mono pathGraph3_le_completeGraph3)

end ExamplesSection53

section RevisitedSection54

/-- A chromatic complex `M` over `I × V` is a color-join across `(I₀, I₁)` if combining any face
with colors in `I₀` and any face with colors in `I₁` yields a face of `M`. -/
def IsColorJoin {I V : Type*} [DecidableEq I] [DecidableEq V]
    (M : PreAbstractSimplicialComplex (I × V)) (I₀ I₁ : Set I) : Prop :=
  ∀ σ₀ ∈ M, ∀ σ₁ ∈ M, (∀ p ∈ σ₀, p.1 ∈ I₀) → (∀ p ∈ σ₁, p.1 ∈ I₁) → σ₀ ∪ σ₁ ∈ M

private theorem familyComplex_eq_map_join
    {I V V₀ V₁ : Type*} [Finite I] [DecidableEq I] [DecidableEq V]
    {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁)
    (S : Set (I → V)) (S₀ : Set (I₀ → V₀)) (S₁ : Set (I₁ → V₁))
    (hS₀ : S₀.Nonempty) (hS₁ : S₁.Nonempty)
    (φ₀ : I₀ × V₀ → I × V) (φ₁ : I₁ × V₁ → I × V)
    (hsplit : ∀ y ∈ S, ∃ y₀ ∈ S₀, ∃ y₁ ∈ S₁,
      (∀ u : I₀, φ₀ (u, y₀ u) = (u.1, y u.1)) ∧ (∀ v : I₁, φ₁ (v, y₁ v) = (v.1, y v.1)))
    (hmerge : ∀ y₀ ∈ S₀, ∀ y₁ ∈ S₁, ∃ y ∈ S,
      (∀ u : I₀, φ₀ (u, y₀ u) = (u.1, y u.1)) ∧ (∀ v : I₁, φ₁ (v, y₁ v) = (v.1, y v.1))) :
    familyComplex S = ((familyComplex S₀).join (familyComplex S₁)).map (Sum.elim φ₀ φ₁) := by
  classical
  have huniv := ((isPartition_iff I₀ I₁).mp hpart).2.1
  refine SetLike.ext fun σ => ?_
  rw [mem_familyComplex_iff, PreAbstractSimplicialComplex.mem_map_iff]
  refine ⟨fun ⟨hσne, y, hyS, hsub⟩ => ?_, fun ⟨τ, hτ, hτeq⟩ => ?_⟩
  · rcases hsplit y hyS with ⟨y₀, hy₀, y₁, hy₁, hφ₀, hφ₁⟩
    let lift : I × V → (I₀ × V₀) ⊕ (I₁ × V₁) := fun p =>
      if hi0 : p.1 ∈ I₀ then Sum.inl (⟨p.1, hi0⟩, y₀ ⟨p.1, hi0⟩)
      else Sum.inr (⟨p.1, (Set.eq_univ_iff_forall.mp huniv p.1).resolve_left hi0⟩,
        y₁ ⟨p.1, (Set.eq_univ_iff_forall.mp huniv p.1).resolve_left hi0⟩)
    have hret : ∀ p ∈ σ, Sum.elim φ₀ φ₁ (lift p) = p := fun p hp => by
      have hpy := (mem_graphSimplex_iff y p).mp (hsub hp)
      dsimp only [lift]; split_ifs with hi0
      · exact (hφ₀ ⟨p.1, hi0⟩).trans (Prod.ext rfl hpy)
      · exact (hφ₁ ⟨p.1, _⟩).trans (Prod.ext rfl hpy)
    let τ := σ.image lift
    refine ⟨τ, PreAbstractSimplicialComplex.mem_join_iff.mpr ⟨hσne.image _, ?_, ?_⟩,
      Finset.ext fun p => by
        simp only [τ, Finset.mem_image]
        exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, h⟩ => by rw [← h, hret q hq]; exact hq,
          fun hp => ⟨lift p, ⟨p, hp, rfl⟩, hret p hp⟩⟩⟩
    · by_cases hL0 : τ.toLeft = ∅
      · exact Or.inl hL0
      · refine Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hL0, y₀, hy₀, fun q hq => ?_⟩
        rcases Finset.mem_image.mp (Finset.mem_toLeft.mp hq) with ⟨p, _, hpq⟩
        dsimp only [lift] at hpq
        by_cases hi0 : p.1 ∈ I₀
        · simp only [hi0, ↓reduceDIte, Sum.inl.injEq] at hpq
          rw [← hpq]; exact (mem_graphSimplex_iff y₀ _).mpr rfl
        · simp [hi0] at hpq
    · by_cases hR0 : τ.toRight = ∅
      · exact Or.inl hR0
      · refine Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hR0, y₁, hy₁, fun q hq => ?_⟩
        rcases Finset.mem_image.mp (Finset.mem_toRight.mp hq) with ⟨p, _, hpq⟩
        dsimp only [lift] at hpq
        by_cases hi0 : p.1 ∈ I₀
        · simp [hi0] at hpq
        · simp only [hi0, ↓reduceDIte, Sum.inr.injEq] at hpq
          rw [← hpq]; exact (mem_graphSimplex_iff y₁ _).mpr rfl
  · subst hτeq
    rcases PreAbstractSimplicialComplex.mem_join_iff.mp hτ with ⟨hτne, hleft, hright⟩
    rcases hS₀ with ⟨w₀, hw₀⟩; rcases hS₁ with ⟨w₁, hw₁⟩
    rcases hleft.elim (fun h => ⟨w₀, hw₀, by simp [h]⟩) (fun h => h.2) with ⟨y₀, hy₀, hsub0⟩
    rcases hright.elim (fun h => ⟨w₁, hw₁, by simp [h]⟩) (fun h => h.2) with ⟨y₁, hy₁, hsub1⟩
    rcases hmerge y₀ hy₀ y₁ hy₁ with ⟨y, hyS, hφ₀, hφ₁⟩
    refine ⟨hτne.image _, y, hyS, fun p hp => ?_⟩
    rcases Finset.mem_image.mp hp with ⟨⟨u, a⟩ | ⟨v, b⟩, hzτ, rfl⟩
    · have ha : y₀ u = a := (mem_graphSimplex_iff y₀ (u, a)).mp (hsub0 (Finset.mem_toLeft.mpr hzτ))
      change φ₀ (u, a) ∈ graphSimplex y; rw [← ha, hφ₀ u]; exact (mem_graphSimplex_iff y _).mpr rfl
    · have hb : y₁ v = b := (mem_graphSimplex_iff y₁ (v, b)).mp (hsub1 (Finset.mem_toRight.mpr hzτ))
      change φ₁ (v, b) ∈ graphSimplex y; rw [← hb, hφ₁ v]; exact (mem_graphSimplex_iff y _).mpr rfl

/-- Color-preserving equivalence `(I₀ × A) ⊕ (I₁ × A) ≃ I × A` induced by `I = I₀ ⊔ I₁`. -/
noncomputable def partProdEquiv {I : Type*} {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁)
    (A : Type*) : (I₀ × A) ⊕ (I₁ × A) ≃ I × A where
  toFun := Sum.elim (fun p => (p.1.1, p.2)) (fun q => (q.1.1, q.2))
  invFun p := @dite _ (p.1 ∈ I₀) (Classical.propDecidable _)
    (fun hi0 => Sum.inl (⟨p.1, hi0⟩, p.2))
    (fun hi0 => Sum.inr
      (⟨p.1, (Set.eq_univ_iff_forall.mp ((isPartition_iff I₀ I₁).mp hpart).2.1 p.1).resolve_left
        hi0⟩, p.2))
  left_inv := by
    classical
    have hdisj := ((isPartition_iff I₀ I₁).mp hpart).1
    rintro (⟨⟨i, hi0⟩, a⟩ | ⟨⟨i, hi1⟩, a⟩)
    · simp [hi0]
    · simp [show i ∉ I₀ from fun h => hdisj.le_bot ⟨h, hi1⟩]
  right_inv := by classical rintro ⟨i, a⟩; dsimp only; split_ifs <;> rfl

/-- Section 5.4 (`distributed.tex:111`): `L` splits as `π_{I₀}(L) × π_{I₁}(L)` iff `O_L` is the
simplicial join of `O_{π_{I₀}(L)}` and `O_{π_{I₁}(L)}`. -/
theorem outputComplex_eq_map_join_iff {I A : Type*} [Finite I] [DecidableEq I] [DecidableEq A]
    {L : Set (I → A)} (hL : L.Nonempty) {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁) :
    (∀ y₀ ∈ projLang I₀ L, ∀ y₁ ∈ projLang I₁ L,
      ∃ x ∈ L, x ∘ Subtype.val = y₀ ∧ x ∘ Subtype.val = y₁) ↔
      outputComplex L =
        ((outputComplex (projLang I₀ L)).join (outputComplex (projLang I₁ L))).map
          (partProdEquiv hpart A) := by
  rcases (isPartition_iff I₀ I₁).mp hpart with ⟨_, _, hI₀ne, hI₁ne⟩
  rcases hL with ⟨w₀, hw₀L⟩
  refine ⟨fun hprod => familyComplex_eq_map_join hpart L (projLang I₀ L) (projLang I₁ L)
    ⟨w₀ ∘ Subtype.val, (mem_projLang_iff I₀ L _).mpr ⟨w₀, hw₀L, rfl⟩⟩
    ⟨w₀ ∘ Subtype.val, (mem_projLang_iff I₁ L _).mpr ⟨w₀, hw₀L, rfl⟩⟩
    (fun p => (p.1.1, p.2)) (fun q => (q.1.1, q.2))
    (fun y hy => ⟨y ∘ Subtype.val, (mem_projLang_iff I₀ L _).mpr ⟨y, hy, rfl⟩,
      y ∘ Subtype.val, (mem_projLang_iff I₁ L _).mpr ⟨y, hy, rfl⟩, fun _ => rfl, fun _ => rfl⟩)
    (fun y₀ hy₀ y₁ hy₁ => let ⟨x, hxL, hx0, hx1⟩ := hprod y₀ hy₀ y₁ hy₁
      ⟨x, hxL, fun u => Prod.ext rfl (congrFun hx0 u).symm,
        fun v => Prod.ext rfl (congrFun hx1 v).symm⟩),
    fun heq y₀ hy₀ y₁ hy₁ => ?_⟩
  have : Nonempty I₀ := hI₀ne.to_subtype; have : Nonempty I₁ := hI₁ne.to_subtype
  have hmemO : ((graphSimplex y₀).disjSum (graphSimplex y₁)).image (partProdEquiv hpart A) ∈
      outputComplex L := heq.symm ▸ PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,
    PreAbstractSimplicialComplex.disjSum_mem_join
      (graphSimplex_mem_familyComplex hy₀) (graphSimplex_mem_familyComplex hy₁), rfl⟩
  rcases (mem_familyComplex_iff L _).mp hmemO with ⟨_, x, hxL, hsub⟩
  refine ⟨x, hxL, funext fun u => (mem_graphSimplex_iff x _).mp (hsub (Finset.mem_image.mpr
    ⟨Sum.inl (u, y₀ u), Finset.mem_disjSum.mpr
      (Or.inl ⟨_, (mem_graphSimplex_iff y₀ _).mpr rfl, rfl⟩), rfl⟩)),
    funext fun v => (mem_graphSimplex_iff x _).mp (hsub (Finset.mem_image.mpr
      ⟨Sum.inr (v, y₁ v), Finset.mem_disjSum.mpr
        (Or.inr ⟨_, (mem_graphSimplex_iff y₁ _).mpr rfl, rfl⟩), rfl⟩))⟩

/-- Section 5.4 (`distributed.tex:111`): `L` is not irreducible iff `O_L` is a join of output
complexes across a nontrivial partition. -/
theorem not_isIrreducibleLang_iff_exists_outputComplex_eq_join
    {I A : Type*} [Finite I] [DecidableEq I] [DecidableEq A]
    {L : Set (I → A)} (hL : L.Nonempty) :
    ¬IsIrreducibleLang L ↔
      ∃ (I₀ I₁ : Set I) (hpart : IsPartition I₀ I₁),
        outputComplex L =
          ((outputComplex (projLang I₀ L)).join (outputComplex (projLang I₁ L))).map
            (partProdEquiv hpart A) := by
  rw [isIrreducibleLang_iff, not_not]
  exact exists_congr fun I₀ => exists_congr fun I₁ =>
    ⟨fun ⟨hp, h⟩ => ⟨hp, (outputComplex_eq_map_join_iff hL hp).mp h⟩,
     fun ⟨hp, h⟩ => ⟨hp, (outputComplex_eq_map_join_iff hL hp).mpr h⟩⟩

theorem isColorJoin_outputComplex_iff {I A : Type*} [Finite I] [DecidableEq I] [DecidableEq A]
    {L : Set (I → A)} {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁) :
    IsColorJoin (outputComplex L) I₀ I₁ ↔
      ∀ y₀ ∈ projLang I₀ L, ∀ y₁ ∈ projLang I₁ L,
        ∃ x ∈ L, x ∘ Subtype.val = y₀ ∧ x ∘ Subtype.val = y₁ := by
  classical
  rcases (isPartition_iff I₀ I₁).mp hpart with ⟨_, _, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩
  refine ⟨fun hjoin y₀ hy₀ y₁ hy₁ => ?_, fun hprod σ₀ hσ₀ σ₁ hσ₁ h0 h1 => ?_⟩
  · rcases (mem_projLang_iff I₀ L _).mp hy₀ with ⟨w₀, hw₀L, rfl⟩
    rcases (mem_projLang_iff I₁ L _).mp hy₁ with ⟨w₁, hw₁L, rfl⟩
    have hunion := hjoin ((graphSimplex w₀).filter fun p => p.1 ∈ I₀)
      ⟨⟨(i₀, w₀ i₀), Finset.mem_filter.mpr ⟨(mem_graphSimplex_iff w₀ (i₀, w₀ i₀)).mpr rfl, hi₀⟩⟩,
        w₀, hw₀L, Finset.filter_subset _ _⟩
      ((graphSimplex w₁).filter fun p => p.1 ∈ I₁)
      ⟨⟨(i₁, w₁ i₁), Finset.mem_filter.mpr ⟨(mem_graphSimplex_iff w₁ (i₁, w₁ i₁)).mpr rfl, hi₁⟩⟩,
        w₁, hw₁L, Finset.filter_subset _ _⟩
      (fun _ hp => (Finset.mem_filter.mp hp).2) (fun _ hp => (Finset.mem_filter.mp hp).2)
    rcases (mem_familyComplex_iff L _).mp hunion with ⟨_, x, hxL, hsub⟩
    refine ⟨x, hxL, funext fun ⟨i, hi⟩ => (mem_graphSimplex_iff x (i, w₀ i)).mp
      (hsub (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨(mem_graphSimplex_iff w₀ (i, w₀ i)).mpr rfl, hi⟩))),
      funext fun ⟨i, hi⟩ => (mem_graphSimplex_iff x (i, w₁ i)).mp
        (hsub (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨(mem_graphSimplex_iff w₁ (i, w₁ i)).mpr rfl, hi⟩)))⟩
  · rcases (mem_familyComplex_iff L σ₀).mp hσ₀ with ⟨hσ₀ne, y₀, hy₀L, hsub0⟩
    rcases (mem_familyComplex_iff L σ₁).mp hσ₁ with ⟨_, y₁, hy₁L, hsub1⟩
    rcases hprod _ ((mem_projLang_iff I₀ L _).mpr ⟨y₀, hy₀L, rfl⟩)
      _ ((mem_projLang_iff I₁ L _).mpr ⟨y₁, hy₁L, rfl⟩) with ⟨x, hxL, hx0, hx1⟩
    refine ⟨hσ₀ne.mono Finset.subset_union_left, x, hxL, fun p hp => ?_⟩
    rcases Finset.mem_union.mp hp with hp0 | hp1
    · exact (mem_graphSimplex_iff x p).mpr
        ((congrFun hx0 ⟨p.1, h0 p hp0⟩).trans ((mem_graphSimplex_iff y₀ p).mp (hsub0 hp0)))
    · exact (mem_graphSimplex_iff x p).mpr
        ((congrFun hx1 ⟨p.1, h1 p hp1⟩).trans ((mem_graphSimplex_iff y₁ p).mp (hsub1 hp1)))

/-- Bijection between maximal simplices of `K₀`, `K₁` and `binarySumComplex I₀ I₁ K₀ K₁`. -/
noncomputable def maxSimplexSumEquiv {I : Type*} {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁)
    (K₀ : PreAbstractSimplicialComplex I₀) (K₁ : PreAbstractSimplicialComplex I₁) :
    MaxSimplex K₀ ⊕ MaxSimplex K₁ ≃ MaxSimplex (binarySumComplex I₀ I₁ K₀ K₁) := by
  classical
  have hdisj := ((isPartition_iff I₀ I₁).mp hpart).1
  have hno01 : ∀ (σ : Finset I₀) (τ : Finset I₁), σ.Nonempty →
      ¬(σ.map (Function.Embedding.subtype (· ∈ I₀)) ⊆
        τ.map (Function.Embedding.subtype (· ∈ I₁))) := fun σ τ ⟨u, hu⟩ hsub => by
    have hm := hsub (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
    simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hm
    rcases hm with ⟨v, _, hv⟩; exact hdisj.le_bot ⟨u.2, hv ▸ v.2⟩
  have hno10 : ∀ (σ : Finset I₀) (τ : Finset I₁), τ.Nonempty →
      ¬(τ.map (Function.Embedding.subtype (· ∈ I₁)) ⊆
        σ.map (Function.Embedding.subtype (· ∈ I₀))) := fun σ τ ⟨v, hv⟩ hsub => by
    have hm := hsub (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hm
    rcases hm with ⟨u, _, hu⟩; exact hdisj.le_bot ⟨hu ▸ u.2, v.2⟩
  let toFun : MaxSimplex K₀ ⊕ MaxSimplex K₁ → MaxSimplex (binarySumComplex I₀ I₁ K₀ K₁)
    | Sum.inl M₀ => ⟨M₀.1.map (Function.Embedding.subtype (· ∈ I₀)), by
        rcases (isMaxSimplex_iff K₀ M₀.1).mp M₀.2 with ⟨hM₀, hmax⟩
        refine (isMaxSimplex_iff _ _).mpr ⟨(mem_binarySumComplex_iff I₀ I₁ K₀ K₁ _).mpr
          ⟨(K₀.isRelLowerSet_faces hM₀).1.map, Or.inl ⟨M₀.1, hM₀, rfl⟩⟩, fun T hT hsub => ?_⟩
        rcases (mem_binarySumComplex_iff I₀ I₁ K₀ K₁ T).mp hT with
          ⟨_, ⟨σ, hσ, rfl⟩ | ⟨τ, _, rfl⟩⟩
        · exact congrArg _ (hmax σ hσ fun u hu => by
            rcases Finset.mem_map.mp (hsub (Finset.mem_map.mpr ⟨u, hu, rfl⟩)) with ⟨v, hv, hvu⟩
            exact Subtype.ext hvu ▸ hv)
        · exact absurd hsub (hno01 M₀.1 τ (K₀.isRelLowerSet_faces hM₀).1)⟩
    | Sum.inr M₁ => ⟨M₁.1.map (Function.Embedding.subtype (· ∈ I₁)), by
        rcases (isMaxSimplex_iff K₁ M₁.1).mp M₁.2 with ⟨hM₁, hmax⟩
        refine (isMaxSimplex_iff _ _).mpr ⟨(mem_binarySumComplex_iff I₀ I₁ K₀ K₁ _).mpr
          ⟨(K₁.isRelLowerSet_faces hM₁).1.map, Or.inr ⟨M₁.1, hM₁, rfl⟩⟩, fun T hT hsub => ?_⟩
        rcases (mem_binarySumComplex_iff I₀ I₁ K₀ K₁ T).mp hT with
          ⟨_, ⟨σ, _, rfl⟩ | ⟨τ, hτ, rfl⟩⟩
        · exact absurd hsub (hno10 σ M₁.1 (K₁.isRelLowerSet_faces hM₁).1)
        · exact congrArg _ (hmax τ hτ fun u hu => by
            rcases Finset.mem_map.mp (hsub (Finset.mem_map.mpr ⟨u, hu, rfl⟩)) with ⟨v, hv, hvu⟩
            exact Subtype.ext hvu ▸ hv)⟩
  refine Equiv.ofBijective toFun ⟨?_, fun M => ?_⟩
  · rintro (M₀ | M₁) (N₀ | N₁) heq
    · exact congrArg Sum.inl (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val heq)))
    · exact absurd (le_of_eq (congrArg Subtype.val heq))
        (hno01 M₀.1 N₁.1 (K₀.isRelLowerSet_faces ((isMaxSimplex_iff K₀ _).mp M₀.2).1).1)
    · exact absurd (le_of_eq (congrArg Subtype.val heq))
        (hno10 N₀.1 M₁.1 (K₁.isRelLowerSet_faces ((isMaxSimplex_iff K₁ _).mp M₁.2).1).1)
    · exact congrArg Sum.inr (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val heq)))
  · rcases (isMaxSimplex_iff _ M.1).mp M.2 with ⟨hM, hMmax⟩
    rcases (mem_binarySumComplex_iff I₀ I₁ K₀ K₁ M.1).mp hM with
      ⟨_, ⟨σ, hσ, hσeq⟩ | ⟨τ, hτ, hτeq⟩⟩
    · refine ⟨Sum.inl ⟨σ, (isMaxSimplex_iff K₀ σ).mpr ⟨hσ, fun σ' hσ' hsub =>
        Finset.map_injective _ (hσeq.trans (hMmax _ ((mem_binarySumComplex_iff I₀ I₁ K₀ K₁ _).mpr
          ⟨(K₀.isRelLowerSet_faces hσ').1.map, Or.inl ⟨σ', hσ', rfl⟩⟩)
          (hσeq ▸ Finset.map_subset_map.mpr hsub)))⟩⟩, Subtype.ext hσeq⟩
    · refine ⟨Sum.inr ⟨τ, (isMaxSimplex_iff K₁ τ).mpr ⟨hτ, fun τ' hτ' hsub =>
        Finset.map_injective _ (hτeq.trans (hMmax _ ((mem_binarySumComplex_iff I₀ I₁ K₀ K₁ _).mpr
          ⟨(K₁.isRelLowerSet_faces hτ').1.map, Or.inr ⟨τ', hτ', rfl⟩⟩)
          (hτeq ▸ Finset.map_subset_map.mpr hsub)))⟩⟩, Subtype.ext hτeq⟩

/-- Color-preserving vertex embedding `(I_{K₀}(B) ⋆ I_{K₁}(B)) → I_{K₀ ⊔ K₁}(B)`. -/
noncomputable def inputJoinMap {I : Type*} {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁)
    (K₀ : PreAbstractSimplicialComplex I₀) (K₁ : PreAbstractSimplicialComplex I₁) (B : Type*) :
    (I₀ × (MaxSimplex K₀ → Option B)) ⊕ (I₁ × (MaxSimplex K₁ → Option B)) →
      I × (MaxSimplex (binarySumComplex I₀ I₁ K₀ K₁) → Option B) :=
  Sum.elim
    (fun p => (p.1.1, fun M =>
      Sum.elim p.2 (fun _ => none) ((maxSimplexSumEquiv hpart K₀ K₁).symm M)))
    (fun q => (q.1.1, fun M =>
      Sum.elim (fun _ => none) q.2 ((maxSimplexSumEquiv hpart K₀ K₁).symm M)))

theorem inputJoinMap_injective {I : Type*} {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁)
    (K₀ : PreAbstractSimplicialComplex I₀) (K₁ : PreAbstractSimplicialComplex I₁) (B : Type*) :
    Function.Injective (inputJoinMap hpart K₀ K₁ B) := by
  have hdisj := ((isPartition_iff I₀ I₁).mp hpart).1
  rintro (⟨i₀, u₀⟩ | ⟨i₁, u₁⟩) (⟨j₀, v₀⟩ | ⟨j₁, v₁⟩) heq
  · exact congrArg Sum.inl (Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (funext fun M₀ => by
      simpa using congrFun (Prod.mk.inj heq).2 (maxSimplexSumEquiv hpart K₀ K₁ (Sum.inl M₀))))
  · exact (hdisj.le_bot ⟨i₀.2, (Prod.mk.inj heq).1 ▸ j₁.2⟩).elim
  · exact (hdisj.le_bot ⟨(Prod.mk.inj heq).1 ▸ j₀.2, i₁.2⟩).elim
  · exact congrArg Sum.inr (Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (funext fun M₁ => by
      simpa using congrFun (Prod.mk.inj heq).2 (maxSimplexSumEquiv hpart K₀ K₁ (Sum.inr M₁))))

/-- Section 5.4 (`distributed.tex:112`): `I_{K₀ ⊔ K₁}(B)` is isomorphic (via `inputJoinMap`) to
the simplicial join of `I_{K₀}(B)` and `I_{K₁}(B)`. -/
theorem inputComplex_binarySumComplex_eq_map_join
    {I B : Type*} [Finite I] [DecidableEq I] [Nonempty B]
    {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁)
    (K₀ : PreAbstractSimplicialComplex I₀) (K₁ : PreAbstractSimplicialComplex I₁) :
    inputComplex (binarySumComplex I₀ I₁ K₀ K₁) B =
      @PreAbstractSimplicialComplex.map _ _ (Classical.decEq _)
        ((inputComplex K₀ B).join (inputComplex K₁ B)) (inputJoinMap hpart K₀ K₁ B) := by
  classical
  have hdisj := ((isPartition_iff I₀ I₁).mp hpart).1
  let eM := maxSimplexSumEquiv hpart K₀ K₁
  rcases ‹Nonempty B› with ⟨b₀⟩
  have hloc₀ : ∀ (x : MaxSimplex (binarySumComplex I₀ I₁ K₀ K₁) → B) (u : I₀),
      (u.1, fun M => Sum.elim (localView K₀ (fun M₀ => x (eM (Sum.inl M₀))) u) (fun _ => none)
        (eM.symm M)) = (u.1, localView (binarySumComplex I₀ I₁ K₀ K₁) x u.1) := fun x u =>
    Prod.ext rfl (funext fun M => by
      obtain ⟨M₀ | M₁, rfl⟩ := eM.surjective M
      · have hiff : u.1 ∈ (eM (Sum.inl M₀)).1 ↔ u ∈ M₀.1 := by
          change u.1 ∈ M₀.1.map (Function.Embedding.subtype (· ∈ I₀)) ↔ _; simp [Finset.mem_map]
        simp [eM, localView_apply, hiff]
      · have hnot : u.1 ∉ (eM (Sum.inr M₁)).1 := fun hm => by
          change u.1 ∈ M₁.1.map (Function.Embedding.subtype (· ∈ I₁)) at hm
          rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩; exact hdisj.le_bot ⟨u.2, hv ▸ v.2⟩
        simp [eM, localView_apply, hnot])
  have hloc₁ : ∀ (x : MaxSimplex (binarySumComplex I₀ I₁ K₀ K₁) → B) (v : I₁),
      (v.1, fun M => Sum.elim (fun _ => none) (localView K₁ (fun M₁ => x (eM (Sum.inr M₁))) v)
        (eM.symm M)) = (v.1, localView (binarySumComplex I₀ I₁ K₀ K₁) x v.1) := fun x v =>
    Prod.ext rfl (funext fun M => by
      obtain ⟨M₀ | M₁, rfl⟩ := eM.surjective M
      · have hnot : v.1 ∉ (eM (Sum.inl M₀)).1 := fun hm => by
          change v.1 ∈ M₀.1.map (Function.Embedding.subtype (· ∈ I₀)) at hm
          rcases Finset.mem_map.mp hm with ⟨u, _, hu⟩; exact hdisj.le_bot ⟨hu ▸ u.2, v.2⟩
        simp [eM, localView_apply, hnot]
      · have hiff : v.1 ∈ (eM (Sum.inr M₁)).1 ↔ v ∈ M₁.1 := by
          change v.1 ∈ M₁.1.map (Function.Embedding.subtype (· ∈ I₁)) ↔ _; simp [Finset.mem_map]
        simp [eM, localView_apply, hiff])
  have hmap := familyComplex_eq_map_join hpart
    (Set.range (localView (binarySumComplex I₀ I₁ K₀ K₁) (B := B)))
    (Set.range (localView K₀ (B := B))) (Set.range (localView K₁ (B := B)))
    ⟨localView K₀ (fun _ => b₀), Set.mem_range_self _⟩
    ⟨localView K₁ (fun _ => b₀), Set.mem_range_self _⟩
    (fun p => (p.1.1, fun M => Sum.elim p.2 (fun _ => none) (eM.symm M)))
    (fun q => (q.1.1, fun M => Sum.elim (fun _ => none) q.2 (eM.symm M)))
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, Set.mem_range_self (fun M₀ => x (eM (Sum.inl M₀))),
        _, Set.mem_range_self (fun M₁ => x (eM (Sum.inr M₁))), hloc₀ x, hloc₁ x⟩)
    (by
      rintro _ ⟨x₀, rfl⟩ _ ⟨x₁, rfl⟩
      let x : MaxSimplex (binarySumComplex I₀ I₁ K₀ K₁) → B := fun M => Sum.elim x₀ x₁ (eM.symm M)
      exact ⟨localView _ x, Set.mem_range_self x,
        fun u => by simpa [x] using hloc₀ x u, fun v => by simpa [x] using hloc₁ x v⟩)
  convert hmap using 2; rfl

theorem isColorJoin_inputComplex_of_partition {I B : Type*} [Finite I] [DecidableEq I]
    {K : PreAbstractSimplicialComplex I} {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁)
    (hdisc : ∀ S ∈ K, (S : Set I) ⊆ I₀ ∨ (S : Set I) ⊆ I₁) :
    @IsColorJoin I (MaxSimplex K → Option B) _ (Classical.decEq _) (inputComplex K B) I₀ I₁ := by
  classical
  have hdisj := ((isPartition_iff I₀ I₁).mp hpart).1
  intro σ₀ hσ₀ σ₁ hσ₁ h0 h1
  rcases (mem_inputComplex_iff K σ₀).mp hσ₀ with ⟨hσ₀ne, x₀, hsub0⟩
  rcases (mem_inputComplex_iff K σ₁).mp hσ₁ with ⟨_, x₁, hsub1⟩
  let x : MaxSimplex K → B := fun M => if (M.1 : Set I) ⊆ I₀ then x₀ M else x₁ M
  refine (mem_inputComplex_iff K _).mpr ⟨hσ₀ne.mono Finset.subset_union_left, x, fun p hp => ?_⟩
  rcases Finset.mem_union.mp hp with hp0 | hp1
  · rw [mem_graphSimplex_iff, ← (mem_graphSimplex_iff _ p).mp (hsub0 hp0)]
    funext M; simp only [localView_apply]; split_ifs with hpM
    · simp [x, (hdisc M.1 ((isMaxSimplex_iff K M.1).mp M.2).1).resolve_right
        fun hM1 => hdisj.le_bot ⟨h0 p hp0, hM1 hpM⟩]
    · rfl
  · rw [mem_graphSimplex_iff, ← (mem_graphSimplex_iff _ p).mp (hsub1 hp1)]
    funext M; simp only [localView_apply]; split_ifs with hpM
    · simp [x, show ¬((M.1 : Set I) ⊆ I₀) from fun hM => hdisj.le_bot ⟨hM hpM, h1 p hp1⟩]
    · rfl

/-- Section 5.4 (`distributed.tex:112`): for `|B| ≥ 2`, `K` is disconnected iff `I_K(B)` splits as
a color-join across some nontrivial partition. -/
theorem not_isConnectedComplex_iff_exists_inputComplex_isColorJoin
    {I B : Type*} [Finite I] [DecidableEq I] [Nontrivial B]
    (K : PreAbstractSimplicialComplex I) :
    ¬IsConnectedComplex K ↔
      ∃ I₀ I₁ : Set I, IsPartition I₀ I₁ ∧
        @IsColorJoin I (MaxSimplex K → Option B) _ (Classical.decEq _)
          (inputComplex K B) I₀ I₁ := by
  classical
  rw [isConnectedComplex_iff, not_not]
  refine exists_congr fun I₀ => exists_congr fun I₁ =>
    ⟨fun ⟨hp, hd⟩ => ⟨hp, isColorJoin_inputComplex_of_partition hp hd⟩, fun ⟨hp, hj⟩ => ⟨hp, ?_⟩⟩
  intro S hSK; by_contra hnot; push Not at hnot
  rcases Set.not_subset.mp hnot.1 with ⟨i₁, hi₁S, hi₁n0⟩
  rcases Set.not_subset.mp hnot.2 with ⟨i₀, hi₀S, hi₀n1⟩
  have huniv := ((isPartition_iff I₀ I₁).mp hp).2.1
  have hi₀ : i₀ ∈ I₀ := (Set.eq_univ_iff_forall.mp huniv i₀).resolve_right hi₀n1
  have hi₁ : i₁ ∈ I₁ := (Set.eq_univ_iff_forall.mp huniv i₁).resolve_left hi₁n0
  rcases exists_maxSimplex_superset hSK with ⟨M, hST⟩
  rcases exists_pair_ne B with ⟨b₀, b₁, hbne⟩
  have hunion := hj {(i₀, localView K (fun _ => b₀) i₀)}
    ((mem_inputComplex_iff K _).mpr ⟨Finset.singleton_nonempty _, fun _ => b₀,
      Finset.singleton_subset_iff.mpr ((mem_graphSimplex_iff _ _).mpr rfl)⟩)
    {(i₁, localView K (fun _ => b₁) i₁)}
    ((mem_inputComplex_iff K _).mpr ⟨Finset.singleton_nonempty _, fun _ => b₁,
      Finset.singleton_subset_iff.mpr ((mem_graphSimplex_iff _ _).mpr rfl)⟩)
    (fun _ h => by rw [Finset.mem_singleton.mp h]; exact hi₀)
    (fun _ h => by rw [Finset.mem_singleton.mp h]; exact hi₁)
  rcases (mem_inputComplex_iff K _).mp hunion with ⟨_, x, hsub⟩
  exact hbne ((eq_of_localView_eq (hST hi₀S) ((mem_graphSimplex_iff _ _).mp
    (hsub (Finset.mem_union_left _ (Finset.mem_singleton_self _))))).symm.trans
    (eq_of_localView_eq (hST hi₁S) ((mem_graphSimplex_iff _ _).mp
      (hsub (Finset.mem_union_right _ (Finset.mem_singleton_self _))))))

/-- Section 5.4 (`distributed.tex:114`): surjective chromatic simplicial maps preserve color-joins.
-/
theorem IsColorJoin.of_surjective_chromaticMap
    {I V₁ V₂ : Type*} [DecidableEq I] [DecidableEq V₁] [DecidableEq V₂]
    {K₁ : PreAbstractSimplicialComplex (I × V₁)} {K₂ : PreAbstractSimplicialComplex (I × V₂)}
    {I₀ I₁ : Set I} (F : ChromaticSimplicialMap K₁ K₂) (hsurj : F.IsSurjective)
    (hjoin : IsColorJoin K₁ I₀ I₁) : IsColorJoin K₂ I₀ I₁ := by
  classical
  intro τ₀ hτ₀ τ₁ hτ₁ h0 h1
  rcases (F.isSurjective_iff).mp hsurj (τ₀.subtype (· ∈ activeVerts K₂))
    ((mem_activeComplex_iff K₂ _).mpr (by rw [activeSubtype_map_eq hτ₀]; exact hτ₀)) with
    ⟨σ₀', hσ₀', hσ₀eq⟩
  rcases (F.isSurjective_iff).mp hsurj (τ₁.subtype (· ∈ activeVerts K₂))
    ((mem_activeComplex_iff K₂ _).mpr (by rw [activeSubtype_map_eq hτ₁]; exact hτ₁)) with
    ⟨σ₁', hσ₁', hσ₁eq⟩
  have hcol : ∀ (σ' : Finset (activeVerts K₁)) (τ' : Finset (activeVerts K₂)) (S : Set I),
      σ'.image F.toSimplicialMap = τ' → (∀ w ∈ τ', w.1.1 ∈ S) →
      ∀ p ∈ σ'.map (Function.Embedding.subtype (· ∈ activeVerts K₁)), p.1 ∈ S := by
    intro σ' τ' S heq hS p hp
    rcases Finset.mem_map.mp hp with ⟨v, hv, rfl⟩
    change v.1.1 ∈ S; rw [← F.color_eq v]
    exact hS (F.toSimplicialMap v) (heq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  have himg := F.toSimplicialMap.map_face ((mem_activeComplex_iff K₁ (σ₀' ∪ σ₁')).mpr (by
    rw [Finset.map_union]
    exact hjoin _ ((mem_activeComplex_iff K₁ _).mp hσ₀') _ ((mem_activeComplex_iff K₁ _).mp hσ₁')
      (hcol σ₀' _ I₀ hσ₀eq fun w hw => h0 w.1 (Finset.mem_subtype.mp hw))
      (hcol σ₁' _ I₁ hσ₁eq fun w hw => h1 w.1 (Finset.mem_subtype.mp hw))))
  rw [Finset.image_union, hσ₀eq, hσ₁eq, mem_activeComplex_iff, Finset.map_union,
    activeSubtype_map_eq hτ₀, activeSubtype_map_eq hτ₁] at himg
  exact himg

/-- Section 5.4 (`distributed.tex:114`): topological proof of Proposition `prop_irreducible`
(forward direction). -/
theorem not_isIrreducibleLang_of_generates_not_isConnected
    {I A : Type*} [Finite I] [Nonempty I] [Finite A]
    {K : PreAbstractSimplicialComplex I} {L : Set (I → A)} (hL : L.Nonempty)
    (hgen : Generates K L) (hdisc : ¬IsConnectedComplex K) : ¬IsIrreducibleLang L := by
  classical
  rw [generates_iff_exists_surjective_chromaticMap K hL] at hgen
  rcases hgen with ⟨B, _, F, hF⟩
  rw [isConnectedComplex_iff, not_not] at hdisc
  rcases hdisc with ⟨I₀, I₁, hpart, hsep⟩
  have hjoinO := (isColorJoin_inputComplex_of_partition hpart hsep).of_surjective_chromaticMap F hF
  rw [isIrreducibleLang_iff, not_not]
  exact ⟨I₀, I₁, hpart, (isColorJoin_outputComplex_iff hpart).mp hjoinO⟩

/-- Section 5.4 (`distributed.tex:121`): surjective chromatic simplicial maps preserve
connectedness on active vertices. -/
theorem IsConnectedActive.of_surjective_chromaticMap
    {C V₁ V₂ : Type*} [DecidableEq C] [DecidableEq V₂]
    {K₁ : PreAbstractSimplicialComplex (C × V₁)} {K₂ : PreAbstractSimplicialComplex (C × V₂)}
    (F : ChromaticSimplicialMap K₁ K₂) (hsurj : F.IsSurjective)
    (hconn : IsConnectedActive K₁) : IsConnectedActive K₂ := by
  rw [IsConnectedActive, isConnectedComplex_iff] at hconn ⊢
  rintro ⟨V₀, V₁, hpart, hsep⟩
  rcases (isPartition_iff V₀ V₁).mp hpart with ⟨hdisj, huniv, ⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩⟩
  have hFsurj : Function.Surjective F.toSimplicialMap := fun w => by
    rcases (F.isSurjective_iff).mp hsurj {w}
      ((mem_activeComplex_iff K₂ _).mpr (by rw [Finset.map_singleton]; exact w.2)) with
      ⟨σ, hσ, hσeq⟩
    rcases ((activeComplex K₁).isRelLowerSet_faces hσ).1 with ⟨v, hv⟩
    exact ⟨v, Finset.mem_singleton.mp (hσeq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩)⟩
  rcases hFsurj w₀ with ⟨v₀, hv₀⟩; rcases hFsurj w₁ with ⟨v₁, hv₁⟩
  refine hconn ⟨F.toSimplicialMap ⁻¹' V₀, F.toSimplicialMap ⁻¹' V₁, (isPartition_iff _ _).mpr
    ⟨Set.disjoint_left.mpr fun _ h0 h1 => hdisj.le_bot ⟨h0, h1⟩,
      Set.ext fun v => ⟨fun _ => Set.mem_univ v, fun _ => by
        change F.toSimplicialMap v ∈ V₀ ∪ V₁; rw [huniv]; trivial⟩,
      ⟨v₀, by simpa [hv₀] using hw₀⟩, ⟨v₁, by simpa [hv₁] using hw₁⟩⟩, fun σ hσ =>
    (hsep (σ.image F.toSimplicialMap) (F.toSimplicialMap.map_face hσ)).imp
      (fun h v hv => h (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
      (fun h v hv => h (Finset.mem_image.mpr ⟨v, hv, rfl⟩))⟩

private theorem mem_top_pre_iff {ι : Type*} {σ : Finset ι} :
    σ ∈ (⊤ : PreAbstractSimplicialComplex ι) ↔ σ.Nonempty := by
  rw [← AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_top_iff]

/-- Section 5.4 (`distributed.tex:119`): if `K ≠ ⊤`, then `I_K(B)` is connected on its active
vertices. -/
theorem isConnectedActive_inputComplex_of_ne_top
    {I B : Type*} [Finite I] [DecidableEq I]
    {K : PreAbstractSimplicialComplex I} (hne : K ≠ ⊤) :
    IsConnectedActive (inputComplex K B) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : Nonempty I := by
    by_contra hem; rw [not_nonempty_iff] at hem
    refine hne (SetLike.ext fun S => ?_)
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S; subst hS; rw [mem_top_pre_iff]
    exact ⟨fun h => (K.isRelLowerSet_faces h).1, fun h => absurd h Finset.not_nonempty_empty⟩
  have hnot_univ : (Finset.univ : Finset I) ∉ K := fun huniv => hne (SetLike.ext fun S => by
    rw [mem_top_pre_iff]
    exact ⟨fun h => (K.isRelLowerSet_faces h).1,
      fun hSne => (K.isRelLowerSet_faces huniv).2 (Finset.subset_univ S) hSne⟩)
  rw [isConnectedActive_iff]
  rintro ⟨U₀, U₁, hdisj, huniv, ⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, hsep⟩
  rcases (mem_activeVerts_inputComplex_iff K v₀).mp (huniv ▸ Or.inl hv₀) with ⟨x, hx⟩
  rcases (mem_activeVerts_inputComplex_iff K v₁).mp (huniv ▸ Or.inr hv₁) with ⟨y, hy⟩
  let n := Fintype.card I; let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let seq : ℕ → (MaxSimplex K → B) := fun k M =>
    if ∀ r : Fin n, r.val < k → e r ∈ M.1 then x M else y M
  have hind : ∀ k ≤ n, (graphSimplex (localView K (seq k)) : Set _) ⊆ U₀ := fun k hk => by
    induction k with
    | zero =>
      rw [show seq 0 = x from funext fun _ => by simp [seq]]
      exact (hsep _ (graphSimplex_mem_familyComplex (Set.mem_range_self x))).resolve_right
        fun h1 => hdisj.le_bot ⟨hv₀, h1 ((mem_graphSimplex_iff _ v₀).mpr hx)⟩
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_le hk; let i : I := e ⟨m, hm⟩
      have hloc : localView K (seq (m + 1)) i = localView K (seq m) i := funext fun M => by
        simp only [localView_apply]; split_ifs with hiM
        · congr 1
          have hiff : (∀ r : Fin n, r.val < m + 1 → e r ∈ M.1) ↔
              (∀ r : Fin n, r.val < m → e r ∈ M.1) :=
            ⟨fun h r hr => h r (Nat.lt_succ_of_lt hr), fun h r hr =>
              (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (h r) fun heq =>
                (Fin.ext heq : r = ⟨m, hm⟩) ▸ hiM⟩
          simp [seq, hiff]
        · rfl
      let w : I × (MaxSimplex K → Option B) := (i, localView K (seq m) i)
      exact (hsep _ (graphSimplex_mem_familyComplex (Set.mem_range_self _))).resolve_right
        fun h1 => hdisj.le_bot ⟨ih (Nat.le_of_succ_le hk) ((mem_graphSimplex_iff _ w).mpr rfl),
          h1 ((mem_graphSimplex_iff _ w).mpr hloc)⟩
  have hseqn : seq n = y := funext fun M => by
    have hnot : ¬(∀ r : Fin n, r.val < n → e r ∈ M.1) := fun hall => hnot_univ (by
      have heq : M.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => by
        simpa using hall (e.symm i) (e.symm i).isLt
      exact heq ▸ ((isMaxSimplex_iff K M.1).mp M.2).1)
    change (if ∀ r : Fin n, r.val < n → e r ∈ M.1 then x M else y M) = y M
    rw [ite_eq_right_iff]; exact fun h => absurd h hnot
  exact hdisj.le_bot ⟨(hseqn ▸ hind n le_rfl) ((mem_graphSimplex_iff _ v₁).mpr hy), hv₁⟩

/-- Section 5.4 (`distributed.tex:118`): if `K = ⊤` and `|B| ≥ 2`, then `I_K(B)` is disconnected
on its active vertices. -/
theorem not_isConnectedActive_inputComplex_top
    {I B : Type*} [Finite I] [DecidableEq I] [Nonempty I] [Nontrivial B] :
    ¬IsConnectedActive (inputComplex (⊤ : PreAbstractSimplicialComplex I) B) := by
  have : Fintype I := Fintype.ofFinite I
  rcases ‹Nonempty I› with ⟨i₀⟩; rcases exists_pair_ne B with ⟨b₀, b₁, hbne⟩
  let M_univ : MaxSimplex (⊤ : PreAbstractSimplicialComplex I) :=
    ⟨Finset.univ, (isMaxSimplex_iff ⊤ _).mpr ⟨mem_top_pre_iff.mpr ⟨i₀, Finset.mem_univ i₀⟩,
      fun T _ hsub => Finset.Subset.antisymm hsub (Finset.subset_univ T)⟩⟩
  refine not_isConnectedActive_of_pred (fun p => p.2 M_univ = some b₀)
    (x₀ := (i₀, localView ⊤ (fun _ => b₀) i₀)) (x₁ := (i₀, localView ⊤ (fun _ => b₁) i₀))
    ((mem_activeVerts_inputComplex_iff ⊤ _).mpr ⟨fun _ => b₀, rfl⟩)
    ((mem_activeVerts_inputComplex_iff ⊤ _).mpr ⟨fun _ => b₁, rfl⟩)
    (by simp [localView_apply, M_univ]) (by simp [localView_apply, M_univ, hbne.symm])
    fun σ hσ => ?_
  rcases (mem_inputComplex_iff ⊤ σ).mp hσ with ⟨_, x, hsub⟩
  by_cases hx : x M_univ = b₀
  · exact Or.inl fun p hp => by
      have hp' := congrFun ((mem_graphSimplex_iff _ p).mp (hsub hp)) M_univ
      simpa [localView_apply, M_univ, hx] using hp'.symm
  · exact Or.inr fun p hp => by
      have hp' := congrFun ((mem_graphSimplex_iff _ p).mp (hsub hp)) M_univ
      simp [← hp', localView_apply, M_univ, hx]

/-- Section 5.4 (`distributed.tex:116-120`): for nonempty finite `I` and `|B| ≥ 2`, `I_K(B)` is
connected on its active vertices iff `K ≠ ⊤`. -/
theorem isConnectedActive_inputComplex_iff
    {I B : Type*} [Finite I] [DecidableEq I] [Nonempty I] [Nontrivial B]
    (K : PreAbstractSimplicialComplex I) : IsConnectedActive (inputComplex K B) ↔ K ≠ ⊤ :=
  ⟨fun hconn htop => not_isConnectedActive_inputComplex_top (htop ▸ hconn),
   isConnectedActive_inputComplex_of_ne_top⟩

/-- Section 5.4 (`distributed.tex:121`): when `|A| ≥ 2` and `I` is nonempty, `O_{constSeqLang}` is
disconnected on its active vertices. -/
theorem not_isConnectedActive_outputComplex_constSeqLang
    {I A : Type*} [Finite I] [Nonempty I] [Nontrivial A] :
    ¬IsConnectedActive (outputComplex (constSeqLang I A)) := by
  rcases ‹Nonempty I› with ⟨i₀⟩; rcases exists_pair_ne A with ⟨a₀, a₁, hane⟩
  refine not_isConnectedActive_of_pred (fun p : I × A => p.2 = a₀)
    (x₀ := (i₀, a₀)) (x₁ := (i₀, a₁))
    ((mem_activeVerts_familyComplex_iff _ _).mpr
      ⟨Function.const I a₀, mem_constSeqLang_iff.mpr ⟨a₀, fun _ => rfl⟩, rfl⟩)
    ((mem_activeVerts_familyComplex_iff _ _).mpr
      ⟨Function.const I a₁, mem_constSeqLang_iff.mpr ⟨a₁, fun _ => rfl⟩, rfl⟩)
    rfl hane.symm fun σ hσ => ?_
  rcases (mem_familyComplex_iff _ σ).mp hσ with ⟨_, y, hy, hsub⟩
  rcases mem_constSeqLang_iff.mp hy with ⟨a, ha⟩
  by_cases ha0 : a = a₀
  · exact Or.inl fun p hp => ((mem_graphSimplex_iff y p).mp (hsub hp)).symm.trans (ha p.1 ▸ ha0)
  · exact Or.inr fun p hp h => ha0 (by rw [← ha p.1, (mem_graphSimplex_iff y p).mp (hsub hp), h])

/-- Section 5.4 (`distributed.tex:121`): topological derivation of Example `ex_constant`. -/
theorem generates_constSeqLang_eq_top_of_topology
    {I A : Type*} [Finite I] [Nonempty I] [Finite A] [Nontrivial A]
    {K : PreAbstractSimplicialComplex I} (hgen : Generates K (constSeqLang I A)) : K = ⊤ := by
  classical
  rcases exists_pair_ne A with ⟨a₀, _, _⟩
  have hL : (constSeqLang I A).Nonempty :=
    ⟨Function.const I a₀, mem_constSeqLang_iff.mpr ⟨a₀, fun _ => rfl⟩⟩
  rw [generates_iff_exists_surjective_chromaticMap K hL] at hgen
  rcases hgen with ⟨B, _, F, hF⟩
  by_contra hne
  exact not_isConnectedActive_outputComplex_constSeqLang
    ((isConnectedActive_inputComplex_of_ne_top hne).of_surjective_chromaticMap F hF)

end RevisitedSection54

end Papers.arxiv_2511_21226
end
