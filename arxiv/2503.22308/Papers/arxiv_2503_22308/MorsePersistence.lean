module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Persistent homology of
   Morse decomposition in Markov chains based on combinatorial multivector fields",
   arXiv:2503.22308 (v1), https://arxiv.org/abs/2503.22308v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.RelativeHomology
public import PaperLib.AlgebraicTopology.PersistentHomology.ExtendedBottleneck
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2503_22308.MarkovMultivector

/-!
# Morse Decompositions, Topological Indices, and Elder-Rule Persistence for Markov Chains

Formalizes Sections 2.3, 3.2, 4.1, and 4.2 of Donald Woukeng, *Persistent homology of Morse
decomposition in Markov chains based on combinatorial multivector fields* (`arXiv:2503.22308v1`),
under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2503_22308.ConleyHomology`, `Papers.arxiv_2503_22308.isCriticalCellSet`,
  `Papers.arxiv_2503_22308.isRegularCellSet`, `Papers.arxiv_2503_22308.morseTopologicalIndex`,
  `Papers.arxiv_2503_22308.bettiOne_closure_of_connected`,
  `Papers.arxiv_2503_22308.relBettiOne_of_edge_anchored`.
- `Papers.arxiv_2503_22308.morseSets`, `Papers.arxiv_2503_22308.exists_morseSet_subset_of_lt`,
  `Papers.arxiv_2503_22308.morseSet_eq_sUnion_of_le`,
  `Papers.arxiv_2503_22308.morseSets_interleaving`,
  `Papers.arxiv_2503_22308.mGraph_not_subgraph_of_lt`.
- `Papers.arxiv_2503_22308.posOffDiagThresholds`,
  `Papers.arxiv_2503_22308.morsePersistenceDiagramFromList`,
  `Papers.arxiv_2503_22308.morsePersistenceDiagram`,
  `Papers.arxiv_2503_22308.morsePersistenceDiagramFromList_eq_of_morseSets_eq`,
  `Papers.arxiv_2503_22308.bottleneckDist_morsePersistenceDiagram_le_of_orderPreserving`.

## Source correspondence
- Sections 2.3 (`main.tex:300–351`), 3.2 (`main.tex:602–652`), 4.1–4.2 (`main.tex:670–748`).

## Formalization Notes
- `main.tex:644` claims that for $\gamma_1 < \gamma_2$, $G_{\gamma_1}$ is a subgraph of
  $G_{\gamma_2}$. In fact, merging multivectors shrinks the vertex set of $G_\gamma$ as $\gamma$
  increases (`mGraph_not_subgraph_of_lt`); the sound functorial repair is the quiver
  homomorphism `TopologicalSpace.CombinatorialMultivectorField.coarsenMap_hom` inducing
  `exists_morseSet_subset_of_lt`.
-/

public section
namespace Papers.arxiv_2503_22308
open Relation Set Topology TopologicalSpace

/-! ### Simplicial pairs, homological Conley index, and 1D dimension formulas -/

section ConleyAndTopologicalIndex
variable {S : Type*}

/-- Simplicial precomplex on $S$ induced by a downward-closed subset $C$ of `MarkovCell P`. -/
def lowerSetPreComplex (P : Matrix S S ℝ) (C : Set (MarkovCell P)) (hC : IsLowerSet C) :
    PreAbstractSimplicialComplex S where
  faces := {σ : Finset S | ∃ h : σ ∈ markovSimplicialComplex P, (⟨σ, h⟩ : MarkovCell P) ∈ C}
  isRelLowerSet_faces := fun {_} ⟨hσ, hc⟩ ↦ ⟨((markovSimplicialComplex P).isRelLowerSet_faces hσ).1,
    fun {_} hτσ hτ ↦ ⟨((markovSimplicialComplex P).isRelLowerSet_faces hσ).2 hτσ hτ,
      hC (le_iff_subset.mpr hτσ) hc⟩⟩
@[simp, grind =] theorem mem_lowerSetPreComplex_iff {P : Matrix S S ℝ} {C : Set (MarkovCell P)}
    {hC : IsLowerSet C} {σ : Finset S} : σ ∈ lowerSetPreComplex P C hC ↔
      ∃ h : σ ∈ markovSimplicialComplex P, (⟨σ, h⟩ : MarkovCell P) ∈ C := Iff.rfl

theorem isLowerSet_closure_markovCell (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    IsLowerSet (closure A) := Topology.IsUpperSet.isClosed_iff_isLower.mp isClosed_closure
theorem isLowerSet_mouth_markovCell (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    IsLowerSet (mouth A) :=
  Topology.IsUpperSet.isClosed_iff_isLower.mp
    (isLocallyClosed_iff_isClosed_mouth.mp (isLocallyClosed_markovCell P A))

/-- Simplicial precomplex on $S$ whose faces are the cells in $\mathrm{cl}(A)$. -/
def closurePreComplex (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    PreAbstractSimplicialComplex S :=
  lowerSetPreComplex P (closure A) (isLowerSet_closure_markovCell P A)
theorem closurePreComplex_def (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    closurePreComplex P A =
      lowerSetPreComplex P (closure A) (isLowerSet_closure_markovCell P A) := by rfl
@[simp, grind =] theorem mem_closurePreComplex_iff {P : Matrix S S ℝ} {A : Set (MarkovCell P)}
    {σ : Finset S} : σ ∈ closurePreComplex P A ↔
      ∃ h : σ ∈ markovSimplicialComplex P, (⟨σ, h⟩ : MarkovCell P) ∈ closure A := Iff.rfl

/-- Simplicial precomplex on $S$ whose faces are the cells in $\mathrm{mo}(A)$. -/
def mouthPreComplex (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    PreAbstractSimplicialComplex S :=
  lowerSetPreComplex P (mouth A) (isLowerSet_mouth_markovCell P A)
theorem mouthPreComplex_def (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    mouthPreComplex P A = lowerSetPreComplex P (mouth A) (isLowerSet_mouth_markovCell P A) := by
  rfl
@[simp, grind =] theorem mem_mouthPreComplex_iff {P : Matrix S S ℝ} {A : Set (MarkovCell P)}
    {σ : Finset S} : σ ∈ mouthPreComplex P A ↔
      ∃ h : σ ∈ markovSimplicialComplex P, (⟨σ, h⟩ : MarkovCell P) ∈ mouth A := Iff.rfl

theorem mouthPreComplex_le_closurePreComplex (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    mouthPreComplex P A ≤ closurePreComplex P A := fun _ ⟨h, hc⟩ ↦ ⟨h, mouth_subset_closure A hc⟩

@[simp] theorem mouthPreComplex_eq_bot_iff_isClosed {P : Matrix S S ℝ} {A : Set (MarkovCell P)} :
    mouthPreComplex P A = ⊥ ↔ IsClosed A := by
  rw [isClosed_iff_mouth_eq_empty]
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun c hc ↦ ?_,
    fun h ↦ SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, False.elim⟩⟩
  · have hm : c.1 ∈ mouthPreComplex P A := ⟨c.2, hc⟩; rw [h] at hm; exact hm
  · obtain ⟨_, hc⟩ := mem_mouthPreComplex_iff.mp hσ; rw [h] at hc; exact hc

/-- Promotion of `closurePreComplex P A` to an `AbstractSimplicialComplex` on active vertices. -/
def closureVertexComplex (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    AbstractSimplicialComplex (closurePreComplex P A).vertexSet :=
  (closurePreComplex P A).toVertexComplex
theorem closureVertexComplex_def (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    closureVertexComplex P A = (closurePreComplex P A).toVertexComplex := by rfl

/-- Restriction of `mouthPreComplex P A` to the active vertex set of `closurePreComplex P A`. -/
def mouthSubcomplex (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    PreAbstractSimplicialComplex (closurePreComplex P A).vertexSet :=
  (mouthPreComplex P A).restrictToSet (closurePreComplex P A).vertexSet
theorem mouthSubcomplex_def (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    mouthSubcomplex P A =
      (mouthPreComplex P A).restrictToSet (closurePreComplex P A).vertexSet := by rfl

@[simp] theorem mouthSubcomplex_eq_bot_iff_isClosed {P : Matrix S S ℝ} {A : Set (MarkovCell P)} :
    mouthSubcomplex P A = ⊥ ↔ IsClosed A := by
  rw [mouthSubcomplex_def, PreAbstractSimplicialComplex.restrictToSet_eq_bot_iff,
    ← mouthPreComplex_eq_bot_iff_isClosed]
  refine ⟨fun h ↦ SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, False.elim⟩,
    fun h _ _ hv ↦ by rw [h] at hv; exact hv⟩
  obtain ⟨v, hv⟩ := ((mouthPreComplex P A).isRelLowerSet_faces hσ).1
  have hvM := (mouthPreComplex P A).singleton_mem_of_mem hσ hv
  exact h v ((PreAbstractSimplicialComplex.mem_vertexSet_iff).mpr
    (mouthPreComplex_le_closurePreComplex P A hvM)) hvM

theorem card_le_two_of_mem_closureVertexComplex {P : Matrix S S ℝ} {A : Set (MarkovCell P)}
    {σ : Finset (closurePreComplex P A).vertexSet} (hσ : σ ∈ closureVertexComplex P A) :
    σ.card ≤ 2 := by
  rw [closureVertexComplex_def, PreAbstractSimplicialComplex.mem_toVertexComplex_iff] at hσ
  simpa using card_le_two_of_mem_markovSimplicialComplex hσ.1

private lemma finite_face_closureVertexComplex_of_finite {P : Matrix S S ℝ}
    {A : Set (MarkovCell P)} (hfin : (closure A).Finite) :
    Finite (TauCeti.SetLike.Face (closureVertexComplex P A)) :=
  PreAbstractSimplicialComplex.finite_faces_toVertexComplex
    ((hfin.image Subtype.val).subset fun σ ⟨h, hc⟩ ↦ ⟨⟨σ, h⟩, hc, rfl⟩)

section LinearOrderedState
variable [LinearOrder S]

/-- Rational relative simplicial Conley homology $H_n(\mathrm{cl}(A), \mathrm{mo}(A))$. -/
abbrev ConleyHomology (P : Matrix S S ℝ) (A : Set (MarkovCell P)) (n : ℕ) : Type _ :=
  (closureVertexComplex P A).RelativeSimplicialHomology (mouthSubcomplex P A) ℚ n

/-- Criticality predicate on cell sets: $H_*(\mathrm{cl}(V), \mathrm{mo}(V); \mathbb{Q}) \ne 0$. -/
def isCriticalCellSet (P : Matrix S S ℝ) (V : Set (MarkovCell P)) : Prop :=
  ∃ n : ℕ, Nontrivial (ConleyHomology P V n)
theorem isCriticalCellSet_def (P : Matrix S S ℝ) (V : Set (MarkovCell P)) :
    isCriticalCellSet P V = ∃ n : ℕ, Nontrivial (ConleyHomology P V n) := by rfl
theorem isCriticalCellSet_iff {P : Matrix S S ℝ} {V : Set (MarkovCell P)} :
    isCriticalCellSet P V ↔ ∃ n : ℕ, Nontrivial (ConleyHomology P V n) := Iff.rfl

/-- Regularity predicate on cell subsets: all degrees of `ConleyHomology` are trivial. -/
def isRegularCellSet (P : Matrix S S ℝ) (V : Set (MarkovCell P)) : Prop :=
  ¬ isCriticalCellSet P V
theorem isRegularCellSet_def (P : Matrix S S ℝ) (V : Set (MarkovCell P)) :
    isRegularCellSet P V = ¬ isCriticalCellSet P V := by rfl
@[simp] theorem isRegularCellSet_iff {P : Matrix S S ℝ} {V : Set (MarkovCell P)} :
    isRegularCellSet P V ↔ ¬ isCriticalCellSet P V := Iff.rfl

private noncomputable def pairTopologicalIndex (K L : PreAbstractSimplicialComplex S) : ℕ × ℕ :=
  (K.toVertexComplex.bettiNumber ℚ 1,
    K.toVertexComplex.relativeBettiNumber (L.restrictToSet K.vertexSet) ℚ 1)
private def pairIsCritical (K L : PreAbstractSimplicialComplex S) : Prop :=
  ∃ n : ℕ, Nontrivial
    (K.toVertexComplex.RelativeSimplicialHomology (L.restrictToSet K.vertexSet) ℚ n)

/-- Dimensional topological index $(\dim H_1(\overline{M}), \dim \mathrm{Ind}_1(M))$. -/
noncomputable def morseTopologicalIndex (P : Matrix S S ℝ) (M : Set (MarkovCell P)) : ℕ × ℕ :=
  ((closureVertexComplex P M).bettiNumber ℚ 1,
    (closureVertexComplex P M).relativeBettiNumber (mouthSubcomplex P M) ℚ 1)
theorem morseTopologicalIndex_def (P : Matrix S S ℝ) (M : Set (MarkovCell P)) :
    morseTopologicalIndex P M = ((closureVertexComplex P M).bettiNumber ℚ 1,
      (closureVertexComplex P M).relativeBettiNumber (mouthSubcomplex P M) ℚ 1) := by rfl
@[simp] theorem morseTopologicalIndex_fst (P : Matrix S S ℝ) (M : Set (MarkovCell P)) :
    (morseTopologicalIndex P M).1 = (closureVertexComplex P M).bettiNumber ℚ 1 := by rfl
@[simp] theorem morseTopologicalIndex_snd (P : Matrix S S ℝ) (M : Set (MarkovCell P)) :
    (morseTopologicalIndex P M).2 =
      (closureVertexComplex P M).relativeBettiNumber (mouthSubcomplex P M) ℚ 1 := by rfl

theorem morseTopologicalIndex_of_isClosed {P : Matrix S S ℝ} {M : Set (MarkovCell P)}
    (hM : IsClosed M) : (morseTopologicalIndex P M).2 = (morseTopologicalIndex P M).1 := by
  rw [morseTopologicalIndex_snd, morseTopologicalIndex_fst,
    mouthSubcomplex_eq_bot_iff_isClosed.mpr hM, AbstractSimplicialComplex.relativeBettiNumber_bot]
end LinearOrderedState

private lemma lowerSetPreComplex_eq_of_image {P P' : Matrix S S ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    {C : Set (MarkovCell P)} {C' : Set (MarkovCell P')} (hC : IsLowerSet C) (hC' : IsLowerSet C')
    (himg : markovCellCongr hsupp '' C = C') :
    lowerSetPreComplex P' C' hC' = lowerSetPreComplex P C hC := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_lowerSetPreComplex_iff, mem_lowerSetPreComplex_iff, ← himg]
  refine ⟨fun ⟨_, c, hc, hce⟩ ↦ ?_, fun ⟨h, hc⟩ ↦ ?_⟩
  · have hval : (c : Finset S) = σ := by
      have hv := congrArg (fun z : MarkovCell P' ↦ (z : Finset S)) hce
      rwa [markovCellCongr_val] at hv
    subst hval; exact ⟨c.2, hc⟩
  · have h' : σ ∈ markovSimplicialComplex P' := by
      have hm := (markovCellCongr hsupp ⟨σ, h⟩).2; rwa [markovCellCongr_val] at hm
    exact ⟨h', ⟨σ, h⟩, hc, Subtype.ext (markovCellCongr_val hsupp _)⟩

/-- Support congruence preserves `closurePreComplex` identically on $S$. -/
theorem closurePreComplex_image_markovCellCongr {P P' : Matrix S S ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j)) (A : Set (MarkovCell P)) :
    closurePreComplex P' (markovCellCongr hsupp '' A) = closurePreComplex P A :=
  lowerSetPreComplex_eq_of_image hsupp _ _ (markovCellCongr_image_closure hsupp A)

/-- Support congruence preserves `mouthPreComplex` identically on $S$. -/
theorem mouthPreComplex_image_markovCellCongr {P P' : Matrix S S ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j)) (A : Set (MarkovCell P)) :
    mouthPreComplex P' (markovCellCongr hsupp '' A) = mouthPreComplex P A :=
  lowerSetPreComplex_eq_of_image hsupp _ _ (markovCellCongr_image_mouth hsupp A)

@[simp] theorem morseTopologicalIndex_image_markovCellCongr [LinearOrder S] {P P' : Matrix S S ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j)) (M : Set (MarkovCell P)) :
    morseTopologicalIndex P' (markovCellCongr hsupp '' M) = morseTopologicalIndex P M := by
  change pairTopologicalIndex (closurePreComplex P' (markovCellCongr hsupp '' M))
    (mouthPreComplex P' (markovCellCongr hsupp '' M)) =
    pairTopologicalIndex (closurePreComplex P M) (mouthPreComplex P M)
  rw [closurePreComplex_image_markovCellCongr, mouthPreComplex_image_markovCellCongr]

@[simp] theorem isCriticalCellSet_image_markovCellCongr [LinearOrder S] {P P' : Matrix S S ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j)) (V : Set (MarkovCell P)) :
    isCriticalCellSet P' (markovCellCongr hsupp '' V) ↔ isCriticalCellSet P V := by
  change pairIsCritical (closurePreComplex P' (markovCellCongr hsupp '' V))
    (mouthPreComplex P' (markovCellCongr hsupp '' V)) ↔
    pairIsCritical (closurePreComplex P V) (mouthPreComplex P V)
  rw [closurePreComplex_image_markovCellCongr, mouthPreComplex_image_markovCellCongr]

/-- Number of 0-cells (vertices) belonging to a subset $M$ of `MarkovCell P`. -/
noncomputable def cellVertexCount (P : Matrix S S ℝ) (M : Set (MarkovCell P)) : ℕ :=
  Set.ncard {x ∈ M | (x : Finset S).card = 1}
theorem cellVertexCount_def (P : Matrix S S ℝ) (M : Set (MarkovCell P)) :
    cellVertexCount P M = Set.ncard {x ∈ M | (x : Finset S).card = 1} := by rfl

/-- Number of 1-cells (edges) belonging to a subset $M$ of `MarkovCell P`. -/
noncomputable def cellEdgeCount (P : Matrix S S ℝ) (M : Set (MarkovCell P)) : ℕ :=
  Set.ncard {x ∈ M | (x : Finset S).card = 2}
theorem cellEdgeCount_def (P : Matrix S S ℝ) (M : Set (MarkovCell P)) :
    cellEdgeCount P M = Set.ncard {x ∈ M | (x : Finset S).card = 2} := by rfl

private lemma edge_mem_closure_iff {P : Matrix S S ℝ} {M : Set (MarkovCell P)} {x : MarkovCell P}
    (hx : (x : Finset S).card = 2) : x ∈ closure M ↔ x ∈ M := by
  refine ⟨fun hcl ↦ ?_, fun h ↦ subset_closure h⟩
  rw [closure_upperSet] at hcl; obtain ⟨y, hyM, hxy⟩ := hcl
  have := card_le_two_of_mem_markovSimplicialComplex y.2; have := Finset.card_le_card hxy
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hxy (by omega)) ▸ hyM

theorem faceCount_zero_closureVertexComplex (P : Matrix S S ℝ) (M : Set (MarkovCell P)) :
    (closureVertexComplex P M).faceCount 0 = (closurePreComplex P M).faceCount 0 :=
  PreAbstractSimplicialComplex.faceCount_toVertexComplex (closurePreComplex P M) 0

theorem faceCount_zero_closurePreComplex_eq_cellVertexCount (P : Matrix S S ℝ)
    (M : Set (MarkovCell P)) :
    (closurePreComplex P M).faceCount 0 = cellVertexCount P (closure M) := by
  rw [PreAbstractSimplicialComplex.faceCount_def, cellVertexCount_def]
  refine Set.ncard_congr (fun σ hσ ↦ (⟨σ, by
      obtain ⟨h, _⟩ := mem_closurePreComplex_iff.mp hσ.1; exact h⟩ : MarkovCell P))
    (fun _ ⟨hσ, hc⟩ ↦ ⟨(mem_closurePreComplex_iff.mp hσ).2, hc⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun ⟨σ, h⟩ ⟨hc, hcard⟩ ↦ ⟨σ, ⟨⟨h, hc⟩, hcard⟩, rfl⟩

theorem faceCount_one_closureVertexComplex (P : Matrix S S ℝ) (M : Set (MarkovCell P)) :
    (closureVertexComplex P M).faceCount 1 = cellEdgeCount P M := by
  rw [closureVertexComplex_def, PreAbstractSimplicialComplex.faceCount_toVertexComplex,
    PreAbstractSimplicialComplex.faceCount_def, cellEdgeCount_def]
  refine Set.ncard_congr (fun σ hσ ↦ (⟨σ, by
      obtain ⟨h, _⟩ := mem_closurePreComplex_iff.mp hσ.1; exact h⟩ : MarkovCell P))
    (fun _ ⟨hσ, hc⟩ ↦ ⟨(edge_mem_closure_iff hc).mp (mem_closurePreComplex_iff.mp hσ).2, hc⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    fun ⟨σ, h⟩ ⟨hm, hcard⟩ ↦ ⟨σ, ⟨⟨h, subset_closure hm⟩, hcard⟩, rfl⟩

private lemma relativeFaceCount_closureVertexComplex_aux (P : Matrix S S ℝ)
    (M : Set (MarkovCell P)) (k : ℕ) :
    (closureVertexComplex P M).relativeFaceCount (mouthSubcomplex P M) k =
      Set.ncard {x ∈ M | (x : Finset S).card = k + 1} := by
  rw [AbstractSimplicialComplex.relativeFaceCount_def]
  refine Set.ncard_congr (fun σ hσ ↦ (⟨σ.map ⟨Subtype.val, Subtype.val_injective⟩, by
      obtain ⟨h, _⟩ := mem_closurePreComplex_iff.mp
        ((PreAbstractSimplicialComplex.mem_toVertexComplex_iff).mp hσ.1); exact h⟩ : MarkovCell P))
    ?_ (fun _ _ _ _ h ↦ Finset.map_injective _ (congrArg Subtype.val h)) ?_
  · rintro σ ⟨hK, hnotL, hcard⟩
    obtain ⟨hKm, hcl⟩ := mem_closurePreComplex_iff.mp
      ((PreAbstractSimplicialComplex.mem_toVertexComplex_iff).mp hK)
    refine ⟨by by_contra hn; exact hnotL ((PreAbstractSimplicialComplex.mem_restrictToSet_iff).mpr
      ⟨hKm, mem_mouth_iff.mpr ⟨hcl, hn⟩⟩), (Finset.card_map _).trans hcard⟩
  · rintro ⟨τ, hτ⟩ ⟨hM, hcard⟩; classical
    have hτC : τ ∈ closurePreComplex P M := ⟨hτ, subset_closure hM⟩
    let σ := τ.subtype (· ∈ (closurePreComplex P M).vertexSet)
    have hmap : σ.map ⟨Subtype.val, Subtype.val_injective⟩ = τ :=
      Finset.subtype_map_of_mem fun _ hv ↦ (closurePreComplex P M).vertex_mem_of_mem_face hτC hv
    refine ⟨σ, ⟨?_, fun hL ↦ ?_, by simpa [← hcard] using congrArg Finset.card hmap⟩,
      Subtype.ext hmap⟩
    · rw [closureVertexComplex_def, PreAbstractSimplicialComplex.mem_toVertexComplex_iff, hmap]
      exact hτC
    · rw [mouthSubcomplex_def, PreAbstractSimplicialComplex.mem_restrictToSet_iff, hmap,
        mem_mouthPreComplex_iff] at hL; exact (mem_mouth_iff.mp hL.2).2 hM

theorem relativeFaceCount_zero_closureVertexComplex (P : Matrix S S ℝ) (M : Set (MarkovCell P)) :
    (closureVertexComplex P M).relativeFaceCount (mouthSubcomplex P M) 0 = cellVertexCount P M :=
  relativeFaceCount_closureVertexComplex_aux P M 0
theorem relativeFaceCount_one_closureVertexComplex (P : Matrix S S ℝ) (M : Set (MarkovCell P)) :
    (closureVertexComplex P M).relativeFaceCount (mouthSubcomplex P M) 1 = cellEdgeCount P M :=
  relativeFaceCount_closureVertexComplex_aux P M 1

private theorem bettiNumber_zero_eq_one_of_connected {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (v₀ : ι)
    (hconn : ∀ w : ι, ReflTransGen (fun u u' ↦ ({u, u'} : Finset ι) ∈ K) w v₀) :
    K.bettiNumber ℚ 0 = 1 := by
  have hadj_lt : ∀ {u v : ι}, u < v → ({u, v} : Finset ι) ∈ K →
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v) (1 : ℚ) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K u) (1 : ℚ) ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0) := by
    intro u v huv hab
    have hmem : insert v (AbstractSimplicialComplex.RealizationCell.vertex K u).1.1 ∈ K := by
      rw [AbstractSimplicialComplex.RealizationCell.vertex_val, Finset.pair_comm]; exact hab
    have hlt' : ∀ z ∈ (AbstractSimplicialComplex.RealizationCell.vertex K u).1.1, z < v := by
      intro z hz; rw [AbstractSimplicialComplex.RealizationCell.vertex_val,
        Finset.mem_singleton] at hz; exact hz ▸ huv
    refine ⟨Finsupp.single ((AbstractSimplicialComplex.RealizationCell.vertex K u).cone v hlt'
      hmem) 1, ?_⟩
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
      AbstractSimplicialComplex.RealizationCell.face_cone_zero _ v hlt' hmem,
      show (1 : Fin 2) = Fin.last 1 from rfl,
      AbstractSimplicialComplex.RealizationCell.face_cone_last _ v hlt' hmem]
    simp [sub_eq_add_neg]
  have hpath : ∀ w : ι,
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K w) (1 : ℚ) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v₀) (1 : ℚ) ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0) := by
    intro w; induction (hconn w) using ReflTransGen.head_induction_on with
    | refl => simp
    | @head a b hab _ ih =>
      have hadj : Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K a) (1 : ℚ) -
          Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K b) (1 : ℚ) ∈
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0) := by
        rcases lt_trichotomy a b with h | rfl | h
        · simpa [neg_sub] using Submodule.neg_mem _ (hadj_lt h hab)
        · simp
        · exact hadj_lt h (Finset.pair_comm a b ▸ hab)
      simpa [sub_add_sub_cancel] using Submodule.add_mem _ hadj ih
  let ε : TauCeti.OrderedSimplicialChain K ℚ 0 →ₗ[ℚ] ℚ :=
    Finsupp.linearCombination ℚ (fun _ ↦ (1 : ℚ))
  have hker_out : LinearMap.ker (K.orderedOutBoundary ℚ 0) = ⊤ := by ext; simp
  have hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0) =
      LinearMap.ker ε := le_antisymm
    (LinearMap.range_le_ker_iff.mpr (TauCeti.OrderedSimplicialChain.augmentation_comp_boundary ℚ))
    fun z hz ↦ by
      rw [LinearMap.mem_ker] at hz
      have hdecomp : z = ε z • Finsupp.single
          (AbstractSimplicialComplex.RealizationCell.vertex K v₀) 1 + ∑ c ∈ z.support, z c •
            (Finsupp.single c 1 - Finsupp.single
              (AbstractSimplicialComplex.RealizationCell.vertex K v₀) 1) := by
        rw [show ε z = ∑ c ∈ z.support, z c by
            simp [ε, Finsupp.linearCombination_apply, Finsupp.sum], Finset.sum_smul]
        conv_lhs => rw [← z.sum_single]
        simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
          smul_eq_mul, mul_one]; abel
      rw [hz, zero_smul, zero_add] at hdecomp; rw [hdecomp]
      exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (c.eq_vertex ▸ hpath _)
  let eTop : (LinearMap.ker (K.orderedOutBoundary ℚ 0) : Type _) ≃ₗ[ℚ]
      TauCeti.OrderedSimplicialChain K ℚ 0 :=
    ⟨⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eHom : K.SimplicialHomology ℚ 0 ≃ₗ[ℚ] ℚ :=
    (Submodule.Quotient.equiv _ (LinearMap.ker ε) eTop (by
      ext x; rw [Submodule.mem_map, LinearMap.mem_ker]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by
          rwa [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy,
        fun hx ↦ ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, by
          rwa [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker], rfl⟩⟩)).trans
      (ε.quotKerEquivOfSurjective fun a ↦
        ⟨Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v₀) a, by simp [ε]⟩)
  rw [AbstractSimplicialComplex.bettiNumber_def, eHom.finrank_eq, Module.finrank_self]

private lemma vertexCell_mem_vertexSet_closure {P : Matrix S S ℝ} {M : Set (MarkovCell P)}
    {a : S} : a ∈ (closurePreComplex P M).vertexSet ↔ vertexCell P a ∈ closure M := by
  rw [PreAbstractSimplicialComplex.mem_vertexSet_iff, mem_closurePreComplex_iff]
  refine ⟨fun ⟨h, ha⟩ ↦ ?_, fun ha ↦ ?_⟩
  · exact (Subtype.ext (vertexCell_val P a).symm : (⟨{a}, h⟩ : MarkovCell P) = _) ▸ ha
  · let h := (markovSimplicialComplex P).singleton_mem a
    exact ⟨h, (Subtype.ext (vertexCell_val P a).symm : (⟨{a}, h⟩ : MarkovCell P) = _).symm ▸ ha⟩

private lemma pair_mem_closureVertexComplex {P : Matrix S S ℝ} {M : Set (MarkovCell P)}
    {inst : DecidableEq (closurePreComplex P M).vertexSet}
    {u v : (closurePreComplex P M).vertexSet} {hne : u.1 ≠ v.1}
    {hpos : 0 < P u.1 v.1 ∨ 0 < P v.1 u.1} (he : edgeCell P hne hpos ∈ M) :
    (@insert _ _ (@Finset.instInsert _ inst) u {v}) ∈ closureVertexComplex P M := by
  rw [closureVertexComplex_def, PreAbstractSimplicialComplex.mem_toVertexComplex_iff,
    show (@insert _ _ (@Finset.instInsert _ inst) u {v}).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (edgeCell P hne hpos : Finset S) by ext x; simp [Finset.mem_insert, eq_comm]]
  exact ⟨(edgeCell P hne hpos).2, subset_closure he⟩

private lemma edge_path_closureVertexComplex {P : Matrix S S ℝ} {M : Set (MarkovCell P)}
    {inst : DecidableEq (closurePreComplex P M).vertexSet} {a b : S}
    (hp : ReflTransGen (fun u v : S ↦ ∃ (hne : u ≠ v) (hpos : 0 < P u v ∨ 0 < P v u),
      edgeCell P hne hpos ∈ M) a b)
    (ha : vertexCell P a ∈ closure M) (hb : vertexCell P b ∈ closure M) :
    ReflTransGen (fun u u' : (closurePreComplex P M).vertexSet ↦
      (@insert _ _ (@Finset.instInsert _ inst) u {u'}) ∈ closureVertexComplex P M)
      ⟨a, vertexCell_mem_vertexSet_closure.mpr ha⟩
      ⟨b, vertexCell_mem_vertexSet_closure.mpr hb⟩ := by
  induction hp with
  | refl => exact .refl
  | @tail c _ _ hstep ih =>
    obtain ⟨hne, hpos, he⟩ := hstep
    exact (ih ((isLowerSet_closure_markovCell P M)
      ((vertexCell_le_edgeCell_iff hne hpos).mpr (Or.inl rfl)) (subset_closure he))).tail
      (pair_mem_closureVertexComplex he)

private lemma bettiOne_closure_of_connected_finite [LinearOrder S] {P : Matrix S S ℝ}
    {M : Set (MarkovCell P)} (hfin : (closure M).Finite) {i₀ : S}
    (hi₀ : vertexCell P i₀ ∈ closure M)
    (hconn : ∀ i : S, vertexCell P i ∈ closure M →
      ReflTransGen (fun u v : S ↦ ∃ (hne : u ≠ v) (hpos : 0 < P u v ∨ 0 < P v u),
        edgeCell P hne hpos ∈ M) i i₀) :
    (morseTopologicalIndex P M).1 + (closurePreComplex P M).faceCount 0 =
      cellEdgeCount P M + 1 := by
  let _ : Finite (TauCeti.SetLike.Face (closureVertexComplex P M)) :=
    finite_face_closureVertexComplex_of_finite hfin
  have hKfin : (closureVertexComplex P M).faces.Finite :=
    PreAbstractSimplicialComplex.finite_faces_toVertexComplex
      ((hfin.image Subtype.val).subset fun σ ⟨h, hc⟩ ↦ ⟨⟨σ, h⟩, hc, rfl⟩)
  have hb0 : (closureVertexComplex P M).bettiNumber ℚ 0 = 1 :=
    bettiNumber_zero_eq_one_of_connected ⟨i₀, vertexCell_mem_vertexSet_closure.mpr hi₀⟩
      fun ⟨w, hwv⟩ ↦ let hw := vertexCell_mem_vertexSet_closure.mp hwv
        edge_path_closureVertexComplex (hconn w hw) hw hi₀
  have hd : ∀ σ ∈ closureVertexComplex P M, σ.card ≤ 2 :=
    fun _ hσ ↦ card_le_two_of_mem_closureVertexComplex hσ
  have hep := ((closureVertexComplex P M).eulerChar_eq_sum_faceCount hKfin hd).symm.trans
    ((closureVertexComplex P M).eulerChar_eq_sum_bettiNumber ℚ hd)
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    hb0, faceCount_zero_closureVertexComplex, faceCount_one_closureVertexComplex] at hep
  rw [morseTopologicalIndex_fst]; norm_num at hep; omega

/-- First Betti number formula for $\mathrm{cl}(M)$ when all vertices of $\mathrm{cl}(M)$ connect
along edges in $M$ to a base vertex $i_0$. -/
theorem bettiOne_closure_of_connected [Finite S] [LinearOrder S] {P : Matrix S S ℝ}
    {M : Set (MarkovCell P)} {i₀ : S} (hi₀ : vertexCell P i₀ ∈ closure M)
    (hconn : ∀ i : S, vertexCell P i ∈ closure M →
      ReflTransGen (fun u v : S ↦ ∃ (hne : u ≠ v) (hpos : 0 < P u v ∨ 0 < P v u),
        edgeCell P hne hpos ∈ M) i i₀) :
    (morseTopologicalIndex P M).1 + (closurePreComplex P M).faceCount 0 =
      cellEdgeCount P M + 1 :=
  bettiOne_closure_of_connected_finite (Set.toFinite _) hi₀ hconn

private lemma relBettiOne_of_edge_anchored_finite [LinearOrder S] {P : Matrix S S ℝ}
    {M : Set (MarkovCell P)} (hfin : (closure M).Finite)
    (hconn : ∀ i : S, vertexCell P i ∈ M → ∃ j : S, vertexCell P j ∈ mouth M ∧
      ReflTransGen (fun u v : S ↦ ∃ (hne : u ≠ v) (hpos : 0 < P u v ∨ 0 < P v u),
        edgeCell P hne hpos ∈ M) i j) :
    (morseTopologicalIndex P M).2 + cellVertexCount P M = cellEdgeCount P M := by
  let _ : Finite (TauCeti.SetLike.Face (closureVertexComplex P M)) :=
    finite_face_closureVertexComplex_of_finite hfin
  have hmemL : ∀ {k : S} (hkv : k ∈ (closurePreComplex P M).vertexSet),
      ({(⟨k, hkv⟩ : (closurePreComplex P M).vertexSet)} : Finset _) ∈ mouthSubcomplex P M ↔
        vertexCell P k ∈ mouth M := fun {k} _ ↦ by
    rw [mouthSubcomplex_def, PreAbstractSimplicialComplex.mem_restrictToSet_iff,
      Finset.map_singleton, Function.Embedding.coeFn_mk, mem_mouthPreComplex_iff]
    refine ⟨fun ⟨h, hm⟩ ↦ ?_, fun hm ↦ ?_⟩
    · exact (Subtype.ext (vertexCell_val P k).symm : (⟨{k}, h⟩ : MarkovCell P) = _) ▸ hm
    · let h := (markovSimplicialComplex P).singleton_mem k
      exact ⟨h, (Subtype.ext (vertexCell_val P k).symm : (⟨{k}, h⟩ : MarkovCell P) = _).symm ▸ hm⟩
  have hrel := AbstractSimplicialComplex.relativeBettiNumber_one_add_of_oneDim_edge_anchored
    (K := closureVertexComplex P M) (L := mouthSubcomplex P M) ℚ
    (fun _ hσ ↦ card_le_two_of_mem_closureVertexComplex hσ) fun ⟨i, hiv⟩ hvnot ↦ by
      have hicl := vertexCell_mem_vertexSet_closure.mp hiv
      obtain ⟨j, hjmo, hij⟩ := hconn i (by
        by_contra hn; exact hvnot ((hmemL hiv).mpr (mem_mouth_iff.mpr ⟨hicl, hn⟩)))
      have hjcl := mouth_subset_closure M hjmo
      exact ⟨⟨j, vertexCell_mem_vertexSet_closure.mpr hjcl⟩, (hmemL _).mpr hjmo,
        edge_path_closureVertexComplex hij hicl hjcl⟩
  rwa [relativeFaceCount_zero_closureVertexComplex, relativeFaceCount_one_closureVertexComplex,
    ← morseTopologicalIndex_snd] at hrel

/-- Relative first Betti number formula when every vertex in $M$ is edge-connected in $M$ to
$\mathrm{mo}(M)$. -/
theorem relBettiOne_of_edge_anchored [Finite S] [LinearOrder S] {P : Matrix S S ℝ}
    {M : Set (MarkovCell P)}
    (hconn : ∀ i : S, vertexCell P i ∈ M → ∃ j : S, vertexCell P j ∈ mouth M ∧
      ReflTransGen (fun u v : S ↦ ∃ (hne : u ≠ v) (hpos : 0 < P u v ∨ 0 < P v u),
        edgeCell P hne hpos ∈ M) i j) :
    (morseTopologicalIndex P M).2 + cellVertexCount P M = cellEdgeCount P M :=
  relBettiOne_of_edge_anchored_finite (Set.toFinite _) hconn

private lemma nontrivial_of_finrank_rat_pos {E : Type*} [AddCommGroup E] [Module ℚ E]
    (h : 0 < Module.finrank ℚ E) : Nontrivial E := by
  by_contra hsub; let _ : Subsingleton E := not_nontrivial_iff_subsingleton.mp hsub
  rw [Module.finrank_zero_of_subsingleton] at h; exact lt_irrefl 0 h

@[simp] theorem morseTopologicalIndex_singleton_vertex [LinearOrder S] (P : Matrix S S ℝ) (i : S) :
    morseTopologicalIndex P {vertexCell P i} = (0, 0) := by
  have hcl := closure_singleton_vertexCell P i
  have hfin : (closure ({vertexCell P i} : Set (MarkovCell P))).Finite := by
    rw [hcl]; exact finite_singleton _
  have hb1 := bettiOne_closure_of_connected_finite hfin (subset_closure (mem_singleton _))
    fun j hj ↦ by rw [hcl, mem_singleton_iff, vertexCell_inj] at hj; subst hj; exact .refl
  rw [faceCount_zero_closurePreComplex_eq_cellVertexCount, hcl, cellVertexCount_def,
    cellEdgeCount_def,
    show {x ∈ ({vertexCell P i} : Set _) | (x : Finset S).card = 1} = {vertexCell P i} by
      ext x; simp +contextual,
    show {x ∈ ({vertexCell P i} : Set _) | (x : Finset S).card = 2} = ∅ by
      ext x; simp +contextual, ncard_singleton, ncard_empty] at hb1
  have h1 : (morseTopologicalIndex P {vertexCell P i}).1 = 0 := by omega
  exact Prod.ext h1 ((morseTopologicalIndex_of_isClosed
    (closure_subset_iff_isClosed.mp hcl.le)).trans h1)

theorem isCriticalCellSet_singleton_vertex [LinearOrder S] (P : Matrix S S ℝ) (i : S) :
    isCriticalCellSet P {vertexCell P i} := by
  refine ⟨0, nontrivial_of_finrank_rat_pos ?_⟩
  rw [← AbstractSimplicialComplex.relativeBettiNumber_def, mouthSubcomplex_eq_bot_iff_isClosed.mpr
    (closure_subset_iff_isClosed.mp (closure_singleton_vertexCell P i).le),
    AbstractSimplicialComplex.relativeBettiNumber_bot]
  let v₀ : (closurePreComplex P {vertexCell P i}).vertexSet :=
    ⟨i, vertexCell_mem_vertexSet_closure.mpr (subset_closure (mem_singleton _))⟩
  have hb0 : (closureVertexComplex P {vertexCell P i}).bettiNumber ℚ 0 = 1 :=
    bettiNumber_zero_eq_one_of_connected v₀ fun ⟨j, hjv⟩ ↦ by
      have hj := vertexCell_mem_vertexSet_closure.mp hjv
      rw [closure_singleton_vertexCell, mem_singleton_iff, vertexCell_inj] at hj
      exact (Subtype.ext hj : (⟨j, hjv⟩ : (closurePreComplex P _).vertexSet) = v₀) ▸ .refl
  omega

@[simp] theorem morseTopologicalIndex_singleton_edge [LinearOrder S] (P : Matrix S S ℝ) {i j : S}
    (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i) :
    morseTopologicalIndex P {edgeCell P hne hpos} = (0, 1) := by
  let e := edgeCell P hne hpos
  have hcl := closure_singleton_edgeCell P hne hpos
  have hfin : (closure ({e} : Set (MarkovCell P))).Finite := by
    rw [hcl]; exact ((finite_singleton _).insert _).insert _
  have hf0 : (closurePreComplex P {e}).faceCount 0 = 2 := by
    rw [faceCount_zero_closurePreComplex_eq_cellVertexCount, hcl, cellVertexCount_def,
      show {x ∈ ({e, vertexCell P i, vertexCell P j} : Set _) | (x : Finset S).card = 1} =
        {vertexCell P i, vertexCell P j} by
        ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
        refine ⟨?_, by rintro (rfl | rfl) <;> simp⟩
        rintro ⟨rfl | rfl | rfl, hc⟩; exacts [(by rw [card_edgeCell] at hc; omega),
          Or.inl rfl, Or.inr rfl],
      ncard_pair (vertexCell_inj.not.mpr hne)]
  have he1 : cellEdgeCount P {e} = 1 := by
    rw [cellEdgeCount_def, show {x ∈ ({e} : Set _) | (x : Finset S).card = 2} = {e} by
      ext x; simp +contextual [e, hne], ncard_singleton]
  have hv0 : cellVertexCount P {e} = 0 := by
    rw [cellVertexCount_def, show {x ∈ ({e} : Set _) | (x : Finset S).card = 1} = ∅ by
      ext x; simp +contextual [e, hne], ncard_empty]
  have hb1 := bettiOne_closure_of_connected_finite hfin
    (hcl ▸ mem_insert_of_mem _ (mem_insert _ _)) fun k hk ↦ by
      rw [hcl] at hk; simp only [mem_insert_iff, mem_singleton_iff, vertexCell_inj] at hk
      rcases hk with hk | rfl | rfl
      · exact (vertexCell_ne_edgeCell P k hne hpos hk).elim
      · exact .refl
      · exact .single ⟨hne.symm, hpos.symm, mem_singleton_iff.mpr (edgeCell_symm P hne hpos)⟩
  have hrel := relBettiOne_of_edge_anchored_finite (M := {e}) hfin fun k hk ↦
    (vertexCell_ne_edgeCell P k hne hpos hk).elim
  rw [hf0, he1] at hb1; rw [hv0, he1] at hrel; dsimp only [e] at hb1 hrel
  exact Prod.ext (by omega) (by omega)

theorem isCriticalCellSet_singleton_edge [LinearOrder S] (P : Matrix S S ℝ) {i j : S}
    (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i) :
    isCriticalCellSet P {edgeCell P hne hpos} := by
  refine ⟨1, nontrivial_of_finrank_rat_pos ?_⟩
  rw [← AbstractSimplicialComplex.relativeBettiNumber_def, ← morseTopologicalIndex_snd,
    morseTopologicalIndex_singleton_edge]; exact Nat.zero_lt_one

end ConleyAndTopologicalIndex

/-! ### M-graph Morse sets, coarsening nesting, and interleaving -/

section MorseDecompositionAndNesting
variable {S : Type*}

/-- Family of Morse sets of `markovMultivectorField P γ`, defined as the spatial unions of strongly
connected components of the M-graph quiver. -/
def morseSets (P : Matrix S S ℝ) (γ : ℝ) : Set (Set (MarkovCell P)) :=
  range (markovMultivectorField P γ).sccUnion
theorem morseSets_def (P : Matrix S S ℝ) (γ : ℝ) :
    morseSets P γ = range (markovMultivectorField P γ).sccUnion := by rfl
@[simp] theorem mem_morseSets_iff {P : Matrix S S ℝ} {γ : ℝ} {M : Set (MarkovCell P)} :
    M ∈ morseSets P γ ↔ ∃ C, (markovMultivectorField P γ).sccUnion C = M := Iff.rfl

theorem nonempty_of_mem_morseSets {P : Matrix S S ℝ} {γ : ℝ} {M : Set (MarkovCell P)}
    (hM : M ∈ morseSets P γ) : M.Nonempty := by
  obtain ⟨C, rfl⟩ := hM; exact (markovMultivectorField P γ).sccUnion_nonempty C
theorem isLocallyClosed_of_mem_morseSets {P : Matrix S S ℝ} {γ : ℝ} {M : Set (MarkovCell P)}
    (hM : M ∈ morseSets P γ) : IsLocallyClosed M := by
  obtain ⟨C, rfl⟩ := hM; exact (markovMultivectorField P γ).isLocallyClosed_sccUnion C
theorem isCompatible_of_mem_morseSets {P : Matrix S S ℝ} {γ : ℝ} {M : Set (MarkovCell P)}
    (hM : M ∈ morseSets P γ) : (markovMultivectorField P γ).IsCompatible M := by
  obtain ⟨C, rfl⟩ := hM; exact (markovMultivectorField P γ).isCompatible_sccUnion C
theorem pairwiseDisjoint_morseSets (P : Matrix S S ℝ) (γ : ℝ) :
    (morseSets P γ).PairwiseDisjoint id := by
  rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne
  exact (markovMultivectorField P γ).sccUnion_disjoint fun hC ↦ hne (congrArg _ hC)
theorem sUnion_morseSets_eq_univ (P : Matrix S S ℝ) (γ : ℝ) : ⋃₀ morseSets P γ = univ := by
  rw [morseSets_def, sUnion_range, (markovMultivectorField P γ).iUnion_sccUnion_eq_univ]
theorem finite_morseSets [Finite S] (P : Matrix S S ℝ) (γ : ℝ) : (morseSets P γ).Finite :=
  Set.toFinite _

/-- Below every positive off-diagonal entry of $P$, `morseSets P γ` consists of all singletons. -/
theorem morseSets_of_lt_pos {P : Matrix S S ℝ} {γ : ℝ}
    (hγ : ∀ i j : S, i ≠ j → 0 < P i j → γ < P i j) :
    morseSets P γ = range fun x : MarkovCell P ↦ ({x} : Set (MarkovCell P)) := by
  let V := markovMultivectorField P γ
  have hblk : ∀ x : MarkovCell P, V.block x = {x} := markovMultivectorField_block_of_lt_pos hγ
  let rk : V.Multivector → ℕ := fun W ↦ ((V.nonempty_of_mem W.1 W.2).some : Finset S).card
  have hW_eq : ∀ (W : V.Multivector) {x : MarkovCell P}, x ∈ W.1 →
      W.1 = {x} ∧ rk W = (x : Finset S).card := fun W {x} hx ↦ by
    have hWx : W.1 = {x} := (V.eq_block_of_mem W.2 hx).trans (hblk x)
    exact ⟨hWx, congrArg (fun c : MarkovCell P ↦ (c : Finset S).card)
      (mem_singleton_iff.mp (hWx ▸ (V.nonempty_of_mem W.1 W.2).some_mem))⟩
  have hstep : ∀ {W₁ W₂ : V.Multivector},
      Nonempty (@Quiver.Hom V.Multivector V.mGraphQuiver W₁ W₂) →
        rk W₂ ≤ rk W₁ ∧ (rk W₂ = rk W₁ → W₁ = W₂) := by
    intro W₁ W₂ he; rcases V.nonempty_mGraphQuiver_hom_iff.mp he with rfl | ⟨z, hz₂, hzmo⟩
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    · obtain ⟨x₁, hx₁⟩ := V.nonempty_of_mem W₁.1 W₁.2
      obtain ⟨hW₁, hrk₁⟩ := hW_eq W₁ hx₁; obtain ⟨_, hrk₂⟩ := hW_eq W₂ hz₂; rw [hW₁] at hzmo
      rcases markovCell_eq_vertex_or_edge x₁ with ⟨i, rfl⟩ | ⟨i, j, hne, hpos, rfl⟩
      · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim
      · rw [mouth_singleton_edgeCell] at hzmo
        have hzc : (z : Finset S).card = 1 := by rcases hzmo with rfl | rfl <;> simp
        rw [hrk₁, card_edgeCell, hrk₂, hzc]; omega
  have hpath : ∀ {W₁ W₂ : V.Multivector}, @Quiver.Path V.Multivector V.mGraphQuiver W₁ W₂ →
      rk W₂ ≤ rk W₁ ∧ (rk W₂ = rk W₁ → W₁ = W₂) := fun p ↦ by
    induction p with
    | nil => exact ⟨le_rfl, fun _ ↦ rfl⟩
    | cons _ e ih => obtain ⟨hle, heq⟩ := hstep ⟨e⟩
                     exact ⟨hle.trans ih.1, fun h ↦ (ih.2 (by omega)).trans (heq (by omega))⟩
  have hscc_val : ∀ W₀ : V.Multivector,
      V.sccUnion (@Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver W₀) = W₀.1 :=
    fun W₀ ↦ Set.ext fun y ↦ V.mem_sccUnion_iff.trans ⟨fun ⟨W, hW, hy⟩ ↦ by
      obtain ⟨⟨p₁⟩, ⟨p₂⟩⟩ :=
        (@Quiver.StronglyConnectedComponent.mk_eq_mk V.Multivector V.mGraphQuiver W W₀).mp hW
      exact (hpath p₁).2 (le_antisymm (hpath p₁).1 (hpath p₂).1) ▸ hy, fun hy ↦ ⟨W₀, rfl, hy⟩⟩
  ext M; simp only [mem_morseSets_iff, mem_range]
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · subst hC; induction C using Quotient.inductionOn with
    | h W₀ => obtain ⟨x₀, hx₀⟩ := V.nonempty_of_mem W₀.1 W₀.2
              exact ⟨x₀, ((hW_eq W₀ hx₀).1).symm.trans (hscc_val W₀).symm⟩
  · subst hx; let Wx : V.Multivector := ⟨{x}, hblk x ▸ V.block_mem_strata x⟩
    exact ⟨@Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver Wx, hscc_val Wx⟩

theorem morseSets_of_nonpos (P : Matrix S S ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    morseSets P γ = range fun x : MarkovCell P ↦ ({x} : Set (MarkovCell P)) :=
  morseSets_of_lt_pos fun _ _ _ hpos ↦ lt_of_le_of_lt hγ hpos
@[simp] theorem morseSets_zero (P : Matrix S S ℝ) :
    morseSets P 0 = range fun x : MarkovCell P ↦ ({x} : Set (MarkovCell P)) :=
  morseSets_of_nonpos P le_rfl

/-- Weak monotonicity of M-graph Morse sets under threshold coarsening $\gamma_1 \le \gamma_2$. -/
theorem exists_morseSet_subset_of_le {P : Matrix S S ℝ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    {M₁ : Set (MarkovCell P)} (hM₁ : M₁ ∈ morseSets P γ₁) : ∃ M₂ ∈ morseSets P γ₂, M₁ ⊆ M₂ := by
  obtain ⟨C₁, rfl⟩ := hM₁
  obtain ⟨C₂, hsub⟩ := (markovMultivectorField P γ₁).exists_sccUnion_subset_of_coarsens
    (markovMultivectorField_coarsens_of_le P hγ) C₁
  exact ⟨_, ⟨C₂, rfl⟩, hsub⟩

/-- Strict-threshold nesting theorem: for $\gamma_1 < \gamma_2$, every Morse set at $\gamma_1$ is
contained in a Morse set at $\gamma_2$. -/
theorem exists_morseSet_subset_of_lt {P : Matrix S S ℝ} {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂)
    {M₁ : Set (MarkovCell P)} (hM₁ : M₁ ∈ morseSets P γ₁) : ∃ M₂ ∈ morseSets P γ₂, M₁ ⊆ M₂ :=
  exists_morseSet_subset_of_le hγ.le hM₁

/-- Every Morse set at $\gamma_1 \le \gamma_2$ is contained in a unique Morse set at $\gamma_2$. -/
theorem existsUnique_morseSet_superset_of_le {P : Matrix S S ℝ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    {M₁ : Set (MarkovCell P)} (hM₁ : M₁ ∈ morseSets P γ₁) :
    ∃! M₂, M₂ ∈ morseSets P γ₂ ∧ M₁ ⊆ M₂ := by
  obtain ⟨M₂, hM₂, hsub⟩ := exists_morseSet_subset_of_le hγ hM₁
  refine ⟨M₂, ⟨hM₂, hsub⟩, fun M₂' ⟨hM₂', hsub'⟩ ↦ ?_⟩
  by_contra hne; obtain ⟨x, hx⟩ := nonempty_of_mem_morseSets hM₁
  exact (pairwiseDisjoint_morseSets P γ₂ hM₂' hM₂ hne).le_bot ⟨hsub' hx, hsub hx⟩

/-- No-splitting decomposition: for $\gamma_1 \le \gamma_2$, each Morse set at $\gamma_2$ is the
union of the Morse sets at $\gamma_1$ contained in it. -/
theorem morseSet_eq_sUnion_of_le {P : Matrix S S ℝ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    {M₂ : Set (MarkovCell P)} (hM₂ : M₂ ∈ morseSets P γ₂) :
    M₂ = ⋃₀ {M₁ ∈ morseSets P γ₁ | M₁ ⊆ M₂} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ h ↦ h.2)
  obtain ⟨M₁, hM₁, hx₁⟩ := mem_sUnion.mp ((sUnion_morseSets_eq_univ P γ₁).symm ▸ mem_univ x)
  obtain ⟨M₂', hM₂', hsub⟩ := exists_morseSet_subset_of_le hγ hM₁
  have heq : M₂' = M₂ := by
    by_contra hne; exact (pairwiseDisjoint_morseSets P γ₂ hM₂' hM₂ hne).le_bot ⟨hsub hx₁, hx⟩
  exact mem_sUnion.mpr ⟨M₁, ⟨hM₁, heq ▸ hsub⟩, hx₁⟩

private lemma exists_morseSet_image_subset_of_active_imp {P P' : Matrix S S ℝ} {γ γ' : ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    (himp : ∀ i j : S, i ≠ j → 0 < P i j → P i j ≤ γ → P' i j ≤ γ')
    {M : Set (MarkovCell P)} (hM : M ∈ morseSets P γ) :
    ∃ M' ∈ morseSets P' γ', markovCellCongr hsupp '' M ⊆ M' := by
  let f := markovCellCongr hsupp
  let V := markovMultivectorField P γ; let V' := markovMultivectorField P' γ'
  have hdm : ∀ {a b : MarkovCell P}, DirectMerge P γ a b → DirectMerge P' γ' (f a) (f b) := by
    intro a b hd
    rcases directMerge_iff.mp hd with ⟨i, j, hne, hpos, hij₀, hijγ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    · exact directMerge_iff.mpr ⟨i, j, hne, (or_congr (hsupp i j hne) (hsupp j i hne.symm)).mp hpos,
        (hsupp i j hne).mp hij₀, himp i j hne hij₀ hijγ, by simp [f]⟩
  have hblk_sub : ∀ x : MarkovCell P, f '' V.block x ⊆ V'.block (f x) := by
    rintro x _ ⟨y, hy, rfl⟩
    rw [markovMultivectorField_block, mem_ofPred_eq, mergeEquiv_iff] at hy ⊢
    exact @Setoid.eqvGen_le _ _ ((EqvGen.setoid (DirectMerge P' γ')).comap f)
      (fun _ _ hd ↦ EqvGen.rel _ _ (hdm hd)) _ _ hy
  let g : V.Multivector → V'.Multivector := fun W ↦
    ⟨V'.block (f (V.nonempty_of_mem W.1 W.2).some), V'.block_mem_strata _⟩
  have hg_sub : ∀ W : V.Multivector, f '' W.1 ⊆ (g W).1 := fun W ↦ by
    have hW := V.eq_block_of_mem W.2 (V.nonempty_of_mem W.1 W.2).some_mem
    simpa [g, ← hW] using hblk_sub (V.nonempty_of_mem W.1 W.2).some
  have hg_hom : ∀ {W₁ W₂ : V.Multivector},
      Nonempty (@Quiver.Hom V.Multivector V.mGraphQuiver W₁ W₂) →
        Nonempty (@Quiver.Hom V'.Multivector V'.mGraphQuiver (g W₁) (g W₂)) := by
    intro W₁ W₂ he; rcases V.nonempty_mGraphQuiver_hom_iff.mp he with rfl | ⟨z, hz₂, hzmo⟩
    · exact V'.nonempty_mGraphQuiver_hom_iff.mpr (Or.inl rfl)
    · have hfz₂ : f z ∈ (g W₂).1 := hg_sub W₂ ⟨z, hz₂, rfl⟩
      have hfzmo : f z ∈ mouth (f '' W₁.1) :=
        markovCellCongr_image_mouth hsupp W₁.1 ▸ ⟨z, hzmo, rfl⟩
      by_cases hfz₁ : f z ∈ (g W₁).1
      · exact V'.nonempty_mGraphQuiver_hom_iff.mpr (Or.inl (Subtype.ext <|
          (V'.eq_block_of_mem (g W₁).2 hfz₁).trans (V'.eq_block_of_mem (g W₂).2 hfz₂).symm))
      · exact V'.nonempty_mGraphQuiver_hom_iff.mpr (Or.inr ⟨f z, hfz₂,
          mem_mouth_iff.mpr ⟨closure_mono (hg_sub W₁) (mem_mouth_iff.mp hfzmo).1, hfz₁⟩⟩)
  have hg_path : ∀ {W₁ W₂ : V.Multivector},
      Nonempty (@Quiver.Path V.Multivector V.mGraphQuiver W₁ W₂) →
        Nonempty (@Quiver.Path V'.Multivector V'.mGraphQuiver (g W₁) (g W₂)) := by
    intro W₁ W₂ ⟨p⟩; induction p with
    | nil => exact ⟨@Quiver.Path.nil V'.Multivector V'.mGraphQuiver _⟩
    | cons _ e ih =>
      exact ⟨@Quiver.Path.cons V'.Multivector V'.mGraphQuiver _ _ _ ih.some (hg_hom ⟨e⟩).some⟩
  obtain ⟨C, rfl⟩ := hM; induction C using Quotient.inductionOn with
  | h W₀ =>
    refine ⟨V'.sccUnion (@Quiver.StronglyConnectedComponent.mk V'.Multivector V'.mGraphQuiver
      (g W₀)), ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨W, hW, hxW⟩ := V.mem_sccUnion_iff.mp hx
    obtain ⟨p₁, p₂⟩ :=
      (@Quiver.StronglyConnectedComponent.mk_eq_mk V.Multivector V.mGraphQuiver W W₀).mp hW
    exact V'.mem_sccUnion_iff.mpr ⟨g W, (@Quiver.StronglyConnectedComponent.mk_eq_mk
      V'.Multivector V'.mGraphQuiver _ _).mpr ⟨hg_path p₁, hg_path p₂⟩, hg_sub W ⟨x, hxW, rfl⟩⟩

/-- Support congruence with matching active off-diagonal entries transports `morseSets`
bijectively. -/
theorem markovCellCongr_image_morseSets {P P' : Matrix S S ℝ} {γ γ' : ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    (hthr : ∀ i j : S, i ≠ j → (0 < P i j ∧ P i j ≤ γ ↔ 0 < P' i j ∧ P' i j ≤ γ')) :
    (fun M ↦ markovCellCongr hsupp '' M) '' morseSets P γ = morseSets P' γ' := by
  have himp₁ := fun i j hne hp hle ↦ ((hthr i j hne).mp ⟨hp, hle⟩).2
  have himp₂ := fun i j hne hp hle ↦ ((hthr i j hne).mpr ⟨hp, hle⟩).2
  have hmem_fwd : ∀ {P₁ P₂ : Matrix S S ℝ} {γ₁ γ₂ : ℝ}
      (hs : ∀ i j : S, i ≠ j → (0 < P₁ i j ↔ 0 < P₂ i j))
      (_ : ∀ i j : S, i ≠ j → 0 < P₁ i j → P₁ i j ≤ γ₁ → P₂ i j ≤ γ₂)
      (_ : ∀ i j : S, i ≠ j → 0 < P₂ i j → P₂ i j ≤ γ₂ → P₁ i j ≤ γ₁)
      {M : Set (MarkovCell P₁)}, M ∈ morseSets P₁ γ₁ →
      markovCellCongr hs '' M ∈ morseSets P₂ γ₂ := by
    intro P₁ P₂ γ₁ γ₂ hs hi₁ hi₂ M hM
    obtain ⟨M', hM', hsub⟩ := exists_morseSet_image_subset_of_active_imp hs hi₁ hM
    obtain ⟨M₁, hM₁, hsub'⟩ := exists_morseSet_image_subset_of_active_imp
      (fun i j hne ↦ (hs i j hne).symm) hi₂ hM'
    have hMM₁ : M ⊆ M₁ := fun x hx ↦ hsub' (by
      rw [← markovCellCongr_symm hs]; exact ⟨_, hsub ⟨x, hx, rfl⟩, OrderIso.symm_apply_apply _ _⟩)
    have heq : M₁ = M := by
      by_contra hne; obtain ⟨x, hx⟩ := nonempty_of_mem_morseSets hM
      exact (pairwiseDisjoint_morseSets P₁ γ₁ hM₁ hM hne).le_bot ⟨hMM₁ hx, hx⟩
    rw [heq] at hsub'
    have hM'sub : M' ⊆ markovCellCongr hs '' M := fun y hy ↦ by
      obtain ⟨x, rfl⟩ := (markovCellCongr hs).surjective y
      exact ⟨x, hsub' (by rw [← markovCellCongr_symm hs]; exact ⟨_, hy,
        OrderIso.symm_apply_apply _ _⟩), rfl⟩
    exact Subset.antisymm hsub hM'sub ▸ hM'
  ext M'; refine ⟨by rintro ⟨M, hM, rfl⟩; exact hmem_fwd hsupp himp₁ himp₂ hM, fun hM' ↦ ?_⟩
  refine ⟨(markovCellCongr hsupp).symm '' M', ?_, by
    dsimp only; rw [image_image]; simp only [OrderIso.apply_symm_apply, image_id']⟩
  rw [markovCellCongr_symm]
  exact hmem_fwd (fun i j hne ↦ (hsupp i j hne).symm) himp₂ himp₁ hM'

/-- `morseSets P γ` is constant across intervals $(\gamma_1, \gamma_2]$ containing no positive
off-diagonal entry of $P$. -/
theorem morseSets_eq_of_no_offDiag_in_Ioc {P : Matrix S S ℝ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (hno : ∀ i j : S, i ≠ j → 0 < P i j → ¬ (γ₁ < P i j ∧ P i j ≤ γ₂)) :
    morseSets P γ₁ = morseSets P γ₂ := by
  have hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P i j) := fun _ _ _ ↦ Iff.rfl
  have hthr : ∀ i j : S, i ≠ j → (0 < P i j ∧ P i j ≤ γ₁ ↔ 0 < P i j ∧ P i j ≤ γ₂) :=
    fun i j hne ↦ ⟨fun ⟨hp, hle⟩ ↦ ⟨hp, hle.trans hγ⟩,
      fun ⟨hp, hle⟩ ↦ ⟨hp, le_of_not_gt fun hgt ↦ hno i j hne hp ⟨hgt, hle⟩⟩⟩
  have hid : (markovCellCongr hsupp : MarkovCell P → MarkovCell P) = id :=
    funext fun c ↦ Subtype.ext (markovCellCongr_val hsupp c)
  simpa [hid] using markovCellCongr_image_morseSets hsupp hthr

/-- $\delta$-interleaving of Morse decompositions under off-diagonal $\ell_\infty$ perturbation
$|P_{i,j} - P'_{i,j}| \le \delta$. -/
theorem morseSets_interleaving {P P' : Matrix S S ℝ} {δ : ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    (hδ : ∀ i j : S, i ≠ j → |P i j - P' i j| ≤ δ) (γ : ℝ) :
    (∀ M ∈ morseSets P γ, ∃ M' ∈ morseSets P' (γ + δ), markovCellCongr hsupp '' M ⊆ M') ∧
      (∀ M' ∈ morseSets P' γ, ∃ M ∈ morseSets P (γ + δ),
        (markovCellCongr hsupp).symm '' M' ⊆ M) :=
  ⟨fun _ hM ↦ exists_morseSet_image_subset_of_active_imp hsupp
      (fun i j hne _ hle ↦ by linarith [(abs_sub_le_iff.mp (hδ i j hne)).2]) hM,
   fun _ hM' ↦ markovCellCongr_symm hsupp ▸ exists_morseSet_image_subset_of_active_imp
      (fun i j hne ↦ (hsupp i j hne).symm)
      (fun i j hne _ hle ↦ by linarith [(abs_sub_le_iff.mp (hδ i j hne)).1]) hM'⟩

/-- Disproof of `main.tex:644` ($G_{\gamma_1}$ is a subgraph of $G_{\gamma_2}$ for
$\gamma_1 < \gamma_2$): on `alg1UnguardedZeroMergeCounterexample`, increasing $\gamma$ from $0$ to
$1/2$ merges $\{N_0\}$ with $e_{0,1}$, removing $\{N_0\}$ from `strata` and shrinking the vertex
count from $3$ to $2$. -/
theorem mGraph_not_subgraph_of_lt :
    let P := alg1UnguardedZeroMergeCounterexample
    {vertexCell P 0} ∈ (markovMultivectorField P 0).strata ∧
      {vertexCell P 0} ∉ (markovMultivectorField P (1 / 2)).strata ∧
      Nat.card (markovMultivectorField P (1 / 2)).Multivector <
        Nat.card (markovMultivectorField P 0).Multivector := by
  intro P
  classical
  let V0 := markovMultivectorField P 0; let V1 := markovMultivectorField P (1 / 2)
  have halg := alg1Literal_unguarded_zero_reverse_merge
  have h01_pos : 0 < P 0 1 := alg1LiteralEdge_iff.mp halg.1.2.1
  have h01_le : P 0 1 ≤ 1 / 2 :=
    (by simp [P, alg1UnguardedZeroMergeCounterexample_def] : P 0 1 = 1 / 2).le
  have hpos : 0 < P 0 1 ∨ 0 < P 1 0 := Or.inl h01_pos
  let v0 := vertexCell P 0; let v1 := vertexCell P 1
  let e01 := edgeCell P (by decide : (0 : Fin 2) ≠ 1) hpos
  have hv01 : v0 ≠ v1 := by simp [v0, v1]
  have hv0e : v0 ≠ e01 := vertexCell_ne_edgeCell P 0 _ hpos
  have hv1e : v1 ≠ e01 := vertexCell_ne_edgeCell P 1 _ hpos
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨k, hk⟩ ↦
    match k, hk with | 0, _ => Or.inl rfl | 1, _ => Or.inr rfl | _ + 2, hk => by omega
  have hcell : ∀ c : MarkovCell P, c = v0 ∨ c = v1 ∨ c = e01 := fun c ↦ by
    rcases markovCell_eq_vertex_or_edge c with ⟨i, rfl⟩ | ⟨i, j, hne, _, rfl⟩
    · rcases hfin2 i with rfl | rfl <;> simp [v0, v1]
    · rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;> first
        | exact (hne rfl).elim
        | exact Or.inr (Or.inr (Subtype.ext (by ext x; simp [e01, or_comm])))
  have hker : MergeEquiv P (1 / 2) ≤ Setoid.ker (fun x : MarkovCell P ↦ x = v1) := by
    rw [mergeEquiv_def]; refine Setoid.eqvGen_le fun x y h ↦ ?_
    obtain ⟨i, j, hne, _, hij₀, _, hend⟩ := directMerge_iff.mp h
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact (hne rfl).elim
    · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [v1, (vertexCell_ne_edgeCell P 1 hne _).symm]
    · exact (not_lt_of_ge halg.1.2.2 hij₀).elim
    · exact (hne rfl).elim
  have hV1_v0 : V1.block v0 = {v0, e01} := Subset.antisymm (fun y hy ↦ by
      have hne : y ≠ v1 := fun h ↦
        hv01 ((hker (mergeEquiv_iff.mpr (mem_markovMultivectorField_block_iff.mp hy))).mpr h)
      rcases hcell y with rfl | rfl | rfl <;> simp_all)
    (fun y hy ↦ hy.elim (fun h ↦ h ▸ V1.mem_block v0) fun h ↦ h ▸
      mem_markovMultivectorField_block_iff.mpr
        (EqvGen.rel _ _ (directMerge_vertexCell_edgeCell _ hpos h01_pos h01_le)))
  have hV1_v1 : V1.block v1 = {v1} := Subset.antisymm
    (fun y hy ↦ mem_singleton_iff.mpr
      ((hker (mergeEquiv_iff.mpr (mem_markovMultivectorField_block_iff.mp hy))).mp rfl))
    (singleton_subset_iff.mpr (V1.mem_block v1))
  have hV1_e01 : V1.block e01 = {v0, e01} :=
    hV1_v0 ▸ (V1.eq_block_of_mem (V1.block_mem_strata v0) (by rw [hV1_v0]; simp)).symm
  have hV0_in : {v0} ∈ V0.strata :=
    markovMultivectorField_block_of_nonpos P le_rfl v0 ▸ V0.block_mem_strata v0
  have hV1_not : {v0} ∉ V1.strata := fun h ↦ by
    have heq : {v0} = {v0, e01} := (V1.eq_block_of_mem h (mem_singleton v0)).trans hV1_v0
    exact hv0e.symm (mem_singleton_iff.mp (heq ▸ (by simp : e01 ∈ ({v0, e01} : Set _))))
  let e1 : V1.Multivector ≃ Fin 2 :=
    { toFun := fun W ↦ if v1 ∈ W.1 then 1 else 0
      invFun := ![⟨{v0, e01}, hV1_v0 ▸ V1.block_mem_strata v0⟩,
        ⟨{v1}, hV1_v1 ▸ V1.block_mem_strata v1⟩]
      left_inv := fun W ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ : W.1 ∈ range V1.block := by rw [V1.range_block_eq_strata]; exact W.2
        rcases hcell x with rfl | rfl | rfl <;>
          simp [← hx, hV1_v0, hV1_v1, hV1_e01, hv01.symm, hv1e]
      right_inv := fun i ↦ by rcases hfin2 i with rfl | rfl <;> simp [hv01.symm, hv1e] }
  let e0 : V0.Multivector ≃ Fin 3 :=
    { toFun := fun W ↦ if v0 ∈ W.1 then 0 else if v1 ∈ W.1 then 1 else 2
      invFun := ![⟨{v0}, hV0_in⟩,
        ⟨{v1}, markovMultivectorField_block_of_nonpos P le_rfl v1 ▸ V0.block_mem_strata v1⟩,
        ⟨{e01}, markovMultivectorField_block_of_nonpos P le_rfl e01 ▸ V0.block_mem_strata e01⟩]
      left_inv := fun W ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ : W.1 ∈ range V0.block := by rw [V0.range_block_eq_strata]; exact W.2
        have hW : W.1 = {x} := hx.symm.trans (markovMultivectorField_block_of_nonpos P le_rfl x)
        rcases hcell x with rfl | rfl | rfl <;> simp [hW, hv01, hv0e, hv1e]
      right_inv := fun ⟨k, hk⟩ ↦ by
        rcases k with _ | _ | _ | k <;> [simp; simp [hv01]; simp [hv0e, hv1e]; omega] }
  exact ⟨hV0_in, hV1_not, by rw [(Nat.card_congr e1).trans (Nat.card_fin 2),
    (Nat.card_congr e0).trans (Nat.card_fin 3)]; omega⟩

end MorseDecompositionAndNesting

/-! ### Elder-rule Morse persistence diagrams and order-preserving bottleneck stability -/

section PersistenceDiagramAndStability
variable {S : Type*} [Fintype S]

/-- Finite set of positive off-diagonal transition probabilities of $P$. -/
noncomputable def posOffDiagFinset (P : Matrix S S ℝ) : Finset ℝ := by
  classical exact ((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦
    p.1 ≠ p.2 ∧ 0 < P p.1 p.2).image fun p ↦ P p.1 p.2
@[simp] theorem mem_posOffDiagFinset_iff {P : Matrix S S ℝ} {r : ℝ} :
    r ∈ posOffDiagFinset P ↔ ∃ i j : S, i ≠ j ∧ 0 < P i j ∧ P i j = r := by
  classical simp only [posOffDiagFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨i, j, ⟨hne, hp⟩, heq⟩ ↦ ⟨i, j, hne, hp, heq⟩,
    fun ⟨i, j, hne, hp, heq⟩ ↦ ⟨i, j, ⟨hne, hp⟩, heq⟩⟩

/-- Strictly increasing list of positive off-diagonal transition probabilities of $P$. -/
noncomputable def posOffDiagThresholds (P : Matrix S S ℝ) : List ℝ := (posOffDiagFinset P).sort
theorem posOffDiagThresholds_def (P : Matrix S S ℝ) :
    posOffDiagThresholds P = (posOffDiagFinset P).sort := by rfl
theorem sortedLT_posOffDiagThresholds (P : Matrix S S ℝ) :
    (posOffDiagThresholds P).SortedLT := (posOffDiagFinset P).sortedLT_sort
theorem sorted_lt_posOffDiagThresholds (P : Matrix S S ℝ) :
    (posOffDiagThresholds P).Pairwise (· < ·) := (sortedLT_posOffDiagThresholds P).pairwise
theorem nodup_posOffDiagThresholds (P : Matrix S S ℝ) :
    (posOffDiagThresholds P).Nodup := by classical exact (posOffDiagFinset P).sort_nodup (· ≤ ·)
@[simp] theorem mem_posOffDiagThresholds_iff {P : Matrix S S ℝ} {r : ℝ} :
    r ∈ posOffDiagThresholds P ↔ ∃ i j : S, i ≠ j ∧ 0 < P i j ∧ P i j = r := by
  classical rw [posOffDiagThresholds_def, Finset.mem_sort, mem_posOffDiagFinset_iff]
theorem pos_of_mem_posOffDiagThresholds {P : Matrix S S ℝ} {r : ℝ}
    (hr : r ∈ posOffDiagThresholds P) : 0 < r := by
  obtain ⟨_, _, _, hp, rfl⟩ := mem_posOffDiagThresholds_iff.mp hr; exact hp
theorem posOffDiagThresholds_eq_of_pairwise {P : Matrix S S ℝ} {l : List ℝ}
    (hl : l.Pairwise (· < ·))
    (hmem : ∀ r : ℝ, r ∈ l ↔ ∃ i j : S, i ≠ j ∧ 0 < P i j ∧ P i j = r) :
    posOffDiagThresholds P = l := by
  classical
  rw [posOffDiagThresholds_def, show posOffDiagFinset P = l.toFinset by ext r; simp [hmem]]
  exact (List.toFinset_sort (· ≤ ·) (hl.imp ne_of_lt)).mpr (hl.imp le_of_lt)

/-- Finite set of Morse sets of `P` at threshold `γ`. -/
noncomputable def morseSetsFinset (P : Matrix S S ℝ) (γ : ℝ) : Finset (Set (MarkovCell P)) :=
  (finite_morseSets P γ).toFinset
@[simp] theorem mem_morseSetsFinset {P : Matrix S S ℝ} {γ : ℝ} {M : Set (MarkovCell P)} :
    M ∈ morseSetsFinset P γ ↔ M ∈ morseSets P γ := Set.Finite.mem_toFinset _
theorem morseSetsFinset_eq_of_nodup {P : Matrix S S ℝ} {γ : ℝ}
    {ms : List (Set (MarkovCell P))} (hnd : ms.Nodup)
    (hmem : ∀ M, M ∈ morseSets P γ ↔ M ∈ ms) :
    (morseSetsFinset P γ).val = (ms : Multiset (Set (MarkovCell P))) :=
  congrArg Finset.val (by ext M; simp [hmem] :
    morseSetsFinset P γ = ⟨(ms : Multiset _), Multiset.coe_nodup.mpr hnd⟩)

/-- Predecessor Morse sets at `γ_prev` contained in `M'`. -/
noncomputable def morsePredecessors (P : Matrix S S ℝ) (γ_prev : ℝ) (M' : Set (MarkovCell P)) :
    Finset (Set (MarkovCell P)) := by classical exact (morseSetsFinset P γ_prev).filter (· ⊆ M')
@[simp] theorem mem_morsePredecessors_iff {P : Matrix S S ℝ} {γ_prev : ℝ}
    {M M' : Set (MarkovCell P)} :
    M ∈ morsePredecessors P γ_prev M' ↔ M ∈ morseSets P γ_prev ∧ M ⊆ M' := by
  classical simp [morsePredecessors]

section ElderRuleFold
variable [LinearOrder S]

/-- Elder-rule birth update for a Morse set `M'` when stepping from `γ_prev` to `γ`. -/
noncomputable def morseNextBirth (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ)
    (γ_prev γ : ℝ) (M' : Set (MarkovCell P)) : ℝ := by
  classical
  let same := (morsePredecessors P γ_prev M').filter fun M ↦
    morseTopologicalIndex P M = morseTopologicalIndex P M'
  exact if h : same.Nonempty then (same.image birth).min' (h.image birth) else γ
theorem morseNextBirth_def (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ)
    (γ_prev γ : ℝ) (M' : Set (MarkovCell P)) :
    morseNextBirth P birth γ_prev γ M' = by
      classical
      let same := (morsePredecessors P γ_prev M').filter fun M ↦
        morseTopologicalIndex P M = morseTopologicalIndex P M'
      exact if h : same.Nonempty then (same.image birth).min' (h.image birth) else γ := by rfl

/-- Finite-death persistence points emitted into cluster `M'` at transition `γ_prev → γ`. -/
noncomputable def morseClusterDeaths (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ)
    (γ_prev γ : ℝ) (M' : Set (MarkovCell P)) : Metric.PersistenceDiagram (ℕ × ℕ) := by
  classical
  let k' := morseTopologicalIndex P M'; let preds := morsePredecessors P γ_prev M'
  exact ((preds.filter fun M ↦ morseTopologicalIndex P M ≠ k').val.map fun M ↦
      ⟨birth M, (γ : WithTop ℝ), morseTopologicalIndex P M⟩) +
    ((((preds.filter fun M ↦ morseTopologicalIndex P M = k').val.map birth).erase
      (morseNextBirth P birth γ_prev γ M')).map fun b ↦ ⟨b, (γ : WithTop ℝ), k'⟩)
theorem morseClusterDeaths_def (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ)
    (γ_prev γ : ℝ) (M' : Set (MarkovCell P)) :
    morseClusterDeaths P birth γ_prev γ M' = by
      classical
      let k' := morseTopologicalIndex P M'; let preds := morsePredecessors P γ_prev M'
      exact ((preds.filter fun M ↦ morseTopologicalIndex P M ≠ k').val.map fun M ↦
          ⟨birth M, (γ : WithTop ℝ), morseTopologicalIndex P M⟩) +
        ((((preds.filter fun M ↦ morseTopologicalIndex P M = k').val.map birth).erase
          (morseNextBirth P birth γ_prev γ M')).map fun b ↦ ⟨b, (γ : WithTop ℝ), k'⟩) := by rfl

/-- Total finite-death persistence points emitted across all clusters at `γ_prev → γ`. -/
noncomputable def morseStepDeaths (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ)
    (γ_prev γ : ℝ) : Metric.PersistenceDiagram (ℕ × ℕ) :=
  (morseSetsFinset P γ).val.bind (morseClusterDeaths P birth γ_prev γ)
theorem morseStepDeaths_def (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ) (γ_prev γ : ℝ) :
    morseStepDeaths P birth γ_prev γ =
      (morseSetsFinset P γ).val.bind (morseClusterDeaths P birth γ_prev γ) := by rfl

/-- Essential ($\infty$-death) persistence points of Morse sets surviving after the final step. -/
noncomputable def morseImmortalPoints (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ)
    (γ_last : ℝ) : Metric.PersistenceDiagram (ℕ × ℕ) :=
  (morseSetsFinset P γ_last).val.map fun M ↦ ⟨birth M, ⊤, morseTopologicalIndex P M⟩
theorem morseImmortalPoints_def (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ) (γ_last : ℝ) :
    morseImmortalPoints P birth γ_last =
      (morseSetsFinset P γ_last).val.map fun M ↦ ⟨birth M, ⊤, morseTopologicalIndex P M⟩ := by rfl

/-- Elder-rule persistence diagram traversal from current birth assignment `birth` at `γ_prev`. -/
noncomputable def morsePersistenceAux (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ)
    (γ_prev : ℝ) : List ℝ → Metric.PersistenceDiagram (ℕ × ℕ)
  | [] => morseImmortalPoints P birth γ_prev
  | γ :: γs => morseStepDeaths P birth γ_prev γ +
      morsePersistenceAux P (morseNextBirth P birth γ_prev γ) γ γs
@[simp] theorem morsePersistenceAux_nil (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ)
    (γ_prev : ℝ) : morsePersistenceAux P birth γ_prev [] = morseImmortalPoints P birth γ_prev := by
  rfl
@[simp] theorem morsePersistenceAux_cons (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ)
    (γ_prev γ : ℝ) (γs : List ℝ) : morsePersistenceAux P birth γ_prev (γ :: γs) =
      morseStepDeaths P birth γ_prev γ +
        morsePersistenceAux P (morseNextBirth P birth γ_prev γ) γ γs := by rfl

/-- Elder-rule Morse persistence diagram obtained from initial threshold `γ₀` and list `γs`. -/
noncomputable def morsePersistenceDiagramFromList (P : Matrix S S ℝ) (γ₀ : ℝ) (γs : List ℝ) :
    Metric.PersistenceDiagram (ℕ × ℕ) := morsePersistenceAux P (fun _ ↦ γ₀) γ₀ γs
theorem morsePersistenceDiagramFromList_def (P : Matrix S S ℝ) (γ₀ : ℝ) (γs : List ℝ) :
    morsePersistenceDiagramFromList P γ₀ γs = morsePersistenceAux P (fun _ ↦ γ₀) γ₀ γs := by rfl

/-- Canonical Morse persistence diagram of a Markov transition matrix $P$. -/
noncomputable def morsePersistenceDiagram (P : Matrix S S ℝ) :
    Metric.PersistenceDiagram (ℕ × ℕ) :=
  morsePersistenceDiagramFromList P 0 (posOffDiagThresholds P)
theorem morsePersistenceDiagram_def (P : Matrix S S ℝ) :
    morsePersistenceDiagram P = morsePersistenceDiagramFromList P 0 (posOffDiagThresholds P) := by
  rfl

/-- `morsePersistenceAux` depends on `γ_prev` only through `morseSets P γ_prev` and on `birth`
only through its values on `morseSets P γ_prev`. -/
theorem morsePersistenceAux_congr {P : Matrix S S ℝ} {birth₁ birth₂ : Set (MarkovCell P) → ℝ}
    {γ₁ γ₂ : ℝ} (γs : List ℝ) (hγ : morseSets P γ₁ = morseSets P γ₂)
    (hb : ∀ M ∈ morseSets P γ₁, birth₁ M = birth₂ M) :
    morsePersistenceAux P birth₁ γ₁ γs = morsePersistenceAux P birth₂ γ₂ γs := by
  classical
  have hfin : morseSetsFinset P γ₁ = morseSetsFinset P γ₂ := by ext M; simp [hγ]
  cases γs with
  | nil =>
    simp only [morsePersistenceAux_nil, morseImmortalPoints_def, hfin]
    exact Multiset.map_congr rfl fun M hM ↦ by rw [hb M (hγ ▸ mem_morseSetsFinset.mp hM)]
  | cons γ rest =>
    have hpred : ∀ M', morsePredecessors P γ₁ M' = morsePredecessors P γ₂ M' :=
      fun M' ↦ by ext M; simp [hγ]
    have hb_p : ∀ {M' M}, M ∈ morsePredecessors P γ₂ M' → birth₁ M = birth₂ M :=
      fun hM ↦ hb _ (hγ ▸ (mem_morsePredecessors_iff.mp hM).1)
    have hnb : ∀ M', morseNextBirth P birth₁ γ₁ γ M' = morseNextBirth P birth₂ γ₂ γ M' := by
      intro M'; rw [morseNextBirth_def, morseNextBirth_def]; simp only [hpred M']; split_ifs
      · congr 1; exact Finset.image_congr fun M hM ↦ hb_p (Finset.mem_of_mem_filter M hM)
      · rfl
    have hcd : ∀ M', morseClusterDeaths P birth₁ γ₁ γ M' = morseClusterDeaths P birth₂ γ₂ γ M' := by
      intro M'; rw [morseClusterDeaths_def, morseClusterDeaths_def]; simp only [hpred M', hnb M']
      congr 1
      · exact Multiset.map_congr rfl fun M hM ↦ by rw [hb_p (Finset.mem_of_mem_filter M hM)]
      · congr 2; exact Multiset.map_congr rfl fun M hM ↦ hb_p (Finset.mem_of_mem_filter M hM)
    simp only [morsePersistenceAux_cons, morseStepDeaths_def]
    rw [Multiset.bind_congr fun M' _ ↦ hcd M',
      morsePersistenceAux_congr rest rfl fun M' _ ↦ hnb M']

private lemma morsePersistenceAux_cons_of_morseSets_eq {P : Matrix S S ℝ}
    (birth : Set (MarkovCell P) → ℝ) {γ_prev γ : ℝ} (rest : List ℝ)
    (heq : morseSets P γ_prev = morseSets P γ) :
    morsePersistenceAux P birth γ_prev (γ :: rest) = morsePersistenceAux P birth γ_prev rest := by
  classical
  have hpred : ∀ {M'}, M' ∈ morseSets P γ → morsePredecessors P γ_prev M' = {M'} := by
    intro M' hM'; ext M; rw [mem_morsePredecessors_iff, Finset.mem_singleton, heq]
    refine ⟨fun ⟨hM, hsub⟩ ↦ ?_, by rintro rfl; exact ⟨hM', Subset.rfl⟩⟩
    by_contra hne; obtain ⟨x, hx⟩ := nonempty_of_mem_morseSets hM
    exact (pairwiseDisjoint_morseSets P γ hM hM' hne).le_bot ⟨hx, hsub hx⟩
  have hfs : ∀ M' : Set (MarkovCell P), (({M'} : Finset _).filter fun M ↦
      morseTopologicalIndex P M = morseTopologicalIndex P M') = {M'} := fun _ ↦ by
    ext M; simp +contextual
  have hfd : ∀ M' : Set (MarkovCell P), (({M'} : Finset _).filter fun M ↦
      morseTopologicalIndex P M ≠ morseTopologicalIndex P M') = ∅ := fun _ ↦ by
    ext M; simp +contextual
  have hnb : ∀ {M'}, M' ∈ morseSets P γ → morseNextBirth P birth γ_prev γ M' = birth M' :=
    fun {M'} hM' ↦ by rw [morseNextBirth_def]; simp [hpred hM', hfs M']
  have hsd : morseStepDeaths P birth γ_prev γ = 0 := by
    rw [morseStepDeaths_def, Multiset.eq_zero_iff_forall_notMem]
    intro p hp; obtain ⟨M', hM', hp'⟩ := Multiset.mem_bind.mp hp
    have hM's := mem_morseSetsFinset.mp hM'
    rw [morseClusterDeaths_def] at hp'; simp [hpred hM's, hnb hM's, hfd M', hfs M'] at hp'
  rw [morsePersistenceAux_cons, hsd, zero_add]
  exact morsePersistenceAux_congr rest heq.symm fun M' hM' ↦ hnb hM'

theorem morsePersistenceDiagramFromList_cons_of_morseSets_eq {P : Matrix S S ℝ} {γ₀ γ : ℝ}
    (γs : List ℝ) (heq : morseSets P γ₀ = morseSets P γ) :
    morsePersistenceDiagramFromList P γ₀ (γ :: γs) = morsePersistenceDiagramFromList P γ₀ γs :=
  morsePersistenceAux_cons_of_morseSets_eq (fun _ ↦ γ₀) γs heq

/-- Redundant-step invariance: omitting any threshold $\gamma$ whose Morse sets match those of the
immediately preceding threshold leaves `morsePersistenceDiagramFromList` unchanged. -/
theorem morsePersistenceDiagramFromList_eq_of_morseSets_eq {P : Matrix S S ℝ} (γ₀ : ℝ)
    (pre : List ℝ) (γ : ℝ) (suf : List ℝ)
    (heq : morseSets P ((γ₀ :: pre).getLast (List.cons_ne_nil _ _)) = morseSets P γ) :
    morsePersistenceDiagramFromList P γ₀ (pre ++ γ :: suf) =
      morsePersistenceDiagramFromList P γ₀ (pre ++ suf) := by
  have haux : ∀ (b : Set (MarkovCell P) → ℝ) (g₀ : ℝ) (p : List ℝ),
      morseSets P ((g₀ :: p).getLast (List.cons_ne_nil _ _)) = morseSets P γ →
      morsePersistenceAux P b g₀ (p ++ γ :: suf) = morsePersistenceAux P b g₀ (p ++ suf) := by
    intro b g₀ p hp; induction p generalizing b g₀ with
    | nil => exact morsePersistenceAux_cons_of_morseSets_eq b suf hp
    | cons g₁ p' ih =>
      simp only [List.cons_append, morsePersistenceAux_cons]; exact congrArg _ (ih _ g₁ hp)
  exact haux (fun _ ↦ γ₀) γ₀ pre heq

private def ExactMatch {κ : Type*} (c : ENNReal) (D₁ D₂ : Metric.PersistenceDiagram κ) : Prop :=
  ∃ pairs : Multiset (Metric.PersistencePoint κ × Metric.PersistencePoint κ),
    pairs.map Prod.fst = D₁ ∧ pairs.map Prod.snd = D₂ ∧ ∀ pq ∈ pairs, pq.1.edist pq.2 ≤ c
private lemma exactMatch_zero {κ : Type*} (c : ENNReal) : ExactMatch (κ := κ) c 0 0 :=
  ⟨0, rfl, rfl, fun _ h ↦ False.elim (Multiset.notMem_zero _ h)⟩
private lemma ExactMatch.add {κ : Type*} {c : ENNReal}
    {D₁ D₂ E₁ E₂ : Metric.PersistenceDiagram κ}
    (hD : ExactMatch c D₁ D₂) (hE : ExactMatch c E₁ E₂) : ExactMatch c (D₁ + E₁) (D₂ + E₂) := by
  obtain ⟨p₁, hp₁₁, hp₁₂, hc₁⟩ := hD; obtain ⟨p₂, hp₂₁, hp₂₂, hc₂⟩ := hE
  exact ⟨p₁ + p₂, by rw [Multiset.map_add, hp₁₁, hp₂₁], by rw [Multiset.map_add, hp₁₂, hp₂₂],
    fun pq hpq ↦ (Multiset.mem_add.mp hpq).elim (hc₁ pq) (hc₂ pq)⟩
private lemma exactMatch_sameMultiset {α κ : Type*} {c : ENNReal} (ms : Multiset α)
    (g₁ g₂ : α → Metric.PersistencePoint κ) (h : ∀ a ∈ ms, (g₁ a).edist (g₂ a) ≤ c) :
    ExactMatch c (ms.map g₁) (ms.map g₂) :=
  ⟨ms.map fun a ↦ (g₁ a, g₂ a), by simp, by simp, fun _ hpq ↦ by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hpq; exact h a ha⟩
private lemma exactMatch_bind {α κ : Type*} {c : ENNReal} (ms : Multiset α)
    (F₁ F₂ : α → Metric.PersistenceDiagram κ) (h : ∀ a ∈ ms, ExactMatch c (F₁ a) (F₂ a)) :
    ExactMatch c (ms.bind F₁) (ms.bind F₂) := by
  induction ms using Multiset.induction_on with
  | empty => simpa using exactMatch_zero c
  | cons a s ih => simp only [Multiset.cons_bind]
                   exact (h a (Multiset.mem_cons_self a s)).add
                     (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
private lemma ExactMatch.bottleneckDist_le {κ : Type*} {c : ENNReal}
    {D₁ D₂ : Metric.PersistenceDiagram κ} (h : ExactMatch c D₁ D₂) :
    Metric.bottleneckDist D₁ D₂ ≤ c := by
  classical
  obtain ⟨pairs, h1, h2, hcost⟩ := h
  let M : Metric.PersistenceMatching D₁ D₂ := ⟨pairs, h1.le, h2.le⟩
  exact (Metric.bottleneckDist_le_cost M).trans
    ((M.cost_le_iff c).mpr ⟨hcost, by simp [M, h1], by simp [M, h2]⟩)

private lemma min'_image_comp_monotone {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (idx : α → ℕ) {τ : ℕ → ℝ} (hτ : Monotone τ) [DecidableEq ℝ] :
    (s.image (τ ∘ idx)).min' (hs.image _) = τ ((s.image idx).min' (hs.image idx)) := by
  obtain ⟨a₀, ha₀, hidx₀⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image idx) (hs.image idx))
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a₀, ha₀, by simp [hidx₀]⟩))
    (Finset.le_min' _ _ _ fun _ hy ↦ ?_)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  exact hτ (Finset.min'_le _ _ (Finset.mem_image_of_mem idx ha))

private lemma multiset_map_erase_of_eq_zero_or_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ms : Multiset α) (g : α → β) {a : α} (ha : ms = 0 ∨ a ∈ ms) :
    (ms.map g).erase (g a) = (ms.erase a).map g := by
  rcases ha with rfl | hmem
  · simp
  · conv_lhs => rw [← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.erase_cons_head]

private def stepTime (γ₀ : ℝ) : List ℝ → ℕ → ℝ
  | _, 0 => γ₀
  | [], _ + 1 => γ₀
  | γ :: rest, r + 1 => stepTime γ rest r
@[simp] private lemma stepTime_zero (γ₀ : ℝ) (γs : List ℝ) : stepTime γ₀ γs 0 = γ₀ := by
  cases γs <;> rfl
@[simp] private lemma stepTime_succ_cons (γ₀ γ : ℝ) (rest : List ℝ) (r : ℕ) :
    stepTime γ₀ (γ :: rest) (r + 1) = stepTime γ rest r := rfl

private lemma monotone_stepTime {γ₀ : ℝ} {γs : List ℝ} (hm : (γ₀ :: γs).IsChain (· ≤ ·)) :
    Monotone (stepTime γ₀ γs) := by
  induction γs generalizing γ₀ with
  | nil => exact monotone_nat_of_le_succ fun n ↦ by cases n <;> simp [stepTime]
  | cons γ rest ih =>
    obtain ⟨h0, hm'⟩ := List.isChain_cons_cons.mp hm
    exact monotone_nat_of_le_succ fun n ↦ by
      cases n with | zero => simpa using h0 | succ r => simpa using ih hm' (Nat.le_succ r)

private lemma stepTime_succ_eq_getElem (γ₀ : ℝ) (γs : List ℝ) (r : ℕ) (hr : r < γs.length) :
    stepTime γ₀ γs (r + 1) = γs[r] := by
  induction γs generalizing γ₀ r with
  | nil => exact (Nat.not_lt_zero _ hr).elim
  | cons γ rest ih =>
    cases r with | zero => simp | succ r' => simpa using ih γ r' (Nat.lt_of_succ_lt_succ hr)

private lemma abs_stepTime_sub_le {γ₀ γ₀' c : ℝ} {γs γs' : List ℝ} (hlen : γs.length = γs'.length)
    (hd₀ : |γ₀ - γ₀'| ≤ c)
    (hd : ∀ (r : ℕ) (hr : r < γs.length), |γs[r] - γs'[r]'(hlen ▸ hr)| ≤ c) (s : ℕ) :
    |stepTime γ₀ γs s - stepTime γ₀' γs' s| ≤ c := by
  induction γs generalizing γ₀ γ₀' γs' s with
  | nil =>
    have hnil : γs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hnil; cases s <;> simpa [stepTime] using hd₀
  | cons _ _ ih =>
    cases γs' with
    | nil => cases hlen
    | cons _ _ =>
      cases s with
      | zero => simpa using hd₀
      | succ r =>
        simpa using ih (Nat.succ.inj hlen) (hd 0 (Nat.zero_lt_succ _))
          (fun i hi ↦ hd (i + 1) (Nat.succ_lt_succ hi)) r

/-- Bottleneck bound for `morsePersistenceDiagramFromList` across two monotone threshold lists with
matching active off-diagonal supports at each step and step-wise $\ell_\infty$ distance $\le c$. -/
theorem bottleneckDist_morsePersistenceDiagramFromList_le {P P' : Matrix S S ℝ} {γ₀ γ₀' : ℝ}
    {γs γs' : List ℝ} {c : ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j)) (hlen : γs.length = γs'.length)
    (hmono : (γ₀ :: γs).IsChain (· ≤ ·)) (hmono' : (γ₀' :: γs').IsChain (· ≤ ·))
    (hthr₀ : ∀ i j : S, i ≠ j → (0 < P i j ∧ P i j ≤ γ₀ ↔ 0 < P' i j ∧ P' i j ≤ γ₀'))
    (hthr : ∀ (r : ℕ) (hr : r < γs.length), ∀ i j : S, i ≠ j →
      (0 < P i j ∧ P i j ≤ γs[r] ↔ 0 < P' i j ∧ P' i j ≤ γs'[r]'(hlen ▸ hr)))
    (hdiff₀ : |γ₀ - γ₀'| ≤ c)
    (hdiff : ∀ (r : ℕ) (hr : r < γs.length), |γs[r] - γs'[r]'(hlen ▸ hr)| ≤ c) :
    Metric.bottleneckDist (morsePersistenceDiagramFromList P γ₀ γs)
      (morsePersistenceDiagramFromList P' γ₀' γs') ≤ ENNReal.ofReal c := by
  classical
  let L := γ₀ :: γs; let L' := γ₀' :: γs'
  have hLlen : L.length = L'.length := congrArg (· + 1) hlen
  let τ := stepTime γ₀ γs; let τ' := stepTime γ₀' γs'
  have hτ_mono := monotone_stepTime hmono; have hτ'_mono := monotone_stepTime hmono'
  have hτ_diff : ∀ s : ℕ, |τ s - τ' s| ≤ c := abs_stepTime_sub_le hlen hdiff₀ hdiff
  have hLthr : ∀ (s : ℕ) (hs : s < L.length), ∀ i j : S, i ≠ j →
      (0 < P i j ∧ P i j ≤ L[s] ↔ 0 < P' i j ∧ P' i j ≤ L'[s]'(hLlen ▸ hs)) := fun s hs ↦ by
    cases s with | zero => exact hthr₀ | succ r => exact hthr r (Nat.lt_of_succ_lt_succ hs)
  let f := markovCellCongr hsupp
  have hinj_img : Function.Injective fun M : Set (MarkovCell P) ↦ f '' M :=
    fun _ _ h ↦ image_injective.mpr f.injective h
  have hloop : ∀ (k : ℕ) (hk : k ≤ γs.length) (idx : Set (MarkovCell P) → ℕ)
      (b : Set (MarkovCell P) → ℝ) (b' : Set (MarkovCell P') → ℝ),
      let r := γs.length - k
      have hrL : r < L.length := Nat.lt_succ_of_le (Nat.sub_le _ _)
      (∀ M ∈ morseSets P L[r], b M = τ (idx M) ∧ b' (f '' M) = τ' (idx M)) →
      ExactMatch (ENNReal.ofReal c) (morsePersistenceAux P b L[r] (γs.drop r))
        (morsePersistenceAux P' b' (L'[r]'(hLlen ▸ hrL)) (γs'.drop r)) := by
    intro k hk; induction k with
    | zero =>
      intro idx b b' r hrL hb
      have hr : r = γs.length := Nat.sub_zero _
      rw [List.drop_of_length_le hr.ge, List.drop_of_length_le (hr.trans hlen).ge,
        morsePersistenceAux_nil, morsePersistenceAux_nil, morseImmortalPoints_def,
        morseImmortalPoints_def]
      have himg := markovCellCongr_image_morseSets hsupp (hLthr r hrL)
      rw [show morseSetsFinset P' (L'[r]'(hLlen ▸ hrL)) =
          (morseSetsFinset P L[r]).image (fun M ↦ f '' M) by ext M'; simp [f, ← himg],
        Finset.image_val_of_injOn hinj_img.injOn, Multiset.map_map]
      refine exactMatch_sameMultiset _ _ _ fun M hM ↦ ?_
      dsimp only [Function.comp_apply]
      obtain ⟨hb₁, hb₂⟩ := hb M (mem_morseSetsFinset.mp hM)
      rw [Metric.PersistencePoint.edist_of_index_eq
        (morseTopologicalIndex_image_markovCellCongr hsupp M).symm]
      dsimp only; rw [Metric.withTopRealEDist_top_top, hb₁, hb₂]
      exact max_le (ENNReal.ofReal_le_ofReal (hτ_diff (idx M))) bot_le
    | succ k' ih =>
      intro idx b b' r hrL hb
      have hr_lt : r < γs.length := Nat.sub_lt_of_pos_le (Nat.succ_pos _) hk
      have hr_lt' : r < γs'.length := hlen ▸ hr_lt
      rw [List.drop_eq_getElem_cons hr_lt, List.drop_eq_getElem_cons hr_lt',
        morsePersistenceAux_cons, morsePersistenceAux_cons]
      have himg_prev := markovCellCongr_image_morseSets hsupp (hLthr r hrL)
      have himg_curr := markovCellCongr_image_morseSets hsupp (hthr r hr_lt)
      have hfilt_img : ∀ (M' : Set (MarkovCell P)) (p : ℕ × ℕ → Prop),
          (morsePredecessors P' (L'[r]'(hLlen ▸ hrL)) (f '' M')).filter
            (fun N ↦ p (morseTopologicalIndex P' N)) =
          ((morsePredecessors P L[r] M').filter
            (fun M ↦ p (morseTopologicalIndex P M))).image (fun M ↦ f '' M) := fun M' p ↦ by
        ext N'; simp only [Finset.mem_filter, Finset.mem_image, mem_morsePredecessors_iff,
          ← himg_prev, mem_image, f]
        exact ⟨by rintro ⟨⟨⟨M, hM, rfl⟩, hsub⟩, hp⟩
                  simp only [morseTopologicalIndex_image_markovCellCongr] at hp
                  exact ⟨M, ⟨⟨hM, fun x hx ↦ (markovCellCongr hsupp).injective.mem_set_image.mp
                    (hsub ⟨x, hx, rfl⟩)⟩, hp⟩, rfl⟩,
               by rintro ⟨M, ⟨⟨hM, hsub⟩, hp⟩, rfl⟩
                  exact ⟨⟨⟨M, hM, rfl⟩, image_mono hsub⟩, by simpa using hp⟩⟩
      let nextIdx : Set (MarkovCell P) → ℕ := fun M' ↦
        let same := (morsePredecessors P L[r] M').filter fun M ↦
          morseTopologicalIndex P M = morseTopologicalIndex P M'
        if h : same.Nonempty then (same.image idx).min' (h.image idx) else r + 1
      have hcluster : ∀ M' ∈ morseSets P γs[r],
          (morseNextBirth P b L[r] γs[r] M' = τ (nextIdx M') ∧
            morseNextBirth P' b' (L'[r]'(hLlen ▸ hrL)) γs'[r] (f '' M') = τ' (nextIdx M')) ∧
          ExactMatch (ENNReal.ofReal c) (morseClusterDeaths P b L[r] γs[r] M')
            (morseClusterDeaths P' b' (L'[r]'(hLlen ▸ hrL)) γs'[r] (f '' M')) := by
        intro M' _
        let preds := morsePredecessors P L[r] M'
        let same := preds.filter fun M ↦ morseTopologicalIndex P M = morseTopologicalIndex P M'
        let diff := preds.filter fun M ↦ morseTopologicalIndex P M ≠ morseTopologicalIndex P M'
        have hk'_eq := morseTopologicalIndex_image_markovCellCongr hsupp M'
        have hsame_img : (morsePredecessors P' (L'[r]'(hLlen ▸ hrL)) (f '' M')).filter
            (fun N ↦ morseTopologicalIndex P' N = morseTopologicalIndex P' (f '' M')) =
            same.image (fun M ↦ f '' M) := by
          rw [hk'_eq]; convert hfilt_img M' (· = morseTopologicalIndex P M')
        have hdiff_img : (morsePredecessors P' (L'[r]'(hLlen ▸ hrL)) (f '' M')).filter
            (fun N ↦ morseTopologicalIndex P' N ≠ morseTopologicalIndex P' (f '' M')) =
            diff.image (fun M ↦ f '' M) := by
          rw [hk'_eq]; convert hfilt_img M' (· ≠ morseTopologicalIndex P M')
        have hb_same : ∀ M ∈ same, b M = τ (idx M) ∧ b' (f '' M) = τ' (idx M) :=
          fun M hM ↦ hb M (mem_morsePredecessors_iff.mp (Finset.mem_of_mem_filter M hM)).1
        have hnb_pair : morseNextBirth P b L[r] γs[r] M' = τ (nextIdx M') ∧
            morseNextBirth P' b' (L'[r]'(hLlen ▸ hrL)) γs'[r] (f '' M') = τ' (nextIdx M') := by
          rw [morseNextBirth_def, morseNextBirth_def]; dsimp only [nextIdx]; rw [hsame_img]
          by_cases h : same.Nonempty
          · have h' : (same.image fun M ↦ f '' M).Nonempty := h.image _
            have hi₁ : same.image b = same.image (τ ∘ idx) :=
              Finset.image_congr fun M hM ↦ (hb_same M hM).1
            have hi₂ : (same.image fun M ↦ f '' M).image b' = same.image (τ' ∘ idx) := by
              rw [Finset.image_image]; exact Finset.image_congr fun M hM ↦ (hb_same M hM).2
            simp only [same, preds] at h h'; split_ifs
            exact ⟨by convert min'_image_comp_monotone h idx hτ_mono using 2,
              by convert min'_image_comp_monotone h idx hτ'_mono using 2⟩
          · have h' : ¬ (same.image fun M ↦ f '' M).Nonempty := fun ⟨_, hm⟩ ↦ h (by
              obtain ⟨M, hM, _⟩ := Finset.mem_image.mp hm; exact ⟨M, hM⟩)
            simp only [same, preds] at h h'; split_ifs
            exact ⟨(stepTime_succ_eq_getElem γ₀ γs r hr_lt).symm,
              (stepTime_succ_eq_getElem γ₀' γs' r hr_lt').symm⟩
        refine ⟨hnb_pair, ?_⟩
        rw [morseClusterDeaths_def, morseClusterDeaths_def]
        dsimp only; rw [hsame_img, hdiff_img, hnb_pair.1, hnb_pair.2, hk'_eq]
        refine ExactMatch.add ?_ ?_
        · rw [Finset.image_val_of_injOn hinj_img.injOn, Multiset.map_map]
          refine exactMatch_sameMultiset _ _ _ fun M hM ↦ ?_
          dsimp only [Function.comp_apply]
          obtain ⟨hb₁, hb₂⟩ :=
            hb M (mem_morsePredecessors_iff.mp (Finset.mem_of_mem_filter M hM)).1
          rw [Metric.PersistencePoint.edist_of_index_eq
            (morseTopologicalIndex_image_markovCellCongr hsupp M).symm]
          dsimp only; rw [Metric.withTopRealEDist_coe_coe, hb₁, hb₂]
          exact max_le (ENNReal.ofReal_le_ofReal (hτ_diff (idx M)))
            (ENNReal.ofReal_le_ofReal (hdiff r hr_lt))
        · have hor : same.val.map idx = 0 ∨ nextIdx M' ∈ same.val.map idx := by
            by_cases h : same.Nonempty
            · right; have hni : nextIdx M' = (same.image idx).min' (h.image idx) := by
                dsimp only [nextIdx]; simp only [same, preds] at h; split_ifs; rfl
              obtain ⟨M₀, hM₀, heq₀⟩ :=
                Finset.mem_image.mp (Finset.min'_mem (same.image idx) (h.image idx))
              exact hni ▸ Multiset.mem_map.mpr ⟨M₀, hM₀, heq₀⟩
            · left; simp [Finset.not_nonempty_iff_eq_empty.mp h]
          have hmap₁ : same.val.map b = (same.val.map idx).map τ := by
            rw [Multiset.map_map]; exact Multiset.map_congr rfl fun M hM ↦ (hb_same M hM).1
          have hmap₂ : ((same.image fun M ↦ f '' M).val).map b' = (same.val.map idx).map τ' := by
            rw [Finset.image_val_of_injOn hinj_img.injOn, Multiset.map_map, Multiset.map_map]
            exact Multiset.map_congr rfl fun M hM ↦ (hb_same M hM).2
          change ExactMatch _ (((same.val.map b).erase _).map _)
            (((((same.image fun M ↦ f '' M).val).map b').erase _).map _)
          rw [hmap₁, hmap₂, multiset_map_erase_of_eq_zero_or_mem _ τ hor,
            multiset_map_erase_of_eq_zero_or_mem _ τ' hor, Multiset.map_map, Multiset.map_map]
          refine exactMatch_sameMultiset _ _ _ fun s _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [Metric.PersistencePoint.edist_of_index_eq
            (p := ⟨τ s, (γs[r] : WithTop ℝ), morseTopologicalIndex P M'⟩)
            (q := ⟨τ' s, (γs'[r] : WithTop ℝ), morseTopologicalIndex P M'⟩) rfl]
          dsimp only; rw [Metric.withTopRealEDist_coe_coe]
          exact max_le (ENNReal.ofReal_le_ofReal (hτ_diff s))
            (ENNReal.ofReal_le_ofReal (hdiff r hr_lt))
      refine ExactMatch.add (by
          rw [morseStepDeaths_def, morseStepDeaths_def,
            show morseSetsFinset P' γs'[r] = (morseSetsFinset P γs[r]).image (fun M ↦ f '' M) by
              ext M'; simp [f, ← himg_curr],
            Finset.image_val_of_injOn hinj_img.injOn, Multiset.bind_map]
          exact exactMatch_bind _ _ _ fun M' hM' ↦ (hcluster M' (mem_morseSetsFinset.mp hM')).2) ?_
      have hrec := ih (le_of_lt hk) nextIdx (morseNextBirth P b L[r] γs[r])
        (morseNextBirth P' b' (L'[r]'(hLlen ▸ hrL)) γs'[r])
      simp only [show γs.length - k' = r + 1 by omega] at hrec
      exact hrec fun M' hM' ↦ (hcluster M' hM').1
  refine ExactMatch.bottleneckDist_le ?_
  simpa [Nat.sub_self, morsePersistenceDiagramFromList_def, τ, τ', L, L'] using
    hloop γs.length le_rfl (fun _ ↦ 0) (fun _ ↦ γ₀) (fun _ ↦ γ₀')
      fun _ _ ↦ ⟨(stepTime_zero γ₀ γs).symm, (stepTime_zero γ₀' γs').symm⟩

/-- Order-preserving off-diagonal perturbation bound: if $P$ and $P'$ have the same off-diagonal
support, the same weak order on positive off-diagonal entries, and $|P_{i,j} - P'_{i,j}| \le c$ on
that support, then $d_B(D(P), D(P')) \le c$. -/
theorem bottleneckDist_morsePersistenceDiagram_le_of_orderPreserving {P P' : Matrix S S ℝ}
    {c : ℝ} (hc0 : 0 ≤ c) (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
    (hord : ∀ i j k l : S, i ≠ j → k ≠ l → 0 < P i j → 0 < P k l →
      (P i j ≤ P k l ↔ P' i j ≤ P' k l))
    (hdiff : ∀ i j : S, i ≠ j → 0 < P i j → |P i j - P' i j| ≤ c) :
    Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') ≤
      ENNReal.ofReal c := by
  classical
  let g : ℝ → ℝ := fun x ↦ if hx : ∃ i j : S, i ≠ j ∧ 0 < P i j ∧ P i j = x then
    P' hx.choose hx.choose_spec.choose else x
  have hg_apply : ∀ {i j : S}, i ≠ j → 0 < P i j → g (P i j) = P' i j := fun {i j} hne hp ↦ by
    have hx : ∃ u v : S, u ≠ v ∧ 0 < P u v ∧ P u v = P i j := ⟨i, j, hne, hp, rfl⟩
    have hg_eq : g (P i j) = P' hx.choose hx.choose_spec.choose := by dsimp only [g]; split_ifs; rfl
    obtain ⟨huv_ne, huv_pos, huv_eq⟩ := hx.choose_spec.choose_spec
    exact hg_eq.trans (le_antisymm ((hord _ _ i j huv_ne hne huv_pos hp).mp huv_eq.le)
      ((hord i j _ _ hne huv_ne hp huv_pos).mp huv_eq.ge))
  let γs := posOffDiagThresholds P
  have hγs_pw : (γs.map g).Pairwise (· < ·) := List.pairwise_map.mpr <|
    (sorted_lt_posOffDiagThresholds P).imp_of_mem fun hx hy hlt ↦ by
      obtain ⟨i, j, hij, hpij, rfl⟩ := mem_posOffDiagThresholds_iff.mp hx
      obtain ⟨k, l, hkl, hpkl, rfl⟩ := mem_posOffDiagThresholds_iff.mp hy
      rw [hg_apply hij hpij, hg_apply hkl hpkl]
      exact lt_of_not_ge fun hge ↦ not_le_of_gt hlt ((hord k l i j hkl hij hpkl hpij).mpr hge)
  have hmap_eq : posOffDiagThresholds P' = γs.map g :=
    posOffDiagThresholds_eq_of_pairwise hγs_pw fun y ↦ List.mem_map.trans
      ⟨by rintro ⟨x, hx, rfl⟩; obtain ⟨i, j, hij, hpij, rfl⟩ := mem_posOffDiagThresholds_iff.mp hx
          exact ⟨i, j, hij, (hsupp i j hij).mp hpij, (hg_apply hij hpij).symm⟩,
       by rintro ⟨i, j, hij, hp'ij, rfl⟩; have hpij := (hsupp i j hij).mpr hp'ij
          exact ⟨P i j, mem_posOffDiagThresholds_iff.mpr ⟨i, j, hij, hpij, rfl⟩,
            hg_apply hij hpij⟩⟩
  have hchain : ∀ l : List ℝ, l.Pairwise (· < ·) → (∀ r ∈ l, 0 < r) → (0 :: l).IsChain (· ≤ ·) :=
    fun _ hpw hpos ↦ List.isChain_iff_pairwise.mpr <| List.pairwise_cons.mpr
      ⟨fun r hr ↦ (hpos r hr).le, hpw.imp le_of_lt⟩
  rw [morsePersistenceDiagram_def, morsePersistenceDiagram_def, hmap_eq]
  refine bottleneckDist_morsePersistenceDiagramFromList_le hsupp (List.length_map _).symm
    (hchain γs (sorted_lt_posOffDiagThresholds P) fun _ ↦ pos_of_mem_posOffDiagThresholds)
    (hchain (γs.map g) hγs_pw fun _ hr ↦ pos_of_mem_posOffDiagThresholds (hmap_eq ▸ hr))
    (fun _ _ _ ↦ ⟨fun ⟨hp, hle⟩ ↦ (not_lt_of_ge hle hp).elim,
      fun ⟨hp, hle⟩ ↦ (not_lt_of_ge hle hp).elim⟩)
    (fun r hr i j hij ↦ ?_) (by simpa using hc0) fun r hr ↦ ?_
  · obtain ⟨u, v, huv, hpuv, heq⟩ := mem_posOffDiagThresholds_iff.mp (List.getElem_mem hr)
    rw [List.getElem_map, ← heq, hg_apply huv hpuv]
    exact ⟨fun ⟨hp, hle⟩ ↦ ⟨(hsupp i j hij).mp hp, (hord i j u v hij huv hp hpuv).mp hle⟩,
      fun ⟨hp', hle'⟩ ↦ let hp := (hsupp i j hij).mpr hp'
        ⟨hp, (hord i j u v hij huv hp hpuv).mpr hle'⟩⟩
  · obtain ⟨u, v, huv, hpuv, heq⟩ := mem_posOffDiagThresholds_iff.mp (List.getElem_mem hr)
    rw [List.getElem_map, ← heq, hg_apply huv hpuv]; exact hdiff u v huv hpuv

end ElderRuleFold
end PersistenceDiagramAndStability
end Papers.arxiv_2503_22308
