module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matjaž Konvalinka, T. Kyle Petersen, "The
   Eulerian numbers can D.I.E", arXiv:2511.19076, https://arxiv.org/abs/2511.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19076.Basic
public import Papers.arxiv_2511_19076.SetCompositions
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partitionable Simplicial Complexes, Topological D.I.E., and Barycentric Subdivisions

Formalizes Sections 2.2–2.4 of Konvalinka and Petersen, *The Eulerian numbers can D.I.E.*
(`arXiv:2511.19076`, `sec:topology`):
- Augmented faces `AugFace K` (including the empty face $\emptyset$ at dimension $-1$) and
  interval partitions `ComplexPartition K d` of pure $(d - 1)$-dimensional simplicial complexes.
- Decorated faces `DecoratedFace P`, slice enumeration (`card_decoratedFaceCard`, Observation
  `obs6`), the least-vertex toggle involution `iota3`, and the D.I.E. proof of
  `h_k(K, d) = |{F \in \text{facets}(K) : |\widetilde{F}| = k}|` (`hNumber_eq_card_anchor`,
  Equation `\eqref{eq:DIEsimp}`).
- Barycentric subdivisions $\Delta_n$ (`barycentricSimplex n`) and $\Delta'_n$
  (`barycentricSimplexBoundary n`) and their face counts are formalized in
  `Papers.«arxiv-2511.19076».BarycentricSubdivision`, while their interval partitions and the
  topological D.I.E. derivations of Equations `\eqref{eq3}` (`eulerianNumber_eq_stirling_succ_sum`)
  and `\eqref{eq2}` (`eulerianNumber_eq_stirling_sum_via_complex`) are formalized in
  `Papers.«arxiv-2511.19076».BarycentricPartition`.

## Main declarations

- `Papers.«arxiv-2511.19076».IsAugFace`, `Papers.«arxiv-2511.19076».AugFace`,
  `Papers.«arxiv-2511.19076».ComplexPartition`: augmented faces and interval partitions of pure
  simplicial complexes.
- `Papers.«arxiv-2511.19076».DecoratedFace`, `Papers.«arxiv-2511.19076».card_decoratedFaceCard`,
  `Papers.«arxiv-2511.19076».iota3`, `Papers.«arxiv-2511.19076».hNumber_eq_card_anchor`:
  decorated faces, Observation `obs6`, involution $\iota_3$, and Equation `\eqref{eq:DIEsimp}`.

## Source correspondence

Compiled source `EulerianDIE_arxiv.tex` (`arXiv:2511.19076`):
- Section 2.2 (lines 451–628): `IsAugFace`, `AugFace`, `ComplexPartition`.
- Section 2.3 (lines 629–660, Observation `obs6`, `\eqref{eq:DIEsimp}`): `DecoratedFace`,
  `card_decoratedFaceCard`, `iota3`, `iota3_involutive`, `iota3_sign_of_ne`, `iota3_fixed_iff`,
  `hNumber_eq_card_anchor`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19076

open scoped Finset

/-! ### 1. Augmented Faces and Interval Partitions of Pure Simplicial Complexes -/

section PartitionableComplex

/-- Predicate characterizing augmented faces of `K` (either `∅` or a nonempty face of `K`). -/
def IsAugFace {ι : Type*} (K : PreAbstractSimplicialComplex ι) (G : Finset ι) : Prop :=
  G = ∅ ∨ G ∈ K

/-- The type of augmented faces `Σ ∪ {∅}` of `K : PreAbstractSimplicialComplex ι`. -/
abbrev AugFace {ι : Type*} (K : PreAbstractSimplicialComplex ι) :=
  {G : Finset ι // IsAugFace K G}

noncomputable instance instFintypeAugFace {ι : Type*} [Fintype ι]
    (K : PreAbstractSimplicialComplex ι) : Fintype (AugFace K) :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) _

/-- When `K` has finitely many faces, the number of augmented faces of cardinality `i` equals
`K.augFaceCount i` (`1` for `i = 0`, and `K.faceCount (i - 1)` for `i ≥ 1`). -/
theorem card_augFace_eq_augFaceCount {ι : Type*} [Fintype ι]
    (K : PreAbstractSimplicialComplex ι) (i : ℕ) :
    #{G : AugFace K | G.1.card = i} = K.augFaceCount i := by
  classical
  have hfin : K.faces.Finite := Set.toFinite K.faces
  rcases i with _ | j
  · have hsing : (Finset.univ.filter fun G : AugFace K ↦ G.1.card = 0) =
        {⟨∅, Or.inl rfl⟩} := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.card_eq_zero, Subtype.ext_iff]
    rw [hsing, Finset.card_singleton, PreAbstractSimplicialComplex.augFaceCount_zero]
  · rw [PreAbstractSimplicialComplex.augFaceCount_succ,
      PreAbstractSimplicialComplex.faceCount_eq_card_filter hfin j]
    refine Finset.card_bij (fun (G : AugFace K) _ ↦ G.1) ?_ ?_ ?_
    · intro G hG
      have hcard : G.1.card = j + 1 := (Finset.mem_filter.mp hG).2
      have hpos : 0 < G.1.card := by omega
      have hne : G.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hpos)
      have hmemK : G.1 ∈ K := G.2.resolve_left hne
      exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hmemK, hcard⟩
    · intro G₁ _ G₂ _ h
      exact Subtype.ext h
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσ_fin, hcard⟩
      have hσK : σ ∈ K := hfin.mem_toFinset.mp hσ_fin
      exact ⟨⟨σ, Or.inr hσK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, rfl⟩

/-- An interval partition `Σ ∪ {∅} = ⨆_{F ∈ facets} [anchor F, F]` of a pure
`(d - 1)`-dimensional simplicial complex `K` (`1 ≤ d`). -/
structure ComplexPartition {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (d : ℕ) where
  /-- The nonempty set of top-dimensional facets (each of cardinality `d`) indexing the blocks. -/
  facets : Finset (Finset ι)
  /-- Every facet in `facets` belongs to `K` and has cardinality `d`. -/
  facet_spec : ∀ F ∈ facets, F ∈ K ∧ F.card = d
  /-- The lower-end anchor face `\widetilde{F} ⊆ F` assigned to each facet `F`. -/
  anchor : Finset ι → Finset ι
  /-- Each anchor face `\widetilde{F}` is a subset of its facet `F`. -/
  anchor_subset : ∀ F ∈ facets, anchor F ⊆ F
  /-- Every augmented face `G ∈ Σ ∪ {∅}` lies in a unique interval `[anchor F, F]`. -/
  partition_unique : ∀ G : Finset ι, IsAugFace K G →
    ∃! F : Finset ι, F ∈ facets ∧ anchor F ⊆ G ∧ G ⊆ F

/-- Every interval `[anchor F, F]` of `P : ComplexPartition K d` consists entirely of augmented
faces of `K`. -/
lemma ComplexPartition.isAugFace_of_between {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d)
    {F G : Finset ι} (hF : F ∈ P.facets) (hGF : G ⊆ F) : IsAugFace K G := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr ((K.isRelLowerSet_faces (P.facet_spec F hF).1).2 hGF hne)

/-- The unique facet `F ∈ P.facets` whose interval `[anchor F, F]` contains `G`. -/
noncomputable def ComplexPartition.facetOf {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d)
    {G : Finset ι} (hG : IsAugFace K G) : Finset ι :=
  Classical.choose (P.partition_unique G hG)

lemma ComplexPartition.facetOf_spec {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d)
    {G : Finset ι} (hG : IsAugFace K G) :
    P.facetOf hG ∈ P.facets ∧ P.anchor (P.facetOf hG) ⊆ G ∧ G ⊆ P.facetOf hG :=
  (Classical.choose_spec (P.partition_unique G hG)).1

lemma ComplexPartition.facetOf_eq_of_between {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d)
    {F G : Finset ι} (hF : F ∈ P.facets) (haG : P.anchor F ⊆ G) (hGF : G ⊆ F) :
    P.facetOf (P.isAugFace_of_between hF hGF) = F :=
  (P.partition_unique G (P.isAugFace_of_between hF hGF)).unique
    (P.facetOf_spec _) ⟨hF, haG, hGF⟩

/-! ### 2. Decorated Faces, Observation `obs6`, and Involution `ι₃` -/

/-- A decorated face `G^J` of a partitioned complex `P : ComplexPartition K d`: an augmented face
`G ∈ [anchor F, F]` together with a subset `J ⊆ F \ G` of remarkable vertices. -/
@[ext]
structure DecoratedFace {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d) where
  /-- The underlying augmented face `G ∈ Σ ∪ {∅}`. -/
  face : AugFace K
  /-- The set `J ⊆ F \ G` of remarkable vertices. -/
  remarkable : Finset ι
  /-- Every remarkable vertex lies in `F \ G` where `F = P.facetOf G`. -/
  remarkable_subset : remarkable ⊆ P.facetOf face.2 \ face.1

noncomputable instance instFintypeDecoratedFace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d) :
    Fintype (DecoratedFace P) :=
  @Fintype.ofEquiv _ _
    (@Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) _)
    { toFun := fun p :
          {p : AugFace K × Finset ι // p.2 ⊆ P.facetOf p.1.2 \ p.1.1} ↦
        { face := p.1.1
          remarkable := p.1.2
          remarkable_subset := p.2 }
      invFun := fun x ↦ ⟨(x.face, x.remarkable), x.remarkable_subset⟩
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun x ↦ by ext <;> rfl }

/-- The sign `(-1) ^ |J|` of a decorated face `G^J`. -/
def DecoratedFace.sign {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {P : ComplexPartition K d}
    (x : DecoratedFace P) : ℤ :=
  (-1 : ℤ) ^ x.remarkable.card

/-- Decorated faces `C_{Σ, k}^i` with `|G| = i` and `|J| = k - i`. -/
abbrev DecoratedFaceCard {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d) (k i : ℕ) :=
  {x : DecoratedFace P // x.face.1.card = i ∧ x.remarkable.card = k - i}

/-- Observation `obs6` (bijective decomposition): `C_{Σ, k}^i` decomposes as an augmented face
`G` of cardinality `i` together with a `(k - i)`-subset `J ⊆ P.facetOf G \ G`. -/
noncomputable def decoratedFaceCardEquiv {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d) (k i : ℕ) :
    DecoratedFaceCard P k i ≃
      (G : {G : AugFace K // G.1.card = i}) ×
        {J : Finset ι // J ⊆ P.facetOf G.1.2 \ G.1.1 ∧ J.card = k - i} where
  toFun x := ⟨⟨x.1.face, x.2.1⟩, ⟨x.1.remarkable, x.1.remarkable_subset, x.2.2⟩⟩
  invFun p :=
    ⟨{ face := p.1.1
       remarkable := p.2.1
       remarkable_subset := p.2.2.1 }, ⟨p.1.2, p.2.2.2⟩⟩
  left_inv x := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- **Observation `obs6`**: for `0 ≤ i ≤ k ≤ d`,
$|C_{\Sigma, k}^i| = \binom{d - i}{k - i} \tilde{f}_i(\Sigma)$, where $\tilde{f}_0 = 1$ and
$\tilde{f}_i = f_{i - 1}$ for $i \ge 1$. -/
theorem card_decoratedFaceCard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d)
    {k i : ℕ} (_hik : i ≤ k) (_hkd : k ≤ d) :
    Fintype.card (DecoratedFaceCard P k i) =
      (d - i).choose (k - i) * K.augFaceCount i := by
  classical
  rw [Fintype.card_congr (decoratedFaceCardEquiv P k i), Fintype.card_sigma]
  have hfiber : ∀ G : {G : AugFace K // G.1.card = i},
      Fintype.card {J : Finset ι // J ⊆ P.facetOf G.1.2 \ G.1.1 ∧ J.card = k - i} =
        (d - i).choose (k - i) := by
    intro G
    let S := P.facetOf G.1.2 \ G.1.1
    let equivPow :
        {J : Finset ι // J ⊆ S ∧ J.card = k - i} ≃
        {J : Finset {v : ι // v ∈ S} // J.card = k - i} :=
      { toFun := fun J ↦ ⟨J.1.subtype _, by
          rw [Finset.card_subtype]
          have hfilt : J.1.filter (· ∈ S) = J.1 :=
            Finset.filter_true_of_mem fun v hv ↦ J.2.1 hv
          rw [hfilt, J.2.2]⟩
        invFun := fun J ↦ ⟨J.1.map ⟨Subtype.val, Subtype.val_injective⟩,
          ⟨fun v hv ↦ by
            rcases Finset.mem_map.mp hv with ⟨y, _, rfl⟩
            exact y.2,
           by rw [Finset.card_map, J.2]⟩⟩
        left_inv := fun J ↦ by
          ext v
          simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
            Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hvJ⟩ ↦ hvJ, fun hvJ ↦ ⟨J.2.1 hvJ, hvJ⟩⟩
        right_inv := fun J ↦ by
          ext v
          simp }
    have hF := P.facetOf_spec G.1.2
    have hF_card := (P.facet_spec _ hF.1).2
    rw [Fintype.card_congr equivPow, Fintype.card_finset_len, Fintype.card_coe]
    dsimp only [S]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF.2.2, hF_card, G.2]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_subtype,
    card_augFace_eq_augFaceCount K i, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- The toggle candidate set `I ∪ J = (G \ anchor F) ∪ J` of a decorated face `G^J`. -/
noncomputable def DecoratedFace.toggleSet {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {P : ComplexPartition K d}
    (x : DecoratedFace P) : Finset ι :=
  (x.face.1 \ P.anchor (P.facetOf x.face.2)) ∪ x.remarkable

lemma toggleSet_subset_facet {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {P : ComplexPartition K d}
    (x : DecoratedFace P) :
    x.toggleSet ⊆ P.facetOf x.face.2 := by
  intro v hv
  rcases Finset.mem_union.mp hv with hI | hJ
  · exact (P.facetOf_spec x.face.2).2.2 (Finset.mem_sdiff.mp hI).1
  · exact (Finset.mem_sdiff.mp (x.remarkable_subset hJ)).1

lemma disjoint_anchor_toggleSet {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {P : ComplexPartition K d}
    (x : DecoratedFace P) :
    Disjoint (P.anchor (P.facetOf x.face.2)) x.toggleSet := by
  rw [Finset.disjoint_left]
  intro v hva hvt
  rcases Finset.mem_union.mp hvt with hI | hJ
  · exact (Finset.mem_sdiff.mp hI).2 hva
  · exact (Finset.mem_sdiff.mp (x.remarkable_subset hJ)).2 ((P.facetOf_spec x.face.2).2.1 hva)

/-- The least-vertex toggle involution `ι₃ : DecoratedFace P → DecoratedFace P`: when
`I ∪ J = (G \ anchor F) ∪ J` is nonempty, moves its minimum vertex `v*` between `I` and `J`. -/
noncomputable def iota3 {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {P : ComplexPartition K d}
    (x : DecoratedFace P) : DecoratedFace P :=
  if hne : x.toggleSet.Nonempty then
    let v := x.toggleSet.min' hne
    let F := P.facetOf x.face.2
    have hF_spec := P.facetOf_spec x.face.2
    have hv_mem : v ∈ x.toggleSet := Finset.min'_mem _ hne
    have hv_F : v ∈ F := toggleSet_subset_facet x hv_mem
    let G' := if v ∈ x.remarkable then insert v x.face.1 else x.face.1.erase v
    let J' := if v ∈ x.remarkable then x.remarkable.erase v else insert v x.remarkable
    have ha_G' : P.anchor F ⊆ G' := by
      intro u hu
      dsimp only [G']
      split_ifs with hvJ
      · exact Finset.mem_insert_of_mem (hF_spec.2.1 hu)
      · refine Finset.mem_erase.mpr ⟨?_, hF_spec.2.1 hu⟩
        rintro rfl
        exact Finset.disjoint_left.mp (disjoint_anchor_toggleSet x) hu hv_mem
    have hG'_F : G' ⊆ F := by
      dsimp only [G']
      split_ifs with hvJ
      · exact Finset.insert_subset hv_F hF_spec.2.2
      · exact (Finset.erase_subset _ _).trans hF_spec.2.2
    have haug' : IsAugFace K G' := P.isAugFace_of_between hF_spec.1 hG'_F
    have hF'_eq : P.facetOf haug' = F := P.facetOf_eq_of_between hF_spec.1 ha_G' hG'_F
    { face := ⟨G', haug'⟩
      remarkable := J'
      remarkable_subset := by
        rw [hF'_eq]
        intro u hu
        dsimp only [G', J'] at hu ⊢
        split_ifs at hu ⊢ with hvJ
        · rcases Finset.mem_erase.mp hu with ⟨huv, huJ⟩
          have huFG := x.remarkable_subset huJ
          rw [Finset.mem_sdiff] at huFG ⊢
          exact ⟨huFG.1, fun hu_ins ↦
            (Finset.mem_insert.mp hu_ins).elim huv huFG.2⟩
        · rcases Finset.mem_insert.mp hu with rfl | huJ
          · exact Finset.mem_sdiff.mpr ⟨hv_F, Finset.notMem_erase _ _⟩
          · have huFG := x.remarkable_subset huJ
            rw [Finset.mem_sdiff] at huFG ⊢
            exact ⟨huFG.1, fun hu_er ↦ huFG.2 (Finset.mem_of_mem_erase hu_er)⟩ }
  else
    x

private lemma iota3_toggleSet_eq {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {P : ComplexPartition K d}
    (x : DecoratedFace P) :
    (iota3 x).toggleSet = x.toggleSet := by
  by_cases hne : x.toggleSet.Nonempty
  · dsimp only [iota3]
    rw [dite_eq_left hne]
    set v := x.toggleSet.min' hne
    set F := P.facetOf x.face.2
    have hF_spec := P.facetOf_spec x.face.2
    have hv_mem : v ∈ x.toggleSet := Finset.min'_mem _ hne
    have hv_F : v ∈ F := toggleSet_subset_facet x hv_mem
    have ha_G' : P.anchor F ⊆
        (if v ∈ x.remarkable then insert v x.face.1 else x.face.1.erase v) := by
      intro u hu
      split_ifs with hvJ
      · exact Finset.mem_insert_of_mem (hF_spec.2.1 hu)
      · refine Finset.mem_erase.mpr ⟨?_, hF_spec.2.1 hu⟩
        rintro rfl
        exact Finset.disjoint_left.mp (disjoint_anchor_toggleSet x) hu hv_mem
    have hG'_F :
        (if v ∈ x.remarkable then insert v x.face.1 else x.face.1.erase v) ⊆ F := by
      split_ifs with hvJ
      · exact Finset.insert_subset hv_F hF_spec.2.2
      · exact (Finset.erase_subset _ _).trans hF_spec.2.2
    have hF'_eq : P.facetOf (P.isAugFace_of_between hF_spec.1 hG'_F) = F :=
      P.facetOf_eq_of_between hF_spec.1 ha_G' hG'_F
    change ((if v ∈ x.remarkable then insert v x.face.1 else x.face.1.erase v) \
        P.anchor (P.facetOf (P.isAugFace_of_between hF_spec.1 hG'_F))) ∪
      (if v ∈ x.remarkable then x.remarkable.erase v else insert v x.remarkable) = x.toggleSet
    rw [hF'_eq]
    dsimp only [DecoratedFace.toggleSet]
    have hv_mem' :
        v ∈ x.face.1 ∧ v ∉ P.anchor (P.facetOf x.face.2) ∨ v ∈ x.remarkable := by
      simpa only [DecoratedFace.toggleSet, Finset.mem_union, Finset.mem_sdiff] using hv_mem
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hvJ : v ∈ x.remarkable
    · rw [ite_eq_left hvJ, ite_eq_left hvJ]
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (⟨rfl | huG, hua⟩ | ⟨_, huJ⟩)
        · exact hv_mem'
        · exact Or.inl ⟨huG, hua⟩
        · exact Or.inr huJ
      · rintro (⟨huG, hua⟩ | huJ)
        · exact Or.inl ⟨Or.inr huG, hua⟩
        · by_cases huv : u = v
          · subst huv
            exact Or.inl ⟨Or.inl rfl,
              fun hva ↦ Finset.disjoint_left.mp (disjoint_anchor_toggleSet x) hva hv_mem⟩
          · exact Or.inr ⟨huv, huJ⟩
    · rw [ite_eq_right hvJ, ite_eq_right hvJ]
      have hvG : v ∈ x.face.1 := by
        rcases Finset.mem_union.mp hv_mem with hI | hJ
        · exact (Finset.mem_sdiff.mp hI).1
        · exact absurd hJ hvJ
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro (⟨⟨_, huG⟩, hua⟩ | rfl | huJ)
        · exact Or.inl ⟨huG, hua⟩
        · exact hv_mem'
        · exact Or.inr huJ
      · rintro (⟨huG, hua⟩ | huJ)
        · by_cases huv : u = v
          · subst huv
            exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨⟨huv, huG⟩, hua⟩
        · exact Or.inr (Or.inr huJ)
  · dsimp only [iota3]
    rw [dite_eq_right hne]

/-- `iota3` is an involution (`ι₃ (ι₃ x) = x`). -/
theorem iota3_involutive {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d) :
    Function.Involutive (iota3 (P := P)) := by
  intro x
  have hts : (iota3 x).toggleSet = x.toggleSet := iota3_toggleSet_eq x
  by_cases hne : x.toggleSet.Nonempty
  · have hne' : (iota3 x).toggleSet.Nonempty := hts ▸ hne
    have hv_eq : (iota3 x).toggleSet.min' hne' = x.toggleSet.min' hne := by
      simp_rw [hts]
    set y := iota3 x
    apply DecoratedFace.ext
    · apply Subtype.ext
      dsimp only [iota3]
      rw [dite_eq_left hne']
      dsimp only
      rw [hv_eq]
      set v := x.toggleSet.min' hne
      by_cases hvJ : v ∈ x.remarkable
      · have hv_not_J' : v ∉ y.remarkable := by
          dsimp only [y, iota3]
          rw [dite_eq_left hne]
          dsimp only
          rw [ite_eq_left hvJ]
          exact Finset.notMem_erase v _
        have hv_not_G : v ∉ x.face.1 := fun hvG ↦
          (Finset.mem_sdiff.mp (x.remarkable_subset hvJ)).2 hvG
        rw [ite_eq_right hv_not_J']
        dsimp only [y, iota3]
        rw [dite_eq_left hne]
        dsimp only
        rw [ite_eq_left hvJ, Finset.erase_insert hv_not_G]
      · have hv_in_J' : v ∈ y.remarkable := by
          dsimp only [y, iota3]
          rw [dite_eq_left hne]
          dsimp only
          rw [ite_eq_right hvJ]
          exact Finset.mem_insert_self v _
        have hv_in_G : v ∈ x.face.1 := by
          rcases Finset.mem_union.mp (Finset.min'_mem _ hne) with hI | hJ
          · exact (Finset.mem_sdiff.mp hI).1
          · exact absurd hJ hvJ
        rw [ite_eq_left hv_in_J']
        dsimp only [y, iota3]
        rw [dite_eq_left hne]
        dsimp only
        rw [ite_eq_right hvJ, Finset.insert_erase hv_in_G]
    · dsimp only [iota3]
      rw [dite_eq_left hne']
      dsimp only
      rw [hv_eq]
      set v := x.toggleSet.min' hne
      by_cases hvJ : v ∈ x.remarkable
      · have hv_not_J' : v ∉ y.remarkable := by
          dsimp only [y, iota3]
          rw [dite_eq_left hne]
          dsimp only
          rw [ite_eq_left hvJ]
          exact Finset.notMem_erase v _
        rw [ite_eq_right hv_not_J']
        dsimp only [y, iota3]
        rw [dite_eq_left hne]
        dsimp only
        rw [ite_eq_left hvJ, Finset.insert_erase hvJ]
      · have hv_in_J' : v ∈ y.remarkable := by
          dsimp only [y, iota3]
          rw [dite_eq_left hne]
          dsimp only
          rw [ite_eq_right hvJ]
          exact Finset.mem_insert_self v _
        rw [ite_eq_left hv_in_J']
        dsimp only [y, iota3]
        rw [dite_eq_left hne]
        dsimp only
        rw [ite_eq_right hvJ, Finset.erase_insert hvJ]
  · have hfix : iota3 x = x := dite_eq_right hne
    rw [hfix, hfix]

/-- Fixed points of `iota3` are precisely the pure-anchor decorated faces `(anchor F)^∅`. -/
theorem iota3_fixed_iff {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d)
    (x : DecoratedFace P) :
    iota3 x = x ↔ x.face.1 = P.anchor (P.facetOf x.face.2) ∧ x.remarkable = ∅ := by
  constructor
  · intro hfix
    have hnot : ¬ x.toggleSet.Nonempty := by
      intro hne
      set v := x.toggleSet.min' hne
      have hJ_eq := congrArg DecoratedFace.remarkable hfix
      dsimp only [iota3] at hJ_eq
      rw [dite_eq_left hne] at hJ_eq
      dsimp only at hJ_eq
      by_cases hvJ : v ∈ x.remarkable
      · rw [ite_eq_left hvJ] at hJ_eq
        have : v ∈ x.remarkable.erase v := hJ_eq.symm ▸ hvJ
        exact Finset.notMem_erase v _ this
      · rw [ite_eq_right hvJ] at hJ_eq
        have : v ∈ x.remarkable := hJ_eq ▸ Finset.mem_insert_self v _
        exact hvJ this
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    dsimp only [DecoratedFace.toggleSet] at hnot
    rcases Finset.union_eq_empty.mp hnot with ⟨hI, hJ⟩
    rw [Finset.sdiff_eq_empty_iff_subset] at hI
    exact ⟨Finset.Subset.antisymm hI (P.facetOf_spec x.face.2).2.1, hJ⟩
  · rintro ⟨hG, hJ⟩
    have hemp : x.toggleSet = ∅ := by
      have hI : x.face.1 \ P.anchor (P.facetOf x.face.2) = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (le_of_eq hG)
      dsimp only [DecoratedFace.toggleSet]
      rw [hI, hJ, Finset.empty_union]
    dsimp only [iota3]
    exact dite_eq_right (by simp [hemp])

/-- Every non-fixed decorated face has opposite sign under `iota3`. -/
theorem iota3_sign_of_ne {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d)
    (x : DecoratedFace P) (hne_fix : iota3 x ≠ x) :
    (iota3 x).sign = -x.sign := by
  have hne : x.toggleSet.Nonempty := by
    by_contra hemp
    exact hne_fix (dite_eq_right hemp)
  set v := x.toggleSet.min' hne
  have hJ_card : (iota3 x).remarkable.card =
      if v ∈ x.remarkable then x.remarkable.card - 1 else x.remarkable.card + 1 := by
    dsimp only [iota3]
    rw [dite_eq_left hne]
    dsimp only
    split_ifs with hvJ
    · exact Finset.card_erase_of_mem hvJ
    · exact Finset.card_insert_of_notMem hvJ
  dsimp only [DecoratedFace.sign]
  rw [hJ_card]
  split_ifs with hvJ
  · have hpos : 1 ≤ x.remarkable.card := Finset.card_pos.mpr ⟨v, hvJ⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x.remarkable.card ≠ 0)
    rw [hm, Nat.succ_sub_one, pow_succ]
    ring
  · rw [pow_succ]
    ring

private noncomputable def decoratedFaceFixedEquiv {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d) (k : ℕ) :
    {x : DecoratedFace P // iota3 x = x ∧ x.face.1.card + x.remarkable.card = k} ≃
      {F : Finset ι // F ∈ P.facets ∧ (P.anchor F).card = k} where
  toFun x :=
    have hfix := (iota3_fixed_iff P x.1).mp x.2.1
    ⟨P.facetOf x.1.face.2, (P.facetOf_spec x.1.face.2).1, by
      have hcard := x.2.2
      rw [hfix.1, hfix.2, Finset.card_empty, add_zero] at hcard
      exact hcard⟩
  invFun F :=
    have haF := P.anchor_subset F.1 F.2.1
    have haug : IsAugFace K (P.anchor F.1) := P.isAugFace_of_between F.2.1 haF
    have hF_eq : P.facetOf haug = F.1 := P.facetOf_eq_of_between F.2.1 Finset.Subset.rfl haF
    ⟨{ face := ⟨P.anchor F.1, haug⟩
       remarkable := ∅
       remarkable_subset := Finset.empty_subset _ },
     ⟨(iota3_fixed_iff P _).mpr ⟨by
        have h1 : P.facetOf haug = F.1 := hF_eq
        exact (congrArg P.anchor h1).symm, rfl⟩,
      by simp [F.2.2]⟩⟩
  left_inv x := by
    have hfix := (iota3_fixed_iff P x.1).mp x.2.1
    apply Subtype.ext
    apply DecoratedFace.ext
    · exact Subtype.ext hfix.1.symm
    · exact hfix.2.symm
  right_inv F := by
    apply Subtype.ext
    exact P.facetOf_eq_of_between F.2.1 Finset.Subset.rfl (P.anchor_subset F.1 F.2.1)

private lemma iota3_card_add {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d)
    (x : DecoratedFace P) :
    (iota3 x).face.1.card + (iota3 x).remarkable.card =
      x.face.1.card + x.remarkable.card := by
  by_cases hne : x.toggleSet.Nonempty
  · dsimp only [iota3]
    rw [dite_eq_left hne]
    dsimp only
    set v := x.toggleSet.min' hne
    have hv_mem := Finset.min'_mem _ hne
    by_cases hvJ : v ∈ x.remarkable
    · rw [ite_eq_left hvJ, ite_eq_left hvJ]
      have hv_not_G : v ∉ x.face.1 := fun hvG ↦
        (Finset.mem_sdiff.mp (x.remarkable_subset hvJ)).2 hvG
      rw [Finset.card_insert_of_notMem hv_not_G, Finset.card_erase_of_mem hvJ]
      have hpos : 1 ≤ x.remarkable.card := Finset.card_pos.mpr ⟨v, hvJ⟩
      omega
    · rw [ite_eq_right hvJ, ite_eq_right hvJ]
      have hv_in_G : v ∈ x.face.1 := by
        rcases Finset.mem_union.mp hv_mem with hI | hJ
        · exact (Finset.mem_sdiff.mp hI).1
        · exact absurd hJ hvJ
      rw [Finset.card_erase_of_mem hv_in_G, Finset.card_insert_of_notMem hvJ]
      have hpos : 1 ≤ x.face.1.card := Finset.card_pos.mpr ⟨v, hv_in_G⟩
      omega
  · dsimp only [iota3]
    rw [dite_eq_right hne]

/-- **Equation `\eqref{eq:DIEsimp}`**: for any finite pure `(d - 1)`-dimensional simplicial
complex `K` equipped with an interval partition `P : ComplexPartition K d` and any `k ≤ d`, the
`k`-th `h`-number `K.hNumber d k` equals the number of facets `F ∈ P.facets` whose anchor set
`P.anchor F` has cardinality `k`. -/
theorem hNumber_eq_card_anchor {ι : Type*} [Finite ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (P : ComplexPartition K d)
    {k : ℕ} (hkd : k ≤ d) :
    K.hNumber d k = (#{F ∈ P.facets | (P.anchor F).card = k} : ℤ) := by
  classical
  let := Fintype.ofFinite ι
  let Ck := {x : DecoratedFace P // x.face.1.card + x.remarkable.card = k}
  let ι_k : Ck → Ck := fun x ↦ ⟨iota3 x.1, (iota3_card_add P x.1).trans x.2⟩
  have hinv_k : Function.Involutive ι_k := fun x ↦ Subtype.ext (iota3_involutive P x.1)
  have hneg_k : ∀ x : Ck, ι_k x ≠ x → (ι_k x).1.sign = -x.1.sign := fun x hne ↦
    iota3_sign_of_ne P x.1 (fun h ↦ hne (Subtype.ext h))
  have hslice :
      (∑ x : Ck, x.1.sign) = K.hNumber d k := by
    rw [PreAbstractSimplicialComplex.hNumber_eq_sum hkd,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1))
        (g := fun x : Ck ↦ x.1.face.1.card)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : Ck ↦ x.1.face.1.card = i),
          x.1.sign = (-1 : ℤ) ^ (k - i) := fun x hx ↦ by
        dsimp only [DecoratedFace.sign]
        have h1 : x.1.face.1.card = i := (Finset.mem_filter.mp hx).2
        have h2 := x.2
        congr 1
        omega
      let sliceEquiv :
          {x : Ck // x.1.face.1.card = i} ≃ DecoratedFaceCard P k i :=
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.2, by have := x.1.2; omega⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, by omega⟩, y.2.1⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype, Fintype.card_congr sliceEquiv,
        card_decoratedFaceCard P hik hkd]
      push_cast
      ring
    · intro x _
      rw [Finset.mem_range]
      have := x.2
      omega
  have hdie :
      (∑ x : Ck, x.1.sign) = (#{F ∈ P.facets | (P.anchor F).card = k} : ℤ) := by
    rw [die_sum_eq_fixed (fun x : Ck ↦ x.1.sign) ι_k hinv_k hneg_k]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : Ck ↦ ι_k x = x),
        x.1.sign = 1 := fun x hx ↦ by
      have hfix := (iota3_fixed_iff P x.1).mp (congrArg Subtype.val (Finset.mem_filter.mp hx).2)
      simp [DecoratedFace.sign, hfix.2]
    let fixEquiv :
        {x : Ck // ι_k x = x} ≃
          {x : DecoratedFace P // iota3 x = x ∧ x.face.1.card + x.remarkable.card = k} :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨congrArg Subtype.val x.2, x.1.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, Subtype.ext y.2.1⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hset :
        (Finset.univ.filter fun F : Finset ι ↦ F ∈ P.facets ∧ (P.anchor F).card = k) =
          P.facets.filter fun F ↦ (P.anchor F).card = k := by
      ext F
      simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype, Fintype.card_congr fixEquiv,
      Fintype.card_congr (decoratedFaceFixedEquiv P k), Fintype.card_subtype, hset]
  exact hslice.symm.trans hdie

end PartitionableComplex

end Papers.arxiv_2511_19076
