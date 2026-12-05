module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Isabel Cortez, Till Hauser, "A note on
   the structural stability of almost one-to-one maps", arXiv:2509.23015 (v1),
   https://arxiv.org/abs/2509.23015v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.NonemptyCloseds
public import Papers.arxiv_2509_23015.MapProperties
import PaperLib.Topology.Hyperspace.Polish
import Mathlib.Topology.Separation.Regular

/-!
# Vietoris Hyperspace Map Stability

This module formalizes under standard Lean axioms the Vietoris hyperspace results studied by
María Isabel Cortez and Till Hauser in *"A note on the structural stability of almost one-to-one
maps"* (`arXiv:2509.23015v1`). On a compact Hausdorff space `X`, the hyperspace $\mathcal{H}(X)$ of
nonempty closed subsets equipped with the Vietoris topology is canonically modeled by
`TopologicalSpace.NonemptyCompacts X`, and the induced map $\mathcal{H}(\pi)$ of a continuous map
`π : X → Y` is `TopologicalSpace.NonemptyCompacts.map π hπ_cont`.

## Main declarations

* `Papers.arxiv_2509_23015.closedsHomeomorphNonemptyCompacts`: canonical Vietoris homeomorphism
  identifying all nonempty closed subsets of a compact Hausdorff space `X` with
  `TopologicalSpace.NonemptyCompacts X` via carrier equality.
* `Papers.arxiv_2509_23015.nonemptyCloseds_compact_t2_and_metrizable_iff`:
  compactness, Hausdorffness, and metrizability equivalence for the closed-subset Vietoris
  hyperspace.
* `Papers.arxiv_2509_23015.vietorisNonemptyOpenBasis` and
  `Papers.arxiv_2509_23015.isTopologicalBasis_vietorisNonemptyOpenBasis`: the Vietoris basis
  $\langle U_1, \dots, U_n \rangle$ indexed by nonempty tuples (`1 ≤ n`) of nonempty open subsets
  of `X`.
* `Papers.arxiv_2509_23015.surjective_nonemptyCompacts_map` and
  `Papers.arxiv_2509_23015.surjective_nonemptyCompacts_map_iff`: surjectivity of the induced
  hyperspace map $\mathcal{H}(\pi)$.
* `Papers.arxiv_2509_23015.isOpenMap_of_nonemptyCompacts_map` and
  `Papers.arxiv_2509_23015.isOpenMap_nonemptyCompacts_map_iff`: two-way stability of open maps
  under $\mathcal{H}$ ($\mathcal{H}_o$).
* `Papers.arxiv_2509_23015.isSemiOpenMap_of_nonemptyCompacts_map` and
  `Papers.arxiv_2509_23015.isSemiOpenMap_nonemptyCompacts_map_iff`: dense-finite-subset descent
  ($\mathcal{H}_s^\Rightarrow$) and full equivalence of semi-openness under $\mathcal{H}$
  ($\mathcal{H}_s$).
* `Papers.arxiv_2509_23015.isIrreducibleMap_nonemptyCompacts_map_iff`: two-way stability of
  irreducibility under $\mathcal{H}$ ($\mathcal{H}_i$).
* `Papers.arxiv_2509_23015.isAlmostOneToOne_nonemptyCompacts_map` and
  `Papers.arxiv_2509_23015.isAlmostOneToOne_nonemptyCompacts_map_iff_of_metrizable`: lifting of
  almost one-to-one maps to $\mathcal{H}(\pi)$ ($\mathcal{H}_a^\Leftarrow$) and full equivalence on
  compact metrizable domains ($\mathcal{H}_a^m$).
* `Papers.arxiv_2509_23015.hyperspace_stability_properties`: combined summary of the Vietoris
  hyperspace stability laws for continuous surjections between compact Hausdorff spaces.

## Source correspondence

* Section 1 (`main.tex`, lines 83–98): closed-subset hyperspace identification
  (`closedsHomeomorphNonemptyCompacts`), compactness, Hausdorffness, and metrizability
  (`nonemptyCloseds_compact_t2_and_metrizable_iff`), nonempty-open-tuple Vietoris basis
  (`vietorisBasic_nonempty_iff`, `vietorisNonemptyOpenBasis`,
  `isTopologicalBasis_vietorisNonemptyOpenBasis`), and surjectivity of $\mathcal{H}(\pi)$
  (`surjective_nonemptyCompacts_map`, `surjective_nonemptyCompacts_map_iff`).
* Section 1 (`main.tex`, lines 102–138): openness equivalence ($\mathcal{H}_o$,
  `isOpenMap_of_nonemptyCompacts_map`, `isOpenMap_nonemptyCompacts_map_iff`), semi-openness
  equivalence ($\mathcal{H}_s$, `isSemiOpenMap_nonemptyCompacts_map_iff`), irreducibility
  equivalence ($\mathcal{H}_i$, `isIrreducibleMap_nonemptyCompacts_map_iff`), metrizable almost
  one-to-one equivalence ($\mathcal{H}_a^m$,
  `isAlmostOneToOne_nonemptyCompacts_map_iff_of_metrizable`), and combined summary
  (`hyperspace_stability_properties`).
* Section 2 (`sec:proofMainThm`, `main.tex`, lines 229–243): preservation of
  almost one-to-one maps under $\mathcal{H}$ ($\mathcal{H}_a^\Leftarrow$,
  `mem_injectivityPoints_nonemptyCompacts_map_of_subset`, `isAlmostOneToOne_nonemptyCompacts_map`).
* Section 3 (`sec:alternativeProof`, `main.tex`, lines 252–269): alternative proof of semi-open
  descent ($\mathcal{H}_s^\Rightarrow$, `isSemiOpenMap_of_nonemptyCompacts_map`) via density of
  finite subsets of dense sets.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23015

open scoped Topology

/-! ### Closed-Subset Identification, Vietoris Nonempty-Open Basis, and Surjectivity -/

section HyperspaceFoundations

/-- On a compact Hausdorff space `X`, the Vietoris hyperspace of all nonempty closed subsets of `X`
is canonically homeomorphic via carrier equality to `TopologicalSpace.NonemptyCompacts X`. -/
def closedsHomeomorphNonemptyCompacts {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] :
    TopologicalSpace.NonemptyCloseds.VietorisSubspace
      (Set.univ : Set (TopologicalSpace.NonemptyCloseds X)) ≃ₜ
      TopologicalSpace.NonemptyCompacts X where
  toFun A := ⟨⟨(A : Set X), by exact A.val.isClosed.isCompact⟩, by exact A.val.nonempty⟩
  invFun K := ⟨TopologicalSpace.NonemptyCloseds.ofNonemptyCompacts K, by exact Set.mem_univ _⟩
  left_inv := by
    intro A
    exact TopologicalSpace.NonemptyCloseds.VietorisSubspace.ext rfl
  right_inv := by
    intro K
    exact TopologicalSpace.NonemptyCompacts.ext rfl
  continuous_toFun := by
    let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
    rw [TopologicalSpace.NonemptyCompacts.isEmbedding_coe.isInducing.continuous_iff]
    exact continuous_induced_dom
  continuous_invFun := by
    let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
    rw [continuous_induced_rng]
    exact TopologicalSpace.NonemptyCompacts.continuous_coe

@[simp, grind =]
theorem coe_closedsHomeomorphNonemptyCompacts {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X]
    (A : TopologicalSpace.NonemptyCloseds.VietorisSubspace
      (Set.univ : Set (TopologicalSpace.NonemptyCloseds X))) :
    ((closedsHomeomorphNonemptyCompacts A : TopologicalSpace.NonemptyCompacts X) : Set X) = A :=
  rfl

@[simp, grind =]
theorem coe_closedsHomeomorphNonemptyCompacts_symm {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (K : TopologicalSpace.NonemptyCompacts X) :
    ((closedsHomeomorphNonemptyCompacts.symm K :
      TopologicalSpace.NonemptyCloseds.VietorisSubspace
        (Set.univ : Set (TopologicalSpace.NonemptyCloseds X))) : Set X) = K :=
  rfl

/-- For a compact Hausdorff space `X`, the Vietoris hyperspace of all nonempty closed subsets of
`X` is compact Hausdorff and is metrizable if and only if `X` is metrizable. -/
theorem nonemptyCloseds_compact_t2_and_metrizable_iff (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    CompactSpace (TopologicalSpace.NonemptyCloseds.VietorisSubspace
        (Set.univ : Set (TopologicalSpace.NonemptyCloseds X))) ∧
      T2Space (TopologicalSpace.NonemptyCloseds.VietorisSubspace
        (Set.univ : Set (TopologicalSpace.NonemptyCloseds X))) ∧
      (TopologicalSpace.MetrizableSpace (TopologicalSpace.NonemptyCloseds.VietorisSubspace
        (Set.univ : Set (TopologicalSpace.NonemptyCloseds X))) ↔
          TopologicalSpace.MetrizableSpace X) := by
  let e := closedsHomeomorphNonemptyCompacts (X := X)
  have hcomp : CompactSpace (TopologicalSpace.NonemptyCloseds.VietorisSubspace
      (Set.univ : Set (TopologicalSpace.NonemptyCloseds X))) :=
    e.symm.surjective.compactSpace e.symm.continuous
  have ht2 : T2Space (TopologicalSpace.NonemptyCloseds.VietorisSubspace
      (Set.univ : Set (TopologicalSpace.NonemptyCloseds X))) :=
    e.isEmbedding.t2Space
  refine ⟨hcomp, ht2, ?_⟩
  rw [← TopologicalSpace.NonemptyCompacts.metrizableSpace_iff (X := X)]
  exact ⟨fun _ ↦ e.symm.isEmbedding.metrizableSpace, fun _ ↦ e.isEmbedding.metrizableSpace⟩

/-- A basic Vietoris set `TopologicalSpace.NonemptyCompacts.vietorisBasic U` (`U : Fin n → Set X`)
is nonempty if and only if `1 ≤ n` and every `U i` is nonempty. -/
theorem vietorisBasic_nonempty_iff {X : Type*} [TopologicalSpace X] {n : ℕ} {U : Fin n → Set X} :
    (TopologicalSpace.NonemptyCompacts.vietorisBasic U).Nonempty ↔
      1 ≤ n ∧ ∀ i, (U i).Nonempty := by
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun ⟨hn, hU⟩ ↦ ?_⟩
  · rw [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff] at hK
    refine ⟨?_, fun i ↦ (hK.2 i).mono Set.inter_subset_right⟩
    obtain ⟨x, hx⟩ := K.nonempty
    obtain ⟨i, -⟩ := Set.mem_iUnion.mp (hK.1 hx)
    exact Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
  · choose x hx using hU
    have hne : (Set.range x).Nonempty := ⟨x ⟨0, hn⟩, Set.mem_range_self _⟩
    refine ⟨⟨⟨Set.range x, (Set.finite_range x).isCompact⟩, hne⟩, ?_⟩
    rw [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff]
    refine ⟨?_, fun i ↦ ⟨x i, Set.mem_range_self i, hx i⟩⟩
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion_of_mem i (hx i)

/-- The Vietoris basis on `TopologicalSpace.NonemptyCompacts X` consisting of basic open sets
$\langle U_1, \dots, U_n \rangle$ with `1 ≤ n` and each `U i` open and nonempty in `X`. -/
def vietorisNonemptyOpenBasis (X : Type*) [TopologicalSpace X] :
    Set (Set (TopologicalSpace.NonemptyCompacts X)) :=
  {B | ∃ (n : ℕ) (_ : 1 ≤ n) (U : Fin n → Set X),
    (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧
      B = TopologicalSpace.NonemptyCompacts.vietorisBasic U}

/-- Definitional unfolding of `vietorisNonemptyOpenBasis`. -/
theorem vietorisNonemptyOpenBasis_def (X : Type*) [TopologicalSpace X] :
    vietorisNonemptyOpenBasis X =
      {B | ∃ (n : ℕ) (_ : 1 ≤ n) (U : Fin n → Set X),
        (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧
          B = TopologicalSpace.NonemptyCompacts.vietorisBasic U} :=
  rfl

@[simp, grind =]
theorem mem_vietorisNonemptyOpenBasis_iff {X : Type*} [TopologicalSpace X]
    {B : Set (TopologicalSpace.NonemptyCompacts X)} :
    B ∈ vietorisNonemptyOpenBasis X ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (U : Fin n → Set X),
        (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧
          B = TopologicalSpace.NonemptyCompacts.vietorisBasic U :=
  Iff.rfl

/-- `vietorisNonemptyOpenBasis X` forms a topological basis for the Vietoris topology on
`TopologicalSpace.NonemptyCompacts X`. -/
theorem isTopologicalBasis_vietorisNonemptyOpenBasis {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.IsTopologicalBasis (vietorisNonemptyOpenBasis X) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by
      rintro _ ⟨_, _, U, hU, rfl⟩
      exact TopologicalSpace.NonemptyCompacts.isOpen_vietorisBasic fun i ↦ (hU i).1)
    fun K W hKW hW ↦ ?_
  obtain ⟨_, ⟨n, hn, U, hU_open, rfl⟩, hKU, hUW⟩ :=
    TopologicalSpace.NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis
      |>.exists_subset_of_mem_open hKW hW
  have hU_ne : ∀ i, (U i).Nonempty := (vietorisBasic_nonempty_iff.mp ⟨K, hKU⟩).2
  exact ⟨TopologicalSpace.NonemptyCompacts.vietorisBasic U,
    ⟨n, hn, U, fun i ↦ ⟨hU_open i, hU_ne i⟩, rfl⟩, hKU, hUW⟩

/-- If the induced hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is surjective,
then `π` is surjective. -/
theorem surjective_of_nonemptyCompacts_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ_cont : Continuous π)
    (h : Function.Surjective (TopologicalSpace.NonemptyCompacts.map π hπ_cont)) :
    Function.Surjective π := by
  intro y
  obtain ⟨K, hKy⟩ := h {y}
  obtain ⟨x, hxK⟩ := K.nonempty
  refine ⟨x, ?_⟩
  have hmem : π x ∈ (TopologicalSpace.NonemptyCompacts.map π hπ_cont K : Set Y) :=
    Set.mem_image_of_mem π hxK
  rw [hKy] at hmem
  exact hmem

/-- A continuous surjection `π : X → Y` from a compact space `X` onto a Hausdorff space `Y` induces
a surjective map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` on nonempty compact
hyperspaces. -/
theorem surjective_nonemptyCompacts_map {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) :
    Function.Surjective (TopologicalSpace.NonemptyCompacts.map π hπ_cont) := by
  intro L
  have hK_comp : IsCompact (π ⁻¹' (L : Set Y)) :=
    (L.isCompact.isClosed.preimage hπ_cont).isCompact
  obtain ⟨y, hyL⟩ := L.nonempty
  obtain ⟨x, rfl⟩ := hπ_surj y
  refine ⟨⟨⟨π ⁻¹' (L : Set Y), hK_comp⟩, ⟨x, hyL⟩⟩,
    TopologicalSpace.NonemptyCompacts.ext ?_⟩
  exact hπ_surj.image_preimage (L : Set Y)

/-- For a continuous map `π : X → Y` from a compact space `X` to a Hausdorff space `Y`, the induced
hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is surjective if and only if `π`
is surjective. -/
theorem surjective_nonemptyCompacts_map_iff {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπ_cont : Continuous π) :
    Function.Surjective (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔
      Function.Surjective π :=
  ⟨surjective_of_nonemptyCompacts_map hπ_cont, surjective_nonemptyCompacts_map hπ_cont⟩

private lemma dense_finite_subsets_of_dense {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : Dense D) :
    Dense {K : TopologicalSpace.NonemptyCompacts X | (K : Set X).Finite ∧ (K : Set X) ⊆ D} := by
  rw [dense_iff_closure_eq, TopologicalSpace.NonemptyCompacts.closure_finite_subsets,
    hD.closure_eq]
  exact Set.eq_univ_iff_forall.mpr fun K ↦ Set.subset_univ (K : Set X)

end HyperspaceFoundations

/-! ### Openness Stability Under the Vietoris Hyperspace Functor -/

section OpennessStability

private lemma preimage_singleton_image_vietorisUpper {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} (hπ_cont : Continuous π) (U : Set X) :
    ({·} : Y → TopologicalSpace.NonemptyCompacts Y) ⁻¹'
      (TopologicalSpace.NonemptyCompacts.map π hπ_cont ''
        TopologicalSpace.NonemptyCompacts.vietorisUpper U) = π '' U := by
  ext y
  simp only [Set.mem_preimage, Set.mem_image,
    TopologicalSpace.NonemptyCompacts.mem_vietorisUpper_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hKU, hKy⟩
    obtain ⟨x, hxK⟩ := K.nonempty
    refine ⟨x, hKU hxK, ?_⟩
    have hmem : π x ∈ (TopologicalSpace.NonemptyCompacts.map π hπ_cont K : Set Y) :=
      Set.mem_image_of_mem π hxK
    rw [hKy] at hmem
    exact hmem
  · rintro ⟨x, hxU, rfl⟩
    exact ⟨{x}, by simp [hxU], TopologicalSpace.NonemptyCompacts.map_singleton hπ_cont x⟩

/-- If the induced Vietoris hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is an
open map, then `π` is an open map. -/
theorem isOpenMap_of_nonemptyCompacts_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ_cont : Continuous π)
    (h : IsOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont)) :
    IsOpenMap π := by
  intro U hU
  rw [← preimage_singleton_image_vietorisUpper hπ_cont U]
  exact (h _ (TopologicalSpace.NonemptyCompacts.isOpen_vietorisUpper hU)).preimage
    TopologicalSpace.NonemptyCompacts.continuous_singleton

/-- If `π : X → Y` is a continuous open map from a compact Hausdorff space `X` into a Hausdorff
space `Y`, then `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is an open map. -/
theorem isOpenMap_nonemptyCompacts_map_of_isOpenMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπ_cont : Continuous π)
    (hπ_open : IsOpenMap π) :
    IsOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) := by
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨K, hKW, rfl⟩
  obtain ⟨_, ⟨k, hk, U, hU_open, rfl⟩, hKU, hUW⟩ :=
    TopologicalSpace.NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis
      |>.exists_subset_of_mem_open hKW hW
  let V : Fin k → Set Y := fun i ↦ π '' U i
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦ hπ_open (U i) (hU_open i)
  refine ⟨TopologicalSpace.NonemptyCompacts.vietorisBasic V, ?_,
    TopologicalSpace.NonemptyCompacts.isOpen_vietorisBasic hV_open, ?_⟩
  · intro B hB
    rw [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff] at hB
    have hb_nhds : ∀ b : (B : Set Y),
        ∃ (i : Fin k) (W₀ : Set X), IsOpen W₀ ∧ b.1 ∈ π '' W₀ ∧ closure W₀ ⊆ U i := by
      intro b
      obtain ⟨i, x, hxU, hπx⟩ := Set.mem_iUnion.mp (hB.1 b.2)
      obtain ⟨W₀, ⟨hxW₀, hW₀_open⟩, hW₀_sub⟩ :=
        (hasBasis_opens_closure x).mem_iff.mp ((hU_open i).mem_nhds hxU)
      exact ⟨i, W₀, hW₀_open, ⟨x, hxW₀, hπx⟩, hW₀_sub⟩
    choose idx W₀ hW₀_open hb_mem hW₀_sub using hb_nhds
    have hB_cover : (B : Set Y) ⊆ ⋃ b : (B : Set Y), π '' W₀ b := fun y hy ↦
      Set.mem_iUnion_of_mem ⟨y, hy⟩ (hb_mem ⟨y, hy⟩)
    obtain ⟨F, hF_cover⟩ :=
      B.isCompact.elim_finite_subcover (fun b : (B : Set Y) ↦ π '' W₀ b)
        (fun b ↦ hπ_open (W₀ b) (hW₀_open b)) hB_cover
    have hz_ex : ∀ j : Fin k, ∃ z : X, z ∈ U j ∧ π z ∈ (B : Set Y) := fun j ↦ by
      obtain ⟨_, hyB, z, hzU, rfl⟩ := hB.2 j
      exact ⟨z, hzU, hyB⟩
    choose z hzU hzB using hz_ex
    let A_set : Set X := (π ⁻¹' (B : Set Y) ∩ ⋃ b ∈ F, closure (W₀ b)) ∪ Set.range z
    have hA_closed : IsClosed A_set :=
      ((B.isCompact.isClosed.preimage hπ_cont).inter
        (F.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)).union
        (Set.finite_range z).isClosed
    have hA_ne : A_set.Nonempty := ⟨z ⟨0, hk⟩, Or.inr (Set.mem_range_self _)⟩
    let A : TopologicalSpace.NonemptyCompacts X := ⟨⟨A_set, hA_closed.isCompact⟩, hA_ne⟩
    have hAU : A ∈ TopologicalSpace.NonemptyCompacts.vietorisBasic U := by
      rw [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff]
      refine ⟨?_, fun j ↦ ⟨z j, Or.inr (Set.mem_range_self j), hzU j⟩⟩
      rintro x (⟨_, hxF⟩ | ⟨j, rfl⟩)
      · simp only [Set.mem_iUnion, exists_prop] at hxF
        obtain ⟨b, _, hxb⟩ := hxF
        exact Set.mem_iUnion_of_mem (idx b) (hW₀_sub b hxb)
      · exact Set.mem_iUnion_of_mem j (hzU j)
    refine ⟨A, hUW hAU, TopologicalSpace.NonemptyCompacts.ext ?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨x, (⟨hxB, _⟩ | ⟨j, rfl⟩), rfl⟩
      · exact hxB
      · exact hzB j
    · intro y hy
      have hyF := hF_cover hy
      simp only [Set.mem_iUnion, exists_prop] at hyF
      obtain ⟨b, hbF, x, hxW₀, rfl⟩ := hyF
      refine ⟨x, Or.inl ⟨hy, ?_⟩, rfl⟩
      exact Set.mem_biUnion hbF (subset_closure hxW₀)
  · rw [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff] at hKU ⊢
    refine ⟨?_, fun i ↦ ?_⟩
    · rintro _ ⟨x, hxK, rfl⟩
      obtain ⟨i, hxUi⟩ := Set.mem_iUnion.mp (hKU.1 hxK)
      exact Set.mem_iUnion_of_mem i (Set.mem_image_of_mem π hxUi)
    · obtain ⟨x, hxK, hxUi⟩ := hKU.2 i
      exact ⟨π x, Set.mem_image_of_mem π hxK, Set.mem_image_of_mem π hxUi⟩

/-- For a continuous map `π : X → Y` from a compact Hausdorff space `X` to a Hausdorff space `Y`,
the induced Vietoris hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is open if
and only if `π` is open. -/
theorem isOpenMap_nonemptyCompacts_map_iff {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπ_cont : Continuous π) :
    IsOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔ IsOpenMap π :=
  ⟨isOpenMap_of_nonemptyCompacts_map hπ_cont, isOpenMap_nonemptyCompacts_map_of_isOpenMap hπ_cont⟩

end OpennessStability

/-! ### Semi-Openness Stability Under the Vietoris Hyperspace Functor -/

section SemiOpennessStability

/-- If the induced Vietoris hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is
semi-open, then `π` is semi-open. -/
theorem isSemiOpenMap_of_nonemptyCompacts_map {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} (hπ_cont : Continuous π)
    (h : IsSemiOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont)) :
    IsSemiOpenMap π := by
  rw [isSemiOpenMap_iff_forall_dense_preimage] at h ⊢
  intro D hD
  let FD : Set (TopologicalSpace.NonemptyCompacts Y) :=
    {L : TopologicalSpace.NonemptyCompacts Y | (L : Set Y).Finite ∧ (L : Set Y) ⊆ D}
  have hFD_dense : Dense FD := dense_finite_subsets_of_dense hD
  have hpre_dense : Dense (TopologicalSpace.NonemptyCompacts.map π hπ_cont ⁻¹' FD) :=
    h FD hFD_dense
  let C : Set (TopologicalSpace.NonemptyCompacts X) :=
    {K : TopologicalSpace.NonemptyCompacts X | (K : Set X) ⊆ closure (π ⁻¹' D)}
  have hC_closed : IsClosed C :=
    TopologicalSpace.NonemptyCompacts.isClosed_subsets_of_isClosed isClosed_closure
  have hsub : TopologicalSpace.NonemptyCompacts.map π hπ_cont ⁻¹' FD ⊆ C := by
    intro K hK
    have himg : π '' (K : Set X) ⊆ D := hK.2
    exact (Set.image_subset_iff.mp himg).trans subset_closure
  have hC_univ : C = Set.univ :=
    Set.eq_univ_of_univ_subset <|
      hpre_dense.closure_eq ▸ closure_minimal hsub hC_closed
  intro x
  have hxC : ({x} : TopologicalSpace.NonemptyCompacts X) ∈ C :=
    hC_univ ▸ Set.mem_univ _
  exact Set.singleton_subset_iff.mp hxC

/-- If `π : X → Y` is a continuous semi-open map from a compact Hausdorff space `X` into a
Hausdorff space `Y`, then `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is semi-open. -/
theorem isSemiOpenMap_nonemptyCompacts_map_of_isSemiOpenMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπ_cont : Continuous π)
    (hπ_semi : IsSemiOpenMap π) :
    IsSemiOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) := by
  rw [isSemiOpenMap_iff]
  intro 𝒲 h𝒲_open ⟨K₀, hK₀⟩
  obtain ⟨_, ⟨k, hk, U, hU_open, rfl⟩, hK₀U, hU𝒲⟩ :=
    TopologicalSpace.NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis
      |>.exists_subset_of_mem_open hK₀ h𝒲_open
  rw [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff] at hK₀U
  have hW_ex : ∀ i : Fin k, ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ closure W ⊆ U i := fun i ↦ by
    obtain ⟨x, _, hxU⟩ := hK₀U.2 i
    obtain ⟨W, ⟨hxW, hW_open⟩, hW_sub⟩ :=
      (hasBasis_opens_closure x).mem_iff.mp ((hU_open i).mem_nhds hxU)
    exact ⟨W, hW_open, ⟨x, hxW⟩, hW_sub⟩
  choose W hW_open hW_ne hW_sub using hW_ex
  let V : Fin k → Set Y := fun i ↦ interior (π '' W i)
  have hV_open : ∀ i, IsOpen (V i) := fun _ ↦ isOpen_interior
  have hV_ne : ∀ i, (V i).Nonempty := fun i ↦
    isSemiOpenMap_iff.mp hπ_semi (W i) (hW_open i) (hW_ne i)
  have h𝒪_open : IsOpen (TopologicalSpace.NonemptyCompacts.vietorisBasic V) :=
    TopologicalSpace.NonemptyCompacts.isOpen_vietorisBasic hV_open
  have h𝒪_ne : (TopologicalSpace.NonemptyCompacts.vietorisBasic V).Nonempty :=
    vietorisBasic_nonempty_iff.mpr ⟨hk, hV_ne⟩
  have h𝒪_sub :
      TopologicalSpace.NonemptyCompacts.vietorisBasic V ⊆
        TopologicalSpace.NonemptyCompacts.map π hπ_cont '' 𝒲 := by
    intro B hB
    rw [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff] at hB
    let A_set : Set X := π ⁻¹' (B : Set Y) ∩ ⋃ i : Fin k, closure (W i)
    have hA_closed : IsClosed A_set :=
      (B.isCompact.isClosed.preimage hπ_cont).inter
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    have hA_hit : ∀ i : Fin k, (A_set ∩ U i).Nonempty := fun i ↦ by
      obtain ⟨y, hyB, hyVi⟩ := hB.2 i
      obtain ⟨x, hxWi, rfl⟩ := interior_subset hyVi
      have hx_cl : x ∈ closure (W i) := subset_closure hxWi
      exact ⟨x, ⟨hyB, Set.mem_iUnion_of_mem i hx_cl⟩, hW_sub i hx_cl⟩
    have hA_ne : A_set.Nonempty := (hA_hit ⟨0, hk⟩).mono Set.inter_subset_left
    let A : TopologicalSpace.NonemptyCompacts X := ⟨⟨A_set, hA_closed.isCompact⟩, hA_ne⟩
    have hAU : A ∈ TopologicalSpace.NonemptyCompacts.vietorisBasic U := by
      rw [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff]
      refine ⟨?_, hA_hit⟩
      rintro x ⟨_, hx_un⟩
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_un
      exact Set.mem_iUnion_of_mem i (hW_sub i hxi)
    refine ⟨A, hU𝒲 hAU, TopologicalSpace.NonemptyCompacts.ext ?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨x, ⟨hxB, _⟩, rfl⟩
      exact hxB
    · intro y hyB
      obtain ⟨i, hyVi⟩ := Set.mem_iUnion.mp (hB.1 hyB)
      obtain ⟨x, hxWi, rfl⟩ := interior_subset hyVi
      exact ⟨x, ⟨hyB, Set.mem_iUnion_of_mem i (subset_closure hxWi)⟩, rfl⟩
  exact h𝒪_ne.mono (interior_maximal h𝒪_sub h𝒪_open)

/-- For a continuous map `π : X → Y` from a compact Hausdorff space `X` to a Hausdorff space `Y`,
the induced Vietoris hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is semi-open
if and only if `π` is semi-open. -/
theorem isSemiOpenMap_nonemptyCompacts_map_iff {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπ_cont : Continuous π) :
    IsSemiOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔ IsSemiOpenMap π :=
  ⟨isSemiOpenMap_of_nonemptyCompacts_map hπ_cont,
    isSemiOpenMap_nonemptyCompacts_map_of_isSemiOpenMap hπ_cont⟩

end SemiOpennessStability

/-! ### Irreducibility and Almost One-to-One Stability Under the Hyperspace Functor -/

section IrreducibleAndAlmostOneToOne

/-- If `π : X → Y` is continuous from a compact space `X` to a Hausdorff space `Y` and
`TopologicalSpace.NonemptyCompacts.map π hπ_cont` is irreducible, then `π` is irreducible. -/
theorem isIrreducibleMap_of_nonemptyCompacts_map {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π)
    (h : TopologicalSpace.IsIrreducibleMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont)) :
    TopologicalSpace.IsIrreducibleMap π := by
  have hπ_surj : Function.Surjective π := surjective_of_nonemptyCompacts_map hπ_cont h.surjective
  rw [TopologicalSpace.isIrreducibleMap_iff]
  refine ⟨hπ_cont, hπ_surj, fun A hA_closed hπA ↦ ?_⟩
  let 𝒜 : Set (TopologicalSpace.NonemptyCompacts X) :=
    {K : TopologicalSpace.NonemptyCompacts X | (K : Set X) ⊆ A}
  have h𝒜_closed : IsClosed 𝒜 :=
    TopologicalSpace.NonemptyCompacts.isClosed_subsets_of_isClosed hA_closed
  have h𝒜_img : TopologicalSpace.NonemptyCompacts.map π hπ_cont '' 𝒜 = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun L ↦ ?_
    let K_set : Set X := A ∩ π ⁻¹' (L : Set Y)
    have hK_closed : IsClosed K_set :=
      hA_closed.inter (L.isCompact.isClosed.preimage hπ_cont)
    have hK_img : π '' K_set = (L : Set Y) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, ⟨_, hxL⟩, rfl⟩
        exact hxL
      · intro y hyL
        have hy_mem : y ∈ π '' A := hπA ▸ Set.mem_univ y
        obtain ⟨x, hxA, rfl⟩ := hy_mem
        exact ⟨x, ⟨hxA, hyL⟩, rfl⟩
    have hK_ne : K_set.Nonempty := (hK_img ▸ L.nonempty).of_image
    let K : TopologicalSpace.NonemptyCompacts X := ⟨⟨K_set, hK_closed.isCompact⟩, hK_ne⟩
    exact ⟨K, Set.inter_subset_left, TopologicalSpace.NonemptyCompacts.ext hK_img⟩
  have h𝒜_univ : 𝒜 = Set.univ := h.eq_univ_of_isClosed_of_image_eq_univ h𝒜_closed h𝒜_img
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  have hx𝒜 : ({x} : TopologicalSpace.NonemptyCompacts X) ∈ 𝒜 := h𝒜_univ ▸ Set.mem_univ _
  exact Set.singleton_subset_iff.mp hx𝒜

/-- If `π : X → Y` is an irreducible map from a compact space `X` onto a Hausdorff space `Y`, then
`TopologicalSpace.NonemptyCompacts.map π hπ_cont` is irreducible. -/
theorem isIrreducibleMap_nonemptyCompacts_map_of_isIrreducibleMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ : TopologicalSpace.IsIrreducibleMap π) :
    TopologicalSpace.IsIrreducibleMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) := by
  have hmap_cont : Continuous (TopologicalSpace.NonemptyCompacts.map π hπ_cont) :=
    hπ_cont.nonemptyCompacts_map
  have hmap_surj : Function.Surjective (TopologicalSpace.NonemptyCompacts.map π hπ_cont) :=
    surjective_nonemptyCompacts_map hπ_cont hπ.surjective
  rw [isIrreducibleMap_iff_exists_fiber_subset hmap_cont hmap_surj]
  intro 𝒲 h𝒲_open ⟨K₀, hK₀⟩
  obtain ⟨_, ⟨k, hk, U, hU, rfl⟩, _, hU𝒲⟩ :=
    isTopologicalBasis_vietorisNonemptyOpenBasis.exists_subset_of_mem_open hK₀ h𝒲_open
  have hfib :=
    (isIrreducibleMap_iff_exists_fiber_subset hπ_cont hπ.surjective).mp hπ
  choose y hy using fun i : Fin k ↦ hfib (U i) (hU i).1 (hU i).2
  have hL_ne : (Set.range y).Nonempty := ⟨y ⟨0, hk⟩, Set.mem_range_self _⟩
  let L : TopologicalSpace.NonemptyCompacts Y :=
    ⟨⟨Set.range y, (Set.finite_range y).isCompact⟩, hL_ne⟩
  refine ⟨L, fun K (hKL : TopologicalSpace.NonemptyCompacts.map π hπ_cont K = L) ↦ hU𝒲 ?_⟩
  have himg : π '' (K : Set X) = Set.range y := congr_arg SetLike.coe hKL
  rw [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · intro x hxK
    have hπx : π x ∈ Set.range y := himg ▸ Set.mem_image_of_mem π hxK
    obtain ⟨i, hi⟩ := hπx
    exact Set.mem_iUnion_of_mem i (hy i hi.symm)
  · have hy_mem : y i ∈ π '' (K : Set X) := himg ▸ Set.mem_range_self i
    obtain ⟨x, hxK, hx_eq⟩ := hy_mem
    exact ⟨x, hxK, hy i hx_eq⟩

/-- For a continuous map `π : X → Y` from a compact space `X` to a Hausdorff space `Y`, the induced
Vietoris hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is irreducible if and
only if `π` is irreducible. -/
theorem isIrreducibleMap_nonemptyCompacts_map_iff {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) :
    TopologicalSpace.IsIrreducibleMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔
      TopologicalSpace.IsIrreducibleMap π :=
  ⟨isIrreducibleMap_of_nonemptyCompacts_map hπ_cont,
    isIrreducibleMap_nonemptyCompacts_map_of_isIrreducibleMap hπ_cont⟩

/-- Every nonempty compact subset contained in `injectivityPoints π` is an injectivity point of the
induced hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont`. -/
theorem mem_injectivityPoints_nonemptyCompacts_map_of_subset {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} (hπ_cont : Continuous π)
    {K : TopologicalSpace.NonemptyCompacts X} (hK : (K : Set X) ⊆ injectivityPoints π) :
    K ∈ injectivityPoints (TopologicalSpace.NonemptyCompacts.map π hπ_cont) := by
  rw [mem_injectivityPoints_iff_forall_eq]
  intro A hAK
  have himg : π '' (K : Set X) = π '' (A : Set X) := (congr_arg SetLike.coe hAK).symm
  exact TopologicalSpace.NonemptyCompacts.ext
    (eq_of_image_eq_of_subset_injectivityPoints hK himg).symm

/-- If `π : X → Y` is an almost one-to-one map from a compact space `X` onto a Hausdorff space `Y`,
then the induced Vietoris hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is
almost one-to-one. -/
theorem isAlmostOneToOne_nonemptyCompacts_map {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ : IsAlmostOneToOne π) :
    IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont) := by
  rw [isAlmostOneToOne_iff_of_continuous_surjective hπ_cont.nonemptyCompacts_map
    (surjective_nonemptyCompacts_map hπ_cont hπ.surjective)]
  refine (dense_finite_subsets_of_dense hπ.dense_injectivityPoints).mono ?_
  rintro F ⟨_, hF_sub⟩
  exact mem_injectivityPoints_nonemptyCompacts_map_of_subset hπ_cont hF_sub

/-- For a continuous map `π : X → Y` from a compact metrizable space `X` to a Hausdorff space `Y`,
the induced Vietoris hyperspace map `TopologicalSpace.NonemptyCompacts.map π hπ_cont` is almost
one-to-one if and only if `π` is almost one-to-one. -/
theorem isAlmostOneToOne_nonemptyCompacts_map_iff_of_metrizable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) :
    IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔ IsAlmostOneToOne π := by
  rw [← isIrreducibleMap_iff_isAlmostOneToOne,
    isIrreducibleMap_nonemptyCompacts_map_iff hπ_cont,
    isIrreducibleMap_iff_isAlmostOneToOne]

/-- Combined Vietoris hyperspace stability laws for a continuous surjection `π : X → Y` between
compact Hausdorff spaces:
1. $\mathcal{H}(\pi)$ is a continuous surjection;
2. $\mathcal{H}(\pi)$ is open if and only if `π` is open ($\mathcal{H}_o$);
3. $\mathcal{H}(\pi)$ is semi-open if and only if `π` is semi-open ($\mathcal{H}_s$);
4. $\mathcal{H}(\pi)$ is irreducible if and only if `π` is irreducible ($\mathcal{H}_i$);
5. if `π` is almost one-to-one then $\mathcal{H}(\pi)$ is almost one-to-one
   ($\mathcal{H}_a^\Leftarrow$), with full equivalence whenever `X` is metrizable
   ($\mathcal{H}_a^m$). -/
theorem hyperspace_stability_properties {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π) :
    (Continuous (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ∧
        Function.Surjective (TopologicalSpace.NonemptyCompacts.map π hπ_cont)) ∧
      (IsOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔ IsOpenMap π) ∧
      (IsSemiOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔ IsSemiOpenMap π) ∧
      (TopologicalSpace.IsIrreducibleMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔
          TopologicalSpace.IsIrreducibleMap π) ∧
      ((IsAlmostOneToOne π →
          IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont)) ∧
        (∀ [TopologicalSpace.MetrizableSpace X],
          IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔
            IsAlmostOneToOne π)) :=
  ⟨⟨hπ_cont.nonemptyCompacts_map, surjective_nonemptyCompacts_map hπ_cont hπ_surj⟩,
    isOpenMap_nonemptyCompacts_map_iff hπ_cont,
    isSemiOpenMap_nonemptyCompacts_map_iff hπ_cont,
    isIrreducibleMap_nonemptyCompacts_map_iff hπ_cont,
    ⟨isAlmostOneToOne_nonemptyCompacts_map hπ_cont,
      fun [TopologicalSpace.MetrizableSpace X] ↦
        isAlmostOneToOne_nonemptyCompacts_map_iff_of_metrizable hπ_cont⟩⟩

end IrreducibleAndAlmostOneToOne

/-! ### Concrete Non-Vacuity Witness on `[0, 1]` -/

section IntervalWitnesses

/-- Non-vacuity witness on the nontrivial compact Hausdorff interval `[0, 1]`: the induced
hyperspace map of the identity surjection is open, semi-open, irreducible, and almost
one-to-one. -/
theorem example_nonemptyCompacts_map_id_unitInterval :
    let π : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := id
    Nontrivial (TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 1)) ∧
      IsOpenMap (TopologicalSpace.NonemptyCompacts.map π continuous_id) ∧
      IsSemiOpenMap (TopologicalSpace.NonemptyCompacts.map π continuous_id) ∧
      TopologicalSpace.IsIrreducibleMap (TopologicalSpace.NonemptyCompacts.map π continuous_id) ∧
      IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π continuous_id) := by
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦
      zero_ne_one (congr_arg Subtype.val h)⟩
  refine ⟨TopologicalSpace.NonemptyCompacts.nontrivial_iff.mpr hnt, ?_, ?_, ?_, ?_⟩
  · exact (isOpenMap_nonemptyCompacts_map_iff continuous_id).mpr IsOpenMap.id
  · exact (isSemiOpenMap_nonemptyCompacts_map_iff continuous_id).mpr IsSemiOpenMap.id
  · exact (isIrreducibleMap_nonemptyCompacts_map_iff continuous_id).mpr
      TopologicalSpace.isIrreducibleMap_id
  · exact isAlmostOneToOne_nonemptyCompacts_map continuous_id IsAlmostOneToOne.id

end IntervalWitnesses

end Papers.arxiv_2509_23015
