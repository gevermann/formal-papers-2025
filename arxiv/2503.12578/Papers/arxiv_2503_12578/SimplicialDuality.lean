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

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Simplicial Complexes, Cones, Joins, and Alexander Duality

This module formalizes Section 3 of Leah Valentiner and Ismar Volic,
*The topology of simple games* (`main.tex`, `arXiv:2503.12578v1`),
under standard Lean axioms, building directly on canonical simplicial complex, cone, join,
skeleton, and Alexander duality carriers.

## Scope and Mathematical Notes

- Basic simplicial complex terminology (`\label{D:SC}`, Section 3.1): maximal simplices
  (`IsMaximalSimplex`), vertex open stars (`openStar`), subcomplex inclusion (`≤`), skeleta
  (`.skeleton`), 1-dimensional simplicial complexes as simple graphs
  (`eq_cliqueComplex_skeleton_one_iff`), and cone identities (`cone_top_eq_top`,
  `cone_simplex_univ_equiv` for `C Δ^{n-1} = Δ^n`).
- Concrete examples: `complexExample1`,
  `complexExample2` (including the four 2-faces of the solid tetrahedron `{2, 3, 4, 5}` required
  for downward closure as depicted in Figure 2), the non-example `not_isRelLowerSet_example`,
  the literal 33-element discrepancy witness `complexExample2Literal`,
  `coneExampleBase`, and `alexDualExample` with its Alexander dual.
- Join and Alexander duality:
  Part 1 (`(K.join L).alexanderDual = (K.join ⊤).alexanderDual ⊔ (⊤.join L).alexanderDual`)
  holds unconditionally (`alexanderDual_join`). Part 2 holds unconditionally in the lower-set
  face-ideal formulation (`sumJoin_alexanderDual_eq`, `faceIdeal_alexanderDual_sumJoin`). On
  `PreAbstractSimplicialComplex`, Part 2 requires nonempty vertex types and `Finset.univ ∉ K`,
  `Finset.univ ∉ L` (`alexanderDual_join_alexanderDual`), as witnessed by the explicit
  counterexamples `not_alexanderDual_join_alexanderDual_top_fin_one` and
  `not_alexanderDual_join_alexanderDual_empty`.

## Source Correspondence

- `\label{D:SC}`, Section 3.1: `IsMaximalSimplex`, `openStar`,
  `mem_iff_exists_subset_isMaximalSimplex`, `eq_cliqueComplex_skeleton_one_iff`,
  `oneSkeleton_cliqueComplex_skeleton_one`
- `\label{E:complex1}`, `\label{F:SimpComplex1}`: `complexExample1`, `complexExample1_faces_eq`
- `\label{E:complex2}`, `\label{F:SimpComplex2}`: `complexExample2`, `complexExample2Literal`,
  `complexExample2Literal_not_isRelLowerSet`, `not_isRelLowerSet_example`
- Unlabelled graph example (`main.tex:721-723`): `oneSkeleton_cliqueComplex_skeleton_one`,
  `eq_cliqueComplex_skeleton_one_iff`
- `\label{D:Join}`, line 898: `coneExampleBase`, `cone_top_eq_top`,
  `cone_simplex_univ_equiv`
- `\label{D:AlexDual}`, `\label{Ex:AlexanderDual}`: `alexDualExample`,
  `alexDualExample_alexanderDual_eq`
- `\label{P:AlexanderJoinIntersection}`: `alexanderDual_join`, `sumJoin_alexanderDual_eq`,
  `faceIdeal_alexanderDual_sumJoin`, `alexanderDual_join_alexanderDual`,
  `not_alexanderDual_join_alexanderDual_top_fin_one`
-/

@[expose] public section

namespace Papers.arxiv_2503_12578

section BasicDefinitions

variable {ι : Type*}

/-- A simplex `σ` of a pre-abstract simplicial complex `K` is maximal if `σ ∈ K` and no strictly
larger finite set of vertices belongs to `K`. -/
def IsMaximalSimplex (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : Prop :=
  σ ∈ K ∧ ∀ ⦃τ : Finset ι⦄, σ ⊂ τ → τ ∉ K

/-- Definitional unfolding lemma for `IsMaximalSimplex`. -/
lemma isMaximalSimplex_def (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    IsMaximalSimplex K σ = (σ ∈ K ∧ ∀ ⦃τ : Finset ι⦄, σ ⊂ τ → τ ∉ K) :=
  rfl

/-- Characterization of maximal simplices via strict supersets. -/
@[simp, grind =]
lemma isMaximalSimplex_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    IsMaximalSimplex K σ ↔ σ ∈ K ∧ ∀ ⦃τ : Finset ι⦄, σ ⊂ τ → τ ∉ K :=
  Iff.rfl

/-- A simplex `σ ∈ K` is maximal if and only if no vertex outside `σ` can be inserted while
remaining a face of `K`. -/
theorem isMaximalSimplex_iff_insert [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    IsMaximalSimplex K σ ↔ σ ∈ K ∧ ∀ v ∉ σ, insert v σ ∉ K := by
  refine ⟨fun ⟨hσ, hmax⟩ ↦ ⟨hσ, fun v hv ↦ hmax (Finset.ssubset_insert hv)⟩,
    fun ⟨hσ, hins⟩ ↦ ⟨hσ, fun τ hστ hτ ↦ ?_⟩⟩
  obtain ⟨v, hvτ, hvσ⟩ := Finset.exists_of_ssubset hστ
  have hsub : insert v σ ⊆ τ := Finset.insert_subset_iff.mpr ⟨hvτ, hστ.subset⟩
  exact hins v hvσ ((K.isRelLowerSet_faces hτ).2 hsub (Finset.insert_nonempty v σ))

/-- Over a finite vertex type, a finite set is a face of `K` if and only if it is nonempty and
contained in a maximal simplex of `K`. -/
theorem mem_iff_exists_subset_isMaximalSimplex [Finite ι]
    {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K ↔ σ.Nonempty ∧ ∃ τ, IsMaximalSimplex K τ ∧ σ ⊆ τ := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1, ?_⟩, ?_⟩
  · let S : Finset (Finset ι) := Finset.univ.filter fun τ ↦ σ ⊆ τ ∧ τ ∈ K
    have hS : S.Nonempty := ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hσ⟩⟩
    obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Finset.card hS
    have hτ' := Finset.mem_filter.mp hτS
    refine ⟨τ, ⟨hτ'.2.2, fun ρ hτρ hρK ↦ ?_⟩, hτ'.2.1⟩
    have hρS : ρ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ'.2.1.trans hτρ.subset, hρK⟩
    exact (Finset.card_lt_card hτρ).not_ge (hτmax ρ hρS)
  · rintro ⟨hσne, τ, hτmax, hστ⟩
    exact (K.isRelLowerSet_faces hτmax.1).2 hστ hσne

/-- The open star `st(v)` of a vertex `v` in `K` is the set of faces of `K` containing `v`. -/
def openStar (K : PreAbstractSimplicialComplex ι) (v : ι) : Set (Finset ι) :=
  {σ : Finset ι | σ ∈ K ∧ v ∈ σ}

/-- Definitional unfolding lemma for `openStar`. -/
lemma openStar_def (K : PreAbstractSimplicialComplex ι) (v : ι) :
    openStar K v = {σ : Finset ι | σ ∈ K ∧ v ∈ σ} :=
  rfl

/-- Membership characterization for `openStar`. -/
@[simp, grind =]
lemma mem_openStar_iff {K : PreAbstractSimplicialComplex ι} {v : ι} {σ : Finset ι} :
    σ ∈ openStar K v ↔ σ ∈ K ∧ v ∈ σ :=
  Iff.rfl

/-- `openStar` is monotone with respect to subcomplex inclusion. -/
theorem openStar_mono {K L : PreAbstractSimplicialComplex ι} (hKL : K ≤ L) (v : ι) :
    openStar K v ⊆ openStar L v :=
  fun _ ⟨hσ, hv⟩ ↦ ⟨hKL hσ, hv⟩

private lemma mem_pre_top_iff {σ : Finset ι} :
    σ ∈ (⊤ : PreAbstractSimplicialComplex ι) ↔ σ.Nonempty := by
  rw [← AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_top_iff]

/-- Coning the full pre-abstract simplicial complex produces the full pre-abstract simplicial
complex on `ι ⊕ PUnit`. -/
theorem cone_top_eq_top (ι : Type*) :
    PreAbstractSimplicialComplex.cone (⊤ : PreAbstractSimplicialComplex ι) =
      (⊤ : PreAbstractSimplicialComplex (ι ⊕ PUnit)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_cone_iff, mem_pre_top_iff, mem_pre_top_iff]
  simp only [Finset.nonempty_iff_ne_empty]
  tauto

/-- Coning the full abstract simplicial complex yields the full abstract simplicial complex on
`ι ⊕ PUnit`. -/
theorem abstract_cone_top_eq_top (ι : Type*) :
    AbstractSimplicialComplex.cone (⊤ : AbstractSimplicialComplex ι) =
      (⊤ : AbstractSimplicialComplex (ι ⊕ PUnit)) := by
  apply AbstractSimplicialComplex.toPreAbstractSimplicialComplex_injective
  rw [AbstractSimplicialComplex.cone_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    cone_top_eq_top,
    AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]

/-- On a finite vertex type `ι`, the cone on the standard simplex `Δ^{n-1}` equals the full
complex `⊤` on `ι ⊕ PUnit`. -/
theorem cone_simplex_univ_equiv (ι : Type*) [Fintype ι] :
    PreAbstractSimplicialComplex.cone
        (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset ι)) =
      (⊤ : PreAbstractSimplicialComplex (ι ⊕ PUnit)) := by
  rw [PreAbstractSimplicialComplex.simplex_univ, cone_top_eq_top]

/-- On a finite vertex type `ι`, the cone on the standard simplex on `ι` is the standard simplex
on `ι ⊕ PUnit` (`C Δ^{n-1} = Δ^n`). -/
theorem cone_simplex_univ_eq_simplex_univ.{u, v} (ι : Type u) [Fintype ι] :
    (PreAbstractSimplicialComplex.cone
        (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset ι)) :
        PreAbstractSimplicialComplex (ι ⊕ PUnit.{v + 1})) =
      PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (ι ⊕ PUnit.{v + 1})) := by
  rw [cone_simplex_univ_equiv, PreAbstractSimplicialComplex.simplex_univ]

/-- The 1-skeleton of the 1-skeleton of a simple graph's clique complex recovers the graph. -/
theorem oneSkeleton_cliqueComplex_skeleton_one {ι : Type*} (G : SimpleGraph ι) :
    (G.cliqueComplex.skeleton 1).oneSkeleton = G := by
  rw [AbstractSimplicialComplex.oneSkeleton_skeleton _ le_rfl,
    SimpleGraph.oneSkeleton_cliqueComplex]

/-- An abstract simplicial complex `K` equals the 1-skeleton of its own 1-skeleton's clique
complex iff every simplex of `K` has cardinality at most `2`. -/
theorem eq_cliqueComplex_skeleton_one_iff {ι : Type*} (K : AbstractSimplicialComplex ι) :
    K.oneSkeleton.cliqueComplex.skeleton 1 = K ↔ ∀ σ ∈ K, σ.card ≤ 2 := by
  classical
  constructor
  · intro heq σ hσ
    rw [← heq] at hσ
    exact (AbstractSimplicialComplex.mem_skeleton.mp hσ).2
  · intro hdim
    apply AbstractSimplicialComplex.toPreAbstractSimplicialComplex_injective
    refine SetLike.ext fun σ ↦ ?_
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_skeleton, SimpleGraph.mem_cliqueComplex_iff]
    constructor
    · rintro ⟨⟨hσne, hclique⟩, hcard⟩
      have hpos : 1 ≤ σ.card := Finset.card_pos.mpr hσne
      have h12 : σ.card = 1 ∨ σ.card = 2 := by omega
      rcases h12 with h1 | h2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        exact K.singleton_mem v
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
        have hadj : K.oneSkeleton.Adj u v :=
          hclique (Finset.mem_insert_self u {v})
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
        rw [AbstractSimplicialComplex.oneSkeleton_adj] at hadj
        exact hadj.2
    · intro hσ
      have hσne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
      refine ⟨⟨hσne, fun u hu v hv huv ↦ ?_⟩, hdim σ hσ⟩
      rw [AbstractSimplicialComplex.oneSkeleton_adj]
      refine ⟨huv, ?_⟩
      have hsub : ({u, v} : Finset ι) ⊆ σ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxv
        · exact hu
        · rw [Finset.mem_singleton.mp hxv]; exact hv
      exact (K.isRelLowerSet_faces hσ).2 hsub (Finset.insert_nonempty u {v})

end BasicDefinitions

section Section3Examples

private lemma mem_pre_sup_iff {ι : Type*} {A B : PreAbstractSimplicialComplex ι}
    {σ : Finset ι} :
    σ ∈ A ⊔ B ↔ σ ∈ A ∨ σ ∈ B :=
  Iff.rfl

/-- Four-vertex simplicial complex on `Fin 4` consisting of the filled triangle `{0, 1, 2}` and
the edge `{1, 3}`. -/
def complexExample1 : AbstractSimplicialComplex (Fin 4) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 4)
    (PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 4)) ⊔
      PreAbstractSimplicialComplex.simplex ({1, 3} : Finset (Fin 4)))
    (fun v ↦ by
      fin_cases v
      · exact Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 0, by decide⟩)
      · exact Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 1, by decide⟩)
      · exact Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 2, by decide⟩)
      · exact Or.inr (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 3, by decide⟩))

/-- Definitional unfolding lemma for `complexExample1`. -/
lemma complexExample1_def :
    complexExample1 =
      PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 4)
        (PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 4)) ⊔
          PreAbstractSimplicialComplex.simplex ({1, 3} : Finset (Fin 4)))
        complexExample1.singleton_mem :=
  rfl

/-- Membership characterization for `complexExample1`. -/
@[simp, grind =]
theorem mem_complexExample1_iff {σ : Finset (Fin 4)} :
    σ ∈ complexExample1 ↔ σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {1, 3}) := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
  have hpre : complexExample1.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 4)) ⊔
        PreAbstractSimplicialComplex.simplex ({1, 3} : Finset (Fin 4)) := rfl
  rw [hpre, mem_pre_sup_iff, PreAbstractSimplicialComplex.mem_simplex,
    PreAbstractSimplicialComplex.mem_simplex]
  tauto

/-- Explicit 9-simplex listing of `complexExample1`. -/
theorem complexExample1_faces_eq :
    (complexExample1 : Set (Finset (Fin 4))) =
      (({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {0, 1, 2}} :
        Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
  refine Set.ext fun σ ↦ ?_
  rw [SetLike.mem_coe, mem_complexExample1_iff, Finset.mem_coe]
  revert σ
  decide

/-- The maximal simplices of `complexExample1` are `{0, 1, 2}` and `{1, 3}`. -/
theorem isMaximalSimplex_complexExample1_iff {σ : Finset (Fin 4)} :
    IsMaximalSimplex complexExample1.toPreAbstractSimplicialComplex σ ↔
      σ = {0, 1, 2} ∨ σ = {1, 3} := by
  rw [isMaximalSimplex_iff_insert]
  simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_complexExample1_iff]
  revert σ
  decide

/-- Six-vertex simplicial complex on `Fin 6` formed from the solid tetrahedron `{2, 3, 4, 5}`
together with all edges and triangles attaching `{0}` or `{1}` to subsets of `{2, 3, 4, 5}` of
size at most `2`. -/
noncomputable def complexExample2 : AbstractSimplicialComplex (Fin 6) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 6)
    (PreAbstractSimplicialComplex.simplex ({2, 3, 4, 5} : Finset (Fin 6)) ⊔
      (PreAbstractSimplicialComplex.simplex ({0, 2, 3, 4, 5} : Finset (Fin 6))).skeleton 2 ⊔
      (PreAbstractSimplicialComplex.simplex ({1, 2, 3, 4, 5} : Finset (Fin 6))).skeleton 2)
    (fun v ↦ by
      fin_cases v
      · exact Or.inl (Or.inr (PreAbstractSimplicialComplex.mem_skeleton.mpr
          ⟨PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.singleton_nonempty 0, by decide⟩,
            by simp⟩))
      · exact Or.inr (PreAbstractSimplicialComplex.mem_skeleton.mpr
          ⟨PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.singleton_nonempty 1, by decide⟩,
            by simp⟩)
      · exact Or.inl (Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 2, by decide⟩))
      · exact Or.inl (Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 3, by decide⟩))
      · exact Or.inl (Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 4, by decide⟩))
      · exact Or.inl (Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 5, by decide⟩)))

/-- Definitional unfolding lemma for `complexExample2`. -/
lemma complexExample2_def :
    complexExample2 =
      PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 6)
        (PreAbstractSimplicialComplex.simplex ({2, 3, 4, 5} : Finset (Fin 6)) ⊔
          (PreAbstractSimplicialComplex.simplex ({0, 2, 3, 4, 5} : Finset (Fin 6))).skeleton 2 ⊔
          (PreAbstractSimplicialComplex.simplex ({1, 2, 3, 4, 5} : Finset (Fin 6))).skeleton 2)
        complexExample2.singleton_mem :=
  rfl

/-- Membership characterization for `complexExample2`. -/
@[simp, grind =]
theorem mem_complexExample2_iff {σ : Finset (Fin 6)} :
    σ ∈ complexExample2 ↔
      σ.Nonempty ∧
        (σ ⊆ {2, 3, 4, 5} ∨
          (σ ⊆ {0, 2, 3, 4, 5} ∧ σ.card ≤ 3) ∨
          (σ ⊆ {1, 2, 3, 4, 5} ∧ σ.card ≤ 3)) := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
  have hpre : complexExample2.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplex ({2, 3, 4, 5} : Finset (Fin 6)) ⊔
        (PreAbstractSimplicialComplex.simplex ({0, 2, 3, 4, 5} : Finset (Fin 6))).skeleton 2 ⊔
        (PreAbstractSimplicialComplex.simplex ({1, 2, 3, 4, 5} : Finset (Fin 6))).skeleton 2 :=
    rfl
  rw [hpre, mem_pre_sup_iff, mem_pre_sup_iff, PreAbstractSimplicialComplex.mem_skeleton,
    PreAbstractSimplicialComplex.mem_skeleton, PreAbstractSimplicialComplex.mem_simplex,
    PreAbstractSimplicialComplex.mem_simplex, PreAbstractSimplicialComplex.mem_simplex]
  tauto

/-- The pair `{0, 1}` is not a face of `complexExample2`. -/
theorem notMem_complexExample2_pair_zero_one :
    ({0, 1} : Finset (Fin 6)) ∉ complexExample2 := by
  rw [mem_complexExample2_iff]
  decide

/-- The tetrahedron `{2, 3, 4, 5}` is a face of `complexExample2`. -/
theorem mem_complexExample2_tetrahedron :
    ({2, 3, 4, 5} : Finset (Fin 6)) ∈ complexExample2 := by
  rw [mem_complexExample2_iff]
  decide

/-- Attaching `0` to three vertices of `{2, 3, 4, 5}` does not give a face of `complexExample2`. -/
theorem notMem_complexExample2_zero_tetrahedron :
    ({0, 2, 3, 4} : Finset (Fin 6)) ∉ complexExample2 := by
  rw [mem_complexExample2_iff]
  decide

/-- The tetrahedron `{2, 3, 4, 5}` is a maximal simplex of `complexExample2`. -/
theorem isMaximalSimplex_complexExample2_tetrahedron :
    IsMaximalSimplex complexExample2.toPreAbstractSimplicialComplex {2, 3, 4, 5} := by
  rw [isMaximalSimplex_iff_insert]
  simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_complexExample2_iff]
  decide

/-- Nine-element collection on `Fin 6` containing `{0, 1, 3}` without its subface `{1, 3}`. -/
def nonComplexCollection : Set (Finset (Fin 6)) :=
  (({{0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 1, 3}} :
    Finset (Finset (Fin 6))) : Set (Finset (Fin 6)))

/-- Definitional unfolding lemma for `nonComplexCollection`. -/
lemma nonComplexCollection_def :
    nonComplexCollection =
      (({{0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 3}, {0, 1, 3}} :
        Finset (Finset (Fin 6))) : Set (Finset (Fin 6))) :=
  rfl

/-- `nonComplexCollection` fails downward closure because `{0, 1, 3}` is present while `{1, 3}` is
missing. -/
theorem not_isRelLowerSet_example :
    ¬ IsRelLowerSet nonComplexCollection Finset.Nonempty := by
  intro h
  have hmem : ({0, 1, 3} : Finset (Fin 6)) ∈ nonComplexCollection := by
    rw [nonComplexCollection_def, Finset.mem_coe]
    decide
  have hsub : ({1, 3} : Finset (Fin 6)) ⊆ {0, 1, 3} := by decide
  have hne : ({1, 3} : Finset (Fin 6)).Nonempty := by decide
  have hbad : ({1, 3} : Finset (Fin 6)) ∈ nonComplexCollection := (h hmem).2 hsub hne
  rw [nonComplexCollection_def, Finset.mem_coe] at hbad
  exact absurd hbad (by decide)

/-- The 33-element collection on `Fin 6` listing `{2, 3, 4, 5}` while omitting its four
2-element faces `{2, 3, 4}`, `{2, 3, 5}`, `{2, 4, 5}`, and `{3, 4, 5}`. -/
def complexExample2Literal : Finset (Finset (Fin 6)) :=
  {{0}, {1}, {2}, {3}, {4}, {5},
    {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
    {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5},
    {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5},
    {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5},
    {2, 3, 4, 5}}

/-- `complexExample2Literal` fails downward closure because `{2, 3, 4, 5}` is included while
`{2, 3, 4}`, `{2, 3, 5}`, `{2, 4, 5}`, and `{3, 4, 5}` are omitted (whereas all four belong to
`complexExample2`). -/
theorem complexExample2Literal_not_isRelLowerSet :
    complexExample2Literal.card = 33 ∧
      ¬ IsRelLowerSet (complexExample2Literal : Set (Finset (Fin 6))) Finset.Nonempty ∧
      ({2, 3, 4} : Finset (Fin 6)) ∉ complexExample2Literal ∧
      ({2, 3, 4} : Finset (Fin 6)) ∈ complexExample2 := by
  refine ⟨by decide, fun hrel ↦ ?_, by decide, by rw [mem_complexExample2_iff]; decide⟩
  have h2345 : ({2, 3, 4, 5} : Finset (Fin 6)) ∈ (complexExample2Literal : Set (Finset (Fin 6))) :=
    Finset.mem_coe.mpr (by decide)
  have h234 : ({2, 3, 4} : Finset (Fin 6)) ∈ (complexExample2Literal : Set (Finset (Fin 6))) :=
    (hrel h2345).2 (by decide) (by decide)
  exact absurd (Finset.mem_coe.mp h234) (by decide)

/-- Four-vertex base complex consisting of the triangle `{0, 1, 2}` and edge `{0, 3}`. -/
def coneExampleBase : AbstractSimplicialComplex (Fin 4) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 4)
    (PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 4)) ⊔
      PreAbstractSimplicialComplex.simplex ({0, 3} : Finset (Fin 4)))
    (fun v ↦ by
      fin_cases v
      · exact Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 0, by decide⟩)
      · exact Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 1, by decide⟩)
      · exact Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 2, by decide⟩)
      · exact Or.inr (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 3, by decide⟩))

/-- Definitional unfolding lemma for `coneExampleBase`. -/
lemma coneExampleBase_def :
    coneExampleBase =
      PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 4)
        (PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 4)) ⊔
          PreAbstractSimplicialComplex.simplex ({0, 3} : Finset (Fin 4)))
        coneExampleBase.singleton_mem :=
  rfl

/-- Membership characterization for `coneExampleBase`. -/
@[simp, grind =]
theorem mem_coneExampleBase_iff {σ : Finset (Fin 4)} :
    σ ∈ coneExampleBase ↔ σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 3}) := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
  have hpre : coneExampleBase.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 4)) ⊔
        PreAbstractSimplicialComplex.simplex ({0, 3} : Finset (Fin 4)) := rfl
  rw [hpre, mem_pre_sup_iff, PreAbstractSimplicialComplex.mem_simplex,
    PreAbstractSimplicialComplex.mem_simplex]
  tauto

/-- Membership characterization for `coneExampleBase.cone`. -/
theorem mem_coneExampleBase_cone_iff {σ : Finset (Fin 4 ⊕ Unit)} :
    σ ∈ (coneExampleBase.cone : AbstractSimplicialComplex (Fin 4 ⊕ Unit)) ↔
      σ.Nonempty ∧ (σ.toLeft ⊆ {0, 1, 2} ∨ σ.toLeft ⊆ {0, 3}) := by
  rw [AbstractSimplicialComplex.mem_cone_iff, mem_coneExampleBase_iff]
  constructor
  · rintro ⟨hne, h0 | ⟨_, hsub⟩⟩
    · exact ⟨hne, Or.inl (by simp [h0])⟩
    · exact ⟨hne, hsub⟩
  · rintro ⟨hne, hsub⟩
    by_cases h0 : σ.toLeft = ∅
    · exact ⟨hne, Or.inl h0⟩
    · exact ⟨hne, Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr h0, hsub⟩⟩

/-- Explicit 19-face listing of `coneExampleBase.cone`. -/
theorem coneExampleBase_cone_faces_eq :
    ((coneExampleBase.cone : AbstractSimplicialComplex (Fin 4 ⊕ Unit)) :
        Set (Finset (Fin 4 ⊕ Unit))) =
      let c : Fin 4 ⊕ Unit := Sum.inr Unit.unit
      let v : Fin 4 → Fin 4 ⊕ Unit := Sum.inl
      (({{v 0}, {v 1}, {v 2}, {v 3}, {v 0, v 1}, {v 0, v 2}, {v 1, v 2}, {v 0, v 3},
          {v 0, v 1, v 2}, {c}, {v 0, c}, {v 1, c}, {v 2, c}, {v 3, c},
          {v 0, v 1, c}, {v 0, v 2, c}, {v 1, v 2, c}, {v 0, v 3, c},
          {v 0, v 1, v 2, c}} : Finset (Finset (Fin 4 ⊕ Unit))) :
        Set (Finset (Fin 4 ⊕ Unit))) := by
  refine Set.ext fun σ ↦ ?_
  rw [SetLike.mem_coe, mem_coneExampleBase_cone_iff, Finset.mem_coe]
  revert σ
  decide

/-- The cone `coneExampleBase.cone` satisfies `PreAbstractSimplicialComplex.IsCone` at its apex. -/
theorem isCone_coneExampleBase_cone :
    PreAbstractSimplicialComplex.IsCone
      (coneExampleBase.cone :
        AbstractSimplicialComplex (Fin 4 ⊕ Unit)).toPreAbstractSimplicialComplex
      (Sum.inr Unit.unit) :=
  AbstractSimplicialComplex.isCone_cone coneExampleBase

/-- Four-vertex simplicial complex on `Fin 4` with maximal faces `{0, 1}`, `{0, 2}`, `{0, 3}`,
and `{1, 2}`. -/
def alexDualExample : AbstractSimplicialComplex (Fin 4) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 4)
    (PreAbstractSimplicialComplex.simplex ({0, 1} : Finset (Fin 4)) ⊔
      PreAbstractSimplicialComplex.simplex ({0, 2} : Finset (Fin 4)) ⊔
      PreAbstractSimplicialComplex.simplex ({0, 3} : Finset (Fin 4)) ⊔
      PreAbstractSimplicialComplex.simplex ({1, 2} : Finset (Fin 4)))
    (fun v ↦ by
      fin_cases v
      · exact Or.inl (Or.inl (Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 0, by decide⟩)))
      · exact Or.inl (Or.inl (Or.inl (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 1, by decide⟩)))
      · exact Or.inl (Or.inl (Or.inr (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 2, by decide⟩)))
      · exact Or.inl (Or.inr (PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty 3, by decide⟩)))

/-- Definitional unfolding lemma for `alexDualExample`. -/
lemma alexDualExample_def :
    alexDualExample =
      PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin 4)
        (PreAbstractSimplicialComplex.simplex ({0, 1} : Finset (Fin 4)) ⊔
          PreAbstractSimplicialComplex.simplex ({0, 2} : Finset (Fin 4)) ⊔
          PreAbstractSimplicialComplex.simplex ({0, 3} : Finset (Fin 4)) ⊔
          PreAbstractSimplicialComplex.simplex ({1, 2} : Finset (Fin 4)))
        alexDualExample.singleton_mem :=
  rfl

/-- Membership characterization for `alexDualExample`. -/
@[simp, grind =]
theorem mem_alexDualExample_iff {σ : Finset (Fin 4)} :
    σ ∈ alexDualExample ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {0, 2} ∨ σ ⊆ {0, 3} ∨ σ ⊆ {1, 2}) := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
  have hpre : alexDualExample.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplex ({0, 1} : Finset (Fin 4)) ⊔
        PreAbstractSimplicialComplex.simplex ({0, 2} : Finset (Fin 4)) ⊔
        PreAbstractSimplicialComplex.simplex ({0, 3} : Finset (Fin 4)) ⊔
        PreAbstractSimplicialComplex.simplex ({1, 2} : Finset (Fin 4)) := rfl
  rw [hpre, mem_pre_sup_iff, mem_pre_sup_iff, mem_pre_sup_iff,
    PreAbstractSimplicialComplex.mem_simplex, PreAbstractSimplicialComplex.mem_simplex,
    PreAbstractSimplicialComplex.mem_simplex, PreAbstractSimplicialComplex.mem_simplex]
  tauto

/-- Explicit characterization of the Alexander dual of `alexDualExample`: its faces are
`{0}, {1}, {2}, {3}, {0, 1}, {0, 2}`. -/
theorem mem_alexDualExample_alexanderDual_iff {σ : Finset (Fin 4)} :
    σ ∈ alexDualExample.toPreAbstractSimplicialComplex.alexanderDual ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {0, 2} ∨ σ = {3}) := by
  rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_alexDualExample_iff]
  revert σ
  decide

/-- The Alexander dual of `alexDualExample` equals the union of the simplices `{0, 1}`,
`{0, 2}`, and `{3}`. -/
theorem alexDualExample_alexanderDual_eq :
    alexDualExample.toPreAbstractSimplicialComplex.alexanderDual =
      PreAbstractSimplicialComplex.simplex ({0, 1} : Finset (Fin 4)) ⊔
        PreAbstractSimplicialComplex.simplex ({0, 2} : Finset (Fin 4)) ⊔
        PreAbstractSimplicialComplex.simplex ({3} : Finset (Fin 4)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_alexDualExample_alexanderDual_iff, mem_pre_sup_iff, mem_pre_sup_iff,
    PreAbstractSimplicialComplex.mem_simplex, PreAbstractSimplicialComplex.mem_simplex,
    PreAbstractSimplicialComplex.mem_simplex, Finset.subset_singleton_iff]
  constructor
  · rintro ⟨hne, h | h | rfl⟩
    · exact Or.inl (Or.inl ⟨hne, h⟩)
    · exact Or.inl (Or.inr ⟨hne, h⟩)
    · exact Or.inr ⟨hne, Or.inr rfl⟩
  · rintro ((⟨hne, h⟩ | ⟨hne, h⟩) | ⟨hne, h0 | h3⟩)
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact (hne.ne_empty h0).elim
    · exact ⟨hne, Or.inr (Or.inr h3)⟩

/-- The maximal simplices of `alexDualExample.toPreAbstractSimplicialComplex.alexanderDual` are
`{0, 1}`, `{0, 2}`, and `{3}`. -/
theorem isMaximalSimplex_alexDualExample_alexanderDual_iff {σ : Finset (Fin 4)} :
    IsMaximalSimplex alexDualExample.toPreAbstractSimplicialComplex.alexanderDual σ ↔
      σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {3} := by
  rw [isMaximalSimplex_iff_insert]
  simp only [mem_alexDualExample_alexanderDual_iff]
  revert σ
  decide

end Section3Examples

section AlexanderJoinIntersection

/-- The Alexander dual of a join `K.join L` equals the union of `(K.join ⊤).alexanderDual` and
`(⊤.join L).alexanderDual`. -/
theorem alexanderDual_join {α β : Type*}
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    (K.join L).alexanderDual =
      (K.join (⊤ : PreAbstractSimplicialComplex β)).alexanderDual ⊔
        ((⊤ : PreAbstractSimplicialComplex α).join L).alexanderDual := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_pre_sup_iff]
  simp only [PreAbstractSimplicialComplex.mem_alexanderDual_iff,
    PreAbstractSimplicialComplex.faceIdeal_join,
    PreAbstractSimplicialComplex.faceIdeal_top,
    LowerSet.mem_sumJoin_iff, LowerSet.mem_top, and_true, true_and, not_and_or]
  tauto

/-- Abstract-complex form of the Alexander dual of a join identity. -/
theorem abstract_alexanderDual_join {α β : Type*}
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    (K.join L).toPreAbstractSimplicialComplex.alexanderDual =
      (K.join (⊤ : AbstractSimplicialComplex β)).toPreAbstractSimplicialComplex.alexanderDual ⊔
        ((⊤ : AbstractSimplicialComplex α).join L).toPreAbstractSimplicialComplex.alexanderDual :=
  by
  rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    alexanderDual_join]

/-- Unconditional lower-set form of Alexander duality for joins:
`F.alexanderDual.sumJoin G.alexanderDual = ((F.sumJoin ⊤) ⊔ (⊤.sumJoin G)).alexanderDual`. -/
theorem sumJoin_alexanderDual_eq {α β : Type*}
    (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    F.alexanderDual.sumJoin G.alexanderDual =
      ((F.sumJoin (⊤ : LowerSet (Set β))) ⊔
        ((⊤ : LowerSet (Set α)).sumJoin G)).alexanderDual := by
  rw [LowerSet.alexanderDual_sup, LowerSet.alexanderDual_sumJoin_top_right,
    LowerSet.alexanderDual_sumJoin_top_left]
  ext S
  simp

/-- The face ideal of the union of two pre-abstract simplicial complexes is the supremum of their
face ideals. -/
theorem faceIdeal_sup {ι : Type*} (K L : PreAbstractSimplicialComplex ι) :
    (K ⊔ L).faceIdeal = K.faceIdeal ⊔ L.faceIdeal := by
  classical
  refine SetLike.ext fun S ↦ ?_
  simp only [LowerSet.mem_sup_iff, PreAbstractSimplicialComplex.mem_faceIdeal_iff]
  constructor
  · intro h
    by_contra hnot
    rw [not_or] at hnot
    push Not at hnot
    obtain ⟨⟨σ, hσne, hσS, hσK⟩, ⟨τ, hτne, hτS, hτL⟩⟩ := hnot
    have hsub : ((σ ∪ τ : Finset ι) : Set ι) ⊆ S := by
      rw [Finset.coe_union]
      exact Set.union_subset hσS hτS
    have hmem : σ ∪ τ ∈ K ⊔ L := h (hσne.mono Finset.subset_union_left) hsub
    rcases mem_pre_sup_iff.mp hmem with hmemK | hmemL
    · exact hσK ((K.isRelLowerSet_faces hmemK).2 Finset.subset_union_left hσne)
    · exact hτL ((L.isRelLowerSet_faces hmemL).2 Finset.subset_union_right hτne)
  · rintro (hK | hL)
    · exact PreAbstractSimplicialComplex.faceIdeal_mono le_sup_left hK
    · exact PreAbstractSimplicialComplex.faceIdeal_mono le_sup_right hL

/-- Unconditional `faceIdeal` form of join-intersection Alexander duality for pre-abstract
simplicial complexes. -/
theorem faceIdeal_alexanderDual_sumJoin {α β : Type*}
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    K.faceIdeal.alexanderDual.sumJoin L.faceIdeal.alexanderDual =
      ((K.join (⊤ : PreAbstractSimplicialComplex β)) ⊔
        ((⊤ : PreAbstractSimplicialComplex α).join L)).faceIdeal.alexanderDual := by
  rw [faceIdeal_sup, PreAbstractSimplicialComplex.faceIdeal_join,
    PreAbstractSimplicialComplex.faceIdeal_join,
    PreAbstractSimplicialComplex.faceIdeal_top,
    PreAbstractSimplicialComplex.faceIdeal_top,
    sumJoin_alexanderDual_eq]

/-- Unconditional `faceIdeal` form of join-intersection Alexander duality for abstract simplicial
complexes. -/
theorem abstract_faceIdeal_alexanderDual_sumJoin {α β : Type*}
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    K.faceIdeal.alexanderDual.sumJoin L.faceIdeal.alexanderDual =
      ((K.join (⊤ : AbstractSimplicialComplex β)) ⊔
        ((⊤ : AbstractSimplicialComplex α).join L)).faceIdeal.alexanderDual := by
  rw [AbstractSimplicialComplex.faceIdeal_def, AbstractSimplicialComplex.faceIdeal_def,
    AbstractSimplicialComplex.faceIdeal_def]
  have hsup :
      ((K.join (⊤ : AbstractSimplicialComplex β)) ⊔
          ((⊤ : AbstractSimplicialComplex α).join L)).toPreAbstractSimplicialComplex =
        (K.join (⊤ : AbstractSimplicialComplex β)).toPreAbstractSimplicialComplex ⊔
          ((⊤ : AbstractSimplicialComplex α).join L).toPreAbstractSimplicialComplex := rfl
  rw [hsup, AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    faceIdeal_alexanderDual_sumJoin]

/-- Join-intersection Alexander duality for `PreAbstractSimplicialComplex`: when `α` and `β` are
nonempty finite types and neither `K` nor `L` is the full simplex, `K.alexanderDual.join
L.alexanderDual` equals `((K.join ⊤) ⊔ (⊤.join L)).alexanderDual`. -/
theorem alexanderDual_join_alexanderDual {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (hK : (Finset.univ : Finset α) ∉ K) (hL : (Finset.univ : Finset β) ∉ L) :
    K.alexanderDual.join L.alexanderDual =
      ((K.join (⊤ : PreAbstractSimplicialComplex β)) ⊔
        ((⊤ : PreAbstractSimplicialComplex α).join L)).alexanderDual := by
  classical
  have hKL : (Finset.univ : Finset (α ⊕ β)) ∉
      (K.join (⊤ : PreAbstractSimplicialComplex β)) ⊔
        ((⊤ : PreAbstractSimplicialComplex α).join L) := by
    intro hmem
    rcases mem_pre_sup_iff.mp hmem with h1 | h2
    · rw [PreAbstractSimplicialComplex.mem_join_iff, Finset.toLeft_univ] at h1
      rcases h1.2.1 with h_emp | hmemK
      · exact Finset.univ_nonempty.ne_empty h_emp
      · exact hK hmemK
    · rw [PreAbstractSimplicialComplex.mem_join_iff, Finset.toRight_univ] at h2
      rcases h2.2.2 with h_emp | hmemL
      · exact Finset.univ_nonempty.ne_empty h_emp
      · exact hL hmemL
  apply PreAbstractSimplicialComplex.faceIdeal_injective
  rw [PreAbstractSimplicialComplex.faceIdeal_join,
    PreAbstractSimplicialComplex.faceIdeal_alexanderDual hK,
    PreAbstractSimplicialComplex.faceIdeal_alexanderDual hL,
    PreAbstractSimplicialComplex.faceIdeal_alexanderDual hKL,
    faceIdeal_alexanderDual_sumJoin]

/-- Abstract-complex specialization of join-intersection Alexander duality when neither `K` nor `L`
is the full simplex over nonempty finite vertex types. -/
theorem abstract_alexanderDual_join_alexanderDual {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (hK : (Finset.univ : Finset α) ∉ K) (hL : (Finset.univ : Finset β) ∉ L) :
    K.toPreAbstractSimplicialComplex.alexanderDual.join
        L.toPreAbstractSimplicialComplex.alexanderDual =
      ((K.join (⊤ : AbstractSimplicialComplex β)) ⊔
        ((⊤ : AbstractSimplicialComplex α).join L)).toPreAbstractSimplicialComplex.alexanderDual :=
  by
  have hsup :
      ((K.join (⊤ : AbstractSimplicialComplex β)) ⊔
          ((⊤ : AbstractSimplicialComplex α).join L)).toPreAbstractSimplicialComplex =
        (K.join (⊤ : AbstractSimplicialComplex β)).toPreAbstractSimplicialComplex ⊔
          ((⊤ : AbstractSimplicialComplex α).join L).toPreAbstractSimplicialComplex := rfl
  rw [hsup, AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]
  exact alexanderDual_join_alexanderDual hK hL

/-- Whenever `Finset.univ ∈ K` and `L.alexanderDual ≠ ⊥`, the naive simplicial equality between
`K.alexanderDual.join L.alexanderDual` and `((K.join ⊤) ⊔ (⊤.join L)).alexanderDual` fails. -/
theorem not_alexanderDual_join_alexanderDual_of_univ_mem_left {α β : Type*}
    [Fintype α] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β}
    (hK : (Finset.univ : Finset α) ∈ K) (hL : L.alexanderDual ≠ ⊥) :
    K.alexanderDual.join L.alexanderDual ≠
      ((K.join (⊤ : PreAbstractSimplicialComplex β)) ⊔
        ((⊤ : PreAbstractSimplicialComplex α).join L)).alexanderDual := by
  have hex : ∃ t : Finset β, t ∈ L.alexanderDual := by
    by_contra hnot
    push Not at hnot
    apply hL
    exact SetLike.ext fun t ↦ ⟨fun ht ↦ (hnot t ht).elim, False.elim⟩
  obtain ⟨t, ht⟩ := hex
  let σ : Finset (α ⊕ β) := t.map Function.Embedding.inr
  have hmem_lhs : σ ∈ K.alexanderDual.join L.alexanderDual :=
    PreAbstractSimplicialComplex.map_inr_mem_join ht
  have hinl : Sum.inl ⁻¹' (σ : Set (α ⊕ β))ᶜ = Set.univ := by
    ext a
    simp [σ]
  have hface_compl : (σ : Set (α ⊕ β))ᶜ ∈
      ((K.join (⊤ : PreAbstractSimplicialComplex β)) ⊔
        ((⊤ : PreAbstractSimplicialComplex α).join L)).faceIdeal := by
    rw [faceIdeal_sup, LowerSet.mem_sup_iff]
    left
    rw [PreAbstractSimplicialComplex.faceIdeal_join, PreAbstractSimplicialComplex.faceIdeal_top,
      LowerSet.mem_sumJoin_iff, hinl]
    refine ⟨?_, LowerSet.mem_top⟩
    rw [← Finset.coe_univ, PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
    exact Or.inr hK
  intro heq
  have hmem_rhs : σ ∈ ((K.join (⊤ : PreAbstractSimplicialComplex β)) ⊔
      ((⊤ : PreAbstractSimplicialComplex α).join L)).alexanderDual := heq ▸ hmem_lhs
  exact (PreAbstractSimplicialComplex.mem_alexanderDual_iff.mp hmem_rhs).2 hface_compl

/-- Explicit counterexample showing join-intersection Alexander duality fails when `K` is the
full simplex on `Fin 1` (`Finset.univ ∈ K`): `{Sum.inr 0}` lies in
`K.alexanderDual.join L.alexanderDual`, while `((K.join ⊤) ⊔ (⊤.join L)).alexanderDual = ⊥`. -/
theorem not_alexanderDual_join_alexanderDual_top_fin_one :
    let K := (⊤ : PreAbstractSimplicialComplex (Fin 1))
    let L := (⊥ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
    K.alexanderDual.join L.alexanderDual ≠
      ((K.join (⊤ : PreAbstractSimplicialComplex (Fin 3))) ⊔
        ((⊤ : PreAbstractSimplicialComplex (Fin 1)).join L)).alexanderDual := by
  intro K L
  have hK : (Finset.univ : Finset (Fin 1)) ∈ K :=
    mem_pre_top_iff.mpr Finset.univ_nonempty
  have hL : L.alexanderDual ≠ ⊥ := by
    intro hbot
    have h0 : ({0} : Finset (Fin 3)) ∈ L.alexanderDual := by
      rw [show L = (⊥ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex from rfl,
        AbstractSimplicialComplex.alexanderDual_bot_fin_three,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_bot]
      exact ⟨0, rfl⟩
    rw [hbot] at h0
    exact h0
  exact not_alexanderDual_join_alexanderDual_of_univ_mem_left hK hL

/-- Explicit counterexample showing `[Nonempty α]` is required in the `PreAbstractSimplicialComplex`
join-intersection Alexander duality equality. -/
theorem not_alexanderDual_join_alexanderDual_empty :
    let K := (⊥ : PreAbstractSimplicialComplex (Fin 0))
    let L := (⊥ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
    K.alexanderDual.join L.alexanderDual ≠
      ((K.join (⊤ : PreAbstractSimplicialComplex (Fin 3))) ⊔
        ((⊤ : PreAbstractSimplicialComplex (Fin 0)).join L)).alexanderDual := by
  intro K L heq
  let σ : Finset (Fin 0 ⊕ Fin 3) := {Sum.inr 0}
  have h0L : ({0} : Finset (Fin 3)) ∈ L.alexanderDual := by
    rw [show L = (⊥ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex from rfl,
      AbstractSimplicialComplex.alexanderDual_bot_fin_three,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_bot]
    exact ⟨0, rfl⟩
  have hmem_lhs : σ ∈ K.alexanderDual.join L.alexanderDual := by
    simpa [σ] using
      PreAbstractSimplicialComplex.map_inr_mem_join (K := K.alexanderDual) h0L
  have hinl : Sum.inl ⁻¹' (σ : Set (Fin 0 ⊕ Fin 3))ᶜ = ∅ := by
    ext a
    exact Fin.elim0 a
  have hface_compl : (σ : Set (Fin 0 ⊕ Fin 3))ᶜ ∈
      ((K.join (⊤ : PreAbstractSimplicialComplex (Fin 3))) ⊔
        ((⊤ : PreAbstractSimplicialComplex (Fin 0)).join L)).faceIdeal := by
    rw [faceIdeal_sup, LowerSet.mem_sup_iff]
    left
    rw [PreAbstractSimplicialComplex.faceIdeal_join, PreAbstractSimplicialComplex.faceIdeal_top,
      LowerSet.mem_sumJoin_iff, hinl]
    exact ⟨K.empty_mem_faceIdeal, LowerSet.mem_top⟩
  have hmem_rhs : σ ∈ ((K.join (⊤ : PreAbstractSimplicialComplex (Fin 3))) ⊔
      ((⊤ : PreAbstractSimplicialComplex (Fin 0)).join L)).alexanderDual := heq ▸ hmem_lhs
  exact (PreAbstractSimplicialComplex.mem_alexanderDual_iff.mp hmem_rhs).2 hface_compl

end AlexanderJoinIntersection

end Papers.arxiv_2503_12578
