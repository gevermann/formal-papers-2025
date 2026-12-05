module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Prishlyak, "Algorithms and
   topological invariants for dynamic systems. III. Algorithms for Recognition and
   Classification of 2-Dimensional Surfaces", arXiv:2502.09958 (v1),
   https://arxiv.org/abs/2502.09958v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Topology.CWComplex.Connectedness
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectivity Algorithms for Simplicial and Regular Cell Complexes

Formalization of Section 1 of Alexandr Prishlyak, *"Algorithms and topological invariants for
dynamic systems. III. Algorithms for Recognition and Classification of 2-Dimensional Surfaces"*
(`arXiv:2502.09958v1`).

## Main declarations

* `Papers.arxiv_2502_09958.cwComplex_connected_iff_oneSkeleton`: a Hausdorff CW complex is
  connected if and only if its 1-skeleton is connected (and its connected components biject with
  those of its 1-skeleton via `cwComplex_connectedComponents_equiv`).
* `Papers.arxiv_2502_09958.simplicialClosure`: downward closure of a family of finite simplices
  into a `PreAbstractSimplicialComplex`.
* `Papers.arxiv_2502_09958.activeOneSkeleton`: the induced 1-skeleton `SimpleGraph` on
  `activeVertices K` obtained by inducing the canonical `PreAbstractSimplicialComplex.oneSkeleton`.
* `Papers.arxiv_2502_09958.expandVertexSet`: one step of the iterative vertex-accumulation
  algorithm adding all vertices of simplices meeting the current set `S`.
* `Papers.arxiv_2502_09958.reachableVertexSet`: fixed-point vertex component computed by
  iterating `expandVertexSet`, proved equal to the reachability class in `activeOneSkeleton`.
* `Papers.arxiv_2502_09958.simplicial_connected_iff_reachableVertexSet_eq`: equivalence between
  1-skeleton connectivity and exhaustive single-pass vertex accumulation.
* `Papers.arxiv_2502_09958.exampleKSec1`: the worked 6-vertex, 3-component simplicial complex
  example from Section 1 (`S₁ = {1, 2, 4}`, `S₂ = {3, 5}`, `S₃ = {6}`).

## Source correspondence

* `atids3.tex`, Section 1
  (`\section{Algorithm for Checking Connectivity}`, `atids3.tex:86-132`):
  - Iterative vertex-accumulation algorithm (`atids3.tex:89-106`): `expandVertexSet`,
    `reachableVertexSet`, `mem_reachableVertexSet_iff_reachable`.
  - Section 1 Theorem (`atids3.tex:107-108`): `cwComplex_connected_iff_oneSkeleton`,
    `cwComplex_connectedComponents_equiv`.
  - Section 1 Consequence (`atids3.tex:110`): `simplicial_connected_iff_reachableVertexSet_eq`.
  - Section 1 Worked Example (`atids3.tex:114-125`): `exampleKSec1`, `exampleKSec1_component_one`,
    `exampleKSec1_component_two`, `exampleKSec1_component_three`, `exampleKSec1_component_count`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09958

open Finset Set SimpleGraph Topology

/-! ### 1. Cellular Complex Connectivity via the 1-Skeleton -/

section CWConnectivity

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- **Section 1 Theorem (`atids3.tex:107`)**: A Hausdorff CW complex `C` is connected as a
topological space if and only if its 1-skeleton graph `(CWComplex.OneSkeletonGraph C).toSimpleGraph`
is connected. -/
theorem cwComplex_connected_iff_oneSkeleton :
    ConnectedSpace C ↔ (CWComplex.OneSkeletonGraph C).toSimpleGraph.Connected :=
  ⟨fun h ↦ ((CWComplex.isConnected_tfae C).out 1 4).mp (isConnected_iff_connectedSpace.mpr h),
   fun h ↦ isConnected_iff_connectedSpace.mp (((CWComplex.isConnected_tfae C).out 4 1).mp h)⟩

/-- **Section 1 Theorem (component count)**: The connected components of a Hausdorff CW complex `C`
are in canonical bijection with the connected components of its 1-skeleton graph. -/
noncomputable def cwComplex_connectedComponents_equiv :
    ConnectedComponents C ≃ (CWComplex.OneSkeletonGraph C).toSimpleGraph.ConnectedComponent :=
  CWComplex.connectedComponentsEquivGraph C

end CWConnectivity

/-! ### 2. Simplicial Complexes, 1-Skeleton, and Iterative Component Expansion -/

section SimplicialConnectivity

/-- The downward closure of a collection `F` of finite subsets of `ι`, forming a
`PreAbstractSimplicialComplex ι`. -/
def simplicialClosure {ι : Type*} (F : Set (Finset ι)) : PreAbstractSimplicialComplex ι where
  faces := { t : Finset ι | t.Nonempty ∧ ∃ s ∈ F, t ⊆ s }
  isRelLowerSet_faces := fun {_} ⟨ht, s, hsF, hts⟩ ↦
    ⟨ht, fun _ hsub hne' ↦ ⟨hne', s, hsF, hsub.trans hts⟩⟩

theorem mem_simplicialClosure_iff {ι : Type*} {F : Set (Finset ι)} {t : Finset ι} :
    t ∈ simplicialClosure F ↔ t.Nonempty ∧ ∃ s ∈ F, t ⊆ s :=
  Iff.rfl

/-- The active vertex set of a `PreAbstractSimplicialComplex ι`: vertices `v` with `{v} ∈ K`. -/
def activeVertices {ι : Type*} (K : PreAbstractSimplicialComplex ι) : Set ι :=
  { v : ι | {v} ∈ K }

theorem mem_activeVertices_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι} {v : ι} :
    v ∈ activeVertices K ↔ {v} ∈ K :=
  Iff.rfl

/-- Every vertex belonging to a face of `K` is an active vertex of `K`. -/
theorem mem_activeVertices_of_mem_face {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {s : Finset ι} (hs : s ∈ K) {v : ι} (hv : v ∈ s) :
    v ∈ activeVertices K :=
  (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

/-- For an `AbstractSimplicialComplex ι`, every element of `ι` is an active vertex. -/
@[simp]
theorem activeVertices_abstract {ι : Type*} (K : AbstractSimplicialComplex ι) :
    activeVertices K.toPreAbstractSimplicialComplex = Set.univ :=
  Set.eq_univ_of_forall K.singleton_mem

/-- The induced 1-skeleton `SimpleGraph` on active vertices of a `PreAbstractSimplicialComplex ι`,
defined directly by inducing the canonical `PreAbstractSimplicialComplex.oneSkeleton K` onto
`activeVertices K`. -/
def activeOneSkeleton {ι : Type*} (K : PreAbstractSimplicialComplex ι) :
    SimpleGraph (activeVertices K) :=
  K.oneSkeleton.induce (activeVertices K)

theorem activeOneSkeleton_adj_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {u v : activeVertices K} :
    (activeOneSkeleton K).Adj u v ↔ u ≠ v ∧ ∃ e ∈ K, u.1 ∈ e ∧ v.1 ∈ e := by
  classical
  constructor
  · rintro ⟨hne, σ, hσ, hset⟩
    refine ⟨fun h ↦ hne (congrArg Subtype.val h), σ, hσ, ?_, ?_⟩
    · have : u.1 ∈ (σ : Set ι) := by rw [hset]; exact Set.mem_insert _ _
      exact Finset.mem_coe.mp this
    · have : v.1 ∈ (σ : Set ι) := by rw [hset]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      exact Finset.mem_coe.mp this
  · rintro ⟨hne, e, he, hu, hv⟩
    refine ⟨fun h ↦ hne (Subtype.ext h), ({u.1, v.1} : Finset ι), ?_, by simp⟩
    exact (K.isRelLowerSet_faces he).2
      (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
      (Finset.insert_nonempty _ _)

/-- One expansion step of the Section 1 algorithm (`atids3.tex:95`): given a current vertex set
`S : Set ι`, add all vertices of every simplex `σ ∈ K` that meets `S`. -/
def expandVertexSet {ι : Type*} (K : PreAbstractSimplicialComplex ι) (S : Set ι) : Set ι :=
  S ∪ { w : ι | ∃ σ ∈ K, w ∈ σ ∧ ∃ v ∈ S, v ∈ σ }

theorem subset_expandVertexSet {ι : Type*} (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    S ⊆ expandVertexSet K S :=
  Set.subset_union_left

theorem expandVertexSet_mono {ι : Type*} (K : PreAbstractSimplicialComplex ι)
    {S T : Set ι} (hST : S ⊆ T) :
    expandVertexSet K S ⊆ expandVertexSet K T := by
  intro w hw
  rcases hw with hwS | ⟨σ, hσ, hwσ, v, hvS, hvσ⟩
  · exact Or.inl (hST hwS)
  · exact Or.inr ⟨σ, hσ, hwσ, v, hST hvS, hvσ⟩

/-- Two active vertices lying in a common simplex `σ ∈ K` are equal or adjacent in
`activeOneSkeleton K`. -/
theorem reachable_of_mem_same_face {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {σ : Finset ι} (hσ : σ ∈ K) {u v : ι} (hu : u ∈ σ) (hv : v ∈ σ) :
    (activeOneSkeleton K).Reachable ⟨u, mem_activeVertices_of_mem_face hσ hu⟩
      ⟨v, mem_activeVertices_of_mem_face hσ hv⟩ := by
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · exact Adj.reachable (activeOneSkeleton_adj_iff.mpr
      ⟨fun h ↦ huv (congrArg Subtype.val h), σ, hσ, hu, hv⟩)

/-- `n`-fold iteration of `expandVertexSet` starting from `{v₀}`, representing the vertex list `S₁`
after `n` expansion passes in Section 1 (`atids3.tex:93-98`). -/
def iterateExpand {ι : Type*} (K : PreAbstractSimplicialComplex ι) (v₀ : ι) : ℕ → Set ι
  | 0 => {v₀}
  | n + 1 => expandVertexSet K (iterateExpand K v₀ n)

/-- The stabilized vertex set produced by the Section 1 algorithm from starting vertex `v₀`:
`⋃ n, iterateExpand K v₀ n`. -/
def reachableVertexSet {ι : Type*} (K : PreAbstractSimplicialComplex ι) (v₀ : ι) : Set ι :=
  ⋃ n : ℕ, iterateExpand K v₀ n

/-- **Correctness of the Section 1 algorithm (`atids3.tex:110`)**: for any active vertex `v₀`, the
stabilized vertex set `reachableVertexSet K v₀` consists precisely of the active vertices reachable
from `v₀` in the 1-skeleton `activeOneSkeleton K`. -/
theorem mem_reachableVertexSet_iff_reachable {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (v₀ : activeVertices K) (w : ι) :
    w ∈ reachableVertexSet K v₀.1 ↔
      ∃ hw : w ∈ activeVertices K, (activeOneSkeleton K).Reachable v₀ ⟨w, hw⟩ := by
  constructor
  · intro hw
    rw [reachableVertexSet, Set.mem_iUnion] at hw
    obtain ⟨n, hn⟩ := hw
    induction n generalizing w with
    | zero =>
      simp only [iterateExpand, Set.mem_singleton_iff] at hn
      subst hn
      exact ⟨v₀.2, Reachable.refl v₀⟩
    | succ n ih =>
      rcases hn with hw_prev | ⟨σ, hσ, hwσ, u, hu_prev, huσ⟩
      · exact ih w hw_prev
      · obtain ⟨hu_act, hreach_u⟩ := ih u hu_prev
        have hw_act := mem_activeVertices_of_mem_face hσ hwσ
        exact ⟨hw_act, hreach_u.trans (reachable_of_mem_same_face hσ huσ hwσ)⟩
  · rintro ⟨hw, hreach⟩
    rw [reachableVertexSet, Set.mem_iUnion]
    obtain ⟨p⟩ := hreach
    suffices hwalk : ∀ (a b : activeVertices K), (activeOneSkeleton K).Walk a b →
        ∀ n, a.1 ∈ iterateExpand K v₀.1 n → ∃ m, b.1 ∈ iterateExpand K v₀.1 m from
      hwalk v₀ ⟨w, hw⟩ p 0 (Set.mem_singleton _)
    intro a b q
    induction q with
    | nil => intro n hn; exact ⟨n, hn⟩
    | @cons x y z hxy _ ih =>
      intro n hn
      obtain ⟨e, heK, hxe, hye⟩ := (activeOneSkeleton_adj_iff.mp hxy).2
      exact ih (n + 1) (Or.inr ⟨e, heK, hye, x.1, hn, hxe⟩)

/-- **Section 1 Consequence (`atids3.tex:101, 110`)**: A nonempty `PreAbstractSimplicialComplex` is
1-skeleton-connected if and only if starting the Section 1 vertex-accumulation algorithm at any
active vertex `v₀` captures all active vertices of `K`. -/
theorem simplicial_connected_iff_reachableVertexSet_eq {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) (v₀ : activeVertices K) :
    (activeOneSkeleton K).Connected ↔ reachableVertexSet K v₀.1 = activeVertices K := by
  constructor
  · intro hconn
    ext w
    rw [mem_reachableVertexSet_iff_reachable v₀ w]
    exact ⟨fun ⟨hw, _⟩ ↦ hw, fun hw ↦ ⟨hw, hconn.preconnected v₀ ⟨w, hw⟩⟩⟩
  · intro heq
    have _ : Nonempty (activeVertices K) := ⟨v₀⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha : a.1 ∈ reachableVertexSet K v₀.1 := (Set.ext_iff.mp heq a.1).mpr a.2
    have hb : b.1 ∈ reachableVertexSet K v₀.1 := (Set.ext_iff.mp heq b.1).mpr b.2
    obtain ⟨_, hra⟩ := (mem_reachableVertexSet_iff_reachable v₀ a.1).mp ha
    obtain ⟨_, hrb⟩ := (mem_reachableVertexSet_iff_reachable v₀ b.1).mp hb
    exact hra.symm.trans hrb

end SimplicialConnectivity

/-! ### 3. Section 1 Worked Example (`atids3.tex:114-125`) -/

section WorkedExampleSec1

/-- The simplicial complex `K = {{1},{2},{3},{4},{5},{6},{1,2},{3,5},{2,4},{1,4}}` from
Section 1 (`atids3.tex:114`). -/
def exampleKSec1 : PreAbstractSimplicialComplex ℕ :=
  simplicialClosure
    ({ ({1} : Finset ℕ), {2}, {3}, {4}, {5}, {6}, {1, 2}, {3, 5}, {2, 4}, {1, 4} })

/-- The active vertices of `exampleKSec1` are `{1, 2, 3, 4, 5, 6}`. -/
theorem exampleKSec1_activeVertices :
    activeVertices exampleKSec1 = ({1, 2, 3, 4, 5, 6} : Set ℕ) := by
  ext v
  simp only [activeVertices, exampleKSec1, mem_simplicialClosure_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.singleton_nonempty, true_and]
  constructor
  · rintro ⟨s, hs, hsub⟩
    have hv := Finset.singleton_subset_iff.mp hsub
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Finset.mem_singleton] at hv; simp [hv]
    · simp only [Finset.mem_singleton] at hv; simp [hv]
    · simp only [Finset.mem_singleton] at hv; simp [hv]
    · simp only [Finset.mem_singleton] at hv; simp [hv]
    · simp only [Finset.mem_singleton] at hv; simp [hv]
    · simp only [Finset.mem_singleton] at hv; simp [hv]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
  · intro hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{1}, Or.inl rfl, Finset.Subset.rfl⟩
    · exact ⟨{2}, Or.inr (Or.inl rfl), Finset.Subset.rfl⟩
    · exact ⟨{3}, Or.inr (Or.inr (Or.inl rfl)), Finset.Subset.rfl⟩
    · exact ⟨{4}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), Finset.Subset.rfl⟩
    · exact ⟨{5}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Finset.Subset.rfl⟩
    · exact ⟨{6}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), Finset.Subset.rfl⟩

private lemma mem_singleton_nat_iff (x z : ℕ) : z ∈ ({x} : Finset ℕ) ↔ z = x := by simp

private lemma mem_pair_nat_iff (x y z : ℕ) : z ∈ ({x, y} : Finset ℕ) ↔ z = x ∨ z = y := by simp

private lemma exampleKSec1_edge_mem_iff {a b : ℕ} (hab : a ≠ b) :
    (∃ e ∈ exampleKSec1, a ∈ e ∧ b ∈ e) ↔
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) ∨
      (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
      (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) := by
  simp only [exampleKSec1, mem_simplicialClosure_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, ⟨_, s, hs, hsub⟩, hae, hbe⟩
    have has : a ∈ s := hsub hae
    have hbs : b ∈ s := hsub hbe
    rcases hs with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
    · rw [h1, mem_singleton_nat_iff] at has hbs; exact absurd (has.trans hbs.symm) hab
    · rw [h2, mem_singleton_nat_iff] at has hbs; exact absurd (has.trans hbs.symm) hab
    · rw [h3, mem_singleton_nat_iff] at has hbs; exact absurd (has.trans hbs.symm) hab
    · rw [h4, mem_singleton_nat_iff] at has hbs; exact absurd (has.trans hbs.symm) hab
    · rw [h5, mem_singleton_nat_iff] at has hbs; exact absurd (has.trans hbs.symm) hab
    · rw [h6, mem_singleton_nat_iff] at has hbs; exact absurd (has.trans hbs.symm) hab
    · rw [h7, mem_pair_nat_iff] at has hbs
      rcases has with rfl | rfl <;> rcases hbs with rfl | rfl <;> simp_all
    · rw [h8, mem_pair_nat_iff] at has hbs
      rcases has with rfl | rfl <;> rcases hbs with rfl | rfl <;> simp_all
    · rw [h9, mem_pair_nat_iff] at has hbs
      rcases has with rfl | rfl <;> rcases hbs with rfl | rfl <;> simp_all
    · rw [h10, mem_pair_nat_iff] at has hbs
      rcases has with rfl | rfl <;> rcases hbs with rfl | rfl <;> simp_all
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨{1, 2}, ⟨Finset.insert_nonempty _ _, {1, 2}, by simp, Finset.Subset.rfl⟩, by simp⟩
    · exact ⟨{1, 2}, ⟨Finset.insert_nonempty _ _, {1, 2}, by simp, Finset.Subset.rfl⟩, by simp⟩
    · exact ⟨{3, 5}, ⟨Finset.insert_nonempty _ _, {3, 5}, by simp, Finset.Subset.rfl⟩, by simp⟩
    · exact ⟨{3, 5}, ⟨Finset.insert_nonempty _ _, {3, 5}, by simp, Finset.Subset.rfl⟩, by simp⟩
    · exact ⟨{2, 4}, ⟨Finset.insert_nonempty _ _, {2, 4}, by simp, Finset.Subset.rfl⟩, by simp⟩
    · exact ⟨{2, 4}, ⟨Finset.insert_nonempty _ _, {2, 4}, by simp, Finset.Subset.rfl⟩, by simp⟩
    · exact ⟨{1, 4}, ⟨Finset.insert_nonempty _ _, {1, 4}, by simp, Finset.Subset.rfl⟩, by simp⟩
    · exact ⟨{1, 4}, ⟨Finset.insert_nonempty _ _, {1, 4}, by simp, Finset.Subset.rfl⟩, by simp⟩

private lemma exampleKSec1_walk_closed {S : Set ℕ}
    (hstep : ∀ {a b : ℕ}, a ≠ b → (∃ e ∈ exampleKSec1, a ∈ e ∧ b ∈ e) → a ∈ S → b ∈ S)
    {x y : activeVertices exampleKSec1} (p : (activeOneSkeleton exampleKSec1).Walk x y)
    (hx : x.1 ∈ S) : y.1 ∈ S := by
  induction p with
  | nil => exact hx
  | @cons a b _ hab _ ih =>
    have hab' := activeOneSkeleton_adj_iff.mp hab
    exact ih (hstep (fun h ↦ hab'.1 (Subtype.ext h)) hab'.2 hx)

/-- First connected component in the Section 1 example (`atids3.tex:118`): `S₁ = {1, 2, 4}`. -/
theorem exampleKSec1_component_one :
    reachableVertexSet exampleKSec1 1 = ({1, 2, 4} : Set ℕ) := by
  have hv1 : (1 : ℕ) ∈ activeVertices exampleKSec1 := by rw [exampleKSec1_activeVertices]; simp
  ext w
  rw [mem_reachableVertexSet_iff_reachable ⟨1, hv1⟩ w]
  constructor
  · rintro ⟨_, ⟨p⟩⟩
    exact exampleKSec1_walk_closed (S := {1, 2, 4}) (fun hne hadj ha ↦ by
      have h := (exampleKSec1_edge_mem_iff hne).mp hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; omega) p (by simp)
  · intro hw
    have hw_act : w ∈ activeVertices exampleKSec1 := by
      rw [exampleKSec1_activeVertices]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
      omega
    refine ⟨hw_act, ?_⟩
    have hadj12 : (activeOneSkeleton exampleKSec1).Adj ⟨1, hv1⟩
        ⟨2, by rw [exampleKSec1_activeVertices]; simp⟩ :=
      activeOneSkeleton_adj_iff.mpr
        ⟨by simp, (exampleKSec1_edge_mem_iff (by norm_num)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    have hadj14 : (activeOneSkeleton exampleKSec1).Adj ⟨1, hv1⟩
        ⟨4, by rw [exampleKSec1_activeVertices]; simp⟩ :=
      activeOneSkeleton_adj_iff.mpr
        ⟨by simp, (exampleKSec1_edge_mem_iff (by norm_num)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact Reachable.refl _
    · exact hadj12.reachable
    · exact hadj14.reachable

/-- Second connected component in the Section 1 example (`atids3.tex:122`): `S₂ = {3, 5}`. -/
theorem exampleKSec1_component_two :
    reachableVertexSet exampleKSec1 3 = ({3, 5} : Set ℕ) := by
  have hv3 : (3 : ℕ) ∈ activeVertices exampleKSec1 := by rw [exampleKSec1_activeVertices]; simp
  ext w
  rw [mem_reachableVertexSet_iff_reachable ⟨3, hv3⟩ w]
  constructor
  · rintro ⟨_, ⟨p⟩⟩
    exact exampleKSec1_walk_closed (S := {3, 5}) (fun hne hadj ha ↦ by
      have h := (exampleKSec1_edge_mem_iff hne).mp hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; omega) p (by simp)
  · intro hw
    have hw_act : w ∈ activeVertices exampleKSec1 := by
      rw [exampleKSec1_activeVertices]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
      omega
    refine ⟨hw_act, ?_⟩
    have hadj35 : (activeOneSkeleton exampleKSec1).Adj ⟨3, hv3⟩
        ⟨5, by rw [exampleKSec1_activeVertices]; simp⟩ :=
      activeOneSkeleton_adj_iff.mpr
        ⟨by simp, (exampleKSec1_edge_mem_iff (by norm_num)).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Reachable.refl _
    · exact hadj35.reachable

/-- Third connected component in the Section 1 example (`atids3.tex:124`): `S₃ = {6}`. -/
theorem exampleKSec1_component_three :
    reachableVertexSet exampleKSec1 6 = ({6} : Set ℕ) := by
  have hv6 : (6 : ℕ) ∈ activeVertices exampleKSec1 := by rw [exampleKSec1_activeVertices]; simp
  ext w
  rw [mem_reachableVertexSet_iff_reachable ⟨6, hv6⟩ w]
  constructor
  · rintro ⟨_, ⟨p⟩⟩
    exact exampleKSec1_walk_closed (S := {6}) (fun hne hadj ha ↦ by
      have h := (exampleKSec1_edge_mem_iff hne).mp hadj
      simp only [Set.mem_singleton_iff] at ha ⊢; omega) p (by simp)
  · intro hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨hv6, Reachable.refl _⟩

/-- The Section 1 simplicial complex `exampleKSec1` is disconnected and has `3` connected
components (`atids3.tex:124`). -/
theorem exampleKSec1_component_count :
    ¬ (activeOneSkeleton exampleKSec1).Connected ∧
      Nat.card (activeOneSkeleton exampleKSec1).ConnectedComponent = 3 := by
  have hv1 : (1 : ℕ) ∈ activeVertices exampleKSec1 := by rw [exampleKSec1_activeVertices]; simp
  have hv3 : (3 : ℕ) ∈ activeVertices exampleKSec1 := by rw [exampleKSec1_activeVertices]; simp
  have hv6 : (6 : ℕ) ∈ activeVertices exampleKSec1 := by rw [exampleKSec1_activeVertices]; simp
  let c1 := (activeOneSkeleton exampleKSec1).connectedComponentMk ⟨1, hv1⟩
  let c2 := (activeOneSkeleton exampleKSec1).connectedComponentMk ⟨3, hv3⟩
  let c3 := (activeOneSkeleton exampleKSec1).connectedComponentMk ⟨6, hv6⟩
  have h12 : c1 ≠ c2 := by
    intro h
    have hmem : (3 : ℕ) ∈ reachableVertexSet exampleKSec1 1 :=
      (mem_reachableVertexSet_iff_reachable ⟨1, hv1⟩ 3).mpr ⟨hv3, ConnectedComponent.eq.mp h⟩
    rw [exampleKSec1_component_one] at hmem
    simp at hmem
  have h13 : c1 ≠ c3 := by
    intro h
    have hmem : (6 : ℕ) ∈ reachableVertexSet exampleKSec1 1 :=
      (mem_reachableVertexSet_iff_reachable ⟨1, hv1⟩ 6).mpr ⟨hv6, ConnectedComponent.eq.mp h⟩
    rw [exampleKSec1_component_one] at hmem
    simp at hmem
  have h23 : c2 ≠ c3 := by
    intro h
    have hmem : (6 : ℕ) ∈ reachableVertexSet exampleKSec1 3 :=
      (mem_reachableVertexSet_iff_reachable ⟨3, hv3⟩ 6).mpr ⟨hv6, ConnectedComponent.eq.mp h⟩
    rw [exampleKSec1_component_two] at hmem
    simp at hmem
  refine ⟨fun hconn ↦ h12 (ConnectedComponent.eq.mpr (hconn.preconnected _ _)), ?_⟩
  let f : Fin 3 ≃ (activeOneSkeleton exampleKSec1).ConnectedComponent :=
    Equiv.ofBijective (fun i ↦ match i with | 0 => c1 | 1 => c2 | 2 => c3)
      ⟨fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp only at hij <;>
          first | rfl | exact absurd hij h12 | exact absurd hij.symm h12
                | exact absurd hij h13 | exact absurd hij.symm h13
                | exact absurd hij h23 | exact absurd hij.symm h23,
       fun c ↦ by
        obtain ⟨v, rfl⟩ := c.exists_rep
        set x : ℕ := v.1
        have hv : x ∈ activeVertices exampleKSec1 := v.2
        rw [exampleKSec1_activeVertices] at hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with h | h | h | h | h | h
        · exact ⟨0, congrArg ((activeOneSkeleton exampleKSec1).connectedComponentMk)
            (Subtype.ext (show (1 : ℕ) = v.1 from h.symm))⟩
        · refine ⟨0, ConnectedComponent.eq.mpr ?_⟩
          have hr : x ∈ reachableVertexSet exampleKSec1 1 := by
            rw [exampleKSec1_component_one]; simp [h]
          exact ((mem_reachableVertexSet_iff_reachable ⟨1, hv1⟩ x).mp hr).2
        · exact ⟨1, congrArg ((activeOneSkeleton exampleKSec1).connectedComponentMk)
            (Subtype.ext (show (3 : ℕ) = v.1 from h.symm))⟩
        · refine ⟨0, ConnectedComponent.eq.mpr ?_⟩
          have hr : x ∈ reachableVertexSet exampleKSec1 1 := by
            rw [exampleKSec1_component_one]; simp [h]
          exact ((mem_reachableVertexSet_iff_reachable ⟨1, hv1⟩ x).mp hr).2
        · refine ⟨1, ConnectedComponent.eq.mpr ?_⟩
          have hr : x ∈ reachableVertexSet exampleKSec1 3 := by
            rw [exampleKSec1_component_two]; simp [h]
          exact ((mem_reachableVertexSet_iff_reachable ⟨3, hv3⟩ x).mp hr).2
        · exact ⟨2, congrArg ((activeOneSkeleton exampleKSec1).connectedComponentMk)
            (Subtype.ext (show (6 : ℕ) = v.1 from h.symm))⟩⟩
  rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]

end WorkedExampleSec1

end Papers.arxiv_2502_09958
