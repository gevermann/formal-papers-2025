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

public import PaperLib.Topology.Cardinal.IrreducibleMap
public import Mathlib.Dynamics.Minimal
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Separation.Regular

/-!
# Topological Map Properties and Characterizations

This module formalizes under standard Lean axioms the core topological map properties studied by
María Isabel Cortez and Till Hauser in *"A note on the structural stability of almost one-to-one
maps"* (`arXiv:2509.23015v1`), reusing `TopologicalSpace.IsIrreducibleMap` from `PaperLib` and
establishing equivalent characterizations, implications, coincidence on compact metrizable spaces,
and equivariant factor-map properties on minimal dynamical systems.

## Main declarations

* `Papers.arxiv_2509_23015.IsSemiOpenMap`: a map sending nonempty open sets to sets with
  nonempty interior.
* `Papers.arxiv_2509_23015.IsInjectivityPoint` and
  `Papers.arxiv_2509_23015.injectivityPoints`: points whose fiber is a singleton, and the set
  of all such points.
* `Papers.arxiv_2509_23015.IsAlmostOneToOne`: a continuous surjection whose set of injectivity
  points is dense in the domain.
* `Papers.arxiv_2509_23015.isSemiOpenMap_iff_forall_dense_preimage`: characterization of
  semi-open maps via density of preimages of dense sets.
* `Papers.arxiv_2509_23015.isIrreducibleMap_iff_exists_fiber_subset` and
  `Papers.arxiv_2509_23015.isIrreducibleMap_iff_exists_open_preimage_subset`: fiber and open
  preimage characterizations of irreducible continuous surjections.
* `Papers.arxiv_2509_23015.isIrreducibleMap_iff_isAlmostOneToOne`: equivalence of irreducibility
  and almost one-to-one on compact metrizable domains with Hausdorff codomains.
* `Papers.arxiv_2509_23015.isAlmostOneToOne_iff_isSemiOpenMap_and_dense_image` and
  `Papers.arxiv_2509_23015.isAlmostOneToOne_iff_dense_image_of_isMinimal`: relation to dense
  image of injectivity points and agreement for factor maps of minimal group actions.

## Source correspondence

* Section 1 (`main.tex`, lines 71–82): definitions and characterizations of semi-open, almost
  one-to-one, and irreducible maps, metrizable equivalence
  (`isIrreducibleMap_iff_isAlmostOneToOne`), and minimal factor maps
  (`isSemiOpenMap_of_isMinimal_equivariant`, `isAlmostOneToOne_iff_dense_image_of_isMinimal`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23015

open scoped Pointwise Topology

/-! ### Core Map Definitions and Basic API -/

section CoreDefs

/-- A map `π : X → Y` between topological spaces is *semi-open* if the image of every nonempty open
subset of `X` has nonempty interior in `Y`. -/
def IsSemiOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → (interior (π '' U)).Nonempty

/-- Definitional unfolding of `IsSemiOpenMap`. -/
theorem isSemiOpenMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) :
    IsSemiOpenMap π = ∀ U : Set X, IsOpen U → U.Nonempty → (interior (π '' U)).Nonempty :=
  rfl

@[simp, grind =]
theorem isSemiOpenMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} :
    IsSemiOpenMap π ↔ ∀ U : Set X, IsOpen U → U.Nonempty → (interior (π '' U)).Nonempty :=
  Iff.rfl

/-- The identity map on any topological space is semi-open. -/
protected theorem IsSemiOpenMap.id {X : Type*} [TopologicalSpace X] :
    IsSemiOpenMap (id : X → X) := by
  intro U hU hUne
  simpa [hU.interior_eq] using hUne

/-- A point `x : X` is an *injectivity point* of `π : X → Y` if `x` is the unique element in the
fiber of `π x`. -/
def IsInjectivityPoint {X Y : Type*} (π : X → Y) (x : X) : Prop :=
  π ⁻¹' {π x} = {x}

/-- Definitional unfolding of `IsInjectivityPoint`. -/
theorem isInjectivityPoint_def {X Y : Type*} (π : X → Y) (x : X) :
    IsInjectivityPoint π x = (π ⁻¹' {π x} = {x}) :=
  rfl

@[simp, grind =]
theorem isInjectivityPoint_iff {X Y : Type*} {π : X → Y} {x : X} :
    IsInjectivityPoint π x ↔ π ⁻¹' {π x} = {x} :=
  Iff.rfl

/-- Pointwise characterization of an injectivity point: every point with the same image under `π`
equals `x`. -/
theorem isInjectivityPoint_iff_forall_eq {X Y : Type*} {π : X → Y} {x : X} :
    IsInjectivityPoint π x ↔ ∀ x', π x' = π x → x' = x := by
  rw [isInjectivityPoint_iff, Set.ext_iff]
  refine ⟨fun h x' hx' ↦ (h x').mp hx', fun h x' ↦ ⟨fun hx' ↦ h x' hx', ?_⟩⟩
  rintro rfl
  rfl

/-- The set of injectivity points of a map `π : X → Y`. -/
def injectivityPoints {X Y : Type*} (π : X → Y) : Set X :=
  {x : X | IsInjectivityPoint π x}

/-- Definitional unfolding of `injectivityPoints`. -/
theorem injectivityPoints_def {X Y : Type*} (π : X → Y) :
    injectivityPoints π = {x : X | IsInjectivityPoint π x} :=
  rfl

@[simp, grind =]
theorem mem_injectivityPoints_iff {X Y : Type*} {π : X → Y} {x : X} :
    x ∈ injectivityPoints π ↔ IsInjectivityPoint π x :=
  Iff.rfl

/-- Membership in `injectivityPoints π` characterized by fiber uniqueness. -/
theorem mem_injectivityPoints_iff_forall_eq {X Y : Type*} {π : X → Y} {x : X} :
    x ∈ injectivityPoints π ↔ ∀ x', π x' = π x → x' = x :=
  isInjectivityPoint_iff_forall_eq

/-- Every injective map has the entire domain as its set of injectivity points. -/
theorem injectivityPoints_eq_univ_of_injective {X Y : Type*} {π : X → Y}
    (hπ : Function.Injective π) : injectivityPoints π = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ ↦ mem_injectivityPoints_iff_forall_eq.mpr fun _ hx ↦ hπ hx

/-- Any map `π` is injective on its set of injectivity points. -/
theorem injOn_injectivityPoints {X Y : Type*} {π : X → Y} :
    Set.InjOn π (injectivityPoints π) :=
  fun _ _ _ hx hxy ↦ (mem_injectivityPoints_iff_forall_eq.mp hx) _ hxy

/-- The full `π`-preimage of the image of `injectivityPoints π` equals `injectivityPoints π`. -/
@[simp, grind =]
theorem preimage_image_injectivityPoints {X Y : Type*} {π : X → Y} :
    π ⁻¹' (π '' injectivityPoints π) = injectivityPoints π := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨x₀, hx₀, hxx₀⟩
  obtain rfl : x = x₀ := (mem_injectivityPoints_iff_forall_eq.mp hx₀) x hxx₀.symm
  exact hx₀

/-- Any point whose `π`-image lies in `π '' injectivityPoints π` is itself an injectivity point. -/
theorem mem_injectivityPoints_of_apply_mem_image {X Y : Type*} {π : X → Y} {x : X}
    (hx : π x ∈ π '' injectivityPoints π) : x ∈ injectivityPoints π := by
  rwa [← preimage_image_injectivityPoints]

/-- If `s` consists of injectivity points of `π`, then `π '' s = π '' t` forces `s = t`. -/
theorem eq_of_image_eq_of_subset_injectivityPoints {X Y : Type*} {π : X → Y} {s t : Set X}
    (hs : s ⊆ injectivityPoints π) (himg : π '' s = π '' t) : s = t := by
  have ht : t ⊆ injectivityPoints π := fun x hx ↦
    mem_injectivityPoints_of_apply_mem_image <|
      Set.image_mono hs (himg ▸ Set.mem_image_of_mem π hx)
  exact injOn_injectivityPoints.image_eq_image_iff hs ht |>.mp himg

/-- A map `π : X → Y` between topological spaces is *almost one-to-one* if it is continuous,
surjective, and its set of injectivity points is dense in `X`. -/
def IsAlmostOneToOne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ Dense (injectivityPoints π)

/-- Definitional unfolding of `IsAlmostOneToOne`. -/
theorem isAlmostOneToOne_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) :
    IsAlmostOneToOne π = (Continuous π ∧ Function.Surjective π ∧ Dense (injectivityPoints π)) :=
  rfl

@[simp, grind =]
theorem isAlmostOneToOne_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} :
    IsAlmostOneToOne π ↔ Continuous π ∧ Function.Surjective π ∧ Dense (injectivityPoints π) :=
  Iff.rfl

/-- An almost one-to-one map is continuous. -/
theorem IsAlmostOneToOne.continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsAlmostOneToOne π) : Continuous π :=
  hπ.1

/-- An almost one-to-one map is surjective. -/
theorem IsAlmostOneToOne.surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsAlmostOneToOne π) : Function.Surjective π :=
  hπ.2.1

/-- The injectivity points of an almost one-to-one map form a dense subset of the domain. -/
theorem IsAlmostOneToOne.dense_injectivityPoints {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {π : X → Y} (hπ : IsAlmostOneToOne π) : Dense (injectivityPoints π) :=
  hπ.2.2

/-- For a continuous surjection `π`, being almost one-to-one is equivalent to density of
`injectivityPoints π`. -/
theorem isAlmostOneToOne_iff_of_continuous_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {π : X → Y} (hcont : Continuous π) (hsurj : Function.Surjective π) :
    IsAlmostOneToOne π ↔ Dense (injectivityPoints π) :=
  ⟨fun h ↦ h.dense_injectivityPoints, fun h ↦ ⟨hcont, hsurj, h⟩⟩

/-- Every homeomorphism is almost one-to-one. -/
theorem isAlmostOneToOne_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsAlmostOneToOne e :=
  ⟨e.continuous, e.surjective, by simp [injectivityPoints_eq_univ_of_injective e.injective]⟩

/-- The identity map on any topological space is almost one-to-one. -/
protected theorem IsAlmostOneToOne.id {X : Type*} [TopologicalSpace X] :
    IsAlmostOneToOne (id : X → X) :=
  isAlmostOneToOne_of_homeomorph (Homeomorph.refl X)

end CoreDefs

/-! ### Characterizations, Implications, Metrizable Coincidence, and Minimal Actions -/

section Characterizations

/-- A map between topological spaces is semi-open if and only if the preimage of every dense subset
of the codomain is dense in the domain. -/
theorem isSemiOpenMap_iff_forall_dense_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {π : X → Y} :
    IsSemiOpenMap π ↔ ∀ D : Set Y, Dense D → Dense (π ⁻¹' D) := by
  refine ⟨fun hπ D hD ↦ dense_iff_inter_open.mpr fun U hU hUne ↦ ?_,
    fun hpre U hU hUne ↦ ?_⟩
  · obtain ⟨y, hy_int, hyD⟩ := dense_iff_inter_open.mp hD _ isOpen_interior (hπ U hU hUne)
    obtain ⟨x, hxU, rfl⟩ := interior_subset hy_int
    exact ⟨x, hxU, hyD⟩
  · by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, interior_eq_empty_iff_dense_compl] at h_empty
    obtain ⟨x, hxU, hx_compl⟩ :=
      dense_iff_inter_open.mp (hpre _ h_empty) U hU hUne
    exact hx_compl (Set.mem_image_of_mem π hxU)

/-- Every open map between topological spaces is semi-open. -/
theorem isSemiOpenMap_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenMap π) : IsSemiOpenMap π := by
  intro U hU hUne
  rw [(hπ U hU).interior_eq]
  exact hUne.image π

/-- Every homeomorphism is semi-open. -/
theorem isSemiOpenMap_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsSemiOpenMap e :=
  isSemiOpenMap_of_isOpenMap e.isOpenMap

/-- A continuous surjection `π : X → Y` is irreducible if and only if every nonempty open subset
`U ⊆ X` contains an entire fiber `π ⁻¹' {y}`. -/
theorem isIrreducibleMap_iff_exists_fiber_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {π : X → Y} (hcont : Continuous π) (hsurj : Function.Surjective π) :
    TopologicalSpace.IsIrreducibleMap π ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ y : Y, π ⁻¹' {y} ⊆ U := by
  rw [TopologicalSpace.isIrreducibleMap_iff]
  simp only [hcont, hsurj, true_and]
  refine ⟨fun hirr U hU ⟨x₀, hx₀U⟩ ↦ ?_, fun hfib A hA hπA ↦ ?_⟩
  · have hcompl_ne : Uᶜ ≠ Set.univ := fun h ↦ (h ▸ Set.mem_univ x₀) hx₀U
    have himg_ne : π '' Uᶜ ≠ Set.univ := fun h ↦ hcompl_ne (hirr Uᶜ hU.isClosed_compl h)
    have hex : ∃ y : Y, y ∉ π '' Uᶜ := by
      by_contra hall
      push Not at hall
      exact himg_ne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨y, hy⟩ := hex
    refine ⟨y, fun x hx ↦ ?_⟩
    by_contra hxU
    exact hy ⟨x, hxU, hx⟩
  · by_contra hA_ne
    have hUne : Aᶜ.Nonempty := Set.nonempty_compl.mpr hA_ne
    obtain ⟨y, hy⟩ := hfib Aᶜ hA.isOpen_compl hUne
    have hy_mem : y ∈ π '' A := hπA ▸ Set.mem_univ y
    obtain ⟨x, hxA, rfl⟩ := hy_mem
    exact hy rfl hxA

/-- For a continuous surjection `π : X → Y` from a compact space `X` to a Hausdorff space `Y`,
irreducibility is equivalent to the existence, inside every nonempty open `U ⊆ X`, of the preimage
of a nonempty open subset `V ⊆ Y`. -/
theorem isIrreducibleMap_iff_exists_open_preimage_subset {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {π : X → Y}
    (hcont : Continuous π) (hsurj : Function.Surjective π) :
    TopologicalSpace.IsIrreducibleMap π ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ π ⁻¹' V ⊆ U := by
  rw [isIrreducibleMap_iff_exists_fiber_subset hcont hsurj]
  refine ⟨fun hfib U hU hUne ↦ ?_, fun hopen U hU hUne ↦ ?_⟩
  · obtain ⟨y, hyU⟩ := hfib U hU hUne
    have hclosed : IsClosed (π '' Uᶜ) := hcont.isClosedMap Uᶜ hU.isClosed_compl
    refine ⟨(π '' Uᶜ)ᶜ, hclosed.isOpen_compl, ⟨y, ?_⟩, fun x hx ↦ ?_⟩
    · rintro ⟨x, hxU, rfl⟩
      exact hxU (hyU rfl)
    · by_contra hxU
      exact hx (Set.mem_image_of_mem π hxU)
  · obtain ⟨V, _, ⟨y, hyV⟩, hVU⟩ := hopen U hU hUne
    refine ⟨y, fun x (hx : π x = y) ↦ hVU ?_⟩
    change π x ∈ V
    rwa [hx]

/-- Every almost one-to-one map between topological spaces is irreducible. -/
theorem IsAlmostOneToOne.isIrreducibleMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsAlmostOneToOne π) : TopologicalSpace.IsIrreducibleMap π := by
  rw [isIrreducibleMap_iff_exists_fiber_subset hπ.continuous hπ.surjective]
  intro U hU hUne
  obtain ⟨x, hxU, hx_inj⟩ := dense_iff_inter_open.mp hπ.dense_injectivityPoints U hU hUne
  refine ⟨π x, ?_⟩
  rw [isInjectivityPoint_iff.mp hx_inj]
  exact Set.singleton_subset_iff.mpr hxU

/-- Every irreducible map from a compact space to a Hausdorff space is semi-open. -/
theorem isSemiOpenMap_of_isIrreducibleMap {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπ : TopologicalSpace.IsIrreducibleMap π) :
    IsSemiOpenMap π := by
  intro U hU hUne
  obtain ⟨V, hVo, hVne, hVU⟩ :=
    (isIrreducibleMap_iff_exists_open_preimage_subset hπ.continuous hπ.surjective).mp hπ U hU hUne
  have hsub : V ⊆ π '' U := by
    calc
      V = π '' (π ⁻¹' V) := (hπ.surjective.image_preimage V).symm
      _ ⊆ π '' U := Set.image_mono hVU
  exact hVne.mono (interior_maximal hsub hVo)

/-- For maps from a compact metrizable space `X` to a Hausdorff space `Y`, irreducibility and being
almost one-to-one are equivalent. -/
theorem isIrreducibleMap_iff_isAlmostOneToOne {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [T2Space Y] {π : X → Y} :
    TopologicalSpace.IsIrreducibleMap π ↔ IsAlmostOneToOne π := by
  refine ⟨fun hπ ↦ ?_, fun hπ ↦ hπ.isIrreducibleMap⟩
  rw [isAlmostOneToOne_iff_of_continuous_surjective hπ.continuous hπ.surjective]
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let W : ℕ → Set X := fun n ↦
    ⋃ (V : Set Y) (_ : IsOpen V) (_ : ∃ z : X, π ⁻¹' V ⊆ Metric.ball z (1 / (n + 1 : ℝ))),
      π ⁻¹' V
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦
    isOpen_iUnion fun V ↦ isOpen_iUnion fun (hVo : IsOpen V) ↦
      isOpen_iUnion fun _ ↦ hVo.preimage hπ.continuous
  have hW_dense : ∀ n, Dense (W n) := by
    intro n
    refine dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦ ?_
    obtain ⟨r, hr, hballU⟩ := Metric.isOpen_iff.mp hU x hxU
    have hn_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    let ε : ℝ := min r (1 / (n + 1 : ℝ))
    have hε : 0 < ε := lt_min hr hn_pos
    obtain ⟨V, hVo, ⟨y, hyV⟩, hVsub⟩ :=
      (isIrreducibleMap_iff_exists_open_preimage_subset hπ.continuous hπ.surjective).mp hπ
        (Metric.ball x ε) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
    obtain ⟨x₀, rfl⟩ := hπ.surjective y
    have hx₀_pre : x₀ ∈ π ⁻¹' V := hyV
    have hsub_n : π ⁻¹' V ⊆ Metric.ball x (1 / (n + 1 : ℝ)) :=
      hVsub.trans (Metric.ball_subset_ball (min_le_right _ _))
    have hsub_U : π ⁻¹' V ⊆ U :=
      (hVsub.trans (Metric.ball_subset_ball (min_le_left _ _))).trans hballU
    exact ⟨x₀, hsub_U hx₀_pre, Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hVo,
      Set.mem_iUnion.mpr ⟨⟨x, hsub_n⟩, hx₀_pre⟩⟩⟩⟩
  have h_inter_dense : Dense (⋂ n : ℕ, W n) :=
    dense_iInter_of_isOpen_nat hW_open hW_dense
  refine h_inter_dense.mono fun x hx ↦ mem_injectivityPoints_iff_forall_eq.mpr fun x' hxx' ↦ ?_
  by_contra hne
  have hdist_pos : 0 < dist x' x := dist_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hdist_pos)
  have hxW : x ∈ W n := Set.mem_iInter.mp hx n
  simp only [W, Set.mem_iUnion] at hxW
  obtain ⟨V, _, ⟨z, hz⟩, hxV⟩ := hxW
  have hx'V : x' ∈ π ⁻¹' V := by
    change π x' ∈ V
    rwa [hxx']
  have hxz : dist x z < 1 / (n + 1 : ℝ) := Metric.mem_ball.mp (hz hxV)
  have hx'z : dist x' z < 1 / (n + 1 : ℝ) := Metric.mem_ball.mp (hz hx'V)
  have htri : dist x' x ≤ dist x' z + dist x z := dist_triangle_right x' x z
  linarith

/-- For a continuous surjection `π : X → Y` from a compact space `X` to a Hausdorff space `Y`,
`π` is almost one-to-one if and only if `π` is semi-open and `π '' injectivityPoints π` is dense
in `Y`. -/
theorem isAlmostOneToOne_iff_isSemiOpenMap_and_dense_image {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hcont : Continuous π) (hsurj : Function.Surjective π) :
    IsAlmostOneToOne π ↔ IsSemiOpenMap π ∧ Dense (π '' injectivityPoints π) := by
  refine ⟨fun hπ ↦ ⟨isSemiOpenMap_of_isIrreducibleMap hπ.isIrreducibleMap, ?_⟩,
    fun ⟨hsemi, hdense⟩ ↦ ?_⟩
  · exact hsurj.denseRange.dense_image hcont hπ.dense_injectivityPoints
  · rw [isAlmostOneToOne_iff_of_continuous_surjective hcont hsurj,
      ← preimage_image_injectivityPoints]
    exact isSemiOpenMap_iff_forall_dense_preimage.mp hsemi _ hdense

/-- Every continuous surjective `G`-equivariant factor map from a compact Hausdorff minimal
`G`-space `X` onto a Hausdorff `G`-space `Y` is semi-open. -/
theorem isSemiOpenMap_of_isMinimal_equivariant {G X Y : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    [TopologicalSpace Y] [T2Space Y]
    [MulAction G Y] [ContinuousConstSMul G Y]
    {π : X → Y} (hcont : Continuous π) (hsurj : Function.Surjective π)
    (hequiv : ∀ (g : G) (x : X), π (g • x) = g • π x) :
    IsSemiOpenMap π := by
  intro U hU ⟨x₀, hx₀U⟩
  obtain ⟨W, ⟨hW_mem, hWo⟩, hW_sub⟩ := (hasBasis_opens_closure x₀).mem_iff.mp (hU.mem_nhds hx₀U)
  obtain ⟨F, hF_cover⟩ :=
    isCompact_univ.exists_finite_cover_smul G hWo ⟨x₀, hW_mem⟩
  have hY_cover : (⋃ g ∈ F, g • (π '' closure W)) = (Set.univ : Set Y) := by
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    have hx_mem := hF_cover (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx_mem ⊢
    obtain ⟨g, hgF, z, hzW, rfl⟩ := hx_mem
    refine ⟨g, hgF, π z, Set.mem_image_of_mem π (subset_closure hzW), ?_⟩
    exact (hequiv g z).symm
  have hK_closed : IsClosed (π '' closure W) :=
    (isClosed_closure.isCompact.image hcont).isClosed
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hK_int_empty : interior (π '' closure W) = ∅ :=
    Set.eq_empty_of_subset (interior_mono (Set.image_mono hW_sub)) h_empty
  let S : Set (Set Y) := (fun g : G ↦ (g • (π '' closure W))ᶜ) '' (F : Set G)
  have hS_fin : S.Finite := F.finite_toSet.image _
  have hS_open : ∀ t ∈ S, IsOpen t := by
    rintro _ ⟨g, _, rfl⟩
    exact ((Homeomorph.smul g).isClosed_image.mpr hK_closed).isOpen_compl
  have hS_dense : ∀ t ∈ S, Dense t := by
    rintro _ ⟨g, _, rfl⟩
    rw [← interior_eq_empty_iff_dense_compl]
    change interior (Homeomorph.smul g '' (π '' closure W)) = ∅
    rw [← Homeomorph.image_interior, hK_int_empty, Set.image_empty]
  have h_sInter_dense : Dense (⋂₀ S) := hS_fin.dense_sInter hS_open hS_dense
  have h_sInter_empty : ⋂₀ S = ∅ := by
    rw [Set.sInter_image, ← Set.compl_iUnion₂]
    simp only [Finset.mem_coe, hY_cover, Set.compl_univ]
  rw [h_sInter_empty] at h_sInter_dense
  obtain ⟨_, _, hfalse⟩ :=
    dense_iff_inter_open.mp h_sInter_dense Set.univ isOpen_univ ⟨π x₀, trivial⟩
  exact hfalse

/-- For a continuous surjective `G`-equivariant factor map from a compact Hausdorff minimal
`G`-space `X` onto a Hausdorff `G`-space `Y`, being almost one-to-one is equivalent to density of
`π '' injectivityPoints π` in `Y`. -/
theorem isAlmostOneToOne_iff_dense_image_of_isMinimal {G X Y : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    [TopologicalSpace Y] [T2Space Y]
    [MulAction G Y] [ContinuousConstSMul G Y]
    {π : X → Y} (hcont : Continuous π) (hsurj : Function.Surjective π)
    (hequiv : ∀ (g : G) (x : X), π (g • x) = g • π x) :
    IsAlmostOneToOne π ↔ Dense (π '' injectivityPoints π) := by
  rw [isAlmostOneToOne_iff_isSemiOpenMap_and_dense_image hcont hsurj]
  exact and_iff_right (isSemiOpenMap_of_isMinimal_equivariant hcont hsurj hequiv)

end Characterizations

end Papers.arxiv_2509_23015
