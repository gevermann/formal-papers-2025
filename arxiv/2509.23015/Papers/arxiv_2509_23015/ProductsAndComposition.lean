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

public import Papers.arxiv_2509_23015.MapProperties

/-!
# Structural Stability Under Products, Composition, and Decomposition

This module formalizes under standard Lean axioms Section 4 of María Isabel Cortez and Till
Hauser, *"A note on the structural stability of almost one-to-one maps"* (`arXiv:2509.23015v1`),
covering stability of almost one-to-one, irreducible, open, and semi-open continuous surjections
under arbitrary Cartesian products as well as composition and decomposition laws.

## Main declarations

* `Papers.arxiv_2509_23015.injectivityPoints_pi_map`: characterization of injectivity points
  of `Pi.map π` as the product of coordinate injectivity points.
* `Papers.arxiv_2509_23015.isAlmostOneToOne_pi_map_iff`,
  `Papers.arxiv_2509_23015.isIrreducibleMap_pi_map_iff`,
  `Papers.arxiv_2509_23015.isOpenMap_pi_map_iff`, and
  `Papers.arxiv_2509_23015.isSemiOpenMap_pi_map_iff`: equivalences for arbitrary products of maps.
* `Papers.arxiv_2509_23015.injectivityPoints_comp_subset` and
  `Papers.arxiv_2509_23015.image_injectivityPoints_comp_subset`: injectivity-point inclusions for
  map compositions.
* `Papers.arxiv_2509_23015.isIrreducibleMap_comp_iff`,
  `Papers.arxiv_2509_23015.IsAlmostOneToOne.of_comp`,
  `Papers.arxiv_2509_23015.isAlmostOneToOne_comp_iff_of_metrizable`,
  `Papers.arxiv_2509_23015.isOpenMap_of_comp`,
  `Papers.arxiv_2509_23015.IsSemiOpenMap.comp`,
  `Papers.arxiv_2509_23015.isSemiOpenMap_of_comp`, and
  `Papers.arxiv_2509_23015.composition_decomposition_properties`: composition and decomposition
  laws for irreducible, almost one-to-one, open, and semi-open continuous surjections.

## Source correspondence

* Section 4 (`sec:productsDecompositionComposition`, `main.tex`, lines 273–321): product stability
  (`injectivityPoints_pi_map`, `isAlmostOneToOne_pi_map_iff`, `isIrreducibleMap_pi_map_iff`,
  `isOpenMap_pi_map_iff`, `isSemiOpenMap_pi_map_iff`) and composition/decomposition proposition
  (`isIrreducibleMap_comp_iff`, `IsAlmostOneToOne.of_comp`,
  `isAlmostOneToOne_comp_iff_of_metrizable`, `isOpenMap_of_comp`, `IsSemiOpenMap.comp`,
  `isSemiOpenMap_of_comp`, `composition_decomposition_properties`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23015

open scoped Topology

/-! ### Stability Under Arbitrary Products -/

section Products

private lemma continuous_update_coord {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    [DecidableEq I] (x₀ : ∀ i, X i) (j : I) : Continuous (Function.update x₀ j) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i = j
  · subst h
    simpa only [Function.update_self] using continuous_id'
  · simpa only [Function.update_of_ne h] using continuous_const

private lemma continuous_pi_map_iff {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] [∀ i, Nonempty (X i)]
    {π : ∀ i, X i → Y i} :
    Continuous (Pi.map π) ↔ ∀ i, Continuous (π i) := by
  refine ⟨fun hcont j ↦ ?_, Continuous.piMap⟩
  classical
  let x₀ : ∀ i, X i := fun i ↦ Classical.choice (inferInstanceAs (Nonempty (X i)))
  have hcomp : ((fun y : ∀ i, Y i ↦ y j) ∘ Pi.map π ∘ Function.update x₀ j) = π j := by
    ext a
    simp
  rw [← hcomp]
  exact (continuous_apply j).comp (hcont.comp (continuous_update_coord x₀ j))

private lemma surjective_pi_map_iff {I : Type*} {X Y : I → Type*} [∀ i, Nonempty (X i)]
    {π : ∀ i, X i → Y i} :
    Function.Surjective (Pi.map π) ↔ ∀ i, Function.Surjective (π i) := by
  refine ⟨fun hsurj j b ↦ ?_, Function.Surjective.piMap⟩
  classical
  let x₀ : ∀ i, X i := fun i ↦ Classical.choice (inferInstanceAs (Nonempty (X i)))
  obtain ⟨x, hx⟩ := hsurj (Function.update (Pi.map π x₀) j b)
  exact ⟨x j, by simpa using congr_fun hx j⟩

private lemma dense_univ_pi_iff {I : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)] {s : ∀ i, Set (X i)} :
    Dense (Set.univ.pi s) ↔ ∀ i, Dense (s i) := by
  refine ⟨fun hdense j a ↦ ?_, fun h ↦ dense_pi Set.univ fun i _ ↦ h i⟩
  classical
  let x₀ : ∀ i, X i := fun i ↦ Classical.choice (inferInstanceAs (Nonempty (X i)))
  have hmem : Function.update x₀ j a ∈ closure (Set.univ.pi s) := hdense _
  simpa using (mem_closure_pi.mp hmem) j (Set.mem_univ j)

private lemma piMap_image_preimage_eval {I : Type*} {X Y : I → Type*} {π : ∀ i, X i → Y i}
    (hsurj : ∀ i, Function.Surjective (π i)) (j : I) (V : Set (X j)) :
    Pi.map π '' ((fun x : ∀ i, X i ↦ x j) ⁻¹' V) =
      (fun y : ∀ i, Y i ↦ y j) ⁻¹' (π j '' V) := by
  classical
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxV, rfl⟩
    exact Set.mem_image_of_mem (π j) hxV
  · rintro ⟨v, hvV, hπv⟩
    choose z hz using fun i ↦ hsurj i (y i)
    refine ⟨Function.update z j v, by simp [hvV], ?_⟩
    ext i
    by_cases h : i = j
    · subst h
      simpa using hπv
    · simpa [Function.update_of_ne h] using hz i

/-- The injectivity points of an arbitrary product map `Pi.map π` are precisely the Cartesian
product of the injectivity points of the coordinate maps `π i`. -/
theorem injectivityPoints_pi_map {I : Type*} {X Y : I → Type*} (π : ∀ i, X i → Y i) :
    injectivityPoints (Pi.map π) = Set.univ.pi fun i ↦ injectivityPoints (π i) := by
  classical
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_const, mem_injectivityPoints_iff_forall_eq]
  refine ⟨fun hx i a ha ↦ ?_, fun hx x' hx' ↦ funext fun i ↦ hx i (x' i) (congr_fun hx' i)⟩
  have hupd : Pi.map π (Function.update x i a) = Pi.map π x := by
    ext j
    by_cases hij : j = i
    · subst hij
      simpa using ha
    · simp [Function.update_of_ne hij]
  simpa using congr_fun (hx (Function.update x i a) hupd) i

/-- On a family of nonempty topological spaces, the product map `Pi.map π` is almost one-to-one if
and only if every coordinate map `π i` is almost one-to-one. -/
theorem isAlmostOneToOne_pi_map_iff {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] [∀ i, Nonempty (X i)]
    {π : ∀ i, X i → Y i} :
    IsAlmostOneToOne (Pi.map π) ↔ ∀ i, IsAlmostOneToOne (π i) := by
  simp only [isAlmostOneToOne_iff, injectivityPoints_pi_map, continuous_pi_map_iff,
    surjective_pi_map_iff, dense_univ_pi_iff, forall_and]

/-- On a family of nonempty topological spaces, the product map `Pi.map π` is irreducible if and
only if every coordinate map `π i` is irreducible. -/
theorem isIrreducibleMap_pi_map_iff {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] [∀ i, Nonempty (X i)]
    {π : ∀ i, X i → Y i} :
    TopologicalSpace.IsIrreducibleMap (Pi.map π) ↔
      ∀ i, TopologicalSpace.IsIrreducibleMap (π i) := by
  classical
  refine ⟨fun hπ j ↦ ?_, TopologicalSpace.isIrreducibleMap_piMap⟩
  have hcont : ∀ i, Continuous (π i) := continuous_pi_map_iff.mp hπ.continuous
  have hsurj : ∀ i, Function.Surjective (π i) := surjective_pi_map_iff.mp hπ.surjective
  rw [isIrreducibleMap_iff_exists_fiber_subset (hcont j) (hsurj j)]
  intro V hVo ⟨v, hvV⟩
  let x₀ : ∀ i, X i := fun i ↦ Classical.choice (inferInstanceAs (Nonempty (X i)))
  let U : Set (∀ i, X i) := (fun x ↦ x j) ⁻¹' V
  have hUo : IsOpen U := hVo.preimage (continuous_apply j)
  have hUne : U.Nonempty := ⟨Function.update x₀ j v, by simp [U, hvV]⟩
  obtain ⟨y, hyU⟩ :=
    (isIrreducibleMap_iff_exists_fiber_subset hπ.continuous hπ.surjective).mp hπ U hUo hUne
  obtain ⟨z, rfl⟩ := hπ.surjective y
  refine ⟨π j (z j), fun a (ha : π j a = π j (z j)) ↦ ?_⟩
  have hmem : Function.update z j a ∈ Pi.map π ⁻¹' {Pi.map π z} := by
    change Pi.map π (Function.update z j a) = Pi.map π z
    ext i
    by_cases hij : i = j
    · subst hij
      simpa using ha
    · simp [Function.update_of_ne hij]
  simpa [U] using hyU hmem

/-- For a family of surjective maps on nonempty topological spaces, `Pi.map π` is an open map if
and only if every coordinate map `π i` is an open map. -/
theorem isOpenMap_pi_map_iff {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] [∀ i, Nonempty (X i)]
    {π : ∀ i, X i → Y i} (hsurj : ∀ i, Function.Surjective (π i)) :
    IsOpenMap (Pi.map π) ↔ ∀ i, IsOpenMap (π i) := by
  classical
  refine ⟨fun hopen j V hVo ↦ ?_, fun h ↦ IsOpenMap.piMap h (.of_forall hsurj)⟩
  let y₀ : ∀ i, Y i := fun i ↦ π i (Classical.choice (inferInstanceAs (Nonempty (X i))))
  have hpre_open : IsOpen ((fun y : ∀ i, Y i ↦ y j) ⁻¹' (π j '' V)) := by
    rw [← piMap_image_preimage_eval hsurj j V]
    exact hopen _ (hVo.preimage (continuous_apply j))
  have heq : Function.update y₀ j ⁻¹' ((fun y : ∀ i, Y i ↦ y j) ⁻¹' (π j '' V)) = π j '' V := by
    ext b
    simp
  rw [← heq]
  exact hpre_open.preimage (continuous_update_coord y₀ j)

/-- For a family of surjective maps on nonempty topological spaces, `Pi.map π` is semi-open if and
only if every coordinate map `π i` is semi-open. -/
theorem isSemiOpenMap_pi_map_iff {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] [∀ i, Nonempty (X i)]
    {π : ∀ i, X i → Y i} (hsurj : ∀ i, Function.Surjective (π i)) :
    IsSemiOpenMap (Pi.map π) ↔ ∀ i, IsSemiOpenMap (π i) := by
  classical
  refine ⟨fun hsemi j V hVo ⟨v, hvV⟩ ↦ ?_, fun h U hUo ⟨x, hxU⟩ ↦ ?_⟩
  · let x₀ : ∀ i, X i := fun i ↦ Classical.choice (inferInstanceAs (Nonempty (X i)))
    let U : Set (∀ i, X i) := (fun x ↦ x j) ⁻¹' V
    have hUo : IsOpen U := hVo.preimage (continuous_apply j)
    have hUne : U.Nonempty := ⟨Function.update x₀ j v, by simp [U, hvV]⟩
    obtain ⟨y, hy⟩ := hsemi U hUo hUne
    rw [piMap_image_preimage_eval hsurj j V, mem_interior_iff_mem_nhds] at hy
    have hcont_at : ContinuousAt (Function.update y j) (y j) :=
      (continuous_update_coord y j).continuousAt
    have hupd_self : Function.update y j (y j) = y := Function.update_eq_self j y
    rw [← hupd_self] at hy
    have heq : Function.update y j ⁻¹' ((fun y' : ∀ i, Y i ↦ y' j) ⁻¹' (π j '' V)) = π j '' V := by
      ext b
      simp
    have hmem : π j '' V ∈ 𝓝 (y j) := heq ▸ hcont_at hy
    exact ⟨y j, mem_interior_iff_mem_nhds.mpr hmem⟩
  · obtain ⟨F, u, hu_open, hu_sub⟩ := isOpen_pi_iff.mp hUo x hxU
    have himg_eq : Pi.map π '' ((F : Set I).pi u) = (F : Set I).pi fun i ↦ π i '' u i :=
      Set.piMap_image_pi (fun i _ ↦ hsurj i) u
    have hint_ne : ∀ i ∈ F, (interior (π i '' u i)).Nonempty := fun i hi ↦
      h i (u i) (hu_open i hi).1 ⟨x i, (hu_open i hi).2⟩
    choose w hw using fun i : F ↦ hint_ne i.1 i.2
    let y : ∀ i, Y i := fun i ↦ if hi : i ∈ F then w ⟨i, hi⟩ else π i (x i)
    have hy_mem : y ∈ interior (Pi.map π '' ((F : Set I).pi u)) := by
      rw [himg_eq, interior_pi_set F.finite_toSet]
      intro i hi
      have hiF : i ∈ F := Finset.mem_coe.mp hi
      simpa only [y, hiF, ↓reduceDIte] using hw ⟨i, hiF⟩
    exact ⟨y, interior_mono (Set.image_mono hu_sub) hy_mem⟩

end Products

/-! ### Composition and Decomposition Properties -/

section Composition

/-- Every injectivity point of a composite `ψ ∘ ϕ` is an injectivity point of the first factor
`ϕ`. -/
theorem injectivityPoints_comp_subset {X Y Z : Type*} {ϕ : X → Y} {ψ : Y → Z} :
    injectivityPoints (ψ ∘ ϕ) ⊆ injectivityPoints ϕ := by
  intro x hx
  rw [mem_injectivityPoints_iff_forall_eq] at hx ⊢
  intro x' hx'
  exact hx x' (congr_arg ψ hx')

/-- When `ϕ : X → Y` is surjective, `ϕ` maps injectivity points of `ψ ∘ ϕ` into injectivity points
of `ψ`. -/
theorem image_injectivityPoints_comp_subset {X Y Z : Type*} {ϕ : X → Y} {ψ : Y → Z}
    (hϕ_surj : Function.Surjective ϕ) :
    ϕ '' injectivityPoints (ψ ∘ ϕ) ⊆ injectivityPoints ψ := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_injectivityPoints_iff_forall_eq] at hx ⊢
  intro y' hy'
  obtain ⟨x', rfl⟩ := hϕ_surj y'
  exact congr_arg ϕ (hx x' hy')

/-- For continuous surjections `ϕ : X → Y` and `ψ : Y → Z` with `X` compact and `Y` Hausdorff, the
composite `ψ ∘ ϕ` is irreducible if and only if both `ϕ` and `ψ` are irreducible. -/
theorem isIrreducibleMap_comp_iff {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {ϕ : X → Y} {ψ : Y → Z}
    (hϕ_cont : Continuous ϕ) (hϕ_surj : Function.Surjective ϕ)
    (hψ_cont : Continuous ψ) (hψ_surj : Function.Surjective ψ) :
    TopologicalSpace.IsIrreducibleMap (ψ ∘ ϕ) ↔
      TopologicalSpace.IsIrreducibleMap ϕ ∧ TopologicalSpace.IsIrreducibleMap ψ := by
  refine ⟨fun hπ ↦ ⟨?_, ?_⟩, fun ⟨hϕ, hψ⟩ ↦ ?_⟩
  · refine ⟨hϕ_cont, hϕ_surj, fun A hA hϕA ↦
        hπ.eq_univ_of_isClosed_of_image_eq_univ hA ?_⟩
    rw [Set.image_comp, hϕA, Set.image_univ, hψ_surj.range_eq]
  · refine ⟨hψ_cont, hψ_surj, fun B hB hψB ↦ ?_⟩
    have hpre_univ : ϕ ⁻¹' B = Set.univ := by
      refine hπ.eq_univ_of_isClosed_of_image_eq_univ (hB.preimage hϕ_cont) ?_
      rw [Set.image_comp, hϕ_surj.image_preimage, hψB]
    rw [← hϕ_surj.image_preimage B, hpre_univ, Set.image_univ, hϕ_surj.range_eq]
  · refine ⟨hψ_cont.comp hϕ_cont, hψ_surj.comp hϕ_surj, fun A hA hπA ↦ ?_⟩
    have hϕA_closed : IsClosed (ϕ '' A) := hϕ_cont.isClosedMap A hA
    have hϕA_univ : ϕ '' A = Set.univ :=
      hψ.eq_univ_of_isClosed_of_image_eq_univ hϕA_closed (by rwa [← Set.image_comp])
    exact hϕ.eq_univ_of_isClosed_of_image_eq_univ hA hϕA_univ

/-- If `ϕ : X → Y` is a continuous surjection, `ψ : Y → Z` is continuous, and `ψ ∘ ϕ` is almost
one-to-one, then both `ϕ` and `ψ` are almost one-to-one. -/
theorem IsAlmostOneToOne.of_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {ϕ : X → Y} {ψ : Y → Z}
    (hϕ_cont : Continuous ϕ) (hϕ_surj : Function.Surjective ϕ) (hψ_cont : Continuous ψ)
    (hπ : IsAlmostOneToOne (ψ ∘ ϕ)) :
    IsAlmostOneToOne ϕ ∧ IsAlmostOneToOne ψ := by
  refine ⟨⟨hϕ_cont, hϕ_surj, hπ.dense_injectivityPoints.mono injectivityPoints_comp_subset⟩, ?_⟩
  refine ⟨hψ_cont, hπ.surjective.of_comp, ?_⟩
  exact (hϕ_surj.denseRange.dense_image hϕ_cont hπ.dense_injectivityPoints).mono
    (image_injectivityPoints_comp_subset hϕ_surj)

/-- For continuous surjections `ϕ : X → Y` and `ψ : Y → Z` with `X` compact metrizable and `Y`,
`Z` Hausdorff, `ψ ∘ ϕ` is almost one-to-one if and only if both `ϕ` and `ψ` are almost
one-to-one. -/
theorem isAlmostOneToOne_comp_iff_of_metrizable {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {ϕ : X → Y} {ψ : Y → Z}
    (hϕ_cont : Continuous ϕ) (hϕ_surj : Function.Surjective ϕ)
    (hψ_cont : Continuous ψ) (hψ_surj : Function.Surjective ψ) :
    IsAlmostOneToOne (ψ ∘ ϕ) ↔ IsAlmostOneToOne ϕ ∧ IsAlmostOneToOne ψ := by
  refine ⟨IsAlmostOneToOne.of_comp hϕ_cont hϕ_surj hψ_cont, fun ⟨hϕ, hψ⟩ ↦ ?_⟩
  rw [← isIrreducibleMap_iff_isAlmostOneToOne]
  exact (isIrreducibleMap_comp_iff hϕ_cont hϕ_surj hψ_cont hψ_surj).mpr
    ⟨hϕ.isIrreducibleMap, hψ.isIrreducibleMap⟩

/-- If `ϕ : X → Y` is a continuous surjection and `ψ ∘ ϕ` is an open map, then `ψ` is an open
map. -/
theorem isOpenMap_of_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {ϕ : X → Y} {ψ : Y → Z}
    (hϕ_cont : Continuous ϕ) (hϕ_surj : Function.Surjective ϕ)
    (hπ : IsOpenMap (ψ ∘ ϕ)) : IsOpenMap ψ := by
  intro V hVo
  have hopen := hπ (ϕ ⁻¹' V) (hVo.preimage hϕ_cont)
  rwa [Set.image_comp, hϕ_surj.image_preimage] at hopen

/-- The composition of two semi-open maps is semi-open. -/
theorem IsSemiOpenMap.comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {ϕ : X → Y} {ψ : Y → Z}
    (hϕ : IsSemiOpenMap ϕ) (hψ : IsSemiOpenMap ψ) : IsSemiOpenMap (ψ ∘ ϕ) := by
  rw [isSemiOpenMap_iff_forall_dense_preimage] at hϕ hψ ⊢
  intro D hD
  exact hϕ (ψ ⁻¹' D) (hψ D hD)

/-- If `ϕ : X → Y` is a continuous surjection and `ψ ∘ ϕ` is semi-open, then `ψ` is semi-open. -/
theorem isSemiOpenMap_of_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {ϕ : X → Y} {ψ : Y → Z}
    (hϕ_cont : Continuous ϕ) (hϕ_surj : Function.Surjective ϕ)
    (hπ : IsSemiOpenMap (ψ ∘ ϕ)) : IsSemiOpenMap ψ := by
  intro V hVo ⟨y, hyV⟩
  obtain ⟨x, rfl⟩ := hϕ_surj y
  have hne := hπ (ϕ ⁻¹' V) (hVo.preimage hϕ_cont) ⟨x, hyV⟩
  rwa [Set.image_comp, hϕ_surj.image_preimage] at hne

/-- Combined composition and decomposition laws for continuous surjections `ϕ : X → Y` and
`ψ : Y → Z` with `X` compact and `Y`, `Z` Hausdorff:
1. `ψ ∘ ϕ` is irreducible if and only if `ϕ` and `ψ` are irreducible;
2. if `ψ ∘ ϕ` is almost one-to-one then `ϕ` and `ψ` are almost one-to-one, with equivalence when
   `X` is metrizable;
3. openness is preserved under composition and descends from `ψ ∘ ϕ` to `ψ`;
4. semi-openness is preserved under composition and descends from `ψ ∘ ϕ` to `ψ`. -/
theorem composition_decomposition_properties {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z]
    {ϕ : X → Y} {ψ : Y → Z}
    (hϕ_cont : Continuous ϕ) (hϕ_surj : Function.Surjective ϕ)
    (hψ_cont : Continuous ψ) (hψ_surj : Function.Surjective ψ) :
    (TopologicalSpace.IsIrreducibleMap (ψ ∘ ϕ) ↔
        TopologicalSpace.IsIrreducibleMap ϕ ∧ TopologicalSpace.IsIrreducibleMap ψ) ∧
      ((IsAlmostOneToOne (ψ ∘ ϕ) → IsAlmostOneToOne ϕ ∧ IsAlmostOneToOne ψ) ∧
        (∀ [TopologicalSpace.MetrizableSpace X],
          IsAlmostOneToOne (ψ ∘ ϕ) ↔ IsAlmostOneToOne ϕ ∧ IsAlmostOneToOne ψ)) ∧
      ((IsOpenMap ϕ → IsOpenMap ψ → IsOpenMap (ψ ∘ ϕ)) ∧
        (IsOpenMap (ψ ∘ ϕ) → IsOpenMap ψ)) ∧
      ((IsSemiOpenMap ϕ → IsSemiOpenMap ψ → IsSemiOpenMap (ψ ∘ ϕ)) ∧
        (IsSemiOpenMap (ψ ∘ ϕ) → IsSemiOpenMap ψ)) :=
  ⟨isIrreducibleMap_comp_iff hϕ_cont hϕ_surj hψ_cont hψ_surj,
    ⟨IsAlmostOneToOne.of_comp hϕ_cont hϕ_surj hψ_cont,
      fun [TopologicalSpace.MetrizableSpace X] ↦
        isAlmostOneToOne_comp_iff_of_metrizable hϕ_cont hϕ_surj hψ_cont hψ_surj⟩,
    ⟨fun hϕ hψ ↦ hψ.comp hϕ, isOpenMap_of_comp hϕ_cont hϕ_surj⟩,
    ⟨IsSemiOpenMap.comp, isSemiOpenMap_of_comp hϕ_cont hϕ_surj⟩⟩

end Composition

end Papers.arxiv_2509_23015
