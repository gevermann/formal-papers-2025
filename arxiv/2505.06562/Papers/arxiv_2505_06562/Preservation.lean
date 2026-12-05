module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr, M. C.
   Sharma, "SC*-Normal spaces and some functions", arXiv:2505.06562,
   https://arxiv.org/abs/2505.06562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06562.GeneralizedClosedFunctions

/-!
# Preservation Theorems and Further Characterizations of $SC^*$-Normal Spaces

This module formalizes Section 5 ("Preservation theorems and other characterizations of
$SC^*$-normal spaces") of Tomar, Zulfeqarr, and Sharma ("SC*-Normal spaces and some functions",
arXiv:2505.06562), under standard Lean axioms:

1. **Seven-way characterization of $SC^*$-normality**: `IsSCStarOpen.isGSCStarOpen` and
   `isSCStarNormalSpace_seven_tfae`, establishing the equivalence of $SC^*$-normality,
   separation of disjoint closed sets by disjoint $gSC^*$-open sets, and interpolation by
   $SC^*$-open or $gSC^*$-open sets between closed/$g$-closed sets and open/$g$-open sets,
   together with the exported equivalences `isSCStarNormalSpace_iff_separated_gSCStarOpen`,
   `isSCStarNormalSpace_iff_gOpen_interpolation`, and
   `isSCStarNormalSpace_iff_gClosed_interpolation`.
2. **Normality from quasi-$SC^*$-closed surjections**:
   `normalSpace_of_continuous_quasiSCStarClosed_surjective` proving that every continuous,
   quasi-$SC^*$-closed surjective image of an $SC^*$-normal space is normal, alongside
   `discreteTopology_of_isQuasiSCStarClosedMap_surjective` showing that any quasi-$SC^*$-closed
   surjection forces the codomain topology to be discrete.
3. **Pullback preservation under closed injections**:
   `isSCStarNormalSpace_of_closed_injective_scStarGSCStarContinuous` and
   `isSCStarNormalSpace_of_closed_scStarIrresolute_injective` pulling back $SC^*$-normality
   along closed, injective, $SC^*$-$gSC^*$-continuous (respectively $SC^*$-irresolute) maps.
4. **Almost-$gSC^*$-closed characterizations and preservation from normal spaces**:
   `isAlmostGSCStarClosedMap_iff_regularOpen`, `isAlmostGSCStarClosedMap_closed_subset`,
   `isSCStarNormalSpace_of_continuous_almostGSCStarClosed_surjective`, and
   `isSCStarNormalSpace_of_continuous_scStarClosed_surjective`, plus benchmark instantiations on
   `WithTopology Bool ⊥` and the translation $x \mapsto x + 1$ on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2505_06562.IsSCStarOpen.isGSCStarOpen`: every $SC^*$-open subset is
  $gSC^*$-open.
- `Papers.arxiv_2505_06562.isSCStarNormalSpace_seven_tfae`,
  `Papers.arxiv_2505_06562.isSCStarNormalSpace_iff_separated_gSCStarOpen`,
  `Papers.arxiv_2505_06562.isSCStarNormalSpace_iff_gOpen_interpolation`,
  `Papers.arxiv_2505_06562.isSCStarNormalSpace_iff_gClosed_interpolation`: seven-way
  characterization of $SC^*$-normality and exported pairwise equivalences.
- `Papers.arxiv_2505_06562.normalSpace_of_continuous_quasiSCStarClosed_surjective`,
  `Papers.arxiv_2505_06562.discreteTopology_of_isQuasiSCStarClosedMap_surjective`:
  preservation of normality under continuous quasi-$SC^*$-closed surjections and codomain
  discreteness under quasi-$SC^*$-closed surjections.
- `Papers.arxiv_2505_06562.isSCStarNormalSpace_of_closed_injective_scStarGSCStarContinuous`,
  `Papers.arxiv_2505_06562.isSCStarNormalSpace_of_closed_scStarIrresolute_injective`: pullback
  preservation of $SC^*$-normality along closed injective $SC^*$-$gSC^*$-continuous and
  $SC^*$-irresolute maps.
- `Papers.arxiv_2505_06562.isAlmostGSCStarClosedMap_iff_regularOpen`,
  `Papers.arxiv_2505_06562.isAlmostGSCStarClosedMap_closed_subset`: regular-open and
  $SC^*$-open neighborhood characterizations of almost-$gSC^*$-closed maps.
- `Papers.arxiv_2505_06562.isSCStarNormalSpace_of_continuous_almostGSCStarClosed_surjective`,
  `Papers.arxiv_2505_06562.isSCStarNormalSpace_of_continuous_scStarClosed_surjective`:
  preservation of $SC^*$-normality from normal spaces under continuous surjective
  almost-$gSC^*$-closed and $SC^*$-closed maps, together with concrete benchmark instantiations.

## Source correspondence

- Theorem 5.1: `IsSCStarOpen.isGSCStarOpen`, `isSCStarNormalSpace_seven_tfae`,
  `isSCStarNormalSpace_iff_separated_gSCStarOpen`,
  `isSCStarNormalSpace_iff_gOpen_interpolation`, `isSCStarNormalSpace_iff_gClosed_interpolation`.
- Theorem 5.2: `normalSpace_of_continuous_quasiSCStarClosed_surjective`,
  `discreteTopology_of_isQuasiSCStarClosedMap_surjective`.
- Lemma 5.3: `isGSCStarOpen_iff_subset_scStarInterior` (in
  `Papers/arxiv_2505_06562/Preliminaries.lean`).
- Theorem 5.4: `isSCStarNormalSpace_of_closed_injective_scStarGSCStarContinuous`.
- Corollary 5.5: `isSCStarNormalSpace_of_closed_scStarIrresolute_injective`.
- Lemma 5.6: `isAlmostGSCStarClosedMap_iff_regularOpen`.
- Lemma 5.7: `isAlmostGSCStarClosedMap_closed_subset`.
- Theorem 5.8: `isSCStarNormalSpace_of_continuous_almostGSCStarClosed_surjective`.
- Corollary 5.9: `isSCStarNormalSpace_of_continuous_scStarClosed_surjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_06562

open Set
open TopologicalSpace (IsRegularOpen IsRegularClosed isRegularOpen_interior_closure
  isRegularOpen_compl_iff_isRegularClosed isRegularClosed_compl_iff_isRegularOpen)

section FurtherCharacterizations

/-- Every $SC^*$-open subset of a topological space is $gSC^*$-open. -/
theorem IsSCStarOpen.isGSCStarOpen {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsSCStarOpen A) : IsGSCStarOpen A :=
  isGSCStarOpen_iff.mpr <|
    isSCStarGClosed_iff_isGSCStarClosed.mp (IsSCStarClosed.isSCStarGClosed (isSCStarOpen_iff.mp hA))

/-- Seven-way characterization of $SC^*$-normal spaces via separation by disjoint $gSC^*$-open
sets and interpolation of $SC^*$-open or $gSC^*$-open sets between closed/$g$-closed subsets and
open/$g$-open supersets. -/
theorem isSCStarNormalSpace_seven_tfae (X : Type*) [TopologicalSpace X] :
    List.TFAE
      [IsSCStarNormalSpace X,
       ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
         ∃ U V : Set X, IsGSCStarOpen U ∧ IsGSCStarOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V,
       ∀ ⦃A B : Set X⦄, IsClosed A → IsOpen B → A ⊆ B →
         ∃ U : Set X, IsGSCStarOpen U ∧ closure A ⊆ U ∧ scStarClosure U ⊆ B,
       ∀ ⦃A B : Set X⦄, IsClosed A → IsGOpen B → A ⊆ B →
         ∃ U : Set X, IsSCStarOpen U ∧ A ⊆ U ∧ scStarClosure U ⊆ interior B,
       ∀ ⦃A B : Set X⦄, IsClosed A → IsGOpen B → A ⊆ B →
         ∃ G : Set X, IsGSCStarOpen G ∧ A ⊆ G ∧ scStarClosure G ⊆ interior B,
       ∀ ⦃A B : Set X⦄, IsGClosed A → IsOpen B → A ⊆ B →
         ∃ U : Set X, IsSCStarOpen U ∧ closure A ⊆ U ∧ scStarClosure U ⊆ B,
       ∀ ⦃A B : Set X⦄, IsGClosed A → IsOpen B → A ⊆ B →
         ∃ G : Set X, IsGSCStarOpen G ∧ closure A ⊆ G ∧ scStarClosure G ⊆ B] := by
  tfae_have 1 → 2 := by
    intro hX A B hA hB hAB
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := hX.scStar_normal hA hB hAB
    exact ⟨U, V, hU.isGSCStarOpen, hV.isGSCStarOpen, hAU, hBV, hUV⟩
  tfae_have 2 → 3 := by
    intro h A B hA hB hAB
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
      h hA hB.isClosed_compl (disjoint_compl_right.mono_left hAB)
    have hBint : Bᶜ ⊆ scStarInterior V :=
      isGSCStarOpen_iff_subset_scStarInterior.mp hV Bᶜ hB.isClosed_compl hBV
    have hUsub : U ⊆ (scStarInterior V)ᶜ :=
      hUV.subset_compl_right.trans (compl_subset_compl.mpr scStarInterior_subset)
    have hclosed : IsSCStarClosed (scStarInterior V)ᶜ :=
      isSCStarClosed_compl_iff.mpr isSCStarOpen_scStarInterior
    refine ⟨U, hU, hA.closure_eq.subset.trans hAU, ?_⟩
    exact (scStarClosure_minimal hUsub hclosed).trans (compl_subset_comm.mp hBint)
  tfae_have 3 → 5 := by
    intro h A B hA hB hAB
    have hAint : A ⊆ interior B := isGOpen_iff_subset_interior.mp hB A hA hAB
    obtain ⟨G, hG, hAG, hGB⟩ := h hA isOpen_interior hAint
    exact ⟨G, hG, subset_closure.trans hAG, hGB⟩
  tfae_have 5 → 4 := by
    intro h A B hA hB hAB
    obtain ⟨G, hG, hAG, hGB⟩ := h hA hB hAB
    refine ⟨scStarInterior G, isSCStarOpen_scStarInterior, ?_, ?_⟩
    · exact isGSCStarOpen_iff_subset_scStarInterior.mp hG A hA hAG
    · exact (scStarClosure_mono scStarInterior_subset).trans hGB
  tfae_have 4 → 3 := by
    intro h A B hA hB hAB
    obtain ⟨U, hU, hAU, hUB⟩ := h hA (IsOpen.isGOpen hB) hAB
    exact ⟨U, hU.isGSCStarOpen, hA.closure_eq.subset.trans hAU, hUB.trans interior_subset⟩
  tfae_have 4 → 1 := by
    intro h
    refine ⟨fun A B hA hB hAB ↦ ?_⟩
    obtain ⟨U, hU, hAU, hUB⟩ := h hA (IsOpen.isGOpen hB.isOpen_compl) hAB.subset_compl_right
    refine ⟨U, (scStarClosure U)ᶜ, hU, isSCStarOpen_compl_iff.mpr isSCStarClosed_scStarClosure,
      hAU, subset_compl_comm.mp (hUB.trans interior_subset),
      disjoint_compl_right.mono_left subset_scStarClosure⟩
  tfae_have 3 → 7 := by
    intro h A B hA hB hAB
    have hclB : closure A ⊆ B := isGClosed_iff.mp hA B hB hAB
    obtain ⟨G, hG, hAG, hGB⟩ := h isClosed_closure hB hclB
    exact ⟨G, hG, (closure_closure (s := A)).symm.subset.trans hAG, hGB⟩
  tfae_have 7 → 6 := by
    intro h A B hA hB hAB
    obtain ⟨G, hG, hAG, hGB⟩ := h hA hB hAB
    refine ⟨scStarInterior G, isSCStarOpen_scStarInterior, ?_, ?_⟩
    · exact isGSCStarOpen_iff_subset_scStarInterior.mp hG (closure A) isClosed_closure hAG
    · exact (scStarClosure_mono scStarInterior_subset).trans hGB
  tfae_have 6 → 3 := by
    intro h A B hA hB hAB
    obtain ⟨U, hU, hAU, hUB⟩ := h (IsClosed.isGClosed hA) hB hAB
    exact ⟨U, hU.isGSCStarOpen, hAU, hUB⟩
  tfae_finish

/-- A topological space is $SC^*$-normal if and only if any two disjoint closed subsets can be
separated by disjoint $gSC^*$-open subsets. -/
theorem isSCStarNormalSpace_iff_separated_gSCStarOpen {X : Type*} [TopologicalSpace X] :
    IsSCStarNormalSpace X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
        ∃ U V : Set X, IsGSCStarOpen U ∧ IsGSCStarOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  (isSCStarNormalSpace_seven_tfae X).out 1 2

/-- A topological space is $SC^*$-normal if and only if every closed subset $A$ of a $g$-open
subset $B$ admits an $SC^*$-open intermediate set $U$ with
$A \subseteq U \subseteq SC^*\text{-}\mathrm{cl}(U) \subseteq \mathrm{int}(B)$. -/
theorem isSCStarNormalSpace_iff_gOpen_interpolation {X : Type*} [TopologicalSpace X] :
    IsSCStarNormalSpace X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsGOpen B → A ⊆ B →
        ∃ U : Set X, IsSCStarOpen U ∧ A ⊆ U ∧ scStarClosure U ⊆ interior B :=
  (isSCStarNormalSpace_seven_tfae X).out 1 4

/-- A topological space is $SC^*$-normal if and only if every $g$-closed subset $A$ of an open
subset $B$ admits an $SC^*$-open intermediate set $U$ with
$\overline{A} \subseteq U \subseteq SC^*\text{-}\mathrm{cl}(U) \subseteq B$. -/
theorem isSCStarNormalSpace_iff_gClosed_interpolation {X : Type*} [TopologicalSpace X] :
    IsSCStarNormalSpace X ↔
      ∀ ⦃A B : Set X⦄, IsGClosed A → IsOpen B → A ⊆ B →
        ∃ U : Set X, IsSCStarOpen U ∧ closure A ⊆ U ∧ scStarClosure U ⊆ B :=
  (isSCStarNormalSpace_seven_tfae X).out 1 6

end FurtherCharacterizations

section Preservation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every continuous, quasi-$SC^*$-closed surjective image of an $SC^*$-normal space is
normal. -/
theorem normalSpace_of_continuous_quasiSCStarClosed_surjective
    {f : X → Y} (hf_cont : Continuous f) (hf_quasi : IsQuasiSCStarClosedMap f)
    (hf_surj : Function.Surjective f) (hX : IsSCStarNormalSpace X) : NormalSpace Y := by
  refine normalSpace_iff_exists_disjoint_isOpen.mpr fun M₁ M₂ hM₁ hM₂ hM₁₂ ↦ ?_
  obtain ⟨U₁, U₂, hU₁, hU₂, hMU₁, hMU₂, hU₁₂⟩ :=
    hX.scStar_normal (hM₁.preimage hf_cont) (hM₂.preimage hf_cont) (hM₁₂.preimage f)
  refine ⟨(f '' U₁ᶜ)ᶜ, (f '' U₂ᶜ)ᶜ,
    (hf_quasi (isSCStarClosed_compl_iff.mpr hU₁)).isOpen_compl,
    (hf_quasi (isSCStarClosed_compl_iff.mpr hU₂)).isOpen_compl, ?_, ?_, ?_⟩
  · intro y hyM₁
    rintro ⟨x, hxU₁, rfl⟩
    exact hxU₁ (hMU₁ hyM₁)
  · intro y hyM₂
    rintro ⟨x, hxU₂, rfl⟩
    exact hxU₂ (hMU₂ hyM₂)
  · refine disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    obtain ⟨x, rfl⟩ := hf_surj y
    have hx₁ : x ∈ U₁ := not_not.mp fun hx ↦ hy₁ (mem_image_of_mem f hx)
    have hx₂ : x ∈ U₂ := not_not.mp fun hx ↦ hy₂ (mem_image_of_mem f hx)
    exact disjoint_left.mp hU₁₂ hx₁ hx₂

/-- Every quasi-$SC^*$-closed surjection forces the codomain topological space to be
discrete. -/
theorem discreteTopology_of_isQuasiSCStarClosedMap_surjective
    {f : X → Y} (hf_quasi : IsQuasiSCStarClosedMap f) (hf_surj : Function.Surjective f) :
    DiscreteTopology Y := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun y ↦ ?_
  have hclosed : IsClosed (f '' (f ⁻¹' ({y}ᶜ : Set Y))) := hf_quasi (isSCStarClosed_all _)
  rw [hf_surj.image_preimage] at hclosed
  exact isClosed_compl_iff.mp hclosed

/-- If $f : X \to Y$ is a closed, injective, $SC^*$-$gSC^*$-continuous map and $Y$ is
$SC^*$-normal, then $X$ is $SC^*$-normal. -/
theorem isSCStarNormalSpace_of_closed_injective_scStarGSCStarContinuous
    {f : X → Y} (hf_closed : IsClosedMap f) (hf_inj : Function.Injective f)
    (hf_cont : IsSCStarGSCStarContinuous f) (hY : IsSCStarNormalSpace Y) :
    IsSCStarNormalSpace X := by
  refine ⟨fun N₁ N₂ hN₁ hN₂ hN₁₂ ↦ ?_⟩
  obtain ⟨V₁, V₂, hV₁, hV₂, hNV₁, hNV₂, hV₁₂⟩ :=
    hY.scStar_normal (hf_closed N₁ hN₁) (hf_closed N₂ hN₂)
      (disjoint_image_of_injective hf_inj hN₁₂)
  have hpre₁ : IsGSCStarOpen (f ⁻¹' V₁) :=
    (isSCStarGSCStarContinuous_iff_preimage_open.mp hf_cont) hV₁
  have hpre₂ : IsGSCStarOpen (f ⁻¹' V₂) :=
    (isSCStarGSCStarContinuous_iff_preimage_open.mp hf_cont) hV₂
  refine ⟨scStarInterior (f ⁻¹' V₁), scStarInterior (f ⁻¹' V₂),
    isSCStarOpen_scStarInterior, isSCStarOpen_scStarInterior,
    isGSCStarOpen_iff_subset_scStarInterior.mp hpre₁ N₁ hN₁ (image_subset_iff.mp hNV₁),
    isGSCStarOpen_iff_subset_scStarInterior.mp hpre₂ N₂ hN₂ (image_subset_iff.mp hNV₂),
    (hV₁₂.preimage f).mono scStarInterior_subset scStarInterior_subset⟩

/-- If $f : X \to Y$ is a closed, $SC^*$-irresolute, injective map and $Y$ is $SC^*$-normal, then
$X$ is $SC^*$-normal. -/
theorem isSCStarNormalSpace_of_closed_scStarIrresolute_injective
    {f : X → Y} (hf_closed : IsClosedMap f) (hf_irr : IsSCStarIrresolute f)
    (hf_inj : Function.Injective f) (hY : IsSCStarNormalSpace Y) :
    IsSCStarNormalSpace X :=
  isSCStarNormalSpace_of_closed_injective_scStarGSCStarContinuous
    hf_closed hf_inj hf_irr.isSCStarGSCStarContinuous hY

/-- Characterization of almost-$gSC^*$-closed maps: $f : X \to Y$ is almost-$gSC^*$-closed if and
only if whenever $f^{-1}(B) \subseteq U$ for $B \subseteq Y$ and regular open $U \subseteq X$,
there exists a $gSC^*$-open set $V \subseteq Y$ with $B \subseteq V$ and
$f^{-1}(V) \subseteq U$. -/
theorem isAlmostGSCStarClosedMap_iff_regularOpen (f : X → Y) :
    IsAlmostGSCStarClosedMap f ↔
      ∀ ⦃B : Set Y⦄ ⦃U : Set X⦄, IsRegularOpen U → f ⁻¹' B ⊆ U →
        ∃ V : Set Y, IsGSCStarOpen V ∧ B ⊆ V ∧ f ⁻¹' V ⊆ U := by
  refine ⟨fun hf B U hU hBU ↦ ?_, fun h K hK ↦ ?_⟩
  · have hUc : IsRegularClosed Uᶜ := isRegularClosed_compl_iff_isRegularOpen.mpr hU
    refine ⟨(f '' Uᶜ)ᶜ, isGSCStarOpen_compl_iff.mpr (hf hUc), ?_, ?_⟩
    · intro y hyB
      rintro ⟨x, hxU, rfl⟩
      exact hxU (hBU hyB)
    · intro x hx
      exact not_not.mp fun hxU ↦ hx (mem_image_of_mem f hxU)
  · have hpre : f ⁻¹' (f '' K)ᶜ ⊆ Kᶜ := fun x hx hxK ↦ hx (mem_image_of_mem f hxK)
    obtain ⟨V, hV, hKV, hfVK⟩ := h (isRegularOpen_compl_iff_isRegularClosed.mpr hK) hpre
    have heq : f '' K = Vᶜ := by
      refine Subset.antisymm ?_ (compl_subset_comm.mp hKV)
      exact image_subset_iff.mpr (subset_compl_comm.mp hfVK)
    exact heq ▸ isGSCStarClosed_compl_iff.mpr hV

/-- If $f : X \to Y$ is almost-$gSC^*$-closed and $f^{-1}(M) \subseteq U$ for a closed subset
$M \subseteq Y$ and a regular open subset $U \subseteq X$, then there exists an $SC^*$-open
subset $V \subseteq Y$ with $M \subseteq V$ and $f^{-1}(V) \subseteq U$. -/
theorem isAlmostGSCStarClosedMap_closed_subset {f : X → Y}
    (hf : IsAlmostGSCStarClosedMap f) {M : Set Y} {U : Set X}
    (hM : IsClosed M) (hU : IsRegularOpen U) (hsub : f ⁻¹' M ⊆ U) :
    ∃ V : Set Y, IsSCStarOpen V ∧ M ⊆ V ∧ f ⁻¹' V ⊆ U := by
  obtain ⟨W, hW, hMW, hfWU⟩ := (isAlmostGSCStarClosedMap_iff_regularOpen f).mp hf hU hsub
  exact ⟨scStarInterior W, isSCStarOpen_scStarInterior,
    isGSCStarOpen_iff_subset_scStarInterior.mp hW M hM hMW,
    (preimage_mono scStarInterior_subset).trans hfWU⟩

/-- Every continuous, almost-$gSC^*$-closed surjective image of a normal space is
$SC^*$-normal. -/
theorem isSCStarNormalSpace_of_continuous_almostGSCStarClosed_surjective
    {f : X → Y} (hf_cont : Continuous f) (hf_alm : IsAlmostGSCStarClosedMap f)
    (hf_surj : Function.Surjective f) (hX : NormalSpace X) : IsSCStarNormalSpace Y := by
  refine ⟨fun M₁ M₂ hM₁ hM₂ hM₁₂ ↦ ?_⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hMU₁, hMU₂, hU₁₂⟩ :=
    normalSpace_iff_exists_disjoint_isOpen.mp hX
      (hM₁.preimage hf_cont) (hM₂.preimage hf_cont) (hM₁₂.preimage f)
  have hG₁ : IsRegularOpen (interior (closure U₁)) := isRegularOpen_interior_closure U₁
  have hG₂ : IsRegularOpen (interior (closure U₂)) := isRegularOpen_interior_closure U₂
  have hdisj₁ : Disjoint (interior (closure U₁)) U₂ :=
    (hU₁₂.closure_left hU₂).mono_left interior_subset
  have hdisjG : Disjoint (interior (closure U₁)) (interior (closure U₂)) :=
    (hdisj₁.closure_right isOpen_interior).mono_right interior_subset
  obtain ⟨V₁, hV₁, hMV₁, hfV₁⟩ := isAlmostGSCStarClosedMap_closed_subset hf_alm hM₁ hG₁
    (hMU₁.trans hU₁.subset_interior_closure)
  obtain ⟨V₂, hV₂, hMV₂, hfV₂⟩ := isAlmostGSCStarClosedMap_closed_subset hf_alm hM₂ hG₂
    (hMU₂.trans hU₂.subset_interior_closure)
  refine ⟨V₁, V₂, hV₁, hV₂, hMV₁, hMV₂, disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf_surj y
  exact disjoint_left.mp hdisjG (hfV₁ hy₁) (hfV₂ hy₂)

/-- Every continuous, $SC^*$-closed surjective image of a normal space is $SC^*$-normal. -/
theorem isSCStarNormalSpace_of_continuous_scStarClosed_surjective
    {f : X → Y} (hf_cont : Continuous f) (hf_closed : IsSCStarClosedMap f)
    (hf_surj : Function.Surjective f) (hX : NormalSpace X) : IsSCStarNormalSpace Y :=
  isSCStarNormalSpace_of_continuous_almostGSCStarClosed_surjective
    hf_cont hf_closed.isAlmostGSCStarClosedMap hf_surj hX

end Preservation

section BenchmarkInstantiations

private lemma addOneReal_continuous : Continuous (fun x : ℝ ↦ x + 1) :=
  continuous_id.add continuous_const

private lemma addOneReal_bijective : Function.Bijective (fun x : ℝ ↦ x + 1) :=
  ⟨fun _ _ h ↦ add_right_cancel h, fun y ↦ ⟨y - 1, sub_add_cancel y 1⟩⟩

private lemma addOneReal_isClosedMap : IsClosedMap (fun x : ℝ ↦ x + 1) := by
  have hcont : Continuous (fun y : ℝ ↦ y - 1) := continuous_id.sub continuous_const
  exact IsClosedMap.of_inverse hcont
    (fun y ↦ sub_add_cancel y 1) (fun x ↦ add_sub_cancel_right x 1)

/-- Benchmark instantiation of preservation of normality under a continuous,
quasi-$SC^*$-closed surjection on the identity map of `WithTopology Bool ⊥`. -/
theorem normalSpace_withTopology_bool_bot_via_quasiSCStarClosed :
    NormalSpace (WithTopology Bool ⊥) :=
  normalSpace_of_continuous_quasiSCStarClosed_surjective
    continuous_id
    isQuasiSCStarClosedMap_id_withTopology_bool_bot
    Function.surjective_id
    (isSCStarNormalSpace_all (WithTopology Bool ⊥))

/-- Benchmark instantiation showing that the identity surjection on `WithTopology Bool ⊥`
forces a discrete codomain via quasi-$SC^*$-closedness. -/
theorem discreteTopology_withTopology_bool_bot_via_quasiSCStarClosed :
    DiscreteTopology (WithTopology Bool ⊥) :=
  discreteTopology_of_isQuasiSCStarClosedMap_surjective
    isQuasiSCStarClosedMap_id_withTopology_bool_bot
    Function.surjective_id

/-- Benchmark instantiation of pullback preservation of $SC^*$-normality along the closed,
injective, $SC^*$-$gSC^*$-continuous translation $x \mapsto x + 1$ on $\mathbb{R}$. -/
theorem isSCStarNormalSpace_real_via_closed_injective_scStarGSCStarContinuous_add_one :
    IsSCStarNormalSpace ℝ :=
  isSCStarNormalSpace_of_closed_injective_scStarGSCStarContinuous
    addOneReal_isClosedMap
    addOneReal_bijective.injective
    (isSCStarGSCStarContinuous_all (fun x : ℝ ↦ x + 1))
    isSCStarNormalSpace_real

/-- Benchmark instantiation of pullback preservation of $SC^*$-normality along the closed,
$SC^*$-irresolute, injective translation $x \mapsto x + 1$ on $\mathbb{R}$. -/
theorem isSCStarNormalSpace_real_via_closed_scStarIrresolute_injective_add_one :
    IsSCStarNormalSpace ℝ :=
  isSCStarNormalSpace_of_closed_scStarIrresolute_injective
    addOneReal_isClosedMap
    (isSCStarIrresolute_all (fun x : ℝ ↦ x + 1))
    addOneReal_bijective.injective
    isSCStarNormalSpace_real

/-- Benchmark instantiation of preservation of $SC^*$-normality from a normal space along the
continuous, almost-$gSC^*$-closed surjective translation $x \mapsto x + 1$ on $\mathbb{R}$. -/
theorem isSCStarNormalSpace_real_via_continuous_almostGSCStarClosed_surjective_add_one :
    IsSCStarNormalSpace ℝ :=
  isSCStarNormalSpace_of_continuous_almostGSCStarClosed_surjective
    addOneReal_continuous
    (isAlmostGSCStarClosedMap_all (fun x : ℝ ↦ x + 1))
    addOneReal_bijective.surjective
    (inferInstance : NormalSpace ℝ)

/-- Benchmark instantiation of preservation of $SC^*$-normality from a normal space along the
continuous, $SC^*$-closed surjective translation $x \mapsto x + 1$ on $\mathbb{R}$. -/
theorem isSCStarNormalSpace_real_via_continuous_scStarClosed_surjective_add_one :
    IsSCStarNormalSpace ℝ :=
  isSCStarNormalSpace_of_continuous_scStarClosed_surjective
    addOneReal_continuous
    (isSCStarClosedMap_all (fun x : ℝ ↦ x + 1))
    addOneReal_bijective.surjective
    (inferInstance : NormalSpace ℝ)

end BenchmarkInstantiations

end Papers.arxiv_2505_06562
