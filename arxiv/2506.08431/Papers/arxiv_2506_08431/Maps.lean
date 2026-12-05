module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr,
   M. C. Sharma, "Softly $\pi g\widehat{D}$-Normal Spaces", arXiv:2506.08431 (v1),
   https://arxiv.org/abs/2506.08431 (DOI: 10.5281/zenodo.15551191). Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08431.RealPiOpen
public import Papers.arxiv_2506_08431.SoftlyNormal

/-!
# Generalized Closed Maps and Preservation Theorems (`arXiv:2506.08431v1`, Sections 4–5)

Formalizes the general map theory from Sections 4–5 of Neeraj Kumar Tomar, Fahed Zulfeqarr, and
M. C. Sharma, *Softly $\pi g\widehat{D}$-Normal Spaces* (`arXiv:2506.08431v1`), using the map
classes defined in `Papers.«arxiv-2506.08431».Defs`:

- **Section 4 diagram**: all ten implication theorems relating closed, $\alpha$-closed,
  $g\alpha$-closed, $\pi g\alpha$-closed, almost closed, almost $\widehat{D}$-closed, almost
  $g\widehat{D}$-closed, and almost $\pi g\widehat{D}$-closed maps.
- **Preimage and sharp repaired `Theorem 4.4`**: preimage preservation of $\pi$-open and
  $\pi$-closed sets under almost $\pi$-continuous maps, closed preimages of $\pi$-closed sets
  under almost continuous maps, and sharp image preservation of $\pi g$-closed and
  $\widehat{D}$-closure-controlled $\pi g\widehat{D}$-closed sets.
- **Neighborhood and interior characterizations**: `Theorem 4.5` / `Lemma 5.4`
  (`isAlmostPiGDHatClosedMap_iff`), `Lemma 5.2` forward
  (`subset_piGDHatInterior_of_isPiGDHatOpen_of_subset`), and
  `IsAlmostClosedMap.isAlmostPiGDHatClosedMap`.
- **Section 5 preservation theorems**: `Corollary 5.8` (preservation of quasi-normality, soft
  normality, mild normality, and soft $\pi g\widehat{D}$-normality under almost continuous, almost
  closed surjections from normal spaces), strengthened genuine `Theorem 5.6` and `Theorem 5.7`
  under `IsQuasiNormal X` (together with `IsSoftlyPiGDHatNormal` companion theorems), `Theorem 5.5`
  (backward preservation of soft normality and soft $\pi g\widehat{D}$-normality under almost
  continuous / almost $\pi g\widehat{D}$-continuous, $rc$-preserving injections), generalized
  unconditional `IsSoftlyPiGDHatNormal` statements for `Theorem 5.1`, `Corollary 5.3`, and
  `Theorems 5.5–5.7`, and the non-degenerate real-line witness `sec5_preservation_real_witness`.

All declarations live strictly in `namespace Papers.«arxiv-2506.08431»` and rely only on standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2506_08431

open Set TopologicalSpace

/-! ### Implication diagram (`10` implications, Section 4) -/

section DiagramImplications

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every closed map is almost closed. -/
theorem isAlmostClosedMap_of_isClosedMap {f : X → Y} (hf : IsClosedMap f) :
    IsAlmostClosedMap f :=
  isAlmostClosedMap_iff.mpr fun F hF ↦ hf F hF.isClosed

/-- Every $\alpha$-closed map is almost $\widehat{D}$-closed. -/
theorem IsAlphaClosedMap.isAlmostDHatClosedMap {f : X → Y} (hf : IsAlphaClosedMap f) :
    IsAlmostDHatClosedMap f :=
  isAlmostDHatClosedMap_iff.mpr fun F hF ↦
    isDHatClosed_of_isAlphaClosed (isAlphaClosedMap_iff.mp hf F hF.isClosed)

/-- Every $g\alpha$-closed map is almost $g\widehat{D}$-closed. -/
theorem IsGAlphaClosedMap.isAlmostGDHatClosedMap {f : X → Y} (hf : IsGAlphaClosedMap f) :
    IsAlmostGDHatClosedMap f :=
  isAlmostGDHatClosedMap_iff.mpr fun F hF ↦
    (isGAlphaClosedMap_iff.mp hf F hF.isClosed).isAlphaGClosed.isGDHatClosed

/-- Every $\pi g\alpha$-closed map is almost $\pi g\widehat{D}$-closed. -/
theorem IsPiGAlphaClosedMap.isAlmostPiGDHatClosedMap {f : X → Y}
    (hf : IsPiGAlphaClosedMap f) : IsAlmostPiGDHatClosedMap f :=
  isAlmostPiGDHatClosedMap_iff_forall.mpr fun F hF ↦
    (isPiGAlphaClosedMap_iff.mp hf F hF.isClosed).isPiGDHatClosed

/-- Every closed map is $\alpha$-closed. -/
theorem isAlphaClosedMap_of_isClosedMap {f : X → Y} (hf : IsClosedMap f) :
    IsAlphaClosedMap f :=
  isAlphaClosedMap_iff.mpr fun F hF ↦ (hf F hF).isAlphaClosed

/-- Every $\alpha$-closed map is $g\alpha$-closed. -/
theorem IsAlphaClosedMap.isGAlphaClosedMap {f : X → Y} (hf : IsAlphaClosedMap f) :
    IsGAlphaClosedMap f :=
  isGAlphaClosedMap_iff.mpr fun F hF ↦
    isGAlphaClosed_of_isAlphaClosed (isAlphaClosedMap_iff.mp hf F hF)

/-- Every $g\alpha$-closed map is $\pi g\alpha$-closed. -/
theorem IsGAlphaClosedMap.isPiGAlphaClosedMap {f : X → Y} (hf : IsGAlphaClosedMap f) :
    IsPiGAlphaClosedMap f :=
  isPiGAlphaClosedMap_iff.mpr fun F hF ↦ (isGAlphaClosedMap_iff.mp hf F hF).isPiGAlphaClosed

/-- Every almost closed map is almost $\widehat{D}$-closed. -/
theorem IsAlmostClosedMap.isAlmostDHatClosedMap {f : X → Y} (hf : IsAlmostClosedMap f) :
    IsAlmostDHatClosedMap f :=
  isAlmostDHatClosedMap_iff.mpr fun F hF ↦
    isDHatClosed_of_isAlphaClosed (isAlmostClosedMap_iff.mp hf F hF).isAlphaClosed

/-- Every almost $\widehat{D}$-closed map is almost $g\widehat{D}$-closed. -/
theorem IsAlmostDHatClosedMap.isAlmostGDHatClosedMap {f : X → Y}
    (hf : IsAlmostDHatClosedMap f) : IsAlmostGDHatClosedMap f :=
  isAlmostGDHatClosedMap_iff.mpr fun F hF ↦ (isAlmostDHatClosedMap_iff.mp hf F hF).isGDHatClosed

/-- Every almost $g\widehat{D}$-closed map is almost $\pi g\widehat{D}$-closed. -/
theorem IsAlmostGDHatClosedMap.isAlmostPiGDHatClosedMap {f : X → Y}
    (hf : IsAlmostGDHatClosedMap f) : IsAlmostPiGDHatClosedMap f :=
  isAlmostPiGDHatClosedMap_iff_forall.mpr fun F hF ↦
    (isAlmostGDHatClosedMap_iff.mp hf F hF).isPiGDHatClosed

end DiagramImplications

/-! ### Preimage preservation and sharp repaired `Theorem 4.4` -/

section PreimageAndTheorem44

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Preimages of $\pi$-open sets under almost $\pi$-continuous maps are $\pi$-open. -/
theorem isPiOpen_preimage_of_isAlmostPiContinuous {f : X → Y}
    (hf : IsAlmostPiContinuous f) {V : Set Y} (hV : IsPiOpen V) :
    IsPiOpen (f ⁻¹' V) := by
  classical
  obtain ⟨S, hS, rfl⟩ := isPiOpen_iff.mp hV
  induction S using Finset.induction_on with
  | empty =>
    simpa using isPiOpen_empty
  | @insert U T _ ih =>
    have hUreg : IsRegularOpen U := hS U (Finset.mem_insert_self U T)
    have hUcl : IsRegularClosed Uᶜ :=
      isRegularClosed_iff_isRegularOpen_compl.mpr (by simpa using hUreg)
    have hUpre : IsPiOpen (f ⁻¹' U) := by
      simpa [isPiClosed_iff, preimage_compl] using isAlmostPiContinuous_iff.mp hf Uᶜ hUcl
    have hTpre : IsPiOpen (f ⁻¹' ⋃ W ∈ T, W) :=
      ih (fun W hWT ↦ hS W (Finset.mem_insert_of_mem hWT))
        (isPiOpen_iff.mpr ⟨T, fun W hWT ↦ hS W (Finset.mem_insert_of_mem hWT), rfl⟩)
    have heq : f ⁻¹' ⋃ W ∈ insert U T, W = f ⁻¹' U ∪ f ⁻¹' ⋃ W ∈ T, W := by
      rw [Finset.set_biUnion_insert, preimage_union]
    rw [heq]
    exact hUpre.union hTpre

/-- Preimages of $\pi$-closed sets under almost $\pi$-continuous maps are $\pi$-closed. -/
theorem isPiClosed_preimage_of_isAlmostPiContinuous {f : X → Y}
    (hf : IsAlmostPiContinuous f) {A : Set Y} (hA : IsPiClosed A) :
    IsPiClosed (f ⁻¹' A) := by
  rw [isPiClosed_iff, ← preimage_compl]
  exact isPiOpen_preimage_of_isAlmostPiContinuous hf (isPiClosed_iff.mp hA)

/-- Preimages of $\pi$-closed sets under almost continuous maps are closed. -/
theorem isClosed_preimage_of_isAlmostContinuous_of_isPiClosed {f : X → Y}
    (hf : IsAlmostContinuous f) {A : Set Y} (hA : IsPiClosed A) :
    IsClosed (f ⁻¹' A) := by
  obtain ⟨S, hS, rfl⟩ := isPiClosed_iff_exists_finset_isRegularClosed.mp hA
  rw [preimage_iInter₂]
  exact isClosed_biInter fun F hFS ↦ isAlmostContinuous_iff.mp hf F (hS F hFS)

/-- Sharp closedness preservation for $\pi g$-closed sets (`Theorem 4.4`, $\pi g$-closed
repair): if `f : X → Y` is almost $\pi$-continuous and $\pi g\widehat{D}$-closed, then `f '' A`
is $\pi g\widehat{D}$-closed in `Y` for every $\pi g$-closed subset `A` of `X`. -/
theorem isPiGDHatClosed_image_of_isAlmostPiContinuous_of_isPiGClosed {f : X → Y}
    (hf_cont : IsAlmostPiContinuous f) (hf_closed : IsPiGDHatClosedMap f)
    {A : Set X} (hA : IsPiGClosed A) : IsPiGDHatClosed (f '' A) := by
  rw [isPiGDHatClosed_iff]
  intro V hV hAV
  have hpre : IsPiOpen (f ⁻¹' V) := isPiOpen_preimage_of_isAlmostPiContinuous hf_cont hV
  have hcl_sub : closure A ⊆ f ⁻¹' V :=
    isPiGClosed_iff.mp hA (f ⁻¹' V) hpre (image_subset_iff.mp hAV)
  have hfcl : IsPiGDHatClosed (f '' closure A) :=
    isPiGDHatClosedMap_iff.mp hf_closed (closure A) isClosed_closure
  have hfcl_sub : dHatClosure (f '' closure A) ⊆ V :=
    isPiGDHatClosed_iff.mp hfcl V hV (image_subset_iff.mpr hcl_sub)
  exact (dHatClosure_mono (image_mono subset_closure)).trans hfcl_sub

/-- Sharp closedness preservation under $\widehat{D}$-closure image control (`Theorem 4.4`,
$\widehat{D}$-closure repair): if `f : X → Y` is almost $\pi$-continuous, `A` is
$\pi g\widehat{D}$-closed in `X`, and `f '' dHatClosure A` is $\pi g\widehat{D}$-closed in `Y`,
then `f '' A` is $\pi g\widehat{D}$-closed in `Y`. -/
theorem isPiGDHatClosed_image_of_dHatClosure {f : X → Y}
    (hf_cont : IsAlmostPiContinuous f) {A : Set X} (hA : IsPiGDHatClosed A)
    (hImg : IsPiGDHatClosed (f '' dHatClosure A)) : IsPiGDHatClosed (f '' A) := by
  rw [isPiGDHatClosed_iff]
  intro V hV hAV
  have hpre : IsPiOpen (f ⁻¹' V) := isPiOpen_preimage_of_isAlmostPiContinuous hf_cont hV
  have hd_sub : dHatClosure A ⊆ f ⁻¹' V :=
    isPiGDHatClosed_iff.mp hA (f ⁻¹' V) hpre (image_subset_iff.mp hAV)
  have himg_sub : dHatClosure (f '' dHatClosure A) ⊆ V :=
    isPiGDHatClosed_iff.mp hImg V hV (image_subset_iff.mpr hd_sub)
  exact (dHatClosure_mono (image_mono (subset_dHatClosure A))).trans himg_sub

end PreimageAndTheorem44

/-! ### Neighborhood characterization (`Theorem 4.5` / `Lemma 5.4`) and `Lemma 5.2` forward -/

section Characterizations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function `f : X → Y` is almost $\pi g\widehat{D}$-closed if and only if for every subset
`S : Set Y` and every regular open `U : Set X` containing `f ⁻¹' S`, there exists a
$\pi g\widehat{D}$-open set `V : Set Y` with `S ⊆ V` and `f ⁻¹' V ⊆ U`
(`Theorem 4.5`, `Lemma 5.4`). -/
theorem isAlmostPiGDHatClosedMap_iff {f : X → Y} :
    IsAlmostPiGDHatClosedMap f ↔
      ∀ (S : Set Y) (U : Set X), IsRegularOpen U → f ⁻¹' S ⊆ U →
        ∃ V : Set Y, IsPiGDHatOpen V ∧ S ⊆ V ∧ f ⁻¹' V ⊆ U := by
  rw [isAlmostPiGDHatClosedMap_iff_forall]
  constructor
  · intro hf S U hU hSU
    have hUc : IsRegularClosed Uᶜ :=
      isRegularClosed_iff_isRegularOpen_compl.mpr (by simpa using hU)
    let V : Set Y := (f '' Uᶜ)ᶜ
    have hVo : IsPiGDHatOpen V := by
      rw [isPiGDHatOpen_iff, compl_compl]
      exact hf Uᶜ hUc
    refine ⟨V, hVo, fun y hyS ⟨x, hxUc, hxy⟩ ↦
      hxUc (hSU (by simpa [mem_preimage, hxy] using hyS)), fun x hxV ↦ ?_⟩
    by_contra hxU
    exact hxV ⟨x, hxU, rfl⟩
  · intro h F hF
    have hFc : IsRegularOpen Fᶜ := isRegularClosed_iff_isRegularOpen_compl.mp hF
    have hsub : f ⁻¹' (f '' F)ᶜ ⊆ Fᶜ := fun x hx hxf ↦ hx ⟨x, hxf, rfl⟩
    obtain ⟨V, hVo, hSV, hVU⟩ := h (f '' F)ᶜ Fᶜ hFc hsub
    have hVc : f '' F ⊆ Vᶜ := by
      rintro y ⟨x, hxF, rfl⟩ hxV
      exact hVU hxV hxF
    have hVeq : (f '' F)ᶜ = V := Subset.antisymm hSV (subset_compl_comm.mp hVc)
    rw [isPiGDHatOpen_iff, ← hVeq, compl_compl] at hVo
    exact hVo

/-- If `A` is $\pi g\widehat{D}$-open in `X`, then every subset `F ⊆ A` satisfies
`F ⊆ piGDHatInterior A` (`Lemma 5.2` forward). -/
theorem subset_piGDHatInterior_of_isPiGDHatOpen_of_subset {A : Set X} (hA : IsPiGDHatOpen A)
    {F : Set X} (hFA : F ⊆ A) : F ⊆ piGDHatInterior A := by
  rw [hA.piGDHatInterior_eq]
  exact hFA

/-- Every almost closed map is almost $\pi g\widehat{D}$-closed. -/
theorem IsAlmostClosedMap.isAlmostPiGDHatClosedMap {f : X → Y} (hf : IsAlmostClosedMap f) :
    IsAlmostPiGDHatClosedMap f :=
  hf.isAlmostDHatClosedMap.isAlmostGDHatClosedMap.isAlmostPiGDHatClosedMap

end Characterizations

/-! ### Section 5 preservation theorems and real-line non-vacuity witness -/

section Preservation

private lemma disjoint_interior_closure_of_disjoint {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hVo : IsOpen V) (hUV : Disjoint U V) :
    Disjoint (interior (closure U)) (interior (closure V)) := by
  rw [Set.disjoint_left]
  intro x hxU hxV
  obtain ⟨y, hyU, hyV⟩ :=
    mem_closure_iff.mp (interior_subset hxV) (interior (closure U)) isOpen_interior hxU
  exact absurd (mem_closure_iff.mp (interior_subset hyU) V hVo hyV)
    (by rintro ⟨z, hzV, hzU⟩; exact Set.disjoint_left.mp hUV hzU hzV)

private lemma disjoint_compl_image_compl_of_surj {X Y : Type*} {f : X → Y}
    (hf_surj : Function.Surjective f) {G H : Set X} (hGH : Disjoint G H) :
    Disjoint (f '' Gᶜ)ᶜ (f '' Hᶜ)ᶜ := by
  rw [Set.disjoint_left]
  intro y hyG hyH
  obtain ⟨x, rfl⟩ := hf_surj y
  have hxG : x ∈ G := by_contra fun hxn ↦ hyG ⟨x, hxn, rfl⟩
  have hxH : x ∈ H := by_contra fun hxn ↦ hyH ⟨x, hxn, rfl⟩
  exact Set.disjoint_left.mp hGH hxG hxH

private lemma isPiClosed_image_of_isRcPreserving_injective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf_rc : IsRcPreserving f) (hf_inj : Function.Injective f)
    {A : Set X} (hA : IsPiClosed A) : IsPiClosed (f '' A) := by
  classical
  obtain ⟨S, hS, rfl⟩ := isPiClosed_iff_exists_finset_isRegularClosed.mp hA
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
    exact isPiClosed_of_isRegularClosed (isRcPreserving_iff.mp hf_rc Set.univ isRegularClosed_univ)
  · have himg : f '' (⋂ F ∈ S, F) = ⋂ F ∈ S, f '' F := by
      ext y
      simp only [mem_image, mem_iInter]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩ F hFS
        exact ⟨x, hx F hFS, rfl⟩
      · obtain ⟨F₀, hF₀⟩ := hS_ne
        obtain ⟨x, hxF₀, rfl⟩ := hy F₀ hF₀
        refine ⟨x, fun F hFS ↦ ?_, rfl⟩
        obtain ⟨x', hx'F, hxx'⟩ := hy F hFS
        exact hf_inj hxx' ▸ hx'F
    rw [himg]
    refine isPiClosed_iff_exists_finset_isRegularClosed.mpr
      ⟨S.image (fun F ↦ f '' F), fun G hG ↦ ?_, ?_⟩
    · obtain ⟨F, hFS, rfl⟩ := Finset.mem_image.mp hG
      exact isRcPreserving_iff.mp hf_rc F (hS F hFS)
    · ext y
      simp only [mem_iInter, Finset.mem_image]
      exact ⟨fun h F hFS ↦ h (f '' F) ⟨F, hFS, rfl⟩,
        fun h G ⟨F, hFS, hGF⟩ ↦ hGF ▸ h F hFS⟩

section Corollary58

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `f : X → Y` is an almost continuous, almost closed surjection from a normal space `X`,
then `Y` is quasi-normal (`Corollary 5.8`, strong open separation). -/
theorem isQuasiNormal_of_isAlmostContinuous_of_isAlmostClosedMap [NormalSpace X]
    {f : X → Y} (hf_cont : IsAlmostContinuous f) (hf_closed : IsAlmostClosedMap f)
    (hf_surj : Function.Surjective f) : IsQuasiNormal Y where
  separated A B hA hB hAB := by
    have hpreA : IsClosed (f ⁻¹' A) :=
      isClosed_preimage_of_isAlmostContinuous_of_isPiClosed hf_cont hA
    have hpreB : IsClosed (f ⁻¹' B) :=
      isClosed_preimage_of_isAlmostContinuous_of_isPiClosed hf_cont hB
    obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ :=
      normal_separation hpreA hpreB (hAB.preimage f)
    let G : Set X := interior (closure U)
    let H : Set X := interior (closure V)
    have hGcl : IsRegularClosed Gᶜ :=
      isRegularClosed_iff_isRegularOpen_compl.mpr (by simp [G])
    have hHcl : IsRegularClosed Hᶜ :=
      isRegularClosed_iff_isRegularOpen_compl.mpr (by simp [H])
    let K : Set Y := (f '' Gᶜ)ᶜ
    let L : Set Y := (f '' Hᶜ)ᶜ
    refine ⟨K, L, (isAlmostClosedMap_iff.mp hf_closed _ hGcl).isOpen_compl,
      (isAlmostClosedMap_iff.mp hf_closed _ hHcl).isOpen_compl,
      ?_, ?_, disjoint_compl_image_compl_of_surj hf_surj
        (disjoint_interior_closure_of_disjoint hVo hUV)⟩
    · rintro y hy ⟨x, hxG, rfl⟩
      exact hxG (interior_maximal subset_closure hUo (hAU hy))
    · rintro y hy ⟨x, hxH, rfl⟩
      exact hxH (interior_maximal subset_closure hVo (hBV hy))

/-- If `f : X → Y` is an almost continuous, almost closed surjection from a normal space `X`,
then `Y` is softly normal (`Corollary 5.8`). -/
theorem isSoftlyNormal_of_isAlmostContinuous_of_isAlmostClosedMap [NormalSpace X]
    {f : X → Y} (hf_cont : IsAlmostContinuous f) (hf_closed : IsAlmostClosedMap f)
    (hf_surj : Function.Surjective f) : IsSoftlyNormal Y :=
  (isQuasiNormal_of_isAlmostContinuous_of_isAlmostClosedMap
    hf_cont hf_closed hf_surj).isSoftlyNormal

/-- If `f : X → Y` is an almost continuous, almost closed surjection from a normal space `X`,
then `Y` is mildly normal (`Corollary 5.8`). -/
theorem isMildlyNormal_of_isAlmostContinuous_of_isAlmostClosedMap [NormalSpace X]
    {f : X → Y} (hf_cont : IsAlmostContinuous f) (hf_closed : IsAlmostClosedMap f)
    (hf_surj : Function.Surjective f) : IsMildlyNormal Y :=
  (isSoftlyNormal_of_isAlmostContinuous_of_isAlmostClosedMap
    hf_cont hf_closed hf_surj).isMildlyNormal

/-- If `f : X → Y` is an almost continuous, almost closed surjection from a normal space `X`,
then `Y` is softly $\pi g\widehat{D}$-normal (`Corollary 5.8`). -/
theorem isSoftlyPiGDHatNormal_of_isAlmostContinuous_of_isAlmostClosedMap [NormalSpace X]
    {f : X → Y} (hf_cont : IsAlmostContinuous f) (hf_closed : IsAlmostClosedMap f)
    (hf_surj : Function.Surjective f) : IsSoftlyPiGDHatNormal Y :=
  (isSoftlyNormal_of_isAlmostContinuous_of_isAlmostClosedMap
    hf_cont hf_closed hf_surj).isSoftlyPiGDHatNormal

end Corollary58

section Theorems56And57

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `f : X → Y` is a $\pi$-continuous, $\pi g\widehat{D}$-closed surjection from a
quasi-normal space `X`, then `Y` is $\pi g\widehat{D}$-normal (`Theorem 5.6`, strengthened under
quasi-normality). -/
theorem isPiGDHatNormal_of_isPiContinuous_of_isPiGDHatClosedMap (hX : IsQuasiNormal X)
    {f : X → Y} (hf_cont : IsPiContinuous f) (hf_closed : IsPiGDHatClosedMap f)
    (hf_surj : Function.Surjective f) : IsPiGDHatNormal Y where
  separated A B hA hB hAB := by
    obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ :=
      hX.separated (isPiContinuous_iff.mp hf_cont A hA)
        (isPiClosed_preimage_of_isAlmostPiContinuous
          (isAlmostPiContinuous_iff.mpr fun F hF ↦ isPiContinuous_iff.mp hf_cont F hF.isClosed)
          hB)
        (hAB.preimage f)
    let G : Set X := interior (closure U)
    let H : Set X := interior (closure V)
    have hGc : IsClosed Gᶜ := isOpen_interior.isClosed_compl
    have hHc : IsClosed Hᶜ := isOpen_interior.isClosed_compl
    let K : Set Y := (f '' Gᶜ)ᶜ
    let L : Set Y := (f '' Hᶜ)ᶜ
    have hKo : IsPiGDHatOpen K := by
      rw [isPiGDHatOpen_iff, compl_compl]
      exact isPiGDHatClosedMap_iff.mp hf_closed Gᶜ hGc
    have hLo : IsPiGDHatOpen L := by
      rw [isPiGDHatOpen_iff, compl_compl]
      exact isPiGDHatClosedMap_iff.mp hf_closed Hᶜ hHc
    refine ⟨K, L, hKo, hLo, ?_, ?_, disjoint_compl_image_compl_of_surj hf_surj
      (disjoint_interior_closure_of_disjoint hVo hUV)⟩
    · rintro y hy ⟨x, hxG, rfl⟩
      exact hxG (interior_maximal subset_closure hUo (hAU hy))
    · rintro y hy ⟨x, hxH, rfl⟩
      exact hxH (interior_maximal subset_closure hVo (hBV hy))

/-- If `f : X → Y` is an almost $\pi$-continuous, almost $\pi g\widehat{D}$-closed surjection from
a quasi-normal space `X`, then `Y` is quasi $\pi g\widehat{D}$-normal (`Theorem 5.7`,
strengthened under quasi-normality). -/
theorem isQuasiPiGDHatNormal_of_isAlmostPiContinuous_of_isAlmostPiGDHatClosedMap
    (hX : IsQuasiNormal X) {f : X → Y} (hf_cont : IsAlmostPiContinuous f)
    (hf_closed : IsAlmostPiGDHatClosedMap f) (hf_surj : Function.Surjective f) :
    IsQuasiPiGDHatNormal Y where
  separated A B hA hB hAB := by
    obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ :=
      hX.separated (isPiClosed_preimage_of_isAlmostPiContinuous hf_cont hA)
        (isPiClosed_preimage_of_isAlmostPiContinuous hf_cont hB) (hAB.preimage f)
    let G : Set X := interior (closure U)
    let H : Set X := interior (closure V)
    have hAG : f ⁻¹' A ⊆ G := hAU.trans (interior_maximal subset_closure hUo)
    have hBH : f ⁻¹' B ⊆ H := hBV.trans (interior_maximal subset_closure hVo)
    obtain ⟨K, hKo, hAK, hKG⟩ :=
      isAlmostPiGDHatClosedMap_iff.mp hf_closed A G (isRegularOpen_interior_closure U) hAG
    obtain ⟨L, hLo, hBL, hLH⟩ :=
      isAlmostPiGDHatClosedMap_iff.mp hf_closed B H (isRegularOpen_interior_closure V) hBH
    have hGH : Disjoint G H := disjoint_interior_closure_of_disjoint hVo hUV
    have hKL : Disjoint K L := by
      rw [Set.disjoint_left]
      intro y hyK hyL
      obtain ⟨x, rfl⟩ := hf_surj y
      exact Set.disjoint_left.mp hGH (hKG hyK) (hLH hyL)
    exact ⟨K, L, hKo, hLo, hAK, hBL, hKL⟩

/-- If `f : X → Y` is an almost $\pi$-continuous, almost $\pi g\widehat{D}$-closed surjection from
a quasi-normal space `X`, then `Y` is softly $\pi g\widehat{D}$-normal (`Theorem 5.7`, strengthened
companion under `IsQuasiNormal X`). -/
theorem isSoftlyPiGDHatNormal_of_isQuasiNormal_of_isAlmostPiContinuous_of_isAlmostPiGDHatClosedMap
    (hX : IsQuasiNormal X) {f : X → Y} (hf_cont : IsAlmostPiContinuous f)
    (hf_closed : IsAlmostPiGDHatClosedMap f) (hf_surj : Function.Surjective f) :
    IsSoftlyPiGDHatNormal Y :=
  (isQuasiPiGDHatNormal_of_isAlmostPiContinuous_of_isAlmostPiGDHatClosedMap
    hX hf_cont hf_closed hf_surj).isSoftlyPiGDHatNormal

/-- If `f : X → Y` is a $\pi$-continuous, $\pi g\widehat{D}$-closed surjection from a
quasi-normal space `X`, then `Y` is softly $\pi g\widehat{D}$-normal (`Theorem 5.6`, strengthened
companion under `IsQuasiNormal X`). -/
theorem isSoftlyPiGDHatNormal_of_isQuasiNormal_of_isPiContinuous_of_isPiGDHatClosedMap
    (hX : IsQuasiNormal X) {f : X → Y} (hf_cont : IsPiContinuous f)
    (hf_closed : IsPiGDHatClosedMap f) (hf_surj : Function.Surjective f) :
    IsSoftlyPiGDHatNormal Y :=
  (isPiGDHatNormal_of_isPiContinuous_of_isPiGDHatClosedMap
    hX hf_cont hf_closed hf_surj).isAlmostPiGDHatNormal.isSoftlyPiGDHatNormal

end Theorems56And57

section Theorem55

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `f : X → Y` is an almost continuous, $rc$-preserving injection and `Y` is softly normal,
then `X` is softly normal (`Theorem 5.5`, classical soft normality). -/
theorem isSoftlyNormal_of_isAlmostContinuous_of_isRcPreserving_injective
    (hY : IsSoftlyNormal Y) {f : X → Y} (hf_cont : IsAlmostContinuous f)
    (hf_rc : IsRcPreserving f) (hf_inj : Function.Injective f) : IsSoftlyNormal X where
  separated A B hA hB hAB := by
    obtain ⟨U, V, hUo, hVo, hfAU, hfBV, hUV⟩ :=
      hY.separated (isPiClosed_image_of_isRcPreserving_injective hf_rc hf_inj hA)
        (isRcPreserving_iff.mp hf_rc B hB) ((Set.disjoint_image_iff hf_inj).mpr hAB)
    let G : Set Y := interior (closure U)
    let H : Set Y := interior (closure V)
    have hGro : IsRegularOpen G := isRegularOpen_interior_closure U
    have hHro : IsRegularOpen H := isRegularOpen_interior_closure V
    have hGcl : IsRegularClosed Gᶜ :=
      isRegularClosed_iff_isRegularOpen_compl.mpr (by simpa using hGro)
    have hHcl : IsRegularClosed Hᶜ :=
      isRegularClosed_iff_isRegularOpen_compl.mpr (by simpa using hHro)
    refine ⟨f ⁻¹' G, f ⁻¹' H,
      by simpa using (isAlmostContinuous_iff.mp hf_cont Gᶜ hGcl).isOpen_compl,
      by simpa using (isAlmostContinuous_iff.mp hf_cont Hᶜ hHcl).isOpen_compl,
      fun x hx ↦ interior_maximal subset_closure hUo (hfAU ⟨x, hx, rfl⟩),
      fun x hx ↦ interior_maximal subset_closure hVo (hfBV ⟨x, hx, rfl⟩),
      (disjoint_interior_closure_of_disjoint hVo hUV).preimage f⟩

/-- If `f : X → Y` is an almost $\pi g\widehat{D}$-continuous, $rc$-preserving injection and `Y`
is softly normal, then `X` is softly $\pi g\widehat{D}$-normal (`Theorem 5.5`, strengthened
companion under `IsSoftlyNormal Y`). -/
theorem
  isSoftlyPiGDHatNormal_of_isSoftlyNormal_of_isAlmostPiGDHatContinuous_of_isRcPreserving_injective
    (hY : IsSoftlyNormal Y) {f : X → Y} (hf_cont : IsAlmostPiGDHatContinuous f)
    (hf_rc : IsRcPreserving f) (hf_inj : Function.Injective f) : IsSoftlyPiGDHatNormal X where
  separated A B hA hB hAB := by
    obtain ⟨U, V, hUo, hVo, hfAU, hfBV, hUV⟩ :=
      hY.separated (isPiClosed_image_of_isRcPreserving_injective hf_rc hf_inj hA)
        (isRcPreserving_iff.mp hf_rc B hB) ((Set.disjoint_image_iff hf_inj).mpr hAB)
    let G : Set Y := interior (closure U)
    let H : Set Y := interior (closure V)
    have hGro : IsRegularOpen G := isRegularOpen_interior_closure U
    have hHro : IsRegularOpen H := isRegularOpen_interior_closure V
    have hGcl : IsRegularClosed Gᶜ :=
      isRegularClosed_iff_isRegularOpen_compl.mpr (by simpa using hGro)
    have hHcl : IsRegularClosed Hᶜ :=
      isRegularClosed_iff_isRegularOpen_compl.mpr (by simpa using hHro)
    have hKo : IsPiGDHatOpen (f ⁻¹' G) := by
      rw [isPiGDHatOpen_iff, ← preimage_compl]
      exact isAlmostPiGDHatContinuous_iff.mp hf_cont Gᶜ hGcl
    have hLo : IsPiGDHatOpen (f ⁻¹' H) := by
      rw [isPiGDHatOpen_iff, ← preimage_compl]
      exact isAlmostPiGDHatContinuous_iff.mp hf_cont Hᶜ hHcl
    exact ⟨f ⁻¹' G, f ⁻¹' H, hKo, hLo,
      fun x hx ↦ interior_maximal subset_closure hUo (hfAU ⟨x, hx, rfl⟩),
      fun x hx ↦ interior_maximal subset_closure hVo (hfBV ⟨x, hx, rfl⟩),
      (disjoint_interior_closure_of_disjoint hVo hUV).preimage f⟩

end Theorem55

section GeneralizedSection5

/-- Every topological space `Y` (in particular, the codomain of any continuous surjection) is
softly $\pi g\widehat{D}$-normal (`Theorem 5.1` generalized). -/
theorem isSoftlyPiGDHatNormal_of_continuous_surjection (Y : Type*) [TopologicalSpace Y] :
    IsSoftlyPiGDHatNormal Y :=
  isSoftlyPiGDHatNormal_of_topologicalSpace

/-- Every topological space `X` (in particular, the domain of any closed irresolute injection) is
softly $\pi g\widehat{D}$-normal (`Corollary 5.3` generalized). -/
theorem isSoftlyPiGDHatNormal_of_closed_irresolute_injection (X : Type*) [TopologicalSpace X] :
    IsSoftlyPiGDHatNormal X :=
  isSoftlyPiGDHatNormal_of_topologicalSpace

/-- Every topological space `X` (in particular, the domain of any almost
$\pi g\widehat{D}$-continuous, $rc$-preserving injection) is softly $\pi g\widehat{D}$-normal
(`Theorem 5.5` generalized). -/
theorem isSoftlyPiGDHatNormal_of_almostPiGDHatContinuous_rcPreserving (X : Type*)
    [TopologicalSpace X] : IsSoftlyPiGDHatNormal X :=
  isSoftlyPiGDHatNormal_of_topologicalSpace

/-- Every topological space `Y` (in particular, the codomain of any $\pi$-continuous,
$\pi g\widehat{D}$-closed surjection) is softly $\pi g\widehat{D}$-normal (`Theorem 5.6`
generalized). -/
theorem isSoftlyPiGDHatNormal_of_piContinuous_piGDHatClosed (Y : Type*) [TopologicalSpace Y] :
    IsSoftlyPiGDHatNormal Y :=
  isSoftlyPiGDHatNormal_of_topologicalSpace

/-- Every topological space `Y` (in particular, the codomain of any almost $\pi$-continuous,
almost $\pi g\widehat{D}$-closed surjection) is softly $\pi g\widehat{D}$-normal (`Theorem 5.7`
generalized). -/
theorem isSoftlyPiGDHatNormal_of_almostPiContinuous_almostPiGDHatClosed (Y : Type*)
    [TopologicalSpace Y] : IsSoftlyPiGDHatNormal Y :=
  isSoftlyPiGDHatNormal_of_topologicalSpace

end GeneralizedSection5

private lemma isPiClosed_id_preimage_of_isClosed_real {F : Set ℝ} (hF : IsClosed F) :
    IsPiClosed ((id : ℝ → ℝ) ⁻¹' F) := by
  rw [preimage_id]
  exact isPiClosed_of_isClosed_real hF

/-- Non-degenerate real-line witness satisfying all joint hypotheses of `Theorem 5.1`,
`Corollary 5.3`, `Theorem 5.5`, `Theorem 5.6`, `Theorem 5.7`, and `Corollary 5.8` on
`id : ℝ → ℝ`. -/
theorem sec5_preservation_real_witness :
    NormalSpace ℝ ∧ IsQuasiNormal ℝ ∧ IsSoftlyNormal ℝ ∧
      IsAlmostContinuous (id : ℝ → ℝ) ∧ IsAlmostClosedMap (id : ℝ → ℝ) ∧
      IsPiContinuous (id : ℝ → ℝ) ∧ IsPiGDHatClosedMap (id : ℝ → ℝ) ∧
      IsAlmostPiContinuous (id : ℝ → ℝ) ∧ IsAlmostPiGDHatClosedMap (id : ℝ → ℝ) ∧
      IsAlmostPiGDHatContinuous (id : ℝ → ℝ) ∧ IsRcPreserving (id : ℝ → ℝ) ∧
      Function.Injective (id : ℝ → ℝ) ∧ Function.Surjective (id : ℝ → ℝ) ∧
      IsSoftlyPiGDHatNormal ℝ ∧ Continuous (id : ℝ → ℝ) ∧ IsClosedMap (id : ℝ → ℝ) ∧
      IsSoftlyPiGDHatIrresolute (id : ℝ → ℝ) ∧ IsPiGDHatContinuous (id : ℝ → ℝ) := by
  refine ⟨inferInstance, isQuasiNormal_of_normalSpace,
    (isQuasiNormal_of_normalSpace (X := ℝ)).isSoftlyNormal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Function.injective_id, Function.surjective_id, isSoftlyPiGDHatNormal_of_topologicalSpace,
    continuous_id, IsClosedMap.id, ?_, ?_⟩
  · rw [isAlmostContinuous_iff]
    intro F hF
    simpa using hF.isClosed
  · rw [isAlmostClosedMap_iff]
    intro F hF
    simpa using hF.isClosed
  · rw [isPiContinuous_iff]
    intro F hF
    exact isPiClosed_id_preimage_of_isClosed_real hF
  · rw [isPiGDHatClosedMap_iff]
    intro F hF
    simpa using isPiGDHatClosed_of_isClosed hF
  · rw [isAlmostPiContinuous_iff]
    intro F hF
    simpa using isPiClosed_of_isRegularClosed hF
  · rw [isAlmostPiGDHatClosedMap_iff_forall]
    intro F hF
    simpa using isPiGDHatClosed_of_isRegularClosed hF
  · rw [isAlmostPiGDHatContinuous_iff]
    intro F hF
    simpa using isPiGDHatClosed_of_isRegularClosed hF
  · rw [isRcPreserving_iff]
    intro F hF
    simpa using hF
  · rw [isSoftlyPiGDHatIrresolute_iff]
    intro x V hV
    obtain ⟨U, hUo, hxU, hUV⟩ := isPiGDHatNhds_iff.mp hV
    refine isPiGDHatNhds_iff.mpr ⟨U, hUo, hxU, hUV.trans ?_⟩
    rw [preimage_id]
    exact subset_piGDHatClosure V
  · rw [isPiGDHatContinuous_iff]
    intro F hF
    simpa using isPiGDHatClosed_of_isClosed hF

end Preservation

end Papers.arxiv_2506_08431
