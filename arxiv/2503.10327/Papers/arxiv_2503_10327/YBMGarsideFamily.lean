module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Ferri, Youichi Shibukawa, "Structure
   groupoids of quiver-theoretic Yang–Baxter maps", arXiv:2503.10327,
   https://arxiv.org/abs/2503.10327, DOI: https://doi.org/10.1016/j.jalgebra.2025.10.045. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_10327/README.md.
-/

public import Papers.arxiv_2503_10327.YBMOreAndEnv

/-!
# Explicit Garside Family and Duality Between Right- and Left-LCM Realizations

Formalization of Section 5.4 (first part: up through `\label{prop:Deltas}`,
and the identity `Δ_I = Δ̃_{Ĩ}`) of Davide Ferri and Youichi Shibukawa, *Structure groupoids of
quiver-theoretic Yang--Baxter maps* (`arXiv:2503.10327`): explicit RC- and LC-calculus realizations
`ybmDelta` and `ybmTildeDelta` in `StructCat σ`, the homogeneous length function `structCatLength`,
the explicit description of the minimal Garside family `ybmGarsideFamily σ`,
the dual co-terminal tuple `ybmTildeX`, the RC/LC compatibility identity
`omega_eq_tildeOmega_ybm`, and the identification `Δ_I = Δ̃_{Ĩ}` showing that every `Δ_I` is
also
a finite-set left-LCM. All declarations live inside `namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Explicit LCM elements**: `ybmDeltaTarget`, `ybmDelta`, `ybmDelta_empty`, `ybmDelta_singleton`,
  `ybmDelta_eq_of_injective`, `isFinsetRightLcm_ybmDelta`, `isRightLcm_ybmDelta_union`,
  `ybmTildeDeltaSource`, `ybmTildeDelta`, `ybmTildeDelta_empty`, `ybmTildeDelta_singleton`,
  `ybmTildeDelta_eq_of_injective`, `isFinsetLeftLcm_ybmTildeDelta`, `isLeftLcm_ybmTildeDelta_union`.
* **Homogeneous length**: `structCatLength`, `structCatLength_id`, `structCatLength_of_map`,
  `structCatLength_comp`, `structCatLength_eq_zero_iff_isIso`, `structCatLength_ybmDelta`,
  `structCatLength_eq_bulletQuotientLength`, `structCatLength_ybmTildeDelta`.
* **Garside family characterization**:
  `ybmGarsideFamily_iff_exists_finset`, `ybmGarsideFamily_iff_delta`.
* **Dual tuple `ybmTildeX`, and `Δ_I = Δ̃_{Ĩ}`**: `ybmDeltaTupleTarget`,
  `ybmTildeX`, `ybmTildeX_target_eq`, `omega_moveToEnd_eq_ybmTildeX`, `ybmTildeX_injective`,
  `omega_eq_tildeOmega_ybm`, `deltaPath_eq_tildeDeltaPath_ybm`, `ybmDelta_eq_ybmTildeDelta`,
  `isFinsetLeftLcm_ybmDelta_of_injective`, `exists_costar_finset_isFinsetLeftLcm_ybmDelta`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`):
  - Section 5.4
  - Dual construction `\label{eq:omega}` and `Δ_I = Δ̃_{Ĩ}`.

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver

section ExplicitDeltas

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

private lemma ybmStarRel_sound_pair (hLND : IsLeftNondegenerate σ) ⦃a b c d : V⦄
    (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d)
    (hxy : ybmStar hLND x y = some ⟨d, xy⟩) (hyx : ybmStar hLND y x = some ⟨d, yx⟩) :
    (CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
        ((x.toPath.comp xy.toPath : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d) =
      (CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
        ((y.toPath.comp yx.toPath : Quiver.Path a d) :
          (Paths.of V).obj a ⟶ (Paths.of V).obj d) := by
  rw [ybmStar_apply] at hxy hyx
  by_cases hne : Quiver.Star.mk x = Quiver.Star.mk y
  · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hne
    obtain rfl := eq_of_heq hx
    have heq : xy = yx := eq_of_heq (Sigma.mk.inj (Option.some.inj (hxy.symm.trans hyx))).2
    rw [heq]
  · exact CategoryTheory.Quotient.sound (ybmStarRel hLND)
      (ybmStarRel.swap x y xy yx hne (Option.some.inj hxy) (Option.some.inj hyx))

private lemma ybmBulletRel_sound_pair (hRND : IsRightNondegenerate σ) ⦃a b c w : V⦄
    (x : a ⟶ c) (y : b ⟶ c) (xy : w ⟶ b) (yx : w ⟶ a)
    (hxy : ybmLStar hRND x y = some ⟨w, xy⟩) (hyx : ybmLStar hRND y x = some ⟨w, yx⟩) :
    (CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
        ((xy.toPath.comp y.toPath : Quiver.Path w c) : (Paths.of V).obj w ⟶ (Paths.of V).obj c) =
      (CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
        ((yx.toPath.comp x.toPath : Quiver.Path w c) :
          (Paths.of V).obj w ⟶ (Paths.of V).obj c) := by
  rw [ybmLStar_apply, ybmBullet_apply] at hxy hyx
  by_cases hne : Quiver.Costar.mk y = Quiver.Costar.mk x
  · obtain ⟨rfl, hyx'⟩ := Sigma.mk.inj hne
    obtain rfl := eq_of_heq hyx'
    have heq : xy = yx := eq_of_heq (Sigma.mk.inj (Option.some.inj (hxy.symm.trans hyx))).2
    rw [heq]
  · exact CategoryTheory.Quotient.sound (ybmBulletRel hRND)
      (ybmBulletRel.swap y x xy yx hne (Option.some.inj hxy) (Option.some.inj hyx))

private lemma ybmRightComplFn_eq_ybmStar (hLND : IsLeftNondegenerate σ) {a b c : V}
    (x : a ⟶ b) (y : a ⟶ c) (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y) :
    ybmRightComplFn hLND x y = (ybmStar hLND x y).map fun r ↦ ⟨r.1, r.2.toPath⟩ := by
  rw [ybmRightComplFn_of_ne hLND x y hne, ybmStar_apply]; rfl

private lemma ybmLeftComplFn_eq_ybmLStar (hRND : IsRightNondegenerate σ) {a b c : V}
    (x : b ⟶ a) (y : c ⟶ a) (hne : Quiver.Costar.mk x ≠ Quiver.Costar.mk y) :
    ybmLeftComplFn hRND x y = (ybmLStar hRND y x).map fun r ↦ ⟨r.1, r.2.toPath⟩ := by
  rw [ybmLeftComplFn_of_ne hRND x y hne, ybmLStar_apply, ybmBullet_apply]; rfl

/-- Left-injectivity of `lstarToBullet (ybmLStar hRND)` induced by right-non-degeneracy. -/
theorem isLeftInjectiveWeakCoRC_ybmLStar (hRND : IsRightNondegenerate σ) :
    IsLeftInjectiveWeakCoRC (lstarToBullet (ybmLStar hRND)) := by
  rw [lstarToBullet_ybmLStar]
  exact (isLeftNondegenerateWeakCoRC_ybmBullet hRND).toIsLeftInjectiveWeakCoRC

/-- Definedness on distinct co-terminal arrows for `lstarToBullet (ybmLStar hRND)`. -/
theorem isSomeOnDistinctCo_ybmLStar (hRND : IsRightNondegenerate σ) :
    IsSomeOnDistinctCo (lstarToBullet (ybmLStar hRND)) := by
  rw [lstarToBullet_ybmLStar]
  exact isSomeOnDistinctCo_ybmBullet hRND

private lemma star_mk_ybmQuotToStructCatHom {hInv : IsInvolutive σ} {hLND : IsLeftNondegenerate σ}
    {a : V} {s₁ s₂ : Quiver.Star ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).obj
      ((Paths.of V).obj a))} (h : s₁ = s₂) :
    Quiver.Star.mk (ybmQuotToStructCatHom hInv hLND s₁.2) =
      Quiver.Star.mk (ybmQuotToStructCatHom hInv hLND s₂.2) := by
  cases h; rfl

private lemma costar_mk_ybmBulletQuotToStructCatHom {hInv : IsInvolutive σ}
    {hRND : IsRightNondegenerate σ} {c : V}
    {s₁ s₂ : Quiver.Costar ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).obj
      ((Paths.of V).obj c))} (h : s₁ = s₂) :
    Quiver.Costar.mk (ybmBulletQuotToStructCatHom hInv hRND s₁.2) =
      Quiver.Costar.mk (ybmBulletQuotToStructCatHom hInv hRND s₂.2) := by
  cases h; rfl

/-- Canonical target vertex `Δ_I.target` in `V` of the right-LCM of a finite set `I` of co-initial
arrows at `a`. -/
noncomputable def ybmDeltaTarget (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} (I : Finset (Quiver.Star a)) : V :=
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  finsetDeltaTarget (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) I

theorem ybmDeltaTarget_def (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} (I : Finset (Quiver.Star a)) :
    ybmDeltaTarget hYBM hInv hLND I =
      let _ := isWeakRC_ybmStar hYBM hInv hLND
      let _ := isLeftNondegenerateWeakRC_ybmStar hLND
      finsetDeltaTarget (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) I := by rfl

/-- Explicit right-LCM morphism `Δ_I` in `StructCat σ` associated to a finite set `I` of
co-initial arrows at `a`. -/
noncomputable def ybmDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} (I : Finset (Quiver.Star a)) :
    Quiver.Star ((StructCat.of σ).obj a) :=
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  Quiver.Star.mk (ybmQuotToStructCatHom hInv hLND
    (finsetDelta (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) (ybmStarRel hLND) I).2)

theorem ybmDelta_def (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} (I : Finset (Quiver.Star a)) :
    ybmDelta hYBM hInv hLND I =
      let _ := isWeakRC_ybmStar hYBM hInv hLND
      let _ := isLeftNondegenerateWeakRC_ybmStar hLND
      Quiver.Star.mk (ybmQuotToStructCatHom hInv hLND
        (finsetDelta (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
          (ybmStarRel hLND) I).2) := by rfl

/-- `Δ_∅` is the identity morphism in `StructCat σ`. -/
theorem ybmDelta_empty (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (a : V) :
    ybmDelta hYBM hInv hLND (∅ : Finset (Quiver.Star a)) =
      Quiver.Star.mk (𝟙 ((StructCat.of σ).obj a)) := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  rw [ybmDelta_def, star_mk_ybmQuotToStructCatHom
    (finsetDelta_empty (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) (ybmStarRel hLND) a)]
  rw [ybmQuotToStructCatHom_id]
  rfl

/-- `Δ_{x}` equals the image of `x` in `StructCat σ`. -/
theorem ybmDelta_singleton (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b) :
    ybmDelta hYBM hInv hLND ({Quiver.Star.mk x} : Finset (Quiver.Star a)) =
      Quiver.Star.mk ((StructCat.of σ).map x) := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  have hfin := (finsetDelta_eq_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
    (ybmStarRel_sound_pair hLND) (I := {Quiver.Star.mk x})
    (xs := fun _ : Fin 1 ↦ Quiver.Star.mk x)
    (fun i j _ ↦ Fin.eq_zero i |>.trans (Fin.eq_zero j).symm)
    (fun z ↦ by simp)
    (deltaPath_one (ybmStar hLND) (fun _ : Fin 1 ↦ Quiver.Star.mk x))).2
  rw [ybmDelta_def, star_mk_ybmQuotToStructCatHom hfin]
  exact congrArg Quiver.Star.mk (ybmQuotToStructCatHom_map_path hInv hLND x.toPath)

/-- Computation of `ybmDeltaTarget` and `ybmDelta` from any injective enumeration of `I`. -/
theorem ybmDelta_eq_of_injective (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} {n : ℕ} {I : Finset (Quiver.Star a)}
    {xs : Fin n → Quiver.Star a} (hxs : Function.Injective xs)
    (himg : ∀ z, z ∈ I ↔ z ∈ Set.range xs) {v : V} {p : Quiver.Path a v}
    (hp : let _ := isWeakRC_ybmStar hYBM hInv hLND
          deltaPath (ybmStar hLND) xs = some ⟨v, p⟩) :
    ybmDeltaTarget hYBM hInv hLND I = v ∧
      ybmDelta hYBM hInv hLND I = Quiver.Star.mk
        ((CategoryTheory.Quotient.functor (structRel σ)).map
          (p : (Paths.of V).obj a ⟶ (Paths.of V).obj v)) := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  obtain ⟨htgt, hdel⟩ := finsetDelta_eq_of_injective (ybmStar hLND)
    (isSomeOnDistinct_ybmStar hLND) (ybmStarRel_sound_pair hLND) hxs himg hp
  refine ⟨htgt, ?_⟩
  rw [ybmDelta_def, star_mk_ybmQuotToStructCatHom hdel]
  exact congrArg Quiver.Star.mk (ybmQuotToStructCatHom_map_path hInv hLND p)

@[simp] theorem ybmDelta_fst (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} (I : Finset (Quiver.Star a)) :
    (ybmDelta hYBM hInv hLND I).1 = (StructCat.of σ).obj (ybmDeltaTarget hYBM hInv hLND I) := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  let xs : Fin I.card → Quiver.Star a := fun i ↦ ((Finset.equivFin I).symm i).1
  have hr := deltaPath_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
    (equivFin_inj I)
  have himg : ∀ z : Quiver.Star a, z ∈ I ↔ z ∈ Set.range xs := fun z ↦
    ⟨fun hz ↦ ⟨Finset.equivFin I ⟨z, hz⟩,
        congrArg Subtype.val ((Finset.equivFin I).symm_apply_apply ⟨z, hz⟩)⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ ((Finset.equivFin I).symm i).2⟩
  obtain ⟨htgt, hdel⟩ := ybmDelta_eq_of_injective hYBM hInv hLND (equivFin_inj I) himg
    (Option.some_get hr).symm
  rw [htgt, hdel]
  rfl

/-- `Δ_I` is the right-LCM in `StructCat σ` of the image of `I` under `StructCat.of σ`. -/
theorem isFinsetRightLcm_ybmDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V}
    [inst : DecidableEq (Quiver.Star ((StructCat.of σ).obj a))]
    (I : Finset (Quiver.Star a)) :
    IsFinsetRightLcm (I.image fun x ↦ Quiver.Star.mk ((StructCat.of σ).map x.2))
      (ybmDelta hYBM hInv hLND I).2 := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  let _ := Classical.decEq (Quiver.Star ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).obj
    ((Paths.of V).obj a)))
  let J := I.image fun x ↦ Quiver.Star.mk
    ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map ((Paths.of V).map x.2))
  have hlcm := isFinsetRightLcm_finsetDelta (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
    (isShortRightComplemented_ybmStarRel hInv hLND) (hasSharpArrowCube_ybmStarRel hYBM hInv hLND)
    (fun _ _ _ ↦ ybmRightComplFn_eq_ybmStar hLND) I
  have htr := (@isFinsetRightLcm_ybmQuotToStructCatHom_iff V Q σ hInv hLND
    ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).obj ((Paths.of V).obj a)) inst J _
    (finsetDelta (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) (ybmStarRel hLND) I).2).mpr hlcm
  have himg : (@Finset.image _ (Quiver.Star ((StructCat.of σ).obj a)) inst
      (fun s ↦ Quiver.Star.mk (ybmQuotToStructCatHom hInv hLND s.2)) J) =
      I.image fun x ↦ Quiver.Star.mk ((StructCat.of σ).map x.2) := by
    ext z
    simp only [J, Finset.mem_image]
    constructor
    · rintro ⟨s, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx,
        (congrArg Quiver.Star.mk (ybmQuotToStructCatHom_map_path hInv hLND x.2.toPath)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩,
        congrArg Quiver.Star.mk (ybmQuotToStructCatHom_map_path hInv hLND x.2.toPath)⟩
  change IsFinsetRightLcm (@Finset.image _ (Quiver.Star ((StructCat.of σ).obj a)) inst
      (fun s ↦ Quiver.Star.mk (ybmQuotToStructCatHom hInv hLND s.2)) J) _ at htr
  rw [himg] at htr
  rw [ybmDelta_def]
  exact htr

private lemma isRightLcm_of_isFinsetRightLcm_union {C : Type u} [Category.{v} C]
    {X W₁ W₂ W : C} [DecidableEq (Quiver.Star X)] {I J : Finset (Quiver.Star X)}
    {m₁ : X ⟶ W₁} {m₂ : X ⟶ W₂} {m : X ⟶ W}
    (hI : IsFinsetRightLcm I m₁) (hJ : IsFinsetRightLcm J m₂) (hIJ : IsFinsetRightLcm (I ∪ J) m) :
    IsRightLcm m₁ m₂ m := by
  rw [isRightLcm_iff]
  refine ⟨⟨hI.2 m fun x hx ↦ hIJ.1 x (Finset.mem_union_left J hx),
      hJ.2 m fun x hx ↦ hIJ.1 x (Finset.mem_union_right I hx)⟩, fun _ m' hm' ↦ ?_⟩
  refine hIJ.2 m' fun x hx ↦ ?_
  rcases Finset.mem_union.mp hx with hxI | hxJ
  · exact leftDiv_trans (hI.1 x hxI) hm'.1
  · exact leftDiv_trans (hJ.1 x hxJ) hm'.2

/-- `Δ_{I ∪ J}` is the binary right-LCM of `Δ_I` and `Δ_J` in `StructCat σ`. -/
theorem isRightLcm_ybmDelta_union (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} [DecidableEq (Quiver.Star a)]
    (I J : Finset (Quiver.Star a)) :
    IsRightLcm (ybmDelta hYBM hInv hLND I).2 (ybmDelta hYBM hInv hLND J).2
      (ybmDelta hYBM hInv hLND (I ∪ J)).2 := by
  classical
  have hI := isFinsetRightLcm_ybmDelta hYBM hInv hLND I
  have hJ := isFinsetRightLcm_ybmDelta hYBM hInv hLND J
  have hIJ := isFinsetRightLcm_ybmDelta hYBM hInv hLND (I ∪ J)
  rw [Finset.image_union] at hIJ
  exact isRightLcm_of_isFinsetRightLcm_union hI hJ hIJ

/-- Canonical source vertex `Δ̃_I.source` in `V` of the left-LCM of a finite set `I` of
co-terminal arrows at `c`. -/
noncomputable def ybmTildeDeltaSource (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} (I : Finset (Quiver.Costar c)) : V :=
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  finsetTildeDeltaSource (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND) I

theorem ybmTildeDeltaSource_def (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} (I : Finset (Quiver.Costar c)) :
    ybmTildeDeltaSource hYBM hInv hRND I =
      let _ := isWeakLC_ybmLStar hYBM hInv hRND
      let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
      finsetTildeDeltaSource (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND) I := by rfl

/-- Explicit left-LCM morphism `Δ̃_I` in `StructCat σ` associated to a finite set `I` of
co-terminal arrows at `c`. -/
noncomputable def ybmTildeDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} (I : Finset (Quiver.Costar c)) :
    Quiver.Costar ((StructCat.of σ).obj c) :=
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  Quiver.Costar.mk (ybmBulletQuotToStructCatHom hInv hRND
    (finsetTildeDelta (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND) (ybmBulletRel hRND) I).2)

theorem ybmTildeDelta_def (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} (I : Finset (Quiver.Costar c)) :
    ybmTildeDelta hYBM hInv hRND I =
      let _ := isWeakLC_ybmLStar hYBM hInv hRND
      let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
      Quiver.Costar.mk (ybmBulletQuotToStructCatHom hInv hRND
        (finsetTildeDelta (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
          (ybmBulletRel hRND) I).2) := by rfl

/-- `Δ̃_∅` is the identity morphism in `StructCat σ`. -/
theorem ybmTildeDelta_empty (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) (c : V) :
    ybmTildeDelta hYBM hInv hRND (∅ : Finset (Quiver.Costar c)) =
      Quiver.Costar.mk (𝟙 ((StructCat.of σ).obj c)) := by
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  rw [ybmTildeDelta_def, costar_mk_ybmBulletQuotToStructCatHom
    (finsetTildeDelta_empty (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
      (ybmBulletRel hRND) c)]
  rw [ybmBulletQuotToStructCatHom_id]
  rfl

/-- `Δ̃_{x}` equals the image of `x` in `StructCat σ`. -/
theorem ybmTildeDelta_singleton (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {b c : V} (x : b ⟶ c) :
    ybmTildeDelta hYBM hInv hRND ({Quiver.Costar.mk x} : Finset (Quiver.Costar c)) =
      Quiver.Costar.mk ((StructCat.of σ).map x) := by
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  have hfin := (finsetTildeDelta_eq_of_injective (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
    (ybmBulletRel_sound_pair hRND) (I := {Quiver.Costar.mk x})
    (ys := fun _ : Fin 1 ↦ Quiver.Costar.mk x)
    (fun i j _ ↦ Fin.eq_zero i |>.trans (Fin.eq_zero j).symm)
    (fun z ↦ by simp)
    (tildeDeltaPath_one (ybmLStar hRND) (fun _ : Fin 1 ↦ Quiver.Costar.mk x))).2
  rw [ybmTildeDelta_def, costar_mk_ybmBulletQuotToStructCatHom hfin]
  exact congrArg Quiver.Costar.mk (ybmBulletQuotToStructCatHom_map_path hInv hRND x.toPath)

/-- Computation of `ybmTildeDeltaSource` and `ybmTildeDelta` from any injective enumeration of `I`.
-/
theorem ybmTildeDelta_eq_of_injective (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} {n : ℕ} {I : Finset (Quiver.Costar c)}
    {ys : Fin n → Quiver.Costar c} (hys : Function.Injective ys)
    (himg : ∀ z, z ∈ I ↔ z ∈ Set.range ys) {u : V} {p : Quiver.Path u c}
    (hp : let _ := isWeakLC_ybmLStar hYBM hInv hRND
          tildeDeltaPath (ybmLStar hRND) ys = some ⟨u, p⟩) :
    ybmTildeDeltaSource hYBM hInv hRND I = u ∧
      ybmTildeDelta hYBM hInv hRND I =
        Quiver.Costar.mk ((CategoryTheory.Quotient.functor (structRel σ)).map
          (p : (Paths.of V).obj u ⟶ (Paths.of V).obj c)) := by
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  obtain ⟨hsrc, hdel⟩ := finsetTildeDelta_eq_of_injective (ybmLStar hRND)
    (isSomeOnDistinctCo_ybmLStar hRND) (ybmBulletRel_sound_pair hRND) hys himg hp
  refine ⟨hsrc, ?_⟩
  rw [ybmTildeDelta_def, costar_mk_ybmBulletQuotToStructCatHom hdel]
  exact congrArg Quiver.Costar.mk (ybmBulletQuotToStructCatHom_map_path hInv hRND p)

@[simp] theorem ybmTildeDelta_fst (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} (I : Finset (Quiver.Costar c)) :
    (ybmTildeDelta hYBM hInv hRND I).1 =
      (StructCat.of σ).obj (ybmTildeDeltaSource hYBM hInv hRND I) := by
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  let ys : Fin I.card → Quiver.Costar c := fun i ↦ ((Finset.equivFin I).symm i).1
  have hr := tildeDeltaPath_isSome_of_injective (ybmLStar hRND)
    (isSomeOnDistinctCo_ybmLStar hRND) (equivFin_inj I)
  have himg : ∀ z : Quiver.Costar c, z ∈ I ↔ z ∈ Set.range ys := fun z ↦
    ⟨fun hz ↦ ⟨Finset.equivFin I ⟨z, hz⟩,
        congrArg Subtype.val ((Finset.equivFin I).symm_apply_apply ⟨z, hz⟩)⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ ((Finset.equivFin I).symm i).2⟩
  obtain ⟨hsrc, hdel⟩ := ybmTildeDelta_eq_of_injective hYBM hInv hRND (equivFin_inj I) himg
    (Option.some_get hr).symm
  rw [hsrc, hdel]
  rfl

/-- `Δ̃_I` is the left-LCM in `StructCat σ` of the image of `I` under `StructCat.of σ`. -/
theorem isFinsetLeftLcm_ybmTildeDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V}
    [inst : DecidableEq (Quiver.Costar ((StructCat.of σ).obj c))]
    (I : Finset (Quiver.Costar c)) :
    IsFinsetLeftLcm (I.image fun x ↦ Quiver.Costar.mk ((StructCat.of σ).map x.2))
      (ybmTildeDelta hYBM hInv hRND I).2 := by
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  let _ := Classical.decEq (Quiver.Costar ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).obj
    ((Paths.of V).obj c)))
  let J := I.image fun x ↦ Quiver.Costar.mk
    ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map ((Paths.of V).map x.2))
  have hlcm := isFinsetLeftLcm_finsetTildeDelta (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
    (isShortLeftComplemented_ybmBulletRel hInv hRND)
    (hasSharpLeftArrowCube_ybmBulletRel hYBM hInv hRND)
    (fun _ _ _ ↦ ybmLeftComplFn_eq_ybmLStar hRND) I
  have htr := (@isFinsetLeftLcm_ybmBulletQuotToStructCatHom_iff V Q σ hInv hRND
    ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).obj ((Paths.of V).obj c)) inst J _
    (finsetTildeDelta (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
      (ybmBulletRel hRND) I).2).mpr hlcm
  have himg : (@Finset.image _ (Quiver.Costar ((StructCat.of σ).obj c)) inst
      (fun s ↦ Quiver.Costar.mk (ybmBulletQuotToStructCatHom hInv hRND s.2)) J) =
      I.image fun x ↦ Quiver.Costar.mk ((StructCat.of σ).map x.2) := by
    ext z
    simp only [J, Finset.mem_image]
    constructor
    · rintro ⟨s, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (congrArg Quiver.Costar.mk
        (ybmBulletQuotToStructCatHom_map_path hInv hRND x.2.toPath)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩,
        congrArg Quiver.Costar.mk (ybmBulletQuotToStructCatHom_map_path hInv hRND x.2.toPath)⟩
  change IsFinsetLeftLcm (@Finset.image _ (Quiver.Costar ((StructCat.of σ).obj c)) inst
      (fun s ↦ Quiver.Costar.mk (ybmBulletQuotToStructCatHom hInv hRND s.2)) J) _ at htr
  rw [himg] at htr
  rw [ybmTildeDelta_def]
  exact htr

private lemma isLeftLcm_of_isFinsetLeftLcm_union {C : Type u} [Category.{v} C]
    {X₁ X₂ X Z : C} [DecidableEq (Quiver.Costar Z)] {I J : Finset (Quiver.Costar Z)}
    {m₁ : X₁ ⟶ Z} {m₂ : X₂ ⟶ Z} {m : X ⟶ Z}
    (hI : IsFinsetLeftLcm I m₁) (hJ : IsFinsetLeftLcm J m₂) (hIJ : IsFinsetLeftLcm (I ∪ J) m) :
    IsLeftLcm m₁ m₂ m := by
  rw [isLeftLcm_iff]
  refine ⟨⟨hI.2 m fun x hx ↦ hIJ.1 x (Finset.mem_union_left J hx),
      hJ.2 m fun x hx ↦ hIJ.1 x (Finset.mem_union_right I hx)⟩, fun _ m' hm' ↦ ?_⟩
  refine hIJ.2 m' fun x hx ↦ ?_
  rcases Finset.mem_union.mp hx with hxI | hxJ
  · exact rightDiv_trans (hI.1 x hxI) hm'.1
  · exact rightDiv_trans (hJ.1 x hxJ) hm'.2

/-- `Δ̃_{I ∪ J}` is the binary left-LCM of `Δ̃_I` and `Δ̃_J` in `StructCat σ`. -/
theorem isLeftLcm_ybmTildeDelta_union (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} [DecidableEq (Quiver.Costar c)]
    (I J : Finset (Quiver.Costar c)) :
    IsLeftLcm (ybmTildeDelta hYBM hInv hRND I).2 (ybmTildeDelta hYBM hInv hRND J).2
      (ybmTildeDelta hYBM hInv hRND (I ∪ J)).2 := by
  classical
  have hI := isFinsetLeftLcm_ybmTildeDelta hYBM hInv hRND I
  have hJ := isFinsetLeftLcm_ybmTildeDelta hYBM hInv hRND J
  have hIJ := isFinsetLeftLcm_ybmTildeDelta hYBM hInv hRND (I ∪ J)
  rw [Finset.image_union] at hIJ
  exact isLeftLcm_of_isFinsetLeftLcm_union hI hJ hIJ

end ExplicitDeltas

section HomogeneousLength

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

/-- Well-defined homogeneous path length of a morphism in `StructCat σ`, computed via the
homogeneous star presentation `ybmStarRel hLND`. -/
def structCatLength (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y : StructCat σ} (f : X ⟶ Y) : ℕ :=
  quotientLength (isHomogeneousRel_ybmStarRel hLND)
    ((structCatEquivYBMQuot hInv hLND).functor.map f)

theorem structCatLength_def (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y : StructCat σ} (f : X ⟶ Y) :
    structCatLength hInv hLND f =
      quotientLength (isHomogeneousRel_ybmStarRel hLND)
        ((structCatEquivYBMQuot hInv hLND).functor.map f) := by rfl

@[simp] theorem structCatLength_id (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    (X : StructCat σ) : structCatLength hInv hLND (𝟙 X) = 0 := by
  rw [structCatLength_def, (structCatEquivYBMQuot hInv hLND).functor.map_id, quotientLength_id]

@[simp] theorem structCatLength_of_map (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {a b : V} (x : a ⟶ b) : structCatLength hInv hLND ((StructCat.of σ).map x) = 1 := by
  rw [structCatLength_def, structCatEquivYBMQuot_functor_map_of]
  exact quotientLength_mk (isHomogeneousRel_ybmStarRel hLND) x.toPath

@[simp] theorem structCatLength_comp (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y Z : StructCat σ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    structCatLength hInv hLND (f ≫ g) =
      structCatLength hInv hLND f + structCatLength hInv hLND g := by
  rw [structCatLength_def, structCatLength_def, structCatLength_def,
    (structCatEquivYBMQuot hInv hLND).functor.map_comp, quotientLength_comp]

/-- In `StructCat σ`, a morphism has length `0` if and only if it is an isomorphism. -/
theorem structCatLength_eq_zero_iff_isIso (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y : StructCat σ} (f : X ⟶ Y) : structCatLength hInv hLND f = 0 ↔ IsIso f := by
  rw [structCatLength_def, quotientLength_eq_zero_iff_isIso]
  refine ⟨fun h ↦ ?_, fun _ ↦ Functor.map_isIso _ f⟩
  have h1 := Functor.map_isIso (structCatEquivYBMQuot hInv hLND).inverse
    ((structCatEquivYBMQuot hInv hLND).functor.map f)
  rwa [structCatEquivYBMQuot_map_left_inv] at h1

/-- The length of `Δ_I` in `StructCat σ` equals `I.card`. -/
@[simp] theorem structCatLength_ybmDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} (I : Finset (Quiver.Star a)) :
    structCatLength hInv hLND (ybmDelta hYBM hInv hLND I).2 = I.card := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  rw [structCatLength_def, ybmDelta_def]
  change quotientLength (isHomogeneousRel_ybmStarRel hLND)
    ((structCatEquivYBMQuot hInv hLND).functor.map
      ((structCatEquivYBMQuot hInv hLND).inverse.map
        (finsetDelta (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) (ybmStarRel hLND) I).2)) =
    I.card
  rw [structCatEquivYBMQuot_map_right_inv]
  exact quotientLength_finsetDelta (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
    (isHomogeneousRel_ybmStarRel hLND) I

/-- `structCatLength` agrees with the length induced by the homogeneous bullet presentation
`ybmBulletRel hRND`. -/
theorem structCatLength_eq_bulletQuotientLength (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (hRND : IsRightNondegenerate σ) {X Y : StructCat σ}
    (f : X ⟶ Y) :
    structCatLength hInv hLND f =
      quotientLength (isHomogeneousRel_ybmBulletRel hRND)
        ((structCatEquivYBMBulletQuot hInv hRND).functor.map f) := by
  rcases X with ⟨a⟩; rcases Y with ⟨b⟩
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (structRel σ)).map_surjective f
  rw [structCatLength_def]
  change quotientLength (isHomogeneousRel_ybmStarRel hLND)
      ((structCatEquivYBMQuot hInv hLND).functor.map
        ((structCatEquivYBMQuot hInv hLND).inverse.map
          ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map p))) =
    quotientLength (isHomogeneousRel_ybmBulletRel hRND)
      ((structCatEquivYBMBulletQuot hInv hRND).functor.map
        ((structCatEquivYBMBulletQuot hInv hRND).inverse.map
          ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map p)))
  rw [structCatEquivYBMQuot_map_right_inv, structCatEquivYBMBulletQuot_map_right_inv]
  change quotientLength (isHomogeneousRel_ybmStarRel hLND)
      ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map p) =
    quotientLength (isHomogeneousRel_ybmBulletRel hRND)
      ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map p)
  rw [quotientLength_def, quotientLength_def]

/-- The length of `Δ̃_I` in `StructCat σ` equals `I.card`. -/
@[simp] theorem structCatLength_ybmTildeDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (hRND : IsRightNondegenerate σ) {c : V}
    (I : Finset (Quiver.Costar c)) :
    structCatLength hInv hLND (ybmTildeDelta hYBM hInv hRND I).2 = I.card := by
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  rw [structCatLength_eq_bulletQuotientLength hInv hLND hRND, ybmTildeDelta_def]
  change quotientLength (isHomogeneousRel_ybmBulletRel hRND)
    ((structCatEquivYBMBulletQuot hInv hRND).functor.map
      ((structCatEquivYBMBulletQuot hInv hRND).inverse.map
        (finsetTildeDelta (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
          (ybmBulletRel hRND) I).2)) = I.card
  rw [structCatEquivYBMBulletQuot_map_right_inv]
  exact quotientLength_finsetTildeDelta (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
    (isHomogeneousRel_ybmBulletRel hRND) I

end HomogeneousLength

section PropDeltas

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

private lemma ybmGarsideFamily_of_star_eq {X Y : StructCat σ} {f : X ⟶ Y} {Z : StructCat σ}
    {g : X ⟶ Z} (h : Quiver.Star.mk f = Quiver.Star.mk g) (hg : ybmGarsideFamily σ g) :
    ybmGarsideFamily σ f := by
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq hf
  exact hg

private lemma isRightLcm_of_star_eq {X Y Z W : StructCat σ} {f : X ⟶ Y} {g : X ⟶ Z}
    {Y' Z' : StructCat σ} {f' : X ⟶ Y'} {g' : X ⟶ Z'} {m : X ⟶ W}
    (hf : Quiver.Star.mk f = Quiver.Star.mk f') (hg : Quiver.Star.mk g = Quiver.Star.mk g')
    (hm : IsRightLcm f g m) : IsRightLcm f' g' m := by
  obtain ⟨rfl, hf'⟩ := Sigma.mk.inj hf; obtain rfl := eq_of_heq hf'
  obtain ⟨rfl, hg'⟩ := Sigma.mk.inj hg; obtain rfl := eq_of_heq hg'
  exact hm

/-- Explicit description of the minimal Garside family `ybmGarsideFamily σ` as `{Δ_I}` over all
finite subsets `I ⊆ Quiver.Star X.as` (including `I = ∅` for identities). -/
theorem ybmGarsideFamily_iff_exists_finset (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    ybmGarsideFamily σ f ↔
      ∃ I : Finset (@Quiver.Star V Q X.as), Quiver.Star.mk f = ybmDelta hYBM hInv hLND I := by
  let _ := isLeftCancellative_structCat hYBM hInv hLND
  let _ := hasNoNontrivialIso_structCat hYBM hInv hLND
  constructor
  · intro hf
    let EΔ : MorphismProperty (StructCat σ) := fun X _ g ↦
      ∃ I : Finset (@Quiver.Star V Q X.as), Quiver.Star.mk g = ybmDelta hYBM hInv hLND I
    have hle : ybmGarsideFamily σ ≤ EΔ := by
      rw [ybmGarsideFamily_def]
      refine rightLcmClosure_le_of_closed ?_ ?_ ?_
      · intro X₁ Y₁ g hg
        obtain ⟨x, rfl⟩ := (ybmAtoms_iff σ g).mp hg
        exact ⟨{Quiver.Star.mk x}, (ybmDelta_singleton hYBM hInv hLND x).symm⟩
      · intro X₁
        exact ⟨∅, (ybmDelta_empty hYBM hInv hLND (X₁.as : V)).symm⟩
      · intro X₁ Y₁ Z₁ W₁ u v m ⟨I, hu⟩ ⟨J, hv⟩ hm
        classical
        have hI : IsRightLcm (ybmDelta hYBM hInv hLND I).2 (ybmDelta hYBM hInv hLND J).2 m :=
          isRightLcm_of_star_eq hu hv hm
        have hU : IsRightLcm (ybmDelta hYBM hInv hLND I).2 (ybmDelta hYBM hInv hLND J).2
            (ybmDelta hYBM hInv hLND (I ∪ J)).2 :=
          isRightLcm_ybmDelta_union hYBM hInv hLND I J
        exact ⟨I ∪ J, leftDiv_antisymm (hI.2 _ hU.1) (hU.2 m hI.1)⟩
    exact hle f hf
  · rintro ⟨I, hI⟩
    have hall : ∀ J : Finset (@Quiver.Star V Q X.as),
        ybmGarsideFamily σ (ybmDelta hYBM hInv hLND J).2 := by
      classical
      intro J
      induction J using Finset.induction with
      | empty =>
        refine ybmGarsideFamily_of_star_eq (ybmDelta_empty hYBM hInv hLND (X.as : V)) ?_
        rw [ybmGarsideFamily_def]
        exact rightLcmClosure_id (ybmAtoms σ) X
      | @insert x J hx ih =>
        have hclosed := (isGarsideFamily_ybmGarsideFamily hYBM hInv hLND).isClosedUnderRightLcm
          (isRightIsoClosed_of_hasNoNontrivialIso (ybmGarsideFamily σ))
          (fun Z ↦ by rw [ybmGarsideFamily_def]; exact rightLcmClosure_id (ybmAtoms σ) Z)
        have hsing : ybmGarsideFamily σ (ybmDelta hYBM hInv hLND {x}).2 := by
          refine ybmGarsideFamily_of_star_eq (ybmDelta_singleton hYBM hInv hLND x.2) ?_
          rw [ybmGarsideFamily_def]
          exact le_rightLcmClosure (ybmAtoms σ) _ (ybmAtoms_of_map σ x.2)
        rw [Finset.insert_eq]
        exact hclosed _ _ _ hsing ih (isRightLcm_ybmDelta_union hYBM hInv hLND {x} J)
    exact ybmGarsideFamily_of_star_eq hI (hall I)

/-- Characterization `\label{prop:Deltas}` of the Garside family `ybmGarsideFamily σ` as the
union of `{Δ_I | 1 ≤ |I| < +∞}` and all identities. -/
theorem ybmGarsideFamily_iff_delta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    ybmGarsideFamily σ f ↔ Quiver.Star.mk f = Quiver.Star.mk (𝟙 X) ∨
      ∃ I : Finset (@Quiver.Star V Q X.as),
        I.Nonempty ∧ Quiver.Star.mk f = ybmDelta hYBM hInv hLND I := by
  rw [ybmGarsideFamily_iff_exists_finset hYBM hInv hLND f]
  constructor
  · rintro ⟨I, hI⟩
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (hI.trans (ybmDelta_empty hYBM hInv hLND (X.as : V)))
    · exact Or.inr ⟨I, hne, hI⟩
  · rintro (hid | ⟨I, _, hI⟩)
    · exact ⟨∅, hid.trans (ybmDelta_empty hYBM hInv hLND (X.as : V)).symm⟩
    · exact ⟨I, hI⟩

end PropDeltas

section DualOmegaAndDelta

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

private lemma perm_eq_extendPerm_last {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hl : τ (Fin.last n) = Fin.last n) : ∃ π : Equiv.Perm (Fin n), extendPerm π = τ := by
  have hc : ∀ j : Fin n, τ j.castSucc ≠ Fin.last n :=
    fun j h ↦ Fin.castSucc_ne_last j (τ.injective (h.trans hl.symm))
  have hcS : ∀ j : Fin n, τ.symm j.castSucc ≠ Fin.last n := fun j h ↦
    Fin.castSucc_ne_last j (τ.symm.injective (h.trans (τ.symm_apply_eq.mpr hl.symm).symm))
  refine ⟨⟨fun j ↦ (τ j.castSucc).castPred (hc j), fun j ↦ (τ.symm j.castSucc).castPred (hcS j),
    fun _ ↦ Fin.castSucc_injective _ (by simp), fun _ ↦ Fin.castSucc_injective _ (by simp)⟩,
    Equiv.ext fun i ↦ by induction i using Fin.lastCases <;> simp [hl, Fin.castSucc_castPred]⟩

private noncomputable def moveToEndEquiv {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (moveToEndFun i) (Finite.injective_iff_bijective.mp (moveToEndFun_injective i))

private lemma moveToEndEquiv_apply {n : ℕ} (i j : Fin (n + 1)) :
    moveToEndEquiv i j = moveToEndFun i j := rfl

private lemma omega_comp_perm_moveToEnd (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) →
    Option (Quiver.Star b)) [IsWeakRC star] {a : V} {n : ℕ} (xs : Fin (n + 1) → Quiver.Star a)
    (sw : Equiv.Perm (Fin (n + 1))) (m : Fin (n + 1)) :
    omega star (fun j ↦ xs (sw (moveToEndFun m j))) =
      omega star (fun j ↦ xs (moveToEndFun (sw m) j)) := by
  let e₁ : Equiv.Perm (Fin (n + 1)) := sw * moveToEndEquiv m
  let e₂ : Equiv.Perm (Fin (n + 1)) := moveToEndEquiv (sw m)
  let τ : Equiv.Perm (Fin (n + 1)) := e₂.symm * e₁
  have hl : τ (Fin.last n) = Fin.last n := by
    dsimp only [τ, e₁, e₂, Equiv.Perm.mul_apply]
    rw [Equiv.symm_apply_eq]
    simp only [moveToEndEquiv_apply, moveToEndFun_last]
  obtain ⟨π, hπ⟩ := perm_eq_extendPerm_last τ hl
  have heq : (fun j ↦ xs (sw (moveToEndFun m j))) =
      fun j ↦ xs (moveToEndFun (sw m) (extendPerm π j)) := funext fun j ↦ by
    rw [hπ]
    change xs (e₁ j) = xs (e₂ ((e₂.symm * e₁) j))
    simp
  rw [heq]
  exact omega_perm star π (fun j ↦ xs (moveToEndFun (sw m) j))

private lemma tildeOmega_eq_of_total_eq (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) →
    Option (Quiver.Costar b)) {v₁ v₂ : V} {k : ℕ} {ys₁ : Fin (k + 1) → Quiver.Costar v₁}
    {ys₂ : Fin (k + 1) → Quiver.Costar v₂} (hv : v₁ = v₂)
    (h : ∀ j, (Quiver.Total.mk (ys₁ j).1 v₁ (ys₁ j).2 : Quiver.Total V) =
      Quiver.Total.mk (ys₂ j).1 v₂ (ys₂ j).2) :
    tildeOmega lstar ys₁ = tildeOmega lstar ys₂ := by
  subst hv
  have hy : ys₁ = ys₂ := funext fun j ↦ by
    obtain ⟨h1, _, h3⟩ := Quiver.Total.ext_iff.mp (h j)
    exact Sigma.ext h1 h3
  rw [hy]

/-- Canonical target vertex `Δ_n(xs).target` in `V` of an injective tuple `xs : Fin n → Star a`.
-/
noncomputable def ybmDeltaTupleTarget (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} {n : ℕ} {xs : Fin n → Quiver.Star a}
    (hxs : Function.Injective xs) : V :=
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  (Option.get _ (deltaPath_isSome_of_injective (ybmStar hLND)
    (isSomeOnDistinct_ybmStar hLND) hxs)).1

theorem ybmDeltaTupleTarget_def (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} {n : ℕ} {xs : Fin n → Quiver.Star a}
    (hxs : Function.Injective xs) :
    ybmDeltaTupleTarget hYBM hInv hLND hxs =
      let _ := isWeakRC_ybmStar hYBM hInv hLND
      let _ := isLeftNondegenerateWeakRC_ybmStar hLND
      (Option.get _ (deltaPath_isSome_of_injective (ybmStar hLND)
        (isSomeOnDistinct_ybmStar hLND) hxs)).1 := by rfl

private lemma deltaPath_perm_target_eq (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} {n : ℕ} {xs : Fin n → Quiver.Star a}
    (hxs : Function.Injective xs) (π : Equiv.Perm (Fin n)) :
    ybmDeltaTupleTarget hYBM hInv hLND (hxs.comp π.injective) =
      ybmDeltaTupleTarget hYBM hInv hLND hxs := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  have hr := deltaPath_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) hxs
  have hrm := deltaPath_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
    (hxs.comp π.injective)
  obtain ⟨p', hp', _⟩ := deltaPath_quotient_perm (ybmStar hLND) (ybmStarRel_sound_pair hLND) π
    (Option.some_get hr).symm
  have h1 : Option.get _ hrm = ⟨(Option.get _ hr).1, p'⟩ :=
    Option.some.inj ((Option.some_get hrm).trans hp')
  have h2 := congrArg Sigma.fst h1
  rw [ybmDeltaTupleTarget_def, ybmDeltaTupleTarget_def]
  exact h2

/-- All arrows `Ω_{n+1}(x_0, …, \hat{x}_i, …, x_n, x_i)` have the same target
`ybmDeltaTupleTarget hYBM hInv hLND hxs`. -/
theorem ybmTildeX_target_eq (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} {n : ℕ} {xs : Fin (n + 1) → Quiver.Star a}
    (hxs : Function.Injective xs) (i : Fin (n + 1)) {t : Quiver.Total V}
    (ht : omega (ybmStar hLND) (fun j ↦ xs (moveToEndFun i j)) = some t) :
    t.right = ybmDeltaTupleTarget hYBM hInv hLND hxs := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  let ys : Fin (n + 1) → Quiver.Star a := fun j ↦ xs (moveToEndFun i j)
  have hys : Function.Injective ys := hxs.comp (moveToEndFun_injective i)
  have hinit : Function.Injective (Fin.init ys) :=
    fun j₁ j₂ h ↦ Fin.castSucc_injective _ (hys h)
  obtain ⟨⟨v, p₀⟩, hΔ₀⟩ := Option.isSome_iff_exists.mp
    (deltaPath_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) hinit)
  obtain ⟨e, _, _, hΔ⟩ := deltaPath_eq_some_of_omega (ybmStar hLND) hΔ₀ ht
  have hperm := deltaPath_perm_target_eq hYBM hInv hLND hxs (moveToEndEquiv i)
  have hget := deltaPath_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
    (hxs.comp (moveToEndEquiv i).injective)
  have h1 : Option.get _ hget = ⟨t.right, p₀.comp e.toPath⟩ :=
    Option.some.inj ((Option.some_get hget).trans hΔ)
  have h2 := (congrArg Sigma.fst h1).symm
  rw [← hperm, ybmDeltaTupleTarget_def]
  exact h2

/-- Dual co-terminal arrow `x̃_i := Ω_{n+1}(x_0, …, \hat{x}_i, …, x_n, x_i)` viewed in
`Quiver.Costar (ybmDeltaTupleTarget hYBM hInv hLND hxs)`. -/
noncomputable def ybmTildeX (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} {n : ℕ} {xs : Fin (n + 1) → Quiver.Star a}
    (hxs : Function.Injective xs) (i : Fin (n + 1)) :
    Quiver.Costar (ybmDeltaTupleTarget hYBM hInv hLND hxs) :=
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  let ht := omega_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
    (hxs.comp (moveToEndFun_injective i))
  let t := Option.get _ ht
  ⟨t.left, Quiver.homOfEq t.hom rfl
    (ybmTildeX_target_eq hYBM hInv hLND hxs i (Option.some_get ht).symm)⟩

theorem ybmTildeX_def (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} {n : ℕ} {xs : Fin (n + 1) → Quiver.Star a}
    (hxs : Function.Injective xs) (i : Fin (n + 1)) :
    ybmTildeX hYBM hInv hLND hxs i =
      let _ := isWeakRC_ybmStar hYBM hInv hLND
      let _ := isLeftNondegenerateWeakRC_ybmStar hLND
      let ht := omega_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
        (hxs.comp (moveToEndFun_injective i))
      let t := Option.get _ ht
      ⟨t.left, Quiver.homOfEq t.hom rfl
        (ybmTildeX_target_eq hYBM hInv hLND hxs i (Option.some_get ht).symm)⟩ := by rfl

private lemma total_mk_homOfEq_right {u v₁ v₂ : V} (f : u ⟶ v₁) (h : v₁ = v₂) :
    (Quiver.Total.mk u v₂ (Quiver.homOfEq f rfl h) : Quiver.Total V) =
      Quiver.Total.mk u v₁ f := by cases h; rfl

/-- Total-arrow identification of `Ω_{n+1}(x_0, …, \hat{x}_i, …, x_n, x_i)` with `x̃_i`. -/
theorem omega_moveToEnd_eq_ybmTildeX (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} {n : ℕ} {xs : Fin (n + 1) → Quiver.Star a}
    (hxs : Function.Injective xs) (i : Fin (n + 1)) :
    omega (ybmStar hLND) (fun j ↦ xs (moveToEndFun i j)) =
      some (Quiver.Total.mk (ybmTildeX hYBM hInv hLND hxs i).1
        (ybmDeltaTupleTarget hYBM hInv hLND hxs) (ybmTildeX hYBM hInv hLND hxs i).2) := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  let ht := omega_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND)
    (hxs.comp (moveToEndFun_injective i))
  have hget := (Option.some_get ht).symm
  rw [ybmTildeX_def]
  dsimp only
  rw [total_mk_homOfEq_right]
  exact hget

/-- The dual arrows `x̃_0, …, x̃_n` are pairwise distinct when `σ` is non-degenerate. -/
theorem ybmTildeX_injective (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {a : V} {n : ℕ} {xs : Fin (n + 1) → Quiver.Star a}
    (hxs : Function.Injective xs) :
    Function.Injective (ybmTildeX hYBM hInv hND.1 hxs) := by
  let _ := isWeakRC_ybmStar hYBM hInv hND.1
  let _ := isLeftNondegenerateWeakRC_ybmStar hND.1
  intro i j hij
  by_contra hne
  cases n with
  | zero => exact hne ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)
  | succ m =>
    have hkne : (moveToEndEquiv i).symm j ≠ Fin.last (m + 1) := by
      intro h
      apply Ne.symm hne
      simpa [moveToEndEquiv_apply] using congrArg (moveToEndEquiv i) h
    let k : Fin (m + 1) := ((moveToEndEquiv i).symm j).castPred hkne
    let τ₀ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k (Fin.last m)
    let p₁ : Equiv.Perm (Fin (m + 2)) := moveToEndEquiv i * extendPerm τ₀
    let swL : Equiv.Perm (Fin (m + 2)) :=
      Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
    let p₂ : Equiv.Perm (Fin (m + 2)) := p₁ * swL
    have hp1_last : p₁ (Fin.last (m + 1)) = i := by
      simp [p₁, moveToEndEquiv_apply]
    have hp1_penult : p₁ (Fin.castSucc (Fin.last m)) = j := by
      change moveToEndEquiv i (extendPerm τ₀ (Fin.last m).castSucc) = j
      rw [extendPerm_castSucc]
      simp [τ₀, k, Fin.castSucc_castPred]
    have hp2_last : p₂ (Fin.last (m + 1)) = j := by
      change p₁ (swL (Fin.last (m + 1))) = j
      rw [Equiv.swap_apply_right]; exact hp1_penult
    have hp2_penult : p₂ (Fin.castSucc (Fin.last m)) = i := by
      change p₁ (swL (Fin.castSucc (Fin.last m))) = i
      rw [Equiv.swap_apply_left]; exact hp1_last
    have hp2_init2 (l : Fin m) : p₂ l.castSucc.castSucc = p₁ l.castSucc.castSucc := by
      change p₁ (swL l.castSucc.castSucc) = p₁ l.castSucc.castSucc
      rw [Equiv.swap_apply_of_ne_of_ne
        (Fin.castSucc_injective _ |>.ne (Fin.castSucc_ne_last l)) (Fin.castSucc_ne_last _)]
    let ys₁ : Fin m → Quiver.Star a := fun l ↦ xs (p₁ l.castSucc.castSucc)
    let zs₁ : Fin (m + 2) → Quiver.Star a := Fin.snoc (Fin.snoc ys₁ (xs j)) (xs i)
    let zs₂ : Fin (m + 2) → Quiver.Star a := Fin.snoc (Fin.snoc ys₁ (xs i)) (xs j)
    have hzs1 : zs₁ = fun z ↦ xs (p₁ z) := funext <| Fin.lastCases
      (by simp [zs₁, hp1_last])
      (Fin.lastCases (by simp [zs₁, hp1_penult]) fun l ↦ by simp [zs₁, ys₁])
    have hzs2 : zs₂ = fun z ↦ xs (p₂ z) := funext <| Fin.lastCases
      (by simp [zs₂, hp2_last])
      (Fin.lastCases (by simp [zs₂, hp2_penult]) fun l ↦ by simp [zs₂, ys₁, hp2_init2 l])
    have hom1 : omega (ybmStar hND.1) zs₁ =
        omega (ybmStar hND.1) (fun z ↦ xs (moveToEndFun i z)) := by
      rw [hzs1]
      exact omega_perm (ybmStar hND.1) τ₀ (fun z ↦ xs (moveToEndFun i z))
    have hom2 : omega (ybmStar hND.1) zs₂ =
        omega (ybmStar hND.1) (fun z ↦ xs (moveToEndFun j z)) := by
      let τ₂ : Equiv.Perm (Fin (m + 2)) := (moveToEndEquiv j).symm * p₂
      have hlast2 : τ₂ (Fin.last (m + 1)) = Fin.last (m + 1) := by
        dsimp [τ₂]; rw [Equiv.symm_apply_eq]; simpa [moveToEndEquiv_apply] using hp2_last
      obtain ⟨π₂, hπ₂⟩ := perm_eq_extendPerm_last τ₂ hlast2
      have hzs2' : zs₂ = fun z ↦ xs (moveToEndFun j (extendPerm π₂ z)) := by
        rw [hzs2]; funext z; rw [hπ₂]
        change xs (p₂ z) = xs (moveToEndEquiv j (((moveToEndEquiv j).symm * p₂) z))
        simp
      rw [hzs2']
      exact omega_perm (ybmStar hND.1) π₂ (fun z ↦ xs (moveToEndFun j z))
    have hi1 : Fin.init zs₁ = Fin.snoc ys₁ (xs j) :=
      funext fun q ↦ by simp [zs₁, Fin.init]
    have hd1 : dropPenult zs₁ = Fin.snoc ys₁ (xs i) := funext <| Fin.lastCases
      (by rw [dropPenult_last]; simp [zs₁])
      fun l ↦ by rw [dropPenult_castSucc]; simp [zs₁, ys₁]
    have hi2 : Fin.init zs₂ = Fin.snoc ys₁ (xs i) :=
      funext fun q ↦ by simp [zs₂, Fin.init]
    have hd2 : dropPenult zs₂ = Fin.snoc ys₁ (xs j) := funext <| Fin.lastCases
      (by rw [dropPenult_last]; simp [zs₂])
      fun l ↦ by rw [dropPenult_castSucc]; simp [zs₂, ys₁]
    have hys1 : Function.Injective ys₁ := fun l₁ l₂ hl ↦
      Fin.castSucc_injective _ (Fin.castSucc_injective _ (p₁.injective (hxs hl)))
    have hxi_nr : xs i ∉ Set.range ys₁ := by
      rintro ⟨l, hl⟩
      have heq := p₁.injective (hxs (hl.trans (congrArg xs hp1_last.symm)))
      exact Fin.castSucc_ne_last _ heq
    have hxj_nr : xs j ∉ Set.range ys₁ := by
      rintro ⟨l, hl⟩
      have heq := p₁.injective (hxs (hl.trans (congrArg xs hp1_penult.symm)))
      exact Fin.castSucc_ne_last l (Fin.castSucc_injective _ heq)
    obtain ⟨tx, ty, htx, hty, hleft, htxy⟩ := omega_ne_of_snoc (ybmStar hND.1)
      (isSomeOnDistinct_ybmStar hND.1) hys1 hxi_nr hxj_nr (fun h ↦ hne (hxs h))
    rcases tx with ⟨f, b₁, u₁⟩
    rcases ty with ⟨f₂, b₂, u₂⟩
    dsimp at hleft
    subst hleft
    have hs1 : (omega (ybmStar hND.1) zs₁).isSome := by
      rw [hom1]
      exact omega_isSome_of_injective (ybmStar hND.1) (isSomeOnDistinct_ybmStar hND.1)
        (hxs.comp (moveToEndFun_injective i))
    have hzeq : omega (ybmStar hND.1) zs₁ = omega (ybmStar hND.1) zs₂ := by
      rw [hom1, hom2, omega_moveToEnd_eq_ybmTildeX, omega_moveToEnd_eq_ybmTildeX, hij]
    rw [omega_succ, hi1, hd1, hty, htx] at hs1 hzeq
    rw [omega_succ, hi2, hd2, htx, hty] at hzeq
    dsimp only at hs1 hzeq
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at hs1 hzeq
    simp only [ybmStar_apply, Option.map_some] at hzeq
    have hzeq' := Option.some.inj hzeq
    have hb : b₁ = b₂ := (congrArg Quiver.Total.left hzeq').symm
    subst hb
    obtain ⟨_, hfst, hhom⟩ := Quiver.Total.ext_iff.mp hzeq'
    have hr_eq : ybmStarTotal hND.1 u₂ u₁ = ybmStarTotal hND.1 u₁ u₂ :=
      Sigma.ext hfst hhom
    let r := ybmStarTotal hND.1 u₁ u₂
    have hsymm1 := ybmStarTotal_symm_rAct_total hInv hND.1 u₁ u₂
    have hsymm2 := ybmStarTotal_symm_rAct_total hInv hND.1 u₂ u₁
    rw [hr_eq] at hsymm1 hsymm2
    obtain ⟨hmid, _, hact⟩ := Quiver.Total.ext_iff.mp (hsymm1.symm.trans hsymm2)
    have hcostar : rightActEquiv hND.2 r.2 ⟨f, u₁⟩ = rightActEquiv hND.2 r.2 ⟨f, u₂⟩ :=
      Sigma.ext hmid hact
    obtain ⟨_, hu⟩ := Sigma.mk.inj ((rightActEquiv hND.2 r.2).injective hcostar)
    obtain rfl := eq_of_heq hu
    exact htxy rfl

private lemma moveToEndFun_last_self {n : ℕ} (j : Fin (n + 1)) :
    moveToEndFun (Fin.last n) j = j := by
  induction j using Fin.lastCases with
  | last => exact moveToEndFun_last (Fin.last n)
  | cast l =>
    rw [moveToEndFun_castSucc, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last l)]

private lemma omega_eq_tildeOmega_aux (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (hRND : IsRightNondegenerate σ) :
    ∀ (k : ℕ) {a : V} {n : ℕ} (xs : Fin (n + 1) → Quiver.Star a)
      (hxs : Function.Injective xs) (i : ℕ) (hik : i + k = n),
      omega (ybmStar hLND) (prefixTuple xs (i + 1) (by omega)) =
        tildeOmega (ybmLStar hRND)
          (fun j : Fin (k + 1) ↦ ybmTildeX hYBM hInv hLND hxs ⟨i + j.val, by omega⟩) := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  intro k
  induction k with
  | zero =>
    intro a n xs hxs i hik
    obtain rfl : i = n := by omega
    have hpref : prefixTuple xs (i + 1) (by omega) = fun j ↦ xs (moveToEndFun (Fin.last i) j) :=
      funext fun j ↦ by simp [prefixTuple_apply, moveToEndFun_last_self]
    rw [hpref, omega_moveToEnd_eq_ybmTildeX, tildeOmega_zero]
    rfl
  | succ m ih =>
    intro a n xs hxs i hik
    let ys : Fin (m + 2) → Quiver.Costar (ybmDeltaTupleTarget hYBM hInv hLND hxs) :=
      fun j ↦ ybmTildeX hYBM hInv hLND hxs ⟨i + j.val, by omega⟩
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    let xs' : Fin (n + 1) → Quiver.Star a := fun l ↦ xs (sw l)
    have hxs' : Function.Injective xs' := hxs.comp sw.injective
    have ih_tail : tildeOmega (ybmLStar hRND) (Fin.tail ys) =
        omega (ybmStar hLND) (prefixTuple xs (i + 2) (by omega)) := by
      have htail : Fin.tail ys =
          fun j : Fin (m + 1) ↦ ybmTildeX hYBM hInv hLND hxs ⟨(i + 1) + j.val, by omega⟩ :=
        funext fun j ↦ congrArg (ybmTildeX hYBM hInv hLND hxs) (Fin.ext (by simp; omega))
      rw [htail]
      exact (ih xs hxs (i + 1) (by omega)).symm
    have hdrop : tildeOmega (ybmLStar hRND) (dropSecond ys) =
        omega (ybmStar hLND) (prefixTuple xs' (i + 2) (by omega)) := by
      rw [ih xs' hxs' (i + 1) (by omega)]
      refine tildeOmega_eq_of_total_eq (ybmLStar hRND)
        (deltaPath_perm_target_eq hYBM hInv hLND hxs sw).symm fun j ↦ ?_
      let idx : Fin (n + 1) := ⟨(i + 1) + j.val, by omega⟩
      have hsw : sw idx = ⟨i + ((Fin.succ 0 : Fin (m + 2)).succAbove j).val, by omega⟩ := by
        cases j using Fin.cases with
        | zero =>
          have h1 : idx = ⟨i + 1, by omega⟩ := Fin.ext (by simp [idx])
          have h0 : (Fin.succ 0 : Fin (m + 2)).succAbove (0 : Fin (m + 1)) = 0 :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (Nat.zero_lt_succ 0))
          have h2 : (⟨i + ((Fin.succ 0 : Fin (m + 2)).succAbove (0 : Fin (m + 1))).val,
              by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ :=
            Fin.ext (show i + ((Fin.succ 0 : Fin (m + 2)).succAbove (0 : Fin (m + 1))).val = i
              from by rw [h0]; simp)
          rw [h1, h2]; exact Equiv.swap_apply_right _ _
        | succ l =>
          have hne1 : idx ≠ ⟨i, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [idx] at this; omega
          have hne2 : idx ≠ ⟨i + 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [idx] at this; omega
          have h0 : (Fin.succ 0 : Fin (m + 2)).succAbove l.succ = l.succ.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          apply Fin.ext
          dsimp [idx]
          change i + 1 + (l.val + 1) = i + ((Fin.succ 0 : Fin (m + 2)).succAbove l.succ).val
          rw [h0]
          simp only [Fin.val_succ]
          omega
      have h2 := omega_comp_perm_moveToEnd (ybmStar hLND) xs sw idx
      change omega (ybmStar hLND) (fun z ↦ xs' (moveToEndFun idx z)) =
        omega (ybmStar hLND) (fun z ↦ xs (moveToEndFun (sw idx) z)) at h2
      rw [omega_moveToEnd_eq_ybmTildeX hYBM hInv hLND hxs' idx,
        hsw, omega_moveToEnd_eq_ybmTildeX hYBM hInv hLND hxs] at h2
      have htot := Option.some.inj h2
      rw [dropSecond_apply]
      exact htot.symm
    let S := prefixTuple xs (i + 1) (by omega)
    let S' := prefixTuple xs' (i + 1) (by omega)
    have hS_inj : Function.Injective S := fun p q h ↦ by
      simp only [S, prefixTuple_apply] at h
      exact Fin.castLE_injective _ (hxs h)
    have hS'_inj : Function.Injective S' := fun p q h ↦ by
      simp only [S', prefixTuple_apply] at h
      exact Fin.castLE_injective _ (hxs' h)
    obtain ⟨⟨a₀, b₀, s⟩, hs⟩ := Option.isSome_iff_exists.mp
      (omega_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) hS_inj)
    obtain ⟨⟨a₁, c₀, s'⟩, hs'⟩ := Option.isSome_iff_exists.mp
      (omega_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) hS'_inj)
    have hinitSS' : Fin.init S = Fin.init S' := funext fun l ↦ by
      have hne1 : (⟨l.val, by omega⟩ : Fin (n + 1)) ≠ ⟨i, by omega⟩ :=
        fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      have hne2 : (⟨l.val, by omega⟩ : Fin (n + 1)) ≠ ⟨i + 1, by omega⟩ :=
        fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      simp only [Fin.init, S, S', prefixTuple_apply]
      change xs ⟨l.val, by omega⟩ = xs (sw ⟨l.val, by omega⟩)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have ha_eq : a₀ = a₁ := omega_left_eq_of_init (ybmStar hLND) hinitSS' hs hs'
    subst ha_eq
    have hi_xs : Fin.init (prefixTuple xs (i + 2) (by omega)) = S :=
      funext fun l ↦ by simp [Fin.init, S, prefixTuple_apply]
    have hd_xs : dropPenult (prefixTuple xs (i + 2) (by omega)) = S' := funext <| Fin.lastCases
      (by
        rw [dropPenult_last]
        simp only [S', prefixTuple_apply]
        change xs ⟨i + 1, by omega⟩ = xs (sw ⟨i, by omega⟩)
        simp [sw])
      fun l ↦ by
        rw [dropPenult_castSucc]
        simp only [S', prefixTuple_apply]
        have hne1 : (⟨l.val, by omega⟩ : Fin (n + 1)) ≠ ⟨i, by omega⟩ :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        have hne2 : (⟨l.val, by omega⟩ : Fin (n + 1)) ≠ ⟨i + 1, by omega⟩ :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        change xs ⟨l.val, by omega⟩ = xs (sw ⟨l.val, by omega⟩)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hi_xs' : Fin.init (prefixTuple xs' (i + 2) (by omega)) = S' :=
      funext fun l ↦ by simp [Fin.init, S', prefixTuple_apply]
    have hd_xs' : dropPenult (prefixTuple xs' (i + 2) (by omega)) = S := funext <| Fin.lastCases
      (by
        rw [dropPenult_last]
        simp only [S, prefixTuple_apply]
        change xs (sw ⟨i + 1, by omega⟩) = xs ⟨i, by omega⟩
        simp [sw])
      fun l ↦ by
        rw [dropPenult_castSucc]
        simp only [S, prefixTuple_apply]
        have hne1 : (⟨l.val, by omega⟩ : Fin (n + 1)) ≠ ⟨i, by omega⟩ :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        have hne2 : (⟨l.val, by omega⟩ : Fin (n + 1)) ≠ ⟨i + 1, by omega⟩ :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        change xs (sw ⟨l.val, by omega⟩) = xs ⟨l.val, by omega⟩
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rcases hxy : ybmStarTotal hLND s s' with ⟨d, xy'⟩
    rcases hyx : ybmStarTotal hLND s' s with ⟨d', yx'⟩
    have hd : d = d' := by
      have h := ybmStarTotal_target_eq hInv hLND s s'
      rwa [hxy, hyx] at h
    subst hd
    have hom_t : omega (ybmStar hLND) (prefixTuple xs (i + 2) (by omega)) =
        some (Quiver.Total.mk b₀ d xy') := by
      rw [omega_succ, hi_xs, hd_xs, hs, hs']
      simp [ybmStar_apply, hxy]
    have hom_t' : omega (ybmStar hLND) (prefixTuple xs' (i + 2) (by omega)) =
        some (Quiver.Total.mk c₀ d yx') := by
      rw [omega_succ, hi_xs', hd_xs', hs', hs]
      simp [ybmStar_apply, hyx]
    have hcompat : ybmLStar hRND yx' xy' = some (Quiver.Costar.mk s) :=
      (isWeakRLC_ybmStar_ybmLStar hYBM hInv ⟨hLND, hRND⟩).rc_lc_compat
        (by rw [ybmStar_apply, hxy]) (by rw [ybmStar_apply, hyx])
    change omega (ybmStar hLND) S = tildeOmega (ybmLStar hRND) ys
    rw [hs, tildeOmega_succ, hdrop, ih_tail, hom_t', hom_t]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true rfl), hcompat]
    rfl

/-- Compatibility identity `\label{eq:omega}`: for `xs : Fin (n + 1) → Star a` and
`i : Fin (n + 1)`, `Ω_{i+1}(x_0, …, x_i) = Ω̃_{n+1-i}(x̃_i, …, x̃_n)`. -/
theorem omega_eq_tildeOmega_ybm (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {a : V} {n : ℕ} {xs : Fin (n + 1) → Quiver.Star a}
    (hxs : Function.Injective xs) (i : Fin (n + 1)) :
    omega (ybmStar hND.1) (prefixTuple xs (i.val + 1) (by omega)) =
      tildeOmega (ybmLStar hND.2)
        (fun j : Fin (n - i.val + 1) ↦ ybmTildeX hYBM hInv hND.1 hxs ⟨i.val + j.val, by omega⟩) :=
  omega_eq_tildeOmega_aux hYBM hInv hND.1 hND.2 (n - i.val) xs hxs i.val (by omega)

private lemma deltaPath_eq_tildeDeltaPath_ybm_aux (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) (hRND : IsRightNondegenerate σ)
    {a : V} {n : ℕ} {xs : Fin (n + 1) → Quiver.Star a} (hxs : Function.Injective xs) :
    let _ := isWeakRC_ybmStar hYBM hInv hLND
    let _ := isWeakLC_ybmLStar hYBM hInv hRND
    ∃ p : Quiver.Path a (ybmDeltaTupleTarget hYBM hInv hLND hxs),
      deltaPath (ybmStar hLND) xs = some ⟨ybmDeltaTupleTarget hYBM hInv hLND hxs, p⟩ ∧
      tildeDeltaPath (ybmLStar hRND) (ybmTildeX hYBM hInv hLND hxs) = some ⟨a, p⟩ := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let tgt := ybmDeltaTupleTarget hYBM hInv hLND hxs
  let hr := deltaPath_isSome_of_injective (ybmStar hLND) (isSomeOnDistinct_ybmStar hLND) hxs
  let p : Quiver.Path a tgt := (Option.get _ hr).2
  have hp : deltaPath (ybmStar hLND) xs = some ⟨tgt, p⟩ := (Option.some_get hr).symm
  have aux : ∀ (k i : ℕ) (hik : i + k = n + 1),
      ∃ (u : V) (p₀ : Quiver.Path a u) (q₀ : Quiver.Path u tgt),
        deltaPath (ybmStar hLND) (prefixTuple xs i (by omega)) = some ⟨u, p₀⟩ ∧
        tildeDeltaPath (ybmLStar hRND)
          (fun j : Fin k ↦ ybmTildeX hYBM hInv hLND hxs ⟨i + j.val, by omega⟩) =
            some ⟨u, q₀⟩ ∧
        p₀.comp q₀ = p := by
    intro k
    induction k with
    | zero =>
      intro i hik
      obtain rfl : i = n + 1 := by omega
      have hpref : prefixTuple xs (n + 1 + 0) (by omega) = xs :=
        funext fun _ ↦ by simp [prefixTuple_apply]
      refine ⟨tgt, p, .nil, ?_, tildeDeltaPath_zero (ybmLStar hRND) tgt _, Quiver.Path.comp_nil p⟩
      rw [hpref]; exact hp
    | succ m ih =>
      intro i hik
      obtain ⟨v, p₁, q₁, hΔ₁, hΔt₁, hcomp₁⟩ := ih (i + 1) (by omega)
      obtain ⟨u, p₀, e, hΔ₀, hps, rfl⟩ := deltaPath_succ_some_inv (ybmStar hLND) hΔ₁
      have hinit : Fin.init (prefixTuple xs (i + 1) (by omega)) = prefixTuple xs i (by omega) :=
        funext fun l ↦ by simp only [Fin.init, prefixTuple_apply]; rfl
      have hlast : (prefixTuple xs (i + 1) (by omega)) (Fin.last i) = xs ⟨i, by omega⟩ := by
        simp only [prefixTuple_apply]; rfl
      have hom := (omega_eq_of_deltaPath_init (ybmStar hLND)
        (xs := prefixTuple xs (i + 1) (by omega)) hΔ₀ e).mpr hps
      rw [hinit] at hΔ₀
      let ys : Fin (m + 1) → Quiver.Costar tgt :=
        fun j ↦ ybmTildeX hYBM hInv hLND hxs ⟨i + j.val, by omega⟩
      have hom_tilde : tildeOmega (ybmLStar hRND) ys = some (Quiver.Total.mk u v e) := by
        rw [← omega_eq_tildeOmega_aux hYBM hInv hLND hRND m xs hxs i (by omega)]
        exact hom
      have htail : Fin.tail ys =
          fun j : Fin m ↦ ybmTildeX hYBM hInv hLND hxs ⟨(i + 1) + j.val, by omega⟩ :=
        funext fun j ↦ congrArg (ybmTildeX hYBM hInv hLND hxs) (Fin.ext (by simp; omega))
      obtain ⟨e', he', _, hΔt⟩ := tildeDeltaPath_eq_some_of_tildeOmega (ybmLStar hRND)
        (by rw [htail]; exact hΔt₁) hom_tilde
      obtain ⟨_, _, hee'⟩ := Quiver.Total.ext_iff.mp he'
      have he_eq : e' = e := (eq_of_heq hee').symm
      rw [he_eq] at hΔt
      exact ⟨u, p₀, e.toPath.comp q₁, hΔ₀, hΔt,
        (Quiver.Path.comp_assoc p₀ e.toPath q₁).symm.trans hcomp₁⟩
  obtain ⟨u, p₀, q₀, hΔ₀, hΔt₀, hcomp₀⟩ := aux (n + 1) 0 (by omega)
  have hzero : deltaPath (ybmStar hLND) (prefixTuple xs 0 (by omega)) = some ⟨a, .nil⟩ :=
    deltaPath_zero (ybmStar hLND) a _
  obtain ⟨rfl, hp₀⟩ := Sigma.mk.inj (Option.some.inj (hzero.symm.trans hΔ₀))
  obtain rfl : p₀ = .nil := (eq_of_heq hp₀).symm
  have hq : q₀ = p := by simpa using hcomp₀
  subst hq
  have hys0 : (fun j : Fin (n + 1) ↦ ybmTildeX hYBM hInv hLND hxs ⟨0 + j.val, by omega⟩) =
      ybmTildeX hYBM hInv hLND hxs := funext fun j ↦ congrArg _ (Fin.ext (by simp))
  rw [hys0] at hΔt₀
  exact ⟨p, hp, hΔt₀⟩

/-- Path-level identification `Δ_{n+1}(xs) = Δ̃_{n+1}(x̃)` for injective tuples
`xs : Fin (n + 1) → Star a`. -/
theorem deltaPath_eq_tildeDeltaPath_ybm (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {a : V} {n : ℕ} {xs : Fin (n + 1) → Quiver.Star a}
    (hxs : Function.Injective xs) :
    let _ := isWeakRC_ybmStar hYBM hInv hND.1
    let _ := isWeakLC_ybmLStar hYBM hInv hND.2
    ∃ p : Quiver.Path a (ybmDeltaTupleTarget hYBM hInv hND.1 hxs),
      deltaPath (ybmStar hND.1) xs = some ⟨ybmDeltaTupleTarget hYBM hInv hND.1 hxs, p⟩ ∧
      tildeDeltaPath (ybmLStar hND.2) (ybmTildeX hYBM hInv hND.1 hxs) = some ⟨a, p⟩ :=
  deltaPath_eq_tildeDeltaPath_ybm_aux hYBM hInv hND.1 hND.2 hxs

/-- Identification `Δ_I = Δ̃_{Ĩ}` in `Quiver.Total (StructCat σ)` for any nonempty finite set `I`
enumerated injectively by `xs : Fin (n + 1) → Star a`. -/
theorem ybmDelta_eq_ybmTildeDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {a : V} {n : ℕ} {I : Finset (Quiver.Star a)}
    {xs : Fin (n + 1) → Quiver.Star a} (hxs : Function.Injective xs)
    (himg : ∀ z, z ∈ I ↔ z ∈ Set.range xs)
    [DecidableEq (Quiver.Costar (ybmDeltaTupleTarget hYBM hInv hND.1 hxs))] :
    let tgt := ybmDeltaTupleTarget hYBM hInv hND.1 hxs
    let J := Finset.univ.image (ybmTildeX hYBM hInv hND.1 hxs)
    ybmDeltaTarget hYBM hInv hND.1 I = tgt ∧
    ybmTildeDeltaSource hYBM hInv hND.2 J = a ∧
    (Quiver.Total.mk ((StructCat.of σ).obj a) (ybmDelta hYBM hInv hND.1 I).1
        (ybmDelta hYBM hInv hND.1 I).2 : Quiver.Total (StructCat σ)) =
      Quiver.Total.mk (ybmTildeDelta hYBM hInv hND.2 J).1 ((StructCat.of σ).obj tgt)
        (ybmTildeDelta hYBM hInv hND.2 J).2 := by
  let _ := isWeakRC_ybmStar hYBM hInv hND.1
  let _ := isWeakLC_ybmLStar hYBM hInv hND.2
  let tgt := ybmDeltaTupleTarget hYBM hInv hND.1 hxs
  let J := Finset.univ.image (ybmTildeX hYBM hInv hND.1 hxs)
  obtain ⟨p, hp, hp_tilde⟩ := deltaPath_eq_tildeDeltaPath_ybm hYBM hInv hND hxs
  obtain ⟨htgt, hdel⟩ := ybmDelta_eq_of_injective hYBM hInv hND.1 hxs himg hp
  have himgJ : ∀ z : Quiver.Costar tgt,
      z ∈ J ↔ z ∈ Set.range (ybmTildeX hYBM hInv hND.1 hxs) := fun z ↦ by
    simp [J]
  obtain ⟨hsrc, htdel⟩ := ybmTildeDelta_eq_of_injective hYBM hInv hND.2
    (ybmTildeX_injective hYBM hInv hND hxs) himgJ hp_tilde
  refine ⟨htgt, hsrc, ?_⟩
  rw [hdel, htdel]
  rfl

private lemma isFinsetLeftLcm_of_total_eq {C : Type u} [Category.{v} C]
    {X₁ X₂ Z₁ Z₂ : C} {m₁ : X₁ ⟶ Z₁} {m₂ : X₂ ⟶ Z₂}
    (htot : (Quiver.Total.mk X₁ Z₁ m₁ : Quiver.Total C) = Quiver.Total.mk X₂ Z₂ m₂)
    [DecidableEq (Quiver.Costar Z₁)] (K : Finset (Quiver.Costar Z₂))
    (hK : IsFinsetLeftLcm K m₂) :
    IsFinsetLeftLcm (K.image fun z ↦ Quiver.Costar.mk (Quiver.homOfEq z.2 rfl
      (congrArg Quiver.Total.right htot).symm)) m₁ := by
  obtain ⟨hX, hZ, hm⟩ := Quiver.Total.ext_iff.mp htot
  dsimp at hX hZ hm
  subst hX hZ
  obtain rfl : m₁ = m₂ := eq_of_heq hm
  have himg : (K.image fun z ↦ Quiver.Costar.mk (Quiver.homOfEq z.2 rfl rfl)) = K := by
    ext z; simp
  rw [himg]
  exact hK

/-- For any nonempty finite set `I` enumerated by `xs : Fin (n + 1) → Star a`, `Δ_I` is the
left-LCM in `StructCat σ` of the generator image of `{x̃_0, …, x̃_n}`. -/
theorem isFinsetLeftLcm_ybmDelta_of_injective (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {a : V} {n : ℕ} {I : Finset (Quiver.Star a)}
    {xs : Fin (n + 1) → Quiver.Star a} (hxs : Function.Injective xs)
    (himg : ∀ z, z ∈ I ↔ z ∈ Set.range xs)
    [DecidableEq (Quiver.Costar (ybmDeltaTupleTarget hYBM hInv hND.1 hxs))]
    [DecidableEq (Quiver.Costar ((StructCat.of σ).obj
      (ybmDeltaTupleTarget hYBM hInv hND.1 hxs)))] :
    IsFinsetLeftLcm
      ((Finset.univ.image (ybmTildeX hYBM hInv hND.1 hxs)).image
        fun x ↦ Quiver.Costar.mk ((StructCat.of σ).map x.2))
      (Quiver.homOfEq (ybmDelta hYBM hInv hND.1 I).2 rfl
        (congrArg Quiver.Total.right
          (ybmDelta_eq_ybmTildeDelta hYBM hInv hND hxs himg).2.2)) := by
  let tgt := ybmDeltaTupleTarget hYBM hInv hND.1 hxs
  let J := Finset.univ.image (ybmTildeX hYBM hInv hND.1 hxs)
  have htot := (ybmDelta_eq_ybmTildeDelta hYBM hInv hND hxs himg).2.2
  have hZ : (ybmDelta hYBM hInv hND.1 I).1 = (StructCat.of σ).obj tgt :=
    congrArg Quiver.Total.right htot
  have hlcm := isFinsetLeftLcm_ybmTildeDelta hYBM hInv hND.2 J
  have htot' : (Quiver.Total.mk ((StructCat.of σ).obj a) ((StructCat.of σ).obj tgt)
      (Quiver.homOfEq (ybmDelta hYBM hInv hND.1 I).2 rfl hZ) : Quiver.Total (StructCat σ)) =
      Quiver.Total.mk (ybmTildeDelta hYBM hInv hND.2 J).1 ((StructCat.of σ).obj tgt)
        (ybmTildeDelta hYBM hInv hND.2 J).2 := by
    rw [total_mk_homOfEq_right]
    exact htot
  have hlcm2 := isFinsetLeftLcm_of_total_eq htot'
    (J.image fun x ↦ Quiver.Costar.mk ((StructCat.of σ).map x.2)) hlcm
  have himg_eq :
      Finset.image (fun z : Quiver.Costar ((StructCat.of σ).obj tgt) ↦
          Quiver.Costar.mk (Quiver.homOfEq z.2 rfl (congrArg Quiver.Total.right htot').symm))
        (Finset.image (fun x ↦ Quiver.Costar.mk ((StructCat.of σ).map x.2)) J) =
      Finset.image (fun x ↦ Quiver.Costar.mk ((StructCat.of σ).map x.2)) J := by
    ext z
    simp [Quiver.homOfEq]
  rwa [himg_eq] at hlcm2

/-- Every `Δ_I` in `StructCat σ` (including `I = ∅`) is the left-LCM of a finite set `J` of
atoms in `StructCat σ` of cardinality `I.card`. -/
theorem exists_costar_finset_isFinsetLeftLcm_ybmDelta (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hND : IsNondegenerate σ) {a : V} (I : Finset (Quiver.Star a)) :
    ∃ J : Finset (@Quiver.Costar (StructCat σ) _ (ybmDelta hYBM hInv hND.1 I).1),
      (∀ x ∈ J, ybmAtoms σ x.2) ∧ J.card = I.card ∧
      IsFinsetLeftLcm J (ybmDelta hYBM hInv hND.1 I).2 := by
  classical
  rcases hcard : I.card with _ | n
  · obtain rfl : I = ∅ := Finset.card_eq_zero.mp hcard
    have hemp := ybmDelta_empty hYBM hInv hND.1 a
    rcases hy : ybmDelta hYBM hInv hND.1 ∅ with ⟨Z, m⟩
    rw [hy] at hemp
    obtain ⟨rfl, hm⟩ := Sigma.mk.inj hemp
    obtain rfl : m = 𝟙 _ := eq_of_heq hm
    exact ⟨∅, fun _ hx ↦ (Finset.notMem_empty _ hx).elim, rfl, isFinsetLeftLcm_empty _⟩
  · let xs : Fin (n + 1) → Quiver.Star a :=
      fun i ↦ ((Finset.equivFin I).symm (Fin.cast hcard.symm i)).1
    have hxs : Function.Injective xs :=
      (equivFin_inj I).comp (Fin.cast_injective hcard.symm)
    have himg : ∀ z : Quiver.Star a, z ∈ I ↔ z ∈ Set.range xs := fun z ↦ by
      constructor
      · intro hz
        refine ⟨Fin.cast hcard (Finset.equivFin I ⟨z, hz⟩), ?_⟩
        simp [xs]
      · rintro ⟨i, rfl⟩
        exact ((Finset.equivFin I).symm (Fin.cast hcard.symm i)).2
    let tgt := ybmDeltaTupleTarget hYBM hInv hND.1 hxs
    let J₀ := Finset.univ.image (ybmTildeX hYBM hInv hND.1 hxs)
    obtain ⟨htgt, _, htot⟩ := ybmDelta_eq_ybmTildeDelta hYBM hInv hND hxs himg
    have hZ : (ybmDelta hYBM hInv hND.1 I).1 = (StructCat.of σ).obj tgt :=
      congrArg Quiver.Total.right htot
    let f₁ : Quiver.Costar tgt → Quiver.Costar ((StructCat.of σ).obj tgt) :=
      fun x ↦ Quiver.Costar.mk ((StructCat.of σ).map x.2)
    let f₂ : Quiver.Costar ((StructCat.of σ).obj tgt) →
        Quiver.Costar (ybmDelta hYBM hInv hND.1 I).1 :=
      fun z ↦ Quiver.Costar.mk (Quiver.homOfEq z.2 rfl hZ.symm)
    let J := (J₀.image f₁).image f₂
    have hf1 : Function.Injective f₁ := by
      intro x₁ x₂ hx
      have htot_of :
          (Quiver.Total.mk ((StructCat.of σ).obj (Quiver.Total.mk x₁.1 tgt x₁.2).left)
              ((StructCat.of σ).obj (Quiver.Total.mk x₁.1 tgt x₁.2).right)
              ((StructCat.of σ).map (Quiver.Total.mk x₁.1 tgt x₁.2).hom) :
            Quiver.Total (StructCat σ)) =
          Quiver.Total.mk ((StructCat.of σ).obj (Quiver.Total.mk x₂.1 tgt x₂.2).left)
              ((StructCat.of σ).obj (Quiver.Total.mk x₂.1 tgt x₂.2).right)
              ((StructCat.of σ).map (Quiver.Total.mk x₂.1 tgt x₂.2).hom) := by
        obtain ⟨h1, h2⟩ := Sigma.mk.inj hx
        have hobj : (StructCat.of σ).obj x₁.1 = (StructCat.of σ).obj x₂.1 := h1
        have h1' : x₁.1 = x₂.1 := structCat_of_obj_injective σ hobj
        rcases x₁ with ⟨u₁, e₁⟩; rcases x₂ with ⟨u₂, e₂⟩
        dsimp at h1' h2; subst h1'
        rw [eq_of_heq h2]
      have htot_V := structCat_of_total_injective hYBM hInv hND.1 htot_of
      obtain ⟨h1, _, h3⟩ := Quiver.Total.ext_iff.mp htot_V
      exact Sigma.ext h1 h3
    have hf2 : Function.Injective f₂ := by
      intro z₁ z₂ hz
      rcases z₁ with ⟨X₁, g₁⟩; rcases z₂ with ⟨X₂, g₂⟩
      obtain ⟨h1, h2⟩ := Sigma.mk.inj hz
      dsimp at h1 h2; subst h1
      have h2' := eq_of_heq h2
      have hinj : ∀ {A B : StructCat σ} (hB : A = B) {X : StructCat σ} {u v : X ⟶ A},
          Quiver.homOfEq u rfl hB = Quiver.homOfEq v rfl hB → u = v := by
        rintro _ _ rfl _ _ _ huv; exact huv
      rw [hinj hZ.symm h2']
    refine ⟨J, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
      dsimp only [f₁, f₂]
      change ybmAtoms σ (Quiver.homOfEq ((StructCat.of σ).map y.2) rfl hZ.symm)
      have hcast : ∀ (Z' : StructCat σ) (h : (StructCat.of σ).obj tgt = Z'),
          ybmAtoms σ (Quiver.homOfEq ((StructCat.of σ).map y.2) rfl h) := by
        rintro _ rfl; exact ybmAtoms_of_map σ y.2
      exact hcast _ hZ.symm
    · rw [Finset.card_image_of_injective _ hf2, Finset.card_image_of_injective _ hf1,
        Finset.card_image_of_injective _ (ybmTildeX_injective hYBM hInv hND hxs),
        Finset.card_fin]
    · exact isFinsetLeftLcm_of_total_eq htot (J₀.image f₁)
        (isFinsetLeftLcm_ybmTildeDelta hYBM hInv hND.2 J₀)

end DualOmegaAndDelta

end Papers.arxiv_2503_10327
