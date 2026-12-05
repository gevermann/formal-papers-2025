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

public import Papers.arxiv_2503_10327.YBMWeakRC

/-!
# Homogeneous Star Presentation of the YBM Structure Category

Formalization of the homogeneous star presentation of `StructCat σ` in Section 5.2
(`\label{lemma:iso_struct_cat}` and `\label{teo:Garside-structure}` item `i`) of Davide Ferri
and Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang--Baxter maps*
(`arXiv:2503.10327`): the relation `ybmStarRel hLND`, its short right-complementedness via
`ybmRightComplFn hLND`, the sharp arrow-cube property `hasSharpArrowCube_ybmStarRel`, and the
strict isomorphism of categories
`structCatEquivYBMQuot : StructCat σ ≌ CategoryTheory.Quotient (ybmStarRel hLND)`.
All declarations live inside `namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Homogeneous star presentation**: `ybmStarRel`, `isHomogeneousRel_ybmStarRel`,
  `ybmRightComplFn`, `isShortRightComplemented_ybmStarRel`, `hasSharpArrowCube_ybmStarRel`.
* **Equivalence `StructCat σ ≌ Quotient (ybmStarRel hLND)`**: `structCatEquivYBMQuot`,
  `structCatEquivYBMQuot_functor_comp_inverse`, `structCatEquivYBMQuot_inverse_comp_functor`,
  `structCatEquivYBMQuot_map_left_inv`, `structCatEquivYBMQuot_map_right_inv`,
  `ybmQuotToStructCatHom`, `ybmQuotToStructCatHom_injective`,
  `leftDiv_ybmQuotToStructCatHom_iff`, `isRightCompl_ybmQuotToStructCatHom_iff`,
  `isFinsetRightLcm_ybmQuotToStructCatHom_iff`, `isRightCompl_structCat_of_varthetaStar`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`):
  - `\label{lemma:iso_struct_cat}` (`ybmStarRel`, `structCatEquivYBMQuot`).
  - `\label{teo:Garside-structure}` item `i` (star presentation of `𝒞(σ)`).

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver

section StarPresentation

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

/-- Homogeneous star presentation relation on `Paths V` identifying `x | (x ⋆ y)` with
`y | (y ⋆ x)` for distinct co-initial arrows `x, y`. -/
inductive ybmStarRel (hLND : IsLeftNondegenerate σ) : HomRel (Paths V) where
  | swap {a b c d : V} (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d)
      (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y)
      (hxy : ybmStarTotal hLND x y = ⟨d, xy⟩) (hyx : ybmStarTotal hLND y x = ⟨d, yx⟩) :
      ybmStarRel hLND
        ((x.toPath.comp xy.toPath : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d)
        ((y.toPath.comp yx.toPath : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d)

/-- `ybmStarRel hLND` is a homogeneous presentation relation (every relation has length `2`). -/
theorem isHomogeneousRel_ybmStarRel (hLND : IsLeftNondegenerate σ) :
    IsHomogeneousRel (ybmStarRel hLND) := by intro _ _ _ _ h; cases h; rfl

/-- Right-complement function on `V` sending `(x, x)` to the empty path and distinct `(x, y)` to
the length-1 path `(x ⋆ y).toPath`. -/
@[expose] noncomputable def ybmRightComplFn (hLND : IsLeftNondegenerate σ) : RightComplFn V :=
  fun ⦃_ b _⦄ x y ↦
    let _ := Classical.propDecidable (Quiver.Star.mk x = Quiver.Star.mk y)
    if Quiver.Star.mk x = Quiver.Star.mk y then some ⟨b, .nil⟩
    else some ⟨(ybmStarTotal hLND x y).1, (ybmStarTotal hLND x y).2.toPath⟩

theorem ybmRightComplFn_def (hLND : IsLeftNondegenerate σ) {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    ybmRightComplFn hLND x y =
      let _ := Classical.propDecidable (Quiver.Star.mk x = Quiver.Star.mk y)
      if Quiver.Star.mk x = Quiver.Star.mk y then some ⟨b, .nil⟩
      else some ⟨(ybmStarTotal hLND x y).1, (ybmStarTotal hLND x y).2.toPath⟩ := rfl

@[simp] theorem ybmRightComplFn_self (hLND : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b) :
    ybmRightComplFn hLND x x = some ⟨b, .nil⟩ := by rw [ybmRightComplFn_def]; simp

theorem ybmRightComplFn_of_ne (hLND : IsLeftNondegenerate σ) {a b c : V}
    (x : a ⟶ b) (y : a ⟶ c) (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y) :
    ybmRightComplFn hLND x y =
      some ⟨(ybmStarTotal hLND x y).1, (ybmStarTotal hLND x y).2.toPath⟩ := by
  rw [ybmRightComplFn_def]; simp [hne]

private lemma toPath_comp_eq_toPath_comp_toPath {a b b' d : V}
    (x : a ⟶ b) (u : Quiver.Path b d) (x' : a ⟶ b') (xy : b' ⟶ d)
    (h : x.toPath.comp u = x'.toPath.comp xy.toPath) :
    Quiver.Star.mk x = Quiver.Star.mk x' ∧ u ≍ xy.toPath := by
  cases u with
  | nil => exact absurd (congrArg Quiver.Path.length h) (by simp)
  | cons u₁ e =>
    cases u₁ with
    | nil =>
      obtain ⟨hb, hx, he⟩ := Quiver.Path.cons.inj h; subst hb
      have hx' : x = x' := eq_of_heq (Quiver.Path.cons.inj (eq_of_heq hx)).2.2
      subst hx'; rw [eq_of_heq he]; exact ⟨rfl, .rfl⟩
    | cons _ _ => exact absurd (congrArg Quiver.Path.length h) (by simp)

private lemma ybmStarRel_elim (hLND : IsLeftNondegenerate σ) {a d : V} {p q : Quiver.Path a d}
    (h : ybmStarRel hLND (p : (Paths.of V).obj a ⟶ _) q) :
    ∃ (b c : V) (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d),
      Quiver.Star.mk x ≠ Quiver.Star.mk y ∧
      p = x.toPath.comp xy.toPath ∧ q = y.toPath.comp yx.toPath ∧
      ybmStarTotal hLND x y = ⟨d, xy⟩ ∧ ybmStarTotal hLND y x = ⟨d, yx⟩ := by
  cases h with
  | swap x y xy yx hne hxy hyx => exact ⟨_, _, x, y, xy, yx, hne, rfl, rfl, hxy, hyx⟩

/-- `ybmStarRel hLND` is short right-complemented by `ybmRightComplFn hLND`. -/
theorem isShortRightComplemented_ybmStarRel (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    IsShortRightComplemented (ybmStarRel hLND) (ybmRightComplFn hLND) := by
  rw [isShortRightComplemented_iff, isRightComplemented_iff]
  refine ⟨⟨fun _ _ _ _ h ↦ by cases h; simp, ?_, fun _ _ x ↦ ybmRightComplFn_self hLND x, ?_, ?_⟩,
    ?_⟩
  · intro a b d x u v h
    obtain ⟨_, _, x', y', xy', yx', hne, hp, hq, _, _⟩ := ybmStarRel_elim hLND h
    exact hne ((toPath_comp_eq_toPath_comp_toPath x u x' xy' hp).1.symm.trans
      (toPath_comp_eq_toPath_comp_toPath x v y' yx' hq).1)
  · intro a b c x y
    by_cases hxy : Quiver.Star.mk x = Quiver.Star.mk y
    · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hxy; obtain rfl := eq_of_heq hx
      simp [ybmRightComplFn_self]
    · rw [ybmRightComplFn_of_ne hLND x y hxy, ybmRightComplFn_of_ne hLND y x (Ne.symm hxy)]
      exact congrArg some (ybmStarTotal_target_eq hInv hLND x y)
  · intro a b c d x y u v hne
    have hdir : ∀ {b₁ c₁ : V} (x₁ : a ⟶ b₁) (y₁ : a ⟶ c₁) (u₁ : Quiver.Path b₁ d)
        (v₁ : Quiver.Path c₁ d), Quiver.Star.mk x₁ ≠ Quiver.Star.mk y₁ →
        ybmStarRel hLND (x₁.toPath.comp u₁ : (Paths.of V).obj a ⟶ _) (y₁.toPath.comp v₁) →
        ybmRightComplFn hLND x₁ y₁ = some ⟨d, u₁⟩ ∧ ybmRightComplFn hLND y₁ x₁ = some ⟨d, v₁⟩ := by
      intro _ _ x₁ y₁ u₁ v₁ hne₁ h
      obtain ⟨_, _, x', y', xy', yx', _, hp, hq, hxy', hyx'⟩ := ybmStarRel_elim hLND h
      obtain ⟨hx, hu⟩ := toPath_comp_eq_toPath_comp_toPath x₁ u₁ x' xy' hp
      obtain ⟨hy, hv⟩ := toPath_comp_eq_toPath_comp_toPath y₁ v₁ y' yx' hq
      obtain ⟨rfl, hx'⟩ := Sigma.mk.inj hx; obtain rfl := eq_of_heq hx'
      obtain ⟨rfl, hy'⟩ := Sigma.mk.inj hy; obtain rfl := eq_of_heq hy'
      obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hv
      rw [ybmRightComplFn_of_ne hLND x₁ y₁ hne₁, ybmRightComplFn_of_ne hLND y₁ x₁ (Ne.symm hne₁),
        hxy', hyx']
      exact ⟨rfl, rfl⟩
    refine ⟨fun h ↦ h.elim (hdir x y u v hne) fun h' ↦ (hdir y x v u (Ne.symm hne) h').symm, ?_⟩
    rintro ⟨hxy, hyx⟩
    rw [ybmRightComplFn_of_ne hLND x y hne] at hxy
    rw [ybmRightComplFn_of_ne hLND y x (Ne.symm hne)] at hyx
    rcases h1 : ybmStarTotal hLND x y with ⟨d₁, xy⟩
    rcases h2 : ybmStarTotal hLND y x with ⟨d₂, yx⟩
    rw [h1] at hxy; rw [h2] at hyx
    obtain ⟨rfl, hu⟩ := Sigma.mk.inj (Option.some.inj hxy)
    obtain ⟨rfl, hv⟩ := Sigma.mk.inj (Option.some.inj hyx)
    obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hv
    exact Or.inl (ybmStarRel.swap x y xy yx hne h1 h2)
  · intro a b c d x y u hu hne
    rw [ybmRightComplFn_of_ne hLND x y hne] at hu
    obtain ⟨rfl, hu'⟩ := Sigma.mk.inj (Option.some.inj hu)
    obtain rfl := eq_of_heq hu'; rfl

/-- `ybmRightComplFn hLND` satisfies the sharp cube condition on triples of distinct arrows. -/
theorem hasSharpArrowCube_ybmStarRel (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : HasSharpArrowCube (ybmRightComplFn hLND) := by
  have hsymm := (isShortRightComplemented_ybmStarRel hInv hLND).1.2.2.2.1
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  rw [hasSharpArrowCube_iff]
  intro a b c d x y z hxy hxz hyz
  rw [varthetaStar3_def, varthetaStar3_def,
    varthetaStar_toPath_toPath hsymm, varthetaStar_toPath_toPath hsymm,
    varthetaStar_toPath_toPath hsymm, varthetaStar_toPath_toPath hsymm,
    ybmRightComplFn_of_ne hLND x y hxy, ybmRightComplFn_of_ne hLND x z hxz,
    ybmRightComplFn_of_ne hLND y x (Ne.symm hxy), ybmRightComplFn_of_ne hLND y z hyz]
  dsimp only [Option.bind_some]
  have hne1 : Quiver.Star.mk (ybmStarTotal hLND x y).2 ≠
      Quiver.Star.mk (ybmStarTotal hLND x z).2 :=
    fun h ↦ hyz (ybmStarTotal_inj hLND x (by simpa using h))
  have hne2 : Quiver.Star.mk (ybmStarTotal hLND y x).2 ≠
      Quiver.Star.mk (ybmStarTotal hLND y z).2 :=
    fun h ↦ hxz (ybmStarTotal_inj hLND y (by simpa using h))
  rw [varthetaStar_toPath_toPath hsymm, varthetaStar_toPath_toPath hsymm,
    ybmRightComplFn_of_ne hLND (ybmStarTotal hLND x y).2 (ybmStarTotal hLND x z).2 hne1,
    ybmRightComplFn_of_ne hLND (ybmStarTotal hLND y x).2 (ybmStarTotal hLND y z).2 hne2]
  dsimp only [Option.map_some]
  have hrc := IsWeakRC.rc_law_eq (star := ybmStar hLND)
    (ybmStar_apply hLND x y) (ybmStar_apply hLND x z) (ybmStar_apply hLND _ _)
    (ybmStar_apply hLND y z) (ybmStar_apply hLND y x) (ybmStar_apply hLND _ _)
  have htot : ∀ {u₁ v₁ u₂ v₂ : V} (f₁ : u₁ ⟶ v₁) (f₂ : u₂ ⟶ v₂),
      (Quiver.Total.mk u₁ v₁ f₁ : Quiver.Total V) = Quiver.Total.mk u₂ v₂ f₂ →
      (some ⟨u₁, v₁, f₁.toPath⟩ : Option (Σ e₁ e : V, Quiver.Path e₁ e)) =
        some ⟨u₂, v₂, f₂.toPath⟩ := by
    rintro _ _ _ _ f₁ f₂ h
    obtain ⟨h1, h2, h3⟩ := Quiver.Total.ext_iff.mp h
    dsimp at h1 h2 h3; subst h1 h2; rw [eq_of_heq h3]
  exact htot _ _ hrc

private lemma structCat_sound_ybmStarRel (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {a b c d : V} (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d)
    (hxy : ybmStarTotal hLND x y = ⟨d, xy⟩) (hyx : ybmStarTotal hLND y x = ⟨d, yx⟩) :
    (CategoryTheory.Quotient.functor (structRel σ)).map
        ((x.toPath.comp xy.toPath : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d) =
      (CategoryTheory.Quotient.functor (structRel σ)).map
        ((y.toPath.comp yx.toPath : Quiver.Path a d) :
          (Paths.of V).obj a ⟶ (Paths.of V).obj d) := by
  change (CategoryTheory.Quotient.functor (structRel σ)).map
      ((Paths.of V).map x ≫ (Paths.of V).map xy) =
    (CategoryTheory.Quotient.functor (structRel σ)).map
      ((Paths.of V).map y ≫ (Paths.of V).map yx)
  rw [Functor.map_comp, Functor.map_comp]
  have h1 := StructCat.sound_step σ x xy
  have hl : (⟨midVertex σ x xy, lAct σ x xy⟩ : Quiver.Star a) = ⟨c, y⟩ := by
    have := lAct_ybmStarTotal hLND x y; rwa [hxy] at this
  have hr : (Quiver.Total.mk (midVertex σ x xy) d (rAct σ x xy) : Quiver.Total V) =
      Quiver.Total.mk c d yx := by
    have := (ybmStarTotal_symm_rAct_total hInv hLND x y).symm; rwa [hxy, hyx] at this
  obtain ⟨hc, hle⟩ := Sigma.mk.inj hl
  obtain ⟨_, _, hre⟩ := Quiver.Total.ext_iff.mp hr; dsimp at hc hle hre
  have hcast : ∀ {m : V} (f : a ⟶ m) (g : m ⟶ d), m = c → f ≍ y → g ≍ yx →
      (StructCat.of σ).map f ≫ (StructCat.of σ).map g =
        (StructCat.of σ).map y ≫ (StructCat.of σ).map yx := by
    rintro _ _ _ rfl hf hg; rw [eq_of_heq hf, eq_of_heq hg]
  exact h1.trans (hcast (lAct σ x xy) (rAct σ x xy) hc hle hre)

private lemma ybmStarRel_sound_step (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    (CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
        ((Paths.of V).map x ≫ (Paths.of V).map y) =
      (CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
        ((Paths.of V).map (lAct σ x y) ≫ (Paths.of V).map (rAct σ x y)) := by
  let u : a ⟶ midVertex σ x y := lAct σ x y
  have hxu : ybmStarTotal hLND x u = ⟨c, y⟩ := ybmStarTotal_lAct hLND x y
  have hux : ybmStarTotal hLND u x = ⟨c, rAct σ x y⟩ := ybmStarTotal_lAct_symm hInv hLND x y
  by_cases heq : Quiver.Star.mk x = Quiver.Star.mk u
  · obtain ⟨hb, hx⟩ := Sigma.mk.inj heq
    have hy : y ≍ rAct σ x y := by
      have hcast : ∀ {m : V} (u' : a ⟶ m) (r' : m ⟶ c), Quiver.Star.mk x = Quiver.Star.mk u' →
          ybmStarTotal hLND x u' = ⟨c, y⟩ → ybmStarTotal hLND u' x = ⟨c, r'⟩ → y ≍ r' := by
        rintro _ _ _ h1 h2 h3
        obtain ⟨rfl, h1'⟩ := Sigma.mk.inj h1; obtain rfl := eq_of_heq h1'
        exact (Sigma.mk.inj (h2.symm.trans h3)).2
      exact hcast u (rAct σ x y) heq hxu hux
    have hpath : ∀ {m : V} (u' : a ⟶ m) (r' : m ⟶ c), b = m → x ≍ u' → y ≍ r' →
        ((Paths.of V).map x ≫ (Paths.of V).map y : (Paths.of V).obj a ⟶ (Paths.of V).obj c) =
        (Paths.of V).map u' ≫ (Paths.of V).map r' := by
      rintro _ _ _ rfl h1 h2; rw [eq_of_heq h1, eq_of_heq h2]
    rw [hpath u (rAct σ x y) hb hx hy]
  · exact CategoryTheory.Quotient.sound (ybmStarRel hLND)
      (ybmStarRel.swap x u y (rAct σ x y) heq hxu hux)

/-- Functor `StructCat σ ⥤ CategoryTheory.Quotient (ybmStarRel hLND)`. -/
@[expose] def structCatToYBMQuotFunctor (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) :
    StructCat σ ⥤ CategoryTheory.Quotient (ybmStarRel hLND) :=
  CategoryTheory.Quotient.lift (structRel σ)
    (CategoryTheory.Quotient.functor (ybmStarRel hLND))
    (fun _ _ _ _ ⟨x, y⟩ ↦ by exact ybmStarRel_sound_step hInv hLND x y)

/-- Inverse functor `CategoryTheory.Quotient (ybmStarRel hLND) ⥤ StructCat σ`. -/
@[expose] def ybmQuotToStructCatFunctor (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) :
    CategoryTheory.Quotient (ybmStarRel hLND) ⥤ StructCat σ :=
  CategoryTheory.Quotient.lift (ybmStarRel hLND)
    (CategoryTheory.Quotient.functor (structRel σ))
    (fun _ _ _ _ ⟨x, y, xy, yx, _, hxy, hyx⟩ ↦ by
      exact structCat_sound_ybmStarRel hInv hLND x y xy yx hxy hyx)

private lemma structCatEquivYBMQuot_fun_inv_aux (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    structCatToYBMQuotFunctor hInv hLND ⋙ ybmQuotToStructCatFunctor hInv hLND =
      𝟭 (StructCat σ) := by
  let F := structCatToYBMQuotFunctor hInv hLND
  let G := ybmQuotToStructCatFunctor hInv hLND
  have h1 := CategoryTheory.Quotient.lift_unique (structRel σ)
    (CategoryTheory.Quotient.functor (structRel σ))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h)
    (F ⋙ G) (by rw [← Functor.assoc]; rfl)
  have h2 := CategoryTheory.Quotient.lift_unique (structRel σ)
    (CategoryTheory.Quotient.functor (structRel σ))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h) (𝟭 (StructCat σ)) rfl
  exact h1.trans h2.symm

private lemma structCatEquivYBMQuot_inv_fun_aux (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    ybmQuotToStructCatFunctor hInv hLND ⋙ structCatToYBMQuotFunctor hInv hLND =
      𝟭 (CategoryTheory.Quotient (ybmStarRel hLND)) := by
  let F := structCatToYBMQuotFunctor hInv hLND
  let G := ybmQuotToStructCatFunctor hInv hLND
  have h1 := CategoryTheory.Quotient.lift_unique (ybmStarRel hLND)
    (CategoryTheory.Quotient.functor (ybmStarRel hLND))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h)
    (G ⋙ F) (by rw [← Functor.assoc]; rfl)
  have h2 := CategoryTheory.Quotient.lift_unique (ybmStarRel hLND)
    (CategoryTheory.Quotient.functor (ybmStarRel hLND))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h)
    (𝟭 (CategoryTheory.Quotient (ybmStarRel hLND))) rfl
  exact h1.trans h2.symm

private lemma structCatToYBMQuot_map_left_inv (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y : StructCat σ} (f : X ⟶ Y) :
    (ybmQuotToStructCatFunctor hInv hLND).map ((structCatToYBMQuotFunctor hInv hLND).map f) =
      f := by
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (structRel σ)).map_surjective f; rfl

private lemma structCatToYBMQuot_map_right_inv (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ)
    {X Y : CategoryTheory.Quotient (ybmStarRel hLND)} (f : X ⟶ Y) :
    (structCatToYBMQuotFunctor hInv hLND).map ((ybmQuotToStructCatFunctor hInv hLND).map f) =
      f := by
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (ybmStarRel hLND)).map_surjective f; rfl

/-- Strict isomorphism of categories between `StructCat σ` and the homogeneous star presentation
`CategoryTheory.Quotient (ybmStarRel hLND)`. -/
@[expose] def structCatEquivYBMQuot (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) :
    StructCat σ ≌ CategoryTheory.Quotient (ybmStarRel hLND) :=
  CategoryTheory.Equivalence.mk
    (structCatToYBMQuotFunctor hInv hLND)
    (ybmQuotToStructCatFunctor hInv hLND)
    (NatIso.ofComponents
      (fun X ↦ eqToIso (rfl : X = (structCatToYBMQuotFunctor hInv hLND ⋙
        ybmQuotToStructCatFunctor hInv hLND).obj X))
      fun {X Y} f ↦ by
        simp only [Functor.id_map, Functor.comp_map]
        exact eq_of_heq ((comp_eqToHom_heq f rfl).trans
          ((heq_of_eq (structCatToYBMQuot_map_left_inv hInv hLND f).symm).trans
            (eqToHom_comp_heq _ rfl).symm)))
    (NatIso.ofComponents
      (fun X ↦ eqToIso (rfl : (ybmQuotToStructCatFunctor hInv hLND ⋙
        structCatToYBMQuotFunctor hInv hLND).obj X =
        (𝟭 (CategoryTheory.Quotient (ybmStarRel hLND))).obj X))
      fun {X Y} f ↦ by
        simp only [Functor.comp_map, Functor.id_map]
        exact eq_of_heq ((comp_eqToHom_heq _ rfl).trans
          ((heq_of_eq (structCatToYBMQuot_map_right_inv hInv hLND f)).trans
            (eqToHom_comp_heq f rfl).symm)))

theorem structCatEquivYBMQuot_functor_comp_inverse (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    (structCatEquivYBMQuot hInv hLND).functor ⋙
      (structCatEquivYBMQuot hInv hLND).inverse = 𝟭 (StructCat σ) :=
  structCatEquivYBMQuot_fun_inv_aux hInv hLND

theorem structCatEquivYBMQuot_inverse_comp_functor (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    (structCatEquivYBMQuot hInv hLND).inverse ⋙
      (structCatEquivYBMQuot hInv hLND).functor =
      𝟭 (CategoryTheory.Quotient (ybmStarRel hLND)) :=
  structCatEquivYBMQuot_inv_fun_aux hInv hLND

@[simp] theorem structCatEquivYBMQuot_functor_obj (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (a : V) :
    (structCatEquivYBMQuot hInv hLND).functor.obj ((StructCat.of σ).obj a) =
      (CategoryTheory.Quotient.functor (ybmStarRel hLND)).obj ((Paths.of V).obj a) := rfl

@[simp] theorem structCatEquivYBMQuot_functor_map_of (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b) :
    (structCatEquivYBMQuot hInv hLND).functor.map ((StructCat.of σ).map x) =
      (CategoryTheory.Quotient.functor (ybmStarRel hLND)).map ((Paths.of V).map x) := rfl

@[simp] theorem structCatEquivYBMQuot_inverse_obj (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (a : V) :
    (structCatEquivYBMQuot hInv hLND).inverse.obj
        ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).obj ((Paths.of V).obj a)) =
      (StructCat.of σ).obj a := rfl

@[simp] theorem structCatEquivYBMQuot_inverse_map (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} (p : Quiver.Path a b) :
    (structCatEquivYBMQuot hInv hLND).inverse.map
        ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
          (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) =
      (CategoryTheory.Quotient.functor (structRel σ)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) := rfl

theorem structCatEquivYBMQuot_map_left_inv (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y : StructCat σ} (f : X ⟶ Y) :
    (structCatEquivYBMQuot hInv hLND).inverse.map
      ((structCatEquivYBMQuot hInv hLND).functor.map f) = f :=
  structCatToYBMQuot_map_left_inv hInv hLND f

theorem structCatEquivYBMQuot_map_right_inv (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y : CategoryTheory.Quotient (ybmStarRel hLND)} (f : X ⟶ Y) :
    (structCatEquivYBMQuot hInv hLND).functor.map
      ((structCatEquivYBMQuot hInv hLND).inverse.map f) = f :=
  structCatToYBMQuot_map_right_inv hInv hLND f

/-- Transport of morphisms from `CategoryTheory.Quotient (ybmStarRel hLND)` to `StructCat σ` on
arbitrary objects. -/
@[expose] def ybmQuotToStructCatHom (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y : CategoryTheory.Quotient (ybmStarRel hLND)} (f : X ⟶ Y) :
    (structCatEquivYBMQuot hInv hLND).inverse.obj X ⟶
      (structCatEquivYBMQuot hInv hLND).inverse.obj Y :=
  (structCatEquivYBMQuot hInv hLND).inverse.map f

@[simp] theorem ybmQuotToStructCatHom_map_path (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} (p : Quiver.Path a b) :
    ybmQuotToStructCatHom hInv hLND
        ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
          (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) =
      (CategoryTheory.Quotient.functor (structRel σ)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) :=
  structCatEquivYBMQuot_inverse_map hInv hLND p

@[simp] theorem ybmQuotToStructCatHom_id (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    (X : CategoryTheory.Quotient (ybmStarRel hLND)) :
    ybmQuotToStructCatHom hInv hLND (𝟙 X) =
      𝟙 ((structCatEquivYBMQuot hInv hLND).inverse.obj X) :=
  (structCatEquivYBMQuot hInv hLND).inverse.map_id X

@[simp] theorem ybmQuotToStructCatHom_comp (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y Z : CategoryTheory.Quotient (ybmStarRel hLND)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ybmQuotToStructCatHom hInv hLND (f ≫ g) =
      ybmQuotToStructCatHom hInv hLND f ≫ ybmQuotToStructCatHom hInv hLND g :=
  (structCatEquivYBMQuot hInv hLND).inverse.map_comp f g

theorem ybmQuotToStructCatHom_injective (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : CategoryTheory.Quotient (ybmStarRel hLND)} :
    Function.Injective (ybmQuotToStructCatHom hInv hLND (X := X) (Y := Y)) := by
  intro f g h
  have h1 := congrArg (structCatEquivYBMQuot hInv hLND).functor.map h
  dsimp only [ybmQuotToStructCatHom] at h1
  rwa [structCatEquivYBMQuot_map_right_inv, structCatEquivYBMQuot_map_right_inv] at h1

theorem structCatEquivYBMQuot_leftDiv_iff (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ)
    {X Y Z : CategoryTheory.Quotient (ybmStarRel hLND)} (f : X ⟶ Y) (g : X ⟶ Z) :
    LeftDiv f g ↔
      LeftDiv ((structCatEquivYBMQuot hInv hLND).inverse.map f)
        ((structCatEquivYBMQuot hInv hLND).inverse.map g) := by
  let F := (structCatEquivYBMQuot hInv hLND).functor
  let G := (structCatEquivYBMQuot hInv hLND).inverse
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨G.map h, (G.map_comp f h).symm⟩
  · rintro ⟨h', hh'⟩
    refine ⟨F.map h', ?_⟩
    have h1 := congrArg F.map hh'
    dsimp only [F, G] at h1 ⊢
    rwa [Functor.map_comp, structCatEquivYBMQuot_map_right_inv,
      structCatEquivYBMQuot_map_right_inv] at h1

theorem leftDiv_ybmQuotToStructCatHom_iff (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {X Y Z : CategoryTheory.Quotient (ybmStarRel hLND)} (f : X ⟶ Y) (g : X ⟶ Z) :
    LeftDiv (ybmQuotToStructCatHom hInv hLND f) (ybmQuotToStructCatHom hInv hLND g) ↔
      LeftDiv f g :=
  (structCatEquivYBMQuot_leftDiv_iff hInv hLND f g).symm

theorem isRightCompl_ybmQuotToStructCatHom_iff (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y Z W : CategoryTheory.Quotient (ybmStarRel hLND)}
    (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W) :
    IsRightCompl (ybmQuotToStructCatHom hInv hLND f) (ybmQuotToStructCatHom hInv hLND g)
        (ybmQuotToStructCatHom hInv hLND h) ↔
      IsRightCompl f g h := by
  let F := (structCatEquivYBMQuot hInv hLND).functor
  let G := (structCatEquivYBMQuot hInv hLND).inverse
  rw [isRightCompl_iff, isRightLcm_iff, isRightCompl_iff, isRightLcm_iff]
  dsimp only [ybmQuotToStructCatHom]
  rw [← G.map_comp f h]
  constructor
  · rintro ⟨⟨hf, hg⟩, hmin⟩
    refine ⟨⟨(structCatEquivYBMQuot_leftDiv_iff hInv hLND f (f ≫ h)).mpr hf,
        (structCatEquivYBMQuot_leftDiv_iff hInv hLND g (f ≫ h)).mpr hg⟩, fun _ m' hm' ↦ ?_⟩
    have h1 := hmin (G.map m')
      ⟨(structCatEquivYBMQuot_leftDiv_iff hInv hLND f m').mp hm'.1,
       (structCatEquivYBMQuot_leftDiv_iff hInv hLND g m').mp hm'.2⟩
    exact (structCatEquivYBMQuot_leftDiv_iff hInv hLND (f ≫ h) m').mpr h1
  · rintro ⟨⟨hf, hg⟩, hmin⟩
    refine ⟨⟨(structCatEquivYBMQuot_leftDiv_iff hInv hLND f (f ≫ h)).mp hf,
        (structCatEquivYBMQuot_leftDiv_iff hInv hLND g (f ≫ h)).mp hg⟩, fun W' m hm ↦ ?_⟩
    let m' : X ⟶ F.obj W' := F.map m
    have hm_inv : G.map m' = m := structCatEquivYBMQuot_map_left_inv hInv hLND m
    have hm1 : LeftDiv f m' := (structCatEquivYBMQuot_leftDiv_iff hInv hLND f m').mpr
      (by rw [hm_inv]; exact hm.1)
    have hm2 : LeftDiv g m' := (structCatEquivYBMQuot_leftDiv_iff hInv hLND g m').mpr
      (by rw [hm_inv]; exact hm.2)
    have h1 := (structCatEquivYBMQuot_leftDiv_iff hInv hLND (f ≫ h) m').mp (hmin m' ⟨hm1, hm2⟩)
    rwa [hm_inv] at h1

theorem isFinsetRightLcm_ybmQuotToStructCatHom_iff (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X : CategoryTheory.Quotient (ybmStarRel hLND)}
    [DecidableEq (Quiver.Star ((structCatEquivYBMQuot hInv hLND).inverse.obj X))]
    (I : Finset (Quiver.Star X)) {W : CategoryTheory.Quotient (ybmStarRel hLND)} (m : X ⟶ W) :
    IsFinsetRightLcm
        (I.image fun s ↦ Quiver.Star.mk (ybmQuotToStructCatHom hInv hLND s.2))
        (ybmQuotToStructCatHom hInv hLND m) ↔
      IsFinsetRightLcm I m := by
  let F := (structCatEquivYBMQuot hInv hLND).functor
  let G := (structCatEquivYBMQuot hInv hLND).inverse
  rw [isFinsetRightLcm_iff, isFinsetRightLcm_iff]
  constructor
  · rintro ⟨hm_upper, hm_min⟩
    refine ⟨fun s hs ↦ (leftDiv_ybmQuotToStructCatHom_iff hInv hLND s.2 m).mp
        (hm_upper (Quiver.Star.mk (ybmQuotToStructCatHom hInv hLND s.2))
          (Finset.mem_image_of_mem _ hs)),
      fun _ m' hm' ↦ ?_⟩
    have h1 := hm_min (ybmQuotToStructCatHom hInv hLND m') fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      exact (leftDiv_ybmQuotToStructCatHom_iff hInv hLND s.2 m').mpr (hm' s hs)
    exact (leftDiv_ybmQuotToStructCatHom_iff hInv hLND m m').mp h1
  · rintro ⟨hm_upper, hm_min⟩
    refine ⟨fun y hy ↦ ?_, fun W' m' hm' ↦ ?_⟩
    · rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      exact (leftDiv_ybmQuotToStructCatHom_iff hInv hLND s.2 m).mpr (hm_upper s hs)
    · let m'' : X ⟶ F.obj W' := F.map m'
      have hm_inv : G.map m'' = m' := structCatEquivYBMQuot_map_left_inv hInv hLND m'
      have hm'' : ∀ s ∈ I, LeftDiv s.2 m'' := fun s hs ↦
        (structCatEquivYBMQuot_leftDiv_iff hInv hLND s.2 m'').mpr <| by
          have hmem := hm' (Quiver.Star.mk (ybmQuotToStructCatHom hInv hLND s.2))
            (Finset.mem_image_of_mem _ hs)
          dsimp only [ybmQuotToStructCatHom, G] at hmem ⊢
          rwa [hm_inv]
      have h1 := (structCatEquivYBMQuot_leftDiv_iff hInv hLND m m'').mp (hm_min m'' hm'')
      dsimp only [ybmQuotToStructCatHom, G] at h1 ⊢; rwa [hm_inv] at h1

/-- Path complementation in `StructCat σ` via `varthetaStar (ybmRightComplFn hLND)`. -/
theorem isRightCompl_structCat_of_varthetaStar (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b c d : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) {u : Quiver.Path b d}
    (hp : varthetaStar (ybmRightComplFn hLND) p q = some ⟨d, u⟩) :
    IsRightCompl
      ((CategoryTheory.Quotient.functor (structRel σ)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b))
      ((CategoryTheory.Quotient.functor (structRel σ)).map
        (q : (Paths.of V).obj a ⟶ (Paths.of V).obj c))
      ((CategoryTheory.Quotient.functor (structRel σ)).map
        (u : (Paths.of V).obj b ⟶ (Paths.of V).obj d)) := by
  have hq := (isRightCompl_ybmQuotToStructCatHom_iff hInv hLND
    ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
      (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b))
    ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
      (q : (Paths.of V).obj a ⟶ (Paths.of V).obj c))
    ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
      (u : (Paths.of V).obj b ⟶ (Paths.of V).obj d))).mpr
    (isRightCompl_quotient_of_varthetaStar (isShortRightComplemented_ybmStarRel hInv hLND)
      (hasSharpArrowCube_ybmStarRel hYBM hInv hLND) p q hp)
  simp only [ybmQuotToStructCatHom_map_path] at hq
  exact hq

end StarPresentation

end Papers.arxiv_2503_10327
