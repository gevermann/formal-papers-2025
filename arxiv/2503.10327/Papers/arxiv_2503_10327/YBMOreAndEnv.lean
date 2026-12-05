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

public import Papers.arxiv_2503_10327.YBMGarsideStructure

/-!
# Left-Ore Property, Left-LCMs, and Enveloping Groupoid Identification

Formalization of Sections 5.3 and 5.5 (`\label{lemma:Gsigma_is_Env}` and
the naturality remark) of Davide Ferri and Youichi Shibukawa, *Structure groupoids of
quiver-theoretic Yang--Baxter maps* (`arXiv:2503.10327`): the homogeneous bullet presentation
`ybmBulletRel`, its short left-complemented structure via `ybmLeftComplFn` and
`hasSharpLeftArrowCube_ybmBulletRel`, right-cancellativity and left-LCMs of `StructCat σ`, the
left-Ore property `isLeftOre_structCat` with embedding into `FreeGroupoid (StructCat σ)` and
symmetric normal forms, and the canonical natural isomorphism
`StructGroupoid σ ≌ FreeGroupoid (StructCat σ)`.
All declarations live inside `namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Homogeneous bullet presentation**: `ybmBulletRel`, `isHomogeneousRel_ybmBulletRel`,
  `ybmLeftComplFn`, `isShortLeftComplemented_ybmBulletRel`, `hasSharpLeftArrowCube_ybmBulletRel`,
  `structCatEquivYBMBulletQuot`, `ybmBulletQuotToStructCatHom`,
  `isFinsetLeftLcm_ybmBulletQuotToStructCatHom_iff`, `isLeftCompl_structCat_of_varthetaStarLeft`.
* **Left-Ore property and left-LCMs**: `isRightCancellative_structCat`,
  `isCancellative_structCat`, `hasCondLeftLcms_structCat`, `hasUniqueCondLeftLcms_structCat`,
  `varthetaStarLeft_ybmLeftComplFn_isSome`, `hasLeftLcms_structCat`, `isLeftOre_structCat`,
  `faithful_freeGroupoid_of_structCat`, `exists_leftFraction_freeGroupoid_structCat`,
  `exists_leftCoprime_normal_freeGroupoid_structCat`,
  `exists_rightCoprime_normal_div_freeGroupoid_structCat`.
* **Enveloping groupoid**: `structGroupoidEquivPresentedGroupoid`,
  `structGroupoidEquivFreeGroupoidQuot`, `structGroupoidEquivFreeGroupoidStructCat`,
  `structGroupoidEquivFreeGroupoidStructCat_naturality_functor`,
  `structGroupoidEquivFreeGroupoidStructCat_naturality_inverse`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`):
  - `\label{prop:is-Ore}` (`isLeftOre_structCat`, `hasLeftLcms_structCat`, and consequences).
  - `\label{lemma:Gsigma_is_Env}` and naturality remark
    (`structGroupoidEquivFreeGroupoidStructCat` and naturality squares).

## Formalization notes

None.
-/

public section

universe u v u' v'

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver

/-! ### Section 1: Homogeneous Bullet Presentation and Left-Complementation -/

section BulletPresentation

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

/-- Homogeneous bullet presentation relation on `Paths V` identifying `(x • y) | x` with
`(y • x) | y` for distinct co-terminal arrows `x, y`. -/
inductive ybmBulletRel (hRND : IsRightNondegenerate σ) : HomRel (Paths V) where
  | swap {a b c d : V} (x : b ⟶ a) (y : c ⟶ a) (xy : d ⟶ b) (yx : d ⟶ c)
      (hne : Quiver.Costar.mk x ≠ Quiver.Costar.mk y)
      (hxy : ybmBulletTotal hRND x y = ⟨d, xy⟩) (hyx : ybmBulletTotal hRND y x = ⟨d, yx⟩) :
      ybmBulletRel hRND
        ((xy.toPath.comp x.toPath : Quiver.Path d a) : (Paths.of V).obj d ⟶ (Paths.of V).obj a)
        ((yx.toPath.comp y.toPath : Quiver.Path d a) : (Paths.of V).obj d ⟶ (Paths.of V).obj a)

/-- `ybmBulletRel hRND` is a homogeneous presentation relation (every relation has length `2`). -/
theorem isHomogeneousRel_ybmBulletRel (hRND : IsRightNondegenerate σ) :
    IsHomogeneousRel (ybmBulletRel hRND) := by intro _ _ _ _ h; cases h; rfl

/-- Left-complement function on `V` sending `(x, x)` to the empty path and distinct `(x, y)` to
the length-1 path `(x • y).toPath`. -/
@[expose] noncomputable def ybmLeftComplFn (hRND : IsRightNondegenerate σ) : LeftComplFn V :=
  fun ⦃_ b _⦄ x y ↦
    let _ := Classical.propDecidable (Quiver.Costar.mk x = Quiver.Costar.mk y)
    if Quiver.Costar.mk x = Quiver.Costar.mk y then some ⟨b, .nil⟩
    else some ⟨(ybmBulletTotal hRND x y).1, (ybmBulletTotal hRND x y).2.toPath⟩

theorem ybmLeftComplFn_def (hRND : IsRightNondegenerate σ) {a b c : V} (x : b ⟶ a) (y : c ⟶ a) :
    ybmLeftComplFn hRND x y =
      let _ := Classical.propDecidable (Quiver.Costar.mk x = Quiver.Costar.mk y)
      if Quiver.Costar.mk x = Quiver.Costar.mk y then some ⟨b, .nil⟩
      else some ⟨(ybmBulletTotal hRND x y).1, (ybmBulletTotal hRND x y).2.toPath⟩ := rfl

@[simp] theorem ybmLeftComplFn_self (hRND : IsRightNondegenerate σ) {a b : V} (x : b ⟶ a) :
    ybmLeftComplFn hRND x x = some ⟨b, .nil⟩ := by rw [ybmLeftComplFn_def]; simp

theorem ybmLeftComplFn_of_ne (hRND : IsRightNondegenerate σ) {a b c : V}
    (x : b ⟶ a) (y : c ⟶ a) (hne : Quiver.Costar.mk x ≠ Quiver.Costar.mk y) :
    ybmLeftComplFn hRND x y =
      some ⟨(ybmBulletTotal hRND x y).1, (ybmBulletTotal hRND x y).2.toPath⟩ := by
  rw [ybmLeftComplFn_def]; simp [hne]

private lemma toPath_comp_toPath_eq_comp {a b b' d : V}
    (u : Quiver.Path d b) (x : b ⟶ a) (xy : d ⟶ b') (x' : b' ⟶ a)
    (h : u.comp x.toPath = xy.toPath.comp x'.toPath) :
    Quiver.Costar.mk x = Quiver.Costar.mk x' ∧ u ≍ xy.toPath := by
  cases u with
  | nil => exact absurd (congrArg Quiver.Path.length h) (by simp)
  | cons u₁ e =>
    cases u₁ with
    | nil =>
      rw [show (Quiver.Path.nil.cons e).comp x.toPath = e.toPath.comp x.toPath from rfl] at h
      have hx : Quiver.Path.cons (e.toPath : Quiver.Path d b) x =
          Quiver.Path.cons xy.toPath x' := h
      obtain ⟨hb, hpe, hx'⟩ := Quiver.Path.cons.inj hx
      subst hb
      have he : e = xy := eq_of_heq (Quiver.Path.cons.inj (eq_of_heq hpe)).2.2
      subst he; rw [eq_of_heq hx']; exact ⟨rfl, .rfl⟩
    | cons u₂ _ =>
      have hlen := congrArg Quiver.Path.length h
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons,
        Quiver.Path.length_toPath] at hlen
      omega

private lemma ybmBulletRel_elim (hRND : IsRightNondegenerate σ) {d a : V} {p q : Quiver.Path d a}
    (h : ybmBulletRel hRND (p : (Paths.of V).obj d ⟶ _) q) :
    ∃ (b c : V) (x : b ⟶ a) (y : c ⟶ a) (xy : d ⟶ b) (yx : d ⟶ c),
      Quiver.Costar.mk x ≠ Quiver.Costar.mk y ∧
      p = xy.toPath.comp x.toPath ∧ q = yx.toPath.comp y.toPath ∧
      ybmBulletTotal hRND x y = ⟨d, xy⟩ ∧ ybmBulletTotal hRND y x = ⟨d, yx⟩ := by
  cases h with
  | swap x y xy yx hne hxy hyx => exact ⟨_, _, x, y, xy, yx, hne, rfl, rfl, hxy, hyx⟩

/-- `ybmBulletRel hRND` is short left-complemented by `ybmLeftComplFn hRND`. -/
theorem isShortLeftComplemented_ybmBulletRel (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) :
    IsShortLeftComplemented (ybmBulletRel hRND) (ybmLeftComplFn hRND) := by
  rw [isShortLeftComplemented_iff, isLeftComplemented_iff]
  refine ⟨⟨fun _ _ _ _ h ↦ by cases h; simp, ?_, fun _ _ x ↦ ybmLeftComplFn_self hRND x, ?_, ?_⟩,
    ?_⟩
  · intro a b d x u v h
    obtain ⟨_, _, x', y', xy', yx', hne, hp, hq, _, _⟩ := ybmBulletRel_elim hRND h
    exact hne ((toPath_comp_toPath_eq_comp u x xy' x' hp).1.symm.trans
      (toPath_comp_toPath_eq_comp v x yx' y' hq).1)
  · intro a b c x y
    by_cases hxy : Quiver.Costar.mk x = Quiver.Costar.mk y
    · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hxy; obtain rfl := eq_of_heq hx
      simp [ybmLeftComplFn_self]
    · rw [ybmLeftComplFn_of_ne hRND x y hxy, ybmLeftComplFn_of_ne hRND y x (Ne.symm hxy)]
      exact congrArg some (ybmBulletTotal_source_eq hInv hRND x y)
  · intro a b c d x y u v hne
    have hdir : ∀ {b₁ c₁ : V} (x₁ : b₁ ⟶ a) (y₁ : c₁ ⟶ a) (u₁ : Quiver.Path d b₁)
        (v₁ : Quiver.Path d c₁), Quiver.Costar.mk x₁ ≠ Quiver.Costar.mk y₁ →
        ybmBulletRel hRND (u₁.comp x₁.toPath : (Paths.of V).obj d ⟶ _) (v₁.comp y₁.toPath) →
        ybmLeftComplFn hRND x₁ y₁ = some ⟨d, u₁⟩ ∧ ybmLeftComplFn hRND y₁ x₁ = some ⟨d, v₁⟩ := by
      intro _ _ x₁ y₁ u₁ v₁ hne₁ h
      obtain ⟨_, _, x', y', xy', yx', _, hp, hq, hxy', hyx'⟩ := ybmBulletRel_elim hRND h
      obtain ⟨hx, hu⟩ := toPath_comp_toPath_eq_comp u₁ x₁ xy' x' hp
      obtain ⟨hy, hv⟩ := toPath_comp_toPath_eq_comp v₁ y₁ yx' y' hq
      obtain ⟨rfl, hx'⟩ := Sigma.mk.inj hx; obtain rfl := eq_of_heq hx'
      obtain ⟨rfl, hy'⟩ := Sigma.mk.inj hy; obtain rfl := eq_of_heq hy'
      obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hv
      rw [ybmLeftComplFn_of_ne hRND x₁ y₁ hne₁, ybmLeftComplFn_of_ne hRND y₁ x₁ (Ne.symm hne₁),
        hxy', hyx']
      exact ⟨rfl, rfl⟩
    refine ⟨fun h ↦ h.elim (hdir x y u v hne) fun h' ↦ (hdir y x v u (Ne.symm hne) h').symm, ?_⟩
    rintro ⟨hxy, hyx⟩
    rw [ybmLeftComplFn_of_ne hRND x y hne] at hxy
    rw [ybmLeftComplFn_of_ne hRND y x (Ne.symm hne)] at hyx
    rcases h1 : ybmBulletTotal hRND x y with ⟨d₁, xy⟩
    rcases h2 : ybmBulletTotal hRND y x with ⟨d₂, yx⟩
    rw [h1] at hxy; rw [h2] at hyx
    obtain ⟨rfl, hu⟩ := Sigma.mk.inj (Option.some.inj hxy)
    obtain ⟨rfl, hv⟩ := Sigma.mk.inj (Option.some.inj hyx)
    obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hv
    exact Or.inl (ybmBulletRel.swap x y xy yx hne h1 h2)
  · intro a b c d x y u hu hne
    rw [ybmLeftComplFn_of_ne hRND x y hne] at hu
    obtain ⟨rfl, hu'⟩ := Sigma.mk.inj (Option.some.inj hu)
    obtain rfl := eq_of_heq hu'; rfl

/-- `ybmLeftComplFn hRND` satisfies the dual sharp cube condition on triples of distinct arrows. -/
theorem hasSharpLeftArrowCube_ybmBulletRel (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) : HasSharpLeftArrowCube (ybmLeftComplFn hRND) := by
  have hsymm := (isShortLeftComplemented_ybmBulletRel hInv hRND).1.2.2.2.1
  have hco := isWeakCoRC_ybmBullet hYBM hInv hRND
  rw [hasSharpLeftArrowCube_iff]
  intro a b c d x y z hxy hxz hyz
  rw [varthetaStarLeft3_def, varthetaStarLeft3_def,
    varthetaStarLeft_toPath_toPath hsymm, varthetaStarLeft_toPath_toPath hsymm,
    varthetaStarLeft_toPath_toPath hsymm, varthetaStarLeft_toPath_toPath hsymm,
    ybmLeftComplFn_of_ne hRND x y hxy, ybmLeftComplFn_of_ne hRND x z hxz,
    ybmLeftComplFn_of_ne hRND y x (Ne.symm hxy), ybmLeftComplFn_of_ne hRND y z hyz]
  dsimp only [Option.bind_some]
  have hne1 : Quiver.Costar.mk (ybmBulletTotal hRND x y).2 ≠
      Quiver.Costar.mk (ybmBulletTotal hRND x z).2 :=
    fun h ↦ hyz (ybmBulletTotal_inj hRND x (by simpa using h))
  have hne2 : Quiver.Costar.mk (ybmBulletTotal hRND y x).2 ≠
      Quiver.Costar.mk (ybmBulletTotal hRND y z).2 :=
    fun h ↦ hxz (ybmBulletTotal_inj hRND y (by simpa using h))
  rw [varthetaStarLeft_toPath_toPath hsymm, varthetaStarLeft_toPath_toPath hsymm,
    ybmLeftComplFn_of_ne hRND (ybmBulletTotal hRND x y).2 (ybmBulletTotal hRND x z).2 hne1,
    ybmLeftComplFn_of_ne hRND (ybmBulletTotal hRND y x).2 (ybmBulletTotal hRND y z).2 hne2]
  dsimp only [Option.map_some]
  obtain ⟨yz', yx', rhs, hyz', hyx', hrhs, htot_eq⟩ := hco.co_rc_law
    (ybmBullet_apply hRND x y) (ybmBullet_apply hRND x z) (ybmBullet_apply hRND _ _)
  rw [ybmBullet_apply] at hyz' hyx' hrhs
  cases Option.some.inj hyz'; cases Option.some.inj hyx'; cases Option.some.inj hrhs
  have htot : ∀ {u₁ v₁ u₂ v₂ : V} (f₁ : u₁ ⟶ v₁) (f₂ : u₂ ⟶ v₂),
      (Quiver.Total.mk u₁ v₁ f₁ : Quiver.Total V) = Quiver.Total.mk u₂ v₂ f₂ →
      (some ⟨u₁, v₁, f₁.toPath⟩ : Option (Σ e e₁ : V, Quiver.Path e e₁)) =
        some ⟨u₂, v₂, f₂.toPath⟩ := by
    rintro _ _ _ _ f₁ f₂ h
    obtain ⟨h1, h2, h3⟩ := Quiver.Total.ext_iff.mp h
    dsimp at h1 h2 h3; subst h1 h2; rw [eq_of_heq h3]
  exact htot _ _ htot_eq

private lemma structCat_sound_ybmBulletRel (hInv : IsInvolutive σ) (hRND : IsRightNondegenerate σ)
    {a b c d : V} (x : b ⟶ a) (y : c ⟶ a) (xy : d ⟶ b) (yx : d ⟶ c)
    (hxy : ybmBulletTotal hRND x y = ⟨d, xy⟩) (hyx : ybmBulletTotal hRND y x = ⟨d, yx⟩) :
    (CategoryTheory.Quotient.functor (structRel σ)).map
        ((xy.toPath.comp x.toPath : Quiver.Path d a) : (Paths.of V).obj d ⟶ (Paths.of V).obj a) =
      (CategoryTheory.Quotient.functor (structRel σ)).map
        ((yx.toPath.comp y.toPath : Quiver.Path d a) :
          (Paths.of V).obj d ⟶ (Paths.of V).obj a) := by
  change (CategoryTheory.Quotient.functor (structRel σ)).map
      ((Paths.of V).map xy ≫ (Paths.of V).map x) =
    (CategoryTheory.Quotient.functor (structRel σ)).map
      ((Paths.of V).map yx ≫ (Paths.of V).map y)
  rw [Functor.map_comp, Functor.map_comp]
  have h1 := StructCat.sound_step σ xy x
  have hr : (⟨midVertex σ xy x, rAct σ xy x⟩ : Quiver.Costar a) = ⟨c, y⟩ := by
    have := rAct_ybmBulletTotal hRND x y; rwa [hxy] at this
  have hl : (Quiver.Total.mk d (midVertex σ xy x) (lAct σ xy x) : Quiver.Total V) =
      Quiver.Total.mk d c yx := by
    have := (ybmBulletTotal_symm_lAct_total hInv hRND x y).symm; rwa [hxy, hyx] at this
  obtain ⟨hc, hre⟩ := Sigma.mk.inj hr
  obtain ⟨_, _, hle⟩ := Quiver.Total.ext_iff.mp hl; dsimp at hc hre hle
  have hcast : ∀ {m : V} (f : d ⟶ m) (g : m ⟶ a), m = c → f ≍ yx → g ≍ y →
      (StructCat.of σ).map f ≫ (StructCat.of σ).map g =
        (StructCat.of σ).map yx ≫ (StructCat.of σ).map y := by
    rintro _ _ _ rfl hf hg; rw [eq_of_heq hf, eq_of_heq hg]
  exact h1.trans (hcast (lAct σ xy x) (rAct σ xy x) hc hle hre)

private lemma ybmBulletRel_sound_step (hInv : IsInvolutive σ) (hRND : IsRightNondegenerate σ)
    {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    (CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
        ((Paths.of V).map x ≫ (Paths.of V).map y) =
      (CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
        ((Paths.of V).map (lAct σ x y) ≫ (Paths.of V).map (rAct σ x y)) := by
  let v : midVertex σ x y ⟶ c := rAct σ x y
  have hyv : ybmBulletTotal hRND y v = ⟨a, x⟩ := ybmBulletTotal_rAct hRND x y
  have hvy : ybmBulletTotal hRND v y = ⟨a, lAct σ x y⟩ := ybmBulletTotal_rAct_symm hInv hRND x y
  by_cases heq : Quiver.Costar.mk y = Quiver.Costar.mk v
  · obtain ⟨hb, hy⟩ := Sigma.mk.inj heq
    have hx : x ≍ lAct σ x y := by
      have hcast : ∀ {m : V} (v' : m ⟶ c) (l' : a ⟶ m), Quiver.Costar.mk y = Quiver.Costar.mk v' →
          ybmBulletTotal hRND y v' = ⟨a, x⟩ → ybmBulletTotal hRND v' y = ⟨a, l'⟩ → x ≍ l' := by
        rintro _ _ _ h1 h2 h3
        obtain ⟨rfl, h1'⟩ := Sigma.mk.inj h1; obtain rfl := eq_of_heq h1'
        exact (Sigma.mk.inj (h2.symm.trans h3)).2
      exact hcast v (lAct σ x y) heq hyv hvy
    have hpath : ∀ {m : V} (l' : a ⟶ m) (v' : m ⟶ c), b = m → x ≍ l' → y ≍ v' →
        ((Paths.of V).map x ≫ (Paths.of V).map y : (Paths.of V).obj a ⟶ (Paths.of V).obj c) =
        (Paths.of V).map l' ≫ (Paths.of V).map v' := by
      rintro _ _ _ rfl h1 h2; rw [eq_of_heq h1, eq_of_heq h2]
    rw [hpath (lAct σ x y) v hb hx hy]
  · exact CategoryTheory.Quotient.sound (ybmBulletRel hRND)
      (ybmBulletRel.swap y v x (lAct σ x y) heq hyv hvy)

/-- Functor `StructCat σ ⥤ CategoryTheory.Quotient (ybmBulletRel hRND)`. -/
@[expose] def structCatToYBMBulletQuotFunctor (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) :
    StructCat σ ⥤ CategoryTheory.Quotient (ybmBulletRel hRND) :=
  CategoryTheory.Quotient.lift (structRel σ)
    (CategoryTheory.Quotient.functor (ybmBulletRel hRND))
    (fun _ _ _ _ ⟨x, y⟩ ↦ by exact ybmBulletRel_sound_step hInv hRND x y)

/-- Inverse functor `CategoryTheory.Quotient (ybmBulletRel hRND) ⥤ StructCat σ`. -/
@[expose] def ybmBulletQuotToStructCatFunctor (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) :
    CategoryTheory.Quotient (ybmBulletRel hRND) ⥤ StructCat σ :=
  CategoryTheory.Quotient.lift (ybmBulletRel hRND)
    (CategoryTheory.Quotient.functor (structRel σ))
    (fun _ _ _ _ ⟨x, y, xy, yx, _, hxy, hyx⟩ ↦ by
      exact structCat_sound_ybmBulletRel hInv hRND x y xy yx hxy hyx)

private lemma structCatEquivYBMBulletQuot_fun_inv_aux (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) :
    structCatToYBMBulletQuotFunctor hInv hRND ⋙ ybmBulletQuotToStructCatFunctor hInv hRND =
      𝟭 (StructCat σ) := by
  let F := structCatToYBMBulletQuotFunctor hInv hRND
  let G := ybmBulletQuotToStructCatFunctor hInv hRND
  have h1 := CategoryTheory.Quotient.lift_unique (structRel σ)
    (CategoryTheory.Quotient.functor (structRel σ))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h)
    (F ⋙ G) (by rw [← Functor.assoc]; rfl)
  have h2 := CategoryTheory.Quotient.lift_unique (structRel σ)
    (CategoryTheory.Quotient.functor (structRel σ))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h) (𝟭 (StructCat σ)) rfl
  exact h1.trans h2.symm

private lemma structCatEquivYBMBulletQuot_inv_fun_aux (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) :
    ybmBulletQuotToStructCatFunctor hInv hRND ⋙ structCatToYBMBulletQuotFunctor hInv hRND =
      𝟭 (CategoryTheory.Quotient (ybmBulletRel hRND)) := by
  let F := structCatToYBMBulletQuotFunctor hInv hRND
  let G := ybmBulletQuotToStructCatFunctor hInv hRND
  have h1 := CategoryTheory.Quotient.lift_unique (ybmBulletRel hRND)
    (CategoryTheory.Quotient.functor (ybmBulletRel hRND))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h)
    (G ⋙ F) (by rw [← Functor.assoc]; rfl)
  have h2 := CategoryTheory.Quotient.lift_unique (ybmBulletRel hRND)
    (CategoryTheory.Quotient.functor (ybmBulletRel hRND))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h)
    (𝟭 (CategoryTheory.Quotient (ybmBulletRel hRND))) rfl
  exact h1.trans h2.symm

private lemma structCatToYBMBulletQuot_map_left_inv (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    (ybmBulletQuotToStructCatFunctor hInv hRND).map
      ((structCatToYBMBulletQuotFunctor hInv hRND).map f) = f := by
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (structRel σ)).map_surjective f; rfl

private lemma structCatToYBMBulletQuot_map_right_inv (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {X Y : CategoryTheory.Quotient (ybmBulletRel hRND)}
    (f : X ⟶ Y) :
    (structCatToYBMBulletQuotFunctor hInv hRND).map
      ((ybmBulletQuotToStructCatFunctor hInv hRND).map f) = f := by
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map_surjective f; rfl

/-- Strict isomorphism of categories between `StructCat σ` and the homogeneous bullet presentation
`CategoryTheory.Quotient (ybmBulletRel hRND)`. -/
@[expose] def structCatEquivYBMBulletQuot (hInv : IsInvolutive σ) (hRND : IsRightNondegenerate σ) :
    StructCat σ ≌ CategoryTheory.Quotient (ybmBulletRel hRND) :=
  CategoryTheory.Equivalence.mk
    (structCatToYBMBulletQuotFunctor hInv hRND)
    (ybmBulletQuotToStructCatFunctor hInv hRND)
    (NatIso.ofComponents
      (fun X ↦ eqToIso (rfl : X = (structCatToYBMBulletQuotFunctor hInv hRND ⋙
        ybmBulletQuotToStructCatFunctor hInv hRND).obj X))
      fun {X Y} f ↦ by
        simp only [Functor.id_map, Functor.comp_map]
        exact eq_of_heq ((comp_eqToHom_heq f rfl).trans
          ((heq_of_eq (structCatToYBMBulletQuot_map_left_inv hInv hRND f).symm).trans
            (eqToHom_comp_heq _ rfl).symm)))
    (NatIso.ofComponents
      (fun X ↦ eqToIso (rfl : (ybmBulletQuotToStructCatFunctor hInv hRND ⋙
        structCatToYBMBulletQuotFunctor hInv hRND).obj X =
        (𝟭 (CategoryTheory.Quotient (ybmBulletRel hRND))).obj X))
      fun {X Y} f ↦ by
        simp only [Functor.comp_map, Functor.id_map]
        exact eq_of_heq ((comp_eqToHom_heq _ rfl).trans
          ((heq_of_eq (structCatToYBMBulletQuot_map_right_inv hInv hRND f)).trans
            (eqToHom_comp_heq f rfl).symm)))

theorem structCatEquivYBMBulletQuot_functor_comp_inverse (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) :
    (structCatEquivYBMBulletQuot hInv hRND).functor ⋙
      (structCatEquivYBMBulletQuot hInv hRND).inverse = 𝟭 (StructCat σ) :=
  structCatEquivYBMBulletQuot_fun_inv_aux hInv hRND

theorem structCatEquivYBMBulletQuot_inverse_comp_functor (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) :
    (structCatEquivYBMBulletQuot hInv hRND).inverse ⋙
      (structCatEquivYBMBulletQuot hInv hRND).functor =
      𝟭 (CategoryTheory.Quotient (ybmBulletRel hRND)) :=
  structCatEquivYBMBulletQuot_inv_fun_aux hInv hRND

@[simp] theorem structCatEquivYBMBulletQuot_functor_obj (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) (a : V) :
    (structCatEquivYBMBulletQuot hInv hRND).functor.obj ((StructCat.of σ).obj a) =
      (CategoryTheory.Quotient.functor (ybmBulletRel hRND)).obj ((Paths.of V).obj a) := rfl

@[simp] theorem structCatEquivYBMBulletQuot_functor_map_of (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {a b : V} (x : a ⟶ b) :
    (structCatEquivYBMBulletQuot hInv hRND).functor.map ((StructCat.of σ).map x) =
      (CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map ((Paths.of V).map x) := rfl

@[simp] theorem structCatEquivYBMBulletQuot_inverse_obj (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) (a : V) :
    (structCatEquivYBMBulletQuot hInv hRND).inverse.obj
        ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).obj ((Paths.of V).obj a)) =
      (StructCat.of σ).obj a := rfl

@[simp] theorem structCatEquivYBMBulletQuot_inverse_map (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {a b : V} (p : Quiver.Path a b) :
    (structCatEquivYBMBulletQuot hInv hRND).inverse.map
        ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
          (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) =
      (CategoryTheory.Quotient.functor (structRel σ)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) := rfl

theorem structCatEquivYBMBulletQuot_map_left_inv (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    (structCatEquivYBMBulletQuot hInv hRND).inverse.map
      ((structCatEquivYBMBulletQuot hInv hRND).functor.map f) = f :=
  structCatToYBMBulletQuot_map_left_inv hInv hRND f

theorem structCatEquivYBMBulletQuot_map_right_inv (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {X Y : CategoryTheory.Quotient (ybmBulletRel hRND)}
    (f : X ⟶ Y) :
    (structCatEquivYBMBulletQuot hInv hRND).functor.map
      ((structCatEquivYBMBulletQuot hInv hRND).inverse.map f) = f :=
  structCatToYBMBulletQuot_map_right_inv hInv hRND f

/-- Transport of morphisms from `CategoryTheory.Quotient (ybmBulletRel hRND)` to `StructCat σ`. -/
@[expose] def ybmBulletQuotToStructCatHom (hInv : IsInvolutive σ) (hRND : IsRightNondegenerate σ)
    {X Y : CategoryTheory.Quotient (ybmBulletRel hRND)} (f : X ⟶ Y) :
    (structCatEquivYBMBulletQuot hInv hRND).inverse.obj X ⟶
      (structCatEquivYBMBulletQuot hInv hRND).inverse.obj Y :=
  (structCatEquivYBMBulletQuot hInv hRND).inverse.map f

@[simp] theorem ybmBulletQuotToStructCatHom_map_path (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {a b : V} (p : Quiver.Path a b) :
    ybmBulletQuotToStructCatHom hInv hRND
        ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
          (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) =
      (CategoryTheory.Quotient.functor (structRel σ)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) := rfl

@[simp] theorem ybmBulletQuotToStructCatHom_id (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) (X : CategoryTheory.Quotient (ybmBulletRel hRND)) :
    ybmBulletQuotToStructCatHom hInv hRND (𝟙 X) =
      𝟙 ((structCatEquivYBMBulletQuot hInv hRND).inverse.obj X) :=
  (structCatEquivYBMBulletQuot hInv hRND).inverse.map_id X

@[simp] theorem ybmBulletQuotToStructCatHom_comp (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ)
    {X Y Z : CategoryTheory.Quotient (ybmBulletRel hRND)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ybmBulletQuotToStructCatHom hInv hRND (f ≫ g) =
      ybmBulletQuotToStructCatHom hInv hRND f ≫ ybmBulletQuotToStructCatHom hInv hRND g :=
  (structCatEquivYBMBulletQuot hInv hRND).inverse.map_comp f g

theorem ybmBulletQuotToStructCatHom_injective (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {X Y : CategoryTheory.Quotient (ybmBulletRel hRND)} :
    Function.Injective (ybmBulletQuotToStructCatHom hInv hRND (X := X) (Y := Y)) := by
  intro f g h
  have h1 := congrArg (structCatEquivYBMBulletQuot hInv hRND).functor.map h
  dsimp only [ybmBulletQuotToStructCatHom] at h1
  rwa [structCatEquivYBMBulletQuot_map_right_inv, structCatEquivYBMBulletQuot_map_right_inv] at h1

theorem structCatEquivYBMBulletQuot_rightDiv_iff (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ)
    {X Y Z : CategoryTheory.Quotient (ybmBulletRel hRND)} (f : Y ⟶ X) (g : Z ⟶ X) :
    RightDiv f g ↔
      RightDiv ((structCatEquivYBMBulletQuot hInv hRND).inverse.map f)
        ((structCatEquivYBMBulletQuot hInv hRND).inverse.map g) := by
  let F := (structCatEquivYBMBulletQuot hInv hRND).functor
  let G := (structCatEquivYBMBulletQuot hInv hRND).inverse
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨G.map h, (G.map_comp h f).symm⟩
  · rintro ⟨h', hh'⟩
    refine ⟨F.map h', ?_⟩
    have h1 := congrArg F.map hh'
    dsimp only [F, G] at h1 ⊢
    rwa [Functor.map_comp, structCatEquivYBMBulletQuot_map_right_inv,
      structCatEquivYBMBulletQuot_map_right_inv] at h1

theorem structCatEquivYBMBulletQuot_rightDiv_functor_iff (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {X Y Z : StructCat σ} (f : Y ⟶ X) (g : Z ⟶ X) :
    RightDiv ((structCatEquivYBMBulletQuot hInv hRND).functor.map f)
        ((structCatEquivYBMBulletQuot hInv hRND).functor.map g) ↔
      RightDiv f g := by
  let F := (structCatEquivYBMBulletQuot hInv hRND).functor
  let G := (structCatEquivYBMBulletQuot hInv hRND).inverse
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨G.map h, ?_⟩
    have h1 := congrArg G.map hh
    dsimp only [F, G] at h1
    rwa [Functor.map_comp, structCatEquivYBMBulletQuot_map_left_inv,
      structCatEquivYBMBulletQuot_map_left_inv] at h1
  · rintro ⟨h, rfl⟩; exact ⟨F.map h, (F.map_comp h f).symm⟩

theorem structCatEquivYBMBulletQuot_isLeftLcm_iff (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {X Y Z W : StructCat σ}
    (f : Y ⟶ X) (g : Z ⟶ X) (m : W ⟶ X) :
    IsLeftLcm f g m ↔
      IsLeftLcm ((structCatEquivYBMBulletQuot hInv hRND).functor.map f)
        ((structCatEquivYBMBulletQuot hInv hRND).functor.map g)
        ((structCatEquivYBMBulletQuot hInv hRND).functor.map m) := by
  let F := (structCatEquivYBMBulletQuot hInv hRND).functor
  let G := (structCatEquivYBMBulletQuot hInv hRND).inverse
  rw [isLeftLcm_iff, isLeftLcm_iff]
  constructor
  · rintro ⟨⟨hf, hg⟩, hmin⟩
    refine ⟨⟨(structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND f m).mpr hf,
        (structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND g m).mpr hg⟩,
      fun W' m' hm' ↦ ?_⟩
    let m₀ : G.obj W' ⟶ X := G.map m'
    have hm_inv : F.map m₀ = m' := structCatEquivYBMBulletQuot_map_right_inv hInv hRND m'
    have hm₀ : RightDiv m m₀ := hmin m₀
      ⟨(structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND f m₀).mp (hm_inv ▸ hm'.1),
       (structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND g m₀).mp (hm_inv ▸ hm'.2)⟩
    have hres := (structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND m m₀).mpr hm₀
    rwa [hm_inv] at hres
  · rintro ⟨⟨hf, hg⟩, hmin⟩
    refine ⟨⟨(structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND f m).mp hf,
        (structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND g m).mp hg⟩,
      fun _ m' hm' ↦ ?_⟩
    exact (structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND m m').mp
      (hmin (F.map m')
        ⟨(structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND f m').mpr hm'.1,
         (structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND g m').mpr hm'.2⟩)

theorem rightDiv_ybmBulletQuotToStructCatHom_iff (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ)
    {X Y Z : CategoryTheory.Quotient (ybmBulletRel hRND)} (f : Y ⟶ X) (g : Z ⟶ X) :
    RightDiv (ybmBulletQuotToStructCatHom hInv hRND f)
        (ybmBulletQuotToStructCatHom hInv hRND g) ↔
      RightDiv f g :=
  (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND f g).symm

theorem isLeftCompl_ybmBulletQuotToStructCatHom_iff (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {X Y Z W : CategoryTheory.Quotient (ybmBulletRel hRND)}
    (f : Y ⟶ X) (g : Z ⟶ X) (h : W ⟶ Y) :
    IsLeftCompl (ybmBulletQuotToStructCatHom hInv hRND f) (ybmBulletQuotToStructCatHom hInv hRND g)
        (ybmBulletQuotToStructCatHom hInv hRND h) ↔
      IsLeftCompl f g h := by
  let F := (structCatEquivYBMBulletQuot hInv hRND).functor
  let G := (structCatEquivYBMBulletQuot hInv hRND).inverse
  rw [isLeftCompl_iff, isLeftLcm_iff, isLeftCompl_iff, isLeftLcm_iff]
  dsimp only [ybmBulletQuotToStructCatHom]
  rw [← G.map_comp h f]
  constructor
  · rintro ⟨⟨hf, hg⟩, hmin⟩
    refine ⟨⟨(structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND f (h ≫ f)).mpr hf,
        (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND g (h ≫ f)).mpr hg⟩, fun _ m' hm' ↦ ?_⟩
    have h1 := hmin (G.map m')
      ⟨(structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND f m').mp hm'.1,
       (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND g m').mp hm'.2⟩
    exact (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND (h ≫ f) m').mpr h1
  · rintro ⟨⟨hf, hg⟩, hmin⟩
    refine ⟨⟨(structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND f (h ≫ f)).mp hf,
        (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND g (h ≫ f)).mp hg⟩, fun W' m hm ↦ ?_⟩
    let m' : F.obj W' ⟶ X := F.map m
    have hm_inv : G.map m' = m := structCatEquivYBMBulletQuot_map_left_inv hInv hRND m
    have hm1 : RightDiv f m' := (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND f m').mpr
      (by rw [hm_inv]; exact hm.1)
    have hm2 : RightDiv g m' := (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND g m').mpr
      (by rw [hm_inv]; exact hm.2)
    have h1 :=
      (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND (h ≫ f) m').mp (hmin m' ⟨hm1, hm2⟩)
    rwa [hm_inv] at h1

theorem isFinsetLeftLcm_ybmBulletQuotToStructCatHom_iff (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {X : CategoryTheory.Quotient (ybmBulletRel hRND)}
    [DecidableEq (Quiver.Costar ((structCatEquivYBMBulletQuot hInv hRND).inverse.obj X))]
    (I : Finset (Quiver.Costar X)) {W : CategoryTheory.Quotient (ybmBulletRel hRND)} (m : W ⟶ X) :
    IsFinsetLeftLcm
        (I.image fun s ↦ Quiver.Costar.mk (ybmBulletQuotToStructCatHom hInv hRND s.2))
        (ybmBulletQuotToStructCatHom hInv hRND m) ↔
      IsFinsetLeftLcm I m := by
  let F := (structCatEquivYBMBulletQuot hInv hRND).functor
  let G := (structCatEquivYBMBulletQuot hInv hRND).inverse
  rw [isFinsetLeftLcm_iff, isFinsetLeftLcm_iff]
  constructor
  · rintro ⟨hm_upper, hm_min⟩
    refine ⟨fun s hs ↦ (rightDiv_ybmBulletQuotToStructCatHom_iff hInv hRND s.2 m).mp
        (hm_upper (Quiver.Costar.mk (ybmBulletQuotToStructCatHom hInv hRND s.2))
          (Finset.mem_image_of_mem _ hs)),
      fun _ m' hm' ↦ ?_⟩
    have h1 := hm_min (ybmBulletQuotToStructCatHom hInv hRND m') fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      exact (rightDiv_ybmBulletQuotToStructCatHom_iff hInv hRND s.2 m').mpr (hm' s hs)
    exact (rightDiv_ybmBulletQuotToStructCatHom_iff hInv hRND m m').mp h1
  · rintro ⟨hm_upper, hm_min⟩
    refine ⟨fun y hy ↦ ?_, fun W' m' hm' ↦ ?_⟩
    · rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      exact (rightDiv_ybmBulletQuotToStructCatHom_iff hInv hRND s.2 m).mpr (hm_upper s hs)
    · let m'' : F.obj W' ⟶ X := F.map m'
      have hm_inv : G.map m'' = m' := structCatEquivYBMBulletQuot_map_left_inv hInv hRND m'
      have hm'' : ∀ s ∈ I, RightDiv s.2 m'' := fun s hs ↦
        (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND s.2 m'').mpr <| by
          have hmem := hm' (Quiver.Costar.mk (ybmBulletQuotToStructCatHom hInv hRND s.2))
            (Finset.mem_image_of_mem _ hs)
          dsimp only [ybmBulletQuotToStructCatHom, G] at hmem ⊢
          rwa [hm_inv]
      have h1 :=
        (structCatEquivYBMBulletQuot_rightDiv_iff hInv hRND m m'').mp (hm_min m'' hm'')
      dsimp only [ybmBulletQuotToStructCatHom, G] at h1 ⊢; rwa [hm_inv] at h1

/-- Path left-complementation in `StructCat σ` via `varthetaStarLeft (ybmLeftComplFn hRND)`. -/
theorem isLeftCompl_structCat_of_varthetaStarLeft (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hRND : IsRightNondegenerate σ) {a b c d : V}
    (p : Quiver.Path b a) (q : Quiver.Path c a) {u : Quiver.Path d b}
    (hp : varthetaStarLeft (ybmLeftComplFn hRND) p q = some ⟨d, u⟩) :
    IsLeftCompl
      ((CategoryTheory.Quotient.functor (structRel σ)).map
        (p : (Paths.of V).obj b ⟶ (Paths.of V).obj a))
      ((CategoryTheory.Quotient.functor (structRel σ)).map
        (q : (Paths.of V).obj c ⟶ (Paths.of V).obj a))
      ((CategoryTheory.Quotient.functor (structRel σ)).map
        (u : (Paths.of V).obj d ⟶ (Paths.of V).obj b)) := by
  have hq := (isLeftCompl_ybmBulletQuotToStructCatHom_iff hInv hRND
    ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
      (p : (Paths.of V).obj b ⟶ (Paths.of V).obj a))
    ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
      (q : (Paths.of V).obj c ⟶ (Paths.of V).obj a))
    ((CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
      (u : (Paths.of V).obj d ⟶ (Paths.of V).obj b))).mpr
    (isLeftCompl_quotient_of_varthetaStarLeft (isShortLeftComplemented_ybmBulletRel hInv hRND)
      (hasSharpLeftArrowCube_ybmBulletRel hYBM hInv hRND) p q hp)
  simp only [ybmBulletQuotToStructCatHom_map_path] at hq
  exact hq

end BulletPresentation

/-! ### Section 2: Proposition `prop:is-Ore` — Left-Ore Property and Left-LCMs -/

section LeftOre

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

/-- `StructCat σ` is right-cancellative. -/
theorem isRightCancellative_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) : IsRightCancellative (StructCat σ) where
  cancel_right {X Y Z} f₁ f₂ g h := by
    have hrc := isRightCancellative_quotient_of_isShortLeftComplemented
      (isShortLeftComplemented_ybmBulletRel hInv hRND)
      (hasSharpLeftArrowCube_ybmBulletRel hYBM hInv hRND)
    let F := (structCatEquivYBMBulletQuot hInv hRND).functor
    have hF : F.map f₁ ≫ F.map g = F.map f₂ ≫ F.map g := by rw [← F.map_comp, ← F.map_comp, h]
    have hinv := congrArg (structCatEquivYBMBulletQuot hInv hRND).inverse.map
      (hrc.cancel_right (F.map g) hF)
    rwa [structCatEquivYBMBulletQuot_map_left_inv,
      structCatEquivYBMBulletQuot_map_left_inv] at hinv

/-- For an involutive non-degenerate YBM `σ`, `StructCat σ` is cancellative. -/
theorem isCancellative_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) : IsCancellative (StructCat σ) :=
  { toIsLeftCancellative := isLeftCancellative_structCat hYBM hInv hND.1
    toIsRightCancellative := isRightCancellative_structCat hYBM hInv hND.2 }

/-- `StructCat σ` admits conditional left-LCMs. -/
theorem hasCondLeftLcms_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) : HasCondLeftLcms (StructCat σ) where
  exists_isLeftLcm {X₀ Y Z W} f g m hm := by
    have hlcm := hasCondLeftLcms_quotient_of_isShortLeftComplemented
      (isShortLeftComplemented_ybmBulletRel hInv hRND)
      (hasSharpLeftArrowCube_ybmBulletRel hYBM hInv hRND)
    let F := (structCatEquivYBMBulletQuot hInv hRND).functor
    let G := (structCatEquivYBMBulletQuot hInv hRND).inverse
    have hdiv_f : RightDiv (F.map f) (F.map m) :=
      (structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND f m).mpr hm.1
    have hdiv_g : RightDiv (F.map g) (F.map m) :=
      (structCatEquivYBMBulletQuot_rightDiv_functor_iff hInv hRND g m).mpr hm.2
    obtain ⟨X₁, m', hm'⟩ := hlcm.exists_isLeftLcm (F.map f) (F.map g) (F.map m) ⟨hdiv_f, hdiv_g⟩
    let m₀ : G.obj X₁ ⟶ Z := G.map m'
    have hm_inv : F.map m₀ = m' := structCatEquivYBMBulletQuot_map_right_inv hInv hRND m'
    refine ⟨G.obj X₁, m₀,
      (structCatEquivYBMBulletQuot_isLeftLcm_iff hInv hRND f g m₀).mpr ?_⟩
    rwa [hm_inv]

/-- `StructCat σ` admits unique conditional left-LCMs. -/
theorem hasUniqueCondLeftLcms_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) : HasUniqueCondLeftLcms (StructCat σ) := by
  let _ := isRightCancellative_structCat hYBM hInv hRND
  have hno : HasNoNontrivialIso (StructCat σ) := by
    have hq := hasNoNontrivialIso_quotient_of_isLeftComplemented
      (isShortLeftComplemented_ybmBulletRel hInv hRND).toIsLeftComplemented
    refine ⟨fun X Y e he ↦ ?_⟩
    let F := (structCatEquivYBMBulletQuot hInv hRND).functor
    let G := (structCatEquivYBMBulletQuot hInv hRND).inverse
    have hFe := hq.eq_id_of_isIso (F.map e) (Functor.map_isIso F e)
    have hXY : X = Y := (congrArg G.obj (congrArg Sigma.fst hFe)).symm
    subst hXY
    have hF1 : F.map e = 𝟙 (F.obj X) := eq_of_heq (Sigma.mk.inj hFe).2
    have hG := congrArg G.map hF1
    change G.map (F.map e) = G.map (𝟙 (F.obj X)) at hG
    rw [structCatEquivYBMBulletQuot_map_left_inv, G.map_id] at hG
    exact Sigma.ext rfl (heq_of_eq hG)
  exact hasUniqueCondLeftLcms_iff_hasCondLeftLcms_and_hasNoNontrivialIso.mpr
    ⟨hasCondLeftLcms_structCat hYBM hInv hRND, hno⟩

/-- Totality of `varthetaStarLeft (ybmLeftComplFn hRND)` on all co-terminal paths. -/
theorem varthetaStarLeft_ybmLeftComplFn_isSome (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {a b c : V} (p : Quiver.Path b a) (q : Quiver.Path c a) :
    (varthetaStarLeft (ybmLeftComplFn hRND) p q).isSome := by
  have hshort := (isShortLeftComplemented_ybmBulletRel hInv hRND).toIsShortLeftComplMap
  have aux : ∀ n : ℕ, ∀ ⦃a' b' c' : V⦄ (p' : Quiver.Path b' a') (q' : Quiver.Path c' a'),
      p'.length + q'.length ≤ n → (varthetaStarLeft (ybmLeftComplFn hRND) p' q').isSome := by
    intro n
    induction n with
    | zero =>
      intro a' b' c' p' q' hlen
      cases p' with
      | nil => simp
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro a' b' c' p' q' hlen
      cases p' with
      | nil => simp
      | cons p₀ x =>
        have hx_isSome : ∀ ⦃d' : V⦄ (r' : Quiver.Path d' a'),
            1 + r'.length ≤ n + 1 →
            (varthetaStarLeft (ybmLeftComplFn hRND) x.toPath r').isSome := by
          intro d' r' hr
          cases r' with
          | nil => simp
          | cons r₀ y =>
            have hsymm := hshort.2.1
            have h1 := varthetaStarLeft_toPath_toPath hsymm x y
            have h2 := varthetaStarLeft_toPath_toPath hsymm y x
            have hxy_some : (ybmLeftComplFn hRND x y).isSome := by
              rw [ybmLeftComplFn_def]; split_ifs <;> rfl
            obtain ⟨⟨e₀, u₀⟩, hu₀⟩ := Option.isSome_iff_exists.mp hxy_some
            have he₀ : (ybmLeftComplFn hRND y x).map Sigma.fst = some e₀ := by
              rw [← hsymm x y, hu₀]; rfl
            obtain ⟨⟨e₀', v₀⟩, hv₀, he₀'⟩ := Option.map_eq_some_iff.mp he₀
            dsimp at he₀'; subst he₀'
            rw [← Quiver.Path.comp_toPath_eq_cons, varthetaStarLeft_comp_left_eq_some hshort
              x.toPath r₀ y.toPath (h1.trans hu₀) (h2.trans hv₀), Option.isSome_map]
            have hvlen := varthetaStarLeft_length_le hshort y.toPath x.toPath (h2.trans hv₀)
            simp only [Quiver.Path.length_toPath] at hvlen
            simp only [Quiver.Path.length_cons] at hr
            exact ih v₀ r₀ (by omega)
        simp only [Quiver.Path.length_cons] at hlen
        have hx₀ := hx_isSome q' (by omega)
        obtain ⟨⟨e₁, u₁⟩, hu₁⟩ := Option.isSome_iff_exists.mp hx₀
        rw [← Quiver.Path.comp_toPath_eq_cons, varthetaStarLeft_comp_right hshort p₀ x.toPath q',
          hu₁, Option.bind_some]
        have hu1_len := varthetaStarLeft_length_le hshort x.toPath q' hu₁
        exact ih p₀ u₁ (by omega)
  exact aux (p.length + q.length) p q le_rfl

/-- `StructCat σ` admits left-LCMs on all co-terminal pairs of morphisms. -/
theorem hasLeftLcms_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) : HasLeftLcms (StructCat σ) where
  exists_isLeftLcm {b a c} f g := by
    rcases a with ⟨a'⟩; rcases b with ⟨b'⟩; rcases c with ⟨c'⟩
    let a₀ : V := a'; let b₀ : V := b'; let c₀ : V := c'
    obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (structRel σ)).map_surjective f
    obtain ⟨q, rfl⟩ := (CategoryTheory.Quotient.functor (structRel σ)).map_surjective g
    let p₀ : @Quiver.Path V Q b₀ a₀ := p
    let q₀ : @Quiver.Path V Q c₀ a₀ := q
    obtain ⟨⟨d, u⟩, hu⟩ :=
      Option.isSome_iff_exists.mp (varthetaStarLeft_ybmLeftComplFn_isSome hInv hRND p₀ q₀)
    refine ⟨(StructCat.of σ).obj d,
      (CategoryTheory.Quotient.functor (structRel σ)).map
        (u.comp p₀ : (Paths.of V).obj d ⟶ (Paths.of V).obj a₀), ?_⟩
    change IsLeftLcm ((CategoryTheory.Quotient.functor (structRel σ)).map
        (p₀ : (Paths.of V).obj b₀ ⟶ (Paths.of V).obj a₀))
      ((CategoryTheory.Quotient.functor (structRel σ)).map
        (q₀ : (Paths.of V).obj c₀ ⟶ (Paths.of V).obj a₀))
      ((CategoryTheory.Quotient.functor (structRel σ)).map
        ((u : (Paths.of V).obj d ⟶ (Paths.of V).obj b₀) ≫
         (p₀ : (Paths.of V).obj b₀ ⟶ (Paths.of V).obj a₀)))
    have hcomp : (CategoryTheory.Quotient.functor (structRel σ)).map
          ((u : (Paths.of V).obj d ⟶ (Paths.of V).obj b₀) ≫
            (p₀ : (Paths.of V).obj b₀ ⟶ (Paths.of V).obj a₀)) =
        (CategoryTheory.Quotient.functor (structRel σ)).map
            (u : (Paths.of V).obj d ⟶ (Paths.of V).obj b₀) ≫
          (CategoryTheory.Quotient.functor (structRel σ)).map
            (p₀ : (Paths.of V).obj b₀ ⟶ (Paths.of V).obj a₀) :=
      (CategoryTheory.Quotient.functor (structRel σ)).map_comp _ _
    rw [hcomp]
    exact (isLeftCompl_iff _ _ _).mp
      (isLeftCompl_structCat_of_varthetaStarLeft hYBM hInv hRND p₀ q₀ hu)

/-- Proposition `prop:is-Ore`: for an involutive non-degenerate YBM `σ`, `StructCat σ` is left-Ore
and admits all left-LCMs. -/
theorem isLeftOre_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) : IsLeftOre (StructCat σ) where
  toIsCancellative := isCancellative_structCat hYBM hInv hND
  exists_common_left_multiple {b c a} f g := by
    let _ := hasLeftLcms_structCat hYBM hInv hND.2
    obtain ⟨X, m, hm⟩ := HasLeftLcms.exists_isLeftLcm f g
    exact ⟨X, m, hm.1⟩

/-- Consequence of `prop:is-Ore`: `StructCat σ` embeds faithfully into its enveloping groupoid
`FreeGroupoid (StructCat σ)`. -/
theorem faithful_freeGroupoid_of_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) : (CategoryTheory.FreeGroupoid.of (StructCat σ)).Faithful :=
  let _ := isLeftOre_structCat hYBM hInv hND
  (isLeftOre_iff_freeGroupoid.mp inferInstance).1

/-- Consequence of `prop:is-Ore`: every morphism in `FreeGroupoid (StructCat σ)` is a left
fraction `inv (FreeGroupoid.homMk u) ≫ FreeGroupoid.homMk v`. -/
theorem exists_leftFraction_freeGroupoid_structCat (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hND : IsNondegenerate σ) {X Y : StructCat σ}
    (g : FreeGroupoid.mk X ⟶ FreeGroupoid.mk Y) :
    ∃ (W : StructCat σ) (u : W ⟶ X) (v : W ⟶ Y),
      g = inv (FreeGroupoid.homMk u) ≫ FreeGroupoid.homMk v :=
  let _ := isLeftOre_structCat hYBM hInv hND
  (isLeftOre_iff_freeGroupoid.mp inferInstance).2 g

/-- Consequence of `prop:is-Ore`: every morphism in `FreeGroupoid (StructCat σ)` admits a
left-coprime symmetric `ybmGarsideFamily σ`-normal decomposition. -/
theorem exists_leftCoprime_normal_freeGroupoid_structCat (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hND : IsNondegenerate σ) {X Y : StructCat σ}
    (g : FreeGroupoid.mk X ⟶ FreeGroupoid.mk Y) :
    ∃ (W : StructCat σ) (u : W ⟶ X) (v : W ⟶ Y) (p : Quiver.Path W X) (q : Quiver.Path W Y),
      LeftCoprime u v ∧ IsNormalPath (ybmGarsideFamily σ) p ∧ composePath p = u ∧
      IsNormalPath (ybmGarsideFamily σ) q ∧ composePath q = v ∧
      g = inv (FreeGroupoid.homMk u) ≫ FreeGroupoid.homMk v :=
  let _ := isLeftOre_structCat hYBM hInv hND
  let _ := isNoetherian_structCat hYBM hInv hND.1
  exists_leftCoprime_normal_freeGroupoid (isGarsideFamily_ybmGarsideFamily hYBM hInv hND.1) g

/-- Consequence of `prop:is-Ore`: every right fraction `homMk x ≫ inv (homMk y)` in
`FreeGroupoid (StructCat σ)` admits a right-coprime `ybmGarsideFamily σ`-normal decomposition. -/
theorem exists_rightCoprime_normal_div_freeGroupoid_structCat (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hND : IsNondegenerate σ) {X Y Z : StructCat σ}
    (x : X ⟶ Z) (y : Y ⟶ Z) :
    ∃ (W : StructCat σ) (u : X ⟶ W) (v : Y ⟶ W) (p : Quiver.Path X W) (q : Quiver.Path Y W),
      RightCoprime u v ∧ IsNormalPath (ybmGarsideFamily σ) p ∧ composePath p = u ∧
      IsNormalPath (ybmGarsideFamily σ) q ∧ composePath q = v ∧
      FreeGroupoid.homMk x ≫ inv (FreeGroupoid.homMk y) =
        FreeGroupoid.homMk u ≫ inv (FreeGroupoid.homMk v) :=
  let _ := isNoetherian_structCat hYBM hInv hND.1
  exists_rightCoprime_normal_div_freeGroupoid
    (isGarsideFamily_ybmGarsideFamily hYBM hInv hND.1) x y

end LeftOre

/-! ### Section 3: Proposition `lemma:Gsigma_is_Env` — Structure and Enveloping Groupoids -/

section EnvelopingGroupoid

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

private lemma presentedGroupoid_of_sound_step (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    (PresentedGroupoid.of (ybmStarRel hLND)).map x ≫
        (PresentedGroupoid.of (ybmStarRel hLND)).map y =
      (PresentedGroupoid.of (ybmStarRel hLND)).map (lAct σ x y) ≫
        (PresentedGroupoid.of (ybmStarRel hLND)).map (rAct σ x y) := by
  have h1 : (Paths.lift (PresentedGroupoid.of (ybmStarRel hLND))).map
      ((Paths.of V).map x ≫ (Paths.of V).map y) =
    (Paths.lift (PresentedGroupoid.of (ybmStarRel hLND))).map
      ((Paths.of V).map (lAct σ x y) ≫ (Paths.of V).map (rAct σ x y)) := by
    have hspec : CategoryTheory.Quotient.functor (ybmStarRel hLND) ⋙
        PresentedGroupoid.ofQuotient (ybmStarRel hLND) =
        Paths.lift (PresentedGroupoid.of (ybmStarRel hLND)) :=
      CategoryTheory.Quotient.lift_spec (ybmStarRel hLND)
        (Paths.lift (PresentedGroupoid.of (ybmStarRel hLND)))
        (fun _ _ _ _ h ↦ PresentedGroupoid.pathsLift_of_rel (ybmStarRel hLND) h)
    have hstep := congrArg
      (structCatToYBMQuotFunctor hInv hLND ⋙ PresentedGroupoid.ofQuotient (ybmStarRel hLND)).map
      (StructCat.sound_step σ x y)
    have hlhs := Functor.congr_hom hspec ((Paths.of V).map x ≫ (Paths.of V).map y)
    have hrhs := Functor.congr_hom hspec
      ((Paths.of V).map (lAct σ x y) ≫ (Paths.of V).map (rAct σ x y))
    simp only [Functor.comp_map] at hlhs hrhs
    exact hlhs.symm.trans (hstep.trans hrhs)
  have hspecL : ∀ {u w : V} (e : u ⟶ w),
      (Paths.lift (PresentedGroupoid.of (ybmStarRel hLND))).map ((Paths.of V).map e) =
        (PresentedGroupoid.of (ybmStarRel hLND)).map e :=
    fun e ↦ Prefunctor.congr_hom (Paths.lift_spec (PresentedGroupoid.of (ybmStarRel hLND))) e
  rw [Functor.map_comp, Functor.map_comp, hspecL, hspecL, hspecL, hspecL] at h1
  exact h1

private lemma structGroupoid_respects_ybmStarRel (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : Paths V} {p q : X ⟶ Y} (h : ybmStarRel hLND p q) :
    (Paths.lift (StructGroupoid.of σ)).map p = (Paths.lift (StructGroupoid.of σ)).map q := by
  have hlift : Paths.lift (StructGroupoid.of σ) =
      CategoryTheory.Quotient.functor (structRel σ) ⋙ StructCat.toStructGroupoid σ := by
    symm; apply Paths.lift_unique
    change StructCat.of σ ⋙q (StructCat.toStructGroupoid σ).toPrefunctor = StructGroupoid.of σ
    exact StructCat.toStructGroupoid_spec σ
  rw [hlift]
  cases h with
  | swap x y xy yx hne hxy hyx =>
    change (CategoryTheory.Quotient.functor (structRel σ) ⋙ StructCat.toStructGroupoid σ).map
        (x.toPath.comp xy.toPath : (Paths.of V).obj _ ⟶ _) =
      (CategoryTheory.Quotient.functor (structRel σ) ⋙ StructCat.toStructGroupoid σ).map
        (y.toPath.comp yx.toPath : (Paths.of V).obj _ ⟶ _)
    rw [Functor.comp_map, Functor.comp_map]
    have hcat := congrArg (ybmQuotToStructCatFunctor hInv hLND).map
      (CategoryTheory.Quotient.sound (ybmStarRel hLND)
        (ybmStarRel.swap x y xy yx hne hxy hyx))
    exact congrArg (StructCat.toStructGroupoid σ).map hcat

/-- Functor `StructGroupoid σ ⥤ PresentedGroupoid (ybmStarRel hLND)`. -/
@[expose] noncomputable def structGroupoidToPresentedFunctor (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : StructGroupoid σ ⥤ PresentedGroupoid (ybmStarRel hLND) :=
  StructGroupoid.lift σ (PresentedGroupoid.of (ybmStarRel hLND))
    (fun _ _ _ x y ↦ by exact presentedGroupoid_of_sound_step hInv hLND x y)

/-- Inverse functor `PresentedGroupoid (ybmStarRel hLND) ⥤ StructGroupoid σ`. -/
@[expose] noncomputable def presentedToStructGroupoidFunctor (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : PresentedGroupoid (ybmStarRel hLND) ⥤ StructGroupoid σ :=
  PresentedGroupoid.lift (StructGroupoid.of σ)
    (fun _ _ _ _ h ↦ by exact structGroupoid_respects_ybmStarRel hInv hLND h)

theorem structGroupoidToPresented_comp_presentedToStructGroupoid (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    structGroupoidToPresentedFunctor hInv hLND ⋙ presentedToStructGroupoidFunctor hInv hLND =
      𝟭 (StructGroupoid σ) := by
  have hid : StructGroupoid.of σ ⋙q
      (structGroupoidToPresentedFunctor hInv hLND ⋙
        presentedToStructGroupoidFunctor hInv hLND).toPrefunctor = StructGroupoid.of σ := by
    change (StructGroupoid.of σ ⋙q (structGroupoidToPresentedFunctor hInv hLND).toPrefunctor) ⋙q
      (presentedToStructGroupoidFunctor hInv hLND).toPrefunctor = StructGroupoid.of σ
    dsimp only [structGroupoidToPresentedFunctor, presentedToStructGroupoidFunctor]
    rw [StructGroupoid.lift_spec, PresentedGroupoid.lift_spec]
  rw [StructGroupoid.lift_unique σ (StructGroupoid.of σ) (StructGroupoid.sound_step σ) _ hid]
  exact (StructGroupoid.lift_unique σ (StructGroupoid.of σ) (StructGroupoid.sound_step σ)
    (𝟭 _) rfl).symm

theorem presentedToStructGroupoid_comp_structGroupoidToPresented (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    presentedToStructGroupoidFunctor hInv hLND ⋙ structGroupoidToPresentedFunctor hInv hLND =
      𝟭 (PresentedGroupoid (ybmStarRel hLND)) := by
  have hid : PresentedGroupoid.of (ybmStarRel hLND) ⋙q
      (presentedToStructGroupoidFunctor hInv hLND ⋙
        structGroupoidToPresentedFunctor hInv hLND).toPrefunctor =
      PresentedGroupoid.of (ybmStarRel hLND) := by
    change (PresentedGroupoid.of (ybmStarRel hLND) ⋙q
        (presentedToStructGroupoidFunctor hInv hLND).toPrefunctor) ⋙q
      (structGroupoidToPresentedFunctor hInv hLND).toPrefunctor =
      PresentedGroupoid.of (ybmStarRel hLND)
    dsimp only [presentedToStructGroupoidFunctor, structGroupoidToPresentedFunctor]
    rw [PresentedGroupoid.lift_spec, StructGroupoid.lift_spec]
  rw [PresentedGroupoid.lift_unique (PresentedGroupoid.of (ybmStarRel hLND))
    (fun _ _ _ _ h ↦ PresentedGroupoid.pathsLift_of_rel (ybmStarRel hLND) h) _ hid]
  exact (PresentedGroupoid.lift_unique (PresentedGroupoid.of (ybmStarRel hLND))
    (fun _ _ _ _ h ↦ PresentedGroupoid.pathsLift_of_rel (ybmStarRel hLND) h) (𝟭 _) rfl).symm

private lemma unit_nat_of_comp_eq {C : Type*} [Category C] {F : C ⥤ C} (hF : F = 𝟭 C)
    {X Y : C} (f : X ⟶ Y) (hX : X = F.obj X) (hY : Y = F.obj Y) :
    f ≫ eqToHom hY = eqToHom hX ≫ F.map f := by
  subst hF; simp

private lemma counit_nat_of_comp_eq {C : Type*} [Category C] {F : C ⥤ C} (hF : F = 𝟭 C)
    {X Y : C} (f : X ⟶ Y) (hX : F.obj X = X) (hY : F.obj Y = Y) :
    F.map f ≫ eqToHom hY = eqToHom hX ≫ f := by
  subst hF; simp

/-- Strict isomorphism of groupoids `StructGroupoid σ ≌ PresentedGroupoid (ybmStarRel hLND)`. -/
@[expose] noncomputable def structGroupoidEquivPresentedGroupoid (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    StructGroupoid σ ≌ PresentedGroupoid (ybmStarRel hLND) :=
  CategoryTheory.Equivalence.mk
    (structGroupoidToPresentedFunctor hInv hLND)
    (presentedToStructGroupoidFunctor hInv hLND)
    (NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun {X Y} f ↦ by
      simp only [Functor.id_map, Functor.comp_map]
      exact unit_nat_of_comp_eq
        (structGroupoidToPresented_comp_presentedToStructGroupoid hInv hLND) f rfl rfl)
    (NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun {X Y} f ↦ by
      simp only [Functor.comp_map, Functor.id_map]
      exact counit_nat_of_comp_eq
        (presentedToStructGroupoid_comp_structGroupoidToPresented hInv hLND) f rfl rfl)

/-- Strict isomorphism of groupoids
`StructGroupoid σ ≌ FreeGroupoid (CategoryTheory.Quotient (ybmStarRel hLND))`. -/
@[expose] noncomputable def structGroupoidEquivFreeGroupoidQuot (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    StructGroupoid σ ≌ FreeGroupoid (CategoryTheory.Quotient (ybmStarRel hLND)) :=
  CategoryTheory.Equivalence.mk
    (structGroupoidToPresentedFunctor hInv hLND ⋙
      PresentedGroupoid.toFreeGroupoidQuotient (ybmStarRel hLND))
    (PresentedGroupoid.ofFreeGroupoidQuotient (ybmStarRel hLND) ⋙
      presentedToStructGroupoidFunctor hInv hLND)
    (NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun {X Y} f ↦ by
      have hid : (structGroupoidToPresentedFunctor hInv hLND ⋙
          PresentedGroupoid.toFreeGroupoidQuotient (ybmStarRel hLND)) ⋙
          (PresentedGroupoid.ofFreeGroupoidQuotient (ybmStarRel hLND) ⋙
            presentedToStructGroupoidFunctor hInv hLND) = 𝟭 (StructGroupoid σ) := by
        rw [Functor.assoc, ← Functor.assoc (PresentedGroupoid.toFreeGroupoidQuotient _),
          PresentedGroupoid.toFreeGroupoidQuotient_comp_ofFreeGroupoidQuotient, Functor.id_comp,
          structGroupoidToPresented_comp_presentedToStructGroupoid]
      simp only [Functor.id_map, Functor.comp_map]
      exact unit_nat_of_comp_eq hid f rfl rfl)
    (NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun {X Y} f ↦ by
      have hid : (PresentedGroupoid.ofFreeGroupoidQuotient (ybmStarRel hLND) ⋙
          presentedToStructGroupoidFunctor hInv hLND) ⋙
          (structGroupoidToPresentedFunctor hInv hLND ⋙
            PresentedGroupoid.toFreeGroupoidQuotient (ybmStarRel hLND)) =
          𝟭 (FreeGroupoid (CategoryTheory.Quotient (ybmStarRel hLND))) := by
        rw [Functor.assoc, ← Functor.assoc (presentedToStructGroupoidFunctor _ _),
          presentedToStructGroupoid_comp_structGroupoidToPresented, Functor.id_comp,
          PresentedGroupoid.ofFreeGroupoidQuotient_comp_toFreeGroupoidQuotient]
      simp only [Functor.comp_map, Functor.id_map]
      exact counit_nat_of_comp_eq hid f rfl rfl)

/-- Functor `StructGroupoid σ ⥤ FreeGroupoid (StructCat σ)` factored through the homogeneous star
presentation `ybmStarRel hLND`. -/
@[expose] noncomputable def structGroupoidToEnvFunctor (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : StructGroupoid σ ⥤ FreeGroupoid (StructCat σ) :=
  structGroupoidToPresentedFunctor hInv hLND ⋙
    PresentedGroupoid.toFreeGroupoidQuotient (ybmStarRel hLND) ⋙
    FreeGroupoid.map (structCatEquivYBMQuot hInv hLND).inverse

/-- Functor `FreeGroupoid (StructCat σ) ⥤ StructGroupoid σ` factored through the homogeneous star
presentation `ybmStarRel hLND`. -/
@[expose] noncomputable def envToStructGroupoidFunctor (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : FreeGroupoid (StructCat σ) ⥤ StructGroupoid σ :=
  FreeGroupoid.map (structCatEquivYBMQuot hInv hLND).functor ⋙
    PresentedGroupoid.ofFreeGroupoidQuotient (ybmStarRel hLND) ⋙
    presentedToStructGroupoidFunctor hInv hLND

theorem structGroupoidToEnv_comp_envToStructGroupoid (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    structGroupoidToEnvFunctor hInv hLND ⋙ envToStructGroupoidFunctor hInv hLND =
      𝟭 (StructGroupoid σ) := by
  dsimp only [structGroupoidToEnvFunctor, envToStructGroupoidFunctor]
  rw [Functor.assoc, Functor.assoc, ← Functor.assoc (FreeGroupoid.map _), ← FreeGroupoid.map_comp,
    structCatEquivYBMQuot_inverse_comp_functor, FreeGroupoid.map_id, Functor.id_comp,
    ← Functor.assoc (PresentedGroupoid.toFreeGroupoidQuotient _),
    PresentedGroupoid.toFreeGroupoidQuotient_comp_ofFreeGroupoidQuotient, Functor.id_comp,
    structGroupoidToPresented_comp_presentedToStructGroupoid]

theorem envToStructGroupoid_comp_structGroupoidToEnv (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    envToStructGroupoidFunctor hInv hLND ⋙ structGroupoidToEnvFunctor hInv hLND =
      𝟭 (FreeGroupoid (StructCat σ)) := by
  dsimp only [structGroupoidToEnvFunctor, envToStructGroupoidFunctor]
  rw [Functor.assoc, Functor.assoc, ← Functor.assoc (presentedToStructGroupoidFunctor _ _),
    presentedToStructGroupoid_comp_structGroupoidToPresented, Functor.id_comp,
    ← Functor.assoc (PresentedGroupoid.ofFreeGroupoidQuotient _),
    PresentedGroupoid.ofFreeGroupoidQuotient_comp_toFreeGroupoidQuotient, Functor.id_comp,
    ← FreeGroupoid.map_comp, structCatEquivYBMQuot_functor_comp_inverse, FreeGroupoid.map_id]

/-- Proposition `lemma:Gsigma_is_Env`: strict isomorphism of groupoids between `StructGroupoid σ`
and the enveloping groupoid `FreeGroupoid (StructCat σ)`. -/
@[expose] noncomputable def structGroupoidEquivFreeGroupoidStructCat (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : StructGroupoid σ ≌ FreeGroupoid (StructCat σ) :=
  CategoryTheory.Equivalence.mk
    (structGroupoidToEnvFunctor hInv hLND)
    (envToStructGroupoidFunctor hInv hLND)
    (NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun {X Y} f ↦ by
      simp only [Functor.id_map, Functor.comp_map]
      exact unit_nat_of_comp_eq (structGroupoidToEnv_comp_envToStructGroupoid hInv hLND) f rfl rfl)
    (NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun {X Y} f ↦ by
      simp only [Functor.comp_map, Functor.id_map]
      exact counit_nat_of_comp_eq
        (envToStructGroupoid_comp_structGroupoidToEnv hInv hLND) f rfl rfl)

theorem structGroupoidEquivFreeGroupoidStructCat_functor_comp_inverse (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    (structGroupoidEquivFreeGroupoidStructCat hInv hLND).functor ⋙
      (structGroupoidEquivFreeGroupoidStructCat hInv hLND).inverse = 𝟭 (StructGroupoid σ) :=
  structGroupoidToEnv_comp_envToStructGroupoid hInv hLND

theorem structGroupoidEquivFreeGroupoidStructCat_inverse_comp_functor (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    (structGroupoidEquivFreeGroupoidStructCat hInv hLND).inverse ⋙
      (structGroupoidEquivFreeGroupoidStructCat hInv hLND).functor =
      𝟭 (FreeGroupoid (StructCat σ)) :=
  envToStructGroupoid_comp_structGroupoidToEnv hInv hLND

private lemma envToStructGroupoid_of (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) :
    CategoryTheory.FreeGroupoid.of (StructCat σ) ⋙ envToStructGroupoidFunctor hInv hLND =
      StructCat.toStructGroupoid σ := by
  apply StructCat.lift_unique
  refine Prefunctor.ext (fun _ ↦ rfl) fun a b x ↦ ?_
  have h1 : (CategoryTheory.FreeGroupoid.lift (PresentedGroupoid.ofQuotient (ybmStarRel hLND))).map
      ((FreeGroupoid.map (structCatEquivYBMQuot hInv hLND).functor).map
        (FreeGroupoid.homMk ((StructCat.of σ).map x))) =
      (PresentedGroupoid.ofQuotient (ybmStarRel hLND)).map
        ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map ((Paths.of V).map x)) :=
    (congrArg
        (CategoryTheory.FreeGroupoid.lift (PresentedGroupoid.ofQuotient (ybmStarRel hLND))).map
        (FreeGroupoid.map_map_homMk (structCatEquivYBMQuot hInv hLND).functor
          ((StructCat.of σ).map x))).trans
      ((FreeGroupoid.lift_map_homMk (PresentedGroupoid.ofQuotient (ybmStarRel hLND)) _).trans
        (congrArg (PresentedGroupoid.ofQuotient (ybmStarRel hLND)).map
          (structCatEquivYBMQuot_functor_map_of hInv hLND x)))
  have hspec : CategoryTheory.Quotient.functor (ybmStarRel hLND) ⋙
      PresentedGroupoid.ofQuotient (ybmStarRel hLND) =
      Paths.lift (PresentedGroupoid.of (ybmStarRel hLND)) :=
    CategoryTheory.Quotient.lift_spec (ybmStarRel hLND)
      (Paths.lift (PresentedGroupoid.of (ybmStarRel hLND)))
      (fun _ _ _ _ h ↦ PresentedGroupoid.pathsLift_of_rel (ybmStarRel hLND) h)
  have hof2 : (PresentedGroupoid.ofQuotient (ybmStarRel hLND)).map
      ((CategoryTheory.Quotient.functor (ybmStarRel hLND)).map ((Paths.of V).map x)) =
      (PresentedGroupoid.of (ybmStarRel hLND)).map x := by
    have hc := Functor.congr_hom hspec ((Paths.of V).map x)
    simp only [Functor.comp_map] at hc
    exact hc.trans (Paths.lift_toPath (PresentedGroupoid.of (ybmStarRel hLND)) x)
  change (presentedToStructGroupoidFunctor hInv hLND).map
      ((CategoryTheory.FreeGroupoid.lift (PresentedGroupoid.ofQuotient (ybmStarRel hLND))).map
        ((FreeGroupoid.map (structCatEquivYBMQuot hInv hLND).functor).map
          (FreeGroupoid.homMk ((StructCat.of σ).map x)))) = (StructGroupoid.of σ).map x
  rw [h1, hof2]
  have hpr := Prefunctor.congr_hom
    (PresentedGroupoid.lift_spec (StructGroupoid.of σ)
      (fun _ _ _ _ h ↦ structGroupoid_respects_ybmStarRel hInv hLND h)) x
  exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).symm.trans (heq_of_eq hpr))

private lemma structGroupoidToEnv_of (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) :
    StructGroupoid.of σ ⋙q (structGroupoidToEnvFunctor hInv hLND).toPrefunctor =
      StructCat.of σ ⋙q (CategoryTheory.FreeGroupoid.of (StructCat σ)).toPrefunctor := by
  have hinv : CategoryTheory.FreeGroupoid.of (StructCat σ) =
      StructCat.toStructGroupoid σ ⋙ structGroupoidToEnvFunctor hInv hLND := by
    rw [← envToStructGroupoid_of hInv hLND, Functor.assoc,
      envToStructGroupoid_comp_structGroupoidToEnv, Functor.comp_id]
  calc StructGroupoid.of σ ⋙q (structGroupoidToEnvFunctor hInv hLND).toPrefunctor
      = (StructCat.of σ ⋙q (StructCat.toStructGroupoid σ).toPrefunctor) ⋙q
          (structGroupoidToEnvFunctor hInv hLND).toPrefunctor := by
        rw [StructCat.toStructGroupoid_spec σ]
    _ = StructCat.of σ ⋙q
          (StructCat.toStructGroupoid σ ⋙ structGroupoidToEnvFunctor hInv hLND).toPrefunctor := rfl
    _ = StructCat.of σ ⋙q (CategoryTheory.FreeGroupoid.of (StructCat σ)).toPrefunctor := by
        rw [← hinv]

/-- Consequence of `prop:is-Ore` and `lemma:Gsigma_is_Env`: `StructCat σ` embeds faithfully
into `StructGroupoid σ` via `StructCat.toStructGroupoid σ`. -/
theorem faithful_toStructGroupoid (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) : (StructCat.toStructGroupoid σ).Faithful := by
  have := faithful_freeGroupoid_of_structCat hYBM hInv hND
  rw [← envToStructGroupoid_of hInv hND.1]
  have : ((structGroupoidEquivFreeGroupoidStructCat hInv hND.1).symm.functor).Faithful :=
    inferInstance
  change (CategoryTheory.FreeGroupoid.of (StructCat σ) ⋙
    (structGroupoidEquivFreeGroupoidStructCat hInv hND.1).symm.functor).Faithful
  infer_instance

end EnvelopingGroupoid

/-! ### Section 4: Naturality of the Enveloping Groupoid Equivalence -/

section Naturality

variable {V : Type u} {Q₁ : Quiver.{v} V} {Q₂ : Quiver.{v'} V}

/-- Naturality of `StructGroupoid σ ⥤ FreeGroupoid (StructCat σ)` under intertwining morphisms. -/
theorem structGroupoidEquivFreeGroupoidStructCat_naturality_functor
    {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)}
    (hInv₁ : @IsInvolutive V Q₁ σ₁) (hLND₁ : @IsLeftNondegenerate V Q₁ σ₁)
    (hInv₂ : @IsInvolutive V Q₂ σ₂) (hLND₂ : @IsLeftNondegenerate V Q₂ σ₂)
    {f : FixedHom Q₁ Q₂} (hf : IsIntertwining σ₁ σ₂ f) :
    StructGroupoid.map hf ⋙
        (@structGroupoidEquivFreeGroupoidStructCat V Q₂ σ₂ hInv₂ hLND₂).functor =
      (@structGroupoidEquivFreeGroupoidStructCat V Q₁ σ₁ hInv₁ hLND₁).functor ⋙
        FreeGroupoid.map (StructCat.map hf) := by
  let _ : Quiver.{v} V := Q₁
  let F : @StructCat V Q₁ σ₁ ⥤ FreeGroupoid (@StructCat V Q₂ σ₂) :=
    StructCat.map hf ⋙ CategoryTheory.FreeGroupoid.of (@StructCat V Q₂ σ₂)
  let ψ : V ⥤q FreeGroupoid (@StructCat V Q₂ σ₂) :=
    @StructCat.of V Q₁ σ₁ ⋙q F.toPrefunctor
  have hψ : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : b ⟶ c),
      ψ.map x ≫ ψ.map y = ψ.map (lAct σ₁ x y) ≫ ψ.map (rAct σ₁ x y) := by
    intro a b c x y
    change F.map ((@StructCat.of V Q₁ σ₁).map x) ≫ F.map ((@StructCat.of V Q₁ σ₁).map y) =
      F.map ((@StructCat.of V Q₁ σ₁).map (lAct σ₁ x y)) ≫
        F.map ((@StructCat.of V Q₁ σ₁).map (rAct σ₁ x y))
    rw [← F.map_comp, ← F.map_comp, @StructCat.sound_step V Q₁ σ₁ a b c x y]
  have hL : @StructGroupoid.of V Q₁ σ₁ ⋙q
      (StructGroupoid.map hf ⋙
        (@structGroupoidEquivFreeGroupoidStructCat V Q₂ σ₂ hInv₂ hLND₂).functor).toPrefunctor =
      ψ := by
    change (@Prefunctor.comp V Q₁ (@StructGroupoid V Q₁ σ₁) _ (@StructGroupoid V Q₂ σ₂) _
        (@StructGroupoid.of V Q₁ σ₁) (StructGroupoid.map hf).toPrefunctor) ⋙q
      (@structGroupoidToEnvFunctor V Q₂ σ₂ hInv₂ hLND₂).toPrefunctor = ψ
    rw [StructGroupoid.map_spec hf]
    change @Prefunctor.comp V Q₁ V Q₂ (FreeGroupoid (@StructCat V Q₂ σ₂)) _ f.toPrefunctor
      (@Prefunctor.comp V Q₂ (@StructGroupoid V Q₂ σ₂) _ (FreeGroupoid (@StructCat V Q₂ σ₂)) _
        (@StructGroupoid.of V Q₂ σ₂)
        (@structGroupoidToEnvFunctor V Q₂ σ₂ hInv₂ hLND₂).toPrefunctor) = ψ
    rw [@structGroupoidToEnv_of V Q₂ σ₂ hInv₂ hLND₂]
    change (@Prefunctor.comp V Q₁ V Q₂ (@StructCat V Q₂ σ₂) _ f.toPrefunctor
        (@StructCat.of V Q₂ σ₂)) ⋙q
      (CategoryTheory.FreeGroupoid.of (@StructCat V Q₂ σ₂)).toPrefunctor = ψ
    rw [← StructCat.map_spec hf]
    rfl
  have hR : @StructGroupoid.of V Q₁ σ₁ ⋙q
      ((@structGroupoidEquivFreeGroupoidStructCat V Q₁ σ₁ hInv₁ hLND₁).functor ⋙
        FreeGroupoid.map (StructCat.map hf)).toPrefunctor = ψ := by
    change (@StructGroupoid.of V Q₁ σ₁ ⋙q
        (@structGroupoidToEnvFunctor V Q₁ σ₁ hInv₁ hLND₁).toPrefunctor) ⋙q
      (FreeGroupoid.map (StructCat.map hf)).toPrefunctor = ψ
    rw [@structGroupoidToEnv_of V Q₁ σ₁ hInv₁ hLND₁]
    change @StructCat.of V Q₁ σ₁ ⋙q
      (CategoryTheory.FreeGroupoid.of (@StructCat V Q₁ σ₁) ⋙
        FreeGroupoid.map (StructCat.map hf)).toPrefunctor = ψ
    rw [FreeGroupoid.of_comp_map]
  rw [@StructGroupoid.lift_unique V Q₁ σ₁ _ _ ψ hψ _ hL,
    @StructGroupoid.lift_unique V Q₁ σ₁ _ _ ψ hψ _ hR]

/-- Naturality of the inverse equivalence `FreeGroupoid (StructCat σ) ⥤ StructGroupoid σ`
under intertwining morphisms (corresponding to the square with `Φ_σ` in Section 5.5). -/
theorem structGroupoidEquivFreeGroupoidStructCat_naturality_inverse
    {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)}
    (hInv₁ : @IsInvolutive V Q₁ σ₁) (hLND₁ : @IsLeftNondegenerate V Q₁ σ₁)
    (hInv₂ : @IsInvolutive V Q₂ σ₂) (hLND₂ : @IsLeftNondegenerate V Q₂ σ₂)
    {f : FixedHom Q₁ Q₂} (hf : IsIntertwining σ₁ σ₂ f) :
    FreeGroupoid.map (StructCat.map hf) ⋙
        (@structGroupoidEquivFreeGroupoidStructCat V Q₂ σ₂ hInv₂ hLND₂).inverse =
      (@structGroupoidEquivFreeGroupoidStructCat V Q₁ σ₁ hInv₁ hLND₁).inverse ⋙
        StructGroupoid.map hf := by
  let _ : Quiver.{v} V := Q₁
  apply FreeGroupoid.lift_unique'
  change CategoryTheory.FreeGroupoid.of (@StructCat V Q₁ σ₁) ⋙
      FreeGroupoid.map (StructCat.map hf) ⋙
        @envToStructGroupoidFunctor V Q₂ σ₂ hInv₂ hLND₂ =
    CategoryTheory.FreeGroupoid.of (@StructCat V Q₁ σ₁) ⋙
      @envToStructGroupoidFunctor V Q₁ σ₁ hInv₁ hLND₁ ⋙ StructGroupoid.map hf
  rw [← Functor.assoc, FreeGroupoid.of_comp_map, Functor.assoc,
    ← Functor.assoc (CategoryTheory.FreeGroupoid.of (@StructCat V Q₁ σ₁)),
    @envToStructGroupoid_of V Q₂ σ₂ hInv₂ hLND₂,
    @envToStructGroupoid_of V Q₁ σ₁ hInv₁ hLND₁]
  let ψ : V ⥤q @StructGroupoid V Q₂ σ₂ :=
    @Prefunctor.comp V Q₁ V Q₂ (@StructGroupoid V Q₂ σ₂) _ f.toPrefunctor
      (@StructGroupoid.of V Q₂ σ₂)
  have hψ : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : b ⟶ c),
      ψ.map x ≫ ψ.map y = ψ.map (lAct σ₁ x y) ≫ ψ.map (rAct σ₁ x y) := by
    intro a b c x y
    change @Prefunctor.map V Q₂ (@StructGroupoid V Q₂ σ₂) _ (@StructGroupoid.of V Q₂ σ₂) _ _ (f x) ≫
        @Prefunctor.map V Q₂ (@StructGroupoid V Q₂ σ₂) _
          (@StructGroupoid.of V Q₂ σ₂) _ _ (f y) =
      @Prefunctor.map V Q₂ (@StructGroupoid V Q₂ σ₂) _
          (@StructGroupoid.of V Q₂ σ₂) _ _ (f (lAct σ₁ x y)) ≫
        @Prefunctor.map V Q₂ (@StructGroupoid V Q₂ σ₂) _
          (@StructGroupoid.of V Q₂ σ₂) _ _ (f (rAct σ₁ x y))
    have hcong : ∀ {a c m₁ m₂ : V} {u₁ : @Quiver.Hom V Q₂ a m₁} {v₁ : @Quiver.Hom V Q₂ m₁ c}
        {u₂ : @Quiver.Hom V Q₂ a m₂} {v₂ : @Quiver.Hom V Q₂ m₂ c},
        (⟨m₁, u₁, v₁⟩ : TensorHom Q₂ Q₂ a c) = ⟨m₂, u₂, v₂⟩ →
        @Prefunctor.map V Q₂ (@StructGroupoid V Q₂ σ₂) _
            (@StructGroupoid.of V Q₂ σ₂) _ _ u₁ ≫
          @Prefunctor.map V Q₂ (@StructGroupoid V Q₂ σ₂) _
            (@StructGroupoid.of V Q₂ σ₂) _ _ v₁ =
        @Prefunctor.map V Q₂ (@StructGroupoid V Q₂ σ₂) _
            (@StructGroupoid.of V Q₂ σ₂) _ _ u₂ ≫
          @Prefunctor.map V Q₂ (@StructGroupoid V Q₂ σ₂) _
            (@StructGroupoid.of V Q₂ σ₂) _ _ v₂ := by
      intro _ _ _ _ _ _ _ _ h; cases h; rfl
    have heq := hcong (FixedHom.ext_iff'.mp hf ⟨_, x, y⟩)
    exact (@StructGroupoid.sound_step V Q₂ σ₂ _ _ _ (f x) (f y)).trans heq.symm
  have hL : @StructCat.of V Q₁ σ₁ ⋙q
      (StructCat.map hf ⋙ @StructCat.toStructGroupoid V Q₂ σ₂).toPrefunctor = ψ := by
    change (@StructCat.of V Q₁ σ₁ ⋙q (StructCat.map hf).toPrefunctor) ⋙q
      (@StructCat.toStructGroupoid V Q₂ σ₂).toPrefunctor = ψ
    rw [StructCat.map_spec hf]
    change @Prefunctor.comp V Q₁ V Q₂ (@StructGroupoid V Q₂ σ₂) _ f.toPrefunctor
      (@Prefunctor.comp V Q₂ (@StructCat V Q₂ σ₂) _ (@StructGroupoid V Q₂ σ₂) _
        (@StructCat.of V Q₂ σ₂) (@StructCat.toStructGroupoid V Q₂ σ₂).toPrefunctor) = ψ
    rw [@StructCat.toStructGroupoid_spec V Q₂ σ₂]
  have hR : @StructCat.of V Q₁ σ₁ ⋙q
      (@StructCat.toStructGroupoid V Q₁ σ₁ ⋙ StructGroupoid.map hf).toPrefunctor = ψ := by
    change (@StructCat.of V Q₁ σ₁ ⋙q (@StructCat.toStructGroupoid V Q₁ σ₁).toPrefunctor) ⋙q
      (StructGroupoid.map hf).toPrefunctor = ψ
    rw [@StructCat.toStructGroupoid_spec V Q₁ σ₁, StructGroupoid.map_spec hf]
  rw [@StructCat.lift_unique V Q₁ σ₁ _ _ ψ hψ _ hL,
    @StructCat.lift_unique V Q₁ σ₁ _ _ ψ hψ _ hR]

end Naturality

end Papers.arxiv_2503_10327
