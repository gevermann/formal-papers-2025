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

public import Papers.arxiv_2503_10327.BraidedQuiver
public import PaperLib.CategoryTheory.Garside.StructureCategoryGarside
public import PaperLib.CategoryTheory.Garside.RCCalculus

/-!
# Weak RC-, Co-RC-, and RLC-Systems and Unit Completions of Yang--Baxter Maps

Formalization of Sections 5.1 and 5.2 (up to the unit completion remark) of Davide Ferri and
Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang--Baxter maps*
(`arXiv:2503.10327`): the weak RC-, weak co-RC-, and weak RLC-systems induced by involutive
non-degenerate quiver-theoretic Yang--Baxter maps, and the unit completion together with its
non-realizability by a left-non-degenerate YBM on nonempty quivers. All declarations live inside
`namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Weak RC-system (`star`)**: `ybmStarTotal`, `ybmStarTotalEquiv`, `ybmStar`,
  `ybmStarTotal_symm_rAct`, `ybmStarTotal_symm_rAct_total`, `ybmStarTotal_target_eq`,
  `isWeakRC_ybmStar`, `isLeftNondegenerateWeakRC_ybmStar`, `isSomeOnDistinct_ybmStar`.
* **Weak co-RC-system (`bullet`) and RLC-system (`lstar`)**: `ybmBulletTotal`,
  `ybmBulletTotalEquiv`, `ybmBullet`, `ybmBulletTotal_symm_lAct`, `ybmBulletTotal_symm_lAct_total`,
  `ybmBulletTotal_source_eq`, `isWeakCoRC_ybmBullet`, `isLeftNondegenerateWeakCoRC_ybmBullet`,
  `isSomeOnDistinctCo_ybmBullet`, `ybmLStar`, `isWeakLC_ybmLStar`, `isWeakRLC_ybmStar_ybmLStar`.
* **Unit completion**: `unitCompletion_isWeakRC_ybmStar`, `unitCompletion_isUnitalWeakRC_ybmStar`,
  `unitCompletion_hasUnitFreeStarCond_ybmStar`, `unitCompletion_star_orig_ne_unit`,
  `isEmpty_total_of_ybmStar_unitCompletion`, `unitCompletion_isUnit_of_ybmStar_unitCompletion`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`):
  - `\label{subsection:YBMandRC}`
  - `\label{prop:braided_quivers_are_wRCs}`, `\label{fig:cube-for-star}`
    (`ybmStar`, `ybmStarTotal_symm_rAct`, `isWeakRC_ybmStar`, `isLeftNondegenerateWeakRC_ybmStar`,
    `isSomeOnDistinct_ybmStar`)
  - `\label{prop:braided_quivers_are_w_co-RCs}`, `\label{fig:co-cube}`
    (`ybmBullet`, `ybmBulletTotal_symm_lAct`, `isWeakCoRC_ybmBullet`,
    `isLeftNondegenerateWeakCoRC_ybmBullet`, `isSomeOnDistinctCo_ybmBullet`)
  - `\label{prop:weakRLCsystem}` (`ybmLStar`, `isWeakLC_ybmLStar`, `isWeakRLC_ybmStar_ybmLStar`)
  - `\label{rem:Ahat-satisfies-add-cond}` (`unitCompletion_hasUnitFreeStarCond_ybmStar`,
    `unitCompletion_star_orig_ne_unit`, `isEmpty_total_of_ybmStar_unitCompletion`,
    `unitCompletion_isUnit_of_ybmStar_unitCompletion`).

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver

/-! ### 1. Weak RC-, Co-RC-, and RLC-Systems from YBMs -/

section WeakSystems

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

/-! #### 1.1 Star operation and weak RC-system -/

/-- Total star operation `x ⋆ y := (x ⇀ -)⁻¹(y)` induced by a left-non-degenerate map `σ`. -/
noncomputable def ybmStarTotal (hLND : IsLeftNondegenerate σ) ⦃a b c : V⦄
    (x : a ⟶ b) (y : a ⟶ c) : Quiver.Star b :=
  (leftActEquiv hLND x).symm ⟨c, y⟩

theorem ybmStarTotal_def (hLND : IsLeftNondegenerate σ) {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    ybmStarTotal hLND x y = (leftActEquiv hLND x).symm ⟨c, y⟩ := by rfl

/-- Star bijection `Quiver.Star a ≃ Quiver.Star b` given by `y ↦ x ⋆ y`. -/
noncomputable def ybmStarTotalEquiv (hLND : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b) :
    Quiver.Star a ≃ Quiver.Star b :=
  (leftActEquiv hLND x).symm

theorem ybmStarTotalEquiv_def (hLND : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b) :
    ybmStarTotalEquiv hLND x = (leftActEquiv hLND x).symm := by rfl

@[simp, grind =] theorem ybmStarTotalEquiv_apply (hLND : IsLeftNondegenerate σ) {a b c : V}
    (x : a ⟶ b) (y : a ⟶ c) : ybmStarTotalEquiv hLND x ⟨c, y⟩ = ybmStarTotal hLND x y := by rfl

/-- Defining cancellation `x ⇀ (x ⋆ y) = y` in `Quiver.Star a`. -/
@[simp] theorem lAct_ybmStarTotal (hLND : IsLeftNondegenerate σ) {a b c : V}
    (x : a ⟶ b) (y : a ⟶ c) : leftActMap σ x (ybmStarTotal hLND x y) = ⟨c, y⟩ :=
  leftActMap_leftActEquiv_symm hLND x ⟨c, y⟩

/-- The intermediate vertex of `x` and `x ⋆ y` is the target `c` of `y`. -/
theorem midVertex_ybmStarTotal (hLND : IsLeftNondegenerate σ) {a b c : V}
    (x : a ⟶ b) (y : a ⟶ c) : midVertex σ x (ybmStarTotal hLND x y).2 = c :=
  congrArg Sigma.fst (lAct_ybmStarTotal hLND x y)

/-- Left inverse law `x ⋆ (x ⇀ z) = z` in `Quiver.Star b`. -/
@[simp] theorem ybmStarTotal_lAct (hLND : IsLeftNondegenerate σ) {a b c : V}
    (x : a ⟶ b) (z : b ⟶ c) : ybmStarTotal hLND x (lAct σ x z) = ⟨c, z⟩ :=
  leftActEquiv_symm_leftActMap hLND x ⟨c, z⟩

/-- Characterization `x ⋆ y = s ↔ x ⇀ s = y`. -/
theorem ybmStarTotal_eq_iff (hLND : IsLeftNondegenerate σ) {a b c : V}
    (x : a ⟶ b) (y : a ⟶ c) (s : Quiver.Star b) :
    ybmStarTotal hLND x y = s ↔ leftActMap σ x s = ⟨c, y⟩ :=
  ((leftActEquiv hLND x).symm_apply_eq).trans eq_comm

/-- Injectivity of `ybmStarTotal hLND x` in its second argument. -/
theorem ybmStarTotal_inj (hLND : IsLeftNondegenerate σ) {a b c₁ c₂ : V} (x : a ⟶ b)
    {y₁ : a ⟶ c₁} {y₂ : a ⟶ c₂} (h : ybmStarTotal hLND x y₁ = ybmStarTotal hLND x y₂) :
    Quiver.Star.mk y₁ = Quiver.Star.mk y₂ :=
  (leftActEquiv hLND x).symm.injective h

/-- Partial star operation `ybmStar hLND` packaging `ybmStarTotal hLND` into `Option`. -/
noncomputable def ybmStar (hLND : IsLeftNondegenerate σ) :
    ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b) :=
  fun _ _ _ x y ↦ some (ybmStarTotal hLND x y)

theorem ybmStar_def (hLND : IsLeftNondegenerate σ) :
    ybmStar hLND = fun _ _ _ x y ↦ some (ybmStarTotal hLND x y) := by rfl

@[simp, grind =] theorem ybmStar_apply (hLND : IsLeftNondegenerate σ) {a b c : V}
    (x : a ⟶ b) (y : a ⟶ c) : ybmStar hLND x y = some (ybmStarTotal hLND x y) := by rfl

private lemma leftActMap_homOfEq {a m c d : V} {f : a ⟶ m} {y : a ⟶ c}
    (h : (⟨m, f⟩ : Quiver.Star a) = ⟨c, y⟩) (hm : m = c) (g : m ⟶ d) :
    leftActMap σ y ⟨d, Quiver.homOfEq g hm rfl⟩ = leftActMap σ f ⟨d, g⟩ := by cases h; rfl

private lemma total_mk_homOfEq_left {a₁ a₂ b : V} (f : a₁ ⟶ b) (h : a₁ = a₂) :
    (Quiver.Total.mk a₂ b (Quiver.homOfEq f h rfl) : Quiver.Total V) =
      Quiver.Total.mk a₁ b f := by cases h; rfl

/-- Involutive component identity `(x ⇀ z) ⋆ x = x ↼ z`. -/
theorem ybmStarTotal_lAct_symm (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {a b c : V} (x : a ⟶ b) (z : b ⟶ c) :
    ybmStarTotal hLND (lAct σ x z) x = ⟨c, rAct σ x z⟩ := by
  rw [ybmStarTotal_eq_iff]; exact ((isInvolutive_iff_components σ).mp hInv x z).1

/-- Symmetry identity `y ⋆ x = x ↼ (x ⋆ y)` in `Quiver.Star c` for involutive left-non-degenerate
maps. -/
theorem ybmStarTotal_symm_rAct (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    ybmStarTotal hLND y x =
      ⟨(ybmStarTotal hLND x y).1,
        Quiver.homOfEq (rAct σ x (ybmStarTotal hLND x y).2)
          (midVertex_ybmStarTotal hLND x y) rfl⟩ := by
  rw [ybmStarTotal_eq_iff, leftActMap_homOfEq (lAct_ybmStarTotal hLND x y)]
  exact ((isInvolutive_iff_components σ).mp hInv x (ybmStarTotal hLND x y).2).1

/-- Total-arrow form of the symmetry identity `y ⋆ x = x ↼ (x ⋆ y)`. -/
theorem ybmStarTotal_symm_rAct_total (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    (Quiver.Total.mk c (ybmStarTotal hLND y x).1 (ybmStarTotal hLND y x).2 : Quiver.Total V) =
      Quiver.Total.mk (midVertex σ x (ybmStarTotal hLND x y).2) (ybmStarTotal hLND x y).1
        (rAct σ x (ybmStarTotal hLND x y).2) := by
  rw [ybmStarTotal_symm_rAct hInv hLND x y]
  exact total_mk_homOfEq_left _ _

/-- Target matching: `x ⋆ y` and `y ⋆ x` share the same target vertex. -/
theorem ybmStarTotal_target_eq (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    (ybmStarTotal hLND x y).1 = (ybmStarTotal hLND y x).1 :=
  (congrArg Sigma.fst (ybmStarTotal_symm_rAct hInv hLND x y)).symm

private lemma total_eq_to_star {a b₁ b₂ : V} {f₁ : a ⟶ b₁} {f₂ : a ⟶ b₂}
    (h : (Quiver.Total.mk a b₁ f₁ : Quiver.Total V) = Quiver.Total.mk a b₂ f₂) :
    (⟨b₁, f₁⟩ : Quiver.Star a) = ⟨b₂, f₂⟩ := by
  obtain ⟨_, hb, hf⟩ := Quiver.Total.ext_iff.mp h; dsimp at hb hf; subst hb; rw [eq_of_heq hf]

private lemma ybmStarTotal_rc_law_param (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a c v₁ v₂ : V} (α : a ⟶ c) (β : c ⟶ v₁) (γ : v₁ ⟶ v₂) :
    let x := lAct σ α (lAct σ β γ)
    let z := lAct σ α β
    let xy := ybmStarTotal hLND x α
    let xz := ybmStarTotal hLND x z
    let yx := ybmStarTotal hLND α x
    let yz := ybmStarTotal hLND α z
    (Quiver.Total.mk xy.1 (ybmStarTotal hLND xy.2 xz.2).1 (ybmStarTotal hLND xy.2 xz.2).2 :
        Quiver.Total V) =
      Quiver.Total.mk yx.1 (ybmStarTotal hLND yx.2 yz.2).1 (ybmStarTotal hLND yx.2 yz.2).2 := by
  intro x z xy xz yx yz
  have hyz : yz = ⟨v₁, β⟩ := ybmStarTotal_lAct hLND α β
  have hyx : yx = ⟨midVertex σ β γ, lAct σ β γ⟩ := ybmStarTotal_lAct hLND α (lAct σ β γ)
  have hxy : xy = ⟨midVertex σ β γ, rAct σ α (lAct σ β γ)⟩ :=
    ybmStarTotal_lAct_symm hInv hLND α (lAct σ β γ)
  have hyb := (isYangBaxterMap_iff_components σ).mp hYBM α β γ
  have hzx : ybmStarTotal hLND z x = ⟨midVertex σ (rAct σ α β) γ, lAct σ (rAct σ α β) γ⟩ :=
    (ybmStarTotal_eq_iff hLND z x _).mpr hyb.1
  have hxz_rAct : (Quiver.Total.mk _ xz.1 xz.2 : Quiver.Total V) =
      Quiver.Total.mk _ _ (rAct σ z (lAct σ (rAct σ α β) γ)) := by
    have h1 := ybmStarTotal_symm_rAct_total hInv hLND z x
    have h2 : ∀ (s : Quiver.Star (midVertex σ α β)), s = ⟨_, lAct σ (rAct σ α β) γ⟩ →
        (Quiver.Total.mk (midVertex σ z s.2) s.1 (rAct σ z s.2) : Quiver.Total V) =
          Quiver.Total.mk _ _ (rAct σ z (lAct σ (rAct σ α β) γ)) := by rintro _ rfl; rfl
    exact h1.trans (h2 _ hzx)
  have hxz : xz = leftActMap σ (rAct σ α (lAct σ β γ)) ⟨v₂, rAct σ β γ⟩ :=
    total_eq_to_star (hxz_rAct.trans hyb.2.1)
  have hlhs : (Quiver.Total.mk xy.1 (ybmStarTotal hLND xy.2 xz.2).1
      (ybmStarTotal hLND xy.2 xz.2).2 : Quiver.Total V) =
      Quiver.Total.mk (midVertex σ β γ) v₂ (rAct σ β γ) := by
    have hcast : ∀ (u w : Quiver.Star (midVertex σ α (lAct σ β γ))),
        u = ⟨midVertex σ β γ, rAct σ α (lAct σ β γ)⟩ →
        w = leftActMap σ (rAct σ α (lAct σ β γ)) ⟨v₂, rAct σ β γ⟩ →
        (Quiver.Total.mk u.1 (ybmStarTotal hLND u.2 w.2).1
          (ybmStarTotal hLND u.2 w.2).2 : Quiver.Total V) =
          Quiver.Total.mk (midVertex σ β γ) v₂ (rAct σ β γ) := by
      rintro _ _ rfl rfl; dsimp only [leftActMap_apply]; rw [ybmStarTotal_lAct]
    exact hcast xy xz hxy hxz
  have hrhs : (Quiver.Total.mk yx.1 (ybmStarTotal hLND yx.2 yz.2).1
      (ybmStarTotal hLND yx.2 yz.2).2 : Quiver.Total V) =
      Quiver.Total.mk (midVertex σ β γ) v₂ (rAct σ β γ) := by
    have hcast : ∀ (u v : Quiver.Star c), u = ⟨midVertex σ β γ, lAct σ β γ⟩ → v = ⟨v₁, β⟩ →
        (Quiver.Total.mk u.1 (ybmStarTotal hLND u.2 v.2).1
          (ybmStarTotal hLND u.2 v.2).2 : Quiver.Total V) =
          Quiver.Total.mk (midVertex σ β γ) v₂ (rAct σ β γ) := by
      rintro _ _ rfl rfl; rw [ybmStarTotal_lAct_symm hInv hLND β γ]
    exact hcast yx yz hyx hyz
  exact hlhs.trans hrhs.symm

/-- An involutive left-non-degenerate YBM induces a weak RC-system via `ybmStar`. -/
theorem isWeakRC_ybmStar (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : IsWeakRC (ybmStar hLND) where
  symm _ _ _ _ _ := Iff.rfl
  target_eq _ _ _ x y _ _ hxy hyx := by
    cases Option.some.inj hxy; cases Option.some.inj hyx
    exact ybmStarTotal_target_eq hInv hLND x y
  rc_law a b c d x y z xy xz lhs hxy hxz hlhs := by
    cases Option.some.inj hxy; cases Option.some.inj hxz; cases Option.some.inj hlhs
    refine ⟨ybmStarTotal hLND y z, ybmStarTotal hLND y x,
      ybmStarTotal hLND (ybmStarTotal hLND y x).2 (ybmStarTotal hLND y z).2, rfl, rfl, rfl, ?_⟩
    rcases hβ : ybmStarTotal hLND y z with ⟨v₁, β⟩
    have hz_eq : (⟨d, z⟩ : Quiver.Star a) = ⟨midVertex σ y β, lAct σ y β⟩ := by
      rw [← leftActMap_apply, ← hβ, lAct_ybmStarTotal]
    rcases hγ : ybmStarTotal hLND β (ybmStarTotal hLND y x).2 with ⟨v₂, γ⟩
    have hyx_eq : ybmStarTotal hLND y x = ⟨midVertex σ β γ, lAct σ β γ⟩ := by
      rw [← leftActMap_apply, ← hγ, lAct_ybmStarTotal]
    have hx_eq : (⟨b, x⟩ : Quiver.Star a) =
        ⟨midVertex σ y (lAct σ β γ), lAct σ y (lAct σ β γ)⟩ := by
      rw [← leftActMap_apply, ← hyx_eq, lAct_ybmStarTotal]
    cases hz_eq; cases hx_eq
    have hparam := ybmStarTotal_rc_law_param hYBM hInv hLND y β γ
    dsimp only at hparam
    have hyz : ybmStarTotal hLND y (lAct σ y β) = ⟨v₁, β⟩ := ybmStarTotal_lAct hLND y β
    have hcast : ∀ (u : Quiver.Star c), u = ybmStarTotal hLND y (lAct σ y β) →
        (Quiver.Total.mk (ybmStarTotal hLND y (lAct σ y (lAct σ β γ))).1
          (ybmStarTotal hLND (ybmStarTotal hLND y (lAct σ y (lAct σ β γ))).2 u.2).1
          (ybmStarTotal hLND (ybmStarTotal hLND y (lAct σ y (lAct σ β γ))).2 u.2).2 :
            Quiver.Total V) =
        Quiver.Total.mk (ybmStarTotal hLND y (lAct σ y (lAct σ β γ))).1
          (ybmStarTotal hLND (ybmStarTotal hLND y (lAct σ y (lAct σ β γ))).2
            (ybmStarTotal hLND y (lAct σ y β)).2).1
          (ybmStarTotal hLND (ybmStarTotal hLND y (lAct σ y (lAct σ β γ))).2
            (ybmStarTotal hLND y (lAct σ y β)).2).2 := by
      rintro _ rfl; rfl
    exact hparam.trans (hcast ⟨v₁, β⟩ hyz.symm).symm

/-- `ybmStar hLND` is a left-non-degenerate weak RC operation. -/
theorem isLeftNondegenerateWeakRC_ybmStar (hLND : IsLeftNondegenerate σ) :
    IsLeftNondegenerateWeakRC (ybmStar hLND) where
  bijective_leftAct _ _ x :=
    ⟨ybmStarTotalEquiv hLND x, (ybmStarTotalEquiv hLND x).bijective, fun _ ↦ rfl⟩

/-- `ybmStar hLND` is defined on every pair of distinct co-initial arrows. -/
theorem isSomeOnDistinct_ybmStar (hLND : IsLeftNondegenerate σ) :
    IsSomeOnDistinct (ybmStar hLND) :=
  (isSomeOnDistinct_iff (ybmStar hLND)).mpr fun _ _ _ _ _ _ ↦ rfl

/-! #### 1.2 Bullet operation and weak co-RC-system -/

/-- Total bullet operation `x • y := (- ↼ x)⁻¹(y)` induced by a right-non-degenerate map `σ`. -/
noncomputable def ybmBulletTotal (hRND : IsRightNondegenerate σ) ⦃a b c : V⦄
    (x : a ⟶ c) (y : b ⟶ c) : Quiver.Costar a :=
  (rightActEquiv hRND x).symm ⟨b, y⟩

theorem ybmBulletTotal_def (hRND : IsRightNondegenerate σ) {a b c : V}
    (x : a ⟶ c) (y : b ⟶ c) : ybmBulletTotal hRND x y = (rightActEquiv hRND x).symm ⟨b, y⟩ := by
  rfl

/-- Costar bijection `Quiver.Costar c ≃ Quiver.Costar a` given by `y ↦ x • y`. -/
noncomputable def ybmBulletTotalEquiv (hRND : IsRightNondegenerate σ) {a c : V} (x : a ⟶ c) :
    Quiver.Costar c ≃ Quiver.Costar a :=
  (rightActEquiv hRND x).symm

theorem ybmBulletTotalEquiv_def (hRND : IsRightNondegenerate σ) {a c : V} (x : a ⟶ c) :
    ybmBulletTotalEquiv hRND x = (rightActEquiv hRND x).symm := by rfl

@[simp, grind =] theorem ybmBulletTotalEquiv_apply (hRND : IsRightNondegenerate σ) {a b c : V}
    (x : a ⟶ c) (y : b ⟶ c) : ybmBulletTotalEquiv hRND x ⟨b, y⟩ = ybmBulletTotal hRND x y := by
  rfl

/-- Defining cancellation `(x • y) ↼ x = y` in `Quiver.Costar c`. -/
@[simp] theorem rAct_ybmBulletTotal (hRND : IsRightNondegenerate σ) {a b c : V}
    (x : a ⟶ c) (y : b ⟶ c) : rightActMap σ x (ybmBulletTotal hRND x y) = ⟨b, y⟩ :=
  rightActMap_rightActEquiv_symm hRND x ⟨b, y⟩

/-- The intermediate vertex of `x • y` and `x` is the source `b` of `y`. -/
theorem midVertex_ybmBulletTotal (hRND : IsRightNondegenerate σ) {a b c : V}
    (x : a ⟶ c) (y : b ⟶ c) : midVertex σ (ybmBulletTotal hRND x y).2 x = b :=
  congrArg Sigma.fst (rAct_ybmBulletTotal hRND x y)

/-- Left inverse law `x • (z ↼ x) = z` in `Quiver.Costar a`. -/
@[simp] theorem ybmBulletTotal_rAct (hRND : IsRightNondegenerate σ) {a b c : V}
    (z : a ⟶ b) (x : b ⟶ c) : ybmBulletTotal hRND x (rAct σ z x) = ⟨a, z⟩ :=
  rightActEquiv_symm_rightActMap hRND x ⟨a, z⟩

/-- Characterization `x • y = s ↔ s ↼ x = y`. -/
theorem ybmBulletTotal_eq_iff (hRND : IsRightNondegenerate σ) {a b c : V}
    (x : a ⟶ c) (y : b ⟶ c) (s : Quiver.Costar a) :
    ybmBulletTotal hRND x y = s ↔ rightActMap σ x s = ⟨b, y⟩ :=
  ((rightActEquiv hRND x).symm_apply_eq).trans eq_comm

/-- Injectivity of `ybmBulletTotal hRND x` in its second argument. -/
theorem ybmBulletTotal_inj (hRND : IsRightNondegenerate σ) {a₁ a₂ b c : V} (x : b ⟶ c)
    {y₁ : a₁ ⟶ c} {y₂ : a₂ ⟶ c} (h : ybmBulletTotal hRND x y₁ = ybmBulletTotal hRND x y₂) :
    Quiver.Costar.mk y₁ = Quiver.Costar.mk y₂ :=
  (rightActEquiv hRND x).symm.injective h

/-- Partial bullet operation `ybmBullet hRND` packaging `ybmBulletTotal hRND` into `Option`. -/
noncomputable def ybmBullet (hRND : IsRightNondegenerate σ) :
    ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a) :=
  fun _ _ _ x y ↦ some (ybmBulletTotal hRND x y)

theorem ybmBullet_def (hRND : IsRightNondegenerate σ) :
    ybmBullet hRND = fun _ _ _ x y ↦ some (ybmBulletTotal hRND x y) := by rfl

@[simp, grind =] theorem ybmBullet_apply (hRND : IsRightNondegenerate σ) {a b c : V}
    (x : a ⟶ c) (y : b ⟶ c) : ybmBullet hRND x y = some (ybmBulletTotal hRND x y) := by rfl

private lemma rightActMap_homOfEq {d m b c : V} {f : m ⟶ c} {y : b ⟶ c}
    (h : (⟨m, f⟩ : Quiver.Costar c) = ⟨b, y⟩) (hm : m = b) (g : d ⟶ m) :
    rightActMap σ y ⟨d, Quiver.homOfEq g rfl hm⟩ = rightActMap σ f ⟨d, g⟩ := by cases h; rfl

private lemma total_mk_homOfEq_right {a b₁ b₂ : V} (f : a ⟶ b₁) (h : b₁ = b₂) :
    (Quiver.Total.mk a b₂ (Quiver.homOfEq f rfl h) : Quiver.Total V) =
      Quiver.Total.mk a b₁ f := by cases h; rfl

/-- Involutive component identity `(z ↼ x) • x = z ⇀ x`. -/
theorem ybmBulletTotal_rAct_symm (hInv : IsInvolutive σ) (hRND : IsRightNondegenerate σ)
    {a b c : V} (z : a ⟶ b) (x : b ⟶ c) :
    ybmBulletTotal hRND (rAct σ z x) x = ⟨a, lAct σ z x⟩ := by
  rw [ybmBulletTotal_eq_iff]; exact ((isInvolutive_iff_components σ).mp hInv z x).2

/-- Dual symmetry identity `y • x = (x • y) ⇀ x` in `Quiver.Costar b` for involutive
right-non-degenerate maps. -/
theorem ybmBulletTotal_symm_lAct (hInv : IsInvolutive σ) (hRND : IsRightNondegenerate σ)
    {a b c : V} (x : a ⟶ c) (y : b ⟶ c) :
    ybmBulletTotal hRND y x =
      ⟨(ybmBulletTotal hRND x y).1,
        Quiver.homOfEq (lAct σ (ybmBulletTotal hRND x y).2 x) rfl
          (midVertex_ybmBulletTotal hRND x y)⟩ := by
  rw [ybmBulletTotal_eq_iff, rightActMap_homOfEq (rAct_ybmBulletTotal hRND x y)]
  exact ((isInvolutive_iff_components σ).mp hInv (ybmBulletTotal hRND x y).2 x).2

/-- Total-arrow form of the dual symmetry identity `y • x = (x • y) ⇀ x`. -/
theorem ybmBulletTotal_symm_lAct_total (hInv : IsInvolutive σ) (hRND : IsRightNondegenerate σ)
    {a b c : V} (x : a ⟶ c) (y : b ⟶ c) :
    (Quiver.Total.mk (ybmBulletTotal hRND y x).1 b (ybmBulletTotal hRND y x).2 : Quiver.Total V) =
      Quiver.Total.mk (ybmBulletTotal hRND x y).1 (midVertex σ (ybmBulletTotal hRND x y).2 x)
        (lAct σ (ybmBulletTotal hRND x y).2 x) := by
  rw [ybmBulletTotal_symm_lAct hInv hRND x y]
  exact total_mk_homOfEq_right _ _

/-- Source matching: `x • y` and `y • x` share the same source vertex. -/
theorem ybmBulletTotal_source_eq (hInv : IsInvolutive σ) (hRND : IsRightNondegenerate σ)
    {a b c : V} (x : a ⟶ c) (y : b ⟶ c) :
    (ybmBulletTotal hRND x y).1 = (ybmBulletTotal hRND y x).1 :=
  (congrArg Sigma.fst (ybmBulletTotal_symm_lAct hInv hRND x y)).symm

private lemma ybmBulletTotal_co_rc_law_param (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {v₀ v₁ a d : V} (α : v₀ ⟶ v₁) (β : v₁ ⟶ a) (γ : a ⟶ d) :
    let y := rAct σ β γ
    let z := rAct σ (rAct σ α β) γ
    let xy := ybmBulletTotal hRND γ y
    let xz := ybmBulletTotal hRND γ z
    let yx := ybmBulletTotal hRND y γ
    let yz := ybmBulletTotal hRND y z
    (Quiver.Total.mk (ybmBulletTotal hRND xy.2 xz.2).1 xy.1
        (ybmBulletTotal hRND xy.2 xz.2).2 : Quiver.Total V) =
      Quiver.Total.mk (ybmBulletTotal hRND yx.2 yz.2).1 yx.1
        (ybmBulletTotal hRND yx.2 yz.2).2 := by
  intro y z xy xz yx yz
  have hxy : xy = ⟨v₁, β⟩ := ybmBulletTotal_rAct hRND β γ
  have hxz : xz = ⟨midVertex σ α β, rAct σ α β⟩ := ybmBulletTotal_rAct hRND (rAct σ α β) γ
  have hyx : yx = ⟨v₁, lAct σ β γ⟩ := ybmBulletTotal_rAct_symm hInv hRND β γ
  have hyb := (isYangBaxterMap_iff_components σ).mp hYBM α β γ
  have hyz : yz = ⟨midVertex σ α (lAct σ β γ), rAct σ α (lAct σ β γ)⟩ :=
    (ybmBulletTotal_eq_iff hRND y z _).mpr hyb.2.2.symm
  have hlhs : (Quiver.Total.mk (ybmBulletTotal hRND xy.2 xz.2).1 xy.1
      (ybmBulletTotal hRND xy.2 xz.2).2 : Quiver.Total V) = Quiver.Total.mk v₀ v₁ α := by
    have hcast : ∀ (u w : Quiver.Costar a),
        u = ⟨v₁, β⟩ → w = ⟨midVertex σ α β, rAct σ α β⟩ →
        (Quiver.Total.mk (ybmBulletTotal hRND u.2 w.2).1 u.1
          (ybmBulletTotal hRND u.2 w.2).2 : Quiver.Total V) = Quiver.Total.mk v₀ v₁ α := by
      rintro _ _ rfl rfl; rw [ybmBulletTotal_rAct]
    exact hcast xy xz hxy hxz
  have hrhs : (Quiver.Total.mk (ybmBulletTotal hRND yx.2 yz.2).1 yx.1
      (ybmBulletTotal hRND yx.2 yz.2).2 : Quiver.Total V) = Quiver.Total.mk v₀ v₁ α := by
    have hcast : ∀ (u w : Quiver.Costar (midVertex σ β γ)),
        u = ⟨v₁, lAct σ β γ⟩ → w = ⟨midVertex σ α (lAct σ β γ), rAct σ α (lAct σ β γ)⟩ →
        (Quiver.Total.mk (ybmBulletTotal hRND u.2 w.2).1 u.1
          (ybmBulletTotal hRND u.2 w.2).2 : Quiver.Total V) = Quiver.Total.mk v₀ v₁ α := by
      rintro _ _ rfl rfl; rw [ybmBulletTotal_rAct]
    exact hcast yx yz hyx hyz
  exact hlhs.trans hrhs.symm

/-- An involutive right-non-degenerate YBM induces a weak co-RC-system via `ybmBullet`. -/
theorem isWeakCoRC_ybmBullet (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) : IsWeakCoRC (ybmBullet hRND) where
  symm _ _ _ _ _ := Iff.rfl
  source_eq _ _ _ x y _ _ hxy hyx := by
    cases Option.some.inj hxy; cases Option.some.inj hyx
    exact ybmBulletTotal_source_eq hInv hRND x y
  co_rc_law a b c d x y z xy xz lhs hxy hxz hlhs := by
    cases Option.some.inj hxy; cases Option.some.inj hxz; cases Option.some.inj hlhs
    refine ⟨ybmBulletTotal hRND y z, ybmBulletTotal hRND y x,
      ybmBulletTotal hRND (ybmBulletTotal hRND y x).2 (ybmBulletTotal hRND y z).2, rfl, rfl, rfl,
      ?_⟩
    rcases hβ : ybmBulletTotal hRND x y with ⟨v₁, β⟩
    have hy_eq : (⟨b, y⟩ : Quiver.Costar d) = ⟨midVertex σ β x, rAct σ β x⟩ := by
      rw [← rightActMap_apply, ← hβ, rAct_ybmBulletTotal]
    rcases hα : ybmBulletTotal hRND β (ybmBulletTotal hRND x z).2 with ⟨v₀, α⟩
    have hxz_eq : ybmBulletTotal hRND x z = ⟨midVertex σ α β, rAct σ α β⟩ := by
      rw [← rightActMap_apply, ← hα, rAct_ybmBulletTotal]
    have hz_eq : (⟨c, z⟩ : Quiver.Costar d) =
        ⟨midVertex σ (rAct σ α β) x, rAct σ (rAct σ α β) x⟩ := by
      rw [← rightActMap_apply, ← hxz_eq, rAct_ybmBulletTotal]
    cases hy_eq; cases hz_eq
    have hparam := ybmBulletTotal_co_rc_law_param hYBM hInv hRND α β x
    dsimp only at hparam
    have h1 : ybmBulletTotal hRND x (rAct σ β x) = ⟨v₁, β⟩ := ybmBulletTotal_rAct hRND β x
    have h2 : ybmBulletTotal hRND x (rAct σ (rAct σ α β) x) =
        ⟨midVertex σ α β, rAct σ α β⟩ := ybmBulletTotal_rAct hRND (rAct σ α β) x
    have hcast : ∀ (u w : Quiver.Costar a),
        u = ⟨v₁, β⟩ → w = ⟨midVertex σ α β, rAct σ α β⟩ →
        (Quiver.Total.mk (ybmBulletTotal hRND u.2 w.2).1 u.1
          (ybmBulletTotal hRND u.2 w.2).2 : Quiver.Total V) = Quiver.Total.mk v₀ v₁ α := by
      rintro _ _ rfl rfl; rw [ybmBulletTotal_rAct]
    exact (hcast _ _ h1 h2).symm.trans hparam

/-- `ybmBullet hRND` is a left-non-degenerate weak co-RC operation. -/
theorem isLeftNondegenerateWeakCoRC_ybmBullet (hRND : IsRightNondegenerate σ) :
    IsLeftNondegenerateWeakCoRC (ybmBullet hRND) where
  bijective_leftAct _ _ x :=
    ⟨ybmBulletTotalEquiv hRND x, (ybmBulletTotalEquiv hRND x).bijective, fun _ ↦ rfl⟩

/-- `ybmBullet hRND` is defined on every pair of distinct co-terminal arrows. -/
theorem isSomeOnDistinctCo_ybmBullet (hRND : IsRightNondegenerate σ) :
    IsSomeOnDistinctCo (ybmBullet hRND) :=
  (isSomeOnDistinctCo_iff (ybmBullet hRND)).mpr fun _ _ _ _ _ _ ↦ rfl

/-! #### 1.3 Weak LC-system and weak RLC-system -/

/-- Left-cyclic operation `x ⋆̃ y := y • x` induced by a right-non-degenerate map `σ`. -/
noncomputable def ybmLStar (hRND : IsRightNondegenerate σ) :
    ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b) :=
  fun _ _ _ x y ↦ ybmBullet hRND y x

theorem ybmLStar_def (hRND : IsRightNondegenerate σ) :
    ybmLStar hRND = fun _ _ _ x y ↦ ybmBullet hRND y x := by rfl

@[simp, grind =] theorem ybmLStar_apply (hRND : IsRightNondegenerate σ) {a b c : V}
    (x : a ⟶ c) (y : b ⟶ c) : ybmLStar hRND x y = ybmBullet hRND y x := by rfl

@[simp] theorem lstarToBullet_ybmLStar (hRND : IsRightNondegenerate σ) :
    lstarToBullet (ybmLStar hRND) = ybmBullet hRND := by rfl

/-- An involutive right-non-degenerate YBM induces a weak LC-system via `ybmLStar`. -/
theorem isWeakLC_ybmLStar (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) : IsWeakLC (ybmLStar hRND) :=
  ⟨isWeakCoRC_ybmBullet hYBM hInv hRND⟩

/-- An involutive non-degenerate YBM induces a weak RLC-system `(ybmStar, ybmLStar)`. -/
theorem isWeakRLC_ybmStar_ybmLStar (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) : IsWeakRLC (ybmStar hND.1) (ybmLStar hND.2) where
  weakRC := isWeakRC_ybmStar hYBM hInv hND.1
  weakLC := isWeakLC_ybmLStar hYBM hInv hND.2
  rc_lc_compat a b c d x y xy yx hxy hyx := by
    rw [ybmLStar_apply, ybmBullet_apply]; congr 1; rw [ybmBulletTotal_eq_iff]
    have hxy' : ybmStarTotal hND.1 x y = ⟨d, xy⟩ := Option.some.inj hxy
    have hyx' : ybmStarTotal hND.1 y x = ⟨d, yx⟩ := Option.some.inj hyx
    have htot := ybmStarTotal_symm_rAct_total hInv hND.1 x y; rw [hxy', hyx'] at htot
    obtain ⟨hc, _, hf⟩ := Quiver.Total.ext_iff.mp htot; exact Sigma.ext hc.symm hf.symm
  lc_rc_compat a b c w x y xy yx hxy hyx := by
    rw [ybmStar_apply]; congr 1; rw [ybmStarTotal_eq_iff]
    have hxy' : ybmBulletTotal hND.2 y x = ⟨w, xy⟩ := Option.some.inj hxy
    have hyx' : ybmBulletTotal hND.2 x y = ⟨w, yx⟩ := Option.some.inj hyx
    have htot := ybmBulletTotal_symm_lAct_total hInv hND.2 x y; rw [hxy', hyx'] at htot
    obtain ⟨_, hb, hf⟩ := Quiver.Total.ext_iff.mp htot; exact Sigma.ext hb.symm hf.symm

end WeakSystems

/-! ### 2. Unit Completion and Non-Realizability by a YBM -/

section UnitCompletionYBM

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

/-- Weak RC-system structure on the unit completion `UnitCompletion.star (ybmStar hLND)`. -/
theorem unitCompletion_isWeakRC_ybmStar (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    IsWeakRC (UnitCompletion.star (ybmStar hLND)) :=
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  UnitCompletion.instIsWeakRC (ybmStar hLND)

/-- The unit completion of `ybmStar hLND` is a unital weak RC-system. -/
theorem unitCompletion_isUnitalWeakRC_ybmStar (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    IsUnitalWeakRC (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.unit (V := V)) :=
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  UnitCompletion.isUnitalWeakRC_of_leftNondegenerate (ybmStar hLND)

/-- The unit completion of `ybmStar hLND` satisfies the unit-free star condition. -/
theorem unitCompletion_hasUnitFreeStarCond_ybmStar (hLND : IsLeftNondegenerate σ) :
    HasUnitFreeStarCond (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.unit (V := V)) :=
  UnitCompletion.hasUnitFreeStarCond (ybmStar hLND)

/-- For distinct original arrows `x, y`, their star in `UnitCompletion V` is an original arrow and
hence not a unit. -/
theorem unitCompletion_star_orig_ne_unit (hLND : IsLeftNondegenerate σ)
    {a b c : V} (x : a ⟶ b) (y : a ⟶ c) (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y) :
    UnitCompletion.star (ybmStar hLND)
        (UnitCompletion.Hom.orig x : UnitCompletion.of a ⟶ UnitCompletion.of b)
        (UnitCompletion.Hom.orig y : UnitCompletion.of a ⟶ UnitCompletion.of c) =
      some ⟨UnitCompletion.of (ybmStarTotal hLND x y).1,
        UnitCompletion.Hom.orig (ybmStarTotal hLND x y).2⟩ ∧
    ¬ UnitCompletion.isUnit
      (UnitCompletion.Hom.orig (ybmStarTotal hLND x y).2 :
        UnitCompletion.of b ⟶ UnitCompletion.of (ybmStarTotal hLND x y).1) :=
  ⟨by rw [UnitCompletion.star_orig_of_ne (ybmStar hLND) hne, ybmStar_apply]; rfl,
   by simp only [UnitCompletion.isUnit_orig, not_false_eq_true]⟩

/-- If the completed operation `UnitCompletion.star (ybmStar hLND)` arises from a
left-non-degenerate map `σHat` on `UnitCompletion V`, then the original quiver `V` has no arrows
at all. -/
theorem isEmpty_total_of_ybmStar_unitCompletion (hLND : IsLeftNondegenerate σ)
    (σHat : FixedHom (tensor (UnitCompletion.instQuiver (V := V)) inferInstance)
      (tensor (UnitCompletion.instQuiver (V := V)) inferInstance))
    (hHatLND : IsLeftNondegenerate σHat)
    (hEq : ∀ ⦃a b c : UnitCompletion V⦄ (x : a ⟶ b) (y : a ⟶ c),
      UnitCompletion.star (ybmStar hLND) x y = ybmStar hHatLND x y) :
    IsEmpty (Quiver.Total V) := by
  refine ⟨fun ⟨a, b, f⟩ ↦ ?_⟩
  let x : UnitCompletion.of a ⟶ UnitCompletion.of b := .orig f
  have h1 : ybmStarTotal hHatLND x (UnitCompletion.unit (.of a)) =
      Quiver.Star.mk (UnitCompletion.unit (.of b)) :=
    Option.some.inj ((hEq x _).symm.trans (UnitCompletion.star_unit_right (ybmStar hLND) x))
  have h2 : ybmStarTotal hHatLND x x = Quiver.Star.mk (UnitCompletion.unit (.of b)) :=
    Option.some.inj ((hEq x x).symm.trans (UnitCompletion.star_orig_self (ybmStar hLND) f))
  obtain ⟨hab, hfg⟩ := Sigma.mk.inj (ybmStarTotal_inj hHatLND x (h1.trans h2.symm))
  obtain rfl : a = b := congrArg UnitCompletion.val hab
  exact UnitCompletion.unit_ne_orig rfl f (eq_of_heq hfg)

/-- Under the hypotheses of `isEmpty_total_of_ybmStar_unitCompletion`, every arrow of
`UnitCompletion V` is an inserted unit loop. -/
theorem unitCompletion_isUnit_of_ybmStar_unitCompletion (hLND : IsLeftNondegenerate σ)
    (σHat : FixedHom (tensor (UnitCompletion.instQuiver (V := V)) inferInstance)
      (tensor (UnitCompletion.instQuiver (V := V)) inferInstance))
    (hHatLND : IsLeftNondegenerate σHat)
    (hEq : ∀ ⦃a b c : UnitCompletion V⦄ (x : a ⟶ b) (y : a ⟶ c),
      UnitCompletion.star (ybmStar hLND) x y = ybmStar hHatLND x y)
    {a b : UnitCompletion V} (e : a ⟶ b) : UnitCompletion.isUnit e := by
  have hempty := isEmpty_total_of_ybmStar_unitCompletion hLND σHat hHatLND hEq
  change UnitCompletion.Hom a b at e
  cases e with
  | orig f => exact hempty.false ⟨a.val, b.val, f⟩
  | unit _ => exact trivial

end UnitCompletionYBM

end Papers.arxiv_2503_10327
