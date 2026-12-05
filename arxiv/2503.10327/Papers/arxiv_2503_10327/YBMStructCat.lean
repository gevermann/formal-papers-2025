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

public import Papers.arxiv_2503_10327.YBMStarPres

/-!
# Unit-Completion Equivalence for the YBM Structure Category

Formalization of the unit-completion isomorphism in Section 5.2
of Davide Ferri and Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang--Baxter maps*
(`arXiv:2503.10327`): the strict equivalence of categories `isoStructCat` between the structure
category of the unit completion of `ybmStar hLND` and `StructCat σ`, injectivity of generator
embeddings, and the quadratic isoperimetric rewrite bound for `ybmStarRel`. All declarations live
inside `namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Equivalence with the unit-completed structure category**: `isoStructCatFunctor`,
  `isoStructCatInverse`, `isoStructCat`, `isoStructCat_functor_comp_inverse`,
  `isoStructCat_inverse_comp_functor`.
* **Injectivity and quadratic bound**: `isoStructCat_inverse_map_inj`,
  `isoStructCat_inverse_of_map_inj`, `isoStructCat_inverse_of_map_ne_id`,
  `exists_elemStepN_ybmStarRel_of_eq`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`):
  - `\label{lemma:iso_struct_cat}` (`isoStructCat`).

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver

section UnitCompletionEquiv

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

private def stripUnitPath {a : UnitCompletion V} :
    ∀ {b : UnitCompletion V}, Quiver.Path a b → Quiver.Path a.val b.val
  | _, .nil => .nil
  | _, .cons p (.orig f) => (stripUnitPath p).cons f
  | _, .cons p (.unit h) => h ▸ stripUnitPath p

private lemma stripUnitPath_comp {a b c : UnitCompletion V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    stripUnitPath (p.comp q) = (stripUnitPath p).comp (stripUnitPath q) := by
  induction q with
  | nil => rfl
  | cons q e ih =>
    change UnitCompletion.Hom _ _ at e
    cases e with
    | orig f => simp only [Quiver.Path.comp_cons, stripUnitPath, ih]
    | unit h =>
      obtain rfl := UnitCompletion.ext h
      simp only [Quiver.Path.comp_cons, stripUnitPath, ih]

private def embedOrigPath {a : V} :
    ∀ {b : V}, Quiver.Path a b → Quiver.Path (UnitCompletion.of a) (UnitCompletion.of b)
  | _, .nil => .nil
  | _, .cons p f => (embedOrigPath p).cons (.orig f)

private lemma embedOrigPath_length {a b : V} (p : Quiver.Path a b) :
    (embedOrigPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p f ih => simp only [embedOrigPath, Quiver.Path.length_cons, ih]

private lemma stripUnitPath_embedOrigPath {a b : V} (p : Quiver.Path a b) :
    stripUnitPath (embedOrigPath p) = p := by
  induction p with
  | nil => rfl
  | cons p f ih => simp only [embedOrigPath, stripUnitPath, ih]

private lemma unitCompletion_hom_cases {a b : UnitCompletion V} (x : a ⟶ b) :
    (∃ f : a.val ⟶ b.val, x = .orig f) ∨ (∃ h : a = b, x = h ▸ UnitCompletion.unit a) := by
  change UnitCompletion.Hom a b at x
  cases x with
  | orig f => exact Or.inl ⟨f, rfl⟩
  | unit h => obtain rfl := UnitCompletion.ext h; exact Or.inr ⟨rfl, rfl⟩

private lemma elemStep_ybmStarRel_of_structPresWithUnitsRel (hLND : IsLeftNondegenerate σ)
    {a b : UnitCompletion V} {p q : Quiver.Path a b}
    (h : StructPresWithUnitsRel (UnitCompletion.star (ybmStar hLND))
      (UnitCompletion.unit (V := V))
      (p : (Paths.of (UnitCompletion V)).obj a ⟶ (Paths.of (UnitCompletion V)).obj b)
      (q : (Paths.of (UnitCompletion V)).obj a ⟶ (Paths.of (UnitCompletion V)).obj b)) :
    ∃ m ≤ 1, ElemStepN (ybmStarRel hLND) m
      (stripUnitPath p : (Paths.of V).obj a.val ⟶ (Paths.of V).obj b.val)
      (stripUnitPath q : (Paths.of V).obj a.val ⟶ (Paths.of V).obj b.val) := by
  cases h with
  | unit => exact ⟨0, Nat.zero_le 1, (elemStepN_zero _ _ _).mpr rfl⟩
  | swap x y xy yx hx hy hne hxy hyx =>
    rcases unitCompletion_hom_cases x with ⟨f, rfl⟩ | ⟨rfl, rfl⟩
    · rcases unitCompletion_hom_cases y with ⟨g, rfl⟩ | ⟨rfl, rfl⟩
      · have hne' : Quiver.Star.mk f ≠ Quiver.Star.mk g := fun hfg ↦ hne <| by
          obtain ⟨hbc, hfg'⟩ := Sigma.mk.inj hfg; cases UnitCompletion.ext hbc
          rw [eq_of_heq hfg']
        rw [UnitCompletion.star_orig_of_ne (ybmStar hLND) hne', ybmStar_apply] at hxy
        rw [UnitCompletion.star_orig_of_ne (ybmStar hLND) (Ne.symm hne'), ybmStar_apply] at hyx
        rcases h1 : ybmStarTotal hLND f g with ⟨d₁, fg⟩
        rcases h2 : ybmStarTotal hLND g f with ⟨d₂, gf⟩
        rw [h1] at hxy; rw [h2] at hyx
        obtain ⟨hd₁, hxy'⟩ := Sigma.mk.inj (Option.some.inj hxy)
        obtain ⟨hd₂, hyx'⟩ := Sigma.mk.inj (Option.some.inj hyx)
        cases UnitCompletion.ext (congrArg UnitCompletion.val hd₁); obtain rfl := eq_of_heq hxy'
        cases UnitCompletion.ext (congrArg UnitCompletion.val hd₂); obtain rfl := eq_of_heq hyx'
        exact ⟨1, le_rfl, (ElemStep.of_rel (ybmStarRel.swap f g fg gf hne' h1 h2)).elemStepN_one⟩
      · exact absurd (isUnitEdge_self _ _) hy
    · exact absurd (isUnitEdge_self _ _) hx

private lemma elemStepN_ybmStarRel_of_structPresWithUnitsRel (hLND : IsLeftNondegenerate σ)
    {n : ℕ} {a b : UnitCompletion V} {p q : Quiver.Path a b}
    (h : ElemStepN (StructPresWithUnitsRel (UnitCompletion.star (ybmStar hLND))
      (UnitCompletion.unit (V := V))) n
      (p : (Paths.of (UnitCompletion V)).obj a ⟶ (Paths.of (UnitCompletion V)).obj b)
      (q : (Paths.of (UnitCompletion V)).obj a ⟶ (Paths.of (UnitCompletion V)).obj b)) :
    ∃ m ≤ n, ElemStepN (ybmStarRel hLND) m
      (stripUnitPath p : (Paths.of V).obj a.val ⟶ (Paths.of V).obj b.val)
      (stripUnitPath q : (Paths.of V).obj a.val ⟶ (Paths.of V).obj b.val) := by
  induction n generalizing a b p q with
  | zero =>
    obtain rfl : _ = _ := (elemStepN_zero _ _ _).mp h
    exact ⟨0, le_rfl, (elemStepN_zero _ _ _).mpr rfl⟩
  | succ n ih =>
    obtain ⟨r, hpr, hrq⟩ := (elemStepN_succ _ _ _ _).mp h
    obtain ⟨m₁, hm₁, h₁⟩ := ih hpr
    obtain ⟨A, B, u, α, β, v, hαβ, hr_eq, hq_eq⟩ := (elemStep_iff _ _ _).mp hrq
    let A' : UnitCompletion V := A
    let B' : UnitCompletion V := B
    let u₀ : Quiver.Path a A' := u
    let α₀ : Quiver.Path A' B' := α
    let β₀ : Quiver.Path A' B' := β
    let v₀ : Quiver.Path B' b := v
    have hstep : ∃ m₂ ≤ 1, ElemStepN (ybmStarRel hLND) m₂
        (stripUnitPath α₀ : (Paths.of V).obj A'.val ⟶ (Paths.of V).obj B'.val)
        (stripUnitPath β₀ : (Paths.of V).obj A'.val ⟶ (Paths.of V).obj B'.val) :=
      hαβ.elim (elemStep_ybmStarRel_of_structPresWithUnitsRel hLND) fun hβα ↦
        let ⟨m₂, hm₂, hs⟩ := elemStep_ybmStarRel_of_structPresWithUnitsRel hLND hβα
        ⟨m₂, hm₂, hs.symm⟩
    obtain ⟨m₂, hm₂, h₂⟩ := hstep
    have hr_path : (r : Quiver.Path a b) = u₀.comp (α₀.comp v₀) := hr_eq
    have hq_path : q = u₀.comp (β₀.comp v₀) := hq_eq
    let u₁ : (Paths.of V).obj a.val ⟶ (Paths.of V).obj A'.val := stripUnitPath u₀
    let α₁ : (Paths.of V).obj A'.val ⟶ (Paths.of V).obj B'.val := stripUnitPath α₀
    let β₁ : (Paths.of V).obj A'.val ⟶ (Paths.of V).obj B'.val := stripUnitPath β₀
    let v₁ : (Paths.of V).obj B'.val ⟶ (Paths.of V).obj b.val := stripUnitPath v₀
    have hr' : (stripUnitPath (r : Quiver.Path a b) :
        (Paths.of V).obj a.val ⟶ (Paths.of V).obj b.val) = u₁ ≫ α₁ ≫ v₁ :=
      (congrArg stripUnitPath hr_path).trans (by simp only [stripUnitPath_comp]; rfl)
    have hq' : (stripUnitPath q :
        (Paths.of V).obj a.val ⟶ (Paths.of V).obj b.val) = u₁ ≫ β₁ ≫ v₁ :=
      (congrArg stripUnitPath hq_path).trans (by simp only [stripUnitPath_comp]; rfl)
    have h₃ : ElemStepN (ybmStarRel hLND) m₂ (u₁ ≫ α₁ ≫ v₁) (u₁ ≫ β₁ ≫ v₁) :=
      (h₂.comp_right v₁).comp_left u₁
    rw [← hr', ← hq'] at h₃
    exact ⟨m₁ + m₂, by omega, h₁.trans h₃⟩

/-- Prefunctor from `UnitCompletion V` to `StructCat σ` forgetting inserted units. -/
@[expose] def stripUnitPrefunctor (σ : FixedHom (tensor Q Q) (tensor Q Q)) :
    UnitCompletion V ⥤q StructCat σ where
  obj a := (StructCat.of σ).obj a.val
  map e := match e with
    | .orig f => (StructCat.of σ).map f
    | .unit h => eqToHom (congrArg (StructCat.of σ).obj h)

private lemma pathsLift_stripUnitPrefunctor_map (σ : FixedHom (tensor Q Q) (tensor Q Q))
    {a b : UnitCompletion V} (p : Quiver.Path a b) :
    (Paths.lift (stripUnitPrefunctor σ)).map
        (p : (Paths.of (UnitCompletion V)).obj a ⟶ (Paths.of (UnitCompletion V)).obj b) =
      (CategoryTheory.Quotient.functor (structRel σ)).map
        (stripUnitPath p : (Paths.of V).obj a.val ⟶ (Paths.of V).obj b.val) := by
  induction p with
  | nil => exact ((CategoryTheory.Quotient.functor (structRel σ)).map_id _).symm
  | cons p e ih =>
    rw [Paths.lift_cons, ih]
    change UnitCompletion.Hom _ _ at e
    cases e with
    | orig f =>
      simp only [stripUnitPrefunctor, stripUnitPath]
      exact ((CategoryTheory.Quotient.functor (structRel σ)).map_comp
        (stripUnitPath p : (Paths.of V).obj a.val ⟶ _)
        (f.toPath : (Paths.of V).obj _ ⟶ _)).symm
    | unit h =>
      obtain rfl := UnitCompletion.ext h
      simp only [stripUnitPrefunctor, eqToHom_refl, stripUnitPath]
      exact Category.comp_id _

private lemma isoStructCat_functor_sound (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : Paths (UnitCompletion V)} (p q : X ⟶ Y)
    (hrel : let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
      unitEquivRel (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.unit (V := V)) p q) :
    (Paths.lift (stripUnitPrefunctor σ)).map p = (Paths.lift (stripUnitPrefunctor σ)).map q := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  cases hrel with
  | of_unitEquiv heq =>
    obtain ⟨n, _, hn⟩ := elemStepN_structPresWithUnitsRel_of_unitEquiv
      (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.isUnitFamily (ybmStar hLND)) heq
    obtain ⟨m, _, hm⟩ := elemStepN_ybmStarRel_of_structPresWithUnitsRel hLND hn
    let p₀ : @Quiver.Path (UnitCompletion V) _ X Y := p
    let q₀ : @Quiver.Path (UnitCompletion V) _ X Y := q
    have hq := (Quotient.functor_map_eq_iff_exists_elemStepN (ybmStarRel hLND) _ _).mpr ⟨m, hm⟩
    rw [pathsLift_stripUnitPrefunctor_map (p := p₀), pathsLift_stripUnitPrefunctor_map (p := q₀)]
    exact congrArg (structCatEquivYBMQuot hInv hLND).inverse.map hq

private lemma isoStructCat_inverse_sound (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) ⦃a b c : V⦄ (x : a ⟶ b) (y : b ⟶ c) :
    let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
    let ι := StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
      (UnitCompletion.unit (V := V))
    ι.map (.orig x : UnitCompletion.of a ⟶ UnitCompletion.of b) ≫
      ι.map (.orig y : UnitCompletion.of b ⟶ UnitCompletion.of c) =
      ι.map (.orig (lAct σ x y) : UnitCompletion.of a ⟶ UnitCompletion.of (midVertex σ x y)) ≫
      ι.map (.orig (rAct σ x y) :
        UnitCompletion.of (midVertex σ x y) ⟶ UnitCompletion.of c) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  let starHat := UnitCompletion.star (ybmStar hLND)
  let ε := UnitCompletion.unit (V := V)
  let ι := StructureCategory.iota starHat ε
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
    have hcast : ∀ {m : V} (u' : a ⟶ m) (r' : m ⟶ c), b = m → x ≍ u' → y ≍ r' →
        ι.map (.orig x : UnitCompletion.of a ⟶ UnitCompletion.of b) ≫
          ι.map (.orig y : UnitCompletion.of b ⟶ UnitCompletion.of c) =
        ι.map (.orig u' : UnitCompletion.of a ⟶ UnitCompletion.of m) ≫
          ι.map (.orig r' : UnitCompletion.of m ⟶ UnitCompletion.of c) := by
      rintro _ _ _ rfl h1 h2; rw [eq_of_heq h1, eq_of_heq h2]
    exact hcast u (rAct σ x y) hb hx hy
  · let x' : UnitCompletion.of a ⟶ UnitCompletion.of b := .orig x
    let u' : UnitCompletion.of a ⟶ UnitCompletion.of (midVertex σ x y) := .orig u
    let y' : UnitCompletion.of b ⟶ UnitCompletion.of c := .orig y
    let v' : UnitCompletion.of (midVertex σ x y) ⟶ UnitCompletion.of c := .orig (rAct σ x y)
    have h1 : starHat x' u' = some ⟨UnitCompletion.of c, y'⟩ := by
      dsimp only [starHat, x', u', y']
      rw [UnitCompletion.star_orig_of_ne (ybmStar hLND) heq, ybmStar_apply, hxu]; rfl
    have h2 : starHat u' x' = some ⟨UnitCompletion.of c, v'⟩ := by
      dsimp only [starHat, x', u', v']
      rw [UnitCompletion.star_orig_of_ne (ybmStar hLND) (Ne.symm heq), ybmStar_apply, hux]; rfl
    have hne' : Quiver.Star.mk x' ≠ Quiver.Star.mk u' := fun h ↦ heq <| by
      have hcast : ∀ {m : V} (v : a ⟶ m) (v₀ : UnitCompletion.of a ⟶ UnitCompletion.of m),
          v₀ = .orig v → Quiver.Star.mk x' = Quiver.Star.mk v₀ →
          Quiver.Star.mk x = Quiver.Star.mk v := by
        rintro m v _ rfl h'
        obtain ⟨hm, he⟩ := Sigma.mk.inj h'
        cases UnitCompletion.ext hm
        rw [UnitCompletion.orig_inj.mp (eq_of_heq he)]
      exact hcast u u' rfl h
    have hnx : ¬ IsUnitEdge ε x' := by
      rw [← UnitCompletion.isUnit_iff_isUnitEdge]; exact (UnitCompletion.isUnit_orig x).mp
    have hnu : ¬ IsUnitEdge ε u' := by
      rw [← UnitCompletion.isUnit_iff_isUnitEdge]
      exact (UnitCompletion.isUnit_orig (a := UnitCompletion.of a)
        (b := UnitCompletion.of (midVertex σ x y)) (lAct σ x y)).mp
    have hsound := CategoryTheory.Quotient.sound (unitEquivRel starHat ε)
      (.of_unitEquiv (structPresWithUnitsRel_sound_unitEquiv starHat
        (UnitCompletion.isUnitFamily (ybmStar hLND))
        (StructPresWithUnitsRel.swap x' u' y' v' hnx hnu hne' h1 h2)))
    have hL : ι.map x' ≫ ι.map y' =
        (CategoryTheory.Quotient.functor (unitEquivRel starHat ε)).map
          ((x'.toPath.comp y'.toPath : Quiver.Path _ _) :
            (Paths.of (UnitCompletion V)).obj (UnitCompletion.of a) ⟶
            (Paths.of (UnitCompletion V)).obj (UnitCompletion.of c)) :=
      ((CategoryTheory.Quotient.functor (unitEquivRel starHat ε)).map_comp
        ((Paths.of (UnitCompletion V)).map x') ((Paths.of (UnitCompletion V)).map y')).symm
    have hR : ι.map u' ≫ ι.map v' =
        (CategoryTheory.Quotient.functor (unitEquivRel starHat ε)).map
          ((u'.toPath.comp v'.toPath : Quiver.Path _ _) :
            (Paths.of (UnitCompletion V)).obj (UnitCompletion.of a) ⟶
            (Paths.of (UnitCompletion V)).obj (UnitCompletion.of c)) :=
      ((CategoryTheory.Quotient.functor (unitEquivRel starHat ε)).map_comp
        ((Paths.of (UnitCompletion V)).map u') ((Paths.of (UnitCompletion V)).map v')).symm
    exact hL.trans (hsound.trans hR.symm)

/-- Forward functor from the unit-completed structure category to `StructCat σ`. -/
@[expose] noncomputable def isoStructCatFunctor (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) :
    @StructureCategory (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
      (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND) (UnitCompletion.unit (V := V)) ⥤
      StructCat σ :=
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  CategoryTheory.Quotient.lift
    (unitEquivRel (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.unit (V := V)))
    (Paths.lift (stripUnitPrefunctor σ))
    (fun _ _ p q h ↦ by exact isoStructCat_functor_sound hYBM hInv hLND p q h)

/-- Inverse functor from `StructCat σ` to the unit-completed structure category. -/
@[expose] noncomputable def isoStructCatInverse (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) :
    StructCat σ ⥤
      @StructureCategory (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
        (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND) (UnitCompletion.unit (V := V)) :=
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  StructCat.lift σ
    { obj := fun a ↦ (StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
        (UnitCompletion.unit (V := V))).obj (UnitCompletion.of a)
      map := fun f ↦ (StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
        (UnitCompletion.unit (V := V))).map (.orig f) }
    (fun _ _ _ x y ↦ by exact isoStructCat_inverse_sound hYBM hInv hLND x y)

private lemma isoStructCat_fun_comp_inv_aux (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    isoStructCatFunctor hYBM hInv hLND ⋙ isoStructCatInverse hYBM hInv hLND =
      𝟭 (@StructureCategory (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
        (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND) (UnitCompletion.unit (V := V))) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  let starHat := UnitCompletion.star (ybmStar hLND)
  let ε := UnitCompletion.unit (V := V)
  let F := isoStructCatFunctor hYBM hInv hLND
  let G := isoStructCatInverse hYBM hInv hLND
  let qF := CategoryTheory.Quotient.functor (unitEquivRel starHat ε)
  have hpref : Paths.of (UnitCompletion V) ⋙q (qF ⋙ F ⋙ G).toPrefunctor =
      StructureCategory.iota starHat ε := by
    refine Prefunctor.ext (fun _ ↦ rfl) fun a b e ↦ ?_
    rcases unitCompletion_hom_cases e with ⟨f, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := (congrArg G.map (Paths.lift_toPath (stripUnitPrefunctor σ) (.orig f))).trans
        (StructCat.lift_map_of σ
          ({ obj := fun a ↦ (StructureCategory.iota starHat ε).obj (UnitCompletion.of a)
             map := fun f ↦ (StructureCategory.iota starHat ε).map (.orig f) } :
            V ⥤q StructureCategory starHat ε)
          (fun _ _ _ x y ↦ by exact isoStructCat_inverse_sound hYBM hInv hLND x y) f)
      exact h1
    · have hF : F.map (qF.map ((Paths.of (UnitCompletion V)).map (UnitCompletion.unit a))) =
          𝟙 ((StructCat.of σ).obj a.val) :=
        (Paths.lift_toPath (stripUnitPrefunctor σ) (UnitCompletion.unit a)).trans
          (eqToHom_refl ((StructCat.of σ).obj a.val) rfl)
      have hG : G.map (F.map (qF.map ((Paths.of (UnitCompletion V)).map
          (UnitCompletion.unit a)))) = 𝟙 _ := (congrArg G.map hF).trans (G.map_id _)
      have hι : (StructureCategory.iota starHat ε).map (UnitCompletion.unit a) = 𝟙 _ :=
        StructureCategory.iota_map_unit starHat ε a
      exact hG.trans hι.symm
  have hq : qF ⋙ (F ⋙ G) = qF :=
    (Paths.lift_unique (StructureCategory.iota starHat ε) _ hpref).trans
      (Paths.lift_unique (StructureCategory.iota starHat ε) qF rfl).symm
  have h1 := CategoryTheory.Quotient.lift_unique (unitEquivRel starHat ε) qF
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h) (F ⋙ G) hq
  have h2 := CategoryTheory.Quotient.lift_unique (unitEquivRel starHat ε) qF
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ h) (𝟭 _) rfl
  exact h1.trans h2.symm

private lemma isoStructCat_inv_comp_fun_aux (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    isoStructCatInverse hYBM hInv hLND ⋙ isoStructCatFunctor hYBM hInv hLND =
      𝟭 (StructCat σ) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  let F := isoStructCatFunctor hYBM hInv hLND
  let G := isoStructCatInverse hYBM hInv hLND
  have hspec : StructCat.of σ ⋙q (G ⋙ F).toPrefunctor = StructCat.of σ := by
    refine Prefunctor.ext (fun _ ↦ rfl) fun a b f ↦ ?_
    have h1 : G.map ((StructCat.of σ).map f) =
        (StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
          (UnitCompletion.unit (V := V))).map (.orig f) :=
      StructCat.lift_map_of σ
        { obj := fun a ↦ (StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
            (UnitCompletion.unit (V := V))).obj (UnitCompletion.of a)
          map := fun x ↦ (StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
            (UnitCompletion.unit (V := V))).map (.orig x) }
        (fun _ _ _ x y ↦ by exact isoStructCat_inverse_sound hYBM hInv hLND x y) f
    have h2 : F.map ((StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
          (UnitCompletion.unit (V := V))).map (.orig f)) = (StructCat.of σ).map f :=
      Paths.lift_toPath (stripUnitPrefunctor σ) (.orig f)
    exact (congrArg F.map h1).trans h2
  exact (StructCat.lift_unique σ (StructCat.of σ) (StructCat.sound_step σ) (G ⋙ F) hspec).trans
    (StructCat.lift_unique σ (StructCat.of σ) (StructCat.sound_step σ) (𝟭 _) rfl).symm

private lemma isoStructCat_map_left_inv_aux (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    (isoStructCatFunctor hYBM hInv hLND).map ((isoStructCatInverse hYBM hInv hLND).map f) =
      f := by
  have h := CategoryTheory.Functor.congr_hom (isoStructCat_inv_comp_fun_aux hYBM hInv hLND) f
  change (isoStructCatFunctor hYBM hInv hLND).map
      ((isoStructCatInverse hYBM hInv hLND).map f) =
    eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y) at h
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h

private lemma isoStructCat_map_right_inv_aux (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ)
    {X Y : @StructureCategory (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
      (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND) (UnitCompletion.unit (V := V))}
    (f : X ⟶ Y) :
    (isoStructCatInverse hYBM hInv hLND).map ((isoStructCatFunctor hYBM hInv hLND).map f) =
      f := by
  have h := CategoryTheory.Functor.congr_hom (isoStructCat_fun_comp_inv_aux hYBM hInv hLND) f
  change (isoStructCatInverse hYBM hInv hLND).map
      ((isoStructCatFunctor hYBM hInv hLND).map f) =
    eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y) at h
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h

/-- Canonical strict isomorphism between the structure category of the unit completion of
`ybmStar hLND` and the YBM structure category `StructCat σ`. -/
@[expose] noncomputable def isoStructCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    @StructureCategory (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
      (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND) (UnitCompletion.unit (V := V)) ≌
      StructCat σ :=
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  CategoryTheory.Equivalence.mk
    (isoStructCatFunctor hYBM hInv hLND)
    (isoStructCatInverse hYBM hInv hLND)
    (NatIso.ofComponents
      (fun X ↦ eqToIso (rfl : X = (isoStructCatFunctor hYBM hInv hLND ⋙
        isoStructCatInverse hYBM hInv hLND).obj X))
      fun {X Y} f ↦ by
        simp only [Functor.id_map, Functor.comp_map]
        exact eq_of_heq ((comp_eqToHom_heq f rfl).trans
          ((heq_of_eq (isoStructCat_map_right_inv_aux hYBM hInv hLND f).symm).trans
            (eqToHom_comp_heq _ rfl).symm)))
    (NatIso.ofComponents
      (fun X ↦ eqToIso (rfl : (isoStructCatInverse hYBM hInv hLND ⋙
        isoStructCatFunctor hYBM hInv hLND).obj X = (𝟭 (StructCat σ)).obj X))
      fun {X Y} f ↦ by
        simp only [Functor.comp_map, Functor.id_map]
        exact eq_of_heq ((comp_eqToHom_heq _ rfl).trans
          ((heq_of_eq (isoStructCat_map_left_inv_aux hYBM hInv hLND f)).trans
            (eqToHom_comp_heq f rfl).symm)))

theorem isoStructCat_functor_comp_inverse (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    (isoStructCat hYBM hInv hLND).functor ⋙ (isoStructCat hYBM hInv hLND).inverse =
      𝟭 (@StructureCategory (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
        (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND) (UnitCompletion.unit (V := V))) :=
  isoStructCat_fun_comp_inv_aux hYBM hInv hLND

theorem isoStructCat_inverse_comp_functor (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    (isoStructCat hYBM hInv hLND).inverse ⋙ (isoStructCat hYBM hInv hLND).functor =
      𝟭 (StructCat σ) :=
  isoStructCat_inv_comp_fun_aux hYBM hInv hLND

theorem isoStructCat_map_left_inv (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    (isoStructCat hYBM hInv hLND).functor.map ((isoStructCat hYBM hInv hLND).inverse.map f) =
      f :=
  isoStructCat_map_left_inv_aux hYBM hInv hLND f

theorem isoStructCat_map_right_inv (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ)
    {X Y : @StructureCategory (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
      (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND) (UnitCompletion.unit (V := V))}
    (f : X ⟶ Y) :
    (isoStructCat hYBM hInv hLND).inverse.map ((isoStructCat hYBM hInv hLND).functor.map f) =
      f :=
  isoStructCat_map_right_inv_aux hYBM hInv hLND f

@[simp] theorem isoStructCat_functor_obj (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (a : UnitCompletion V) :
    (isoStructCat hYBM hInv hLND).functor.obj
        ((@StructureCategory.iota (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
          (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND)
          (UnitCompletion.unit (V := V))).obj a) =
      (StructCat.of σ).obj a.val := rfl

@[simp] theorem isoStructCat_functor_map_orig (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : UnitCompletion V} (f : a.val ⟶ b.val) :
    (isoStructCat hYBM hInv hLND).functor.map
        ((@StructureCategory.iota (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
          (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND)
          (UnitCompletion.unit (V := V))).map (.orig f)) =
      (StructCat.of σ).map f :=
  Paths.lift_toPath (stripUnitPrefunctor σ) (.orig f)

@[simp] theorem isoStructCat_functor_map_unit (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (a : UnitCompletion V) :
    (isoStructCat hYBM hInv hLND).functor.map
        ((@StructureCategory.iota (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
          (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND)
          (UnitCompletion.unit (V := V))).map (UnitCompletion.unit a)) =
      𝟙 ((StructCat.of σ).obj a.val) :=
  (Paths.lift_toPath (stripUnitPrefunctor σ) (UnitCompletion.unit a)).trans
    (eqToHom_refl ((StructCat.of σ).obj a.val) rfl)

@[simp] theorem isoStructCat_inverse_obj (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (a : V) :
    (isoStructCat hYBM hInv hLND).inverse.obj ((StructCat.of σ).obj a) =
      (@StructureCategory.iota (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
        (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND)
        (UnitCompletion.unit (V := V))).obj (UnitCompletion.of a) := rfl

@[simp] theorem isoStructCat_inverse_map (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} (f : a ⟶ b) :
    (isoStructCat hYBM hInv hLND).inverse.map ((StructCat.of σ).map f) =
      (@StructureCategory.iota (UnitCompletion V) _ (UnitCompletion.star (ybmStar hLND))
        (unitCompletion_isWeakRC_ybmStar hYBM hInv hLND)
        (UnitCompletion.unit (V := V))).map (.orig f) :=
  StructCat.lift_map_of _ _ (isoStructCat_inverse_sound hYBM hInv hLND) f

private lemma embedOrigPath_cons {a b c : V} (p : Quiver.Path a b) (f : b ⟶ c) :
    (embedOrigPath (p.cons f) :
        (Paths.of (UnitCompletion V)).obj (UnitCompletion.of a) ⟶
        (Paths.of (UnitCompletion V)).obj (UnitCompletion.of c)) =
      (embedOrigPath p :
        (Paths.of (UnitCompletion V)).obj (UnitCompletion.of a) ⟶
        (Paths.of (UnitCompletion V)).obj (UnitCompletion.of b)) ≫
      (Paths.of (UnitCompletion V)).map (.orig f) := rfl

private lemma isoStructCat_inverse_map_path (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} (p : Quiver.Path a b) :
    let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
    (isoStructCat hYBM hInv hLND).inverse.map
        ((CategoryTheory.Quotient.functor (structRel σ)).map
          (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) =
      (CategoryTheory.Quotient.functor
        (unitEquivRel (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.unit (V := V)))).map
        (embedOrigPath p : (Paths.of (UnitCompletion V)).obj (UnitCompletion.of a) ⟶
          (Paths.of (UnitCompletion V)).obj (UnitCompletion.of b)) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  induction p with
  | nil => exact (isoStructCat hYBM hInv hLND).inverse.map_id ((StructCat.of σ).obj a)
  | cons p f ih =>
    have hS : (CategoryTheory.Quotient.functor (structRel σ)).map
        ((p.cons f : Quiver.Path a _) : (Paths.of V).obj a ⟶ (Paths.of V).obj _) =
        (CategoryTheory.Quotient.functor (structRel σ)).map
          (p : (Paths.of V).obj a ⟶ (Paths.of V).obj _) ≫ (StructCat.of σ).map f :=
      (CategoryTheory.Quotient.functor (structRel σ)).map_comp
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj _) ((Paths.of V).map f)
    have hU : (CategoryTheory.Quotient.functor (unitEquivRel
          (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.unit (V := V)))).map
        (embedOrigPath (p.cons f) :
          (Paths.of (UnitCompletion V)).obj (UnitCompletion.of a) ⟶
          (Paths.of (UnitCompletion V)).obj (UnitCompletion.of _)) =
        (CategoryTheory.Quotient.functor (unitEquivRel
          (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.unit (V := V)))).map
          (embedOrigPath p :
            (Paths.of (UnitCompletion V)).obj (UnitCompletion.of a) ⟶
            (Paths.of (UnitCompletion V)).obj (UnitCompletion.of _)) ≫
        (StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
          (UnitCompletion.unit (V := V))).map (.orig f) :=
      (CategoryTheory.Quotient.functor _).map_comp
        (embedOrigPath p : (Paths.of (UnitCompletion V)).obj (UnitCompletion.of a) ⟶ _)
        ((Paths.of (UnitCompletion V)).map (.orig f))
    have hG : (isoStructCat hYBM hInv hLND).inverse.map
        ((CategoryTheory.Quotient.functor (structRel σ)).map
          (p : (Paths.of V).obj a ⟶ (Paths.of V).obj _) ≫ (StructCat.of σ).map f) =
        (isoStructCat hYBM hInv hLND).inverse.map
          ((CategoryTheory.Quotient.functor (structRel σ)).map
            (p : (Paths.of V).obj a ⟶ (Paths.of V).obj _)) ≫
        (isoStructCat hYBM hInv hLND).inverse.map ((StructCat.of σ).map f) :=
      (isoStructCat hYBM hInv hLND).inverse.map_comp _ _
    have hL := (congrArg (isoStructCat hYBM hInv hLND).inverse.map hS).trans hG
    have hM1 := congrArg ((isoStructCat hYBM hInv hLND).inverse.map
      ((CategoryTheory.Quotient.functor (structRel σ)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj _)) ≫ ·)
      (isoStructCat_inverse_map hYBM hInv hLND f)
    have hM2 := congrArg (· ≫ (StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
      (UnitCompletion.unit (V := V))).map (.orig f)) ih
    exact hL.trans (hM1.trans (hM2.trans hU.symm))

theorem isoStructCat_inverse_map_inj (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : StructCat σ} {f g : X ⟶ Y}
    (h : (isoStructCat hYBM hInv hLND).inverse.map f =
      (isoStructCat hYBM hInv hLND).inverse.map g) : f = g := by
  have h1 := congrArg (isoStructCat hYBM hInv hLND).functor.map h
  rwa [isoStructCat_map_left_inv, isoStructCat_map_left_inv] at h1

theorem isoStructCat_inverse_of_map_inj (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} {x y : a ⟶ b}
    (h : (StructCat.of σ).map x = (StructCat.of σ).map y) : x = y := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  have h1 := congrArg (isoStructCat hYBM hInv hLND).inverse.map h
  rw [isoStructCat_inverse_map, isoStructCat_inverse_map] at h1
  exact UnitCompletion.orig_inj.mp (StructureCategory.iota_map_injective_of_isUnitalWeakRC
    (UnitCompletion.star (ybmStar hLND)) (unitCompletion_isUnitalWeakRC_ybmStar hYBM hInv hLND) h1)

theorem isoStructCat_inverse_of_map_ne_id (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a : V} (x : a ⟶ a) :
    (StructCat.of σ).map x ≠ 𝟙 ((StructCat.of σ).obj a) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  intro h
  have h1 := congrArg (isoStructCat hYBM hInv hLND).inverse.map h
  rw [isoStructCat_inverse_map, (isoStructCat hYBM hInv hLND).inverse.map_id] at h1
  change (StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
    (UnitCompletion.unit (V := V))).map (.orig x) = 𝟙 _ at h1
  exact StructureCategory.iota_map_ne_id_of_not_isUnitEdge (UnitCompletion.star (ybmStar hLND))
    (UnitCompletion.isUnitFamily (ybmStar hLND))
    (by rw [← UnitCompletion.isUnit_iff_isUnitEdge]; exact (UnitCompletion.isUnit_orig x).mp) h1

/-- Quadratic isoperimetric rewrite bound for `ybmStarRel hLND` via the unit completion. -/
theorem exists_elemStepN_ybmStarRel_of_eq (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} (p q : Quiver.Path a b)
    (hpq : (CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) =
      (CategoryTheory.Quotient.functor (ybmStarRel hLND)).map
        (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) :
    ∃ m ≤ 2 * (p.length + q.length) ^ 2, ElemStepN (ybmStarRel hLND) m
      (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
      (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  have hsc := congrArg (structCatEquivYBMQuot hInv hLND).inverse.map hpq
  rw [structCatEquivYBMQuot_inverse_map, structCatEquivYBMQuot_inverse_map] at hsc
  have huc := congrArg (isoStructCat hYBM hInv hLND).inverse.map hsc
  rw [isoStructCat_inverse_map_path, isoStructCat_inverse_map_path] at huc
  have heq := (unitEquiv_iff_quotient_eq (UnitCompletion.star (ybmStar hLND))
    (UnitCompletion.isUnitFamily (ybmStar hLND)) (embedOrigPath p) (embedOrigPath q)).mp huc
  obtain ⟨n, hn, hsteps⟩ := elemStepN_structPresWithUnitsRel_of_unitEquiv
    (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.isUnitFamily (ybmStar hLND)) heq
  obtain ⟨m, hm, hmy⟩ := elemStepN_ybmStarRel_of_structPresWithUnitsRel hLND hsteps
  change ElemStepN (ybmStarRel hLND) m
    (stripUnitPath (embedOrigPath p) : Quiver.Path a b)
    (stripUnitPath (embedOrigPath q) : Quiver.Path a b) at hmy
  rw [stripUnitPath_embedOrigPath, stripUnitPath_embedOrigPath] at hmy
  rw [embedOrigPath_length, embedOrigPath_length] at hn
  refine ⟨m, ?_, hmy⟩
  have h1 : p.length + q.length ≤ (p.length + q.length) ^ 2 :=
    Nat.le_self_pow (by omega : 2 ≠ 0) _
  have h2 : 2 * p.length * q.length ≤ (p.length + q.length) ^ 2 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm q.length p.length,
      Nat.two_mul, Nat.add_mul]
    have := two_mul_le_add_sq p.length q.length
    rw [Nat.pow_two, Nat.pow_two, Nat.two_mul, Nat.add_mul] at this
    omega
  omega

end UnitCompletionEquiv

end Papers.arxiv_2503_10327
