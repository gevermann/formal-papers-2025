module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "In between myth and
   reality: AI for math -- a case study in category theory", arXiv:2504.13360 (v1),
   https://arxiv.org/abs/2504.13360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.MorphismProperty.InclusionSystem
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Pullbacks of Abstract Inclusions in Inclusion Systems

This module formalizes the inclusion-system pullback theorem and its step-by-step proof from
Răzvan Diaconescu's article *In between myth and reality: AI for math -- a case study in category
theory* (`arXiv:2504.13360v1`). Reusing the canonical inclusion-system typeclass
`CategoryTheory.MorphismProperty.IsInclusionFactorization`, we show under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) that any cospan of abstract inclusions admitting a
pullback admits a strictly unique pullback cone whose projections are abstract inclusions.

## Main declarations
- `Papers.arxiv_2504_13360.isInclusionFactorization_paper_iff`: equivalence between
  `IsInclusionFactorization` and the broad-subcategory, partial-order, and strict unique
  `(E, I)`-factorization axioms.
- `Papers.arxiv_2504_13360.factorFst`, `Papers.arxiv_2504_13360.diagonalFiller`,
  `Papers.arxiv_2504_13360.diagonalFiller_mem_incl`: canonical `(E, I)`-factorization of the
  first projection of a pullback cone, diagonal fill-in against the second cospan leg, and proof
  that the diagonal filler is an abstract inclusion.
- `Papers.arxiv_2504_13360.inclusivePullbackCone`,
  `Papers.arxiv_2504_13360.inclusivePullbackCone_isLimit`: constructed pullback cone of abstract
  inclusions and verification of its limit universal property via monicity of abstract inclusions.
- `Papers.arxiv_2504_13360.pullbackCone_eq_of_isLimit_of_mem_incl`,
  `Papers.arxiv_2504_13360.existsUnique_inclusive_pullback_of_isLimit`,
  `Papers.arxiv_2504_13360.existsUnique_inclusive_pullbackCone`,
  `Papers.arxiv_2504_13360.existsUnique_inclusive_isPullback`,
  `Papers.arxiv_2504_13360.inclusive_isPullback_legs_uniq`: strict uniqueness of limit pullback
  cones of abstract inclusions, existence-and-uniqueness theorems for cones and `IsPullback`
  squares, and uniqueness of the inclusive projection legs.

## Source correspondence
All labels and line numbers below refer to `AIcat.tex`
(`arXiv:2504.13360v1`):
- `\label{inc-sys-dfn}` (lines 205–228): `isInclusionFactorization_paper_iff` links the broad
  subcategory (`IsMultiplicative`), partial-order (`inc_subsingleton`, `inc_antisymm`), and unique
  `(E, I)`-factorization conditions directly to `IsInclusionFactorization`.
- `\label{prob-sec}` (lines 240–322):
  - Step 2 (lines 263–271): `factorFst`, `factorFst_def`, `factorFst_fac`, `factorFst_hi`,
    `factorFst_hp`.
  - Step 3 (lines 274–283): `diagonalFiller`, `diagonalFiller_def`, `diagonalFiller_fac_left`,
    `diagonalFiller_fac_right`, `diagonalFiller_uniq`.
  - Step 4 (lines 285–287): `diagonalFiller_mem_incl`, `mono_diagonalFiller`.
  - Step 5 (lines 289–311): `inclusivePullbackCone`, `inclusivePullbackCone_def`,
    `inclusivePullbackCone_pt`, `inclusivePullbackCone_fst`, `inclusivePullbackCone_snd`,
    `inclusivePullbackCone_fst_mem_incl`, `inclusivePullbackCone_snd_mem_incl`,
    `inclusivePullbackCone_isLimit`, `inclusivePullbackCone_isLimit_lift`.
  - Step 6 (lines 313–322): `pullbackCone_eq_of_isLimit_of_mem_incl`.
  - Problem statement (lines 244–248): `existsUnique_inclusive_pullback_of_isLimit`,
    `existsUnique_inclusive_pullbackCone`, `existsUnique_inclusive_isPullback`,
    `inclusive_isPullback_eq`, `inclusive_isPullback_legs_uniq`.

## Formalization Notes
None.
-/

public section

universe v u

namespace Papers.arxiv_2504_13360

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MorphismProperty

section InclusionSystemEquiv

variable {C : Type u} [Category.{v} C]

private lemma mapFactorizationData_i_eq {W₁ W₂ : MorphismProperty C}
    {X Y : C} {f : X ⟶ Y} {d₁ d₂ : MapFactorizationData W₁ W₂ f} (hd : d₁ = d₂) :
    d₁.i ≫ eqToHom (congrArg MapFactorizationData.Z hd) = d₂.i := by
  cases hd
  simp

/-- Equivalence between `IsInclusionFactorization I E` and the paper's formulation:
multiplicative classes `I` and `E`, thinness and object-antisymmetry of `I`, and strict unique
`(E, I)`-factorization for every morphism in `C`. -/
theorem isInclusionFactorization_paper_iff (I E : MorphismProperty C) :
    IsInclusionFactorization I E ↔
      I.IsMultiplicative ∧ E.IsMultiplicative ∧
        (∀ ⦃X Y : C⦄ {f g : X ⟶ Y}, I f → I g → f = g) ∧
        (∀ ⦃X Y : C⦄ {f : X ⟶ Y} {g : Y ⟶ X}, I f → I g → X = Y) ∧
        ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃! _ : MapFactorizationData E I f, True := by
  constructor
  · intro h
    refine ⟨h.inc_mul, h.surj_mul, fun _ _ _ _ hf hg ↦ h.inc_subsingleton hf hg,
      fun _ _ _ _ hf hg ↦ h.inc_antisymm hf hg, fun _ _ f ↦ ?_⟩
    exact ⟨Classical.choice (h.nonempty_mapFactorizationData f), trivial,
      fun d _ ↦ @Subsingleton.elim _ (mapFactorizationData_subsingleton I E f) d _⟩
  · rintro ⟨hinc, hsurj, hsub, hanti, hu⟩
    refine
      { nonempty_mapFactorizationData := fun f ↦ ⟨(hu f).choose⟩
        inc_mul := hinc
        surj_mul := hsurj
        inc_subsingleton := fun hf hg ↦ hsub hf hg
        inc_antisymm := fun hf hg ↦ hanti hf hg
        factor_unique := fun {X Y Z₁ Z₂ e₁ i₁ e₂ i₂} he₁ hi₁ he₂ hi₂ w ↦ ?_ }
    let d₁ : MapFactorizationData E I (e₁ ≫ i₁) :=
      { Z := Z₁, i := e₁, p := i₁, fac := rfl, hi := he₁, hp := hi₁ }
    let d₂ : MapFactorizationData E I (e₁ ≫ i₁) :=
      { Z := Z₂, i := e₂, p := i₂, fac := w.symm, hi := he₂, hp := hi₂ }
    have hd : d₁ = d₂ :=
      ((hu (e₁ ≫ i₁)).choose_spec.2 d₁ trivial).trans
        ((hu (e₁ ≫ i₁)).choose_spec.2 d₂ trivial).symm
    exact ⟨congrArg MapFactorizationData.Z hd, mapFactorizationData_i_eq hd⟩

end InclusionSystemEquiv

section PullbackConstruction

variable {C : Type u} [Category.{v} C]

/-- Canonical `(E, I)`-factorization of the first projection `c₀.fst` of a pullback cone. -/
noncomputable def factorFst (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (c₀ : PullbackCone i₁ i₂) :
    MapFactorizationData E I c₀.fst :=
  incFactorization I E c₀.fst

/-- Definitional characterization of `factorFst`. -/
theorem factorFst_def (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (c₀ : PullbackCone i₁ i₂) :
    factorFst I E c₀ = incFactorization I E c₀.fst :=
  (rfl)

/-- Factorization identity for `factorFst`: `(factorFst I E c₀).i ≫ (factorFst I E c₀).p =
c₀.fst`. -/
theorem factorFst_fac (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (c₀ : PullbackCone i₁ i₂) :
    (factorFst I E c₀).i ≫ (factorFst I E c₀).p = c₀.fst :=
  (factorFst I E c₀).fac

/-- The first factor of `factorFst I E c₀` belongs to the abstract surjection class `E`. -/
theorem factorFst_hi (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (c₀ : PullbackCone i₁ i₂) :
    E (factorFst I E c₀).i :=
  (factorFst I E c₀).hi

/-- The second factor of `factorFst I E c₀` belongs to the inclusion class `I`. -/
theorem factorFst_hp (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (c₀ : PullbackCone i₁ i₂) :
    I (factorFst I E c₀).p :=
  (factorFst I E c₀).hp

/-- Unique diagonal filler `(factorFst I E c₀).Z ⟶ A₂` obtained by diagonal fill-in for the
abstract surjection `(factorFst I E c₀).i ∈ E` against the inclusion `i₂ ∈ I`. -/
noncomputable def diagonalFiller (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    (factorFst I E c₀).Z ⟶ A₂ :=
  (IsInclusionFactorization.diagonal_fill I E (factorFst_hi I E c₀) hi₂
    (by rw [← assoc, (factorFst I E c₀).fac, c₀.condition])).choose

/-- Definitional characterization of `diagonalFiller` via `diagonal_fill`. -/
theorem diagonalFiller_def (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂)
    (hsq : (factorFst I E c₀).i ≫ ((factorFst I E c₀).p ≫ i₁) = c₀.snd ≫ i₂) :
    diagonalFiller I E hi₂ c₀ =
      (IsInclusionFactorization.diagonal_fill I E (factorFst_hi I E c₀) hi₂ hsq).choose :=
  (rfl)

/-- Left triangle commutativity for `diagonalFiller`:
`(factorFst I E c₀).i ≫ diagonalFiller I E hi₂ c₀ = c₀.snd`. -/
@[reassoc (attr := simp)]
theorem diagonalFiller_fac_left (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    (factorFst I E c₀).i ≫ diagonalFiller I E hi₂ c₀ = c₀.snd :=
  (IsInclusionFactorization.diagonal_fill I E (factorFst_hi I E c₀) hi₂
    (by rw [← assoc, (factorFst I E c₀).fac, c₀.condition])).choose_spec.1.1

/-- Right triangle commutativity for `diagonalFiller`:
`diagonalFiller I E hi₂ c₀ ≫ i₂ = (factorFst I E c₀).p ≫ i₁`. -/
@[reassoc (attr := simp)]
theorem diagonalFiller_fac_right (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    diagonalFiller I E hi₂ c₀ ≫ i₂ = (factorFst I E c₀).p ≫ i₁ :=
  (IsInclusionFactorization.diagonal_fill I E (factorFst_hi I E c₀) hi₂
    (by rw [← assoc, (factorFst I E c₀).fac, c₀.condition])).choose_spec.1.2

/-- Uniqueness of `diagonalFiller`: any morphism making both triangles commute equals
`diagonalFiller I E hi₂ c₀`. -/
theorem diagonalFiller_uniq (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) {h : (factorFst I E c₀).Z ⟶ A₂}
    (hleft : (factorFst I E c₀).i ≫ h = c₀.snd)
    (hright : h ≫ i₂ = (factorFst I E c₀).p ≫ i₁) :
    h = diagonalFiller I E hi₂ c₀ :=
  (IsInclusionFactorization.diagonal_fill I E (factorFst_hi I E c₀) hi₂
    (by rw [← assoc, (factorFst I E c₀).fac, c₀.condition])).choose_spec.2 h ⟨hleft, hright⟩

/-- The diagonal filler `diagonalFiller I E hi₂ c₀` belongs to the inclusion class `I`,
established by comparing its `(E, I)`-factorization postcomposed with `i₂` against
`(d.Z, 𝟙 d.Z, d.p ≫ i₁)`. -/
theorem diagonalFiller_mem_incl (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₁ : I i₁) (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    I (diagonalFiller I E hi₂ c₀) := by
  let d := factorFst I E c₀
  let h := diagonalFiller I E hi₂ c₀
  let dh := incFactorization I E h
  let d₁ : MapFactorizationData E I (h ≫ i₂) :=
    { Z := dh.Z
      i := dh.i
      p := dh.p ≫ i₂
      fac := by rw [← assoc, dh.fac]
      hi := dh.hi
      hp := IsInclusionFactorization.inc_comp (surj := E) dh.hp hi₂ }
  let d₂ : MapFactorizationData E I (h ≫ i₂) :=
    { Z := d.Z
      i := 𝟙 d.Z
      p := d.p ≫ i₁
      fac := by rw [id_comp, diagonalFiller_fac_right]
      hi := IsInclusionFactorization.surj_id I E d.Z
      hp := IsInclusionFactorization.inc_comp (surj := E) d.hp hi₁ }
  have hd : d₁ = d₂ :=
    @Subsingleton.elim _ (mapFactorizationData_subsingleton I E (h ≫ i₂)) d₁ d₂
  let hZ : dh.Z = d.Z := congrArg MapFactorizationData.Z hd
  have he_eq : dh.i ≫ eqToHom hZ = 𝟙 d.Z := mapFactorizationData_i_eq hd
  have hdi : dh.i = eqToHom hZ.symm := by
    calc
      dh.i = (dh.i ≫ eqToHom hZ) ≫ eqToHom hZ.symm := by simp [assoc]
      _ = 𝟙 d.Z ≫ eqToHom hZ.symm := by rw [he_eq]
      _ = eqToHom hZ.symm := id_comp _
  have hfac : h = eqToHom hZ.symm ≫ dh.p := by
    calc
      h = dh.i ≫ dh.p := dh.fac.symm
      _ = eqToHom hZ.symm ≫ dh.p := by rw [hdi]
  change I h
  rw [hfac]
  exact IsInclusionFactorization.inc_comp (surj := E)
    (IsInclusionFactorization.inc_eqToHom I E hZ.symm) dh.hp

/-- The diagonal filler `diagonalFiller I E hi₂ c₀` is a monomorphism. -/
theorem mono_diagonalFiller (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₁ : I i₁) (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    Mono (diagonalFiller I E hi₂ c₀) :=
  IsInclusionFactorization.mono_of_inc I E (diagonalFiller_mem_incl I E hi₁ hi₂ c₀)

/-- Pullback cone over `(i₁, i₂)` obtained from `c₀` by factoring `c₀.fst` and taking the
unique diagonal filler for `c₀.snd`. -/
@[expose] noncomputable def inclusivePullbackCone
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) : PullbackCone i₁ i₂ :=
  PullbackCone.mk (factorFst I E c₀).p (diagonalFiller I E hi₂ c₀)
    (diagonalFiller_fac_right I E hi₂ c₀).symm

/-- Definitional characterization of `inclusivePullbackCone`. -/
theorem inclusivePullbackCone_def (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    inclusivePullbackCone I E hi₂ c₀ =
      PullbackCone.mk (factorFst I E c₀).p (diagonalFiller I E hi₂ c₀)
        (diagonalFiller_fac_right I E hi₂ c₀).symm :=
  rfl

/-- The apex of `inclusivePullbackCone I E hi₂ c₀` is `(factorFst I E c₀).Z`. -/
@[simp]
theorem inclusivePullbackCone_pt (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    (inclusivePullbackCone I E hi₂ c₀).pt = (factorFst I E c₀).Z :=
  rfl

/-- The first projection of `inclusivePullbackCone I E hi₂ c₀` is `(factorFst I E c₀).p`. -/
@[simp]
theorem inclusivePullbackCone_fst (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    (inclusivePullbackCone I E hi₂ c₀).fst = (factorFst I E c₀).p :=
  rfl

/-- The second projection of `inclusivePullbackCone I E hi₂ c₀` is
`diagonalFiller I E hi₂ c₀`. -/
@[simp]
theorem inclusivePullbackCone_snd (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    (inclusivePullbackCone I E hi₂ c₀).snd = diagonalFiller I E hi₂ c₀ :=
  rfl

/-- The first projection of `inclusivePullbackCone I E hi₂ c₀` belongs to `I`. -/
theorem inclusivePullbackCone_fst_mem_incl
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    I (inclusivePullbackCone I E hi₂ c₀).fst :=
  factorFst_hp I E c₀

/-- The second projection of `inclusivePullbackCone I E hi₂ c₀` belongs to `I` whenever
`i₁ ∈ I`. -/
theorem inclusivePullbackCone_snd_mem_incl
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₁ : I i₁) (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) :
    I (inclusivePullbackCone I E hi₂ c₀).snd :=
  diagonalFiller_mem_incl I E hi₁ hi₂ c₀

/-- If `c₀` is a limit pullback cone over `(i₁, i₂)` and `i₂ ∈ I`, then
`inclusivePullbackCone I E hi₂ c₀` is a limit pullback cone, with mediating morphism `g ≫ e₁`
where `g` is the mediating morphism into `c₀`. -/
noncomputable def inclusivePullbackCone_isLimit
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) (hc₀ : IsLimit c₀) :
    IsLimit (inclusivePullbackCone I E hi₂ c₀) :=
  PullbackCone.isLimitAux (inclusivePullbackCone I E hi₂ c₀)
    (fun s ↦ PullbackCone.IsLimit.lift hc₀ s.fst s.snd s.condition ≫ (factorFst I E c₀).i)
    (fun s ↦ by
      change (PullbackCone.IsLimit.lift hc₀ s.fst s.snd s.condition ≫
        (factorFst I E c₀).i) ≫ (factorFst I E c₀).p = s.fst
      rw [assoc, (factorFst I E c₀).fac, PullbackCone.IsLimit.lift_fst])
    (fun s ↦ by
      change (PullbackCone.IsLimit.lift hc₀ s.fst s.snd s.condition ≫
        (factorFst I E c₀).i) ≫ diagonalFiller I E hi₂ c₀ = s.snd
      rw [assoc, diagonalFiller_fac_left, PullbackCone.IsLimit.lift_snd])
    (fun s m hm ↦ by
      have hmono : Mono (factorFst I E c₀).p :=
        IsInclusionFactorization.mono_of_inc I E (factorFst_hp I E c₀)
      let m' : s.pt ⟶ (factorFst I E c₀).Z := m
      change m' = _
      refine (@cancel_mono _ _ _ _ _ (factorFst I E c₀).p hmono _ _).mp ?_
      have hleft : m' ≫ (factorFst I E c₀).p = s.fst := by
        simpa [m', PullbackCone.π_app_left] using hm WalkingCospan.left
      rw [hleft]
      change s.fst = (PullbackCone.IsLimit.lift hc₀ s.fst s.snd s.condition ≫
        (factorFst I E c₀).i) ≫ (factorFst I E c₀).p
      rw [assoc, (factorFst I E c₀).fac, PullbackCone.IsLimit.lift_fst])

/-- Mediating morphism formula for `inclusivePullbackCone_isLimit`. -/
theorem inclusivePullbackCone_isLimit_lift
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) (hc₀ : IsLimit c₀) (s : PullbackCone i₁ i₂) :
    (inclusivePullbackCone_isLimit I E hi₂ c₀ hc₀).lift s =
      PullbackCone.IsLimit.lift hc₀ s.fst s.snd s.condition ≫ (factorFst I E c₀).i :=
  (rfl)

/-- Strict uniqueness of limit pullback cones whose projections lie in `I`: any two limit
pullback cones over `(i₁, i₂)` with both projections in `I` are strictly equal. -/
theorem pullbackCone_eq_of_isLimit_of_mem_incl
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀}
    {c₁ c₂ : PullbackCone i₁ i₂} (hc₁ : IsLimit c₁) (hc₂ : IsLimit c₂)
    (hc₁_fst : I c₁.fst) (hc₁_snd : I c₁.snd)
    (hc₂_fst : I c₂.fst) (hc₂_snd : I c₂.snd) :
    c₁ = c₂ := by
  let u : c₁.pt ⟶ c₂.pt := PullbackCone.IsLimit.lift hc₂ c₁.fst c₁.snd c₁.condition
  let v : c₂.pt ⟶ c₁.pt := PullbackCone.IsLimit.lift hc₁ c₂.fst c₂.snd c₂.condition
  have hu_mem : I u :=
    IsInclusionFactorization.inc_of_comp_inc I E hc₂_fst
      ((PullbackCone.IsLimit.lift_fst hc₂ c₁.fst c₁.snd c₁.condition).symm ▸ hc₁_fst)
  have hv_mem : I v :=
    IsInclusionFactorization.inc_of_comp_inc I E hc₁_snd
      ((PullbackCone.IsLimit.lift_snd hc₁ c₂.fst c₂.snd c₂.condition).symm ▸ hc₂_snd)
  have hpt : c₁.pt = c₂.pt :=
    IsInclusionFactorization.inc_antisymm (inc := I) (surj := E) hu_mem hv_mem
  have hu_eq : u = eqToHom hpt :=
    IsInclusionFactorization.inc_subsingleton (inc := I) (surj := E)
      hu_mem (IsInclusionFactorization.inc_eqToHom I E hpt)
  have hfst : eqToHom hpt ≫ c₂.fst = c₁.fst := by
    rw [← hu_eq]
    exact PullbackCone.IsLimit.lift_fst hc₂ c₁.fst c₁.snd c₁.condition
  have hsnd : eqToHom hpt ≫ c₂.snd = c₁.snd := by
    rw [← hu_eq]
    exact PullbackCone.IsLimit.lift_snd hc₂ c₁.fst c₁.snd c₁.condition
  rcases c₁ with ⟨P₁, π₁⟩
  rcases c₂ with ⟨P₂, π₂⟩
  dsimp only at hpt
  subst hpt
  simp only [eqToHom_refl, id_comp] at hfst hsnd
  congr 1
  ext j
  rcases j with _ | (_ | _)
  · have hw₁ := ({ pt := P₁, π := π₁ } : PullbackCone i₁ i₂).w WalkingCospan.Hom.inl
    have hw₂ := ({ pt := P₁, π := π₂ } : PullbackCone i₁ i₂).w WalkingCospan.Hom.inl
    simpa [PullbackCone.π_app_left] using
      hw₁.symm.trans ((congrArg (· ≫ i₁) hfst.symm).trans hw₂)
  · exact hfst.symm
  · exact hsnd.symm

/-- Given any limit pullback cone `c₀` over a cospan `(i₁, i₂)` of abstract inclusions, there
exists a strictly unique limit pullback cone over `(i₁, i₂)` whose projections belong to `I`. -/
theorem existsUnique_inclusive_pullback_of_isLimit
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀} (hi₁ : I i₁) (hi₂ : I i₂)
    (c₀ : PullbackCone i₁ i₂) (hc₀ : IsLimit c₀) :
    ∃! c : PullbackCone i₁ i₂, Nonempty (IsLimit c) ∧ I c.fst ∧ I c.snd := by
  refine ⟨inclusivePullbackCone I E hi₂ c₀,
    ⟨⟨inclusivePullbackCone_isLimit I E hi₂ c₀ hc₀⟩,
      inclusivePullbackCone_fst_mem_incl I E hi₂ c₀,
      inclusivePullbackCone_snd_mem_incl I E hi₁ hi₂ c₀⟩, ?_⟩
  rintro c ⟨⟨hc⟩, hc_fst, hc_snd⟩
  exact pullbackCone_eq_of_isLimit_of_mem_incl I E hc
    (inclusivePullbackCone_isLimit I E hi₂ c₀ hc₀)
    hc_fst hc_snd
    (inclusivePullbackCone_fst_mem_incl I E hi₂ c₀)
    (inclusivePullbackCone_snd_mem_incl I E hi₁ hi₂ c₀)

/-- Every cospan of abstract inclusions admitting a pullback admits a strictly unique limit
pullback cone whose projections are abstract inclusions. -/
theorem existsUnique_inclusive_pullbackCone
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} (i₁ : A₁ ⟶ C₀) (i₂ : A₂ ⟶ C₀)
    (hi₁ : I i₁) (hi₂ : I i₂) [HasPullback i₁ i₂] :
    ∃! c : PullbackCone i₁ i₂, Nonempty (IsLimit c) ∧ I c.fst ∧ I c.snd :=
  existsUnique_inclusive_pullback_of_isLimit I E hi₁ hi₂
    (pullback.cone i₁ i₂) (pullback.isLimit i₁ i₂)

/-- Every cospan of abstract inclusions admitting a pullback admits a strictly unique apex object
`P` that forms a pullback square whose legs `p₁ : P ⟶ A₁` and `p₂ : P ⟶ A₂` lie in `I`. -/
theorem existsUnique_inclusive_isPullback
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ : C} (i₁ : A₁ ⟶ C₀) (i₂ : A₂ ⟶ C₀)
    (hi₁ : I i₁) (hi₂ : I i₂) [HasPullback i₁ i₂] :
    ∃! P : C, ∃ (p₁ : P ⟶ A₁) (p₂ : P ⟶ A₂), I p₁ ∧ I p₂ ∧ IsPullback p₁ p₂ i₁ i₂ := by
  obtain ⟨c, ⟨⟨hc⟩, hc_fst, hc_snd⟩, hc_uniq⟩ :=
    existsUnique_inclusive_pullbackCone I E i₁ i₂ hi₁ hi₂
  refine ⟨c.pt, ⟨c.fst, c.snd, hc_fst, hc_snd, IsPullback.of_isLimit hc⟩, ?_⟩
  rintro P' ⟨p₁, p₂, hp₁, hp₂, hpb⟩
  have hc' : PullbackCone.mk p₁ p₂ hpb.w = c :=
    hc_uniq (PullbackCone.mk p₁ p₂ hpb.w) ⟨hpb.isLimit', by simpa using hp₁, by simpa using hp₂⟩
  exact congrArg Cone.pt hc'

private lemma cone_fst_eq_of_eq {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀}
    {c₁ c₂ : PullbackCone i₁ i₂} (hc : c₁ = c₂) :
    c₁.fst = eqToHom (congrArg Cone.pt hc) ≫ c₂.fst := by
  subst hc
  simp

private lemma cone_snd_eq_of_eq {A₁ A₂ C₀ : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀}
    {c₁ c₂ : PullbackCone i₁ i₂} (hc : c₁ = c₂) :
    c₁.snd = eqToHom (congrArg Cone.pt hc) ≫ c₂.snd := by
  subst hc
  simp

/-- Any two inclusive pullback squares over the same cospan have equal apex objects and
corresponding legs differing only by the `eqToHom` transport of that equality. -/
theorem inclusive_isPullback_eq
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ P P' : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀}
    {p₁ : P ⟶ A₁} {p₂ : P ⟶ A₂} {p₁' : P' ⟶ A₁} {p₂' : P' ⟶ A₂}
    (hp₁ : I p₁) (hp₂ : I p₂) (hpb : IsPullback p₁ p₂ i₁ i₂)
    (hp₁' : I p₁') (hp₂' : I p₂') (hpb' : IsPullback p₁' p₂' i₁ i₂) :
    ∃ hP : P = P', p₁ = eqToHom hP ≫ p₁' ∧ p₂ = eqToHom hP ≫ p₂' := by
  have hcone : PullbackCone.mk p₁ p₂ hpb.w = PullbackCone.mk p₁' p₂' hpb'.w :=
    pullbackCone_eq_of_isLimit_of_mem_incl I E hpb.isLimit hpb'.isLimit
      (by simpa using hp₁) (by simpa using hp₂) (by simpa using hp₁') (by simpa using hp₂')
  exact ⟨congrArg Cone.pt hcone, cone_fst_eq_of_eq hcone, cone_snd_eq_of_eq hcone⟩

/-- Uniqueness of the inclusive projection legs on a common apex `P`: any two inclusive pullback
squares `(p₁, p₂)` and `(p₁', p₂')` with apex `P` over `(i₁, i₂)` have equal legs. -/
theorem inclusive_isPullback_legs_uniq
    (I E : MorphismProperty C) [IsInclusionFactorization I E]
    {A₁ A₂ C₀ P : C} {i₁ : A₁ ⟶ C₀} {i₂ : A₂ ⟶ C₀}
    {p₁ p₁' : P ⟶ A₁} {p₂ p₂' : P ⟶ A₂}
    (hp₁ : I p₁) (hp₂ : I p₂) (hpb : IsPullback p₁ p₂ i₁ i₂)
    (hp₁' : I p₁') (hp₂' : I p₂') (hpb' : IsPullback p₁' p₂' i₁ i₂) :
    p₁ = p₁' ∧ p₂ = p₂' := by
  obtain ⟨hP, hp₁_eq, hp₂_eq⟩ := inclusive_isPullback_eq I E hp₁ hp₂ hpb hp₁' hp₂' hpb'
  simpa using And.intro hp₁_eq hp₂_eq

end PullbackConstruction

end Papers.arxiv_2504_13360
