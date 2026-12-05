module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pugh, Jo Grundy, Corina Cirstea, and
   Nick Harris, "Learning Is a Kan Extension", arXiv:2502.13810,
   https://arxiv.org/abs/2502.13810. Original paper copyright (c) 2025 Matthew Pugh, Jo Grundy,
   Corina Cirstea, and Nick Harris, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Bicategory.Kan.HasKan
public import Papers.arxiv_2502_13810.Background

/-!
# Error: Set-Theoretic and Categorical Error Minimisation, Adjoints, and Kan Extensions

Formalization of Section 3 (`sections/error.tex`) of Matthew Pugh, Jo Grundy, Corina Cirstea, and
Nick Harris, *Learning Is a Kan Extension* (`arXiv:2502.13810`).

## Main declarations

### Set-theoretic error minimisation
* `Papers.arxiv_2502_13810.IsSetErrorFn`: reflexivity condition `d = d' → Err d d' = 0` for a
  bivariate nonnegative error function `Err : D → D → ℝ≥0`.
* `Papers.arxiv_2502_13810.IsSetGlobalMinimiser`: `x : M` is a global error minimiser with
  respect to `d : D` under `Inf : M → D` and `Err : D → D → ℝ≥0`.
* `Papers.arxiv_2502_13810.isSetGlobalMinimiser_of_eq`: any model `x` with `Inf x = d` is a global
  error minimiser whenever `IsSetErrorFn Err`.

### Categorical error comparison and error minimisation
* `Papers.arxiv_2502_13810.ErrorLe`, `Papers.arxiv_2502_13810.errorLe_refl`,
  `Papers.arxiv_2502_13810.errorLe_trans`, `Papers.arxiv_2502_13810.isPreorder_errorLe`,
  `Papers.arxiv_2502_13810.errorPreorder`: preorder on pairs `(x, y) : D × D` induced by a lax
  2-functor `Err : LocallyDiscrete D ⥤ᴸ S` into a single-object bicategory `S`.
* `Papers.arxiv_2502_13810.IsCatGlobalMinimiser`: `x : M` is a categorical global error minimiser
  with respect to `d : D` under `Inf : M ⥤ D` and `Err : LocallyDiscrete D ⥤ᴸ S`.

### Left adjoints and sufficient existence conditions
* `Papers.arxiv_2502_13810.isCatGlobalMinimiser_of_adjunction`,
  `Papers.arxiv_2502_13810.isCatGlobalMinimiser_of_isTriangleAdjunction`: whenever `Alg ⊣ Inf`,
  `Alg.obj d` is a global error minimiser with respect to `d` for any `S`-flavoured error `Err`
  where `S` has bottom identity.
* `Papers.arxiv_2502_13810.isCatGlobalMinimiser_forall_err_of_adjunction`,
  `Papers.arxiv_2502_13810.isCatGlobalMinimiser_forall_err_of_isRightAdjoint`: error independence
  of the left adjoint across all targets `S` with bottom identity and all
  `Err : LocallyDiscrete D ⥤ᴸ S`.
* `Papers.arxiv_2502_13810.exists_isCatGlobalMinimiser_of_solutionSetCondition`,
  `Papers.arxiv_2502_13810.exists_isCatGlobalMinimiser_of_isCoseparating`,
  `Papers.arxiv_2502_13810.isCatGlobalMinimiser_of_isInitial_structuredArrow`: sufficient
  conditions via the General and Special Adjoint Functor Theorems and comma-category initiality.

### Extension representation and Kan extensions as error minimisers
* `Papers.arxiv_2502_13810.ErrorBicatObj`, `Papers.arxiv_2502_13810.ErrorBicat`,
  `Papers.arxiv_2502_13810.ErrorBicat.iota`, `Papers.arxiv_2502_13810.catErrorBicat`:
  three-object strict 2-category presenting any functor `Inf : M ⥤ D` as precomposition
  `CategoryTheory.Bicategory.precomp τ ι` along `ι : δ ⟶ μ`.
* `Papers.arxiv_2502_13810.isCatGlobalMinimiser_of_isWeakKan`,
  `Papers.arxiv_2502_13810.isCatGlobalMinimiser_of_isKan`,
  `Papers.arxiv_2502_13810.isCatGlobalMinimiser_lan`: in any bicategory, a weak (hence any) left
  Kan extension `Lan_ι d` is a global error minimiser for `CategoryTheory.Bicategory.precomp τ ι`
  with respect to `d`.
* `Papers.arxiv_2502_13810.intCast_nnreal_setMinimiser_witness`,
  `Papers.arxiv_2502_13810.nnrealMaxCat_isCatGlobalMinimiser_of_isKan_witness`: concrete
  non-vacuity witnesses for set-theoretic rounding error on `ℤ → ℝ` and `NNRealMaxCat`-flavoured
  extensions.

## Source correspondence

* `sections/error.tex`, Definition 3.1 and Definition 3.2 (`Global Error Minimiser`, lines 4–20):
  `IsSetErrorFn`, `IsSetGlobalMinimiser`, `isSetGlobalMinimiser_of_eq`.
* `sections/error.tex`, Definition 3.3 (`S` Flavoured Error, lines 26–29): lax functor
  `Err : LocallyDiscrete D ⥤ᴸ S` with `[Bicategory S] [Subsingleton S]` and
  `[CategoryTheory.Bicategory.IsBottomIdentity S]`.
* `sections/error.tex`, Definition 3.4 and Proposition 3.6 (lines 42–59):
  `ErrorLe`, `errorLe_refl`, `errorLe_trans`, `isPreorder_errorLe`, `errorPreorder`.
* `sections/error.tex`, Definition 3.7 (lines 63–72):
  `IsCatGlobalMinimiser`.
* `sections/error.tex`, Theorem 3.9 (lines 81–100):
  `isCatGlobalMinimiser_of_adjunction`, `isCatGlobalMinimiser_of_isTriangleAdjunction`.
* `sections/error.tex`, Corollary 3.10 (lines 102–105):
  `isCatGlobalMinimiser_forall_err_of_adjunction`,
  `isCatGlobalMinimiser_forall_err_of_isRightAdjoint`.
* `sections/error.tex`, Corollary 3.12 (lines 121–124):
  `exists_isCatGlobalMinimiser_of_solutionSetCondition`,
  `exists_isCatGlobalMinimiser_of_isCoseparating`,
  `isCatGlobalMinimiser_of_isInitial_structuredArrow`.
* `sections/error.tex`, Proposition 3.13 and Remark 3.14 (lines 128–147):
  `CategoryTheory.Bicategory.precomp`, `ErrorBicatObj`, `ErrorBicat`, `ErrorBicat.iota`,
  `catErrorBicat`.
* `sections/error.tex`, Theorem 3.15 (`Kan Extensions are Error Minimisers`, lines 149–167):
  `isCatGlobalMinimiser_of_isWeakKan`, `isCatGlobalMinimiser_of_isKan`,
  `isCatGlobalMinimiser_lan`.
-/

@[expose] public section

namespace Papers.arxiv_2502_13810

open CategoryTheory
open scoped NNReal

universe u v w u₁ v₁ u₂ v₂ uD vD uS vS wS

section SetError

/-- Reflexivity property of a set-theoretic error function `Err : D → D → ℝ≥0`: equal inputs
incur zero error. -/
def IsSetErrorFn {D : Type u} (Err : D → D → ℝ≥0) : Prop :=
  ∀ d d' : D, d = d' → Err d d' = 0

/-- Definitional characterization of `IsSetErrorFn`. -/
@[simp, grind =]
theorem isSetErrorFn_iff {D : Type u} (Err : D → D → ℝ≥0) :
    IsSetErrorFn Err ↔ ∀ d d' : D, d = d' → Err d d' = 0 :=
  Iff.rfl

/-- Diagonal vanishing for an error function satisfying `IsSetErrorFn`. -/
theorem IsSetErrorFn.self {D : Type u} {Err : D → D → ℝ≥0} (hErr : IsSetErrorFn Err) (d : D) :
    Err d d = 0 :=
  hErr d d rfl

/-- An element `x : M` is a global error minimiser with respect to `d : D` for inference map
`Inf : M → D` and error `Err : D → D → ℝ≥0` when `Err d (Inf x) ≤ Err d (Inf m)` for all
`m : M`. -/
def IsSetGlobalMinimiser {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0)
    (d : D) (x : M) : Prop :=
  ∀ m : M, Err d (Inf x) ≤ Err d (Inf m)

/-- Definitional characterization of `IsSetGlobalMinimiser`. -/
@[simp, grind =]
theorem isSetGlobalMinimiser_iff {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0)
    (d : D) (x : M) :
    IsSetGlobalMinimiser Inf Err d x ↔ ∀ m : M, Err d (Inf x) ≤ Err d (Inf m) :=
  Iff.rfl

/-- Any model `x : M` achieving exact inference `Inf x = d` is a global error minimiser with
respect to `d` whenever `Err` vanishes on the diagonal. -/
theorem isSetGlobalMinimiser_of_eq {M : Type u₁} {D : Type u₂} {Inf : M → D}
    {Err : D → D → ℝ≥0} (hErr : IsSetErrorFn Err) {d : D} {x : M} (hx : Inf x = d) :
    IsSetGlobalMinimiser Inf Err d x := by
  intro m
  rw [hx, hErr.self d]
  exact zero_le

/-- Concrete witness for set-theoretic global error minimisation: rounding real numbers to `ℤ`
under absolute difference `|x - y|` attains minimum error at `1` (and `2`) for `3 / 2 : ℝ`, while
`0` is not a minimiser. -/
theorem intCast_nnreal_setMinimiser_witness :
    let Err : ℝ → ℝ → ℝ≥0 := fun x y ↦ ⟨|x - y|, abs_nonneg _⟩
    IsSetErrorFn Err ∧
      IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err (3 / 2 : ℝ) 1 ∧
      IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err (3 / 2 : ℝ) 2 ∧
      ¬ IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err (3 / 2 : ℝ) 0 := by
  let Err : ℝ → ℝ → ℝ≥0 := fun x y ↦ ⟨|x - y|, abs_nonneg _⟩
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun h0 ↦ ?_⟩
  · subst hxy
    apply Subtype.ext
    simp
  · change |(3 / 2 : ℝ) - (1 : ℤ)| ≤ |(3 / 2 : ℝ) - (z : ℤ)|
    have hz : z ≤ 1 ∨ 2 ≤ z := by omega
    rcases hz with hz1 | hz2
    · have hzR : (z : ℝ) ≤ 1 := by exact_mod_cast hz1
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz2
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · change |(3 / 2 : ℝ) - (2 : ℤ)| ≤ |(3 / 2 : ℝ) - (z : ℤ)|
    have hz : z ≤ 1 ∨ 2 ≤ z := by omega
    rcases hz with hz1 | hz2
    · have hzR : (z : ℝ) ≤ 1 := by exact_mod_cast hz1
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · have hle := h0 1
    change |(3 / 2 : ℝ) - (0 : ℤ)| ≤ |(3 / 2 : ℝ) - (1 : ℤ)| at hle
    norm_num at hle

end SetError

section ErrorComparison

open Bicategory

/-- Error comparison relation induced by a lax 2-functor `Err : LocallyDiscrete D ⥤ᴸ S` into a
single-object bicategory `S`: `ErrorLe Err (x, y) (z, w)` holds when every morphism `f : z ⟶ w`
is bounded below (via a 2-morphism in `S`) by `Err(g)` for some `g : x ⟶ y`. -/
def ErrorLe {D : Type uD} {S : Type uS} [Category.{vD} D] [Bicategory.{wS, vS} S] [Subsingleton S]
    (Err : LocallyDiscrete D ⥤ᴸ S) (p q : D × D) : Prop :=
  ∀ f : q.1 ⟶ q.2, ∃ g : p.1 ⟶ p.2, Bicategory.HomLe (Err.map g.toLoc) (Err.map f.toLoc)

/-- Definitional characterization of `ErrorLe`. -/
theorem errorLe_def {D : Type uD} {S : Type uS} [Category.{vD} D] [Bicategory.{wS, vS} S]
    [Subsingleton S] (Err : LocallyDiscrete D ⥤ᴸ S) (p q : D × D) :
    ErrorLe Err p q ↔
      ∀ f : q.1 ⟶ q.2, ∃ g : p.1 ⟶ p.2, Bicategory.HomLe (Err.map g.toLoc) (Err.map f.toLoc) :=
  Iff.rfl

/-- Unfolded characterization of `ErrorLe` on explicit pairs `(x, y)` and `(z, w)`. -/
@[simp, grind =]
theorem errorLe_iff {D : Type uD} {S : Type uS} [Category.{vD} D] [Bicategory.{wS, vS} S]
    [Subsingleton S] (Err : LocallyDiscrete D ⥤ᴸ S) (x y z w : D) :
    ErrorLe Err (x, y) (z, w) ↔
      ∀ f : z ⟶ w, ∃ g : x ⟶ y, Bicategory.HomLe (Err.map g.toLoc) (Err.map f.toLoc) :=
  Iff.rfl

/-- Reflexivity of `ErrorLe`. -/
@[refl]
theorem errorLe_refl {D : Type uD} {S : Type uS} [Category.{vD} D] [Bicategory.{wS, vS} S]
    [Subsingleton S] (Err : LocallyDiscrete D ⥤ᴸ S) (p : D × D) :
    ErrorLe Err p p :=
  fun f ↦ ⟨f, Bicategory.homLe_refl _⟩

/-- Transitivity of `ErrorLe`. -/
theorem errorLe_trans {D : Type uD} {S : Type uS} [Category.{vD} D] [Bicategory.{wS, vS} S]
    [Subsingleton S] (Err : LocallyDiscrete D ⥤ᴸ S) {p q r : D × D}
    (hpq : ErrorLe Err p q) (hqr : ErrorLe Err q r) :
    ErrorLe Err p r := by
  intro f
  obtain ⟨g, hgf⟩ := hqr f
  obtain ⟨h, hhg⟩ := hpq g
  exact ⟨h, Bicategory.homLe_trans hhg hgf⟩

/-- `ErrorLe Err` defines a preorder relation on `D × D`. -/
theorem isPreorder_errorLe {D : Type uD} {S : Type uS} [Category.{vD} D] [Bicategory.{wS, vS} S]
    [Subsingleton S] (Err : LocallyDiscrete D ⥤ᴸ S) :
    IsPreorder (D × D) (ErrorLe Err) where
  refl := errorLe_refl Err
  trans _ _ _ := errorLe_trans Err

/-- The `Preorder` structure on `D × D` determined by `ErrorLe Err`. -/
@[instance_reducible]
def errorPreorder {D : Type uD} {S : Type uS} [Category.{vD} D] [Bicategory.{wS, vS} S]
    [Subsingleton S] (Err : LocallyDiscrete D ⥤ᴸ S) : Preorder (D × D) where
  le := ErrorLe Err
  le_refl := errorLe_refl Err
  le_trans _ _ _ := errorLe_trans Err

/-- Categorical global error minimiser: `x : M` is a global error minimiser with respect to
`d : D` for inference functor `Inf : M ⥤ D` and error `Err : LocallyDiscrete D ⥤ᴸ S` when
`ErrorLe Err (d, Inf.obj x) (d, Inf.obj m)` holds for all `m : M`. -/
def IsCatGlobalMinimiser {M : Type u₁} {D : Type u₂} {S : Type uS}
    [Category.{v₁} M] [Category.{v₂} D] [Bicategory.{wS, vS} S] [Subsingleton S]
    (Inf : M ⥤ D) (Err : LocallyDiscrete D ⥤ᴸ S) (d : D) (x : M) : Prop :=
  ∀ m : M, ErrorLe Err (d, Inf.obj x) (d, Inf.obj m)

/-- Definitional characterization of `IsCatGlobalMinimiser`. -/
@[simp, grind =]
theorem isCatGlobalMinimiser_iff {M : Type u₁} {D : Type u₂} {S : Type uS}
    [Category.{v₁} M] [Category.{v₂} D] [Bicategory.{wS, vS} S] [Subsingleton S]
    (Inf : M ⥤ D) (Err : LocallyDiscrete D ⥤ᴸ S) (d : D) (x : M) :
    IsCatGlobalMinimiser Inf Err d x ↔
      ∀ m : M, ErrorLe Err (d, Inf.obj x) (d, Inf.obj m) :=
  Iff.rfl

end ErrorComparison

section AdjointsAreMinimisers

open Bicategory

private theorem homLe_comp_of_fac {D : Type u₂} {S : Type uS}
    [Category.{v₂} D] [Bicategory.{wS, vS} S] [Subsingleton S] [Bicategory.IsBottomIdentity S]
    (Err : LocallyDiscrete D ⥤ᴸ S) {x y z : D} (g : x ⟶ y) (h : y ⟶ z) {f : x ⟶ z}
    (hfac : g ≫ h = f) :
    Bicategory.HomLe (Err.map g.toLoc) (Err.map f.toLoc) := by
  have h1 : Bicategory.HomLe (Err.map g.toLoc) (Err.map g.toLoc ≫ 𝟙 _) :=
    Bicategory.homLe_of_hom (ρ_ _).inv
  have h2 : Bicategory.HomLe (Err.map g.toLoc ≫ 𝟙 _)
      (Err.map g.toLoc ≫ Err.map h.toLoc) :=
    Bicategory.homLe_whiskerLeft _ (Bicategory.IsBottomIdentity.homLe_id_left _)
  have h3 : Bicategory.HomLe (Err.map g.toLoc ≫ Err.map h.toLoc) (Err.map f.toLoc) := by
    simpa [hfac] using Err.homLe_mapComp g h
  exact Bicategory.homLe_trans (Bicategory.homLe_trans h1 h2) h3

/-- Adjunctions are error minimisers: if `Alg ⊣ Inf`, then for any single-object bicategory `S`
whose identity 1-morphism is bottom and any lax functor `Err : LocallyDiscrete D ⥤ᴸ S`, `Alg.obj d`
is a global error minimiser with respect to `d : D`. -/
theorem isCatGlobalMinimiser_of_adjunction {M : Type u₁} {D : Type u₂} {S : Type uS}
    [Category.{v₁} M] [Category.{v₂} D] [Bicategory.{wS, vS} S] [Subsingleton S]
    [Bicategory.IsBottomIdentity S]
    {Alg : D ⥤ M} {Inf : M ⥤ D} (adj : Alg ⊣ Inf)
    (Err : LocallyDiscrete D ⥤ᴸ S) (d : D) :
    IsCatGlobalMinimiser Inf Err d (Alg.obj d) := by
  rw [isCatGlobalMinimiser_iff]
  intro m
  rw [errorLe_iff]
  intro f
  refine ⟨adj.unit.app d, ?_⟩
  let fTilde : Alg.obj d ⟶ m := (adj.homEquiv d m).symm f
  have hfac : adj.unit.app d ≫ Inf.map fTilde = f := by
    have h := (adj.homEquiv d m).apply_symm_apply f
    rwa [Adjunction.homEquiv_unit] at h
  exact homLe_comp_of_fac Err (adj.unit.app d) (Inf.map fTilde) hfac

/-- Triangle-adjunction formulation of `isCatGlobalMinimiser_of_adjunction`. -/
theorem isCatGlobalMinimiser_of_isTriangleAdjunction {M : Type u₁} {D : Type u₂} {S : Type uS}
    [Category.{v₁} M] [Category.{v₂} D] [Bicategory.{wS, vS} S] [Subsingleton S]
    [Bicategory.IsBottomIdentity S]
    {Alg : D ⥤ M} {Inf : M ⥤ D} {η : 𝟭 D ⟶ Alg ⋙ Inf} {ε : Inf ⋙ Alg ⟶ 𝟭 M}
    (hadj : IsTriangleAdjunction Alg Inf η ε)
    (Err : LocallyDiscrete D ⥤ᴸ S) (d : D) :
    IsCatGlobalMinimiser Inf Err d (Alg.obj d) :=
  isCatGlobalMinimiser_of_adjunction (Adjunction.mkOfTriangle η ε hadj) Err d

/-- Error independence of left adjoints: if `Alg ⊣ Inf`, then `Alg.obj d` is a global error
minimiser with respect to `d` simultaneously for every choice of target `S` with bottom identity and
every `S`-flavoured error `Err : LocallyDiscrete D ⥤ᴸ S`. -/
theorem isCatGlobalMinimiser_forall_err_of_adjunction {M : Type u₁} {D : Type u₂}
    [Category.{v₁} M] [Category.{v₂} D]
    {Alg : D ⥤ M} {Inf : M ⥤ D} (adj : Alg ⊣ Inf) (d : D) :
    ∀ {S : Type uS} [Bicategory.{wS, vS} S] [Subsingleton S] [Bicategory.IsBottomIdentity S]
      (Err : LocallyDiscrete D ⥤ᴸ S), IsCatGlobalMinimiser Inf Err d (Alg.obj d) :=
  fun Err ↦ isCatGlobalMinimiser_of_adjunction adj Err d

/-- Error independence of left adjoints in terms of `Functor.IsRightAdjoint`:
`Inf.leftAdjoint.obj d` is a global error minimiser with respect to `d` for every `S`-flavoured
error. -/
theorem isCatGlobalMinimiser_forall_err_of_isRightAdjoint {M : Type u₁} {D : Type u₂}
    [Category.{v₁} M] [Category.{v₂} D]
    (Inf : M ⥤ D) [Inf.IsRightAdjoint] (d : D) :
    ∀ {S : Type uS} [Bicategory.{wS, vS} S] [Subsingleton S] [Bicategory.IsBottomIdentity S]
      (Err : LocallyDiscrete D ⥤ᴸ S),
      IsCatGlobalMinimiser Inf Err d (Inf.leftAdjoint.obj d) :=
  isCatGlobalMinimiser_forall_err_of_adjunction (Adjunction.ofIsRightAdjoint Inf) d

/-- Pointwise sufficient condition via universal arrows: if `t : StructuredArrow d Inf` is initial
in `StructuredArrow d Inf`, then `t.right` is a global error minimiser with respect to `d` for every
`S`-flavoured error `Err`. -/
theorem isCatGlobalMinimiser_of_isInitial_structuredArrow {M : Type u₁} {D : Type u₂}
    [Category.{v₁} M] [Category.{v₂} D]
    {Inf : M ⥤ D} {d : D} {t : StructuredArrow d Inf} (ht : Limits.IsInitial t) :
    ∀ {S : Type uS} [Bicategory.{wS, vS} S] [Subsingleton S] [Bicategory.IsBottomIdentity S]
      (Err : LocallyDiscrete D ⥤ᴸ S), IsCatGlobalMinimiser Inf Err d t.right := by
  intro S _ _ _ Err
  rw [isCatGlobalMinimiser_iff]
  intro m
  rw [errorLe_iff]
  intro f
  refine ⟨t.hom, ?_⟩
  let u : t ⟶ StructuredArrow.mk f := ht.to (StructuredArrow.mk f)
  have hfac : t.hom ≫ Inf.map u.right = f := by
    simp [u]
  exact homLe_comp_of_fac Err t.hom (Inf.map u.right) hfac

/-- Sufficient condition via the General Adjoint Functor Theorem: if `M` is complete, `Inf`
preserves limits, `M` is locally small, and `Inf` satisfies the solution set condition, then `Inf`
has a left adjoint producing global error minimisers for every `d : D` and every `S`-flavoured
error. -/
theorem exists_isCatGlobalMinimiser_of_solutionSetCondition
    {M : Type u₁} {D : Type u₂} [Category.{v₁} M] [Category.{v₂} D]
    [Limits.HasLimitsOfSize.{w, w} M] [LocallySmall.{w} M]
    (Inf : M ⥤ D) [Limits.PreservesLimitsOfSize.{w, w} Inf]
    (hInf : SolutionSetCondition.{w} Inf) :
    ∃ Alg : D ⥤ M, Nonempty (Alg ⊣ Inf) ∧
      ∀ (d : D) {S : Type uS} [Bicategory.{wS, vS} S] [Subsingleton S]
        [Bicategory.IsBottomIdentity S] (Err : LocallyDiscrete D ⥤ᴸ S),
        IsCatGlobalMinimiser Inf Err d (Alg.obj d) := by
  have : Inf.IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_solutionSetCondition Inf hInf
  exact ⟨Inf.leftAdjoint, ⟨Adjunction.ofIsRightAdjoint Inf⟩,
    fun d _ _ _ _ Err ↦ isCatGlobalMinimiser_forall_err_of_isRightAdjoint Inf d Err⟩

/-- Sufficient condition via the Special Adjoint Functor Theorem: if `M` is complete, locally
small, well-powered, and has a small coseparating property `P`, and `Inf : M ⥤ D` preserves limits
with `D` locally small, then `Inf` has a left adjoint producing global error minimisers for every
`d : D` and every `S`-flavoured error. -/
theorem exists_isCatGlobalMinimiser_of_isCoseparating
    {M : Type u₁} {D : Type u₂} [Category.{v₁} M] [Category.{v₂} D]
    [Limits.HasLimitsOfSize.{w, w} M] [LocallySmall.{w} D] [LocallySmall.{w} M]
    [WellPowered.{w} M] {P : ObjectProperty M} [ObjectProperty.Small.{w} P]
    (hP : P.IsCoseparating) (Inf : M ⥤ D) [Limits.PreservesLimitsOfSize.{w, w} Inf] :
    ∃ Alg : D ⥤ M, Nonempty (Alg ⊣ Inf) ∧
      ∀ (d : D) {S : Type uS} [Bicategory.{wS, vS} S] [Subsingleton S]
        [Bicategory.IsBottomIdentity S] (Err : LocallyDiscrete D ⥤ᴸ S),
        IsCatGlobalMinimiser Inf Err d (Alg.obj d) := by
  have : Inf.IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_isCoseparating hP Inf
  exact ⟨Inf.leftAdjoint, ⟨Adjunction.ofIsRightAdjoint Inf⟩,
    fun d _ _ _ _ Err ↦ isCatGlobalMinimiser_forall_err_of_isRightAdjoint Inf d Err⟩

end AdjointsAreMinimisers

section ExtensionRepresentation

open Bicategory

/-- The three objects `μ`, `δ`, and `τ` of the extension-representation 2-category `𝕋`. -/
inductive ErrorBicatObj : Type
  | mu
  | delta
  | tau
  deriving DecidableEq

/-- The hom-category object types of the three-object 2-category `ErrorBicat` associated to types
`M` and `D`. -/
def ErrorBicatHom (M D : Type u) : ErrorBicatObj → ErrorBicatObj → Type u
  | .mu, .mu => PUnit.{u + 1}
  | .delta, .delta => PUnit.{u + 1}
  | .tau, .tau => PUnit.{u + 1}
  | .delta, .mu => PUnit.{u + 1}
  | .mu, .tau => M
  | .delta, .tau => D
  | _, _ => PEmpty.{u + 1}

namespace ErrorBicatHom

/-- Singleton category on `PUnit.{u + 1}` with `Type v` morphisms. -/
@[instance_reducible]
def unitCat : Category.{v} PUnit.{u + 1} where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Empty category on `PEmpty.{u + 1}` with `Type v` morphisms. -/
@[instance_reducible]
def emptyCat : Category.{v} PEmpty.{u + 1} where
  Hom x _ := PEmpty.elim x
  id x := PEmpty.elim x
  comp {x} := PEmpty.elim x

/-- Hom-category assignment on `ErrorBicatHom`. -/
@[instance_reducible]
def homCategory {M D : Type u} (cM : Category.{v} M) (cD : Category.{v} D) :
    (a b : ErrorBicatObj) → Category.{v} (ErrorBicatHom M D a b)
  | .mu, .mu => unitCat.{u, v}
  | .delta, .delta => unitCat.{u, v}
  | .tau, .tau => unitCat.{u, v}
  | .delta, .mu => unitCat.{u, v}
  | .mu, .tau => cM
  | .delta, .tau => cD
  | .mu, .delta => emptyCat.{u, v}
  | .tau, .mu => emptyCat.{u, v}
  | .tau, .delta => emptyCat.{u, v}

/-- Identity 1-morphism on `ErrorBicatHom`. -/
def idHom {M D : Type u} : (a : ErrorBicatObj) → ErrorBicatHom M D a a
  | .mu => PUnit.unit
  | .delta => PUnit.unit
  | .tau => PUnit.unit

/-- Horizontal composition of 1-morphisms on `ErrorBicatHom` induced by an object map
`InfObj : M → D`. -/
def compHom {M D : Type u} (InfObj : M → D) :
    {a b c : ErrorBicatObj} → ErrorBicatHom M D a b → ErrorBicatHom M D b c →
      ErrorBicatHom M D a c
  | .mu, .mu, .mu, _, _ => PUnit.unit
  | .mu, .mu, .tau, _, m => m
  | .mu, .tau, .tau, m, _ => m
  | .delta, .delta, .delta, _, _ => PUnit.unit
  | .delta, .delta, .mu, _, _ => PUnit.unit
  | .delta, .delta, .tau, _, d => d
  | .delta, .mu, .mu, _, _ => PUnit.unit
  | .delta, .mu, .tau, _, m => InfObj m
  | .delta, .tau, .tau, d, _ => d
  | .tau, .tau, .tau, _, _ => PUnit.unit
  | .mu, .delta, _, x, _ => PEmpty.elim x
  | .mu, .tau, .mu, _, x => PEmpty.elim x
  | .mu, .tau, .delta, _, x => PEmpty.elim x
  | .delta, .mu, .delta, _, x => PEmpty.elim x
  | .delta, .tau, .mu, _, x => PEmpty.elim x
  | .delta, .tau, .delta, _, x => PEmpty.elim x
  | .tau, .mu, _, x, _ => PEmpty.elim x
  | .tau, .delta, _, x, _ => PEmpty.elim x
  | .tau, .tau, .mu, _, x => PEmpty.elim x
  | .tau, .tau, .delta, _, x => PEmpty.elim x

/-- Left whiskering on `ErrorBicatHom`. -/
def whiskerLeftHom {M D : Type u} {cM : Category.{v} M} {cD : Category.{v} D}
    (Inf : @CategoryTheory.Functor M cM D cD) :
    {a b c : ErrorBicatObj} → (f : ErrorBicatHom M D a b) →
      {g h : ErrorBicatHom M D b c} →
      @Quiver.Hom (ErrorBicatHom M D b c)
        (@CategoryStruct.toQuiver _ (@Category.toCategoryStruct _ (homCategory cM cD b c))) g h →
      @Quiver.Hom (ErrorBicatHom M D a c)
        (@CategoryStruct.toQuiver _ (@Category.toCategoryStruct _ (homCategory cM cD a c)))
        (compHom Inf.obj f g) (compHom Inf.obj f h)
  | .mu, .mu, .mu, _, _, _, _ => PUnit.unit
  | .mu, .mu, .tau, _, _, _, η => η
  | .mu, .tau, .tau, m, _, _, _ => @CategoryStruct.id _ cM.toCategoryStruct m
  | .delta, .delta, .delta, _, _, _, _ => PUnit.unit
  | .delta, .delta, .mu, _, _, _, _ => PUnit.unit
  | .delta, .delta, .tau, _, _, _, η => η
  | .delta, .mu, .mu, _, _, _, _ => PUnit.unit
  | .delta, .mu, .tau, _, _, _, η => Inf.map η
  | .delta, .tau, .tau, d, _, _, _ => @CategoryStruct.id _ cD.toCategoryStruct d
  | .tau, .tau, .tau, _, _, _, _ => PUnit.unit
  | .mu, .delta, _, x, _, _, _ => PEmpty.elim x
  | .mu, .tau, .mu, _, x, _, _ => PEmpty.elim x
  | .mu, .tau, .delta, _, x, _, _ => PEmpty.elim x
  | .delta, .mu, .delta, _, x, _, _ => PEmpty.elim x
  | .delta, .tau, .mu, _, x, _, _ => PEmpty.elim x
  | .delta, .tau, .delta, _, x, _, _ => PEmpty.elim x
  | .tau, .mu, _, x, _, _, _ => PEmpty.elim x
  | .tau, .delta, _, x, _, _, _ => PEmpty.elim x
  | .tau, .tau, .mu, _, x, _, _ => PEmpty.elim x
  | .tau, .tau, .delta, _, x, _, _ => PEmpty.elim x

/-- Right whiskering on `ErrorBicatHom`. -/
def whiskerRightHom {M D : Type u} {cM : Category.{v} M} {cD : Category.{v} D}
    (Inf : @CategoryTheory.Functor M cM D cD) :
    {a b c : ErrorBicatObj} → {f g : ErrorBicatHom M D a b} →
      @Quiver.Hom (ErrorBicatHom M D a b)
        (@CategoryStruct.toQuiver _ (@Category.toCategoryStruct _ (homCategory cM cD a b))) f g →
      (h : ErrorBicatHom M D b c) →
      @Quiver.Hom (ErrorBicatHom M D a c)
        (@CategoryStruct.toQuiver _ (@Category.toCategoryStruct _ (homCategory cM cD a c)))
        (compHom Inf.obj f h) (compHom Inf.obj g h)
  | .mu, .mu, .mu, _, _, _, _ => PUnit.unit
  | .mu, .mu, .tau, _, _, _, m => @CategoryStruct.id _ cM.toCategoryStruct m
  | .mu, .tau, .tau, _, _, η, _ => η
  | .delta, .delta, .delta, _, _, _, _ => PUnit.unit
  | .delta, .delta, .mu, _, _, _, _ => PUnit.unit
  | .delta, .delta, .tau, _, _, _, d => @CategoryStruct.id _ cD.toCategoryStruct d
  | .delta, .mu, .mu, _, _, _, _ => PUnit.unit
  | .delta, .mu, .tau, _, _, _, m => @CategoryStruct.id _ cD.toCategoryStruct (Inf.obj m)
  | .delta, .tau, .tau, _, _, η, _ => η
  | .tau, .tau, .tau, _, _, _, _ => PUnit.unit
  | .mu, .delta, _, x, _, _, _ => PEmpty.elim x
  | .mu, .tau, .mu, _, _, _, x => PEmpty.elim x
  | .mu, .tau, .delta, _, _, _, x => PEmpty.elim x
  | .delta, .mu, .delta, _, _, _, x => PEmpty.elim x
  | .delta, .tau, .mu, _, _, _, x => PEmpty.elim x
  | .delta, .tau, .delta, _, _, _, x => PEmpty.elim x
  | .tau, .mu, _, x, _, _, _ => PEmpty.elim x
  | .tau, .delta, _, x, _, _, _ => PEmpty.elim x
  | .tau, .tau, .mu, _, _, _, x => PEmpty.elim x
  | .tau, .tau, .delta, _, _, _, x => PEmpty.elim x

/-- Left identity law for `ErrorBicatHom.compHom`. -/
theorem id_comp_hom {M D : Type u} (InfObj : M → D)
    {a b : ErrorBicatObj} (f : ErrorBicatHom M D a b) :
    compHom InfObj (idHom a) f = f := by
  cases a <;> cases b <;> first | rfl | exact PEmpty.elim f

/-- Right identity law for `ErrorBicatHom.compHom`. -/
theorem comp_id_hom {M D : Type u} (InfObj : M → D)
    {a b : ErrorBicatObj} (f : ErrorBicatHom M D a b) :
    compHom InfObj f (idHom b) = f := by
  cases a <;> cases b <;> first | rfl | exact PEmpty.elim f

/-- Associativity law for `ErrorBicatHom.compHom`. -/
theorem assoc_hom {M D : Type u} (InfObj : M → D)
    {a b c d : ErrorBicatObj}
    (f : ErrorBicatHom M D a b) (g : ErrorBicatHom M D b c) (h : ErrorBicatHom M D c d) :
    compHom InfObj (compHom InfObj f g) h = compHom InfObj f (compHom InfObj g h) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

end ErrorBicatHom

/-- Wrapper equipping `ErrorBicatObj` with the 3-object strict 2-category structure presenting an
inference functor `Inf : M ⥤ D` as precomposition along `ι : δ ⟶ μ`. -/
@[ext]
structure ErrorBicat {M D : Type u} (cM : Category.{v} M) (cD : Category.{v} D)
    (_Inf : @CategoryTheory.Functor M cM D cD) : Type where
  /-- Wrap an object tag from `{μ, δ, τ}`. -/
  of ::
  /-- Underlying object tag in `{μ, δ, τ}`. -/
  as : ErrorBicatObj

namespace ErrorBicat

section

variable {M D : Type u} (cM : Category.{v} M) (cD : Category.{v} D)
  (Inf : @CategoryTheory.Functor M cM D cD)

/-- Object `μ` (domain of `M = 𝕋(μ, τ)`) in `ErrorBicat`. -/
def mu : ErrorBicat cM cD Inf := ⟨.mu⟩

/-- Object `δ` (domain of `D = 𝕋(δ, τ)` and `ι : δ ⟶ μ`) in `ErrorBicat`. -/
def delta : ErrorBicat cM cD Inf := ⟨.delta⟩

/-- Object `τ` (codomain of `M = 𝕋(μ, τ)` and `D = 𝕋(δ, τ)`) in `ErrorBicat`. -/
def tau : ErrorBicat cM cD Inf := ⟨.tau⟩

/-- `CategoryStruct` on `ErrorBicat` whose `(μ, τ)` hom-type is `M`, `(δ, τ)` hom-type is `D`, and
`(δ, μ)` hom-type is `PUnit`. -/
instance instCategoryStruct : CategoryStruct (ErrorBicat cM cD Inf) where
  Hom a b := ErrorBicatHom M D a.as b.as
  id a := ErrorBicatHom.idHom a.as
  comp f g := ErrorBicatHom.compHom Inf.obj f g

/-- The unique 1-morphism `ι : δ ⟶ μ` in `ErrorBicat`. -/
def iota : delta cM cD Inf ⟶ mu cM cD Inf := PUnit.unit

/-- Bicategory structure on `ErrorBicat cM cD Inf`. -/
instance instBicategory : Bicategory.{v, u} (ErrorBicat cM cD Inf) where
  homCategory a b := ErrorBicatHom.homCategory cM cD a.as b.as
  whiskerLeft f _ _ η := ErrorBicatHom.whiskerLeftHom Inf f η
  whiskerRight η h := ErrorBicatHom.whiskerRightHom Inf η h
  associator f g h :=
    @eqToIso _ (ErrorBicatHom.homCategory cM cD _ _) _ _ (ErrorBicatHom.assoc_hom Inf.obj f g h)
  leftUnitor f :=
    @eqToIso _ (ErrorBicatHom.homCategory cM cD _ _) _ _ (ErrorBicatHom.id_comp_hom Inf.obj f)
  rightUnitor f :=
    @eqToIso _ (ErrorBicatHom.homCategory cM cD _ _) _ _ (ErrorBicatHom.comp_id_hom Inf.obj f)
  whiskerLeft_id := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g
    cases a <;> cases b <;> cases c <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | rfl
      | exact @CategoryTheory.Functor.map_id _ cM _ cD Inf g
  whiskerLeft_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g h k η θ
    cases a <;> cases b <;> cases c <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | rfl
      | exact (@Category.comp_id _ cM _ _ _).symm
      | exact (@Category.comp_id _ cD _ _ _).symm
      | exact @CategoryTheory.Functor.map_comp _ cM _ cD Inf g h k η θ
  id_whiskerLeft := by
    rintro ⟨a⟩ ⟨b⟩ g h η
    cases a <;> cases b <;>
      first
      | exact PEmpty.elim g
      | rfl
      | exact ((@Category.id_comp _ cM _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cM _ _ _).symm))
      | exact ((@Category.id_comp _ cD _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cD _ _ _).symm))
  comp_whiskerLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h₁ h₂ η
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h₁
      | rfl
      | exact ((@Category.id_comp _ cM _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cM _ _ _).symm))
      | exact ((@Category.id_comp _ cD _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cD _ _ _).symm))
      | exact ((@CategoryTheory.Functor.map_id _ cM _ cD Inf _).symm.trans
          ((@Category.id_comp _ cD _ _ _).symm.trans
            (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cD _ _ _).symm)))
  id_whiskerRight := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g
    cases a <;> cases b <;> cases c <;>
      first | exact PEmpty.elim f | exact PEmpty.elim g | rfl
  comp_whiskerRight := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g h η θ i
    cases a <;> cases b <;> cases c <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim i
      | rfl
      | exact (@Category.comp_id _ cM _ _ _).symm
      | exact (@Category.comp_id _ cD _ _ _).symm
  whiskerRight_id := by
    rintro ⟨a⟩ ⟨b⟩ f g η
    cases a <;> cases b <;>
      first
      | exact PEmpty.elim f
      | rfl
      | exact ((@Category.id_comp _ cM _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cM _ _ _).symm))
      | exact ((@Category.id_comp _ cD _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cD _ _ _).symm))
  whiskerRight_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f₁ f₂ η g h
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact PEmpty.elim f₁
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | rfl
      | exact ((@Category.id_comp _ cM _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cM _ _ _).symm))
      | exact ((@Category.id_comp _ cD _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cD _ _ _).symm))
  whisker_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g₁ g₂ η h
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g₁
      | exact PEmpty.elim h
      | rfl
      | exact ((@Category.id_comp _ cM _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cM _ _ _).symm))
      | exact ((@Category.id_comp _ cD _ _ _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cD _ _ _).symm))
      | exact ((congrArg (𝟙 _ ≫ ·)
          ((congrArg (· ≫ 𝟙 _) (@CategoryTheory.Functor.map_id _ cM _ cD Inf _)).trans
            (@Category.comp_id _ cD _ _ _))).trans (@Category.id_comp _ cD _ _ _)).symm
  whisker_exchange := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g h i η θ
    cases a <;> cases b <;> cases c <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim h
      | rfl
      | exact (@Category.id_comp _ cM _ _ _).trans (@Category.comp_id _ cM _ _ _).symm
      | exact (@Category.comp_id _ cM _ _ _).trans (@Category.id_comp _ cM _ _ _).symm
      | exact (@Category.id_comp _ cD _ _ _).trans (@Category.comp_id _ cD _ _ _).symm
      | exact (@Category.comp_id _ cD _ _ _).trans (@Category.id_comp _ cD _ _ _).symm
  pentagon := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩ f g h i
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | exact PEmpty.elim i
      | rfl
      | exact ((congrArg (𝟙 _ ≫ ·) (@Category.id_comp _ cM _ _ _)).trans
          (@Category.id_comp _ cM _ _ _)).trans (@Category.comp_id _ cM _ _ _).symm
      | exact ((congrArg (𝟙 _ ≫ ·) (@Category.id_comp _ cD _ _ _)).trans
          (@Category.id_comp _ cD _ _ _)).trans (@Category.comp_id _ cD _ _ _).symm
      | exact ((congrArg (𝟙 _ ≫ ·)
          ((@Category.id_comp _ cD _ _ _).trans
            (@CategoryTheory.Functor.map_id _ cM _ cD Inf _))).trans
          (@Category.id_comp _ cD _ _ _)).trans (@Category.comp_id _ cD _ _ _).symm
  triangle := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g
    cases a <;> cases b <;> cases c <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | rfl
      | exact @Category.id_comp _ cM _ _ _
      | exact @Category.id_comp _ cD _ _ _
      | exact (congrArg (𝟙 _ ≫ ·) (@CategoryTheory.Functor.map_id _ cM _ cD Inf g)).trans
          (@Category.id_comp _ cD _ _ _)

/-- `ErrorBicat cM cD Inf` is a strict 2-category. -/
instance instStrict : Bicategory.Strict (ErrorBicat cM cD Inf) where
  id_comp f := ErrorBicatHom.id_comp_hom Inf.obj f
  comp_id f := ErrorBicatHom.comp_id_hom Inf.obj f
  assoc f g h := ErrorBicatHom.assoc_hom Inf.obj f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The hom-type `μ ⟶ τ` in `ErrorBicat` equals `M`. -/
theorem hom_mu_tau_eq : (mu cM cD Inf ⟶ tau cM cD Inf) = M :=
  rfl

/-- The hom-type `δ ⟶ τ` in `ErrorBicat` equals `D`. -/
theorem hom_delta_tau_eq : (delta cM cD Inf ⟶ tau cM cD Inf) = D :=
  rfl

/-- Precomposition along `iota` sends `m : μ ⟶ τ` to `Inf.obj m` in `D = (δ ⟶ τ)`. -/
@[simp]
theorem iota_comp_eq (m : mu cM cD Inf ⟶ tau cM cD Inf) :
    ((iota cM cD Inf ≫ m : delta cM cD Inf ⟶ tau cM cD Inf) : D) = Inf.obj m :=
  rfl

/-- Precomposition of a 2-morphism `η : m ⟶ m'` by `iota` equals `Inf.map η`. -/
@[simp]
theorem iota_whiskerLeft_eq {m m' : mu cM cD Inf ⟶ tau cM cD Inf} (η : m ⟶ m') :
    iota cM cD Inf ◁ η = Inf.map η :=
  rfl

/-- View an element `m : M` as a 1-morphism `μ ⟶ τ` in `ErrorBicat`. -/
def toMuTau (m : M) : mu cM cD Inf ⟶ tau cM cD Inf :=
  m

/-- Extract the underlying element of `M` from a 1-morphism `μ ⟶ τ` in `ErrorBicat`. -/
def ofMuTau (m : mu cM cD Inf ⟶ tau cM cD Inf) : M :=
  m

/-- View an element `d : D` as a 1-morphism `δ ⟶ τ` in `ErrorBicat`. -/
def toDeltaTau (d : D) : delta cM cD Inf ⟶ tau cM cD Inf :=
  d

/-- Extract the underlying element of `D` from a 1-morphism `δ ⟶ τ` in `ErrorBicat`. -/
def ofDeltaTau (d : delta cM cD Inf ⟶ tau cM cD Inf) : D :=
  d

/-- Equivalence between 2-morphisms `m₁ ⟶ m₂` in `μ ⟶ τ` and morphisms in `cM`. -/
def homMuTauEquiv {m₁ m₂ : mu cM cD Inf ⟶ tau cM cD Inf} :
    (m₁ ⟶ m₂) ≃ @Quiver.Hom M cM.toQuiver m₁ m₂ where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between 2-morphisms `d₁ ⟶ d₂` in `δ ⟶ τ` and morphisms in `cD`. -/
def homDeltaTauEquiv {d₁ d₂ : delta cM cD Inf ⟶ tau cM cD Inf} :
    (d₁ ⟶ d₂) ≃ @Quiver.Hom D cD.toQuiver d₁ d₂ where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between 2-isomorphisms `m₁ ≅ m₂` in `μ ⟶ τ` and isomorphisms in `cM`. -/
def isoMuTauEquiv {m₁ m₂ : mu cM cD Inf ⟶ tau cM cD Inf} :
    (m₁ ≅ m₂) ≃ @Iso M cM m₁ m₂ where
  toFun i := ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  invFun i := ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Construct a `LeftExtension (iota cM cD Inf) d` from `m : M` and a morphism
`η : d ⟶ Inf.obj m` in `cD`. -/
def leftExtensionMk {d : delta cM cD Inf ⟶ tau cM cD Inf}
    (m : mu cM cD Inf ⟶ tau cM cD Inf) (η : @Quiver.Hom D cD.toQuiver d (Inf.obj m)) :
    Bicategory.LeftExtension (iota cM cD Inf) d :=
  Bicategory.LeftExtension.mk m ((homDeltaTauEquiv cM cD Inf).symm η)

/-- Projection of `leftExtensionMk` on `extension`. -/
@[simp]
theorem leftExtensionMk_extension {d : delta cM cD Inf ⟶ tau cM cD Inf}
    (m : mu cM cD Inf ⟶ tau cM cD Inf) (η : @Quiver.Hom D cD.toQuiver d (Inf.obj m)) :
    (leftExtensionMk cM cD Inf m η).extension = m :=
  rfl

/-- Extract the underlying `cD`-morphism of `s.unit` for a left extension `s`. -/
def leftExtensionUnit {d : delta cM cD Inf ⟶ tau cM cD Inf}
    (s : Bicategory.LeftExtension (iota cM cD Inf) d) :
    @Quiver.Hom D cD.toQuiver d (Inf.obj s.extension) :=
  homDeltaTauEquiv cM cD Inf s.unit

/-- Thinness of `μ ⟶ τ` inherited from thinness of `cM`. -/
theorem isThin_mu_tau (hM : ∀ x y : M, Subsingleton (@Quiver.Hom M cM.toQuiver x y)) :
    Quiver.IsThin (mu cM cD Inf ⟶ tau cM cD Inf) :=
  fun x y ↦ hM x y

/-- Thinness of `δ ⟶ τ` inherited from thinness of `cD`. -/
theorem isThin_delta_tau (hD : ∀ x y : D, Subsingleton (@Quiver.Hom D cD.toQuiver x y)) :
    Quiver.IsThin (delta cM cD Inf ⟶ tau cM cD Inf) :=
  fun x y ↦ hD x y

/-- Precomposition along `iota` equals `Inf` as functors `(μ ⟶ τ) ⥤ (δ ⟶ τ)`. -/
theorem precomp_tau_iota_eq :
    @Eq (@CategoryTheory.Functor (mu cM cD Inf ⟶ tau cM cD Inf) _
        (delta cM cD Inf ⟶ tau cM cD Inf) _)
      (Bicategory.precomp (tau cM cD Inf) (iota cM cD Inf)) Inf :=
  @CategoryTheory.Functor.ext (mu cM cD Inf ⟶ tau cM cD Inf) _
    (delta cM cD Inf ⟶ tau cM cD Inf) _
    (Bicategory.precomp (tau cM cD Inf) (iota cM cD Inf)) Inf
    (fun _ ↦ rfl) (fun _ _ f ↦
      ((@Category.id_comp _ cD _ _ (Inf.map f)).symm.trans
        (congrArg (𝟙 _ ≫ ·) (@Category.comp_id _ cD _ _ (Inf.map f)).symm)))

end

end ErrorBicat

/-- Convenience constructor presenting an arbitrary category-theoretic inference functor
`Inf : M ⥤ D` as the three-object strict 2-category `ErrorBicat` (`Remark` on presenting any
categorical error minimisation problem as an extension problem). -/
abbrev catErrorBicat {M D : Type u} [Category.{v} M] [Category.{v} D] (Inf : M ⥤ D) : Type :=
  ErrorBicat (inferInstance : Category.{v} M) (inferInstance : Category.{v} D) Inf

/-- Under `catErrorBicat Inf`, precomposition along `ErrorBicat.iota` recovers `Inf` on objects and
morphisms. -/
theorem catErrorBicat_precomp_eq {M D : Type u} [Category.{v} M] [Category.{v} D]
    (Inf : M ⥤ D) :
    Bicategory.precomp (ErrorBicat.tau inferInstance inferInstance Inf)
      (ErrorBicat.iota inferInstance inferInstance Inf) = Inf :=
  ErrorBicat.precomp_tau_iota_eq inferInstance inferInstance Inf

/-- Left Kan extensions (even without uniqueness of mediating 2-morphisms, via `IsWeakKan`) are
global error minimisers for the precomposition inference functor `Bicategory.precomp τ ι`. -/
theorem isCatGlobalMinimiser_of_isWeakKan {B : Type u} [Bicategory.{w, v} B]
    {δ μ τ : B} {ι : δ ⟶ μ} {d : δ ⟶ τ} {t : Bicategory.LeftExtension ι d}
    (ht : t.IsWeakKan)
    {S : Type uS} [Bicategory.{wS, vS} S] [Subsingleton S] [Bicategory.IsBottomIdentity S]
    (Err : LocallyDiscrete (δ ⟶ τ) ⥤ᴸ S) :
    IsCatGlobalMinimiser (Bicategory.precomp τ ι) Err d t.extension := by
  rw [isCatGlobalMinimiser_iff]
  intro m
  rw [errorLe_iff]
  intro f
  refine ⟨t.unit, ?_⟩
  obtain ⟨α, hα⟩ := ht (Bicategory.LeftExtension.mk m f)
  exact homLe_comp_of_fac Err t.unit (ι ◁ α) hα

/-- Any standard left Kan extension `t : Bicategory.LeftExtension ι d` satisfying `t.IsKan` yields
a global error minimiser for `Bicategory.precomp τ ι`. -/
theorem isCatGlobalMinimiser_of_isKan {B : Type u} [Bicategory.{w, v} B]
    {δ μ τ : B} {ι : δ ⟶ μ} {d : δ ⟶ τ} {t : Bicategory.LeftExtension ι d}
    (ht : t.IsKan)
    {S : Type uS} [Bicategory.{wS, vS} S] [Subsingleton S] [Bicategory.IsBottomIdentity S]
    (Err : LocallyDiscrete (δ ⟶ τ) ⥤ᴸ S) :
    IsCatGlobalMinimiser (Bicategory.precomp τ ι) Err d t.extension :=
  isCatGlobalMinimiser_of_isWeakKan ht.isWeakKan Err

/-- Under `[HasLeftKanExtension ι d]`, the canonical left Kan extension `ι⁺ d` is a global error
minimiser for `Bicategory.precomp τ ι` with respect to `d`. -/
theorem isCatGlobalMinimiser_lan {B : Type u} [Bicategory.{w, v} B]
    {δ μ τ : B} (ι : δ ⟶ μ) (d : δ ⟶ τ) [HasLeftKanExtension ι d]
    {S : Type uS} [Bicategory.{wS, vS} S] [Subsingleton S] [Bicategory.IsBottomIdentity S]
    (Err : LocallyDiscrete (δ ⟶ τ) ⥤ᴸ S) :
    IsCatGlobalMinimiser (Bicategory.precomp τ ι) Err d (ι⁺ d) :=
  isCatGlobalMinimiser_of_isKan (lanIsKan ι d) Err

/-- Non-vacuity witness on a genuine strict 2-category and `NNRealMaxCat` (`ℝ_∧`): in
`intCastAdjunction : intCastFunctor ⊣ intFloorFunctor`, the left adjoint produces the global
minimiser `intCastFunctor.obj (1 : ℤ)` for `intFloorFunctor`, and in `catErrorBicat intCastFunctor`
the ceiling `2 : ℤ` gives an explicit left Kan extension over `(3 / 2 : ℝ)` which is a global error
minimiser for `Bicategory.precomp τ ι` under `NNRealMaxCat`-valued error. -/
theorem nnrealMaxCat_isCatGlobalMinimiser_of_isKan_witness :
    let absNN : ℝ → ℝ≥0 := fun r ↦ ⟨|r|, abs_nonneg r⟩
    let ErrInt : LocallyDiscrete ℤ ⥤ᴸ NNRealMaxCat :=
      { obj := fun _ ↦ default
        map := fun {x y} _ ↦ MaxNNReal.mk (absNN ((y.as - x.as : ℤ) : ℝ))
        map₂ := fun {x y f g} η ↦
          eqToHom (by obtain rfl := LocallyDiscrete.eq_of_hom η; rfl)
        mapId := fun _ ↦ OrderedMonoidSingleObj.homOfLE (by
          rw [OrderedMonoidSingleObj.id_eq_one, MaxNNReal.toNNReal_le_iff,
            MaxNNReal.toNNReal_one, MaxNNReal.toNNReal_mk]
          exact zero_le)
        mapComp := fun {x y z} f g ↦ OrderedMonoidSingleObj.homOfLE (by
          have hxy : x.as ≤ y.as := f.as.le
          have hyz : y.as ≤ z.as := g.as.le
          rw [OrderedMonoidSingleObj.comp_eq_mul, MaxNNReal.toNNReal_le_iff,
            MaxNNReal.toNNReal_mul, MaxNNReal.toNNReal_mk, MaxNNReal.toNNReal_mk,
            MaxNNReal.toNNReal_mk]
          have hxyR : (x.as : ℝ) ≤ y.as := by exact_mod_cast hxy
          have hyzR : (y.as : ℝ) ≤ z.as := by exact_mod_cast hyz
          refine max_le ?_ ?_ <;>
          · apply NNReal.coe_le_coe.mp
            change |((_ : ℤ) : ℝ)| ≤ |((_ : ℤ) : ℝ)|
            push_cast
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith)
        map₂_id := fun _ ↦ by subsingleton
        map₂_comp := fun _ _ ↦ by subsingleton
        mapComp_naturality_left := fun _ _ ↦ by subsingleton
        mapComp_naturality_right := fun _ _ ↦ by subsingleton
        map₂_associator := fun _ _ _ ↦ by subsingleton
        map₂_leftUnitor := fun _ ↦ by subsingleton
        map₂_rightUnitor := fun _ ↦ by subsingleton }
    let ErrReal : LocallyDiscrete ℝ ⥤ᴸ NNRealMaxCat :=
      { obj := fun _ ↦ default
        map := fun {x y} _ ↦ MaxNNReal.mk (absNN (y.as - x.as))
        map₂ := fun {x y f g} η ↦
          eqToHom (by obtain rfl := LocallyDiscrete.eq_of_hom η; rfl)
        mapId := fun _ ↦ OrderedMonoidSingleObj.homOfLE (by
          rw [OrderedMonoidSingleObj.id_eq_one, MaxNNReal.toNNReal_le_iff,
            MaxNNReal.toNNReal_one, MaxNNReal.toNNReal_mk]
          exact zero_le)
        mapComp := fun {x y z} f g ↦ OrderedMonoidSingleObj.homOfLE (by
          have hxy : x.as ≤ y.as := f.as.le
          have hyz : y.as ≤ z.as := g.as.le
          rw [OrderedMonoidSingleObj.comp_eq_mul, MaxNNReal.toNNReal_le_iff,
            MaxNNReal.toNNReal_mul, MaxNNReal.toNNReal_mk, MaxNNReal.toNNReal_mk,
            MaxNNReal.toNNReal_mk]
          refine max_le ?_ ?_ <;>
          · apply NNReal.coe_le_coe.mp
            change |_ - _| ≤ |_ - _|
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith)
        map₂_id := fun _ ↦ by subsingleton
        map₂_comp := fun _ _ ↦ by subsingleton
        mapComp_naturality_left := fun _ _ ↦ by subsingleton
        mapComp_naturality_right := fun _ _ ↦ by subsingleton
        map₂_associator := fun _ _ _ ↦ by subsingleton
        map₂_leftUnitor := fun _ ↦ by subsingleton
        map₂_rightUnitor := fun _ ↦ by subsingleton }
    let ι := ErrorBicat.iota inferInstance inferInstance intCastFunctor
    let τ := ErrorBicat.tau inferInstance inferInstance intCastFunctor
    let d : ErrorBicat.delta inferInstance inferInstance intCastFunctor ⟶ τ :=
      ErrorBicat.toDeltaTau inferInstance inferInstance intCastFunctor (3 / 2 : ℝ)
    let t : Bicategory.LeftExtension ι d :=
      ErrorBicat.leftExtensionMk inferInstance inferInstance intCastFunctor (2 : ℤ)
        (CategoryTheory.homOfLE (by norm_num : (3 / 2 : ℝ) ≤ ((2 : ℤ) : ℝ)))
    IsCatGlobalMinimiser intFloorFunctor ErrInt (1 : ℤ) (intCastFunctor.obj 1) ∧
      Nonempty t.IsKan ∧
      IsCatGlobalMinimiser (Bicategory.precomp τ ι) ErrReal d (2 : ℤ) := by
  intro absNN ErrInt ErrReal ι τ d t
  have : Quiver.IsThin (ErrorBicat.mu inferInstance inferInstance intCastFunctor ⟶ τ) :=
    ErrorBicat.isThin_mu_tau inferInstance inferInstance intCastFunctor (fun _ _ ↦ inferInstance)
  have ht : t.IsKan := by
    refine Bicategory.LeftExtension.IsKan.mk (fun s ↦ ?_) (fun s η ↦ ?_)
    · let extZ : ℤ := ErrorBicat.ofMuTau inferInstance inferInstance intCastFunctor s.extension
      have hle : (3 / 2 : ℝ) ≤ (extZ : ℝ) :=
        (ErrorBicat.leftExtensionUnit inferInstance inferInstance intCastFunctor s).le
      have hlt : (1 : ℤ) < extZ := by
        exact_mod_cast (by linarith : (1 : ℝ) < (extZ : ℝ))
      refine Bicategory.LeftExtension.homMk
        ((ErrorBicat.homMuTauEquiv inferInstance inferInstance intCastFunctor).symm
          (CategoryTheory.homOfLE (by omega : (2 : ℤ) ≤ extZ))) rfl
    · ext
      subsingleton
  exact ⟨isCatGlobalMinimiser_of_adjunction intCastAdjunction ErrInt 1, ⟨ht⟩,
    isCatGlobalMinimiser_of_isKan ht ErrReal⟩

end ExtensionRepresentation

end Papers.arxiv_2502_13810
