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

public import Papers.arxiv_2502_13810.Error

/-!
# Universal Representation: Set-Theoretic Error Minimisation as Kan Extensions

Formalization of Section 4 (`sections/universal.tex`) of Matthew Pugh, Jo Grundy, Corina Cirstea,
and Nick Harris, *Learning Is a Kan Extension* (`arXiv:2502.13810`).

## Main declarations

### Categories and 2-category construction for set-theoretic error minimisation
* `Papers.arxiv_2502_13810.HasSetMinimiser`: predicate expressing that a dataset `d : D` admits at
  least one global error minimiser under `Inf : M → D` and `Err : D → D → ℝ≥0`.
* `Papers.arxiv_2502_13810.modelCat`: thin groupoid on `M` with a unique morphism `m ⟶ m'` when
  `Inf m = Inf m'`.
* `Papers.arxiv_2502_13810.setAlg`: selector choosing a global error minimiser for each `d : D`
  satisfying `HasSetMinimiser Inf Err d`, normalized to lie in the fiber `Inf ⁻¹' {d}` whenever
  nonempty.
* `Papers.arxiv_2502_13810.datasetCat`: thin category on `D` with morphisms
  `d ⟶ Inf (setAlg Inf Err d hd)` together with identities.
* `Papers.arxiv_2502_13810.infFunctor`: functor `Inf : modelCat Inf ⥤ datasetCat Inf Err`.
* `Papers.arxiv_2502_13810.SetErrorBicat`, `Papers.arxiv_2502_13810.setErrorMu`,
  `Papers.arxiv_2502_13810.setErrorDelta`, `Papers.arxiv_2502_13810.setErrorTau`,
  `Papers.arxiv_2502_13810.setErrorIota`: three-object strict 2-category `𝕋` presenting `Inf` as
  precomposition `CategoryTheory.Bicategory.precomp setErrorTau setErrorIota`.

### Existence, soundness, and sharp representation theorems
* `Papers.arxiv_2502_13810.setAlgLeftExtension_isKan`,
  `Papers.arxiv_2502_13810.hasLeftKanExtension_setErrorIota_iff`: a left Kan extension of `d`
  along `setErrorIota` exists in `SetErrorBicat` if and only if `HasSetMinimiser Inf Err d`.
* `Papers.arxiv_2502_13810.isSetGlobalMinimiser_of_iso_leftExtension`,
  `Papers.arxiv_2502_13810.isSetGlobalMinimiser_of_iso_lan`: backward direction showing that any
  model `m` isomorphic to a left extension (in particular `Lan_ι d`) in `SetErrorBicat` is a global
  error minimiser.
* `Papers.arxiv_2502_13810.iso_lan_iff_inf_eq_setAlg`,
  `Papers.arxiv_2502_13810.isSetGlobalMinimiser_iff_iso_lan_of_unique_inf`: exact characterization
  of `m ≅ Lan_ι d` in `SetErrorBicat` and the sharp equivalence between `IsSetGlobalMinimiser` and
  `m ≅ Lan_ι d` when all global minimisers for `d` share a unique `Inf`-value.
* `Papers.arxiv_2502_13810.intCast_nnreal_universal_witness`: intended-domain non-vacuity check
  on `Int.cast : ℤ → ℝ` at `5 / 4 : ℝ`.

### Counterexamples to the unrestricted equivalence
* `Papers.arxiv_2502_13810.universal_representation_setErrorBicat_counterexample`: refutes the
  unrestricted forward implication in `SetErrorBicat` (both for `IsWeakKan` and `ι⁺ d`) on
  `(Bool, Fin 3)` with discrete `0/1` error.
* `Papers.arxiv_2502_13810.universal_representation_no_bicategory_counterexample`,
  `Papers.arxiv_2502_13810.universal_representation_no_bicategory_eq_counterexample`: shows no
  bicategory at all can satisfy the unrestricted equivalence under standard left Kan extensions
  (`IsKan`) for the `(Bool, Fin 3)` example.

## Source correspondence

* `sections/universal.tex`, `\label{theorem:universal_ml_representation}`
  (`\label{prop:mlrepresentation}`, `lines 5–96`): `modelCat`, `setAlg`, `datasetCat`,
  `infFunctor`, `SetErrorBicat`, `hasLeftKanExtension_setErrorIota_iff`,
  `isSetGlobalMinimiser_of_iso_lan`, `isSetGlobalMinimiser_iff_iso_lan_of_unique_inf`, and
  counterexamples.

## Formalization Notes

* `sections/universal.tex`, Theorem `\label{theorem:universal_ml_representation}` (`lines 5–10`):
  asserts without a uniqueness hypothesis on minimizing inference values that `m` is a global
  error minimiser with respect to `d` if and only if `m ≅ Lan_ι d`. While the existence equivalence
  and backward direction hold unconditionally, the forward implication fails whenever two global
  minimisers have distinct images under `Inf` (even for weak Kan extensions in `SetErrorBicat`, and
  across all bicategories under standard `IsKan`); see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2502_13810

open CategoryTheory
open scoped NNReal
open Bicategory

universe u v w u₁ u₂

section SetErrorCategories

/-- Existence predicate `d ∈ U` asserting that `d : D` admits at least one set-theoretic global
error minimiser under `Inf : M → D` and `Err : D → D → ℝ≥0`. -/
def HasSetMinimiser {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0) (d : D) :
    Prop :=
  ∃ m : M, IsSetGlobalMinimiser Inf Err d m

/-- Definitional characterization of `HasSetMinimiser`. -/
theorem hasSetMinimiser_def {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0)
    (d : D) :
    HasSetMinimiser Inf Err d ↔ ∃ m : M, IsSetGlobalMinimiser Inf Err d m :=
  Iff.rfl

/-- Unfolded characterization of `HasSetMinimiser`. -/
@[simp, grind =]
theorem hasSetMinimiser_iff {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0)
    (d : D) :
    HasSetMinimiser Inf Err d ↔ ∃ m : M, IsSetGlobalMinimiser Inf Err d m :=
  Iff.rfl

/-- The category `𝐌` on `M` having a unique morphism `m ⟶ m'` whenever `Inf m = Inf m'`. -/
@[instance_reducible]
def modelCat {M : Type u₁} {D : Type u₂} (Inf : M → D) : Category.{0, u₁} M where
  Hom m m' := PLift (Inf m = Inf m')
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Existence of a morphism in `modelCat Inf` coincides with equality under `Inf`. -/
@[simp]
theorem modelCat_hom_nonempty_iff {M : Type u₁} {D : Type u₂} (Inf : M → D) {m m' : M} :
    Nonempty (@Quiver.Hom M (modelCat Inf).toQuiver m m') ↔ Inf m = Inf m' :=
  ⟨fun ⟨f⟩ ↦ f.down, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Every hom-type in `modelCat Inf` is subsingleton. -/
theorem modelCat_isThin {M : Type u₁} {D : Type u₂} (Inf : M → D) (m m' : M) :
    Subsingleton (@Quiver.Hom M (modelCat Inf).toQuiver m m') :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- Construct an isomorphism in `modelCat Inf` from `Inf m = Inf m'`. -/
def modelCatIsoOfEq {M : Type u₁} {D : Type u₂} (Inf : M → D) {m m' : M}
    (h : Inf m = Inf m') : @Iso M (modelCat Inf) m m' :=
  @Iso.mk M (modelCat Inf) m m' ⟨h⟩ ⟨h.symm⟩ rfl rfl

/-- Existence of an isomorphism in `modelCat Inf` coincides with equality under `Inf`. -/
@[simp]
theorem modelCat_iso_iff {M : Type u₁} {D : Type u₂} (Inf : M → D) {m m' : M} :
    Nonempty (@Iso M (modelCat Inf) m m') ↔ Inf m = Inf m' :=
  ⟨fun ⟨i⟩ ↦ (@Iso.hom M (modelCat Inf) m m' i).down, fun h ↦ ⟨modelCatIsoOfEq Inf h⟩⟩

/-- Selector `Alg : U → M` picking a global error minimiser for each `d : D` with
`HasSetMinimiser Inf Err d`, returning a preimage of `d` under `Inf` whenever one exists. -/
noncomputable def setAlg {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0)
    (d : D) (hd : HasSetMinimiser Inf Err d) : M := by
  classical
  exact if h : ∃ m : M, Inf m = d then h.choose else hd.choose

/-- `setAlg` always outputs a global error minimiser with respect to `d`. -/
theorem setAlg_isSetGlobalMinimiser {M : Type u₁} {D : Type u₂} {Inf : M → D}
    {Err : D → D → ℝ≥0} (hErr : IsSetErrorFn Err) (d : D)
    (hd : HasSetMinimiser Inf Err d) :
    IsSetGlobalMinimiser Inf Err d (setAlg Inf Err d hd) := by
  classical
  rw [setAlg]
  split_ifs with h
  · exact isSetGlobalMinimiser_of_eq hErr h.choose_spec
  · exact hd.choose_spec

/-- Whenever `d` lies in the range of `Inf`, `setAlg` selects a model `m` with `Inf m = d`. -/
theorem inf_setAlg_eq_of_exists {M : Type u₁} {D : Type u₂} (Inf : M → D)
    (Err : D → D → ℝ≥0) (d : D) (hd : HasSetMinimiser Inf Err d)
    (hex : ∃ m : M, Inf m = d) :
    Inf (setAlg Inf Err d hd) = d := by
  classical
  rw [setAlg, dite_eq_left hex]
  exact hex.choose_spec

/-- The inference image `Inf (setAlg Inf Err d hd)` admits a global error minimiser whenever `Err`
vanishes on the diagonal. -/
theorem hasSetMinimiser_inf_setAlg {M : Type u₁} {D : Type u₂} {Inf : M → D}
    {Err : D → D → ℝ≥0} (hErr : IsSetErrorFn Err) (d : D)
    (hd : HasSetMinimiser Inf Err d) :
    HasSetMinimiser Inf Err (Inf (setAlg Inf Err d hd)) :=
  ⟨setAlg Inf Err d hd, isSetGlobalMinimiser_of_eq hErr rfl⟩

/-- Applying `Inf ∘ setAlg` at `d' = Inf (setAlg Inf Err d hd)` returns `d'` itself. -/
theorem inf_setAlg_inf_setAlg {M : Type u₁} {D : Type u₂} (Inf : M → D)
    (Err : D → D → ℝ≥0) (d : D) (hd : HasSetMinimiser Inf Err d)
    (hd' : HasSetMinimiser Inf Err (Inf (setAlg Inf Err d hd))) :
    Inf (setAlg Inf Err (Inf (setAlg Inf Err d hd)) hd') = Inf (setAlg Inf Err d hd) :=
  inf_setAlg_eq_of_exists Inf Err (Inf (setAlg Inf Err d hd)) hd' ⟨setAlg Inf Err d hd, rfl⟩

/-- The category `𝐃` on `D` having a unique morphism `d ⟶ d'` when `d = d'` or
`d' = Inf (setAlg Inf Err d hd)`. -/
@[instance_reducible]
def datasetCat {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0) :
    Category.{0, u₂} D where
  Hom d d' := PLift (d = d' ∨ ∃ hd : HasSetMinimiser Inf Err d, d' = Inf (setAlg Inf Err d hd))
  id _ := ⟨Or.inl rfl⟩
  comp f g := ⟨by
    rcases f.down with rfl | ⟨hd, rfl⟩
    · exact g.down
    · rcases g.down with rfl | ⟨hd', rfl⟩
      · exact Or.inr ⟨hd, rfl⟩
      · exact Or.inr ⟨hd, inf_setAlg_inf_setAlg Inf Err _ hd hd'⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Existence of a morphism in `datasetCat Inf Err`. -/
@[simp]
theorem datasetCat_hom_nonempty_iff {M : Type u₁} {D : Type u₂} (Inf : M → D)
    (Err : D → D → ℝ≥0) {d d' : D} :
    Nonempty (@Quiver.Hom D (datasetCat Inf Err).toQuiver d d') ↔
      d = d' ∨ ∃ hd : HasSetMinimiser Inf Err d, d' = Inf (setAlg Inf Err d hd) :=
  ⟨fun ⟨f⟩ ↦ f.down, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Every hom-type in `datasetCat Inf Err` is subsingleton. -/
theorem datasetCat_isThin {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0)
    (d d' : D) :
    Subsingleton (@Quiver.Hom D (datasetCat Inf Err).toQuiver d d') :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- Construct a morphism in `datasetCat Inf Err` from an equality `d = d'`. -/
def datasetCatHomOfEq {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0)
    {d d' : D} (h : d = d') :
    @Quiver.Hom D (datasetCat Inf Err).toQuiver d d' :=
  ⟨Or.inl h⟩

/-- Construct the canonical morphism `d ⟶ Inf (setAlg Inf Err d hd)` in `datasetCat`. -/
def datasetCatHomSetAlg {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0)
    (d : D) (hd : HasSetMinimiser Inf Err d) :
    @Quiver.Hom D (datasetCat Inf Err).toQuiver d (Inf (setAlg Inf Err d hd)) :=
  ⟨Or.inr ⟨hd, rfl⟩⟩

/-- The inference map `Inf : M → D` as a functor `modelCat Inf ⥤ datasetCat Inf Err`. -/
def infFunctor {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0) :
    @CategoryTheory.Functor M (modelCat Inf) D (datasetCat Inf Err) :=
  @CategoryTheory.Functor.mk M (modelCat Inf) D (datasetCat Inf Err) Inf
    (fun f ↦ datasetCatHomOfEq Inf Err f.down) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Object action of `infFunctor`. -/
@[simp]
theorem infFunctor_obj {M : Type u₁} {D : Type u₂} (Inf : M → D) (Err : D → D → ℝ≥0) (m : M) :
    @CategoryTheory.Functor.obj M (modelCat Inf) D (datasetCat Inf Err)
      (infFunctor Inf Err) m = Inf m :=
  rfl

/-- The three-object strict 2-category `𝕋` associated to a set-theoretic error minimisation
problem `(M, D, Inf, Err)`. -/
abbrev SetErrorBicat {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) : Type :=
  ErrorBicat (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)

/-- Object `μ` in `SetErrorBicat`. -/
abbrev setErrorMu {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) :
    SetErrorBicat Inf Err :=
  ErrorBicat.mu (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)

/-- Object `δ` in `SetErrorBicat`. -/
abbrev setErrorDelta {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) :
    SetErrorBicat Inf Err :=
  ErrorBicat.delta (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)

/-- Object `τ` in `SetErrorBicat`. -/
abbrev setErrorTau {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) :
    SetErrorBicat Inf Err :=
  ErrorBicat.tau (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)

/-- The 1-morphism `ι : δ ⟶ μ` in `SetErrorBicat`. -/
abbrev setErrorIota {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) :
    setErrorDelta Inf Err ⟶ setErrorMu Inf Err :=
  ErrorBicat.iota (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)

/-- The hom-type `μ ⟶ τ` in `SetErrorBicat` equals `M`. -/
theorem setErrorBicat_hom_mu_tau_eq {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) :
    (setErrorMu Inf Err ⟶ setErrorTau Inf Err) = M :=
  rfl

/-- The hom-type `δ ⟶ τ` in `SetErrorBicat` equals `D`. -/
theorem setErrorBicat_hom_delta_tau_eq {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) :
    (setErrorDelta Inf Err ⟶ setErrorTau Inf Err) = D :=
  rfl

/-- Precomposition along `setErrorIota` equals `infFunctor Inf Err`. -/
theorem setErrorBicat_precomp_eq {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) :
    Bicategory.precomp (setErrorTau Inf Err) (setErrorIota Inf Err) =
      infFunctor Inf Err :=
  ErrorBicat.precomp_tau_iota_eq (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)

/-- Thinness of the hom-category `μ ⟶ τ` in `SetErrorBicat`. -/
theorem setErrorBicat_isThin_mu_tau {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) :
    Quiver.IsThin (setErrorMu Inf Err ⟶ setErrorTau Inf Err) :=
  ErrorBicat.isThin_mu_tau (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)
    (modelCat_isThin Inf)

/-- Thinness of the hom-category `δ ⟶ τ` in `SetErrorBicat`. -/
theorem setErrorBicat_isThin_delta_tau {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0) :
    Quiver.IsThin (setErrorDelta Inf Err ⟶ setErrorTau Inf Err) :=
  ErrorBicat.isThin_delta_tau (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)
    (datasetCat_isThin Inf Err)

end SetErrorCategories

section UniversalRepresentation

/-- Canonical left extension of `d : D` along `setErrorIota` built from `setAlg`. -/
noncomputable def setAlgLeftExtension {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0)
    (d : D) (hd : HasSetMinimiser Inf Err d) :
    Bicategory.LeftExtension (setErrorIota Inf Err)
      (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
        (infFunctor Inf Err) d) :=
  ErrorBicat.leftExtensionMk (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)
    (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)
      (setAlg Inf Err d hd))
    (datasetCatHomSetAlg Inf Err d hd)

/-- Underlying model `extension` of `setAlgLeftExtension`. -/
@[simp]
theorem setAlgLeftExtension_extension {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0)
    (d : D) (hd : HasSetMinimiser Inf Err d) :
    (setAlgLeftExtension Inf Err d hd).extension =
      ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err)
        (setAlg Inf Err d hd) :=
  rfl

/-- Any left extension `s` of `d` along `setErrorIota` in `SetErrorBicat` witnesses
`HasSetMinimiser Inf Err d` and shares the same `Inf`-image as `setAlg Inf Err d hd`. -/
theorem exists_hasSetMinimiser_inf_eq_setAlg_of_leftExtension {M D : Type u} {Inf : M → D}
    {Err : D → D → ℝ≥0} (hErr : IsSetErrorFn Err) (d : D)
    (s : Bicategory.LeftExtension (setErrorIota Inf Err)
      (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
        (infFunctor Inf Err) d)) :
    ∃ hd : HasSetMinimiser Inf Err d,
      Inf (ErrorBicat.ofMuTau (modelCat Inf) (datasetCat Inf Err)
        (infFunctor Inf Err) s.extension) = Inf (setAlg Inf Err d hd) := by
  let extM : M := ErrorBicat.ofMuTau (modelCat Inf) (datasetCat Inf Err)
    (infFunctor Inf Err) s.extension
  have hunit : Nonempty (@Quiver.Hom D (datasetCat Inf Err).toQuiver d (Inf extM)) :=
    ⟨ErrorBicat.leftExtensionUnit (modelCat Inf) (datasetCat Inf Err)
      (infFunctor Inf Err) s⟩
  rw [datasetCat_hom_nonempty_iff] at hunit
  rcases hunit with heq | ⟨hd, hinf⟩
  · have hinf_eq : Inf extM = d := heq.symm
    have hd : HasSetMinimiser Inf Err d := ⟨extM, isSetGlobalMinimiser_of_eq hErr hinf_eq⟩
    exact ⟨hd, hinf_eq.trans (inf_setAlg_eq_of_exists Inf Err d hd ⟨extM, hinf_eq⟩).symm⟩
  · exact ⟨hd, hinf⟩

/-- The canonical extension `setAlgLeftExtension` is a left Kan extension (`IsKan`) in
`SetErrorBicat`. -/
theorem setAlgLeftExtension_isKan {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0)
    (hErr : IsSetErrorFn Err) (d : D) (hd : HasSetMinimiser Inf Err d) :
    Nonempty (setAlgLeftExtension Inf Err d hd).IsKan := by
  have : Quiver.IsThin (setErrorMu Inf Err ⟶ setErrorTau Inf Err) :=
    setErrorBicat_isThin_mu_tau Inf Err
  have : Quiver.IsThin (setErrorDelta Inf Err ⟶ setErrorTau Inf Err) :=
    setErrorBicat_isThin_delta_tau Inf Err
  refine ⟨Bicategory.LeftExtension.IsKan.mk (fun s ↦ ?_) (fun s _ ↦ by ext; subsingleton)⟩
  have hinf : Inf (setAlg Inf Err d hd) =
      Inf (ErrorBicat.ofMuTau (modelCat Inf) (datasetCat Inf Err)
        (infFunctor Inf Err) s.extension) := by
    obtain ⟨hd', h⟩ := exists_hasSetMinimiser_inf_eq_setAlg_of_leftExtension hErr d s
    exact h.symm
  exact Bicategory.LeftExtension.homMk
    ((ErrorBicat.homMuTauEquiv (modelCat Inf) (datasetCat Inf Err)
      (infFunctor Inf Err)).symm ⟨hinf⟩)
    (Subsingleton.elim _ _)

/-- Consequently, `setAlgLeftExtension` is a weak left Kan extension (`IsWeakKan`). -/
theorem setAlgLeftExtension_isWeakKan {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0)
    (hErr : IsSetErrorFn Err) (d : D) (hd : HasSetMinimiser Inf Err d) :
    (setAlgLeftExtension Inf Err d hd).IsWeakKan :=
  (setAlgLeftExtension_isKan Inf Err hErr d hd).some.isWeakKan

/-- A left Kan extension of `d` along `setErrorIota` exists in `SetErrorBicat` if and only if
`d` admits a set-theoretic global error minimiser. -/
theorem hasLeftKanExtension_setErrorIota_iff {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0)
    (hErr : IsSetErrorFn Err) (d : D) :
    HasLeftKanExtension (setErrorIota Inf Err)
        (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
          (infFunctor Inf Err) d) ↔
      HasSetMinimiser Inf Err d := by
  constructor
  · intro _
    exact (exists_hasSetMinimiser_inf_eq_setAlg_of_leftExtension hErr d
      (lanLeftExtension (setErrorIota Inf Err) _)).1
  · intro hd
    exact (setAlgLeftExtension_isKan Inf Err hErr d hd).some.hasLeftKanExtension

/-- Transfer of 2-isomorphism in `setErrorMu ⟶ setErrorTau` to equality under `Inf`. -/
theorem nonempty_iso_setErrorMuTau_iff {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0)
    (m₁ m₂ : setErrorMu Inf Err ⟶ setErrorTau Inf Err) :
    Nonempty (m₁ ≅ m₂) ↔
      Inf (ErrorBicat.ofMuTau (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err) m₁) =
        Inf (ErrorBicat.ofMuTau (modelCat Inf) (datasetCat Inf Err) (infFunctor Inf Err) m₂) := by
  let e := ErrorBicat.isoMuTauEquiv (modelCat Inf) (datasetCat Inf Err)
    (infFunctor Inf Err) (m₁ := m₁) (m₂ := m₂)
  constructor
  · rintro ⟨i⟩
    exact (modelCat_iso_iff Inf).mp ⟨e i⟩
  · intro h
    obtain ⟨j⟩ := (modelCat_iso_iff Inf).mpr h
    exact ⟨e.symm j⟩

/-- Unconditional backward implication in `SetErrorBicat`: if `m` is isomorphic to any left
extension `t` of `d` along `setErrorIota`, then `m` is a global error minimiser with respect to
`d`. -/
theorem isSetGlobalMinimiser_of_iso_leftExtension {M D : Type u} {Inf : M → D}
    {Err : D → D → ℝ≥0} (hErr : IsSetErrorFn Err) {d : D}
    {t : Bicategory.LeftExtension (setErrorIota Inf Err)
      (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
        (infFunctor Inf Err) d)}
    {m : M}
    (hi : Nonempty
      (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err)
          (infFunctor Inf Err) m ≅
        t.extension)) :
    IsSetGlobalMinimiser Inf Err d m := by
  obtain ⟨hd, hinf⟩ := exists_hasSetMinimiser_inf_eq_setAlg_of_leftExtension hErr d t
  have hm : Inf m = Inf (setAlg Inf Err d hd) :=
    ((nonempty_iso_setErrorMuTau_iff Inf Err _ _).mp hi).trans hinf
  rw [isSetGlobalMinimiser_iff]
  intro m'
  rw [hm]
  exact setAlg_isSetGlobalMinimiser hErr d hd m'

/-- Specialization of `isSetGlobalMinimiser_of_iso_leftExtension` to the canonical left Kan
extension `(setErrorIota Inf Err)⁺ d`. -/
theorem isSetGlobalMinimiser_of_iso_lan {M D : Type u} {Inf : M → D}
    {Err : D → D → ℝ≥0} (hErr : IsSetErrorFn Err) {d : D}
    [HasLeftKanExtension (setErrorIota Inf Err)
      (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
        (infFunctor Inf Err) d)]
    {m : M}
    (hi : Nonempty
      (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err)
          (infFunctor Inf Err) m ≅
        (setErrorIota Inf Err)⁺
          (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
            (infFunctor Inf Err) d))) :
    IsSetGlobalMinimiser Inf Err d m :=
  isSetGlobalMinimiser_of_iso_leftExtension hErr (t := lanLeftExtension _ _) hi

/-- Exact characterization of `m ≅ Lan_ι d` in `SetErrorBicat`: `m` is isomorphic to the left
Kan extension `(setErrorIota Inf Err)⁺ d` if and only if `Inf m = Inf (setAlg Inf Err d hd)`
for a witness `hd : HasSetMinimiser Inf Err d`. -/
theorem iso_lan_iff_inf_eq_setAlg {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0)
    (hErr : IsSetErrorFn Err) (d : D)
    [HasLeftKanExtension (setErrorIota Inf Err)
      (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
        (infFunctor Inf Err) d)]
    (m : M) :
    Nonempty
        (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err)
            (infFunctor Inf Err) m ≅
          (setErrorIota Inf Err)⁺
            (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
              (infFunctor Inf Err) d)) ↔
      ∃ hd : HasSetMinimiser Inf Err d, Inf m = Inf (setAlg Inf Err d hd) := by
  obtain ⟨hd, hinf⟩ := exists_hasSetMinimiser_inf_eq_setAlg_of_leftExtension hErr d
    (lanLeftExtension (setErrorIota Inf Err) _)
  rw [nonempty_iso_setErrorMuTau_iff Inf Err]
  constructor
  · intro hm
    exact ⟨hd, hm.trans hinf⟩
  · rintro ⟨hd', hm⟩
    exact hm.trans hinf.symm

/-- Exact characterization of `∃ t, t.IsWeakKan ∧ Nonempty (m ≅ t.extension)` in `SetErrorBicat`.
-/
theorem exists_isWeakKan_iso_iff_inf_eq_setAlg {M D : Type u} (Inf : M → D) (Err : D → D → ℝ≥0)
    (hErr : IsSetErrorFn Err) (d : D) (m : M) :
    (∃ t : Bicategory.LeftExtension (setErrorIota Inf Err)
        (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
          (infFunctor Inf Err) d),
        t.IsWeakKan ∧
        Nonempty
          (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err)
              (infFunctor Inf Err) m ≅
            t.extension)) ↔
      ∃ hd : HasSetMinimiser Inf Err d, Inf m = Inf (setAlg Inf Err d hd) := by
  constructor
  · rintro ⟨t, _, hi⟩
    obtain ⟨hd, hinf⟩ := exists_hasSetMinimiser_inf_eq_setAlg_of_leftExtension hErr d t
    exact ⟨hd, ((nonempty_iso_setErrorMuTau_iff Inf Err _ _).mp hi).trans hinf⟩
  · rintro ⟨hd, hm⟩
    refine ⟨setAlgLeftExtension Inf Err d hd,
      setAlgLeftExtension_isWeakKan Inf Err hErr d hd, ?_⟩
    rw [setAlgLeftExtension_extension, nonempty_iso_setErrorMuTau_iff Inf Err]
    exact hm

/-- Sharp representation equivalence in `SetErrorBicat` under uniqueness of minimizing inference
values (`Inf m₁ = Inf m₂`), formulated with weak Kan extensions (`IsWeakKan`). -/
theorem isSetGlobalMinimiser_iff_exists_isWeakKan_of_unique_inf {M D : Type u} (Inf : M → D)
    (Err : D → D → ℝ≥0) (hErr : IsSetErrorFn Err) (d : D)
    (huniq : ∀ m₁ m₂ : M, IsSetGlobalMinimiser Inf Err d m₁ →
      IsSetGlobalMinimiser Inf Err d m₂ → Inf m₁ = Inf m₂)
    (m : M) :
    IsSetGlobalMinimiser Inf Err d m ↔
      ∃ t : Bicategory.LeftExtension (setErrorIota Inf Err)
          (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
            (infFunctor Inf Err) d),
        t.IsWeakKan ∧
        Nonempty
          (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err)
              (infFunctor Inf Err) m ≅
            t.extension) := by
  rw [exists_isWeakKan_iso_iff_inf_eq_setAlg Inf Err hErr]
  constructor
  · intro hm
    have hd : HasSetMinimiser Inf Err d := ⟨m, hm⟩
    exact ⟨hd, huniq m (setAlg Inf Err d hd) hm (setAlg_isSetGlobalMinimiser hErr d hd)⟩
  · rintro ⟨hd, hm⟩
    intro m'
    rw [hm]
    exact setAlg_isSetGlobalMinimiser hErr d hd m'

/-- Sharp representation equivalence in `SetErrorBicat` under uniqueness of minimizing inference
values, formulated with standard Kan extensions (`IsKan`). -/
theorem isSetGlobalMinimiser_iff_exists_isKan_of_unique_inf {M D : Type u} (Inf : M → D)
    (Err : D → D → ℝ≥0) (hErr : IsSetErrorFn Err) (d : D)
    (huniq : ∀ m₁ m₂ : M, IsSetGlobalMinimiser Inf Err d m₁ →
      IsSetGlobalMinimiser Inf Err d m₂ → Inf m₁ = Inf m₂)
    (m : M) :
    IsSetGlobalMinimiser Inf Err d m ↔
      ∃ t : Bicategory.LeftExtension (setErrorIota Inf Err)
          (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
            (infFunctor Inf Err) d),
        Nonempty t.IsKan ∧
        Nonempty
          (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err)
              (infFunctor Inf Err) m ≅
            t.extension) := by
  constructor
  · intro hm
    have hd : HasSetMinimiser Inf Err d := ⟨m, hm⟩
    refine ⟨setAlgLeftExtension Inf Err d hd,
      setAlgLeftExtension_isKan Inf Err hErr d hd, ?_⟩
    rw [setAlgLeftExtension_extension, nonempty_iso_setErrorMuTau_iff Inf Err]
    exact huniq m (setAlg Inf Err d hd) hm (setAlg_isSetGlobalMinimiser hErr d hd)
  · rintro ⟨t, _, hi⟩
    exact isSetGlobalMinimiser_of_iso_leftExtension hErr hi

/-- Sharp representation equivalence for the canonical left Kan extension
`(setErrorIota Inf Err)⁺ d` under uniqueness of minimizing inference values. -/
theorem isSetGlobalMinimiser_iff_iso_lan_of_unique_inf {M D : Type u} (Inf : M → D)
    (Err : D → D → ℝ≥0) (hErr : IsSetErrorFn Err) (d : D)
    [HasLeftKanExtension (setErrorIota Inf Err)
      (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
        (infFunctor Inf Err) d)]
    (huniq : ∀ m₁ m₂ : M, IsSetGlobalMinimiser Inf Err d m₁ →
      IsSetGlobalMinimiser Inf Err d m₂ → Inf m₁ = Inf m₂)
    (m : M) :
    IsSetGlobalMinimiser Inf Err d m ↔
      Nonempty
        (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err)
            (infFunctor Inf Err) m ≅
          (setErrorIota Inf Err)⁺
            (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
              (infFunctor Inf Err) d)) := by
  rw [iso_lan_iff_inf_eq_setAlg Inf Err hErr]
  constructor
  · intro hm
    have hd : HasSetMinimiser Inf Err d := ⟨m, hm⟩
    exact ⟨hd, huniq m (setAlg Inf Err d hd) hm (setAlg_isSetGlobalMinimiser hErr d hd)⟩
  · rintro ⟨hd, hm⟩ m'
    rw [hm]
    exact setAlg_isSetGlobalMinimiser hErr d hd m'

/-- Intended-domain non-vacuity check on `ℤ → ℝ` with absolute-difference error at `d = 5 / 4`:
all global minimisers share the unique inference image `1 : ℝ`, so `HasLeftKanExtension` holds,
`1 : ℤ` is both a global minimiser and isomorphic to `Lan_ι (5 / 4)` in `SetErrorBicat`, while
`2 : ℤ` is neither. -/
theorem intCast_nnreal_universal_witness :
    let Err : ℝ → ℝ → ℝ≥0 := fun x y ↦ ⟨|x - y|, abs_nonneg _⟩
    let d : ℝ := 5 / 4
    (∀ m₁ m₂ : ℤ, IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err d m₁ →
        IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err d m₂ → (m₁ : ℝ) = m₂) ∧
      HasLeftKanExtension (setErrorIota (Int.cast : ℤ → ℝ) Err)
        (ErrorBicat.toDeltaTau (modelCat Int.cast) (datasetCat Int.cast Err)
          (infFunctor Int.cast Err) d) ∧
      (∀ [HasLeftKanExtension (setErrorIota (Int.cast : ℤ → ℝ) Err)
            (ErrorBicat.toDeltaTau (modelCat Int.cast) (datasetCat Int.cast Err)
              (infFunctor Int.cast Err) d)],
        (IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err d 1 ∧
          Nonempty
            (ErrorBicat.toMuTau (modelCat Int.cast) (datasetCat Int.cast Err)
                (infFunctor Int.cast Err) (1 : ℤ) ≅
              (setErrorIota (Int.cast : ℤ → ℝ) Err)⁺
                (ErrorBicat.toDeltaTau (modelCat Int.cast) (datasetCat Int.cast Err)
                  (infFunctor Int.cast Err) d))) ∧
        (¬ IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err d 2 ∧
          ¬ Nonempty
            (ErrorBicat.toMuTau (modelCat Int.cast) (datasetCat Int.cast Err)
                (infFunctor Int.cast Err) (2 : ℤ) ≅
              (setErrorIota (Int.cast : ℤ → ℝ) Err)⁺
                (ErrorBicat.toDeltaTau (modelCat Int.cast) (datasetCat Int.cast Err)
                  (infFunctor Int.cast Err) d)))) := by
  intro Err d
  have hErr : IsSetErrorFn Err := fun x y h ↦ by
    subst h
    dsimp [Err]
    apply Subtype.ext
    simp
  have h1 : IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err d 1 := by
    intro z
    apply NNReal.coe_le_coe.mp
    change |(5 / 4 : ℝ) - (1 : ℤ)| ≤ |(5 / 4 : ℝ) - (z : ℤ)|
    have hz : z ≤ 1 ∨ 2 ≤ z := by omega
    rcases hz with hz1 | hz2
    · have hzR : (z : ℝ) ≤ 1 := by exact_mod_cast hz1
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz2
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
  have hm_eq_one : ∀ m : ℤ, IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err d m → m = 1 := by
    intro m hm
    have hle := NNReal.coe_le_coe.mpr (hm 1)
    change |(5 / 4 : ℝ) - (m : ℤ)| ≤ |(5 / 4 : ℝ) - (1 : ℤ)| at hle
    have hcases : m ≤ 0 ∨ m = 1 ∨ 2 ≤ m := by omega
    rcases hcases with hm0 | rfl | hm2
    · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hle
      linarith
    · rfl
    · have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at hle
      linarith
  have huniq : ∀ m₁ m₂ : ℤ, IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err d m₁ →
      IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err d m₂ → (m₁ : ℝ) = m₂ := by
    intro m₁ m₂ hm₁ hm₂
    rw [hm_eq_one m₁ hm₁, hm_eq_one m₂ hm₂]
  have hkan : HasLeftKanExtension (setErrorIota (Int.cast : ℤ → ℝ) Err)
      (ErrorBicat.toDeltaTau (modelCat Int.cast) (datasetCat Int.cast Err)
        (infFunctor Int.cast Err) d) :=
    (hasLeftKanExtension_setErrorIota_iff Int.cast Err hErr d).mpr ⟨1, h1⟩
  have hn2 : ¬ IsSetGlobalMinimiser (Int.cast : ℤ → ℝ) Err d 2 := by
    intro h2
    have heq := hm_eq_one 2 h2
    omega
  refine ⟨huniq, hkan, ?_⟩
  intro _
  refine ⟨⟨h1, ?_⟩, ⟨hn2, ?_⟩⟩
  · exact (isSetGlobalMinimiser_iff_iso_lan_of_unique_inf Int.cast Err hErr d huniq 1).mp h1
  · rw [← isSetGlobalMinimiser_iff_iso_lan_of_unique_inf Int.cast Err hErr d huniq 2]
    exact hn2

end UniversalRepresentation

section Counterexamples

private theorem twoPoint_min_one_false :
    IsSetGlobalMinimiser (fun b : Bool ↦ if b then (2 : Fin 3) else 0)
      (fun x y : Fin 3 ↦ if x = y then (0 : ℝ≥0) else 1) 1 false := by
  intro m
  cases m <;> simp

private theorem twoPoint_min_one_true :
    IsSetGlobalMinimiser (fun b : Bool ↦ if b then (2 : Fin 3) else 0)
      (fun x y : Fin 3 ↦ if x = y then (0 : ℝ≥0) else 1) 1 true := by
  intro m
  cases m <;> simp

private theorem twoPoint_min_zero_false :
    IsSetGlobalMinimiser (fun b : Bool ↦ if b then (2 : Fin 3) else 0)
      (fun x y : Fin 3 ↦ if x = y then (0 : ℝ≥0) else 1) 0 false := by
  intro m
  cases m <;> simp

private theorem twoPoint_not_min_zero_true :
    ¬ IsSetGlobalMinimiser (fun b : Bool ↦ if b then (2 : Fin 3) else 0)
      (fun x y : Fin 3 ↦ if x = y then (0 : ℝ≥0) else 1) 0 true := by
  intro h
  have h0 := h false
  simp at h0

/-- Counterexample in `SetErrorBicat`: for `M = Bool`, `D = Fin 3`, `Inf false = 0`, `Inf true = 2`,
and `Err x y = if x = y then 0 else 1`, both `false` and `true` are global minimisers wrt `1`, yet
the unrestricted equivalence `IsSetGlobalMinimiser ↔ m ≅ Lan_ι 1` fails in `SetErrorBicat` for
both weak left Kan extensions (`IsWeakKan`) and the canonical left Kan extension `ι⁺ 1`. -/
theorem universal_representation_setErrorBicat_counterexample :
    let Inf : Bool → Fin 3 := fun b ↦ if b then 2 else 0
    let Err : Fin 3 → Fin 3 → ℝ≥0 := fun x y ↦ if x = y then 0 else 1
    IsSetErrorFn Err ∧
      HasLeftKanExtension (setErrorIota Inf Err)
        (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
          (infFunctor Inf Err) 1) ∧
      IsSetGlobalMinimiser Inf Err 1 false ∧
      IsSetGlobalMinimiser Inf Err 1 true ∧
      (¬ ∀ m : Bool,
        IsSetGlobalMinimiser Inf Err 1 m ↔
          ∃ t : Bicategory.LeftExtension (setErrorIota Inf Err)
              (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
                (infFunctor Inf Err) 1),
            t.IsWeakKan ∧
            Nonempty
              (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err)
                  (infFunctor Inf Err) m ≅
                t.extension)) ∧
      (∀ [HasLeftKanExtension (setErrorIota Inf Err)
            (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
              (infFunctor Inf Err) 1)],
        ¬ ∀ m : Bool,
          IsSetGlobalMinimiser Inf Err 1 m ↔
            Nonempty
              (ErrorBicat.toMuTau (modelCat Inf) (datasetCat Inf Err)
                  (infFunctor Inf Err) m ≅
                (setErrorIota Inf Err)⁺
                  (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
                    (infFunctor Inf Err) 1))) := by
  intro Inf Err
  have hErr : IsSetErrorFn Err := fun x y h ↦ by subst h; simp [Err]
  have hkan : HasLeftKanExtension (setErrorIota Inf Err)
      (ErrorBicat.toDeltaTau (modelCat Inf) (datasetCat Inf Err)
        (infFunctor Inf Err) 1) :=
    (hasLeftKanExtension_setErrorIota_iff Inf Err hErr 1).mpr ⟨false, twoPoint_min_one_false⟩
  refine ⟨hErr, hkan, twoPoint_min_one_false, twoPoint_min_one_true, ?_, ?_⟩
  · intro hiff
    obtain ⟨hdF, hF⟩ :=
      (exists_isWeakKan_iso_iff_inf_eq_setAlg Inf Err hErr 1 false).mp
        ((hiff false).mp twoPoint_min_one_false)
    obtain ⟨hdT, hT⟩ :=
      (exists_isWeakKan_iso_iff_inf_eq_setAlg Inf Err hErr 1 true).mp
        ((hiff true).mp twoPoint_min_one_true)
    have h02 : Inf false = Inf true := hF.trans hT.symm
    revert h02
    decide
  · intro _ hiff
    obtain ⟨hdF, hF⟩ :=
      (iso_lan_iff_inf_eq_setAlg Inf Err hErr 1 false).mp ((hiff false).mp twoPoint_min_one_false)
    obtain ⟨hdT, hT⟩ :=
      (iso_lan_iff_inf_eq_setAlg Inf Err hErr 1 true).mp ((hiff true).mp twoPoint_min_one_true)
    have h02 : Inf false = Inf true := hF.trans hT.symm
    revert h02
    decide

/-- Universal impossibility across all bicategories: for `M = Bool`, `D = Fin 3`, `Inf false = 0`,
`Inf true = 2`, `Err x y = if x = y then 0 else 1`, no bicategory `B` equipped with
`eM : (μ ⟶ τ) ≃ Bool` and `eD : (δ ⟶ τ) ≃ Fin 3` can satisfy
`IsSetGlobalMinimiser Inf Err d m ↔ ∃ t, t.IsKan ∧ Nonempty (m ≅ t.extension)` for all `d` and
`m`. -/
theorem universal_representation_no_bicategory_counterexample :
    let Inf : Bool → Fin 3 := fun b ↦ if b then 2 else 0
    let Err : Fin 3 → Fin 3 → ℝ≥0 := fun x y ↦ if x = y then 0 else 1
    IsSetErrorFn Err ∧
      ∀ {B : Type u} [Bicategory.{w, v} B] {μ δ τ : B} (ι : δ ⟶ μ)
        (eM : (μ ⟶ τ) ≃ Bool) (eD : (δ ⟶ τ) ≃ Fin 3),
        ¬ (∀ (d : Fin 3) (m : Bool),
          IsSetGlobalMinimiser Inf Err d m ↔
            ∃ t : Bicategory.LeftExtension ι (eD.symm d),
              Nonempty t.IsKan ∧ Nonempty (eM.symm m ≅ t.extension)) := by
  intro Inf Err
  refine ⟨fun x y h ↦ by subst h; simp [Err], ?_⟩
  intro B _ μ δ τ ι eM eD hiff
  obtain ⟨t₁, ⟨ht₁⟩, ⟨i₁⟩⟩ := (hiff 1 false).mp twoPoint_min_one_false
  obtain ⟨t₂, ⟨ht₂⟩, ⟨i₂⟩⟩ := (hiff 1 true).mp twoPoint_min_one_true
  have i₁₂ : t₁.extension ≅ t₂.extension :=
    Comma.rightIso (Bicategory.LeftExtension.IsKan.uniqueUpToIso ht₁ ht₂)
  have iFT : eM.symm true ≅ eM.symm false := i₂ ≪≫ i₁₂.symm ≪≫ i₁.symm
  obtain ⟨t₀, ⟨ht₀⟩, ⟨i₀⟩⟩ := (hiff 0 false).mp twoPoint_min_zero_false
  have hmin0true : IsSetGlobalMinimiser Inf Err 0 true :=
    (hiff 0 true).mpr ⟨t₀, ⟨ht₀⟩, ⟨iFT ≪≫ i₀⟩⟩
  exact twoPoint_not_min_zero_true hmin0true

/-- Negation of the unrestricted bicategorical representation statement: for
`(Bool, Fin 3, fun b ↦ if b then 2 else 0, fun x y ↦ if x = y then 0 else 1)`, there is no
bicategory `B` (in any universe) realizing `M = (μ ⟶ τ)`, `D = (δ ⟶ τ)`, `Inf = (ι ≫ ·)`, and
the unrestricted equivalence with standard left Kan extensions (`IsKan`). -/
theorem universal_representation_no_bicategory_eq_counterexample :
    let Inf : Bool → Fin 3 := fun b ↦ if b then 2 else 0
    let Err : Fin 3 → Fin 3 → ℝ≥0 := fun x y ↦ if x = y then 0 else 1
    ¬ ∃ (B : Type u) (_ : Bicategory.{w, 0} B) (μ δ τ : B) (ι : δ ⟶ μ)
        (hM : (μ ⟶ τ) = Bool) (hD : (δ ⟶ τ) = Fin 3),
        (∀ m : Bool, cast hD (ι ≫ cast hM.symm m) = Inf m) ∧
        (∀ (d : Fin 3) (m : Bool),
          IsSetGlobalMinimiser Inf Err d m ↔
            ∃ t : Bicategory.LeftExtension ι (cast hD.symm d),
              Nonempty t.IsKan ∧ Nonempty (cast hM.symm m ≅ t.extension)) := by
  intro Inf Err ⟨B, _, μ, δ, τ, ι, hM, hD, _, hiff⟩
  exact universal_representation_no_bicategory_counterexample.2 ι
    (Equiv.cast hM) (Equiv.cast hD) hiff

end Counterexamples

end Papers.arxiv_2502_13810
