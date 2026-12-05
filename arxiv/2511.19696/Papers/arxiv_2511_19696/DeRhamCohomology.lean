module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Kontogeorgis, Orestis Lygdas, "On
   the de Rham cohomology of cyclic covers", arXiv:2511.19696, https://arxiv.org/abs/2511.19696.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19696.TwoChartSections
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Invertible

/-!
# Čech Structure Cohomology and the Hodge–de Rham Sequence

This module develops the general two-chart Čech cohomology `H¹(X, 𝒪_X)`, the Čech first de Rham
cohomology group `H¹_dR(X/k)`, and the canonical maps `i : H⁰(X, Ω_X) → H¹_dR(X/k)` and
`p : H¹_dR(X/k) → H¹(X, 𝒪_X)` on `X = TauCeti.AlgebraicGeometry.twoChartModel hF hx`, proving
`dim_k H¹(X, 𝒪_X) = g`, injectivity of `i`, and exactness `range i = ker p`.

## Main declarations

* `Papers.«arxiv-2511.19696».CechH1O` and `Papers.«arxiv-2511.19696».cechH1OEquivCohomologyOne`:
  the Čech realization `𝒪_X(U₀ ∩ U_∞) / {f₀ - f_∞}` of `H¹(X, 𝒪_X)` and its `k`-linear
  identification with `Cohomology (𝟙_ X.Modules) 1`.
* `Papers.«arxiv-2511.19696».finrank_cechH1O`: `dim_k H¹(X, 𝒪_X) = genus k F`.
* `Papers.«arxiv-2511.19696».DeRhamCocycle`, `Papers.«arxiv-2511.19696».DeRhamH1`,
  `Papers.«arxiv-2511.19696».hodgeDeRhamI`, `Papers.«arxiv-2511.19696».hodgeDeRhamP`: the Čech
  de Rham space `H¹_dR(X/k)` and canonical Hodge–de Rham maps.
* `Papers.«arxiv-2511.19696».hodgeDeRhamI_injective` and
  `Papers.«arxiv-2511.19696».range_hodgeDeRhamI_eq_ker_hodgeDeRhamP`: injectivity of `i` and
  exactness in the middle of the Hodge–de Rham sequence.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§2.2 L380–417, §2.3 L509–528, §3.2 L697–703,
  §3.3 L773–792).
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.twoChartModel

namespace Papers.arxiv_2511_19696

section CechStructureCohomology

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0)

/-- Inclusion of `chartOverlap` into `chartZero`. -/
theorem chartOverlap_le_chartZero : chartOverlap hF hx ≤ chartZero hF hx := inf_le_left

/-- Inclusion of `chartOverlap` into `chartInfty`. -/
theorem chartOverlap_le_chartInfty : chartOverlap hF hx ≤ chartInfty hF hx := inf_le_right

private noncomputable def toUnitO {U : (twoChartModel hF hx).Opens}
    (f : Γ(twoChartModel hF hx, U)) :
    Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules), U) :=
  f

private noncomputable def ofUnitO {U : (twoChartModel hF hx).Opens}
    (f : Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules), U)) :
    Γ(twoChartModel hF hx, U) :=
  f

/-- The `Γ(X, ⊤)`-submodule of Čech 1-coboundaries `{f₀|_{U₀∩U_∞} - f_∞|_{U₀∩U_∞}}` inside
`Γ(𝟙_ X.Modules, U₀ ⊓ U_∞)`. -/
noncomputable def cechCoboundaryO :
    Submodule Γ(twoChartModel hF hx, ⊤)
      Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules), chartOverlap hF hx) :=
  LinearMap.range (mayerVietorisSectionsDifferenceLinear
    (𝟙_ (twoChartModel hF hx).Modules)
    (chartZero hF hx) (chartInfty hF hx))

/-- The Čech realization `𝒪_X(U₀ ∩ U_∞) / {f₀ - f_∞}` of `H¹(X, 𝒪_X)`. -/
noncomputable def CechH1O : Type u :=
  Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules), chartOverlap hF hx) ⧸
    cechCoboundaryO hF hx

noncomputable instance : AddCommGroup (CechH1O hF hx) :=
  inferInstanceAs (AddCommGroup (_ ⧸ cechCoboundaryO hF hx))

noncomputable instance : Module k (CechH1O hF hx) :=
  let _ : Module Γ(twoChartModel hF hx, ⊤) (CechH1O hF hx) :=
    inferInstanceAs (Module Γ(twoChartModel hF hx, ⊤) (_ ⧸ cechCoboundaryO hF hx))
  Module.compHom (CechH1O hF hx)
    (Scheme.Modules.baseRingToGlobalSections k (twoChartModel hF hx))

/-- Quotient class of a section `f ∈ Γ(X, U₀ ⊓ U_∞)` in `CechH1O`. -/
noncomputable def cechH1OMk (f : Γ(twoChartModel hF hx, chartOverlap hF hx)) : CechH1O hF hx :=
  Submodule.Quotient.mk
    (M := Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules),
      chartOverlap hF hx))
    (p := cechCoboundaryO hF hx) f

@[simp]
theorem cechH1OMk_zero : cechH1OMk hF hx 0 = 0 :=
  Submodule.Quotient.mk_zero _

@[simp]
theorem cechH1OMk_add (f g : Γ(twoChartModel hF hx, chartOverlap hF hx)) :
    cechH1OMk hF hx (f + g) = cechH1OMk hF hx f + cechH1OMk hF hx g :=
  Submodule.Quotient.mk_add (M := Γ((𝟙_ (twoChartModel hF hx).Modules :
    (twoChartModel hF hx).Modules), chartOverlap hF hx)) (x := f) (y := g)
    (cechCoboundaryO hF hx)

@[simp]
theorem cechH1OMk_sub (f g : Γ(twoChartModel hF hx, chartOverlap hF hx)) :
    cechH1OMk hF hx (f - g) = cechH1OMk hF hx f - cechH1OMk hF hx g :=
  Submodule.Quotient.mk_sub (M := Γ((𝟙_ (twoChartModel hF hx).Modules :
    (twoChartModel hF hx).Modules), chartOverlap hF hx)) (x := f) (y := g)
    (cechCoboundaryO hF hx)

@[simp]
theorem cechH1OMk_neg (f : Γ(twoChartModel hF hx, chartOverlap hF hx)) :
    cechH1OMk hF hx (-f) = -cechH1OMk hF hx f :=
  Submodule.Quotient.mk_neg (M := Γ((𝟙_ (twoChartModel hF hx).Modules :
    (twoChartModel hF hx).Modules), chartOverlap hF hx)) (x := f) (cechCoboundaryO hF hx)

theorem cechH1OMk_baseRing_mul (c : k) (f : Γ(twoChartModel hF hx, chartOverlap hF hx)) :
    cechH1OMk hF hx
        (((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartOverlap hF hx)) c *
          f) =
      c • cechH1OMk hF hx f := by
  let fU : Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules),
      chartOverlap hF hx) := toUnitO hF hx f
  let r : Γ(twoChartModel hF hx, ⊤) :=
    Scheme.Modules.baseRingToGlobalSections k (twoChartModel hF hx) c
  have hmul : toUnitO hF hx
        (((twoChartModel hF hx).baseRingToStructurePresheaf k).app
            (op (chartOverlap hF hx)) c * f) = r • fU := by
    rw [Scheme.Modules.sectionsGlobal_smul, Scheme.Modules.unit_smul_eq_mul,
      Scheme.baseRingToStructurePresheaf_app]
    rfl
  change Submodule.Quotient.mk (M := Γ((𝟙_ (twoChartModel hF hx).Modules :
      (twoChartModel hF hx).Modules), chartOverlap hF hx))
      (p := cechCoboundaryO hF hx) (toUnitO hF hx _) =
    r • Submodule.Quotient.mk (M := Γ((𝟙_ (twoChartModel hF hx).Modules :
      (twoChartModel hF hx).Modules), chartOverlap hF hx))
      (p := cechCoboundaryO hF hx) fU
  rw [hmul]
  exact @Submodule.Quotient.mk_smul Γ(twoChartModel hF hx, ⊤)
    Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules), chartOverlap hF hx)
    _ _ _ (cechCoboundaryO hF hx) Γ(twoChartModel hF hx, ⊤) _ _ _ r fU

theorem cechH1OMk_surjective : Function.Surjective (cechH1OMk hF hx) :=
  Submodule.Quotient.mk_surjective (M := Γ((𝟙_ (twoChartModel hF hx).Modules :
    (twoChartModel hF hx).Modules), chartOverlap hF hx)) (cechCoboundaryO hF hx)

/-- Identification `CechH1O ≃ₗ[k] Cohomology 𝒪_X 1`. -/
noncomputable def cechH1OEquivCohomologyOne :
    CechH1O hF hx ≃ₗ[k]
      Scheme.Modules.Cohomology (𝟙_ (twoChartModel hF hx).Modules) 1 :=
  let e : (Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules),
        chartOverlap hF hx) ⧸ cechCoboundaryO hF hx) ≃ₗ[Γ(twoChartModel hF hx, ⊤)]
      Scheme.Modules.Cohomology (𝟙_ (twoChartModel hF hx).Modules) 1 :=
    sectionsQuotientLinearEquivCohomologyOne
      (𝟙_ (twoChartModel hF hx).Modules)
      (chartZero hF hx) (chartInfty hF hx)
      (chartZero_sup_chartInfty_eq_top hF hx)
      (subsingleton_cohomologyOn_one_chartZero hF hx
        (𝟙_ (twoChartModel hF hx).Modules))
      (subsingleton_cohomologyOn_one_chartInfty hF hx
        (𝟙_ (twoChartModel hF hx).Modules))
  { toFun := fun y ↦ e y
    invFun := fun z ↦ e.symm z
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add'
    map_smul' := fun c y ↦ e.map_smul
      (Scheme.Modules.baseRingToGlobalSections k (twoChartModel hF hx) c) y }

/-- Vanishing criterion for a Čech cocycle in `CechH1O`. -/
theorem cechH1OMk_eq_zero_iff (f : Γ(twoChartModel hF hx, chartOverlap hF hx)) :
    cechH1OMk hF hx f = 0 ↔
      ∃ (f₀ : Γ(twoChartModel hF hx, chartZero hF hx))
        (fInf : Γ(twoChartModel hF hx, chartInfty hF hx)),
        (twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
          (twoChartModel hF hx).presheaf.map
            (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf = f := by
  let fU : Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules),
      chartOverlap hF hx) := toUnitO hF hx f
  have hq : Submodule.Quotient.mk
      (M := Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules),
        chartOverlap hF hx))
      (p := cechCoboundaryO hF hx) fU = 0 ↔ fU ∈ cechCoboundaryO hF hx :=
    Submodule.Quotient.mk_eq_zero (M := Γ((𝟙_ (twoChartModel hF hx).Modules :
      (twoChartModel hF hx).Modules), chartOverlap hF hx)) (x := fU) (cechCoboundaryO hF hx)
  let fU' : Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules),
      chartZero hF hx ⊓ chartInfty hF hx) := fU
  have hmem : fU ∈ cechCoboundaryO hF hx ↔
      fU' ∈ LinearMap.range (mayerVietorisSectionsDifferenceLinear
        (𝟙_ (twoChartModel hF hx).Modules) (chartZero hF hx) (chartInfty hF hx)) :=
    Iff.rfl
  refine (hq.trans hmem).trans ?_
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f₀, fInf⟩, h⟩
    refine ⟨ofUnitO hF hx f₀, ofUnitO hF hx fInf, ?_⟩
    rw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply] at h
    exact h
  · rintro ⟨f₀, fInf, h⟩
    refine ⟨⟨toUnitO hF hx f₀, toUnitO hF hx fInf⟩, ?_⟩
    rw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply]
    exact h

private noncomputable def ofUnitOHom :
    Γ((𝟙_ (twoChartModel hF hx).Modules : (twoChartModel hF hx).Modules),
        chartOverlap hF hx) →+
      Γ(twoChartModel hF hx, chartOverlap hF hx) where
  toFun := ofUnitO hF hx
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma cechH1OLift_ker {M : Type*} [AddCommGroup M]
    (φ : Γ(twoChartModel hF hx, chartOverlap hF hx) →+ M)
    (hker : ∀ (f₀ : Γ(twoChartModel hF hx, chartZero hF hx))
      (fInf : Γ(twoChartModel hF hx, chartInfty hF hx)),
      φ ((twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf) = 0) :
    (cechCoboundaryO hF hx).toAddSubgroup ≤ (φ.comp (ofUnitOHom hF hx)).ker := by
  intro f hf
  have hmk : cechH1OMk hF hx (ofUnitO hF hx f) = 0 :=
    (Submodule.Quotient.mk_eq_zero (cechCoboundaryO hF hx)).mpr hf
  obtain ⟨f₀, fInf, h⟩ := (cechH1OMk_eq_zero_iff hF hx (ofUnitO hF hx f)).mp hmk
  change φ (ofUnitO hF hx f) = 0
  rw [← h]
  exact hker f₀ fInf

/-- Descend a `k`-linear map on `Γ(X, U₀ ⊓ U_∞)` vanishing on Čech coboundaries to `CechH1O`. -/
noncomputable def cechH1OLift {M : Type*} [AddCommGroup M] [Module k M]
    (φ : Γ(twoChartModel hF hx, chartOverlap hF hx) →+ M)
    (hsmul : ∀ (c : k) (f : Γ(twoChartModel hF hx, chartOverlap hF hx)),
      φ (((twoChartModel hF hx).baseRingToStructurePresheaf k).app
        (op (chartOverlap hF hx)) c * f) = c • φ f)
    (hker : ∀ (f₀ : Γ(twoChartModel hF hx, chartZero hF hx))
      (fInf : Γ(twoChartModel hF hx, chartInfty hF hx)),
      φ ((twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf) = 0) :
    CechH1O hF hx →ₗ[k] M where
  toFun := QuotientAddGroup.lift (cechCoboundaryO hF hx).toAddSubgroup
    (φ.comp (ofUnitOHom hF hx)) (cechH1OLift_ker hF hx φ hker)
  map_add' y₁ y₂ := map_add _ y₁ y₂
  map_smul' c y := by
    obtain ⟨f, rfl⟩ := cechH1OMk_surjective hF hx y
    rw [RingHom.id_apply, ← cechH1OMk_baseRing_mul hF hx c f]
    change QuotientAddGroup.lift (cechCoboundaryO hF hx).toAddSubgroup
        (φ.comp (ofUnitOHom hF hx)) (cechH1OLift_ker hF hx φ hker)
        (QuotientAddGroup.mk (toUnitO hF hx _)) =
      c • QuotientAddGroup.lift (cechCoboundaryO hF hx).toAddSubgroup
        (φ.comp (ofUnitOHom hF hx)) (cechH1OLift_ker hF hx φ hker)
        (QuotientAddGroup.mk (toUnitO hF hx f))
    rw [QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk]
    exact hsmul c f

@[simp]
theorem cechH1OLift_cechH1OMk {M : Type*} [AddCommGroup M] [Module k M]
    (φ : Γ(twoChartModel hF hx, chartOverlap hF hx) →+ M)
    (hsmul : ∀ (c : k) (f : Γ(twoChartModel hF hx, chartOverlap hF hx)),
      φ (((twoChartModel hF hx).baseRingToStructurePresheaf k).app
        (op (chartOverlap hF hx)) c * f) = c • φ f)
    (hker : ∀ (f₀ : Γ(twoChartModel hF hx, chartZero hF hx))
      (fInf : Γ(twoChartModel hF hx, chartInfty hF hx)),
      φ ((twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf) = 0)
    (f : Γ(twoChartModel hF hx, chartOverlap hF hx)) :
    cechH1OLift hF hx φ hsmul hker (cechH1OMk hF hx f) = φ f := by
  change QuotientAddGroup.lift (cechCoboundaryO hF hx).toAddSubgroup
      (φ.comp (ofUnitOHom hF hx)) (cechH1OLift_ker hF hx φ hker)
      (QuotientAddGroup.mk (toUnitO hF hx f)) = φ f
  rw [QuotientAddGroup.lift_mk]
  rfl

/-- Embed a rational function `f : F` regular on `U₀ ⊓ U_∞` into `CechH1O`. -/
noncomputable def cechH1OOfFunction (hxt : Transcendental k x) (f : F)
    (hf : f ∈ Set.range (functionOfSection hxt (chartOverlap hF hx))) : CechH1O hF hx :=
  cechH1OMk hF hx (sectionOfFunction hxt (chartOverlap hF hx) f hf)

theorem cechH1OOfFunction_def (hxt : Transcendental k x) (f : F)
    (hf : f ∈ Set.range (functionOfSection hxt (chartOverlap hF hx))) :
    cechH1OOfFunction hF hx hxt f hf =
      cechH1OMk hF hx (sectionOfFunction hxt (chartOverlap hF hx) f hf) := by
  rw [cechH1OOfFunction]

theorem cechH1OOfFunction_eq_of_eq (hxt : Transcendental k x) {f g : F}
    (hf : f ∈ Set.range (functionOfSection hxt (chartOverlap hF hx)))
    (hg : g ∈ Set.range (functionOfSection hxt (chartOverlap hF hx))) (heq : f = g) :
    cechH1OOfFunction hF hx hxt f hf = cechH1OOfFunction hF hx hxt g hg := by
  subst heq
  rfl

/-- Finite dimensionality of `H¹(X, 𝒪_X)` over `k`. -/
theorem finiteDimensional_cechH1O (hxt : Transcendental k x) :
    FiniteDimensional k (CechH1O hF hx) := by
  have _ := isCurveOver (hF := hF) (hx := hx) hxt
  have _ := isNoetherian (hF := hF) (hx := hx)
  have hle : ∀ y : twoChartModel hF hx, coheight y ≤ 1 := fun y ↦ coheight_le_one y
  let iso : (𝟙_ (twoChartModel hF hx).Modules) ≅
      SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (twoChartModel hF hx)) :=
    SchemeWeilDivisor.unitIsoSheafZero hle
  have _ : FiniteDimensional k
      (Scheme.Modules.Cohomology
        (SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (twoChartModel hF hx))) 1) :=
    SchemeWeilDivisor.finiteDimensional_cohomology_one_sheaf_of_isFunctionField
      (valuativeCriterion_existence hF hx) hle Scheme.IsCurveOver.isFunctionField 0
  let e1 : CechH1O hF hx ≃ₗ[k]
      Scheme.Modules.Cohomology
        (SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (twoChartModel hF hx))) 1 :=
    (cechH1OEquivCohomologyOne hF hx).trans
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso k iso 1)
  exact e1.symm.finiteDimensional

/-- Over an algebraically closed field (or any `IsIntegrallyClosedIn k F`),
`dim_k H¹(X, 𝒪_X) = genus k F`. -/
theorem finrank_cechH1O (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F) :
    Module.finrank k (CechH1O hF hx) = genus k F := by
  have _ := isCurveOver (hF := hF) (hx := hx) hxt
  have _ := isNoetherian (hF := hF) (hx := hx)
  have hle : ∀ y : twoChartModel hF hx, coheight y ≤ 1 := fun y ↦ coheight_le_one y
  let iso : (𝟙_ (twoChartModel hF hx).Modules) ≅
      SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (twoChartModel hF hx)) :=
    SchemeWeilDivisor.unitIsoSheafZero hle
  let e1 : CechH1O hF hx ≃ₗ[k]
      Scheme.Modules.Cohomology
        (SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (twoChartModel hF hx))) 1 :=
    (cechH1OEquivCohomologyOne hF hx).trans
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso k iso 1)
  rw [e1.finrank_eq]
  have hrr := eulerCharBelow_sheaf_eq_degree_add_one_sub_genus (hF := hF) (hx := hx) hxt hk
    (0 : SchemeWeilDivisor (twoChartModel hF hx))
  have hdim0 : Module.finrank k
      (Scheme.Modules.Cohomology
        (SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (twoChartModel hF hx))) 0) = 1 := by
    rw [finrank_cohomology_zero_sheaf_eq_dim hxt 0, map_zero,
      Divisor.dim_zero_of_isIntegrallyClosedIn hF hk]
  rw [Scheme.Modules.eulerCharBelow_two, hdim0, map_zero, Divisor.degree_zero] at hrr
  omega

end CechStructureCohomology

section DeRhamCohomology

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0)

private noncomputable def dSect (U : (twoChartModel hF hx).Opens)
    (f : Γ(twoChartModel hF hx, U)) :
    Γ((twoChartModel hF hx).relativeDifferentials k, U) :=
  ((twoChartModel hF hx).universalDerivation k).d f

private lemma dSect_zero (U : (twoChartModel hF hx).Opens) : dSect hF hx U 0 = 0 :=
  ((twoChartModel hF hx).universalDerivation k).d.map_zero

private lemma dSect_add (U : (twoChartModel hF hx).Opens) (f g : Γ(twoChartModel hF hx, U)) :
    dSect hF hx U (f + g) = dSect hF hx U f + dSect hF hx U g :=
  ((twoChartModel hF hx).universalDerivation k).d.map_add f g

private lemma dSect_neg (U : (twoChartModel hF hx).Opens) (f : Γ(twoChartModel hF hx, U)) :
    dSect hF hx U (-f) = -dSect hF hx U f :=
  ((twoChartModel hF hx).universalDerivation k).d.map_neg f

private lemma dSect_sub (U : (twoChartModel hF hx).Opens) (f g : Γ(twoChartModel hF hx, U)) :
    dSect hF hx U (f - g) = dSect hF hx U f - dSect hF hx U g :=
  ((twoChartModel hF hx).universalDerivation k).d.map_sub f g

private lemma dSect_nsmul (U : (twoChartModel hF hx).Opens) (n : ℕ)
    (f : Γ(twoChartModel hF hx, U)) :
    dSect hF hx U (n • f) = n • dSect hF hx U f :=
  map_nsmul ((twoChartModel hF hx).universalDerivation k).d n f

private lemma dSect_zsmul (U : (twoChartModel hF hx).Opens) (n : ℤ)
    (f : Γ(twoChartModel hF hx, U)) :
    dSect hF hx U (n • f) = n • dSect hF hx U f :=
  map_zsmul ((twoChartModel hF hx).universalDerivation k).d n f

private lemma dSect_map {U V : (twoChartModel hF hx).Opens} (i : U ⟶ V)
    (f : Γ(twoChartModel hF hx, V)) :
    ((twoChartModel hF hx).relativeDifferentials k).presheaf.map i.op (dSect hF hx V f) =
      dSect hF hx U ((twoChartModel hF hx).presheaf.map i.op f) := by
  exact (((twoChartModel hF hx).universalDerivation k).d_map i.op f).symm

private lemma universalDerivation_smul_baseRing (U : (twoChartModel hF hx).Opens)
    (c : k) (a : Γ(twoChartModel hF hx, U)) :
    dSect hF hx U
        (((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op U) c * a) =
      ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op U) c • dSect hF hx U a := by
  let hd := (twoChartModel hF hx).universalDerivation k
  have h1 := hd.d_mul (((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op U) c) a
  have h2 := hd.d_app (X := op U) c
  rw [h2, smul_zero, add_zero] at h1
  rw [dSect]
  exact h1

private noncomputable def resDiff {U V : (twoChartModel hF hx).Opens} (hUV : U ≤ V)
    (ω : Γ((twoChartModel hF hx).relativeDifferentials k, V)) :
    Γ((twoChartModel hF hx).relativeDifferentials k, U) :=
  ((twoChartModel hF hx).relativeDifferentials k).presheaf.map (homOfLE hUV).op ω

private lemma resDiff_zero {U V : (twoChartModel hF hx).Opens} (hUV : U ≤ V) :
    resDiff hF hx hUV 0 = 0 := map_zero _

private lemma resDiff_add {U V : (twoChartModel hF hx).Opens} (hUV : U ≤ V)
    (ω₁ ω₂ : Γ((twoChartModel hF hx).relativeDifferentials k, V)) :
    resDiff hF hx hUV (ω₁ + ω₂) = resDiff hF hx hUV ω₁ + resDiff hF hx hUV ω₂ := map_add _ _ _

private lemma resDiff_neg {U V : (twoChartModel hF hx).Opens} (hUV : U ≤ V)
    (ω : Γ((twoChartModel hF hx).relativeDifferentials k, V)) :
    resDiff hF hx hUV (-ω) = -resDiff hF hx hUV ω := map_neg _ _

private lemma resDiff_sub {U V : (twoChartModel hF hx).Opens} (hUV : U ≤ V)
    (ω₁ ω₂ : Γ((twoChartModel hF hx).relativeDifferentials k, V)) :
    resDiff hF hx hUV (ω₁ - ω₂) = resDiff hF hx hUV ω₁ - resDiff hF hx hUV ω₂ := map_sub _ _ _

private lemma resDiff_nsmul {U V : (twoChartModel hF hx).Opens} (hUV : U ≤ V) (n : ℕ)
    (ω : Γ((twoChartModel hF hx).relativeDifferentials k, V)) :
    resDiff hF hx hUV (n • ω) = n • resDiff hF hx hUV ω := map_nsmul _ _ _

private lemma resDiff_zsmul {U V : (twoChartModel hF hx).Opens} (hUV : U ≤ V) (n : ℤ)
    (ω : Γ((twoChartModel hF hx).relativeDifferentials k, V)) :
    resDiff hF hx hUV (n • ω) = n • resDiff hF hx hUV ω := map_zsmul _ _ _

/-- Čech de Rham 1-cocycles `(ω₀, ω_∞, f₀∞)` on `{U₀, U_∞}` satisfying
`df₀∞ = ω₀|_{U₀∩U_∞} - ω_∞|_{U₀∩U_∞}`. -/
@[ext]
structure DeRhamCocycle : Type u where
  /-- Differential component on `U₀`. -/
  ω₀ : Γ((twoChartModel hF hx).relativeDifferentials k, chartZero hF hx)
  /-- Differential component on `U_∞`. -/
  ωInf : Γ((twoChartModel hF hx).relativeDifferentials k, chartInfty hF hx)
  /-- Function component on `U₀ ⊓ U_∞`. -/
  f0Inf : Γ(twoChartModel hF hx, chartOverlap hF hx)
  /-- The Čech de Rham cocycle equation `ω₀|_{U₀∩U_∞} - ω_∞|_{U₀∩U_∞} = d f₀∞`. -/
  cocycle :
    ((twoChartModel hF hx).relativeDifferentials k).presheaf.map
          (homOfLE (chartOverlap_le_chartZero hF hx)).op ω₀ -
        ((twoChartModel hF hx).relativeDifferentials k).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op ωInf =
      (((twoChartModel hF hx).universalDerivation k).d f0Inf :
        Γ((twoChartModel hF hx).relativeDifferentials k, chartOverlap hF hx))

noncomputable instance : Zero (DeRhamCocycle hF hx) where
  zero :=
    { ω₀ := 0
      ωInf := 0
      f0Inf := 0
      cocycle := by
        change resDiff hF hx (chartOverlap_le_chartZero hF hx) 0 -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) 0 =
          dSect hF hx (chartOverlap hF hx) 0
        rw [resDiff_zero, resDiff_zero, sub_self, dSect_zero] }

noncomputable instance : Add (DeRhamCocycle hF hx) where
  add z₁ z₂ :=
    { ω₀ := z₁.ω₀ + z₂.ω₀
      ωInf := z₁.ωInf + z₂.ωInf
      f0Inf := z₁.f0Inf + z₂.f0Inf
      cocycle := by
        have h1 : resDiff hF hx (chartOverlap_le_chartZero hF hx) z₁.ω₀ -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) z₁.ωInf =
            dSect hF hx (chartOverlap hF hx) z₁.f0Inf := z₁.cocycle
        have h2 : resDiff hF hx (chartOverlap_le_chartZero hF hx) z₂.ω₀ -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) z₂.ωInf =
            dSect hF hx (chartOverlap hF hx) z₂.f0Inf := z₂.cocycle
        change resDiff hF hx (chartOverlap_le_chartZero hF hx) (z₁.ω₀ + z₂.ω₀) -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) (z₁.ωInf + z₂.ωInf) =
          dSect hF hx (chartOverlap hF hx) (z₁.f0Inf + z₂.f0Inf)
        rw [resDiff_add, resDiff_add, dSect_add, ← h1, ← h2]
        abel }

noncomputable instance : Neg (DeRhamCocycle hF hx) where
  neg z :=
    { ω₀ := -z.ω₀
      ωInf := -z.ωInf
      f0Inf := -z.f0Inf
      cocycle := by
        have hz : resDiff hF hx (chartOverlap_le_chartZero hF hx) z.ω₀ -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) z.ωInf =
            dSect hF hx (chartOverlap hF hx) z.f0Inf := z.cocycle
        change resDiff hF hx (chartOverlap_le_chartZero hF hx) (-z.ω₀) -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) (-z.ωInf) =
          dSect hF hx (chartOverlap hF hx) (-z.f0Inf)
        rw [resDiff_neg, resDiff_neg, dSect_neg, ← hz]
        abel }

noncomputable instance : Sub (DeRhamCocycle hF hx) where
  sub z₁ z₂ :=
    { ω₀ := z₁.ω₀ - z₂.ω₀
      ωInf := z₁.ωInf - z₂.ωInf
      f0Inf := z₁.f0Inf - z₂.f0Inf
      cocycle := by
        have h1 : resDiff hF hx (chartOverlap_le_chartZero hF hx) z₁.ω₀ -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) z₁.ωInf =
            dSect hF hx (chartOverlap hF hx) z₁.f0Inf := z₁.cocycle
        have h2 : resDiff hF hx (chartOverlap_le_chartZero hF hx) z₂.ω₀ -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) z₂.ωInf =
            dSect hF hx (chartOverlap hF hx) z₂.f0Inf := z₂.cocycle
        change resDiff hF hx (chartOverlap_le_chartZero hF hx) (z₁.ω₀ - z₂.ω₀) -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) (z₁.ωInf - z₂.ωInf) =
          dSect hF hx (chartOverlap hF hx) (z₁.f0Inf - z₂.f0Inf)
        rw [resDiff_sub, resDiff_sub, dSect_sub, ← h1, ← h2]
        abel }

noncomputable instance : SMul ℕ (DeRhamCocycle hF hx) where
  smul n z :=
    { ω₀ := n • z.ω₀
      ωInf := n • z.ωInf
      f0Inf := n • z.f0Inf
      cocycle := by
        have hz : resDiff hF hx (chartOverlap_le_chartZero hF hx) z.ω₀ -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) z.ωInf =
            dSect hF hx (chartOverlap hF hx) z.f0Inf := z.cocycle
        change resDiff hF hx (chartOverlap_le_chartZero hF hx) (n • z.ω₀) -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) (n • z.ωInf) =
          dSect hF hx (chartOverlap hF hx) (n • z.f0Inf)
        rw [resDiff_nsmul, resDiff_nsmul, dSect_nsmul, ← hz, smul_sub] }

noncomputable instance : SMul ℤ (DeRhamCocycle hF hx) where
  smul n z :=
    { ω₀ := n • z.ω₀
      ωInf := n • z.ωInf
      f0Inf := n • z.f0Inf
      cocycle := by
        have hz : resDiff hF hx (chartOverlap_le_chartZero hF hx) z.ω₀ -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) z.ωInf =
            dSect hF hx (chartOverlap hF hx) z.f0Inf := z.cocycle
        change resDiff hF hx (chartOverlap_le_chartZero hF hx) (n • z.ω₀) -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) (n • z.ωInf) =
          dSect hF hx (chartOverlap hF hx) (n • z.f0Inf)
        rw [resDiff_zsmul, resDiff_zsmul, dSect_zsmul, ← hz, smul_sub] }

noncomputable instance : AddCommGroup (DeRhamCocycle hF hx) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · change (n.succ : ℤ) • a.ω₀ = (n : ℤ) • a.ω₀ + a.ω₀
      push_cast; rw [add_zsmul, one_zsmul]
    · change (n.succ : ℤ) • a.ωInf = (n : ℤ) • a.ωInf + a.ωInf
      push_cast; rw [add_zsmul, one_zsmul]
    · change (n.succ : ℤ) • a.f0Inf = (n : ℤ) • a.f0Inf + a.f0Inf
      push_cast; rw [add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext
    · change Int.negSucc n • a.ω₀ = -((n.succ : ℤ) • a.ω₀)
      rw [Int.negSucc_eq, neg_zsmul, Nat.succ_eq_add_one]; push_cast; rfl
    · change Int.negSucc n • a.ωInf = -((n.succ : ℤ) • a.ωInf)
      rw [Int.negSucc_eq, neg_zsmul, Nat.succ_eq_add_one]; push_cast; rfl
    · change Int.negSucc n • a.f0Inf = -((n.succ : ℤ) • a.f0Inf)
      rw [Int.negSucc_eq, neg_zsmul, Nat.succ_eq_add_one]; push_cast; rfl

noncomputable instance : SMul k (DeRhamCocycle hF hx) where
  smul c z :=
    { ω₀ :=
        ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartZero hF hx)) c •
          z.ω₀
      ωInf :=
        ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartInfty hF hx)) c •
          z.ωInf
      f0Inf :=
        ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartOverlap hF hx)) c *
          z.f0Inf
      cocycle := by
        change resDiff hF hx (chartOverlap_le_chartZero hF hx) _ -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) _ =
          dSect hF hx (chartOverlap hF hx) _
        have h1 : resDiff hF hx (chartOverlap_le_chartZero hF hx)
              (((twoChartModel hF hx).baseRingToStructurePresheaf k).app
                (op (chartZero hF hx)) c • z.ω₀) =
            ((twoChartModel hF hx).baseRingToStructurePresheaf k).app
                (op (chartOverlap hF hx)) c •
              resDiff hF hx (chartOverlap_le_chartZero hF hx) z.ω₀ :=
          Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul k
            ((twoChartModel hF hx).relativeDifferentials k)
            (homOfLE (chartOverlap_le_chartZero hF hx)) c z.ω₀
        have h2 : resDiff hF hx (chartOverlap_le_chartInfty hF hx)
              (((twoChartModel hF hx).baseRingToStructurePresheaf k).app
                (op (chartInfty hF hx)) c • z.ωInf) =
            ((twoChartModel hF hx).baseRingToStructurePresheaf k).app
                (op (chartOverlap hF hx)) c •
              resDiff hF hx (chartOverlap_le_chartInfty hF hx) z.ωInf :=
          Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul k
            ((twoChartModel hF hx).relativeDifferentials k)
            (homOfLE (chartOverlap_le_chartInfty hF hx)) c z.ωInf
        have h3 := universalDerivation_smul_baseRing hF hx (chartOverlap hF hx) c z.f0Inf
        have hz : resDiff hF hx (chartOverlap_le_chartZero hF hx) z.ω₀ -
            resDiff hF hx (chartOverlap_le_chartInfty hF hx) z.ωInf =
            dSect hF hx (chartOverlap hF hx) z.f0Inf := z.cocycle
        rw [h1, h2, ← smul_sub, hz, h3] }

@[simp]
private lemma deRhamCocycle_zero_ω₀ : (0 : DeRhamCocycle hF hx).ω₀ = 0 := rfl

@[simp]
private lemma deRhamCocycle_zero_ωInf : (0 : DeRhamCocycle hF hx).ωInf = 0 := rfl

@[simp]
private lemma deRhamCocycle_zero_f0Inf : (0 : DeRhamCocycle hF hx).f0Inf = 0 := rfl

@[simp]
private lemma deRhamCocycle_add_ω₀ (a b : DeRhamCocycle hF hx) : (a + b).ω₀ = a.ω₀ + b.ω₀ := rfl

@[simp]
private lemma deRhamCocycle_add_ωInf (a b : DeRhamCocycle hF hx) :
    (a + b).ωInf = a.ωInf + b.ωInf := rfl

@[simp]
private lemma deRhamCocycle_add_f0Inf (a b : DeRhamCocycle hF hx) :
    (a + b).f0Inf = a.f0Inf + b.f0Inf := rfl

@[simp]
private lemma deRhamCocycle_smul_ω₀ (c : k) (z : DeRhamCocycle hF hx) :
    (c • z).ω₀ =
      ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartZero hF hx)) c • z.ω₀ :=
  rfl

@[simp]
private lemma deRhamCocycle_smul_ωInf (c : k) (z : DeRhamCocycle hF hx) :
    (c • z).ωInf =
      ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartInfty hF hx)) c •
        z.ωInf :=
  rfl

@[simp]
private lemma deRhamCocycle_smul_f0Inf (c : k) (z : DeRhamCocycle hF hx) :
    (c • z).f0Inf =
      ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartOverlap hF hx)) c *
        z.f0Inf :=
  rfl

noncomputable instance : Module k (DeRhamCocycle hF hx) where
  one_smul z := by ext <;> simp
  mul_smul c₁ c₂ z := by
    ext
    · simp only [deRhamCocycle_smul_ω₀, map_mul, mul_smul]
    · simp only [deRhamCocycle_smul_ωInf, map_mul, mul_smul]
    · simp only [deRhamCocycle_smul_f0Inf, map_mul, mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by
    ext
    · simp only [deRhamCocycle_smul_ω₀, deRhamCocycle_add_ω₀, smul_add]
    · simp only [deRhamCocycle_smul_ωInf, deRhamCocycle_add_ωInf, smul_add]
    · simp only [deRhamCocycle_smul_f0Inf, deRhamCocycle_add_f0Inf, mul_add]
  add_smul c₁ c₂ z := by
    ext
    · simp only [deRhamCocycle_smul_ω₀, map_add, add_smul, deRhamCocycle_add_ω₀]
    · simp only [deRhamCocycle_smul_ωInf, map_add, add_smul, deRhamCocycle_add_ωInf]
    · simp only [deRhamCocycle_smul_f0Inf, map_add, add_mul, deRhamCocycle_add_f0Inf]
  zero_smul z := by ext <;> simp

/-- Coboundary cocycle `(df₀, df_∞, f₀|_{U₀∩U_∞} - f_∞|_{U₀∩U_∞})`. -/
noncomputable def deRhamCoboundary (f₀ : Γ(twoChartModel hF hx, chartZero hF hx))
    (fInf : Γ(twoChartModel hF hx, chartInfty hF hx)) : DeRhamCocycle hF hx where
  ω₀ := dSect hF hx (chartZero hF hx) f₀
  ωInf := dSect hF hx (chartInfty hF hx) fInf
  f0Inf :=
    (twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
      (twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf
  cocycle := by
    change resDiff hF hx (chartOverlap_le_chartZero hF hx) (dSect hF hx (chartZero hF hx) f₀) -
        resDiff hF hx (chartOverlap_le_chartInfty hF hx) (dSect hF hx (chartInfty hF hx) fInf) =
      dSect hF hx (chartOverlap hF hx) _
    have h1 := dSect_map hF hx (homOfLE (chartOverlap_le_chartZero hF hx)) f₀
    have h2 := dSect_map hF hx (homOfLE (chartOverlap_le_chartInfty hF hx)) fInf
    rw [resDiff, resDiff, h1, h2, dSect_sub]

/-- The `k`-submodule of Čech de Rham 1-coboundaries inside `DeRhamCocycle`. -/
noncomputable def deRhamCoboundarySubmodule : Submodule k (DeRhamCocycle hF hx) where
  carrier := {z | ∃ f₀ fInf, deRhamCoboundary hF hx f₀ fInf = z}
  zero_mem' := ⟨0, 0, by
    ext
    · exact dSect_zero hF hx (chartZero hF hx)
    · exact dSect_zero hF hx (chartInfty hF hx)
    · change (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartZero hF hx)).op 0 -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op 0 = 0
      rw [map_zero, map_zero, sub_self]⟩
  add_mem' := by
    rintro z₁ z₂ ⟨f₀, fInf, rfl⟩ ⟨g₀, gInf, rfl⟩
    refine ⟨f₀ + g₀, fInf + gInf, ?_⟩
    ext
    · exact dSect_add hF hx (chartZero hF hx) f₀ g₀
    · exact dSect_add hF hx (chartInfty hF hx) fInf gInf
    · change (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartZero hF hx)).op (f₀ + g₀) -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op (fInf + gInf) =
        ((twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf) +
        ((twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartZero hF hx)).op g₀ -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op gInf)
      rw [map_add, map_add]
      abel
  smul_mem' := by
    rintro c z ⟨f₀, fInf, rfl⟩
    refine ⟨((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartZero hF hx)) c *
        f₀,
      ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartInfty hF hx)) c *
        fInf, ?_⟩
    ext
    · exact universalDerivation_smul_baseRing hF hx (chartZero hF hx) c f₀
    · exact universalDerivation_smul_baseRing hF hx (chartInfty hF hx) c fInf
    · have hl := congrArg (fun φ ↦ φ.hom c)
        (((twoChartModel hF hx).baseRingToStructurePresheaf k).naturality
          (homOfLE (chartOverlap_le_chartZero hF hx)).op)
      have hr := congrArg (fun φ ↦ φ.hom c)
        (((twoChartModel hF hx).baseRingToStructurePresheaf k).naturality
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op)
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
        CommRingCat.hom_comp, RingHom.comp_apply] at hl hr
      change (twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartZero hF hx)).op _ -
          (twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartInfty hF hx)).op _ =
        ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartOverlap hF hx)) c *
          ((twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
          (twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf)
      simp only [map_mul, ← hl, ← hr]
      ring

/-- The Čech first de Rham cohomology group `H¹_dR(X/k)` of `twoChartModel hF hx`. -/
noncomputable def DeRhamH1 : Type u :=
  DeRhamCocycle hF hx ⧸ deRhamCoboundarySubmodule hF hx

noncomputable instance : AddCommGroup (DeRhamH1 hF hx) :=
  inferInstanceAs (AddCommGroup (_ ⧸ deRhamCoboundarySubmodule hF hx))

noncomputable instance : Module k (DeRhamH1 hF hx) :=
  inferInstanceAs (Module k (_ ⧸ deRhamCoboundarySubmodule hF hx))

/-- Quotient class of a Čech de Rham cocycle in `DeRhamH1`. -/
noncomputable def deRhamH1Mk (z : DeRhamCocycle hF hx) : DeRhamH1 hF hx :=
  Submodule.Quotient.mk (M := DeRhamCocycle hF hx) (p := deRhamCoboundarySubmodule hF hx) z

private lemma deRhamH1Mk_surjective : Function.Surjective (deRhamH1Mk hF hx) :=
  Submodule.Quotient.mk_surjective (M := DeRhamCocycle hF hx) (deRhamCoboundarySubmodule hF hx)

/-- Constructor for a class in `DeRhamH1` from Kähler differentials `ω₀, ω_∞ : Ω[F⁄k]` regular
on `U₀, U_∞` and `f₀∞ : F` regular on `U₀ ⊓ U_∞` satisfying `df₀∞ = ω₀ - ω_∞`. -/
noncomputable def deRhamH1OfFunctions [PerfectField k] (hxt : Transcendental k x)
    (ω₀ ωInf : Ω[F⁄k]) (f0Inf : F)
    (hω₀ : ω₀ ∈ Set.range (kaehlerOfDiffSection hxt (chartZero hF hx)))
    (hωInf : ωInf ∈ Set.range (kaehlerOfDiffSection hxt (chartInfty hF hx)))
    (hf : f0Inf ∈ Set.range (functionOfSection hxt (chartOverlap hF hx)))
    (hcocycle : KaehlerDifferential.D k F f0Inf = ω₀ - ωInf) :
    DeRhamH1 hF hx :=
  deRhamH1Mk hF hx
    { ω₀ := diffSectionOfKaehler hxt (chartZero hF hx) ω₀ hω₀
      ωInf := diffSectionOfKaehler hxt (chartInfty hF hx) ωInf hωInf
      f0Inf := sectionOfFunction hxt (chartOverlap hF hx) f0Inf hf
      cocycle := by
        apply kaehlerOfDiffSection_injective hxt (chartOverlap hF hx)
        rw [(kaehlerOfDiffSection hxt (chartOverlap hF hx)).map_sub,
          kaehlerOfDiffSection_map, kaehlerOfDiffSection_map,
          kaehlerOfDiffSection_diffSectionOfKaehler, kaehlerOfDiffSection_diffSectionOfKaehler,
          kaehlerOfDiffSection_d, functionOfSection_sectionOfFunction, hcocycle] }

/-- The Hodge–de Rham inclusion `i : H⁰(X, Ω_X) →ₗ[k] H¹_dR(X/k)`, sending
`ω ↦ [(ω|_{U₀}, ω|_{U_∞}, 0)]`. -/
noncomputable def hodgeDeRhamI :
    Γ((twoChartModel hF hx).relativeDifferentials k, ⊤) →ₗ[k] DeRhamH1 hF hx where
  toFun ω :=
    deRhamH1Mk hF hx
      { ω₀ := ((twoChartModel hF hx).relativeDifferentials k).presheaf.map
          (chartZero hF hx).leTop.op ω
        ωInf := ((twoChartModel hF hx).relativeDifferentials k).presheaf.map
          (chartInfty hF hx).leTop.op ω
        f0Inf := 0
        cocycle := by
          change resDiff hF hx (chartOverlap_le_chartZero hF hx) _ -
              resDiff hF hx (chartOverlap_le_chartInfty hF hx) _ =
            dSect hF hx (chartOverlap hF hx) 0
          rw [dSect_zero]
          have h1 := ConcreteCategory.congr_hom
            (((twoChartModel hF hx).relativeDifferentials k).presheaf.map_comp
              (chartZero hF hx).leTop.op
              (homOfLE (chartOverlap_le_chartZero hF hx)).op) ω
          have h2 := ConcreteCategory.congr_hom
            (((twoChartModel hF hx).relativeDifferentials k).presheaf.map_comp
              (chartInfty hF hx).leTop.op
              (homOfLE (chartOverlap_le_chartInfty hF hx)).op) ω
          change (((twoChartModel hF hx).relativeDifferentials k).presheaf.map
              (chartZero hF hx).leTop.op ≫
              ((twoChartModel hF hx).relativeDifferentials k).presheaf.map
                (homOfLE (chartOverlap_le_chartZero hF hx)).op) ω -
            (((twoChartModel hF hx).relativeDifferentials k).presheaf.map
              (chartInfty hF hx).leTop.op ≫
              ((twoChartModel hF hx).relativeDifferentials k).presheaf.map
                (homOfLE (chartOverlap_le_chartInfty hF hx)).op) ω = 0
          rw [← h1, ← h2]
          exact sub_self _ }
  map_add' ω₁ ω₂ := by
    change Submodule.Quotient.mk (p := deRhamCoboundarySubmodule hF hx) _ =
      Submodule.Quotient.mk (p := deRhamCoboundarySubmodule hF hx) _ +
        Submodule.Quotient.mk (p := deRhamCoboundarySubmodule hF hx) _
    rw [← Submodule.Quotient.mk_add]
    congr 1
    ext <;> simp [map_add]
  map_smul' c ω := by
    change Submodule.Quotient.mk (p := deRhamCoboundarySubmodule hF hx) _ =
      c • Submodule.Quotient.mk (p := deRhamCoboundarySubmodule hF hx) _
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    ext
    · simp only [deRhamCocycle_smul_ω₀]
      rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
        Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul]
    · simp only [deRhamCocycle_smul_ωInf]
      rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
        Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul]
    · simp

/-- The Hodge–de Rham projection `p : H¹_dR(X/k) →ₗ[k] H¹(X, 𝒪_X)`, sending
`[(ω₀, ω_∞, f₀∞)] ↦ [f₀∞]`. -/
noncomputable def hodgeDeRhamP : DeRhamH1 hF hx →ₗ[k] CechH1O hF hx :=
  Submodule.liftQ (deRhamCoboundarySubmodule hF hx)
    { toFun := fun z ↦ cechH1OMk hF hx z.f0Inf
      map_add' := fun a b ↦ cechH1OMk_add hF hx a.f0Inf b.f0Inf
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, deRhamCocycle_smul_f0Inf]
        exact cechH1OMk_baseRing_mul hF hx c z.f0Inf }
    (by
      rintro z ⟨f₀, fInf, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      exact (cechH1OMk_eq_zero_iff hF hx _).mpr ⟨f₀, fInf, rfl⟩)

@[simp]
theorem hodgeDeRhamP_deRhamH1Mk (z : DeRhamCocycle hF hx) :
    hodgeDeRhamP hF hx (deRhamH1Mk hF hx z) = cechH1OMk hF hx z.f0Inf := by
  rw [hodgeDeRhamP, deRhamH1Mk]
  exact Submodule.liftQ_apply _ _ _

@[simp]
theorem hodgeDeRhamP_deRhamH1OfFunctions [PerfectField k] (hxt : Transcendental k x)
    (ω₀ ωInf : Ω[F⁄k]) (f0Inf : F)
    (hω₀ : ω₀ ∈ Set.range (kaehlerOfDiffSection hxt (chartZero hF hx)))
    (hωInf : ωInf ∈ Set.range (kaehlerOfDiffSection hxt (chartInfty hF hx)))
    (hf : f0Inf ∈ Set.range (functionOfSection hxt (chartOverlap hF hx)))
    (hcocycle : KaehlerDifferential.D k F f0Inf = ω₀ - ωInf) :
    hodgeDeRhamP hF hx
        (deRhamH1OfFunctions hF hx hxt ω₀ ωInf f0Inf hω₀ hωInf hf hcocycle) =
      cechH1OOfFunction hF hx hxt f0Inf hf := by
  rw [deRhamH1OfFunctions, hodgeDeRhamP_deRhamH1Mk, cechH1OOfFunction]

/-- Value of `hodgeDeRhamI` on a global differential given via `diffSectionOfKaehler`. -/
theorem hodgeDeRhamI_diffSectionOfKaehler [PerfectField k] (hxt : Transcendental k x)
    (ω : Ω[F⁄k]) (hω : ω ∈ Set.range (kaehlerOfDiffSection hxt ⊤))
    (hω₀ : ω ∈ Set.range (kaehlerOfDiffSection hxt (chartZero hF hx)))
    (hωInf : ω ∈ Set.range (kaehlerOfDiffSection hxt (chartInfty hF hx))) :
    hodgeDeRhamI hF hx (diffSectionOfKaehler hxt ⊤ ω hω) =
      deRhamH1OfFunctions hF hx hxt ω ω 0 hω₀ hωInf (Set.mem_range.mpr ⟨0, map_zero _⟩)
        (by rw [map_zero, sub_self]) := by
  change deRhamH1Mk hF hx _ = deRhamH1Mk hF hx _
  congr 1
  ext
  · apply kaehlerOfDiffSection_injective hxt (chartZero hF hx)
    rw [kaehlerOfDiffSection_map, kaehlerOfDiffSection_diffSectionOfKaehler,
      kaehlerOfDiffSection_diffSectionOfKaehler]
  · apply kaehlerOfDiffSection_injective hxt (chartInfty hF hx)
    rw [kaehlerOfDiffSection_map, kaehlerOfDiffSection_diffSectionOfKaehler,
      kaehlerOfDiffSection_diffSectionOfKaehler]
  · apply functionOfSection_injective hxt (chartOverlap hF hx)
    dsimp only
    rw [map_zero]
    exact (functionOfSection_sectionOfFunction hxt (chartOverlap hF hx) 0 _).symm

/-- Composition `p ∘ i = 0`. -/
@[simp]
theorem hodgeDeRhamP_comp_hodgeDeRhamI :
    (hodgeDeRhamP hF hx).comp (hodgeDeRhamI hF hx) = 0 := by
  ext ω
  change hodgeDeRhamP hF hx (deRhamH1Mk hF hx _) = 0
  rw [hodgeDeRhamP_deRhamH1Mk, cechH1OMk_zero]

/-- Injectivity of `i : H⁰(X, Ω_X) → H¹_dR(X/k)`. -/
theorem hodgeDeRhamI_injective [PerfectField k] (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) :
    Function.Injective (hodgeDeRhamI hF hx) := by
  rw [injective_iff_map_eq_zero]
  intro ω hω
  rw [hodgeDeRhamI, LinearMap.coe_mk, AddHom.coe_mk, deRhamH1Mk] at hω
  change Submodule.Quotient.mk (p := deRhamCoboundarySubmodule hF hx) _ = 0 at hω
  rw [Submodule.Quotient.mk_eq_zero] at hω
  obtain ⟨f₀, fInf, hf⟩ := hω
  have hf0 : ((twoChartModel hF hx).relativeDifferentials k).presheaf.map
        (chartZero hF hx).leTop.op ω =
      dSect hF hx (chartZero hF hx) f₀ :=
    congrArg DeRhamCocycle.ω₀ hf.symm
  have hgl : (twoChartModel hF hx).presheaf.map
        (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
      (twoChartModel hF hx).presheaf.map
        (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf = 0 :=
    congrArg DeRhamCocycle.f0Inf hf
  have heq_fn : functionOfSection hxt (chartZero hF hx) f₀ =
      functionOfSection hxt (chartInfty hF hx) fInf := by
    have h1 := congrArg (functionOfSection hxt (chartOverlap hF hx)) (sub_eq_zero.mp hgl)
    simpa only [functionOfSection_map] using h1
  let fn : F := functionOfSection hxt (chartZero hF hx) f₀
  have hfn_top : ∀ P : Place k F, fn ∈ P.integers := by
    intro P
    rcases P.integers.mem_or_inv_mem x with hxP | hxInvP
    · exact (mem_range_functionOfSection_chartInfty_iff hxt fn).mp ⟨fInf, heq_fn.symm⟩ P hxP
    · exact (mem_range_functionOfSection_chartZero_iff hxt fn).mp ⟨f₀, rfl⟩ P hxInvP
  have hfn_const : ∃ c : k, algebraMap k F c = fn := by
    have hmem0 : fn ∈ riemannRochSpace (0 : Divisor k F) :=
      mem_riemannRochSpace_iff.mpr fun P ↦ by simpa [Place.mem_integers_iff] using hfn_top P
    rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hF hk, LinearMap.mem_range] at hmem0
    exact hmem0
  obtain ⟨c, hc⟩ := hfn_const
  apply kaehlerOfDiffSection_injective hxt ⊤
  rw [map_zero, ← kaehlerOfDiffSection_map (i := (chartZero hF hx).leTop) hxt ω, hf0]
  change kaehlerOfDiffSection hxt (chartZero hF hx)
      (((twoChartModel hF hx).universalDerivation k).d f₀) = 0
  rw [kaehlerOfDiffSection_d]
  change KaehlerDifferential.D k F fn = 0
  rw [← hc, Algebra.algebraMap_eq_smul_one, Derivation.map_smul,
    Derivation.map_one_eq_zero, smul_zero]

/-- Exactness in the middle: `range i = ker p`. -/
theorem range_hodgeDeRhamI_eq_ker_hodgeDeRhamP [PerfectField k] (hxt : Transcendental k x) :
    LinearMap.range (hodgeDeRhamI hF hx) = LinearMap.ker (hodgeDeRhamP hF hx) := by
  apply le_antisymm
  · rintro _ ⟨ω, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (hodgeDeRhamP_comp_hodgeDeRhamI hF hx) ω
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    obtain ⟨c, rfl⟩ := deRhamH1Mk_surjective hF hx z
    have hpc : cechH1OMk hF hx c.f0Inf = 0 := by
      rw [hodgeDeRhamP_deRhamH1Mk] at hz
      exact hz
    obtain ⟨f₀, fInf, hf⟩ := (cechH1OMk_eq_zero_iff hF hx _).mp hpc
    let η : Ω[F⁄k] := kaehlerOfDiffSection hxt (chartZero hF hx)
      (c.ω₀ - dSect hF hx (chartZero hF hx) f₀)
    have hη_eq : η = kaehlerOfDiffSection hxt (chartInfty hF hx)
        (c.ωInf - dSect hF hx (chartInfty hF hx) fInf) := by
      have h0 :
          resDiff hF hx (chartOverlap_le_chartZero hF hx)
              (c.ω₀ - dSect hF hx (chartZero hF hx) f₀) =
            resDiff hF hx (chartOverlap_le_chartInfty hF hx)
              (c.ωInf - dSect hF hx (chartInfty hF hx) fInf) := by
        have h1 := dSect_map hF hx (homOfLE (chartOverlap_le_chartZero hF hx)) f₀
        have h2 := dSect_map hF hx (homOfLE (chartOverlap_le_chartInfty hF hx)) fInf
        have hcd : resDiff hF hx (chartOverlap_le_chartZero hF hx) c.ω₀ -
              resDiff hF hx (chartOverlap_le_chartInfty hF hx) c.ωInf =
            dSect hF hx (chartOverlap hF hx)
              ((twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartZero hF hx)).op
                  f₀ -
                (twoChartModel hF hx).presheaf.map
                  (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf) :=
          hf ▸ c.cocycle
        rw [dSect_sub] at hcd
        rw [resDiff_sub, resDiff_sub]
        simp only [resDiff, h1, h2]
        exact sub_eq_sub_iff_sub_eq_sub.mpr hcd
      have h1 := congrArg (kaehlerOfDiffSection hxt (chartOverlap hF hx)) h0
      simp only [resDiff, kaehlerOfDiffSection_map] at h1
      exact h1
    have hη_top : η ∈ Set.range (kaehlerOfDiffSection hxt (⊤ : (twoChartModel hF hx).Opens)) := by
      rw [mem_range_kaehlerOfDiffSection_top_iff]
      intro P
      rcases P.integers.mem_or_inv_mem x with hxP | hxInvP
      · exact (mem_range_kaehlerOfDiffSection_chartInfty_iff hxt η).mp ⟨_, hη_eq.symm⟩ P hxP
      · exact (mem_range_kaehlerOfDiffSection_chartZero_iff hxt η).mp ⟨_, rfl⟩ P hxInvP
    obtain ⟨ω, hω⟩ := hη_top
    refine ⟨ω, ?_⟩
    rw [hodgeDeRhamI, LinearMap.coe_mk, AddHom.coe_mk, deRhamH1Mk]
    change Submodule.Quotient.mk (M := DeRhamCocycle hF hx)
        (p := deRhamCoboundarySubmodule hF hx) _ =
      Submodule.Quotient.mk (M := DeRhamCocycle hF hx)
        (p := deRhamCoboundarySubmodule hF hx) c
    apply eq_of_sub_eq_zero
    rw [← Submodule.Quotient.mk_sub (M := DeRhamCocycle hF hx)
        (p := deRhamCoboundarySubmodule hF hx),
      Submodule.Quotient.mk_eq_zero]
    refine ⟨-f₀, -fInf, ?_⟩
    ext
    · have h0 : kaehlerOfDiffSection hxt (chartZero hF hx)
          (((twoChartModel hF hx).relativeDifferentials k).presheaf.map
            (chartZero hF hx).leTop.op ω) =
          kaehlerOfDiffSection hxt (chartZero hF hx)
            (c.ω₀ - dSect hF hx (chartZero hF hx) f₀) := by
        rw [kaehlerOfDiffSection_map, hω]
      have h0' := kaehlerOfDiffSection_injective hxt (chartZero hF hx) h0
      change dSect hF hx (chartZero hF hx) (-f₀) =
        ((twoChartModel hF hx).relativeDifferentials k).presheaf.map
          (chartZero hF hx).leTop.op ω - c.ω₀
      rw [dSect_neg, h0']
      abel
    · have hInf : kaehlerOfDiffSection hxt (chartInfty hF hx)
          (((twoChartModel hF hx).relativeDifferentials k).presheaf.map
            (chartInfty hF hx).leTop.op ω) =
          kaehlerOfDiffSection hxt (chartInfty hF hx)
            (c.ωInf - dSect hF hx (chartInfty hF hx) fInf) := by
        rw [kaehlerOfDiffSection_map, hω, hη_eq]
      have hInf' := kaehlerOfDiffSection_injective hxt (chartInfty hF hx) hInf
      change dSect hF hx (chartInfty hF hx) (-fInf) =
        ((twoChartModel hF hx).relativeDifferentials k).presheaf.map
          (chartInfty hF hx).leTop.op ω - c.ωInf
      rw [dSect_neg, hInf']
      abel
    · change (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartZero hF hx)).op (-f₀) -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op (-fInf) =
        0 - c.f0Inf
      rw [map_neg, map_neg, ← hf]
      abel

end DeRhamCohomology

end Papers.arxiv_2511_19696
