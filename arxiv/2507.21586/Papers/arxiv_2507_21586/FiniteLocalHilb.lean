module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weronika Buczyńska, Jarosław Buczyński,
   Maciej Gałązka, "Grassmann cactus variety and socle dimension", arXiv:2507.21586,
   https://arxiv.org/abs/2507.21586, DOI: https://doi.org/10.4064/ba250729-24-8. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.Duality
public import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.RankOne
public import PaperLib.AlgebraicGeometry.HilbertScheme.AffineScheme
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2507_21586.Defs

import PaperLib.AlgebraicGeometry.Grassmannian.AffineChart
import PaperLib.AlgebraicGeometry.Grassmannian.ClosedSubscheme.Surjective
import PaperLib.AlgebraicGeometry.Grassmannian.ClosedSubscheme.VanishingLocus
import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.ExtremeRank
import PaperLib.RingTheory.Artinian.GorensteinSocle
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Hilbert Scheme of Degree `r - 1` Subschemes of a Finite Local Scheme

This module formalizes Section 2 of Buczyńska--Buczyński--Gałązka,
*Grassmann cactus variety and socle dimension* (`arXiv:2507.21586`), under standard Lean axioms:

1. **Closed immersion `Hilb_{r-1}(Spec A) ↪ ℙ(A)`**: for any finite local `𝕜`-algebra `A` of
   dimension `r = dim_𝕜 A ≥ 1`, composing the Hilbert-to-Grassmannian closed immersion with
   Grassmannian annihilator duality yields a canonical closed immersion
   `hilbLocalToProj 𝕜 A : Hilb_{r-1}(Spec A) ⟶ ℙ(A)` over `Spec 𝕜`, answering the remark on
   embedding `Hilb_{r-1}(R)` into `ℙ(A)` in full generality.
2. **Reduced Hilbert scheme isomorphism `(Hilb_{r-1}(Spec A))_red ≅ ℙ(𝔰)`**: over an algebraically
   closed field `𝕜`, the reduced subscheme `(Hilb_{r-1}(Spec A))_red` is canonically isomorphic to
   `ℙ(𝔰)` (and hence to `Proj (Sym 𝔰^*)`) inside `ℙ(A)` over `Spec 𝕜`. In particular, degree
   `r - 1` ideals of `A` correspond bijectively to `1`-dimensional `𝕜`-subspaces of the socle `𝔰`
   (`idealDegPredEquivProjSocle`).
3. **Non-reducedness example `𝕜[X]/(X^2)`**: for `DualQuotRing 𝕜 = 𝕜[X]/(X^2)` (`r = 2`,
   `dim_𝕜 𝔰 = 1`), `Hilb_1(Spec DualQuotRing 𝕜) ≅ Spec DualQuotRing 𝕜` is non-reduced, while
   `ℙ(𝔰) ≅ Spec 𝕜` is reduced, so `Hilb_1(Spec DualQuotRing 𝕜)` is not isomorphic to `ℙ(𝔰)`,
   although `hilbLocalToProj 𝕜 (DualQuotRing 𝕜)` is a closed immersion.

## Main declarations

* `Papers.arxiv_2507_21586.one_le_finrank_of_isLocalRing`,
  `Papers.arxiv_2507_21586.rankAtStalk_eq_finrank_local`,
  `Papers.arxiv_2507_21586.grassmannianDualProjIso`,
  `Papers.arxiv_2507_21586.hilbLocalToProj`,
  `Papers.arxiv_2507_21586.isClosedImmersion_hilbLocalToProj`,
  `Papers.arxiv_2507_21586.hilbLocalToProj_toSpec`
* `Papers.arxiv_2507_21586.projSocleToProj`,
  `Papers.arxiv_2507_21586.isClosedImmersion_projSocleToProj`,
  `Papers.arxiv_2507_21586.ker_projSocleToProj`,
  `Papers.arxiv_2507_21586.one_le_localSocleDim`,
  `Papers.arxiv_2507_21586.isIntegral_projSpace_localSocle`,
  `Papers.arxiv_2507_21586.isReduced_projSpace_localSocle`,
  `Papers.arxiv_2507_21586.projSocleToHilb`,
  `Papers.arxiv_2507_21586.projSocleToHilbRed`,
  `Papers.arxiv_2507_21586.mul_tmul_eq_zero_of_isReduced_of_hilbIdealLocus_eq_bot`,
  `Papers.arxiv_2507_21586.hilbRedToProjSocle`,
  `Papers.arxiv_2507_21586.hilbRedIsoProjSocle`,
  `Papers.arxiv_2507_21586.hilbRedIsoProjSymSocle`,
  `Papers.arxiv_2507_21586.idealDegPredEquivProjSocle`
* `Papers.arxiv_2507_21586.DualQuotRing`,
  `Papers.arxiv_2507_21586.dualQuotRingAlgEquiv`,
  `Papers.arxiv_2507_21586.isLocalRing_dualQuotRing`,
  `Papers.arxiv_2507_21586.finite_dualQuotRing`,
  `Papers.arxiv_2507_21586.finrank_dualQuotRing`,
  `Papers.arxiv_2507_21586.localSocleDim_dualQuotRing`,
  `Papers.arxiv_2507_21586.hilbOneDualQuotRingIsoSpec`,
  `Papers.arxiv_2507_21586.projSocleDualQuotRingIsoSpec`,
  `Papers.arxiv_2507_21586.not_isReduced_hilbOneDualQuotRing`,
  `Papers.arxiv_2507_21586.isEmpty_hilbOneDualQuotRingIsoProjSocle`,
  `Papers.arxiv_2507_21586.isClosedImmersion_hilbLocalToProj_dualQuotRing`

## Source correspondence

* Section 2 (`\label{sec_finite}`, Lemma `\label{lem_subschemes_of_a_finite_local_scheme}`, and
  the following Fun Fact remark, `grassmann_cactus_and_socle.tex` lines 469--518) of
  `arXiv:2507.21586`.

## Formalization Notes

None.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian
  Scheme.IdealSheafData

namespace Papers.arxiv_2507_21586

/-! ### 1. Closed immersion `Hilb_{r-1}(Spec A) ↪ ℙ(A)` -/

section HilbLocalToProj

/-- A finite local algebra over a field has dimension at least `1`. -/
theorem one_le_finrank_of_isLocalRing (𝕜 : Type*) [Field 𝕜] (A : Type*) [CommRing A]
    [Algebra 𝕜 A] [Module.Finite 𝕜 A] [IsLocalRing A] :
    1 ≤ Module.finrank 𝕜 A :=
  Nat.succ_le_of_lt Module.finrank_pos

/-- The stalk rank of a `𝕜`-algebra `A` at every point of `Spec 𝕜` equals its vector-space
dimension `Module.finrank 𝕜 A`. -/
theorem rankAtStalk_eq_finrank_local (𝕜 : Type*) [Field 𝕜] (A : Type*) [CommRing A]
    [Algebra 𝕜 A] (p : PrimeSpectrum 𝕜) :
    Module.rankAtStalk (R := 𝕜) A p = Module.finrank 𝕜 A :=
  congrFun (Module.rankAtStalk_eq_finrank_of_free (R := 𝕜) (M := A)) p

private theorem finrank_sub_sub_one (𝕜 : Type*) [Field 𝕜] (A : Type*) [CommRing A]
    [Algebra 𝕜 A] [Module.Finite 𝕜 A] [IsLocalRing A] :
    Module.finrank 𝕜 A - (Module.finrank 𝕜 A - 1) = 1 := by
  have h1 := one_le_finrank_of_isLocalRing 𝕜 A
  omega

private def rankCongr {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (N : G(k₁, P; R)) : G(k₂, P; R) :=
  h ▸ N

private theorem toSubmodule_rankCongr {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (N : G(k₁, P; R)) :
    (rankCongr h N).toSubmodule = N.toSubmodule := by
  subst h; rfl

private theorem eqToHom_toSpec {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    eqToHom (congrArg (Module.Grassmannian.scheme R M) h) ≫
        Module.Grassmannian.toSpec R M k₂ =
      Module.Grassmannian.toSpec R M k₁ := by
  subst h; simp

private theorem toSchemeHom_eqToHom {R M B : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing B] [Algebra R B] {k₁ k₂ : ℕ} (h : k₁ = k₂) (N : G(k₁, B ⊗[R] M; B)) :
    Module.Grassmannian.toSchemeHom N ≫
        eqToHom (congrArg (Module.Grassmannian.scheme R M) h) =
      Module.Grassmannian.toSchemeHom (rankCongr h N) := by
  subst h; simp [rankCongr]

variable (𝕜 A : Type u) [Field 𝕜] [CommRing A] [Algebra 𝕜 A] [Module.Finite 𝕜 A] [IsLocalRing A]

/-- Canonical Grassmannian duality isomorphism `Gr(r - 1, A) ≅ ℙ(A)` for a finite local
`𝕜`-algebra `A` of dimension `r = dim_𝕜 A`. -/
noncomputable def grassmannianDualProjIso :
    Module.Grassmannian.scheme 𝕜 A (Module.finrank 𝕜 A - 1) ≅ projSpace 𝕜 A :=
  (Module.Grassmannian.dualityIso (rankAtStalk_eq_finrank_local 𝕜 A)
    (Nat.sub_le (Module.finrank 𝕜 A) 1)).trans
    (eqToIso (by rw [finrank_sub_sub_one 𝕜 A]))

private theorem toSchemeHom_grassmannianDualProjIso_hom {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (N : G(Module.finrank 𝕜 A - 1, B ⊗[𝕜] A; B)) :
    Module.Grassmannian.toSchemeHom N ≫ (grassmannianDualProjIso 𝕜 A).hom =
      Module.Grassmannian.toSchemeHom
        (rankCongr (finrank_sub_sub_one 𝕜 A)
          (Module.Grassmannian.dualPoint (rankAtStalk_eq_finrank_local 𝕜 A)
            (Nat.sub_le (Module.finrank 𝕜 A) 1) N)) := by
  rw [grassmannianDualProjIso, Iso.trans_hom, eqToIso.hom, ← Category.assoc,
    Module.Grassmannian.dualityIso_hom, Module.Grassmannian.toSchemeHom_dualityHom]
  exact toSchemeHom_eqToHom (finrank_sub_sub_one 𝕜 A) _

private theorem toSchemeHom_grassmannianDualProjIso_inv {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (P : G(1, B ⊗[𝕜] Module.Dual 𝕜 A; B)) :
    Module.Grassmannian.toSchemeHom P ≫ (grassmannianDualProjIso 𝕜 A).inv =
      Module.Grassmannian.toSchemeHom
        ((Module.Grassmannian.dualPointEquiv (rankAtStalk_eq_finrank_local 𝕜 A)
          (Nat.sub_le (Module.finrank 𝕜 A) 1)).symm
          (rankCongr (finrank_sub_sub_one 𝕜 A).symm P)) := by
  rw [Iso.comp_inv_eq, toSchemeHom_grassmannianDualProjIso_hom]
  congr 1
  rw [← Module.Grassmannian.dualPointEquiv_apply, Equiv.apply_symm_apply]
  ext1
  rw [toSubmodule_rankCongr, toSubmodule_rankCongr]

/-- Canonical morphism `Hilb_{r-1}(Spec A) ⟶ ℙ(A)` obtained by composing
`hilbToGrassmannian 𝕜 A (r - 1)` with Grassmannian annihilator duality. -/
noncomputable def hilbLocalToProj :
    Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1) ⟶ projSpace 𝕜 A :=
  Module.Grassmannian.hilbToGrassmannian 𝕜 A (Module.finrank 𝕜 A - 1) ≫
    (Module.Grassmannian.dualityIso (rankAtStalk_eq_finrank_local 𝕜 A)
      (Nat.sub_le (Module.finrank 𝕜 A) 1)).hom ≫
    eqToHom (by rw [finrank_sub_sub_one 𝕜 A])

/-- Definitional expansion of `hilbLocalToProj` in terms of `grassmannianDualProjIso`. -/
theorem hilbLocalToProj_eq_comp_grassmannianDualProjIso :
    hilbLocalToProj 𝕜 A =
      Module.Grassmannian.hilbToGrassmannian 𝕜 A (Module.finrank 𝕜 A - 1) ≫
        (grassmannianDualProjIso 𝕜 A).hom :=
  (rfl)

/-- For every finite local `𝕜`-algebra `A`, `hilbLocalToProj 𝕜 A : Hilb_{r-1}(Spec A) ⟶ ℙ(A)` is
a closed immersion. -/
instance isClosedImmersion_hilbLocalToProj : IsClosedImmersion (hilbLocalToProj 𝕜 A) := by
  rw [hilbLocalToProj_eq_comp_grassmannianDualProjIso]
  infer_instance

/-- `hilbLocalToProj 𝕜 A` is a morphism over `Spec 𝕜`. -/
@[reassoc (attr := simp)]
theorem hilbLocalToProj_toSpec :
    hilbLocalToProj 𝕜 A ≫ projSpaceToSpec 𝕜 A =
      Module.Grassmannian.hilbToSpec 𝕜 A (Module.finrank 𝕜 A - 1) := by
  rw [hilbLocalToProj, Category.assoc, Category.assoc, eqToHom_toSpec (finrank_sub_sub_one 𝕜 A),
    Module.Grassmannian.dualityIso_hom, Module.Grassmannian.dualityHom_toSpec,
    Module.Grassmannian.hilbToGrassmannian_toSpec]

end HilbLocalToProj

/-! ### 2. Reduced Hilbert scheme isomorphism `(Hilb_{r-1}(Spec A))_red ≅ ℙ(𝔰)` -/

section ProjSocleImmersion

private theorem dualMap_subtype_surjective {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] (W : Submodule 𝕜 V) :
    Function.Surjective W.subtype.dualMap := by
  intro φ
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  refine ⟨LinearMap.ofIsCompl hQ φ 0, ?_⟩
  ext x
  simp [LinearMap.dualMap_apply']

private theorem ker_dualMap_subtype {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] (W : Submodule 𝕜 V) :
    LinearMap.ker W.subtype.dualMap = W.dualAnnihilator := by
  ext φ
  rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.ext_iff]
  simp only [LinearMap.dualMap_apply', LinearMap.zero_apply]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x.1 x.2⟩

private theorem le_ker_of_forall_spec_openImmersion {X Y : Scheme.{u}} {𝕜 : Type u} [Field 𝕜]
    (fX : X ⟶ Spec (.of 𝕜)) (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (h : ∀ (B : Type u) [CommRing B] [Algebra 𝕜 B] (u : Spec (.of B) ⟶ X),
      IsOpenImmersion u →
      u ≫ fX = Spec.map (CommRingCat.ofHom (algebraMap 𝕜 B)) →
      I ≤ (u ≫ f).ker) :
    I ≤ f.ker := by
  rw [Scheme.Hom.le_ker_iff_of_openCover f I X.affineOpenCover.openCover]
  intro i
  have hu : IsOpenImmersion (X.affineOpenCover.f i) :=
    inferInstanceAs (IsOpenImmersion (X.affineOpenCover.openCover.f i))
  let φ : CommRingCat.of 𝕜 ⟶ X.affineOpenCover.X i :=
    Spec.preimage (X.affineOpenCover.f i ≫ fX)
  let instAlg : Algebra 𝕜 (X.affineOpenCover.X i) := φ.hom.toAlgebra
  have hφ : X.affineOpenCover.f i ≫ fX =
      Spec.map (CommRingCat.ofHom (@algebraMap 𝕜 (X.affineOpenCover.X i) _ _ instAlg)) := by
    change X.affineOpenCover.f i ≫ fX = Spec.map φ
    exact (Spec.map_preimage (X.affineOpenCover.f i ≫ fX)).symm
  exact @h (X.affineOpenCover.X i) _ instAlg (X.affineOpenCover.f i) hu hφ

/-- Every finite local `𝕜`-algebra has nonzero socle (`dim_𝕜 𝔰 ≥ 1`). -/
theorem one_le_localSocleDim (𝕜 : Type*) [Field 𝕜] (A : Type*) [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] [IsLocalRing A] :
    1 ≤ localSocleDim 𝕜 A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite 𝕜 A
  have hne : (IsLocalRing.maximalIdeal A).socle A ≠ ⊥ := fun hbot ↦
    not_subsingleton A ((Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing).1 hbot)
  have hne' : localSocle 𝕜 A ≠ ⊥ := fun hbot ↦ hne <| by
    ext x
    simpa [localSocle_def] using congrArg (fun S : Submodule 𝕜 A ↦ x ∈ S) hbot
  have : Nontrivial (localSocle 𝕜 A) := Submodule.nontrivial_iff_ne_bot.2 hne'
  rw [localSocleDim_def]
  exact Nat.succ_le_of_lt Module.finrank_pos

variable (𝕜 A : Type u) [Field 𝕜] [CommRing A] [Algebra 𝕜 A] [IsLocalRing A]

/-- Canonical closed immersion `ℙ(𝔰) ↪ ℙ(A)` induced by the surjection `A^* ↠ 𝔰^*`. -/
noncomputable def projSocleToProj : projSpace 𝕜 (localSocle 𝕜 A) ⟶ projSpace 𝕜 A :=
  Module.Grassmannian.schemeSurjectiveHom 1 (localSocle 𝕜 A).subtype.dualMap
    (dualMap_subtype_surjective (localSocle 𝕜 A))

/-- `projSocleToProj 𝕜 A : ℙ(𝔰) ⟶ ℙ(A)` is a closed immersion. -/
instance isClosedImmersion_projSocleToProj : IsClosedImmersion (projSocleToProj 𝕜 A) :=
  Module.Grassmannian.isClosedImmersion_schemeSurjectiveHom _ _

/-- `projSocleToProj 𝕜 A` commutes with the structure morphisms to `Spec 𝕜`. -/
@[reassoc (attr := simp)]
theorem projSocleToProj_toSpec :
    projSocleToProj 𝕜 A ≫ projSpaceToSpec 𝕜 A = projSpaceToSpec 𝕜 (localSocle 𝕜 A) :=
  Module.Grassmannian.schemeSurjectiveHom_toSpec _ _

/-- The kernel ideal sheaf of `projSocleToProj 𝕜 A : ℙ(𝔰) ↪ ℙ(A)` is the vanishing locus of
`𝔰^⊥ ≤ A^*`. -/
@[simp]
theorem ker_projSocleToProj :
    (projSocleToProj 𝕜 A).ker =
      Module.Grassmannian.schemeSubmoduleVanishingLocus 1 (localSocle 𝕜 A).dualAnnihilator := by
  rw [projSocleToProj, Module.Grassmannian.ker_schemeSurjectiveHom, ker_dualMap_subtype]

/-- For a finite local `𝕜`-algebra `A`, the projective space `ℙ(𝔰)` of its socle is integral. -/
theorem isIntegral_projSpace_localSocle [Module.Finite 𝕜 A] :
    IsIntegral (projSpace 𝕜 (localSocle 𝕜 A)) := by
  have hdim : 1 ≤ Module.finrank 𝕜 (Module.Dual 𝕜 (localSocle 𝕜 A)) := by
    rw [Subspace.dual_finrank_eq, ← localSocleDim_def]
    exact one_le_localSocleDim 𝕜 A
  exact Module.Grassmannian.isIntegral_scheme_of_basis
    (Module.finBasis 𝕜 (Module.Dual 𝕜 (localSocle 𝕜 A))) hdim

/-- For a finite local `𝕜`-algebra `A`, `ℙ(𝔰)` is reduced. -/
theorem isReduced_projSpace_localSocle [Module.Finite 𝕜 A] :
    IsReduced (projSpace 𝕜 (localSocle 𝕜 A)) := by
  have := isIntegral_projSpace_localSocle 𝕜 A
  infer_instance

end ProjSocleImmersion

section ForwardMorphism

private theorem mem_range_subtype_baseChange_of_forall_dualAnnihilator {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] {B : Type*} [CommRing B] [Algebra 𝕜 B]
    (W : Submodule 𝕜 V) {z : B ⊗[𝕜] V}
    (hz : ∀ φ ∈ W.dualAnnihilator,
      TauCeti.Module.Dual.baseChangeEvaluation ((1 : B) ⊗ₜ[𝕜] φ) z = 0) :
    z ∈ LinearMap.range (W.subtype.baseChange B) := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  let πW : V →ₗ[𝕜] W := LinearMap.ofIsCompl hQ LinearMap.id 0
  let πQ : V →ₗ[𝕜] Q := LinearMap.ofIsCompl hQ 0 LinearMap.id
  have hπQ0 : πQ.baseChange B z = 0 := by
    refine TauCeti.Module.Dual.eq_of_baseChange_eq (R := 𝕜) (A := B) (M := Q) fun ψ ↦ ?_
    rw [map_zero]
    have hmem : ψ ∘ₗ πQ ∈ W.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      have h0 : πQ w = 0 := LinearMap.ofIsCompl_apply_left hQ ⟨w, hw⟩
      simp [h0]
    have hcomm : ∀ t : B ⊗[𝕜] V,
        Module.Dual.baseChange B ψ (πQ.baseChange B t) =
          TauCeti.Module.Dual.baseChangeEvaluation ((1 : B) ⊗ₜ[𝕜] (ψ ∘ₗ πQ)) t := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul b v =>
        simp only [LinearMap.baseChange_tmul, TauCeti.Module.Dual.baseChangeEvaluation_tmul,
          LinearMap.comp_apply, one_mul]
        change ψ (πQ v) • b = b * algebraMap 𝕜 B (ψ (πQ v))
        rw [Algebra.smul_def, mul_comm]
      | add x y hx hy => simp [map_add, hx, hy]
    rw [hcomm z, hz (ψ ∘ₗ πQ) hmem]
  have hsum : W.subtype ∘ₗ πW + Q.subtype ∘ₗ πQ = LinearMap.id := by
    ext v
    obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.1 (by rw [hQ.sup_eq_top]; trivial : v ∈ W ⊔ Q)
    have hπWw : πW w = ⟨w, hw⟩ := LinearMap.ofIsCompl_apply_left hQ ⟨w, hw⟩
    have hπWq : πW q = 0 := LinearMap.ofIsCompl_apply_right hQ ⟨q, hq⟩
    have hπQw : πQ w = 0 := LinearMap.ofIsCompl_apply_left hQ ⟨w, hw⟩
    have hπQq : πQ q = ⟨q, hq⟩ := LinearMap.ofIsCompl_apply_right hQ ⟨q, hq⟩
    simp [hπWw, hπWq, hπQw, hπQq]
  refine ⟨πW.baseChange B z, ?_⟩
  have hid : (W.subtype ∘ₗ πW + Q.subtype ∘ₗ πQ).baseChange B z = z := by
    rw [hsum, LinearMap.baseChange_id, LinearMap.id_apply]
  rw [LinearMap.baseChange_add, LinearMap.add_apply, LinearMap.baseChange_comp,
    LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.comp_apply, hπQ0, map_zero,
    add_zero] at hid
  exact hid

private theorem mul_tmul_subtype_baseChange_eq_zero {𝕜 A B : Type*} [Field 𝕜] [CommRing A]
    [Algebra 𝕜 A] [IsLocalRing A] [CommRing B] [Algebra 𝕜 B]
    {m : A} (hm : m ∈ IsLocalRing.maximalIdeal A) (t : B ⊗[𝕜] localSocle 𝕜 A) :
    ((1 : B) ⊗ₜ[𝕜] m) * ((localSocle 𝕜 A).subtype.baseChange B t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul b s =>
    rw [LinearMap.baseChange_tmul, Submodule.coe_subtype, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, (mem_localSocle_iff 𝕜).1 s.2 m hm, TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add, mul_add, hx, hy, add_zero]

private theorem hilbIdealLocus_dualPointEquiv_symm_comapSurjective_eq_bot
    {𝕜 A B : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CommRing A] [Algebra 𝕜 A] [Module.Finite 𝕜 A]
    [IsLocalRing A] [CommRing B] [Algebra 𝕜 B]
    (P : G(1, B ⊗[𝕜] Module.Dual 𝕜 (localSocle 𝕜 A); B)) :
    ((Module.Grassmannian.dualPointEquiv (rankAtStalk_eq_finrank_local 𝕜 A)
      (Nat.sub_le (Module.finrank 𝕜 A) 1)).symm
      (rankCongr (finrank_sub_sub_one 𝕜 A).symm
        (Module.Grassmannian.comapSurjective (localSocle 𝕜 A).subtype.dualMap
          (dualMap_subtype_surjective (localSocle 𝕜 A)) P))).hilbIdealLocus = ⊥ := by
  set Q := Module.Grassmannian.comapSurjective (localSocle 𝕜 A).subtype.dualMap
    (dualMap_subtype_surjective (localSocle 𝕜 A)) P
  set N := (Module.Grassmannian.dualPointEquiv (rankAtStalk_eq_finrank_local 𝕜 A)
    (Nat.sub_le (Module.finrank 𝕜 A) 1)).symm
    (rankCongr (finrank_sub_sub_one 𝕜 A).symm Q)
  have hdual : (Module.Grassmannian.dualPoint (rankAtStalk_eq_finrank_local 𝕜 A)
      (Nat.sub_le (Module.finrank 𝕜 A) 1) N).toSubmodule = Q.toSubmodule := by
    have h1 : Module.Grassmannian.dualPoint (rankAtStalk_eq_finrank_local 𝕜 A)
        (Nat.sub_le (Module.finrank 𝕜 A) 1) N =
        rankCongr (finrank_sub_sub_one 𝕜 A).symm Q := by
      rw [← Module.Grassmannian.dualPointEquiv_apply, Equiv.apply_symm_apply]
    rw [h1, toSubmodule_rankCongr]
  rw [Module.Grassmannian.hilbIdealLocus_eq_bot_iff_forall_mul_mem]
  intro a z hz
  have hmemRange : z ∈ LinearMap.range ((localSocle 𝕜 A).subtype.baseChange B) := by
    refine mem_range_subtype_baseChange_of_forall_dualAnnihilator (localSocle 𝕜 A) fun φ hφ ↦ ?_
    have hφQ : (1 : B) ⊗ₜ[𝕜] φ ∈ Q.toSubmodule := by
      rw [Module.Grassmannian.toSubmodule_comapSurjective, Submodule.mem_comap,
        LinearMap.baseChange_tmul]
      have hker : (localSocle 𝕜 A).subtype.dualMap φ = 0 := by
        rw [← LinearMap.mem_ker, ker_dualMap_subtype]; exact hφ
      rw [hker, TensorProduct.tmul_zero]
      exact P.toSubmodule.zero_mem
    rw [← hdual, Module.Grassmannian.mem_toSubmodule_dualPoint_iff] at hφQ
    exact hφQ z hz
  obtain ⟨t, rfl⟩ := hmemRange
  obtain ⟨c, hc⟩ := exists_algebraMap_add_mem_maximalIdeal 𝕜 a
  have ha : a = algebraMap 𝕜 A c + (a - algebraMap 𝕜 A c) := by ring
  have htmul : ((1 : B) ⊗ₜ[𝕜] a) * ((localSocle 𝕜 A).subtype.baseChange B t) =
      algebraMap 𝕜 B c • ((localSocle 𝕜 A).subtype.baseChange B t) := by
    conv_lhs => rw [ha]
    rw [TensorProduct.tmul_add, add_mul, mul_tmul_subtype_baseChange_eq_zero hc, add_zero]
    have hscal : (1 : B) ⊗ₜ[𝕜] algebraMap 𝕜 A c = algebraMap 𝕜 B c • (1 : B ⊗[𝕜] A) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
        algebraMap_smul]
    rw [hscal, smul_mul_assoc, one_mul]
  rw [htmul]
  exact N.toSubmodule.smul_mem (algebraMap 𝕜 B c) hz

variable (𝕜 A : Type u) [Field 𝕜] [IsAlgClosed 𝕜] [CommRing A] [Algebra 𝕜 A]
  [Module.Finite 𝕜 A] [IsLocalRing A]

private theorem schemeHilbIdealLocus_le_ker_projSocleToProj_comp_inv :
    Module.Grassmannian.schemeHilbIdealLocus 𝕜 A (Module.finrank 𝕜 A - 1) ≤
      (projSocleToProj 𝕜 A ≫ (grassmannianDualProjIso 𝕜 A).inv).ker := by
  refine le_ker_of_forall_spec_openImmersion (projSpaceToSpec 𝕜 (localSocle 𝕜 A))
    (projSocleToProj 𝕜 A ≫ (grassmannianDualProjIso 𝕜 A).inv) _ fun B _ _ u _ hu ↦ ?_
  obtain ⟨P, rfl⟩ := Module.Grassmannian.exists_toSchemeHom_eq u hu
  rw [← Category.assoc, projSocleToProj, Module.Grassmannian.toSchemeHom_schemeSurjectiveHom,
    toSchemeHom_grassmannianDualProjIso_inv,
    Module.Grassmannian.schemeHilbIdealLocus_le_ker_toSchemeHom_iff]
  exact hilbIdealLocus_dualPointEquiv_symm_comapSurjective_eq_bot P

/-- Canonical morphism `ℙ(𝔰) ⟶ Hilb_{r-1}(Spec A)` sending each line in the socle `𝔰` to the
corresponding degree `r - 1` subscheme of `Spec A`. -/
noncomputable def projSocleToHilb :
    projSpace 𝕜 (localSocle 𝕜 A) ⟶
      Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1) :=
  IsClosedImmersion.lift (Module.Grassmannian.hilbToGrassmannian 𝕜 A (Module.finrank 𝕜 A - 1))
    (projSocleToProj 𝕜 A ≫ (grassmannianDualProjIso 𝕜 A).inv)
    (by
      rw [Module.Grassmannian.ker_hilbToGrassmannian]
      exact schemeHilbIdealLocus_le_ker_projSocleToProj_comp_inv 𝕜 A)

/-- Postcomposing `projSocleToHilb 𝕜 A` with `hilbToGrassmannian` recovers
`projSocleToProj 𝕜 A ≫ (grassmannianDualProjIso 𝕜 A).inv`. -/
@[reassoc (attr := simp)]
theorem projSocleToHilb_comp_hilbToGrassmannian :
    projSocleToHilb 𝕜 A ≫ Module.Grassmannian.hilbToGrassmannian 𝕜 A (Module.finrank 𝕜 A - 1) =
      projSocleToProj 𝕜 A ≫ (grassmannianDualProjIso 𝕜 A).inv :=
  IsClosedImmersion.lift_fac _ _ _

/-- Postcomposing `projSocleToHilb 𝕜 A` with `hilbLocalToProj 𝕜 A` recovers `projSocleToProj`. -/
@[reassoc (attr := simp)]
theorem projSocleToHilb_comp_hilbLocalToProj :
    projSocleToHilb 𝕜 A ≫ hilbLocalToProj 𝕜 A = projSocleToProj 𝕜 A := by
  rw [hilbLocalToProj_eq_comp_grassmannianDualProjIso, ← Category.assoc,
    projSocleToHilb_comp_hilbToGrassmannian, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `projSocleToHilb 𝕜 A` commutes with the structure morphisms to `Spec 𝕜`. -/
@[reassoc (attr := simp)]
theorem projSocleToHilb_toSpec :
    projSocleToHilb 𝕜 A ≫ Module.Grassmannian.hilbToSpec 𝕜 A (Module.finrank 𝕜 A - 1) =
      projSpaceToSpec 𝕜 (localSocle 𝕜 A) := by
  rw [← hilbLocalToProj_toSpec, projSocleToHilb_comp_hilbLocalToProj_assoc, projSocleToProj_toSpec]

/-- Since `ℙ(𝔰)` is reduced, `projSocleToHilb 𝕜 A` factors uniquely through the reduced subscheme
`(Hilb_{r-1}(Spec A))_red`. -/
noncomputable def projSocleToHilbRed :
    projSpace 𝕜 (localSocle 𝕜 A) ⟶
      (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subscheme :=
  IsClosedImmersion.lift
    (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι
    (projSocleToHilb 𝕜 A)
    (by
      have : IsReduced (projSpace 𝕜 (localSocle 𝕜 A)) := isReduced_projSpace_localSocle 𝕜 A
      rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.vanishingIdeal_top]
      exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ (Set.subset_univ _))

/-- Postcomposing `projSocleToHilbRed 𝕜 A` with `nilradical.subschemeι` recovers
`projSocleToHilb 𝕜 A`. -/
@[reassoc (attr := simp)]
theorem projSocleToHilbRed_comp_subschemeι :
    projSocleToHilbRed 𝕜 A ≫
        (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι =
      projSocleToHilb 𝕜 A :=
  IsClosedImmersion.lift_fac _ _ _

end ForwardMorphism

section ReverseMorphism

private theorem nilpotent_endomorphism_eq_zero_of_finrank_eq_one {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] (hdim : Module.finrank K V = 1)
    (μ : V →ₗ[K] V) (hμ : IsNilpotent μ) : μ = 0 := by
  obtain ⟨m, hm⟩ := hμ
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (M := V) (by omega)
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  have hv : ∀ w : V, ∃ c : K, c • v = w := (finrank_eq_one_iff_of_ne_zero' v hv0).1 hdim
  obtain ⟨c, hc⟩ := hv (μ v)
  have hpow : ∀ n : ℕ, (μ ^ n) v = (c ^ n) • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ← hc, smul_smul, pow_succ]
  have hcm : (c ^ m) • v = 0 := by rw [← hpow m, hm, LinearMap.zero_apply]
  have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.1 hcm).resolve_right hv0)
  have hμv : μ v = 0 := by rw [← hc, hc0, zero_smul]
  ext w
  obtain ⟨d, rfl⟩ := hv w
  rw [map_smul, hμv, smul_zero, LinearMap.zero_apply]

private theorem isNilpotent_of_mem_maximalIdeal {𝕜 A : Type*} [Field 𝕜] [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] [IsLocalRing A] {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A) :
    IsNilpotent x := by
  have : IsArtinianRing A := IsArtinianRing.of_finite 𝕜 A
  have hle : IsLocalRing.maximalIdeal A ≤ nilradical A := by
    rw [nilradical_eq_sInf]
    refine le_sInf fun P hP ↦ ?_
    rw [IsLocalRing.eq_maximalIdeal ((IsArtinianRing.isPrime_iff_isMaximal P).1 hP)]
  exact hle hx

private theorem baseChange_tensorMap_id {𝕜 A B C : Type*} [Field 𝕜] [CommRing A] [Algebra 𝕜 A]
    [CommRing B] [Algebra 𝕜 B] [CommRing C] [Algebra 𝕜 C] (f : B →ₐ[𝕜] C)
    (φ : Module.Dual 𝕜 A) (y : B ⊗[𝕜] A) :
    Module.Dual.baseChange C φ (Algebra.TensorProduct.map f (AlgHom.id 𝕜 A) y) =
      f (Module.Dual.baseChange B φ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul b a =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change (φ a) • f b = f ((φ a) • b)
    rw [map_smul]
  | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]

private theorem rTensor_eq_tensorMap_id {𝕜 A B C : Type*} [Field 𝕜] [CommRing A] [Algebra 𝕜 A]
    [CommRing B] [Algebra 𝕜 B] [CommRing C] [Algebra 𝕜 C] (f : B →ₐ[𝕜] C) (y : B ⊗[𝕜] A) :
    f.toLinearMap.rTensor A y = Algebra.TensorProduct.map f (AlgHom.id 𝕜 A) y := by
  induction y using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private theorem mul_tmul_eq_zero_of_field {𝕜 A K : Type*} [Field 𝕜] [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] [IsLocalRing A] [Field K] [Algebra 𝕜 K]
    {N : G(Module.finrank 𝕜 A - 1, K ⊗[𝕜] A; K)} (hN : N.hilbIdealLocus = ⊥)
    {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A)
    {z : K ⊗[𝕜] A} (hz : z ∈ N.toSubmodule) :
    ((1 : K) ⊗ₜ[𝕜] x) * z = 0 := by
  obtain ⟨m, hm⟩ := isNilpotent_of_mem_maximalIdeal (𝕜 := 𝕜) hx
  have hdim : Module.finrank K N.toSubmodule = 1 := by
    have : Module.Free K N.toSubmodule := Module.Free.of_divisionRing K N.toSubmodule
    have hr := Module.Grassmannian.rankAtStalk_toSubmodule
      (rankAtStalk_eq_finrank_local 𝕜 A) (Nat.sub_le (Module.finrank 𝕜 A) 1) N
      ⟨⊥, Ideal.isPrime_bot⟩
    rw [congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := N.toSubmodule)) _,
      finrank_sub_sub_one 𝕜 A] at hr
    exact hr
  have hmul_mem : ∀ w ∈ N.toSubmodule, ((1 : K) ⊗ₜ[𝕜] x) * w ∈ N.toSubmodule :=
    fun w hw ↦ (Module.Grassmannian.hilbIdealLocus_eq_bot_iff_forall_mul_mem N).1 hN x hw
  let μ : N.toSubmodule →ₗ[K] N.toSubmodule :=
    { toFun := fun w ↦ ⟨((1 : K) ⊗ₜ[𝕜] x) * w.1, hmul_mem w.1 w.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c w ↦ Subtype.ext (mul_smul_comm c ((1 : K) ⊗ₜ[𝕜] x) w.1) }
  have hμpow : ∀ n : ℕ, ∀ w : N.toSubmodule,
      ((μ ^ n) w).1 = ((1 : K) ⊗ₜ[𝕜] (x ^ n)) * w.1 := fun n ↦ by
    induction n with
    | zero =>
      intro w
      rw [pow_zero, pow_zero, ← Algebra.TensorProduct.one_def, one_mul]
      rfl
    | succ n ih =>
      intro w
      rw [pow_succ', mul_apply_eq_comp]
      change ((1 : K) ⊗ₜ[𝕜] x) * ((μ ^ n) w).1 = _
      rw [ih w, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ']
  have hμnil : IsNilpotent μ := ⟨m, by
    ext w
    rw [LinearMap.zero_apply]
    change ((μ ^ m) w).1 = 0
    rw [hμpow m w, hm, TensorProduct.tmul_zero, zero_mul]⟩
  have hμ0 : μ = 0 := nilpotent_endomorphism_eq_zero_of_finrank_eq_one hdim μ hμnil
  exact congrArg Subtype.val (DFunLike.congr_fun hμ0 ⟨z, hz⟩)

/-- **Reduced-ring socle lemma**: for any reduced `𝕜`-algebra `B` and any `B`-point
`N ∈ G(r - 1, B ⊗[𝕜] A; B)` lying in the Hilbert ideal locus (`N.hilbIdealLocus = ⊥`), every
element of `N.toSubmodule` is annihilated by `1 ⊗ₜ x` for all `x ∈ 𝔪_A`. -/
theorem mul_tmul_eq_zero_of_isReduced_of_hilbIdealLocus_eq_bot {𝕜 A B : Type*} [Field 𝕜]
    [CommRing A] [Algebra 𝕜 A] [Module.Finite 𝕜 A] [IsLocalRing A]
    [CommRing B] [Algebra 𝕜 B] [IsReduced B]
    {N : G(Module.finrank 𝕜 A - 1, B ⊗[𝕜] A; B)} (hN : N.hilbIdealLocus = ⊥)
    {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A)
    {z : B ⊗[𝕜] A} (hz : z ∈ N.toSubmodule) :
    ((1 : B) ⊗ₜ[𝕜] x) * z = 0 := by
  have hzero_at_prime (p : PrimeSpectrum B) :
      let K := FractionRing (B ⧸ p.asIdeal)
      let f : B →ₐ[𝕜] K :=
        (IsScalarTower.toAlgHom 𝕜 (B ⧸ p.asIdeal) K).comp (Ideal.Quotient.mkₐ 𝕜 p.asIdeal)
      Algebra.TensorProduct.map f (AlgHom.id 𝕜 A) (((1 : B) ⊗ₜ[𝕜] x) * z) = 0 := by
    have : p.asIdeal.IsPrime := p.isPrime
    let f : B →ₐ[𝕜] FractionRing (B ⧸ p.asIdeal) :=
      (IsScalarTower.toAlgHom 𝕜 (B ⧸ p.asIdeal) (FractionRing (B ⧸ p.asIdeal))).comp
        (Ideal.Quotient.mkₐ 𝕜 p.asIdeal)
    have hfz : Algebra.TensorProduct.map f (AlgHom.id 𝕜 A) z ∈
        (Module.Grassmannian.map f N).toSubmodule := by
      rw [← rTensor_eq_tensorMap_id f z]
      have hf : IsScalarTower.toAlgHom 𝕜 B (FractionRing (B ⧸ p.asIdeal)) = f :=
        AlgHom.ext fun _ ↦ rfl
      rw [← hf, Module.Grassmannian.map_toAlgHom_toSubmodule,
        Module.Grassmannian.ker_baseChangeMkQ]
      exact Submodule.subset_span ⟨z, hz, rfl⟩
    dsimp only
    rw [map_mul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    exact mul_tmul_eq_zero_of_field (Module.Grassmannian.hilbIdealLocus_map_eq_bot hN f) hx hfz
  refine TauCeti.Module.Dual.eq_of_baseChange_eq (R := 𝕜) (A := B) (M := A) fun φ ↦ ?_
  rw [map_zero]
  have hmem_nil : Module.Dual.baseChange B φ (((1 : B) ⊗ₜ[𝕜] x) * z) ∈ nilradical B := by
    rw [nilradical_eq_sInf]
    refine Ideal.mem_sInf.2 fun P hP ↦ ?_
    let p : PrimeSpectrum B := ⟨P, hP⟩
    have : p.asIdeal.IsPrime := hP
    let K := FractionRing (B ⧸ p.asIdeal)
    let f : B →ₐ[𝕜] K :=
      (IsScalarTower.toAlgHom 𝕜 (B ⧸ p.asIdeal) K).comp (Ideal.Quotient.mkₐ 𝕜 p.asIdeal)
    have hf0 : f (Module.Dual.baseChange B φ (((1 : B) ⊗ₜ[𝕜] x) * z)) = 0 := by
      rw [← baseChange_tensorMap_id f φ, hzero_at_prime p, map_zero]
    have hmk0 : Ideal.Quotient.mk p.asIdeal
        (Module.Dual.baseChange B φ (((1 : B) ⊗ₜ[𝕜] x) * z)) = 0 :=
      (IsFractionRing.injective (B ⧸ p.asIdeal) K) (by simpa [f] using hf0)
    exact (Ideal.Quotient.eq_zero_iff_mem).1 hmk0
  rw [nilradical_eq_bot_iff.2 ‹IsReduced B›] at hmem_nil
  exact (Submodule.mem_bot B).1 hmem_nil

private noncomputable def contractLeft {𝕜 A B : Type*} [Field 𝕜] [CommRing A] [Algebra 𝕜 A]
    [CommRing B] [Algebra 𝕜 B] (ψ : Module.Dual 𝕜 B) : B ⊗[𝕜] A →ₗ[𝕜] A :=
  (TensorProduct.lid 𝕜 A).toLinearMap ∘ₗ ψ.rTensor A

private theorem contractLeft_mul_tmul {𝕜 A B : Type*} [Field 𝕜] [CommRing A] [Algebra 𝕜 A]
    [CommRing B] [Algebra 𝕜 B] (ψ : Module.Dual 𝕜 B) (m : A) (z : B ⊗[𝕜] A) :
    contractLeft ψ (((1 : B) ⊗ₜ[𝕜] m) * z) = m * contractLeft ψ z := by
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp only [contractLeft, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul]
    exact (mul_smul_comm (ψ b) m a).symm
  | add _ _ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]

private theorem dual_baseChangeEvaluation_one_tmul {𝕜 A B : Type*} [Field 𝕜] [CommRing A]
    [Algebra 𝕜 A] [CommRing B] [Algebra 𝕜 B] (ψ : Module.Dual 𝕜 B) (φ : Module.Dual 𝕜 A)
    (z : B ⊗[𝕜] A) :
    ψ (TauCeti.Module.Dual.baseChangeEvaluation ((1 : B) ⊗ₜ[𝕜] φ) z) = φ (contractLeft ψ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    rw [TauCeti.Module.Dual.baseChangeEvaluation_tmul, one_mul, mul_comm, ← Algebra.smul_def,
      map_smul]
    simp only [contractLeft, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, map_smul, smul_eq_mul]
    exact mul_comm _ _
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private theorem baseChangeEvaluation_eq_zero_of_forall_mul_tmul_eq_zero {𝕜 A B : Type*} [Field 𝕜]
    [CommRing A] [Algebra 𝕜 A] [IsLocalRing A] [CommRing B] [Algebra 𝕜 B]
    {z : B ⊗[𝕜] A} (hz : ∀ m ∈ IsLocalRing.maximalIdeal A, ((1 : B) ⊗ₜ[𝕜] m) * z = 0)
    {φ : Module.Dual 𝕜 A} (hφ : φ ∈ (localSocle 𝕜 A).dualAnnihilator) :
    TauCeti.Module.Dual.baseChangeEvaluation ((1 : B) ⊗ₜ[𝕜] φ) z = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff 𝕜]
  intro ψ
  rw [dual_baseChangeEvaluation_one_tmul]
  rw [Submodule.mem_dualAnnihilator] at hφ
  apply hφ
  rw [mem_localSocle_iff]
  intro m hm
  rw [← contractLeft_mul_tmul, hz m hm, map_zero]

variable (𝕜 A : Type u) [Field 𝕜] [CommRing A] [Algebra 𝕜 A] [Module.Finite 𝕜 A] [IsLocalRing A]

private theorem schemeSubmoduleVanishingLocus_le_ker_hilbRed_comp_hilbLocalToProj :
    Module.Grassmannian.schemeSubmoduleVanishingLocus 1 (localSocle 𝕜 A).dualAnnihilator ≤
      ((Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
        hilbLocalToProj 𝕜 A).ker := by
  set H := Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)
  have hRedH : IsReduced H.nilradical.subscheme := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_top]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal ⊤
  refine le_ker_of_forall_spec_openImmersion
    (H.nilradical.subschemeι ≫ Module.Grassmannian.hilbToSpec 𝕜 A (Module.finrank 𝕜 A - 1))
    (H.nilradical.subschemeι ≫ hilbLocalToProj 𝕜 A) _ fun B _ _ u hu hSpec ↦ ?_
  have hRedSpec : IsReduced (Spec (.of B)) := isReduced_of_isOpenImmersion u
  have hRedB : _root_.IsReduced B :=
    isReduced_of_injective (Scheme.ΓSpecIso (.of B)).inv.hom
      (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv.injective
  let pt : {h : Spec (.of B) ⟶ H //
      h ≫ Module.Grassmannian.hilbToSpec 𝕜 A (Module.finrank 𝕜 A - 1) =
        Spec.map (CommRingCat.ofHom (algebraMap 𝕜 B))} :=
    ⟨u ≫ H.nilradical.subschemeι, by rw [Category.assoc, hSpec]⟩
  let N := (Module.Grassmannian.schemeHilbIdealLocusHomEquiv 𝕜 A (Module.finrank 𝕜 A - 1) B).symm pt
  have hNhom : u ≫ H.nilradical.subschemeι ≫ hilbLocalToProj 𝕜 A =
      Module.Grassmannian.toSchemeHom
        (rankCongr (finrank_sub_sub_one 𝕜 A)
          (Module.Grassmannian.dualPoint (rankAtStalk_eq_finrank_local 𝕜 A)
            (Nat.sub_le (Module.finrank 𝕜 A) 1) N.1)) := by
    rw [hilbLocalToProj_eq_comp_grassmannianDualProjIso, ← Category.assoc, ← Category.assoc]
    have hpt := Module.Grassmannian.toSchemeHom_schemeHilbIdealLocusHomEquiv_symm_apply pt
    dsimp only [pt, N] at hpt ⊢
    rw [← hpt, toSchemeHom_grassmannianDualProjIso_hom]
  rw [hNhom, Module.Grassmannian.schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff,
    Module.Grassmannian.submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem]
  intro ψ hψ
  rw [toSubmodule_rankCongr, Module.Grassmannian.mem_toSubmodule_dualPoint_iff]
  intro z hz
  exact baseChangeEvaluation_eq_zero_of_forall_mul_tmul_eq_zero
    (fun m hm ↦ mul_tmul_eq_zero_of_isReduced_of_hilbIdealLocus_eq_bot N.2 hm hz) hψ

/-- Canonical morphism `(Hilb_{r-1}(Spec A))_red ⟶ ℙ(𝔰)` factoring the closed immersion into
`ℙ(A)` through `ℙ(𝔰)`. -/
noncomputable def hilbRedToProjSocle :
    (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subscheme ⟶
      projSpace 𝕜 (localSocle 𝕜 A) :=
  IsClosedImmersion.lift (projSocleToProj 𝕜 A)
    ((Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
      hilbLocalToProj 𝕜 A)
    (by
      rw [ker_projSocleToProj]
      exact schemeSubmoduleVanishingLocus_le_ker_hilbRed_comp_hilbLocalToProj 𝕜 A)

/-- Postcomposing `hilbRedToProjSocle 𝕜 A` with `projSocleToProj 𝕜 A` recovers the composite
`(Hilb_{r-1}(Spec A))_red ↪ Hilb_{r-1}(Spec A) ↪ ℙ(A)`. -/
@[reassoc (attr := simp)]
theorem hilbRedToProjSocle_comp_projSocleToProj :
    hilbRedToProjSocle 𝕜 A ≫ projSocleToProj 𝕜 A =
      (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
        hilbLocalToProj 𝕜 A :=
  IsClosedImmersion.lift_fac _ _ _

/-- `hilbRedToProjSocle 𝕜 A` commutes with the structure morphisms to `Spec 𝕜`. -/
@[reassoc (attr := simp)]
theorem hilbRedToProjSocle_toSpec :
    hilbRedToProjSocle 𝕜 A ≫ projSpaceToSpec 𝕜 (localSocle 𝕜 A) =
      (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
        Module.Grassmannian.hilbToSpec 𝕜 A (Module.finrank 𝕜 A - 1) := by
  rw [← projSocleToProj_toSpec, hilbRedToProjSocle_comp_projSocleToProj_assoc,
    hilbLocalToProj_toSpec]

end ReverseMorphism

section MainIsomorphism

/-- Every ideal `I ⊆ A` of codimension `r - 1` (i.e. `dim_𝕜 (A ⧸ I) = r - 1`) has dimension `1`
over `𝕜` and is contained in the socle `localSocle 𝕜 A`. -/
theorem ideal_le_localSocle_of_finrank_quotient_eq_sub_one {𝕜 A : Type*} [Field 𝕜] [CommRing A]
    [Algebra 𝕜 A] [Module.Finite 𝕜 A] [IsLocalRing A] {I : Ideal A}
    (hI : Module.finrank 𝕜 (A ⧸ I) = Module.finrank 𝕜 A - 1) :
    Module.finrank 𝕜 (I.restrictScalars 𝕜) = 1 ∧ I.restrictScalars 𝕜 ≤ localSocle 𝕜 A := by
  have h1 := one_le_finrank_of_isLocalRing 𝕜 A
  have hquot : Module.finrank 𝕜 (A ⧸ I.restrictScalars 𝕜) = Module.finrank 𝕜 (A ⧸ I) :=
    (Submodule.Quotient.restrictScalarsEquiv 𝕜 I).finrank_eq
  have hadd := Submodule.finrank_quotient_add_finrank (I.restrictScalars 𝕜)
  have hdim : Module.finrank 𝕜 (I.restrictScalars 𝕜) = 1 := by omega
  refine ⟨hdim, fun x hx ↦ ?_⟩
  rw [mem_localSocle_iff]
  intro m hm
  let μ : I.restrictScalars 𝕜 →ₗ[𝕜] I.restrictScalars 𝕜 :=
    { toFun := fun y ↦ ⟨m * y.1, I.mul_mem_left m y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add m _ _)
      map_smul' := fun c y ↦ Subtype.ext (mul_smul_comm c m y.1) }
  obtain ⟨n, hn⟩ := isNilpotent_of_mem_maximalIdeal (𝕜 := 𝕜) hm
  have hpow : ∀ k : ℕ, ∀ y : I.restrictScalars 𝕜, ((μ ^ k) y).1 = m ^ k * y.1 := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp]
      change m * ((μ ^ k) y).1 = _
      rw [ih y, ← mul_assoc, pow_succ']
  have hμnil : IsNilpotent μ := ⟨n, by
    ext y
    rw [LinearMap.zero_apply]
    change ((μ ^ n) y).1 = 0
    rw [hpow n y, hn, zero_mul]⟩
  have hμ0 : μ = 0 := nilpotent_endomorphism_eq_zero_of_finrank_eq_one hdim μ hμnil
  exact congrArg Subtype.val (DFunLike.congr_fun hμ0 ⟨x, hx⟩)

variable (𝕜 A : Type u) [Field 𝕜] [IsAlgClosed 𝕜] [CommRing A] [Algebra 𝕜 A]
  [Module.Finite 𝕜 A] [IsLocalRing A]

/-- **Scheme isomorphism `(Hilb_{r-1}(Spec A))_red ≅ ℙ(𝔰)`**: for a finite local `𝕜`-algebra `A`
of dimension `r` over an algebraically closed field `𝕜`, the reduced Hilbert scheme of degree
`r - 1` subschemes of `Spec A` is canonically isomorphic to the projective space `ℙ(𝔰)` of the
socle `𝔰 = localSocle 𝕜 A`. -/
noncomputable def hilbRedIsoProjSocle :
    (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subscheme ≅
      projSpace 𝕜 (localSocle 𝕜 A) where
  hom := hilbRedToProjSocle 𝕜 A
  inv := projSocleToHilbRed 𝕜 A
  hom_inv_id := by
    rw [← cancel_mono
      ((Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
        hilbLocalToProj 𝕜 A)]
    rw [Category.id_comp, Category.assoc, projSocleToHilbRed_comp_subschemeι_assoc,
      projSocleToHilb_comp_hilbLocalToProj, hilbRedToProjSocle_comp_projSocleToProj]
  inv_hom_id := by
    rw [← cancel_mono (projSocleToProj 𝕜 A)]
    rw [Category.id_comp, Category.assoc, hilbRedToProjSocle_comp_projSocleToProj,
      projSocleToHilbRed_comp_subschemeι_assoc, projSocleToHilb_comp_hilbLocalToProj]

/-- Forward morphism of `hilbRedIsoProjSocle 𝕜 A`. -/
@[simp]
theorem hilbRedIsoProjSocle_hom :
    (hilbRedIsoProjSocle 𝕜 A).hom = hilbRedToProjSocle 𝕜 A := (rfl)

/-- Inverse morphism of `hilbRedIsoProjSocle 𝕜 A`. -/
@[simp]
theorem hilbRedIsoProjSocle_inv :
    (hilbRedIsoProjSocle 𝕜 A).inv = projSocleToHilbRed 𝕜 A := (rfl)

/-- Compatibility of `(hilbRedIsoProjSocle 𝕜 A).hom` with the closed immersions into `ℙ(A)`. -/
@[reassoc]
theorem hilbRedIsoProjSocle_hom_projSocleToProj :
    (hilbRedIsoProjSocle 𝕜 A).hom ≫ projSocleToProj 𝕜 A =
      (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
        hilbLocalToProj 𝕜 A :=
  hilbRedToProjSocle_comp_projSocleToProj 𝕜 A

/-- Compatibility of `(hilbRedIsoProjSocle 𝕜 A).inv` with the closed immersions into `ℙ(A)`. -/
@[reassoc]
theorem hilbRedIsoProjSocle_inv_comp_subschemeι_hilbLocalToProj :
    (hilbRedIsoProjSocle 𝕜 A).inv ≫
        (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
        hilbLocalToProj 𝕜 A =
      projSocleToProj 𝕜 A := by
  rw [hilbRedIsoProjSocle_inv, projSocleToHilbRed_comp_subschemeι_assoc,
    projSocleToHilb_comp_hilbLocalToProj]

/-- Compatibility of `(hilbRedIsoProjSocle 𝕜 A).hom` with the structure morphisms to `Spec 𝕜`. -/
@[reassoc]
theorem hilbRedIsoProjSocle_hom_toSpec :
    (hilbRedIsoProjSocle 𝕜 A).hom ≫ projSpaceToSpec 𝕜 (localSocle 𝕜 A) =
      (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
        Module.Grassmannian.hilbToSpec 𝕜 A (Module.finrank 𝕜 A - 1) :=
  hilbRedToProjSocle_toSpec 𝕜 A

/-- Compatibility of `(hilbRedIsoProjSocle 𝕜 A).inv` with the structure morphisms to `Spec 𝕜`. -/
@[reassoc]
theorem hilbRedIsoProjSocle_inv_toSpec :
    (hilbRedIsoProjSocle 𝕜 A).inv ≫
        (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
        Module.Grassmannian.hilbToSpec 𝕜 A (Module.finrank 𝕜 A - 1) =
      projSpaceToSpec 𝕜 (localSocle 𝕜 A) := by
  rw [hilbRedIsoProjSocle_inv, projSocleToHilbRed_comp_subschemeι_assoc, projSocleToHilb_toSpec]

/-- Canonical isomorphism `(Hilb_{r-1}(Spec A))_red ≅ Proj (Sym 𝔰^*)`. -/
noncomputable def hilbRedIsoProjSymSocle :
    (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subscheme ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 (Module.Dual 𝕜 (localSocle 𝕜 A))) :=
  (hilbRedIsoProjSocle 𝕜 A).trans
    (Module.Grassmannian.rankOneIsoProj 𝕜 (Module.Dual 𝕜 (localSocle 𝕜 A)))

/-- Compatibility of `hilbRedIsoProjSymSocle 𝕜 A` with the structure morphisms to `Spec 𝕜`. -/
@[reassoc]
theorem hilbRedIsoProjSymSocle_hom_projToSpec :
    (hilbRedIsoProjSymSocle 𝕜 A).hom ≫
        TauCeti.SymmetricAlgebra.projToSpec 𝕜 (Module.Dual 𝕜 (localSocle 𝕜 A)) =
      (Module.Grassmannian.hilbScheme 𝕜 A (Module.finrank 𝕜 A - 1)).nilradical.subschemeι ≫
        Module.Grassmannian.hilbToSpec 𝕜 A (Module.finrank 𝕜 A - 1) := by
  rw [hilbRedIsoProjSymSocle, Iso.trans_hom, Category.assoc,
    Module.Grassmannian.rankOneIsoProj_hom_projToSpec]
  exact hilbRedIsoProjSocle_hom_toSpec 𝕜 A

/-- Explicit bijection between ideals `I ⊆ A` with `dim_𝕜 (A ⧸ I) = r - 1` and `1`-dimensional
`𝕜`-subspaces of the socle `localSocle 𝕜 A`. -/
noncomputable def idealDegPredEquivProjSocle :
    {I : Ideal A // Module.finrank 𝕜 (A ⧸ I) = Module.finrank 𝕜 A - 1} ≃
      Grassmannian 𝕜 1 (localSocle 𝕜 A) where
  toFun I :=
    let h := ideal_le_localSocle_of_finrank_quotient_eq_sub_one I.2
    let L : Submodule 𝕜 (localSocle 𝕜 A) := (I.1.restrictScalars 𝕜).comap (localSocle 𝕜 A).subtype
    have hmap : L.map (localSocle 𝕜 A).subtype = I.1.restrictScalars 𝕜 := by
      rw [Submodule.map_comap_eq_of_le]; simpa only [Submodule.range_subtype] using h.2
    have hdim : Module.finrank 𝕜 L = 1 := by
      rw [← h.1, ← hmap]
      exact (Submodule.equivMapOfInjective (localSocle 𝕜 A).subtype
        (localSocle 𝕜 A).injective_subtype L).finrank_eq
    ⟨L, (Submodule.isGrassmannianSubspace_iff 1 L).2 ⟨inferInstance, hdim⟩⟩
  invFun E :=
    let K : Submodule 𝕜 A := E.submodule.map (localSocle 𝕜 A).subtype
    have hK : K ≤ localSocle 𝕜 A := fun _ hx ↦ by
      rw [Submodule.mem_map] at hx; rcases hx with ⟨s, -, rfl⟩; exact s.2
    let I : Ideal A :=
      { K.toAddSubmonoid with
        smul_mem' := fun a _ hx ↦ smul_mem_of_le_localSocle 𝕜 hK a hx }
    have hdimK : Module.finrank 𝕜 K = 1 := by
      rw [← E.finrank_submodule]
      exact (Submodule.equivMapOfInjective (localSocle 𝕜 A).subtype
        (localSocle 𝕜 A).injective_subtype E.submodule).finrank_eq.symm
    have hquot : Module.finrank 𝕜 (A ⧸ I) = Module.finrank 𝕜 A - 1 := by
      have h1 := one_le_finrank_of_isLocalRing 𝕜 A
      have hadd := Submodule.finrank_quotient_add_finrank K
      have hre : Module.finrank 𝕜 (A ⧸ I) = Module.finrank 𝕜 (A ⧸ K) :=
        (Submodule.Quotient.restrictScalarsEquiv 𝕜 I).finrank_eq.symm
      omega
    ⟨I, hquot⟩
  left_inv I := by
    ext x
    have h := ideal_le_localSocle_of_finrank_quotient_eq_sub_one I.2
    have hmap : ((I.1.restrictScalars 𝕜).comap (localSocle 𝕜 A).subtype).map
        (localSocle 𝕜 A).subtype = I.1.restrictScalars 𝕜 := by
      rw [Submodule.map_comap_eq_of_le]; simpa only [Submodule.range_subtype] using h.2
    exact iff_of_eq (congrArg (fun S : Submodule 𝕜 A ↦ x ∈ S) hmap)
  right_inv E := by
    apply Grassmannian.ext
    ext x
    have hcomap : (E.submodule.map (localSocle 𝕜 A).subtype).comap (localSocle 𝕜 A).subtype =
        E.submodule :=
      Submodule.comap_map_eq_of_injective (localSocle 𝕜 A).injective_subtype E.submodule
    exact iff_of_eq (congrArg (fun S : Submodule 𝕜 (localSocle 𝕜 A) ↦ x ∈ S) hcomap)

/-- Forward characterization of `idealDegPredEquivProjSocle`: the image of the resulting line in
`A` equals `I.restrictScalars 𝕜`. -/
@[simp]
theorem idealDegPredEquivProjSocle_apply_map_subtype
    (I : {I : Ideal A // Module.finrank 𝕜 (A ⧸ I) = Module.finrank 𝕜 A - 1}) :
    (idealDegPredEquivProjSocle 𝕜 A I).submodule.map (localSocle 𝕜 A).subtype =
      I.1.restrictScalars 𝕜 := by
  have h := ideal_le_localSocle_of_finrank_quotient_eq_sub_one I.2
  change ((I.1.restrictScalars 𝕜).comap (localSocle 𝕜 A).subtype).map
      (localSocle 𝕜 A).subtype = I.1.restrictScalars 𝕜
  rw [Submodule.map_comap_eq_of_le]
  simpa only [Submodule.range_subtype] using h.2

/-- Backward characterization of `idealDegPredEquivProjSocle`: the resulting ideal restricts over
`𝕜` to `E.submodule.map (localSocle 𝕜 A).subtype`. -/
@[simp]
theorem idealDegPredEquivProjSocle_symm_restrictScalars
    (E : Grassmannian 𝕜 1 (localSocle 𝕜 A)) :
    ((idealDegPredEquivProjSocle 𝕜 A).symm E).1.restrictScalars 𝕜 =
      E.submodule.map (localSocle 𝕜 A).subtype :=
  (rfl)

end MainIsomorphism

/-! ### 3. Non-reducedness example `𝕜[X]/(X^2)` -/

section FunFact

variable (𝕜 : Type u) [Field 𝕜]

/-- The algebra of dual numbers realized as the polynomial quotient `𝕜[X] / (X^2)`. -/
def DualQuotRing : Type u :=
  Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 2}

/-- Definitional expansion of `DualQuotRing 𝕜`. -/
theorem DualQuotRing_def :
    DualQuotRing 𝕜 = (Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 2}) :=
  (rfl)

/-- `CommRing` structure on `DualQuotRing 𝕜 = 𝕜[X]/(X^2)`. -/
noncomputable instance instCommRingDualQuotRing : CommRing (DualQuotRing 𝕜) :=
  inferInstanceAs (CommRing (Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 2}))

/-- `𝕜`-algebra structure on `DualQuotRing 𝕜 = 𝕜[X]/(X^2)`. -/
noncomputable instance instAlgebraDualQuotRing : Algebra 𝕜 (DualQuotRing 𝕜) :=
  inferInstanceAs (Algebra 𝕜 (Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 2}))

private noncomputable def dualQuotRingAlgEquivAux :
    (Polynomial 𝕜 ⧸ Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 2}) ≃ₐ[𝕜] DualNumber 𝕜 := by
  let I : Ideal (Polynomial 𝕜) := Ideal.span {(Polynomial.X : Polynomial 𝕜) ^ 2}
  let toFun : (Polynomial 𝕜 ⧸ I) →ₐ[𝕜] DualNumber 𝕜 :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval (DualNumber.eps : DualNumber 𝕜)) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp; simp
  let εQuot : Polynomial 𝕜 ⧸ I := Ideal.Quotient.mk I Polynomial.X
  have hεQuot : εQuot * εQuot = 0 := by
    change Ideal.Quotient.mk I Polynomial.X * Ideal.Quotient.mk I Polynomial.X = 0
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let invFun : DualNumber 𝕜 →ₐ[𝕜] (Polynomial 𝕜 ⧸ I) :=
    DualNumber.lift ⟨(Algebra.ofId 𝕜 (Polynomial 𝕜 ⧸ I), εQuot), hεQuot, fun _ ↦ Commute.all _ _⟩
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · apply DualNumber.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    have hinv : invFun DualNumber.eps = εQuot := by simp [invFun, DualNumber.lift_apply_eps]
    rw [hinv]
    exact Polynomial.aeval_X (DualNumber.eps : DualNumber 𝕜)
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
    have hto : toFun (Ideal.Quotient.mkₐ 𝕜 I Polynomial.X) = DualNumber.eps :=
      Polynomial.aeval_X (DualNumber.eps : DualNumber 𝕜)
    rw [hto]
    simp only [invFun, DualNumber.lift_apply_eps]
    rfl

/-- Canonical `𝕜`-algebra isomorphism `𝕜[X]/(X^2) ≃ₐ[𝕜] DualNumber 𝕜`. -/
noncomputable def dualQuotRingAlgEquiv : DualQuotRing 𝕜 ≃ₐ[𝕜] DualNumber 𝕜 :=
  dualQuotRingAlgEquivAux 𝕜

/-- `DualQuotRing 𝕜 = 𝕜[X]/(X^2)` is a local ring. -/
instance isLocalRing_dualQuotRing : IsLocalRing (DualQuotRing 𝕜) :=
  (dualQuotRingAlgEquiv 𝕜).symm.toRingEquiv.isLocalRing

/-- `DualQuotRing 𝕜 = 𝕜[X]/(X^2)` is finite-dimensional over `𝕜`. -/
instance finite_dualQuotRing : Module.Finite 𝕜 (DualQuotRing 𝕜) :=
  Module.Finite.equiv (dualQuotRingAlgEquiv 𝕜).symm.toLinearEquiv

/-- `dim_𝕜 (𝕜[X]/(X^2)) = 2`. -/
theorem finrank_dualQuotRing : Module.finrank 𝕜 (DualQuotRing 𝕜) = 2 := by
  have he : DualNumber 𝕜 ≃ₗ[𝕜] 𝕜 × 𝕜 :=
    { toFun := fun x ↦ (x.fst, x.snd)
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun x ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  rw [(dualQuotRingAlgEquiv 𝕜).toLinearEquiv.finrank_eq, he.finrank_eq, Module.finrank_prod,
    Module.finrank_self]

/-- The socle of `𝕜[X]/(X^2)` is `1`-dimensional (`localSocleDim 𝕜 (DualQuotRing 𝕜) = 1`). -/
theorem localSocleDim_dualQuotRing : localSocleDim 𝕜 (DualQuotRing 𝕜) = 1 := by
  rw [localSocleDim_eq_of_algEquiv 𝕜 (dualQuotRingAlgEquiv 𝕜), localSocleDim_def]
  have hsoc : localSocle 𝕜 (DualNumber 𝕜) =
      LinearMap.range (TrivSqZeroExt.inrHom 𝕜 𝕜 : 𝕜 →ₗ[𝕜] DualNumber 𝕜) := by
    ext x
    rw [mem_localSocle_iff, LinearMap.mem_range]
    constructor
    · intro hx
      have h0 := hx DualNumber.eps ((TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero).2 rfl)
      have hfst : x.fst = 0 := by
        have hsnd := congrArg TrivSqZeroExt.snd h0
        rw [DualNumber.eps, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.snd_zero, zero_smul, zero_add, op_smul_eq_mul, one_mul] at hsnd
        exact hsnd
      refine ⟨x.snd, ?_⟩
      ext
      · exact hfst.symm
      · simp
    · rintro ⟨c, rfl⟩ m hm
      have hmf : m.fst = 0 := (TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero).1 hm
      ext <;> simp [hmf]
  rw [hsoc]
  exact (LinearEquiv.ofInjective (TrivSqZeroExt.inrHom 𝕜 𝕜 : 𝕜 →ₗ[𝕜] DualNumber 𝕜)
    TrivSqZeroExt.inr_injective).finrank_eq.symm.trans (Module.finrank_self 𝕜)

/-- `Hilb_1(Spec (𝕜[X]/(X^2))) ≅ Spec (𝕜[X]/(X^2))`. -/
noncomputable def hilbOneDualQuotRingIsoSpec :
    Module.Grassmannian.hilbScheme 𝕜 (DualQuotRing 𝕜) 1 ≅ Spec (.of (DualQuotRing 𝕜)) :=
  Module.Grassmannian.hilbOneIsoSpec 𝕜 (DualQuotRing 𝕜)

/-- `ℙ(𝔰) ≅ Spec 𝕜` for `DualQuotRing 𝕜 = 𝕜[X]/(X^2)`. -/
noncomputable def projSocleDualQuotRingIsoSpec :
    projSpace 𝕜 (localSocle 𝕜 (DualQuotRing 𝕜)) ≅ Spec (.of 𝕜) :=
  Module.Grassmannian.topRankIsoSpec fun p ↦ by
    rw [congrFun (Module.rankAtStalk_eq_finrank_of_free (R := 𝕜)
      (M := Module.Dual 𝕜 (localSocle 𝕜 (DualQuotRing 𝕜)))) p,
      Subspace.dual_finrank_eq, ← localSocleDim_def]
    exact localSocleDim_dualQuotRing 𝕜

/-- `Hilb_1(Spec (𝕜[X]/(X^2)))` is not reduced. -/
theorem not_isReduced_hilbOneDualQuotRing :
    ¬ IsReduced (Module.Grassmannian.hilbScheme 𝕜 (DualQuotRing 𝕜) 1) := by
  intro hRed
  have hRedSpec : IsReduced (Spec (.of (DualQuotRing 𝕜))) :=
    isReduced_of_isOpenImmersion (hilbOneDualQuotRingIsoSpec 𝕜).inv
  have hRedDQ : _root_.IsReduced (DualQuotRing 𝕜) :=
    isReduced_of_injective (Scheme.ΓSpecIso (.of (DualQuotRing 𝕜))).inv.hom
      (Scheme.ΓSpecIso (.of (DualQuotRing 𝕜))).symm.commRingCatIsoToRingEquiv.injective
  have hRedDN : _root_.IsReduced (DualNumber 𝕜) :=
    isReduced_of_injective (dualQuotRingAlgEquiv 𝕜).symm.toRingHom
      (dualQuotRingAlgEquiv 𝕜).symm.injective
  have h0 : (DualNumber.eps : DualNumber 𝕜) = 0 :=
    IsReduced.eq_zero DualNumber.eps ⟨2, by rw [sq, DualNumber.eps_mul_eps]⟩
  have h1 : (1 : 𝕜) = 0 := by
    have hs := congrArg TrivSqZeroExt.snd h0
    rw [DualNumber.eps, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at hs
    exact hs
  exact one_ne_zero h1

/-- `Hilb_1(Spec (𝕜[X]/(X^2)))` is not isomorphic to `ℙ(𝔰)`. -/
theorem isEmpty_hilbOneDualQuotRingIsoProjSocle :
    IsEmpty
      (Module.Grassmannian.hilbScheme 𝕜 (DualQuotRing 𝕜) 1 ≅
        projSpace 𝕜 (localSocle 𝕜 (DualQuotRing 𝕜))) := by
  refine ⟨fun e ↦ not_isReduced_hilbOneDualQuotRing 𝕜 ?_⟩
  have : IsReduced (projSpace 𝕜 (localSocle 𝕜 (DualQuotRing 𝕜))) :=
    isReduced_projSpace_localSocle 𝕜 (DualQuotRing 𝕜)
  exact isReduced_of_isOpenImmersion e.hom

/-- For `DualQuotRing 𝕜 = 𝕜[X]/(X^2)`, the morphism `hilbLocalToProj 𝕜 (DualQuotRing 𝕜)` is a
closed immersion. -/
theorem isClosedImmersion_hilbLocalToProj_dualQuotRing :
    IsClosedImmersion (hilbLocalToProj 𝕜 (DualQuotRing 𝕜)) :=
  isClosedImmersion_hilbLocalToProj 𝕜 (DualQuotRing 𝕜)

end FunFact

end Papers.arxiv_2507_21586
