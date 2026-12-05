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

public import PaperLib.AlgebraicGeometry.Grassmannian.ClosedSubscheme.VanishingLocus
public import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.Duality
public import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.RankOne
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.RingTheory.Artinian.GorensteinSocle
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.AlgebraicGeometry.IdealSheaf.SubschemeLattice
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.AlgebraicGeometry.Grassmannian.Proper

/-!
# Core Definitions: Projective Space, Grassmannians, Linear Span, Socle Dimension, and Cacti

This module establishes the canonical scheme-theoretic definitions from Sections 1 and 3 of
Buczyńska--Buczyński--Gałązka, *Grassmann cactus variety and socle dimension* (`arXiv:2507.21586`):

1. **Projective space and Grassmannian**: over a field `𝕜` and a finite-dimensional `𝕜`-vector
   space `V`, we realize the naive projective space `ℙ V` and Grassmannian `Gr(k, V)` via
   `Module.Grassmannian.scheme 𝕜 (Module.Dual 𝕜 V) k`, together with the canonical `𝕜`-point carrier
   `Grassmannian 𝕜 k V` (from `PaperLib.LinearAlgebra.Grassmannian.Basic`) equipped with the
   scheme-induced Zariski topology `grassmannianZariskiTopology` (and `zariskiClosure`) and
   Zariski-closed sub-Grassmannians `subGrassmannian W k = Gr(k, W) ⊆ Gr(k, V)`.
2. **Linear span of a closed subscheme**: for any ideal sheaf `I` on `ℙ V`, `vanishingLinearForms I`
   is the subspace of `V^*` vanishing on `V(I)` and `linearSpan I = (vanishingLinearForms I)ᗮ` is
   the smallest linear subspace `W ≤ V` such that `V(I) ⊆ ℙ W` scheme-theoretically
   (`linearSpan_le_iff`), satisfying `linearSpan (I ⊓ J) = linearSpan I ⊔ linearSpan J`.
3. **Local socle, scheme degree, and socle dimension**: for a local `𝕜`-algebra `A`, `localSocle`
   and `localSocleDim` reuse `Ideal.socle`, connecting `localSocleDim 𝕜 A ≤ 1` with
   `IsLocalRing.IsGorensteinArtin A` over an algebraically closed field. For a finite scheme
   `f : R ⟶ Spec 𝕜`, we define `schemeDegree f` and `HasSocleDimLE f l`.
4. **Grassmann cactus loci and varieties**: for a locally closed immersion `iX : X ⟶ ℙ V`, we define
   `cactusOpen r k iX`, `cactusVariety r k iX`, `cactusOpenSocle r k iX`, and
   `cactusVarietySocle r k iX`.

## Main declarations

* `Papers.arxiv_2507_21586.projSpace`, `Papers.arxiv_2507_21586.projSpaceToSpec`,
  `Papers.arxiv_2507_21586.projSpaceIsoProj`,
  `Papers.arxiv_2507_21586.grassmannianScheme`,
  `Papers.arxiv_2507_21586.grassmannianHyperplaneIso`
* `Papers.arxiv_2507_21586.grassmannianToModule`,
  `Papers.arxiv_2507_21586.grassmannianEquivModule`,
  `Papers.arxiv_2507_21586.grassmannianToSpecHom`,
  `Papers.arxiv_2507_21586.grassmannianToSchemePoint`,
  `Papers.arxiv_2507_21586.grassmannianZariskiTopology`,
  `Papers.arxiv_2507_21586.zariskiClosure`,
  `Papers.arxiv_2507_21586.subGrassmannian`,
  `Papers.arxiv_2507_21586.isClosed_subGrassmannian`
* `Papers.arxiv_2507_21586.vanishingLinearForms`, `Papers.arxiv_2507_21586.linearSpan`,
  `Papers.arxiv_2507_21586.linearSpan_le_iff`, `Papers.arxiv_2507_21586.linearSpan_inf`
* `Papers.arxiv_2507_21586.localSocle`, `Papers.arxiv_2507_21586.localSocleDim`,
  `Papers.arxiv_2507_21586.localSocleDim_le_one_iff_isGorensteinArtin`,
  `Papers.arxiv_2507_21586.schemeDegree`, `Papers.arxiv_2507_21586.HasSocleDimLE`
* `Papers.arxiv_2507_21586.IsFiniteSubscheme`,
  `Papers.arxiv_2507_21586.subschemeLinearSpan`,
  `Papers.arxiv_2507_21586.cactusOpen`, `Papers.arxiv_2507_21586.cactusVariety`,
  `Papers.arxiv_2507_21586.cactusOpenSocle`, `Papers.arxiv_2507_21586.cactusVarietySocle`

## Source correspondence

* Section 1 (`\label{sec_intro}`, `grassmann_cactus_and_socle.tex` lines 383--426) and Section 3
  (`\label{sec_cacti}`, lines 530--539) of `arXiv:2507.21586`.

## Formalization Notes

None.
-/

public section

universe u v

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian
  Scheme.IdealSheafData

namespace Papers.arxiv_2507_21586

/-! ### 1. Projective space `ℙ V` and Grassmannian scheme `Gr(k, V)` -/

section GrassmannianScheme

variable (𝕜 : Type u) [Field 𝕜] (V : Type u) [AddCommGroup V] [Module 𝕜 V]

/-- The naive projective space `ℙ V = (V \ {0}) / 𝔾_m` over `𝕜`, realized as the rank-`1`
Grassmannian scheme of quotients of `V^*` (canonically isomorphic to `Proj (Sym V^*)`). -/
noncomputable abbrev projSpace : Scheme.{u} :=
  Module.Grassmannian.scheme 𝕜 (Module.Dual 𝕜 V) 1

/-- The structure morphism `ℙ V ⟶ Spec 𝕜`. -/
noncomputable abbrev projSpaceToSpec : projSpace 𝕜 V ⟶ Spec (.of 𝕜) :=
  Module.Grassmannian.toSpec 𝕜 (Module.Dual 𝕜 V) 1

/-- Canonical isomorphism `ℙ V ≅ Proj (Sym V^*)` over `Spec 𝕜`. -/
noncomputable def projSpaceIsoProj :
    projSpace 𝕜 V ≅ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 (Module.Dual 𝕜 V)) :=
  Module.Grassmannian.rankOneIsoProj 𝕜 (Module.Dual 𝕜 V)

/-- The Grassmannian scheme `Gr(k, V)` of `k`-dimensional linear subspaces of `V`, realized as
`Module.Grassmannian.scheme 𝕜 (Module.Dual 𝕜 V) k`. -/
noncomputable abbrev grassmannianScheme (k : ℕ) : Scheme.{u} :=
  Module.Grassmannian.scheme 𝕜 (Module.Dual 𝕜 V) k

/-- The structure morphism `Gr(k, V) ⟶ Spec 𝕜`. -/
noncomputable abbrev grassmannianToSpec (k : ℕ) : grassmannianScheme 𝕜 V k ⟶ Spec (.of 𝕜) :=
  Module.Grassmannian.toSpec 𝕜 (Module.Dual 𝕜 V) k

/-- For finite-dimensional `V` of positive dimension, `Gr(dim V - 1, V) ≅ ℙ (V^*)`. -/
noncomputable def grassmannianHyperplaneIso [Module.Finite 𝕜 V] (hV : 1 ≤ Module.finrank 𝕜 V) :
    grassmannianScheme 𝕜 V (Module.finrank 𝕜 V - 1) ≅ projSpace 𝕜 (Module.Dual 𝕜 V) := by
  have hrank : ∀ p : PrimeSpectrum 𝕜,
      Module.rankAtStalk (R := 𝕜) (Module.Dual 𝕜 V) p = Module.finrank 𝕜 V := fun p ↦ by
    simp [Module.rankAtStalk_eq_finrank_of_free, Subspace.dual_finrank_eq]
  have hsub : Module.finrank 𝕜 V - (Module.finrank 𝕜 V - 1) = 1 := by omega
  exact (Module.Grassmannian.dualityIso hrank (Nat.sub_le _ _)).trans
    (eqToIso (by rw [hsub]))

end GrassmannianScheme

/-! ### 2. `𝕜`-points of `Gr(k, V)` and the induced Zariski topology -/

section GrassmannianPoints

variable {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]

/-- The sub-Grassmannian `Gr(k, W) ⊆ Gr(k, V)` of finite-dimensional `k`-dimensional subspaces
contained in `W ≤ V`. -/
def subGrassmannian (W : Submodule 𝕜 V) (k : ℕ) : Set (Grassmannian 𝕜 k V) :=
  {E | E.submodule ≤ W}

/-- Membership in `subGrassmannian W k`. -/
@[simp]
theorem mem_subGrassmannian_iff {W : Submodule 𝕜 V} {k : ℕ} {E : Grassmannian 𝕜 k V} :
    E ∈ subGrassmannian W k ↔ E.submodule ≤ W := Iff.rfl

/-- Monotonicity of `subGrassmannian` in the ambient subspace `W`. -/
theorem subGrassmannian_mono {W₁ W₂ : Submodule 𝕜 V} (h : W₁ ≤ W₂) (k : ℕ) :
    subGrassmannian W₁ k ⊆ subGrassmannian W₂ k :=
  fun _ hE ↦ hE.trans h

private theorem dualMap_subtype_surjective (W : Submodule 𝕜 V) :
    Function.Surjective W.subtype.dualMap := by
  intro φ
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  refine ⟨LinearMap.ofIsCompl hQ φ 0, ?_⟩
  ext x
  simp [LinearMap.dualMap_apply']

section PointsAPI

variable [Module.Finite 𝕜 V] {k : ℕ}

omit [Module.Finite 𝕜 V] in
private theorem rankAtStalk_dual_submodule (E : Grassmannian 𝕜 k V) (p : PrimeSpectrum 𝕜) :
    Module.rankAtStalk (R := 𝕜) (Module.Dual 𝕜 E.submodule) p = k := by
  simp [Module.rankAtStalk_eq_finrank_of_free, Subspace.dual_finrank_eq, E.finrank_submodule]

/-- The Grassmannian functor point in `G(k, 𝕜 ⊗[𝕜] V^*; 𝕜)` associated to a `k`-dimensional
subspace `E ∈ Gr(k, V)` via the surjection `𝕜 ⊗[𝕜] V^* ≃ₗ V^* ↠ E^*`. -/
noncomputable def grassmannianToModule (E : Grassmannian 𝕜 k V) :
    G(k, 𝕜 ⊗[𝕜] Module.Dual 𝕜 V; 𝕜) :=
  Module.Grassmannian.ofSurjective
    (E.submodule.subtype.dualMap ∘ₗ (TensorProduct.lid 𝕜 (Module.Dual 𝕜 V)).toLinearMap)
    ((dualMap_subtype_surjective E.submodule).comp (TensorProduct.lid 𝕜 _).surjective)
    (rankAtStalk_dual_submodule E)

/-- Characterization of the tautological submodule of `grassmannianToModule E`: `z` lies in
`(grassmannianToModule E).toSubmodule` iff its image in `V^*` annihilates `E.submodule`. -/
@[simp]
theorem mem_toSubmodule_grassmannianToModule_iff (E : Grassmannian 𝕜 k V)
    (z : 𝕜 ⊗[𝕜] Module.Dual 𝕜 V) :
    z ∈ (grassmannianToModule E).toSubmodule ↔
      TensorProduct.lid 𝕜 (Module.Dual 𝕜 V) z ∈ E.submodule.dualAnnihilator := by
  rw [grassmannianToModule, Module.Grassmannian.toSubmodule_ofSurjective,
    LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mem_dualAnnihilator]
  constructor
  · intro h x hx
    have h0 := congrArg (fun f : Module.Dual 𝕜 E.submodule ↦ f ⟨x, hx⟩) h
    simpa [LinearMap.dualMap_apply'] using h0
  · intro h
    ext ⟨x, hx⟩
    simpa [LinearMap.dualMap_apply'] using h x hx

/-- `E ↦ grassmannianToModule E` is injective. -/
theorem grassmannianToModule_injective :
    Function.Injective (grassmannianToModule (𝕜 := 𝕜) (V := V) (k := k)) := by
  intro E₁ E₂ h
  apply Grassmannian.ext
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := E₁.submodule),
    ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := E₂.submodule)]
  congr 1
  ext φ
  have hmem := congrArg (fun N : G(k, 𝕜 ⊗[𝕜] Module.Dual 𝕜 V; 𝕜) ↦
    (1 : 𝕜) ⊗ₜ[𝕜] φ ∈ N.toSubmodule) h
  simpa [mem_toSubmodule_grassmannianToModule_iff] using hmem

/-- Bijection between `k`-dimensional subspaces of `V` and `𝕜`-points of the Grassmannian functor
`G(k, 𝕜 ⊗[𝕜] V^*; 𝕜)`. -/
noncomputable def grassmannianEquivModule :
    Grassmannian 𝕜 k V ≃ G(k, 𝕜 ⊗[𝕜] Module.Dual 𝕜 V; 𝕜) :=
  Equiv.ofBijective grassmannianToModule
    ⟨grassmannianToModule_injective, fun N ↦ by
      let K : Submodule 𝕜 (Module.Dual 𝕜 V) :=
        N.toSubmodule.map (TensorProduct.lid 𝕜 (Module.Dual 𝕜 V)).toLinearMap
      have hK_fin : Module.finrank 𝕜 (Module.Dual 𝕜 V ⧸ K) = k := by
        have e : (𝕜 ⊗[𝕜] Module.Dual 𝕜 V ⧸ N.toSubmodule) ≃ₗ[𝕜] (Module.Dual 𝕜 V ⧸ K) :=
          Submodule.Quotient.equiv N.toSubmodule K (TensorProduct.lid 𝕜 (Module.Dual 𝕜 V)) rfl
        have hr := N.rankAtStalk_eq (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum 𝕜)
        simp only [Module.rankAtStalk_eq_finrank_of_free] at hr
        exact e.finrank_eq.symm.trans hr
      have hE_fin : Module.finrank 𝕜 K.dualCoannihilator = k := by
        have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq K
        have h2 := Submodule.finrank_quotient_add_finrank K
        rw [Subspace.dual_finrank_eq] at h2
        omega
      let E : Grassmannian 𝕜 k V :=
        ⟨K.dualCoannihilator, (Submodule.isGrassmannianSubspace_iff k _).2 ⟨inferInstance, hE_fin⟩⟩
      refine ⟨E, ?_⟩
      ext z
      rw [mem_toSubmodule_grassmannianToModule_iff]
      have hEK : E.submodule.dualAnnihilator = K :=
        Subspace.dualCoannihilator_dualAnnihilator_eq
      rw [hEK]
      simp only [K, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rwa [(TensorProduct.lid 𝕜 _).injective hwz] at hw,
        fun hz ↦ ⟨z, hz, rfl⟩⟩⟩

/-- The classifying scheme morphism `Spec 𝕜 ⟶ Gr(k, V)` attached to `E ∈ Gr(k, V)`. -/
noncomputable def grassmannianToSpecHom (E : Grassmannian 𝕜 k V) :
    Spec (.of 𝕜) ⟶ grassmannianScheme 𝕜 V k :=
  Module.Grassmannian.toSchemeHom (grassmannianToModule E)

/-- Definitional expansion of `grassmannianToSpecHom`. -/
theorem grassmannianToSpecHom_def (E : Grassmannian 𝕜 k V) :
    grassmannianToSpecHom E = Module.Grassmannian.toSchemeHom (grassmannianToModule E) := (rfl)

/-- The underlying closed point in the scheme `Gr(k, V)` corresponding to `E ∈ Gr(k, V)`. -/
noncomputable def grassmannianToSchemePoint (E : Grassmannian 𝕜 k V) :
    grassmannianScheme 𝕜 V k :=
  grassmannianToSpecHom E ⟨⊥, Ideal.isPrime_bot⟩

/-- Definitional expansion of `grassmannianToSchemePoint`. -/
theorem grassmannianToSchemePoint_def (E : Grassmannian 𝕜 k V) :
    grassmannianToSchemePoint E = grassmannianToSpecHom E ⟨⊥, Ideal.isPrime_bot⟩ := (rfl)

end PointsAPI

end GrassmannianPoints

/-- The Zariski topology on `Grassmannian 𝕜 k V`, induced by the canonical closed-point map
`grassmannianToSchemePoint` into the Grassmannian scheme `grassmannianScheme 𝕜 V k`. -/
@[instance_reducible]
noncomputable def grassmannianZariskiTopology (𝕜 : Type u) [Field 𝕜] (V : Type u) [AddCommGroup V]
    [Module 𝕜 V] [Module.Finite 𝕜 V] (k : ℕ) : TopologicalSpace (Grassmannian 𝕜 k V) :=
  TopologicalSpace.induced (grassmannianToSchemePoint (𝕜 := 𝕜) (V := V) (k := k)) inferInstance

section GrassmannianPoints

variable {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]

section PointsAPI

variable [Module.Finite 𝕜 V] {k : ℕ}

/-- The Zariski closure of a subset `S ⊆ Gr(k, V)` with respect to `grassmannianZariskiTopology`. -/
noncomputable def zariskiClosure (S : Set (Grassmannian 𝕜 k V)) : Set (Grassmannian 𝕜 k V) :=
  @closure (Grassmannian 𝕜 k V) (grassmannianZariskiTopology 𝕜 V k) S

/-- Definitional expansion of `zariskiClosure`. -/
theorem zariskiClosure_def (S : Set (Grassmannian 𝕜 k V)) :
    zariskiClosure S = @closure (Grassmannian 𝕜 k V) (grassmannianZariskiTopology 𝕜 V k) S := (rfl)

/-- `grassmannianToSchemePoint` is continuous with respect to `grassmannianZariskiTopology`. -/
theorem continuous_grassmannianToSchemePoint :
    @Continuous (Grassmannian 𝕜 k V) (grassmannianScheme 𝕜 V k)
      (grassmannianZariskiTopology 𝕜 V k) inferInstance
      (grassmannianToSchemePoint (𝕜 := 𝕜) (V := V) (k := k)) :=
  continuous_induced_dom

private theorem grassmannianToSchemePoint_mem_support_iff
    {J : (grassmannianScheme 𝕜 V k).IdealSheafData} (E : Grassmannian 𝕜 k V) :
    grassmannianToSchemePoint E ∈ (J.support : Set (grassmannianScheme 𝕜 V k)) ↔
      J ≤ (grassmannianToSpecHom E).ker := by
  have huniq : ∀ p : Spec (.of 𝕜), p = ⟨⊥, Ideal.isPrime_bot⟩ := fun p ↦
    PrimeSpectrum.ext (@Ideal.eq_bot_of_prime 𝕜 _ p.asIdeal p.isPrime)
  constructor
  · intro hmem
    rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff]
    have hsup : (J.comap (grassmannianToSpecHom E)).support = ⊤ := by
      ext p
      simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_top,
        Set.mem_univ, iff_true]
      change grassmannianToSpecHom E p ∈ (J.support : Set (grassmannianScheme 𝕜 V k))
      rw [huniq p]
      exact hmem
    have hne : J.comap (grassmannianToSpecHom E) ≠ ⊤ := by
      intro htop
      have hempty : ((⊤ : (Spec (.of 𝕜)).IdealSheafData).support : Set (Spec (.of 𝕜))) = ∅ := by
        simp
      have : (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of 𝕜)) ∈ (∅ : Set (Spec (.of 𝕜))) := by
        rw [← hempty, ← htop, hsup]; trivial
      exact this
    have : IsField Γ(Spec (.of 𝕜), ⊤) :=
      (Scheme.ΓSpecIso (.of 𝕜)).commRingCatIsoToRingEquiv.toMulEquiv.isField
        (Field.toIsField 𝕜)
    let := this.toField
    let eAff := Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of 𝕜))
    cases Ideal.eq_bot_or_top (eAff (J.comap (grassmannianToSpecHom E))) with
    | inl hbot =>
      exact eAff.injective (hbot.trans (map_bot eAff).symm)
    | inr htop =>
      exact False.elim (hne (eAff.injective (htop.trans (map_top eAff).symm)))
  · intro hle
    have hrange :
        Set.range (grassmannianToSpecHom E) ⊆ (J.support : Set (grassmannianScheme 𝕜 V k)) := by
      calc
        Set.range (grassmannianToSpecHom E) ⊆
            ((grassmannianToSpecHom E).ker.support : Set (grassmannianScheme 𝕜 V k)) := by
          rw [← Scheme.IdealSheafData.range_subschemeι]
          rintro _ ⟨p, rfl⟩
          refine ⟨(grassmannianToSpecHom E).toImage p, ?_⟩
          have hcomp := congrArg (fun f : Spec (.of 𝕜) ⟶ grassmannianScheme 𝕜 V k ↦ f.base p)
            (grassmannianToSpecHom E).toImage_imageι
          exact hcomp
        _ ⊆ (J.support : Set (grassmannianScheme 𝕜 V k)) :=
          Scheme.IdealSheafData.support_antitone hle
    exact hrange ⟨⟨⊥, Ideal.isPrime_bot⟩, rfl⟩

/-- `grassmannianToSchemePoint E` belongs to the support of
`schemeSubmoduleVanishingLocus k W.dualAnnihilator` if and only if `E.submodule ≤ W`. -/
theorem grassmannianToSchemePoint_mem_support_schemeSubmoduleVanishingLocus_iff
    (W : Submodule 𝕜 V) (E : Grassmannian 𝕜 k V) :
    grassmannianToSchemePoint E ∈
        ((Module.Grassmannian.schemeSubmoduleVanishingLocus k W.dualAnnihilator).support :
          Set (grassmannianScheme 𝕜 V k)) ↔
      E.submodule ≤ W := by
  rw [grassmannianToSchemePoint_mem_support_iff, grassmannianToSpecHom_def,
    Module.Grassmannian.schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff,
    Module.Grassmannian.submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem]
  simp only [mem_toSubmodule_grassmannianToModule_iff, TensorProduct.lid_tmul, one_smul]
  change W.dualAnnihilator ≤ E.submodule.dualAnnihilator ↔ E.submodule ≤ W
  exact Subspace.dualAnnihilator_le_dualAnnihilator_iff

/-- **Closedness of `Gr(k, W) ⊆ Gr(k, V)`**: for every subspace `W ≤ V`, `subGrassmannian W k` is
closed in the Zariski topology `grassmannianZariskiTopology 𝕜 V k` on `Grassmannian 𝕜 k V`. -/
theorem isClosed_subGrassmannian (W : Submodule 𝕜 V) (k : ℕ) :
    @IsClosed (Grassmannian 𝕜 k V) (grassmannianZariskiTopology 𝕜 V k) (subGrassmannian W k) := by
  let := grassmannianZariskiTopology 𝕜 V k
  have heq : subGrassmannian W k =
      grassmannianToSchemePoint ⁻¹'
        ((Module.Grassmannian.schemeSubmoduleVanishingLocus k W.dualAnnihilator).support :
          Set (grassmannianScheme 𝕜 V k)) := by
    ext E
    exact (grassmannianToSchemePoint_mem_support_schemeSubmoduleVanishingLocus_iff W E).symm
  rw [heq]
  have hcl : IsClosed
      ((Module.Grassmannian.schemeSubmoduleVanishingLocus k W.dualAnnihilator).support :
        Set (grassmannianScheme 𝕜 V k)) :=
    (Module.Grassmannian.schemeSubmoduleVanishingLocus k W.dualAnnihilator).support.isClosed
  exact hcl.preimage continuous_grassmannianToSchemePoint

/-- The Zariski closure of `subGrassmannian W k` equals `subGrassmannian W k`. -/
@[simp]
theorem zariskiClosure_subGrassmannian (W : Submodule 𝕜 V) (k : ℕ) :
    zariskiClosure (subGrassmannian W k) = subGrassmannian W k :=
  let := grassmannianZariskiTopology 𝕜 V k
  (isClosed_subGrassmannian W k).closure_eq

end PointsAPI

end GrassmannianPoints

/-! ### 3. Linear span `⟨R⟩` of a closed subscheme `R ⊂ ℙ V` -/

section LinearSpan

variable {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]

/-- The subspace of linear forms `φ ∈ V^*` vanishing scheme-theoretically on the closed subscheme
cut out by `I : (projSpace 𝕜 V).IdealSheafData`. -/
noncomputable def vanishingLinearForms (I : (projSpace 𝕜 V).IdealSheafData) :
    Submodule 𝕜 (Module.Dual 𝕜 V) where
  carrier := {φ | Module.Grassmannian.schemeSubmoduleVanishingLocus 1
    (Submodule.span 𝕜 ({φ} : Set (Module.Dual 𝕜 V))) ≤ I}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, Submodule.span_zero_singleton,
      Module.Grassmannian.schemeSubmoduleVanishingLocus_bot]
    exact bot_le
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    have hspan : Submodule.span 𝕜 ({φ₁ + φ₂} : Set (Module.Dual 𝕜 V)) ≤
        Submodule.span 𝕜 {φ₁} ⊔ Submodule.span 𝕜 {φ₂} := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self φ₁))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self φ₂))
    refine (Module.Grassmannian.schemeSubmoduleVanishingLocus_mono hspan).trans ?_
    rw [Module.Grassmannian.schemeSubmoduleVanishingLocus_sup]
    exact sup_le h₁ h₂
  smul_mem' c {φ} hφ := by
    have hspan : Submodule.span 𝕜 ({c • φ} : Set (Module.Dual 𝕜 V)) ≤ Submodule.span 𝕜 {φ} := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self φ)
    exact (Module.Grassmannian.schemeSubmoduleVanishingLocus_mono hspan).trans hφ

/-- Membership characterization of `vanishingLinearForms I`. -/
@[simp]
theorem mem_vanishingLinearForms_iff (I : (projSpace 𝕜 V).IdealSheafData)
    (φ : Module.Dual 𝕜 V) :
    φ ∈ vanishingLinearForms I ↔
      Module.Grassmannian.schemeSubmoduleVanishingLocus 1
        (Submodule.span 𝕜 ({φ} : Set (Module.Dual 𝕜 V))) ≤ I := Iff.rfl

/-- `vanishingLinearForms` is monotone in the ideal sheaf `I`. -/
theorem vanishingLinearForms_mono {I J : (projSpace 𝕜 V).IdealSheafData} (h : I ≤ J) :
    vanishingLinearForms I ≤ vanishingLinearForms J :=
  fun _ hφ ↦ hφ.trans h

/-- `vanishingLinearForms` sends infima of ideal sheaves (scheme-theoretic unions) to intersections
of linear form spaces. -/
@[simp]
theorem vanishingLinearForms_inf (I J : (projSpace 𝕜 V).IdealSheafData) :
    vanishingLinearForms (I ⊓ J) = vanishingLinearForms I ⊓ vanishingLinearForms J := by
  ext φ
  simp only [mem_vanishingLinearForms_iff, Submodule.mem_inf]
  exact le_inf_iff

/-- The linear forms vanishing on the empty subscheme `V(⊤)` are all of `V^*`. -/
@[simp]
theorem vanishingLinearForms_top :
    vanishingLinearForms (⊤ : (projSpace 𝕜 V).IdealSheafData) = ⊤ := by
  ext φ
  simp only [mem_vanishingLinearForms_iff, Submodule.mem_top, iff_true]
  exact le_top

/-- The **linear span** `⟨V(I)⟩ ≤ V` of a closed subscheme `V(I) ⊂ ℙ V`, defined as the dual
coannihilator of `vanishingLinearForms I`. -/
noncomputable def linearSpan (I : (projSpace 𝕜 V).IdealSheafData) : Submodule 𝕜 V :=
  (vanishingLinearForms I).dualCoannihilator

/-- Definitional expansion of `linearSpan`. -/
theorem linearSpan_def (I : (projSpace 𝕜 V).IdealSheafData) :
    linearSpan I = (vanishingLinearForms I).dualCoannihilator := (rfl)

/-- For finite-dimensional `V`, the vanishing ideal sheaf of `vanishingLinearForms I` is contained
in `I`. -/
theorem schemeSubmoduleVanishingLocus_vanishingLinearForms_le [Module.Finite 𝕜 V]
    (I : (projSpace 𝕜 V).IdealSheafData) :
    Module.Grassmannian.schemeSubmoduleVanishingLocus 1 (vanishingLinearForms I) ≤ I := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝕜) (M := vanishingLinearForms I)
  have hgen : vanishingLinearForms I =
      s.sup (fun φ : vanishingLinearForms I ↦
        Submodule.span 𝕜 ({φ.1} : Set (Module.Dual 𝕜 V))) := by
    apply le_antisymm
    · intro x hx
      have hx' : (⟨x, hx⟩ : vanishingLinearForms I) ∈ Submodule.span 𝕜 (s : Set _) := by
        rw [hs]; trivial
      have hmap := Submodule.mem_map_of_mem (f := (vanishingLinearForms I).subtype) hx'
      rw [Submodule.map_span] at hmap
      refine Submodule.span_le.2 (fun y hy ↦ ?_) hmap
      rcases hy with ⟨φ, hφs, rfl⟩
      exact Finset.le_sup (f := fun ψ : vanishingLinearForms I ↦
        Submodule.span 𝕜 ({ψ.1} : Set (Module.Dual 𝕜 V))) hφs
        (Submodule.mem_span_singleton_self φ.1)
    · refine Finset.sup_le fun φ _ ↦ ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact φ.2
  rw [hgen]
  clear hs hgen
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Module.Grassmannian.schemeSubmoduleVanishingLocus_bot]
    exact bot_le
  | insert a t _ ih =>
    rw [Finset.sup_insert, Module.Grassmannian.schemeSubmoduleVanishingLocus_sup]
    exact sup_le a.2 ih

/-- **Universal property of linear span**: `⟨V(I)⟩ ≤ W` if and only if `V(I) ⊆ ℙ W` as a closed
subscheme of `ℙ V` (i.e. `schemeSubmoduleVanishingLocus 1 W.dualAnnihilator ≤ I`). -/
theorem linearSpan_le_iff [Module.Finite 𝕜 V] (I : (projSpace 𝕜 V).IdealSheafData)
    (W : Submodule 𝕜 V) :
    linearSpan I ≤ W ↔
      Module.Grassmannian.schemeSubmoduleVanishingLocus 1 W.dualAnnihilator ≤ I := by
  constructor
  · intro hle
    have hdual : W.dualAnnihilator ≤ vanishingLinearForms I := by
      have h1 : W.dualAnnihilator ≤ (linearSpan I).dualAnnihilator :=
        Subspace.dualAnnihilator_le_dualAnnihilator_iff.2 hle
      rwa [linearSpan_def, Subspace.dualCoannihilator_dualAnnihilator_eq] at h1
    exact (Module.Grassmannian.schemeSubmoduleVanishingLocus_mono hdual).trans
      (schemeSubmoduleVanishingLocus_vanishingLinearForms_le I)
  · intro hle
    have hdual : W.dualAnnihilator ≤ vanishingLinearForms I := fun φ hφ ↦ by
      have hspan : Submodule.span 𝕜 ({φ} : Set (Module.Dual 𝕜 V)) ≤ W.dualAnnihilator :=
        (Submodule.span_singleton_le_iff_mem φ W.dualAnnihilator).2 hφ
      exact (Module.Grassmannian.schemeSubmoduleVanishingLocus_mono hspan).trans hle
    rw [linearSpan_def, ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W)]
    exact Submodule.dualCoannihilator_anti hdual

/-- Larger ideal sheaves (smaller closed subschemes) have smaller linear spans. -/
theorem linearSpan_antitone {I J : (projSpace 𝕜 V).IdealSheafData} (h : I ≤ J) :
    linearSpan J ≤ linearSpan I :=
  Submodule.dualCoannihilator_anti (vanishingLinearForms_mono h)

/-- The linear span of a scheme-theoretic union `V(I ⊓ J) = V(I) ∪ V(J)` is the sum
`⟨V(I)⟩ + ⟨V(J)⟩` of linear spans. -/
@[simp]
theorem linearSpan_inf [Module.Finite 𝕜 V] (I J : (projSpace 𝕜 V).IdealSheafData) :
    linearSpan (I ⊓ J) = linearSpan I ⊔ linearSpan J := by
  rw [linearSpan_def, vanishingLinearForms_inf, Subspace.dualCoannihilator_inf,
    linearSpan_def, linearSpan_def]

/-- The empty subscheme `V(⊤) ⊂ ℙ V` has linear span `⊥`. -/
@[simp]
theorem linearSpan_top : linearSpan (⊤ : (projSpace 𝕜 V).IdealSheafData) = ⊥ := by
  rw [linearSpan_def, vanishingLinearForms_top, Submodule.dualCoannihilator_top]

/-- The linear span of the projective subspace `ℙ W ⊂ ℙ V` equals `W`. -/
@[simp]
theorem linearSpan_schemeSubmoduleVanishingLocus [Module.Finite 𝕜 V] (W : Submodule 𝕜 V) :
    linearSpan (Module.Grassmannian.schemeSubmoduleVanishingLocus 1 W.dualAnnihilator) = W := by
  apply le_antisymm
  · exact (linearSpan_le_iff _ W).2 le_rfl
  · intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    rw [linearSpan_def, Submodule.mem_dualCoannihilator]
    intro φ hφ
    rw [mem_vanishingLinearForms_iff] at hφ
    let E : Grassmannian 𝕜 1 V :=
      ⟨Submodule.span 𝕜 {v}, inferInstance, finrank_span_singleton hv0⟩
    have hEW : E.submodule ≤ W := (Submodule.span_singleton_le_iff_mem v W).2 hv
    have hE1 : Module.Grassmannian.schemeSubmoduleVanishingLocus 1 W.dualAnnihilator ≤
        (grassmannianToSpecHom E).ker := by
      rw [← grassmannianToSchemePoint_mem_support_iff]
      exact (grassmannianToSchemePoint_mem_support_schemeSubmoduleVanishingLocus_iff W E).2 hEW
    have hEφ : Module.Grassmannian.schemeSubmoduleVanishingLocus 1
        (Submodule.span 𝕜 ({φ} : Set (Module.Dual 𝕜 V))) ≤ (grassmannianToSpecHom E).ker :=
      hφ.trans hE1
    rw [grassmannianToSpecHom_def,
      Module.Grassmannian.schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff,
      Module.Grassmannian.submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem] at hEφ
    have hmem := hEφ φ (Submodule.mem_span_singleton_self φ)
    rw [mem_toSubmodule_grassmannianToModule_iff, TensorProduct.lid_tmul,
      one_smul, Submodule.mem_dualAnnihilator] at hmem
    exact hmem v (Submodule.mem_span_singleton_self v)

/-- The entire projective space `ℙ V` has linear span `⊤`. -/
@[simp]
theorem linearSpan_bot [Module.Finite 𝕜 V] :
    linearSpan (⊥ : (projSpace 𝕜 V).IdealSheafData) = ⊤ := by
  have h : (⊥ : (projSpace 𝕜 V).IdealSheafData) =
      Module.Grassmannian.schemeSubmoduleVanishingLocus 1 (⊤ : Submodule 𝕜 V).dualAnnihilator := by
    rw [Submodule.dualAnnihilator_top, Module.Grassmannian.schemeSubmoduleVanishingLocus_bot]
  rw [h, linearSpan_schemeSubmoduleVanishingLocus]

end LinearSpan

/-! ### 4. Local socle, Gorenstein equivalence, scheme degree, and socle dimension -/

section SocleAndDegree

variable (𝕜 : Type u) [Field 𝕜]

/-- The **socle** `𝔰 = {a ∈ A | a · 𝔪 = 0}` of a local `𝕜`-algebra `A`, viewed as a `𝕜`-vector
space (`Ideal.socle` restricted to `𝕜`). -/
def localSocle (A : Type v) [CommRing A] [Algebra 𝕜 A] [IsLocalRing A] : Submodule 𝕜 A :=
  ((IsLocalRing.maximalIdeal A).socle A).restrictScalars 𝕜

/-- Definitional expansion of `localSocle`. -/
theorem localSocle_def (A : Type v) [CommRing A] [Algebra 𝕜 A] [IsLocalRing A] :
    localSocle 𝕜 A = ((IsLocalRing.maximalIdeal A).socle A).restrictScalars 𝕜 := (rfl)

/-- Membership in `localSocle 𝕜 A`: `a ∈ 𝔰` iff `m * a = 0` for every `m ∈ 𝔪`. -/
@[simp]
theorem mem_localSocle_iff {A : Type v} [CommRing A] [Algebra 𝕜 A] [IsLocalRing A] {a : A} :
    a ∈ localSocle 𝕜 A ↔ ∀ m ∈ IsLocalRing.maximalIdeal A, m * a = 0 := by
  change a ∈ (IsLocalRing.maximalIdeal A).socle A ↔ _
  rw [Ideal.mem_socle_iff]
  simp only [smul_eq_mul]

/-- The **socle dimension** `dim_𝕜 𝔰` of a local `𝕜`-algebra `A`. -/
noncomputable def localSocleDim (A : Type v) [CommRing A] [Algebra 𝕜 A] [IsLocalRing A] : ℕ :=
  Module.finrank 𝕜 (localSocle 𝕜 A)

/-- Definitional expansion of `localSocleDim`. -/
theorem localSocleDim_def (A : Type v) [CommRing A] [Algebra 𝕜 A] [IsLocalRing A] :
    localSocleDim 𝕜 A = Module.finrank 𝕜 (localSocle 𝕜 A) := (rfl)

/-- Socle dimension is invariant under `𝕜`-algebra isomorphisms. -/
theorem localSocleDim_eq_of_algEquiv {A B : Type*} [CommRing A] [Algebra 𝕜 A] [IsLocalRing A]
    [CommRing B] [Algebra 𝕜 B] [IsLocalRing B] (e : A ≃ₐ[𝕜] B) :
    localSocleDim 𝕜 A = localSocleDim 𝕜 B := by
  rw [localSocleDim_def, localSocleDim_def]
  have hmap : (localSocle 𝕜 A).map e.toLinearMap = localSocle 𝕜 B := by
    ext b
    simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply, mem_localSocle_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩ m hm
      have hm' : e.symm m ∈ IsLocalRing.maximalIdeal A :=
        (RingEquiv.mem_maximalIdeal_iff e.symm.toRingEquiv).2 hm
      have h0 := congrArg e (ha (e.symm m) hm')
      simpa using h0
    · intro hb
      refine ⟨e.symm b, fun m hm ↦ ?_, e.apply_symm_apply b⟩
      have hm' : e m ∈ IsLocalRing.maximalIdeal B :=
        (RingEquiv.mem_maximalIdeal_iff e.toRingEquiv).2 hm
      exact e.injective (by simpa using hb (e m) hm')
  have eSoc : localSocle 𝕜 A ≃ₗ[𝕜] localSocle 𝕜 B :=
    (e.toLinearEquiv.submoduleMap (localSocle 𝕜 A)).trans (LinearEquiv.ofEq _ _ hmap)
  exact eSoc.finrank_eq

/-- For a finite local `𝕜`-algebra `A` over an algebraically closed field `𝕜`, the residue map
`𝕜 → A ⧸ 𝔪` is bijective, so every `a ∈ A` decomposes as `algebraMap 𝕜 A c + m` with `m ∈ 𝔪`. -/
theorem exists_algebraMap_add_mem_maximalIdeal [IsAlgClosed 𝕜] {A : Type*} [CommRing A]
    [Algebra 𝕜 A] [Module.Finite 𝕜 A] [IsLocalRing A] (a : A) :
    ∃ c : 𝕜, a - algebraMap 𝕜 A c ∈ IsLocalRing.maximalIdeal A := by
  let : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
  have : Module.Finite 𝕜 (A ⧸ IsLocalRing.maximalIdeal A) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ 𝕜 (IsLocalRing.maximalIdeal A)).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.IsIntegral 𝕜 (A ⧸ IsLocalRing.maximalIdeal A) :=
    Algebra.IsIntegral.of_finite 𝕜 _
  have hsurj : Function.Surjective (algebraMap 𝕜 (A ⧸ IsLocalRing.maximalIdeal A)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := 𝕜)).2
  obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) a)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  have hmk : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (algebraMap 𝕜 A c) =
      algebraMap 𝕜 (A ⧸ IsLocalRing.maximalIdeal A) c := rfl
  rw [hmk, hc, sub_self]

/-- Over an algebraically closed field `𝕜`, every `𝕜`-subspace of the socle of a finite local
`𝕜`-algebra `A` is an `A`-ideal (i.e. an `A`-submodule of `A`). -/
theorem smul_mem_of_le_localSocle [IsAlgClosed 𝕜] {A : Type*} [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] [IsLocalRing A] {L : Submodule 𝕜 A} (hL : L ≤ localSocle 𝕜 A)
    (a : A) {x : A} (hx : x ∈ L) : a * x ∈ L := by
  obtain ⟨c, hc⟩ := exists_algebraMap_add_mem_maximalIdeal 𝕜 a
  have hmx : (a - algebraMap 𝕜 A c) * x = 0 := (mem_localSocle_iff 𝕜).1 (hL hx) _ hc
  have hax : a * x = c • x := by
    rw [Algebra.smul_def]
    exact sub_eq_zero.1 (by rw [← sub_mul]; exact hmx)
  rw [hax]
  exact L.smul_mem c hx

/-- Over an algebraically closed field `𝕜`, a finite local `𝕜`-algebra `A` has socle dimension at
most `1` if and only if it is Gorenstein (`IsLocalRing.IsGorensteinArtin A`). -/
theorem localSocleDim_le_one_iff_isGorensteinArtin [IsAlgClosed 𝕜] {A : Type*} [CommRing A]
    [Algebra 𝕜 A] [Module.Finite 𝕜 A] [IsLocalRing A] :
    localSocleDim 𝕜 A ≤ 1 ↔ IsLocalRing.IsGorensteinArtin A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite 𝕜 A
  have hsub : ∀ S : Submodule 𝕜 (localSocle 𝕜 A),
      ∃ T : Submodule A ((IsLocalRing.maximalIdeal A).socle A),
        T.restrictScalars 𝕜 = S := fun S ↦ by
    refine ⟨{
      carrier := S.carrier
      add_mem' := S.add_mem'
      zero_mem' := S.zero_mem'
      smul_mem' := fun a ⟨x, hx⟩ hxS ↦ by
        obtain ⟨c, hc⟩ := exists_algebraMap_add_mem_maximalIdeal 𝕜 a
        have hmx : (a - algebraMap 𝕜 A c) * x = 0 := (mem_localSocle_iff 𝕜).1 hx _ hc
        have hax : a • (⟨x, hx⟩ : (IsLocalRing.maximalIdeal A).socle A) = c • ⟨x, hx⟩ := by
          ext1
          change a * x = c • x
          rw [Algebra.smul_def]
          exact sub_eq_zero.1 (by rw [← sub_mul]; exact hmx)
        rw [hax]
        exact S.smul_mem c hxS }, rfl⟩
  let e : Submodule A ((IsLocalRing.maximalIdeal A).socle A) ≃o Submodule 𝕜 (localSocle 𝕜 A) := {
    toFun := fun T ↦ T.restrictScalars 𝕜
    invFun := fun S ↦ (hsub S).choose
    left_inv := fun T ↦ by
      ext x
      have h := (hsub (T.restrictScalars 𝕜)).choose_spec
      exact iff_of_eq (congrArg (fun U : Submodule 𝕜 (localSocle 𝕜 A) ↦ x ∈ U) h)
    right_inv := fun S ↦ (hsub S).choose_spec
    map_rel_iff' := Iff.rfl }
  have hlen : Module.length A ((IsLocalRing.maximalIdeal A).socle A) =
      (localSocleDim 𝕜 A : ℕ∞) := by
    apply WithBot.coe_injective
    rw [Module.coe_length, Order.krullDim_eq_of_orderIso e, ← Module.coe_length,
      Module.length_eq_finrank, localSocleDim_def]
  have hpos : 1 ≤ Module.length A ((IsLocalRing.maximalIdeal A).socle A) :=
    Ideal.one_le_length_socle_maximalIdeal_of_isArtinian
  rw [IsLocalRing.isGorensteinArtin_iff, hlen]
  rw [hlen] at hpos
  norm_cast at hpos ⊢
  omega

/-- The `𝕜`-algebra structure on global sections `Γ(R, ⊤)` induced by `f : R ⟶ Spec 𝕜`. -/
@[expose, instance_reducible]
noncomputable def schemeGlobalAlgebra {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) :
    Algebra 𝕜 Γ(R, ⊤) :=
  (f.appTop.hom.comp (Scheme.ΓSpecIso (.of 𝕜)).inv.hom).toAlgebra

/-- The `𝕜`-algebra structure on the stalk `𝒪_{R, x}` induced by `f : R ⟶ Spec 𝕜`. -/
@[expose, instance_reducible]
noncomputable def schemeStalkAlgebra {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) (x : R) :
    Algebra 𝕜 (R.presheaf.stalk x) :=
  ((R.presheaf.germ ⊤ x trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of 𝕜)).inv.hom)).toAlgebra

/-- The **degree** `deg R = dim_𝕜 Γ(R, 𝒪_R)` of a scheme `R` over `Spec 𝕜`. -/
noncomputable def schemeDegree {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) : ℕ :=
  let := schemeGlobalAlgebra 𝕜 f
  Module.finrank 𝕜 Γ(R, ⊤)

/-- Definitional expansion of `schemeDegree`. -/
theorem schemeDegree_def {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) :
    schemeDegree 𝕜 f = @Module.finrank 𝕜 Γ(R, ⊤) _ _ (schemeGlobalAlgebra 𝕜 f).toModule := (rfl)

/-- For an affine scheme `Spec A` over `Spec 𝕜`, `schemeDegree` equals `Module.finrank 𝕜 A`. -/
@[simp]
theorem schemeDegree_specMap (A : Type u) [CommRing A] [Algebra 𝕜 A] :
    schemeDegree 𝕜 (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A))) = Module.finrank 𝕜 A := by
  rw [schemeDegree_def]
  let := schemeGlobalAlgebra 𝕜 (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A)))
  have he : A ≃ₐ[𝕜] Γ(Spec (.of A), ⊤) :=
    { (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv with
      commutes' := fun c ↦ by
        change (Scheme.ΓSpecIso (.of A)).inv.hom (algebraMap 𝕜 A c) =
          ((Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A))).appTop.hom.comp
            (Scheme.ΓSpecIso (.of 𝕜)).inv.hom) c
        have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap 𝕜 A))
        exact congrArg (fun g : CommRingCat.of 𝕜 ⟶ Γ(Spec (.of A), ⊤) ↦ g.hom c) hnat }
  exact he.toLinearEquiv.finrank_eq.symm

/-- `schemeDegree` is invariant under precomposition with scheme isomorphisms. -/
theorem schemeDegree_comp_of_isIso {R' R : Scheme.{u}} (e : R' ⟶ R) [IsIso e]
    (f : R ⟶ Spec (.of 𝕜)) :
    schemeDegree 𝕜 (e ≫ f) = schemeDegree 𝕜 f := by
  rw [schemeDegree_def, schemeDegree_def]
  let := schemeGlobalAlgebra 𝕜 f
  let := schemeGlobalAlgebra 𝕜 (e ≫ f)
  let eTop : Γ(R, ⊤) ≅ Γ(R', ⊤) :=
    { hom := e.appTop
      inv := (inv e).appTop
      hom_inv_id := by
        rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by
        rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop] }
  have he : Γ(R, ⊤) ≃ₐ[𝕜] Γ(R', ⊤) :=
    { eTop.commRingCatIsoToRingEquiv with
      commutes' := fun c ↦ by
        change e.appTop.hom (f.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c)) =
          (e ≫ f).appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c)
        rw [Scheme.Hom.comp_appTop]
        rfl }
  exact he.toLinearEquiv.finrank_eq.symm

/-- If `f : R ⟶ Spec 𝕜` is finite, then `Γ(R, ⊤)` is finite-dimensional over `𝕜`. -/
theorem finite_globalSections_of_isFinite {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) [IsFinite f] :
    @Module.Finite 𝕜 Γ(R, ⊤) _ _ (schemeGlobalAlgebra 𝕜 f).toModule := by
  let := schemeGlobalAlgebra 𝕜 f
  have hfin : (f.appTop).hom.Finite := f.finite_app ⊤ (isAffineOpen_top (Spec (.of 𝕜)))
  have hiso : ((Scheme.ΓSpecIso (.of 𝕜)).inv).hom.Finite :=
    RingHom.Finite.of_surjective _
      (Scheme.ΓSpecIso (.of 𝕜)).symm.commRingCatIsoToRingEquiv.surjective
  have hcomp : (f.appTop.hom.comp (Scheme.ΓSpecIso (.of 𝕜)).inv.hom).Finite :=
    RingHom.Finite.comp hfin hiso
  exact (RingHom.finite_algebraMap).1 hcomp

/-- A scheme `R` over `Spec 𝕜` has **socle dimension at most `l`** (`socdim R ≤ l`) if every stalk
`𝒪_{R, x}` has `localSocleDim 𝕜 (𝒪_{R, x}) ≤ l`. -/
def HasSocleDimLE {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) (l : ℕ) : Prop :=
  ∀ x : R,
    let := schemeStalkAlgebra 𝕜 f x
    localSocleDim 𝕜 (R.presheaf.stalk x) ≤ l

/-- Definitional expansion of `HasSocleDimLE`. -/
theorem hasSocleDimLE_iff {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) (l : ℕ) :
    HasSocleDimLE 𝕜 f l ↔
      ∀ x : R,
        @localSocleDim 𝕜 _ (R.presheaf.stalk x) _ (schemeStalkAlgebra 𝕜 f x) _ ≤ l := Iff.rfl

/-- `HasSocleDimLE` is invariant under precomposition with scheme isomorphisms. -/
theorem hasSocleDimLE_comp_of_isIso {R' R : Scheme.{u}} (e : R' ⟶ R) [IsIso e]
    (f : R ⟶ Spec (.of 𝕜)) (l : ℕ) :
    HasSocleDimLE 𝕜 (e ≫ f) l ↔ HasSocleDimLE 𝕜 f l := by
  have hstalkEq (y : R') :
      @localSocleDim 𝕜 _ (R.presheaf.stalk (e y)) _ (schemeStalkAlgebra 𝕜 f (e y)) _ =
        @localSocleDim 𝕜 _ (R'.presheaf.stalk y) _ (schemeStalkAlgebra 𝕜 (e ≫ f) y) _ := by
    let := schemeStalkAlgebra 𝕜 f (e y)
    let := schemeStalkAlgebra 𝕜 (e ≫ f) y
    have hst : R.presheaf.stalk (e y) ≃ₐ[𝕜] R'.presheaf.stalk y :=
      { (asIso (e.stalkMap y)).commRingCatIsoToRingEquiv with
        commutes' := fun c ↦ by
          change (e.stalkMap y).hom
              ((R.presheaf.germ ⊤ (e y) trivial).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))) =
            (R'.presheaf.germ ⊤ y trivial).hom
              ((e ≫ f).appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))
          have hgerm : R.presheaf.germ ⊤ (e y) trivial ≫ e.stalkMap y =
              e.appTop ≫ R'.presheaf.germ ⊤ y trivial := by
            simpa [Scheme.Hom.appTop] using e.germ_stalkMap ⊤ y trivial
          have h1 := congrArg (fun g : Γ(R, ⊤) ⟶ R'.presheaf.stalk y ↦
            g.hom (f.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))) hgerm
          simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h1 }
    exact localSocleDim_eq_of_algEquiv 𝕜 hst
  constructor
  · intro h x
    let y : R' := (asIso e).inv x
    have hy : e y = x := congrArg (fun g : R ⟶ R ↦ g x) (asIso e).inv_hom_id
    rw [hasSocleDimLE_iff] at h
    rw [← hy]
    change @localSocleDim 𝕜 _ (R.presheaf.stalk (e y)) _ (schemeStalkAlgebra 𝕜 f (e y)) _ ≤ l
    rw [hstalkEq y]
    exact h y
  · intro h y
    rw [hasSocleDimLE_iff] at h
    change @localSocleDim 𝕜 _ (R'.presheaf.stalk y) _ (schemeStalkAlgebra 𝕜 (e ≫ f) y) _ ≤ l
    rw [← hstalkEq y]
    exact h (e y)

/-- For a finite local `𝕜`-algebra `A`, `Spec A` has socle dimension at most `l` iff
`localSocleDim 𝕜 A ≤ l`. -/
theorem hasSocleDimLE_specMap_local (A : Type u) [CommRing A] [Algebra 𝕜 A]
    [Module.Finite 𝕜 A] [IsLocalRing A] (l : ℕ) :
    HasSocleDimLE 𝕜 (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A))) l ↔
      localSocleDim 𝕜 A ≤ l := by
  have : IsArtinianRing A := IsArtinianRing.of_finite 𝕜 A
  let x₀ : Spec (.of A) := ⟨IsLocalRing.maximalIdeal A,
    (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
  have hpt : ∀ x : Spec (.of A), x = x₀ := fun x ↦
    PrimeSpectrum.ext
      (IsLocalRing.eq_maximalIdeal ((IsArtinianRing.isPrime_iff_isMaximal x.asIdeal).1 x.isPrime))
  have hdim_x₀ :
      @localSocleDim 𝕜 _ ((Spec (.of A)).presheaf.stalk x₀) _
        (schemeStalkAlgebra 𝕜 (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A))) x₀) _ =
        localSocleDim 𝕜 A := by
    let := schemeStalkAlgebra 𝕜 (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A))) x₀
    have hunits : x₀.asIdeal.primeCompl ≤ IsUnit.submonoid A := fun s hs ↦
      IsLocalRing.notMem_maximalIdeal.1 hs
    let eLoc : A ≃ₐ[A] Localization.AtPrime x₀.asIdeal :=
      IsLocalization.atUnits A x₀.asIdeal.primeCompl hunits
    let eIso : CommRingCat.of A ≅ (Spec (.of A)).presheaf.stalk x₀ :=
      eLoc.toRingEquiv.toCommRingCatIso ≪≫ (Spec.stalkIso (.of A) x₀).symm
    have heq_stalk : A ≃ₐ[𝕜] ((Spec (.of A)).presheaf.stalk x₀) :=
      { eIso.commRingCatIsoToRingEquiv with
        commutes' := fun c ↦ by
          change (Spec.stalkIso (.of A) x₀).inv.hom
              (algebraMap A (Localization.AtPrime x₀.asIdeal) (algebraMap 𝕜 A c)) =
            ((Spec (.of A)).presheaf.germ ⊤ x₀ trivial).hom
              ((Spec.map (CommRingCat.ofHom (algebraMap 𝕜 A))).appTop.hom
                ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))
          have h1 := congrArg
            (fun g : CommRingCat.of A ⟶ (Spec (.of A)).presheaf.stalk x₀ ↦
              g.hom (algebraMap 𝕜 A c))
            (Spec.algebraMap_stalkIso_inv (R := .of A) x₀)
          simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
          rw [h1]
          have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap 𝕜 A))
          have h2 := congrArg (fun g : CommRingCat.of 𝕜 ⟶ Γ(Spec (.of A), ⊤) ↦
            ((Spec (.of A)).presheaf.germ ⊤ x₀ trivial).hom (g.hom c)) hnat
          simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using h2 }
    exact (localSocleDim_eq_of_algEquiv 𝕜 heq_stalk).symm
  rw [hasSocleDimLE_iff]
  constructor
  · intro h
    rw [← hdim_x₀]
    exact h x₀
  · intro h x
    rw [hpt x, hdim_x₀]
    exact h

/-- For a finite scheme `f : R ⟶ Spec 𝕜` over an algebraically closed field `𝕜`, `R` has socle
dimension at most `1` if and only if every stalk `𝒪_{R, x}` is Artinian Gorenstein. -/
theorem hasSocleDimLE_one_iff_isGorensteinArtin [IsAlgClosed 𝕜] {R : Scheme.{u}}
    (f : R ⟶ Spec (.of 𝕜)) [IsFinite f] :
    HasSocleDimLE 𝕜 f 1 ↔ ∀ x : R, IsLocalRing.IsGorensteinArtin (R.presheaf.stalk x) := by
  have : IsAffine R := isAffine_of_isAffineHom f
  have hfinTop : @Module.Finite 𝕜 Γ(R, ⊤) _ _ (schemeGlobalAlgebra 𝕜 f).toModule :=
    finite_globalSections_of_isFinite 𝕜 f
  have : IsArtinianRing Γ(R, ⊤) := by
    let := schemeGlobalAlgebra 𝕜 f
    exact IsArtinianRing.of_finite 𝕜 Γ(R, ⊤)
  have hfinStalk (x : R) :
      @Module.Finite 𝕜 (R.presheaf.stalk x) _ _ (schemeStalkAlgebra 𝕜 f x).toModule := by
    let := schemeGlobalAlgebra 𝕜 f
    let := schemeStalkAlgebra 𝕜 f x
    let p : PrimeSpectrum Γ(R, ⊤) := R.isoSpec.hom x
    have : p.asIdeal.IsPrime := p.isPrime
    have hfac : R.presheaf.germ ⊤ x trivial =
        CommRingCat.ofHom (algebraMap Γ(R, ⊤) (Localization.AtPrime p.asIdeal)) ≫
          (Spec.stalkIso Γ(R, ⊤) p).inv ≫ R.isoSpec.hom.stalkMap x := by
      rw [← Category.assoc, Spec.algebraMap_stalkIso_inv (R := Γ(R, ⊤)) p, Category.assoc]
      have hgerm : (Spec Γ(R, ⊤)).presheaf.germ ⊤ p trivial ≫ R.isoSpec.hom.stalkMap x =
          R.isoSpec.hom.appTop ≫ R.presheaf.germ ⊤ x trivial := by
        simpa [Scheme.Hom.appTop] using R.isoSpec.hom.germ_stalkMap ⊤ x trivial
      rw [hgerm, ← Category.assoc]
      have htop : (Scheme.ΓSpecIso Γ(R, ⊤)).inv ≫ R.isoSpec.hom.appTop = 𝟙 Γ(R, ⊤) := by
        change (Scheme.ΓSpecIso Γ(R, ⊤)).inv ≫ R.toSpecΓ.appTop = 𝟙 Γ(R, ⊤)
        rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
      rw [htop]
      exact (Category.id_comp _).symm
    have hsurj : Function.Surjective (R.presheaf.germ ⊤ x trivial).hom := by
      rw [hfac, CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      have h1 : Function.Surjective (algebraMap Γ(R, ⊤) (Localization.AtPrime p.asIdeal)) :=
        IsArtinianRing.localization_surjective p.asIdeal.primeCompl _
      have h2 : Function.Surjective (Spec.stalkIso Γ(R, ⊤) p).inv.hom :=
        (Spec.stalkIso Γ(R, ⊤) p).symm.commRingCatIsoToRingEquiv.surjective
      have h3 : Function.Surjective (R.isoSpec.hom.stalkMap x).hom :=
        (asIso (R.isoSpec.hom.stalkMap x)).commRingCatIsoToRingEquiv.surjective
      exact (h3.comp h2).comp h1
    let gLin : Γ(R, ⊤) →ₗ[𝕜] R.presheaf.stalk x :=
      { toFun := (R.presheaf.germ ⊤ x trivial).hom
        map_add' := map_add _
        map_smul' := fun c a ↦ by
          change (R.presheaf.germ ⊤ x trivial).hom
            ((f.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c)) * a) =
            ((R.presheaf.germ ⊤ x trivial).hom
              (f.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))) *
              (R.presheaf.germ ⊤ x trivial).hom a
          rw [map_mul] }
    exact Module.Finite.of_surjective gLin hsurj
  rw [hasSocleDimLE_iff]
  refine forall_congr' fun x ↦ ?_
  let := schemeStalkAlgebra 𝕜 f x
  have := hfinStalk x
  exact localSocleDim_le_one_iff_isGorensteinArtin 𝕜

end SocleAndDegree

/-! ### 5. Finite subschemes, Grassmann cactus loci `𝔎°_{r,k}(X)`, and varieties `𝔎_{r,k}(X)` -/

section GrassmannCactusDefs

variable {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]
  {X : Scheme.{u}}

/-- The structure morphism `V(I) ⟶ Spec 𝕜` of a closed subscheme `I` of `X` equipped with
`iX : X ⟶ ℙ V`. -/
noncomputable def subschemeToSpec (iX : X ⟶ projSpace 𝕜 V) (I : X.IdealSheafData) :
    I.subscheme ⟶ Spec (.of 𝕜) :=
  I.subschemeι ≫ iX ≫ projSpaceToSpec 𝕜 V

/-- Definitional expansion of `subschemeToSpec`. -/
theorem subschemeToSpec_def (iX : X ⟶ projSpace 𝕜 V) (I : X.IdealSheafData) :
    subschemeToSpec iX I = I.subschemeι ≫ iX ≫ projSpaceToSpec 𝕜 V := (rfl)

/-- A closed subscheme `V(I) ⊆ X` is finite (0-dimensional of finite degree over `𝕜`) if its
structure morphism `V(I) ⟶ Spec 𝕜` is finite. -/
def IsFiniteSubscheme (iX : X ⟶ projSpace 𝕜 V) (I : X.IdealSheafData) : Prop :=
  IsFinite (subschemeToSpec iX I)

/-- Definitional expansion of `IsFiniteSubscheme`. -/
theorem isFiniteSubscheme_iff (iX : X ⟶ projSpace 𝕜 V) (I : X.IdealSheafData) :
    IsFiniteSubscheme iX I ↔ IsFinite (subschemeToSpec iX I) := Iff.rfl

/-- If `iX : X ⟶ ℙ V` is a locally closed immersion and `V(I) ⊆ X` is finite over `𝕜`, then the
composite `V(I) ⟶ ℙ V` is automatically a closed immersion. -/
theorem isClosedImmersion_subschemeι_comp (iX : X ⟶ projSpace 𝕜 V) [IsImmersion iX]
    {I : X.IdealSheafData} (hI : IsFiniteSubscheme iX I) :
    IsClosedImmersion (I.subschemeι ≫ iX) := by
  have hfin : IsFinite (I.subschemeι ≫ iX ≫ projSpaceToSpec 𝕜 V) := hI
  have : IsSeparated (projSpaceToSpec 𝕜 V) :=
    inferInstanceAs (IsSeparated (Module.Grassmannian.toSpec 𝕜 (Module.Dual 𝕜 V) 1))
  have : IsFinite ((I.subschemeι ≫ iX) ≫ projSpaceToSpec 𝕜 V) := by
    simpa only [Category.assoc] using hfin
  have : IsFinite (I.subschemeι ≫ iX) := IsFinite.of_comp _ (projSpaceToSpec 𝕜 V)
  have : IsImmersion (I.subschemeι ≫ iX) := inferInstance
  exact (IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨inferInstance, inferInstance⟩

/-- Any finite subscheme `V(I) ⊆ X` is an Artinian scheme. -/
theorem isArtinianScheme_of_isFiniteSubscheme (iX : X ⟶ projSpace 𝕜 V) {I : X.IdealSheafData}
    (hI : IsFiniteSubscheme iX I) : IsArtinianScheme I.subscheme := by
  have : IsFinite (subschemeToSpec iX I) := hI
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (subschemeToSpec iX I)
  have : IsArtinianRing Γ(I.subscheme, ⊤) := by
    let := schemeGlobalAlgebra 𝕜 (subschemeToSpec iX I)
    have := finite_globalSections_of_isFinite 𝕜 (subschemeToSpec iX I)
    exact IsArtinianRing.of_finite 𝕜 Γ(I.subscheme, ⊤)
  have : IsArtinianScheme (Spec Γ(I.subscheme, ⊤)) := Scheme.isArtinianScheme_Spec.2 inferInstance
  have : IsLocallyArtinian I.subscheme := IsLocallyArtinian.of_isImmersion I.subscheme.isoSpec.hom
  have : CompactSpace I.subscheme :=
    I.subscheme.isoSpec.hom.homeomorph.symm.compactSpace
  exact ⟨⟩

/-- The linear span `⟨V(I)⟩ ≤ V` of a closed subscheme `V(I) ⊆ X` with respect to
`iX : X ⟶ ℙ V`, computed as `linearSpan (I.subschemeι ≫ iX).ker`. -/
noncomputable def subschemeLinearSpan (iX : X ⟶ projSpace 𝕜 V) (I : X.IdealSheafData) :
    Submodule 𝕜 V :=
  linearSpan (I.subschemeι ≫ iX).ker

/-- Definitional expansion of `subschemeLinearSpan`. -/
theorem subschemeLinearSpan_def (iX : X ⟶ projSpace 𝕜 V) (I : X.IdealSheafData) :
    subschemeLinearSpan iX I = linearSpan (I.subschemeι ≫ iX).ker := (rfl)

/-- For `iX = 𝟙 (ℙ V)`, `subschemeLinearSpan (𝟙 _) I = linearSpan I`. -/
@[simp]
theorem subschemeLinearSpan_id (I : (projSpace 𝕜 V).IdealSheafData) :
    subschemeLinearSpan (𝟙 (projSpace 𝕜 V)) I = linearSpan I := by
  rw [subschemeLinearSpan_def, Category.comp_id, Scheme.IdealSheafData.ker_subschemeι]

/-- Larger ideal sheaves on `X` (smaller subschemes) have smaller linear spans in `V`. -/
theorem subschemeLinearSpan_antitone (iX : X ⟶ projSpace 𝕜 V) {I J : X.IdealSheafData}
    (h : I ≤ J) : subschemeLinearSpan iX J ≤ subschemeLinearSpan iX I := by
  rw [subschemeLinearSpan_def, subschemeLinearSpan_def]
  refine linearSpan_antitone ?_
  have hfac : J.subschemeι ≫ iX = Scheme.IdealSheafData.inclusion h ≫ (I.subschemeι ≫ iX) := by
    rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
  rw [hfac]
  exact Scheme.Hom.le_ker_comp _ _

/-- The unclosed **Grassmann cactus locus**
`𝔎°_{r,k}(X) = {E ∈ Gr(k, V) | ∃ R ⊂ X finite, deg R ≤ r, E ⊂ ⟨R⟩}`. -/
def cactusOpen (r k : ℕ) (iX : X ⟶ projSpace 𝕜 V) : Set (Grassmannian 𝕜 k V) :=
  {E | ∃ I : X.IdealSheafData, IsFiniteSubscheme iX I ∧
    schemeDegree 𝕜 (subschemeToSpec iX I) ≤ r ∧ E.submodule ≤ subschemeLinearSpan iX I}

/-- Membership characterization of `cactusOpen r k iX`. -/
@[simp]
theorem mem_cactusOpen_iff (r k : ℕ) (iX : X ⟶ projSpace 𝕜 V) (E : Grassmannian 𝕜 k V) :
    E ∈ cactusOpen r k iX ↔
      ∃ I : X.IdealSheafData, IsFiniteSubscheme iX I ∧
        schemeDegree 𝕜 (subschemeToSpec iX I) ≤ r ∧ E.submodule ≤ subschemeLinearSpan iX I :=
  Iff.rfl

/-- The **Grassmann cactus variety** `𝔎_{r,k}(X) = \overline{𝔎°_{r,k}(X)} ⊆ Gr(k, V)` (Zariski
closure in `Grassmannian 𝕜 k V` with respect to `grassmannianZariskiTopology 𝕜 V k`). -/
noncomputable def cactusVariety [Module.Finite 𝕜 V] (r k : ℕ) (iX : X ⟶ projSpace 𝕜 V) :
    Set (Grassmannian 𝕜 k V) :=
  zariskiClosure (cactusOpen r k iX)

/-- Definitional expansion of `cactusVariety`. -/
theorem cactusVariety_def [Module.Finite 𝕜 V] (r k : ℕ) (iX : X ⟶ projSpace 𝕜 V) :
    cactusVariety r k iX = zariskiClosure (cactusOpen r k iX) := (rfl)

/-- The unclosed **low-socle Grassmann cactus locus**
`{E ∈ Gr(k, V) | ∃ R ⊂ X finite, deg R ≤ r, socdim R ≤ k, E ⊂ ⟨R⟩}`. -/
def cactusOpenSocle (r k : ℕ) (iX : X ⟶ projSpace 𝕜 V) : Set (Grassmannian 𝕜 k V) :=
  {E | ∃ I : X.IdealSheafData, IsFiniteSubscheme iX I ∧
    schemeDegree 𝕜 (subschemeToSpec iX I) ≤ r ∧
    HasSocleDimLE 𝕜 (subschemeToSpec iX I) k ∧
    E.submodule ≤ subschemeLinearSpan iX I}

/-- Membership characterization of `cactusOpenSocle r k iX`. -/
@[simp]
theorem mem_cactusOpenSocle_iff (r k : ℕ) (iX : X ⟶ projSpace 𝕜 V)
    (E : Grassmannian 𝕜 k V) :
    E ∈ cactusOpenSocle r k iX ↔
      ∃ I : X.IdealSheafData, IsFiniteSubscheme iX I ∧
        schemeDegree 𝕜 (subschemeToSpec iX I) ≤ r ∧
        HasSocleDimLE 𝕜 (subschemeToSpec iX I) k ∧
        E.submodule ≤ subschemeLinearSpan iX I :=
  Iff.rfl

/-- The **low-socle Grassmann cactus variety**: the Zariski closure of `cactusOpenSocle r k iX`. -/
noncomputable def cactusVarietySocle [Module.Finite 𝕜 V] (r k : ℕ) (iX : X ⟶ projSpace 𝕜 V) :
    Set (Grassmannian 𝕜 k V) :=
  zariskiClosure (cactusOpenSocle r k iX)

/-- Definitional expansion of `cactusVarietySocle`. -/
theorem cactusVarietySocle_def [Module.Finite 𝕜 V] (r k : ℕ) (iX : X ⟶ projSpace 𝕜 V) :
    cactusVarietySocle r k iX = zariskiClosure (cactusOpenSocle r k iX) := (rfl)

/-- Inclusion `cactusOpenSocle r k iX ⊆ cactusOpen r k iX`. -/
theorem cactusOpenSocle_subset_cactusOpen (r k : ℕ) (iX : X ⟶ projSpace 𝕜 V) :
    cactusOpenSocle r k iX ⊆ cactusOpen r k iX :=
  fun _ ⟨I, hfin, hdeg, _, hspan⟩ ↦ ⟨I, hfin, hdeg, hspan⟩

/-- Inclusion `cactusVarietySocle r k iX ⊆ cactusVariety r k iX`. -/
theorem cactusVarietySocle_subset_cactusVariety [Module.Finite 𝕜 V] (r k : ℕ)
    (iX : X ⟶ projSpace 𝕜 V) :
    cactusVarietySocle r k iX ⊆ cactusVariety r k iX :=
  let := grassmannianZariskiTopology 𝕜 V k
  closure_mono (cactusOpenSocle_subset_cactusOpen r k iX)

end GrassmannCactusDefs

end Papers.arxiv_2507_21586
