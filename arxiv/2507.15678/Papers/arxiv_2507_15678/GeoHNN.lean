module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Mohamed Aboussalah, Abdessalam
   Ed-dib, "GeoHNNs: Geometric Hamiltonian Neural Networks", arXiv:2507.15678 (v1),
   https://arxiv.org/abs/2507.15678. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_15678.Defs
public import Papers.arxiv_2507_15678.ManifoldReduction

import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-!
# Reduced-Order Geometric Hamiltonian Neural Networks

This module formalizes in Lean with standard Lean axioms the Symplectic Manifold Galerkin
reduced-order modeling (SMG-ROM) theory and constrained biorthogonal autoencoder framework of
Aboussalah and Ed-dib, *GeoHNNs: Geometric Hamiltonian Neural Networks* (`arXiv:2507.15678v1`).
SPD inertia geometry and the GeoHNN Hamiltonian model live in
`Papers.arxiv_2507_15678.SPDInertia`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_15678`:
* SMG-ROM: `isSymplectic_mpullback_of_isNondegenerate`, `isSymplectic_mpullback_diffeomorph`,
  `isSymplectomorphism_diffeomorph_mpullback`, `eval₂_mpullback_skew`,
  `flat_mpullback_eq_pullbackTensor02`, `smgFiberMapAt_eq_gmgFiberMapAt`,
  `smgMapOnImage_eq_gmgMapOnImage`, `smgFiberMapAt_comp_mfderiv`, `smgMapOnImage_tangentMap`,
  `smgROMVectorField_eq_hamiltonianVectorField`, `isHamiltonianVectorField_smgROMVectorField`,
  `smgReducedHamiltonian_conserved_along_integralCurve`,
  `not_surjective_symplecticEmbedding_cotangent`, `smgROMVectorField_euclidean_matrix_eq`.
* Autoencoders: `BiorthogonalLayer.le_dim`, `BiorthogonalLayer.encode_decode`,
  `BiorthogonalAutoencoder.le_dim`, `BiorthogonalAutoencoder.encode_decode`,
  `BiorthogonalAutoencoder.isSmoothPointReduction`, `BiorthogonalAutoencoder.isReductionMap_mpg`,
  `BiorthogonalAutoencoder.isSmoothEmbedding_decode`,
  `BiorthogonalAutoencoder.smgROM_isHamiltonianSystem`, `nonlinearReducedGeoHNN_instantiation`.

## Source correspondence

* Section 3.2 of `Project/Sections/methodology.tex` (lines 53--109) and Appendix B of
  `Project/Sections/mathematical_formalism.tex` (lines 397--429).

## Formalization Notes

* Symplectic reduction (`methodology.tex:58--62`, `mathematical_formalism.tex:397--399`): when
  `dim Ȟ < dim H`, `φ` is a symplectic smooth embedding rather than a global symplectomorphism
  (`not_surjective_symplecticEmbedding_cotangent`, `isSymplectic_mpullback_of_isNondegenerate`).
-/

public section

namespace Papers.arxiv_2507_15678

open Bundle Matrix TauCeti
open scoped ContDiff Manifold ENNReal

/-! ### 1. Symplectic Manifold Galerkin ROM & Cotangent Dimension-Gap Counterexample -/
section SymplecticManifoldGalerkin
variable {E_red : Type*} [NormedAddCommGroup E_red] [NormedSpace ℝ E_red]
  {M_red : Type*} [TopologicalSpace M_red] {J : ModelWithCorners ℝ E_red M_red}
  {H_red : Type*} [TopologicalSpace H_red] [ChartedSpace M_red H_red] [IsManifold J ∞ H_red]
  {E_full : Type*} [NormedAddCommGroup E_full] [NormedSpace ℝ E_full]
  {M_full : Type*} [TopologicalSpace M_full] {I : ModelWithCorners ℝ E_full M_full}
  {H_full : Type*} [TopologicalSpace H_full] [ChartedSpace M_full H_full] [IsManifold I ∞ H_full]
  {ω₀ : SmoothTwoForm I H_full} {φ : H_red → H_full} {H : H_full → ℝ}
/-- Nondegenerate pullback `ω̌ := φ* ω₀` along a smooth embedding `φ` yields a symplectic form. -/
theorem isSymplectic_mpullback_of_isNondegenerate (hω : ω₀.IsSymplectic)
    (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (hω_red : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback φ hφ.contMDiff ω₀)) :
    let ω_red : SmoothTwoForm J H_red := SmoothForm.mpullback φ hφ.contMDiff ω₀
    ω_red.IsSymplectic ∧ (∀ x : H_red, Function.Injective (mfderiv J I φ x)) ∧
      ∀ (x : H_red) (v w : TangentSpace J x),
        SmoothBundleForm.eval₂ ω₀ (φ x) (mfderiv J I φ x v) (mfderiv J I φ x w) =
          SmoothBundleForm.eval₂ ω_red x v w := by
  refine ⟨⟨hω.isClosed.mpullback φ hφ.contMDiff, hω_red⟩, fun x u₁ u₂ hu ↦ ?_,
    fun x v w ↦ (SmoothForm.eval₂_mpullback φ hφ.contMDiff ω₀ x v w).symm⟩
  refine sub_eq_zero.mp (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hω_red x
    (u₁ - u₂) fun w ↦ ?_)
  rw [SmoothForm.eval₂_mpullback, map_sub, sub_eq_zero.mpr hu,
    ← SmoothTwoForm.flat_apply, map_zero, zero_apply]
/-- Pullback of a symplectic form along a diffeomorphism `Φ` is symplectic. -/
theorem isSymplectic_mpullback_diffeomorph (Φ : H_red ≃ₘ⟮J, I⟯ H_full) (hω : ω₀.IsSymplectic) :
    SmoothTwoForm.IsSymplectic (SmoothForm.mpullback Φ Φ.contMDiff ω₀) :=
  (Φ.isLocalDiffeomorph.isSymplectic_mpullback_iff Φ.surjective).mpr hω
/-- A diffeomorphism `Φ` is a pointwise linear symplectomorphism onto `(H_full, ω₀)`. -/
theorem isSymplectomorphism_diffeomorph_mpullback (Φ : H_red ≃ₘ⟮J, I⟯ H_full)
    (hω : ω₀.IsSymplectic) (x : H_red) : SymplecticForm.IsSymplectomorphism
      ((isSymplectic_mpullback_diffeomorph Φ hω).isNondegenerate.symplecticFormAt x)
      (hω.isNondegenerate.symplecticFormAt (Φ x))
      (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv := by
  rw [SymplecticForm.isSymplectomorphism_iff_transport_eq]
  exact SmoothTwoForm.IsNondegenerate.symplecticFormAt_transport
    (hσ := (isSymplectic_mpullback_diffeomorph Φ hω).isNondegenerate)
    (hσ₂ := hω.isNondegenerate) Φ rfl x
private lemma flat_mpullback_eq_comp (hφ : ContMDiff J I ∞ φ) (ω₀ : SmoothTwoForm I H_full)
    (h_red : H_red) (u : TangentSpace J h_red) :
    SmoothTwoForm.flat (SmoothForm.mpullback φ hφ ω₀) h_red u =
      (ω₀.flat (φ h_red) (mfderiv J I φ h_red u)).comp (mfderiv J I φ h_red) := by
  ext w; simp only [SmoothTwoForm.flat_apply, ContinuousLinearMap.comp_apply,
    SmoothForm.eval₂_mpullback]
/-- Skew-symmetry of the pulled-back two-form `ω̌ = φ* ω₀` on `H_red`. -/
theorem eval₂_mpullback_skew (hφ : ContMDiff J I ∞ φ) (h_red : H_red)
    (u v : TangentSpace J h_red) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback φ hφ ω₀) h_red u v =
      -SmoothBundleForm.eval₂ (SmoothForm.mpullback φ hφ ω₀) h_red v u := by
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, SmoothBundleForm.eval₂_swap]
/-- The flat `(0, 2)`-tensor of `φ* ω₀` equals `pullbackTensor02 J I φ ω₀.flat`. -/
theorem flat_mpullback_eq_pullbackTensor02 (hφ : ContMDiff J I ∞ φ) :
    SmoothTwoForm.flat (SmoothForm.mpullback φ hφ ω₀) = pullbackTensor02 J I φ ω₀.flat := by
  ext h_red u w
  simp only [SmoothTwoForm.flat_apply, SmoothForm.eval₂_mpullback, pullbackTensor02_apply]
/-- Fiberwise SMG agrees with fiberwise GMG specialized to `τ = ω₀.flat`. -/
theorem smgFiberMapAt_eq_gmgFiberMapAt (hφ : ContMDiff J I ∞ φ) :
    smgFiberMapAt J I φ ω₀ hφ = gmgFiberMapAt J I φ ω₀.flat := by
  rw [smgFiberMapAt_def, gmgFiberMapAt_def, musicalSharp02_def, musicalFlat02_def,
    flat_mpullback_eq_pullbackTensor02 hφ]
/-- The SMG bundle reduction map on `E_{φ(H_red)}` agrees with GMG specialized to `τ = ω₀.flat`. -/
theorem smgMapOnImage_eq_gmgMapOnImage (hinj : Function.Injective φ) (hφ : ContMDiff J I ∞ φ) :
    smgMapOnImage J I hinj ω₀ hφ = gmgMapOnImage J I hinj ω₀.flat := by
  rw [smgMapOnImage_def, gmgMapOnImage_def, smgFiberMapAt_eq_gmgFiberMapAt hφ]
/-- Pointwise tangent projection property `R_SMG|_{φ(ȟ)} ∘ dφ|_{ȟ} = id_{T_{ȟ} H_red}`. -/
theorem smgFiberMapAt_comp_mfderiv [FiniteDimensional ℝ E_red]
    (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (hω_red : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback φ hφ.contMDiff ω₀))
    (h_red : H_red) : (smgFiberMapAt J I φ ω₀ hφ.contMDiff h_red).comp (mfderiv J I φ h_red) =
      ContinuousLinearMap.id ℝ (TangentSpace J h_red) := by
  ext u; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smgFiberMapAt_apply,
    ← flat_mpullback_eq_comp hφ.contMDiff ω₀ h_red u]
  exact ((hω_red.isInvertible_flat h_red).inverse_apply_eq).mpr rfl
/-- Symplectic Manifold Galerkin bundle projection theorem on `ambientImageTangentSubbundle`. -/
theorem smgMapOnImage_tangentMap [FiniteDimensional ℝ E_red]
    (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (hω_red : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback φ hφ.contMDiff ω₀))
    (z_red : TangentBundle J H_red)
    (hz : tangentMap J I φ z_red ∈ ambientImageTangentSubbundle I φ :=
      tangentMap_mem_ambientImageTangentSubbundle J I φ z_red) :
    smgMapOnImage J I hφ.isEmbedding.injective ω₀ hφ.contMDiff
        ⟨tangentMap J I φ z_red, hz⟩ = z_red := by
  rw [smgMapOnImage_eq_gmgMapOnImage hφ.isEmbedding.injective hφ.contMDiff]
  refine gmgMapOnImage_tangentMap J I hφ ?_ z_red hz
  rw [isNondegenerateTensor02_iff, ← flat_mpullback_eq_pullbackTensor02 hφ.contMDiff]
  exact hω_red.isInvertible_flat
/-- The SMG reduced-order vector field coincides with the Hamiltonian vector field of `H ∘ φ`. -/
theorem smgROMVectorField_eq_hamiltonianVectorField
    [FiniteDimensional ℝ E_full] [FiniteDimensional ℝ E_red] (hω : ω₀.IsSymplectic)
    (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (hω_red : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback φ hφ.contMDiff ω₀))
    (hH : ContMDiff I 𝓘(ℝ) ∞ H) :
    smgROMVectorField J I φ ω₀ H hφ.contMDiff = SmoothTwoForm.hamiltonianVectorField
      (SmoothForm.mpullback φ hφ.contMDiff ω₀) (smgReducedHamiltonian φ H) := by
  ext h_red : 1
  apply (hω_red.isInvertible_flat h_red).injective
  rw [smgROMVectorField_apply, (hω_red.isInvertible_flat h_red).self_apply_inverse,
    hω.isNondegenerate.flat_hamiltonianVectorField, hω_red.flat_hamiltonianVectorField,
    smgReducedHamiltonian_def]
  exact (mvfderiv_comp h_red (hH.contMDiffAt.mdifferentiableAt (by simp))
    (hφ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))).symm
/-- Hamilton's equation `ι_{X̌_SMG} ω̌ = dȞ` for the SMG reduced vector field on `H_red`. -/
theorem isHamiltonianVectorField_smgROMVectorField
    [FiniteDimensional ℝ E_full] [FiniteDimensional ℝ E_red] (hω : ω₀.IsSymplectic)
    (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (hω_red : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback φ hφ.contMDiff ω₀))
    (hH : ContMDiff I 𝓘(ℝ) ∞ H) :
    SmoothTwoForm.IsHamiltonianVectorField (SmoothForm.mpullback φ hφ.contMDiff ω₀)
      (smgReducedHamiltonian φ H) (smgROMVectorField J I φ ω₀ H hφ.contMDiff) := by
  rw [smgROMVectorField_eq_hamiltonianVectorField hω hφ hω_red hH]
  exact hω_red.isHamiltonianVectorField_hamiltonianVectorField (smgReducedHamiltonian φ H)
/-- Conservation of `Ȟ = H ∘ φ` along integral curves of `smgROMVectorField`. -/
theorem smgReducedHamiltonian_conserved_along_integralCurve
    [FiniteDimensional ℝ E_full] [FiniteDimensional ℝ E_red] (hω : ω₀.IsSymplectic)
    (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (hω_red : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback φ hφ.contMDiff ω₀))
    (hH : ContMDiff I 𝓘(ℝ) ∞ H) {γ : ℝ → H_red} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (smgROMVectorField J I φ ω₀ H hφ.contMDiff) s) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    smgReducedHamiltonian φ H (γ t) = smgReducedHamiltonian φ H (γ t₀) := by
  refine (isHamiltonianVectorField_smgROMVectorField
    hω hφ hω_red hH).apply_eq_of_isMIntegralCurveOn hs hγ (fun _ _ ↦ ?_) ht₀ ht
  rw [smgReducedHamiltonian_def]
  exact ((hH.comp hφ.contMDiff).contMDiffAt).mdifferentiableAt (by simp)
end SymplecticManifoldGalerkin

section CotangentCounterexample
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "CotE1" => CotangentBundle (𝓡 1) (EuclideanSpace ℝ (Fin 1))
local notation "CotE2" => CotangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))
private noncomputable def cotangentInclBase : E1 →L[ℝ] E2 :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1)
private noncomputable def cotangentProjBase : E2 →L[ℝ] E1 :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1)
private lemma cotangentProjBase_comp_incl (q : E1) :
    cotangentProjBase (cotangentInclBase q) = q := by
  ext i; fin_cases i; simp [cotangentProjBase, cotangentInclBase]
private noncomputable def cotangentSliceEmbed (z : CotE1) : CotE2 :=
  TotalSpace.mk' (E2 →L[ℝ] ℝ) (cotangentInclBase z.proj)
    (z.2 ∘L mfderiv (𝓡 2) (𝓡 1) cotangentProjBase (cotangentInclBase z.proj))
private noncomputable def cotangentSliceFamily (w : CotE2) (q : E1) : E2 :=
  cotangentInclBase q + (w.proj - cotangentInclBase (cotangentProjBase w.proj))
private noncomputable def cotangentSliceRetract (w : CotE2) : CotE1 :=
  TotalSpace.mk' (E1 →L[ℝ] ℝ) (cotangentProjBase w.proj)
    (w.2 ∘L mfderiv (𝓡 1) (𝓡 2) (cotangentSliceFamily w) (cotangentProjBase w.proj))
private lemma contMDiff_cotangentSliceEmbed :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, E1 →L[ℝ] ℝ)) ((𝓡 2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) ∞ cotangentSliceEmbed :=
  CotangentBundle.contMDiff_mk_comp_mfderiv (n := ∞)
    (Ψ := id) (g := fun z ↦ cotangentInclBase z.proj) (f := cotangentProjBase)
    (fun z ↦ (cotangentProjBase_comp_incl z.proj).symm) contMDiff_id
    (cotangentInclBase.contDiff.contMDiff.comp
      (Bundle.contMDiff_proj (fun x : E1 ↦ TangentSpace (𝓡 1) x →L[ℝ] ℝ)))
    cotangentProjBase.contDiff.contMDiff (by simp)
private lemma contMDiff_cotangentSliceRetract : ContMDiff ((𝓡 2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))
    ((𝓡 1).prod 𝓘(ℝ, E1 →L[ℝ] ℝ)) ∞ cotangentSliceRetract := fun _ ↦ by
  let IC2 := (𝓡 2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)
  have hProj : ContMDiff IC2 (𝓡 2) ∞ (Bundle.TotalSpace.proj : CotE2 → E2) :=
    Bundle.contMDiff_proj (fun x : E2 ↦ TangentSpace (𝓡 2) x →L[ℝ] ℝ)
  have hW : ContMDiff (IC2.prod (𝓡 1)) (𝓡 2) ∞ (fun p : CotE2 × E1 ↦ p.1.proj) :=
    hProj.comp contMDiff_fst
  have hFam : ContMDiff (IC2.prod (𝓡 1)) (𝓡 2) ∞ (Function.uncurry cotangentSliceFamily) :=
    (cotangentInclBase.contDiff.contMDiff.comp contMDiff_snd).add
      (hW.sub ((cotangentInclBase.comp cotangentProjBase).contDiff.contMDiff.comp hW))
  exact CotangentBundle.contMDiffAt_mk_comp_mfderiv_uncurry (n := ∞)
    (Ψ := id) (g := fun w ↦ cotangentProjBase w.proj) (f := cotangentSliceFamily)
    (fun _ ↦ (add_sub_cancel _ _).symm) contMDiffAt_id
    (cotangentProjBase.contDiff.contMDiff.comp hProj).contMDiffAt (hFam _) (by simp)
private lemma mfderiv_euclid_apply {a b : ℕ}
    (f : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin b))
    (x : EuclideanSpace ℝ (Fin a)) (v : TangentSpace (𝓡 a) x) :
    (mfderiv (𝓡 a) (𝓡 b) f x v : EuclideanSpace ℝ (Fin b)) =
      fderiv ℝ f x (v : EuclideanSpace ℝ (Fin a)) :=
  (mvfderiv_apply_eq_mfderiv_apply f x v).symm.trans (mvfderiv_eq_fderiv_apply f x v)
private lemma mfderiv_proj_comp_eq {g : E1 → E2} {q₀ q₁ : E1}
    (hg : fderiv ℝ g q₁ = cotangentInclBase) (u : TangentSpace (𝓡 1) q₁)
    (v : TangentSpace (𝓡 2) (cotangentInclBase q₀)) (hv : (v : E2) = mfderiv (𝓡 1) (𝓡 2) g q₁ u) :
    (mfderiv (𝓡 2) (𝓡 1) cotangentProjBase (cotangentInclBase q₀) v : E1) = (u : E1) :=
  (mfderiv_euclid_apply cotangentProjBase (cotangentInclBase q₀) v).trans
    ((by rw [cotangentProjBase.fderiv] : fderiv ℝ cotangentProjBase _ _ = _).trans
      ((congrArg cotangentProjBase (hv.trans ((mfderiv_euclid_apply g q₁ u).trans (by rw [hg])))
        ).trans (cotangentProjBase_comp_incl _)))
/-- Symplectic smooth embedding `φ : T*ℝ¹ → T*ℝ²` with `φ* ω₂ = ω₁` that is not surjective. -/
theorem not_surjective_symplecticEmbedding_cotangent :
    let IC1 := (𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    let IC2 := (𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    let ω₁ := CotangentBundle.symplecticForm (𝓡 1) (EuclideanSpace ℝ (Fin 1))
    let ω₂ := CotangentBundle.symplecticForm (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    ∃ (φ : CotangentBundle (𝓡 1) (EuclideanSpace ℝ (Fin 1)) →
        CotangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      (hφ : Manifold.IsSmoothEmbedding IC1 IC2 ∞ φ),
      SmoothForm.mpullback φ hφ.contMDiff ω₂ = ω₁ ∧
      SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback φ hφ.contMDiff ω₂) ∧
      ¬ Function.Surjective φ ∧ ¬ ∃ Φ : CotangentBundle (𝓡 1) (EuclideanSpace ℝ (Fin 1))
        ≃ₘ⟮IC1, IC2⟯ CotangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)), ⇑Φ = φ := by
  intro IC1 IC2 ω₁ ω₂
  have hdfFam (w : CotE2) (q : E1) : fderiv ℝ (cotangentSliceFamily w) q = cotangentInclBase :=
    ((cotangentInclBase.hasFDerivAt.add (hasFDerivAt_const _ _)).congr_fderiv (add_zero _)).fderiv
  have hLeft : Function.LeftInverse cotangentSliceRetract cotangentSliceEmbed := fun z ↦
    CotangentBundle.ext (cotangentProjBase_comp_incl z.proj) fun u ↦
      congrArg (fun w : E1 ↦ z.2 w) (mfderiv_proj_comp_eq (hdfFam _ _) u _ rfl)
  have hEmb : Manifold.IsSmoothEmbedding IC1 IC2 ∞ cotangentSliceEmbed :=
    contMDiff_cotangentSliceEmbed.isSmoothEmbedding_of_leftInverse (by simp)
      (contMDiff_cotangentSliceRetract.of_le (by simp)) hLeft
  have hLiouville : SmoothForm.mpullback cotangentSliceEmbed hEmb.contMDiff
      (CotangentBundle.liouvilleForm (𝓡 2) E2) = CotangentBundle.liouvilleForm (𝓡 1) E1 := by
    ext z v; rw [CotangentBundle.mpullback_liouvilleForm_apply_of_proj_apply_eq hEmb.contMDiff
      (f := cotangentInclBase) (fun _ ↦ rfl) z v, CotangentBundle.liouvilleForm_apply]
    exact congrArg (fun w : E1 ↦ z.2 w) (mfderiv_proj_comp_eq cotangentInclBase.fderiv _ _ rfl)
  have hPull : SmoothForm.mpullback cotangentSliceEmbed hEmb.contMDiff ω₂ = ω₁ :=
    (congrArg _ CotangentBundle.symplecticForm_eq_neg_mextDerivₗ).trans
      ((map_neg _ _).trans (congrArg Neg.neg
        ((SmoothForm.mextDerivₗ_mpullback _ _ 1 _).symm.trans (congrArg _ hLiouville))))
      |>.trans CotangentBundle.symplecticForm_eq_neg_mextDerivₗ.symm
  have hNotSurj : ¬ Function.Surjective cotangentSliceEmbed := fun hSurj ↦ by
    obtain ⟨z, hz⟩ := hSurj (TotalSpace.mk' (E2 →L[ℝ] ℝ) (EuclideanSpace.single 1 1) 0)
    simpa [cotangentSliceEmbed, cotangentInclBase] using congrArg (fun w ↦ w.proj.ofLp 1) hz
  refine ⟨cotangentSliceEmbed, hEmb, hPull, ?_, hNotSurj,
    fun ⟨Φ, hΦ⟩ ↦ hNotSurj (hΦ ▸ Φ.surjective)⟩
  rw [hPull]; exact CotangentBundle.isSymplectic_symplecticForm.isNondegenerate
end CotangentCounterexample

section EuclideanSMGMatrixFormula
variable {d d_red d_full : ℕ}
local notation "eVec(" k ")" => EuclideanSpace.single k (1 : ℝ)
local notation "toTang(" x ", " v ")" =>
  ContinuousLinearEquiv.symm (NormedSpace.fromTangentSpace x) v
local notation "fromTang(" x ", " v ")" => NormedSpace.fromTangentSpace x v
local notation "jacVec(" φ ", " x ", " k ")" =>
  NormedSpace.fromTangentSpace (φ x) (mfderiv (𝓡 d_red) (𝓡 d_full) φ x (toTang(x, eVec(k))))
section FlatMat
variable (ω₀ : SmoothTwoForm (𝓡 d) (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
/-- Coordinate matrix `Ω_{i,j} = ω₀_x(e_j, e_i)` of `♭_{ω₀}` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def symplecticFlatMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ SmoothBundleForm.eval₂ ω₀ x (toTang(x, eVec(j))) (toTang(x, eVec(i)))
theorem symplecticFlatMatrix_def : symplecticFlatMatrix ω₀ x = Matrix.of fun i j ↦
    SmoothBundleForm.eval₂ ω₀ x (toTang(x, eVec(j))) (toTang(x, eVec(i))) := by rfl
@[simp] theorem symplecticFlatMatrix_apply (i j : Fin d) : symplecticFlatMatrix ω₀ x i j =
    SmoothBundleForm.eval₂ ω₀ x (toTang(x, eVec(j))) (toTang(x, eVec(i))) := by rfl
end FlatMat
section JacMat
variable (φ : EuclideanSpace ℝ (Fin d_red) → EuclideanSpace ℝ (Fin d_full))
  (h_red : EuclideanSpace ℝ (Fin d_red))
/-- Jacobian matrix `(Dφ|_{ȟ})_{i,k} = (dφ|_{ȟ}(e_k))_i` of `φ : ℝ^{d_red} → ℝ^{d_full}`. -/
noncomputable def euclideanJacobianMatrix : Matrix (Fin d_full) (Fin d_red) ℝ :=
  Matrix.of fun i k ↦ (jacVec(φ, h_red, k)).ofLp i
theorem euclideanJacobianMatrix_def :
    euclideanJacobianMatrix φ h_red = Matrix.of fun i k ↦ (jacVec(φ, h_red, k)).ofLp i := by rfl
@[simp] theorem euclideanJacobianMatrix_apply (i : Fin d_full) (k : Fin d_red) :
    euclideanJacobianMatrix φ h_red i k = (jacVec(φ, h_red, k)).ofLp i := by rfl
end JacMat
private lemma tang_eq_sum_single (x : EuclideanSpace ℝ (Fin d)) (v : TangentSpace (𝓡 d) x) :
    v = ∑ j : Fin d, (fromTang(x, v)).ofLp j • toTang(x, eVec(j)) := by
  apply (NormedSpace.fromTangentSpace x).injective; rw [map_sum]; ext i; simp [Pi.single_apply]
private lemma symplecticFlatMatrix_mulVec_eq_flat
    (ω₀ : SmoothTwoForm (𝓡 d) (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (v : TangentSpace (𝓡 d) x) (i : Fin d) :
    (symplecticFlatMatrix ω₀ x).mulVec (fromTang(x, v)).ofLp i =
      ω₀.flat x v (toTang(x, eVec(i))) := by
  conv_rhs => rw [tang_eq_sum_single x v]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [mulVec, dotProduct, symplecticFlatMatrix_apply, map_smul, smul_apply,
    SmoothTwoForm.flat_apply, smul_eq_mul, mul_comm]
private lemma transpose_jacobian_mulVec_flat
    (φ : EuclideanSpace ℝ (Fin d_red) → EuclideanSpace ℝ (Fin d_full))
    (ω₀ : SmoothTwoForm (𝓡 d_full) (EuclideanSpace ℝ (Fin d_full)))
    (h_red : EuclideanSpace ℝ (Fin d_red)) (v : TangentSpace (𝓡 d_full) (φ h_red))
    (k : Fin d_red) :
    ((euclideanJacobianMatrix φ h_red)ᵀ.mulVec
        ((symplecticFlatMatrix ω₀ (φ h_red)).mulVec (fromTang(φ h_red, v)).ofLp)) k =
      ((ω₀.flat (φ h_red) v).comp (mfderiv (𝓡 d_red) (𝓡 d_full) φ h_red))
        (toTang(h_red, eVec(k))) := by
  rw [ContinuousLinearMap.comp_apply, tang_eq_sum_single (φ h_red)
    (mfderiv (𝓡 d_red) (𝓡 d_full) φ h_red (toTang(h_red, eVec(k)))), map_sum]
  simp_rw [map_smul, smul_eq_mul, ← symplecticFlatMatrix_mulVec_eq_flat]
  simp only [mulVec, dotProduct, transpose_apply, euclideanJacobianMatrix_apply]
/-- Euclidean matrix coordinate formula `(Dφᵀ Ω Dφ)⁻¹ Dφᵀ Ω X_H` and `Dφᵀ Ω X_H = ∇Ȟ` for SMG. -/
theorem smgROMVectorField_euclidean_matrix_eq
    {ω₀ : SmoothTwoForm (𝓡 d_full) (EuclideanSpace ℝ (Fin d_full))} (hω : ω₀.IsSymplectic)
    {φ : EuclideanSpace ℝ (Fin d_red) → EuclideanSpace ℝ (Fin d_full)}
    (hφ : Manifold.IsSmoothEmbedding (𝓡 d_red) (𝓡 d_full) ∞ φ)
    (hω_red : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback φ hφ.contMDiff ω₀))
    {H : EuclideanSpace ℝ (Fin d_full) → ℝ} (hH : ContMDiff (𝓡 d_full) 𝓘(ℝ) ∞ H)
    (h_red : EuclideanSpace ℝ (Fin d_red)) :
    let Dφ := euclideanJacobianMatrix φ h_red; let Ω := symplecticFlatMatrix ω₀ (φ h_red)
    let xH := (fromTang(φ h_red, ω₀.hamiltonianVectorField H (φ h_red))).ofLp
    (fromTang(h_red, smgROMVectorField (𝓡 d_red) (𝓡 d_full) φ ω₀ H hφ.contMDiff h_red)).ofLp =
      (Dφᵀ * Ω * Dφ)⁻¹.mulVec (Dφᵀ.mulVec (Ω.mulVec xH)) ∧
    Dφᵀ.mulVec (Ω.mulVec xH) = fun k ↦
      mvfderiv (𝓡 d_red) (smgReducedHamiltonian φ H) h_red (toTang(h_red, eVec(k))) := by
  intro Dφ Ω xH
  let ω_red : SmoothTwoForm (𝓡 d_red) (EuclideanSpace ℝ (Fin d_red)) :=
    SmoothForm.mpullback φ hφ.contMDiff ω₀
  have hRedMat : symplecticFlatMatrix ω_red h_red = Dφᵀ * Ω * Dφ := by
    ext k l
    have hEntry := transpose_jacobian_mulVec_flat φ ω₀ h_red
      (mfderiv (𝓡 d_red) (𝓡 d_full) φ h_red (toTang(h_red, eVec(l)))) k
    have hCol : (jacVec(φ, h_red, l)).ofLp = Dφ.mulVec (Pi.single l 1) := by ext i; simp [Dφ]
    rw [hCol, mulVec_mulVec, mulVec_mulVec, mulVec_single_one] at hEntry
    rw [symplecticFlatMatrix_apply, SmoothForm.eval₂_mpullback,
      ← SmoothTwoForm.flat_apply, ← ContinuousLinearMap.comp_apply]; exact hEntry.symm
  have hGrad : Dφᵀ.mulVec (Ω.mulVec xH) = fun k ↦
      mvfderiv (𝓡 d_red) (smgReducedHamiltonian φ H) h_red (toTang(h_red, eVec(k))) := by
    ext k; rw [transpose_jacobian_mulVec_flat, hω.isNondegenerate.flat_hamiltonianVectorField,
      smgReducedHamiltonian_def]
    exact DFunLike.congr_fun (mvfderiv_comp h_red (hH.contMDiffAt.mdifferentiableAt (by simp))
      (hφ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))).symm _
  refine ⟨?_, hGrad⟩
  let u := smgROMVectorField (𝓡 d_red) (𝓡 d_full) φ ω₀ H hφ.contMDiff h_red
  have huFlat : ω_red.flat h_red u = (ω₀.flat (φ h_red)
      (ω₀.hamiltonianVectorField H (φ h_red))).comp (mfderiv (𝓡 d_red) (𝓡 d_full) φ h_red) := by
    dsimp only [u]; rw [smgROMVectorField_apply]
    exact (((hω_red.isInvertible_flat h_red).inverse_apply_eq).mp rfl).symm
  have hLinEq : (Dφᵀ * Ω * Dφ).mulVec (fromTang(h_red, u)).ofLp =
      Dφᵀ.mulVec (Ω.mulVec xH) := by
    ext k
    rw [← hRedMat, symplecticFlatMatrix_mulVec_eq_flat, huFlat, ← transpose_jacobian_mulVec_flat]
  have hUnit : IsUnit (Dφᵀ * Ω * Dφ).det := by
    rw [isUnit_iff_ne_zero]; intro hDet0
    obtain ⟨w, hwNe, hw0⟩ := exists_mulVec_eq_zero_iff.mpr hDet0
    let wT : TangentSpace (𝓡 d_red) h_red := toTang(h_red, WithLp.toLp 2 w)
    have hwFlat : ω_red.flat h_red wT = 0 := by
      ext v; rw [tang_eq_sum_single h_red v, map_sum, zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := congrFun hw0 k; rw [← hRedMat] at hk
      simp [map_smul, (symplecticFlatMatrix_mulVec_eq_flat ω_red h_red wT k).symm.trans
        (by simpa [wT] using hk)]
    have hwT : wT = 0 := by
      simpa using (((hω_red.isInvertible_flat h_red).inverse_apply_eq).mpr hwFlat.symm).symm
    exact hwNe (by simpa [wT] using congrArg (fromTang(h_red, ·)) hwT)
  rw [← hLinEq, mulVec_mulVec, nonsing_inv_mul _ hUnit, one_mulVec]
end EuclideanSMGMatrixFormula

/-! ### 2. Constrained Biorthogonal Autoencoders & End-to-End Reduced-Order GeoHNN -/
section BiorthogonalAutoencoders
variable {n_out n_in d_red d_full : ℕ}
private lemma toEuclideanLin_comp_eq_id {Φ Ψ : Matrix (Fin n_out) (Fin n_in) ℝ}
    (hBio : Ψᵀ * Φ = 1) (x : EuclideanSpace ℝ (Fin n_in)) :
    Matrix.toEuclideanLin Ψᵀ (Matrix.toEuclideanLin Φ x) = x := by
  ext i; simpa [toLpLin_apply] using congrFun
    (show Ψᵀ.mulVec (Φ.mulVec x.ofLp) = x.ofLp by rw [mulVec_mulVec, hBio, one_mulVec]) i
/-- Dimension monotonicity `n_in ≤ n_out` for every `L : BiorthogonalLayer n_out n_in`. -/
theorem BiorthogonalLayer.le_dim (L : BiorthogonalLayer n_out n_in) : n_in ≤ n_out := by
  have hInj : Function.Injective (toEuclideanLin L.Φ) := Function.HasLeftInverse.injective
    ⟨toEuclideanLin L.Ψᵀ,
      toEuclideanLin_comp_eq_id (mem_biorthogonalManifold_iff.mp L.biorthogonal)⟩
  simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective hInj
/-- Single-layer exact point-projection property `ρ(φ(x)) = x`. -/
theorem BiorthogonalLayer.encode_decode (L : BiorthogonalLayer n_out n_in)
    (x : EuclideanSpace ℝ (Fin n_in)) : L.encode (L.decode x) = x := by
  rw [L.encode_apply, L.decode_apply, add_sub_cancel_right,
    toEuclideanLin_comp_eq_id (mem_biorthogonalManifold_iff.mp L.biorthogonal)]
  exact L.leftInverse_σ x
/-- Smoothness (`ContDiff ℝ ∞`) of `L.encode`. -/
theorem BiorthogonalLayer.contDiff_encode (L : BiorthogonalLayer n_out n_in) :
    ContDiff ℝ ∞ L.encode := by
  rw [L.encode_def]; exact L.smooth_σMinus.comp
    ((toEuclideanLin L.Ψᵀ).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
/-- Smoothness (`ContDiff ℝ ∞`) of `L.decode`. -/
theorem BiorthogonalLayer.contDiff_decode (L : BiorthogonalLayer n_out n_in) :
    ContDiff ℝ ∞ L.decode := by
  rw [L.decode_def]; exact ((toEuclideanLin L.Φ).toContinuousLinearMap.contDiff.comp
    L.smooth_σPlus).add contDiff_const
/-- Dimension monotonicity `d_red ≤ d_full` across a multi-layer biorthogonal autoencoder. -/
theorem BiorthogonalAutoencoder.le_dim (AE : BiorthogonalAutoencoder d_red d_full) :
    d_red ≤ d_full := by
  induction AE with | nil _ => exact le_rfl | cons f _ ih => exact le_trans f.le_dim ih
/-- Euclidean smoothness (`ContDiff ℝ ∞`) of `AE.decode`. -/
theorem BiorthogonalAutoencoder.contDiff_decode (AE : BiorthogonalAutoencoder d_red d_full) :
    ContDiff ℝ ∞ AE.decode := by induction AE with
  | nil _ => rw [decode_nil_def]; exact contDiff_id
  | cons f _ ih => rw [decode_cons_def]; exact ih.comp f.contDiff_decode
/-- Euclidean smoothness (`ContDiff ℝ ∞`) of `AE.encode`. -/
theorem BiorthogonalAutoencoder.contDiff_encode (AE : BiorthogonalAutoencoder d_red d_full) :
    ContDiff ℝ ∞ AE.encode := by induction AE with
  | nil _ => rw [encode_nil_def]; exact contDiff_id
  | cons f _ ih => rw [encode_cons_def]; exact f.contDiff_encode.comp ih
/-- Manifold smoothness of `AE.decode`. -/
theorem BiorthogonalAutoencoder.contMDiff_decode (AE : BiorthogonalAutoencoder d_red d_full) :
    ContMDiff (𝓡 d_red) (𝓡 d_full) ∞ AE.decode := AE.contDiff_decode.contMDiff
/-- Manifold smoothness of `AE.encode`. -/
theorem BiorthogonalAutoencoder.contMDiff_encode (AE : BiorthogonalAutoencoder d_red d_full) :
    ContMDiff (𝓡 d_full) (𝓡 d_red) ∞ AE.encode := AE.contDiff_encode.contMDiff
/-- Multi-layer exact map reduction / point-projection property `ρ_AE(φ_AE(x)) = x`. -/
@[simp] theorem BiorthogonalAutoencoder.encode_decode (AE : BiorthogonalAutoencoder d_red d_full)
    (x : EuclideanSpace ℝ (Fin d_red)) : AE.encode (AE.decode x) = x := by induction AE with
  | nil _ => rw [encode_nil, decode_nil]
  | cons f _ ih => rw [encode_cons, decode_cons, ih, f.encode_decode]
/-- Every multi-layer constrained biorthogonal autoencoder defines a smooth point reduction. -/
theorem BiorthogonalAutoencoder.isSmoothPointReduction
    (AE : BiorthogonalAutoencoder d_red d_full) :
    IsSmoothPointReduction (𝓡 d_red) (𝓡 d_full) AE.decode AE.encode := by
  rw [isSmoothPointReduction_iff]; exact ⟨AE.contMDiff_encode, AE.encode_decode⟩
/-- The multi-layer decoder `AE.decode` is a smooth embedding `ℝ^{d_red} ↪ ℝ^{d_full}`. -/
theorem BiorthogonalAutoencoder.isSmoothEmbedding_decode
    (AE : BiorthogonalAutoencoder d_red d_full) :
    Manifold.IsSmoothEmbedding (𝓡 d_red) (𝓡 d_full) ∞ AE.decode :=
  AE.contMDiff_decode.isSmoothEmbedding_of_leftInverse (by simp)
    (AE.contMDiff_encode.of_le (by simp)) AE.encode_decode
/-- The MPG bundle map `mpgReductionMap _ _ AE.encode` is a reduction map for `AE.decode`. -/
theorem BiorthogonalAutoencoder.isReductionMap_mpg (AE : BiorthogonalAutoencoder d_red d_full) :
    IsReductionMap (𝓡 d_red) (𝓡 d_full) AE.decode
      (mpgReductionMap (𝓡 d_full) (𝓡 d_red) AE.encode) := by
  rw [isReductionMap_iff]
  refine ⟨by rw [mpgReductionMap_def]; exact AE.contMDiff_encode.contMDiff_tangentMap le_rfl,
    fun _ _ ↦ by simp [tangentMap], fun z ↦ ?_⟩
  have hComp := congrFun (tangentMap_comp (I := 𝓡 d_red) (I' := 𝓡 d_full) (I'' := 𝓡 d_red)
    (AE.contMDiff_encode.mdifferentiable (by simp))
    (AE.contMDiff_decode.mdifferentiable (by simp))) z
  rw [mpgReductionMap_apply, ← Function.comp_apply (f := tangentMap _ _ _), ← hComp,
    show AE.encode ∘ AE.decode = id from funext AE.encode_decode, tangentMap_id, id_eq]
/-- End-to-end SMG-ROM Hamiltonian system for a constrained biorthogonal autoencoder `AE`:
when `φ_AE* ω₀` is nondegenerate, `φ_AE* ω₀` is symplectic, `X̌_SMG` equals the Hamiltonian
vector field of `Ȟ = H ∘ φ_AE`, Hamilton's equation holds, and `Ȟ` is conserved along
integral curves on any preconnected time set. -/
theorem BiorthogonalAutoencoder.smgROM_isHamiltonianSystem
    (AE : BiorthogonalAutoencoder d_red d_full)
    {ω₀ : SmoothTwoForm (𝓡 d_full) (EuclideanSpace ℝ (Fin d_full))} (hω₀ : ω₀.IsSymplectic)
    {H : EuclideanSpace ℝ (Fin d_full) → ℝ} (hH : ContMDiff (𝓡 d_full) 𝓘(ℝ) ∞ H)
    (hω_red : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback AE.decode AE.contMDiff_decode ω₀)) :
    let ω_red : SmoothTwoForm (𝓡 d_red) (EuclideanSpace ℝ (Fin d_red)) :=
      SmoothForm.mpullback AE.decode AE.contMDiff_decode ω₀
    let X_red := smgROMVectorField (𝓡 d_red) (𝓡 d_full) AE.decode ω₀ H AE.contMDiff_decode
    ω_red.IsSymplectic ∧
    X_red = ω_red.hamiltonianVectorField (smgReducedHamiltonian AE.decode H) ∧
    ω_red.IsHamiltonianVectorField (smgReducedHamiltonian AE.decode H) X_red ∧
    ∀ {γ : ℝ → EuclideanSpace ℝ (Fin d_red)} {s : Set ℝ}, IsPreconnected s →
      IsMIntegralCurveOn γ X_red s → ∀ {t₀ t : ℝ}, t₀ ∈ s → t ∈ s →
        smgReducedHamiltonian AE.decode H (γ t) =
          smgReducedHamiltonian AE.decode H (γ t₀) := by
  refine ⟨(isSymplectic_mpullback_of_isNondegenerate hω₀ AE.isSmoothEmbedding_decode hω_red).1,
    smgROMVectorField_eq_hamiltonianVectorField hω₀ AE.isSmoothEmbedding_decode hω_red hH,
    isHamiltonianVectorField_smgROMVectorField hω₀ AE.isSmoothEmbedding_decode hω_red hH, ?_⟩
  intro γ s hs hγ t₀ t ht₀ ht
  exact smgReducedHamiltonian_conserved_along_integralCurve hω₀ AE.isSmoothEmbedding_decode
    hω_red hH hs hγ ht₀ ht
end BiorthogonalAutoencoders

section ConcreteNonlinearReducedGeoHNN
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
/-- Canonical continuous linear equivalence splitting `(q₀, q₁, p₀, p₁) ∈ ℝ⁴` into `(q, p)`. -/
noncomputable def phaseSplit4 : E4 ≃L[ℝ] E2 × E2 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun z ↦ (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1], WithLp.toLp 2 ![z.ofLp 2, z.ofLp 3])
    map_add' := fun _ _ ↦ by ext i <;> fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i <;> fin_cases i <;> simp
    invFun := fun qp ↦ WithLp.toLp 2 ![qp.1.ofLp 0, qp.1.ofLp 1, qp.2.ofLp 0, qp.2.ofLp 1]
    left_inv := fun _ ↦ by dsimp; ext i; fin_cases i <;> simp
    right_inv := fun _ ↦ by dsimp; ext i <;> fin_cases i <;> simp }
@[simp] theorem phaseSplit4_apply (z : E4) : phaseSplit4 z =
    (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1], WithLp.toLp 2 ![z.ofLp 2, z.ofLp 3]) := by rfl
/-- Canonical constant symplectic form `dq₀ ∧ dp₀ + dq₁ ∧ dp₁` on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def stdPhaseSymplecticForm4 : SmoothTwoForm (𝓡 4) E4 :=
  ((stdSymplecticForm (V := E2)).transport phaseSplit4.toLinearEquiv.symm).constSmooth
theorem stdPhaseSymplecticForm4_def : stdPhaseSymplecticForm4 =
    ((stdSymplecticForm (V := E2)).transport phaseSplit4.toLinearEquiv.symm).constSmooth := by rfl
/-- Coordinate pairing formula for `stdPhaseSymplecticForm4` on `ℝ⁴`. -/
theorem eval₂_stdPhaseSymplecticForm4 (x : E4) (u w : TangentSpace (𝓡 4) x) :
    SmoothBundleForm.eval₂ stdPhaseSymplecticForm4 x u w =
      ((NormedSpace.fromTangentSpace x u).ofLp 0 * (NormedSpace.fromTangentSpace x w).ofLp 2 +
      (NormedSpace.fromTangentSpace x u).ofLp 1 * (NormedSpace.fromTangentSpace x w).ofLp 3) -
      ((NormedSpace.fromTangentSpace x u).ofLp 2 * (NormedSpace.fromTangentSpace x w).ofLp 0 +
      (NormedSpace.fromTangentSpace x u).ofLp 3 * (NormedSpace.fromTangentSpace x w).ofLp 1) := by
  rw [stdPhaseSymplecticForm4_def, SymplecticForm.fromTangentSpace_constSmooth_apply,
    SymplecticForm.transport_apply, LinearEquiv.symm_symm,
    ContinuousLinearEquiv.coe_toLinearEquiv, stdSymplecticForm_apply]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
/-- Symplecticity of the canonical constant phase-space two-form on `ℝ⁴`. -/
theorem isSymplectic_stdPhaseSymplecticForm4 : stdPhaseSymplecticForm4.IsSymplectic :=
  SymplecticForm.isSymplectic_constSmooth _
private lemma contDiff_toEuclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {f : E → Fin d → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (fun x ↦ f x i)) :
    ContDiff ℝ ∞ (fun x ↦ (WithLp.toLp 2 (f x) : EuclideanSpace ℝ (Fin d))) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr hf)
private noncomputable def concreteLayer2To3 : BiorthogonalLayer 3 2 :=
  let p : Fin 2 → E2 →L[ℝ] ℝ := EuclideanSpace.proj
  { Φ := Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) then (1 : ℝ) else 0
    Ψ := Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) then (1 : ℝ) else 0
    bias := 0
    σPlus := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 + (x.ofLp 0) ^ 3]
    σMinus := fun y ↦ WithLp.toLp 2 ![y.ofLp 0, y.ofLp 1 - (y.ofLp 0) ^ 3]
    biorthogonal := by rw [mem_biorthogonalManifold_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    smooth_σPlus := contDiff_toEuclidean fun i ↦ by
      fin_cases i; exacts [(p 0).contDiff, (p 1).contDiff.add ((p 0).contDiff.pow 3)]
    smooth_σMinus := contDiff_toEuclidean fun i ↦ by
      fin_cases i; exacts [(p 0).contDiff, (p 1).contDiff.sub ((p 0).contDiff.pow 3)]
    leftInverse_σ := fun _ ↦ by ext i; fin_cases i <;> simp
    rightInverse_σ := fun _ ↦ by ext i; fin_cases i <;> simp }
private noncomputable def concreteLayer3To4 : BiorthogonalLayer 4 3 :=
  { Φ := Matrix.of fun (i : Fin 4) (j : Fin 3) ↦ if i.val = j.val then 1 else 0
    Ψ := Matrix.of fun (i : Fin 4) (j : Fin 3) ↦ if i.val = j.val then 1 else 0
    bias := 0, σPlus := id, σMinus := id
    smooth_σPlus := contDiff_id, smooth_σMinus := contDiff_id
    biorthogonal := by rw [mem_biorthogonalManifold_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    leftInverse_σ := fun _ ↦ rfl, rightInverse_σ := fun _ ↦ rfl }
private noncomputable def concreteNonlinearAE : BiorthogonalAutoencoder 2 4 :=
  .cons concreteLayer2To3 (.cons concreteLayer3To4 (.nil 4))
private lemma concreteNonlinearAE_decode_apply (x : E2) : concreteNonlinearAE.decode x =
    WithLp.toLp 2 ![x.ofLp 0, 0, x.ofLp 1 + (x.ofLp 0) ^ 3, 0] := by
  ext i; fin_cases i <;> simp [concreteNonlinearAE, concreteLayer2To3, concreteLayer3To4,
    toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three, vecHead, vecTail]
private lemma mfderiv_concreteNonlinearAE_decode (x : E2) (u : TangentSpace (𝓡 2) x) :
    let uE := NormedSpace.fromTangentSpace x u
    NormedSpace.fromTangentSpace (concreteNonlinearAE.decode x)
      (mfderiv (𝓡 2) (𝓡 4) concreteNonlinearAE.decode x u) =
      WithLp.toLp 2 ![uE.ofLp 0, 0, uE.ofLp 1 + 3 * (x.ofLp 0) ^ 2 * uE.ofLp 0, 0] := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hEq : concreteNonlinearAE.decode = fun z : E2 ↦
      p0 z • EuclideanSpace.single 0 1 + (p1 z + (p0 z) ^ 3) • EuclideanSpace.single 2 1 := by
    ext z i; fin_cases i <;> simp [p0, p1, concreteNonlinearAE_decode_apply]
  have hCube : HasFDerivAt (fun z ↦ (p0 z) ^ 3) ((3 * (p0 x) ^ 2) • p0) x := by
    simpa [Nat.add_sub_cancel] using p0.hasFDerivAt.pow 3
  have hDiff : HasFDerivAt concreteNonlinearAE.decode (p0.smulRight (EuclideanSpace.single 0 1) +
      (p1 + (3 * (p0 x) ^ 2) • p0).smulRight (EuclideanSpace.single 2 1)) x := by
    rw [hEq]; exact (p0.hasFDerivAt.smul_const _).add ((p1.hasFDerivAt.add hCube).smul_const _)
  dsimp only; conv_lhs => rw [NormedSpace.fromTangentSpace_apply, mfderiv_euclid_apply,
    ← NormedSpace.fromTangentSpace_apply x u, hDiff.fderiv]
  ext i; fin_cases i <;> simp [p0, p1]
private lemma isNondegenerate_mpullback_concreteNonlinearAE :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback concreteNonlinearAE.decode
      concreteNonlinearAE.isSmoothEmbedding_decode.contMDiff stdPhaseSymplecticForm4) := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]; intro x u hu
  let uE := NormedSpace.fromTangentSpace x u
  have hEval (w : E2) : uE.ofLp 0 * w.ofLp 1 - uE.ofLp 1 * w.ofLp 0 = 0 := by
    have h := hu ((NormedSpace.fromTangentSpace x).symm w)
    rw [SmoothForm.eval₂_mpullback, eval₂_stdPhaseSymplecticForm4,
      mfderiv_concreteNonlinearAE_decode, mfderiv_concreteNonlinearAE_decode,
      ContinuousLinearEquiv.apply_symm_apply] at h; dsimp [uE] at h; linarith
  have hu0 : uE.ofLp 0 = 0 := by simpa using hEval (EuclideanSpace.single 1 1)
  have hu1 : uE.ofLp 1 = 0 := by
    linarith [show -uE.ofLp 1 = 0 by simpa using hEval (EuclideanSpace.single 0 1)]
  apply (NormedSpace.fromTangentSpace x).injective
  rw [map_zero]; ext i; fin_cases i; exacts [hu0, hu1]
private noncomputable def concreteBaseSPD : PosDefMatrix (Fin 2) :=
  ⟨diagonal ![2, 3], PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num⟩
private noncomputable def concreteNetM (q : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  q.ofLp 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
private lemma isSymm_concreteNetM (q : E2) : (concreteNetM q).IsSymm := isSymm_one.smul _
private noncomputable def concreteNetV (q : E2) : ℝ :=
  (2⁻¹ : ℝ) * ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2) + (q.ofLp 0) ^ 4
private lemma contMDiff_concreteGeoHNNPhaseH :
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (fun z : E4 ↦ geoHNNHamiltonian concreteBaseSPD concreteNetM
      isSymm_concreteNetM concreteNetV (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1])
      ![z.ofLp 2, z.ofLp 3]) := by
  open scoped Matrix.Norms.L2Operator in
  refine ContDiff.contMDiff ?_; let c : Fin 4 → E4 →L[ℝ] ℝ := EuclideanSpace.proj
  have hNetM : ContDiff ℝ ∞ (fun z : E4 ↦ concreteNetM (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1])) :=
    (c 0).contDiff.smul contDiff_const
  have hMat : ContDiff ℝ ∞ (fun z : E4 ↦
      spdExpMatrix concreteBaseSPD (concreteNetM (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1]))) := by
    simp only [spdExpMatrix_def]; exact (contDiff_const.mul ((NormedSpace.contDiff_exp ℝ).comp
      ((contDiff_const.mul hNetM).mul contDiff_const))).mul contDiff_const
  let entry (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hMom (i : Fin 2) : ContDiff ℝ ∞ (fun z : E4 ↦ ![c 2 z, c 3 z] i) := by
    fin_cases i <;> simp [(c 2).contDiff, (c 3).contDiff]
  simp only [geoHNNHamiltonian_apply, concreteNetV, mulVec, dotProduct]
  exact (contDiff_const.mul (ContDiff.sum fun i _ ↦ (hMom i).mul
    (ContDiff.sum fun j _ ↦ ((entry i j).contDiff.comp hMat).mul (hMom j)))).add
    ((contDiff_const.mul (((c 0).contDiff.pow 2).add ((c 1).contDiff.pow 2))).add
      ((c 0).contDiff.pow 4))
/-- Joint end-to-end instantiation of a concrete 2-layer nonlinear biorthogonal autoencoder
(`2 → 3 → 4`) and variable-inertia anharmonic GeoHNN system on `(ℝ⁴, ω_std)`. -/
theorem nonlinearReducedGeoHNN_instantiation :
    ∃ (AE : BiorthogonalAutoencoder 2 4) (M₀ : PosDefMatrix (Fin 2))
      (netM : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (hSymm : ∀ q, (netM q).IsSymm) (netV : EuclideanSpace ℝ (Fin 2) → ℝ),
      let H_full : EuclideanSpace ℝ (Fin 4) → ℝ := fun z ↦ geoHNNHamiltonian M₀ netM hSymm netV
        (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1]) ![z.ofLp 2, z.ofLp 3]
      let hEmb := AE.isSmoothEmbedding_decode
      let ω_red : SmoothTwoForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
        SmoothForm.mpullback AE.decode hEmb.contMDiff stdPhaseSymplecticForm4
      let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      2 < 4 ∧ (¬ ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4), ⇑L = AE.decode) ∧
      M₀ ≠ 1 ∧ netM 0 ≠ netM e₀ ∧ netV 0 ≠ netV e₀ ∧ AE.encode ∘ AE.decode = id ∧
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ AE.decode ∧ ω_red.IsSymplectic ∧
      ω_red.IsHamiltonianVectorField (smgReducedHamiltonian AE.decode H_full)
        (smgROMVectorField (𝓡 2) (𝓡 4) AE.decode stdPhaseSymplecticForm4 H_full hEmb.contMDiff) ∧
      smgROMVectorField (𝓡 2) (𝓡 4) AE.decode stdPhaseSymplecticForm4 H_full hEmb.contMDiff =
        ω_red.hamiltonianVectorField (smgReducedHamiltonian AE.decode H_full) := by
  let hE := concreteNonlinearAE.isSmoothEmbedding_decode
  refine ⟨concreteNonlinearAE, concreteBaseSPD, concreteNetM, isSymm_concreteNetM, concreteNetV,
    by norm_num, ?_, ?_, ?_, ?_, funext concreteNonlinearAE.encode_decode, hE, ?_, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    have hVal := congrArg (fun v : E4 ↦ v.ofLp 2) (L.map_smul (2 : ℝ) (EuclideanSpace.single 0 1))
    rw [hL] at hVal; simp [concreteNonlinearAE_decode_apply] at hVal; norm_num at hVal
  · intro hOne; simpa [concreteBaseSPD, PosDefMatrix.coe_one] using
      congrArg (fun P : PosDefMatrix (Fin 2) ↦ (P : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hOne
  · intro hConst; simpa [concreteNetM] using congrArg (fun M : Matrix _ _ ℝ ↦ M 0 0) hConst
  · simp [concreteNetV]; norm_num
  · exact ⟨isSymplectic_stdPhaseSymplecticForm4.isClosed.mpullback _ hE.contMDiff,
      isNondegenerate_mpullback_concreteNonlinearAE⟩
  · exact isHamiltonianVectorField_smgROMVectorField isSymplectic_stdPhaseSymplecticForm4 hE
      isNondegenerate_mpullback_concreteNonlinearAE contMDiff_concreteGeoHNNPhaseH
  · exact smgROMVectorField_eq_hamiltonianVectorField isSymplectic_stdPhaseSymplecticForm4 hE
      isNondegenerate_mpullback_concreteNonlinearAE contMDiff_concreteGeoHNNPhaseH
end ConcreteNonlinearReducedGeoHNN
end Papers.arxiv_2507_15678
