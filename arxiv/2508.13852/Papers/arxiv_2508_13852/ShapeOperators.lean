module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13852.NullFrame

import PaperLib.Geometry.RobertsonWalker.WarpedProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Ambient Covariant Derivative of the Nullcone Gradient (`arXiv:2508.13852`)

Ambient Levi-Civita covariant derivative of `∂_t` and `halfGradNullcone` in a generalized
Robertson--Walker spacetime and its Lorentzian product reduction, together with shared nullcone
helpers (Section 2.2 and Section 3 of
`arXiv:2508.13852v1`).

## Main declarations

- `mdifferentiableAt_grwPhi_fst`, `preconnectedSpace_top_opens`,
  `tanProj_grwNullXi_eq_zero_of_mdiff`.
- `leviCivitaConnection_grwUnitTimeField_eq`, `leviCivitaConnection_halfGradNullcone`,
  `leviCivitaConnection_halfGradNullcone_product`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

section AmbientHalfGrad

private lemma mvfderiv_grwPhi_subtypeVal (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U) (t : U) :
    let f' := timeDeriv U (f ∘ Subtype.val) t
    let ctime := conformalTime f t₀ t.1
    timeDeriv U (grwPhi f t₀ ∘ Subtype.val) t =
      -f' * ctime / f t.1 ^ 2 + 1 / f t.1 ^ 2 := by
  intro f' ctime
  have hfc := continuousOn_of_contMDiff_subtypeVal hf
  have hfn : f t.1 ≠ 0 := (hf_pos t).ne'
  have hdf : HasDerivAt f (deriv f t.1) t.1 := by
    have ha := (contMDiffAt_subtype_iff.mp (hf t)).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_iff_differentiableAt.mp ha).hasDerivAt
  have hdc := hasDerivAt_conformalTime_subtypeVal hfc hf_pos ht₀ t
  have hphi_eq : grwPhi f t₀ = fun s ↦ (f s)⁻¹ * conformalTime f t₀ s :=
    funext fun s ↦ grwPhi_def f t₀ s
  have hd : HasDerivAt (grwPhi f t₀)
      (-(deriv f t.1) / f t.1 ^ 2 * ctime + (f t.1)⁻¹ * (f t.1)⁻¹) t.1 := by
    rw [hphi_eq]; convert (hdf.inv hfn).mul hdc using 1
  rw [timeDeriv_comp_subtypeVal U hd.differentiableAt, hd.deriv]
  have hf' : f' = deriv f t.1 := timeDeriv_comp_subtypeVal U hdf.differentiableAt
  rw [← hf']; field_simp [hfn]

private lemma timeDeriv_inv_sq (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) (t : U) :
    timeDeriv U (fun s : U ↦ (f s.1 ^ 2)⁻¹) t =
      -2 * timeDeriv U (f ∘ Subtype.val) t / f t.1 ^ 3 := by
  have hfn : f t.1 ≠ 0 := (hf_pos t).ne'
  have hdf : HasDerivAt f (deriv f t.1) t.1 := by
    have ha := (contMDiffAt_subtype_iff.mp (hf t)).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_iff_differentiableAt.mp ha).hasDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ (f s ^ 2)⁻¹)
      (-(2 * f t.1 * deriv f t.1) / (f t.1 ^ 2) ^ 2) t.1 := by
    convert ((hdf.fun_pow 2).inv (pow_ne_zero 2 hfn)) using 1; ring
  rw [show (fun s : U ↦ (f s.1 ^ 2)⁻¹) = (fun s : ℝ ↦ (f s ^ 2)⁻¹) ∘ Subtype.val from rfl,
    timeDeriv_comp_subtypeVal U hd.differentiableAt, hd.deriv,
    timeDeriv_comp_subtypeVal U hdf.differentiableAt]
  field_simp [hfn]

variable
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

omit [IsManifold JF ∞ F] in
/-- Differentiability of `q ↦ grwPhi f t₀ q.1.1` on `U × F`. -/
lemma mdifferentiableAt_grwPhi_fst (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U) (p : U × F) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) (fun q : U × F ↦ grwPhi f t₀ q.1.1) p := by
  have hphi_eq : (fun q : U × F ↦ grwPhi f t₀ q.1.1) =
      fun q ↦ (f q.1.1)⁻¹ * conformalTime f t₀ q.1.1 := funext fun q ↦ grwPhi_def f t₀ q.1.1
  rw [hphi_eq]
  have hf1 : MDiffAt (fun s : U ↦ f s.1) p.1 := (hf p.1).mdifferentiableAt (by simp)
  have hc1 : MDiffAt (fun s : U ↦ conformalTime f t₀ s.1) p.1 :=
    (contMDiff_conformalTime_subtypeVal hf hf_pos ht₀ p.1).mdifferentiableAt (by simp)
  exact ((hf1.inv (hf_pos p.1).ne').mul hc1).comp p mdifferentiableAt_fst

private lemma grwWarpedMetric_apply_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (Z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF p Z
        (grwUnitTimeField (JF := JF) U F p) =
      -(NormedSpace.fromTangentSpace p.1.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1)) := by
  rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField]
  simp

private lemma grwWarpedMetric_apply_prodVectorField_vertical
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)] (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ y (u w : TangentSpace JF y), gF.inner y u w = inner ℝ u w)
    (W : Π y : F, TangentSpace JF y)
    (p : U × F) (Z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF p Z
        (TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W p) =
      f p.1.1 ^ 2 * inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p Z).2 (W p.2) := by
  rw [grwWarpedMetric_apply, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  change -(NormedSpace.fromTangentSpace p.1.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
        (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1) *
      NormedSpace.fromTangentSpace p.1.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 0)) +
    f p.1.1 ^ 2 * gF.inner p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p Z).2 (W p.2) = _
  rw [map_zero, map_zero, mul_zero, neg_zero, zero_add, hgF]

private lemma mvfderiv_openReal_fst (U : Opens ℝ) {h : U → ℝ} (p : U × F)
    (Z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (h ∘ Prod.fst) p Z =
      -(grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF p Z
          (grwUnitTimeField (JF := JF) U F p)) *
        timeDeriv U h p.1 := by
  have hfst : mvfderiv (𝓘(ℝ, ℝ).prod JF) (h ∘ Prod.fst) p Z =
      mvfderiv 𝓘(ℝ, ℝ) h p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1 := by
    rw [TauCeti.mvfderiv_comp_fst_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  rw [hfst, mvfderiv_openReal_eq_mul_timeDeriv,
    grwWarpedMetric_apply_grwUnitTimeField, neg_neg]

private lemma tangent_split_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (Z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    Z = -g_grw p Z (grwUnitTimeField (JF := JF) U F p) •
        grwUnitTimeField (JF := JF) U F p +
      (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
        (0, (TauCeti.Manifold.tangentSpaceProdEquiv p Z).2) := by
  intro g_grw
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  rw [map_add, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
    grwWarpedMetric_apply_grwUnitTimeField,
    (TauCeti.Manifold.tangentSpaceProdEquiv p).apply_symm_apply]
  refine Prod.ext ?_ (by simp)
  change (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1 =
    (-(-(NormedSpace.fromTangentSpace p.1.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
        (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1)))) • openRealUnitField U p.1 + 0
  rw [neg_neg, add_zero]
  exact eq_smul_openRealUnitField U p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1

variable [FiniteDimensional ℝ EF]

/-- **Covariant derivative of `∂_t` in a GRW spacetime (`eq:U`, L437)**:
`∇̄_Z ∂_t = (f'(t) / f(t)) • (Z + g_grw(Z, ∂_t) ∂_t)`. -/
theorem leviCivitaConnection_grwUnitTimeField_eq (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (Z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let dt := grwUnitTimeField (JF := JF) U F p
    g_grw.leviCivitaConnection (grwUnitTimeField (JF := JF) U F) p Z =
      (timeDeriv U (f ∘ Subtype.val) p.1 / f p.1.1) • (Z + g_grw p Z dt • dt) := by
  intro g_grw dt
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  rw [leviCivitaConnection_grwUnitTimeField, map_smul, map_add, map_smul,
    tangentSpaceProdEquiv_grwUnitTimeField, grwWarpedMetric_apply_grwUnitTimeField]
  refine Prod.ext ?_ ?_
  · have h1 := eq_smul_openRealUnitField U p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1
    change (0 : TangentSpace 𝓘(ℝ, ℝ) p.1) =
      (timeDeriv U (f ∘ Subtype.val) p.1 / f p.1.1) •
        ((TauCeti.Manifold.tangentSpaceProdEquiv p Z).1 +
          -(NormedSpace.fromTangentSpace p.1.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
              (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1)) • openRealUnitField U p.1)
    rw [neg_smul, ← h1, add_neg_cancel, smul_zero]
  · rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
    change (timeDeriv U (f ∘ Subtype.val) p.1 / f p.1.1) • Z.2 =
      (timeDeriv U (f ∘ Subtype.val) p.1 / f p.1.1) •
        (Z.2 + -(NormedSpace.fromTangentSpace p.1.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 Z.1)) • (0 : EF))
    rw [smul_zero, add_zero]

private lemma leviCivitaConnection_grwPhi_dt (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (p : U × F) (Z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let t := p.1.1
    let f' := timeDeriv U (f ∘ Subtype.val) p.1
    let ctime := conformalTime f t₀ t
    let dt := grwUnitTimeField (JF := JF) U F p
    g_grw.leviCivitaConnection
        ((fun q : U × F ↦ grwPhi f t₀ q.1.1) • grwUnitTimeField (JF := JF) U F) p Z =
      (g_grw p Z dt / f t ^ 2 * (2 * f' * ctime - 1)) • dt + (f' / f t ^ 2 * ctime) • Z := by
  intro g_grw t f' ctime dt
  have hfn : f t ≠ 0 := (hf_pos p.1).ne'
  have hdt_diff : MDiffAt (T% (grwUnitTimeField (JF := JF) U F)) p :=
    (contMDiff_grwUnitTimeField U p).mdifferentiableAt (by simp)
  have hphi_diff := mdifferentiableAt_grwPhi_fst (JF := JF) U hf hf_pos ht₀ p
  rw [g_grw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hdt_diff hphi_diff trivial]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [show (fun q : U × F ↦ grwPhi f t₀ q.1.1) = (grwPhi f t₀ ∘ Subtype.val) ∘ Prod.fst from rfl,
    mvfderiv_openReal_fst U p Z gF hf hf_pos, mvfderiv_grwPhi_subtypeVal U hf hf_pos ht₀ p.1,
    leviCivitaConnection_grwUnitTimeField_eq U hf hf_pos gF p Z]
  change grwPhi f t₀ t • (f' / f t) • (Z + g_grw p Z dt • dt) +
      (-(g_grw p Z dt) * (-f' * ctime / f t ^ 2 + 1 / f t ^ 2)) • dt = _
  rw [grwPhi_def]
  simp only [smul_add, smul_smul]
  rw [add_assoc, add_comm ((((f t)⁻¹ * conformalTime f t₀ t) * (f' / f t)) • Z)]
  simp only [← add_smul]
  congr 2 <;> [field_simp [hfn]; field_simp [hfn]] <;> ring

private lemma leviCivitaConnection_grwUnitTimeField_prodVectorField_vertical (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {W : Π y : F, TangentSpace JF y} {p : U × F} (hW : MDiffAt (T% W) p.2) :
    (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF).leviCivitaConnection
        (TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W) p
        (grwUnitTimeField (JF := JF) U F p) =
      (timeDeriv U (f ∘ Subtype.val) p.1 / f p.1.1) •
        TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W p := by
  let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
  have : IsManifold (𝓘(ℝ, ℝ).prod JF) 2 (U × F) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold JF (minSmoothness ℝ 2) F := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have hunit : MDiffAt (T% (openRealUnitField U)) p.1 :=
    (contMDiff_openRealUnitField U p.1).mdifferentiableAt (by simp)
  have hdt : MDiffAt (T% (grwUnitTimeField (JF := JF) U F)) p :=
    (contMDiff_grwUnitTimeField U p).mdifferentiableAt (by simp)
  have h0 : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  have hV : MDiffAt
      (T% (TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W)) p :=
    TauCeti.Manifold.mdifferentiableAt_prodVectorField h0 hW
  have hbr : mlieBracket (𝓘(ℝ, ℝ).prod JF) (grwUnitTimeField (JF := JF) U F)
      (TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W) p = 0 := by
    rw [grwUnitTimeField_def]
    exact TauCeti.Manifold.mlieBracket_prodVectorField_horizontal_vertical hunit hW
  have htf := (g_grw.leviCivitaConnection.torsion_eq_zero_iff.mp
    g_grw.isLeviCivitaConnection_leviCivitaConnection.torsion) hdt hV
  rw [hbr, sub_eq_zero] at htf
  rw [htf]
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  rw [leviCivitaConnection_grwUnitTimeField, map_smul,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  refine Prod.ext ?_ ?_ <;> simp

variable
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]

private lemma leviCivitaConnection_prodVectorField_vertical (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ y (u w : TangentSpace JF y), gF.inner y u w = inner ℝ u w)
    {W : Π y : F, TangentSpace JF y} {p : U × F} (hW : MDiffAt (T% W) p.2)
    (z₂ : TangentSpace JF p.2) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let Z_hat := (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0, z₂)
    g_grw.leviCivitaConnection
        (TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W) p Z_hat =
      (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
        ((f p.1.1 * timeDeriv U (f ∘ Subtype.val) p.1 * inner ℝ z₂ (W p.2)) •
            openRealUnitField U p.1,
          CovariantDerivative.leviCivitaConnection JF F W p.2 z₂) := by
  intro g_grw Z_hat
  let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  have : IsContMDiffRiemannianBundle JF 1 EF (fun y : F ↦ TangentSpace JF y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h0_diff : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  have hZ₂ : MDiffAt (T% (FiberBundle.extend EF z₂)) p.2 :=
    mdifferentiableAt_extend JF EF (V := TangentSpace JF) z₂
  have hZhat_eq : TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
      (FiberBundle.extend EF z₂) p = Z_hat := by
    apply e.injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, e.apply_symm_apply]
    simp [extend_apply_self]
  apply g_grw.injective_apply_mdifferentiableAt_vectorField p
  ext V hV
  have hV₁ : MDiffAt (T% (FiberBundle.extend ℝ (e (V p)).1)) p.1 :=
    mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) (e (V p)).1
  have hV₂ : MDiffAt (T% (FiberBundle.extend EF (e (V p)).2)) p.2 :=
    mdifferentiableAt_extend JF EF (V := TangentSpace JF) (e (V p)).2
  have hV_eq : TauCeti.Manifold.prodVectorField (FiberBundle.extend ℝ (e (V p)).1)
      (FiberBundle.extend EF (e (V p)).2) p = V p := by
    apply e.injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    ext <;> simp [e, extend_apply_self]
  have hkos := g_grw.two_apply_leviCivitaConnection_eq_koszul
    (TauCeti.Manifold.mdifferentiableAt_prodVectorField h0_diff hZ₂)
    (TauCeti.Manifold.mdifferentiableAt_prodVectorField h0_diff hW)
    (TauCeti.Manifold.mdifferentiableAt_prodVectorField hV₁ hV₂)
  rw [hZhat_eq, hV_eq] at hkos
  conv_rhs at hkos => dsimp only [g_grw]; rw [grwWarpedMetric_def]
  rw [koszul_warpedNondegenerateMetric_prodVectorField (negTimeMetric U) hf
      (fun t ↦ (hf_pos t).ne') gF.toNondegenerateMetric h0_diff h0_diff hV₁ hZ₂ hW hV₂,
    ← (negTimeMetric U).two_apply_leviCivitaConnection_eq_koszul h0_diff h0_diff hV₁,
    (negTimeMetric U).leviCivitaConnection.isCovariantDerivativeOnUniv.zero,
    ← gF.toNondegenerateMetric.two_apply_leviCivitaConnection_eq_koszul hZ₂ hW hV₂,
    gF.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun y u w ↦ by rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hgF]) hW]
    at hkos
  simp only [Pi.zero_apply, zero_apply, map_zero, mul_zero, zero_mul, zero_add, zero_sub,
    extend_apply_self, mvfderiv_openReal_eq_mul_timeDeriv, Function.comp_apply] at hkos
  have hsym : gF.toNondegenerateMetric p.2 z₂ (W p.2) = inner ℝ z₂ (W p.2) := by
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hgF]
  have hsym2 : gF.toNondegenerateMetric p.2
      (CovariantDerivative.leviCivitaConnection JF F W p.2 z₂) (e (V p)).2 =
      inner ℝ (CovariantDerivative.leviCivitaConnection JF F W p.2 z₂) (e (V p)).2 := by
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hgF]
  rw [hsym, hsym2] at hkos
  have hrhs : g_grw p ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm
        ((f p.1.1 * timeDeriv U (f ∘ Subtype.val) p.1 * inner ℝ z₂ (W p.2)) •
            openRealUnitField U p.1,
          CovariantDerivative.leviCivitaConnection JF F W p.2 z₂)) (V p) =
      -(f p.1.1 * timeDeriv U (f ∘ Subtype.val) p.1 * inner ℝ z₂ (W p.2) *
          NormedSpace.fromTangentSpace p.1.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (e (V p)).1)) +
        f p.1.1 ^ 2 *
          inner ℝ (CovariantDerivative.leviCivitaConnection JF F W p.2 z₂) (e (V p)).2 := by
    rw [grwWarpedMetric_apply, (TauCeti.Manifold.tangentSpaceProdEquiv p).apply_symm_apply]
    simp only [map_smul, smul_eq_mul, fromTangentSpace_openRealUnitField, mul_one, hgF,
      Function.comp_apply, e]
  change g_grw p _ (V p) = g_grw p _ (V p)
  rw [hrhs]; linarith [hkos]

private lemma leviCivitaConnection_invSq_prodVectorField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ y (u w : TangentSpace JF y), gF.inner y u w = inner ℝ u w)
    {W : Π y : F, TangentSpace JF y} {p : U × F} (hW : MDiffAt (T% W) p.2)
    (Z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let t := p.1.1
    let z₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p Z).2
    let f' := timeDeriv U (f ∘ Subtype.val) p.1
    let dt := grwUnitTimeField (JF := JF) U F p
    let wVec := TauCeti.Manifold.prodVectorField
      (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W p
    let nablaW := (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0,
      CovariantDerivative.leviCivitaConnection JF F W p.2 z₂)
    g_grw.leviCivitaConnection ((fun q : U × F ↦ (f q.1.1 ^ 2)⁻¹) •
        TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W) p Z =
      (f' / f t ^ 3 * g_grw p Z wVec) • dt +
        (f' / f t ^ 3 * g_grw p Z dt) • wVec + (f t ^ 2)⁻¹ • nablaW := by
  intro g_grw t z₂ f' dt wVec nablaW
  have hfn : f t ≠ 0 := (hf_pos p.1).ne'
  let V : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q :=
    TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W
  have h0_diff : MDiffAt (T% (0 : Π s : U, TangentSpace 𝓘(ℝ, ℝ) s)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  have hV_diff : MDiffAt (T% V) p :=
    TauCeti.Manifold.mdifferentiableAt_prodVectorField h0_diff hW
  have hinv_diff : MDiffAt (fun q : U × F ↦ (f q.1.1 ^ 2)⁻¹) p :=
    (((hf p.1).mdifferentiableAt (by simp)).pow 2 |>.inv
      (pow_ne_zero 2 hfn)).comp p mdifferentiableAt_fst
  have hV_conn : g_grw.leviCivitaConnection V p Z =
      (-g_grw p Z dt * (f' / f t)) • wVec +
        (f t * f' * inner ℝ z₂ (W p.2)) • dt + nablaW := by
    conv_lhs => rw [tangent_split_grwUnitTimeField U hf hf_pos gF p Z]
    rw [map_add, map_smul, leviCivitaConnection_grwUnitTimeField_prodVectorField_vertical U hf
        hf_pos gF hW,
      leviCivitaConnection_prodVectorField_vertical U hf hf_pos gF hgF hW z₂]
    have he_split : (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
        ((f p.1.1 * timeDeriv U (f ∘ Subtype.val) p.1 * inner ℝ z₂ (W p.2)) •
            openRealUnitField U p.1,
          CovariantDerivative.leviCivitaConnection JF F W p.2 z₂) =
        (f t * f' * inner ℝ z₂ (W p.2)) • dt + nablaW := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
      rw [map_add, map_smul, (TauCeti.Manifold.tangentSpaceProdEquiv p).apply_symm_apply,
        (TauCeti.Manifold.tangentSpaceProdEquiv p).apply_symm_apply,
        tangentSpaceProdEquiv_grwUnitTimeField]
      ext <;> simp [t, f']
    rw [he_split, smul_smul, neg_mul, add_assoc]
  rw [g_grw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hV_diff hinv_diff trivial]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [show (fun q : U × F ↦ (f q.1.1 ^ 2)⁻¹) = (fun s : U ↦ (f s.1 ^ 2)⁻¹) ∘ Prod.fst from rfl,
    mvfderiv_openReal_fst U p Z gF hf hf_pos, timeDeriv_inv_sq U hf hf_pos p.1, hV_conn]
  have hZw : g_grw p Z wVec = f t ^ 2 * inner ℝ z₂ (W p.2) :=
    grwWarpedMetric_apply_prodVectorField_vertical U hf hf_pos gF hgF W p Z
  simp only [smul_add, smul_smul]
  change ((f t ^ 2)⁻¹ * (-g_grw p Z dt * (f' / f t))) • wVec +
      ((f t ^ 2)⁻¹ * (f t * f' * inner ℝ z₂ (W p.2))) • dt + (f t ^ 2)⁻¹ • nablaW +
      (-(g_grw p Z dt) * (-2 * f' / f t ^ 3)) • wVec = _
  rw [show ((f t ^ 2)⁻¹ * (-g_grw p Z dt * (f' / f t))) • wVec +
        ((f t ^ 2)⁻¹ * (f t * f' * inner ℝ z₂ (W p.2))) • dt + (f t ^ 2)⁻¹ • nablaW +
        (-(g_grw p Z dt) * (-2 * f' / f t ^ 3)) • wVec =
      ((f t ^ 2)⁻¹ * (f t * f' * inner ℝ z₂ (W p.2))) • dt +
        ((f t ^ 2)⁻¹ * (-g_grw p Z dt * (f' / f t)) +
          -(g_grw p Z dt) * (-2 * f' / f t ^ 3)) • wVec + (f t ^ 2)⁻¹ • nablaW from by
    rw [add_smul]; abel]
  congr 2
  · congr 1; rw [hZw]; field_simp [hfn]
  · congr 1; field_simp [hfn]; ring

/-- **Covariant derivative of `(1 / 2) ∇̄F` in a GRW spacetime (`\label{nablaxi}`, L350–354)**. -/
theorem leviCivitaConnection_halfGradNullcone (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) {r : F → ℝ}
    (hgF : ∀ y (u w : TangentSpace JF y), gF.inner y u w = inner ℝ u w)
    {p : U × F} (hr : ContMDiffAt JF 𝓘(ℝ) ∞ r p.2)
    (Z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let t := p.1.1
    let z₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p Z).2
    let f' := timeDeriv U (f ∘ Subtype.val) p.1
    let ctime := conformalTime f t₀ t
    let dt := grwUnitTimeField (JF := JF) U F p
    let Dr := TauCeti.Manifold.prodVectorField
      (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) (mgradient JF r) p
    let rDr := (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0,
      CovariantDerivative.leviCivitaConnection JF F (fun y ↦ r y • mgradient JF r y) p.2 z₂)
    g_grw.leviCivitaConnection (halfGradNullcone (JF := JF) U f t₀ r) p Z =
      (g_grw p Z dt / f t ^ 2 * (2 * f' * ctime - 1)) • dt +
        (f' * r p.2 / f t ^ 3) • (g_grw p Z Dr • dt + g_grw p Z dt • Dr) +
        (f' / f t ^ 2 * ctime) • Z + (f t ^ 2)⁻¹ • rDr := by
  intro g_grw t z₂ f' ctime dt Dr rDr
  have : IsManifold JF (∞ + 1) F := IsManifold.of_le (n := ∞) (by simp)
  let W : Π y : F, TangentSpace JF y := fun y ↦ r y • mgradient JF r y
  have hrDr_sm : MDiffAt (T% W) p.2 :=
    (hr.mdifferentiableAt (by simp)).smul_section
      ((contMDiffAt_mgradient (n := ∞) (hr.of_le (by simp))).mdifferentiableAt (by simp))
  let V : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q :=
    TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W
  have h0_diff : MDiffAt (T% (0 : Π s : U, TangentSpace 𝓘(ℝ, ℝ) s)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  have hV_diff : MDiffAt (T% V) p :=
    TauCeti.Manifold.mdifferentiableAt_prodVectorField h0_diff hrDr_sm
  have hdt_diff : MDiffAt (T% (grwUnitTimeField (JF := JF) U F)) p :=
    (contMDiff_grwUnitTimeField U p).mdifferentiableAt (by simp)
  have hphi_diff := mdifferentiableAt_grwPhi_fst (JF := JF) U hf hf_pos ht₀ p
  have hinv_diff : MDiffAt (fun q : U × F ↦ (f q.1.1 ^ 2)⁻¹) p :=
    (((hf p.1).mdifferentiableAt (by simp)).pow 2 |>.inv
      (pow_ne_zero 2 (hf_pos p.1).ne')).comp p mdifferentiableAt_fst
  have hsplit_half : halfGradNullcone (JF := JF) U f t₀ r =
      (fun q : U × F ↦ grwPhi f t₀ q.1.1) • grwUnitTimeField (JF := JF) U F +
        (fun q : U × F ↦ (f q.1.1 ^ 2)⁻¹) • V := by
    ext q
    change halfGradNullcone (JF := JF) U f t₀ r q =
      grwPhi f t₀ q.1.1 • grwUnitTimeField (JF := JF) U F q + (f q.1.1 ^ 2)⁻¹ • V q
    rw [halfGradNullcone_def]; congr 1
    rw [div_eq_mul_inv, mul_comm, mul_smul]; congr 1
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    rw [map_smul, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    simp [W]
  have hVp : TauCeti.Manifold.prodVectorField
      (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W p = r p.2 • Dr := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [map_smul, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    simp [W]
  rw [hsplit_half, g_grw.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      (hphi_diff.smul_section hdt_diff) (hinv_diff.smul_section hV_diff) trivial,
    add_apply, leviCivitaConnection_grwPhi_dt U hf hf_pos gF ht₀ p Z,
    leviCivitaConnection_invSq_prodVectorField U hf hf_pos gF hgF hrDr_sm Z, hVp,
    map_smul, smul_eq_mul, smul_smul]
  simp only [smul_add, smul_smul]
  have hr1 : f' / f t ^ 3 * (r p.2 * g_grw p Z Dr) = f' * r p.2 / f t ^ 3 * g_grw p Z Dr := by
    ring
  have hr2 : f' / f t ^ 3 * g_grw p Z dt * r p.2 = f' * r p.2 / f t ^ 3 * g_grw p Z dt := by
    ring
  dsimp only [g_grw, dt, Dr] at hr1 hr2 ⊢
  rw [hr1, hr2]; abel

/-- **Lorentzian product reduction (`\label{luis1}`, L387)**: for `f ≡ 1`, `U = ⊤`, `t₀ = 0`,
`∇̄_Z (halfGradNullcone) = -g_prod(Z, ∂_t) ∂_t + (0, ∇^F_{z₂}(r Dr))`. -/
theorem leviCivitaConnection_halfGradNullcone_product
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {r : F → ℝ}
    (hgF : ∀ y (u w : TangentSpace JF y), gF.inner y u w = inner ℝ u w)
    {p : (⊤ : Opens ℝ) × F} (hr : ContMDiffAt JF 𝓘(ℝ) ∞ r p.2)
    (Z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val :
        (⊤ : Opens ℝ) → ℝ) := contMDiff_const
    let g_prod := grwWarpedMetric ⊤ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val) hf
      (fun _ ↦ one_pos) gF
    let z₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p Z).2
    g_prod.leviCivitaConnection (halfGradNullcone (JF := JF) ⊤ (fun _ ↦ 1) 0 r) p Z =
      -g_prod p Z (grwUnitTimeField (JF := JF) ⊤ F p) • grwUnitTimeField (JF := JF) ⊤ F p +
        (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0,
          CovariantDerivative.leviCivitaConnection JF F (fun y ↦ r y • mgradient JF r y)
            p.2 z₂) := by
  intro hf g_prod z₂
  have : PreconnectedSpace (⊤ : Opens ℝ) :=
    isPreconnected_iff_preconnectedSpace.mp (by simpa using isPreconnected_univ (α := ℝ))
  have h_eq := leviCivitaConnection_halfGradNullcone (⊤ : Opens ℝ) hf (fun _ ↦ one_pos) gF
    (Set.mem_univ 0) hgF hr Z
  have htd : timeDeriv (⊤ : Opens ℝ) ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val) p.1 = 0 := by
    rw [show ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val : (⊤ : Opens ℝ) → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
      timeDeriv_def, mvfderiv_const, zero_apply]
  rw [htd] at h_eq
  dsimp only at h_eq
  simp only [zero_mul, mul_zero, zero_sub, mul_neg, mul_one, one_pow, div_one, zero_smul,
    add_zero, inv_one, one_smul] at h_eq
  rw [h_eq, neg_smul]

end AmbientHalfGrad

section SharedHelpers

/-- `PreconnectedSpace` witness for `(⊤ : Opens ℝ)`. -/
lemma preconnectedSpace_top_opens : PreconnectedSpace (⊤ : Opens ℝ) :=
  isPreconnected_iff_preconnectedSpace.mp (by simpa using isPreconnected_univ (α := ℝ))

/-- Tangential projection of `grwNullXi` vanishes under pointwise `MDifferentiableAt` of `r`. -/
lemma tanProj_grwNullXi_eq_zero_of_mdiff
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
    {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
    {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) {r : F → ℝ} {ψ : S → U × F}
    (hψ_diff : MDifferentiable I_S (𝓘(ℝ, ℝ).prod JF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ r)
    (hgF : ∀ y (u w : TangentSpace JF y), gF.inner y u w = inner ℝ u w)
    (hr : ∀ q, MDifferentiableAt JF 𝓘(ℝ) r (spacelikeCoord U ψ q)) (p : S) :
    tanProj I_S (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ p
      (grwNullXi (JF := JF) U f t₀ r ψ p) = 0 := by
  have hrp : MDifferentiableAt JF 𝓘(ℝ) r (ψ p).2 := spacelikeCoord_def U ψ p ▸ hr p
  have hpot_diff := mdifferentiableAt_nullconePotential hf hf_pos ht₀ hrp
  rw [tanProj_eq_zero_iff]; intro v
  rw [grwNullXi_def, grwWarpedMetric_halfGradNullcone_eq_half_mvfderiv U hf hf_pos gF ht₀
      (hgF (ψ p).2) hrp, ← mvfderiv_comp_apply p hpot_diff (hψ_diff p) v,
    show (nullconePotential f t₀ r ∘ ψ) = fun _ ↦ (0 : ℝ) from
      funext fun q ↦ (mem_grwFutureNullcone.mp (hcone q)).1,
    mvfderiv_const, zero_apply, mul_zero]

end SharedHelpers

end Papers.arxiv_2508_13852

end
