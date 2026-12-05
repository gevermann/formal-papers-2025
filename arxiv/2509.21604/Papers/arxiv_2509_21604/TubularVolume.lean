module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2509_21604.RegularHypersurface
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tubular Volume Element (`Proposition 2.2`)

Section 2 (`Proposition 2.2`) of Alexey Elokhin, *Asymptotics
for a class of singular integrals of quotients with highly degenerate denominators*
(`arXiv:2509.21604v1`), `integrals_en_7_.tex` lines 237–276:

* `Papers.arxiv_2509_21604.tubular_lintegral_eq`: the tubular change-of-variables formula
  `dx = \|N_\xi\| \mu_\xi(\theta) \, d\theta \, m(d\xi)` (`Proposition 2.2`).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section TubularIntegration

variable {d : ℕ}

private def splitIndexEquiv (d : ℕ) (hd : 1 ≤ d) : (Fin (d - 1) ⊕ Unit) ≃ Fin d :=
  (Equiv.sumCongr (Equiv.refl (Fin (d - 1))) (Equiv.ofUnique Unit (Fin 1))).trans
    (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hd)))

private def coordBasis (d : ℕ) : Basis (Fin (d - 1)) ℝ (Fin (d - 1) → ℝ) :=
  (Module.finBasis ℝ (Fin (d - 1) → ℝ)).reindex (finCongr (Module.finrank_fin_fun ℝ))

private def splitSourceBasis (d : ℕ) :
    Basis (Fin (d - 1) ⊕ Unit) ℝ ((Fin (d - 1) → ℝ) × ℝ) :=
  (coordBasis d).prod (Module.Basis.singleton Unit ℝ)

private def coordSplitEquiv (d : ℕ) (hd : 1 ≤ d) :
    ((Fin (d - 1) → ℝ) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (splitSourceBasis d).equiv (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (splitIndexEquiv d hd)

private lemma coordSplitEquiv_measurePreserving (d : ℕ) (hd : 1 ≤ d) :
    MeasurePreserving (coordSplitEquiv d hd)
      ((Module.finBasis ℝ (Fin (d - 1) → ℝ)).addHaar.prod volume) volume := by
  let eCL : ((Fin (d - 1) → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (coordSplitEquiv d hd).toContinuousLinearEquiv
  have hunit_haar : (Module.Basis.singleton Unit ℝ).addHaar = volume := by
    rw [Module.Basis.addHaar_eq_iff, Module.Basis.coe_parallelepiped]
    have hpar : parallelepiped (⇑(Module.Basis.singleton Unit ℝ)) = Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [parallelepiped, Module.Basis.singleton_apply, Fintype.sum_unique, smul_eq_mul,
        mul_one, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨ht0 (), ht1 ()⟩
      · rintro ⟨hx0, hx1⟩; exact ⟨fun _ ↦ x, ⟨fun _ ↦ hx0, fun _ ↦ hx1⟩, rfl⟩
    rw [hpar, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hsrc_haar : (splitSourceBasis d).addHaar =
      (Module.finBasis ℝ (Fin (d - 1) → ℝ)).addHaar.prod volume := by
    simp only [splitSourceBasis, coordBasis, Module.Basis.prod_addHaar,
      Module.Basis.addHaar_reindex, hunit_haar]
  have hmap_basis : (splitSourceBasis d).map (coordSplitEquiv d hd) =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.reindex (splitIndexEquiv d hd).symm := by
    ext k
    simp [coordSplitEquiv, Module.Basis.reindex_apply]
  have hmap_eq : Measure.map (coordSplitEquiv d hd)
      ((Module.finBasis ℝ (Fin (d - 1) → ℝ)).addHaar.prod volume) = volume := by
    rw [← hsrc_haar]
    change Measure.map eCL (splitSourceBasis d).addHaar = volume
    rw [Module.Basis.map_addHaar]
    change ((splitSourceBasis d).map (coordSplitEquiv d hd)).addHaar = volume
    rw [hmap_basis, Module.Basis.addHaar_reindex,
      (EuclideanSpace.basisFun (Fin d) ℝ).addHaar_eq_volume]
  exact ⟨eCL.continuous.measurable, hmap_eq⟩

private lemma normalParamMap_chart_jac_det
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hd : 1 ≤ d)
    (α : regularZeroEuclidean D Ω)
    {η : Fin (d - 1) → ℝ}
    (hη : let _ := euclideanHypersurfaceChartedSpace hD hΩ
      η ∈ (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α).target)
    {θ : ℝ} (hμ : 0 < normalJacobianFactor Ω
      (let _ := euclideanHypersurfaceChartedSpace hD hΩ
       ((extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α).symm η).1) θ) :
    let _ := euclideanHypersurfaceChartedSpace hD hΩ
    have _ := isManifold_regularZeroEuclidean hD hΩ
    have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
      (isManifold_regularZeroEuclidean hD hΩ).of_le (by norm_cast)
    let _ : RiemannianBundle
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      ⟨(euclideanHypersurfaceMetric hD hΩ).toRiemannianMetric⟩
    let e := extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α
    let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ normalParamMap Ω (((e.symm ((coordSplitEquiv d hd).symm z).1).1),
        ((coordSplitEquiv d hd).symm z).2)
    |(fderiv ℝ Ψ (coordSplitEquiv d hd (η, θ))).det| =
      normalJacobianFactor Ω (e.symm η).1 θ * ‖normalVec Ω (e.symm η).1‖ *
        chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η) := by
  classical
  dsimp only
  let _ := euclideanHypersurfaceChartedSpace hD hΩ
  have _ := isManifold_regularZeroEuclidean hD hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
    (isManifold_regularZeroEuclidean hD hΩ).of_le (by norm_cast)
  let _ : RiemannianBundle
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨(euclideanHypersurfaceMetric hD hΩ).toRiemannianMetric⟩
  let e := extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α
  let y := e.symm η
  let φ : (Fin (d - 1) → ℝ) → EuclideanSpace ℝ (Fin d) := fun u ↦ (e.symm u).1
  have hy_mem : y.1 ∈ D ∧ Ω y.1 = 0 ∧ gradient Ω y.1 ≠ 0 := mem_regularZeroEuclidean.mp y.2
  have hN_ne : normalVec Ω y.1 ≠ 0 := hy_mem.2.2
  have hdim_tan : finrank ℝ (tangentHyperplane Ω y.1) = d - 1 := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    change finrank ℝ (Submodule.span ℝ {normalVec Ω y.1})ᗮ = d - 1
    rw [Submodule.finrank_orthogonal_span_singleton (n := d - 1) hN_ne]
  let u : OrthonormalBasis (Fin (d - 1)) ℝ (tangentHyperplane Ω y.1) :=
    (stdOrthonormalBasis ℝ (tangentHyperplane Ω y.1)).reindex (finCongr hdim_tan)
  have hu_orth_N : ∀ i : Fin (d - 1), inner ℝ (u i).1 (unitNormalVec Ω y.1) = 0 := by
    intro i
    have hmem : (u i).1 ∈ (Submodule.span ℝ {normalVec Ω y.1})ᗮ := (u i).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    change inner ℝ (u i).1 (‖normalVec Ω y.1‖⁻¹ • normalVec Ω y.1) = 0
    rw [inner_smul_right, hmem, mul_zero]
  let v_orth : Fin (d - 1) ⊕ Unit → EuclideanSpace ℝ (Fin d) :=
    Sum.elim (fun i ↦ (u i).1) (fun _ ↦ unitNormalVec Ω y.1)
  have hv_orthonorm : Orthonormal ℝ v_orth := by
    rw [orthonormal_iff_ite]
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · simp only [v_orth, Sum.elim_inl, Sum.inl.injEq]
      exact orthonormal_iff_ite.mp u.orthonormal i j
    · simp only [v_orth, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact hu_orth_N i
    · simp only [v_orth, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      exact hu_orth_N j
    · simp only [v_orth, Sum.elim_inr, ↓reduceIte, real_inner_self_eq_norm_sq]
      change ‖‖normalVec Ω y.1‖⁻¹ • normalVec Ω y.1‖ ^ 2 = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN_ne), one_pow]
  let b_orth : OrthonormalBasis (Fin (d - 1) ⊕ Unit) ℝ (EuclideanSpace ℝ (Fin d)) :=
    OrthonormalBasis.mk hv_orthonorm
      (hv_orthonorm.linearIndependent.span_eq_top_of_card_eq_finrank (by simp; omega)).ge
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ normalParamMap Ω (((e.symm ((coordSplitEquiv d hd).symm z).1).1),
      ((coordSplitEquiv d hd).symm z).2)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fderiv ℝ Ψ (coordSplitEquiv d hd (η, θ))
  have hφ_cd : ContDiffAt ℝ 5 φ η := by
    have hemb := isSmoothEmbedding_coe_regularZeroEuclidean hD hΩ
    have hcont : ContMDiffAt 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 5
        (Subtype.val ∘ e.symm) η := by
      refine (hemb.contMDiff (e.symm η)).comp η ?_
      have hsymm := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 5) α
      exact hsymm.contMDiffAt ((isOpen_extChartAt_target α).mem_nhds hη)
    exact contMDiffAt_iff_contDiffAt.mp hcont
  have hφ_tan : ∀ w : Fin (d - 1) → ℝ, fderiv ℝ φ η w ∈ tangentHyperplane Ω y.1 := by
    intro w
    change fderiv ℝ φ η w ∈ (Submodule.span ℝ {normalVec Ω y.1})ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hzero : ∀ᶠ η' in 𝓝 η, (Ω ∘ φ) η' = 0 := by
      filter_upwards [(isOpen_extChartAt_target α).mem_nhds hη] with η' hη'
      exact (mem_regularZeroEuclidean.mp (e.symm η').2).2.1
    have hd0 : fderiv ℝ (Ω ∘ φ) η = 0 := (Filter.EventuallyEq.fderiv_eq hzero).trans (by simp)
    have hcomp : fderiv ℝ (Ω ∘ φ) η = (fderiv ℝ Ω y.1).comp (fderiv ℝ φ η) :=
      fderiv_comp η ((hΩ.differentiable (by decide)).differentiableAt (x := y.1))
        (hφ_cd.differentiableAt (by decide))
    have happly : fderiv ℝ Ω y.1 (fderiv ℝ φ η w) = 0 := by
      have := congrArg (· w) (hd0.symm.trans hcomp)
      simpa using this.symm
    rw [real_inner_comm]
    change inner ℝ (gradient Ω y.1) (fderiv ℝ φ η w) = 0
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    exact happly
  let M_Q : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
    LinearMap.toMatrix u.toBasis u.toBasis (normalJacobianOp Ω y.1 θ)
  let M_φ : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
    Matrix.of fun i j ↦ inner ℝ (u i).1 (fderiv ℝ φ η (coordBasis d j))
  let C_blk : Matrix Unit (Fin (d - 1)) ℝ :=
    Matrix.of fun _ j ↦ inner ℝ (unitNormalVec Ω y.1)
      (L (coordSplitEquiv d hd (coordBasis d j, 0)))
  let D_blk : Matrix Unit Unit ℝ :=
    Matrix.of fun _ _ ↦ ‖normalVec Ω y.1‖
  let b_src : OrthonormalBasis (Fin (d - 1) ⊕ Unit) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).reindex (splitIndexEquiv d hd).symm
  have hb_src_eq : ∀ k, b_src k = coordSplitEquiv d hd (splitSourceBasis d k) := by
    intro k
    simp [b_src, coordSplitEquiv, Basis.equiv_apply]
  have hL_mat : LinearMap.toMatrix b_src.toBasis b_orth.toBasis L.toLinearMap =
      Matrix.fromBlocks (M_Q * M_φ) 0 C_blk D_blk := by
    have hgrad_cd : ContDiff ℝ 4 (gradient Ω) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        (hΩ.fderiv_right (by norm_cast : (4 : WithTop ℕ∞) + 1 ≤ 5))
    have hL_eval : ∀ (w : Fin (d - 1) → ℝ) (τ : ℝ),
        L (coordSplitEquiv d hd (w, τ)) =
          fderiv ℝ φ η w + θ • hessianOp Ω y.1 (fderiv ℝ φ η w) + τ • normalVec Ω y.1 := by
      intro w τ
      let g : ((Fin (d - 1) → ℝ) × ℝ) → EuclideanSpace ℝ (Fin d) :=
        fun p ↦ normalParamMap Ω (φ p.1, p.2)
      have hg_deriv : HasFDerivAt g
          ((fderiv ℝ φ η).comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ) +
            θ • ((fderiv ℝ (gradient Ω) y.1).comp
              ((fderiv ℝ φ η).comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ))) +
            (ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).smulRight (gradient Ω y.1))
          (η, θ) := by
        have h1 : HasFDerivAt (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ φ p.1)
            ((fderiv ℝ φ η).comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ)) (η, θ) :=
          HasFDerivAt.comp (x := (η, θ)) (g := φ) (f := Prod.fst)
            (hφ_cd.differentiableAt (by decide)).hasFDerivAt hasFDerivAt_fst
        have h2 : HasFDerivAt (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ gradient Ω (φ p.1))
            ((fderiv ℝ (gradient Ω) y.1).comp
              ((fderiv ℝ φ η).comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ))) (η, θ) := by
          change HasFDerivAt (gradient Ω ∘ fun p : (Fin (d - 1) → ℝ) × ℝ ↦ φ p.1) _ (η, θ)
          exact HasFDerivAt.comp (x := (η, θ)) (g := gradient Ω) (f := fun p ↦ φ p.1)
            ((hgrad_cd.differentiable (by decide)).differentiableAt (x := φ η)).hasFDerivAt h1
        have h3 : HasFDerivAt (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ p.2 • gradient Ω (φ p.1))
            (θ • ((fderiv ℝ (gradient Ω) y.1).comp
              ((fderiv ℝ φ η).comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ))) +
            (ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).smulRight (gradient Ω y.1))
            (η, θ) :=
          (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ) (p := (η, θ))).smul h2
        exact (h1.add h3).congr_fderiv (add_assoc _ _ _).symm
      let Lsymm := (coordSplitEquiv d hd).symm.toContinuousLinearEquiv
      have hΨ_eq : Ψ = g ∘ ⇑Lsymm := rfl
      have hL_eq : L = (fderiv ℝ g (η, θ)).comp Lsymm.toContinuousLinearMap := by
        have hsymm_eval : Lsymm (coordSplitEquiv d hd (η, θ)) = (η, θ) :=
          LinearEquiv.symm_apply_apply (coordSplitEquiv d hd) (η, θ)
        have hdiff_g : DifferentiableAt ℝ g (Lsymm (coordSplitEquiv d hd (η, θ))) := by
          rw [hsymm_eval]
          exact hg_deriv.differentiableAt
        change fderiv ℝ Ψ (coordSplitEquiv d hd (η, θ)) = _
        rw [hΨ_eq, fderiv_comp (coordSplitEquiv d hd (η, θ)) hdiff_g Lsymm.differentiableAt,
          hsymm_eval, ContinuousLinearEquiv.fderiv]
      rw [hL_eq, ContinuousLinearMap.comp_apply]
      have hsymm_wt : Lsymm (coordSplitEquiv d hd (w, τ)) = (w, τ) :=
        LinearEquiv.symm_apply_apply (coordSplitEquiv d hd) (w, τ)
      change (fderiv ℝ g (η, θ)) (Lsymm (coordSplitEquiv d hd (w, τ))) = _
      rw [hsymm_wt, hg_deriv.fderiv]
      have hfderiv_grad : fderiv ℝ (gradient Ω) y.1 = (hessianOp Ω y.1).toContinuousLinearMap := by
        ext v
        let iso :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
        have hdual : gradient Ω = iso ∘ fderiv ℝ Ω := rfl
        have hdiff_df : DifferentiableAt ℝ (fderiv ℝ Ω) y.1 :=
          ((hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 5)).differentiable
            (by decide)).differentiableAt
        rw [hdual, fderiv_comp y.1 iso.differentiableAt hdiff_df, iso.fderiv]
        rfl
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', hfderiv_grad,
        LinearMap.coe_toContinuousLinearMap']
      rfl
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hb_src_eq,
        splitSourceBasis, Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inl,
        LinearMap.coe_inl, Matrix.fromBlocks_apply₁₁]
      rw [b_orth.coe_toBasis_repr_apply, b_orth.repr_apply_apply]
      dsimp only [b_orth]
      rw [OrthonormalBasis.coe_mk]
      simp only [v_orth, Sum.elim_inl]
      have hLj := hL_eval (coordBasis d j) 0
      rw [zero_smul, add_zero] at hLj
      change inner ℝ (u i).1 (L ((coordSplitEquiv d hd) ((coordBasis d) j, 0))) = (M_Q * M_φ) i j
      rw [hLj]
      simp only [Matrix.mul_apply, M_Q, M_φ, Matrix.of_apply,
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
      let tv : tangentHyperplane Ω y.1 :=
        ⟨fderiv ℝ φ η (coordBasis d j), hφ_tan (coordBasis d j)⟩
      have hproj_inner : inner ℝ (u i).1 (tv.1 + θ • hessianOp Ω y.1 tv.1) =
          inner ℝ (u i) (normalJacobianOp Ω y.1 θ tv) := by
        change inner ℝ (u i).1 (tv.1 + θ • hessianOp Ω y.1 tv.1) =
          inner ℝ (u i) (tv + θ • ((tangentHyperplane Ω y.1).orthogonalProjectionOnto
            (hessianOp Ω y.1 tv.1)))
        simp only [inner_add_right, inner_smul_right]
        congr 2
        exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u i) _).symm
      rw [hproj_inner, ← u.sum_repr tv]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right,
        u.coe_toBasis_repr_apply, u.repr_apply_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact mul_comm _ _
    · simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hb_src_eq,
        splitSourceBasis, Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inr,
        LinearMap.coe_inr, Basis.singleton_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [b_orth.coe_toBasis_repr_apply, b_orth.repr_apply_apply]
      dsimp only [b_orth]
      rw [OrthonormalBasis.coe_mk]
      have hL1 := hL_eval 0 1
      simp only [map_zero, smul_zero, add_zero, zero_add, one_smul] at hL1
      change inner ℝ (v_orth (Sum.inl i)) (L ((coordSplitEquiv d hd) (0, 1))) = 0
      rw [hL1]
      simp only [v_orth, Sum.elim_inl]
      have hmem : (u i).1 ∈ (Submodule.span ℝ {normalVec Ω y.1})ᗮ := (u i).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      exact hmem
    · simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hb_src_eq,
        splitSourceBasis, Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inl,
        LinearMap.coe_inl, Matrix.fromBlocks_apply₂₁, C_blk, Matrix.of_apply]
      rw [b_orth.coe_toBasis_repr_apply, b_orth.repr_apply_apply]
      dsimp only [b_orth]
      rw [OrthonormalBasis.coe_mk]
      simp only [v_orth, Sum.elim_inr]
      rfl
    · simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hb_src_eq,
        splitSourceBasis, Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inr,
        LinearMap.coe_inr, Basis.singleton_apply, Matrix.fromBlocks_apply₂₂, D_blk, Matrix.of_apply]
      rw [b_orth.coe_toBasis_repr_apply, b_orth.repr_apply_apply]
      dsimp only [b_orth]
      rw [OrthonormalBasis.coe_mk]
      have hL1 := hL_eval 0 1
      simp only [map_zero, smul_zero, add_zero, zero_add, one_smul] at hL1
      change inner ℝ (v_orth (Sum.inr _)) (L ((coordSplitEquiv d hd) (0, 1))) = ‖normalVec Ω y.1‖
      rw [hL1]
      simp only [v_orth, Sum.elim_inr]
      change inner ℝ (‖normalVec Ω y.1‖⁻¹ • normalVec Ω y.1) (normalVec Ω y.1) = ‖normalVec Ω y.1‖
      rw [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN_ne), one_mul]
  have hdet_L : |L.det| = |M_Q.det * M_φ.det * ‖normalVec Ω y.1‖| := by
    let U_orth : Matrix (Fin (d - 1) ⊕ Unit) (Fin (d - 1) ⊕ Unit) ℝ :=
      b_orth.toBasis.toMatrix b_src.toBasis
    have hU_orth_sq : U_orth.det ^ 2 = 1 := by
      have hid : U_orth.transpose * U_orth = 1 := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, U_orth, Basis.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          Matrix.one_apply]
        have hsum : ∑ x, (b_orth.repr (b_src p)).ofLp x * (b_orth.repr (b_src q)).ofLp x =
            ∑ x, inner ℝ (b_src p) (b_orth x) * inner ℝ (b_orth x) (b_src q) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [b_orth.repr_apply_apply, b_orth.repr_apply_apply, real_inner_comm (b_orth x)]
        rw [hsum, b_orth.sum_inner_mul_inner]
        exact (orthonormal_iff_ite.mp b_src.orthonormal) p q
      calc U_orth.det ^ 2 = U_orth.transpose.det * U_orth.det := by
            rw [sq, Matrix.det_transpose]
        _ = (U_orth.transpose * U_orth).det := (Matrix.det_mul _ _).symm
        _ = (1 : Matrix (Fin (d - 1) ⊕ Unit) (Fin (d - 1) ⊕ Unit) ℝ).det := by rw [hid]
        _ = 1 := Matrix.det_one
    have hU_abs : |U_orth.det| = 1 := by
      nlinarith [abs_nonneg U_orth.det, sq_abs U_orth.det]
    have hmat_mul : LinearMap.toMatrix b_src.toBasis b_orth.toBasis L.toLinearMap =
        U_orth * LinearMap.toMatrix b_src.toBasis b_src.toBasis L.toLinearMap := by
      ext p q
      simp only [LinearMap.toMatrix_apply, Matrix.mul_apply, U_orth, Basis.toMatrix_apply]
      have hrepr : b_orth.toBasis.repr (L.toLinearMap (b_src.toBasis q)) =
          Matrix.mulVec (b_orth.toBasis.toMatrix b_src.toBasis)
            (b_src.toBasis.repr (L.toLinearMap (b_src.toBasis q))) :=
        (b_src.toBasis.toMatrix_mulVec_repr b_orth.toBasis
          (L.toLinearMap (b_src.toBasis q))).symm
      exact congrFun hrepr p
    have habs1 : |L.det| =
        |(LinearMap.toMatrix b_src.toBasis b_orth.toBasis L.toLinearMap).det| := by
      rw [hmat_mul, Matrix.det_mul, LinearMap.det_toMatrix, abs_mul, hU_abs, one_mul]
    rw [habs1, hL_mat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul]
    have hD_det : D_blk.det = ‖normalVec Ω y.1‖ := by
      simp [D_blk, Matrix.det_unique]
    rw [hD_det]
  have hMQ : M_Q.det = normalJacobianFactor Ω y.1 θ := by
    change (LinearMap.toMatrix u.toBasis u.toBasis (normalJacobianOp Ω y.1 θ)).det =
      (normalJacobianOp Ω y.1 θ).det
    exact LinearMap.det_toMatrix u.toBasis (normalJacobianOp Ω y.1 θ)
  have hMφ : |M_φ.det| = chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α y := by
    have hsq : M_φ.det ^ 2 = (chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α y) ^ 2 := by
      have hdet_sq : M_φ.det ^ 2 = (M_φ.transpose * M_φ).det := by
        rw [sq, Matrix.det_mul, Matrix.det_transpose]
      rw [chartVolumeDensity_sq (I := 𝓘(ℝ, Fin (d - 1) → ℝ)), hdet_sq]
      let σ : Fin (d - 1) ≃ Fin (Module.finrank ℝ (Fin (d - 1) → ℝ)) :=
        (finCongr (Module.finrank_fin_fun ℝ)).symm
      rw [← Matrix.det_reindex_self σ.symm (chartGramMatrix (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α y)]
      congr 1
      ext i j
      let vi : tangentHyperplane Ω y.1 := ⟨fderiv ℝ φ η (coordBasis d i), hφ_tan (coordBasis d i)⟩
      let vj : tangentHyperplane Ω y.1 := ⟨fderiv ℝ φ η (coordBasis d j), hφ_tan (coordBasis d j)⟩
      change ∑ k : Fin (d - 1), inner ℝ (u k).1 vi.1 * inner ℝ (u k).1 vj.1 =
        chartGramMatrix (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α y (σ i) (σ j)
      have hinner_u : ∑ k : Fin (d - 1), inner ℝ (u k).1 vi.1 * inner ℝ (u k).1 vj.1 =
          inner ℝ vi vj := by
        convert u.sum_inner_mul_inner vi vj using 2 with k
        congr 1
        exact (real_inner_comm (u k) vi).symm
      rw [hinner_u, chartGramMatrix_apply]
      have hleft : e y = η := e.right_inv hη
      have hcoord_deriv : ∀ (k : Fin (d - 1)),
          mvfderiv 𝓘(ℝ, Fin (d - 1) → ℝ)
            (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) y
            (chartLocalFrame (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (σ k) y) =
            fderiv ℝ φ η (coordBasis d k) := by
        intro k
        refine PiLp.ext fun m ↦ ?_
        let projM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m).toContinuousLinearMap
        have hval_diff : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
            (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) y :=
          ((isSmoothEmbedding_coe_regularZeroEuclidean hD hΩ).contMDiff y).mdifferentiableAt
            (by norm_cast)
        have hproj_lhs : (mvfderiv 𝓘(ℝ, Fin (d - 1) → ℝ)
            (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) y
            (chartLocalFrame (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (σ k) y)).ofLp m =
            mvfderiv 𝓘(ℝ, Fin (d - 1) → ℝ)
              (fun z : regularZeroEuclidean D Ω ↦ (z.1).ofLp m) y
              (chartLocalFrame (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (σ k) y) := by
          have hcomp := mvfderiv_comp_apply_of_differentiableAt (φ := projM)
            (g := (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)))
            projM.differentiableAt hval_diff
            (chartLocalFrame (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (σ k) y)
          rw [projM.hasFDerivAt.fderiv] at hcomp
          exact hcomp.symm
        have hscalar_diff : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ)
            (fun z : regularZeroEuclidean D Ω ↦ (z.1).ofLp m) y :=
          (projM.contMDiff.contMDiffAt.mdifferentiableAt (by norm_cast : (1 : ℕ∞ω) ≠ 0)).comp
            y hval_diff
        have hy_src : y ∈ (chartAt (Fin (d - 1) → ℝ) α).source := by
          dsimp only [y, e]
          rw [← extChartAt_source (I := 𝓘(ℝ, Fin (d - 1) → ℝ))]
          exact (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α).map_target hη
        have h1 := mvfderiv_chartLocalFrame (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α
          hy_src hscalar_diff (σ k)
        rw [hleft] at h1
        have hb_eq : Module.finBasis ℝ (Fin (d - 1) → ℝ) (σ k) = coordBasis d k := by
          simp [coordBasis, σ, Module.Basis.reindex_apply]
        rw [hb_eq] at h1
        have hproj_rhs : fderiv ℝ ((fun z : regularZeroEuclidean D Ω ↦ (z.1).ofLp m) ∘
            (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α).symm) η (coordBasis d k) =
            (fderiv ℝ φ η (coordBasis d k)).ofLp m := by
          change fderiv ℝ (projM ∘ φ) η (coordBasis d k) = _
          rw [fderiv_comp η projM.differentiableAt (hφ_cd.differentiableAt (by decide)),
            projM.fderiv]
          rfl
        rw [hproj_lhs, h1, hproj_rhs]
      have hmf := hcoord_deriv i
      have hmfj := hcoord_deriv j
      change inner ℝ vi.1 vj.1 =
        (euclideanHypersurfaceMetric hD hΩ).inner y
          (chartLocalFrame (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (σ i) y)
          (chartLocalFrame (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (σ j) y)
      rw [euclideanHypersurfaceMetric_inner hD hΩ, hmf, hmfj]
    have hnonneg := chartVolumeDensity_nonneg (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α y
    nlinarith [abs_nonneg M_φ.det, sq_abs M_φ.det]
  change |L.det| = normalJacobianFactor Ω y.1 θ * ‖normalVec Ω y.1‖ *
    chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α y
  rw [hdet_L, hMQ, abs_mul, abs_mul, abs_of_pos hμ, abs_norm, hMφ]
  dsimp only [y]
  ring

private lemma tubular_chart_piece_eq
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hd : 1 ≤ d)
    {Θ : ℝ} (_hΘ0 : 0 < Θ)
    (hinj : InjOn (normalParamMap Ω) (regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ))
    (hμ_pos_all : ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ, 0 < normalJacobianFactor Ω x₀ θ)
    (α : regularZeroEuclidean D Ω)
    {S : Set (regularZeroEuclidean D Ω)}
    (hS_meas : MeasurableSet[borel (regularZeroEuclidean D Ω)] S)
    (hS_sub : let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
      S ⊆ (chartAt (Fin (d - 1) → ℝ) α).source)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
    let T : Set (EuclideanSpace ℝ (Fin d)) :=
      {x ∈ D | ∃ y ∈ S, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}
    MeasurableSet T ∧
      ∫⁻ x in T, f x =
        ∫⁻ y in S, (∫⁻ θ in Ioo (-Θ) Θ,
          D.indicator (fun z ↦
            ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
            (normalParamMap Ω (y.1, θ)) ∂volume)
        ∂euclideanHypersurfaceMeasure hD_open hΩ := by
  classical
  dsimp only
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  have _ := isManifold_regularZeroEuclidean hD_open hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
    (isManifold_regularZeroEuclidean hD_open hΩ).of_le (by norm_cast)
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  let _ : RiemannianBundle
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨(euclideanHypersurfaceMetric hD_open hΩ).toRiemannianMetric⟩
  have h2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨fun y ↦ (euclideanHypersurfaceMetric hD_open hΩ).inner y,
      (euclideanHypersurfaceMetric hD_open hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    (h2.of_le zero_le_two).toIsContinuousRiemannianBundle
  let e := extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α
  have hS_sub' : S ⊆ e.source := by simpa only [e, extChartAt_source] using hS_sub
  let A := e '' S
  have hA_meas : MeasurableSet A := hS_meas.image_extChartAt α hS_sub'
  have hA_target : A ⊆ e.target := e.image_source_eq_target.subset.trans' (image_mono hS_sub')
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ normalParamMap Ω (((e.symm ((coordSplitEquiv d hd).symm z).1).1),
      ((coordSplitEquiv d hd).symm z).2)
  let W₀ : Set ((Fin (d - 1) → ℝ) × ℝ) :=
    (A ×ˢ Ioo (-Θ) Θ) ∩
      (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ normalParamMap Ω ((e.symm p.1).1, p.2)) ⁻¹' D
  let W : Set (EuclideanSpace ℝ (Fin d)) := (coordSplitEquiv d hd) '' W₀
  have hgrad_cd : ContDiff ℝ 4 (gradient Ω) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hΩ.fderiv_right (by norm_cast : (4 : WithTop ℕ∞) + 1 ≤ 5))
  have hsymm_cont : ContinuousOn (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ (e.symm p.1).1)
      (e.target ×ˢ univ) :=
    continuous_subtype_val.comp_continuousOn
      ((continuousOn_extChartAt_symm α).comp continuous_fst.continuousOn (fun _ hp ↦ hp.1))
  have hmap_cont : ContinuousOn
      (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ normalParamMap Ω ((e.symm p.1).1, p.2))
      (e.target ×ˢ univ) := by
    change ContinuousOn (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
      (e.symm p.1).1 + p.2 • gradient Ω (e.symm p.1).1) (e.target ×ˢ univ)
    exact hsymm_cont.add
      (continuous_snd.continuousOn.smul (hgrad_cd.continuous.comp_continuousOn hsymm_cont))
  have hW₀_meas : MeasurableSet W₀ := by
    have hopen_pre := hmap_cont.isOpen_inter_preimage
      ((isOpen_extChartAt_target α).prod isOpen_univ) hD_open
    have heq_set : W₀ = (A ×ˢ Ioo (-Θ) Θ) ∩ ((e.target ×ˢ univ) ∩
        (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ normalParamMap Ω ((e.symm p.1).1, p.2)) ⁻¹' D) := by
      ext ⟨η, θ⟩
      simp only [W₀, mem_inter_iff, mem_prod, mem_univ, and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨hA_target h1.1, h2⟩⟩, fun ⟨h1, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq_set]
    exact (hA_meas.prod measurableSet_Ioo).inter hopen_pre.measurableSet
  have hW_meas : MeasurableSet W := by
    have hmeas_emb := (coordSplitEquiv d hd).toContinuousLinearEquiv.toHomeomorph
      |>.isClosedEmbedding.measurableEmbedding
    exact hmeas_emb.measurableSet_image.mpr hW₀_meas
  let T : Set (EuclideanSpace ℝ (Fin d)) :=
    {x ∈ D | ∃ y ∈ S, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}
  have hΨ_image : Ψ '' W = T := by
    ext x
    simp only [Ψ, W, W₀, T, mem_image, mem_inter_iff, mem_prod, mem_preimage]
    constructor
    · rintro ⟨_, ⟨⟨η, θ⟩, ⟨⟨⟨y, hyS, rfl⟩, hθ⟩, hxD⟩, rfl⟩, rfl⟩
      simp only [LinearEquiv.symm_apply_apply] at hxD ⊢
      rw [e.left_inv (hS_sub' hyS)] at hxD ⊢
      exact ⟨hxD, y, hyS, θ, hθ, rfl⟩
    · rintro ⟨hxD, y, hyS, θ, hθ, rfl⟩
      refine ⟨coordSplitEquiv d hd (e y, θ),
        ⟨(e y, θ), ⟨⟨⟨y, hyS, rfl⟩, hθ⟩, ?_⟩, rfl⟩, ?_⟩
      · rw [e.left_inv (hS_sub' hyS)]
        exact hxD
      · simp only [LinearEquiv.symm_apply_apply]
        rw [e.left_inv (hS_sub' hyS)]
  have hΨ_inj : InjOn Ψ W := by
    rintro z₁ ⟨⟨η₁, θ₁⟩, ⟨⟨⟨y₁, hy₁, rfl⟩, hθ₁⟩, _⟩, rfl⟩
      z₂ ⟨⟨η₂, θ₂⟩, ⟨⟨⟨y₂, hy₂, rfl⟩, hθ₂⟩, _⟩, rfl⟩ hΨeq
    simp only [Ψ, LinearEquiv.symm_apply_apply, e.left_inv (hS_sub' hy₁),
      e.left_inv (hS_sub' hy₂)] at hΨeq
    have heq := hinj ⟨y₁.2, hθ₁⟩ ⟨y₂.2, hθ₂⟩ hΨeq
    have hy_eq : y₁ = y₂ := Subtype.ext (Prod.mk.inj heq).1
    have hθ_eq : θ₁ = θ₂ := (Prod.mk.inj heq).2
    subst hy_eq hθ_eq
    rfl
  have hΨ_deriv : ∀ z ∈ W, HasFDerivWithinAt Ψ (fderiv ℝ Ψ z) W z := by
    rintro z ⟨⟨η, θ⟩, ⟨⟨hηA, _⟩, _⟩, rfl⟩
    have hη_t : η ∈ e.target := hA_target hηA
    have hemb := isSmoothEmbedding_coe_regularZeroEuclidean hD_open hΩ
    have hsymm_cd : ContDiffAt ℝ 5 (fun u : Fin (d - 1) → ℝ ↦ (e.symm u).1) η := by
      refine contMDiffAt_iff_contDiffAt.mp ((hemb.contMDiff (e.symm η)).comp η ?_)
      exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 5) α)
        |>.contMDiffAt ((isOpen_extChartAt_target α).mem_nhds hη_t)
    let Lsymm := (coordSplitEquiv d hd).symm.toContinuousLinearEquiv
    have h1 : DifferentiableAt ℝ (fun z ↦ (e.symm (Lsymm z).1).1)
        (coordSplitEquiv d hd (η, θ)) := by
      have hfst : DifferentiableAt ℝ (fun z ↦ (Lsymm z).1) (coordSplitEquiv d hd (η, θ)) :=
        (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ |>.comp
          Lsymm.toContinuousLinearMap).differentiableAt
      have hsymm_at : DifferentiableAt ℝ (fun u : Fin (d - 1) → ℝ ↦ (e.symm u).1)
          (Lsymm (coordSplitEquiv d hd (η, θ))).1 := by
        simpa [Lsymm, LinearEquiv.symm_apply_apply] using hsymm_cd.differentiableAt (by decide)
      exact DifferentiableAt.comp (g := fun u : Fin (d - 1) → ℝ ↦ (e.symm u).1)
        (f := fun z ↦ (Lsymm z).1) (coordSplitEquiv d hd (η, θ)) hsymm_at hfst
    have h2 : DifferentiableAt ℝ
        (fun z ↦ (Lsymm z).2 • gradient Ω ((e.symm (Lsymm z).1).1))
        (coordSplitEquiv d hd (η, θ)) :=
      ((ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).comp
        Lsymm.toContinuousLinearMap).differentiableAt.smul
        (((hgrad_cd.differentiable (by decide)).differentiableAt).comp _ h1)
    have hdiff_at : DifferentiableAt ℝ Ψ (coordSplitEquiv d hd (η, θ)) := h1.add h2
    exact hdiff_at.hasFDerivAt.hasFDerivWithinAt
  have hT_meas : MeasurableSet T := by
    rw [← hΨ_image, ← Set.range_domRestrict]
    exact (measurableEmbedding_of_fderivWithin hW_meas hΨ_deriv hΨ_inj).measurableSet_range
  refine ⟨hT_meas, ?_⟩
  change ∫⁻ x in T, f x = _
  rw [← hΨ_image, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hW_meas hΨ_deriv hΨ_inj]
  let μ_prod : Measure ((Fin (d - 1) → ℝ) × ℝ) :=
    (Module.finBasis ℝ (Fin (d - 1) → ℝ)).addHaar.prod volume
  have hW_int : ∫⁻ z in W, ENNReal.ofReal |(fderiv ℝ Ψ z).det| * f (Ψ z) =
      ∫⁻ p in W₀,
        ENNReal.ofReal (normalJacobianFactor Ω (e.symm p.1).1 p.2 *
          ‖normalVec Ω (e.symm p.1).1‖ *
          chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm p.1)) *
        f (normalParamMap Ω ((e.symm p.1).1, p.2)) ∂μ_prod := by
    have hmp := coordSplitEquiv_measurePreserving d hd
    have hemb : MeasurableEmbedding (coordSplitEquiv d hd) :=
      (coordSplitEquiv d hd).toContinuousLinearEquiv.toHomeomorph
        |>.isClosedEmbedding.measurableEmbedding
    rw [← lintegral_indicator hW_meas, ← hmp.map_eq, hemb.lintegral_map]
    have hind_coord : ∀ p : (Fin (d - 1) → ℝ) × ℝ,
        W.indicator (fun z ↦ ENNReal.ofReal |(fderiv ℝ Ψ z).det| * f (Ψ z))
          (coordSplitEquiv d hd p) =
        W₀.indicator (fun p ↦ ENNReal.ofReal |(fderiv ℝ Ψ (coordSplitEquiv d hd p)).det| *
          f (Ψ (coordSplitEquiv d hd p))) p := by
      intro p
      by_cases hp : p ∈ W₀
      · have hpW : coordSplitEquiv d hd p ∈ W := mem_image_of_mem _ hp
        simp [hp, hpW]
      · have hpW : coordSplitEquiv d hd p ∉ W := by
          rintro ⟨q, hq, hqp⟩
          exact hp ((coordSplitEquiv d hd).injective hqp ▸ hq)
        simp [hp, hpW]
    simp_rw [hind_coord]
    change ∫⁻ p, W₀.indicator _ p ∂μ_prod = _
    rw [lintegral_indicator hW₀_meas]
    refine setLIntegral_congr_fun hW₀_meas fun ⟨η, θ⟩ hp ↦ ?_
    have hη_t : η ∈ e.target := hA_target hp.1.1
    have hμ_pos : 0 < normalJacobianFactor Ω (e.symm η).1 θ :=
      hμ_pos_all (e.symm η).1 (mem_regularZeroEuclidean.mp (e.symm η).2).1 θ hp.1.2
    rw [normalParamMap_chart_jac_det hD_open hΩ hd α hη_t hμ_pos]
    dsimp only [e]
    simp only [Ψ, LinearEquiv.symm_apply_apply]
    rfl
  rw [hW_int]
  have hind_eq : ∫⁻ p in W₀,
      ENNReal.ofReal (normalJacobianFactor Ω (e.symm p.1).1 p.2 *
        ‖normalVec Ω (e.symm p.1).1‖ *
        chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm p.1)) *
      f (normalParamMap Ω ((e.symm p.1).1, p.2)) ∂μ_prod =
      ∫⁻ p in A ×ˢ Ioo (-Θ) Θ,
        ENNReal.ofReal (e.target.indicator
          (fun η : Fin (d - 1) → ℝ ↦
            chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η)) p.1) *
          D.indicator (fun z ↦
            ENNReal.ofReal ((e.target ×ˢ Ioo (-Θ) Θ).indicator
              (fun q : (Fin (d - 1) → ℝ) × ℝ ↦
                ‖normalVec Ω (e.symm q.1).1‖ *
                  normalJacobianFactor Ω (e.symm q.1).1 q.2) p) * f z)
            (if p.1 ∈ e.target then normalParamMap Ω ((e.symm p.1).1, p.2) else α.1) ∂μ_prod := by
    rw [← lintegral_indicator hW₀_meas,
      ← lintegral_indicator (hA_meas.prod measurableSet_Ioo)]
    refine lintegral_congr fun ⟨η, θ⟩ ↦ ?_
    by_cases hmem : (η, θ) ∈ A ×ˢ Ioo (-Θ) Θ
    · have hmem_t : (η, θ) ∈ e.target ×ˢ Ioo (-Θ) Θ := ⟨hA_target hmem.1, hmem.2⟩
      simp only [indicator_of_mem hmem]
      split_ifs with hif
      swap
      · exact False.elim (hif (hA_target hmem.1))
      by_cases hzD : normalParamMap Ω ((e.symm η).1, θ) ∈ D
      · have hw0 : (η, θ) ∈ W₀ := ⟨hmem, hzD⟩
        simp only [indicator_of_mem hw0, indicator_of_mem hzD,
          indicator_of_mem hmem_t, indicator_of_mem (hA_target hmem.1)]
        have hμ0 : 0 ≤ normalJacobianFactor Ω (e.symm η).1 θ :=
          (hμ_pos_all (e.symm η).1 (mem_regularZeroEuclidean.mp (e.symm η).2).1 θ hmem.2).le
        rw [ENNReal.ofReal_mul (mul_nonneg hμ0 (norm_nonneg _)),
          ENNReal.ofReal_mul hμ0, ENNReal.ofReal_mul (norm_nonneg _)]
        ac_rfl
      · have hw0 : (η, θ) ∉ W₀ := fun h ↦ hzD h.2
        simp only [indicator_of_notMem hw0, indicator_of_notMem hzD, mul_zero]
    · have hw0 : (η, θ) ∉ W₀ := fun h ↦ hmem h.1
      simp only [indicator_of_notMem hw0, indicator_of_notMem hmem]
  have hmeas_prod : Measurable (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
      ENNReal.ofReal (e.target.indicator
        (fun η : Fin (d - 1) → ℝ ↦
          chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η)) p.1) *
        D.indicator (fun z ↦
          ENNReal.ofReal ((e.target ×ˢ Ioo (-Θ) Θ).indicator
            (fun q : (Fin (d - 1) → ℝ) × ℝ ↦
              ‖normalVec Ω (e.symm q.1).1‖ *
                normalJacobianFactor Ω (e.symm q.1).1 q.2) p) * f z)
          (if p.1 ∈ e.target then normalParamMap Ω ((e.symm p.1).1, p.2) else α.1)) := by
    have hmap_meas : Measurable
        (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
          if p.1 ∈ e.target then normalParamMap Ω ((e.symm p.1).1, p.2) else α.1) := by
      have hopen : IsOpen (e.target ×ˢ (univ : Set ℝ)) :=
        (isOpen_extChartAt_target (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α).prod isOpen_univ
      refine measurable_of_restrict_of_restrict_compl hopen.measurableSet ?_ ?_
      · have hrest : EqOn
            (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
              if p.1 ∈ e.target then normalParamMap Ω ((e.symm p.1).1, p.2) else α.1)
            (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ normalParamMap Ω ((e.symm p.1).1, p.2))
            (e.target ×ˢ (univ : Set ℝ)) := fun _ hp ↦ by simp [hp.1]
        exact (continuousOn_iff_continuous_domRestrict.mp (hmap_cont.congr hrest)).measurable
      · have hconst : EqOn
            (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
              if p.1 ∈ e.target then normalParamMap Ω ((e.symm p.1).1, p.2) else α.1)
            (fun _ ↦ α.1) (e.target ×ˢ (univ : Set ℝ))ᶜ := fun p hp ↦ by
          have hnot : p.1 ∉ e.target := fun h ↦ hp ⟨h, mem_univ _⟩
          simp [hnot]
        exact (continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_const.congr hconst)).measurable
    have hdens_meas : Measurable (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
        ENNReal.ofReal (e.target.indicator
          (fun η : Fin (d - 1) → ℝ ↦
            chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η)) p.1)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) (0 + 1) (regularZeroEuclidean D Ω) := by
        simpa using (inferInstance : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω))
      have hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α
      have h0 := contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 0) α
      have hbase : (trivializationAt (Fin (d - 1) → ℝ)
          (TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ)) α).baseSet = e.source := by
        simp [e]
      rw [hbase] at h0
      have hcont_d : ContinuousOn
          (fun η : Fin (d - 1) → ℝ ↦
            chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η)) e.target :=
        h0.continuousOn.comp (continuousOn_extChartAt_symm α) (fun _ h ↦ e.map_target h)
      have hmeas_ind : Measurable (e.target.indicator
          (fun η : Fin (d - 1) → ℝ ↦
            chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η))) := by
        refine measurable_of_restrict_of_restrict_compl hopen.measurableSet ?_ ?_
        · have hdom : e.target.domRestrict
              (e.target.indicator (fun η : Fin (d - 1) → ℝ ↦
                chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η))) =
              e.target.domRestrict (fun η : Fin (d - 1) → ℝ ↦
                chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η)) := by
            ext x; exact indicator_of_mem x.2 _
          rw [hdom]
          exact (continuousOn_iff_continuous_domRestrict.mp hcont_d).measurable
        · have hcompl : e.targetᶜ.domRestrict
              (e.target.indicator (fun η : Fin (d - 1) → ℝ ↦
                chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η))) =
              fun _ ↦ 0 := by
            ext x; exact indicator_of_notMem x.2 _
          rw [hcompl]
          exact measurable_const
      exact hmeas_ind.comp measurable_fst
    have hjac_meas : Measurable (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
        ENNReal.ofReal ((e.target ×ˢ Ioo (-Θ) Θ).indicator
          (fun q : (Fin (d - 1) → ℝ) × ℝ ↦
            ‖normalVec Ω (e.symm q.1).1‖ *
              normalJacobianFactor Ω (e.symm q.1).1 q.2) p)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hopen : IsOpen (e.target ×ˢ Ioo (-Θ) Θ) :=
        (isOpen_extChartAt_target (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α).prod isOpen_Ioo
      have hnorm_cont : ContinuousOn
          (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ ‖normalVec Ω (e.symm p.1).1‖)
          (e.target ×ˢ Ioo (-Θ) Θ) :=
        (hgrad_cd.continuous.comp_continuousOn
          (hsymm_cont.mono (prod_mono subset_rfl (subset_univ _)))).norm
      have hdens_cont : ContinuousOn
          (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
            chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm p.1))
          (e.target ×ˢ Ioo (-Θ) Θ) := by
        have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) (0 + 1) (regularZeroEuclidean D Ω) :=
          (isManifold_regularZeroEuclidean hD_open hΩ).of_le (by norm_cast)
        have h0 := contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 0) α
        have hbase : (trivializationAt (Fin (d - 1) → ℝ)
            (TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ)) α).baseSet = e.source := by
          simp [e]
        rw [hbase] at h0
        exact h0.continuousOn.comp
          ((continuousOn_extChartAt_symm α).comp continuous_fst.continuousOn (fun _ hp ↦ hp.1))
          (fun _ hp ↦ e.map_target hp.1)
      have hfderiv_cont : ContinuousOn
          (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ |(fderiv ℝ Ψ (coordSplitEquiv d hd p)).det|)
          (e.target ×ˢ Ioo (-Θ) Θ) := by
        have hopen_dom : IsOpen ((coordSplitEquiv d hd) '' (e.target ×ˢ Ioo (-Θ) Θ)) :=
          (coordSplitEquiv d hd).toContinuousLinearEquiv.toHomeomorph.isOpenMap _ hopen
        have hΨ_cd : ContDiffOn ℝ 2 Ψ
            ((coordSplitEquiv d hd) '' (e.target ×ˢ Ioo (-Θ) Θ)) := by
          intro z hz
          rcases hz with ⟨⟨η, θ⟩, ⟨hηt, _⟩, rfl⟩
          have hemb := isSmoothEmbedding_coe_regularZeroEuclidean hD_open hΩ
          have hsymm_cd : ContDiffAt ℝ 5 (fun u : Fin (d - 1) → ℝ ↦ (e.symm u).1) η := by
            refine contMDiffAt_iff_contDiffAt.mp ((hemb.contMDiff (e.symm η)).comp η ?_)
            exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 5) α)
              |>.contMDiffAt ((isOpen_extChartAt_target α).mem_nhds hηt)
          let Lsymm := (coordSplitEquiv d hd).symm.toContinuousLinearEquiv
          let Lfst : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin (d - 1) → ℝ) :=
            (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ).comp Lsymm.toContinuousLinearMap
          let Lsnd : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
            (ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).comp Lsymm.toContinuousLinearMap
          have hLfst_eq : Lfst (coordSplitEquiv d hd (η, θ)) = η := by
            simp [Lfst, Lsymm, LinearEquiv.symm_apply_apply]
          have hsymm_cd2 : ContDiffAt ℝ 2 (fun u : Fin (d - 1) → ℝ ↦ (e.symm u).1)
              (Lfst (coordSplitEquiv d hd (η, θ))) := by
            rw [hLfst_eq]
            exact hsymm_cd.of_le (by decide)
          have h1 : ContDiffAt ℝ 2 (fun z ↦ (e.symm (Lsymm z).1).1)
              (coordSplitEquiv d hd (η, θ)) :=
            ContDiffAt.comp (g := fun u : Fin (d - 1) → ℝ ↦ (e.symm u).1)
              (f := fun z ↦ Lfst z) (coordSplitEquiv d hd (η, θ))
              hsymm_cd2 Lfst.contDiff.contDiffAt
          have hgrad_cd2 : ContDiffAt ℝ 2 (gradient Ω)
              ((e.symm (Lsymm (coordSplitEquiv d hd (η, θ))).1).1) := by
            have hgrad2 : ContDiff ℝ 2 (gradient Ω) := hgrad_cd.of_le (by decide)
            exact hgrad2.contDiffAt
          have h2 : ContDiffAt ℝ 2
              (fun z ↦ (Lsymm z).2 • gradient Ω ((e.symm (Lsymm z).1).1))
              (coordSplitEquiv d hd (η, θ)) :=
            Lsnd.contDiff.contDiffAt.smul
              (ContDiffAt.comp (g := gradient Ω) (f := fun z ↦ (e.symm (Lsymm z).1).1)
                (coordSplitEquiv d hd (η, θ)) hgrad_cd2 h1)
          exact (h1.add h2).contDiffWithinAt
        have hfderiv_on : ContinuousOn (fderiv ℝ Ψ)
            ((coordSplitEquiv d hd) '' (e.target ×ˢ Ioo (-Θ) Θ)) :=
          hΨ_cd.continuousOn_fderiv_of_isOpen hopen_dom (by norm_cast)
        have hdet_cont : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ]
            EuclideanSpace ℝ (Fin d) ↦ |L.det|) :=
          continuous_abs.comp ContinuousLinearMap.continuous_det
        exact (hdet_cont.comp_continuousOn hfderiv_on).comp
          (coordSplitEquiv d hd).toContinuousLinearEquiv.continuous.continuousOn
          (fun _ hp ↦ mem_image_of_mem _ hp)
      have hμ_cont : ContinuousOn
          (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ normalJacobianFactor Ω (e.symm p.1).1 p.2)
          (e.target ×ˢ Ioo (-Θ) Θ) := by
        have heq_on : EqOn
            (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ normalJacobianFactor Ω (e.symm p.1).1 p.2)
            (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
              |(fderiv ℝ Ψ (coordSplitEquiv d hd p)).det| /
                (‖normalVec Ω (e.symm p.1).1‖ *
                  chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm p.1)))
            (e.target ×ˢ Ioo (-Θ) Θ) := by
          rintro ⟨η, θ⟩ ⟨hηt, hθ⟩
          dsimp only
          have hyD : (e.symm η).1 ∈ D := (mem_regularZeroEuclidean.mp (e.symm η).2).1
          have hμ_pos : 0 < normalJacobianFactor Ω (e.symm η).1 θ :=
            hμ_pos_all (e.symm η).1 hyD θ hθ
          have hN_ne : ‖normalVec Ω (e.symm η).1‖ ≠ 0 :=
            norm_ne_zero_iff.mpr (mem_regularZeroEuclidean.mp (e.symm η).2).2.2
          have hdens_pos :
              0 < chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η) := by
            refine chartVolumeDensity_pos α ?_
            simpa [e, extChartAt_source] using e.map_target hηt
          rw [normalParamMap_chart_jac_det hD_open hΩ hd α hηt hμ_pos]
          dsimp only [e]
          rw [mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hN_ne hdens_pos.ne')]
        refine (hfderiv_cont.div (hnorm_cont.mul hdens_cont) ?_).congr heq_on
        rintro ⟨η, θ⟩ ⟨hηt, _⟩
        have hN_ne : ‖normalVec Ω (e.symm η).1‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (mem_regularZeroEuclidean.mp (e.symm η).2).2.2
        have hdens_pos :
            0 < chartVolumeDensity (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) α (e.symm η) := by
          refine chartVolumeDensity_pos α ?_
          simpa [e, extChartAt_source] using e.map_target hηt
        exact mul_ne_zero hN_ne hdens_pos.ne'
      have hprod_cont : ContinuousOn
          (fun q : (Fin (d - 1) → ℝ) × ℝ ↦
            ‖normalVec Ω (e.symm q.1).1‖ * normalJacobianFactor Ω (e.symm q.1).1 q.2)
          (e.target ×ˢ Ioo (-Θ) Θ) := hnorm_cont.mul hμ_cont
      let indFn := (e.target ×ˢ Ioo (-Θ) Θ).indicator
        (fun q : (Fin (d - 1) → ℝ) × ℝ ↦
          ‖normalVec Ω (e.symm q.1).1‖ * normalJacobianFactor Ω (e.symm q.1).1 q.2)
      have hrest1 : ContinuousOn indFn (e.target ×ˢ Ioo (-Θ) Θ) :=
        ContinuousOn.congr (g := indFn) hprod_cont fun _ h ↦ indicator_of_mem h _
      have hrest2 : ContinuousOn indFn (e.target ×ˢ Ioo (-Θ) Θ)ᶜ :=
        ContinuousOn.congr (g := indFn) continuousOn_const fun _ h ↦ indicator_of_notMem h _
      exact measurable_of_restrict_of_restrict_compl hopen.measurableSet
        (continuousOn_iff_continuous_domRestrict.mp hrest1).measurable
        (continuousOn_iff_continuous_domRestrict.mp hrest2).measurable
    exact hdens_meas.mul ((hjac_meas.mul (hf.comp hmap_meas)).indicator
      (hD_open.measurableSet.preimage hmap_meas))
  rw [hind_eq, ← Measure.prod_restrict,
    lintegral_prod _ hmeas_prod.aemeasurable,
    euclideanHypersurfaceMeasure_eq_riemannianVolume hD_open hΩ,
    setLIntegral_riemannianVolume_of_subset hS_sub hS_meas]
  dsimp only [A, e]
  have hA_meas' : MeasurableSet[MeasurableSpace.pi]
      (↑(extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α) '' S) := by
    dsimp only [A, e] at hA_meas
    exact hA_meas
  convert setLIntegral_congr_fun hA_meas' fun η hηA ↦ ?_
  · exact Pi.borelSpace.measurable_eq.symm
  have hηt : η ∈ (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α).target := hA_target hηA
  simp only [indicator_of_mem hηt, hηt, ↓reduceIte]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hmem_t : (η, θ) ∈ (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) α).target ×ˢ Ioo (-Θ) Θ := ⟨hηt, hθ⟩
  simp only [indicator_of_mem hmem_t]

/-- **Proposition 2.2**: Change-of-variables formula on the
tubular neighborhood `U_\Theta(\Sigma_0)`:
`\int_{U_\Theta(\Sigma_0)} f(x)\,dx = \int_{\Sigma_0} \int_{-\Theta}^\Theta \mathbf{1}_D(\pi(y,
\theta)) \|N_y\| \mu_y(\theta) f(\pi(y, \theta))\,d\theta\,m(dy)`. -/
theorem tubular_lintegral_eq {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hd : 1 ≤ d) :
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
    ∃ Θ₁ ∈ Ioo (0 : ℝ) 1, ∀ Θ ∈ Ioo 0 Θ₁,
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), Measurable f →
        ∫⁻ x in tubularNeighborhood D Ω Θ, f x =
          ∫⁻ y : regularZeroEuclidean D Ω, (∫⁻ θ in Ioo (-Θ) Θ,
            D.indicator (fun z ↦
              ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
              (normalParamMap Ω (y.1, θ)) ∂volume)
          ∂euclideanHypersurfaceMeasure hD_open hΩ := by
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  have _ := isManifold_regularZeroEuclidean hD_open hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
    (isManifold_regularZeroEuclidean hD_open hΩ).of_le (by norm_cast)
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  let _ : RiemannianBundle
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨(euclideanHypersurfaceMetric hD_open hΩ).toRiemannianMetric⟩
  have h2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨fun y ↦ (euclideanHypersurfaceMetric hD_open hΩ).inner y,
      (euclideanHypersurfaceMetric hD_open hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    (h2.of_le zero_le_two).toIsContinuousRiemannianBundle
  obtain ⟨Θ_inj, hΘ_inj, hinj_map⟩ := normalParamMap_injOn hD_bdd (hΩ.of_le (by decide))
  obtain ⟨Θ_jac, hΘ_jac, C_μ, hC_μ1, hjac_bounds⟩ := normalJacobianFactor_bounds hD_bdd hΩ
  have hC_μ_pos : 0 < C_μ := by linarith
  refine ⟨min Θ_inj Θ_jac,
    ⟨lt_min hΘ_inj hΘ_jac.1, lt_of_le_of_lt (min_le_right _ _) hΘ_jac.2⟩,
    fun Θ hΘ f hf ↦ ?_⟩
  have hΘ_lt_inj : Θ ∈ Ioo 0 Θ_inj := ⟨hΘ.1, lt_of_lt_of_le hΘ.2 (min_le_left _ _)⟩
  have hΘ_lt_jac : Θ ∈ Ioo 0 Θ_jac := ⟨hΘ.1, lt_of_lt_of_le hΘ.2 (min_le_right _ _)⟩
  have hinj : InjOn (normalParamMap Ω) (regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ) :=
    hinj_map Θ hΘ_lt_inj
  have hμ_pos_all : ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ, 0 < normalJacobianFactor Ω x₀ θ :=
    fun x₀ hx₀ θ hθ ↦ lt_of_lt_of_le (inv_pos.mpr hC_μ_pos)
      (hjac_bounds Θ hΘ_lt_jac x₀ hx₀ θ hθ).1
  have hLind : LindelofSpace (regularZeroEuclidean D Ω) := inferInstance
  obtain ⟨t, ht_count, ht_cover⟩ := hLind.elim_nhds_subcover
    (fun y : regularZeroEuclidean D Ω ↦ (chartAt (Fin (d - 1) → ℝ) y).source)
    (fun y ↦ chart_source_mem_nhds (Fin (d - 1) → ℝ) y)
  rcases eq_empty_or_nonempty (regularZeroEuclidean D Ω) with hemp | hne
  · have htub_empty : tubularNeighborhood D Ω Θ = ∅ := by
      ext x
      simp only [mem_tubularNeighborhood, mem_empty_iff_false, iff_false, not_and, not_exists]
      intro _ x₀ hx₀
      exact False.elim (eq_empty_iff_forall_notMem.mp hemp x₀ hx₀)
    have huniv_empty : (univ : Set (regularZeroEuclidean D Ω)) = ∅ := by
      ext y
      exact ⟨fun _ ↦ eq_empty_iff_forall_notMem.mp hemp y.1 y.2, False.elim⟩
    rw [htub_empty, setLIntegral_empty, ← setLIntegral_univ, huniv_empty, setLIntegral_empty]
  · have ht_ne : t.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at ht_cover
      obtain ⟨x₀, hx₀⟩ := hne
      have : (⟨x₀, hx₀⟩ : regularZeroEuclidean D Ω) ∈ (univ : Set (regularZeroEuclidean D Ω)) :=
        mem_univ _
      rw [← ht_cover] at this
      exact this
    obtain ⟨seq, hseq⟩ := ht_count.exists_eq_range ht_ne
    let U : ℕ → Set (regularZeroEuclidean D Ω) :=
      fun n ↦ (chartAt (Fin (d - 1) → ℝ) (seq n)).source
    let S : ℕ → Set (regularZeroEuclidean D Ω) := disjointed U
    have hS_meas : ∀ n, MeasurableSet[borel (regularZeroEuclidean D Ω)] (S n) :=
      MeasurableSet.disjointed fun n ↦
        (chartAt (Fin (d - 1) → ℝ) (seq n)).open_source.measurableSet
    have hS_disj : Pairwise (fun m n ↦ Disjoint (S m) (S n)) := disjoint_disjointed U
    have hS_union : (⋃ n, S n) = univ := by
      rw [iUnion_disjointed]
      ext y
      simp only [mem_iUnion, mem_univ, iff_true]
      have hy : y ∈ ⋃ α ∈ t, (chartAt (Fin (d - 1) → ℝ) α).source := by
        rw [ht_cover]; exact mem_univ y
      simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨α, hαt, hyα⟩ := hy
      rw [hseq, mem_range] at hαt
      obtain ⟨n, rfl⟩ := hαt
      exact ⟨n, hyα⟩
    let T : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
      {x ∈ D | ∃ y ∈ S n, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}
    have hT_union : (⋃ n, T n) = tubularNeighborhood D Ω Θ := by
      ext x
      simp only [T, mem_iUnion, mem_ofPred_eq, mem_tubularNeighborhood]
      constructor
      · rintro ⟨n, hxD, y, _, θ, hθ, hxy⟩
        exact ⟨hxD, y.1, y.2, θ, hθ, hxy⟩
      · rintro ⟨hxD, x₀, hx₀, θ, hθ, hxy⟩
        have hy_univ : (⟨x₀, hx₀⟩ : regularZeroEuclidean D Ω) ∈ ⋃ n, S n := by
          rw [hS_union]; exact mem_univ _
        rw [mem_iUnion] at hy_univ
        obtain ⟨n, hyn⟩ := hy_univ
        exact ⟨n, hxD, ⟨x₀, hx₀⟩, hyn, θ, hθ, hxy⟩
    have hT_disj : Pairwise (fun m n ↦ Disjoint (T m) (T n)) := by
      intro m n hmn
      rw [disjoint_left]
      rintro x ⟨_, y₁, hy₁, θ₁, hθ₁, rfl⟩ ⟨_, y₂, hy₂, θ₂, hθ₂, hxy⟩
      have heq := hinj ⟨y₁.2, hθ₁⟩ ⟨y₂.2, hθ₂⟩ hxy.symm
      have hy_eq : y₁ = y₂ := Subtype.ext (Prod.mk.inj heq).1
      subst hy_eq
      exact (disjoint_left.mp (hS_disj hmn)) hy₁ hy₂
    have hpiece : ∀ n, MeasurableSet (T n) ∧ ∫⁻ x in T n, f x =
        ∫⁻ y in S n, (∫⁻ θ in Ioo (-Θ) Θ,
          D.indicator (fun z ↦
            ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
            (normalParamMap Ω (y.1, θ)) ∂volume)
        ∂euclideanHypersurfaceMeasure hD_open hΩ :=
      fun n ↦ tubular_chart_piece_eq hD_open hΩ hd hΘ.1 hinj hμ_pos_all (seq n)
        (hS_meas n) (disjointed_subset U n) hf
    calc ∫⁻ x in tubularNeighborhood D Ω Θ, f x
        = ∫⁻ x in ⋃ n, T n, f x := by rw [hT_union]
      _ = ∑' n, ∫⁻ x in T n, f x := lintegral_iUnion (fun n ↦ (hpiece n).1) hT_disj f
      _ = ∑' n, ∫⁻ y in S n, (∫⁻ θ in Ioo (-Θ) Θ,
            D.indicator (fun z ↦
              ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
              (normalParamMap Ω (y.1, θ)) ∂volume)
            ∂euclideanHypersurfaceMeasure hD_open hΩ :=
          tsum_congr fun n ↦ (hpiece n).2
      _ = ∫⁻ y in ⋃ n, S n, (∫⁻ θ in Ioo (-Θ) Θ,
            D.indicator (fun z ↦
              ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
              (normalParamMap Ω (y.1, θ)) ∂volume)
            ∂euclideanHypersurfaceMeasure hD_open hΩ :=
          (lintegral_iUnion (μ := euclideanHypersurfaceMeasure hD_open hΩ) hS_meas hS_disj
            (fun y : regularZeroEuclidean D Ω ↦ ∫⁻ θ in Ioo (-Θ) Θ,
              D.indicator (fun z ↦
                ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
                (normalParamMap Ω (y.1, θ)) ∂volume)).symm
      _ = _ := by rw [hS_union, setLIntegral_univ]

end TubularIntegration

end Papers.arxiv_2509_21604
