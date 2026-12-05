module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Squared Exponential and Periodic Gaussian Priors on $L^2(\Omega)$ (`arXiv:2504.01360`)

Formalization of the compact-closure integral-operator bridge and the two smooth covariance
Gaussian priors in Section 3 (`\label{sec:bayesian}`, `sn-article.tex` lines 1069–1120) under
standard Lean axioms:
(1) Squared exponential covariance $C_0^{\exp}$ (`\label{prior1}`), trace-class membership, exact
trace $\mathrm{vol}(\Omega)$, injectivity, and full-support Gaussian measure `sqExpGaussian`;
(2) 1D periodic squared exponential covariance $C_0^{\mathrm{per}}$ (`\label{prior2}`), exact
periodicity, trace-class membership, and centered Gaussian measure `perSqExpGaussian`.

## Main declarations

* `Papers.«arxiv-2504.01360».closureDomainMeasure`,
  `Papers.«arxiv-2504.01360».lpClosureDomainEquiv`,
  `Papers.«arxiv-2504.01360».closureDomainIntegralCLM`.
* `Papers.«arxiv-2504.01360».sqExpKernelRaw`, `Papers.«arxiv-2504.01360».sqExpKernel`,
  `Papers.«arxiv-2504.01360».sqExpCovOp`,
  `Papers.«arxiv-2504.01360».ker_sqExpCovOp_eq_bot`,
  `Papers.«arxiv-2504.01360».sqExpGaussian`,
  `Papers.«arxiv-2504.01360».support_sqExpGaussian`.
* `Papers.«arxiv-2504.01360».perSqExpKernelRaw`,
  `Papers.«arxiv-2504.01360».perSqExpKernel`,
  `Papers.«arxiv-2504.01360».perSqExpCovOp`,
  `Papers.«arxiv-2504.01360».perSqExpGaussian`,
  `Papers.«arxiv-2504.01360».centeredCovarianceOperator_perSqExpGaussian`.

## Source correspondence

* `sn-article.tex` (`\label{sec:bayesian}`, ll. 1069–1120):
  `\label{prior1}` -> `sqExpCovOp`, `sqExpGaussian`; `\label{prior2}` -> `perSqExpCovOp`,
  `perSqExpGaussian`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01360

open Bornology Complex Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

section CompactClosureBridge
variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- Canonical Lebesgue subtype measure `Measure.comap Subtype.val (volume.restrict Ω)` on
`closure (Ω : Set (EuclideanSpace ℝ (Fin d)))`. -/
def closureDomainMeasure : Measure ↥(closure (SetLike.coe Ω)) :=
  Measure.comap (Subtype.val : ↥(closure (SetLike.coe Ω)) → _) (volume.restrict (SetLike.coe Ω))

/-- Unfolding identity for `Papers.«arxiv-2504.01360».closureDomainMeasure`. -/
theorem closureDomainMeasure_def : closureDomainMeasure Ω = Measure.comap
    (Subtype.val : ↥(closure (SetLike.coe Ω)) → _) (volume.restrict (SetLike.coe Ω)) := by rfl
variable {Ω} in
/-- For any bounded open set `Ω`, `Papers.«arxiv-2504.01360».closureDomainMeasure Ω` is a finite
measure. -/
theorem isFiniteMeasure_closureDomainMeasure (hΩ_bdd : IsBounded (SetLike.coe Ω)) :
    IsFiniteMeasure (closureDomainMeasure Ω) := ⟨by
  rw [closureDomainMeasure_def, comap_subtype_coe_apply isClosed_closure.measurableSet,
    Subtype.coe_image_univ, Measure.restrict_apply isClosed_closure.measurableSet,
    Set.inter_eq_right.mpr subset_closure]
  exact (measure_mono (μ := volume) subset_closure).trans_lt
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hΩ_bdd.closure⟩).measure_lt_top⟩

/-- Total real volume `(closureDomainMeasure Ω).real Set.univ = volume.real (Ω : Set _)`. -/
theorem closureDomainMeasure_real_univ :
    (closureDomainMeasure Ω).real Set.univ = volume.real (SetLike.coe Ω) := by
  rw [measureReal_def, closureDomainMeasure_def,
    comap_subtype_coe_apply isClosed_closure.measurableSet, Subtype.coe_image_univ,
    Measure.restrict_apply isClosed_closure.measurableSet,
    Set.inter_eq_right.mpr subset_closure, measureReal_def]

/-- For every open set `Ω`, `Papers.«arxiv-2504.01360».closureDomainMeasure Ω` is open-positive.
-/
theorem isOpenPosMeasure_closureDomainMeasure : (closureDomainMeasure Ω).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨⟨x₀, hx₀⟩, hx₀U⟩ ↦ ?_⟩
  rw [closureDomainMeasure_def, comap_subtype_coe_apply isClosed_closure.measurableSet]
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have hne := mem_closure_iff.1 hx₀ V hV hx₀U
  have hsub : V ∩ (SetLike.coe Ω) ⊆ Subtype.val '' (Subtype.val ⁻¹' V) :=
    fun y hy ↦ ⟨⟨y, subset_closure hy.2⟩, hy.1, rfl⟩
  have hpos : 0 < (volume.restrict (SetLike.coe Ω)) (V ∩ SetLike.coe Ω) := by
    rw [Measure.restrict_apply (hV.inter Ω.isOpen).measurableSet, Set.inter_assoc, Set.inter_self]
    exact (hV.inter Ω.isOpen).measure_pos volume hne
  exact (hpos.trans_le (measure_mono hsub)).ne'

private lemma restrict_closure_eq_self :
    (volume.restrict (SetLike.coe Ω)).restrict (closure (SetLike.coe Ω)) =
      volume.restrict (SetLike.coe Ω) := by
  rw [Measure.restrict_restrict isClosed_closure.measurableSet,
    Set.inter_eq_right.mpr subset_closure]

/-- Canonical linear isometric equivalence
`Lp ℝ 2 (closureDomainMeasure Ω) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set _))`. -/
def lpClosureDomainEquiv :
    Lp ℝ 2 (closureDomainMeasure Ω) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) :=
  ((Lp.comapSubtypeEquivₗᵢ ℝ (volume.restrict (SetLike.coe Ω))
      isClosed_closure.measurableSet).symm).trans
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (restrict_closure_eq_self Ω))

private lemma coeFn_lpClosureDomainEquiv_symm (u : Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) :
    ⇑((lpClosureDomainEquiv Ω).symm u) =ᵐ[closureDomainMeasure Ω] fun x ↦ u x.1 := by
  have h1 := Lp.coeFn_comapSubtypeEquivₗᵢ (𝕜 := ℝ) (μ := volume.restrict (SetLike.coe Ω))
    (p := 2) isClosed_closure.measurableSet
    ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (restrict_closure_eq_self Ω)).symm u)
  filter_upwards [h1] with x hx
  have hsym : ((lpClosureDomainEquiv Ω).symm u) x =
      (Lp.comapSubtypeEquivₗᵢ ℝ (volume.restrict (SetLike.coe Ω)) isClosed_closure.measurableSet)
        ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (restrict_closure_eq_self Ω)).symm u) x :=
    rfl
  rw [hsym, hx, Function.comp_apply, TauCeti.castLpₗᵢ_symm,
    TauCeti.coeFn_castLpₗᵢ (restrict_closure_eq_self Ω).symm u x.1]

private lemma integral_closureDomainMeasure_eq_setIntegral
    (g : ↥(closure (SetLike.coe Ω)) → ℝ) (g' : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ x, g x = g' x.1) :
    ∫ x, g x ∂(closureDomainMeasure Ω) = ∫ x in SetLike.coe Ω, g' x := by
  simp_rw [hg]
  rw [closureDomainMeasure_def, integral_subtype_comap isClosed_closure.measurableSet,
    restrict_closure_eq_self]
variable {Ω}

/-- Conjugation of the Hilbert–Schmidt integral operator of a continuous kernel on `closure Ω` to
`Lp ℝ 2 (volume.restrict Ω)`. -/
def closureDomainIntegralCLM (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (K : C(↥(closure (SetLike.coe Ω)) × ↥(closure (SetLike.coe Ω)), ℝ)) :
    Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) →L[ℝ] Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) :=
  have : IsFiniteMeasure (closureDomainMeasure Ω) := isFiniteMeasure_closureDomainMeasure hΩ_bdd
  have : CompactSpace ↥(closure (SetLike.coe Ω)) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hΩ_bdd.closure⟩)
  let L := lpClosureDomainEquiv Ω; let μ_X := closureDomainMeasure Ω
  L.toLinearIsometry.toContinuousLinearMap ∘L
    hilbertSchmidtIntegralCLM (K.toLp 2 (μ_X.prod μ_X) ℝ) ∘L
    L.symm.toLinearIsometry.toContinuousLinearMap

private lemma inner_closureDomainIntegralCLM (hΩ_bdd : IsBounded (SetLike.coe Ω))
    {K : C(↥(closure (SetLike.coe Ω)) × ↥(closure (SetLike.coe Ω)), ℝ)}
    {K' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ x y, K (x, y) = K' x.1 y.1) (hK_psd : ∀ (n : ℕ) (x : Fin n →
      ↥(closure (SetLike.coe Ω))), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (u v : Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) :
    ⟪closureDomainIntegralCLM hΩ_bdd K u, v⟫_ℝ =
      ∫ x in SetLike.coe Ω, ∫ y in SetLike.coe Ω, K' x y * u y * v x := by
  have : IsFiniteMeasure (closureDomainMeasure Ω) := isFiniteMeasure_closureDomainMeasure hΩ_bdd
  have : CompactSpace ↥(closure (SetLike.coe Ω)) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hΩ_bdd.closure⟩)
  let X := ↥(closure (SetLike.coe Ω)); let μ_X : Measure X := closureDomainMeasure Ω
  let T_X := hilbertSchmidtIntegralCLM (K.toLp 2 (μ_X.prod μ_X) ℝ)
  let L := lpClosureDomainEquiv Ω
  have hT_pos : T_X.IsPositive := isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  have hstep1 : ⟪closureDomainIntegralCLM hΩ_bdd K u, v⟫_ℝ = ⟪L.symm v, T_X (L.symm u)⟫_ℝ := by
    change ⟪L (T_X (L.symm u)), v⟫_ℝ = ⟪L.symm v, T_X (L.symm u)⟫_ℝ
    nth_rw 1 [← L.apply_symm_apply v]; rw [L.inner_map_map, real_inner_comm]
  rw [hstep1, inner_hilbertSchmidtIntegralCLM_right]
  have hF_ae : (fun p : X × X ↦
      (L.symm v) p.1 * (K.toLp 2 (μ_X.prod μ_X) ℝ) p * (L.symm u) p.2) =ᵐ[μ_X.prod μ_X]
      fun p : X × X ↦ v p.1.1 * K p * u p.2.1 := by
    filter_upwards [@Measure.quasiMeasurePreserving_fst X X _ _ μ_X μ_X |>.ae_eq_comp
        (coeFn_lpClosureDomainEquiv_symm Ω v),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ_X.prod μ_X) (𝕜 := ℝ) K,
      @Measure.quasiMeasurePreserving_snd X X _ _ μ_X μ_X |>.ae_eq_comp
        (coeFn_lpClosureDomainEquiv_symm Ω u)] with p hp1 hpK hp2
    dsimp only [Function.comp_def] at hp1 hp2; rw [hp1, hpK, hp2]
  have hF_int : Integrable (fun p : X × X ↦ v p.1.1 * K p * u p.2.1) (μ_X.prod μ_X) :=
    (integrable_conj_mul_kernel_mul (K.toLp 2 (μ_X.prod μ_X) ℝ) (L.symm u) (L.symm v)).congr
      (hF_ae.mono fun p hp ↦ by simpa only [conj_trivial] using hp)
  have hconj_eq : (∫ p : X × X, starRingEnd ℝ ((L.symm v) p.1) *
      (K.toLp 2 (μ_X.prod μ_X) ℝ) p * (L.symm u) p.2 ∂(μ_X.prod μ_X)) =
      ∫ p : X × X, v p.1.1 * K p * u p.2.1 ∂(μ_X.prod μ_X) := by
    simp only [conj_trivial]; exact integral_congr_ae hF_ae
  rw [hconj_eq, integral_prod _ hF_int]
  refine (integral_closureDomainMeasure_eq_setIntegral Ω _ _ fun x ↦ ?_).trans rfl
  exact integral_closureDomainMeasure_eq_setIntegral Ω _ _ fun y ↦ by
    dsimp only; rw [hK x y]; ring

private lemma closureDomainIntegralCLM_props (hΩ_bdd : IsBounded (SetLike.coe Ω))
    {K : C(↥(closure (SetLike.coe Ω)) × ↥(closure (SetLike.coe Ω)), ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → ↥(closure (SetLike.coe Ω))),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) (hdiag : ∀ x, K (x, x) = 1) :
    IsSelfAdjoint (closureDomainIntegralCLM hΩ_bdd K) ∧
      (closureDomainIntegralCLM hΩ_bdd K).IsPositive ∧
      (closureDomainIntegralCLM hΩ_bdd K).nuclearENorm < ⊤ ∧
      (closureDomainIntegralCLM hΩ_bdd K).operatorTrace = volume.real (SetLike.coe Ω) := by
  have : IsFiniteMeasure (closureDomainMeasure Ω) := isFiniteMeasure_closureDomainMeasure hΩ_bdd
  have : CompactSpace ↥(closure (SetLike.coe Ω)) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hΩ_bdd.closure⟩)
  have : (closureDomainMeasure Ω).IsOpenPosMeasure := isOpenPosMeasure_closureDomainMeasure Ω
  let μ_X := closureDomainMeasure Ω
  let T_X := hilbertSchmidtIntegralCLM (K.toLp 2 (μ_X.prod μ_X) ℝ)
  let L := lpClosureDomainEquiv Ω; let U := L.toLinearIsometry.toContinuousLinearMap
  let V := L.symm.toLinearIsometry.toContinuousLinearMap
  let T := closureDomainIntegralCLM hΩ_bdd K
  have hT_pos : T_X.IsPositive := isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  have hmercer := mercer_nuclearENorm_lt_top_and_operatorTrace_eq (μ := μ_X) hK_psd
  have hsymm : (T : Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (SetLike.coe Ω))).IsSymmetric := fun u v ↦ by
    change ⟪L (T_X (L.symm u)), v⟫_ℝ = ⟪u, L (T_X (L.symm v))⟫_ℝ
    nth_rw 1 [← L.apply_symm_apply v]; nth_rw 2 [← L.apply_symm_apply u]
    rw [L.inner_map_map, L.inner_map_map]; exact hT_pos.isSymmetric (L.symm u) (L.symm v)
  have hpos : T.IsPositive := (ContinuousLinearMap.isPositive_iff _).2 ⟨hsymm, fun u ↦ by
    dsimp only [T, closureDomainIntegralCLM]; change 0 ≤ ⟪L (T_X (L.symm u)), u⟫_ℝ
    nth_rw 2 [← L.apply_symm_apply u]; rw [L.inner_map_map]
    exact hT_pos.inner_nonneg_left (L.symm u)⟩
  have hfin : T.nuclearENorm < ⊤ :=
    (ContinuousLinearMap.nuclearENorm_comp_comp_le U T_X V).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hmercer.1) eNorm_lt_top)
  have htr : T.operatorTrace = volume.real (SetLike.coe Ω) := by
    have hTV_fin : (T_X ∘L V).nuclearENorm < ⊤ :=
      (ContinuousLinearMap.nuclearENorm_comp_comp_le
        (ContinuousLinearMap.id ℝ _) T_X V).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hmercer.1) eNorm_lt_top)
    have hVU : V ∘L U = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ_X) :=
      ContinuousLinearMap.ext fun x ↦ L.symm_apply_apply x
    change (U ∘L (T_X ∘L V)).operatorTrace = _
    rw [ContinuousLinearMap.operatorTrace_comp_comm hTV_fin U, ContinuousLinearMap.comp_assoc,
      hVU, ContinuousLinearMap.comp_id, hmercer.2]
    simp_rw [hdiag]; rw [integral_const, smul_eq_mul, mul_one, closureDomainMeasure_real_univ]
  exact ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hsymm, hpos, hfin, htr⟩
end CompactClosureBridge

section SqExpCovariance
private lemma isOpenPosMeasure_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsOpenPosMeasure := by
  refine IsGaussian.isOpenPosMeasure_of_ker_centeredCovarianceOperator_eq_bot ?_
  have hcov : centeredCovarianceOperator (stdGaussian E) = ContinuousLinearMap.id ℝ E := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_centeredCovarianceOperator, covarianceBilin_stdGaussian]; rfl
  rw [hcov]; exact LinearMap.ker_id

/-- Raw squared exponential kernel $\exp(-\|x - y\|^2 / (2 l^2))$ on `EuclideanSpace ℝ (Fin d)`.
-/
def sqExpKernelRaw {d : ℕ} (l : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2))

/-- Unfolding identity for `Papers.«arxiv-2504.01360».sqExpKernelRaw`. -/
theorem sqExpKernelRaw_def {d : ℕ} (l : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    sqExpKernelRaw l x y = Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2)) := by rfl

private lemma sqExpKernelRaw_eq_re_charFun_stdGaussian {d : ℕ} {l : ℝ} (hl : l ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sqExpKernelRaw l x y =
      (charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (l⁻¹ • (x - y))).re := by
  rw [sqExpKernelRaw_def, charFun_stdGaussian, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_exp, Complex.ofReal_re,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  congr 1; field_simp [hl]
variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- Continuous squared exponential kernel $K_{\exp}(x, y) = \exp(-\|x - y\|^2 / (2 l^2))$ on
`closure Ω × closure Ω`. -/
def sqExpKernel (l : ℝ) : C(↥(closure (SetLike.coe Ω)) × ↥(closure (SetLike.coe Ω)), ℝ) :=
  ⟨fun p ↦ sqExpKernelRaw l p.1.1 p.2.1, by
    refine Real.continuous_exp.comp ?_
    have hsub : Continuous (fun p : ↥(closure (SetLike.coe Ω)) × ↥(closure (SetLike.coe Ω)) ↦
        p.1.1 - p.2.1) :=
      (continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_norm.comp hsub).pow 2).neg.div_const (2 * l ^ 2)⟩

/-- Pointwise evaluation of `Papers.«arxiv-2504.01360».sqExpKernel`. -/
@[simp, grind =] theorem sqExpKernel_apply (l : ℝ) (x y : ↥(closure (SetLike.coe Ω))) :
    sqExpKernel Ω l (x, y) = Real.exp (-‖x.1 - y.1‖ ^ 2 / (2 * l ^ 2)) := by rfl

/-- Positive semidefiniteness of `sqExpKernel` via
`TauCeti.isStrictlyPositiveDefiniteSub_charFun`. -/
theorem posSemidef_sqExpKernel {l : ℝ} (hl : 0 < l) (n : ℕ)
    (x : Fin n → ↥(closure (SetLike.coe Ω))) :
    (Matrix.of fun i j ↦ sqExpKernel Ω l (x i, x j)).PosSemidef := by
  have : (stdGaussian (EuclideanSpace ℝ (Fin d))).IsOpenPosMeasure :=
    isOpenPosMeasure_stdGaussian _
  have hspd := (TauCeti.isStrictlyPositiveDefiniteSub_charFun
    (stdGaussian (EuclideanSpace ℝ (Fin d)))).comp_smul_of_ne_zero (inv_ne_zero hl.ne')
  have hpsd_re := (hspd.isPositiveDefiniteSub.posSemidef.re).submatrix (fun i : Fin n ↦ (x i).1)
  have heq : (Matrix.of fun a b : EuclideanSpace ℝ (Fin d) ↦ RCLike.re (charFun
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (l⁻¹ • (a - b)))).submatrix
      (fun i : Fin n ↦ (x i).1) (fun i : Fin n ↦ (x i).1) =
      Matrix.of fun i j ↦ sqExpKernel Ω l (x i, x j) := by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.of_apply, RCLike.re_to_complex]
    exact (sqExpKernelRaw_eq_re_charFun_stdGaussian hl.ne' (x i).1 (x j).1).symm
  exact heq ▸ hpsd_re
variable {Ω}

/-- **Squared exponential covariance operator** $C_0^{\exp}$ (`\label{prior1}`) on $L^2(\Omega)$.
-/
def sqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l : ℝ) :
    Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) →L[ℝ] Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) :=
  closureDomainIntegralCLM hΩ_bdd (sqExpKernel Ω l)

/-- Unfolding identity for `Papers.«arxiv-2504.01360».sqExpCovOp`. -/
theorem sqExpCovOp_def (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l : ℝ) :
    sqExpCovOp hΩ_bdd l = closureDomainIntegralCLM hΩ_bdd (sqExpKernel Ω l) := by rfl

/-- Exact integral representation of `Papers.«arxiv-2504.01360».sqExpCovOp` (`\label{prior1}`). -/
theorem inner_sqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) {l : ℝ} (hl : 0 < l)
    (u v : Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) : ⟪sqExpCovOp hΩ_bdd l u, v⟫_ℝ =
      ∫ x in SetLike.coe Ω, ∫ y in SetLike.coe Ω,
        Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2)) * u y * v x :=
  inner_closureDomainIntegralCLM hΩ_bdd (fun _ _ ↦ rfl) (posSemidef_sqExpKernel Ω hl) u v

/-- `Papers.«arxiv-2504.01360».sqExpCovOp` is self-adjoint. -/
theorem isSelfAdjoint_sqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) {l : ℝ} (hl : 0 < l) :
    IsSelfAdjoint (sqExpCovOp hΩ_bdd l) := (closureDomainIntegralCLM_props hΩ_bdd
  (posSemidef_sqExpKernel Ω hl) (fun x ↦ by rw [sqExpKernel_apply]; simp)).1

/-- `Papers.«arxiv-2504.01360».sqExpCovOp` is a positive operator. -/
theorem isPositive_sqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) {l : ℝ} (hl : 0 < l) :
    (sqExpCovOp hΩ_bdd l).IsPositive := (closureDomainIntegralCLM_props hΩ_bdd
  (posSemidef_sqExpKernel Ω hl) (fun x ↦ by rw [sqExpKernel_apply]; simp)).2.1

/-- `Papers.«arxiv-2504.01360».sqExpCovOp` has finite nuclear norm. -/
theorem nuclearENorm_sqExpCovOp_lt_top (hΩ_bdd : IsBounded (SetLike.coe Ω))
    {l : ℝ} (hl : 0 < l) : (sqExpCovOp hΩ_bdd l).nuclearENorm < ⊤ :=
  (closureDomainIntegralCLM_props hΩ_bdd (posSemidef_sqExpKernel Ω hl)
    (fun x ↦ by rw [sqExpKernel_apply]; simp)).2.2.1

/-- `Papers.«arxiv-2504.01360».sqExpCovOp` belongs to the trace-class operator ideal. -/
theorem sqExpCovOp_mem_traceClass (hΩ_bdd : IsBounded (SetLike.coe Ω)) {l : ℝ} (hl : 0 < l) :
    sqExpCovOp hΩ_bdd l ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))
      (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]; exact nuclearENorm_sqExpCovOp_lt_top hΩ_bdd hl

/-- Exact trace of `Papers.«arxiv-2504.01360».sqExpCovOp`:
$\mathrm{tr}(C_0^{\exp}) = \mathrm{vol}(\Omega)$. -/
theorem operatorTrace_sqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) {l : ℝ} (hl : 0 < l) :
    (sqExpCovOp hΩ_bdd l).operatorTrace = volume.real (SetLike.coe Ω) :=
  (closureDomainIntegralCLM_props hΩ_bdd (posSemidef_sqExpKernel Ω hl)
    (fun x ↦ by rw [sqExpKernel_apply]; simp)).2.2.2

/-- **Injectivity of $C_0^{\exp}$**: `Papers.«arxiv-2504.01360».sqExpCovOp` has trivial kernel on
$L^2(\Omega)$ for every bounded open domain $\Omega \subset \mathbb{R}^d$ and $l > 0$. -/
theorem ker_sqExpCovOp_eq_bot (hΩ_bdd : IsBounded (SetLike.coe Ω)) {l : ℝ} (hl : 0 < l) :
    LinearMap.ker (sqExpCovOp hΩ_bdd l : Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
  let E := EuclideanSpace ℝ (Fin d); let μΩ : Measure E := volume.restrict (SetLike.coe Ω)
  have hμΩ_fin : IsFiniteMeasure μΩ := ⟨by
    rw [show μΩ Set.univ = volume (SetLike.coe Ω) from Measure.restrict_apply_univ _]
    exact (measure_mono (μ := volume) subset_closure).trans_lt
      (Metric.isCompact_iff_isClosed_bounded.mpr
        ⟨isClosed_closure, hΩ_bdd.closure⟩).measure_lt_top⟩
  have hinner0 : ∫ x in SetLike.coe Ω, ∫ y in SetLike.coe Ω,
      Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2)) * u y * u x = 0 := by
    rw [← inner_sqExpCovOp hΩ_bdd hl u u, hu, inner_zero_left]
  let uPos : E → ℝ := fun x ↦ max (u x) 0; let uNeg : E → ℝ := fun x ↦ max (-u x) 0
  have huPos_m : Measurable uPos := ((Lp.stronglyMeasurable u).measurable).max measurable_const
  have huNeg_m : Measurable uNeg :=
    ((Lp.stronglyMeasurable u).measurable).neg.max measurable_const
  have hu_int : Integrable (⇑u) μΩ := (Lp.memLp u).integrable one_le_two
  have hmax_int (g : E → ℝ) (hg_i : Integrable g μΩ) (hg_m : Measurable (fun x ↦ max (g x) 0)) :
      Integrable (fun x ↦ max (g x) 0) μΩ := hg_i.norm.mono' hg_m.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))
  have huPos_int : Integrable uPos μΩ := hmax_int (⇑u) hu_int huPos_m
  have huNeg_int : Integrable uNeg μΩ := hmax_int (-⇑u) hu_int.neg huNeg_m
  have hsplit (x : E) : uPos x - uNeg x = u x := by
    dsimp [uPos, uNeg]; rcases le_total (u x) 0 with hx | hx <;> simp [hx]
  let ν₁ := μΩ.withDensity (fun x ↦ ENNReal.ofReal (uPos x))
  let ν₂ := μΩ.withDensity (fun x ↦ ENNReal.ofReal (uNeg x))
  have hν_fin (f : E → ℝ) (hf_i : Integrable f μΩ) (hf_nn : ∀ x, 0 ≤ f x) :
      IsFiniteMeasure (μΩ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_i (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have hν₁_fin := hν_fin uPos huPos_int (fun _ ↦ le_max_right _ _)
  have hν₂_fin := hν_fin uNeg huNeg_int (fun _ ↦ le_max_right _ _)
  have hcf_sub (t : E) : charFun ν₁ t - charFun ν₂ t =
      ∫ x, (u x : ℂ) * Complex.exp (⟪x, t⟫_ℝ * Complex.I) ∂μΩ := by
    have hcf_wd (f : E → ℝ) (hf_m : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
        charFun (μΩ.withDensity (fun x ↦ ENNReal.ofReal (f x))) t =
          ∫ x, (f x : ℂ) * Complex.exp (⟪x, t⟫_ℝ * Complex.I) ∂μΩ := by
      rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hf_m.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hf_nn x), Complex.real_smul])
    have hint_cf (f : E → ℝ) (hf_i : Integrable f μΩ) :
        Integrable (fun x ↦ (f x : ℂ) * Complex.exp (⟪x, t⟫_ℝ * Complex.I)) μΩ :=
      hf_i.norm.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [hcf_wd uPos huPos_m (fun _ ↦ le_max_right _ _),
      hcf_wd uNeg huNeg_m (fun _ ↦ le_max_right _ _),
      ← integral_sub (hint_cf uPos huPos_int) (hint_cf uNeg huNeg_int)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← sub_mul, ← Complex.ofReal_sub, hsplit x])
  let F : E → ℂ := fun ξ ↦ charFun ν₁ (l⁻¹ • ξ) - charFun ν₂ (l⁻¹ • ξ)
  have hF_sq (ξ : E) : ((‖F ξ‖ ^ 2 : ℝ) : ℂ) = ∫ p : E × E, ((u p.1 * u p.2 : ℝ) : ℂ) *
      Complex.exp (⟪p.1 - p.2, l⁻¹ • ξ⟫_ℝ * Complex.I) ∂(μΩ.prod μΩ) := by
    have hconj : starRingEnd ℂ (F ξ) =
        ∫ y, (u y : ℂ) * Complex.exp (-(⟪y, l⁻¹ • ξ⟫_ℝ * Complex.I)) ∂μΩ := by
      dsimp [F]; rw [hcf_sub, ← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
          Complex.conj_ofReal, Complex.conj_I, mul_neg])
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hconj]; dsimp [F]
    rw [hcf_sub, ← integral_prod_mul (μ := μΩ) (ν := μΩ)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hpow : Complex.exp (⟪p.1, l⁻¹ • ξ⟫_ℝ * Complex.I) * Complex.exp (-(⟪p.2, l⁻¹ • ξ⟫_ℝ *
        Complex.I)) = Complex.exp (⟪p.1 - p.2, l⁻¹ • ξ⟫_ℝ * Complex.I) := by
      rw [← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]; congr 1; ring
    dsimp only; rw [show ((u p.1 : ℂ) * Complex.exp (⟪p.1, l⁻¹ • ξ⟫_ℝ * Complex.I)) *
        ((u p.2 : ℂ) * Complex.exp (-(⟪p.2, l⁻¹ • ξ⟫_ℝ * Complex.I))) =
      ((u p.1 * u p.2 : ℝ) : ℂ) * (Complex.exp (⟪p.1, l⁻¹ • ξ⟫_ℝ * Complex.I) *
        Complex.exp (-(⟪p.2, l⁻¹ • ξ⟫_ℝ * Complex.I))) by push_cast; ring, hpow]
  have hF_cont : Continuous F := by
    rw [show F = fun ξ ↦ ∫ x, (u x : ℂ) * Complex.exp (⟪x, l⁻¹ • ξ⟫_ℝ * Complex.I) ∂μΩ from
      funext fun ξ ↦ hcf_sub (l⁻¹ • ξ)]
    refine continuous_of_dominated (fun ξ ↦ by fun_prop) (fun ξ ↦ ae_of_all _ fun x ↦ ?_)
      hu_int.norm (ae_of_all _ fun x ↦ by fun_prop)
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_norm_int : Integrable (fun ξ ↦ ‖F ξ‖ ^ 2) (stdGaussian E) :=
    Integrable.of_bound ((continuous_norm.comp hF_cont).pow 2).aestronglyMeasurable
      ((ν₁.real Set.univ + ν₂.real Set.univ) ^ 2) (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))) 2)
  have hswap_int : Integrable (Function.uncurry fun (ξ : E) (p : E × E) ↦
      ((u p.1 * u p.2 : ℝ) : ℂ) * Complex.exp (⟪p.1 - p.2, l⁻¹ • ξ⟫_ℝ * Complex.I))
      ((stdGaussian E).prod (μΩ.prod μΩ)) :=
    ((hu_int.norm.mul_prod hu_int.norm).comp_snd (stdGaussian E)).mono' (by fun_prop)
      (ae_of_all _ fun q ↦ by dsimp [Function.uncurry]; rw [norm_mul, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_mul])
  have hfub : ((∫ ξ, ‖F ξ‖ ^ 2 ∂(stdGaussian E) : ℝ) : ℂ) = ((∫ x in SetLike.coe Ω,
      ∫ y in SetLike.coe Ω, Real.exp (-‖x - y‖ ^ 2 / (2 * l ^ 2)) * u y * u x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp_rw [hF_sq]; rw [integral_integral_swap hswap_int]
    have hinner_eq (p : E × E) : (∫ ξ, ((u p.1 * u p.2 : ℝ) : ℂ) *
        Complex.exp (⟪p.1 - p.2, l⁻¹ • ξ⟫_ℝ * Complex.I) ∂(stdGaussian E)) =
        ((u p.1 * u p.2 * Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * l ^ 2)) : ℝ) : ℂ) := by
      rw [integral_const_mul, show (∫ ξ, Complex.exp (⟪p.1 - p.2, l⁻¹ • ξ⟫_ℝ * Complex.I)
          ∂(stdGaussian E)) = charFun (stdGaussian E) (l⁻¹ • (p.1 - p.2)) by
        rw [charFun_apply]; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
          dsimp only; rw [real_inner_smul_right, ← real_inner_smul_left, real_inner_comm]),
        charFun_stdGaussian, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
        ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_mul, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]; congr 2; field_simp [hl.ne']
    simp_rw [hinner_eq, integral_complex_ofReal]; congr 1
    have hprod_int : Integrable (fun p : E × E ↦
        u p.1 * u p.2 * Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * l ^ 2))) (μΩ.prod μΩ) := by
      refine (hu_int.norm.mul_prod hu_int.norm).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    rw [integral_prod _ hprod_int]; exact integral_congr_ae (ae_of_all _ fun x ↦
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring))
  have hae_zero : (fun ξ ↦ ‖F ξ‖ ^ 2) =ᵐ[stdGaussian E] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hF_norm_int).1
      (Complex.ofReal_inj.mp (hfub.trans (by rw [hinner0, Complex.ofReal_zero])))
  have : (stdGaussian E).IsOpenPosMeasure := isOpenPosMeasure_stdGaussian E
  have heq_on : Set.EqOn (fun ξ ↦ ‖F ξ‖ ^ 2) 0 Set.univ := Measure.eqOn_open_of_ae_eq
    (by simpa using hae_zero) isOpen_univ
    (Continuous.continuousOn (by fun_prop)) continuousOn_const
  have hcf_eq : charFun ν₁ = charFun ν₂ := by
    ext t; have h0 : ‖F (l • t)‖ ^ 2 = 0 := heq_on (Set.mem_univ (l • t))
    rw [sq_eq_zero_iff, norm_eq_zero] at h0; dsimp [F] at h0
    rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at h0; exact sub_eq_zero.mp h0
  have hae_ofReal :
      (fun x ↦ ENNReal.ofReal (uPos x)) =ᵐ[μΩ] fun x ↦ ENNReal.ofReal (uNeg x) :=
    (Measure.rnDeriv_withDensity μΩ huPos_m.ennreal_ofReal).symm.trans
      ((by rw [Measure.ext_of_charFun hcf_eq] : ν₁.rnDeriv μΩ =ᵐ[μΩ] ν₂.rnDeriv μΩ).trans
        (Measure.rnDeriv_withDensity μΩ huNeg_m.ennreal_ofReal))
  refine Lp.ext ?_; filter_upwards [hae_ofReal, Lp.coeFn_zero ℝ 2 μΩ] with x hx h0
  have hpos_eq := (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).1 hx
  change u x = (0 : Lp ℝ 2 μΩ) x; rw [h0, Pi.zero_apply, ← hsplit x]
  dsimp only [uPos, uNeg]; rw [hpos_eq, sub_self]
end SqExpCovariance

section PerSqExpCovariance
/-- Raw 1D periodic squared exponential kernel
$\exp(-2 \sin^2(\pi |x - y| / p) / l^2)$ (`\label{prior2}`). -/
def perSqExpKernelRaw (l p : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-2 * Real.sin (Real.pi * |x 0 - y 0| / p) ^ 2 / l ^ 2)

/-- Unfolding identity for `Papers.«arxiv-2504.01360».perSqExpKernelRaw`. -/
theorem perSqExpKernelRaw_def (l p : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    perSqExpKernelRaw l p x y =
      Real.exp (-2 * Real.sin (Real.pi * |x 0 - y 0| / p) ^ 2 / l ^ 2) := by rfl

private lemma sin_abs_sq_eq (a p : ℝ) :
    Real.sin (Real.pi * |a| / p) ^ 2 = Real.sin (Real.pi * a / p) ^ 2 := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_neg ha, show Real.pi * -a / p = -(Real.pi * a / p) by ring, Real.sin_neg, neg_sq]

/-- Exact `p`-periodicity in the first variable for `Papers.«arxiv-2504.01360».perSqExpKernelRaw`.
-/
theorem perSqExpKernelRaw_add_period_left (l : ℝ) {p : ℝ} (hp : p ≠ 0)
    (x y e₀ : EuclideanSpace ℝ (Fin 1)) (he₀ : e₀ 0 = p) :
    perSqExpKernelRaw l p (x + e₀) y = perSqExpKernelRaw l p x y := by
  rw [perSqExpKernelRaw_def, perSqExpKernelRaw_def, sin_abs_sq_eq, sin_abs_sq_eq,
    show Real.pi * ((x + e₀) 0 - y 0) / p = Real.pi * (x 0 - y 0) / p + Real.pi by
      simp only [PiLp.add_apply, he₀]; field_simp [hp]; ring, Real.sin_add_pi, neg_sq]

/-- Exact `p`-periodicity in the second variable for
`Papers.«arxiv-2504.01360».perSqExpKernelRaw`. -/
theorem perSqExpKernelRaw_add_period_right (l : ℝ) {p : ℝ} (hp : p ≠ 0)
    (x y e₀ : EuclideanSpace ℝ (Fin 1)) (he₀ : e₀ 0 = p) :
    perSqExpKernelRaw l p x (y + e₀) = perSqExpKernelRaw l p x y := by
  rw [perSqExpKernelRaw_def, perSqExpKernelRaw_def, sin_abs_sq_eq, sin_abs_sq_eq,
    show Real.pi * (x 0 - (y + e₀) 0) / p = Real.pi * (x 0 - y 0) / p - Real.pi by
      simp only [PiLp.add_apply, he₀]; field_simp [hp]; ring, Real.sin_sub_pi, neg_sq]
variable (Ω : Opens (EuclideanSpace ℝ (Fin 1)))

/-- Continuous 1D periodic squared exponential kernel on `closure Ω × closure Ω`. -/
def perSqExpKernel (l p : ℝ) :
    C(↥(closure (SetLike.coe Ω)) × ↥(closure (SetLike.coe Ω)), ℝ) :=
  ⟨fun q ↦ perSqExpKernelRaw l p q.1.1 q.2.1, by
    refine Real.continuous_exp.comp ?_
    have h1 : Continuous (fun q : ↥(closure (SetLike.coe Ω)) × ↥(closure (SetLike.coe Ω)) ↦
        q.1.1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun q : ↥(closure (SetLike.coe Ω)) × ↥(closure (SetLike.coe Ω)) ↦
        q.2.1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    exact ((Real.continuous_sin.comp ((continuous_const.mul
      (h1.sub h2).abs).div_const p)).pow 2 |>.const_mul (-2)).div_const (l ^ 2)⟩

/-- Pointwise evaluation of `Papers.«arxiv-2504.01360».perSqExpKernel`. -/
@[simp, grind =] theorem perSqExpKernel_apply (l p : ℝ) (x y : ↥(closure (SetLike.coe Ω))) :
    perSqExpKernel Ω l p (x, y) =
      Real.exp (-2 * Real.sin (Real.pi * |x.1 0 - y.1 0| / p) ^ 2 / l ^ 2) := by rfl

private lemma perSqExpKernelRaw_eq_exp_inner (l p : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    let Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun z ↦
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * z 0 / p), Real.sin (2 * Real.pi * z 0 / p)]
    perSqExpKernelRaw l p x y =
      Real.exp (-1 / l ^ 2) * Real.exp ((1 / l ^ 2) * ⟪Φ x, Φ y⟫_ℝ) := by
  intro Φ
  have hinner : ⟪Φ x, Φ y⟫_ℝ = Real.cos (2 * Real.pi * (x 0 - y 0) / p) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    rw [mul_comm (Real.cos _), mul_comm (Real.sin _), ← Real.cos_sub]; congr 1; ring
  have htrig : 2 * Real.sin (Real.pi * |x 0 - y 0| / p) ^ 2 =
      1 - Real.cos (2 * Real.pi * (x 0 - y 0) / p) := by
    rw [sin_abs_sq_eq, show 2 * Real.pi * (x 0 - y 0) / p = 2 * (Real.pi * (x 0 - y 0) / p) by
      ring, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (Real.pi * (x 0 - y 0) / p)]
  rw [perSqExpKernelRaw_def, hinner, ← Real.exp_add]; congr 1
  rw [show -2 * Real.sin (Real.pi * |x 0 - y 0| / p) ^ 2 / l ^ 2 =
      -(2 * Real.sin (Real.pi * |x 0 - y 0| / p) ^ 2) / l ^ 2 by ring, htrig]; ring

/-- Positive semidefiniteness of `perSqExpKernel` via `Matrix.PosSemidef.real_exp`. -/
theorem posSemidef_perSqExpKernel (l p : ℝ) (n : ℕ) (x : Fin n → ↥(closure (SetLike.coe Ω))) :
    (Matrix.of fun i j ↦ perSqExpKernel Ω l p (x i, x j)).PosSemidef := by
  let Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * z 0 / p), Real.sin (2 * Real.pi * z 0 / p)]
  have hfinal := (((Matrix.posSemidef_gram ℝ fun i : Fin n ↦ Φ (x i).1).smul
    (by positivity : (0 : ℝ) ≤ 1 / l ^ 2)).real_exp).smul (Real.exp_nonneg (-1 / l ^ 2))
  convert hfinal using 1; ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.gram_apply, Matrix.of_apply,
    perSqExpKernel_apply]
  exact perSqExpKernelRaw_eq_exp_inner l p (x i).1 (x j).1
variable {Ω}

/-- **Periodic squared exponential covariance operator** $C_0^{\mathrm{per}}$ (`\label{prior2}`).
-/
def perSqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) →L[ℝ] Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) :=
  closureDomainIntegralCLM hΩ_bdd (perSqExpKernel Ω l p)

/-- Unfolding identity for `Papers.«arxiv-2504.01360».perSqExpCovOp`. -/
theorem perSqExpCovOp_def (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    perSqExpCovOp hΩ_bdd l p = closureDomainIntegralCLM hΩ_bdd (perSqExpKernel Ω l p) := by rfl

/-- Exact integral representation of `Papers.«arxiv-2504.01360».perSqExpCovOp` (`\label{prior2}`).
-/
theorem inner_perSqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ)
    (u v : Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) : ⟪perSqExpCovOp hΩ_bdd l p u, v⟫_ℝ =
      ∫ x in SetLike.coe Ω, ∫ y in SetLike.coe Ω,
        Real.exp (-2 * Real.sin (Real.pi * |x 0 - y 0| / p) ^ 2 / l ^ 2) * u y * v x :=
  inner_closureDomainIntegralCLM hΩ_bdd (fun _ _ ↦ rfl) (posSemidef_perSqExpKernel Ω l p) u v

/-- `Papers.«arxiv-2504.01360».perSqExpCovOp` is self-adjoint. -/
theorem isSelfAdjoint_perSqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    IsSelfAdjoint (perSqExpCovOp hΩ_bdd l p) := (closureDomainIntegralCLM_props hΩ_bdd
  (posSemidef_perSqExpKernel Ω l p) (fun x ↦ by rw [perSqExpKernel_apply]; simp)).1

/-- `Papers.«arxiv-2504.01360».perSqExpCovOp` is a positive operator. -/
theorem isPositive_perSqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    (perSqExpCovOp hΩ_bdd l p).IsPositive := (closureDomainIntegralCLM_props hΩ_bdd
  (posSemidef_perSqExpKernel Ω l p) (fun x ↦ by rw [perSqExpKernel_apply]; simp)).2.1

/-- `Papers.«arxiv-2504.01360».perSqExpCovOp` has finite nuclear norm. -/
theorem nuclearENorm_perSqExpCovOp_lt_top (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    (perSqExpCovOp hΩ_bdd l p).nuclearENorm < ⊤ := (closureDomainIntegralCLM_props hΩ_bdd
  (posSemidef_perSqExpKernel Ω l p) (fun x ↦ by rw [perSqExpKernel_apply]; simp)).2.2.1

/-- `Papers.«arxiv-2504.01360».perSqExpCovOp` belongs to the trace-class operator ideal. -/
theorem perSqExpCovOp_mem_traceClass (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    perSqExpCovOp hΩ_bdd l p ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))
      (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  exact nuclearENorm_perSqExpCovOp_lt_top hΩ_bdd l p

/-- Exact trace of `Papers.«arxiv-2504.01360».perSqExpCovOp`:
$\mathrm{tr}(C_0^{\mathrm{per}}) = \mathrm{vol}(\Omega)$. -/
theorem operatorTrace_perSqExpCovOp (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    (perSqExpCovOp hΩ_bdd l p).operatorTrace = volume.real (SetLike.coe Ω) :=
  (closureDomainIntegralCLM_props hΩ_bdd (posSemidef_perSqExpKernel Ω l p)
    (fun x ↦ by rw [perSqExpKernel_apply]; simp)).2.2.2
end PerSqExpCovariance

section SqExpAndPerGaussian
local instance instFactTwoNeTopSqExp : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section SqExpMeasure
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {instM : MeasurableSpace (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))}
  {hB : BorelSpace (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))}

/-- Centered Gaussian measure $\mathcal{N}(0, C_0^{\exp})$ on $L^2(\Omega)$. -/
def sqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l : ℝ) :
    Measure (Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) :=
  let _ := instM; have := hB
  hilbertGaussian 0 (sqExpCovOp hΩ_bdd l)

/-- Unfolding identity for `Papers.«arxiv-2504.01360».sqExpGaussian`. -/
theorem sqExpGaussian_def (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l : ℝ) :
    sqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l =
      let _ := instM; have := hB; hilbertGaussian 0 (sqExpCovOp hΩ_bdd l) := by rfl

instance instIsGaussianSqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l : ℝ) :
    IsGaussian (sqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l) := by
  let _ := instM; have := hB; rw [sqExpGaussian_def]; infer_instance

/-- The Bochner mean of `Papers.«arxiv-2504.01360».sqExpGaussian` is `0`. -/
@[simp] theorem integral_sqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l : ℝ) :
    ∫ q, q ∂(sqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l) = 0 := by
  let _ := instM; have := hB; exact integral_hilbertGaussian 0 (sqExpCovOp hΩ_bdd l)

/-- Centered covariance operator of `Papers.«arxiv-2504.01360».sqExpGaussian`. -/
@[simp] theorem centeredCovarianceOperator_sqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω))
    {l : ℝ} (hl : 0 < l) :
    centeredCovarianceOperator (sqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l) =
      sqExpCovOp hΩ_bdd l := by
  let _ := instM; have := hB
  exact centeredCovarianceOperator_hilbertGaussian 0 (isPositive_sqExpCovOp hΩ_bdd hl)
    (sqExpCovOp_mem_traceClass hΩ_bdd hl)

/-- `Papers.«arxiv-2504.01360».sqExpGaussian` is open-positive on $L^2(\Omega)$. -/
theorem isOpenPosMeasure_sqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω))
    {l : ℝ} (hl : 0 < l) :
    (sqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l).IsOpenPosMeasure := by
  let _ := instM; have := hB
  refine IsGaussian.isOpenPosMeasure_of_ker_centeredCovarianceOperator_eq_bot ?_
  rw [centeredCovarianceOperator_sqExpGaussian hΩ_bdd hl]
  exact ker_sqExpCovOp_eq_bot hΩ_bdd hl

/-- Full topological support `(sqExpGaussian hΩ_bdd l).support = Set.univ`. -/
@[simp] theorem support_sqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω)) {l : ℝ} (hl : 0 < l) :
    (sqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l).support = Set.univ := by
  let _ := instM; have := hB
  have := isOpenPosMeasure_sqExpGaussian (instM := instM) (hB := hB) hΩ_bdd hl
  exact Measure.support_eq_univ
end SqExpMeasure

section PerSqExpMeasure
variable {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
  {instM : MeasurableSpace (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))}
  {hB : BorelSpace (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))}

/-- Centered Gaussian measure $\mathcal{N}(0, C_0^{\mathrm{per}})$ on $L^2(\Omega)$. -/
def perSqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    Measure (Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) :=
  let _ := instM; have := hB
  hilbertGaussian 0 (perSqExpCovOp hΩ_bdd l p)

/-- Unfolding identity for `Papers.«arxiv-2504.01360».perSqExpGaussian`. -/
theorem perSqExpGaussian_def (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    perSqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l p =
      let _ := instM; have := hB; hilbertGaussian 0 (perSqExpCovOp hΩ_bdd l p) := by rfl

instance instIsGaussianPerSqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    IsGaussian (perSqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l p) := by
  let _ := instM; have := hB; rw [perSqExpGaussian_def]; infer_instance

/-- The Bochner mean of `Papers.«arxiv-2504.01360».perSqExpGaussian` is `0`. -/
@[simp] theorem integral_perSqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω)) (l p : ℝ) :
    ∫ q, q ∂(perSqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l p) = 0 := by
  let _ := instM; have := hB; exact integral_hilbertGaussian 0 (perSqExpCovOp hΩ_bdd l p)

/-- Centered covariance operator of `Papers.«arxiv-2504.01360».perSqExpGaussian`. -/
@[simp] theorem centeredCovarianceOperator_perSqExpGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (l p : ℝ) :
    centeredCovarianceOperator (perSqExpGaussian (instM := instM) (hB := hB) hΩ_bdd l p) =
      perSqExpCovOp hΩ_bdd l p := by
  let _ := instM; have := hB
  exact centeredCovarianceOperator_hilbertGaussian 0 (isPositive_perSqExpCovOp hΩ_bdd l p)
    (perSqExpCovOp_mem_traceClass hΩ_bdd l p)
end PerSqExpMeasure
end SqExpAndPerGaussian
end Papers.arxiv_2504_01360
