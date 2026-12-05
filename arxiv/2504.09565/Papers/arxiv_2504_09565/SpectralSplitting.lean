module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2504_09565.Lattice

import PaperLib.Analysis.Spectral.HolomorphicProjection
import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kato–Rellich Spectral Splitting for Two-Fold Kernel Dirac Cones

General analytic perturbation theory and $2 \times 2$ Hermitian reduction for an entire
analytic self-adjoint operator family $H(k)$ on `EdgeState` having an isolated two-fold
zero eigenvalue at $k = 0$, proving linear cone splitting $E_{\pm}(k) = \pm e_1 |k| +
O(k^2)$ with genuine point-spectrum eigenvectors in Borui Miao and Yi Zhu, *Zero-energy Edge
States of Tight-Binding Models for Generalized Honeycomb-Structured Materials*
(`arXiv:2504.09565v2`, `Manuscript_rev2.tex`, Subsections 3.4
and 4.4).

## Main declarations

* `Papers.«arxiv-2504.09565».linear_dirac_splitting_of_twofold_ker`: linear spectral
  splitting $E_{\pm}(k) = \pm \|\langle u_A, H_1 u_B \rangle\| |k| + O(k^2)$ with nonzero
  eigenvectors and strict sign separation $E_-(k) < 0 < E_+(k)$ for $0 < |k| < \delta$.

## Source correspondence

Corresponds to the degenerate perturbation argument in
`Manuscript_rev2.tex`, Subsection 3.4 (`L768–948`,
`\label{rmk:spectral_isolation}`, `\label{thm:CrossingCurveI}`) and Subsection 4.4 (`L1276–1285`,
`L1440–1481`, `\label{thm:CrossingCurveII}`), formulated abstractly for any analytic self-adjoint
family `H : ℂ → EdgeState →L[ℂ] EdgeState`.

## Formalization notes

None in the abstract perturbation reduction.
-/

public section

noncomputable section

open Complex Filter Metric Topology
open scoped InnerProduct InnerProductSpace Matrix

namespace Papers.arxiv_2504_09565

/-! ### 1. Real-analytic bilinear, Gram–Schmidt, and Taylor helpers -/

private def innerComplexBilin : EdgeState →L[ℝ] EdgeState →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℂ
          map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
          map_smul' := fun r y ↦ by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul ℂ r y, inner_smul_right, Complex.coe_algebraMap,
              ← Complex.real_smul] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        rw [← algebraMap_smul ℂ r x, inner_smul_left, Complex.coe_algebraMap,
          Complex.conj_ofReal, ← Complex.real_smul] }
    1 fun x y ↦ by simpa using norm_inner_le_norm x y

private def clmEvalBilin : (EdgeState →L[ℂ] EdgeState) →L[ℝ] EdgeState →L[ℝ] EdgeState :=
  LinearMap.mkContinuous₂
    { toFun := fun T ↦ T.toLinearMap.restrictScalars ℝ
      map_add' := fun T₁ T₂ ↦ LinearMap.ext fun x ↦ by simp
      map_smul' := fun r T ↦ LinearMap.ext fun x ↦ by simp }
    1 fun T x ↦ by simpa using ContinuousLinearMap.le_opNorm T x

private def csmulBilin : ℂ →L[ℝ] EdgeState →L[ℝ] EdgeState :=
  LinearMap.mkContinuous₂
    { toFun := fun c ↦
        { toFun := fun x ↦ c • x
          map_add' := fun x y ↦ smul_add c x y
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul ℂ r x, smul_smul, mul_comm, ← smul_smul,
              algebraMap_smul] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ add_smul c₁ c₂ x
      map_smul' := fun r c ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        rw [Complex.real_smul, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul] }
    1 fun c x ↦ by simp [norm_smul]

private lemma analyticAt_inner_complex {u v : ℝ → EdgeState} {k : ℝ}
    (hu : AnalyticAt ℝ u k) (hv : AnalyticAt ℝ v k) :
    AnalyticAt ℝ (fun t ↦ ⟪u t, v t⟫_ℂ) k :=
  (innerComplexBilin.analyticAt_bilinear (u k, v k)).comp₂ hu hv

private lemma analyticAt_clm_apply {T : ℝ → EdgeState →L[ℂ] EdgeState} {u : ℝ → EdgeState}
    {k : ℝ} (hT : AnalyticAt ℝ T k) (hu : AnalyticAt ℝ u k) :
    AnalyticAt ℝ (fun t ↦ T t (u t)) k :=
  (clmEvalBilin.analyticAt_bilinear (T k, u k)).comp₂ hT hu

private lemma analyticAt_csmul {c : ℝ → ℂ} {u : ℝ → EdgeState} {k : ℝ}
    (hc : AnalyticAt ℝ c k) (hu : AnalyticAt ℝ u k) :
    AnalyticAt ℝ (fun t ↦ c t • u t) k :=
  (csmulBilin.analyticAt_bilinear (c k, u k)).comp₂ hc hu

private lemma analyticAt_inv_sqrt {g : ℝ → ℝ} {k : ℝ}
    (hg : AnalyticAt ℝ g k) (hpos : 0 < g k) :
    AnalyticAt ℝ (fun t ↦ (Real.sqrt (g t))⁻¹) k := by
  have hφ : AnalyticAt ℝ (fun t ↦ Real.exp (Real.log (g t) * (-(1 / 2 : ℝ)))) k :=
    ((hg.log hpos).mul analyticAt_const).rexp'
  refine hφ.congr ?_
  filter_upwards [hg.continuousAt.eventually (Ioi_mem_nhds hpos)] with t ht
  rw [← Real.rpow_def_of_pos ht, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]

private lemma analyticAt_zero_isBigO_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : AnalyticAt ℝ f 0) :
    (fun k : ℝ ↦ f k - (f 0 + k • deriv f 0)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) := by
  obtain ⟨p, hp⟩ := hf
  have hO := hp.isBigO_sub_partialSum_pow 2
  have hsum : ∀ k : ℝ, p.partialSum 2 k = f 0 + k • deriv f 0 := fun k ↦ by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one]
    have hp0 : p 0 (fun _ ↦ k) = f 0 := hp.coeff_zero (fun _ ↦ k)
    have hp1 : p 1 (fun _ ↦ k) = k • deriv f 0 := by
      have h1 : p 1 (fun _ ↦ k) = continuousMultilinearCurryFin1 ℝ ℝ F (p 1) k := rfl
      rw [h1, ← hp.fderiv_eq]
      calc (fderiv ℝ f 0) k = (fderiv ℝ f 0) (k • (1 : ℝ)) := by simp
        _ = k • (fderiv ℝ f 0 1) := (fderiv ℝ f 0).map_smul k 1
    rw [hp0, hp1]
  simpa only [zero_add, hsum, Real.norm_eq_abs, sq_abs] using hO

private lemma hasDerivAt_re_of_complex {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t ↦ (g t).re) g'.re x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hg ⊢
  refine (Asymptotics.isBigO_iff.mpr
    ⟨1, Filter.Eventually.of_forall fun h ↦ ?_⟩).trans_isLittleO hg
  have hre : (g (x + h)).re - (g x).re - h • g'.re = (g (x + h) - g x - h • g').re := by
    simp [Complex.real_smul]
  rw [hre, Real.norm_eq_abs, one_mul]
  exact Complex.abs_re_le_norm _

private lemma re_inner_self_eq_norm_sq (w : EdgeState) : RCLike.re ⟪w, w⟫_ℂ = ‖w‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma inner_inv_sqrt_smul_self {w : EdgeState} (hw : w ≠ 0) :
    ⟪(Real.sqrt (RCLike.re ⟪w, w⟫_ℂ))⁻¹ • w,
      (Real.sqrt (RCLike.re ⟪w, w⟫_ℂ))⁻¹ • w⟫_ℂ = 1 := by
  have hs : Real.sqrt (RCLike.re ⟪w, w⟫_ℂ) = ‖w‖ := by
    rw [re_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hs, ← algebraMap_smul ℂ (‖w‖⁻¹), inner_smul_left, inner_smul_right,
    Complex.coe_algebraMap, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, ← RCLike.algebraMap_eq_ofReal, Complex.coe_algebraMap]
  have hreal : ‖w‖⁻¹ * (‖w‖⁻¹ * ‖w‖ ^ 2) = 1 := by
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    field_simp [hn]
  exact_mod_cast hreal

/-! ### 2. Range of the circle Riesz projection at `0` equals `ker (H 0)` -/

private lemma range_circleRieszProjection_eq_ker
    {T : EdgeState →L[ℂ] EdgeState} (hSA : IsSelfAdjoint T)
    {r : ℝ} (hr : 0 < r) (hIso : Metric.ball (0 : ℂ) r ∩ spectrum ℂ T = {0}) :
    LinearMap.range (T.circleRieszProjection 0 (r / 2)).toLinearMap =
      LinearMap.ker T.toLinearMap := by
  set R := r / 2
  have hR : 0 < R := half_pos hr
  have hRr : R < r := half_lt_self hr
  let A : EdgeState →ₗ.[ℂ] EdgeState := T.toLinearMap.toPMap ⊤
  have hIsoA : Metric.ball (0 : ℂ) r ∩ A.spectrum = {0} := by
    rwa [ContinuousLinearMap.spectrum_toPMap_top]
  have hisoA : A.IsIsolatedSpectralPoint 0 :=
    LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, hIsoA⟩
  let C := TauCeti.Contour.circleCycle 0 R
  have hC : A.IsSpectralCycle {0} C := LinearPMap.isSpectralCycle_circleCycle hIsoA hR hRr
  have hres : Metric.sphere (0 : ℂ) R ⊆ resolventSet ℂ T := by
    have hCin := hC.isIn_resolventSet
    rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle,
      abs_of_pos hR] at hCin
    exact fun z hz ↦ (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff T z).mp (hCin hz)
  have hP_eq : T.circleRieszProjection 0 R = A.rieszProjection C :=
    ContinuousLinearMap.circleRieszProjection_eq_rieszProjection hR.le hres
  have hpt_eq : A.pointRieszProjection 0 = T.circleRieszProjection 0 R :=
    (LinearPMap.pointRieszProjection_eq_rieszProjection hisoA hC).trans hP_eq.symm
  refine le_antisymm ?_ ?_
  · rw [hP_eq]
    let M := LinearMap.range (A.rieszProjection C).toLinearMap
    have hM_closed : IsClosed (M : Set EdgeState) := LinearPMap.isClosed_range_rieszProjection hC
    have hM_comp : CompleteSpace M := hM_closed.completeSpace_coe
    let AM : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
    have hAM_sa : IsSelfAdjoint AM := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro y₁ y₂
      change ⟪(AM y₁ : EdgeState), (y₂ : EdgeState)⟫_ℂ = ⟪(y₁ : EdgeState), (AM y₂ : EdgeState)⟫_ℂ
      rw [LinearPMap.coe_spectralPartOnRange_apply hC,
        LinearPMap.coe_spectralPartOnRange_apply hC]
      have hA₁ : A ⟨(y₁ : EdgeState), LinearPMap.range_rieszProjection_le_domain hC y₁.2⟩ =
          T (y₁ : EdgeState) := LinearMap.toPMap_apply T.toLinearMap ⊤ _
      have hA₂ : A ⟨(y₂ : EdgeState), LinearPMap.range_rieszProjection_le_domain hC y₂.2⟩ =
          T (y₂ : EdgeState) := LinearMap.toPMap_apply T.toLinearMap ⊤ _
      rw [hA₁, hA₂, ← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hSA]
    have hrad : spectralRadius ℂ AM = (‖AM‖₊ : ENNReal) := AM.spectralRadius_eq_nnNorm hAM_sa
    have hrad0 : spectralRadius ℂ AM = 0 := by
      rw [spectralRadius_eq_of_unital, LinearPMap.spectrum_spectralPartOnRange hC]; simp
    have hAM0 : AM = 0 := by
      rw [hrad0] at hrad
      exact nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp hrad.symm)
    intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hy0 : (AM ⟨y, hy⟩ : EdgeState) = 0 := by
      simpa using congrArg (fun S : M →L[ℂ] M ↦ (S ⟨y, hy⟩ : EdgeState)) hAM0
    rw [LinearPMap.coe_spectralPartOnRange_apply hC] at hy0
    simpa [A, LinearMap.toPMap_apply] using hy0
  · intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    rw [← hpt_eq]
    have hAx : A ⟨x, Submodule.mem_top⟩ = (0 : ℂ) • x := by
      simpa [A, LinearMap.toPMap_apply] using hx
    exact LinearPMap.eigenspace_subset_range_pointRieszProjection hisoA hAx

/-! ### 3. Holomorphic basis and real-analytic complex Gram–Schmidt frame -/

private lemma exists_realAnalytic_orthonormal_frame_range
    {H : ℂ → EdgeState →L[ℂ] EdgeState}
    (hAn : AnalyticOnNhd ℂ H Set.univ) (hSA0 : IsSelfAdjoint (H 0))
    {r : ℝ} (hr : 0 < r) (hIso : Metric.ball (0 : ℂ) r ∩ spectrum ℂ (H 0) = {0})
    {uA uB : EdgeState}
    (hKer : LinearMap.ker (H 0).toLinearMap = Submodule.span ℂ {uA, uB})
    (huA_norm : ‖uA‖ = 1) (huB_norm : ‖uB‖ = 1) (huAB_orth : ⟪uA, uB⟫_ℂ = 0) :
    ∃ r₀ > 0, ∃ f : Fin 2 → ℝ → EdgeState,
      (∀ i, AnalyticOnNhd ℝ (f i) (Metric.ball (0 : ℝ) r₀)) ∧
      f 0 0 = uA ∧ f 1 0 = uB ∧
      (∀ k ∈ Metric.ball (0 : ℝ) r₀,
        Metric.sphere (0 : ℂ) (r / 2) ⊆ resolventSet ℂ (H (k : ℂ))) ∧
      (∀ k ∈ Metric.ball (0 : ℝ) r₀, Orthonormal ℂ (fun i ↦ f i k)) ∧
      (∀ k ∈ Metric.ball (0 : ℝ) r₀,
        Submodule.span ℂ (Set.range (fun i ↦ f i k)) =
          LinearMap.range ((H (k : ℂ)).circleRieszProjection 0 (r / 2)).toLinearMap) := by
  set R := r / 2
  have hR : 0 < R := half_pos hr
  have hRr : R < r := half_lt_self hr
  let A₀ : EdgeState →ₗ.[ℂ] EdgeState := (H 0).toLinearMap.toPMap ⊤
  have hIsoA₀ : Metric.ball (0 : ℂ) r ∩ A₀.spectrum = {0} := by
    rwa [ContinuousLinearMap.spectrum_toPMap_top]
  let C := TauCeti.Contour.circleCycle 0 R
  have hC₀ : A₀.IsSpectralCycle {0} C := LinearPMap.isSpectralCycle_circleCycle hIsoA₀ hR hRr
  obtain ⟨δ_res, hδ_res, hstab⟩ :=
    ContinuousLinearMap.exists_pos_forall_isIn_resolventSet_cycle hC₀.isIn_resolventSet
  obtain ⟨r₀, hr₀, hball_res⟩ :=
    Metric.continuousAt_iff.mp (hAn 0 (Set.mem_univ 0)).continuousAt δ_res hδ_res
  have hres : ∀ z ∈ Metric.ball (0 : ℂ) r₀, Metric.sphere (0 : ℂ) R ⊆ resolventSet ℂ (H z) :=
    fun z hz ↦ by
      have hCin := hstab (H z) (by simpa [dist_eq_norm] using hball_res hz)
      rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle,
        abs_of_pos hR] at hCin
      exact fun w hw ↦ (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ _).mp (hCin hw)
  let P : ℂ → EdgeState →L[ℂ] EdgeState := fun z ↦ (H z).circleRieszProjection 0 R
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 r₀) := fun z hz ↦
    (ContinuousLinearMap.differentiableAt_circleRieszProjection Metric.isOpen_ball
      (hAn.differentiableOn.mono (Set.subset_univ _)) hz hR.le
      (hres z hz)).differentiableWithinAt
  have hP_idem : ∀ z ∈ Metric.ball (0 : ℂ) r₀, P z * P z = P z := fun z hz ↦
    ContinuousLinearMap.circleRieszProjection_mul_self hR (hres z hz)
  have hP0_range : LinearMap.range (P 0).toLinearMap = Submodule.span ℂ {uA, uB} :=
    (range_circleRieszProjection_eq_ker hSA0 hr hIso).trans hKer
  let v : Fin 2 → EdgeState := ![uA, uB]
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    · exact ⟨by simp [v, inner_self_eq_norm_sq_to_K, huA_norm], by simp [v, huAB_orth]⟩
    · refine ⟨?_, by simp [v, inner_self_eq_norm_sq_to_K, huB_norm]⟩
      rw [show (if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = 0 from rfl]
      dsimp only [v, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← inner_conj_symm, huAB_orth, map_zero]
  have hv_span : Submodule.span ℂ (Set.range v) = LinearMap.range (P 0).toLinearMap := by
    have hrange : Set.range v = {uA, uB} := by
      ext x; simp [v, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hrange, hP0_range]
  have hv_mem : ∀ j, v j ∈ LinearMap.range (P 0).toLinearMap := fun j ↦ by
    rw [← hv_span]; exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨x, hx_diff, hx0, hx_mem, hx_li, hx_span_fun⟩ :=
    ContinuousLinearMap.exists_holomorphic_frame_range Metric.isOpen_ball (convex_ball 0 r₀)
      (Metric.mem_ball_self hr₀) hP_diff hP_idem hv_mem hv_orth.linearIndependent
  have hx_span : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      Submodule.span ℂ (Set.range (fun j ↦ x j z)) = LinearMap.range (P z).toLinearMap :=
    hx_span_fun hv_span
  let xR : Fin 2 → ℝ → EdgeState := fun j k ↦ x j (k : ℂ)
  have hxR_an : ∀ j, AnalyticOnNhd ℝ (xR j) (Metric.ball (0 : ℝ) r₀) := fun j k hk ↦ by
    have hkC : (k : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hk
    have hxj : AnalyticAt ℂ (x j) (k : ℂ) :=
      ((hx_diff j).analyticOnNhd Metric.isOpen_ball) (k : ℂ) hkC
    exact (hxj.restrictScalars).comp (Complex.ofRealCLM.analyticAt k)
  let f₀ : ℝ → EdgeState := fun k ↦ (Real.sqrt (RCLike.re ⟪xR 0 k, xR 0 k⟫_ℂ))⁻¹ • xR 0 k
  let y₁ : ℝ → EdgeState := fun k ↦ xR 1 k - ⟪f₀ k, xR 1 k⟫_ℂ • f₀ k
  let f₁ : ℝ → EdgeState := fun k ↦ (Real.sqrt (RCLike.re ⟪y₁ k, y₁ k⟫_ℂ))⁻¹ • y₁ k
  let f : Fin 2 → ℝ → EdgeState := ![f₀, f₁]
  have hk_ballC : ∀ k ∈ Metric.ball (0 : ℝ) r₀, (k : ℂ) ∈ Metric.ball (0 : ℂ) r₀ :=
    fun k hk ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hk
  have hx0_ne : ∀ k ∈ Metric.ball (0 : ℝ) r₀, xR 0 k ≠ 0 := fun k hk ↦
    (hx_li (k : ℂ) (hk_ballC k hk)).ne_zero 0
  have hf₀_an : AnalyticOnNhd ℝ f₀ (Metric.ball (0 : ℝ) r₀) := fun k hk ↦ by
    have hpos : 0 < RCLike.re ⟪xR 0 k, xR 0 k⟫_ℂ := by
      rw [re_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hx0_ne k hk))
    have hg : AnalyticAt ℝ (fun t ↦ RCLike.re ⟪xR 0 t, xR 0 t⟫_ℂ) k :=
      (Complex.reCLM.analyticAt _).comp
        (analyticAt_inner_complex (hxR_an 0 k hk) (hxR_an 0 k hk))
    exact (analyticAt_inv_sqrt hg hpos).smul (hxR_an 0 k hk)
  have hf₀_inner : ∀ k ∈ Metric.ball (0 : ℝ) r₀, ⟪f₀ k, f₀ k⟫_ℂ = 1 := fun k hk ↦
    inner_inv_sqrt_smul_self (hx0_ne k hk)
  have hy₁_ne : ∀ k ∈ Metric.ball (0 : ℝ) r₀, y₁ k ≠ 0 := fun k hk hy0 ↦ by
    let s₀ : ℝ := Real.sqrt (RCLike.re ⟪xR 0 k, xR 0 k⟫_ℂ)
    have h1 : xR 1 k = ⟪f₀ k, xR 1 k⟫_ℂ • f₀ k := sub_eq_zero.mp hy0
    have h2 : xR 1 k = (⟪f₀ k, xR 1 k⟫_ℂ * (s₀⁻¹ : ℂ)) • xR 0 k := by
      conv_lhs => rw [h1]
      change ⟪f₀ k, xR 1 k⟫_ℂ • (s₀⁻¹ • xR 0 k) = _
      rw [← algebraMap_smul ℂ s₀⁻¹, smul_smul, Complex.coe_algebraMap, Complex.ofReal_inv]
    let α := ⟪f₀ k, xR 1 k⟫_ℂ * (s₀⁻¹ : ℂ)
    have hcomb : ∑ j : Fin 2, (![α, -1] : Fin 2 → ℂ) j • xR j k = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
      rw [← h2, add_neg_cancel]
    have hzero :=
      Fintype.linearIndependent_iff.mp (hx_li (k : ℂ) (hk_ballC k hk)) ![α, -1] hcomb 1
    simp at hzero
  have hf₁_an : AnalyticOnNhd ℝ f₁ (Metric.ball (0 : ℝ) r₀) := fun k hk ↦ by
    have hy_an : AnalyticAt ℝ y₁ k :=
      (hxR_an 1 k hk).sub (analyticAt_csmul
        (analyticAt_inner_complex (hf₀_an k hk) (hxR_an 1 k hk)) (hf₀_an k hk))
    have hpos : 0 < RCLike.re ⟪y₁ k, y₁ k⟫_ℂ := by
      rw [re_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hy₁_ne k hk))
    have hg : AnalyticAt ℝ (fun t ↦ RCLike.re ⟪y₁ t, y₁ t⟫_ℂ) k :=
      (Complex.reCLM.analyticAt _).comp (analyticAt_inner_complex hy_an hy_an)
    exact (analyticAt_inv_sqrt hg hpos).smul hy_an
  have hf₁_inner : ∀ k ∈ Metric.ball (0 : ℝ) r₀, ⟪f₁ k, f₁ k⟫_ℂ = 1 := fun k hk ↦
    inner_inv_sqrt_smul_self (hy₁_ne k hk)
  have hf₀_f₁_orth : ∀ k ∈ Metric.ball (0 : ℝ) r₀, ⟪f₀ k, f₁ k⟫_ℂ = 0 := fun k hk ↦ by
    have hy_orth : ⟪f₀ k, y₁ k⟫_ℂ = 0 := by
      dsimp only [y₁]
      rw [inner_sub_right, inner_smul_right, hf₀_inner k hk, mul_one, sub_self]
    dsimp only [f₁]
    rw [← algebraMap_smul ℂ, inner_smul_right, hy_orth, mul_zero]
  have hf00 : f 0 0 = uA := by
    have hx00 : xR 0 0 = uA := by simpa [xR, v] using hx0 0
    simp [f, f₀, hx00, huA_norm]
  have hf10 : f 1 0 = uB := by
    have hx10 : xR 1 0 = uB := by simpa [xR, v] using hx0 1
    have hy10 : y₁ 0 = uB := by simp [y₁, hx10, show f₀ 0 = uA from hf00, huAB_orth]
    simp [f, f₁, hy10, huB_norm]
  refine ⟨r₀, hr₀, f, ?_, hf00, hf10, fun k hk ↦ hres (k : ℂ) (hk_ballC k hk), ?_, ?_⟩
  · intro i; fin_cases i
    · exact hf₀_an
    · exact hf₁_an
  · intro k hk
    rw [orthonormal_iff_ite, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    · exact ⟨by simpa [f] using hf₀_inner k hk, by simpa [f] using hf₀_f₁_orth k hk⟩
    · refine ⟨?_, by simpa [f] using hf₁_inner k hk⟩
      rw [show (if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = 0 from rfl]
      dsimp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← inner_conj_symm, hf₀_f₁_orth k hk, map_zero]
  · intro k hk
    have hkC := hk_ballC k hk
    have hf₀_mem : f₀ k ∈ LinearMap.range (P (k : ℂ)).toLinearMap := by
      dsimp only [f₀]; rw [← algebraMap_smul ℂ]
      exact (LinearMap.range (P (k : ℂ)).toLinearMap).smul_mem _ (hx_mem (k : ℂ) hkC 0)
    have hf₁_mem : f₁ k ∈ LinearMap.range (P (k : ℂ)).toLinearMap := by
      dsimp only [f₁, y₁]; rw [← algebraMap_smul ℂ]
      refine (LinearMap.range (P (k : ℂ)).toLinearMap).smul_mem _ ?_
      exact (LinearMap.range (P (k : ℂ)).toLinearMap).sub_mem (hx_mem (k : ℂ) hkC 1)
        ((LinearMap.range (P (k : ℂ)).toLinearMap).smul_mem _ hf₀_mem)
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · exact hf₀_mem
      · exact hf₁_mem
    · rw [← hx_span (k : ℂ) hkC, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      let s₀ : ℝ := Real.sqrt (RCLike.re ⟪xR 0 k, xR 0 k⟫_ℂ)
      let s₁ : ℝ := Real.sqrt (RCLike.re ⟪y₁ k, y₁ k⟫_ℂ)
      have hsqrt_ne : ∀ {w : EdgeState}, w ≠ 0 →
          Real.sqrt (RCLike.re ⟪w, w⟫_ℂ) ≠ 0 := fun {w} hw ↦ by
        rw [re_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        exact norm_ne_zero_iff.mpr hw
      have hs₀_ne : s₀ ≠ 0 := hsqrt_ne (hx0_ne k hk)
      have hs₁_ne : s₁ ≠ 0 := hsqrt_ne (hy₁_ne k hk)
      have hx0_span : xR 0 k ∈ Submodule.span ℂ (Set.range (fun i ↦ f i k)) := by
        have heq : xR 0 k = (s₀ : ℂ) • f 0 k := by
          change xR 0 k = (s₀ : ℂ) • (s₀⁻¹ • xR 0 k)
          rw [← Complex.coe_algebraMap, algebraMap_smul, smul_smul,
            mul_inv_cancel₀ hs₀_ne, one_smul]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      fin_cases j
      · exact hx0_span
      · change xR 1 k ∈ Submodule.span ℂ (Set.range (fun i ↦ f i k))
        have heq : xR 1 k = (s₁ : ℂ) • f 1 k + ⟪f₀ k, xR 1 k⟫_ℂ • f 0 k := by
          have hy_eq : y₁ k = (s₁ : ℂ) • f 1 k := by
            change y₁ k = (s₁ : ℂ) • (s₁⁻¹ • y₁ k)
            rw [← Complex.coe_algebraMap, algebraMap_smul, smul_smul,
              mul_inv_cancel₀ hs₁_ne, one_smul]
          rw [← hy_eq]
          change xR 1 k = (xR 1 k - ⟪f₀ k, xR 1 k⟫_ℂ • f₀ k) + ⟪f₀ k, xR 1 k⟫_ℂ • f₀ k
          abel
        rw [heq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

/-! ### 4. `2 × 2` Hermitian reduction and main linear Dirac-cone splitting theorem -/

private def hermTwoByTwo (a d : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (a : ℂ) else b)
    else (if j = 0 then star b else (d : ℂ))

private lemma hermTwoByTwo_quad (a d : ℝ) (b : ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let disc := Real.sqrt ((a - d) ^ 2 + 4 * ‖b‖ ^ 2)
    let μ := (a + d + s * disc) / 2
    (μ - a) * (μ - d) = ‖b‖ ^ 2 := by
  intro disc μ
  have hsq : disc ^ 2 = (a - d) ^ 2 + 4 * ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hlin : 4 * ((μ - a) * (μ - d) - ‖b‖ ^ 2) =
      s ^ 2 * disc ^ 2 - ((a - d) ^ 2 + 4 * ‖b‖ ^ 2) := by
    dsimp only [μ]; ring
  rw [hs2, one_mul, hsq, sub_self] at hlin
  linarith

private lemma hermTwoByTwo_mulVec (a d : ℝ) (b : ℂ) {μ : ℝ}
    (hquad : (μ - a) * (μ - d) = ‖b‖ ^ 2) :
    hermTwoByTwo a d b *ᵥ ![b, (μ : ℂ) - (a : ℂ)] =
      (μ : ℂ) • ![b, (μ : ℂ) - (a : ℂ)] := by
  ext i
  rw [Matrix.mulVec_apply_eq_sum]
  fin_cases i <;> dsimp only
  · simp [hermTwoByTwo, Fin.sum_univ_two]; ring
  · have hquadC : ((μ : ℂ) - (a : ℂ)) * ((μ : ℂ) - (d : ℂ)) = (‖b‖ ^ 2 : ℂ) := by
      exact_mod_cast hquad
    have hstar : (starRingEnd ℂ) b * b = (‖b‖ ^ 2 : ℂ) := by rw [Complex.conj_mul']
    suffices h : (starRingEnd ℂ) b * b + (d : ℂ) * ((μ : ℂ) - (a : ℂ)) =
        (μ : ℂ) * ((μ : ℂ) - (a : ℂ)) by
      simpa [hermTwoByTwo, Fin.sum_univ_two] using h
    rw [hstar, ← hquadC]; ring

private lemma lift_matrix_eigenvector
    {H₀ P : EdgeState →L[ℂ] EdgeState} (hcomm : P * H₀ = H₀ * P)
    {f : Fin 2 → EdgeState} (horth : Orthonormal ℂ f)
    (hspan : Submodule.span ℂ (Set.range f) = LinearMap.range P.toLinearMap)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ i j, M i j = ⟪f i, H₀ (f j)⟫_ℂ)
    (μ : ℂ) {c : Fin 2 → ℂ} (hc : c ≠ 0) (hMeig : M *ᵥ c = μ • c) :
    let v := c 0 • f 0 + c 1 • f 1
    v ≠ 0 ∧ H₀ v = μ • v := by
  intro v
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hsum : ∑ i : Fin 2, c i • f i = 0 := by simpa [v, Fin.sum_univ_two] using hv0
    exact hc (funext (Fintype.linearIndependent_iff.mp horth.linearIndependent c hsum))
  have hv_span : v ∈ Submodule.span ℂ (Set.range f) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  obtain ⟨w, hw⟩ := show v ∈ LinearMap.range P.toLinearMap from hspan ▸ hv_span
  have hHv_range : H₀ v ∈ LinearMap.range P.toLinearMap := by
    refine ⟨H₀ w, ?_⟩
    change P (H₀ w) = H₀ v
    simpa [mul_apply_eq_comp, ← hw] using DFunLike.congr_fun hcomm w
  have hHv_span : H₀ v ∈ Submodule.span ℂ (Set.range f) := hspan ▸ hHv_range
  have hy_span : H₀ v - μ • v ∈ Submodule.span ℂ (Set.range f) :=
    Submodule.sub_mem _ hHv_span (Submodule.smul_mem _ μ hv_span)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy_span
  have horth_ij : ∀ i j : Fin 2, ⟪f i, f j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp horth
  have hα0 : ∀ i : Fin 2, α i = 0 := fun i ↦ by
    have hin : ⟪f i, ∑ j : Fin 2, α j • f j⟫_ℂ = α i := by
      rw [Fin.sum_univ_two, inner_add_right, inner_smul_right, inner_smul_right,
        horth_ij, horth_ij]
      fin_cases i <;> simp
    have hHv_in : ⟪f i, H₀ v⟫_ℂ = μ * c i := by
      have hrow := congrFun hMeig i
      simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, hM, Pi.smul_apply,
        smul_eq_mul] at hrow
      simpa [v, map_add, map_smul, inner_add_right, inner_smul_right, mul_comm,
        add_comm] using hrow
    have hv_in : ⟪f i, v⟫_ℂ = c i := by
      dsimp only [v]
      rw [inner_add_right, inner_smul_right, inner_smul_right, horth_ij, horth_ij]
      fin_cases i <;> simp
    rw [← hin, hα, inner_sub_right, inner_smul_right, hHv_in, hv_in, sub_self]
  have hy0 : H₀ v - μ • v = 0 := by
    rw [← hα]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hα0 i, zero_smul]
  exact ⟨hv_ne, sub_eq_zero.mp hy0⟩

/-- **Kato–Rellich linear Dirac-cone splitting for a two-fold zero-energy kernel.**
Given an entire analytic operator family `H : ℂ → EdgeState →L[ℂ] EdgeState` self-adjoint for
real `k` with `0` isolated in `spectrum ℂ (H 0)` and `ker (H 0) = span ℂ {uA, uB}` for an
orthonormal pair `uA, uB` satisfying `⟪uA, H₁ uA⟫_ℂ = 0`, `⟪uB, H₁ uB⟫_ℂ = 0`, and
`⟪uA, H₁ uB⟫_ℂ ≠ 0` (where `H₁ = deriv H 0`), there exist `δ > 0` and real eigenvalue branches
`Eminus, Eplus : ℝ → ℝ` with nonzero eigenvectors for `H (k : ℂ)` on `Metric.ball 0 δ`, strict
sign splitting `Eminus k < 0 < Eplus k` for `0 < |k| < δ`, and `O(k^2)` asymptotics
`E_±(k) = ± ‖⟪uA, H₁ uB⟫_ℂ‖ |k| + O(k^2)`. -/
theorem linear_dirac_splitting_of_twofold_ker
    (H : ℂ → EdgeState →L[ℂ] EdgeState) (H₁ : EdgeState →L[ℂ] EdgeState)
    (uA uB : EdgeState)
    (hAn : AnalyticOnNhd ℂ H Set.univ)
    (hDeriv : HasDerivAt H H₁ 0)
    (hSA : ∀ k : ℝ, IsSelfAdjoint (H (k : ℂ)))
    (hIso : ∃ r > 0, Metric.ball (0 : ℂ) r ∩ spectrum ℂ (H 0) = {0})
    (hKer : LinearMap.ker (H 0).toLinearMap = Submodule.span ℂ {uA, uB})
    (huA_norm : ‖uA‖ = 1) (huB_norm : ‖uB‖ = 1) (huAB_orth : ⟪uA, uB⟫_ℂ = 0)
    (hDiagA : ⟪uA, H₁ uA⟫_ℂ = 0) (hDiagB : ⟪uB, H₁ uB⟫_ℂ = 0)
    (hOff : ⟪uA, H₁ uB⟫_ℂ ≠ 0) :
    let e1 : ℝ := ‖⟪uA, H₁ uB⟫_ℂ‖
    ∃ δ > 0, ∃ Eminus Eplus : ℝ → ℝ,
      (∀ k ∈ Metric.ball (0 : ℝ) δ,
        ∃ vminus vplus : EdgeState,
          vminus ≠ 0 ∧ vplus ≠ 0 ∧
          H (k : ℂ) vminus = (Eminus k : ℂ) • vminus ∧
          H (k : ℂ) vplus = (Eplus k : ℂ) • vplus) ∧
      (∀ k : ℝ, 0 < |k| → |k| < δ → Eminus k < 0 ∧ 0 < Eplus k) ∧
      (fun k : ℝ ↦ Eminus k - (-e1 * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) ∧
      (fun k : ℝ ↦ Eplus k - (e1 * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) := by
  intro e1
  obtain ⟨r, hr, hIso_r⟩ := hIso
  have hSA0 : IsSelfAdjoint (H 0) := by simpa using hSA 0
  obtain ⟨r₀, hr₀, f, hf_an, hf00, hf10, hres, horth, hspan⟩ :=
    exists_realAnalytic_orthonormal_frame_range hAn hSA0 hr hIso_r hKer huA_norm huB_norm
      huAB_orth
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    Matrix.of fun i j ↦ ⟪f i k, H (k : ℂ) (f j k)⟫_ℂ
  let a : ℝ → ℝ := fun k ↦ (M k 0 0).re
  let d : ℝ → ℝ := fun k ↦ (M k 1 1).re
  let b : ℝ → ℂ := fun k ↦ M k 0 1
  let disc : ℝ → ℝ := fun k ↦ Real.sqrt ((a k - d k) ^ 2 + 4 * ‖b k‖ ^ 2)
  let Eminus : ℝ → ℝ := fun k ↦ (a k + d k - disc k) / 2
  let Eplus : ℝ → ℝ := fun k ↦ (a k + d k + disc k) / 2
  have hM_herm : ∀ k : ℝ, ∀ i j, M k j i = star (M k i j) := fun k i j ↦ by
    simp only [M, Matrix.of_apply, Complex.star_def]
    rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (hSA k)]
  have hdiag_eq : ∀ k : ℝ, M k 0 0 = (a k : ℂ) ∧ M k 1 1 = (d k : ℂ) := fun k ↦ by
    have him : ∀ i, (M k i i).im = 0 := fun i ↦ by
      have hii := (hM_herm k i i).symm
      rwa [Complex.star_def, Complex.conj_eq_iff_im] at hii
    exact ⟨Complex.ext rfl (by simp [him 0]), Complex.ext rfl (by simp [him 1])⟩
  have hM_eq_herm : ∀ k : ℝ, M k = hermTwoByTwo (a k) (d k) (b k) := fun k ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermTwoByTwo, (hdiag_eq k).1, (hdiag_eq k).2, b, hM_herm k 0 1]
  have hHℝ_an : AnalyticAt ℝ (fun k : ℝ ↦ H (k : ℂ)) 0 :=
    ((hAn (Complex.ofRealCLM 0) (Set.mem_univ _)).restrictScalars).comp
      (Complex.ofRealCLM.analyticAt 0)
  have hf_ker : ∀ i : Fin 2, H 0 (f i 0) = 0 := by
    rw [Fin.forall_fin_two]
    exact ⟨show f 0 0 ∈ LinearMap.ker (H 0).toLinearMap from by
        rw [hKer, hf00]; exact Submodule.subset_span (Set.mem_insert _ _),
      show f 1 0 ∈ LinearMap.ker (H 0).toLinearMap from by
        rw [hKer, hf10]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hM_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun k ↦ M k i j) 0 := fun i j ↦
    analyticAt_inner_complex (hf_an i 0 (Metric.mem_ball_self hr₀))
      (analyticAt_clm_apply hHℝ_an (hf_an j 0 (Metric.mem_ball_self hr₀)))
  have hM_deriv : ∀ i j : Fin 2,
      HasDerivAt (fun k ↦ M k i j) ⟪f i 0, H₁ (f j 0)⟫_ℂ 0 := fun i j ↦ by
    have hfj := (hf_an j 0 (Metric.mem_ball_self hr₀)).differentiableAt.hasDerivAt
    have hfi := (hf_an i 0 (Metric.mem_ball_self hr₀)).differentiableAt.hasDerivAt
    have hHfj : HasDerivAt (fun k : ℝ ↦ H (k : ℂ) (f j k))
        (H 0 (deriv (f j) 0) + H₁ (f j 0)) 0 := by
      have hcomp := (hDeriv.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        (f := Complex.ofRealCLM) (0 : ℝ) Complex.ofRealCLM.hasDerivAt
      have hbilin := clmEvalBilin.hasDerivAt_of_bilinear (fun _ ↦ hcomp) (fun _ ↦ hfj)
      simpa [clmEvalBilin, ContinuousLinearMap.toSpanSingleton_apply] using hbilin
    refine (HasDerivAt.inner ℂ hfi hHfj).congr_deriv ?_
    simp only [Complex.ofReal_zero]
    rw [hf_ker j, inner_zero_right, add_zero, inner_add_right]
    have hcancel : ⟪f i 0, H 0 (deriv (f j) 0)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hSA0, hf_ker i, inner_zero_left]
    rw [hcancel, zero_add]
  have hM_zero : ∀ i j : Fin 2, M 0 i j = 0 := fun i j ↦ by simp [M, hf_ker j]
  have ha_O : a =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) := by
    have ha_an : AnalyticAt ℝ a 0 := (Complex.reCLM.analyticAt _).comp (hM_an 0 0)
    have ha0 : a 0 = 0 := by simp [a, hM_zero 0 0]
    have ha_der : HasDerivAt a 0 0 := by
      simpa [hf00, hDiagA] using hasDerivAt_re_of_complex (hM_deriv 0 0)
    simpa [ha0, ha_der.deriv] using analyticAt_zero_isBigO_sq ha_an
  have hd_O : d =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) := by
    have hd_an : AnalyticAt ℝ d 0 := (Complex.reCLM.analyticAt _).comp (hM_an 1 1)
    have hd0 : d 0 = 0 := by simp [d, hM_zero 1 1]
    have hd_der : HasDerivAt d 0 0 := by
      simpa [hf10, hDiagB] using hasDerivAt_re_of_complex (hM_deriv 1 1)
    simpa [hd0, hd_der.deriv] using analyticAt_zero_isBigO_sq hd_an
  let β : ℂ := ⟪uA, H₁ uB⟫_ℂ
  have hb_O : (fun k : ℝ ↦ b k - (k : ℂ) * β) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) := by
    have hb_der : HasDerivAt b β 0 := by simpa [b, hf00, hf10, β] using hM_deriv 0 1
    simpa [b, hM_zero 0 1, hb_der.deriv, Complex.real_smul] using
      analyticAt_zero_isBigO_sq (hM_an 0 1)
  obtain ⟨Ca0, hCa⟩ := Asymptotics.isBigO_iff.mp ha_O
  obtain ⟨Cd0, hCd⟩ := Asymptotics.isBigO_iff.mp hd_O
  obtain ⟨Cb0, hCb⟩ := Asymptotics.isBigO_iff.mp hb_O
  set C : ℝ := max (max Ca0 Cd0) 0
  set Cb : ℝ := max Cb0 0
  have hev : ∀ᶠ k : ℝ in 𝓝 0,
      k ∈ Metric.ball (0 : ℝ) r₀ ∧ |a k| ≤ C * k ^ 2 ∧ |d k| ≤ C * k ^ 2 ∧
        ‖b k - (k : ℂ) * β‖ ≤ Cb * k ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀, hCa, hCd, hCb] with k hk ha_k hd_k hb_k
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    simp only [Real.norm_eq_abs, abs_sq] at ha_k hd_k hb_k
    exact ⟨hk, ha_k.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) hk2),
      hd_k.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hk2),
      hb_k.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hk2)⟩
  obtain ⟨r₁, hr₁, hball_r₁⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have he1_pos : 0 < e1 := norm_pos_iff.mpr hOff
  set δ : ℝ := min r₁ (min (e1 / (2 * (Cb + 1))) (e1 / (2 * (C + 1))))
  have hδ : 0 < δ := lt_min hr₁ (lt_min (div_pos he1_pos (by positivity))
    (div_pos he1_pos (by positivity)))
  have hball_bounds : ∀ k ∈ Metric.ball (0 : ℝ) δ,
      k ∈ Metric.ball (0 : ℝ) r₀ ∧ |a k| ≤ C * k ^ 2 ∧ |d k| ≤ C * k ^ 2 ∧
        ‖b k - (k : ℂ) * β‖ ≤ Cb * k ^ 2 ∧
        Cb * |k| < e1 / 2 ∧ C * |k| < e1 / 2 := fun k hk ↦ by
    have hk_abs : |k| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hk
    obtain ⟨hk0, hba, hbd, hbb⟩ := hball_r₁ k
      (by simpa [Metric.mem_ball, Real.dist_eq] using hk_abs.trans_le (min_le_left _ _))
    have hscale_lt : ∀ K : ℝ, 0 ≤ K → |k| < e1 / (2 * (K + 1)) → K * |k| < e1 / 2 :=
      fun K hK hkK ↦ by
        have hK1 : K + 1 ≠ 0 := by positivity
        calc K * |k| ≤ K * (e1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hkK.le hK
          _ < (K + 1) * (e1 / (2 * (K + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one K) (div_pos he1_pos (by positivity))
          _ = e1 / 2 := by field_simp [hK1]
    exact ⟨hk0, hba, hbd, hbb,
      hscale_lt Cb (le_max_right _ _)
        (hk_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      hscale_lt C (le_max_right _ _)
        (hk_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hb_diff : ∀ k ∈ Metric.ball (0 : ℝ) δ, abs (‖b k‖ - e1 * |k|) ≤ Cb * k ^ 2 :=
    fun k hk ↦ by
      have hnorm_eq : ‖(k : ℂ) * β‖ = e1 * |k| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      calc abs (‖b k‖ - e1 * |k|) = abs (‖b k‖ - ‖(k : ℂ) * β‖) := by rw [hnorm_eq]
        _ ≤ ‖b k - (k : ℂ) * β‖ := abs_norm_sub_norm_le _ _
        _ ≤ Cb * k ^ 2 := (hball_bounds k hk).2.2.2.1
  have hb_lower : ∀ k ∈ Metric.ball (0 : ℝ) δ, (e1 / 2) * |k| ≤ ‖b k‖ := fun k hk ↦ by
    have h1 := (abs_sub_le_iff.mp (hb_diff k hk)).2
    have h2 : Cb * k ^ 2 ≤ (e1 / 2) * |k| := calc
      Cb * k ^ 2 = (Cb * |k|) * |k| := by rw [← sq_abs k]; ring
      _ ≤ (e1 / 2) * |k| := mul_le_mul_of_nonneg_right (hball_bounds k hk).2.2.2.2.1.le
        (abs_nonneg k)
    linarith
  have hdisc_bound : ∀ k ∈ Metric.ball (0 : ℝ) δ,
      abs (disc k - 2 * e1 * |k|) ≤ ((2 * C) ^ 2 * δ / (2 * e1) + 4 * Cb) * k ^ 2 :=
    fun k hk ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp [disc, a, d, b, hM_zero]
      · obtain ⟨_, hba, hbd, _, _, _⟩ := hball_bounds k hk
        have hk_lt : |k| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hk
        have hdisc_sq : disc k ^ 2 = (a k - d k) ^ 2 + 4 * ‖b k‖ ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hsum_pos : 0 < disc k + 2 * e1 * |k| := by
          have : 0 ≤ disc k := Real.sqrt_nonneg _; positivity
        have hsum_ge_b : ‖b k‖ + e1 * |k| ≤ disc k + 2 * e1 * |k| := by
          have hb_le_disc : ‖b k‖ ≤ disc k := (sq_le_sq₀ (norm_nonneg _)
            (Real.sqrt_nonneg _)).mp (by rw [hdisc_sq]; nlinarith [sq_nonneg (a k - d k)])
          linarith [mul_nonneg he1_pos.le (abs_nonneg k)]
        have hsum_ge_k : 2 * e1 * |k| ≤ disc k + 2 * e1 * |k| := by
          linarith [Real.sqrt_nonneg ((a k - d k) ^ 2 + 4 * ‖b k‖ ^ 2)]
        have had_sq : (a k - d k) ^ 2 ≤ (2 * C) ^ 2 * k ^ 4 := calc
          (a k - d k) ^ 2 = |a k - d k| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * C * k ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
          _ = (2 * C) ^ 2 * k ^ 4 := by ring
        have hsq_diff : abs (disc k - 2 * e1 * |k|) * (disc k + 2 * e1 * |k|) =
            abs ((a k - d k) ^ 2 + 4 * (‖b k‖ - e1 * |k|) * (‖b k‖ + e1 * |k|)) := by
          rw [← abs_of_pos hsum_pos, ← abs_mul]
          congr 1
          calc (disc k - 2 * e1 * |k|) * (disc k + 2 * e1 * |k|)
              = disc k ^ 2 - (2 * e1 * |k|) ^ 2 := by ring
            _ = (a k - d k) ^ 2 + 4 * ‖b k‖ ^ 2 - 4 * (e1 * |k|) ^ 2 := by rw [hdisc_sq]; ring
            _ = (a k - d k) ^ 2 + 4 * (‖b k‖ - e1 * |k|) * (‖b k‖ + e1 * |k|) := by ring
        have hnum_le : abs (disc k - 2 * e1 * |k|) * (disc k + 2 * e1 * |k|) ≤
            ((2 * C) ^ 2 * δ / (2 * e1) + 4 * Cb) * k ^ 2 * (disc k + 2 * e1 * |k|) := by
          rw [hsq_diff]
          have htri : abs ((a k - d k) ^ 2 + 4 * (‖b k‖ - e1 * |k|) * (‖b k‖ + e1 * |k|)) ≤
              (a k - d k) ^ 2 + 4 * abs (‖b k‖ - e1 * |k|) * (‖b k‖ + e1 * |k|) := by
            refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (sq_nonneg _))) ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
              abs_of_nonneg (by positivity : 0 ≤ ‖b k‖ + e1 * |k|)]
          have hk4 : k ^ 4 = k ^ 2 * |k| * |k| := by rw [mul_assoc, ← sq, sq_abs]; ring
          have ht1 : (a k - d k) ^ 2 ≤ ((2 * C) ^ 2 * δ / (2 * e1)) * k ^ 2 *
              (disc k + 2 * e1 * |k|) := calc
            (a k - d k) ^ 2 ≤ (2 * C) ^ 2 * (k ^ 2 * δ * |k|) :=
              had_sq.trans (by rw [hk4]; gcongr)
            _ = ((2 * C) ^ 2 * δ / (2 * e1)) * k ^ 2 * (2 * e1 * |k|) := by field_simp
            _ ≤ ((2 * C) ^ 2 * δ / (2 * e1)) * k ^ 2 * (disc k + 2 * e1 * |k|) := by gcongr
          have ht2 : 4 * abs (‖b k‖ - e1 * |k|) * (‖b k‖ + e1 * |k|) ≤
              (4 * Cb) * k ^ 2 * (disc k + 2 * e1 * |k|) := calc
            4 * abs (‖b k‖ - e1 * |k|) * (‖b k‖ + e1 * |k|)
                ≤ 4 * (Cb * k ^ 2) * (disc k + 2 * e1 * |k|) := by gcongr; exact hb_diff k hk
            _ = (4 * Cb) * k ^ 2 * (disc k + 2 * e1 * |k|) := by ring
          linarith
        exact le_of_mul_le_mul_right hnum_le hsum_pos
  have hE_O : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      (fun k : ℝ ↦ (a k + d k + s * disc k) / 2 - s * e1 * |k|) =O[𝓝 0]
        (fun k : ℝ ↦ k ^ 2) := fun s hs ↦ by
    refine Asymptotics.isBigO_iff.mpr ⟨C + ((2 * C) ^ 2 * δ / (2 * e1) + 4 * Cb) / 2, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with k hk
    obtain ⟨_, hba, hbd, _, _, _⟩ := hball_bounds k hk
    have hdisc_b := hdisc_bound k hk
    have hcalc : (a k + d k + s * disc k) / 2 - s * e1 * |k| =
        (a k + d k + s * (disc k - 2 * e1 * |k|)) / 2 := by ring
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    simp only [Real.norm_eq_abs, abs_sq]
    rw [hcalc, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have htri : abs (a k + d k + s * (disc k - 2 * e1 * |k|)) ≤
        |a k| + |d k| + abs (disc k - 2 * e1 * |k|) := by
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul, hs_abs, one_mul]
    linarith
  refine ⟨δ, hδ, Eminus, Eplus, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have hE0m : Eminus 0 = 0 := by simp [Eminus, disc, a, d, b, hM_zero]
      have hE0p : Eplus 0 = 0 := by simp [Eplus, disc, a, d, b, hM_zero]
      refine ⟨uA, uB, ?_, ?_, ?_, ?_⟩
      · intro h0; exact one_ne_zero (huA_norm ▸ by simp [h0] : (0 : ℝ) = 1).symm
      · intro h0; exact one_ne_zero (huB_norm ▸ by simp [h0] : (0 : ℝ) = 1).symm
      · rw [Complex.ofReal_zero, hE0m, Complex.ofReal_zero, zero_smul, ← hf00, hf_ker 0]
      · rw [Complex.ofReal_zero, hE0p, Complex.ofReal_zero, zero_smul, ← hf10, hf_ker 1]
    · obtain ⟨hk_r0, _, _, _, _, _⟩ := hball_bounds k hk
      have hb_ne : b k ≠ 0 := norm_ne_zero_iff.mp
        (lt_of_lt_of_le (mul_pos (half_pos he1_pos) (abs_pos.mpr hk0)) (hb_lower k hk)).ne'
      have hcomm : (H (k : ℂ)).circleRieszProjection 0 (r / 2) * H (k : ℂ) =
          H (k : ℂ) * (H (k : ℂ)).circleRieszProjection 0 (r / 2) :=
        ContinuousLinearMap.circleRieszProjection_mul_comm (half_pos hr) (hres k hk_r0)
      have hquad_m : (Eminus k - a k) * (Eminus k - d k) = ‖b k‖ ^ 2 := by
        simpa [Eminus, disc, sub_eq_add_neg, neg_one_mul] using
          hermTwoByTwo_quad (a k) (d k) (b k) (-1) (Or.inr rfl)
      have hquad_p : (Eplus k - a k) * (Eplus k - d k) = ‖b k‖ ^ 2 := by
        simpa [Eplus, disc] using hermTwoByTwo_quad (a k) (d k) (b k) 1 (Or.inl rfl)
      have hcm_ne : (![b k, (Eminus k : ℂ) - (a k : ℂ)] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦
        hb_ne (by simpa using congrFun h0 0)
      have hcp_ne : (![b k, (Eplus k : ℂ) - (a k : ℂ)] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦
        hb_ne (by simpa using congrFun h0 0)
      obtain ⟨hvm_ne, hvm_eig⟩ := lift_matrix_eigenvector hcomm (horth k hk_r0)
        (hspan k hk_r0) (M k) (fun i j ↦ by simp [M]) (Eminus k : ℂ) hcm_ne
        (by rw [hM_eq_herm k]; exact hermTwoByTwo_mulVec (a k) (d k) (b k) hquad_m)
      obtain ⟨hvp_ne, hvp_eig⟩ := lift_matrix_eigenvector hcomm (horth k hk_r0)
        (hspan k hk_r0) (M k) (fun i j ↦ by simp [M]) (Eplus k : ℂ) hcp_ne
        (by rw [hM_eq_herm k]; exact hermTwoByTwo_mulVec (a k) (d k) (b k) hquad_p)
      exact ⟨_, _, hvm_ne, hvp_ne, hvm_eig, hvp_eig⟩
  · intro k hk_pos hk_lt
    have hk_ball : k ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hk_lt
    obtain ⟨_, hba, hbd, _, _, hc_lt⟩ := hball_bounds k hk_ball
    have hdiag_lt : ∀ u : ℝ, |u| ≤ C * k ^ 2 → |u| < (e1 / 2) * |k| := fun u hu ↦ calc
      |u| ≤ C * k ^ 2 := hu
      _ = (C * |k|) * |k| := by rw [← sq_abs k]; ring
      _ < (e1 / 2) * |k| := mul_lt_mul_of_pos_right hc_lt hk_pos
    have hprod_lt : a k * d k < ‖b k‖ ^ 2 := by
      have had_le : a k * d k ≤ |a k| * |d k| := (le_abs_self _).trans (abs_mul _ _).le
      have hsq_lt : |a k| * |d k| < ((e1 / 2) * |k|) ^ 2 := by
        rw [sq]
        exact mul_lt_mul'' (hdiag_lt _ hba) (hdiag_lt _ hbd) (abs_nonneg _) (abs_nonneg _)
      exact had_le.trans_lt (hsq_lt.trans_le
        (pow_le_pow_left₀ (by positivity) (hb_lower k hk_ball) 2))
    have hdisc_sq : disc k ^ 2 = (a k - d k) ^ 2 + 4 * ‖b k‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hmul_neg : Eminus k * Eplus k < 0 := by
      have heq : Eminus k * Eplus k = a k * d k - ‖b k‖ ^ 2 := by
        dsimp only [Eminus, Eplus]; linarith [hdisc_sq]
      linarith
    have hle : Eminus k ≤ Eplus k := by
      have hdisc_nn : 0 ≤ disc k := Real.sqrt_nonneg _
      dsimp only [Eminus, Eplus]; linarith
    rcases mul_neg_iff.mp hmul_neg with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · linarith
    · exact ⟨hm, hp⟩
  · simpa [Eminus, sub_eq_add_neg, neg_one_mul] using hE_O (-1) (Or.inr rfl)
  · simpa [Eplus, one_mul] using hE_O 1 (Or.inl rfl)

end Papers.arxiv_2504_09565

end
