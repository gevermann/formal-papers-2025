module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04323.Optimality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stability of Optimal Controls with Respect to Propagator Kernels and Input Signals

Quantitative `ℒ²`-stability of the optimal trading strategy with respect to the transient impact
propagator kernel `G`, and continuity of the optimal expected gain `sup_{u ∈ ℒ²} 𝒥(u)` with
respect to `ℒ²`-perturbations of the input signals `α` and `g`, for `arXiv:2503.04323v1` under
standard Lean axioms (`\label{pp:stability_with_respect_to_kernel}`, `\label{estimate_Gnorm}`,
`\label{eq:condition_stability}`, `\label{eq:assumption_on_optimal_strategy_for_stability}`,
`\label{pp:stability_with_respect_to_signals}`, `\label{est_proof_stability}`, `\label{eq:J_n-J}`,
`\label{eq:rough_estimate_norm_diff}`, `\label{eq:bound_product_term}`, `\label{est_3_2_refined}`).
Source discrepancies: None. -/

public section
namespace Papers.arxiv_2503_04323
open Bornology ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section KernelStability
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
private theorem norm_lp_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (w : Lp ℝ 2 μ) :
    ‖w‖ ^ 2 = ∫ x, ((w : α → ℝ) x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
private theorem norm_toLp_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ :=
  (norm_lp_two_sq _).trans (integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ congrArg (· ^ 2) hx))
private theorem ae_omega_ae_time {P : Measure Ω} [SFinite P] {Q : Icc (0 : ℝ) T × Ω → Prop}
    (hQ : ∀ᵐ p ∂(ambMeasure T P), Q p) : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q (s, ω) := by
  rw [ambMeasure_def] at hQ; exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P)
      (ν := timeMeasure T)).quasiMeasurePreserving.tendsto_ae hQ)
private theorem sq_setIntegral_Iic_le_kernelConst {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {f : Icc (0 : ℝ) T → ℝ} (hf_m : AEStronglyMeasurable f (timeMeasure T))
    (hf_sq : Integrable (fun s ↦ (f s) ^ 2) (timeMeasure T)) (t : Icc (0 : ℝ) T) :
    (∫ s : Icc (0 : ℝ) T in Iic t, G t.1 s.1 * f s ∂(timeMeasure T)) ^ 2 ≤
      kernelConst T G * ∫ s : Icc (0 : ℝ) T, (f s) ^ 2 ∂(timeMeasure T) := by
  let μ_t := (timeMeasure T).restrict (Iic t); let g_t : Icc (0 : ℝ) T → ℝ := fun s ↦ G t.1 s.1
  have hG_m : Measurable g_t :=
    ((isAdmissibleKernel_iff T G).mp hG).1.comp ((measurable_const (a := t)).prodMk measurable_id)
  have hG_mem : MemLp g_t 2 μ_t := by
    refine (memLp_two_iff_integrable_sq hG_m.aestronglyMeasurable).mpr ?_
    change IntegrableOn (fun s : Icc (0 : ℝ) T ↦ (G t.1 s.1) ^ 2) (Iic t) (timeMeasure T)
    rw [← integrable_indicator_iff measurableSet_Iic, show (Iic t).indicator
        (fun s : Icc (0 : ℝ) T ↦ (G t.1 s.1) ^ 2) = fun s : Icc (0 : ℝ) T ↦
          (Icc (0 : ℝ) t.1).indicator (fun r ↦ |G t.1 r| ^ 2) s.1 by
      ext s; by_cases hs : s.1 ≤ t.1
      · rw [indicator_of_mem (show s ∈ Iic t from hs),
          indicator_of_mem (show s.1 ∈ Icc (0 : ℝ) t.1 from ⟨s.2.1, hs⟩), sq_abs]
      · rw [indicator_of_notMem (show s ∉ Iic t from hs),
          indicator_of_notMem (show s.1 ∉ Icc (0 : ℝ) t.1 from fun h ↦ hs h.2)],
      integrable_timeMeasure_iff]
    exact ((integrableOn_kernel_sq hG t.2).integrable_indicator measurableSet_Icc).integrableOn
  have hf_mem : MemLp f 2 μ_t := ((memLp_two_iff_integrable_sq hf_m).mpr hf_sq).restrict (Iic t)
  have hin : ∫ s, G t.1 s.1 * f s ∂μ_t = ⟪hG_mem.toLp g_t, hf_mem.toLp f⟫_ℝ := by
    rw [L2.inner_def]; exact integral_congr_ae ((hG_mem.coeFn_toLp.mul hf_mem.coeFn_toLp).symm.mono
      fun s hs ↦ by dsimp only [Pi.mul_apply] at hs; simp [hs, g_t, mul_comm])
  have hcs : (∫ s, G t.1 s.1 * f s ∂μ_t) ^ 2 ≤ ‖hG_mem.toLp g_t‖ ^ 2 * ‖hf_mem.toLp f‖ ^ 2 := by
    rw [hin, ← mul_pow]; exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans_eq
      (abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm)
  have h1 : ‖hG_mem.toLp g_t‖ ^ 2 ≤ kernelConst T G := by
    rw [norm_toLp_two_sq, setIntegral_Iic_timeMeasure t (fun r ↦ (G t.1 r) ^ 2),
      show (fun r : ℝ ↦ (G t.1 r) ^ 2) = fun r ↦ |G t.1 r| ^ 2 by ext r; exact (sq_abs _).symm]
    exact setIntegral_sq_le_kernelConst hG t.2
  have h2 : ‖hf_mem.toLp f‖ ^ 2 ≤ ∫ s, (f s) ^ 2 ∂(timeMeasure T) := by
    rw [norm_toLp_two_sq]; exact setIntegral_le_integral hf_sq (.of_forall fun _ ↦ sq_nonneg _)
  exact hcs.trans (mul_le_mul h1 h2 (sq_nonneg _) ((sq_nonneg _).trans h1))
private theorem ae_integrable_volterraOp_sq_mul (ℱ : Filtration (Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) [SFinite P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (v u : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, Integrable (fun t : Icc (0 : ℝ) T ↦
      ((volterraOp ℱ P hG v : Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 *
        ((u : Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2) (timeMeasure T) := by
  have hv_sq_prod : Integrable (fun p : Icc (0 : ℝ) T × Ω ↦ ((v : _ → ℝ) p) ^ 2)
      ((timeMeasure T).prod P) := by
    rw [← ambMeasure_def]; exact (Lp.memLp (v : Lp ℝ 2 (ambMeasure T P))).integrable_sq
  have hv_aem : ∀ᵐ ω ∂P, AEStronglyMeasurable
      (fun s : Icc (0 : ℝ) T ↦ (v : _ → ℝ) (s, ω)) (timeMeasure T) := by
    filter_upwards [ae_omega_ae_time (progRep_ae_eq v)] with ω hω
    exact ((measurable_progRep v).comp
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr hω
  filter_upwards [ae_omega_ae_time (volterraOp_coeFn ℱ P hG v), hv_sq_prod.prod_left_ae,
    ae_integrable_time_sq u, ae_integrable_time_sq (volterraOp ℱ P hG v), hv_aem]
    with ω hgv hv_sq hu_sq hgv_sq hv_m
  have hpt : ∀ᵐ t ∂(timeMeasure T),
      ((volterraOp ℱ P hG v : _ → ℝ) (t, ω)) ^ 2 * ((u : _ → ℝ) (t, ω)) ^ 2 ≤
        (kernelConst T G * pathL2Sq v ω) * ((u : _ → ℝ) (t, ω)) ^ 2 := by
    filter_upwards [hgv] with t ht
    rw [ht, ← setIntegral_Iic_timeMeasure t (fun s ↦ G t.1 s * evalProg v s ω),
      show (∫ s : Icc (0 : ℝ) T in Iic t, G t.1 s.1 * evalProg v s.1 ω ∂(timeMeasure T)) =
        ∫ s : Icc (0 : ℝ) T in Iic t, G t.1 s.1 * (v : _ → ℝ) (s, ω) ∂(timeMeasure T) from
        integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [evalProg_coe]), pathL2Sq_def]
    exact mul_le_mul_of_nonneg_right (sq_setIntegral_Iic_le_kernelConst hG hv_m hv_sq t)
      (sq_nonneg _)
  exact (hu_sq.const_mul (kernelConst T G * pathL2Sq v ω)).mono'
    (hgv_sq.aestronglyMeasurable.mul hu_sq.aestronglyMeasurable)
    (hpt.mono fun _ ht ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact ht)
/-- Symmetry of `kernelConst` under kernel subtraction (`\label{eq:constant_norm_of_G}`). -/
theorem kernelConst_sub_comm (T : ℝ) (G₁ G₂ : ℝ → ℝ → ℝ) :
    kernelConst T (fun t s ↦ G₁ t s - G₂ t s) = kernelConst T (fun t s ↦ G₂ t s - G₁ t s) := by
  simp_rw [kernelConst_def, abs_sub_comm]

section SFiniteKernelBounds
variable (ℱ : Filtration (Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P]
/-- Operator-difference `ℒ²` bound `‖(𝐆₁ - 𝐆₂) w‖ ≤ √(T C_{G₂ - G₁}) ‖w‖`
(`\label{estimate_Gnorm}`). -/
theorem norm_volterraOp_sub_le (hT : 0 ≤ T) {G₁ G₂ : ℝ → ℝ → ℝ}
    (hG₁ : IsAdmissibleKernel T G₁) (hG₂ : IsAdmissibleKernel T G₂) (w : ProgL2 ℱ P) :
    ‖(volterraOp ℱ P hG₁ - volterraOp ℱ P hG₂) w‖ ≤
      Real.sqrt (T * kernelConst T (fun t s ↦ G₂ t s - G₁ t s)) * ‖w‖ := by
  rw [← volterraOp_sub_kernel ℱ P hG₁ hG₂, kernelConst_sub_comm T G₂ G₁]
  exact norm_volterraOp_le ℱ P hT (hG₁.sub hG₂) w
/-- Membership in `L²(dt ⊗ P)` of `((𝐆₁ - 𝐆₂) v) * v` for `v ∈ ℒ⁴(Ω, L²([0, T]))`
(`\label{eq:bound_product_term}`). -/
theorem memLp_volterraOp_sub_mul_self {G₁ G₂ : ℝ → ℝ → ℝ} (hG₁ : IsAdmissibleKernel T G₁)
    (hG₂ : IsAdmissibleKernel T G₂) {v : ProgL2 ℱ P} (hv : MemProgL4L2 v) :
    MemLp (fun p : Icc (0 : ℝ) T × Ω ↦
      (((volterraOp ℱ P hG₁ - volterraOp ℱ P hG₂) v : ProgL2 ℱ P) : Icc (0 : ℝ) T × Ω → ℝ) p *
        (v : Icc (0 : ℝ) T × Ω → ℝ) p) 2 (ambMeasure T P) := by
  let hG_diff := hG₁.sub hG₂; let w : ProgL2 ℱ P := volterraOp ℱ P hG_diff v
  simp_rw [DFunLike.congr_fun (volterraOp_sub_kernel ℱ P hG₁ hG₂).symm v]
  have hsm : StronglyMeasurable (fun p : Icc (0 : ℝ) T × Ω ↦ (w : _ → ℝ) p * (v : _ → ℝ) p) :=
    (Lp.stronglyMeasurable (w : Lp ℝ 2 (ambMeasure T P))).mul
      (Lp.stronglyMeasurable (v : Lp ℝ 2 (ambMeasure T P)))
  have hsm_sq : StronglyMeasurable
      (fun p : Icc (0 : ℝ) T × Ω ↦ ((w : _ → ℝ) p * (v : _ → ℝ) p) ^ 2) :=
    (continuous_pow 2).comp_stronglyMeasurable hsm
  have hint_prod : Integrable (fun p : Icc (0 : ℝ) T × Ω ↦ ((w : _ → ℝ) p * (v : _ → ℝ) p) ^ 2)
      ((timeMeasure T).prod P) := by
    rw [integrable_prod_iff' hsm_sq.aestronglyMeasurable]
    refine ⟨(ae_integrable_volterraOp_sq_mul ℱ P hG_diff v v).mono fun _ hω ↦
      hω.congr (.of_forall fun _ ↦ (mul_pow _ _ 2).symm), (((memProgL4L2_iff v).mp hv).const_mul
        (kernelConst T (fun t s ↦ G₁ t s - G₂ t s))).mono'
        hsm_sq.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards [ae_integral_volterraOp_sq_mul_le ℱ P hG_diff v v] with ω hω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show (∫ t : Icc (0 : ℝ) T, ‖((w : _ → ℝ) (t, ω) * (v : _ → ℝ) (t, ω)) ^ 2‖ ∂(timeMeasure T)) =
        ∫ t : Icc (0 : ℝ) T, ((w : _ → ℝ) (t, ω)) ^ 2 * ((v : _ → ℝ) (t, ω)) ^ 2
          ∂(timeMeasure T) from integral_congr_ae (.of_forall fun _ ↦ by
            dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow])]
    exact hω.trans_eq (by ring)
  exact (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr
    ((congrArg (fun μ ↦ Integrable
      (fun p : Icc (0 : ℝ) T × Ω ↦ ((w : _ → ℝ) p * (v : _ → ℝ) p) ^ 2) μ)
      (ambMeasure_def T P)).mpr hint_prod)
/-- Squared `L²(dt ⊗ P)` norm bound `‖((𝐆₁ - 𝐆₂) v) v‖² ≤ C_{G₁ - G₂} E[‖v‖_{L²}⁴]`
(`\label{eq:bound_product_term}`). -/
theorem norm_toLp_volterraOp_sub_mul_self_sq_le {G₁ G₂ : ℝ → ℝ → ℝ}
    (hG₁ : IsAdmissibleKernel T G₁) (hG₂ : IsAdmissibleKernel T G₂) {v : ProgL2 ℱ P}
    (hv : MemProgL4L2 v) :
    ‖(memLp_volterraOp_sub_mul_self ℱ P hG₁ hG₂ hv).toLp _‖ ^ 2 ≤
      kernelConst T (fun t s ↦ G₁ t s - G₂ t s) * ∫ ω, (pathL2Sq v ω) ^ 2 ∂P := by
  let hmem := memLp_volterraOp_sub_mul_self ℱ P hG₁ hG₂ hv
  let prodFn : Icc (0 : ℝ) T × Ω → ℝ := fun p ↦
    (((volterraOp ℱ P hG₁ - volterraOp ℱ P hG₂) v : ProgL2 ℱ P) : _ → ℝ) p * (v : _ → ℝ) p
  have hsq_int : Integrable (fun p ↦ (prodFn p) ^ 2) ((timeMeasure T).prod P) := by
    rw [← ambMeasure_def]; exact hmem.integrable_sq
  rw [norm_toLp_two_sq hmem, congrArg (fun μ ↦ ∫ p, (prodFn p) ^ 2 ∂μ) (ambMeasure_def T P),
    integral_prod_symm _ hsq_int, ← integral_const_mul]
  refine integral_mono_ae hsq_int.integral_prod_right (((memProgL4L2_iff v).mp hv).const_mul _) ?_
  have hw_eq := DFunLike.congr_fun (volterraOp_sub_kernel ℱ P hG₁ hG₂).symm v
  filter_upwards [ae_integral_volterraOp_sq_mul_le ℱ P (hG₁.sub hG₂) v v] with ω hω
  dsimp only [prodFn]; rw [hw_eq, show (∫ t : Icc (0 : ℝ) T,
      ((volterraOp ℱ P (hG₁.sub hG₂) v : _ → ℝ) (t, ω) * (v : _ → ℝ) (t, ω)) ^ 2
      ∂(timeMeasure T)) = ∫ t : Icc (0 : ℝ) T,
        ((volterraOp ℱ P (hG₁.sub hG₂) v : _ → ℝ) (t, ω)) ^ 2 * ((v : _ → ℝ) (t, ω)) ^ 2
        ∂(timeMeasure T) from integral_congr_ae (.of_forall fun _ ↦ mul_pow _ _ 2)]
  exact hω.trans_eq (by ring)
end SFiniteKernelBounds

section FiniteMeasureKernelStability
variable (ℱ : Filtration (Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
private theorem fredholmSolution_sub_norm_le_aux (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {G G' : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) (hG' : IsAdmissibleKernel T G') (α g : ProgL2 ℱ P)
    (hmono' : IsMonotoneOp ℱ P hG' hh g) {u_hat u' : ProgL2 ℱ P}
    (hsol : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat)
    (hsol' : IsFredholmSolution ℱ P X₀ γ φ ϱ hG' hh α g u') :
    let z := distortionProcess ℱ P hG g u_hat; let z' := distortionProcess ℱ P hG' g u_hat
    let m := mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z u_hat
    let m' := mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z' u_hat
    ‖u' - u_hat‖ ≤ (4 * derivSupNorm h * ‖u_hat‖ *
      Real.sqrt (T * kernelConst T (fun t s ↦ G' t s - G t s)) +
        Real.sqrt (T * kernelConst T G) * ‖m - m'‖) / γ := by
  intro z z' m m'; let d := u' - u_hat; let hH := isAdmissibleKernel_penaltyKernel T φ ϱ
  let C_err := kernelConst T (fun t s ↦ G' t s - G t s)
  have hsub_eq : γ • d = (nonlinearOp ℱ P hG hh g u_hat - nonlinearOp ℱ P hG' hh g u') -
      (volterraOp ℱ P hH + volterraAdjoint ℱ P hH) d := by
    have heq := ((isFredholmSolution_iff ℱ P X₀ γ φ ϱ hG' hh α g u').mp hsol').trans
      ((isFredholmSolution_iff ℱ P X₀ γ φ ϱ hG hh α g u_hat).mp hsol).symm
    dsimp only [d]; rw [add_apply, smul_sub, map_sub, map_sub, sub_eq_iff_eq_add]
    calc γ • u' = (γ • u' + nonlinearOp ℱ P hG' hh g u' + volterraOp ℱ P hH u' +
          volterraAdjoint ℱ P hH u') - nonlinearOp ℱ P hG' hh g u' -
          volterraOp ℱ P hH u' - volterraAdjoint ℱ P hH u' := by abel
      _ = _ := by rw [heq]; abel
  have hpen_nn : 0 ≤ ⟪(volterraOp ℱ P hH + volterraAdjoint ℱ P hH) d, d⟫_ℝ := by
    rw [real_inner_comm]; exact (isPosSemidefKernel_iff_add_adjoint ℱ P hH).mp
      (isPosSemidefKernel_penaltyKernel ℱ P hT hφ hϱ) d
  have hmono_le : ⟪nonlinearOp ℱ P hG' hh g u_hat - nonlinearOp ℱ P hG' hh g u', d⟫_ℝ ≤ 0 := by
    have hm := (isMonotoneOp_iff ℱ P hG' hh g).mp hmono' u_hat u'
    rw [show d = -(u_hat - u') by dsimp only [d]; abel, inner_neg_right, real_inner_comm]; linarith
  have hcoerc : γ * ‖d‖ ^ 2 ≤
      ⟪nonlinearOp ℱ P hG hh g u_hat - nonlinearOp ℱ P hG' hh g u_hat, d⟫_ℝ := by
    rw [show γ * ‖d‖ ^ 2 = ⟪γ • d, d⟫_ℝ by
        rw [real_inner_smul_left d d γ, real_inner_self_eq_norm_sq],
      hsub_eq, inner_sub_left, show nonlinearOp ℱ P hG hh g u_hat - nonlinearOp ℱ P hG' hh g u' =
        (nonlinearOp ℱ P hG hh g u_hat - nonlinearOp ℱ P hG' hh g u_hat) +
          (nonlinearOp ℱ P hG' hh g u_hat - nonlinearOp ℱ P hG' hh g u') by abel, inner_add_left]
    linarith
  have hadj {K} (hK : IsAdmissibleKernel T K) (x y : ProgL2 ℱ P) :
      ⟪volterraAdjoint ℱ P hK x, y⟫_ℝ = ⟪x, volterraOp ℱ P hK y⟫_ℝ := by
    rw [real_inner_comm y, ← inner_volterraOp_eq_volterraAdjoint, real_inner_comm]
  have hexpand : ⟪nonlinearOp ℱ P hG hh g u_hat - nonlinearOp ℱ P hG' hh g u_hat, d⟫_ℝ =
      ⟪compProgL2 ℱ P hh.hasLinearGrowth z - compProgL2 ℱ P hh.hasLinearGrowth z', d⟫_ℝ +
        ⟪m, (volterraOp ℱ P hG - volterraOp ℱ P hG') d⟫_ℝ +
        ⟪m - m', (volterraOp ℱ P hG' - volterraOp ℱ P hG) d⟫_ℝ +
        ⟪m - m', volterraOp ℱ P hG d⟫_ℝ := by
    rw [show nonlinearOp ℱ P hG hh g u_hat - nonlinearOp ℱ P hG' hh g u_hat =
        (compProgL2 ℱ P hh.hasLinearGrowth z - compProgL2 ℱ P hh.hasLinearGrowth z') +
          (volterraAdjoint ℱ P hG m - volterraAdjoint ℱ P hG' m) +
          volterraAdjoint ℱ P hG' (m - m') by
      rw [nonlinearOp_def, nonlinearOp_def, map_sub]; dsimp only [z, z', m, m']; abel,
      inner_add_left, inner_add_left, inner_sub_left (volterraAdjoint ℱ P hG m),
      hadj hG m d, hadj hG' m d, ← inner_sub_right,
      show volterraOp ℱ P hG d - volterraOp ℱ P hG' d = (volterraOp ℱ P hG - volterraOp ℱ P hG') d
        by rw [sub_apply], hadj hG' (m - m') d,
      show volterraOp ℱ P hG' d = (volterraOp ℱ P hG' - volterraOp ℱ P hG) d + volterraOp ℱ P hG d
        by rw [sub_apply, sub_add_cancel], inner_add_right]
    ring
  have hI : ⟪compProgL2 ℱ P hh.hasLinearGrowth z - compProgL2 ℱ P hh.hasLinearGrowth z', d⟫_ℝ ≤
      derivSupNorm h * ‖u_hat‖ * Real.sqrt (T * C_err) * ‖d‖ := by
    have hlip := norm_compProgL2_sub_le ℱ P hh.lipschitzWith hh.hasLinearGrowth z z'
    rw [Real.coe_toNNReal _ (derivSupNorm_nonneg hh),
      show z - z' = (volterraOp ℱ P hG - volterraOp ℱ P hG') u_hat by
        dsimp only [z, z']; rw [distortionProcess_def, distortionProcess_def, sub_apply]; abel]
      at hlip
    have hbnd := hlip.trans (mul_le_mul_of_nonneg_left (norm_volterraOp_sub_le ℱ P hT hG hG' u_hat)
      (derivSupNorm_nonneg hh))
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ d)).trans
      ((mul_le_mul_of_nonneg_right hbnd (norm_nonneg d)).trans_eq (by ring))
  have hm_b (w : ProgL2 ℱ P) :=
    norm_mulBoundedProgL2_le ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) w u_hat
  have hm_diff_rough : ‖m - m'‖ ≤ 2 * derivSupNorm h * ‖u_hat‖ :=
    (norm_sub_le m m').trans ((add_le_add (hm_b z) (hm_b z')).trans_eq (by ring))
  have hGd : ‖(volterraOp ℱ P hG - volterraOp ℱ P hG') d‖ ≤ Real.sqrt (T * C_err) * ‖d‖ :=
    norm_volterraOp_sub_le ℱ P hT hG hG' d
  have hGd_rev : ‖(volterraOp ℱ P hG' - volterraOp ℱ P hG) d‖ ≤ Real.sqrt (T * C_err) * ‖d‖ := by
    rwa [show (volterraOp ℱ P hG' - volterraOp ℱ P hG) d =
      -((volterraOp ℱ P hG - volterraOp ℱ P hG') d) by rw [sub_apply, sub_apply, neg_sub], norm_neg]
  have hII := ((le_abs_self _).trans (abs_real_inner_le_norm m
    ((volterraOp ℱ P hG - volterraOp ℱ P hG') d))).trans (mul_le_mul (hm_b z) hGd (norm_nonneg _)
    (mul_nonneg (derivSupNorm_nonneg hh) (norm_nonneg _)))
  have hIII₁ := ((le_abs_self _).trans (abs_real_inner_le_norm (m - m')
    ((volterraOp ℱ P hG' - volterraOp ℱ P hG) d))).trans (mul_le_mul hm_diff_rough hGd_rev
    (norm_nonneg _) (by have := derivSupNorm_nonneg hh; positivity))
  have hIII₂ := ((le_abs_self _).trans (abs_real_inner_le_norm (m - m')
    (volterraOp ℱ P hG d))).trans (mul_le_mul_of_nonneg_left
    (norm_volterraOp_le ℱ P hT hG d) (norm_nonneg (m - m')))
  have hsq_le : γ * ‖d‖ ^ 2 ≤ (4 * derivSupNorm h * ‖u_hat‖ * Real.sqrt (T * C_err) +
      Real.sqrt (T * kernelConst T G) * ‖m - m'‖) * ‖d‖ := by rw [hexpand] at hcoerc; nlinarith
  have hmul_le : γ * ‖d‖ ≤ 4 * derivSupNorm h * ‖u_hat‖ * Real.sqrt (T * C_err) +
      Real.sqrt (T * kernelConst T G) * ‖m - m'‖ := by
    rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hd_pos
    · rw [← hd0, mul_zero]; have := derivSupNorm_nonneg hh; positivity
    · exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hsq_le) hd_pos
  rwa [le_div_iff₀' hγ]
/-- Explicit uniform `ℒ²` difference bound between optimal controls for two admissible monotone
propagators (`\label{eq:rough_estimate_norm_diff}`). -/
theorem norm_optimalStrategy_sub_le_rough (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {G G' : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) (hG' : IsAdmissibleKernel T G') (α g : ProgL2 ℱ P)
    (S_T : Lp ℝ 2 P) (hmono : IsMonotoneOp ℱ P hG hh g) (hmono' : IsMonotoneOp ℱ P hG' hh g)
    {u_hat u' : ProgL2 ℱ P}
    (hu_hat : IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat)
    (hu' : IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG' hh.hasLinearGrowth α g S_T u') :
    ‖u' - u_hat‖ ≤ (derivSupNorm h * ‖u_hat‖ / γ) *
      (4 * Real.sqrt (T * kernelConst T (fun t s ↦ G' t s - G t s)) +
        2 * Real.sqrt (T * kernelConst T G)) := by
  have hsol := ((existsUnique_optimalStrategy_of_isMonotoneOp ℱ P hT X₀ hγ hφ hϱ hG hh α g S_T
    hmono).2.2 u_hat).mp hu_hat
  have hsol' := ((existsUnique_optimalStrategy_of_isMonotoneOp ℱ P hT X₀ hγ hφ hϱ hG' hh α g S_T
    hmono').2.2 u').mp hu'
  have haux := fredholmSolution_sub_norm_le_aux ℱ P hT X₀ hγ hφ hϱ hh hG hG' α g hmono' hsol hsol'
  dsimp only at haux
  have hm_diff : ‖mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh)
      (distortionProcess ℱ P hG g u_hat) u_hat -
      mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh)
      (distortionProcess ℱ P hG' g u_hat) u_hat‖ ≤ 2 * derivSupNorm h * ‖u_hat‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_mulBoundedProgL2_le ℱ P _ _ _ _)
      (norm_mulBoundedProgL2_le ℱ P _ _ _ _)).trans_eq (by ring))
  exact haux.trans ((div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm_diff (Real.sqrt_nonneg _)))
    hγ.le).trans_eq (by ring))
/-- Boundedness in `ProgL2 ℱ P` of optimal controls `(u_seq n)` under kernel convergence `C_n → 0`
(`\label{pp:stability_with_respect_to_kernel}`). -/
theorem isBounded_optimalStrategy_of_tendsto_kernel (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {G_seq : ℕ → ℝ → ℝ → ℝ}
    (hGn : ∀ n : ℕ, IsAdmissibleKernel T (G_seq n)) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
    (hmono : IsMonotoneOp ℱ P hG hh g) (hmono_n : ∀ n : ℕ, IsMonotoneOp ℱ P (hGn n) hh g)
    {u_hat : ProgL2 ℱ P} {u_seq : ℕ → ProgL2 ℱ P}
    (hu_hat : IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat)
    (hu_seq : ∀ n : ℕ,
      IsOptimalStrategy ℱ P hT X₀ γ φ ϱ (hGn n) hh.hasLinearGrowth α g S_T (u_seq n))
    (htend : Tendsto (fun n : ℕ ↦ kernelConst T (fun t s ↦ G_seq n t s - G t s)) atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range u_seq) := by
  let B_seq (n : ℕ) := (derivSupNorm h * ‖u_hat‖ / γ) *
    (4 * Real.sqrt (T * kernelConst T (fun t s ↦ G_seq n t s - G t s)) +
      2 * Real.sqrt (T * kernelConst T G))
  have hB_cont : Continuous (fun x : ℝ ↦ (derivSupNorm h * ‖u_hat‖ / γ) *
      (4 * Real.sqrt (T * x) + 2 * Real.sqrt (T * kernelConst T G))) := by fun_prop
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto B_seq ((hB_cont.tendsto 0).comp htend))
  refine isBounded_iff_forall_norm_le.mpr ⟨‖u_hat‖ + R, ?_⟩; rintro _ ⟨n, rfl⟩
  have hdiff := norm_optimalStrategy_sub_le_rough ℱ P hT X₀ hγ hφ hϱ hh hG (hGn n) α g S_T
    hmono (hmono_n n) hu_hat (hu_seq n)
  have htri : ‖u_seq n‖ ≤ ‖u_hat‖ + ‖u_seq n - u_hat‖ := by
    simpa only [add_sub_cancel] using norm_add_le u_hat (u_seq n - u_hat)
  exact htri.trans (add_le_add le_rfl (hdiff.trans
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hR (B_seq n) ⟨n, rfl⟩)))))
/-- Refined `ℒ²` quantitative error bound of order `√C_{G' - G}` for `u_hat ∈ ℒ⁴(Ω, L²([0, T]))`
under Lipschitz `h'` (`\label{est_3_2_refined}`). -/
theorem norm_optimalStrategy_sub_le_refined (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv h)) {G G' : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hG' : IsAdmissibleKernel T G') (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
    (hmono : IsMonotoneOp ℱ P hG hh g) (hmono' : IsMonotoneOp ℱ P hG' hh g)
    {u_hat u' : ProgL2 ℱ P}
    (hu_hat : IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat)
    (hu' : IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG' hh.hasLinearGrowth α g S_T u')
    (hu4 : MemProgL4L2 u_hat) :
    ‖u' - u_hat‖ ≤ ((4 * derivSupNorm h * ‖u_hat‖ * Real.sqrt T +
      (L : ℝ) * Real.sqrt (T * kernelConst T G * ∫ ω, (pathL2Sq u_hat ω) ^ 2 ∂P)) / γ) *
        Real.sqrt (kernelConst T (fun t s ↦ G' t s - G t s)) := by
  have hsol := ((existsUnique_optimalStrategy_of_isMonotoneOp ℱ P hT X₀ hγ hφ hϱ hG hh α g S_T
    hmono).2.2 u_hat).mp hu_hat
  have hsol' := ((existsUnique_optimalStrategy_of_isMonotoneOp ℱ P hT X₀ hγ hφ hϱ hG' hh α g S_T
    hmono').2.2 u').mp hu'
  have haux := fredholmSolution_sub_norm_le_aux ℱ P hT X₀ hγ hφ hϱ hh hG hG' α g hmono' hsol hsol'
  dsimp only at haux; let μ := ambMeasure T P
  let z := distortionProcess ℱ P hG g u_hat; let z' := distortionProcess ℱ P hG' g u_hat
  let m := mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z u_hat
  let m' := mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z' u_hat
  let hmem := memLp_volterraOp_sub_mul_self ℱ P hG hG' hu4
  let prodFn : Icc (0 : ℝ) T × Ω → ℝ := fun p ↦
    (((volterraOp ℱ P hG - volterraOp ℱ P hG') u_hat : ProgL2 ℱ P) : _ → ℝ) p * (u_hat : _ → ℝ) p
  have hm_sq : ‖m - m'‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖hmem.toLp prodFn‖ ^ 2 := by
    rw [show ‖m - m'‖ ^ 2 = ∫ p, (((m - m' : ProgL2 ℱ P) : _ → ℝ) p) ^ 2 ∂μ from
        norm_lp_two_sq ((m - m' : ProgL2 ℱ P) : Lp ℝ 2 μ), norm_toLp_two_sq hmem,
      ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp ((m - m' : ProgL2 ℱ P) : Lp ℝ 2 μ)).integrable_sq
      (hmem.integrable_sq.const_mul _) ?_
    have hm_coe := (Lp.coeFn_sub (m : Lp ℝ 2 μ) (m' : Lp ℝ 2 μ)).trans
      ((mulBoundedProgL2_coeFn ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z u_hat).sub
        (mulBoundedProgL2_coeFn ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z' u_hat))
    have hz_coe : (((volterraOp ℱ P hG - volterraOp ℱ P hG') u_hat : ProgL2 ℱ P) : _ → ℝ) =ᵐ[μ]
        fun p ↦ (z : _ → ℝ) p - (z' : _ → ℝ) p := by
      rw [show (volterraOp ℱ P hG - volterraOp ℱ P hG') u_hat = z - z' by
        dsimp only [z, z']; rw [distortionProcess_def, distortionProcess_def, sub_apply]; abel]
      exact Lp.coeFn_sub (z : Lp ℝ 2 μ) (z' : Lp ℝ 2 μ)
    filter_upwards [hm_coe, hz_coe] with p hmp hzp
    dsimp only [Pi.sub_apply, prodFn] at hmp ⊢
    change (((m : Lp ℝ 2 μ) - (m' : Lp ℝ 2 μ) : Lp ℝ 2 μ) : _ → ℝ) p ^ 2 ≤ _
    rw [hmp, ← sub_mul, mul_pow, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hlip : |deriv h ((z : _ → ℝ) p) - deriv h ((z' : _ → ℝ) p)| ≤
        (L : ℝ) * |(((volterraOp ℱ P hG - volterraOp ℱ P hG') u_hat : ProgL2 ℱ P) : _ → ℝ) p| := by
      rw [hzp]; simpa only [Real.dist_eq] using hL.dist_le_mul ((z : _ → ℝ) p) ((z' : _ → ℝ) p)
    rw [← mul_pow]; refine sq_le_sq.mpr (hlip.trans_eq ?_)
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg L)]
  have hprod_le := norm_toLp_volterraOp_sub_mul_self_sq_le ℱ P hG hG' hu4
  rw [kernelConst_sub_comm T G G'] at hprod_le
  have hm_le : ‖m - m'‖ ≤ (L : ℝ) *
      Real.sqrt (kernelConst T (fun t s ↦ G' t s - G t s) * ∫ ω, (pathL2Sq u_hat ω) ^ 2 ∂P) :=
    (Real.le_sqrt_of_sq_le (hm_sq.trans (mul_le_mul_of_nonneg_left hprod_le (sq_nonneg (L : ℝ))))
      ).trans_eq (by rw [Real.sqrt_mul (sq_nonneg (L : ℝ)), Real.sqrt_sq (NNReal.coe_nonneg L)])
  refine haux.trans ((div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm_le (Real.sqrt_nonneg _))) hγ.le).trans_eq ?_)
  rw [Real.sqrt_mul hT, Real.sqrt_mul (kernelConst_nonneg hT (hG'.sub hG)),
    Real.sqrt_mul (mul_nonneg hT (kernelConst_nonneg hT hG))]; ring
/-- Strong `ℒ²` convergence `u_seq n → u_hat` of optimal controls under `C_n → 0`, Lipschitz `h'`,
and `u_hat ∈ ℒ⁴(Ω, L²([0, T]))` (`\label{pp:stability_with_respect_to_kernel}`). -/
theorem tendsto_optimalStrategy_of_tendsto_kernel (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv h)) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {G_seq : ℕ → ℝ → ℝ → ℝ} (hGn : ∀ n : ℕ, IsAdmissibleKernel T (G_seq n)) (α g : ProgL2 ℱ P)
    (S_T : Lp ℝ 2 P) (hmono : IsMonotoneOp ℱ P hG hh g)
    (hmono_n : ∀ n : ℕ, IsMonotoneOp ℱ P (hGn n) hh g) {u_hat : ProgL2 ℱ P}
    {u_seq : ℕ → ProgL2 ℱ P}
    (hu_hat : IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat)
    (hu_seq : ∀ n : ℕ,
      IsOptimalStrategy ℱ P hT X₀ γ φ ϱ (hGn n) hh.hasLinearGrowth α g S_T (u_seq n))
    (htend : Tendsto (fun n : ℕ ↦ kernelConst T (fun t s ↦ G_seq n t s - G t s)) atTop (𝓝 0))
    (hu4 : MemProgL4L2 u_hat) : Tendsto u_seq atTop (𝓝 u_hat) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let K_const : ℝ := (4 * derivSupNorm h * ‖u_hat‖ * Real.sqrt T +
    (L : ℝ) * Real.sqrt (T * kernelConst T G * ∫ ω, (pathL2Sq u_hat ω) ^ 2 ∂P)) / γ
  have h0 : Tendsto (fun n : ℕ ↦
      K_const * Real.sqrt (kernelConst T (fun t s ↦ G_seq n t s - G t s))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp htend).const_mul K_const
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_optimalStrategy_sub_le_refined ℱ P hT X₀ hγ hφ hϱ hh hL hG (hGn n) α g S_T
      hmono (hmono_n n) hu_hat (hu_seq n) hu4) h0
/-- Combined Volterra-kernel stability of optimal controls: `ℒ²`-boundedness and conditional
strong `ℒ²`-convergence (`\label{pp:stability_with_respect_to_kernel}`). -/
theorem stability_optimalStrategy_kernel (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {G_seq : ℕ → ℝ → ℝ → ℝ}
    (hGn : ∀ n : ℕ, IsAdmissibleKernel T (G_seq n)) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
    (hmono : IsMonotoneOp ℱ P hG hh g) (hmono_n : ∀ n : ℕ, IsMonotoneOp ℱ P (hGn n) hh g)
    {u_hat : ProgL2 ℱ P} {u_seq : ℕ → ProgL2 ℱ P}
    (hu_hat : IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat)
    (hu_seq : ∀ n : ℕ,
      IsOptimalStrategy ℱ P hT X₀ γ φ ϱ (hGn n) hh.hasLinearGrowth α g S_T (u_seq n))
    (htend : Tendsto (fun n : ℕ ↦ kernelConst T (fun t s ↦ G_seq n t s - G t s)) atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range u_seq) ∧
      ∀ {L : ℝ≥0}, LipschitzWith L (deriv h) → MemProgL4L2 u_hat →
        Tendsto u_seq atTop (𝓝 u_hat) :=
  ⟨isBounded_optimalStrategy_of_tendsto_kernel ℱ P hT X₀ hγ hφ hϱ hh hG hGn α g S_T
      hmono hmono_n hu_hat hu_seq htend,
    fun hL hu4 ↦ tendsto_optimalStrategy_of_tendsto_kernel ℱ P hT X₀ hγ hφ hϱ hh hL hG hGn α g S_T
      hmono hmono_n hu_hat hu_seq htend hu4⟩
end FiniteMeasureKernelStability
end KernelStability

section SignalStability
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
variable (ℱ : Filtration (Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
/-- Pointwise Lipschitz perturbation bound `|𝒥₁(u) - 𝒥₂(u)| ≤ (‖α₁ - α₂‖ + K ‖g₁ - g₂‖) ‖u‖`
with respect to signals `(α, g)` (`\label{eq:J_n-J}`). -/
theorem abs_gainFunctional_sub_le [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h)
    (α₁ g₁ α₂ g₂ : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) :
    |gainFunctional ℱ P hT X₀ γ φ ϱ hG (LipschitzWith.hasLinearGrowth hK) α₁ g₁ S_T u -
        gainFunctional ℱ P hT X₀ γ φ ϱ hG (LipschitzWith.hasLinearGrowth hK) α₂ g₂ S_T u| ≤
      (‖α₁ - α₂‖ + (K : ℝ) * ‖g₁ - g₂‖) * ‖u‖ := by
  let hlin := LipschitzWith.hasLinearGrowth hK
  let z₁ := distortionProcess ℱ P hG g₁ u; let z₂ := distortionProcess ℱ P hG g₂ u
  have hdiff : gainFunctional ℱ P hT X₀ γ φ ϱ hG hlin α₁ g₁ S_T u -
      gainFunctional ℱ P hT X₀ γ φ ϱ hG hlin α₂ g₂ S_T u =
      ⟪α₁ - α₂, u⟫_ℝ + ⟪compProgL2 ℱ P hlin z₂ - compProgL2 ℱ P hlin z₁, u⟫_ℝ := by
    rw [gainFunctional_def, gainFunctional_def, inner_sub_left, inner_sub_left]
    dsimp only [z₁, z₂]; ring
  have hz : z₂ - z₁ = g₂ - g₁ := by
    dsimp only [z₁, z₂]; rw [distortionProcess_def, distortionProcess_def]; abel
  have hlip : ‖compProgL2 ℱ P hlin z₂ - compProgL2 ℱ P hlin z₁‖ ≤ (K : ℝ) * ‖g₁ - g₂‖ := by
    refine (norm_compProgL2_sub_le ℱ P hK hlin z₂ z₁).trans_eq ?_; rw [hz, norm_sub_rev g₂ g₁]
  rw [hdiff]; exact ((abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ u)
    (abs_real_inner_le_norm _ u))).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hlip (norm_nonneg u))).trans_eq (by ring))
private theorem exists_radius_gainFunctional_lt_zero_of_signal_bound [IsProbabilityMeasure P]
    (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh_lin : HasLinearGrowth h)
    (hh_sub : HasStrictSublinearGrowth h) (S_T : Lp ℝ 2 P) {R_sig : ℝ} (hR : 0 ≤ R_sig) :
    ∃ M U_bdd : ℝ, 0 ≤ M ∧ ∀ α' g' : ProgL2 ℱ P, ‖α'‖ ≤ R_sig → ‖g'‖ ≤ R_sig →
      (∀ u : ProgL2 ℱ P, gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α' g' S_T u ≤ U_bdd) ∧
      ∀ u : ProgL2 ℱ P, M < ‖u‖ →
        gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α' g' S_T u <
          gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α' g' S_T 0 := by
  obtain ⟨ζ, hζ, C, hC, hbound⟩ := (hasStrictSublinearGrowth_iff h).mp hh_sub
  let K_G : ℝ := Real.sqrt (T * kernelConst T G); have hKG : 0 ≤ K_G := Real.sqrt_nonneg _
  let A := Real.sqrt 2 * C * T ^ ((1 - ζ) / 2) * K_G ^ ζ; let C₀ := X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P
  let B := R_sig + Real.sqrt 2 * C * (Real.sqrt T + T ^ ((1 - ζ) / 2) * R_sig ^ ζ)
  let J₀ : ℝ := -(φ / 2) * ‖inventoryProcess ℱ P X₀ (0 : ProgL2 ℱ P)‖ ^ 2 -
    (ϱ / 2) * ‖terminalInventory ℱ P hT X₀ (0 : ProgL2 ℱ P)‖ ^ 2 + C₀
  have hJ0_eq (α' g' : ProgL2 ℱ P) : gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α' g' S_T 0 = J₀ := by
    rw [gainFunctional_def, inner_zero_right, inner_zero_right, norm_zero]; dsimp [J₀, C₀]; ring
  have hub_unif : ∀ α' g' : ProgL2 ℱ P, ‖α'‖ ≤ R_sig → ‖g'‖ ≤ R_sig → ∀ u : ProgL2 ℱ P,
      gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α' g' S_T u ≤
        -(γ / 2) * ‖u‖ ^ 2 + A * ‖u‖ ^ (1 + ζ) + B * ‖u‖ + C₀ := fun α' g' hα' hg' u ↦ by
    have h1 := gainFunctional_le_of_nonneg_penalties ℱ P hT X₀ γ hφ hϱ hG hh_lin α' g' S_T u
    have h2 := mul_le_mul_of_nonneg_right
      (norm_compProgL2_distortion_le_of_strictSublinear ℱ P hT hG hh_lin hζ hC hbound g' u)
      (norm_nonneg u)
    have hsub : (‖g'‖ + K_G * ‖u‖) ^ ζ ≤ R_sig ^ ζ + K_G ^ ζ * ‖u‖ ^ ζ := by
      refine (Real.rpow_add_le_add_rpow (norm_nonneg g') (mul_nonneg hKG (norm_nonneg u))
        hζ.1.le hζ.2.le).trans ?_
      rw [Real.mul_rpow hKG (norm_nonneg u)]
      exact add_le_add (Real.rpow_le_rpow (norm_nonneg g') hg' hζ.1.le) le_rfl
    have h3 : (‖g'‖ + K_G * ‖u‖) ^ ζ * ‖u‖ ≤ R_sig ^ ζ * ‖u‖ + K_G ^ ζ * ‖u‖ ^ (1 + ζ) := by
      refine (mul_le_mul_of_nonneg_right hsub (norm_nonneg u)).trans_eq ?_
      rw [add_mul, mul_assoc, ← Real.rpow_add_one' (norm_nonneg u) (by linarith [hζ.1]),
        add_comm ζ 1]
    have h3' := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ Real.sqrt 2 * C * T ^ ((1 - ζ) / 2))
    dsimp only [A, B, C₀]; linarith [mul_le_mul_of_nonneg_right hα' (norm_nonneg u)]
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (sub_pos.mpr hζ.2)).const_mul_atTop
    (show 0 < γ / 6 by positivity)).eventually_ge_atTop A)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    ((tendsto_id.const_mul_atTop (show 0 < γ / 6 by positivity)).eventually_ge_atTop B)
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp (((tendsto_pow_atTop two_ne_zero).const_mul_atTop
    (show 0 < γ / 6 by positivity)).eventually_ge_atTop (|C₀ - J₀| + 1))
  let M : ℝ := max 1 (max R₁ (max R₂ R₃)); have hM_ge1 : 1 ≤ M := le_max_left 1 _
  refine ⟨M, max J₀ (A * M ^ (1 + ζ) + B * M + C₀), zero_le_one.trans hM_ge1,
    fun α' g' hα' hg' ↦ ?_⟩
  have hlarge : ∀ u : ProgL2 ℱ P, M < ‖u‖ →
      gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α' g' S_T u < J₀ := fun u hu ↦ by
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one (hM_ge1.trans hu.le)
    have hA_le := hR₁ ‖u‖ (((le_max_left R₁ _).trans (le_max_right 1 _)).trans hu.le)
    have hB_le : B ≤ (γ / 6) * ‖u‖ := hR₂ ‖u‖
      (((le_max_left R₂ R₃).trans ((le_max_right R₁ _).trans (le_max_right 1 _))).trans hu.le)
    have hC_le : |C₀ - J₀| + 1 ≤ (γ / 6) * ‖u‖ ^ 2 := hR₃ ‖u‖
      (((le_max_right R₂ R₃).trans ((le_max_right R₁ _).trans (le_max_right 1 _))).trans hu.le)
    have hpow : ‖u‖ ^ (1 - ζ) * ‖u‖ ^ (1 + ζ) = ‖u‖ ^ 2 := by
      rw [← Real.rpow_add hu_pos, show 1 - ζ + (1 + ζ) = (2 : ℝ) by ring, Real.rpow_two]
    nlinarith [mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hu_pos.le (1 + ζ)),
      mul_le_mul_of_nonneg_right hB_le hu_pos.le, hub_unif α' g' hα' hg' u, le_abs_self (C₀ - J₀)]
  refine ⟨fun u ↦ ?_, fun u hu ↦ (hlarge u hu).trans_eq (hJ0_eq α' g').symm⟩
  rcases le_or_gt ‖u‖ M with hle | hgt
  · refine ((hub_unif α' g' hα' hg' u).trans
      (?_ : _ ≤ A * M ^ (1 + ζ) + B * M + C₀)).trans (le_max_right J₀ _)
    have hrpow := Real.rpow_le_rpow (z := 1 + ζ) (norm_nonneg u) hle (by linarith [hζ.1])
    nlinarith [sq_nonneg ‖u‖, mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ A),
      mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ B)]
  · exact (hlarge u hgt).le.trans (le_max_left J₀ _)
private theorem iSup_eq_iSup_ball_of_lt_at_zero {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hbdd : BddAbove (Set.range f))
    (hlt : ∀ u : E, M < ‖u‖ → f u < f 0) :
    (⨆ u : E, f u) = ⨆ u : {u : E // ‖u‖ ≤ M}, f u.1 := by
  let z₀ : {u : E // ‖u‖ ≤ M} := ⟨0, by simp [hM]⟩; have : Nonempty {u : E // ‖u‖ ≤ M} := ⟨z₀⟩
  have hbdd_sub : BddAbove (Set.range fun u : {u : E // ‖u‖ ≤ M} ↦ f u.1) :=
    hbdd.mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  refine le_antisymm (ciSup_le fun u ↦ ?_) (ciSup_le fun u ↦ le_ciSup hbdd u.1)
  rcases le_or_gt ‖u‖ M with hle | hgt
  · exact le_ciSup hbdd_sub ⟨u, hle⟩
  · exact (hlt u hgt).le.trans (le_ciSup hbdd_sub z₀)
/-- Upper boundedness of `Set.range (gainFunctional ...)` under strict sublinear impact growth
(`\label{pp:stability_with_respect_to_signals}`). -/
theorem bddAbove_range_gainFunctional_of_strictSublinear [IsProbabilityMeasure P]
    (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh_lin : HasLinearGrowth h)
    (hh_sub : HasStrictSublinearGrowth h) (α' g' : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) :
    BddAbove (Set.range (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α' g' S_T)) := by
  obtain ⟨_, U_bdd, _, hU⟩ := exists_radius_gainFunctional_lt_zero_of_signal_bound ℱ P hT X₀
    hγ hφ hϱ hG hh_lin hh_sub S_T ((norm_nonneg α').trans (le_max_left ‖α'‖ ‖g'‖))
  exact ⟨U_bdd, by rintro _ ⟨u, rfl⟩; exact (hU α' g' (le_max_left _ _) (le_max_right _ _)).1 u⟩
/-- Uniform ball localization of `⨆ u, 𝒥(u)` and `⨆ u, 𝒥_n(u)` onto `{u // ‖u‖ ≤ M}` for
convergent signal sequences (`\label{pp:stability_with_respect_to_signals}`). -/
theorem exists_uniform_ball_iSup_gainFunctional [IsProbabilityMeasure P] (hT : 0 ≤ T) (X₀ : ℝ)
    {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh_lin : HasLinearGrowth h) (hh_sub : HasStrictSublinearGrowth h)
    (S_T : Lp ℝ 2 P) (α g : ProgL2 ℱ P) (α_seq g_seq : ℕ → ProgL2 ℱ P)
    (hα : Tendsto α_seq atTop (𝓝 α)) (hg : Tendsto g_seq atTop (𝓝 g)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ u : ProgL2 ℱ P, M < ‖u‖ →
        gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α g S_T u <
          gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α g S_T 0 ∧
        ∀ n : ℕ, gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin (α_seq n) (g_seq n) S_T u <
          gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin (α_seq n) (g_seq n) S_T 0) ∧
      (⨆ u : ProgL2 ℱ P, gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α g S_T u) =
        (⨆ u : {u : ProgL2 ℱ P // ‖u‖ ≤ M},
          gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin α g S_T u.1) ∧
      ∀ n : ℕ, (⨆ u : ProgL2 ℱ P,
          gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin (α_seq n) (g_seq n) S_T u) =
        (⨆ u : {u : ProgL2 ℱ P // ‖u‖ ≤ M},
          gainFunctional ℱ P hT X₀ γ φ ϱ hG hh_lin (α_seq n) (g_seq n) S_T u.1) := by
  obtain ⟨R_α, hR_α⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto α_seq hα)
  obtain ⟨R_g, hR_g⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto g_seq hg)
  let R_sig := max (max ‖α‖ ‖g‖) (max R_α R_g)
  have hα_le : ‖α‖ ≤ R_sig := (le_max_left _ _).trans (le_max_left _ _)
  have hg_le : ‖g‖ ≤ R_sig := (le_max_right _ _).trans (le_max_left _ _)
  have hαn_le (n : ℕ) : ‖α_seq n‖ ≤ R_sig :=
    (hR_α (α_seq n) ⟨n, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hgn_le (n : ℕ) : ‖g_seq n‖ ≤ R_sig :=
    (hR_g (g_seq n) ⟨n, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨M, _, hM_nn, hM_prop⟩ := exists_radius_gainFunctional_lt_zero_of_signal_bound ℱ P hT X₀
    hγ hφ hϱ hG hh_lin hh_sub S_T ((norm_nonneg α).trans hα_le)
  have hbdd_lim := bddAbove_range_gainFunctional_of_strictSublinear ℱ P hT X₀ hγ hφ hϱ hG hh_lin
    hh_sub α g S_T
  exact ⟨M, hM_nn, fun u hu ↦ ⟨(hM_prop α g hα_le hg_le).2 u hu,
      fun n ↦ (hM_prop (α_seq n) (g_seq n) (hαn_le n) (hgn_le n)).2 u hu⟩,
    iSup_eq_iSup_ball_of_lt_at_zero hM_nn hbdd_lim (hM_prop α g hα_le hg_le).2,
    fun n ↦ iSup_eq_iSup_ball_of_lt_at_zero hM_nn
      (bddAbove_range_gainFunctional_of_strictSublinear ℱ P hT X₀ hγ hφ hϱ hG hh_lin hh_sub
        (α_seq n) (g_seq n) S_T) (hM_prop (α_seq n) (g_seq n) (hαn_le n) (hgn_le n)).2⟩
/-- Continuity of the optimal value `sup_{u ∈ ℒ²} 𝒥(u)` under `α_seq → α` and `g_seq → g`
(`\label{pp:stability_with_respect_to_signals}`). -/
theorem tendsto_iSup_gainFunctional_of_tendsto_signals [IsProbabilityMeasure P] (hT : 0 ≤ T)
    (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h)
    (hh_sub : HasStrictSublinearGrowth h) (S_T : Lp ℝ 2 P) (α g : ProgL2 ℱ P)
    (α_seq g_seq : ℕ → ProgL2 ℱ P) (hα : Tendsto α_seq atTop (𝓝 α))
    (hg : Tendsto g_seq atTop (𝓝 g)) :
    Tendsto (fun n : ℕ ↦ ⨆ u : ProgL2 ℱ P,
        gainFunctional ℱ P hT X₀ γ φ ϱ hG (LipschitzWith.hasLinearGrowth hK)
          (α_seq n) (g_seq n) S_T u) atTop
      (𝓝 (⨆ u : ProgL2 ℱ P,
        gainFunctional ℱ P hT X₀ γ φ ϱ hG (LipschitzWith.hasLinearGrowth hK) α g S_T u)) := by
  let hlin := LipschitzWith.hasLinearGrowth hK
  let J := gainFunctional ℱ P hT X₀ γ φ ϱ hG hlin α g S_T
  let J_seq (n : ℕ) := gainFunctional ℱ P hT X₀ γ φ ϱ hG hlin (α_seq n) (g_seq n) S_T
  obtain ⟨M, hM_nn, _, hloc_lim, hloc_seq⟩ := exists_uniform_ball_iSup_gainFunctional ℱ P hT X₀
    hγ hφ hϱ hG hlin hh_sub S_T α g α_seq g_seq hα hg
  let B_M := {u : ProgL2 ℱ P // ‖u‖ ≤ M}; have : Nonempty B_M := ⟨⟨0, by simp [hM_nn]⟩⟩
  have hbdd_lim : BddAbove (Set.range fun u : B_M ↦ J u.1) :=
    (bddAbove_range_gainFunctional_of_strictSublinear ℱ P hT X₀ hγ hφ hϱ hG hlin
      hh_sub α g S_T).mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  have hbdd_seq (n : ℕ) : BddAbove (Set.range fun u : B_M ↦ J_seq n u.1) :=
    (bddAbove_range_gainFunctional_of_strictSublinear ℱ P hT X₀ hγ hφ hϱ hG hlin
      hh_sub (α_seq n) (g_seq n) S_T).mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let err_seq : ℕ → ℝ := fun n ↦ (‖α_seq n - α‖ + (K : ℝ) * ‖g_seq n - g‖) * M
  have herr_tend : Tendsto err_seq atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_mul] using ((tendsto_iff_norm_sub_tendsto_zero.mp hα).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul (K : ℝ))).mul_const M
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) herr_tend
  rw [Real.norm_eq_abs, hloc_seq n, hloc_lim]
  have hpt (u : B_M) : |J_seq n u.1 - J u.1| ≤ err_seq n :=
    (abs_gainFunctional_sub_le ℱ P hT X₀ γ φ ϱ hG hK (α_seq n) (g_seq n) α g S_T u.1).trans
      (mul_le_mul_of_nonneg_left u.2 (by positivity))
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (ciSup_le fun u ↦ ?_),
    sub_le_iff_le_add'.mpr (ciSup_le fun u ↦ ?_)⟩
  · linarith [(le_abs_self _).trans (hpt u), le_ciSup hbdd_lim u]
  · linarith [(neg_le_abs _).trans (hpt u), le_ciSup (hbdd_seq n) u]
/-- Norm-error formulation of optimal-value stability under `‖α_seq n - α‖ → 0` and
`‖g_seq n - g‖ → 0` (`\label{pp:stability_with_respect_to_signals}`). -/
theorem tendsto_iSup_gainFunctional_of_tendsto_norm_sub [IsProbabilityMeasure P] (hT : 0 ≤ T)
    (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h)
    (hh_sub : HasStrictSublinearGrowth h) (S_T : Lp ℝ 2 P) (α g : ProgL2 ℱ P)
    (α_seq g_seq : ℕ → ProgL2 ℱ P) (hα : Tendsto (fun n : ℕ ↦ ‖α_seq n - α‖) atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ ↦ ‖g_seq n - g‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ⨆ u : ProgL2 ℱ P,
        gainFunctional ℱ P hT X₀ γ φ ϱ hG (LipschitzWith.hasLinearGrowth hK)
          (α_seq n) (g_seq n) S_T u) atTop
      (𝓝 (⨆ u : ProgL2 ℱ P,
        gainFunctional ℱ P hT X₀ γ φ ϱ hG (LipschitzWith.hasLinearGrowth hK) α g S_T u)) :=
  tendsto_iSup_gainFunctional_of_tendsto_signals ℱ P hT X₀ hγ hφ hϱ hG hK hh_sub S_T α g
    α_seq g_seq (tendsto_iff_norm_sub_tendsto_zero.mpr hα)
    (tendsto_iff_norm_sub_tendsto_zero.mpr hg)
end SignalStability
end Papers.arxiv_2503_04323
