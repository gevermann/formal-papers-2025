module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.CoreKernelOp
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.CutNorm

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Cut-Norm and $L^2$ Operator-Norm Bounds, Rayleigh Continuity, and Step-Matrix Spectra

This module proves the cut-norm vs. $L^2$ operator-norm sandwich, Rayleigh largest-eigenvalue
continuity, and the exact spectral correspondence for step-matrix kernels on $[0, 1]$, under
standard Lean axioms:

- Lower bound `cutNorm_le_norm_kernelIntegralCLM`: $\|K\|_{\square} \le \|T_K\|_{L^2 \to L^2}$.
- Upper bound `norm_kernelIntegralCLM_le_sqrt_eight_mul_cutNorm`: for $|K| \le 1$,
  $\|T_K\|_{L^2 \to L^2} \le \sqrt{8 \|K\|_{\square}}$ via Riesz–Thorin interpolation
  between $(L^\infty \to L^1)$ and $(L^1 \to L^\infty)$, together with the graphon specializations
  `lemma_relation_cut_op` and `norm_kernelIntegralCLM_sub_graphon_le`.
- Rayleigh continuity `abs_kernelLargestEigenvalue_sub_le`:
  $|\lambda_{\max}(T_K) - \lambda_{\max}(T_L)| \le \|T_{K - L}\|$.
- Exact step-matrix correspondence on $[0, 1]$: for any symmetric $N \times N$ matrix $G$,
  $\|T_{K_G}\| = N^{-1} \|G\|_2$ (`norm_kernelIntegralCLM_symmKernelOfSymmMatrix`) and
  $\lambda_{\max}(T_{K_G}) = \max(0, N^{-1} \lambda_{\max}(G))$
  (`kernelLargestEigenvalue_symmKernelOfSymmMatrix_eq_max`), reducing to $N^{-1} \lambda_{\max}(G)$
  when $G$ is entrywise nonnegative (`kernelLargestEigenvalue_symmKernelOfSymmMatrix_of_nonneg`).
-/

public section

noncomputable section

open MeasureTheory Set Matrix TauCeti.DenseGraphLimits
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator unitInterval

namespace Papers.arxiv_2507_00561

/-! ### Lower bound: cut norm vs. $L^2$ operator norm -/

section CutNormLower

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem norm_indicatorConstLp_one_le_one [IsProbabilityMeasure μ] {S : Set Ω}
    (hS : MeasurableSet S) :
    ‖indicatorConstLp (2 : ℝ≥0∞) hS (measure_ne_top μ S) (1 : ℝ)‖ ≤ 1 := by
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, norm_one, one_mul]
  exact Real.rpow_le_one measureReal_nonneg
    ((measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ) (by norm_num)

/-- Lower bound relating the cut norm and the $L^2$ operator norm:
$\|K\|_{\square} \le \|T_K\|_{L^2 \to L^2}$ on any probability space. -/
theorem cutNorm_le_norm_kernelIntegralCLM [IsProbabilityMeasure μ] (K : SymmKernel Ω μ) :
    cutNorm μ K ≤ ‖kernelIntegralCLM K‖ := by
  refine cutNorm_le μ fun S hS T hT ↦ ?_
  let fS : Lp ℝ 2 μ := indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℝ)
  let fT : Lp ℝ 2 μ := indicatorConstLp 2 hT (measure_ne_top μ T) (1 : ℝ)
  have hinner : ⟪kernelIntegralCLM K fT, fS⟫_ℝ = K.rectIntegral μ S T := by
    rw [inner_kernelIntegralCLM_eq_prod, ← K.testIntegral_indicator_one μ hS hT,
      SymmKernel.testIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst
        (indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := measure_ne_top μ S) (c := (1 : ℝ))),
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd
        (indicatorConstLp_coeFn (p := 2) (hs := hT) (hμs := measure_ne_top μ T) (c := (1 : ℝ)))]
      with p h1 h2
    dsimp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
    change K p.1 p.2 * T.indicator (1 : Ω → ℝ) p.2 * S.indicator (1 : Ω → ℝ) p.1 =
      S.indicator (1 : Ω → ℝ) p.1 * T.indicator (1 : Ω → ℝ) p.2 * K p.1 p.2
    ring
  calc |K.rectIntegral μ S T|
      = ‖⟪kernelIntegralCLM K fT, fS⟫_ℝ‖ := by rw [hinner, Real.norm_eq_abs]
    _ ≤ ‖kernelIntegralCLM K fT‖ * ‖fS‖ := norm_inner_le_norm _ _
    _ ≤ (‖kernelIntegralCLM K‖ * ‖fT‖) * ‖fS‖ :=
        mul_le_mul_of_nonneg_right ((kernelIntegralCLM K).le_opNorm fT) (norm_nonneg fS)
    _ ≤ (‖kernelIntegralCLM K‖ * 1) * 1 := by
        gcongr
        · exact norm_indicatorConstLp_one_le_one hT
        · exact norm_indicatorConstLp_one_le_one hS
    _ = ‖kernelIntegralCLM K‖ := by ring

end CutNormLower

/-! ### Upper bound via Riesz–Thorin interpolation -/

section CutNormUpper

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem integrable_complex_kernel_mul [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f : SimpleFunc Ω ℂ) (x : Ω) : Integrable (fun y ↦ (K x y : ℂ) * f y) μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hmeas : AEStronglyMeasurable (fun y ↦ (K x y : ℂ) * f y) μ :=
    ((Complex.continuous_ofReal.measurable.comp
      (K.measurable.comp (measurable_const.prodMk measurable_id))).mul
        f.measurable).aestronglyMeasurable
  obtain ⟨M, _, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Ω, ‖f y‖ ≤ M := by
    by_cases hne : f.range.Nonempty
    · have ⟨c, hc⟩ := hne
      exact ⟨f.range.sup' hne (fun z ↦ ‖z‖),
        (norm_nonneg c).trans (Finset.le_sup' (f := fun z ↦ ‖z‖) hc),
        fun y ↦ Finset.le_sup' (f := fun z ↦ ‖z‖) (f.mem_range_self y)⟩
    · exact ⟨0, le_rfl, fun y ↦ (hne ⟨f y, f.mem_range_self y⟩).elim⟩
  refine Integrable.of_bound hmeas (max C 0 * M) (.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul ((hC x y).trans (le_max_left _ _)) (hM y) (norm_nonneg _) (le_max_right _ _)

private theorem aestronglyMeasurable_complex_kernel_op [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f : SimpleFunc Ω ℂ) : AEStronglyMeasurable (fun x ↦ ∫ y, (K x y : ℂ) * f y ∂μ) μ :=
  (((Complex.continuous_ofReal.measurable.comp K.measurable).mul
    (f.measurable.comp measurable_snd)).aestronglyMeasurable).integral_prod_right'

private def complexKernelOp [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    SimpleFunc Ω ℂ →ₗ[ℂ] (Ω →ₘ[μ] ℂ) where
  toFun f := AEEqFun.mk (fun x ↦ ∫ y, (K x y : ℂ) * f y ∂μ)
    (aestronglyMeasurable_complex_kernel_op K f)
  map_add' f g := by
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_mk _ (aestronglyMeasurable_complex_kernel_op K (f + g)),
      AEEqFun.coeFn_add (AEEqFun.mk _ (aestronglyMeasurable_complex_kernel_op K f))
        (AEEqFun.mk _ (aestronglyMeasurable_complex_kernel_op K g)),
      AEEqFun.coeFn_mk _ (aestronglyMeasurable_complex_kernel_op K f),
      AEEqFun.coeFn_mk _ (aestronglyMeasurable_complex_kernel_op K g)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, ← integral_add (integrable_complex_kernel_mul K f x)
      (integrable_complex_kernel_mul K g x)]
    exact integral_congr_ae (.of_forall fun y ↦ by simp [mul_add])
  map_smul' c f := by
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_mk _ (aestronglyMeasurable_complex_kernel_op K (c • f)),
      AEEqFun.coeFn_smul c (AEEqFun.mk _ (aestronglyMeasurable_complex_kernel_op K f)),
      AEEqFun.coeFn_mk _ (aestronglyMeasurable_complex_kernel_op K f)] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by simp [mul_left_comm])

private theorem coeFn_complexKernelOp [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f : SimpleFunc Ω ℂ) :
    (complexKernelOp K f : Ω → ℂ) =ᵐ[μ] fun x ↦ ∫ y, (K x y : ℂ) * f y ∂μ :=
  AEEqFun.coeFn_mk _ _

private theorem integrable_bdd_mul_slice [IsFiniteMeasure μ] (K : SymmKernel Ω μ) {w : Ω → ℝ}
    (hw : Measurable w) (hw1 : ∀ y, w y ∈ Icc (-1 : ℝ) 1) (x : Ω) :
    Integrable (fun y ↦ w y * K x y) μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  exact Integrable.of_bound
    (hw.mul (K.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (max C 0) (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.2 (hw1 y))).trans ((hC x y).trans (le_max_left _ _)))

private theorem integral_norm_complex_kernel_le_eight_mul_cutNorm [IsFiniteMeasure μ]
    (K : SymmKernel Ω μ) {v : Ω → ℂ} (hv : Measurable v) (hv1 : ∀ y, ‖v y‖ ≤ 1) :
    ∫ x, ‖∫ y, (K x y : ℂ) * v y ∂μ‖ ∂μ ≤ 8 * cutNorm μ K := by
  let vr : Ω → ℝ := fun y ↦ (v y).re
  let vi : Ω → ℝ := fun y ↦ (v y).im
  have hvr_m : Measurable vr := Complex.measurable_re.comp hv
  have hvi_m : Measurable vi := Complex.measurable_im.comp hv
  have hvr1 : ∀ y, vr y ∈ Icc (-1 : ℝ) 1 := fun y ↦
    abs_le.1 ((Complex.abs_re_le_norm (v y)).trans (hv1 y))
  have hvi1 : ∀ y, vi y ∈ Icc (-1 : ℝ) 1 := fun y ↦
    abs_le.1 ((Complex.abs_im_le_norm (v y)).trans (hv1 y))
  let hr : Ω → ℝ := K.partialIntegral μ vr
  let hi : Ω → ℝ := K.partialIntegral μ vi
  let h : Ω → ℂ := fun x ↦ (hr x : ℂ) + (hi x : ℂ) * Complex.I
  have hh_m : Measurable h :=
    (Complex.continuous_ofReal.measurable.comp (K.measurable_partialIntegral μ hvr_m)).add
      ((Complex.continuous_ofReal.measurable.comp
        (K.measurable_partialIntegral μ hvi_m)).mul measurable_const)
  have hh_eq : ∀ x : Ω, (∫ y, (K x y : ℂ) * v y ∂μ) = h x := fun x ↦ by
    have hint_r := integrable_bdd_mul_slice K hvr_m hvr1 x
    have hint_i := integrable_bdd_mul_slice K hvi_m hvi1 x
    have hpt : ∀ y, (K x y : ℂ) * v y =
        ((vr y * K x y : ℝ) : ℂ) + ((vi y * K x y : ℝ) : ℂ) * Complex.I := fun y ↦ by
      apply Complex.ext <;> simp [vr, vi] <;> ring
    have hint_rC : Integrable (fun y ↦ ((vr y * K x y : ℝ) : ℂ)) μ := hint_r.ofReal
    have hint_iC : Integrable (fun y ↦ ((vi y * K x y : ℝ) : ℂ) * Complex.I) μ :=
      hint_i.ofReal.mul_const Complex.I
    simp_rw [hpt]
    rw [integral_add hint_rC hint_iC, integral_mul_const,
      show (∫ y, ((vr y * K x y : ℝ) : ℂ) ∂μ) = ((∫ y, vr y * K x y ∂μ : ℝ) : ℂ) by
        simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_r,
      show (∫ y, ((vi y * K x y : ℝ) : ℂ) ∂μ) = ((∫ y, vi y * K x y ∂μ : ℝ) : ℂ) by
        simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_i]
    simp [h, hr, hi, SymmKernel.partialIntegral_def]
  let g : Ω → ℂ := fun x ↦ if h x = 0 then 0 else star (h x) / (‖h x‖ : ℂ)
  have hg_m : Measurable g :=
    Measurable.ite (measurableSet_eq_fun hh_m measurable_const) measurable_const
      ((Complex.continuous_conj.measurable.comp hh_m).div
        (Complex.continuous_ofReal.measurable.comp hh_m.norm))
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by
    dsimp only [g]
    split_ifs with hx
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 hx)]
  let ur : Ω → ℝ := fun x ↦ (g x).re
  let ui : Ω → ℝ := fun x ↦ (g x).im
  have hur_m : Measurable ur := Complex.measurable_re.comp hg_m
  have hui_m : Measurable ui := Complex.measurable_im.comp hg_m
  have hur1 : ∀ x, ur x ∈ Icc (-1 : ℝ) 1 := fun x ↦
    abs_le.1 ((Complex.abs_re_le_norm (g x)).trans (hg1 x))
  have hui1 : ∀ x, ui x ∈ Icc (-1 : ℝ) 1 := fun x ↦
    abs_le.1 ((Complex.abs_im_le_norm (g x)).trans (hg1 x))
  have hnorm_eq : ∀ x : Ω, ‖h x‖ = ur x * hr x - ui x * hi x := fun x ↦ by
    have hre1 : (g x * h x).re = ‖h x‖ := by
      dsimp only [g]
      split_ifs with hx
      · simp [hx]
      · have hmul : star (h x) / (‖h x‖ : ℂ) * h x = (‖h x‖ : ℂ) := by
          rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
            div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))]
          ring
        rw [hmul, Complex.ofReal_re]
    rw [← hre1]
    simp [ur, ui, h, Complex.mul_re]
  have hint_ur : Integrable (fun x ↦ ur x * hr x) μ :=
    (K.integrable_partialIntegral μ hvr_m hvr1).bdd_mul hur_m.aestronglyMeasurable
      (.of_forall fun x ↦ abs_le.2 (hur1 x))
  have hint_ui : Integrable (fun x ↦ ui x * hi x) μ :=
    (K.integrable_partialIntegral μ hvi_m hvi1).bdd_mul hui_m.aestronglyMeasurable
      (.of_forall fun x ↦ abs_le.2 (hui1 x))
  calc ∫ x, ‖∫ y, (K x y : ℂ) * v y ∂μ‖ ∂μ
      = ∫ x, (ur x * hr x - ui x * hi x) ∂μ := by simp_rw [hh_eq, hnorm_eq]
    _ = K.testIntegral μ ur vr - K.testIntegral μ ui vi := by
        rw [integral_sub hint_ur hint_ui,
          (K.testIntegral_eq_integral_partialIntegral μ
            (K.integrable_testIntegrand μ hur_m hvr_m hur1 hvr1)).symm,
          (K.testIntegral_eq_integral_partialIntegral μ
            (K.integrable_testIntegrand μ hui_m hvi_m hui1 hvi1)).symm]
    _ ≤ |K.testIntegral μ ur vr| + |K.testIntegral μ ui vi| := by
        linarith [le_abs_self (K.testIntegral μ ur vr), neg_le_abs (K.testIntegral μ ui vi)]
    _ ≤ cutNormSigned μ K + cutNormSigned μ K :=
        add_le_add (abs_testIntegral_le_cutNormSigned μ K hur_m hvr_m hur1 hvr1)
          (abs_testIntegral_le_cutNormSigned μ K hui_m hvi_m hui1 hvi1)
    _ ≤ 4 * cutNorm μ K + 4 * cutNorm μ K :=
        add_le_add (cutNormSigned_le_four_mul_cutNorm μ K)
          (cutNormSigned_le_four_mul_cutNorm μ K)
    _ = 8 * cutNorm μ K := by ring

private theorem eLpNorm_one_complexKernelOp_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f : SimpleFunc Ω ℂ) :
    eLpNorm (complexKernelOp K f) 1 μ ≤
      (Real.toNNReal (8 * cutNorm μ K) : ℝ≥0∞) * eLpNorm f ∞ μ := by
  let M₀ : ℝ≥0 := Real.toNNReal (8 * cutNorm μ K)
  have hM₀ : (M₀ : ℝ) = 8 * cutNorm μ K :=
    Real.coe_toNNReal _ (mul_nonneg (by norm_num) (cutNorm_nonneg μ K))
  rcases eq_or_ne (eLpNorm f ∞ μ) 0 with hf0 | hf0
  · have hfae : (f : Ω → ℂ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 hf0
    have hT0 : (complexKernelOp K f : Ω → ℂ) =ᵐ[μ] 0 := by
      filter_upwards [coeFn_complexKernelOp K f] with x hx
      rw [hx, Pi.zero_apply]
      exact integral_eq_zero_of_ae (hfae.mono fun y hy ↦ by simp [hy])
    rw [eLpNorm_congr_ae hT0]
    simp
  · have hftop : eLpNorm f ∞ μ ≠ ∞ := (f.memLp_top μ).eLpNorm_ne_top
    set c : ℝ := (eLpNorm f ∞ μ).toReal
    have hc : 0 < c := ENNReal.toReal_pos hf0 hftop
    let v : Ω → ℂ := fun y ↦ if ‖f y‖ ≤ c then ((c⁻¹ : ℝ) : ℂ) * f y else 0
    have hv_m : Measurable v :=
      Measurable.ite (measurableSet_le f.measurable.norm measurable_const)
        (measurable_const.mul f.measurable) measurable_const
    have hv1 : ∀ y, ‖v y‖ ≤ 1 := fun y ↦ by
      dsimp only [v]
      split_ifs with hy
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
        exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hc.le)).trans_eq
          (inv_mul_cancel₀ hc.ne')
      · simp
    have hv_ae : v =ᵐ[μ] fun y ↦ ((c⁻¹ : ℝ) : ℂ) * f y := by
      filter_upwards [ae_le_eLpNormEssSup (f := (f : Ω → ℂ)) (μ := μ)] with y hy
      have hle : ‖f y‖ ≤ c := by
        rw [← ENNReal.ofReal_le_ofReal_iff hc.le, ofReal_norm, ENNReal.ofReal_toReal hftop,
          eLpNorm_exponent_top f.aestronglyMeasurable]
        exact hy
      simp [v, hle]
    have hscale : ∀ x : Ω,
        ‖∫ y, (K x y : ℂ) * f y ∂μ‖ = c * ‖∫ y, (K x y : ℂ) * v y ∂μ‖ := fun x ↦ by
      have hint : ∫ y, (K x y : ℂ) * v y ∂μ = ((c⁻¹ : ℝ) : ℂ) * ∫ y, (K x y : ℂ) * f y ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (hv_ae.mono fun y hy ↦ by dsimp only; rw [hy]; ring)
      rw [hint, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc.le),
        ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    have hnorm_int : ∫ x, ‖(complexKernelOp K f : Ω → ℂ) x‖ ∂μ ≤ (M₀ : ℝ) * c := by
      calc ∫ x, ‖(complexKernelOp K f : Ω → ℂ) x‖ ∂μ
          = c * ∫ x, ‖∫ y, (K x y : ℂ) * v y ∂μ‖ ∂μ := by
            rw [← integral_const_mul]
            exact integral_congr_ae ((coeFn_complexKernelOp K f).mono fun x hx ↦ by
              dsimp only; rw [hx, hscale x])
        _ ≤ c * (8 * cutNorm μ K) :=
            mul_le_mul_of_nonneg_left (integral_norm_complex_kernel_le_eight_mul_cutNorm K hv_m hv1)
              hc.le
        _ = (M₀ : ℝ) * c := by rw [hM₀, mul_comm]
    have hint_T : Integrable (complexKernelOp K f : Ω → ℂ) μ := by
      obtain ⟨B, hB⟩ := K.exists_bound
      refine Integrable.of_bound (complexKernelOp K f).aestronglyMeasurable
        (c * (μ.real Set.univ * max B 0)) ?_
      filter_upwards [coeFn_complexKernelOp K f] with x hx
      rw [hx, hscale x]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have hpt : ∀ y, ‖(K x y : ℂ) * v y‖ ≤ max B 0 := fun y ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hv1 y)).trans
          ((hB x y).trans (le_max_left _ _))
      have hint_v : Integrable (fun y ↦ (K x y : ℂ) * v y) μ :=
        Integrable.of_bound
          ((Complex.continuous_ofReal.measurable.comp
            (K.measurable.comp (measurable_const.prodMk measurable_id))).mul
              hv_m).aestronglyMeasurable
          (max B 0) (.of_forall hpt)
      calc ‖∫ y, (K x y : ℂ) * v y ∂μ‖
          ≤ ∫ y, ‖(K x y : ℂ) * v y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _y, max B 0 ∂μ := integral_mono hint_v.norm (integrable_const _) hpt
        _ = μ.real Set.univ * max B 0 := by rw [integral_const, smul_eq_mul]
    rw [eLpNorm_one_eq_lintegral_eNorm (complexKernelOp K f).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint_T]
    calc ENNReal.ofReal (∫ x, ‖(complexKernelOp K f : Ω → ℂ) x‖ ∂μ)
        ≤ ENNReal.ofReal ((M₀ : ℝ) * c) := ENNReal.ofReal_le_ofReal hnorm_int
      _ = (M₀ : ℝ≥0∞) * eLpNorm f ∞ μ := by
          rw [ENNReal.ofReal_mul M₀.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal hftop]

private theorem eLpNorm_top_complexKernelOp_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (hK : ∀ x y, |K x y| ≤ 1) (f : SimpleFunc Ω ℂ) :
    eLpNorm (complexKernelOp K f) ∞ μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f 1 μ := by
  rw [ENNReal.coe_one, one_mul, eLpNorm_exponent_top (complexKernelOp K f).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [coeFn_complexKernelOp K f] with x hx
  rw [hx, eLpNorm_one_eq_lintegral_eNorm f.aestronglyMeasurable]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_mul]
  have hKy : ‖(K x y : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_one.2 (hK x y)
  calc ‖(K x y : ℂ)‖ₑ * ‖f y‖ₑ ≤ 1 * ‖f y‖ₑ := by gcongr
    _ = ‖f y‖ₑ := one_mul _

/-- Upper bound relating the $L^2$ operator norm and the cut norm (Janson Lemma E.6):
for any symmetric kernel $K$ with $|K(x, y)| \le 1$ on a probability space,
$\|T_K\|_{L^2 \to L^2} \le \sqrt{8 \|K\|_{\square}}$. -/
theorem norm_kernelIntegralCLM_le_sqrt_eight_mul_cutNorm [IsProbabilityMeasure μ]
    (K : SymmKernel Ω μ) (hK : ∀ x y, |K x y| ≤ 1) :
    ‖kernelIntegralCLM K‖ ≤ Real.sqrt (8 * cutNorm μ K) := by
  let M₀ : ℝ≥0 := Real.toNNReal (8 * cutNorm μ K)
  have hM₀ : (M₀ : ℝ) = 8 * cutNorm μ K :=
    Real.coe_toNNReal _ (mul_nonneg (by norm_num) (cutNorm_nonneg μ K))
  have hinterp : ∀ f : SimpleFunc Ω ℂ,
      eLpNorm (complexKernelOp K f) 2 μ ≤
        ENNReal.ofReal (Real.sqrt (8 * cutNorm μ K)) * eLpNorm f 2 μ := by
    intro f
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hp : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - (1 / 2 : ℝ)) * ∞⁻¹ +
        ENNReal.ofReal (1 / 2 : ℝ) * (1 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_top, mul_zero, zero_add, inv_one, mul_one, hhalf]
    have hq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - (1 / 2 : ℝ)) * (1 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal (1 / 2 : ℝ) * ∞⁻¹ := by
      rw [ENNReal.inv_top, mul_zero, add_zero, inv_one, mul_one,
        show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hhalf]
    have hkey := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top
      (T := complexKernelOp K) (p₀ := ∞) (p₁ := 1) (p := 2) (q₀ := 1) (q₁ := ∞) (q := 2)
      le_rfl le_top (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ hp hq ENNReal.ofNat_ne_top
      (M₀ := M₀) (M₁ := 1) (eLpNorm_one_complexKernelOp_le K)
      (eLpNorm_top_complexKernelOp_le K hK) f
    refine hkey.trans_eq ?_
    congr 1
    have hpow : (M₀ : ℝ≥0) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ≥0) ^ (1 / 2 : ℝ) =
        Real.toNNReal (Real.sqrt (8 * cutNorm μ K)) := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_one, Real.one_rpow, mul_one, hM₀]
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
      norm_num
    rw [hpow, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hsimple : ∀ g ∈ Lp.simpleFunc ℝ (2 : ℝ≥0∞) μ,
      ‖kernelIntegralCLM K g‖ ≤ Real.sqrt (8 * cutNorm μ K) * ‖g‖ := by
    intro g hg
    let s : SimpleFunc Ω ℝ := Lp.simpleFunc.toSimpleFunc ⟨g, hg⟩
    have hs_ae : (s : Ω → ℝ) =ᵐ[μ] (g : Ω → ℝ) := Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨g, hg⟩
    let sC : SimpleFunc Ω ℂ := s.map Complex.ofReal
    have hsC_norm : eLpNorm sC 2 μ = eLpNorm (g : Ω → ℝ) 2 μ := by
      rw [← eLpNorm_congr_ae hs_ae]
      exact eLpNorm_congr_norm_ae sC.aestronglyMeasurable s.aestronglyMeasurable
        (.of_forall fun y ↦ by simp [sC])
    have hT_eq : eLpNorm (kernelIntegralCLM K g : Ω → ℝ) 2 μ =
        eLpNorm (complexKernelOp K sC) 2 μ := by
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
        (complexKernelOp K sC).aestronglyMeasurable ?_
      filter_upwards [coeFn_kernelIntegralCLM K g, coeFn_complexKernelOp K sC] with x hx1 hx2
      rw [hx1, hx2]
      obtain ⟨C, hC⟩ := K.exists_bound
      have hint_g : Integrable (fun y ↦ K x y * g y) μ :=
        memLp_one_iff_integrable.1 <|
          (MemLp.of_bound (p := 2) (K.measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            C (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC x y)).mul (Lp.memLp g)
      have hint_eq : ∫ y, (K x y : ℂ) * sC y ∂μ = ((∫ y, K x y * g y ∂μ : ℝ) : ℂ) := by
        rw [← show ∫ y, ((K x y * g y : ℝ) : ℂ) ∂μ = ((∫ y, K x y * g y ∂μ : ℝ) : ℂ) by
          simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_g]
        exact integral_congr_ae (hs_ae.mono fun y hy ↦ by simp [sC, hy])
      rw [hint_eq, Complex.norm_real]
    have hbound_e : ‖kernelIntegralCLM K g‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (8 * cutNorm μ K)) * ‖g‖ₑ := by
      have h1 : ‖kernelIntegralCLM K g‖ₑ = eLpNorm (kernelIntegralCLM K g : Ω → ℝ) 2 μ := by
        rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      have h2 : ‖g‖ₑ = eLpNorm (g : Ω → ℝ) 2 μ := by
        rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      rw [h1, h2, hT_eq, ← hsC_norm]
      exact hinterp sC
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg g)),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm, ofReal_norm]
    exact hbound_e
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  have hclosed : IsClosed {u : Lp ℝ 2 μ |
      ‖kernelIntegralCLM K u‖ ≤ Real.sqrt (8 * cutNorm μ K) * ‖u‖} :=
    isClosed_le (continuous_norm.comp (kernelIntegralCLM K).continuous)
      (continuous_const.mul continuous_norm)
  exact closure_minimal (fun g hg ↦ hsimple g hg) hclosed
    (Lp.simpleFunc.dense (E := ℝ) (p := 2) (μ := μ) ENNReal.ofNat_ne_top f)

/-- **Cut-norm / operator-norm sandwich for graphons** (`lemma:relation-cut-op`):
$\|W\|_{\square} \le \|T_W\|_{L^2 \to L^2} \le \sqrt{8 \|W\|_{\square}}$. -/
theorem lemma_relation_cut_op [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    cutNorm μ W.toSymmKernel ≤ ‖kernelIntegralCLM W.toSymmKernel‖ ∧
      ‖kernelIntegralCLM W.toSymmKernel‖ ≤
        Real.sqrt (8 * cutNorm μ W.toSymmKernel) :=
  ⟨cutNorm_le_norm_kernelIntegralCLM W.toSymmKernel,
    norm_kernelIntegralCLM_le_sqrt_eight_mul_cutNorm W.toSymmKernel fun x y ↦ by
      rw [Graphon.coe_toSymmKernel]
      exact abs_le.2 ⟨by linarith [W.nonneg x y], W.le_one x y⟩⟩

/-- Operator-norm upper bound by the cut norm for the difference of two graphons. -/
theorem norm_kernelIntegralCLM_sub_graphon_le [IsProbabilityMeasure μ] (W W' : Graphon Ω μ) :
    ‖kernelIntegralCLM (W.toSymmKernel - W'.toSymmKernel)‖ ≤
      Real.sqrt (8 * cutNorm μ (W.toSymmKernel - W'.toSymmKernel)) :=
  norm_kernelIntegralCLM_le_sqrt_eight_mul_cutNorm (W.toSymmKernel - W'.toSymmKernel) fun x y ↦ by
    rw [SymmKernel.coe_sub, Pi.sub_apply, Pi.sub_apply, Graphon.coe_toSymmKernel,
      Graphon.coe_toSymmKernel]
    exact abs_le.2 ⟨by linarith [W.nonneg x y, W'.le_one x y],
      by linarith [W.le_one x y, W'.nonneg x y]⟩

end CutNormUpper

/-! ### Rayleigh largest-eigenvalue continuity -/

section RayleighContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem kernelLargestEigenvalue_sub_le [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    kernelLargestEigenvalue K - kernelLargestEigenvalue L ≤ ‖kernelIntegralCLM (K - L)‖ := by
  rcases subsingleton_or_nontrivial (Lp ℝ 2 μ) with hsub | hnt
  · have hemp : ∀ M : SymmKernel Ω μ,
        {r : ℝ | ∃ f : Lp ℝ 2 μ, ‖f‖ = 1 ∧ r = ⟪f, kernelIntegralCLM M f⟫_ℝ} = ∅ := fun M ↦ by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro f hf; simp [Subsingleton.elim f 0] at hf
    rw [kernelLargestEigenvalue_def, kernelLargestEigenvalue_def, hemp K, hemp L,
      Real.sSup_empty, sub_self]
    exact norm_nonneg _
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Lp ℝ 2 μ)
    let u₀ : Lp ℝ 2 μ := ‖v₀‖⁻¹ • v₀
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
    rw [sub_le_iff_le_add', kernelLargestEigenvalue_def]
    refine csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_
    rintro r ⟨f, hf, rfl⟩
    have hsplit : kernelIntegralCLM K f = kernelIntegralCLM L f + kernelIntegralCLM (K - L) f := by
      have h : kernelIntegralCLM K = kernelIntegralCLM L + kernelIntegralCLM (K - L) := by
        rw [kernelIntegralCLM_sub]; abel
      rw [h, add_apply]
    rw [hsplit, inner_add_right]
    have hL : ⟪f, kernelIntegralCLM L f⟫_ℝ ≤ kernelLargestEigenvalue L := by
      have := inner_kernelIntegralCLM_le_largestEigenvalue_mul_norm_sq L f
      rwa [hf, one_pow, mul_one] at this
    have hD : ⟪f, kernelIntegralCLM (K - L) f⟫_ℝ ≤ ‖kernelIntegralCLM (K - L)‖ := by
      have h1 := le_abs_self ⟪f, kernelIntegralCLM (K - L) f⟫_ℝ
      have h2 := norm_inner_le_norm (𝕜 := ℝ) f (kernelIntegralCLM (K - L) f)
      have h3 := (kernelIntegralCLM (K - L)).le_opNorm f
      rw [Real.norm_eq_abs, hf, one_mul] at h2
      rw [hf, mul_one] at h3
      linarith
    linarith

/-- Continuity of the Rayleigh largest eigenvalue in $L^2$ operator norm:
$|\lambda_{\max}(T_K) - \lambda_{\max}(T_L)| \le \|T_{K - L}\|$. -/
theorem abs_kernelLargestEigenvalue_sub_le [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    |kernelLargestEigenvalue K - kernelLargestEigenvalue L| ≤ ‖kernelIntegralCLM (K - L)‖ := by
  refine abs_sub_le_iff.2 ⟨kernelLargestEigenvalue_sub_le K L, ?_⟩
  have hrev : ‖kernelIntegralCLM (L - K)‖ = ‖kernelIntegralCLM (K - L)‖ := by
    rw [kernelIntegralCLM_sub, kernelIntegralCLM_sub, norm_sub_rev]
  rw [← hrev]
  exact kernelLargestEigenvalue_sub_le L K

/-- Cut-norm continuity of the largest eigenvalue of graphons. -/
theorem abs_kernelLargestEigenvalue_graphon_sub_le_sqrt_eight_mul_cutNorm [IsProbabilityMeasure μ]
    (W W' : Graphon Ω μ) :
    |kernelLargestEigenvalue W.toSymmKernel - kernelLargestEigenvalue W'.toSymmKernel| ≤
      Real.sqrt (8 * cutNorm μ (W.toSymmKernel - W'.toSymmKernel)) :=
  (abs_kernelLargestEigenvalue_sub_le W.toSymmKernel W'.toSymmKernel).trans
    (norm_kernelIntegralCLM_sub_graphon_le W W')

end RayleighContinuity

/-! ### Exact step-matrix spectral and operator-norm correspondence -/

section StepMatrixSpectrum

private abbrev cellSet (N : ℕ) [NeZero N] (i : Fin N) : Set unitInterval :=
  TauCeti.unitInterval.cellFin N ⁻¹' ({i} : Set (Fin N))

private theorem measurableSet_cellSet {N : ℕ} [NeZero N] (i : Fin N) :
    MeasurableSet (cellSet N i) :=
  TauCeti.unitInterval.measurable_cellFin (measurableSet_singleton i)

private theorem volume_real_cellSet {N : ℕ} [NeZero N] (i : Fin N) :
    (volume : Measure unitInterval).real (cellSet N i) = (N : ℝ)⁻¹ := by
  simpa using TauCeti.unitInterval.volume_real_preimage_cellFin (m := N) ({i} : Finset (Fin N))

private def cellBasis {N : ℕ} [NeZero N] (i : Fin N) : Lp ℝ 2 (volume : Measure unitInterval) :=
  Real.sqrt (N : ℝ) • indicatorConstLp 2 (measurableSet_cellSet i) (measure_ne_top _ _) (1 : ℝ)

private theorem coeFn_cellBasis {N : ℕ} [NeZero N] (i : Fin N) :
    (cellBasis i : unitInterval → ℝ) =ᵐ[volume]
      fun x ↦ Real.sqrt (N : ℝ) * (cellSet N i).indicator (1 : unitInterval → ℝ) x := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (N : ℝ))
      (indicatorConstLp 2 (measurableSet_cellSet i) (measure_ne_top _ _) (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_cellSet i)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x h1 h2
  dsimp only [cellBasis]
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  rfl

private theorem orthonormal_cellBasis {N : ℕ} [NeZero N] :
    Orthonormal ℝ (cellBasis (N := N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  have hae : (fun x : unitInterval ↦ ⟪cellBasis i x, cellBasis j x⟫_ℝ) =ᵐ[volume]
      fun x ↦ (N : ℝ) * ((cellSet N i).indicator (1 : unitInterval → ℝ) x *
        (cellSet N j).indicator (1 : unitInterval → ℝ) x) := by
    filter_upwards [coeFn_cellBasis i, coeFn_cellBasis j] with x hi hj
    rw [hi, hj, RCLike.inner_apply, RCLike.conj_to_real]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    calc Real.sqrt (N : ℝ) * (cellSet N j).indicator 1 x *
          (Real.sqrt (N : ℝ) * (cellSet N i).indicator 1 x)
        = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
            ((cellSet N i).indicator 1 x * (cellSet N j).indicator 1 x) := by ring
      _ = _ := by rw [hsq]
  rw [integral_congr_ae hae, integral_const_mul]
  by_cases hij : i = j
  · subst hij
    have hind : (fun x : unitInterval ↦
        (cellSet N i).indicator (1 : unitInterval → ℝ) x *
        (cellSet N i).indicator (1 : unitInterval → ℝ) x) =
        (cellSet N i).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ cellSet N i
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [hind, integral_indicator_const _ (measurableSet_cellSet i), smul_eq_mul, mul_one,
      volume_real_cellSet i, mul_inv_cancel₀ hNpos.ne', ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · have hzero : (fun x : unitInterval ↦
        (cellSet N i).indicator (1 : unitInterval → ℝ) x *
        (cellSet N j).indicator (1 : unitInterval → ℝ) x) = fun _ ↦ (0 : ℝ) := by
      ext x
      by_cases hx : x ∈ cellSet N i
      · have hxj : x ∉ cellSet N j := fun hmem ↦
          hij ((hx : TauCeti.unitInterval.cellFin N x = i).symm.trans hmem)
        rw [Set.indicator_of_notMem hxj, mul_zero]
      · rw [Set.indicator_of_notMem hx, zero_mul]
    rw [hzero, integral_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]

private def cellCoord {N : ℕ} [NeZero N] (f : Lp ℝ 2 (volume : Measure unitInterval)) :
    EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦ ⟪cellBasis i, f⟫_ℝ

private theorem cellCoord_apply {N : ℕ} [NeZero N] (f : Lp ℝ 2 (volume : Measure unitInterval))
    (i : Fin N) : (cellCoord (N := N) f).ofLp i = ⟪cellBasis i, f⟫_ℝ := rfl

private theorem norm_cellCoord_le {N : ℕ} [NeZero N] (f : Lp ℝ 2 (volume : Measure unitInterval)) :
    ‖cellCoord (N := N) f‖ ≤ ‖f‖ := by
  have hsq : ‖cellCoord (N := N) f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [cellCoord_apply, Real.norm_eq_abs, sq_abs] using
      (orthonormal_cellBasis (N := N)).sum_inner_products_le (s := Finset.univ) f
  exact le_of_sq_le_sq hsq (norm_nonneg f)

private theorem cellCoord_eq_sqrt_mul_setIntegral {N : ℕ} [NeZero N]
    (f : Lp ℝ 2 (volume : Measure unitInterval)) (i : Fin N) :
    (cellCoord (N := N) f).ofLp i =
      Real.sqrt (N : ℝ) * ∫ x in cellSet N i, f x ∂volume := by
  rw [cellCoord_apply, L2.inner_def, ← integral_indicator (measurableSet_cellSet i),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cellBasis i] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real]
  by_cases hxi : x ∈ cellSet N i
  · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem hxi, Pi.one_apply, mul_one, mul_comm]
  · rw [Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxi, mul_zero, mul_zero]

private theorem norm_sum_smul_cellBasis {N : ℕ} [NeZero N] (w : Fin N → ℝ) :
    ‖∑ i : Fin N, w i • cellBasis i‖ = ‖(EuclideanSpace.equiv (Fin N) ℝ).symm w‖ := by
  have hsq : ‖∑ i : Fin N, w i • cellBasis i‖ ^ 2 =
      ‖(EuclideanSpace.equiv (Fin N) ℝ).symm w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      orthonormal_iff_ite.1 (orthonormal_cellBasis (N := N))]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change w i * w i = ‖w i‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private theorem cellCoord_sum_smul_cellBasis {N : ℕ} [NeZero N] (v : EuclideanSpace ℝ (Fin N)) :
    cellCoord (∑ i : Fin N, v.ofLp i • cellBasis i) = v := by
  ext j
  rw [cellCoord_apply, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.1 (orthonormal_cellBasis (N := N))]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem kernelIntegralCLM_symmKernelOfSymmMatrix_eq {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (f : Lp ℝ 2 (volume : Measure unitInterval)) :
    kernelIntegralCLM (symmKernelOfSymmMatrix G hG) f =
      (N : ℝ)⁻¹ • ∑ i : Fin N, (G *ᵥ (cellCoord f).ofLp) i • cellBasis i := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine Lp.ext ?_
  have hsum_ae :
      ((∑ i : Fin N, (G *ᵥ (cellCoord f).ofLp) i • cellBasis i :
        Lp ℝ 2 (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
      fun x ↦ Real.sqrt (N : ℝ) * (G *ᵥ (cellCoord f).ofLp) (TauCeti.unitInterval.cellFin N x) := by
    have h1 : ∀ i : Fin N,
        (((G *ᵥ (cellCoord f).ofLp) i • cellBasis i :
          Lp ℝ 2 (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
        fun x ↦ (G *ᵥ (cellCoord f).ofLp) i *
          (Real.sqrt (N : ℝ) * (cellSet N i).indicator 1 x) := fun i ↦ by
      filter_upwards [Lp.coeFn_smul ((G *ᵥ (cellCoord f).ofLp) i) (cellBasis i),
        coeFn_cellBasis i] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun i : Fin N ↦ (G *ᵥ (cellCoord f).ofLp) i • cellBasis i),
      ae_all_iff.2 h1] with x hsum hi
    rw [hsum, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ hi i,
      Finset.sum_eq_single (TauCeti.unitInterval.cellFin N x)]
    · have hmem : x ∈ cellSet N (TauCeti.unitInterval.cellFin N x) := rfl
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, mul_comm]
    · intro b _ hb
      have hnot : x ∉ cellSet N b := fun hmem ↦ hb hmem.symm
      rw [Set.indicator_of_notMem hnot, mul_zero, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  filter_upwards [coeFn_kernelIntegralCLM (symmKernelOfSymmMatrix G hG) f,
    Lp.coeFn_smul (N : ℝ)⁻¹ (∑ i : Fin N, (G *ᵥ (cellCoord f).ofLp) i • cellBasis i),
    hsum_ae] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
  obtain ⟨C, hC⟩ := (symmKernelOfSymmMatrix G hG).exists_bound
  have hf_int : Integrable (fun y ↦ symmKernelOfSymmMatrix G hG x y * f y) volume :=
    memLp_one_iff_integrable.1 <|
      (MemLp.of_bound (p := 2) ((symmKernelOfSymmMatrix G hG).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC x y)).mul (Lp.memLp f)
  have huniv : (Set.univ : Set unitInterval) =
    ⋃ j ∈ (Finset.univ : Finset (Fin N)), cellSet N j := by
    ext y
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage,
      Set.mem_singleton_iff, true_iff]
    exact ⟨TauCeti.unitInterval.cellFin N y, trivial, rfl⟩
  rw [← setIntegral_univ, huniv,
    integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_cellSet j)
      (fun j _ k _ hjk ↦ Set.disjoint_left.2 fun y hyj hyk ↦
        hjk (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hyj.symm.trans hyk))
      (fun j _ ↦ hf_int.integrableOn)]
  have hterm : ∀ j : Fin N,
      ∫ y in cellSet N j, symmKernelOfSymmMatrix G hG x y * f y ∂volume =
      (N : ℝ)⁻¹ * (Real.sqrt (N : ℝ) *
        (G (TauCeti.unitInterval.cellFin N x) j * (cellCoord f).ofLp j)) := fun j ↦ by
    have hcongr : ∫ y in cellSet N j, symmKernelOfSymmMatrix G hG x y * f y ∂volume =
        ∫ y in cellSet N j, G (TauCeti.unitInterval.cellFin N x) j * f y ∂volume :=
      setIntegral_congr_fun (measurableSet_cellSet j) fun y hy ↦ by
        have hyj : TauCeti.unitInterval.cellFin N y = j := hy
        simp [hyj]
    rw [hcongr, integral_const_mul, cellCoord_eq_sqrt_mul_setIntegral f j]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    calc G (TauCeti.unitInterval.cellFin N x) j * ∫ y in cellSet N j, f y ∂volume
        = (N : ℝ)⁻¹ * ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
            (G (TauCeti.unitInterval.cellFin N x) j * ∫ y in cellSet N j, f y ∂volume)) := by
          rw [hsq, inv_mul_cancel_left₀ hNpos.ne']
      _ = _ := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Matrix.mulVec, dotProduct]

private theorem inner_kernelIntegralCLM_symmKernelOfSymmMatrix {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (f : Lp ℝ 2 (volume : Measure unitInterval)) :
    ⟪f, kernelIntegralCLM (symmKernelOfSymmMatrix G hG) f⟫_ℝ =
      (N : ℝ)⁻¹ * ((cellCoord f).ofLp ⬝ᵥ (G *ᵥ (cellCoord f).ofLp)) := by
  rw [kernelIntegralCLM_symmKernelOfSymmMatrix_eq G hG f, inner_smul_right, inner_sum]
  congr 1
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm, ← cellCoord_apply]
  ring

private theorem dotProduct_mulVec_le_eigenvalues₀_zero {N : ℕ} [NeZero N]
    {G : Matrix (Fin N) (Fin N) ℝ} (hH : G.IsHermitian) (x : EuclideanSpace ℝ (Fin N)) :
    x.ofLp ⬝ᵥ (G *ᵥ x.ofLp) ≤ hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖x‖ ^ 2 := by
  let b := hH.eigenvectorBasis
  have hinner : x.ofLp ⬝ᵥ (G *ᵥ x.ofLp) = ⟪G.toEuclideanLin x, x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm]
  have hexp : ⟪G.toEuclideanLin x, x⟫_ℝ =
      ∑ i : Fin N, hH.eigenvalues i * ‖b.repr x i‖ ^ 2 := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig : G.toEuclideanLin (b i) = hH.eigenvalues i • b i := by
      apply WithLp.ofLp_injective 2
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
        RCLike.real_smul_eq_coe_smul, b] using hH.mulVec_eigenvectorBasis i
    rw [map_smul, heig, inner_sum]
    simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      orthonormal_iff_ite.1 b.orthonormal]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← b.repr_apply_apply x i, Real.norm_eq_abs, sq_abs, sq]
    ring
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin N, ‖b.repr x i‖ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  rw [hinner, hexp, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hi : hH.eigenvalues i = hH.eigenvalues₀ (e.symm i) := by
    simpa [e] using hH.eigenvalues_apply_equivOfCardEq (e.symm i)
  rw [hi]
  exact hH.eigenvalues₀_antitone (Fin.zero_le _)

private theorem exists_unit_ortho_cellBasis (N : ℕ) [NeZero N] :
    ∃ w : Lp ℝ 2 (volume : Measure unitInterval),
      ‖w‖ = 1 ∧ ∀ i : Fin N, ⟪cellBasis i, w⟫_ℝ = 0 := by
  have : NeZero (N * 2) := ⟨by have := NeZero.ne N; omega⟩
  let k0 : Fin (N * 2) := ⟨0, by have := NeZero.pos N; omega⟩
  let k1 : Fin (N * 2) := ⟨1, by have := NeZero.pos N; omega⟩
  let w : Lp ℝ 2 (volume : Measure unitInterval) :=
    (Real.sqrt 2)⁻¹ • (cellBasis k0 - cellBasis k1)
  have horth := orthonormal_iff_ite.1 (orthonormal_cellBasis (N := N * 2))
  have hk01 : k0 ≠ k1 := by intro h; simp [k0, k1] at h
  have hinner_k : ∀ (i : Fin N) (k : Fin (N * 2)), (k : ℕ) < 2 →
      ⟪cellBasis i, cellBasis k⟫_ℝ =
        if i = 0 then Real.sqrt (N : ℝ) * Real.sqrt ((N * 2 : ℕ) : ℝ) * ((N * 2 : ℕ) : ℝ)⁻¹
        else 0 := by
    intro i k hk
    have hsub : cellSet (N * 2) k ⊆ cellSet N 0 := by
      intro x hx
      change TauCeti.unitInterval.cellFin N x = 0
      apply Fin.ext
      rw [TauCeti.unitInterval.coe_cellFin, Fin.val_zero,
        ← TauCeti.unitInterval.cellIdx_mul_div (m := N) (n := 2) two_pos x]
      have hxk : TauCeti.unitInterval.cellIdx (N * 2) x = (k : ℕ) := by
        rw [← TauCeti.unitInterval.coe_cellFin]; exact congrArg Fin.val hx
      omega
    rw [L2.inner_def]
    have hae : (fun x : unitInterval ↦ ⟪cellBasis i x, cellBasis k x⟫_ℝ) =ᵐ[volume]
        fun x ↦ (Real.sqrt (N : ℝ) * Real.sqrt ((N * 2 : ℕ) : ℝ)) *
          ((cellSet N i).indicator (1 : unitInterval → ℝ) x *
           (cellSet (N * 2) k).indicator (1 : unitInterval → ℝ) x) := by
      filter_upwards [coeFn_cellBasis i, coeFn_cellBasis k] with x hi' hk'
      rw [hi', hk', RCLike.inner_apply, RCLike.conj_to_real]; ring
    rw [integral_congr_ae hae, integral_const_mul]
    by_cases hi0 : i = 0
    · subst hi0
      have hprod : (fun x : unitInterval ↦
          (cellSet N 0).indicator (1 : unitInterval → ℝ) x *
          (cellSet (N * 2) k).indicator (1 : unitInterval → ℝ) x) =
          (cellSet (N * 2) k).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x
        by_cases hxk : x ∈ cellSet (N * 2) k
        · rw [Set.indicator_of_mem (hsub hxk), Set.indicator_of_mem hxk,
            Set.indicator_of_mem hxk, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hxk, Set.indicator_of_notMem hxk, mul_zero]
      rw [hprod, integral_indicator_const _ (measurableSet_cellSet k), smul_eq_mul, mul_one,
        volume_real_cellSet k, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · have hprod : (fun x : unitInterval ↦
          (cellSet N i).indicator (1 : unitInterval → ℝ) x *
          (cellSet (N * 2) k).indicator (1 : unitInterval → ℝ) x) = fun _ ↦ (0 : ℝ) := by
        ext x
        by_cases hxk : x ∈ cellSet (N * 2) k
        · have hxi : x ∉ cellSet N i := fun hmem ↦
            hi0 ((hmem : TauCeti.unitInterval.cellFin N x = i).symm.trans (hsub hxk))
          rw [Set.indicator_of_notMem hxi, zero_mul]
        · rw [Set.indicator_of_notMem hxk, mul_zero]
      rw [hprod, integral_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim]
  refine ⟨w, ?_, fun i ↦ ?_⟩
  · have hdiff_sq : ‖cellBasis k0 - cellBasis k1‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        horth k0 k0, horth k1 k1, horth k0 k1]
      simp [hk01]
      norm_num
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2)),
      show ‖cellBasis k0 - cellBasis k1‖ = Real.sqrt 2 by
        rw [← Real.sqrt_sq (norm_nonneg _), hdiff_sq],
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 two_pos)]
  · rw [inner_smul_right, inner_sub_right, hinner_k i k0 (by simp [k0]),
      hinner_k i k1 (by simp [k1]), sub_self, mul_zero]

/-- **Exact step-matrix operator-norm correspondence**:
for any $N \times N$ symmetric matrix $G$ ($N \ge 1$), the $L^2$ operator norm of its step kernel
on $[0, 1]$ equals $N^{-1} \|G\|_2$. -/
theorem norm_kernelIntegralCLM_symmKernelOfSymmMatrix {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) :
    ‖kernelIntegralCLM (symmKernelOfSymmMatrix G hG)‖ = (N : ℝ)⁻¹ * ‖G‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (inv_nonneg.2 hNpos.le) (norm_nonneg G)) fun f ↦ ?_
    rw [kernelIntegralCLM_symmKernelOfSymmMatrix_eq G hG f, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 hNpos.le), norm_sum_smul_cellBasis]
    calc (N : ℝ)⁻¹ * ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (G *ᵥ (cellCoord f).ofLp)‖
        ≤ (N : ℝ)⁻¹ * (‖G‖ * ‖cellCoord (N := N) f‖) :=
          mul_le_mul_of_nonneg_left (G.l2_opNorm_mulVec (cellCoord f)) (inv_nonneg.2 hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * (‖G‖ * ‖f‖) := by gcongr; exact norm_cellCoord_le (N := N) f
      _ = (N : ℝ)⁻¹ * ‖G‖ * ‖f‖ := by ring
  · obtain ⟨v, hv_norm, _, hv_att⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self G
    let fv : Lp ℝ 2 (volume : Measure unitInterval) := ∑ i : Fin N, v.ofLp i • cellBasis i
    have hfv_norm : ‖fv‖ = 1 := by rw [norm_sum_smul_cellBasis]; exact hv_norm
    have hTfv : ‖kernelIntegralCLM (symmKernelOfSymmMatrix G hG) fv‖ = (N : ℝ)⁻¹ * ‖G‖ := by
      rw [kernelIntegralCLM_symmKernelOfSymmMatrix_eq G hG fv, cellCoord_sum_smul_cellBasis,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNpos.le), norm_sum_smul_cellBasis]
      exact congrArg ((N : ℝ)⁻¹ * ·) hv_att
    have hle := (kernelIntegralCLM (symmKernelOfSymmMatrix G hG)).le_opNorm fv
    rwa [hTfv, hfv_norm, mul_one] at hle

/-- **Exact step-matrix Rayleigh largest eigenvalue**:
for any $N \times N$ symmetric matrix $G$ ($N \ge 1$), the Rayleigh supremum of its step kernel
on $L^2([0, 1])$ equals $\max(0, N^{-1} \lambda_{\max}(G))$. -/
theorem kernelLargestEigenvalue_symmKernelOfSymmMatrix_eq_max {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) :
    kernelLargestEigenvalue (symmKernelOfSymmMatrix G hG) =
      max 0 ((N : ℝ)⁻¹ * (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀
        ⟨0, Fintype.card_pos⟩) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set hH : G.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hG
  set lam : ℝ := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hupper : kernelLargestEigenvalue (symmKernelOfSymmMatrix G hG) ≤
      max 0 ((N : ℝ)⁻¹ * lam) := by
    rw [kernelLargestEigenvalue_def]
    obtain ⟨w, hw_norm, _⟩ := exists_unit_ortho_cellBasis N
    refine csSup_le ⟨_, w, hw_norm, rfl⟩ ?_
    rintro r ⟨f, hf, rfl⟩
    rw [inner_kernelIntegralCLM_symmKernelOfSymmMatrix G hG f]
    have hquad := dotProduct_mulVec_le_eigenvalues₀_zero hH (cellCoord f)
    have hnorm_le : ‖cellCoord (N := N) f‖ ^ 2 ≤ 1 := by
      have h1 := norm_cellCoord_le (N := N) f; rw [hf] at h1
      nlinarith [norm_nonneg (cellCoord (N := N) f)]
    calc (N : ℝ)⁻¹ * ((cellCoord f).ofLp ⬝ᵥ (G *ᵥ (cellCoord f).ofLp))
        ≤ (N : ℝ)⁻¹ * (lam * ‖cellCoord (N := N) f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (inv_nonneg.2 hNpos.le)
      _ = ((N : ℝ)⁻¹ * lam) * ‖cellCoord (N := N) f‖ ^ 2 := by ring
      _ ≤ max 0 ((N : ℝ)⁻¹ * lam) * ‖cellCoord (N := N) f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ ≤ max 0 ((N : ℝ)⁻¹ * lam) * 1 :=
          mul_le_mul_of_nonneg_left hnorm_le (le_max_left _ _)
      _ = max 0 ((N : ℝ)⁻¹ * lam) := mul_one _
  have hlower : max 0 ((N : ℝ)⁻¹ * lam) ≤
      kernelLargestEigenvalue (symmKernelOfSymmMatrix G hG) := by
    rw [kernelLargestEigenvalue_def]
    have hbdd : BddAbove {r : ℝ | ∃ f : Lp ℝ 2 (volume : Measure unitInterval),
        ‖f‖ = 1 ∧ r = ⟪f, kernelIntegralCLM (symmKernelOfSymmMatrix G hG) f⟫_ℝ} := by
      refine ⟨‖kernelIntegralCLM (symmKernelOfSymmMatrix G hG)‖, ?_⟩
      rintro r ⟨f, hf, rfl⟩
      have h1 := le_abs_self ⟪f, kernelIntegralCLM (symmKernelOfSymmMatrix G hG) f⟫_ℝ
      have h2 := norm_inner_le_norm (𝕜 := ℝ) f (kernelIntegralCLM (symmKernelOfSymmMatrix G hG) f)
      have h3 := (kernelIntegralCLM (symmKernelOfSymmMatrix G hG)).le_opNorm f
      rw [hf, mul_one] at h3; rw [Real.norm_eq_abs, hf, one_mul] at h2
      linarith
    refine max_le ?_ ?_
    · obtain ⟨w, hw_norm, hw_ortho⟩ := exists_unit_ortho_cellBasis N
      have hw_coord : cellCoord (N := N) w = 0 := by ext i; exact hw_ortho i
      have hinner0 : ⟪w, kernelIntegralCLM (symmKernelOfSymmMatrix G hG) w⟫_ℝ = 0 := by
        rw [inner_kernelIntegralCLM_symmKernelOfSymmMatrix G hG w, hw_coord]; simp
      exact hinner0 ▸ le_csSup hbdd ⟨w, hw_norm, rfl⟩
    · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
      let i : Fin N := e ⟨0, Fintype.card_pos⟩
      have hi : hH.eigenvalues i = lam := hH.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩
      let v : EuclideanSpace ℝ (Fin N) := hH.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
      have hv_eig : G *ᵥ v.ofLp = lam • v.ofLp := by
        simpa only [RCLike.real_smul_eq_coe_smul, hi, v] using hH.mulVec_eigenvectorBasis i
      let fv : Lp ℝ 2 (volume : Measure unitInterval) := ∑ j : Fin N, v.ofLp j • cellBasis j
      have hfv_norm : ‖fv‖ = 1 := by rw [norm_sum_smul_cellBasis]; exact hv_norm
      have hdot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have h := EuclideanSpace.norm_sq_eq v; rw [hv_norm, one_pow] at h
        rw [dotProduct]; simpa [sq] using h.symm
      have hinner_v : ⟪fv, kernelIntegralCLM (symmKernelOfSymmMatrix G hG) fv⟫_ℝ =
          (N : ℝ)⁻¹ * lam := by
        rw [inner_kernelIntegralCLM_symmKernelOfSymmMatrix G hG fv, cellCoord_sum_smul_cellBasis,
          hv_eig, dotProduct_smul, smul_eq_mul, hdot, mul_one]
      exact hinner_v ▸ le_csSup hbdd ⟨fv, hfv_norm, rfl⟩
  exact le_antisymm hupper hlower

/-- Upper bound on the Rayleigh largest eigenvalue of a step-matrix kernel. -/
theorem kernelLargestEigenvalue_symmKernelOfSymmMatrix_le {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) :
    kernelLargestEigenvalue (symmKernelOfSymmMatrix G hG) ≤
      max 0 ((N : ℝ)⁻¹ * (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀
        ⟨0, Fintype.card_pos⟩) :=
  (kernelLargestEigenvalue_symmKernelOfSymmMatrix_eq_max G hG).le

/-- For an entrywise nonnegative $N \times N$ symmetric matrix $G$ ($N \ge 1$), the Rayleigh
largest eigenvalue of its step kernel equals $N^{-1} \lambda_{\max}(G)$. -/
theorem kernelLargestEigenvalue_symmKernelOfSymmMatrix_of_nonneg {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (hG_nn : ∀ i j, 0 ≤ G i j) :
    kernelLargestEigenvalue (symmKernelOfSymmMatrix G hG) =
      (N : ℝ)⁻¹ * (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set hH : G.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hG
  have hlam_nn : 0 ≤ hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    let u : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm fun _ ↦ 1
    have hu_ofLp : u.ofLp = fun _ ↦ (1 : ℝ) := rfl
    have hquad := dotProduct_mulVec_le_eigenvalues₀_zero hH u
    have hu_norm_sq : ‖u‖ ^ 2 = (N : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [u]
    have hGu_nn : 0 ≤ u.ofLp ⬝ᵥ (G *ᵥ u.ofLp) := by
      rw [hu_ofLp]; simp only [dotProduct, Matrix.mulVec, one_mul, mul_one]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hG_nn i j
    rw [hu_norm_sq] at hquad
    exact nonneg_of_mul_nonneg_left (hGu_nn.trans hquad) hNpos
  rw [kernelLargestEigenvalue_symmKernelOfSymmMatrix_eq_max G hG,
    max_eq_right (mul_nonneg (inv_nonneg.2 hNpos.le) hlam_nn)]

/-- Exact operator norm of the step graphon induced by a symmetric $[0, 1]$-valued matrix. -/
theorem norm_kernelIntegralCLM_graphonOfSymmMatrix {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) :
    ‖kernelIntegralCLM (graphonOfSymmMatrix G hG h01).toSymmKernel‖ = (N : ℝ)⁻¹ * ‖G‖ := by
  rw [toSymmKernel_graphonOfSymmMatrix]
  exact norm_kernelIntegralCLM_symmKernelOfSymmMatrix G hG

/-- Exact Rayleigh largest eigenvalue of the step graphon induced by a symmetric $[0, 1]$-valued
matrix. -/
theorem kernelLargestEigenvalue_graphonOfSymmMatrix {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) :
    kernelLargestEigenvalue (graphonOfSymmMatrix G hG h01).toSymmKernel =
      (N : ℝ)⁻¹ * (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  rw [toSymmKernel_graphonOfSymmMatrix]
  exact kernelLargestEigenvalue_symmKernelOfSymmMatrix_of_nonneg G hG fun i j ↦ (h01 i j).1

end StepMatrixSpectrum

end Papers.arxiv_2507_00561
