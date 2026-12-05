module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2510_16208.MartingaleBounds

import PaperLib.Optimization.Conic.HyperplaneRounding
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Fubini–Jensen Vector-Matrix Martingale Concentration

Matrix-weighted conditionally sub-Gaussian martingale norm concentration
(`vector_martingale_norm_bound`) for `arXiv:2510.16208v1`, proved by lifting the squared norm
via an independent standard Gaussian vector, swapping integrals against `condExpKernel`,
orthogonal diagonalization, and the 1D tilted Gaussian integral supermartingale argument.

## Main declarations

* `Papers.arxiv_2510_16208.vector_martingale_norm_bound`

## Source correspondence

* `supplement.tex`: Vector-matrix martingale norm concentration
  bound used in Section 2 (`thm:sysID`, Claims 1–3).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Real Topology

namespace Papers.arxiv_2510_16208

private lemma map_eval_stdGaussianPi {ι : Type*} [Fintype ι] (i : ι) :
    (Optimization.stdGaussianPi ι).map (Function.eval i) = gaussianReal 0 1 := by
  classical
  rw [Optimization.stdGaussianPi_def, Measure.pi_map_eval]; simp

private lemma iIndepFun_coord_stdGaussianPi {ι : Type*} [Fintype ι] :
    iIndepFun (fun (i : ι) (g : ι → ℝ) ↦ g i) (Optimization.stdGaussianPi ι) := by
  rw [Optimization.stdGaussianPi_def]
  simpa using ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
    (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)

private lemma hasGaussianLaw_id_stdGaussianPi {ι : Type*} [Fintype ι] :
    HasGaussianLaw (fun g : ι → ℝ ↦ g) (Optimization.stdGaussianPi ι) :=
  (iIndepFun_coord_stdGaussianPi (ι := ι)).hasGaussianLaw fun i ↦
    HasLaw.hasGaussianLaw ⟨(measurable_pi_apply i).aemeasurable, map_eval_stdGaussianPi i⟩

private lemma memLp_two_coord_stdGaussianPi {ι : Type*} [Fintype ι] (i : ι) :
    MemLp (fun g : ι → ℝ ↦ g i) 2 (Optimization.stdGaussianPi ι) :=
  ((hasGaussianLaw_id_stdGaussianPi (ι := ι)).map_fun
    (ContinuousLinearMap.proj i)).memLp_two

private lemma covariance_coord_stdGaussianPi {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    cov[fun g : ι → ℝ ↦ g i, fun g : ι → ℝ ↦ g j; Optimization.stdGaussianPi ι] =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hc := covariance_self (μ := Optimization.stdGaussianPi ι)
      (measurable_pi_apply i).aemeasurable
    have hv := variance_id_map (μ := Optimization.stdGaussianPi ι)
      (measurable_pi_apply i).aemeasurable
    rw [map_eval_stdGaussianPi i, ProbabilityTheory.variance_id_gaussianReal,
      NNReal.coe_one] at hv
    exact hc.trans hv.symm
  · simp only [hij, ↓reduceIte]
    exact ((iIndepFun_coord_stdGaussianPi (ι := ι)).indepFun hij).covariance_eq_zero
      (memLp_two_coord_stdGaussianPi i) (memLp_two_coord_stdGaussianPi j)

private lemma covariance_dotProduct_stdGaussianPi {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    cov[fun g : ι → ℝ ↦ dotProduct u g, fun g : ι → ℝ ↦ dotProduct v g;
      Optimization.stdGaussianPi ι] = dotProduct u v := by
  classical
  simp only [dotProduct]
  rw [covariance_fun_sum_fun_sum
    (fun i ↦ (memLp_two_coord_stdGaussianPi i).const_mul (u i))
    (fun j ↦ (memLp_two_coord_stdGaussianPi j).const_mul (v j))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, covariance_coord_stdGaussianPi]
  simp [mul_ite, mul_zero, Finset.sum_ite_eq]

private lemma stdGaussianPi_map_transpose_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) :
    (Optimization.stdGaussianPi ι).map (fun g ↦ Uᵀ *ᵥ g) = Optimization.stdGaussianPi ι := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Uᵀ)
  have hgauss : HasGaussianLaw (fun g ↦ Uᵀ *ᵥ g) (Optimization.stdGaussianPi ι) := by
    change HasGaussianLaw (fun g ↦ L g) (Optimization.stdGaussianPi ι)
    exact (hasGaussianLaw_id_stdGaussianPi (ι := ι)).map_fun L
  have hcov : ∀ i j : ι, i ≠ j →
      cov[fun g ↦ (Uᵀ *ᵥ g) i, fun g ↦ (Uᵀ *ᵥ g) j; Optimization.stdGaussianPi ι] = 0 := by
    intro i j hij
    have heq : ∀ k : ι, (fun g : ι → ℝ ↦ (Uᵀ *ᵥ g) k) = fun g ↦ dotProduct (Uᵀ k) g := fun _ ↦ rfl
    rw [heq i, heq j, covariance_dotProduct_stdGaussianPi]
    have hmul : dotProduct (Uᵀ i) (Uᵀ j) = (Uᵀ * U) i j := by
      simp [dotProduct, Matrix.mul_apply]
    rw [hmul, hU, Matrix.one_apply_ne hij]
  have hindep : iIndepFun (fun i g ↦ (Uᵀ *ᵥ g) i) (Optimization.stdGaussianPi ι) :=
    hgauss.iIndepFun_of_covariance_eq_zero hcov
  have hmeas : ∀ i : ι, AEMeasurable (fun g : ι → ℝ ↦ (Uᵀ *ᵥ g) i) (Optimization.stdGaussianPi ι) :=
    fun i ↦ ((ContinuousLinearMap.proj i).comp L).continuous.measurable.aemeasurable
  rw [show (fun g ↦ Uᵀ *ᵥ g) = (fun g i ↦ (Uᵀ *ᵥ g) i) from rfl,
    (iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hindep, Optimization.stdGaussianPi_def]
  congr 1; funext i
  have hunit : dotProduct (Uᵀ i) (Uᵀ i) = 1 := by
    have hmul : dotProduct (Uᵀ i) (Uᵀ i) = (Uᵀ * U) i i := by
      simp [dotProduct, Matrix.mul_apply]
    rw [hmul, hU, Matrix.one_apply_eq]
  rw [← Optimization.stdGaussianPi_def]
  exact Optimization.stdGaussianPi_map_dotProduct hunit

private lemma lintegral_exp_quad_gaussianReal (a : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x + t * x ^ 2)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((1 - 2 * t) ^ (-(1 / 2 : ℝ)) * Real.exp (a ^ 2 / (2 * (1 - 2 * t)))) := by
  let s : ℝ := 1 - 2 * t
  have hs_pos : 0 < s := by dsimp [s]; linarith
  let v : ℝ≥0 := ⟨s⁻¹, inv_nonneg.mpr hs_pos.le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (inv_ne_zero hs_pos.ne')
  let m₀ : ℝ := a / s
  let C : ℝ := s ^ (-(1 / 2 : ℝ)) * Real.exp (a ^ 2 / (2 * s))
  have hC_nonneg : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hs_pos.le _) (Real.exp_pos _).le
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1)
      (g := fun x ↦ ENNReal.ofReal (Real.exp (a * x + t * x ^ 2)))
      (Measurable.ennreal_ofReal (Real.measurable_exp.comp (by fun_prop)))]
  have hmatch : ∀ x : ℝ,
      gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (a * x + t * x ^ 2)) =
        ENNReal.ofReal C * ENNReal.ofReal (gaussianPDFReal m₀ v x) := fun x ↦ by
    rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
      ← ENNReal.ofReal_mul hC_nonneg]
    congr 1
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, C, m₀, v]
    have hsqrt_inv : s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi * s⁻¹))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv,
        mul_comm (Real.sqrt (2 * Real.pi))⁻¹, ← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne', one_mul]
    have hexp : -(x ^ 2) / 2 + (a * x + t * x ^ 2) =
        a ^ 2 / (2 * s) + -(x - a / s) ^ 2 / (2 * s⁻¹) := by
      have hs_eq : s = 1 - 2 * t := rfl
      field_simp [hs_pos.ne']
      linarith [show s * x ^ 2 = (1 - 2 * t) * x ^ 2 by rw [hs_eq]]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (a * x + t * x ^ 2)
        = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2 + (a * x + t * x ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi * s⁻¹))⁻¹ *
            (Real.exp (a ^ 2 / (2 * s)) * Real.exp (-(x - a / s) ^ 2 / (2 * s⁻¹))) := by
          rw [hsqrt_inv, hexp, Real.exp_add]
      _ = s ^ (-(1 / 2 : ℝ)) * Real.exp (a ^ 2 / (2 * s)) *
            ((Real.sqrt (2 * Real.pi * s⁻¹))⁻¹ * Real.exp (-(x - a / s) ^ 2 / (2 * s⁻¹))) := by
          ring
  simp_rw [Pi.mul_apply, hmatch, lintegral_const_mul _
    (Measurable.ennreal_ofReal (measurable_gaussianPDFReal m₀ v)),
    lintegral_gaussianPDFReal_eq_one m₀ hv, mul_one]
  rfl

private lemma norm_toLp_two_sq_eq {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = dotProduct u u := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [dotProduct, sq]

private lemma lintegral_exp_dotProduct_stdGaussianPi {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp (dotProduct u g)) ∂(Optimization.stdGaussianPi ι) =
      ENNReal.ofReal (Real.exp (‖WithLp.toLp 2 u‖ ^ 2 / 2)) := by
  let X : ι → (ι → ℝ) → ℝ≥0∞ := fun i g ↦ ENNReal.ofReal (Real.exp (u i * g i))
  have hindep : iIndepFun X (Optimization.stdGaussianPi ι) :=
    (iIndepFun_coord_stdGaussianPi (ι := ι)).comp
      (fun i x ↦ ENNReal.ofReal (Real.exp (u i * x)))
      fun i ↦ Measurable.ennreal_ofReal
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hX_meas : ∀ i : ι, Measurable (X i) := fun i ↦
    Measurable.ennreal_ofReal
      (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i)))
  have hprod_fn : ∀ g : ι → ℝ, ENNReal.ofReal (Real.exp (dotProduct u g)) = ∏ i : ι, X i g :=
    fun g ↦ by
      simp only [dotProduct, Real.exp_sum, X]
      exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le
  simp_rw [hprod_fn]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hindep hX_meas]
  have hfac : ∀ i : ι,
      ∫⁻ g, X i g ∂(Optimization.stdGaussianPi ι) =
        ENNReal.ofReal (Real.exp (u i ^ 2 / 2)) := fun i ↦ by
    have hmap : ∫⁻ g, X i g ∂(Optimization.stdGaussianPi ι) =
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (u i * x + 0 * x ^ 2)) ∂(gaussianReal 0 1) := by
      let φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (u i * x))
      have hφ : Measurable φ := Measurable.ennreal_ofReal
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))
      change ∫⁻ g, φ (Function.eval i g) ∂(Optimization.stdGaussianPi ι) = _
      rw [← lintegral_map hφ (measurable_pi_apply i), map_eval_stdGaussianPi i]
      simp [φ]
    rw [hmap, lintegral_exp_quad_gaussianReal (u i) (by norm_num)]
    simp
  simp_rw [hfac, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
    norm_toLp_two_sq_eq, dotProduct, Finset.sum_div]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma one_sub_two_mul_rpow_neg_half_le {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    (1 - 2 * t) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (2 * Real.log 2 * t) := by
  have hs_pos : 0 < 1 - 2 * t := by linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (show 0 ≤ 1 - 4 * t by linarith) (show 0 ≤ 4 * t by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have hlin : (1 - 4 * t) + 4 * t * (2 : ℝ)⁻¹ = 1 - 2 * t := by ring
  rw [hlin] at hconv
  have hlog : 4 * t * (-Real.log 2) ≤ Real.log (1 - 2 * t) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hconv)
  rw [Real.rpow_def_of_pos hs_pos]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma matrixFrobNorm_eq_zero_of_le_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : A.matrixFrobNorm ≤ 0) : A = 0 := by
  have hsq : A.matrixFrobNorm ^ 2 ≤ 0 := by
    have h0 := le_antisymm hA (Matrix.matrixFrobNorm_nonneg A)
    simp [h0]
  rw [Matrix.matrixFrobNorm_sq_real] at hsq
  ext i j
  have hij : A i j ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun b _ ↦ sq_nonneg (A i b)) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b))
        (Finset.mem_univ i)).trans hsq)
  exact sq_eq_zero_iff.mp (le_antisymm hij (sq_nonneg _))

private lemma trace_self_mul_transpose_eq_frob_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : (A * Aᵀ).trace = A.matrixFrobNorm ^ 2 := by
  rw [Matrix.trace, Matrix.matrixFrobNorm_sq_real]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]

private lemma measurable_sum_mulVec {Ω ι κ : Type*} [Fintype κ] (m : MeasurableSpace Ω)
    {s : Finset ℕ} {M : ℕ → Ω → Matrix ι κ ℝ} {η : ℕ → Ω → κ → ℝ}
    (hM : ∀ j ∈ s, @Measurable Ω (Matrix ι κ ℝ) m _ (M j))
    (hη : ∀ j ∈ s, @Measurable Ω (κ → ℝ) m _ (η j)) :
    @Measurable Ω (ι → ℝ) m _ (fun ω ↦ ∑ j ∈ s, (M j ω).mulVec (η j ω)) := by
  let _ : MeasurableSpace Ω := m
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Finset.sum_apply]
  refine Finset.measurable_sum s fun j hj ↦ ?_
  change Measurable (fun ω ↦ ∑ c : κ, M j ω i c * η j ω c)
  exact Finset.measurable_sum Finset.univ fun c _ ↦
    ((hM j hj).eval_matrix (i := i) (j := c)).mul ((measurable_pi_apply c).comp (hη j hj))

private lemma ae_trim_condExpKernel_matrix_eq {Ω ι κ : Type*} [Finite ι] [Finite κ]
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {M : Ω → Matrix ι κ ℝ} (hM : Measurable[m] M) :
    ∀ᵐ ω' ∂(μ.trim hm), ∀ᵐ ω ∂(condExpKernel μ m ω'), M ω' = M ω := by
  have hentry : ∀ p : ι × κ, ∀ᵐ ω' ∂(μ.trim hm),
      ∀ᵐ ω ∂(condExpKernel μ m ω'), M ω' p.1 p.2 = M ω p.1 p.2 := fun p ↦ by
    have hMp : Measurable[m] (fun ω ↦ M ω p.1 p.2) := by
      let _ : MeasurableSpace Ω := m
      exact hM.eval_matrix (i := p.1) (j := p.2)
    exact ae_trim_condExpKernel_eq_of_measurable hm hMp
  filter_upwards [ae_all_iff.mpr hentry] with ω' hω'
  filter_upwards [ae_all_iff.mpr hω'] with ω hω
  ext i j; exact hω (i, j)

/-- Gaussian Fubini–Jensen concentration inequality for matrix-weighted conditionally sub-Gaussian
martingale sums `∑ k < m, M_k η_k`: with probability at least `1 - δ`,
`‖∑ k, M_k η_k‖₂ ≤ 2 σ B √(m log(2 / δ))` whenever `‖M_k‖_F ≤ B` a.s. and `η_k` is conditionally
`σ^2`-sub-Gaussian given `ℱ_k`. -/
theorem vector_martingale_norm_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {m : ℕ} (ℱ : Filtration ℕ mΩ)
    {M : ℕ → Ω → Matrix ι κ ℝ} {η : ℕ → Ω → κ → ℝ}
    (hM_meas : ∀ k ∈ Finset.range m, Measurable[ℱ k] (M k))
    (hη_meas : ∀ k ∈ Finset.range m, Measurable[ℱ (k + 1)] (η k))
    {σ B : ℝ} (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hη_subg : ∀ k ∈ Finset.range m, ∀ v : κ → ℝ, ‖WithLp.toLp 2 v‖ = 1 →
      HasCondSubgaussianMGF (ℱ k) (ℱ.le k)
        (fun ω ↦ dotProduct v (η k ω)) (Real.toNNReal (σ ^ 2)) μ)
    (hM_bdd : ∀ k ∈ Finset.range m, ∀ᵐ ω ∂μ, (M k ω).matrixFrobNorm ≤ B)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ μ.real {ω | ‖WithLp.toLp 2 (∑ k ∈ Finset.range m, (M k ω).mulVec (η k ω))‖ ≤
      2 * σ * B * Real.sqrt ((m : ℝ) * Real.log (2 / δ))} := by
  classical
  let S_raw : Ω → ι → ℝ := fun ω ↦ ∑ k ∈ Finset.range m, (M k ω).mulVec (η k ω)
  have hS_meas : Measurable[mΩ] S_raw := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [S_raw, Finset.sum_apply]
    refine Finset.measurable_sum (Finset.range m) fun k hk ↦ ?_
    have hM_mΩ := (hM_meas k hk).mono (ℱ.le k) le_rfl
    have hη_mΩ := (hη_meas k hk).mono (ℱ.le (k + 1)) le_rfl
    change Measurable[mΩ] (fun x ↦ ∑ j : κ, M k x i j * η k x j)
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (hM_mΩ.eval_matrix (i := i) (j := j)).mul ((measurable_pi_apply j).comp hη_mΩ)
  let ε : ℝ := 2 * σ * B * Real.sqrt ((m : ℝ) * Real.log (2 / δ))
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
  have hε_nonneg : 0 ≤ ε := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  let M' : ℕ → Ω → Matrix ι κ ℝ := fun k ω ↦
    if (M k ω).matrixFrobNorm ≤ B then M k ω else 0
  have hM'_meas : ∀ k ∈ Finset.range m, Measurable[ℱ k] (M' k) := fun k hk ↦ by
    have hfrob : Measurable[ℱ k] (fun ω ↦ (M k ω).matrixFrobNorm) := by
      have hcont : Continuous (fun A : Matrix ι κ ℝ ↦ A.matrixFrobNorm) := by
        have hsq : (fun A : Matrix ι κ ℝ ↦ A.matrixFrobNorm) =
            fun A ↦ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
          ext A; rw [← Matrix.matrixFrobNorm_sq_real, Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg A)]
        rw [hsq]
        exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦ (continuous_id.matrix_elem i j).pow 2)
      exact hcont.measurable.comp (hM_meas k hk)
    exact Measurable.ite (hfrob measurableSet_Iic) (hM_meas k hk) measurable_const
  have hM'_bdd : ∀ k ω, (M' k ω).matrixFrobNorm ≤ B := fun k ω ↦ by
    dsimp [M']; split_ifs with h
    · exact h
    · rw [Matrix.matrixFrobNorm_zero]; exact hB
  have hM'_ae : ∀ k ∈ Finset.range m, M' k =ᵐ[μ] M k := fun k hk ↦ by
    filter_upwards [hM_bdd k hk] with ω hω
    simp [M', hω]
  let S : ℕ → Ω → ι → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, (M' j ω).mulVec (η j ω)
  have hSm_ae : S m =ᵐ[μ] S_raw := by
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range m, M' k ω = M k ω :=
      (ae_ball_iff (Finset.range m).countable_toSet).mpr hM'_ae
    filter_upwards [hall] with ω hω
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hω k hk]
  by_cases hdeg : m = 0 ∨ IsEmpty ι ∨ IsEmpty κ ∨ σ = 0 ∨ B = 0
  · have hS0 : S_raw =ᵐ[μ] 0 := by
      rcases hdeg with rfl | hι | hκ | rfl | rfl
      · exact ae_of_all _ fun ω ↦ by simp [S_raw]
      · exact ae_of_all _ fun ω ↦ by ext i; exact (hι.false i).elim
      · exact ae_of_all _ fun ω ↦ by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          ext i; simp [Matrix.mulVec, dotProduct]
      · have hη0 : ∀ k ∈ Finset.range m, η k =ᵐ[μ] 0 := fun k hk ↦ by
          have h0 : ∀ v : κ → ℝ, ‖WithLp.toLp 2 v‖ = 1 →
              HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (fun ω ↦ dotProduct v (η k ω)) 0 μ :=
            fun v hv ↦ by simpa using hη_subg k hk v hv
          exact ae_eq_zero_of_hasCondSubgaussianMGF_zero (ℱ.le k) h0
        have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range m, η k ω = 0 :=
          (ae_ball_iff (Finset.range m).countable_toSet).mpr hη0
        filter_upwards [hall] with ω hω
        exact Finset.sum_eq_zero fun k hk ↦ by simp [hω k hk]
      · filter_upwards [hSm_ae] with ω hω
        rw [← hω]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [matrixFrobNorm_eq_zero_of_le_zero (hM'_bdd k ω), Matrix.zero_mulVec]
    have hset : μ.real {ω | ‖WithLp.toLp 2 (S_raw ω)‖ ≤ ε} = 1 := by
      have huniv : μ.real {ω | ‖WithLp.toLp 2 (S_raw ω)‖ ≤ ε} = μ.real (Set.univ : Set Ω) :=
        measureReal_congr (hS0.mono fun ω hω ↦ by simp [hω, hε_nonneg])
      rw [huniv, probReal_univ]
    change 1 - δ ≤ μ.real {ω | ‖WithLp.toLp 2 (S_raw ω)‖ ≤ ε}
    linarith [hδ.1]
  push Not at hdeg
  rcases hdeg with ⟨hm_ne, hι_ne, hκ_ne, hσ_ne, hB_ne⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ hσ_ne.symm
  have hB_pos : 0 < B := lt_of_le_of_ne hB hB_ne.symm
  let α (k : ℕ) : ℝ := 1 / (2 * σ ^ 2 * B ^ 2 * ((m : ℝ) + (k : ℝ)))
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by
    dsimp [α]; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos; positivity
  have hS_meas_filt : ∀ k ≤ m, Measurable[ℱ k] (S k) := fun k hk ↦
    measurable_sum_mulVec (ℱ k)
      (fun j hj ↦
        have hjk : j < k := Finset.mem_range.mp hj
        (hM'_meas j (Finset.mem_range.mpr (lt_of_lt_of_le hjk hk))).mono
          (ℱ.mono hjk.le) le_rfl)
      (fun j hj ↦
        have hjk : j < k := Finset.mem_range.mp hj
        (hη_meas j (Finset.mem_range.mpr (lt_of_lt_of_le hjk hk))).mono
          (ℱ.mono (Nat.succ_le_of_lt hjk)) le_rfl)
  have hmgf_ind : ∀ k ≤ m,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (α k * ‖WithLp.toLp 2 (S k ω)‖ ^ 2)) ∂μ ≤
        ENNReal.ofReal (Real.exp (Real.log 2 *
          ∑ j ∈ Finset.range k, 1 / ((m : ℝ) + (j : ℝ) + 1))) := by
    intro k hk
    induction k with
    | zero =>
      simp [S, lintegral_const, measure_univ]
    | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have hk_mem : k ∈ Finset.range m := Finset.mem_range.mpr hk
      have ihk := ih hk_le
      let α₁ : ℝ := α (k + 1)
      have hα₁_pos : 0 < α₁ := hα_pos (k + 1)
      let f : Ω → ℝ≥0∞ := fun ω ↦
        ENNReal.ofReal (Real.exp (α₁ * ‖WithLp.toLp 2 (S (k + 1) ω)‖ ^ 2))
      have hf_meas : Measurable[mΩ] f := by
        have hS1 := (hS_meas_filt (k + 1) hk).mono (ℱ.le (k + 1)) le_rfl
        have hnorm : Measurable[mΩ] (fun ω ↦ ‖WithLp.toLp 2 (S (k + 1) ω)‖) :=
          (continuous_norm.comp
            (PiLp.continuous_toLp (p := 2) (β := fun _ ↦ ℝ))).measurable.comp hS1
        exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
          (measurable_const.mul (hnorm.pow_const 2)))
      have hdisint : ∫⁻ ω, f ω ∂μ =
          ∫⁻ ω', ∫⁻ ω, f ω ∂(condExpKernel μ (ℱ k) ω') ∂(μ.trim (ℱ.le k)) := by
        conv_lhs => rw [← condExpKernel_comp_trim (μ := μ) (ℱ.le k)]
        exact Measure.lintegral_bind (condExpKernel μ (ℱ k)).aemeasurable
          (by simpa only [condExpKernel_comp_trim (μ := μ) (ℱ.le k)] using hf_meas.aemeasurable)
      have hpoint_kernel : ∀ᵐ ω' ∂(μ.trim (ℱ.le k)),
          ∫⁻ ω, f ω ∂(condExpKernel μ (ℱ k) ω') ≤
            ENNReal.ofReal (Real.exp (Real.log 2 / ((m : ℝ) + (k : ℝ) + 1))) *
              ENNReal.ofReal (Real.exp (α k * ‖WithLp.toLp 2 (S k ω')‖ ^ 2)) := by
        have hη_mΩ : Measurable[mΩ] (η k) := (hη_meas k hk_mem).mono (ℱ.le (k + 1)) le_rfl
        filter_upwards [ae_trim_condExpKernel_eq_of_measurable (ℱ.le k) (hS_meas_filt k hk_le),
          ae_trim_condExpKernel_matrix_eq (ℱ.le k) (hM'_meas k hk_mem),
          ae_trim_forall_mgf_dotProduct_le (ℱ.le k) hη_mΩ (hη_subg k hk_mem)]
          with ω' hS_eq hM_eq hη_mgf
        let y : ι → ℝ := S k ω'
        let A : Matrix ι κ ℝ := M' k ω'
        have hgauss_rep : ∀ ω, f ω = ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp
            (Real.sqrt (2 * α₁) * dotProduct g (S (k + 1) ω))) ∂(Optimization.stdGaussianPi ι) :=
          fun ω ↦ by
            have h := lintegral_exp_dotProduct_stdGaussianPi (Real.sqrt (2 * α₁) • S (k + 1) ω)
            have hnorm_u : ‖WithLp.toLp 2 (Real.sqrt (2 * α₁) • S (k + 1) ω)‖ ^ 2 / 2 =
                α₁ * ‖WithLp.toLp 2 (S (k + 1) ω)‖ ^ 2 := by
              have hlp : WithLp.toLp 2 (Real.sqrt (2 * α₁) • S (k + 1) ω) =
                  Real.sqrt (2 * α₁) • WithLp.toLp 2 (S (k + 1) ω) := rfl
              rw [hlp, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Real.sq_sqrt (by positivity)]
              ring
            rw [hnorm_u] at h
            refine h.symm.trans (lintegral_congr fun g ↦ ?_)
            rw [smul_dotProduct, smul_eq_mul, dotProduct_comm _ g]
        simp_rw [hgauss_rep]
        have hswap :
            ∫⁻ ω, ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp
              (Real.sqrt (2 * α₁) * dotProduct g (S (k + 1) ω))) ∂(Optimization.stdGaussianPi ι)
              ∂(condExpKernel μ (ℱ k) ω') =
            ∫⁻ g : ι → ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp
              (Real.sqrt (2 * α₁) * dotProduct g (S (k + 1) ω)))
              ∂(condExpKernel μ (ℱ k) ω') ∂(Optimization.stdGaussianPi ι) := by
          refine lintegral_lintegral_swap ?_
          have hS1_mΩ := (hS_meas_filt (k + 1) hk).mono (ℱ.le (k + 1)) le_rfl
          have hjoint : Measurable (fun p : Ω × (ι → ℝ) ↦ ENNReal.ofReal (Real.exp
              (Real.sqrt (2 * α₁) * dotProduct p.2 (S (k + 1) p.1)))) := by
            refine Measurable.ennreal_ofReal (Real.measurable_exp.comp
              (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)))
            exact ((measurable_pi_apply i).comp measurable_snd).mul
              ((measurable_pi_apply i).comp (hS1_mΩ.comp measurable_fst))
          exact hjoint.aemeasurable
        rw [hswap]
        let P : Matrix ι ι ℝ := (α₁ * σ ^ 2) • (A * Aᵀ)
        have hinner_le : ∀ g : ι → ℝ,
            ∫⁻ ω, ENNReal.ofReal (Real.exp (Real.sqrt (2 * α₁) * dotProduct g (S (k + 1) ω)))
              ∂(condExpKernel μ (ℱ k) ω') ≤
            ENNReal.ofReal (Real.exp (Real.sqrt (2 * α₁) * dotProduct g y +
              dotProduct g (P *ᵥ g))) := fun g ↦ by
          let w : κ → ℝ := Real.sqrt (2 * α₁) • (Aᵀ *ᵥ g)
          have hcongr : (fun ω ↦ ENNReal.ofReal (Real.exp
              (Real.sqrt (2 * α₁) * dotProduct g (S (k + 1) ω)))) =ᵐ[condExpKernel μ (ℱ k) ω']
              fun ω ↦ ENNReal.ofReal (Real.exp (Real.sqrt (2 * α₁) * dotProduct g y)) *
                ENNReal.ofReal (Real.exp (dotProduct w (η k ω))) := by
            filter_upwards [hS_eq, hM_eq] with ω hSω hMω
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            have hS_succ : S (k + 1) ω = y + A.mulVec (η k ω) := by
              simp only [S, Finset.sum_range_succ, y, A, ← hSω, ← hMω]
            rw [hS_succ, dotProduct_add, mul_add]
            congr 1
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            simp only [w, smul_dotProduct, smul_eq_mul]
          have hmeas_exp :
              Measurable[mΩ] (fun ω ↦ ENNReal.ofReal (Real.exp (dotProduct w (η k ω)))) :=
            Measurable.ennreal_ofReal (Real.measurable_exp.comp
              (Finset.measurable_sum Finset.univ fun j _ ↦
                ((measurable_pi_apply j).comp hη_mΩ).const_mul (w j)))
          rw [lintegral_congr_ae hcongr,
            lintegral_const_mul _ hmeas_exp,
            ← ofReal_integral_eq_lintegral_ofReal (hη_mgf w).1
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hw_quad : (σ ^ 2 : ℝ) * ‖WithLp.toLp 2 w‖ ^ 2 / 2 = dotProduct g (P *ᵥ g) := by
            have hlp : WithLp.toLp 2 w = Real.sqrt (2 * α₁) • WithLp.toLp 2 (Aᵀ *ᵥ g) := rfl
            have hrhs : dotProduct g (P *ᵥ g) =
                (α₁ * σ ^ 2) * dotProduct (Aᵀ *ᵥ g) (Aᵀ *ᵥ g) := by
              simp only [P, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
                ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            rw [hlp, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              Real.sq_sqrt (by positivity), norm_toLp_two_sq_eq, hrhs]
            ring
          have hmgf_w := (hη_mgf w).2
          rw [Real.coe_toNNReal _ (sq_nonneg σ), hw_quad] at hmgf_w
          calc Real.exp (Real.sqrt (2 * α₁) * dotProduct g y) *
                ∫ ω, Real.exp (dotProduct w (η k ω)) ∂(condExpKernel μ (ℱ k) ω')
              ≤ Real.exp (Real.sqrt (2 * α₁) * dotProduct g y) *
                  Real.exp (dotProduct g (P *ᵥ g)) :=
                mul_le_mul_of_nonneg_left hmgf_w (Real.exp_pos _).le
            _ = Real.exp (Real.sqrt (2 * α₁) * dotProduct g y + dotProduct g (P *ᵥ g)) :=
                (Real.exp_add _ _).symm
        refine (lintegral_mono hinner_le).trans ?_
        have hP : P.PosSemidef := by
          have hAAt : (A * Aᵀ).PosSemidef := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
              Matrix.posSemidef_self_mul_conjTranspose A
          exact hAAt.smul (by positivity)
        have hH : P.IsHermitian := hP.1
        let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
        let Λ : ι → ℝ := hH.eigenvalues
        have hUtU : Uᵀ * U = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using Unitary.coe_star_mul_self hH.eigenvectorUnitary
        have hUUt : U * Uᵀ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using Unitary.coe_mul_star_self hH.eigenvectorUnitary
        have hspec : P = U * Matrix.diagonal Λ * Uᵀ := by
          simpa [U, Λ, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
            Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using hH.spectral_theorem
        let u : ι → ℝ := Real.sqrt (2 * α₁) • (Uᵀ *ᵥ y)
        let F : (ι → ℝ) → ℝ≥0∞ := fun g' ↦
          ENNReal.ofReal (Real.exp (∑ i : ι, (u i * g' i + Λ i * g' i ^ 2)))
        have hF_meas : Measurable F := by
          refine Measurable.ennreal_ofReal (Real.measurable_exp.comp
            (Finset.measurable_sum Finset.univ fun i _ ↦ ?_))
          exact (measurable_const.mul (measurable_pi_apply i)).add
            (measurable_const.mul ((measurable_pi_apply i).pow_const 2))
        have hF_eq : ∀ g : ι → ℝ,
            ENNReal.ofReal (Real.exp (Real.sqrt (2 * α₁) * dotProduct g y +
              dotProduct g (P *ᵥ g))) = F (Uᵀ *ᵥ g) := fun g ↦ by
          congr 2
          have h1 : Real.sqrt (2 * α₁) * dotProduct g y = ∑ i : ι, u i * (Uᵀ *ᵥ g) i := by
            have hdot : dotProduct g y = dotProduct (Uᵀ *ᵥ g) (Uᵀ *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                Matrix.transpose_transpose, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
            have hu : u ⬝ᵥ (Uᵀ *ᵥ g) = Real.sqrt (2 * α₁) * ((Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ g)) := by
              simp only [u, smul_dotProduct, smul_eq_mul]
            rw [hdot, dotProduct_comm (Uᵀ *ᵥ g) (Uᵀ *ᵥ y), ← hu]
            rfl
          have h2 : dotProduct g (P *ᵥ g) = ∑ i : ι, Λ i * (Uᵀ *ᵥ g) i ^ 2 := by
            rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            simp only [dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h1, h2, Finset.sum_add_distrib]
        simp_rw [hF_eq]
        have hU_meas : Measurable (fun g : ι → ℝ ↦ Uᵀ *ᵥ g) :=
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Uᵀ)).continuous.measurable
        rw [← lintegral_map hF_meas hU_meas, stdGaussianPi_map_transpose_mulVec U hUtU]
        let X' : ι → (ι → ℝ) → ℝ≥0∞ := fun i g' ↦
          ENNReal.ofReal (Real.exp (u i * g' i + Λ i * g' i ^ 2))
        have hF_prod : ∀ g' : ι → ℝ, F g' = ∏ i : ι, X' i g' := fun g' ↦ by
          simp only [F, Real.exp_sum, X']
          exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le
        simp_rw [hF_prod]
        have hindep' : iIndepFun X' (Optimization.stdGaussianPi ι) :=
          (iIndepFun_coord_stdGaussianPi (ι := ι)).comp
            (fun i x ↦ ENNReal.ofReal (Real.exp (u i * x + Λ i * x ^ 2)))
            fun i ↦ Measurable.ennreal_ofReal (Real.measurable_exp.comp (by fun_prop))
        have hX'_meas : ∀ i : ι, Measurable (X' i) := fun i ↦
          Measurable.ennreal_ofReal (Real.measurable_exp.comp
            ((measurable_const.mul (measurable_pi_apply i)).add
              (measurable_const.mul ((measurable_pi_apply i).pow_const 2))))
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X' hindep' hX'_meas]
        have hΛ_nonneg : ∀ i, 0 ≤ Λ i := fun i ↦ hP.eigenvalues_nonneg i
        have hΛ_sum : ∑ i : ι, Λ i ≤ α₁ * σ ^ 2 * B ^ 2 := by
          have htr : ∑ i : ι, Λ i = P.trace := (hH.trace_eq_sum_eigenvalues).symm
          rw [htr]
          simp only [P, Matrix.trace_smul, smul_eq_mul, trace_self_mul_transpose_eq_frob_sq]
          have hA_sq : A.matrixFrobNorm ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg A) (hM'_bdd k ω') 2
          exact mul_le_mul_of_nonneg_left hA_sq (by positivity)
        have hαB : α₁ * σ ^ 2 * B ^ 2 = 1 / (2 * ((m : ℝ) + (k : ℝ) + 1)) := by
          dsimp [α₁, α]; push_cast
          have hm1 : (m : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hσ_pos.ne', hB_pos.ne', hm1]; ring
        have hΛ_sum_le : ∑ i : ι, Λ i ≤ 1 / (2 * ((m : ℝ) + (k : ℝ) + 1)) :=
          le_trans hΛ_sum hαB.le
        have hmk2 : (2 : ℝ) ≤ (m : ℝ) + (k : ℝ) + 1 := by
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        have hΛ_le_quarter : ∀ i : ι, Λ i ≤ 1 / 4 := fun i ↦ by
          have hi : Λ i ≤ ∑ j : ι, Λ j :=
            Finset.single_le_sum (fun j _ ↦ hΛ_nonneg j) (Finset.mem_univ i)
          have hq : 1 / (2 * ((m : ℝ) + (k : ℝ) + 1)) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          exact le_trans hi (le_trans hΛ_sum_le hq)
        have hΛ_le_prod : ∀ i : ι, 1 - 2 * (α₁ * σ ^ 2 * B ^ 2) ≤ 1 - 2 * Λ i := fun i ↦ by
          have hi : Λ i ≤ ∑ j : ι, Λ j :=
            Finset.single_le_sum (fun j _ ↦ hΛ_nonneg j) (Finset.mem_univ i)
          linarith [le_trans hi hΛ_sum]
        have hden_pos : 0 < 1 - 2 * (α₁ * σ ^ 2 * B ^ 2) := by
          have hq : 1 / (2 * ((m : ℝ) + (k : ℝ) + 1)) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          rw [hαB]; linarith
        have hfac : ∀ i : ι,
            ∫⁻ g', X' i g' ∂(Optimization.stdGaussianPi ι) =
              ENNReal.ofReal ((1 - 2 * Λ i) ^ (-(1 / 2 : ℝ)) *
                Real.exp (u i ^ 2 / (2 * (1 - 2 * Λ i)))) := fun i ↦ by
          have hmap : ∫⁻ g', X' i g' ∂(Optimization.stdGaussianPi ι) =
              ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (u i * x + Λ i * x ^ 2))
                ∂(gaussianReal 0 1) := by
            let φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (u i * x + Λ i * x ^ 2))
            have hφ : Measurable φ := Measurable.ennreal_ofReal (Real.measurable_exp.comp
              ((measurable_const.mul measurable_id).add
                (measurable_const.mul (measurable_id.pow_const 2))))
            change ∫⁻ g', φ (Function.eval i g') ∂(Optimization.stdGaussianPi ι) = _
            rw [← lintegral_map hφ (measurable_pi_apply i), map_eval_stdGaussianPi i]
          rw [hmap, lintegral_exp_quad_gaussianReal (u i) (by linarith [hΛ_le_quarter i])]
        have hfac_nonneg : ∀ i : ι, 0 ≤ (1 - 2 * Λ i) ^ (-(1 / 2 : ℝ)) *
            Real.exp (u i ^ 2 / (2 * (1 - 2 * Λ i))) := fun i ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [hΛ_le_quarter i]) _) (Real.exp_pos _).le
        have hprod_eq : ∏ i : ι, ∫⁻ g', X' i g' ∂(Optimization.stdGaussianPi ι) =
            ENNReal.ofReal ((∏ i : ι, (1 - 2 * Λ i) ^ (-(1 / 2 : ℝ))) *
              Real.exp (∑ i : ι, u i ^ 2 / (2 * (1 - 2 * Λ i)))) := by
          rw [Finset.prod_congr rfl fun i _ ↦ hfac i,
            ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hfac_nonneg i,
            Finset.prod_mul_distrib, ← Real.exp_sum]
        rw [hprod_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (Real.exp_pos _).le)
        · calc ∏ i : ι, (1 - 2 * Λ i) ^ (-(1 / 2 : ℝ))
              ≤ ∏ i : ι, Real.exp (2 * Real.log 2 * Λ i) :=
                Finset.prod_le_prod₀
                  (fun i _ ↦ Real.rpow_nonneg (by linarith [hΛ_le_quarter i]) _)
                  fun i _ ↦ one_sub_two_mul_rpow_neg_half_le (hΛ_nonneg i) (hΛ_le_quarter i)
            _ = Real.exp (2 * Real.log 2 * ∑ i : ι, Λ i) := by rw [← Real.exp_sum, Finset.mul_sum]
            _ ≤ Real.exp (Real.log 2 / ((m : ℝ) + (k : ℝ) + 1)) := by
                refine Real.exp_le_exp.mpr ?_
                have hm1 : (m : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
                calc 2 * Real.log 2 * ∑ i : ι, Λ i
                    ≤ 2 * Real.log 2 * (1 / (2 * ((m : ℝ) + (k : ℝ) + 1))) :=
                      mul_le_mul_of_nonneg_left hΛ_sum_le (by positivity)
                  _ = Real.log 2 / ((m : ℝ) + (k : ℝ) + 1) := by field_simp [hm1]
        · have hu_sum : ∑ i : ι, u i ^ 2 = 2 * α₁ * ‖WithLp.toLp 2 y‖ ^ 2 := by
            have hsum_sq : ∀ v : ι → ℝ, ∑ i : ι, v i ^ 2 = dotProduct v v := fun v ↦ by
              simp [dotProduct, sq]
            rw [hsum_sq, show dotProduct u u = (2 * α₁) * dotProduct (Uᵀ *ᵥ y) (Uᵀ *ᵥ y) by
              simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
              rw [← mul_assoc, Real.mul_self_sqrt (by positivity)],
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec, norm_toLp_two_sq_eq]
          have hα_rel : α₁ / (1 - 2 * (α₁ * σ ^ 2 * B ^ 2)) = α k := by
            rw [hαB]
            dsimp [α₁, α]; push_cast
            have hm0 : (m : ℝ) + (k : ℝ) ≠ 0 := by positivity
            have hm1 : (m : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
            have h1 : 1 - 2 * (1 / (2 * ((m : ℝ) + (k : ℝ) + 1))) =
                ((m : ℝ) + (k : ℝ)) / ((m : ℝ) + (k : ℝ) + 1) := by
              field_simp [hm1]; ring
            rw [h1]
            field_simp [hσ_pos.ne', hB_pos.ne', hm0, hm1]; ring
          calc ∑ i : ι, u i ^ 2 / (2 * (1 - 2 * Λ i))
              ≤ ∑ i : ι, u i ^ 2 / (2 * (1 - 2 * (α₁ * σ ^ 2 * B ^ 2))) :=
                Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _)
                  (by positivity) (mul_le_mul_of_nonneg_left (hΛ_le_prod i) (by norm_num))
            _ = (∑ i : ι, u i ^ 2) / (2 * (1 - 2 * (α₁ * σ ^ 2 * B ^ 2))) := by
                rw [← Finset.sum_div]
            _ = α k * ‖WithLp.toLp 2 y‖ ^ 2 := by
                have hden2 : 1 - 2 * (α₁ * σ ^ 2 * B ^ 2) ≠ 0 := hden_pos.ne'
                rw [hu_sum, ← hα_rel]; field_simp [hden2]
      have hk_meas : Measurable[ℱ k] (fun ω' ↦
          ENNReal.ofReal (Real.exp (α k * ‖WithLp.toLp 2 (S k ω')‖ ^ 2))) := by
        have hnorm : Measurable[ℱ k] (fun ω' ↦ ‖WithLp.toLp 2 (S k ω')‖) :=
          (continuous_norm.comp
            (PiLp.continuous_toLp (p := 2) (β := fun _ ↦ ℝ))).measurable.comp
            (hS_meas_filt k hk_le)
        exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
          (measurable_const.mul (hnorm.pow_const 2)))
      calc ∫⁻ ω, f ω ∂μ
          = ∫⁻ ω', ∫⁻ ω, f ω ∂(condExpKernel μ (ℱ k) ω') ∂(μ.trim (ℱ.le k)) := hdisint
        _ ≤ ∫⁻ ω', ENNReal.ofReal (Real.exp (Real.log 2 / ((m : ℝ) + (k : ℝ) + 1))) *
              ENNReal.ofReal (Real.exp (α k * ‖WithLp.toLp 2 (S k ω')‖ ^ 2))
              ∂(μ.trim (ℱ.le k)) := lintegral_mono_ae hpoint_kernel
        _ = ENNReal.ofReal (Real.exp (Real.log 2 / ((m : ℝ) + (k : ℝ) + 1))) *
              ∫⁻ ω', ENNReal.ofReal (Real.exp (α k * ‖WithLp.toLp 2 (S k ω')‖ ^ 2))
              ∂(μ.trim (ℱ.le k)) := lintegral_const_mul _ hk_meas
        _ = ENNReal.ofReal (Real.exp (Real.log 2 / ((m : ℝ) + (k : ℝ) + 1))) *
              ∫⁻ ω', ENNReal.ofReal (Real.exp (α k * ‖WithLp.toLp 2 (S k ω')‖ ^ 2)) ∂μ := by
            rw [lintegral_trim (ℱ.le k) hk_meas]
        _ ≤ ENNReal.ofReal (Real.exp (Real.log 2 / ((m : ℝ) + (k : ℝ) + 1))) *
              ENNReal.ofReal (Real.exp (Real.log 2 *
                ∑ j ∈ Finset.range k, 1 / ((m : ℝ) + (j : ℝ) + 1))) := by gcongr
        _ = ENNReal.ofReal (Real.exp (Real.log 2 *
              ∑ j ∈ Finset.range (k + 1), 1 / ((m : ℝ) + (j : ℝ) + 1))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_range_succ]
            congr 2; ring
  have hm_bd : ∫⁻ ω, ENNReal.ofReal (Real.exp (α m * ‖WithLp.toLp 2 (S m ω)‖ ^ 2)) ∂μ ≤
      ENNReal.ofReal 2 := by
    refine (hmgf_ind m le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum_le : ∑ j ∈ Finset.range m, 1 / ((m : ℝ) + (j : ℝ) + 1) ≤ 1 := by
      calc ∑ j ∈ Finset.range m, 1 / ((m : ℝ) + (j : ℝ) + 1)
          ≤ ∑ _j ∈ Finset.range m, 1 / (m : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ one_div_le_one_div_of_le
              (Nat.cast_pos.mpr hm_pos) (by linarith [Nat.cast_nonneg (α := ℝ) j])
        _ = 1 := by simp [hm_ne]
    calc Real.exp (Real.log 2 * ∑ j ∈ Finset.range m, 1 / ((m : ℝ) + (j : ℝ) + 1))
        ≤ Real.exp (Real.log 2 * 1) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le (Real.log_nonneg (by norm_num)))
      _ = 2 := by rw [mul_one, Real.exp_log (by norm_num)]
  have hS_aemeas : AEMeasurable (fun ω ↦
      ENNReal.ofReal (Real.exp (α m * ‖WithLp.toLp 2 (S m ω)‖ ^ 2))) μ := by
    have hSm_mΩ := (hS_meas_filt m le_rfl).mono (ℱ.le m) le_rfl
    have hnorm : Measurable[mΩ] (fun ω ↦ ‖WithLp.toLp 2 (S m ω)‖) :=
      (continuous_norm.comp
        (PiLp.continuous_toLp (p := 2) (β := fun _ ↦ ℝ))).measurable.comp hSm_mΩ
    exact (Measurable.ennreal_ofReal (Real.measurable_exp.comp
      (measurable_const.mul (hnorm.pow_const 2)))).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hS_aemeas (ENNReal.ofReal (2 / δ))
  have hsub : {ω | ε < ‖WithLp.toLp 2 (S m ω)‖} ⊆
      {ω | ENNReal.ofReal (2 / δ) ≤
        ENNReal.ofReal (Real.exp (α m * ‖WithLp.toLp 2 (S m ω)‖ ^ 2))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : ε ^ 2 < ‖WithLp.toLp 2 (S m ω)‖ ^ 2 :=
      pow_lt_pow_left₀ hω hε_nonneg (by norm_num)
    have hεsq : ε ^ 2 = 4 * σ ^ 2 * B ^ 2 * (m : ℝ) * Real.log (2 / δ) := by
      dsimp [ε]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hmul : Real.log (2 / δ) < α m * ‖WithLp.toLp 2 (S m ω)‖ ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left hsq (hα_pos m)
      have hleft : α m * ε ^ 2 = Real.log (2 / δ) := by
        dsimp [α]
        rw [hεsq]
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
        field_simp [hσ_pos.ne', hB_pos.ne', hmR]; ring
      linarith
    exact (Real.exp_log (div_pos two_pos hδ.1)).symm.le.trans (Real.exp_lt_exp.mpr hmul).le
  have hbad_enn : ENNReal.ofReal (2 / δ) * μ {ω | ε < ‖WithLp.toLp 2 (S m ω)‖} ≤ ENNReal.ofReal 2 :=
    calc ENNReal.ofReal (2 / δ) * μ {ω | ε < ‖WithLp.toLp 2 (S m ω)‖}
        ≤ ENNReal.ofReal (2 / δ) * μ {ω | ENNReal.ofReal (2 / δ) ≤
            ENNReal.ofReal (Real.exp (α m * ‖WithLp.toLp 2 (S m ω)‖ ^ 2))} := by
          gcongr
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (α m * ‖WithLp.toLp 2 (S m ω)‖ ^ 2)) ∂μ := hmarkov
      _ ≤ ENNReal.ofReal 2 := hm_bd
  have hbad_real : μ.real {ω | ε < ‖WithLp.toLp 2 (S m ω)‖} ≤ δ := by
    have hfin : μ {ω | ε < ‖WithLp.toLp 2 (S m ω)‖} ≠ ⊤ := measure_ne_top _ _
    have hto : (2 / δ) * μ.real {ω | ε < ‖WithLp.toLp 2 (S m ω)‖} ≤ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos two_pos hδ.1).le,
        ENNReal.toReal_ofReal (by norm_num), ← measureReal_def] at h1
    nlinarith [mul_div_cancel₀ (2 : ℝ) hδ.1.ne', show (0 : ℝ) < δ from hδ.1]
  have hbad_raw : μ.real {ω | ε < ‖WithLp.toLp 2 (S_raw ω)‖} ≤ δ := by
    have heq : μ.real {ω | ε < ‖WithLp.toLp 2 (S_raw ω)‖} =
        μ.real {ω | ε < ‖WithLp.toLp 2 (S m ω)‖} :=
      measureReal_congr (hSm_ae.mono fun ω hω ↦ by simp [hω])
    rwa [heq]
  have hcompl_meas : MeasurableSet {ω | ‖WithLp.toLp 2 (S_raw ω)‖ ≤ ε} :=
    ((continuous_norm.comp
      (PiLp.continuous_toLp (p := 2) (β := fun _ ↦ ℝ))).measurable.comp hS_meas) measurableSet_Iic
  have hcompl_eq : {ω | ε < ‖WithLp.toLp 2 (S_raw ω)‖} = {ω | ‖WithLp.toLp 2 (S_raw ω)‖ ≤ ε}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl_eq, measureReal_compl hcompl_meas, probReal_univ] at hbad_raw
  change 1 - δ ≤ μ.real {ω | ‖WithLp.toLp 2 (S_raw ω)‖ ≤ ε}
  linarith

end Papers.arxiv_2510_16208
