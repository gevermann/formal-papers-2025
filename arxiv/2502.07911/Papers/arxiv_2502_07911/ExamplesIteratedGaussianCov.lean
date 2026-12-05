module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_07911.Defs
public import Papers.arxiv_2502_07911.ExamplesIteratedKernel
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2502_07911.ExamplesConvolution
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Iterated Gaussian Ornstein–Uhlenbeck Covariance Formula and Limit Convergence

This module formalizes the exact finite-time covariance formula $\mathrm{Cov}(\widetilde{S}_t) =
\Sigma_t$, positive semidefiniteness, exact Gaussian laws of $\widetilde{S}_t$ and $S_t$, and
covariance convergence $\Sigma_t \to \Sigma$ and $\mathrm{Cov}(S_t) \to \Sigma$ as $t \to \infty$
for Subsection 4.5 of `arXiv:2502.07911v1` under standard Lean axioms.

## Main declarations

- **Finite-time covariance and Gaussian laws**: `covMatrix_iteratedOUTildeConv`,
  `map_iteratedOUTildeConv_eq_multivariateGaussian`,
  `map_pathwiseStochasticConv_eq_multivariateGaussian`, `posSemidef_iteratedOUFiniteCov`.
- **Asymptotic covariance convergence**: `tendsto_iteratedOUFiniteCov_atTop`,
  `posSemidef_iteratedOULimitCov`, `tendsto_covMatrix_pathwiseStochasticConv_atTop`.

## Source correspondence and errata

In `foup_arxiv.tex` (`arXiv:2502.07911v1`), Subsection 4.5
(lines 778–808):
- Integration by parts (line 792) carries a $-$ sign on the drift integral, giving $-$ signs on
  the two single-integral cross terms in `iteratedOUFiniteCov` and `iteratedOULimitCov`.
- For stationary $\mathcal{R}_D(s) = \mathbb{E}[D_s D_0^*]$, the change of variables $u = t - s$,
  $v = t - w$ gives $\mathcal{R}_D(v - u)$ in the double integral.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Finite-Time Covariance Formula and Multivariate Gaussian Laws -/

section IteratedGaussianCov

variable {m : ℕ}

/-- Exact covariance matrix $\mathrm{Cov}(\widetilde{S}_t) = \Sigma_t$ of
`iteratedOUTildeConv Λ D t` for $t \ge 0$ (`foup_arxiv.tex`, Subsection 4.5, lines 798–803 with
repaired $-$ signs and $\mathcal{R}_D(v - u)$). -/
theorem covMatrix_iteratedOUTildeConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.covMatrix (P.map (iteratedOUTildeConv Λ D t)) = iteratedOUFiniteCov Λ R t := by
  have := hGP.isProbabilityMeasure
  obtain ⟨hc, hR_eq⟩ := stationary_gaussian_coord_props hGP hmean hcov
  have hmem2 (s : ℝ) (i : Fin m) : MemLp (fun ω ↦ D s ω i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' ((hGP.hasGaussianLaw_eval s).memLp_two)
  have hproj_meas (i : Fin m) :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin m) ↦ z i)
        (P.map (iteratedOUTildeConv Λ D t)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
  obtain ⟨hStilde_gauss, hStilde_mean⟩ :=
    hasGaussianLaw_iteratedOUTildeConv hΛ hGP hmean hcont hcov ht
  have hStilde_mc (i : Fin m) : ∫ ω, iteratedOUTildeConv Λ D t ω i ∂P = 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hStilde_gauss.integrable).trans
      (by rw [hStilde_mean, map_zero])
  have hStilde_c2 (i : Fin m) : MemLp (fun ω ↦ iteratedOUTildeConv Λ D t ω i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hStilde_gauss.memLp_two
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · ext i j
    rw [TauCeti.covMatrix_apply, covariance_map_fun (hproj_meas i) (hproj_meas j)
        hStilde_gauss.aemeasurable,
      covariance_eq_sub (hStilde_c2 i) (hStilde_c2 j), hStilde_mc i, hStilde_mc j, mul_zero,
      sub_zero]
    simp [iteratedOUTildeConv_def, iteratedOUFiniteCov_def, ← hR_eq 0 0 i j]
  · let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
    let K := iteratedOUKernel Λ
    let μI : Measure ℝ := volume.restrict (Ioc 0 t)
    have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
    obtain ⟨hcontK, CK, α, hCK, hα, hK_bd⟩ := continuous_and_bound_iteratedOUKernel hΛ
    let I (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
      ∫ s in (0 : ℝ)..t, A (linearDriftFlow Λ (t - s) (D s ω))
    let J (i k : Fin m) (ω : Ω) : ℝ := ∫ s in Ioc 0 t, K (t - s) i k * D s ω k
    have hK_cont (i k : Fin m) : Continuous fun s : ℝ ↦ K (t - s) i k :=
      ((continuous_apply k).comp ((continuous_apply i).comp hcontK)).comp
        (continuous_const.sub continuous_id)
    have hI_coord (ω : Ω) (i : Fin m) : I ω i = ∑ k : Fin m, J i k ω := by
      have hint_I : IntervalIntegrable (fun s ↦ A (linearDriftFlow Λ (t - s) (D s ω)))
          volume 0 t := (A.continuous.comp ((continuous_linearDriftFlow Λ).comp
        ((continuous_const.sub continuous_id).prodMk (hcont ω)))).intervalIntegrable 0 t
      have hpr := ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hint_I).symm
      change I ω i = ∫ s in (0 : ℝ)..t, A (linearDriftFlow Λ (t - s) (D s ω)) i at hpr
      rw [hpr]
      have hsum : (fun s ↦ A (linearDriftFlow Λ (t - s) (D s ω)) i) =
          fun s ↦ ∑ k : Fin m, K (t - s) i k * D s ω k :=
        funext fun s ↦ clm_linearDriftFlow_apply Λ (t - s) (D s ω) i
      rw [hsum, intervalIntegral.integral_of_le ht_pos.le]
      exact integral_finsetSum Finset.univ fun k _ ↦
        ((hK_cont i k).mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
          (hcont ω))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_prod (Z : Ω → ℝ) (hZ : MemLp Z 2 P) (i k : Fin m) :
        Integrable (Function.uncurry fun s ω ↦ K (t - s) i k * D s ω k * Z ω) (μI.prod P) := by
      have hDm : AEMeasurable (fun p : ℝ × Ω ↦ D p.1 p.2 k) (μI.prod P) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp_aemeasurable
          (aemeasurable_uncurry_Ioc hGP.aemeasurable hcont ht_pos)
      have hZm : AEMeasurable (fun p : ℝ × Ω ↦ Z p.2) (μI.prod P) :=
        hZ.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have hKm : AEMeasurable (fun p : ℝ × Ω ↦ K (t - p.1) i k) (μI.prod P) :=
        ((hK_cont i k).measurable.comp measurable_fst).aemeasurable
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun s ω ↦ K (t - s) i k * D s ω k * Z ω) (μI.prod P) :=
        ((hKm.mul hDm).mul hZm).aestronglyMeasurable
      refine (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
      · simpa only [Function.uncurry, Pi.mul_apply, mul_assoc] using
          ((hmem2 s k).integrable_mul hZ).const_mul (K (t - s) i k)
      · have hintZ2 : Integrable (fun ω ↦ Z ω ^ 2) P := by
          simpa only [Real.norm_eq_abs, sq_abs] using hZ.integrable_norm_pow (by simp)
        have hintD2 (s : ℝ) : Integrable (fun ω ↦ (D s ω k) ^ 2) P := by
          simpa only [Real.norm_eq_abs, sq_abs] using (hmem2 s k).integrable_norm_pow (by simp)
        refine (integrable_const (CK * (R 0 k k + ∫ ω, Z ω ^ 2 ∂P) / 2)).mono'
          hmeas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hK_le : |K (t - s) i k| ≤ CK := by
          have hexp : Real.exp (-α * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sub_nonneg.mpr hs.2))
          exact (hK_bd (t - s) (sub_nonneg.mpr hs.2) i k).trans
            (mul_le_of_le_one_right hCK hexp)
        have hint_p : Integrable (fun ω ↦ |D s ω k * Z ω|) P :=
          ((hmem2 s k).integrable_mul hZ).abs
        have hmono : ∫ ω, |D s ω k * Z ω| ∂P ≤ (R 0 k k + ∫ ω, Z ω ^ 2 ∂P) / 2 := by
          have hle := integral_mono hint_p (((hintD2 s).add hintZ2).div_const 2) fun ω ↦ by
            dsimp only [Pi.add_apply, Pi.div_apply]
            rcases le_total 0 (D s ω k * Z ω) with h | h
            · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (D s ω k - Z ω)]
            · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (D s ω k + Z ω)]
          simp only [Pi.add_apply] at hle
          rwa [integral_div, integral_add (hintD2 s) hintZ2, (hc s k).2.2.2.1] at hle
        calc ∫ ω, ‖Function.uncurry (fun s ω ↦ K (t - s) i k * D s ω k * Z ω) (s, ω)‖ ∂P
            = |K (t - s) i k| * ∫ ω, |D s ω k * Z ω| ∂P := by
              rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
              dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, mul_assoc, abs_mul]
          _ ≤ CK * ((R 0 k k + ∫ ω, Z ω ^ 2 ∂P) / 2) :=
              mul_le_mul hK_le hmono (integral_nonneg fun _ ↦ abs_nonneg _) hCK
          _ = CK * (R 0 k k + ∫ ω, Z ω ^ 2 ∂P) / 2 := by ring
    have hJ_mem2 (i k : Fin m) : MemLp (J i k) 2 P := by
      have hJm : AEStronglyMeasurable (J i k) P := by
        have hDm : AEMeasurable (fun p : ℝ × Ω ↦ D p.1 p.2 k) (μI.prod P) :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp_aemeasurable
            (aemeasurable_uncurry_Ioc hGP.aemeasurable hcont ht_pos)
        have hKm : AEMeasurable (fun p : ℝ × Ω ↦ K (t - p.1) i k) (μI.prod P) :=
          ((hK_cont i k).measurable.comp measurable_fst).aemeasurable
        have hm1 : AEStronglyMeasurable (fun q : Ω × ℝ ↦ K (t - q.2) i k * D q.2 q.1 k)
            (P.prod μI) :=
          ((hKm.mul hDm).aestronglyMeasurable).comp_quasiMeasurePreserving
            Measure.measurePreserving_swap.quasiMeasurePreserving
        exact hm1.integral_prod_right'
      refine (memLp_two_iff_integrable_sq hJm).mpr ?_
      have hton : ∫⁻ ω, ENNReal.ofReal (∫ s in Ioc 0 t, (D s ω k) ^ 2) ∂P ≤
          ENNReal.ofReal (t * R 0 k k) := by
        have h_in (ω : Ω) : ENNReal.ofReal (∫ s in Ioc 0 t, (D s ω k) ^ 2) =
            ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((D s ω k) ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal
            ((by fun_prop : Continuous fun s ↦ (D s ω k) ^ 2).continuousOn.integrableOn_Icc.mono_set
              Ioc_subset_Icc_self) (Eventually.of_forall fun _ ↦ sq_nonneg _)
        have hsw := lintegral_lintegral_swap (f := fun s ω ↦ ENNReal.ofReal ((D s ω k) ^ 2))
          (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp_aemeasurable
            (aemeasurable_uncurry_Ioc hGP.aemeasurable hcont ht_pos)).pow_const 2).ennreal_ofReal
        have hbd : ∫⁻ s in Ioc 0 t, ∫⁻ ω, ENNReal.ofReal ((D s ω k) ^ 2) ∂P ≤
            ∫⁻ _ in Ioc 0 t, ENNReal.ofReal (R 0 k k) := lintegral_mono fun s ↦ by
          have hintD2 : Integrable (fun ω ↦ (D s ω k) ^ 2) P := by
            simpa only [Real.norm_eq_abs, sq_abs] using
              (hmem2 s k).integrable_norm_pow (by simp)
          rw [← ofReal_integral_eq_lintegral_ofReal hintD2
              (Eventually.of_forall fun _ ↦ sq_nonneg _),
            (hc s k).2.2.2.1]
        simp_rw [h_in]
        refine hsw.symm ▸ hbd.trans_eq ?_
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (hc 0 k).2.1,
          mul_comm]
      have hpt (ω : Ω) : (J i k ω) ^ 2 ≤ t * CK ^ 2 * ∫ s in Ioc 0 t, (D s ω k) ^ 2 := by
        have hcJ : Continuous fun s ↦ K (t - s) i k * D s ω k :=
          (hK_cont i k).mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hcont ω))
        have hsq := intervalIntegral_sq_le hcJ ht_pos.le
        rw [intervalIntegral.integral_of_le ht_pos.le] at hsq
        refine hsq.trans ?_
        rw [intervalIntegral.integral_of_le ht_pos.le, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
        rw [← integral_const_mul]
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs ↦ ?_
        · exact (hcJ.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact ((by fun_prop : Continuous fun s ↦
              CK ^ 2 * (D s ω k) ^ 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        · have hK_le : |K (t - s) i k| ≤ CK := by
            have hexp : Real.exp (-α * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sub_nonneg.mpr hs.2))
            exact (hK_bd (t - s) (sub_nonneg.mpr hs.2) i k).trans
              (mul_le_of_le_one_right hCK hexp)
          have hK2 : (K (t - s) i k) ^ 2 ≤ CK ^ 2 := by
            rw [← sq_abs (K (t - s) i k)]; exact pow_le_pow_left₀ (abs_nonneg _) hK_le 2
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
      have hlin : ∫⁻ ω, ENNReal.ofReal ((J i k ω) ^ 2) ∂P < ∞ := by
        calc ∫⁻ ω, ENNReal.ofReal ((J i k ω) ^ 2) ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal (t * CK ^ 2) *
                ENNReal.ofReal (∫ s in Ioc 0 t, (D s ω k) ^ 2) ∂P := lintegral_mono fun ω ↦ by
                  rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt ω)
          _ = ENNReal.ofReal (t * CK ^ 2) *
                ∫⁻ ω, ENNReal.ofReal (∫ s in Ioc 0 t, (D s ω k) ^ 2) ∂P :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (t * CK ^ 2) * ENNReal.ofReal (t * R 0 k k) := by gcongr
          _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact ⟨hJm.pow 2,
        by rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]⟩
    have hI_c2 (i : Fin m) : MemLp (fun ω ↦ I ω i) 2 P := by
      have heq : (fun ω ↦ I ω i) = fun ω ↦ ∑ k : Fin m, J i k ω := funext fun ω ↦ hI_coord ω i
      rw [heq]; exact MeasureTheory.memLp_finsetSum Finset.univ fun k _ ↦ hJ_mem2 i k
    have hterm_D_I (i j : Fin m) : ∫ ω, D t ω i * I ω j ∂P =
        ∫ u in (0 : ℝ)..t, (R u * (K u)ᵀ) i j := by
      have hint_sum (l : Fin m) : Integrable (fun ω ↦ J j l ω * D t ω i) P :=
        (hJ_mem2 j l).integrable_mul (hmem2 t i)
      have h1 : ∫ ω, D t ω i * I ω j ∂P = ∑ l : Fin m, ∫ ω, J j l ω * D t ω i ∂P := by
        rw [← integral_finsetSum Finset.univ fun l _ ↦ hint_sum l]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [hI_coord ω j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      have h2 (l : Fin m) : ∫ ω, J j l ω * D t ω i ∂P =
          ∫ s in Ioc 0 t, R (t - s) i l * (K (t - s))ᵀ l j := by
        have hswap := (integral_integral_swap (hint_prod (fun ω ↦ D t ω i) (hmem2 t i) j l)).symm
        have heq_in (ω : Ω) : (∫ s, K (t - s) j l * D s ω l * D t ω i ∂μI) = J j l ω * D t ω i := by
          rw [integral_mul_const]
        simp_rw [heq_in] at hswap
        rw [hswap]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        have hlin : (∫ ω, K (t - s) j l * D s ω l * D t ω i ∂P) =
            K (t - s) j l * ∫ ω, D t ω i * D s ω l ∂P := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
        rw [hlin, ← hR_eq t s i l, Matrix.transpose_apply]; ring
      have hint_l (l : Fin m) :
          IntegrableOn (fun s ↦ R (t - s) i l * (K (t - s))ᵀ l j) (Ioc 0 t) volume := by
        have hcR := (continuous_and_bounds_stationary_gaussian hGP hmean hcont hcov).1
        have h1c : Continuous fun s ↦ R (t - s) i l :=
          (hcR.comp (continuous_const.sub continuous_id)).matrix_elem i l
        have h2c : Continuous fun s ↦ (K (t - s))ᵀ l j := by
          simpa only [Matrix.transpose_apply] using hK_cont j l
        exact (h1c.mul h2c).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [h1, Finset.sum_congr rfl fun l _ ↦ h2 l,
        ← integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
      have hmat (s : ℝ) : (∑ l : Fin m, R (t - s) i l * (K (t - s))ᵀ l j) =
          (R (t - s) * (K (t - s))ᵀ) i j := by simp [Matrix.mul_apply]
      simp_rw [hmat, ← intervalIntegral.integral_of_le ht_pos.le]
      simpa only [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
        (a := (0 : ℝ)) (b := t) (fun u ↦ (R u * (K u)ᵀ) i j) t
    have hterm_I_D (i j : Fin m) : ∫ ω, I ω i * D t ω j ∂P =
        ∫ u in (0 : ℝ)..t, (K u * R (-u)) i j := by
      have hint_sum (k : Fin m) : Integrable (fun ω ↦ J i k ω * D t ω j) P :=
        (hJ_mem2 i k).integrable_mul (hmem2 t j)
      have h1 : ∫ ω, I ω i * D t ω j ∂P = ∑ k : Fin m, ∫ ω, J i k ω * D t ω j ∂P := by
        rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_sum k]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [hI_coord ω i, Finset.sum_mul]
      have h2 (k : Fin m) : ∫ ω, J i k ω * D t ω j ∂P =
          ∫ s in Ioc 0 t, K (t - s) i k * R (-(t - s)) k j := by
        have hswap := (integral_integral_swap (hint_prod (fun ω ↦ D t ω j) (hmem2 t j) i k)).symm
        have heq_in (ω : Ω) : (∫ s, K (t - s) i k * D s ω k * D t ω j ∂μI) = J i k ω * D t ω j := by
          rw [integral_mul_const]
        simp_rw [heq_in] at hswap
        rw [hswap]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        have hlin : (∫ ω, K (t - s) i k * D s ω k * D t ω j ∂P) =
            K (t - s) i k * ∫ ω, D s ω k * D t ω j ∂P := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
        rw [hlin, ← hR_eq s t k j, show s - t = -(t - s) by ring]
      have hint_k (k : Fin m) :
          IntegrableOn (fun s ↦ K (t - s) i k * R (-(t - s)) k j) (Ioc 0 t) volume := by
        have hcR := (continuous_and_bounds_stationary_gaussian hGP hmean hcont hcov).1
        have hcont_k : Continuous fun s ↦ K (t - s) i k * R (-(t - s)) k j :=
          (hK_cont i k).mul ((hcR.comp (continuous_const.sub continuous_id).neg).matrix_elem k j)
        exact hcont_k.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [h1, Finset.sum_congr rfl fun k _ ↦ h2 k,
        ← integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
      have hmat (s : ℝ) : (∑ k : Fin m, K (t - s) i k * R (-(t - s)) k j) =
          (K (t - s) * R (-(t - s))) i j := by simp [Matrix.mul_apply]
      simp_rw [hmat, ← intervalIntegral.integral_of_le ht_pos.le]
      simpa only [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
        (a := (0 : ℝ)) (b := t) (fun u ↦ (K u * R (-u)) i j) t
    have hterm_I_I (i j : Fin m) : ∫ ω, I ω i * I ω j ∂P =
        ∫ v in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, (K u * R (v - u) * (K v)ᵀ) i j := by
      have h1 : ∫ ω, I ω i * I ω j ∂P =
          ∑ k : Fin m, ∑ l : Fin m, ∫ ω, J i k ω * J j l ω ∂P := by
        have hint_kl (k l : Fin m) : Integrable (fun ω ↦ J i k ω * J j l ω) P :=
          (hJ_mem2 i k).integrable_mul (hJ_mem2 j l)
        have hint_k (k : Fin m) : Integrable (fun ω ↦ ∑ l : Fin m, J i k ω * J j l ω) P :=
          integrable_finsetSum Finset.univ fun l _ ↦ hint_kl k l
        simp_rw [← integral_finsetSum Finset.univ fun l _ ↦ hint_kl _ l]
        rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [hI_coord ω i, hI_coord ω j, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      have h2 (k l : Fin m) : ∫ ω, J i k ω * J j l ω ∂P =
          ∫ v in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, K u i k * R (v - u) k l * (K v)ᵀ l j := by
        have hswap1 := (integral_integral_swap (hint_prod (J i k) (hJ_mem2 i k) j l)).symm
        have heq1 (ω : Ω) : (∫ w, K (t - w) j l * D w ω l * J i k ω ∂μI) =
            J i k ω * J j l ω := by rw [integral_mul_const, mul_comm]
        simp_rw [heq1] at hswap1
        have hinner (w : ℝ) : ∫ ω, K (t - w) j l * D w ω l * J i k ω ∂P =
            ∫ u in (0 : ℝ)..t, K u i k * R ((t - w) - u) k l * (K (t - w))ᵀ l j := by
          have hswap2 := (integral_integral_swap
            (hint_prod (fun ω ↦ K (t - w) j l * D w ω l) ((hmem2 w l).const_mul _) i k)).symm
          have heq2 (ω : Ω) : (∫ s, K (t - s) i k * D s ω k * (K (t - w) j l * D w ω l) ∂μI) =
              K (t - w) j l * D w ω l * J i k ω := by rw [integral_mul_const, mul_comm]
          simp_rw [heq2] at hswap2
          rw [hswap2]
          have hstep : (∫ s, ∫ ω, K (t - s) i k * D s ω k * (K (t - w) j l * D w ω l) ∂P ∂μI) =
              ∫ s in (0 : ℝ)..t, K (t - s) i k * R ((t - w) - (t - s)) k l * (K (t - w))ᵀ l j := by
            rw [intervalIntegral.integral_of_le ht_pos.le]
            refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
            have hlin : (∫ ω, K (t - s) i k * D s ω k * (K (t - w) j l * D w ω l) ∂P) =
                (K (t - s) i k * K (t - w) j l) * ∫ ω, D s ω k * D w ω l ∂P := by
              rw [← integral_const_mul]
              refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
            rw [hlin, ← hR_eq s w k l, Matrix.transpose_apply,
              show (t - w) - (t - s) = s - w by ring]
            ring
          rw [hstep]
          simpa only [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
            (a := (0 : ℝ)) (b := t)
            (fun u ↦ K u i k * R ((t - w) - u) k l * (K (t - w))ᵀ l j) t
        rw [hswap1]; dsimp only [μI]; simp_rw [hinner]
        rw [← intervalIntegral.integral_of_le ht_pos.le]
        simpa only [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
          (a := (0 : ℝ)) (b := t)
          (fun v ↦ ∫ u in (0 : ℝ)..t, K u i k * R (v - u) k l * (K v)ᵀ l j) t
      have hcont_entry (k l : Fin m) : Continuous fun p : ℝ × ℝ ↦
          K p.2 i k * R (p.1 - p.2) k l * (K p.1)ᵀ l j := by
        have hcR := (continuous_and_bounds_stationary_gaussian hGP hmean hcont hcov).1
        have hK1 : Continuous fun p : ℝ × ℝ ↦ K p.2 i k :=
          (hcontK.comp continuous_snd).matrix_elem i k
        have hR1 : Continuous fun p : ℝ × ℝ ↦ R (p.1 - p.2) k l :=
          (hcR.comp (continuous_fst.sub continuous_snd)).matrix_elem k l
        have hK2 : Continuous fun p : ℝ × ℝ ↦ (K p.1)ᵀ l j := by
          simpa only [Matrix.transpose_apply, Function.comp_def, K] using
            (hcontK.comp continuous_fst).matrix_elem j l
        exact (hK1.mul hR1).mul hK2
      have hsum_v : (∑ k : Fin m, ∑ l : Fin m,
          ∫ v in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, K u i k * R (v - u) k l * (K v)ᵀ l j) =
          ∫ v in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, (K u * R (v - u) * (K v)ᵀ) i j := by
        have hint_v (k l : Fin m) : IntegrableOn
            (fun v ↦ ∫ u in (0 : ℝ)..t, K u i k * R (v - u) k l * (K v)ᵀ l j) (Ioc 0 t) volume :=
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (hcont_entry k l) 0 t).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hint_sum_l (k : Fin m) : IntegrableOn
            (fun v ↦ ∑ l : Fin m, ∫ u in (0 : ℝ)..t, K u i k * R (v - u) k l * (K v)ᵀ l j)
            (Ioc 0 t) volume :=
          integrable_finsetSum Finset.univ fun l _ ↦ hint_v k l
        simp_rw [intervalIntegral.integral_of_le ht_pos.le]
        have hsum_k (k : Fin m) :
            (∑ l : Fin m, ∫ v in Ioc 0 t, ∫ u in Ioc 0 t, K u i k * R (v - u) k l * (K v)ᵀ l j) =
            ∫ v in Ioc 0 t,
              ∑ l : Fin m, ∫ u in Ioc 0 t, K u i k * R (v - u) k l * (K v)ᵀ l j := by
          have hint_v' (l : Fin m) : IntegrableOn
              (fun v ↦ ∫ u in Ioc 0 t, K u i k * R (v - u) k l * (K v)ᵀ l j) (Ioc 0 t) volume := by
            simpa only [← intervalIntegral.integral_of_le ht_pos.le] using hint_v k l
          exact (integral_finsetSum Finset.univ fun l _ ↦ hint_v' l).symm
        have hint_sum_l' (k : Fin m) : IntegrableOn
            (fun v ↦ ∑ l : Fin m, ∫ u in Ioc 0 t, K u i k * R (v - u) k l * (K v)ᵀ l j)
            (Ioc 0 t) volume := by
          simpa only [← intervalIntegral.integral_of_le ht_pos.le] using hint_sum_l k
        simp_rw [hsum_k]
        rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_sum_l' k]
        refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
        have hint_u (k l : Fin m) : IntegrableOn
            (fun u ↦ K u i k * R (v - u) k l * (K v)ᵀ l j) (Ioc 0 t) volume :=
          ((hcont_entry k l).comp
            (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        have hsum_u_k (k : Fin m) :
            (∑ l : Fin m, ∫ u in Ioc 0 t, K u i k * R (v - u) k l * (K v)ᵀ l j) =
            ∫ u in Ioc 0 t, ∑ l : Fin m, K u i k * R (v - u) k l * (K v)ᵀ l j :=
          (integral_finsetSum Finset.univ fun l _ ↦ hint_u k l).symm
        have hint_u_l (k : Fin m) : IntegrableOn
            (fun u ↦ ∑ l : Fin m, K u i k * R (v - u) k l * (K v)ᵀ l j) (Ioc 0 t) volume :=
          integrable_finsetSum Finset.univ fun l _ ↦ hint_u k l
        simp_rw [hsum_u_k]
        rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_u_l k]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [h1]; simp_rw [h2]; exact hsum_v
    ext i j
    rw [TauCeti.covMatrix_apply, covariance_map_fun (hproj_meas i) (hproj_meas j)
        hStilde_gauss.aemeasurable,
      covariance_eq_sub (hStilde_c2 i) (hStilde_c2 j), hStilde_mc i, hStilde_mc j, mul_zero,
      sub_zero]
    have hsplit : (∫ ω, ((fun ω ↦ iteratedOUTildeConv Λ D t ω i) *
          fun ω ↦ iteratedOUTildeConv Λ D t ω j) ω ∂P) =
        ∫ ω, (D t ω i * D t ω j - D t ω i * I ω j - I ω i * D t ω j + I ω i * I ω j) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.mul_apply]
      simp only [iteratedOUTildeConv_def]
      change (D t ω i - I ω i) * (D t ω j - I ω j) = _; ring
    have h1 : Integrable (fun ω ↦ D t ω i * D t ω j) P := (hmem2 t i).integrable_mul (hmem2 t j)
    have h2 : Integrable (fun ω ↦ D t ω i * I ω j) P := (hmem2 t i).integrable_mul (hI_c2 j)
    have h3 : Integrable (fun ω ↦ I ω i * D t ω j) P := (hI_c2 i).integrable_mul (hmem2 t j)
    have h4 : Integrable (fun ω ↦ I ω i * I ω j) P := (hI_c2 i).integrable_mul (hI_c2 j)
    have h12 : ∫ ω, (D t ω i * D t ω j - D t ω i * I ω j) ∂P =
        (∫ ω, D t ω i * D t ω j ∂P) - ∫ ω, D t ω i * I ω j ∂P := integral_sub h1 h2
    have h1_2 : Integrable (fun ω ↦ D t ω i * D t ω j - D t ω i * I ω j) P := by
      simpa only [Pi.sub_def] using h1.sub h2
    have h123 : ∫ ω, (D t ω i * D t ω j - D t ω i * I ω j - I ω i * D t ω j) ∂P =
        (∫ ω, (D t ω i * D t ω j - D t ω i * I ω j) ∂P) - ∫ ω, I ω i * D t ω j ∂P :=
      integral_sub h1_2 h3
    have h1_2_3 : Integrable
        (fun ω ↦ D t ω i * D t ω j - D t ω i * I ω j - I ω i * D t ω j) P := by
      simpa only [Pi.sub_def] using h1_2.sub h3
    have h1234 : ∫ ω, (D t ω i * D t ω j - D t ω i * I ω j - I ω i * D t ω j + I ω i * I ω j) ∂P =
        (∫ ω, (D t ω i * D t ω j - D t ω i * I ω j - I ω i * D t ω j) ∂P) +
          ∫ ω, I ω i * I ω j ∂P :=
      integral_add h1_2_3 h4
    rw [hsplit, h1234, h123, h12, ← hR_eq t t i j, sub_self, hterm_D_I i j, hterm_I_D i j,
      hterm_I_I i j, iteratedOUFiniteCov_def, Matrix.of_apply]

/-- Exact finite-time multivariate Gaussian law $\mathrm{Law}(\widetilde{S}_t)
= \mathcal{N}(0, \Sigma_t)$ for $t \ge 0$ (`foup_arxiv.tex`, Subsection 4.5). -/
theorem map_iteratedOUTildeConv_eq_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    {t : ℝ} (ht : 0 ≤ t) :
    P.map (iteratedOUTildeConv Λ D t) = multivariateGaussian 0 (iteratedOUFiniteCov Λ R t) := by
  obtain ⟨hG, hm⟩ := hasGaussianLaw_iteratedOUTildeConv hΛ hGP hmean hcont hcov ht
  have : IsGaussian (P.map (iteratedOUTildeConv Λ D t)) := hG.isGaussian_map
  have hm' : (P.map (iteratedOUTildeConv Λ D t))[id] = 0 := by
    rw [integral_map hG.aemeasurable aestronglyMeasurable_id]; simpa only [id_eq] using hm
  rw [eq_multivariateGaussian_of_isGaussian _ hm',
    covMatrix_iteratedOUTildeConv hΛ hGP hmean hcont hcov ht]

/-- Exact finite-time multivariate Gaussian law $\mathrm{Law}(S_t)
= \mathcal{N}(0, \mathrm{Cov}(S_t))$ for $t \ge 0$. -/
theorem map_pathwiseStochasticConv_eq_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    {t : ℝ} (ht : 0 ≤ t) :
    P.map (pathwiseStochasticConv Λ D t) =
      multivariateGaussian 0 (TauCeti.covMatrix (P.map (pathwiseStochasticConv Λ D t))) := by
  obtain ⟨hG, hm⟩ := hasGaussianLaw_pathwiseStochasticConv hΛ hGP hmean hcont hcov ht
  have : IsGaussian (P.map (pathwiseStochasticConv Λ D t)) := hG.isGaussian_map
  have hm' : (P.map (pathwiseStochasticConv Λ D t))[id] = 0 := by
    rw [integral_map hG.aemeasurable aestronglyMeasurable_id]; simpa only [id_eq] using hm
  exact eq_multivariateGaussian_of_isGaussian _ hm'

/-- Positive semidefiniteness of `iteratedOUFiniteCov Λ R t` for $t \ge 0$ when realized by a
centered, sample-continuous, stationary Gaussian process. -/
theorem posSemidef_iteratedOUFiniteCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    {t : ℝ} (ht : 0 ≤ t) : (iteratedOUFiniteCov Λ R t).PosSemidef := by
  obtain ⟨hG, _⟩ := hasGaussianLaw_iteratedOUTildeConv hΛ hGP hmean hcont hcov ht
  have : IsGaussian (P.map (iteratedOUTildeConv Λ D t)) := hG.isGaussian_map
  rw [← covMatrix_iteratedOUTildeConv hΛ hGP hmean hcont hcov ht]
  exact TauCeti.posSemidef_covMatrix _ IsGaussian.memLp_two_id

/-! ### 2. Asymptotic Convergence $\Sigma_t \to \Sigma$ and $\mathrm{Cov}(S_t) \to \Sigma$ -/

private lemma tendsto_matrix {α m n R : Type*} {l : Filter α} [TopologicalSpace R]
    {f : α → Matrix m n R} {A : Matrix m n R}
    (h : ∀ i j, Tendsto (fun a ↦ f a i j) l (𝓝 (A i j))) : Tendsto f l (𝓝 A) := by
  change Tendsto (fun a i j ↦ f a i j) l
    (@nhds (m → n → R) Pi.topologicalSpace fun i j ↦ A i j)
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (h i)

/-- Convergence $\Sigma_t \to \Sigma$ as $t \to \infty$ (`foup_arxiv.tex`, Proposition 4.5,
lines 802–808 with repaired $-$ signs and $\mathcal{R}_D(v - u)$). -/
theorem tendsto_iteratedOUFiniteCov_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j) :
    Tendsto (iteratedOUFiniteCov Λ R) atTop (𝓝 (iteratedOULimitCov Λ R)) := by
  obtain ⟨hcontR, ⟨BR, hBR_nn, hBR⟩, _⟩ :=
    continuous_and_bounds_stationary_gaussian hGP hmean hcont hcov
  obtain ⟨hcontK, CK, α, hCK, hα, hK_bd⟩ := continuous_and_bound_iteratedOUKernel hΛ
  let K := iteratedOUKernel Λ
  have hterm1 (i j : Fin m) : Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (R u * (K u)ᵀ) i j)
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), (R u * (K u)ᵀ) i j)) := by
    have hcont1 : Continuous fun u ↦ (R u * (K u)ᵀ) i j :=
      (hcontR.mul hcontK.matrix_transpose).matrix_elem i j
    have hint1 : IntegrableOn (fun u ↦ (R u * (K u)ᵀ) i j) (Ioi (0 : ℝ)) volume := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul
        ((m : ℝ) * BR * CK)).mono' hcont1.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, Matrix.mul_apply]
      calc |∑ k : Fin m, R u i k * (K u)ᵀ k j|
          ≤ ∑ k : Fin m, |R u i k * K u j k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin m, BR * (CK * Real.exp (-α * u)) := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hBR u i k) (hK_bd u hu.le j k) (abs_nonneg _) hBR_nn
        _ = (m : ℝ) * BR * CK * Real.exp (-α * u) := by simp [Finset.sum_const]; ring
    exact intervalIntegral_tendsto_integral_Ioi 0 hint1 tendsto_id
  have hterm2 (i j : Fin m) : Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (K u * R (-u)) i j)
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), (K u * R (-u)) i j)) := by
    have hcont2 : Continuous fun u ↦ (K u * R (-u)) i j :=
      (hcontK.mul (hcontR.comp continuous_neg)).matrix_elem i j
    have hint2 : IntegrableOn (fun u ↦ (K u * R (-u)) i j) (Ioi (0 : ℝ)) volume := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul
        ((m : ℝ) * CK * BR)).mono' hcont2.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, Matrix.mul_apply]
      calc |∑ k : Fin m, K u i k * R (-u) k j|
          ≤ ∑ k : Fin m, |K u i k * R (-u) k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin m, (CK * Real.exp (-α * u)) * BR := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hK_bd u hu.le i k) (hBR (-u) k j) (abs_nonneg _) (by positivity)
        _ = (m : ℝ) * CK * BR * Real.exp (-α * u) := by simp [Finset.sum_const]; ring
    exact intervalIntegral_tendsto_integral_Ioi 0 hint2 tendsto_id
  have hterm3 (i j : Fin m) : Tendsto (fun t : ℝ ↦
      ∫ v in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, (K u * R (v - u) * (K v)ᵀ) i j)
      atTop (𝓝 (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (K u * R (v - u) * (K v)ᵀ) i j)) := by
    let G (v u : ℝ) : ℝ := (K u * R (v - u) * (K v)ᵀ) i j
    have hG_cont : Continuous fun p : ℝ × ℝ ↦ G p.1 p.2 :=
      (((hcontK.comp continuous_snd).mul
        (hcontR.comp (continuous_fst.sub continuous_snd))).mul
          ((hcontK.comp continuous_fst).matrix_transpose)).matrix_elem i j
    let M : ℝ := (m : ℝ) ^ 2 * CK ^ 2 * BR
    have hM : 0 ≤ M := by positivity
    have hG_bd {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) :
        |G v u| ≤ M * Real.exp (-α * u) * Real.exp (-α * v) := by
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      calc |∑ a : Fin m, ∑ b : Fin m, K u i b * R (v - u) b a * K v j a|
          ≤ ∑ a : Fin m, ∑ b : Fin m, |K u i b * R (v - u) b a * K v j a| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _ : Fin m, ∑ _ : Fin m,
              (CK * Real.exp (-α * u)) * BR * (CK * Real.exp (-α * v)) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
              rw [abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hK_bd u hu i b) (hBR (v - u) b a)
                (abs_nonneg _) (by positivity)) (hK_bd v hv j a) (abs_nonneg _) (by positivity)
        _ = M * Real.exp (-α * u) * Real.exp (-α * v) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
            ring
    have hGu_int {v : ℝ} (hv : 0 ≤ v) : IntegrableOn (fun u ↦ G v u) (Ioi (0 : ℝ)) volume :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul (M * Real.exp (-α * v))).mono'
        (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
          rw [Real.norm_eq_abs]; exact (hG_bd hv hu.le).trans_eq (by ring))
    let E₀ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-α * u)
    have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun u ↦ (Real.exp_pos _).le
    let H (t v : ℝ) : ℝ := Set.indicator (Ioc 0 t) (fun w ↦ ∫ u in (0 : ℝ)..t, G w u) v
    have hH_eq {t : ℝ} (ht : 0 ≤ t) :
        (∫ v in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, G v u) = ∫ v in Ioi (0 : ℝ), H t v := by
      rw [intervalIntegral.integral_of_le ht]
      symm
      dsimp only [H]
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    have hH_meas (t : ℝ) : AEStronglyMeasurable (H t) (volume.restrict (Ioi (0 : ℝ))) :=
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hG_cont 0 t).measurable.indicator measurableSet_Ioc).aestronglyMeasurable
    have hH_bd : ∀ᶠ t in atTop, ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
        ‖H t v‖ ≤ (M * E₀) * Real.exp (-α * v) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [Real.norm_eq_abs]; dsimp only [H]
      by_cases hvt : v ∈ Ioc 0 t
      · rw [Set.indicator_of_mem hvt]
        calc |∫ u in (0 : ℝ)..t, G v u|
            ≤ ∫ u in (0 : ℝ)..t, |G v u| :=
              intervalIntegral.abs_integral_le_integral_abs (a := 0) (b := t) ht
          _ ≤ ∫ u in (0 : ℝ)..t, (M * Real.exp (-α * v)) * Real.exp (-α * u) :=
              intervalIntegral.integral_mono_on ht
                ((hG_cont.comp (continuous_const.prodMk continuous_id)).abs.intervalIntegrable 0 t)
                ((Real.continuous_exp.comp (continuous_const_mul (-α))).const_mul _
                  |>.intervalIntegrable 0 t)
                fun u hu ↦ (hG_bd hv.le hu.1).trans_eq (by ring)
          _ ≤ ∫ u in Ioi (0 : ℝ), (M * Real.exp (-α * v)) * Real.exp (-α * u) := by
              rw [intervalIntegral.integral_of_le ht]
              exact setIntegral_mono_set
                ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul _)
                (Eventually.of_forall fun _ ↦ by positivity) Ioc_subset_Ioi_self.eventuallySubset
          _ = (M * E₀) * Real.exp (-α * v) := by rw [integral_const_mul]; dsimp only [E₀]; ring
      · rw [Set.indicator_of_notMem hvt, abs_zero]; positivity
    have hH_lim : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
        Tendsto (fun t ↦ H t v) atTop (𝓝 (∫ u in Ioi (0 : ℝ), G v u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      refine (intervalIntegral_tendsto_integral_Ioi 0 (hGu_int hv.le) tendsto_id).congr' ?_
      filter_upwards [eventually_ge_atTop v] with t ht
      have hvt : v ∈ Ioc 0 t := ⟨hv, ht⟩
      dsimp only [H]; rw [Set.indicator_of_mem hvt]; rfl
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (fun v ↦ (M * E₀) * Real.exp (-α * v)) (Eventually.of_forall hH_meas) hH_bd
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul (M * E₀)) hH_lim
    exact hdom.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hH_eq ht).symm)
  refine tendsto_matrix fun i j ↦ ?_
  simp_rw [iteratedOUFiniteCov_def, iteratedOULimitCov_def, Matrix.of_apply]
  exact ((tendsto_const_nhds.sub (hterm1 i j)).sub (hterm2 i j)).add (hterm3 i j)

/-- Positive semidefiniteness of `iteratedOULimitCov Λ R` when realized by a centered,
sample-continuous, stationary Gaussian process. -/
theorem posSemidef_iteratedOULimitCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j) :
    (iteratedOULimitCov Λ R).PosSemidef := by
  have hlim := tendsto_iteratedOUFiniteCov_atTop hΛ hGP hmean hcont hcov
  have hpsd (t : ℝ) (ht : 0 ≤ t) := posSemidef_iteratedOUFiniteCov hΛ hGP hmean hcont hcov ht
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · have htr := (continuous_id.matrix_transpose.tendsto _).comp hlim
    exact tendsto_nhds_unique (htr.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (hpsd t ht).isHermitian.eq)) hlim
  · exact ge_of_tendsto (((continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const)).tendsto (iteratedOULimitCov Λ R)).comp hlim)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hpsd t ht).dotProduct_mulVec_nonneg x)

/-- Covariance convergence $\mathrm{Cov}(S_t) \to \Sigma$ as $t \to \infty$
(`foup_arxiv.tex`, Subsection 4.5, lines 794–808). -/
theorem tendsto_covMatrix_pathwiseStochasticConv_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j) :
    Tendsto (fun t : ℝ ↦ TauCeti.covMatrix (P.map (pathwiseStochasticConv Λ D t)))
      atTop (𝓝 (iteratedOULimitCov Λ R)) := by
  have := hGP.isProbabilityMeasure
  obtain ⟨K, α, hK, hα, hdec⟩ := linearDriftFlow_exp_decay hΛ
  obtain ⟨hc, _⟩ := stationary_gaussian_coord_props hGP hmean hcov
  have hD0_2 : MemLp (D 0) 2 P := (hGP.hasGaussianLaw_eval 0).memLp_two
  have hD0_sq : Integrable (fun ω ↦ ‖D 0 ω‖ ^ 2) P := hD0_2.integrable_norm_pow (by simp)
  have hlim_fin := tendsto_iteratedOUFiniteCov_atTop hΛ hGP hmean hcont hcov
  refine tendsto_matrix fun i j ↦ ?_
  have hfin_ij : Tendsto (fun t : ℝ ↦ iteratedOUFiniteCov Λ R t i j) atTop
      (𝓝 (iteratedOULimitCov Λ R i j)) :=
    ((continuous_id.matrix_elem i j).tendsto _).comp hlim_fin
  have hdiff : Tendsto (fun t : ℝ ↦
      TauCeti.covMatrix (P.map (pathwiseStochasticConv Λ D t)) i j -
        iteratedOUFiniteCov Λ R t i j) atTop (𝓝 0) := by
    let E₀ (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) := linearDriftFlow Λ t (D 0 ω)
    have hE₀_mem2 (t : ℝ) : MemLp (E₀ t) 2 P :=
      ((NormedSpace.exp (-t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ)).comp_memLp'
        hD0_2).ae_eq (Eventually.of_forall fun ω ↦ (linearDriftFlow_def Λ t (D 0 ω)).symm)
    have hE₀_c2 (t : ℝ) (k : Fin m) : MemLp (fun ω ↦ E₀ t ω k) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (hE₀_mem2 t)
    have hE₀_sq (t : ℝ) (ht : 0 ≤ t) (k : Fin m) :
        ∫ ω, (E₀ t ω k) ^ 2 ∂P ≤ (K * Real.exp (-α * t)) ^ 2 * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P := by
      have hint1 : Integrable (fun ω ↦ (E₀ t ω k) ^ 2) P := by
        simpa only [Real.norm_eq_abs, sq_abs] using (hE₀_c2 t k).integrable_norm_pow (by simp)
      refine (integral_mono hint1 (hD0_sq.const_mul _) fun ω ↦ ?_).trans_eq
        (integral_const_mul _ _)
      have h1 : |E₀ t ω k| ≤ K * Real.exp (-α * t) * ‖D 0 ω‖ :=
        (PiLp.norm_apply_le (E₀ t ω) k).trans (hdec t ht (D 0 ω))
      rw [← sq_abs (E₀ t ω k), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    let B : ℝ := max (|iteratedOULimitCov Λ R i i| + 1) (|iteratedOULimitCov Λ R j j| + 1)
    have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
    have hStilde_bdd : ∀ᶠ t in atTop,
        iteratedOUFiniteCov Λ R t i i ≤ B ∧ iteratedOUFiniteCov Λ R t j j ≤ B := by
      have hbi : Tendsto (fun t ↦ iteratedOUFiniteCov Λ R t i i) atTop
          (𝓝 (iteratedOULimitCov Λ R i i)) :=
        ((continuous_id.matrix_elem i i).tendsto _).comp hlim_fin
      have hbj : Tendsto (fun t ↦ iteratedOUFiniteCov Λ R t j j) atTop
          (𝓝 (iteratedOULimitCov Λ R j j)) :=
        ((continuous_id.matrix_elem j j).tendsto _).comp hlim_fin
      filter_upwards [hbi.eventually (Metric.ball_mem_nhds _ one_pos),
        hbj.eventually (Metric.ball_mem_nhds _ one_pos)] with t hti htj
      rw [Real.dist_eq, abs_lt] at hti htj
      exact ⟨le_trans (by linarith [le_abs_self (iteratedOULimitCov Λ R i i)]) (le_max_left _ _),
        le_trans (by linarith [le_abs_self (iteratedOULimitCov Λ R j j)]) (le_max_right _ _)⟩
    have hC_lim : Tendsto (fun t : ℝ ↦
        2 * Real.sqrt (B * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P) * (K * Real.exp (-α * t)) +
          (K * Real.exp (-α * t)) ^ 2 * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      have hdec_lim := tendsto_const_mul_exp_neg_atTop K hα
      simpa using ((hdec_lim.const_mul _).add ((hdec_lim.pow 2).mul_const _))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ hC_lim)
    filter_upwards [eventually_ge_atTop (0 : ℝ), hStilde_bdd] with t ht hBt
    obtain ⟨hS_gauss, hS_mean⟩ := hasGaussianLaw_pathwiseStochasticConv hΛ hGP hmean hcont hcov ht
    obtain ⟨hStilde_gauss, hStilde_mean⟩ :=
      hasGaussianLaw_iteratedOUTildeConv hΛ hGP hmean hcont hcov ht
    have hS_mc (k : Fin m) : ∫ ω, pathwiseStochasticConv Λ D t ω k ∂P = 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hS_gauss.integrable).trans
        (by rw [hS_mean, map_zero])
    have hStilde_mc (k : Fin m) : ∫ ω, iteratedOUTildeConv Λ D t ω k ∂P = 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hStilde_gauss.integrable).trans
        (by rw [hStilde_mean, map_zero])
    have hS_c2 (k : Fin m) : MemLp (fun ω ↦ pathwiseStochasticConv Λ D t ω k) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hS_gauss.memLp_two
    have hStilde_c2 (k : Fin m) : MemLp (fun ω ↦ iteratedOUTildeConv Λ D t ω k) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hStilde_gauss.memLp_two
    have hproj_m (k : Fin m) {μ : Measure (EuclideanSpace ℝ (Fin m))} :
        AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin m) ↦ z k) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable
    have hcov_S : TauCeti.covMatrix (P.map (pathwiseStochasticConv Λ D t)) i j =
        ∫ ω, pathwiseStochasticConv Λ D t ω i * pathwiseStochasticConv Λ D t ω j ∂P := by
      rw [TauCeti.covMatrix_apply, covariance_map_fun (hproj_m i) (hproj_m j) hS_gauss.aemeasurable,
        covariance_eq_sub (hS_c2 i) (hS_c2 j), hS_mc i, hS_mc j, mul_zero, sub_zero]
      rfl
    have hcov_Stilde (a b : Fin m) : iteratedOUFiniteCov Λ R t a b =
        ∫ ω, iteratedOUTildeConv Λ D t ω a * iteratedOUTildeConv Λ D t ω b ∂P := by
      rw [← covMatrix_iteratedOUTildeConv hΛ hGP hmean hcont hcov ht, TauCeti.covMatrix_apply,
        covariance_map_fun (hproj_m a) (hproj_m b) hStilde_gauss.aemeasurable,
        covariance_eq_sub (hStilde_c2 a) (hStilde_c2 b), hStilde_mc a, hStilde_mc b, mul_zero,
        sub_zero]
      rfl
    have hsplit : (fun ω ↦ pathwiseStochasticConv Λ D t ω i * pathwiseStochasticConv Λ D t ω j) =
        fun ω ↦ iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j -
          iteratedOUTildeConv Λ D t ω i * E₀ t ω j - E₀ t ω i * iteratedOUTildeConv Λ D t ω j +
          E₀ t ω i * E₀ t ω j := funext fun ω ↦ by
      have h1 : pathwiseStochasticConv Λ D t ω i = iteratedOUTildeConv Λ D t ω i - E₀ t ω i := by
        rw [pathwiseStochasticConv_eq_iteratedOUTildeConv_sub]; rfl
      have h2 : pathwiseStochasticConv Λ D t ω j = iteratedOUTildeConv Λ D t ω j - E₀ t ω j := by
        rw [pathwiseStochasticConv_eq_iteratedOUTildeConv_sub]; rfl
      rw [h1, h2]; ring
    have hi1 : Integrable
        (fun ω ↦ iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j) P :=
      (hStilde_c2 i).integrable_mul (hStilde_c2 j)
    have hi2 : Integrable (fun ω ↦ iteratedOUTildeConv Λ D t ω i * E₀ t ω j) P :=
      (hStilde_c2 i).integrable_mul (hE₀_c2 t j)
    have hi3 : Integrable (fun ω ↦ E₀ t ω i * iteratedOUTildeConv Λ D t ω j) P :=
      (hE₀_c2 t i).integrable_mul (hStilde_c2 j)
    have hi4 : Integrable (fun ω ↦ E₀ t ω i * E₀ t ω j) P :=
      (hE₀_c2 t i).integrable_mul (hE₀_c2 t j)
    have hi12 : ∫ ω, (iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j -
          iteratedOUTildeConv Λ D t ω i * E₀ t ω j) ∂P =
        (∫ ω, iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j ∂P) -
          ∫ ω, iteratedOUTildeConv Λ D t ω i * E₀ t ω j ∂P := integral_sub hi1 hi2
    have hi1_2 : Integrable (fun ω ↦
        iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j -
          iteratedOUTildeConv Λ D t ω i * E₀ t ω j) P := by
      simpa only [Pi.sub_def] using hi1.sub hi2
    have hi123 : ∫ ω, (iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j -
          iteratedOUTildeConv Λ D t ω i * E₀ t ω j - E₀ t ω i * iteratedOUTildeConv Λ D t ω j) ∂P =
        (∫ ω, (iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j -
          iteratedOUTildeConv Λ D t ω i * E₀ t ω j) ∂P) -
          ∫ ω, E₀ t ω i * iteratedOUTildeConv Λ D t ω j ∂P :=
      integral_sub hi1_2 hi3
    have hi1_2_3 : Integrable (fun ω ↦
        iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j -
          iteratedOUTildeConv Λ D t ω i * E₀ t ω j -
          E₀ t ω i * iteratedOUTildeConv Λ D t ω j) P := by
      simpa only [Pi.sub_def] using hi1_2.sub hi3
    have hi1234 : ∫ ω, (iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j -
          iteratedOUTildeConv Λ D t ω i * E₀ t ω j - E₀ t ω i * iteratedOUTildeConv Λ D t ω j +
          E₀ t ω i * E₀ t ω j) ∂P =
        (∫ ω, (iteratedOUTildeConv Λ D t ω i * iteratedOUTildeConv Λ D t ω j -
          iteratedOUTildeConv Λ D t ω i * E₀ t ω j - E₀ t ω i * iteratedOUTildeConv Λ D t ω j) ∂P) +
          ∫ ω, E₀ t ω i * E₀ t ω j ∂P :=
      integral_add hi1_2_3 hi4
    rw [hcov_S, hsplit, hi1234, hi123, hi12, ← hcov_Stilde i j]
    have hcs (a b : Fin m) (ha : iteratedOUFiniteCov Λ R t a a ≤ B) :
        |∫ ω, iteratedOUTildeConv Λ D t ω a * E₀ t ω b ∂P| ≤
          Real.sqrt (B * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P) * (K * Real.exp (-α * t)) := by
      have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (hStilde_c2 a) (hE₀_c2 t b)
      have hStilde_a : ∫ ω, iteratedOUTildeConv Λ D t ω a ^ 2 ∂P ≤ B := by
        simpa only [sq] using (hcov_Stilde a a).symm.trans_le ha
      have hprod_le : (∫ ω, iteratedOUTildeConv Λ D t ω a * E₀ t ω b ∂P) ^ 2 ≤
          (B * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P) * (K * Real.exp (-α * t)) ^ 2 :=
        hsq.trans ((mul_le_mul hStilde_a (hE₀_sq t ht b) (integral_nonneg fun _ ↦ sq_nonneg _)
          hB_nn).trans_eq (by ring))
      have hrt := Real.sqrt_le_sqrt hprod_le
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (mul_nonneg hB_nn (integral_nonneg fun _ ↦
        sq_nonneg _)), Real.sqrt_sq (mul_nonneg hK.le (Real.exp_nonneg _))] at hrt
    have hcs4 : |∫ ω, E₀ t ω i * E₀ t ω j ∂P| ≤
        (K * Real.exp (-α * t)) ^ 2 * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P := by
      have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (hE₀_c2 t i) (hE₀_c2 t j)
      have hprod_le : (∫ ω, E₀ t ω i * E₀ t ω j ∂P) ^ 2 ≤
          ((K * Real.exp (-α * t)) ^ 2 * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P) ^ 2 :=
        hsq.trans ((mul_le_mul (hE₀_sq t ht i) (hE₀_sq t ht j)
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans_eq (by ring))
      have hrt := Real.sqrt_le_sqrt hprod_le
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt
    rw [Real.norm_eq_abs]
    calc |iteratedOUFiniteCov Λ R t i j - ∫ ω, iteratedOUTildeConv Λ D t ω i * E₀ t ω j ∂P -
            ∫ ω, E₀ t ω i * iteratedOUTildeConv Λ D t ω j ∂P +
            ∫ ω, E₀ t ω i * E₀ t ω j ∂P - iteratedOUFiniteCov Λ R t i j|
        = |-(∫ ω, iteratedOUTildeConv Λ D t ω i * E₀ t ω j ∂P) -
            (∫ ω, E₀ t ω i * iteratedOUTildeConv Λ D t ω j ∂P) +
            ∫ ω, E₀ t ω i * E₀ t ω j ∂P| := by congr 1; ring
      _ ≤ |∫ ω, iteratedOUTildeConv Λ D t ω i * E₀ t ω j ∂P| +
            |∫ ω, E₀ t ω i * iteratedOUTildeConv Λ D t ω j ∂P| +
            |∫ ω, E₀ t ω i * E₀ t ω j ∂P| := by
          have ha1 := abs_add_le
            (-(∫ ω, iteratedOUTildeConv Λ D t ω i * E₀ t ω j ∂P) -
              ∫ ω, E₀ t ω i * iteratedOUTildeConv Λ D t ω j ∂P)
            (∫ ω, E₀ t ω i * E₀ t ω j ∂P)
          have ha2 := abs_add_le
            (-(∫ ω, iteratedOUTildeConv Λ D t ω i * E₀ t ω j ∂P))
            (-(∫ ω, E₀ t ω i * iteratedOUTildeConv Λ D t ω j ∂P))
          rw [← sub_eq_add_neg, abs_neg, abs_neg] at ha2
          linarith
      _ ≤ Real.sqrt (B * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P) * (K * Real.exp (-α * t)) +
            Real.sqrt (B * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P) * (K * Real.exp (-α * t)) +
            (K * Real.exp (-α * t)) ^ 2 * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P := by
          gcongr
          · exact hcs i j hBt.1
          · simpa only [mul_comm (E₀ t _ i)] using hcs j i hBt.2
      _ = 2 * Real.sqrt (B * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P) * (K * Real.exp (-α * t)) +
            (K * Real.exp (-α * t)) ^ 2 * ∫ ω, ‖D 0 ω‖ ^ 2 ∂P := by ring
  simpa using hdiff.add hfin_ij

end IteratedGaussianCov

end Papers.arxiv_2502_07911

end
