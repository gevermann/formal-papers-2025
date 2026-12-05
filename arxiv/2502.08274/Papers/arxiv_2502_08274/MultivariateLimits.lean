module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kuba,
   "A note on mixed Poisson distributions", arXiv:2502.08274 (v1),
   https://arxiv.org/abs/2502.08274v1. Original paper copyright (c) 2025 Markus Kuba, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2502_08274.MultivariateDefs
public import Papers.arxiv_2502_08274.MixedPoissonDefs
public import Papers.arxiv_2502_08274.MixedPoissonCoupling
public import Papers.arxiv_2502_08274.PoissonCentralMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2502_08274.Theorem1
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Multivariate Mixed Poisson Scaling Limits, CLT, MGF, and Partial-Subset Limit

Formalization of Section 3 of Markus Kuba, *A note on mixed Poisson distributions*
(`arXiv:2502.08274v1`): coordinatewise Chebyshev bounds, convergence in probability/distribution,
joint mixed moments, multivariate CLT on `EuclideanSpace ℝ (Fin m)`, multivariate MGF limits with
errata counterexamples, `partialMvMixLaw`, and an `m = 2` non-vacuity witness.

## Main declarations
- `mv_chebyshev_bound_coord`, `tendsto_inf'_atTop_iff`, `mv_div_tendstoInMeasure`,
  `mv_div_tendstoInDistribution`, `integrable_prod_pow_of_integrable_pow`,
  `integral_mv_div_prod_pow`, `mv_div_tendsto_joint_moments`, `charFun_mv_sqrt_mul_div_sub`,
  `tendsto_charFun_mv_sqrt_mul_div_sub`, `mv_tendstoInDistribution_sqrt_mul_div_sub`,
  `mv_tendstoInDistribution_sqrt_mul_div_sub_of_inf'`, `mgf_mv_div_sub`,
  `mgf_mv_sqrt_mul_div_sub`, `mgf_multivariateNormalDiagMixture_map`,
  `tendsto_mgf_mv_sqrt_mul_div_sub`, `errata_mv_exp_taylor_and_mgf_ne`, `partialMvMixLaw`,
  `partialMvMixLaw_def`, `charFun_partialMvMixLaw_map`,
  `tendstoInDistribution_partial_mv_mixedPoisson`, `nonvacuity_multivariateLimits`.

## Source correspondence
`MomSeqLimit.tex` (`arXiv:2502.08274v1`), lines 385–415.

## Formalization Notes
1. Line 406 prints $e^{t_k/\rho_k} - 1 = t_k/\rho_k - t_k^2/(2\rho_k) + \mathcal{O}(\rho_k^{-3/2})$
   instead of $t_k/\rho_k + t_k^2/(2\rho_k^2) + \mathcal{O}(\rho_k^{-3})$.
2. Line 411 prints $\mathbb{E}(\exp(\sum_{k=1}^m -t_k^2/2))(1 + o(1))$ with the wrong sign and
   omitting $X_k$ inside $\mathbb{E}(\exp(\sum_{k=1}^m X_k t_k^2/2))$.
-/

public section

noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Nat ProbabilityTheory Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2502_08274

private lemma isProbMap {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance

/-! ### Section 1: Chebyshev bound, convergence in probability/distribution, and joint moments -/

/-- Coordinatewise Chebyshev concentration bound for multivariate mixed Poisson vectors. -/
theorem mv_chebyshev_bound_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    {j : Fin m} {a : ℝ} (hρ : 0 < ρ j) (ha : 0 < a) (hX_nn : 0 ≤ᵐ[P] fun ω ↦ X ω j)
    (hX_int : Integrable (fun ω ↦ X ω j) P)
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P) :
    P.real {ω | a ≤ |(Y ω j : ℝ) / ρ j - X ω j|} ≤ (∫ ω, X ω j ∂P) / (ρ j * a ^ 2) :=
  theorem1_chebyshev_bound hρ ha hX_nn hX_int (hasCondDistrib_eval_of_hasCondDistrib_mv h j)

/-- Minimum scale tends to `atTop` iff every coordinate scale tends to `atTop` (`[NeZero m]`). -/
theorem tendsto_inf'_atTop_iff {ι : Type*} {l : Filter ι} {m : ℕ} [NeZero m] {ρ : ι → Fin m → ℝ} :
    Tendsto (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (ρ i)) l atTop ↔
      ∀ j : Fin m, Tendsto (fun i ↦ ρ i j) l atTop :=
  ⟨fun h j ↦ tendsto_atTop_mono (fun i ↦ Finset.inf'_le (ρ i) (Finset.mem_univ j)) h,
    fun h ↦ tendsto_atTop.mpr fun C ↦ (eventually_all.mpr fun j ↦
      (tendsto_atTop.mp (h j)) C).mono fun _ hi ↦ Finset.le_inf' _ _ fun j _ ↦ hi j⟩

/-- Multivariate convergence in probability of `Y i ω j / ρ i j` to `X ω j`. -/
theorem mv_div_tendstoInMeasure {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : ι → Ω → Fin m → ℕ} {l : Filter ι}
    {ρ : ι → Fin m → ℝ} (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j)
    (hX_int : ∀ j, Integrable (fun ω ↦ X ω j) P) (hρ : ∀ j, Tendsto (fun i ↦ ρ i j) l atTop)
    (hY : ∀ᶠ i in l, HasCondDistrib (Y i) X
      (multivariatePoissonRateKernel fun j ↦ (ρ i j).toNNReal) P) :
    TendstoInMeasure P (fun i ω j ↦ (Y i ω j : ℝ) / ρ i j) l X := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro a ha
  have hterm (j : Fin m) : Tendsto (fun i ↦ (∫ ω, X ω j ∂P) / (ρ i j * a ^ 2)) l (𝓝 0) := by
    rw [show (fun i ↦ (∫ ω, X ω j ∂P) / (ρ i j * a ^ 2)) = fun i ↦ ((∫ ω, X ω j ∂P) / a ^ 2) *
      (ρ i j)⁻¹ from funext fun i ↦ by ring, ← mul_zero ((∫ ω, X ω j ∂P) / a ^ 2)]
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (hρ j))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j)
  filter_upwards [eventually_all.mpr fun j ↦ (hρ j).eventually (eventually_gt_atTop 0), hY]
    with i hi_pos hYi
  refine ((measureReal_mono fun ω hω ↦ by
    by_contra hm; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hm
    exact not_le_of_gt ((pi_norm_lt_iff ha).mpr fun j ↦ by simpa using hm j)
      (Set.mem_ofPred_eq.mp hω)).trans (measureReal_iUnion_fintype_le fun j : Fin m ↦
        {ω | a ≤ |(Y i ω j : ℝ) / ρ i j - X ω j|})).trans
    (Finset.sum_le_sum fun j _ ↦ mv_chebyshev_bound_coord (hi_pos j) ha (hX_nn j) (hX_int j) hYi)

/-- Multivariate convergence in distribution of `Y i ω j / ρ i j` to `X` along `l`. -/
theorem mv_div_tendstoInDistribution {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : ι → Ω → Fin m → ℕ}
    {l : Filter ι} [l.IsCountablyGenerated] {ρ : ι → Fin m → ℝ} (hX : AEMeasurable X P)
    (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j) (hX_int : ∀ j, Integrable (fun ω ↦ X ω j) P)
    (hρ : ∀ j, Tendsto (fun i ↦ ρ i j) l atTop) (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hY : ∀ᶠ i in l, HasCondDistrib (Y i) X
      (multivariatePoissonRateKernel fun j ↦ (ρ i j).toNNReal) P) :
    TendstoInDistribution (fun i ω j ↦ (Y i ω j : ℝ) / ρ i j) l X (fun _ ↦ P) P :=
  (mv_div_tendstoInMeasure hX_nn hX_int hρ hY).tendstoInDistribution_of_aemeasurable
    (fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ (Measurable.of_discrete.comp_aemeasurable
      ((measurable_pi_apply j).comp_aemeasurable (hY_meas i))).div_const (ρ i j)) hX

/-- Finite coordinate polynomial moments imply integrability of `ω ↦ ∏ j, X ω j ^ α j`. -/
theorem integrable_prod_pow_of_integrable_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} (hX : AEMeasurable X P)
    (hX_mom : ∀ (k : ℕ) (j : Fin m), Integrable (fun ω ↦ X ω j ^ k) P) (α : Fin m → ℕ) :
    Integrable (fun ω ↦ ∏ j : Fin m, X ω j ^ α j) P := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const 1
  · let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    refine (integrable_finsetSum Finset.univ fun j _ ↦ (hX_mom (α j * m) j).norm).mono'
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦ (((measurable_pi_apply
        j).comp_aemeasurable hX).pow_const (α j)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin m ↦ ‖X ω j‖₊ ^ α j) Finset.univ_nonempty
    rw [Real.norm_eq_abs, abs_prod]
    exact (by simpa only [NNReal.coe_prod, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, abs_pow,
        ← pow_mul] using (show ((∏ j : Fin m, ‖X ω j‖₊ ^ α j : ℝ≥0) : ℝ) ≤
          (((‖X ω j₀‖₊ ^ α j₀) ^ m : ℝ≥0) : ℝ) by exact_mod_cast
          (Finset.prod_le_prod fun j hj ↦ hj₀ j hj).trans_eq (by simp)) :
        ∏ j : Fin m, |X ω j ^ α j| ≤ ‖X ω j₀ ^ (α j₀ * m)‖).trans (Finset.single_le_sum
      (f := fun j ↦ ‖X ω j ^ (α j * m)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j₀))

/-- Exact finite-scale joint moment formula for `(Y · j / ρ j)`. -/
theorem integral_mv_div_prod_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    (hX : AEMeasurable X P) (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j)
    (hX_mom : ∀ (k : ℕ) (j : Fin m), Integrable (fun ω ↦ X ω j ^ k) P) (hρ : ∀ j, 0 < ρ j)
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun j ↦ (ρ j).toNNReal) P)
    (α : Fin m → ℕ) :
    ∫ ω, ∏ j : Fin m, ((Y ω j : ℝ) / ρ j) ^ α j ∂P =
      ∑ k : (j : Fin m) → Fin (α j + 1),
        (∏ j : Fin m, (Nat.stirlingSecond (α j) (k j : ℕ) : ℝ) * (ρ j)⁻¹ ^ (α j - k j)) *
          ∫ ω, ∏ j : Fin m, X ω j ^ (k j : ℕ) ∂P := by
  let c (j : Fin m) (k : ℕ) : ℝ := (Nat.stirlingSecond (α j) k : ℝ) * (ρ j)⁻¹ ^ (α j - k)
  let hfun (j : Fin m) (n : ℕ) : ℝ := ((n : ℝ) / ρ j) ^ α j
  let f : (Fin m → ℝ) × (Fin m → ℕ) → ℝ := fun p ↦ ∏ j : Fin m, hfun j (p.2 j)
  have hf_meas : Measurable f := by fun_prop
  have hinner_eq : ∀ᵐ ω ∂P, (∫ ℓ : Fin m → ℕ, f (X ω, ℓ)
      ∂multivariatePoissonRateKernel (fun j ↦ (ρ j).toNNReal) (X ω)) =
      ∏ j : Fin m, ∑ k : Fin (α j + 1), c j k * X ω j ^ (k : ℕ) :=
    (ae_all_iff.mpr hX_nn).mono fun ω hω ↦ by
      rw [multivariatePoissonRateKernel_apply]
      change (∫ ℓ : Fin m → ℕ, ∏ j, hfun j (ℓ j) ∂_) = _
      rw [integral_fin_nat_prod_eq_prod hfun]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ c j k * X ω j ^ k) (α j + 1),
        show (fun n : ℕ ↦ hfun j n) = fun n : ℕ ↦ (ρ j)⁻¹ ^ α j * (n : ℝ) ^ α j from funext
          fun n ↦ by simp only [hfun, div_eq_mul_inv, mul_pow, mul_comm],
        integral_const_mul, integral_pow_poissonMeasure_eq_eval_touchardPoly, eval_touchardPoly,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hpow : (ρ j)⁻¹ ^ α j * ρ j ^ k = (ρ j)⁻¹ ^ (α j - k) := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (hρ j).ne', one_pow, mul_one]
      rw [show (((ρ j).toNNReal * Real.toNNReal (X ω j) : ℝ≥0) : ℝ) = ρ j * X ω j from by
        simp [Real.coe_toNNReal (ρ j) (hρ j).le, Real.coe_toNNReal (X ω j) (hω j)], mul_pow]
      dsimp only [c]; rw [← hpow]; ring
  have hprod_sum (ω : Ω) : (∏ j : Fin m, ∑ k : Fin (α j + 1), c j k * X ω j ^ (k : ℕ)) =
      ∑ k : (j : Fin m) → Fin (α j + 1), (∏ j : Fin m, c j (k j)) *
        ∏ j : Fin m, X ω j ^ (k j : ℕ) :=
    (Fintype.prod_sum _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib)
  have hsum_int : Integrable (fun ω ↦ ∑ k : (j : Fin m) → Fin (α j + 1),
      (∏ j : Fin m, c j (k j)) * ∏ j : Fin m, X ω j ^ (k j : ℕ)) P := integrable_finsetSum _
    fun k _ ↦ (integrable_prod_pow_of_integrable_pow hX hX_mom fun j ↦ (k j : ℕ)).const_mul _
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P :=
    (integrable_multivariatePoissonRateKernel_iff h hf_meas).mpr
      ⟨ae_of_all _ fun x ↦ by
        rw [multivariatePoissonRateKernel_apply]; refine Integrable.fin_nat_prod fun j ↦ ?_
        have hp := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
          ((ρ j).toNNReal * Real.toNNReal (x j)) (Nat.cast_nonneg (α j))
        simp_rw [Real.rpow_natCast] at hp
        simpa only [hfun, div_eq_mul_inv, mul_pow, mul_comm] using hp.const_mul ((ρ j)⁻¹ ^ α j),
       hsum_int.congr (hinner_eq.mono fun ω hω ↦ by
        dsimp only; rw [show (fun ℓ : Fin m → ℕ ↦ ‖f (X ω, ℓ)‖) = fun ℓ ↦ f (X ω, ℓ) from funext
          fun ℓ ↦ Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦
            pow_nonneg (div_nonneg (Nat.cast_nonneg _) (hρ j).le) _), hω, hprod_sum])⟩
  exact (integral_multivariatePoissonRateKernel h hf_meas hf_int).trans (by
    rw [integral_congr_ae (hinner_eq.mono fun ω hω ↦ hω.trans (hprod_sum ω)),
      integral_finsetSum Finset.univ fun k _ ↦
        (integrable_prod_pow_of_integrable_pow hX hX_mom fun j ↦ (k j : ℕ)).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _)

/-- Joint mixed-moment convergence of `(Y i ω j / ρ i j)` to `X ω j` along `l`. -/
theorem mv_div_tendsto_joint_moments {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : ι → Ω → Fin m → ℕ}
    {l : Filter ι} {ρ : ι → Fin m → ℝ} (hX : AEMeasurable X P) (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j)
    (hX_mom : ∀ (k : ℕ) (j : Fin m), Integrable (fun ω ↦ X ω j ^ k) P)
    (hρ : ∀ j, Tendsto (fun i ↦ ρ i j) l atTop) (hY : ∀ᶠ i in l, HasCondDistrib (Y i) X
      (multivariatePoissonRateKernel fun j ↦ (ρ i j).toNNReal) P) (α : Fin m → ℕ) :
    Tendsto (fun i ↦ ∫ ω, ∏ j : Fin m, ((Y i ω j : ℝ) / ρ i j) ^ α j ∂P) l
      (𝓝 (∫ ω, ∏ j : Fin m, X ω j ^ α j ∂P)) := by
  let k₀ : (j : Fin m) → Fin (α j + 1) := fun j ↦ Fin.last (α j)
  let coeff (i : ι) (k : (j : Fin m) → Fin (α j + 1)) : ℝ :=
    ∏ j : Fin m, (Nat.stirlingSecond (α j) (k j : ℕ) : ℝ) * (ρ i j)⁻¹ ^ (α j - k j)
  have hcoeff (k : (j : Fin m) → Fin (α j + 1)) :
      Tendsto (fun i ↦ coeff i k) l (𝓝 (if k = k₀ then 1 else 0)) := by
    rw [show (if k = k₀ then (1 : ℝ) else 0) = ∏ j : Fin m, if k j = k₀ j then 1 else 0 from by
      by_cases hk : k = k₀
      · simp [hk]
      · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hk; simp only [hk, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm]
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    by_cases hkj : k j = k₀ j
    · simp [hkj, k₀, Nat.stirlingSecond_self, tendsto_const_nhds]
    · have hlt : (k j : ℕ) < α j :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (k j).isLt) fun h ↦ hkj (Fin.ext h)
      simpa only [hkj, ↓reduceIte, mul_zero, Function.comp_def,
          zero_pow (Nat.sub_ne_zero_of_lt hlt)] using
        (tendsto_const_nhds (x := (Nat.stirlingSecond (α j) (k j : ℕ) : ℝ))).mul
          ((tendsto_inv_atTop_zero.comp (hρ j)).pow (α j - (k j : ℕ)))
  refine (show Tendsto (fun i ↦ ∑ k : (j : Fin m) → Fin (α j + 1),
      coeff i k * ∫ ω, ∏ j : Fin m, X ω j ^ (k j : ℕ) ∂P) l
      (𝓝 (∫ ω, ∏ j : Fin m, X ω j ^ α j ∂P)) by
    rw [← show (∑ k : (j : Fin m) → Fin (α j + 1), (if k = k₀ then (1 : ℝ) else 0) *
        ∫ ω, ∏ j : Fin m, X ω j ^ (k j : ℕ) ∂P) = ∫ ω, ∏ j : Fin m, X ω j ^ α j ∂P by simp [k₀]]
    exact tendsto_finsetSum Finset.univ fun k _ ↦ (hcoeff k).mul tendsto_const_nhds).congr'
    ((eventually_all.mpr fun j ↦ (hρ j).eventually (eventually_gt_atTop 0)).mp
      (hY.mono fun i hYi hi_pos ↦ (integral_mv_div_prod_pow hX hX_nn hX_mom hi_pos hYi α).symm))

/-! ### Section 2: Multivariate characteristic function and Central Limit Theorem -/

private lemma sqrt_div_self {ρ : ℝ} (hρ : 0 < ρ) : Real.sqrt ρ / ρ = 1 / Real.sqrt ρ := by
  rw [div_eq_div_iff hρ.ne' (Real.sqrt_pos.mpr hρ).ne', Real.mul_self_sqrt hρ.le, one_mul]

private lemma tendsto_scaled_exp_sub (α : ℂ) :
    Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * (Complex.exp (α / (Real.sqrt ρ : ℂ)) - 1) -
      α * (Real.sqrt ρ : ℂ)) atTop (𝓝 (α ^ 2 / 2)) := by
  have hsqrt : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_id
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_const_nhds.div_atTop hsqrt : Tendsto (fun ρ : ℝ ↦ ‖α‖ / Real.sqrt ρ) _ _)
      |>.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_const_nhds.div_atTop hsqrt : Tendsto (fun ρ : ℝ ↦ ‖α‖ ^ 3 / Real.sqrt ρ) _ _)
      |>.eventually (gt_mem_nhds hε)] with ρ hρ hrat hcub
  set z : ℂ := α / (Real.sqrt ρ : ℂ)
  have hb := Complex.exp_bound (show ‖z‖ ≤ 1 from by
    simpa [z, Real.norm_of_nonneg (Real.sqrt_nonneg ρ)] using hrat.le) (n := 3) (by decide)
  rw [show ∑ m ∈ Finset.range 3, z ^ m / m.factorial = 1 + z + z ^ 2 / 2 by
    simp [Finset.sum_range_succ, Nat.factorial]] at hb
  rw [dist_eq_norm, show (ρ : ℂ) * (Complex.exp z - 1) - α * (Real.sqrt ρ : ℂ) - α ^ 2 / 2 =
      (ρ : ℂ) * (Complex.exp z - (1 + z + z ^ 2 / 2)) from by
    have hsq : (ρ : ℂ) = (Real.sqrt ρ : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hρ.le).symm
    dsimp only [z]; rw [hsq]; field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne']
    ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) 3)
    (by norm_num [Nat.factorial]))) hρ.le).trans_lt (lt_of_eq_of_lt ?_ hcub)
  simp only [z, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ρ), div_pow,
    show Real.sqrt ρ ^ 3 = Real.sqrt ρ ^ 2 * Real.sqrt ρ by ring, Real.sq_sqrt hρ.le]
  field_simp [(Real.sqrt_pos.mpr hρ).ne']

private lemma aemeasurable_partialScaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (S : Finset (Fin m)) {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun k ↦
      if k ∈ S then Real.sqrt (ρ k) * ((Y ω k : ℝ) / ρ k - X ω k) else (Y ω k : ℝ))) P :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun k ↦ by
      have hYk : AEMeasurable (fun ω ↦ (Y ω k : ℝ)) P :=
        Measurable.of_discrete.comp_aemeasurable ((measurable_pi_apply k).comp_aemeasurable hY)
      by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte]
      · exact ((hYk.div_const _).sub ((measurable_pi_apply k).comp_aemeasurable hX)).const_mul _
      · exact hYk)

private lemma charFun_mv_coord_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j) (h : HasCondDistrib Y X
      (multivariatePoissonRateKernel fun j ↦ (ρ j).toNNReal) P)
    (t : EuclideanSpace ℝ (Fin m)) (g : Fin m → ℝ → ℕ → ℝ) (psi : Fin m → ℝ → ℂ)
    (hg_meas : Measurable fun p : (Fin m → ℝ) × (Fin m → ℕ) ↦
      ∑ k : Fin m, t k * g k (p.1 k) (p.2 k))
    (hW_ae : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun k ↦ g k (X ω k) (Y ω k))) P)
    (heval : ∀ k x, 0 ≤ x → ∫ n : ℕ, Complex.exp (((t k * g k x n : ℝ) : ℂ) * Complex.I)
      ∂poissonMeasure ((ρ k).toNNReal * Real.toNNReal x) = Complex.exp (psi k x)) :
    charFun (P.map fun ω ↦ WithLp.toLp 2 (fun k ↦ g k (X ω k) (Y ω k))) t =
      ∫ ω, Complex.exp (∑ k : Fin m, psi k (X ω k)) ∂P := by
  let f : (Fin m → ℝ) × (Fin m → ℕ) → ℂ := fun p ↦
    Complex.exp (((∑ k : Fin m, t k * g k (p.1 k) (p.2 k) : ℝ) : ℂ) * Complex.I)
  have hf_meas : Measurable f := (Complex.continuous_exp.measurable).comp
    ((Complex.continuous_ofReal.measurable.comp hg_meas).mul_const Complex.I)
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P := (integrable_const (1 : ℝ)).mono'
    (hf_meas.comp_aemeasurable h.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simp only [f]; rw [Complex.norm_exp_ofReal_mul_I])
  let _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  rw [charFun_apply, integral_map hW_ae (by fun_prop), show (fun ω ↦ Complex.exp
      (⟪WithLp.toLp 2 (fun k ↦ g k (X ω k) (Y ω k)), t⟫ * Complex.I)) = fun ω ↦ f (X ω, Y ω) from
      funext fun ω ↦ by simp only [f, PiLp.inner_apply]; rfl,
    ← integral_map h.aemeasurable hf_meas.aestronglyMeasurable,
    show P.map (fun ω ↦ (X ω, Y ω)) = _ from h.map_eq, Measure.integral_compProd (h.map_eq ▸
      (integrable_map_measure hf_meas.aestronglyMeasurable h.aemeasurable).mpr hf_int),
    integral_map h.aemeasurable_fst
      (hf_meas.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable]
  refine integral_congr_ae ((ae_all_iff.mpr hX_nn).mono fun ω hω ↦ by
    dsimp only; rw [multivariatePoissonRateKernel_apply]
    let hfun (k : Fin m) (n : ℕ) : ℂ := Complex.exp (((t k * g k (X ω k) n : ℝ) : ℂ) * Complex.I)
    rw [show (fun ℓ : Fin m → ℕ ↦ f (X ω, ℓ)) = fun ℓ ↦ ∏ k : Fin m, hfun k (ℓ k) from funext
        fun ℓ ↦ by simp only [f, hfun, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum],
      integral_fin_nat_prod_eq_prod hfun, Finset.prod_congr rfl fun k _ ↦ heval k (X ω k) (hω k),
      ← Complex.exp_sum])

private lemma integral_poisson_mul_char (rate : ℝ≥0) (t : ℝ) :
    ∫ n : ℕ, Complex.exp ((((n : ℝ) * t : ℝ) : ℂ) * Complex.I) ∂poissonMeasure rate =
      Complex.exp ((rate : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) - 1)) := by
  have hc := ProbabilityTheory.charFun_map_cast_poissonMeasure rate t
  rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at hc
  rwa [show (fun n : ℕ ↦ Complex.exp ((((n : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
      fun m : ℕ ↦ Complex.exp ((t : ℂ) * (m : ℂ) * Complex.I) by ext n; congr 1; push_cast; ring]

private lemma integral_poisson_sqrt_char (r t x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    ∫ n : ℕ, Complex.exp (((t * (Real.sqrt r * ((n : ℝ) / r - x)) : ℝ) : ℂ) * Complex.I)
        ∂poissonMeasure (r.toNNReal * Real.toNNReal x) =
      Complex.exp ((x : ℂ) * ((r : ℂ) * (Complex.exp (Complex.I * (t : ℂ) /
        (Real.sqrt r : ℂ)) - 1) - Complex.I * (t : ℂ) * (Real.sqrt r : ℂ))) := by
  have hdiv : (Real.sqrt r : ℂ) / (r : ℂ) = 1 / (Real.sqrt r : ℂ) := by
    exact_mod_cast sqrt_div_self hr
  rw [show (fun n : ℕ ↦ Complex.exp (((t * (Real.sqrt r * ((n : ℝ) / r - x)) : ℝ) : ℂ) *
      Complex.I)) = fun n : ℕ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (Real.sqrt r : ℂ) * (x : ℂ)))
        * Complex.exp ((((n : ℝ) * (t / Real.sqrt r) : ℝ) : ℂ) * Complex.I) from funext fun n ↦ by
      rw [← Complex.exp_add]; congr 1; push_cast
      rw [show (t : ℂ) * ((Real.sqrt r : ℂ) * ((n : ℂ) / (r : ℂ) - (x : ℂ))) * Complex.I =
        Complex.I * (t : ℂ) * (n : ℂ) * ((Real.sqrt r : ℂ) / (r : ℂ)) -
          Complex.I * (t : ℂ) * (Real.sqrt r : ℂ) * (x : ℂ) by ring, hdiv]; ring,
    integral_const_mul, integral_poisson_mul_char _ (t / Real.sqrt r), ← Complex.exp_add]
  congr 1; rw [show ((r.toNNReal * Real.toNNReal x : ℝ≥0) : ℂ) = (r : ℂ) * (x : ℂ) from by
      exact_mod_cast (by simp [Real.coe_toNNReal r hr.le, Real.coe_toNNReal x hx] :
        ((r.toNNReal * Real.toNNReal x : ℝ≥0) : ℝ) = r * x),
    show ((t / Real.sqrt r : ℝ) : ℂ) * Complex.I = Complex.I * (t : ℂ) / (Real.sqrt r : ℂ) from by
      push_cast; ring]; ring

private lemma tendsto_charFun_partial_aux {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ k ∉ S, 0 ≤ c k) {X : Ω → Fin m → ℝ} (hX : AEMeasurable X P)
    (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k) {l : Filter ι} {ρ : ι → Fin m → ℝ}
    (hρ_top : ∀ k ∈ S, Tendsto (fun i ↦ ρ i k) l atTop)
    (hρ_const : ∀ k ∉ S, ∀ᶠ i in l, ρ i k = c k) {Y : ι → Ω → Fin m → ℕ}
    (hY : ∀ᶠ i in l, HasCondDistrib (Y i) X
      (multivariatePoissonRateKernel fun k ↦ (ρ i k).toNNReal) P)
    (t : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun i ↦ charFun (P.map fun ω ↦ WithLp.toLp 2 (fun k ↦
        if k ∈ S then Real.sqrt (ρ i k) * ((Y i ω k : ℝ) / ρ i k - X ω k)
        else (Y i ω k : ℝ))) t) l
      (𝓝 (∫ ω, Complex.exp (∑ k : Fin m, (X ω k : ℂ) * if k ∈ S then -((t k : ℂ) ^ 2) / 2
        else (c k : ℂ) * (Complex.exp ((t k : ℂ) * Complex.I) - 1)) ∂P)) := by
  let g₀ (r : Fin m → ℝ) (k : Fin m) : ℂ := if k ∈ S then (r k : ℂ) *
      (Complex.exp (Complex.I * (t k : ℂ) / (Real.sqrt (r k) : ℂ)) - 1) -
        Complex.I * (t k : ℂ) * (Real.sqrt (r k) : ℂ)
    else (c k : ℂ) * (Complex.exp ((t k : ℂ) * Complex.I) - 1)
  have hρS_pos : ∀ᶠ i in l, ∀ k ∈ S, 0 < ρ i k := eventually_all.mpr fun k ↦ if hk : k ∈ S then
    ((hρ_top k hk).eventually (eventually_gt_atTop 0)).mono fun _ h _ ↦ h
    else Eventually.of_forall fun _ hm ↦ absurd hm hk
  have hρSc_eq : ∀ᶠ i in l, ∀ k ∉ S, ρ i k = c k := eventually_all.mpr fun k ↦ if hk : k ∈ S then
    Eventually.of_forall fun _ hn ↦ absurd hk hn else (hρ_const k hk).mono fun _ h _ ↦ h
  have hchar_eq : ∀ᶠ i in l, charFun (P.map fun ω ↦ WithLp.toLp 2 (fun k ↦
      if k ∈ S then Real.sqrt (ρ i k) * ((Y i ω k : ℝ) / ρ i k - X ω k) else (Y i ω k : ℝ))) t =
      ∫ ω, Complex.exp (∑ k : Fin m, (X ω k : ℂ) * g₀ (ρ i) k) ∂P := by
    filter_upwards [hρS_pos, hρSc_eq, hY] with i hi_pos hi_eq hYi
    refine charFun_mv_coord_map hX_nn hYi t
      (fun k x n ↦ if k ∈ S then Real.sqrt (ρ i k) * ((n : ℝ) / ρ i k - x) else (n : ℝ))
      (fun k x ↦ (x : ℂ) * g₀ (ρ i) k) (by fun_prop)
      (aemeasurable_partialScaled S hX hYi.aemeasurable_snd) fun k x hx ↦ ?_
    by_cases hk : k ∈ S
    · simpa only [g₀, hk, ↓reduceIte] using
        integral_poisson_sqrt_char (ρ i k) (t k) x (hi_pos k hk) hx
    · simp only [g₀, hk, ↓reduceIte, hi_eq k hk]
      have h0 := integral_poisson_mul_char ((c k).toNNReal * Real.toNNReal x) (t k)
      rw [show (fun n : ℕ ↦ Complex.exp (((t k * (n : ℝ) : ℝ) : ℂ) * Complex.I)) = fun n : ℕ ↦
          Complex.exp ((((n : ℝ) * t k : ℝ) : ℂ) * Complex.I) from funext fun n ↦ by
            congr 1; push_cast; ring, h0]
      congr 1; push_cast; rw [Real.coe_toNNReal (c k) (hc k hk), Real.coe_toNNReal x hx]; ring
  let l' : Filter (Fin m → ℝ) := Filter.pi fun k : Fin m ↦ if k ∈ S then atTop else pure (c k)
  have _ (k : Fin m) : (if k ∈ S then (atTop : Filter ℝ) else pure (c k)).IsCountablyGenerated := by
    by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte] <;> infer_instance
  have hpi_tend : Tendsto ρ l l' := Filter.tendsto_pi.mpr fun k ↦ by
    by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte]
    exacts [hρ_top k hk, tendsto_pure.mpr (hρ_const k hk)]
  have htk (k : Fin m) (hk : k ∈ S) : Tendsto (fun r : Fin m → ℝ ↦ r k) l' atTop := by
    simpa only [hk, ↓reduceIte, id_eq] using Filter.tendsto_pi.mp (tendsto_id : Tendsto id l' l') k
  have hrS : ∀ᶠ r : Fin m → ℝ in l', ∀ k ∈ S, 0 ≤ r k := eventually_all.mpr fun k ↦ if hk : k ∈ S
    then ((htk k hk).eventually (eventually_ge_atTop (0 : ℝ))).mono fun _ hr _ ↦ hr
    else Eventually.of_forall fun _ hm ↦ absurd hm hk
  have hF_pi : Tendsto (fun r : Fin m → ℝ ↦
      ∫ ω, Complex.exp (∑ k : Fin m, (X ω k : ℂ) * g₀ r k) ∂P) l'
      (𝓝 (∫ ω, Complex.exp (∑ k : Fin m, (X ω k : ℂ) * if k ∈ S then -((t k : ℂ) ^ 2) / 2
        else (c k : ℂ) * (Complex.exp ((t k : ℂ) * Complex.I) - 1)) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
      (Eventually.of_forall fun r ↦ (Complex.continuous_exp.measurable.comp_aemeasurable
        ((Finset.aemeasurable_sum Finset.univ fun k _ ↦
          (Complex.continuous_ofReal.measurable.comp_aemeasurable
            ((measurable_pi_apply k).comp_aemeasurable hX)).mul_const (g₀ r k)).congr
              (ae_of_all _ fun ω ↦ by simp [Finset.sum_apply]))).aestronglyMeasurable)
      ?_ (integrable_const (1 : ℝ)) ?_
    · refine hrS.mono fun r hr_nn ↦ (ae_all_iff.mpr hX_nn).mono fun ω hω ↦ ?_
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_sum]
      refine Finset.sum_nonpos fun k _ ↦ ?_
      rw [show ((X ω k : ℂ) * g₀ r k).re = X ω k * (g₀ r k).re by simp]
      refine mul_nonpos_of_nonneg_of_nonpos (hω k) ?_
      by_cases hk : k ∈ S <;> simp only [g₀, hk, ↓reduceIte, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re, Complex.I_re,
        Complex.I_im, mul_zero]
      · rw [show Complex.I * (t k : ℂ) / (Real.sqrt (r k) : ℂ) = ((t k / Real.sqrt (r k) : ℝ) : ℂ)
          * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
        exact mul_nonpos_of_nonneg_of_nonpos (hr_nn k hk) (sub_nonpos.mpr (Real.cos_le_one _))
      · rw [Complex.exp_ofReal_mul_I_re]
        exact mul_nonpos_of_nonneg_of_nonpos (hc k hk) (sub_nonpos.mpr (Real.cos_le_one _))
    · refine ae_of_all _ fun ω ↦ (Complex.continuous_exp.tendsto _).comp
          (tendsto_finsetSum Finset.univ fun k _ ↦ (tendsto_const_nhds (x := (X ω k : ℂ))).mul ?_)
      by_cases hk : k ∈ S
      · simp only [g₀, hk, ↓reduceIte]
        have hc_exp := tendsto_scaled_exp_sub (Complex.I * (t k : ℂ))
        rw [mul_pow, Complex.I_sq, neg_one_mul] at hc_exp; exact hc_exp.comp (htk k hk)
      · simp only [g₀, hk, ↓reduceIte]; exact tendsto_const_nhds
  exact (hF_pi.comp hpi_tend).congr' (hchar_eq.mono fun _ h ↦ h.symm)

/-- Exact `charFun` of `WithLp.toLp 2 (fun j ↦ √(ρ j) * ((Y ω j : ℝ) / ρ j - X ω j))`. -/
theorem charFun_mv_sqrt_mul_div_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 < ρ j) (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j) (h : HasCondDistrib Y X
      (multivariatePoissonRateKernel fun j ↦ (ρ j).toNNReal) P) (t : EuclideanSpace ℝ (Fin m)) :
    charFun (P.map fun ω ↦
        WithLp.toLp 2 (fun j ↦ Real.sqrt (ρ j) * ((Y ω j : ℝ) / ρ j - X ω j))) t =
      ∫ ω, Complex.exp (∑ k : Fin m, (X ω k : ℂ) * ((ρ k : ℂ) *
        (Complex.exp (Complex.I * (t k : ℂ) / (Real.sqrt (ρ k) : ℂ)) - 1) -
          Complex.I * (t k : ℂ) * (Real.sqrt (ρ k) : ℂ))) ∂P :=
  charFun_mv_coord_map hX_nn h t (fun k x n ↦ Real.sqrt (ρ k) * ((n : ℝ) / ρ k - x))
    (fun k x ↦ (x : ℂ) * ((ρ k : ℂ) * (Complex.exp (Complex.I * (t k : ℂ) /
      (Real.sqrt (ρ k) : ℂ)) - 1) - Complex.I * (t k : ℂ) * (Real.sqrt (ρ k) : ℂ)))
    (by fun_prop) (by simpa only [Finset.mem_univ, ↓reduceIte] using
      aemeasurable_partialScaled Finset.univ h.aemeasurable_fst h.aemeasurable_snd)
    fun k x hx ↦ integral_poisson_sqrt_char (ρ k) (t k) x (hρ k) hx

/-- Unconditional convergence of `charFun` to
`charFun (multivariateNormalDiagMixture (P.map X)) t`. -/
theorem tendsto_charFun_mv_sqrt_mul_div_sub {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : ι → Ω → Fin m → ℕ}
    {l : Filter ι} {ρ : ι → Fin m → ℝ} (hX : AEMeasurable X P)
    (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k) (hρ : ∀ k, Tendsto (fun i ↦ ρ i k) l atTop)
    (hY : ∀ᶠ i in l, HasCondDistrib (Y i) X (multivariatePoissonRateKernel fun k ↦
      (ρ i k).toNNReal) P) (t : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun i ↦ charFun (P.map fun ω ↦
        WithLp.toLp 2 (fun j ↦ Real.sqrt (ρ i j) * ((Y i ω j : ℝ) / ρ i j - X ω j))) t)
      l (𝓝 (charFun (multivariateNormalDiagMixture (P.map X)) t)) := by
  have h := tendsto_charFun_partial_aux Finset.univ 0 (fun _ hk ↦ absurd (Finset.mem_univ _) hk)
    hX hX_nn (fun k _ ↦ hρ k) (fun _ hk ↦ absurd (Finset.mem_univ _) hk) hY t
  rw [charFun_multivariateNormalDiagMixture_map hX hX_nn t]
  simp only [Finset.mem_univ, ↓reduceIte] at h
  rwa [show (∫ ω, Complex.exp (∑ k : Fin m, (X ω k : ℂ) * (-((t k : ℂ) ^ 2) / 2)) ∂P) =
      ∫ ω, Complex.exp (-∑ k : Fin m, (t k : ℂ) ^ 2 * (X ω k : ℂ) / 2) ∂P from
    integral_congr_ae (ae_of_all _ fun ω ↦ congrArg Complex.exp
      (by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring))] at h

private lemma tendstoInDistribution_of_tendsto_charFun_const {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {l : Filter ι} [l.IsCountablyGenerated]
    {Z : ι → Ω → EuclideanSpace ℝ (Fin m)} (hZ_ae : ∀ i, AEMeasurable (Z i) P)
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hchar : ∀ t, Tendsto (fun i ↦ charFun (P.map (Z i)) t) l (𝓝 (charFun μ t))) :
    TendstoInDistribution Z l (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (fun _ ↦ P) μ :=
  (MeasureTheory.tendstoInDistribution_iff_forall_seq_tendsto hZ_ae aemeasurable_id).mpr
    fun u hu ↦ MeasureTheory.TendstoInDistribution.of_tendsto_charFun (fun n ↦ hZ_ae (u n))
      aemeasurable_id fun t ↦ by
        simpa only [Measure.map_id, Function.comp_def] using (hchar t).comp hu

/-- Unconditional multivariate CLT on `EuclideanSpace ℝ (Fin m)` toward
`multivariateNormalDiagMixture`. -/
theorem mv_tendstoInDistribution_sqrt_mul_div_sub {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : ι → Ω → Fin m → ℕ}
    {l : Filter ι} [l.IsCountablyGenerated] {ρ : ι → Fin m → ℝ} (hX : AEMeasurable X P)
    (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k) (hρ : ∀ k, Tendsto (fun i ↦ ρ i k) l atTop)
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (hY : ∀ᶠ i in l, HasCondDistrib (Y i) X
      (multivariatePoissonRateKernel fun k ↦ (ρ i k).toNNReal) P) :
    TendstoInDistribution (fun i ω ↦ WithLp.toLp 2 (fun j ↦ Real.sqrt (ρ i j) *
      ((Y i ω j : ℝ) / ρ i j - X ω j))) l (id : EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin m)) (fun _ ↦ P) (multivariateNormalDiagMixture (P.map X)) := by
  let _ := isProbMap hX
  exact tendstoInDistribution_of_tendsto_charFun_const (fun i ↦ by
    simpa only [Finset.mem_univ, ↓reduceIte] using
      aemeasurable_partialScaled Finset.univ hX (hY_meas i))
    (tendsto_charFun_mv_sqrt_mul_div_sub hX hX_nn hρ hY)

/-- Corollary of `mv_tendstoInDistribution_sqrt_mul_div_sub` under `inf' ρ → atTop`
(`[NeZero m]`). -/
theorem mv_tendstoInDistribution_sqrt_mul_div_sub_of_inf' {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} [NeZero m] {X : Ω → Fin m → ℝ}
    {Y : ι → Ω → Fin m → ℕ} {l : Filter ι} [l.IsCountablyGenerated] {ρ : ι → Fin m → ℝ}
    (hX : AEMeasurable X P) (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k)
    (hρ : Tendsto (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (ρ i)) l atTop)
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (hY : ∀ᶠ i in l, HasCondDistrib (Y i) X
      (multivariatePoissonRateKernel fun k ↦ (ρ i k).toNNReal) P) :
    TendstoInDistribution (fun i ω ↦ WithLp.toLp 2 (fun j ↦ Real.sqrt (ρ i j) *
      ((Y i ω j : ℝ) / ρ i j - X ω j))) l (id : EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin m)) (fun _ ↦ P) (multivariateNormalDiagMixture (P.map X)) :=
  mv_tendstoInDistribution_sqrt_mul_div_sub hX hX_nn (tendsto_inf'_atTop_iff.mp hρ) hY_meas hY

/-! ### Section 3: Multivariate MGF identities, convergence, and errata -/

/-- Exact MGF identity for `ω ↦ ∑ k, t k * ((Y ω k : ℝ) / ρ k - X ω k)` at parameter `1`. -/
theorem mgf_mv_div_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k)
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun k ↦ (ρ k).toNNReal) P)
    (t : Fin m → ℝ) (hint : Integrable (fun ω ↦
      Real.exp (∑ k : Fin m, X ω k * (ρ k * (Real.exp (t k / ρ k) - 1) - t k))) P) :
    Integrable (fun ω ↦ Real.exp (∑ k : Fin m, t k * ((Y ω k : ℝ) / ρ k - X ω k))) P ∧
      mgf (fun ω ↦ ∑ k : Fin m, t k * ((Y ω k : ℝ) / ρ k - X ω k)) P 1 =
        ∫ ω, Real.exp (∑ k : Fin m, X ω k * (ρ k * (Real.exp (t k / ρ k) - 1) - t k)) ∂P := by
  let f : (Fin m → ℝ) × (Fin m → ℕ) → ℝ :=
    fun p ↦ Real.exp (∑ k : Fin m, t k * ((p.2 k : ℝ) / ρ k - p.1 k))
  have hf_meas : Measurable f := by fun_prop
  have hinner (x : Fin m → ℝ) : Integrable (fun ℓ ↦ f (x, ℓ))
      (multivariatePoissonRateKernel (fun k ↦ (ρ k).toNNReal) x) ∧ ∫ ℓ, f (x, ℓ)
        ∂multivariatePoissonRateKernel (fun k ↦ (ρ k).toNNReal) x = ∏ k : Fin m, Real.exp
          (-(t k * x k)) * Real.exp ((((ρ k).toNNReal * Real.toNNReal (x k) : ℝ≥0) : ℝ) *
            (Real.exp (t k / ρ k) - 1)) := by
    let gfun (k : Fin m) (n : ℕ) : ℝ := Real.exp (-(t k * x k)) * Real.exp ((t k / ρ k) * n)
    rw [multivariatePoissonRateKernel_apply, show (fun ℓ ↦ f (x, ℓ)) = fun ℓ ↦
        ∏ k : Fin m, gfun k (ℓ k) from funext fun ℓ ↦ by
      simp only [f, gfun, ← Real.exp_add, ← Real.exp_sum]
      exact congrArg Real.exp (sum_congr rfl fun k _ ↦ by ring)]
    refine ⟨Integrable.fin_nat_prod fun k ↦ ((integrable_map_measure (g := fun z : ℝ ↦
      Real.exp ((t k / ρ k) * z)) (by fun_prop) Measurable.of_discrete.aemeasurable).mp
        (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure _ _)).const_mul _, ?_⟩
    rw [integral_fin_nat_prod_eq_prod gfun]; refine prod_congr rfl fun k _ ↦ ?_
    dsimp only [gfun]; rw [integral_const_mul]; congr 1
    have hmgf := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure
      ((ρ k).toNNReal * Real.toNNReal (x k))) (t k / ρ k)
    rwa [mgf, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at hmgf
  have houter_ae : (fun ω ↦ ∫ ℓ, f (X ω, ℓ) ∂multivariatePoissonRateKernel
      (fun k ↦ (ρ k).toNNReal) (X ω)) =ᵐ[P] fun ω ↦ Real.exp (∑ k : Fin m, X ω k *
        (ρ k * (Real.exp (t k / ρ k) - 1) - t k)) :=
    (ae_all_iff.mpr hX_nn).mono fun ω hω ↦ by
      dsimp only; rw [(hinner (X ω)).2]; simp_rw [← Real.exp_add]; rw [← Real.exp_sum]
      exact congrArg Real.exp (sum_congr rfl fun k _ ↦ by
        simp only [NNReal.coe_mul, Real.coe_toNNReal (ρ k) (hρ k).le,
          Real.coe_toNNReal (X ω k) (hω k)]; ring)
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P :=
    (integrable_multivariatePoissonRateKernel_iff h hf_meas).mpr
      ⟨ae_of_all _ fun x ↦ (hinner x).1, hint.congr (houter_ae.symm.mono fun ω hω ↦ by
        dsimp only; rwa [show (fun ℓ ↦ ‖f (X ω, ℓ)‖) = fun ℓ ↦ f (X ω, ℓ) from
          funext fun ℓ ↦ Real.norm_of_nonneg (Real.exp_nonneg _)])⟩
  refine ⟨hf_int, ?_⟩; rw [mgf]; simp only [one_mul]
  exact (integral_multivariatePoissonRateKernel h hf_meas hf_int).trans
    (integral_congr_ae houter_ae)

/-- Exact MGF identity for `ω ↦ ∑ k, t k * (√(ρ k) * ((Y ω k : ℝ) / ρ k - X ω k))` at `1`. -/
theorem mgf_mv_sqrt_mul_div_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k)
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun k ↦ (ρ k).toNNReal) P)
    (t : Fin m → ℝ) (hint : Integrable (fun ω ↦ Real.exp (∑ k : Fin m, X ω k *
      (ρ k * (Real.exp (t k / Real.sqrt (ρ k)) - 1) - t k * Real.sqrt (ρ k)))) P) :
    Integrable (fun ω ↦ Real.exp (∑ k : Fin m, t k *
      (Real.sqrt (ρ k) * ((Y ω k : ℝ) / ρ k - X ω k)))) P ∧ mgf (fun ω ↦ ∑ k : Fin m,
        t k * (Real.sqrt (ρ k) * ((Y ω k : ℝ) / ρ k - X ω k))) P 1 = ∫ ω, Real.exp (∑ k,
          X ω k * (ρ k * (Real.exp (t k / Real.sqrt (ρ k)) - 1) - t k * Real.sqrt (ρ k))) ∂P := by
  have hdiv (k : Fin m) : t k * Real.sqrt (ρ k) / ρ k = t k / Real.sqrt (ρ k) := by
    rw [mul_div_assoc, sqrt_div_self (hρ k), mul_one_div]
  rw [show (fun ω ↦ ∑ k : Fin m, t k * (Real.sqrt (ρ k) * ((Y ω k : ℝ) / ρ k - X ω k))) =
      fun ω ↦ ∑ k : Fin m, (t k * Real.sqrt (ρ k)) * ((Y ω k : ℝ) / ρ k - X ω k) from
    funext fun ω ↦ sum_congr rfl fun k _ ↦ by ring]
  simpa only [hdiv, mul_assoc] using mgf_mv_div_sub hρ hX_nn h (fun k ↦ t k * Real.sqrt (ρ k))
    (by simpa only [hdiv] using hint)

private def mvNormalDiagKernel {m : ℕ} : Kernel (Fin m → ℝ) (EuclideanSpace ℝ (Fin m)) where
  toFun x := multivariateGaussian 0 (diagonal fun j : Fin m ↦ (Real.toNNReal (x j) : ℝ))
  measurable' := measurable_multivariateGaussian.comp (measurable_const.prodMk
    (Matrix.measurable_iff.mpr fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa only [of_apply, ↓reduceIte, Real.coe_toNNReal'] using
          (measurable_pi_apply (X := fun _ : Fin m ↦ ℝ) i).max measurable_const
      · simp [hij]))

private instance instIsMarkovKernelMvNormalDiagKernel {m : ℕ} :
    IsMarkovKernel (mvNormalDiagKernel (m := m)) := ⟨fun _ ↦ by
  change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance⟩

/-- MGF of `fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ k, t k * z k` at `1` under
`multivariateNormalDiagMixture (P.map X)`. -/
theorem mgf_multivariateNormalDiagMixture_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} (hX : AEMeasurable X P)
    (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k) (t : Fin m → ℝ)
    (hint : Integrable (fun ω ↦ Real.exp (∑ k : Fin m, X ω k * t k ^ 2 / 2)) P) :
    mgf (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ k : Fin m, t k * z k)
        (multivariateNormalDiagMixture (P.map X)) 1 =
      ∫ ω, Real.exp (∑ k : Fin m, X ω k * t k ^ 2 / 2) ∂P := by
  let _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 t
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := ∑ k : Fin m, t k • EuclideanSpace.proj k
  have hL_apply (z : EuclideanSpace ℝ (Fin m)) : L z = ∑ k : Fin m, t k * z k := by
    simp [L, sum_apply, smul_eq_mul]
  have hgauss (x : Fin m → ℝ) : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (1 * ∑ k : Fin m, t k * z k)) (mvNormalDiagKernel x) ∧
      ∫ z : EuclideanSpace ℝ (Fin m), Real.exp (1 * ∑ k : Fin m, t k * z k) ∂mvNormalDiagKernel x
        = Real.exp (∑ k : Fin m, (Real.toNNReal (x k) : ℝ) * t k ^ 2 / 2) := by
    let S : Matrix (Fin m) (Fin m) ℝ := diagonal fun j ↦ (Real.toNNReal (x j) : ℝ)
    change Integrable (fun z ↦ Real.exp (1 * ∑ k, t k * z k)) (multivariateGaussian 0 S) ∧
      ∫ z, Real.exp (1 * ∑ k, t k * z k) ∂multivariateGaussian 0 S = _
    have hmapL : (multivariateGaussian 0 S).map L =
        gaussianReal 0 (∑ k : Fin m, (Real.toNNReal (x k) : ℝ) * t k ^ 2).toNNReal := by
      rw [IsGaussian.map_eq_gaussianReal L, ContinuousLinearMap.integral_comp_id_comm
          IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero,
        show Var[L; multivariateGaussian 0 S] = ∑ k, (Real.toNNReal (x k) : ℝ) * t k ^ 2 from by
          rw [show (L : EuclideanSpace ℝ (Fin m) → ℝ) = fun z ↦ ⟪u, z⟫ from funext fun z ↦ by
              rw [hL_apply, PiLp.inner_apply]; exact sum_congr rfl fun _ _ ↦ by simp [u, mul_comm],
            ← covarianceBilin_self IsGaussian.memLp_two_id u, covarianceBilin_multivariateGaussian
              (PosSemidef.diagonal fun _ ↦ NNReal.coe_nonneg _)]
          simp only [u, dotProduct, mulVec_diagonal]; exact sum_congr rfl fun _ _ ↦ by ring]
    have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ Real.exp (1 * ∑ k : Fin m, t k * z k)) =
        (fun y : ℝ ↦ Real.exp (1 * y)) ∘ L := funext fun z ↦ by simp [hL_apply]
    refine ⟨hfun ▸ (integrable_map_measure (by fun_prop) L.measurable.aemeasurable).mp
      (hmapL ▸ integrable_exp_mul_gaussianReal 1), ?_⟩
    rw [hfun, show ∫ z, ((fun y : ℝ ↦ Real.exp (1 * y)) ∘ L) z ∂multivariateGaussian 0 S =
        ∫ y : ℝ, Real.exp (1 * y) ∂((multivariateGaussian 0 S).map L) from
      (integral_map (f := fun y : ℝ ↦ Real.exp (1 * y))
        L.measurable.aemeasurable (by fun_prop)).symm, hmapL]
    change mgf id (gaussianReal 0 _) 1 = _; rw [mgf_id_gaussianReal]
    dsimp only; rw [zero_mul, zero_add, one_pow, mul_one, Real.coe_toNNReal _
      (sum_nonneg fun k _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)), sum_div]
  have hmeas_nn : Measurable fun x : Fin m → ℝ ↦
      Real.exp (∑ k : Fin m, (Real.toNNReal (x k) : ℝ) * t k ^ 2 / 2) :=
    Real.continuous_exp.measurable.comp (measurable_sum univ fun k _ ↦
      ((NNReal.continuous_coe.measurable.comp
        (measurable_real_toNNReal.comp (measurable_pi_apply k))).mul_const _).div_const 2)
  have hae_nn : (fun ω ↦ Real.exp (∑ k : Fin m, (Real.toNNReal (X ω k) : ℝ) * t k ^ 2 / 2))
      =ᵐ[P] fun ω ↦ Real.exp (∑ k : Fin m, X ω k * t k ^ 2 / 2) :=
    (ae_all_iff.mpr hX_nn).mono fun ω hω ↦ congrArg Real.exp
      (sum_congr rfl fun k _ ↦ by rw [Real.coe_toNNReal (X ω k) (hω k)])
  have hcomp_int : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (1 * ∑ k : Fin m, t k * z k))
      ((mvNormalDiagKernel ∘ₖ Kernel.const Unit (P.map X)) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, Measure.integrable_comp_iff (by fun_prop)]
    exact ⟨ae_of_all _ fun x ↦ (hgauss x).1, ((integrable_map_measure hmeas_nn.aestronglyMeasurable
      hX).mpr (hint.congr hae_nn.symm)).congr (ae_of_all _ fun x ↦ by
        simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using (hgauss x).2.symm)⟩
  rw [mgf, show multivariateNormalDiagMixture (P.map X) = mvNormalDiagKernel ∘ₘ (P.map X) from by
      rw [multivariateNormalDiagMixture_def]; rfl,
    Measure.comp_eq_comp_const_apply, Kernel.integral_comp hcomp_int, Kernel.const_apply,
    show (fun x : Fin m → ℝ ↦ ∫ z : EuclideanSpace ℝ (Fin m), Real.exp (1 * ∑ k, t k * z k)
        ∂mvNormalDiagKernel x) = fun x ↦ Real.exp (∑ k, (Real.toNNReal (x k) : ℝ) * t k ^ 2 / 2)
      from funext fun x ↦ (hgauss x).2, integral_map hX hmeas_nn.aestronglyMeasurable]
  exact integral_congr_ae hae_nn

/-- Multivariate MGF convergence under an exponential-moment condition. -/
theorem tendsto_mgf_mv_sqrt_mul_div_sub {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : ι → Ω → Fin m → ℕ} {l : Filter ι}
    {ρ : ι → Fin m → ℝ} (hX : AEMeasurable X P) (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k)
    (hρ : ∀ k, Tendsto (fun i ↦ ρ i k) l atTop) (hY : ∀ᶠ i in l, HasCondDistrib (Y i) X
      (multivariatePoissonRateKernel fun k ↦ (ρ i k).toNNReal) P) (t : Fin m → ℝ)
    (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (∑ k : Fin m, (t k ^ 2 / 2 + δ) * X ω k)) P) :
    (∀ᶠ i in l, mgf (fun ω ↦ ∑ k : Fin m, t k * (Real.sqrt (ρ i k) *
      ((Y i ω k : ℝ) / ρ i k - X ω k))) P 1 = ∫ ω, Real.exp (∑ k : Fin m, X ω k *
        (ρ i k * (Real.exp (t k / Real.sqrt (ρ i k)) - 1) - t k * Real.sqrt (ρ i k))) ∂P) ∧
    Tendsto (fun i ↦ mgf (fun ω ↦ ∑ k : Fin m, t k * (Real.sqrt (ρ i k) *
      ((Y i ω k : ℝ) / ρ i k - X ω k))) P 1) l (𝓝 (mgf (fun z : EuclideanSpace ℝ (Fin m) ↦
        ∑ k : Fin m, t k * z k) (multivariateNormalDiagMixture (P.map X)) 1)) := by
  obtain ⟨δ, hδ_pos, hδ_int⟩ := hδ
  let c₀ (r : Fin m → ℝ) (k : Fin m) : ℝ :=
    r k * (Real.exp (t k / Real.sqrt (r k)) - 1) - t k * Real.sqrt (r k)
  let piAtTop : Filter (Fin m → ℝ) := Filter.pi fun _ ↦ atTop
  have hc_tend (k : Fin m) : Tendsto (fun r : Fin m → ℝ ↦ c₀ r k) piAtTop (𝓝 (t k ^ 2 / 2)) := by
    have hre := (Complex.continuous_re.tendsto _).comp (tendsto_scaled_exp_sub (t k : ℂ))
    rw [comp_def, show (fun ρ : ℝ ↦ ((ρ : ℂ) * (Complex.exp ((t k : ℂ) / (Real.sqrt ρ : ℂ)) - 1)
        - (t k : ℂ) * (Real.sqrt ρ : ℂ)).re) = fun ρ : ℝ ↦ ρ * (Real.exp (t k / Real.sqrt ρ) - 1)
        - t k * Real.sqrt ρ from funext fun ρ ↦ by
          rw [← Complex.ofReal_div, ← Complex.ofReal_exp]; norm_cast,
      show (((t k : ℂ) ^ 2 / 2 : ℂ).re) = t k ^ 2 / 2 by norm_cast] at hre
    exact hre.comp (tendsto_pi.mp tendsto_id k)
  have hc_le : ∀ᶠ r : Fin m → ℝ in piAtTop, ∀ k : Fin m, c₀ r k ≤ t k ^ 2 / 2 + δ :=
    eventually_all.mpr fun k ↦ (hc_tend k).eventually (ge_mem_nhds (by linarith))
  have hle_exp (a : Fin m → ℝ) (ha : ∀ k, a k ≤ t k ^ 2 / 2 + δ) : ∀ᵐ ω ∂P,
      ‖Real.exp (∑ k : Fin m, X ω k * a k)‖ ≤ Real.exp (∑ k : Fin m, (t k ^ 2 / 2 + δ) * X ω k) :=
    (ae_all_iff.mpr hX_nn).mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      exact sum_le_sum fun k _ ↦ by
        rw [mul_comm (X ω k)]; exact mul_le_mul_of_nonneg_right (ha k) (hω k)
  have hae_exp (a : Fin m → ℝ) : AEStronglyMeasurable (fun ω ↦
      Real.exp (∑ k : Fin m, X ω k * a k)) P := ((aemeasurable_sum univ fun k _ ↦
        ((measurable_pi_apply k).comp_aemeasurable hX).mul_const (a k)).congr
          (ae_of_all _ fun ω ↦ by simp)).exp.aestronglyMeasurable
  have hpi_tend : Tendsto ρ l piAtTop := tendsto_pi.mpr hρ
  have hmgf_eq : ∀ᶠ i in l, mgf (fun ω ↦ ∑ k : Fin m, t k * (Real.sqrt (ρ i k) *
      ((Y i ω k : ℝ) / ρ i k - X ω k))) P 1 = ∫ ω, Real.exp (∑ k, X ω k * c₀ (ρ i) k) ∂P := by
    filter_upwards [eventually_all.mpr fun k ↦ (hρ k).eventually (eventually_gt_atTop 0),
      hY, hpi_tend.eventually hc_le] with i hi_pos hYi hi_le
    exact (mgf_mv_sqrt_mul_div_sub hi_pos hX_nn hYi t
      (hδ_int.mono' (hae_exp (c₀ (ρ i))) (hle_exp (c₀ (ρ i)) hi_le))).2
  have hlimit_int : Integrable (fun ω ↦ Real.exp (∑ k : Fin m, X ω k * t k ^ 2 / 2)) P :=
    (hδ_int.mono' (hae_exp fun k ↦ t k ^ 2 / 2) (hle_exp (fun k ↦ t k ^ 2 / 2)
      fun k ↦ by linarith)).congr (ae_of_all _ fun ω ↦ by dsimp only; simp_rw [mul_div_assoc])
  have hF_pi : Tendsto (fun r : Fin m → ℝ ↦ ∫ ω, Real.exp (∑ k : Fin m, X ω k * c₀ r k) ∂P)
      piAtTop (𝓝 (∫ ω, Real.exp (∑ k : Fin m, X ω k * t k ^ 2 / 2) ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ Real.exp (∑ k : Fin m, (t k ^ 2 / 2 + δ) * X ω k))
      (Eventually.of_forall fun r ↦ hae_exp (c₀ r)) (hc_le.mono fun r hi ↦ hle_exp (c₀ r) hi)
      hδ_int (ae_of_all _ fun ω ↦ by
        have hs := (Real.continuous_exp.tendsto _).comp (tendsto_finsetSum univ fun k _ ↦
          (tendsto_const_nhds (x := X ω k)).mul (hc_tend k))
        rwa [show (∑ k : Fin m, X ω k * (t k ^ 2 / 2)) = ∑ k : Fin m, X ω k * t k ^ 2 / 2 from
          sum_congr rfl fun k _ ↦ (mul_div_assoc _ _ _).symm] at hs)
  rw [mgf_multivariateNormalDiagMixture_map hX hX_nn t hlimit_int]
  exact ⟨hmgf_eq, (hF_pi.comp hpi_tend).congr' (hmgf_eq.mono fun _ h ↦ h.symm)⟩

/-- Counterexamples refuting the two display errors at lines 406 and 411 of `MomSeqLimit.tex`. -/
theorem errata_mv_exp_taylor_and_mgf_ne :
    Real.exp 1 - 1 ≠ 1 - 1 ^ 2 / 2 ∧
    Tendsto (fun ρ : ℝ ↦ ρ * (Real.exp (1 / ρ) - 1 - (1 / ρ - 1 / (2 * ρ)))) atTop (𝓝 (1 / 2)) ∧
    ¬ Tendsto (fun ρ : ℝ ↦ ρ * (Real.exp (1 / ρ) - 1 - (1 / ρ - 1 / (2 * ρ)))) atTop (𝓝 0) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 1 → ℝ) (Y : (Fin 1 → ℝ) → Ω → Fin 1 → ℕ),
      AEMeasurable X P ∧ (∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k) ∧ (∀ ω k, X ω k = 1) ∧
      (∀ r : ℝ, 0 ≤ r → HasCondDistrib (Y (fun _ ↦ r)) X
        (multivariatePoissonRateKernel fun k ↦ ((fun _ : Fin 1 ↦ r) k).toNNReal) P) ∧
      let t : Fin 1 → ℝ := ![2]
      mgf (fun z : EuclideanSpace ℝ (Fin 1) ↦ ∑ k : Fin 1, t k * z k)
          (multivariateNormalDiagMixture (P.map X)) 1 = Real.exp 2 ∧
      Tendsto (fun r : ℝ ↦ mgf (fun ω ↦ ∑ k : Fin 1,
          t k * (Real.sqrt r * ((Y (fun _ ↦ r) ω k : ℝ) / r - X ω k))) P 1)
        atTop (𝓝 (Real.exp 2)) ∧
      (∫ _ω, Real.exp (∑ k : Fin 1, -(t k ^ 2 / 2)) ∂P) = Real.exp (-2) ∧
      Real.exp 2 ≠ Real.exp (-2) := by
  have h1 : Real.exp 1 - 1 ≠ 1 - 1 ^ 2 / 2 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have h2 : Tendsto (fun ρ : ℝ ↦ ρ * (Real.exp (1 / ρ) - 1 - (1 / ρ - 1 / (2 * ρ))))
      atTop (𝓝 (1 / 2)) := by
    have h_one : Tendsto (fun ρ : ℝ ↦ ρ * (Real.exp (1 / ρ) - 1)) atTop (𝓝 1) := by
      simpa [comp_def, one_div] using (Real.hasDerivAt_exp 0).tendsto_slope_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
          ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ inv_ne_zero h.ne'))
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      (h_one.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ by field_simp [hρ.ne']; ring)
  have h3 : ¬ Tendsto (fun ρ : ℝ ↦ ρ * (Real.exp (1 / ρ) - 1 - (1 / ρ - 1 / (2 * ρ))))
      atTop (𝓝 0) := fun h0 ↦ by linarith [tendsto_nhds_unique h2 h0]
  let μX : Measure (Fin 1 → ℝ) := Measure.dirac ![1]
  obtain ⟨Ω, mΩ, P, hP, X₀, Y, hX₀_meas, hX₀_law, _, hcond₀⟩ :=
    exists_mv_cox_hasCondDistrib_family μX fun _ ↦ by rw [EventuallyLE, ae_dirac_eq]; simp
  let X : Ω → Fin 1 → ℝ := fun _ _ ↦ 1
  have hX_ae : X₀ =ᵐ[P] X := by
    rw [EventuallyEq, ae_iff, show {ω | ¬ X₀ ω = X ω} = X₀ ⁻¹' ({![1]}ᶜ) by
      ext ω; simp [X, funext_iff, Fin.forall_fin_one],
      ← Measure.map_apply hX₀_meas (measurableSet_singleton ![1]).compl, hX₀_law.map_eq]; simp [μX]
  have hX_nn : ∀ k : Fin 1, 0 ≤ᵐ[P] fun ω ↦ X ω k := fun _ ↦ ae_of_all _ fun _ ↦ zero_le_one
  have hcond (r : ℝ) (hr : 0 ≤ r) : HasCondDistrib (Y (fun _ ↦ r)) X
      (multivariatePoissonRateKernel fun k ↦ ((fun _ : Fin 1 ↦ r) k).toNNReal) P :=
    let hc := hcond₀ (fun _ ↦ r) fun _ ↦ hr
    let hp : (fun ω ↦ (X₀ ω, Y (fun _ ↦ r) ω)) =ᵐ[P] fun ω ↦ (X ω, Y (fun _ ↦ r) ω) :=
      hX_ae.mono fun _ hω ↦ Prod.ext hω rfl
    ⟨hc.aemeasurable.congr hp,
      by rw [Measure.map_congr hp.symm, hc.map_eq, Measure.map_congr hX_ae]⟩
  let t : Fin 1 → ℝ := ![2]
  have hmgf_lim : mgf (fun z : EuclideanSpace ℝ (Fin 1) ↦ ∑ k : Fin 1, t k * z k)
      (multivariateNormalDiagMixture (P.map X)) 1 = Real.exp 2 := by
    rw [mgf_multivariateNormalDiagMixture_map measurable_const.aemeasurable hX_nn t
      (by simp only [Fin.sum_univ_one, t, cons_val_zero]; exact integrable_const _)]
    simp [t]; norm_num
  have ht := (tendsto_mgf_mv_sqrt_mul_div_sub measurable_const.aemeasurable hX_nn
    (fun _ ↦ tendsto_id) ((eventually_ge_atTop (0 : ℝ)).mono hcond) t
    ⟨1, zero_lt_one, by simp [t]⟩).2
  dsimp only [Function.id_def] at ht; rw [hmgf_lim] at ht
  exact ⟨h1, h2, h3, Ω, mΩ, P, hP, X, Y, measurable_const.aemeasurable, hX_nn, fun _ _ ↦ rfl,
    hcond, hmgf_lim, ht, by simp; norm_num, ne_of_gt (Real.exp_lt_exp.mpr (by norm_num))⟩

/-! ### Section 4: Partial-subset scaling limit (`line 415`) -/

private def partialCoordLaw {m : ℕ} (S : Finset (Fin m)) (c x : Fin m → ℝ) (k : Fin m) :
    Measure ℝ :=
  if k ∈ S then gaussianReal 0 (Real.toNNReal (x k))
  else (poissonMeasure ((c k).toNNReal * Real.toNNReal (x k))).map (Nat.cast : ℕ → ℝ)

private lemma isProb_partialCoord {m : ℕ} (S : Finset (Fin m)) (c x : Fin m → ℝ) (k : Fin m) :
    IsProbabilityMeasure (partialCoordLaw S c x k) := by
  dsimp [partialCoordLaw]; split_ifs
  · infer_instance
  · exact isProbMap Measurable.of_discrete.aemeasurable

private def partialMvMixKernel {m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ) :
    Kernel (Fin m → ℝ) (EuclideanSpace ℝ (Fin m)) where
  toFun x := (Measure.pi (partialCoordLaw S c x)).map (WithLp.toLp 2)
  measurable' := (Measure.measurable_map (WithLp.toLp 2)
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable).comp (by
    have hν (k : Fin m) {s : Set ℝ} (hs : MeasurableSet s) :
        Measurable fun x ↦ partialCoordLaw S c x k s :=
      (Measure.measurable_coe hs).comp (by
        by_cases hk : k ∈ S <;> simp only [partialCoordLaw, hk, ↓reduceIte]
        · exact measurable_gaussianReal.comp (measurable_const.prodMk
            (measurable_real_toNNReal.comp (measurable_pi_apply k)))
        · exact (Measure.measurable_map (Nat.cast : ℕ → ℝ) Measurable.of_discrete).comp
            (TauCeti.Probability.measurable_poissonMeasure.comp (measurable_const.mul
              (measurable_real_toNNReal.comp (measurable_pi_apply k)))))
    rw [Measure.measurable_measure]; intro A hA
    refine MeasurableSpace.induction_on_inter generateFrom_pi.symm
      (IsPiSystem.pi fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)
      (by rintro _ ⟨s, hs, rfl⟩; rw [mem_univ_pi] at hs
          rw [show (fun x : Fin m → ℝ ↦ Measure.pi (partialCoordLaw S c x) (Set.univ.pi s)) =
              fun x ↦ ∏ k : Fin m, partialCoordLaw S c x k (s k) from funext fun x ↦ by
            have _ := fun k ↦ isProb_partialCoord S c x k; exact Measure.pi_pi _ s]
          exact measurable_prod univ fun k _ ↦ hν k (hs k))
      (fun t ht hm ↦ (funext fun x ↦ by
        have _ := fun k ↦ isProb_partialCoord S c x k
        rw [measure_compl ht (measure_ne_top _ _), measure_univ] :
        (fun x ↦ Measure.pi (partialCoordLaw S c x) tᶜ) =
          fun x ↦ 1 - Measure.pi (partialCoordLaw S c x) t) ▸ measurable_const.sub hm)
      (fun f hd hf hm ↦ by simp_rw [measure_iUnion hd hf]; exact Measurable.tsum hm) A hA)

private instance instIsMarkovKernelPartialMvMixKernel {m : ℕ} (S : Finset (Fin m))
    (c : Fin m → ℝ) : IsMarkovKernel (partialMvMixKernel S c) := ⟨fun x ↦
  have _ := isProb_partialCoord S c x
  isProbMap (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.aemeasurable⟩

/-- Partial-subset mixed Gaussian/Poisson limit law on `EuclideanSpace ℝ (Fin m)`. -/
def partialMvMixLaw {m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ) (μX : Measure (Fin m → ℝ)) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  μX.bind fun x : Fin m → ℝ ↦ (Measure.pi fun k : Fin m ↦
    if k ∈ S then gaussianReal 0 (Real.toNNReal (x k))
    else (poissonMeasure ((c k).toNNReal * Real.toNNReal (x k))).map
      (Nat.cast : ℕ → ℝ)).map (WithLp.toLp 2)

/-- Unfolding identity for `Papers.arxiv_2502_08274.partialMvMixLaw`. -/
theorem partialMvMixLaw_def {m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ)
    (μX : Measure (Fin m → ℝ)) :
    partialMvMixLaw S c μX = μX.bind fun x : Fin m → ℝ ↦ (Measure.pi fun k : Fin m ↦
      if k ∈ S then gaussianReal 0 (Real.toNNReal (x k))
      else (poissonMeasure ((c k).toNNReal * Real.toNNReal (x k))).map
        (Nat.cast : ℕ → ℝ)).map (WithLp.toLp 2) := by rfl

private lemma partialMvMixLaw_eq_comp {m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ)
    (μX : Measure (Fin m → ℝ)) : partialMvMixLaw S c μX = partialMvMixKernel S c ∘ₘ μX := rfl

/-- `partialMvMixLaw S c μX` is a finite measure whenever `μX` is finite. -/
instance instIsFiniteMeasurePartialMvMixLaw {m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ)
    (μX : Measure (Fin m → ℝ)) [IsFiniteMeasure μX] : IsFiniteMeasure (partialMvMixLaw S c μX) := by
  rw [partialMvMixLaw_eq_comp]; infer_instance

/-- `partialMvMixLaw S c μX` is a probability measure whenever `μX` is a probability measure. -/
instance instIsProbabilityMeasurePartialMvMixLaw {m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ)
    (μX : Measure (Fin m → ℝ)) [IsProbabilityMeasure μX] :
    IsProbabilityMeasure (partialMvMixLaw S c μX) := by
  rw [partialMvMixLaw_eq_comp]; infer_instance

/-- Characteristic function of `partialMvMixLaw S c (P.map X)` for nonnegative `X` and `c`. -/
theorem charFun_partialMvMixLaw_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ) (hc : ∀ k ∉ S, 0 ≤ c k)
    {X : Ω → Fin m → ℝ} (hX : AEMeasurable X P) (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k)
    (t : EuclideanSpace ℝ (Fin m)) :
    charFun (partialMvMixLaw S c (P.map X)) t =
      ∫ ω, Complex.exp (∑ k : Fin m, (X ω k : ℂ) * if k ∈ S then -((t k : ℂ) ^ 2) / 2
        else (c k : ℂ) * (Complex.exp ((t k : ℂ) * Complex.I) - 1)) ∂P := by
  let _ := isProbMap hX
  rw [charFun_apply, partialMvMixLaw_eq_comp, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp ((integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun z ↦ (Complex.norm_exp_ofReal_mul_I ⟪z, t⟫).le)), Kernel.const_apply]
  have hpoint (x : Fin m → ℝ) : (∫ z, Complex.exp (⟪z, t⟫ * Complex.I) ∂partialMvMixKernel S c x)
      = Complex.exp (∑ k : Fin m, (Real.toNNReal (x k) : ℂ) * if k ∈ S then -((t k : ℂ) ^ 2) / 2
        else ((c k).toNNReal : ℂ) * (Complex.exp ((t k : ℂ) * Complex.I) - 1)) := by
    have _ := isProb_partialCoord S c x
    change charFun ((Measure.pi (partialCoordLaw S c x)).map (WithLp.toLp 2)) t = _
    rw [charFun_pi]; refine (prod_congr rfl fun k _ ↦ ?_).trans (Complex.exp_sum _ _).symm
    by_cases hk : k ∈ S <;> [simp only [partialCoordLaw, hk, ↓reduceIte, charFun_gaussianReal];
      simp only [partialCoordLaw, hk, ↓reduceIte,
        ProbabilityTheory.charFun_map_cast_poissonMeasure]] <;> (congr 1; push_cast; ring)
  have hmeas : Measurable fun x : Fin m → ℝ ↦ Complex.exp (∑ k : Fin m,
      (Real.toNNReal (x k) : ℂ) * if k ∈ S then -((t k : ℂ) ^ 2) / 2
        else ((c k).toNNReal : ℂ) * (Complex.exp ((t k : ℂ) * Complex.I) - 1)) :=
    Complex.continuous_exp.measurable.comp (measurable_sum univ fun k _ ↦
      (Complex.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.comp
        (measurable_real_toNNReal.comp (measurable_pi_apply k)))).mul_const _)
  simp_rw [hpoint]; rw [integral_map hX hmeas.aestronglyMeasurable]
  refine integral_congr_ae ((ae_all_iff.mpr hX_nn).mono fun ω hω ↦ congrArg Complex.exp
    (sum_congr rfl fun k _ ↦ by rw [Real.coe_toNNReal (X ω k) (hω k)]; by_cases hk : k ∈ S
      <;> [simp [hk]; simp [hk, Real.coe_toNNReal (c k) (hc k hk)]]))

/-- Partial-subset scaling limit (`line 415`) toward `partialMvMixLaw S c (P.map X)`. -/
theorem tendstoInDistribution_partial_mv_mixedPoisson {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ k ∉ S, 0 ≤ c k) {X : Ω → Fin m → ℝ} (hX : AEMeasurable X P)
    (hX_nn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ X ω k) {l : Filter ι} [l.IsCountablyGenerated]
    {ρ : ι → Fin m → ℝ} (hρ_top : ∀ k ∈ S, Tendsto (fun i ↦ ρ i k) l atTop)
    (hρ_const : ∀ k ∉ S, ∀ᶠ i in l, ρ i k = c k) {Y : ι → Ω → Fin m → ℕ}
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (hY : ∀ᶠ i in l, HasCondDistrib (Y i) X
      (multivariatePoissonRateKernel fun k ↦ (ρ i k).toNNReal) P) :
    TendstoInDistribution (fun i ω ↦ WithLp.toLp 2 (fun k ↦ if k ∈ S then
      Real.sqrt (ρ i k) * ((Y i ω k : ℝ) / ρ i k - X ω k) else (Y i ω k : ℝ))) l
      (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (fun _ ↦ P)
      (partialMvMixLaw S c (P.map X)) := by
  let _ := isProbMap hX
  exact tendstoInDistribution_of_tendsto_charFun_const
    (fun i ↦ aemeasurable_partialScaled S hX (hY_meas i)) fun t ↦ by
      rw [charFun_partialMvMixLaw_map S c hc hX hX_nn t]
      exact tendsto_charFun_partial_aux S c hc hX hX_nn hρ_top hρ_const hY t

/-! ### Section 5: Non-vacuity witness (`m = 2`) -/

/-- Non-vacuity witness on `m = 2` with `(1/2) • dirac ![1, 2] + (1/2) • dirac ![2, 1]`. -/
theorem nonvacuity_multivariateLimits :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 2 → ℝ) (Y : ℝ → Ω → Fin 2 → ℕ) (ρ : ℝ → Fin 2 → ℝ),
      AEMeasurable X P ∧ (∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j) ∧
      (∀ j, Integrable (fun ω ↦ X ω j) P) ∧ (∀ r : ℝ, AEMeasurable (Y r) P) ∧
      (∀ᶠ r in atTop, HasCondDistrib (Y r) X
        (multivariatePoissonRateKernel fun j ↦ (ρ r j).toNNReal) P) ∧
      (∀ x : Fin 2 → ℝ, P.map X ≠ Measure.dirac x) ∧
      TendstoInMeasure P (fun r ω j ↦ (Y r ω j : ℝ) / ρ r j) atTop X ∧
      TendstoInDistribution (fun r ω j ↦ (Y r ω j : ℝ) / ρ r j) atTop X (fun _ ↦ P) P ∧
      TendstoInDistribution (fun r ω ↦ WithLp.toLp 2 (fun j ↦
          Real.sqrt (ρ r j) * ((Y r ω j : ℝ) / ρ r j - X ω j))) atTop
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
        (multivariateNormalDiagMixture (P.map X)) ∧
      (∀ t : Fin 2 → ℝ, Tendsto (fun r : ℝ ↦ mgf (fun ω ↦ ∑ k : Fin 2, t k *
          (Real.sqrt (ρ r k) * ((Y r ω k : ℝ) / ρ r k - X ω k))) P 1) atTop
        (𝓝 (mgf (fun z : EuclideanSpace ℝ (Fin 2) ↦ ∑ k : Fin 2, t k * z k)
          (multivariateNormalDiagMixture (P.map X)) 1))) := by
  let x₁ : Fin 2 → ℝ := ![1, 2]; let x₂ : Fin 2 → ℝ := ![2, 1]
  let μX : Measure (Fin 2 → ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₂
  have hμX_prob : IsProbabilityMeasure μX := ⟨by
    simp only [μX, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ENNReal.add_halves]⟩
  have hμX_nn (j : Fin 2) : 0 ≤ᵐ[μX] fun x : Fin 2 → ℝ ↦ x j := by
    change ∀ᵐ x : Fin 2 → ℝ ∂μX, (0 : ℝ) ≤ x j
    simp only [ae_iff, show {x : Fin 2 → ℝ | ¬ (0 : ℝ) ≤ x j} = (eval j) ⁻¹' Iio 0 by ext; simp,
      μX, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_Iio.preimage (measurable_pi_apply j))]
    fin_cases j <;> simp [x₁, x₂]
  obtain ⟨Ω, mΩ, P, hP, X, Y₀, hX_meas, hX_law, hX_nn, hcond₀⟩ :=
    exists_mv_cox_hasCondDistrib_family μX hμX_nn
  let ρ : ℝ → Fin 2 → ℝ := fun r ↦ ![r, 2 * r]
  let Y : ℝ → Ω → Fin 2 → ℕ := fun r ↦ Y₀ (ρ (max r 0))
  have hρ_nn (r : ℝ) (j : Fin 2) : 0 ≤ ρ (max r 0) j := by fin_cases j <;> dsimp [ρ] <;> positivity
  have hYm (r : ℝ) : AEMeasurable (Y r) P := (hcond₀ (ρ (max r 0)) (hρ_nn r)).aemeasurable_snd
  have hcond : ∀ᶠ r in atTop, HasCondDistrib (Y r) X
      (multivariatePoissonRateKernel fun j ↦ (ρ r j).toNNReal) P :=
    (eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ by
      simpa only [Y, max_eq_left hr] using hcond₀ (ρ (max r 0)) (hρ_nn r)
  have hint_two {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g) : Integrable (fun ω ↦ g (X ω)) P :=
    (integrable_map_measure hg.aestronglyMeasurable hX_meas.aemeasurable).mp (hX_law.map_eq ▸
      ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num)))
  have hX_int (j : Fin 2) : Integrable (fun ω ↦ X ω j) P := hint_two (measurable_pi_apply j)
  have hnondeg (x : Fin 2 → ℝ) (hdir : P.map X = Measure.dirac x) : False := by
    have h1 := congrArg (fun ν : Measure (Fin 2 → ℝ) ↦ ν {x₁}) (hX_law.map_eq.symm.trans hdir)
    have hne : x₁ ≠ x₂ := fun heq ↦ by simpa [x₁, x₂] using congrFun heq 0
    simp only [μX, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton x₁), mem_singleton_iff,
      indicator_apply, hne.symm, ↓reduceIte, mul_zero, add_zero] at h1
    split_ifs at h1 <;> simp_all
  have hρ_tend (j : Fin 2) : Tendsto (fun r ↦ ρ r j) atTop atTop := by
    fin_cases j <;> dsimp [ρ]
    · exact tendsto_id
    · exact tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  exact ⟨Ω, mΩ, P, hP, X, Y, ρ, hX_meas.aemeasurable, hX_nn, hX_int, hYm, hcond, hnondeg,
    mv_div_tendstoInMeasure hX_nn hX_int hρ_tend hcond,
    mv_div_tendstoInDistribution hX_meas.aemeasurable hX_nn hX_int hρ_tend hYm hcond,
    mv_tendstoInDistribution_sqrt_mul_div_sub hX_meas.aemeasurable hX_nn hρ_tend hYm hcond,
    fun t ↦ (tendsto_mgf_mv_sqrt_mul_div_sub hX_meas.aemeasurable hX_nn hρ_tend hcond t
      ⟨1, zero_lt_one, hint_two (Real.continuous_exp.measurable.comp
        (measurable_sum univ fun k _ ↦ (measurable_pi_apply k).const_mul _))⟩).2⟩

end Papers.arxiv_2502_08274
