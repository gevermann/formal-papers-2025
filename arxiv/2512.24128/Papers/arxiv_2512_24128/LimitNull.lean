module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24128.AsymptoticEquivalence
public import Papers.arxiv_2512_24128.LimitNullMoments

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limit Null Distribution of the Stein Goodness-of-Fit Statistic (Theorem 2.2)

Formalizes Theorem 2.2 (`\label{thm:limitnull}`, `main.tex`,
lines 404–585) of Bruno Ebner and Daniel Hlubinka, *A goodness-of-fit test for the Zeta
distribution with unknown parameter* (`arXiv:2512.24128v1`), under standard Lean axioms:

* `tendstoInDistribution_hatSteinLp_limitNull`: Hilbert-space triangular-array Lindeberg CLT for
  `\widehat{Z}_n(·; s_n) → Z ~ N(0, C)` in `L^2_w([0, 1])`.
* `tendstoInDistribution_empiricalSteinLp_limitNull`: weak convergence of `Z_n(·; \widehat{s}_n)`
  to `Z` via Lemma 2.1 (`tendsto_prob_norm_empiricalSteinLp_sub_hatSteinLp_centered`) and Slutsky's
  perturbation theorem.
* `tendstoInDistribution_testStatistic_limitNull` & `tendsto_sSup_abs_measureReal_testStatistic_le`:
  Theorem 2.2 (`T_n \xrightarrow{d} \|Z\|_{L^2_w}^2`) and uniform Kolmogorov CDF convergence.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_24128

open RiemannZeta

section LimitNullTheorem

/-- **Hilbert-space triangular-array CLT for `\widehat{Z}_n(·; s_n)` (`main.tex:526–537`)**:
along any triangular array `s_n → s₀ > 1`, `\widehat{Z}_n(·; s_n)` converges in distribution in
`L^2_w([0, 1])` to `hilbertGaussian 0 (limitNullCovOperator w hw_int s₀)`. -/
theorem tendstoInDistribution_hatSteinLp_limitNull
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ hatSteinLp w hw_int n (s n) (fun j ↦ X n j.1 ω))
      atTop (id : Lp ℝ 2 (unitIntervalWeightMeasure w) → Lp ℝ 2 (unitIntervalWeightMeasure w))
      P (hilbertGaussian 0 (limitNullCovOperator w hw_int s₀)) := by
  let H := Lp ℝ 2 (unitIntervalWeightMeasure w)
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  let C := limitNullCovOperator w hw_int s₀
  let Y : (n : ℕ) → ℕ → Ω n → H := fun n m ω ↦
    (√(n : ℝ))⁻¹ • limitNullSummandLp w hw_int (s n) (X n m ω)
  obtain ⟨r₀, M₂, M₃, g, hr₀_gt, hr₀_lt, _, hM₃_nn, hg_sum, hg_dom, _, hint3_zipf, hmom3⟩ :=
    exists_uniform_bounds_limitNullSummandLp hw_int hs₀
  have hs_mem : ∀ᶠ n in atTop, s n ∈ Set.Icc r₀ (s₀ + 1) := by
    filter_upwards [hs_lim.eventually (Ioo_mem_nhds hr₀_lt (by linarith : s₀ < s₀ + 1))] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  have hY_meas (n : ℕ) : Measurable (fun x : ℕ ↦
      (√(n : ℝ))⁻¹ • limitNullSummandLp w hw_int (s n) x) :=
    continuous_of_discreteTopology.measurable
  have hLp : ∀ n, ∀ m < n, MemLp (Y n m) 2 (P n) := fun n m hm ↦
    (hX_law n m hm).memLp_comp
      ((memLp_limitNullSummandLp w hw_int (hs_gt n)).const_smul (√(n : ℝ))⁻¹)
  have hind : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) (P n) := fun n ↦
    (hindep n).comp
      (fun (_ : Finset.range n) (x : ℕ) ↦ (√(n : ℝ))⁻¹ • limitNullSummandLp w hw_int (s n) x)
      (fun _ ↦ hY_meas n)
  have hmean : ∀ n, ∀ m < n, ∫ ω, Y n m ω ∂P n = 0 := by
    intro n m hm; dsimp [Y]
    rw [integral_smul]
    change (√(n : ℝ))⁻¹ • ∫ ω, (limitNullSummandLp w hw_int (s n) ∘ X n m) ω ∂P n = 0
    rw [(hX_law n m hm).integral_comp continuous_of_discreteTopology.aestronglyMeasurable,
      integral_limitNullSummandLp w hw_int (hs_gt n), smul_zero]
  have hmeas_lt (n m : ℕ) (hm : m < n) (ε : ℝ) : NullMeasurableSet {ω | ε < ‖Y n m ω‖} (P n) :=
    nullMeasurableSet_lt aemeasurable_const
      (continuous_norm.measurable.comp_aemeasurable (hLp n m hm).aemeasurable)
  have hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∑ m ∈ Finset.range n,
        ∫ ω in {ω | ε < ‖Y n m ω‖}, ‖Y n m ω‖ ^ 2 ∂P n) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun n : ℕ ↦ (√(n : ℝ) * ε)⁻¹ * M₃) ?_
      (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun m _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)
      ?_
    · simp_rw [Real.sqrt_eq_rpow]
      have hsq_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) * ε) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).atTop_mul_const hε
      simpa only [Function.comp_apply, zero_mul] using
        (tendsto_inv_atTop_zero.comp hsq_tend).mul_const M₃
    · filter_upwards [hs_mem, eventually_ge_atTop 1] with n hsI hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hm_le (m : ℕ) (hm : m < n) :
          ∫ ω in {ω | ε < ‖Y n m ω‖}, ‖Y n m ω‖ ^ 2 ∂P n ≤
            (n : ℝ)⁻¹ * ((√(n : ℝ) * ε)⁻¹ * M₃) := by
        have hint3 : Integrable
            (fun ω ↦ ‖limitNullSummandLp w hw_int (s n) (X n m ω)‖ ^ 3) (P n) :=
          (hX_law n m hm).integrable_comp (hint3_zipf (s n) hsI)
        have hset_le :
            ∫ ω in {ω | ε < ‖Y n m ω‖}, ‖Y n m ω‖ ^ 2 ∂P n ≤
              ∫ ω in {ω | ε < ‖Y n m ω‖},
                (n : ℝ)⁻¹ * ((√(n : ℝ) * ε)⁻¹ *
                  ‖limitNullSummandLp w hw_int (s n) (X n m ω)‖ ^ 3) ∂P n := by
          refine integral_mono_ae
            ((hLp n m hm).integrable_norm_pow (by norm_num)).integrableOn
            ((hint3.const_mul _).const_mul _).integrableOn
            ((ae_restrict_mem₀ (hmeas_lt n m hm ε)).mono fun ω hω ↦ ?_)
          simp only [Set.mem_ofPred_eq, Y, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hω ⊢
          set W := ‖limitNullSummandLp w hw_int (s n) (X n m ω)‖
          have hW_gt : √(n : ℝ) * ε ≤ W := by
            have := mul_le_mul_of_nonneg_left hω.le hsqrt_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at this
          have h1_le : 1 ≤ (√(n : ℝ) * ε)⁻¹ * W := by
            rw [← inv_mul_cancel₀ (mul_pos hsqrt_pos hε).ne']
            exact mul_le_mul_of_nonneg_left hW_gt (inv_nonneg.mpr (mul_pos hsqrt_pos hε).le)
          calc ((√(n : ℝ))⁻¹ * W) ^ 2
              = (n : ℝ)⁻¹ * (1 * W ^ 2) := by
                rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, one_mul]
            _ ≤ (n : ℝ)⁻¹ * (((√(n : ℝ) * ε)⁻¹ * W) * W ^ 2) := by gcongr
            _ = (n : ℝ)⁻¹ * ((√(n : ℝ) * ε)⁻¹ * W ^ 3) := by ring
        refine hset_le.trans ((setIntegral_le_integral ((hint3.const_mul _).const_mul _)
          (Eventually.of_forall fun _ ↦ by positivity)).trans ?_)
        rw [integral_const_mul, integral_const_mul]
        change (n : ℝ)⁻¹ * ((√(n : ℝ) * ε)⁻¹ *
            ∫ ω, ((fun x : ℕ ↦ ‖limitNullSummandLp w hw_int (s n) x‖ ^ 3) ∘ X n m) ω ∂P n) ≤
          (n : ℝ)⁻¹ * ((√(n : ℝ) * ε)⁻¹ * M₃)
        rw [(hX_law n m hm).integral_comp (by fun_prop : Continuous fun x : ℕ ↦
          ‖limitNullSummandLp w hw_int (s n) x‖ ^ 3).aestronglyMeasurable]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hmom3 (s n) hsI) (inv_nonneg.mpr (by positivity)))
          (inv_nonneg.mpr hn_pos.le)
      calc ∑ m ∈ Finset.range n, ∫ ω in {ω | ε < ‖Y n m ω‖}, ‖Y n m ω‖ ^ 2 ∂P n
          ≤ ∑ _m ∈ Finset.range n, (n : ℝ)⁻¹ * ((√(n : ℝ) * ε)⁻¹ * M₃) :=
            Finset.sum_le_sum fun m hm ↦ hm_le m (Finset.mem_range.mp hm)
        _ = (√(n : ℝ) * ε)⁻¹ * M₃ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hzeta_cont (x : ℕ) : ContinuousAt (fun r ↦ zipfWeightReal r x) s₀ := by
    by_cases hx : x = 0
    · subst hx
      have hev : (fun r ↦ zipfWeightReal r 0) =ᶠ[𝓝 s₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (zero_lt_one.trans hs₀)] with r hr
        exact zipfWeightReal_zero hr.ne'
      exact ContinuousAt.congr continuousAt_const hev.symm
    · have hev : (fun r ↦ zipfWeightReal r x) =ᶠ[𝓝 s₀]
          fun r ↦ (x : ℝ) ^ (-r) / riemannZetaReal r := by
        filter_upwards [Ioi_mem_nhds (zero_lt_one.trans hs₀)] with r _
        rw [zipfWeightReal_def, ← riemannZetaReal_def]
      refine ContinuousAt.congr ?_ hev.symm
      have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
      exact ((continuous_const.rpow continuous_neg (fun _ ↦ Or.inl hx_pos.ne')).continuousAt).div
        (hasDerivAt_riemannZetaReal hs₀).continuousAt (riemannZetaReal_pos hs₀).ne'
  have hcov : ∀ i j, Tendsto (fun n ↦ ∑ m ∈ Finset.range n,
      ∫ ω, ⟪Y n m ω, b i⟫ * ⟪Y n m ω, b j⟫ ∂P n) atTop (𝓝 ⟪C (b i), b j⟫) := by
    intro i j
    have hev_eq : (fun n ↦ ∑ m ∈ Finset.range n,
        ∫ ω, ⟪Y n m ω, b i⟫ * ⟪Y n m ω, b j⟫ ∂P n) =ᶠ[atTop]
        fun n ↦ ∑' x : ℕ, zipfWeightReal (s n) x *
          (⟪limitNullSummandLp w hw_int (s n) x, b i⟫ *
            ⟪limitNullSummandLp w hw_int (s n) x, b j⟫) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm (m : ℕ) (hm : m < n) :
          ∫ ω, ⟪Y n m ω, b i⟫ * ⟪Y n m ω, b j⟫ ∂P n =
            (n : ℝ)⁻¹ * ∑' x : ℕ, zipfWeightReal (s n) x *
              (⟪limitNullSummandLp w hw_int (s n) x, b i⟫ *
                ⟪limitNullSummandLp w hw_int (s n) x, b j⟫) := by
        have hpt : (fun ω ↦ ⟪Y n m ω, b i⟫ * ⟪Y n m ω, b j⟫) =
            fun ω ↦ (n : ℝ)⁻¹ *
              (⟪limitNullSummandLp w hw_int (s n) (X n m ω), b i⟫ *
                ⟪limitNullSummandLp w hw_int (s n) (X n m ω), b j⟫) := by
          ext ω; dsimp [Y]
          rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
          calc (√(n : ℝ))⁻¹ * ⟪limitNullSummandLp w hw_int (s n) (X n m ω), b i⟫ *
                ((√(n : ℝ))⁻¹ * ⟪limitNullSummandLp w hw_int (s n) (X n m ω), b j⟫)
              = ((√(n : ℝ))⁻¹) ^ 2 *
                  (⟪limitNullSummandLp w hw_int (s n) (X n m ω), b i⟫ *
                    ⟪limitNullSummandLp w hw_int (s n) (X n m ω), b j⟫) := by ring
            _ = (n : ℝ)⁻¹ *
                  (⟪limitNullSummandLp w hw_int (s n) (X n m ω), b i⟫ *
                    ⟪limitNullSummandLp w hw_int (s n) (X n m ω), b j⟫) := by
                rw [inv_pow, Real.sq_sqrt hn_pos.le]
        rw [hpt, integral_const_mul]
        change (n : ℝ)⁻¹ * ∫ ω, ((fun x : ℕ ↦
            ⟪limitNullSummandLp w hw_int (s n) x, b i⟫ *
              ⟪limitNullSummandLp w hw_int (s n) x, b j⟫) ∘ X n m) ω ∂P n =
          (n : ℝ)⁻¹ * ∑' x : ℕ, zipfWeightReal (s n) x *
            (⟪limitNullSummandLp w hw_int (s n) x, b i⟫ *
              ⟪limitNullSummandLp w hw_int (s n) x, b j⟫)
        rw [(hX_law n m hm).integral_comp continuous_of_discreteTopology.aestronglyMeasurable,
          zipfMeasure_eq_sum_dirac (hs_gt n), integral_sum_dirac (zipfWeight_ne_top (s n))]
        simp_rw [smul_eq_mul, zipfWeight_toReal (hs_gt n)]
      calc ∑ m ∈ Finset.range n, ∫ ω, ⟪Y n m ω, b i⟫ * ⟪Y n m ω, b j⟫ ∂P n
          = ∑ _m ∈ Finset.range n, (n : ℝ)⁻¹ * ∑' x : ℕ, zipfWeightReal (s n) x *
              (⟪limitNullSummandLp w hw_int (s n) x, b i⟫ *
                ⟪limitNullSummandLp w hw_int (s n) x, b j⟫) :=
            Finset.sum_congr rfl fun m hm ↦ hterm m (Finset.mem_range.mp hm)
        _ = ∑' x : ℕ, zipfWeightReal (s n) x *
              (⟪limitNullSummandLp w hw_int (s n) x, b i⟫ *
                ⟪limitNullSummandLp w hw_int (s n) x, b j⟫) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [tendsto_congr' hev_eq, show ⟪C (b i), b j⟫ = ∑' x : ℕ, zipfWeightReal s₀ x *
        (⟪limitNullSummandLp w hw_int s₀ x, b i⟫ *
          ⟪limitNullSummandLp w hw_int s₀ x, b j⟫) by
      rw [inner_limitNullCovOperator_eq_integral w hw_int hs₀,
        zipfMeasure_eq_sum_dirac hs₀, integral_sum_dirac (zipfWeight_ne_top s₀)]
      simp_rw [smul_eq_mul, zipfWeight_toReal hs₀]]
    refine tendsto_tsum_of_dominated_convergence hg_sum (fun x ↦ ?_) ?_
    · refine ((hzeta_cont x).tendsto.comp hs_lim).mul ?_
      exact (((continuousAt_limitNullSummandLp hw_int hs₀ x).inner continuousAt_const).mul
        ((continuousAt_limitNullSummandLp hw_int hs₀ x).inner continuousAt_const)).tendsto.comp
        hs_lim
    · filter_upwards [hs_mem] with n hsI x
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (zipfWeightReal_nonneg (hs_gt n) x)]
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
      have h1 : |⟪limitNullSummandLp w hw_int (s n) x, b i⟫| ≤
          ‖limitNullSummandLp w hw_int (s n) x‖ := by
        simpa [hbi] using abs_real_inner_le_norm (limitNullSummandLp w hw_int (s n) x) (b i)
      have h2 : |⟪limitNullSummandLp w hw_int (s n) x, b j⟫| ≤
          ‖limitNullSummandLp w hw_int (s n) x‖ := by
        simpa [hbj] using abs_real_inner_le_norm (limitNullSummandLp w hw_int (s n) x) (b j)
      have hzw := zipfWeightReal_nonneg (hs_gt n) x
      calc zipfWeightReal (s n) x *
            (|⟪limitNullSummandLp w hw_int (s n) x, b i⟫| *
              |⟪limitNullSummandLp w hw_int (s n) x, b j⟫|)
          ≤ zipfWeightReal (s n) x * ‖limitNullSummandLp w hw_int (s n) x‖ ^ 2 := by
            rw [sq]; gcongr
        _ ≤ g x := hg_dom (s n) hsI x
  have htrace : Tendsto (fun n ↦ ∑ m ∈ Finset.range n,
      ∫ ω, ‖Y n m ω‖ ^ 2 ∂P n) atTop (𝓝 C.operatorTrace) := by
    have hev_eq : (fun n ↦ ∑ m ∈ Finset.range n, ∫ ω, ‖Y n m ω‖ ^ 2 ∂P n) =ᶠ[atTop]
        fun n ↦ ∑' x : ℕ, zipfWeightReal (s n) x * ‖limitNullSummandLp w hw_int (s n) x‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm (m : ℕ) (hm : m < n) :
          ∫ ω, ‖Y n m ω‖ ^ 2 ∂P n =
            (n : ℝ)⁻¹ * ∑' x : ℕ, zipfWeightReal (s n) x *
              ‖limitNullSummandLp w hw_int (s n) x‖ ^ 2 := by
        have hpt : (fun ω ↦ ‖Y n m ω‖ ^ 2) =
            fun ω ↦ (n : ℝ)⁻¹ * ‖limitNullSummandLp w hw_int (s n) (X n m ω)‖ ^ 2 := by
          ext ω; dsimp [Y]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
        rw [hpt, integral_const_mul]
        change (n : ℝ)⁻¹ * ∫ ω,
            ((fun x : ℕ ↦ ‖limitNullSummandLp w hw_int (s n) x‖ ^ 2) ∘ X n m) ω ∂P n =
          (n : ℝ)⁻¹ * ∑' x : ℕ, zipfWeightReal (s n) x * ‖limitNullSummandLp w hw_int (s n) x‖ ^ 2
        rw [(hX_law n m hm).integral_comp continuous_of_discreteTopology.aestronglyMeasurable,
          zipfMeasure_eq_sum_dirac (hs_gt n), integral_sum_dirac (zipfWeight_ne_top (s n))]
        simp_rw [smul_eq_mul, zipfWeight_toReal (hs_gt n)]
      calc ∑ m ∈ Finset.range n, ∫ ω, ‖Y n m ω‖ ^ 2 ∂P n
          = ∑ _m ∈ Finset.range n, (n : ℝ)⁻¹ * ∑' x : ℕ, zipfWeightReal (s n) x *
              ‖limitNullSummandLp w hw_int (s n) x‖ ^ 2 :=
            Finset.sum_congr rfl fun m hm ↦ hterm m (Finset.mem_range.mp hm)
        _ = ∑' x : ℕ, zipfWeightReal (s n) x * ‖limitNullSummandLp w hw_int (s n) x‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [tendsto_congr' hev_eq, show C.operatorTrace = ∑' x : ℕ, zipfWeightReal s₀ x *
        ‖limitNullSummandLp w hw_int s₀ x‖ ^ 2 by
      rw [operatorTrace_limitNullCovOperator w hw_int hs₀,
        zipfMeasure_eq_sum_dirac hs₀, integral_sum_dirac (zipfWeight_ne_top s₀)]
      simp_rw [smul_eq_mul, zipfWeight_toReal hs₀]]
    refine tendsto_tsum_of_dominated_convergence hg_sum (fun x ↦ ?_) ?_
    · exact ((hzeta_cont x).tendsto.comp hs_lim).mul
        (((continuousAt_limitNullSummandLp hw_int hs₀ x).norm.pow 2).tendsto.comp hs_lim)
    · filter_upwards [hs_mem] with n hsI x
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (zipfWeightReal_nonneg (hs_gt n) x) (sq_nonneg _))]
      exact hg_dom (s n) hsI x
  have hclt := tendstoInDistribution_hilbertGaussian_of_norm_lindeberg
    (b := b) (isPositive_limitNullCovOperator w hw_int s₀)
    (limitNullCovOperator_mem_traceClass w hw_int hs₀) hLp hind hmean hlind hcov htrace
  have hsum_eq (n : ℕ) (ω : Ω n) :
      ∑ m ∈ Finset.range n, Y n m ω =
        hatSteinLp w hw_int n (s n) (fun j ↦ X n j.1 ω) := by
    dsimp [Y]
    rw [← Finset.smul_sum, hatSteinLp_def]
    simp_rw [← limitNullSummandLp_def]
    rw [← Fin.sum_univ_eq_sum_range]
  simpa only [hsum_eq] using hclt

/-- **Weak convergence of the empirical Stein process `Z_n(·; \widehat{s}_n)` in `L^2_w([0, 1])`**:
combining `tendstoInDistribution_hatSteinLp_limitNull` with Lemma 2.1
(`tendsto_prob_norm_empiricalSteinLp_sub_hatSteinLp_centered`) via Slutsky's perturbation theorem.
-/
theorem tendstoInDistribution_empiricalSteinLp_limitNull
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω))
      atTop (id : Lp ℝ 2 (unitIntervalWeightMeasure w) → Lp ℝ 2 (unitIntervalWeightMeasure w))
      P (hilbertGaussian 0 (limitNullCovOperator w hw_int s₀)) := by
  have hemp_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω))
      (P n) :=
    (measurable_of_countable
      (fun x : Fin n → ℕ ↦ empiricalSteinLp w hw_int n (zetaMLE n x) x)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (hX_law n j.1 j.2).aemeasurable)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge'
    (tendstoInDistribution_hatSteinLp_limitNull hw_int hs_gt hs_lim hs₀ hindep hX_law)
    hemp_meas fun ε hε ↦ ?_
  simpa only [dist_eq_norm] using
    tendsto_prob_norm_empiricalSteinLp_sub_hatSteinLp_centered hw_int hs_gt hs_lim hs₀
      hindep hX_law ε hε

/-- **Theorem 2.2 (`\label{thm:limitnull}`, `main.tex:404–414`)**:
Under the triangular array
`X_{n,1}, \dots, X_{n,n} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Zeta}(s_n)`
with `s_n \to s_0 > 1`, the test statistic `T_n = \|Z_n(\cdot; \widehat{s}_n)\|_{L^2_w}^2`
converges in distribution as `n \to \infty` to `\|Z\|_{L^2_w}^2`, where `Z` is a centered Gaussian
element in `L^2_w([0, 1])` with covariance operator `limitNullCovOperator w hw_int s₀` (whose
covariance kernel is `limitNullCovKernel s₀`). -/
theorem tendstoInDistribution_testStatistic_limitNull
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ testStatistic w n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω))
      atTop (fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2)
      P (hilbertGaussian 0 (limitNullCovOperator w hw_int s₀)) := by
  have hcont : Continuous fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2 := by fun_prop
  have hcm := (tendstoInDistribution_empiricalSteinLp_limitNull hw_int hs_gt hs_lim hs₀
    hindep hX_law).continuous_comp hcont
  have heq : (fun n ω ↦ testStatistic w n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω)) =
      fun n ω ↦
        ‖empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω)‖ ^ 2 := by
    ext n ω
    exact testStatistic_eq_norm_sq_empiricalSteinLp hw_int hw_nonneg n _ _
  rw [heq]
  exact hcm

/-- **Uniform Kolmogorov CDF convergence under the triangular-array null**:
when `w` is a.e. positive on `[0, 1]`, `sup_{t : ℝ} |P_n(T_n ≤ t) - P_{N(0,C)}(\|Z\|^2 ≤ t)| → 0`.
-/
theorem tendsto_sSup_abs_measureReal_testStatistic_le
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    Tendsto (fun n ↦ sSup (Set.range fun t : ℝ ↦
      |(P n).real {ω | testStatistic w n
          (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) ≤ t} -
        (hilbertGaussian (0 : Lp ℝ 2 (unitIntervalWeightMeasure w))
          (limitNullCovOperator w hw_int s₀)).real {z | ‖z‖ ^ 2 ≤ t}|))
      atTop (𝓝 0) := by
  have hw_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t :=
    hw_pos.mono fun _ ht ↦ ht.le
  have : NullSingletonClass
      ((hilbertGaussian (0 : Lp ℝ 2 (unitIntervalWeightMeasure w))
        (limitNullCovOperator w hw_int s₀)).map fun z ↦ ‖z‖ ^ 2) :=
    nullSingletonClass_map_norm_sq_hilbertGaussian
      (isPositive_limitNullCovOperator w hw_int s₀)
      (limitNullCovOperator_mem_traceClass w hw_int hs₀)
      (limitNullCovOperator_ne_zero hw_int hw_pos hs₀)
  have hT_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ testStatistic w n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω))
      (P n) :=
    (measurable_of_countable
      (fun x : Fin n → ℕ ↦ testStatistic w n (zetaMLE n x) x)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (hX_law n j.1 j.2).aemeasurable)
  exact (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub hT_meas (by fun_prop)).mp
    (tendstoInDistribution_testStatistic_limitNull hw_int hw_nn hs_gt hs_lim hs₀
      hindep hX_law)

end LimitNullTheorem

end Papers.arxiv_2512_24128
