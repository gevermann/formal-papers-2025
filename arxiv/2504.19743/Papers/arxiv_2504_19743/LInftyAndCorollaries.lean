module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Generalized Hilbert matrix
   operators acting on weighted sequence spaces", arXiv:2504.19743,
   https://arxiv.org/abs/2504.19743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19743.LpTheorem

/-!
# Boundedness and Norm of $H_\mu^{\alpha,\beta}$ on Weighted $\ell^\infty$ Spaces and Corollaries

This module formalizes Section 4 (Theorem 1.4 `\label{main-2}`) and Section 1
(Corollary 1.5 `\label{cor}` and Remark 1.6 / Theorem 1.2 `\label{ath}`) of the paper:

* `WellDefinedGenHilbertLInfty`: series-convergence well-definedness predicate for
  $H_\mu^{\alpha,\beta}(a)(n)$ on $\ell_{\overline{w}_1}^\infty$.
* `isBoundedWeightedLInftyOp_genHilbertOp` and `constMeasLInfty_lt_top_and_le_norm_of_bounded`:
  necessity and sufficiency of $\mathcal{C}_\mu(\beta, \infty) < \infty$ together with upper and
  lower operator norm bounds using the test sequence $a_m = (m + 1)_\alpha$ (`constRecipVec`).
* `genHilbertOp_bounded_linfty_iff` and `norm_genHilbertOp_linfty_eq`
  (**Theorem 1.4**): boundedness characterization and exact norm
  $\|H_\mu^{\alpha,\beta}\| = \mathcal{C}_\mu(\beta, \infty)$ from
  $\ell_{\overline{w}_1}^\infty$ into $\ell_{\overline{w}_2}^\infty$.
* `genHilbertOpBeta_bounded_lp_iff`, `norm_genHilbertOpBeta_lp_eq`,
  `genHilbertOpBeta_bounded_linfty_iff`, `norm_genHilbertOpBeta_linfty_eq`
  (**Corollary 1.5**): specialization $\alpha = 0$ for $H_\mu^\beta$ on
  $\ell_w^p$ ($w(m) = (m + 1)_\beta$) and $\ell^\infty$.
* `athanasiouOp_bounded_lp_iff`, `norm_athanasiouOp_lp_eq`,
  `athanasiouOp_bounded_linfty_iff`, `norm_athanasiouOp_linfty_eq`
  (**Remark 1.6 / Theorem 1.2**): specialization $\beta = 0$ recovering
  Athanasiou's characterization and exact norm for $H_\mu$ on $\ell^p$ and $\ell^\infty$.

## Source correspondence

* `GH-25-R-2-sub.tex`:
  - `\label{main-2}` (Theorem 1.4, Section 4): `isBoundedWeightedLInftyOp_genHilbertOp`,
    `constMeasLInfty_lt_top_and_le_norm_of_bounded`, `genHilbertOp_bounded_linfty_iff`,
    `norm_genHilbertOp_linfty_eq`.
  - `\label{cor}` (Corollary 1.5, Section 1): `genHilbertOpBeta_bounded_lp_iff`,
    `norm_genHilbertOpBeta_lp_eq`, `genHilbertOpBeta_bounded_linfty_iff`,
    `norm_genHilbertOpBeta_linfty_eq`.
  - `\label{ath}` (Remark 1.6 / Theorem 1.2, Section 1): `athanasiouOp_bounded_lp_iff`,
    `norm_athanasiouOp_lp_eq`, `athanasiouOp_bounded_linfty_iff`, `norm_athanasiouOp_linfty_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_19743

/-- Series-convergence well-definedness predicate for $H_\mu^{\alpha,\beta}(a)(n)$ on
$\ell_{\overline{w}_1}^\infty$: for every $a \in \ell_{\overline{w}_1}^\infty$ and
$n \in \mathbb{N}$, the series
$\sum_{m=0}^\infty \int_{(0,1)} k_{\alpha,\beta}(m, n) t^m (1 - t)^n a_m \, d\mu(t)$ converges. -/
def WellDefinedGenHilbertLInfty (μ : Measure ℝ) (α β : ℝ) (w₁ : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℂ, MemWeightedSeqLInfty w₁ a → ∀ n : ℕ, Summable (genHilbertTerm μ α β a n)

/-! ### Section 4: Theorem 1.4 on Weighted $\ell^\infty$ Spaces -/

section LInftyTheory

/-- **Theorem 1.4 (`\label{main-2}`, sufficiency & upper bound)**: if
$\mathcal{C}_\mu(\beta, \infty) < \infty$, then $H_\mu^{\alpha,\beta}$ is a well-defined bounded
linear operator from $\ell_{\overline{w}_1}^\infty$ into $\ell_{\overline{w}_2}^\infty$ with
$\|H_\mu^{\alpha,\beta}(a)\|_{\infty, \overline{w}_2} \le
\mathcal{C}_\mu(\beta, \infty) \|a\|_{\infty, \overline{w}_1}$. -/
theorem isBoundedWeightedLInftyOp_genHilbertOp {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    [Fact (∀ n, 0 < weightLInfty1 α n)] [Fact (∀ n, 0 < weightLInfty2 α β n)]
    (hfin : constMeasLInfty μ β < ⊤) :
    WellDefinedGenHilbertLInfty μ α β (weightLInfty1 α) ∧
      IsBoundedWeightedLInftyOp (weightLInfty1 α) (weightLInfty2 α β) (genHilbertOp μ α β) ∧
      ∀ a : WeightedSeqLInfty (weightLInfty1 α),
        weightedLInftyNorm (weightLInfty2 α β) (genHilbertOp μ α β a) ≤
          constMeasLInftyReal μ β * ‖a‖ := by
  have hint_const := (constMeasLInfty_lt_top_iff_integrable μ β).mp hfin
  have h_majorant_bound : ∀ a : WeightedSeqLInfty (weightLInfty1 α),
      (∀ n : ℕ, Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) ∧
      MemWeightedSeqLInfty (weightLInfty2 α β) (genHilbertOp μ α β a) ∧
      weightedLInftyNorm (weightLInfty2 α β) (genHilbertOp μ α β a) ≤
        constMeasLInftyReal μ β * ‖a‖ := by
    intro a
    have ha_entry : ∀ m : ℕ, ‖a m‖ ≤ pochhammerReal (m : ℝ) α * ‖a‖ := by
      intro m
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hpα : 0 < pochhammerReal (m : ℝ) α := pochhammerReal_pos (by linarith) (by linarith)
      have hmul := a.mul_norm_le_norm m
      rw [weightLInfty1_def] at hmul
      have h1 := mul_le_mul_of_nonneg_left hmul hpα.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpα.ne', one_mul] at h1
    have hE_bound : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
        Summable (fun m : ℕ ↦ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖) ∧
          majorantSeries α β a n t ≤
            (constMeasLInftyIntegrand β t * ‖a‖) * pochhammerReal ((n : ℝ) + β - α) α := by
      intro n t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hsum_raw := (hasSum_genHilbertKernel_mul_pochhammer_left hα hβ hβα n ht).summable
      have hterm_le : ∀ m : ℕ,
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ≤
            (genHilbertKernel α β m n * t ^ m * pochhammerReal (m : ℝ) α) *
              ((1 - t) ^ n * ‖a‖) := by
        intro m
        have h1 := mul_le_mul_of_nonneg_left (ha_entry m) (kernelFactor_nonneg hα hβ hβα m n ht)
        linarith [show genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
          (pochhammerReal (m : ℝ) α * ‖a‖) =
          (genHilbertKernel α β m n * t ^ m * pochhammerReal (m : ℝ) α) *
            ((1 - t) ^ n * ‖a‖) by ring]
      have hsumm : Summable fun m : ℕ ↦
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ :=
        (hsum_raw.mul_right ((1 - t) ^ n * ‖a‖)).of_nonneg_of_le
          (fun m ↦ mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)) hterm_le
      refine ⟨hsumm, ?_⟩
      have htsum := Summable.tsum_le_tsum hterm_le hsumm (hsum_raw.mul_right ((1 - t) ^ n * ‖a‖))
      rw [tsum_mul_right, tsum_genHilbertKernel_mul_pochhammer_left hα hβ hβα n ht] at htsum
      have hpow : (1 - t) ^ (-(n : ℝ) - β - 1) * (1 - t) ^ n = constMeasLInftyIntegrand β t := by
        rw [constMeasLInftyIntegrand_def, ← Real.rpow_natCast (1 - t) n, ← Real.rpow_add h1t]
        congr 1; ring
      have heq : (1 - t) ^ (-(n : ℝ) - β - 1) * pochhammerReal ((n : ℝ) + β - α) α *
          ((1 - t) ^ n * ‖a‖) =
          (constMeasLInftyIntegrand β t * ‖a‖) * pochhammerReal ((n : ℝ) + β - α) α := by
        calc
          (1 - t) ^ (-(n : ℝ) - β - 1) * pochhammerReal ((n : ℝ) + β - α) α *
              ((1 - t) ^ n * ‖a‖)
            = ((1 - t) ^ (-(n : ℝ) - β - 1) * (1 - t) ^ n) * ‖a‖ *
                pochhammerReal ((n : ℝ) + β - α) α := by ring
          _ = (constMeasLInftyIntegrand β t * ‖a‖) *
                pochhammerReal ((n : ℝ) + β - α) α := by rw [hpow]
      rwa [heq] at htsum
    have hE_int_eq : ∀ n : ℕ,
        IntegrableOn (majorantSeries α β a n) (Set.Ioo (0 : ℝ) 1) μ ∧
        (Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) ∧
        majorantIntegral μ α β a n = ∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ := by
      intro n
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hE_meas : Measurable (majorantSeries α β a n) := by
        rw [show majorantSeries α β a n =
            fun t : ℝ ↦ ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ from
          funext (majorantSeries_def α β a n)]
        exact Measurable.tsum fun m ↦ by fun_prop
      have hE_int : IntegrableOn (majorantSeries α β a n) (Set.Ioo (0 : ℝ) 1) μ := by
        refine ((hint_const.mul_const ‖a‖).mul_const
          (pochhammerReal ((n : ℝ) + β - α) α)).mono' hE_meas.aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun t ht ↦ by
          rw [Real.norm_of_nonneg (majorantSeries_nonneg hα hβ hβα a n ht)]
          exact (hE_bound n ht).2
      have htonelli : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (majorantSeries α β a n t) ∂μ) =
          ∑' m : ℕ, ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1,
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) := by
        have hmeas_m : ∀ m : ℕ, Measurable fun t : ℝ ↦
            ENNReal.ofReal (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖) :=
          fun m ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
        have hofReal_E : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (majorantSeries α β a n t) =
              ∑' m : ℕ, ENNReal.ofReal (genHilbertKernel α β m n * t ^ m *
                (1 - t) ^ n * ‖a m‖) := fun t ht ↦
          ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _))
            (hE_bound n ht).1
        rw [setLIntegral_congr_fun measurableSet_Ioo hofReal_E,
          lintegral_tsum fun m ↦ (hmeas_m m).aemeasurable]
        refine tsum_congr fun m ↦ ?_
        have hint_m : IntegrableOn
            (fun t : ℝ ↦ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖)
            (Set.Ioo (0 : ℝ) 1) μ :=
          (integrableOn_kernelFactor μ α β m n).mul_const _
        have hae_m : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)),
            0 ≤ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          exact Eventually.of_forall fun t ht ↦
            mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_m hae_m]
      have hae_E : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ majorantSeries α β a n t := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun t ht ↦ majorantSeries_nonneg hα hβ hβα a n ht
      have hlint_E : ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ) =
          ∑' m : ℕ, ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1,
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hE_int hae_E, htonelli]
      have hsumm_A : Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ := by
        refine summable_of_sum_range_le
          (c := ∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ)
          (fun m ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
            mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)) fun N ↦ ?_
        have hfin : ENNReal.ofReal (∑ m ∈ Finset.range N, ∫ t in Set.Ioo (0 : ℝ) 1,
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) ≤
            ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
            mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _), hlint_E]
          exact sum_le_tsum (Finset.range N)
        exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
          majorantSeries_nonneg hα hβ hβα a n ht)).mp hfin
      have hA_eq : majorantIntegral μ α β a n =
          ∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ := by
        have hlint_A : ENNReal.ofReal (majorantIntegral μ α β a n) =
            ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, majorantSeries α β a n t ∂μ) := by
          rw [hlint_E, ← ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
              mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)) hsumm_A]
          rfl
        exact (ENNReal.ofReal_eq_ofReal_iff
          (majorantIntegral_nonneg hα hβ hβα μ a n)
          (setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
            majorantSeries_nonneg hα hβ hβα a n ht)).mp hlint_A
      exact ⟨hE_int, hsumm_A, hA_eq⟩
    have hcoord_le : ∀ n : ℕ,
        weightLInfty2 α β n * ‖genHilbertOp μ α β a n‖ ≤ constMeasLInftyReal μ β * ‖a‖ := by
      intro n
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hp_nβα : 0 < pochhammerReal ((n : ℝ) + β - α) α :=
        pochhammerReal_pos (by linarith) (by linarith)
      have hA_le : majorantIntegral μ α β a n ≤
          (constMeasLInftyReal μ β * ‖a‖) * pochhammerReal ((n : ℝ) + β - α) α := by
        rw [(hE_int_eq n).2.2]
        have hint_rhs : IntegrableOn
            (fun t : ℝ ↦ (constMeasLInftyIntegrand β t * ‖a‖) *
              pochhammerReal ((n : ℝ) + β - α) α) (Set.Ioo (0 : ℝ) 1) μ :=
          (hint_const.mul_const ‖a‖).mul_const _
        refine (setIntegral_mono_on (hE_int_eq n).1 hint_rhs measurableSet_Ioo
          fun t ht ↦ (hE_bound n ht).2).trans_eq ?_
        rw [integral_mul_const, integral_mul_const, constMeasLInftyReal_def]
      have hnorm_n := norm_genHilbertOp_le_majorantIntegral hα hβ hβα μ a n (hE_int_eq n).2.1
      calc
        weightLInfty2 α β n * ‖genHilbertOp μ α β a n‖
          ≤ weightLInfty2 α β n * majorantIntegral μ α β a n :=
            mul_le_mul_of_nonneg_left hnorm_n (weightLInfty2_pos hβ hβα n).le
        _ ≤ weightLInfty2 α β n *
              ((constMeasLInftyReal μ β * ‖a‖) * pochhammerReal ((n : ℝ) + β - α) α) :=
            mul_le_mul_of_nonneg_left hA_le (weightLInfty2_pos hβ hβα n).le
        _ = constMeasLInftyReal μ β * ‖a‖ := by
            rw [weightLInfty2_def]
            field_simp [hp_nβα.ne']
    have hmem : MemWeightedSeqLInfty (weightLInfty2 α β) (genHilbertOp μ α β a) :=
      ⟨constMeasLInftyReal μ β * ‖a‖, Set.forall_mem_range.mpr hcoord_le⟩
    have hnorm : weightedLInftyNorm (weightLInfty2 α β) (genHilbertOp μ α β a) ≤
        constMeasLInftyReal μ β * ‖a‖ := by
      let b : WeightedSeqLInfty (weightLInfty2 α β) := ⟨genHilbertOp μ α β a, hmem⟩
      exact b.norm_le_of_forall hcoord_le
    exact ⟨fun n ↦ (hE_int_eq n).2.1, hmem, hnorm⟩
  have hterm_summable : ∀ (a : WeightedSeqLInfty (weightLInfty1 α)) (n : ℕ),
      Summable (genHilbertTerm μ α β a n) := by
    intro a n
    have hsumA := (h_majorant_bound a).1 n
    have hle : ∀ m : ℕ, ‖genHilbertTerm μ α β a n m‖ ≤
        ∫ t in Set.Ioo (0 : ℝ) 1,
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ := by
      intro m
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)]
    exact Summable.of_norm_bounded hsumA hle
  refine ⟨fun a ha n ↦ hterm_summable ⟨a, ha⟩ n,
    ⟨?_, ?_, ?_, constMeasLInftyReal μ β, constMeasLInftyReal_nonneg μ β, ?_⟩, ?_⟩
  · intro a b
    ext n
    exact genHilbertOp_add μ α β n (hterm_summable a n) (hterm_summable b n)
  · intro c a
    ext n
    exact genHilbertOp_smul μ α β c a n
  · intro a
    exact (h_majorant_bound a).2.1
  · intro a
    exact (h_majorant_bound a).2.2
  · intro a
    exact (h_majorant_bound a).2.2

/-- **Theorem 1.4 (`\label{main-2}`, necessity & lower bound)**: if $H_\mu^{\alpha,\beta}$ is
well-defined and bounded from $\ell_{\overline{w}_1}^\infty$ into
$\ell_{\overline{w}_2}^\infty$, then $\mathcal{C}_\mu(\beta, \infty) < \infty$ and
$\mathcal{C}_\mu(\beta, \infty) \le \|H_\mu^{\alpha,\beta}\|$. Tested on
$a_m = (m + 1)_\alpha$ (`constRecipVec`). -/
theorem constMeasLInfty_lt_top_and_le_norm_of_bounded {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    [Fact (∀ n, 0 < weightLInfty1 α n)] [Fact (∀ n, 0 < weightLInfty2 α β n)]
    (hwd : WellDefinedGenHilbertLInfty μ α β (weightLInfty1 α))
    (hbdd : IsBoundedWeightedLInftyOp (weightLInfty1 α) (weightLInfty2 α β) (genHilbertOp μ α β)) :
    constMeasLInfty μ β < ⊤ ∧ constMeasLInftyReal μ β ≤ ‖hbdd.toCLM‖ := by
  let a : WeightedSeqLInfty (weightLInfty1 α) :=
    WeightedSeqLInfty.constRecipVec (w := weightLInfty1 α)
  have ha_norm : ‖a‖ = 1 := WeightedSeqLInfty.norm_constRecipVec
  have ha_apply : ∀ m : ℕ, a m = ((pochhammerReal (m : ℝ) α : ℝ) : ℂ) := by
    intro m
    change (((weightLInfty1 α m)⁻¹ : ℝ) : ℂ) = _
    rw [weightLInfty1_def, inv_inv]
  have ha_nonneg : ∀ m : ℕ, 0 ≤ pochhammerReal (m : ℝ) α := fun m ↦
    (pochhammerReal_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by linarith [Nat.cast_nonneg (α := ℝ) m])).le
  have hwd0 := hwd a a.mem 0
  have hsumA0 : Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
      genHilbertKernel α β m 0 * t ^ m * (1 - t) ^ 0 * ‖a m‖ ∂μ := by
    have hcongr : (fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        genHilbertKernel α β m 0 * t ^ m * (1 - t) ^ 0 * ‖a m‖ ∂μ) =
        fun m : ℕ ↦ Complex.re (genHilbertTerm μ α β a 0 m) := by
      ext m
      have hterm_eq : genHilbertTerm μ α β a 0 m =
          ((∫ t in Set.Ioo (0 : ℝ) 1, genHilbertKernel α β m 0 * t ^ m * (1 - t) ^ 0 *
            pochhammerReal (m : ℝ) α ∂μ : ℝ) : ℂ) := by
        rw [genHilbertTerm_def, ← integral_complex_ofReal]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [ha_apply m]
        push_cast
        ring
      rw [hterm_eq, Complex.ofReal_re]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [ha_apply m, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg m)]
    rw [hcongr]
    exact Complex.reCLM.summable hwd0
  have hp_βα : 0 < pochhammerReal (β - α) α := pochhammerReal_pos hβα (by linarith)
  have htonelli0 : ENNReal.ofReal (majorantIntegral μ α β a 0) =
      constMeasLInfty μ β * ENNReal.ofReal (pochhammerReal (β - α) α) := by
    have hlint_m : ∀ m : ℕ, ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1,
        genHilbertKernel α β m 0 * t ^ m * (1 - t) ^ 0 * ‖a m‖ ∂μ) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (genHilbertKernel α β m 0 * t ^ m *
          (1 - t) ^ 0 * ‖a m‖) ∂μ := by
      intro m
      have hint_m : IntegrableOn
          (fun t : ℝ ↦ genHilbertKernel α β m 0 * t ^ m * (1 - t) ^ 0 * ‖a m‖)
          (Set.Ioo (0 : ℝ) 1) μ :=
        (integrableOn_kernelFactor μ α β m 0).mul_const _
      have hae_m : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)),
          0 ≤ genHilbertKernel α β m 0 * t ^ m * (1 - t) ^ 0 * ‖a m‖ := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun t ht ↦
          mul_nonneg (kernelFactor_nonneg hα hβ hβα m 0 ht) (norm_nonneg _)
      exact ofReal_integral_eq_lintegral_ofReal hint_m hae_m
    have hmeas_m : ∀ m : ℕ, AEMeasurable (fun t : ℝ ↦
        ENNReal.ofReal (genHilbertKernel α β m 0 * t ^ m * (1 - t) ^ 0 * ‖a m‖))
        (μ.restrict (Set.Ioo (0 : ℝ) 1)) :=
      fun m ↦ (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
    have h_inner : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∑' m : ℕ, ENNReal.ofReal (genHilbertKernel α β m 0 * t ^ m *
          (1 - t) ^ 0 * ‖a m‖)) =
        ENNReal.ofReal (constMeasLInftyIntegrand β t) *
          ENNReal.ofReal (pochhammerReal (β - α) α) := by
      intro t ht
      have hterm_eq : ∀ m : ℕ,
          genHilbertKernel α β m 0 * t ^ m * (1 - t) ^ 0 * ‖a m‖ =
            genHilbertKernel α β m 0 * t ^ m * pochhammerReal (m : ℝ) α := by
        intro m
        rw [ha_apply m, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg m), pow_zero, mul_one]
      simp_rw [hterm_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg (mul_nonneg (genHilbertKernel_pos hα hβ hβα m 0).le
          (pow_nonneg ht.1.le m)) (ha_nonneg m))
        (hasSum_genHilbertKernel_mul_pochhammer_left hα hβ hβα 0 ht).summable,
        tsum_genHilbertKernel_mul_pochhammer_left hα hβ hβα 0 ht]
      have hpow_eq : (1 - t) ^ (-((0 : ℕ) : ℝ) - β - 1) = constMeasLInftyIntegrand β t := by
        rw [constMeasLInftyIntegrand_def]
        congr 1
        simp only [Nat.cast_zero, neg_zero, zero_sub]
      rw [hpow_eq]
      simp only [Nat.cast_zero, zero_add]
      exact ENNReal.ofReal_mul (constMeasLInftyIntegrand_nonneg β ht)
    calc
      ENNReal.ofReal (majorantIntegral μ α β a 0)
        = ∑' m : ℕ, ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1,
            genHilbertKernel α β m 0 * t ^ m * (1 - t) ^ 0 * ‖a m‖ ∂μ) :=
          ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
              mul_nonneg (kernelFactor_nonneg hα hβ hβα m 0 ht) (norm_nonneg _)) hsumA0
      _ = ∑' m : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (genHilbertKernel α β m 0 * t ^ m *
              (1 - t) ^ 0 * ‖a m‖) ∂μ :=
          tsum_congr hlint_m
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            (∑' m : ℕ, ENNReal.ofReal (genHilbertKernel α β m 0 * t ^ m *
              (1 - t) ^ 0 * ‖a m‖)) ∂μ :=
          (lintegral_tsum hmeas_m).symm
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (constMeasLInftyIntegrand β t) *
              ENNReal.ofReal (pochhammerReal (β - α) α) ∂μ :=
          setLIntegral_congr_fun measurableSet_Ioo h_inner
      _ = (∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (constMeasLInftyIntegrand β t) ∂μ) *
            ENNReal.ofReal (pochhammerReal (β - α) α) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = constMeasLInfty μ β * ENNReal.ofReal (pochhammerReal (β - α) α) := rfl
  have hfin : constMeasLInfty μ β < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hp_βα).ne'] at htonelli0
    exact ENNReal.ofReal_ne_top htonelli0
  refine ⟨hfin, ?_⟩
  have hA0_eq : majorantIntegral μ α β a 0 =
      constMeasLInftyReal μ β * pochhammerReal (β - α) α := by
    rw [← toReal_constMeasLInfty hfin]
    rw [← ENNReal.ofReal_toReal hfin.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at htonelli0
    exact (ENNReal.ofReal_eq_ofReal_iff (majorantIntegral_nonneg hα hβ hβα μ a 0)
      (mul_nonneg ENNReal.toReal_nonneg hp_βα.le)).mp htonelli0
  have hTa0 : ‖hbdd.toCLM a 0‖ = constMeasLInftyReal μ β * pochhammerReal (β - α) α := by
    rw [hbdd.toCLM_apply]
    have hof := genHilbertOp_ofReal_eq_majorantIntegral μ α β ha_nonneg 0
    have ha_fun : (a : ℕ → ℂ) = fun k : ℕ ↦ ((pochhammerReal (k : ℝ) α : ℝ) : ℂ) := by
      ext k; exact ha_apply k
    rw [ha_fun, hof, Complex.norm_real,
      Real.norm_of_nonneg (majorantIntegral_nonneg hα hβ hβα μ _ 0), ← ha_fun, hA0_eq]
  have hle0 := (hbdd.toCLM a).mul_norm_le_norm 0
  rw [weightLInfty2_def, Nat.cast_zero, zero_add, hTa0] at hle0
  have hcancel : (pochhammerReal (β - α) α)⁻¹ *
      (constMeasLInftyReal μ β * pochhammerReal (β - α) α) = constMeasLInftyReal μ β := by
    field_simp [hp_βα.ne']
  rw [hcancel] at hle0
  have hnorm_le := (hbdd.toCLM).le_opNorm a
  rw [ha_norm, mul_one] at hnorm_le
  exact hle0.trans hnorm_le

/-- **Theorem 1.4 (`\label{main-2}`, boundedness equivalence)**: let $\mu$ be a positive finite
Borel measure on $(0, 1)$ and $\alpha, \beta > -1$, $\beta - \alpha > -1$. Then
$H_\mu^{\alpha,\beta}$ is well-defined and bounded from $\ell_{\overline{w}_1}^\infty$ into
$\ell_{\overline{w}_2}^\infty$ if and only if $\mathcal{C}_\mu(\beta, \infty) < \infty$. -/
theorem genHilbertOp_bounded_linfty_iff {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    [Fact (∀ n, 0 < weightLInfty1 α n)] [Fact (∀ n, 0 < weightLInfty2 α β n)] :
    (WellDefinedGenHilbertLInfty μ α β (weightLInfty1 α) ∧
      IsBoundedWeightedLInftyOp (weightLInfty1 α) (weightLInfty2 α β) (genHilbertOp μ α β)) ↔
      constMeasLInfty μ β < ⊤ :=
  ⟨fun ⟨hwd, hbdd⟩ ↦ (constMeasLInfty_lt_top_and_le_norm_of_bounded hα hβ hβα hwd hbdd).1,
    fun hfin ↦ ⟨(isBoundedWeightedLInftyOp_genHilbertOp hα hβ hβα hfin).1,
      (isBoundedWeightedLInftyOp_genHilbertOp hα hβ hβα hfin).2.1⟩⟩

/-- **Theorem 1.4 (`\label{main-2}`, exact operator norm)**: when $H_\mu^{\alpha,\beta}$ is
bounded from $\ell_{\overline{w}_1}^\infty$ into $\ell_{\overline{w}_2}^\infty$, its operator
norm equals $\mathcal{C}_\mu(\beta, \infty)$. -/
theorem norm_genHilbertOp_linfty_eq {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    [Fact (∀ n, 0 < weightLInfty1 α n)] [Fact (∀ n, 0 < weightLInfty2 α β n)]
    (hwd : WellDefinedGenHilbertLInfty μ α β (weightLInfty1 α))
    (hbdd : IsBoundedWeightedLInftyOp (weightLInfty1 α) (weightLInfty2 α β) (genHilbertOp μ α β)) :
    ‖hbdd.toCLM‖ = constMeasLInftyReal μ β := by
  have hfin := (constMeasLInfty_lt_top_and_le_norm_of_bounded hα hβ hβα hwd hbdd).1
  have hle : ‖hbdd.toCLM‖ ≤ constMeasLInftyReal μ β :=
    hbdd.norm_toCLM_le (constMeasLInftyReal_nonneg μ β)
      (isBoundedWeightedLInftyOp_genHilbertOp hα hβ hβα hfin).2.2
  have hge : constMeasLInftyReal μ β ≤ ‖hbdd.toCLM‖ :=
    (constMeasLInfty_lt_top_and_le_norm_of_bounded hα hβ hβα hwd hbdd).2
  exact le_antisymm hle hge

end LInftyTheory

/-! ### Section 1: Corollary 1.5 and Remark 1.6 / Theorem 1.2 -/

section Corollaries

local instance instFactOnePosLInfty : Fact (∀ _ : ℕ, 0 < (1 : ℝ)) := ⟨fun _ ↦ zero_lt_one⟩

local instance instFactWeightLInfty1Zero : Fact (∀ n, 0 < weightLInfty1 0 n) :=
  ⟨fun n ↦ weightLInfty1_pos (by norm_num) n⟩

local instance instFactWeightLInfty2ZeroZero : Fact (∀ n, 0 < weightLInfty2 0 0 n) :=
  ⟨fun n ↦ weightLInfty2_pos (by norm_num) (by norm_num) n⟩

local instance instFactWeightAlphaZeroZero : Fact (∀ n, 0 < weightAlphaZero 0 n) :=
  ⟨fun n ↦ pochhammerReal_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private lemma weightLp1_zero_left_eq (β p : ℝ) :
    weightLp1 0 β p = weightAlphaZero β := by
  ext m
  exact weightLp1_zero_left β p m

private lemma weightLp2_zero_left_eq {β : ℝ} (hβ : -1 < β) (p : ℝ) :
    weightLp2 0 β p = weightAlphaZero β := by
  ext m
  exact weightLp2_zero_left hβ p m

private lemma weightLInfty1_zero_left_eq :
    weightLInfty1 0 = fun _ ↦ 1 := by
  ext m
  exact weightLInfty1_zero_left m

private lemma weightLInfty2_zero_left_eq {β : ℝ} (hβ : -1 < β) :
    weightLInfty2 0 β = fun _ ↦ 1 := by
  ext m
  exact weightLInfty2_zero_left hβ m

private lemma isBoundedWeightedLpOp_congr {w₁ w₁' w₂ w₂' : ℕ → ℝ} {p : ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₁' n)]
    [Fact (1 ≤ p)]
    (hw₁ : w₁ = w₁') (hw₂ : w₂ = w₂')
    {T T' : (ℕ → ℂ) → (ℕ → ℂ)} (hT : T = T') :
    IsBoundedWeightedLpOp w₁ w₂ p T ↔ IsBoundedWeightedLpOp w₁' w₂' p T' := by
  subst hw₁ hw₂ hT
  rfl

private lemma isBoundedWeightedLInftyOp_congr {w₁ w₁' w₂ w₂' : ℕ → ℝ}
    [Fact (∀ n, 0 < w₁ n)] [Fact (∀ n, 0 < w₁' n)]
    (hw₁ : w₁ = w₁') (hw₂ : w₂ = w₂')
    {T T' : (ℕ → ℂ) → (ℕ → ℂ)} (hT : T = T') :
    IsBoundedWeightedLInftyOp w₁ w₂ T ↔ IsBoundedWeightedLInftyOp w₁' w₂' T' := by
  subst hw₁ hw₂ hT
  rfl

/-- **Corollary 1.5 (1) (`\label{cor}`, boundedness on $\ell_w^p$)**: for $\beta > -1$ and
$1 \le p < \infty$ with $w(m) = (m + 1)_\beta$, $H_\mu^\beta$ is well-defined and bounded on
$\ell_w^p$ if and only if $\mathcal{C}_\mu(\beta, p) < \infty$. -/
theorem genHilbertOpBeta_bounded_lp_iff {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {β p : ℝ} (hβ : -1 < β) (hp : 1 ≤ p)
    [Fact (∀ n, 0 < weightAlphaZero β n)] [Fact (1 ≤ p)] :
    (WellDefinedGenHilbertLp μ 0 β (weightAlphaZero β) p ∧
      IsBoundedWeightedLpOp (weightAlphaZero β) (weightAlphaZero β) p
        (genHilbertOpBeta μ β)) ↔
      constMeasLp μ β p < ⊤ := by
  have : Fact (∀ n, 0 < weightLp1 0 β p n) :=
    ⟨fun n ↦ weightLp1_pos (by norm_num) hβ p n⟩
  have : Fact (∀ n, 0 < weightLp2 0 β p n) :=
    ⟨fun n ↦ weightLp2_pos hβ (by linarith) p n⟩
  have h := genHilbertOp_bounded_lp_iff (μ := μ) (by norm_num : (-1 : ℝ) < 0) hβ
    (by linarith : -1 < β - 0) hp
  have hw1 : weightLp1 0 β p = weightAlphaZero β := weightLp1_zero_left_eq β p
  have hw2 : weightLp2 0 β p = weightAlphaZero β := weightLp2_zero_left_eq hβ p
  have hop : genHilbertOp μ 0 β = genHilbertOpBeta μ β := genHilbertOp_zero_left μ hβ
  have hwd_iff : WellDefinedGenHilbertLp μ 0 β (weightAlphaZero β) p ↔
      WellDefinedGenHilbertLp μ 0 β (weightLp1 0 β p) p := by rw [hw1]
  rw [and_congr hwd_iff (isBoundedWeightedLpOp_congr hw1.symm hw2.symm hop.symm)]
  exact h

/-- **Corollary 1.5 (1) (`\label{cor}`, exact norm on $\ell_w^p$)**: when $H_\mu^\beta$ is
bounded on $\ell_w^p$ ($w(m) = (m + 1)_\beta$), its operator norm is $\mathcal{C}_\mu(\beta, p)$. -/
theorem norm_genHilbertOpBeta_lp_eq {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {β p : ℝ} (hβ : -1 < β) (hp : 1 ≤ p)
    [Fact (∀ n, 0 < weightLp1 0 β p n)] [Fact (∀ n, 0 < weightLp2 0 β p n)] [Fact (1 ≤ p)]
    (hwd : WellDefinedGenHilbertLp μ 0 β (weightLp1 0 β p) p)
    (hbdd : IsBoundedWeightedLpOp (weightLp1 0 β p) (weightLp2 0 β p) p
      (genHilbertOpBeta μ β)) :
    ‖hbdd.toCLM‖ = constMeasLpReal μ β p := by
  have hbdd' : IsBoundedWeightedLpOp (weightLp1 0 β p) (weightLp2 0 β p) p
      (genHilbertOp μ 0 β) := by
    rwa [genHilbertOp_zero_left μ hβ]
  have h := norm_genHilbertOp_lp_eq (μ := μ) (by norm_num : (-1 : ℝ) < 0) hβ
    (by linarith : -1 < β - 0) hp hwd hbdd'
  have hclm : hbdd.toCLM = hbdd'.toCLM := by
    ext a n
    rw [hbdd.toCLM_apply, hbdd'.toCLM_apply, genHilbertOp_zero_left μ hβ]
  rwa [hclm]

/-- **Corollary 1.5 (2) (`\label{cor}`, boundedness on $\ell^\infty$)**: for $\beta > -1$,
$H_\mu^\beta$ is well-defined and bounded on $\ell^\infty$ if and only if
$\mathcal{C}_\mu(\beta, \infty) < \infty$. -/
theorem genHilbertOpBeta_bounded_linfty_iff {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {β : ℝ} (hβ : -1 < β) :
    (WellDefinedGenHilbertLInfty μ 0 β (fun _ ↦ 1) ∧
      IsBoundedWeightedLInftyOp (fun _ ↦ 1) (fun _ ↦ 1) (genHilbertOpBeta μ β)) ↔
      constMeasLInfty μ β < ⊤ := by
  have : Fact (∀ n, 0 < weightLInfty2 0 β n) :=
    ⟨fun n ↦ weightLInfty2_pos hβ (by linarith) n⟩
  have h := genHilbertOp_bounded_linfty_iff (μ := μ) (by norm_num : (-1 : ℝ) < 0) hβ
    (by linarith : -1 < β - 0)
  have hw1 : weightLInfty1 0 = fun _ ↦ 1 := weightLInfty1_zero_left_eq
  have hw2 : weightLInfty2 0 β = fun _ ↦ 1 := weightLInfty2_zero_left_eq hβ
  have hop : genHilbertOp μ 0 β = genHilbertOpBeta μ β := genHilbertOp_zero_left μ hβ
  have hwd_iff : WellDefinedGenHilbertLInfty μ 0 β (fun _ ↦ 1) ↔
      WellDefinedGenHilbertLInfty μ 0 β (weightLInfty1 0) := by rw [hw1]
  rw [and_congr hwd_iff (isBoundedWeightedLInftyOp_congr hw1.symm hw2.symm hop.symm)]
  exact h

/-- **Corollary 1.5 (2) (`\label{cor}`, exact norm on $\ell^\infty$)**: when $H_\mu^\beta$ is
bounded on $\ell^\infty$, its operator norm is $\mathcal{C}_\mu(\beta, \infty)$. -/
theorem norm_genHilbertOpBeta_linfty_eq {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {β : ℝ} (hβ : -1 < β)
    [Fact (∀ n, 0 < weightLInfty2 0 β n)]
    (hwd : WellDefinedGenHilbertLInfty μ 0 β (weightLInfty1 0))
    (hbdd : IsBoundedWeightedLInftyOp (weightLInfty1 0) (weightLInfty2 0 β)
      (genHilbertOpBeta μ β)) :
    ‖hbdd.toCLM‖ = constMeasLInftyReal μ β := by
  have hbdd' : IsBoundedWeightedLInftyOp (weightLInfty1 0) (weightLInfty2 0 β)
      (genHilbertOp μ 0 β) := by
    rwa [genHilbertOp_zero_left μ hβ]
  have h := norm_genHilbertOp_linfty_eq (μ := μ) (by norm_num : (-1 : ℝ) < 0) hβ
    (by linarith : -1 < β - 0) hwd hbdd'
  have hclm : hbdd.toCLM = hbdd'.toCLM := by
    ext a n
    rw [hbdd.toCLM_apply, hbdd'.toCLM_apply, genHilbertOp_zero_left μ hβ]
  rwa [hclm]

/-- **Remark 1.6 / Theorem 1.2 (`\label{ath}`, Athanasiou's theorem on $\ell^p$)**: setting
$\beta = 0$ in Corollary 1.5 recovers Athanasiou's characterization of boundedness and exact
operator norm of $H_\mu$ on unweighted $\ell^p$ ($1 \le p < \infty$). -/
theorem athanasiouOp_bounded_lp_iff {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ p)] :
    (WellDefinedGenHilbertLp μ 0 0 (fun _ ↦ 1) p ∧
      IsBoundedWeightedLpOp (fun _ ↦ 1) (fun _ ↦ 1) p (athanasiouOp μ)) ↔
      constMeasLp μ 0 p < ⊤ := by
  have h := genHilbertOpBeta_bounded_lp_iff (μ := μ) (by norm_num : (-1 : ℝ) < 0) hp
  have hp0 : weightAlphaZero 0 = fun _ ↦ 1 := by
    ext m; exact pochhammerReal_zero (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hop0 : genHilbertOpBeta μ 0 = athanasiouOp μ := genHilbertOpBeta_zero μ
  have hwd_iff : WellDefinedGenHilbertLp μ 0 0 (fun _ ↦ 1) p ↔
      WellDefinedGenHilbertLp μ 0 0 (weightAlphaZero 0) p := by rw [hp0]
  rw [and_congr hwd_iff (isBoundedWeightedLpOp_congr hp0.symm hp0.symm hop0.symm)]
  exact h

/-- **Remark 1.6 / Theorem 1.2 (`\label{ath}`, Athanasiou's norm on $\ell^p$)**: when $H_\mu$ is
bounded on $\ell^p$, its operator norm equals $\mathcal{C}_\mu(0, p)$. -/
theorem norm_athanasiouOp_lp_eq {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {p : ℝ} (hp : 1 ≤ p)
    [Fact (∀ n, 0 < weightLp1 0 0 p n)] [Fact (∀ n, 0 < weightLp2 0 0 p n)] [Fact (1 ≤ p)]
    (hwd : WellDefinedGenHilbertLp μ 0 0 (weightLp1 0 0 p) p)
    (hbdd : IsBoundedWeightedLpOp (weightLp1 0 0 p) (weightLp2 0 0 p) p (athanasiouOp μ)) :
    ‖hbdd.toCLM‖ = constMeasLpReal μ 0 p := by
  have hop0 : genHilbertOpBeta μ 0 = athanasiouOp μ := genHilbertOpBeta_zero μ
  have hbdd' : IsBoundedWeightedLpOp (weightLp1 0 0 p) (weightLp2 0 0 p) p
      (genHilbertOpBeta μ 0) := by
    rwa [hop0]
  have h := norm_genHilbertOpBeta_lp_eq (μ := μ) (by norm_num : (-1 : ℝ) < 0) hp hwd hbdd'
  have hclm : hbdd.toCLM = hbdd'.toCLM := by
    ext a n
    rw [hbdd.toCLM_apply, hbdd'.toCLM_apply, genHilbertOpBeta_zero]
  rwa [hclm]

/-- **Remark 1.6 / Theorem 1.2 (`\label{ath}`, Athanasiou's theorem on $\ell^\infty$)**: setting
$\beta = 0$ in Corollary 1.5 recovers Athanasiou's characterization of boundedness and exact
operator norm of $H_\mu$ on unweighted $\ell^\infty$. -/
theorem athanasiouOp_bounded_linfty_iff {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))] :
    (WellDefinedGenHilbertLInfty μ 0 0 (fun _ ↦ 1) ∧
      IsBoundedWeightedLInftyOp (fun _ ↦ 1) (fun _ ↦ 1) (athanasiouOp μ)) ↔
      constMeasLInfty μ 0 < ⊤ := by
  have h := genHilbertOpBeta_bounded_linfty_iff (μ := μ) (by norm_num : (-1 : ℝ) < 0)
  have hop0 : genHilbertOpBeta μ 0 = athanasiouOp μ := genHilbertOpBeta_zero μ
  rwa [hop0] at h

/-- **Remark 1.6 / Theorem 1.2 (`\label{ath}`, Athanasiou's norm on $\ell^\infty$)**: when
$H_\mu$ is bounded on $\ell^\infty$, its operator norm equals $\mathcal{C}_\mu(0, \infty)$. -/
theorem norm_athanasiouOp_linfty_eq {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    (hwd : WellDefinedGenHilbertLInfty μ 0 0 (weightLInfty1 0))
    (hbdd : IsBoundedWeightedLInftyOp (weightLInfty1 0) (weightLInfty2 0 0) (athanasiouOp μ)) :
    ‖hbdd.toCLM‖ = constMeasLInftyReal μ 0 := by
  have hop0 : genHilbertOpBeta μ 0 = athanasiouOp μ := genHilbertOpBeta_zero μ
  have hbdd' : IsBoundedWeightedLInftyOp (weightLInfty1 0) (weightLInfty2 0 0)
      (genHilbertOpBeta μ 0) := by
    rwa [hop0]
  have h := norm_genHilbertOpBeta_linfty_eq (μ := μ) (by norm_num : (-1 : ℝ) < 0) hwd hbdd'
  have hclm : hbdd.toCLM = hbdd'.toCLM := by
    ext a n
    rw [hbdd.toCLM_apply, hbdd'.toCLM_apply, genHilbertOpBeta_zero]
  rwa [hclm]

end Corollaries

end Papers.arxiv_2504_19743
