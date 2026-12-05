module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Matvei Zhukov, "Sharp
   constants relating the sub-Gaussian norm and the sub-Gaussian parameter", arXiv:2507.05928v1
   (2025), https://arxiv.org/abs/2507.05928 (published in Electronic Communications in
   Probability, 2026, DOI: https://doi.org/10.1214/26-ecp761). Original paper copyright (c)
   2025–2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2507_05928.Defs

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Continuity of the MGF and Compactness of the Centered $\psi_2$-Unit-Ball Moment Set

Continuity of the moment-generating function $\mu \mapsto M_\mu(s)$ on the centered
$\psi_2$-unit-ball moment set $\mathcal{H}$, tightness, closedness, and Prokhorov compactness of
$\mathcal{H}$ in the topology of weak convergence on $\mathcal{P}(\mathbb{R})$, and attainment of
the supremum of $\mu \mapsto M_\mu(s)$ on $\mathcal{H}$ for every $s \in \mathbb{R}$, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_05928.continuousOn_measureMGF_momentSet`: Continuity of
  `fun μ ↦ measureMGF μ s` on `momentSet` in the weak-convergence topology for every `s : ℝ`.
* `Papers.arxiv_2507_05928.isTightMeasureSet_coe_momentSet`: Tightness of the underlying family
  of Borel probability measures `{((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ momentSet}`.
* `Papers.arxiv_2507_05928.isClosed_momentSet`: Weak closedness of `momentSet` in
  `ProbabilityMeasure ℝ`.
* `Papers.arxiv_2507_05928.isCompact_momentSet`: Weak compactness of `momentSet` in
  `ProbabilityMeasure ℝ`.
* `Papers.arxiv_2507_05928.exists_isMaxOn_measureMGF_momentSet`,
  `Papers.arxiv_2507_05928.measureMGF_le_of_isMaxOn`: Attainment of the maximum of
  `fun μ ↦ measureMGF μ s` on `momentSet` for every `s : ℝ`, and the resulting upper bound.

## Source correspondence

* Lemma 2.4: `continuousOn_measureMGF_momentSet`.
* Lemma 2.5: `isTightMeasureSet_coe_momentSet`, `isClosed_momentSet`, `isCompact_momentSet`.
* Proposition 2.2: `exists_isMaxOn_measureMGF_momentSet`, `measureMGF_le_of_isMaxOn`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2507_05928

/-! ### Continuity of the moment-generating function on `momentSet` -/

section Continuity

private noncomputable def expTruncBCF (s K : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ min (Real.exp (s * x)) (Real.exp (|s| * K)))
    (by fun_prop)
    (Real.exp (|s| * K))
    (fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact min_le_right _ _)

private lemma expTruncBCF_apply (s K x : ℝ) :
    expTruncBCF s K x = min (Real.exp (s * x)) (Real.exp (|s| * K)) := rfl

private lemma exp_sub_expTruncBCF_nonneg (s K x : ℝ) :
    0 ≤ Real.exp (s * x) - expTruncBCF s K x := by
  rw [sub_nonneg, expTruncBCF_apply]
  exact min_le_left _ _

private lemma exp_sub_expTruncBCF_le_indicator (s K x : ℝ) :
    Real.exp (s * x) - expTruncBCF s K x ≤
      Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|) x := by
  by_cases hx : K ≤ |x|
  · rw [Set.indicator_of_mem hx, expTruncBCF_apply]
    have hnonneg : 0 ≤ min (Real.exp (s * x)) (Real.exp (|s| * K)) :=
      le_min (Real.exp_pos _).le (Real.exp_pos _).le
    have hexp : Real.exp (s * x) ≤ Real.exp |s * x| :=
      Real.exp_le_exp.mpr (le_abs_self _)
    linarith
  · rw [Set.indicator_of_notMem hx, expTruncBCF_apply]
    have hlt : |x| < K := not_le.mp hx
    have hle : s * x ≤ |s| * K := by
      calc s * x ≤ |s * x| := le_abs_self _
        _ = |s| * |x| := abs_mul s x
        _ ≤ |s| * K := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg s)
    rw [min_eq_left (Real.exp_le_exp.mpr hle), sub_self]

private lemma abs_measureMGF_sub_integral_expTruncBCF_le {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ momentSet) {s K : ℝ} (hK : 2 * |s| ≤ K) :
    |measureMGF μ s - ∫ x : ℝ, expTruncBCF s K x ∂(μ : Measure ℝ)| ≤
      2 * Real.exp (-(K ^ 2) / 2) := by
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (s * x)) (μ : Measure ℝ) :=
    integrable_exp_mul_of_lintegral_exp_sq_le_two hμ.1 s
  have hint_trunc : Integrable (fun x : ℝ ↦ expTruncBCF s K x) (μ : Measure ℝ) :=
    (expTruncBCF s K).integrable (μ : Measure ℝ)
  have hm : MeasurableSet {y : ℝ | K ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint_ind :
      Integrable (Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|)) (μ : Measure ℝ) :=
    (integrable_exp_abs_mul_of_lintegral_exp_sq_le_two hμ.1 s).indicator hm
  have hnonneg : 0 ≤ ∫ x : ℝ, (Real.exp (s * x) - expTruncBCF s K x) ∂(μ : Measure ℝ) :=
    integral_nonneg (exp_sub_expTruncBCF_nonneg s K)
  have hmono :
      ∫ x : ℝ, (Real.exp (s * x) - expTruncBCF s K x) ∂(μ : Measure ℝ) ≤
        ∫ x : ℝ, Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|) x ∂(μ : Measure ℝ) :=
    integral_mono (hint_exp.sub hint_trunc) hint_ind (exp_sub_expTruncBCF_le_indicator s K)
  rw [measureMGF_def, mgf]
  simp only [id_eq]
  rw [← integral_sub hint_exp hint_trunc, abs_of_nonneg hnonneg]
  exact hmono.trans (integral_indicator_exp_abs_mul_le hμ.1 hK)

private lemma exists_trunc_cutoff (s ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 2 * |s| ≤ K ∧ 2 * Real.exp (-(K ^ 2) / 2) < ε / 3 := by
  let K : ℝ := max (2 * |s|) (max 2 (6 / ε + 1))
  refine ⟨K, le_max_left _ _, ?_⟩
  have hK2 : 2 ≤ K := (le_max_left 2 (6 / ε + 1)).trans (le_max_right _ _)
  have hKε : 6 / ε + 1 ≤ K := (le_max_right 2 (6 / ε + 1)).trans (le_max_right _ _)
  have hKpos : 0 < K := by linarith
  have h6ε : 0 < 6 / ε := div_pos (by norm_num) hε
  have hKsq : 2 * (6 / ε + 1) ≤ K ^ 2 := by
    calc 2 * (6 / ε + 1) ≤ K * K := mul_le_mul hK2 hKε (by positivity) hKpos.le
      _ = K ^ 2 := (sq K).symm
  have hhalf : 6 / ε < K ^ 2 / 2 := by linarith
  have hexp_gt : 6 / ε < Real.exp (K ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (K ^ 2 / 2)]
  have hneg : -(K ^ 2) / 2 = -(K ^ 2 / 2) := by ring
  rw [hneg, Real.exp_neg]
  have hinv : (Real.exp (K ^ 2 / 2))⁻¹ < (6 / ε)⁻¹ := inv_strictAnti₀ h6ε hexp_gt
  calc 2 * (Real.exp (K ^ 2 / 2))⁻¹ < 2 * (6 / ε)⁻¹ := by linarith
    _ = ε / 3 := by field_simp; ring

/-- For every `s : ℝ`, the moment-generating functional `μ ↦ measureMGF μ s` is continuous on
`momentSet` in the topology of weak convergence. -/
theorem continuousOn_measureMGF_momentSet (s : ℝ) :
    ContinuousOn (fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s) momentSet := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro ⟨μ, hμ⟩
  change Tendsto (fun ν : momentSet ↦ measureMGF ν.1 s) (𝓝 ⟨μ, hμ⟩) (𝓝 (measureMGF μ s))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := exists_trunc_cutoff s ε hε
  have hcont : Continuous (fun ν : ProbabilityMeasure ℝ ↦
      ∫ x : ℝ, expTruncBCF s K x ∂(ν : Measure ℝ)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (expTruncBCF s K)
  have htendsto : Tendsto (fun ν : momentSet ↦ ∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ))
      (𝓝 ⟨μ, hμ⟩) (𝓝 (∫ x : ℝ, expTruncBCF s K x ∂(μ : Measure ℝ))) :=
    (hcont.continuousAt (x := μ)).tendsto.comp continuousAt_subtype_val.tendsto
  filter_upwards [(Metric.tendsto_nhds.mp htendsto) (ε / 3) (by positivity)] with ν hν
  rw [Real.dist_eq] at hν ⊢
  have h1 := abs_measureMGF_sub_integral_expTruncBCF_le ν.2 hK
  have h2 := abs_measureMGF_sub_integral_expTruncBCF_le hμ hK
  have htri :
      |measureMGF ν.1 s - measureMGF μ s| ≤
        |measureMGF ν.1 s - ∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)| +
          |(∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)) -
            ∫ x : ℝ, expTruncBCF s K x ∂(μ : Measure ℝ)| +
          |(∫ x : ℝ, expTruncBCF s K x ∂(μ : Measure ℝ)) - measureMGF μ s| := by
    calc |measureMGF ν.1 s - measureMGF μ s|
        = |(measureMGF ν.1 s - ∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)) +
            ((∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)) - measureMGF μ s)| := by ring_nf
      _ ≤ |measureMGF ν.1 s - ∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)| +
            |(∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)) - measureMGF μ s| :=
          abs_add_le _ _
      _ = |measureMGF ν.1 s - ∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)| +
            |((∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)) -
              ∫ x : ℝ, expTruncBCF s K x ∂(μ : Measure ℝ)) +
              ((∫ x : ℝ, expTruncBCF s K x ∂(μ : Measure ℝ)) - measureMGF μ s)| := by ring_nf
      _ ≤ |measureMGF ν.1 s - ∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)| +
            (|(∫ x : ℝ, expTruncBCF s K x ∂(ν.1 : Measure ℝ)) -
              ∫ x : ℝ, expTruncBCF s K x ∂(μ : Measure ℝ)| +
              |(∫ x : ℝ, expTruncBCF s K x ∂(μ : Measure ℝ)) - measureMGF μ s|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ = _ := by ring
  rw [abs_sub_comm (∫ x : ℝ, expTruncBCF s K x ∂(μ : Measure ℝ)) (measureMGF μ s)] at htri
  linarith

end Continuity

/-! ### Tightness, closedness, and compactness of `momentSet` -/

section Compactness

/-- The underlying set of Borel measures of `momentSet` is tight. -/
theorem isTightMeasureSet_coe_momentSet :
    IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ momentSet} := by
  refine isTightMeasureSet_of_tendsto_measure_compl_closedBall (x := (0 : ℝ)) ?_
  have hf_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (x ^ 2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_pow 2)).measurable
  have hsup : ∀ r : ℝ, 0 < r →
      (⨆ m ∈ {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ momentSet},
        m (Metric.closedBall (0 : ℝ) r)ᶜ) ≤ ENNReal.ofReal (Real.exp (-(r ^ 2))) * 2 := by
    intro r hr
    refine iSup₂_le ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have hsub : (Metric.closedBall (0 : ℝ) r)ᶜ ⊆
        {x : ℝ | ENNReal.ofReal (Real.exp (r ^ 2)) ≤ ENNReal.ofReal (Real.exp (x ^ 2))} := by
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le,
        mem_compl_iff] at hx
      simp only [mem_ofPred_eq]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      calc r ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ hr.le hx.le 2
        _ = x ^ 2 := sq_abs x
    have hmul := mul_meas_ge_le_lintegral (μ := (μ : Measure ℝ)) hf_meas
      (ENNReal.ofReal (Real.exp (r ^ 2)))
    have hprod : ENNReal.ofReal (Real.exp (-(r ^ 2))) * ENNReal.ofReal (Real.exp (r ^ 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    calc (μ : Measure ℝ) (Metric.closedBall (0 : ℝ) r)ᶜ
        ≤ (μ : Measure ℝ) {x : ℝ |
            ENNReal.ofReal (Real.exp (r ^ 2)) ≤ ENNReal.ofReal (Real.exp (x ^ 2))} :=
          measure_mono hsub
      _ = 1 * (μ : Measure ℝ) {x : ℝ |
            ENNReal.ofReal (Real.exp (r ^ 2)) ≤ ENNReal.ofReal (Real.exp (x ^ 2))} :=
          (one_mul _).symm
      _ = ENNReal.ofReal (Real.exp (-(r ^ 2))) *
            (ENNReal.ofReal (Real.exp (r ^ 2)) *
              (μ : Measure ℝ) {x : ℝ |
                ENNReal.ofReal (Real.exp (r ^ 2)) ≤ ENNReal.ofReal (Real.exp (x ^ 2))}) := by
          rw [← hprod, mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp (-(r ^ 2))) * 2 :=
          mul_le_mul_of_nonneg_left (hmul.trans hμ.1) zero_le
  have ht_neg : Tendsto (fun r : ℝ ↦ -(r ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht_exp : Tendsto (fun r : ℝ ↦ Real.exp (-(r ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ht_neg
  have ht_enn : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-(r ^ 2))) * 2) atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 0).comp ht_exp)
      (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    simpa using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_enn
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact hsup r hr

private noncomputable def expSqTruncBCF (k : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ min (Real.exp (x ^ 2)) (k : ℝ))
    (by fun_prop)
    (k : ℝ)
    (fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg k))]
      exact min_le_right _ _)

private lemma expSqTruncBCF_apply (k : ℕ) (x : ℝ) :
    expSqTruncBCF k x = min (Real.exp (x ^ 2)) (k : ℝ) := rfl

private lemma expSqTruncBCF_nonneg (k : ℕ) (x : ℝ) : 0 ≤ expSqTruncBCF k x :=
  le_min (Real.exp_pos _).le (Nat.cast_nonneg k)

private lemma lintegral_exp_sq_le_two_of_tendsto {u : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ}
    (hu : ∀ n : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(u n : Measure ℝ) ≤ 2)
    (hlim : Tendsto u atTop (𝓝 μ)) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ : Measure ℝ) ≤ 2 := by
  let g : ℕ → ℝ → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (expSqTruncBCF k x)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
    ENNReal.measurable_ofReal.comp (expSqTruncBCF k).continuous.measurable
  have hg_mono : Monotone g := by
    intro a b hab x
    refine ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)
    exact Nat.cast_le.mpr hab
  have hg_iSup : ∀ x : ℝ, (⨆ k : ℕ, g k x) = ENNReal.ofReal (Real.exp (x ^ 2)) := by
    intro x
    refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (Real.exp (x ^ 2))
    have hkx : g k x = ENNReal.ofReal (Real.exp (x ^ 2)) := by
      simp only [g, expSqTruncBCF_apply, min_eq_left hk]
    exact hkx ▸ le_iSup (fun m ↦ g m x) k
  simp_rw [← hg_iSup]
  rw [lintegral_iSup hg_meas hg_mono]
  refine iSup_le fun k ↦ ?_
  have hint_k : Integrable (fun x : ℝ ↦ expSqTruncBCF k x) (μ : Measure ℝ) :=
    (expSqTruncBCF k).integrable (μ : Measure ℝ)
  have heq : ∫⁻ x : ℝ, g k x ∂(μ : Measure ℝ) =
      ENNReal.ofReal (∫ x : ℝ, expSqTruncBCF k x ∂(μ : Measure ℝ)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ (expSqTruncBCF_nonneg k))).symm
  rw [heq, ← ENNReal.ofReal_ofNat]
  refine ENNReal.ofReal_le_ofReal ?_
  have htendsto :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (expSqTruncBCF k)
  refine le_of_tendsto' htendsto fun n ↦ ?_
  have hint_n := integrable_exp_sq_of_lintegral_exp_sq_le (hu n) ENNReal.ofNat_lt_top
  calc ∫ x : ℝ, expSqTruncBCF k x ∂(u n : Measure ℝ)
      ≤ ∫ x : ℝ, Real.exp (x ^ 2) ∂(u n : Measure ℝ) :=
        integral_mono ((expSqTruncBCF k).integrable _) hint_n fun _ ↦ min_le_left _ _
    _ ≤ 2 := (lintegral_exp_sq_le_two_iff_integral hint_n).mp (hu n)

private noncomputable def idTruncBCF (K : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max (-K) (min K x))
    (by fun_prop)
    |K|
    (fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · exact (neg_le_neg (le_abs_self K)).trans (le_max_left _ _)
      · exact max_le (by linarith [neg_abs_le K, le_abs_self K])
          ((min_le_left K x).trans (le_abs_self K)))

private lemma idTruncBCF_apply (K x : ℝ) :
    idTruncBCF K x = max (-K) (min K x) := rfl

private lemma abs_idTruncBCF_sub_le_indicator {K : ℝ} (hK : 0 ≤ K) (x : ℝ) :
    |idTruncBCF K x - x| ≤ Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ |y|) x := by
  by_cases hx : K ≤ |x|
  · rw [Set.indicator_of_mem hx, idTruncBCF_apply]
    rcases le_total 0 x with hx0 | hx0
    · have hmin0 : 0 ≤ min K x := le_min hK hx0
      have hmax : max (-K) (min K x) = min K x := max_eq_right (by linarith)
      rw [hmax, abs_of_nonpos (sub_nonpos.mpr (min_le_right K x)), abs_of_nonneg hx0]
      linarith
    · have hmin : min K x = x := min_eq_right (by linarith)
      have hmax_le : max (-K) x ≤ 0 := max_le (by linarith) hx0
      rw [hmin, abs_of_nonneg (sub_nonneg.mpr (le_max_right (-K) x)), abs_of_nonpos hx0]
      linarith
  · rw [Set.indicator_of_notMem hx, idTruncBCF_apply]
    have hlt : |x| < K := not_le.mp hx
    obtain ⟨h1, h2⟩ := abs_le.mp hlt.le
    rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]

private lemma abs_integral_idTruncBCF_sub_integral_id_le {ν : ProbabilityMeasure ℝ}
    (hν : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(ν : Measure ℝ) ≤ 2)
    {K : ℝ} (hK : 2 ≤ K) :
    |(∫ x : ℝ, idTruncBCF K x ∂(ν : Measure ℝ)) - ∫ x : ℝ, x ∂(ν : Measure ℝ)| ≤
      2 * Real.exp (-(K ^ 2) / 2) := by
  have hK0 : 0 ≤ K := zero_le_two.trans hK
  have hint_id : Integrable (fun x : ℝ ↦ x) (ν : Measure ℝ) :=
    integrable_id_of_lintegral_exp_sq_le_two hν
  have hint_trunc : Integrable (fun x : ℝ ↦ idTruncBCF K x) (ν : Measure ℝ) :=
    (idTruncBCF K).integrable (ν : Measure ℝ)
  have hm : MeasurableSet {y : ℝ | K ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint_ind :
      Integrable (Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ |y|)) (ν : Measure ℝ) :=
    hint_id.abs.indicator hm
  rw [← integral_sub hint_trunc hint_id]
  calc |∫ x : ℝ, (idTruncBCF K x - x) ∂(ν : Measure ℝ)|
      ≤ ∫ x : ℝ, |idTruncBCF K x - x| ∂(ν : Measure ℝ) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ |y|) x ∂(ν : Measure ℝ) :=
        integral_mono (hint_trunc.sub hint_id).abs hint_ind (abs_idTruncBCF_sub_le_indicator hK0)
    _ ≤ 2 * Real.exp (-(K ^ 2) / 2) :=
        integral_indicator_abs_le hν hK

private lemma integral_id_eq_zero_of_tendsto {u : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hu : ∀ n : ℕ, u n ∈ momentSet)
    (hμ1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ : Measure ℝ) ≤ 2)
    (hlim : Tendsto u atTop (𝓝 μ)) :
    ∫ x : ℝ, x ∂(μ : Measure ℝ) = 0 := by
  have hbound : ∀ K : ℝ, 2 ≤ K →
      |∫ x : ℝ, x ∂(μ : Measure ℝ)| ≤ 4 * Real.exp (-(K ^ 2) / 2) := by
    intro K hK
    have htendsto := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (idTruncBCF K)
    have hlim_abs :
        |∫ x : ℝ, idTruncBCF K x ∂(μ : Measure ℝ)| ≤ 2 * Real.exp (-(K ^ 2) / 2) := by
      refine le_of_tendsto' htendsto.abs fun n ↦ ?_
      have hsub := abs_integral_idTruncBCF_sub_integral_id_le (hu n).1 hK
      rwa [(hu n).2, sub_zero] at hsub
    have hμ_sub := abs_integral_idTruncBCF_sub_integral_id_le hμ1 hK
    have htri :
        |∫ x : ℝ, x ∂(μ : Measure ℝ)| ≤
          |∫ x : ℝ, idTruncBCF K x ∂(μ : Measure ℝ)| +
            |(∫ x : ℝ, idTruncBCF K x ∂(μ : Measure ℝ)) - ∫ x : ℝ, x ∂(μ : Measure ℝ)| := by
      calc |∫ x : ℝ, x ∂(μ : Measure ℝ)|
          = |(∫ x : ℝ, idTruncBCF K x ∂(μ : Measure ℝ)) -
              ((∫ x : ℝ, idTruncBCF K x ∂(μ : Measure ℝ)) - ∫ x : ℝ, x ∂(μ : Measure ℝ))| := by
            ring_nf
        _ ≤ |∫ x : ℝ, idTruncBCF K x ∂(μ : Measure ℝ)| +
              |(∫ x : ℝ, idTruncBCF K x ∂(μ : Measure ℝ)) - ∫ x : ℝ, x ∂(μ : Measure ℝ)| :=
            abs_sub _ _
    linarith
  have ht_neg : Tendsto (fun K : ℝ ↦ -(K ^ 2) / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).atBot_div_const
      zero_lt_two
  have ht_rhs : Tendsto (fun K : ℝ ↦ 4 * Real.exp (-(K ^ 2) / 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp ht_neg).const_mul 4
  have habs_le : |∫ x : ℝ, x ∂(μ : Measure ℝ)| ≤ 0 := by
    refine ge_of_tendsto ht_rhs ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with K hK
    exact hbound K hK
  exact abs_nonpos_iff.mp habs_le

/-- `momentSet` is closed in `ProbabilityMeasure ℝ` in the topology of weak convergence. -/
theorem isClosed_momentSet : IsClosed momentSet := by
  refine IsSeqClosed.isClosed fun {u μ} hu hlim ↦ ?_
  rw [mem_momentSet_iff]
  have hμ1 := lintegral_exp_sq_le_two_of_tendsto (fun n ↦ (hu n).1) hlim
  exact ⟨hμ1, integral_id_eq_zero_of_tendsto hu hμ1 hlim⟩

/-- `momentSet` is compact in `ProbabilityMeasure ℝ` in the topology of weak convergence. -/
theorem isCompact_momentSet : IsCompact momentSet := by
  have hcl : IsCompact (closure momentSet) :=
    isCompact_closure_of_isTightMeasureSet isTightMeasureSet_coe_momentSet
  rwa [isClosed_momentSet.closure_eq] at hcl

end Compactness

/-! ### Attainment of the maximum MGF on `momentSet` -/

section MaximumAttained

/-- For every `s : ℝ`, the moment-generating functional `μ ↦ measureMGF μ s` attains its maximum
on `momentSet`. -/
theorem exists_isMaxOn_measureMGF_momentSet (s : ℝ) :
    ∃ μ_bar ∈ momentSet,
      IsMaxOn (fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s) momentSet μ_bar :=
  isCompact_momentSet.exists_isMaxOn ⟨diracZeroProb, diracZeroProb_mem_momentSet⟩
    (continuousOn_measureMGF_momentSet s)

/-- If `μ_bar` maximizes `fun μ ↦ measureMGF μ s` on `momentSet`, then `measureMGF μ s ≤
measureMGF μ_bar s` for every `μ ∈ momentSet`. -/
theorem measureMGF_le_of_isMaxOn {s : ℝ} {μ_bar : ProbabilityMeasure ℝ}
    (hmax : IsMaxOn (fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s) momentSet μ_bar)
    {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ momentSet) :
    measureMGF μ s ≤ measureMGF μ_bar s :=
  hmax hμ

end MaximumAttained

end Papers.arxiv_2507_05928
