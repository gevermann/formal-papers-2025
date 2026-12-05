module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "The Asymptotic
   Equivalence of Level-Based and Share-Based Loss Functions", arXiv:2511.14812,
   https://arxiv.org/abs/2511.14812. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_14812/README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2511_14812.ConvergenceRate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Combined Convergence Rate and Benchmark Instantiations

This module formalizes under standard Lean axioms Section 3.2's combined convergence-rate
theorems and stochastic benchmark instantiations for Charles D. Coleman, *The Asymptotic Equivalence
of Level-Based and Share-Based Loss Functions* (`arXiv:2511.14812v1`):

* Literal rigidity under exact bivariate exchangeability combined with `(A5)`
  (`ae_eq_of_cesaroRegularityAssumptions_of_exchangeable`,
  `exists_rate_decomp_of_cesaroRegularityAssumptions_of_exchangeable`), requiring no extra moment
  or sparse-sum hypotheses beyond `Exchangeable` and `CesaroRegularityAssumptions`.
* The non-degenerate three-term decomposition $c_n - \mu_x / \mu_y = U_n + V_n + W_n$ with
  $U_n = O_p(n^{-1/2})$, $V_n = O(\varepsilon_n)$, and $W_n = O_p(|S_n| / n)$ under perturbed
  exchangeable sequences (`exists_rate_decomp_of_perturbed_exchangeable`), instantiated on
  `(benchmarkMeasure, benchmarkX, benchmarkOutlierY)` (`exists_rate_decomp_benchmarkOutlier`), on
  `(benchmarkMeasure, benchmarkX, noisyPerturbedY)` with all three rate components simultaneously
  non-zero (`exists_rate_decomp_noisyBenchmarkPerturbed`), and on `benchmarkMeasure` /
  `mixtureBenchmarkMeasure` (`isTightFamily_sqrt_sumRatio_benchmark`,
  `isBigOInProb_sumRatio_benchmark`, `isTightFamily_sqrt_sumRatio_mixtureBenchmark`,
  `isBigOInProb_sumRatio_mixtureBenchmark`).

The heavy-tailed $p = 1$ counterexample without finite second moments appears in
`Papers.arxiv_2511_14812.HeavyTailedCounterexample`.

## Main declarations

* `isTightFamily_sqrt_sumRatio_benchmark`, `isBigOInProb_sumRatio_benchmark`,
  `isTightFamily_sqrt_sumRatio_mixtureBenchmark`, `isBigOInProb_sumRatio_mixtureBenchmark`.
* `ae_eq_of_cesaroRegularityAssumptions_of_exchangeable`,
  `exists_rate_decomp_of_cesaroRegularityAssumptions_of_exchangeable`.
* `exists_rate_decomp_of_perturbed_exchangeable`, `exists_rate_decomp_benchmarkOutlier`,
  `noisyPerturbedY`, `exists_rate_decomp_noisyBenchmarkPerturbed`.

## Source correspondence

* Section `wedlf`, Subsection 3.2 (`prop:cn_speed` and `eq:cn_decomp`, `arXiv:2511.14812v1`,
  lines 432–546): all declarations in this module.

## Formalization Notes

See `Papers/arxiv_2511_14812/ConvergenceRate.lean` and `Papers/arxiv_2511_14812/README.md`
(`## Formalization Notes`) for the Section 3.2 notes verified by
`ae_eq_of_cesaroRegularityAssumptions_of_exchangeable` and
`Papers/arxiv_2511_14812/HeavyTailedCounterexample.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_14812

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

section CombinedRateAndBenchmarks

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma aemeasurable_finset_sum_loc {μ : Measure Ω} {ι : Type*} (s : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp [aemeasurable_const]
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_of_ae_abs_le {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : AEMeasurable f μ) {B : ℝ} (hle : ∀ ω, |f ω| ≤ B) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hle ω)

private lemma aemeasurable_of_nonneg_integrable_rpow {μ : Measure Ω} {f : Ω → ℝ} {p : ℝ}
    (hp : 0 < p) (hnn : ∀ᵐ ω ∂μ, 0 ≤ f ω)
    (hint : Integrable (fun ω ↦ |f ω| ^ p) μ) :
    AEMeasurable f μ := by
  have hm_inv : Measurable (fun u : ℝ ↦ u ^ p⁻¹) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hp.le)).measurable
  refine (hm_inv.comp_aemeasurable hint.aestronglyMeasurable.aemeasurable).congr ?_
  filter_upwards [hnn] with ω hω
  dsimp only [Function.comp_def]
  rw [abs_of_nonneg hω, ← Real.rpow_mul hω, mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- On the i.i.d. stochastic benchmark `(benchmarkMeasure, benchmarkX, benchmarkY)`, the scaled
deviation $\sqrt{n}(c_n - 1)$ is stochastically bounded (`IsTightFamily`). -/
theorem isTightFamily_sqrt_sumRatio_benchmark :
    ProbabilityTheory.IsTightFamily benchmarkMeasure atTop
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (sumRatio benchmarkX benchmarkY n ω - 1)) := by
  have hb : ∀ i, MemLp (benchmarkX i) 2 benchmarkMeasure ∧
      MemLp (benchmarkY i) 2 benchmarkMeasure := fun i ↦
    ⟨memLp_of_ae_abs_le (measurable_benchmarkX i).aemeasurable fun ω ↦
        abs_le.mpr ⟨by linarith [(benchmarkXY_bounds i ω).1], (benchmarkXY_bounds i ω).2.1⟩,
     memLp_of_ae_abs_le (measurable_benchmarkY i).aemeasurable fun ω ↦
        abs_le.mpr ⟨by linarith [(benchmarkXY_bounds i ω).2.2.1],
          (benchmarkXY_bounds i ω).2.2.2⟩⟩
  simpa using isTightFamily_sqrt_sumRatio_sub_of_exchangeable exchangeable_benchmarkXY
    (fun i ↦ ⟨(measurable_benchmarkX i).aemeasurable, (measurable_benchmarkY i).aemeasurable⟩)
    (hb 0).1 (hb 0).2 zero_lt_two
    (ae_tendsto_partialSum_benchmarkX.and ae_tendsto_partialSum_benchmarkY)

/-- On the i.i.d. stochastic benchmark, $c_n - 1 = O_p(n^{-1/2})$. -/
theorem isBigOInProb_sumRatio_benchmark :
    IsBigOInProb benchmarkMeasure (fun n ω ↦ sumRatio benchmarkX benchmarkY n ω - 1)
      (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  rw [isBigOInProb_const_iff_isTightFamily ((eventually_gt_atTop 0).mono fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)]
  refine isTightFamily_sqrt_sumRatio_benchmark.congr'
    ((eventually_gt_atTop 0).mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn_pos.le, inv_inv, Real.sqrt_eq_rpow]

/-- On the non-independent exchangeable mixture benchmark
`(mixtureBenchmarkMeasure, mixtureBenchmarkX, mixtureBenchmarkY)`, the scaled deviation
$\sqrt{n}(c_n - 1)$ is stochastically bounded (`IsTightFamily`). -/
theorem isTightFamily_sqrt_sumRatio_mixtureBenchmark :
    ProbabilityTheory.IsTightFamily mixtureBenchmarkMeasure atTop
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) *
        (sumRatio mixtureBenchmarkX mixtureBenchmarkY n ω - 1)) := by
  have hb : ∀ i, MemLp (mixtureBenchmarkX i) 2 mixtureBenchmarkMeasure ∧
      MemLp (mixtureBenchmarkY i) 2 mixtureBenchmarkMeasure := fun i ↦
    ⟨memLp_of_ae_abs_le (measurable_mixtureBenchmarkX i).aemeasurable fun ω ↦
        abs_le.mpr ⟨by linarith [(mixtureBenchmarkXY_bounds i ω).1],
          (mixtureBenchmarkXY_bounds i ω).2.1⟩,
     memLp_of_ae_abs_le (measurable_mixtureBenchmarkY i).aemeasurable fun ω ↦
        abs_le.mpr ⟨by linarith [(mixtureBenchmarkXY_bounds i ω).2.2.1],
          (mixtureBenchmarkXY_bounds i ω).2.2.2⟩⟩
  simpa using isTightFamily_sqrt_sumRatio_sub_of_exchangeable exchangeable_mixtureBenchmarkXY
    (fun i ↦ ⟨(measurable_mixtureBenchmarkX i).aemeasurable,
      (measurable_mixtureBenchmarkY i).aemeasurable⟩)
    (hb 0).1 (hb 0).2 zero_lt_two
    (ae_tendsto_partialSum_mixtureBenchmarkX.and ae_tendsto_partialSum_mixtureBenchmarkY)

/-- On the non-independent exchangeable mixture benchmark, $c_n - 1 = O_p(n^{-1/2})$. -/
theorem isBigOInProb_sumRatio_mixtureBenchmark :
    IsBigOInProb mixtureBenchmarkMeasure
      (fun n ω ↦ sumRatio mixtureBenchmarkX mixtureBenchmarkY n ω - 1)
      (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  rw [isBigOInProb_const_iff_isTightFamily ((eventually_gt_atTop 0).mono fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)]
  refine isTightFamily_sqrt_sumRatio_mixtureBenchmark.congr'
    ((eventually_gt_atTop 0).mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn_pos.le, inv_inv, Real.sqrt_eq_rpow]

/-- **Literal-Hypothesis Rigidity Under Exact Exchangeability and `(A5)`**: if `(X, Y)` is
bivariate exchangeable and satisfies `CesaroRegularityAssumptions` on a probability space, then
$\mu_x = \mu_y$ and $X_i = Y_i$ almost everywhere for every `i`.
This explains why combining exact exchangeability directly with `(A5)` on an unperturbed sequence
collapses to $X_i = Y_i$ a.e., motivating `exists_rate_decomp_of_perturbed_exchangeable`. -/
theorem ae_eq_of_cesaroRegularityAssumptions_of_exchangeable {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {p : ℝ} {w : ℝ → ℝ}
    {μx μy wbarX wbarY : ℝ} {ε : ℕ → ℝ}
    (hXY : TauCeti.Probability.Exchangeable μ (fun i ω ↦ (X i ω, Y i ω)))
    (hces : CesaroRegularityAssumptions μ X Y p w μx μy wbarX wbarY ε) :
    μx = μy ∧ ∀ i : ℕ, X i =ᵐ[μ] Y i := by
  have hX_meas : ∀ j, AEMeasurable (X j) μ := fun j ↦
    aemeasurable_of_nonneg_integrable_rpow hces.pos_p
      ((hces.nonneg j).mono fun _ h ↦ h.1) (hces.finite_moments j).1
  have hY_meas : ∀ j, AEMeasurable (Y j) μ := fun j ↦
    aemeasurable_of_nonneg_integrable_rpow hces.pos_p
      ((hces.nonneg j).mono fun _ h ↦ h.2) (hces.finite_moments j).2
  have hXY_aemeas : ∀ j, AEMeasurable (fun ω ↦ (X j ω, Y j ω)) μ :=
    fun j ↦ (hX_meas j).prodMk (hY_meas j)
  let c : ℝ := μx / μy
  let D : ℕ → Ω → ℝ := fun j ω ↦ |Y j ω - c * X j ω|
  have hD_ex : TauCeti.Probability.Exchangeable μ D :=
    hXY.map_values
      (continuous_abs.measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))
      hXY_aemeas
  have hD_meas : ∀ j : ℕ, AEMeasurable (D j) μ := fun j ↦
    continuous_abs.measurable.comp_aemeasurable ((hY_meas j).sub ((hX_meas j).const_mul c))
  have hD_con : TauCeti.Probability.Contractable μ D := hD_ex.contractable hD_meas
  have hD_prob : ∀ (δ : ℝ) (j : ℕ),
      μ {ω | δ ≤ D j ω} = μ {ω | δ ≤ D 0 ω} := fun δ j ↦
    (hD_con.identDistrib_coord (hD_meas j) (hD_meas 0)).measure_mem_eq measurableSet_Ici
  have hD_zero : ∀ δ : ℝ, 0 < δ → μ {ω | δ ≤ D 0 ω} = 0 := by
    intro δ hδ
    let I : ℕ → Ω → ℝ := fun j ω ↦ if δ ≤ D j ω then 1 else 0
    have hI_meas : ∀ j : ℕ, AEMeasurable (I j) μ := fun j ↦
      (((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Ici (a := δ))).comp_aemeasurable
        (hD_meas j)).congr (Eventually.of_forall fun ω ↦ by
          by_cases h : δ ≤ D j ω <;> simp [I, Set.indicator, h])
    have hI_int : ∀ j : ℕ, Integrable (I j) μ := fun j ↦
      (integrable_const (1 : ℝ)).mono' (hI_meas j).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by by_cases h : δ ≤ D j ω <;> simp [I, h])
    have hI_exp : ∀ j : ℕ, ∫ ω, I j ω ∂μ = (μ {ω | δ ≤ D 0 ω}).toReal := fun j ↦ by
      let g := (hD_meas j).mk (D j)
      have hg_meas : Measurable g := (hD_meas j).measurable_mk
      have hg_ae : D j =ᵐ[μ] g := (hD_meas j).ae_eq_mk
      have hset_g : MeasurableSet {ω | δ ≤ g ω} := hg_meas measurableSet_Ici
      have heq_set : ({ω | δ ≤ D j ω} : Set Ω) =ᵐ[μ] ({ω | δ ≤ g ω} : Set Ω) :=
        hg_ae.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at *; rw [hω]
      have heq : I j =ᵐ[μ] ({ω | δ ≤ g ω}).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hg_ae] with ω hω
        by_cases h : δ ≤ D j ω
        · have hg_mem : ω ∈ {ω | δ ≤ g ω} := by simpa [← hω] using h
          simp [I, h, Set.indicator_of_mem hg_mem]
        · have hg_nmem : ω ∉ {ω | δ ≤ g ω} := by simpa [← hω] using h
          simp [I, h, Set.indicator_of_notMem hg_nmem]
      rw [integral_congr_ae heq, integral_indicator hset_g, setIntegral_const, smul_eq_mul,
        mul_one, measureReal_def, measure_congr heq_set.symm, hD_prob δ j]
    let avgI : ℕ → Ω → ℝ := fun n ω ↦ (∑ j ∈ Finset.range n, I j ω) / (n : ℝ)
    have hI_sum : ∀ n : ℕ, 1 ≤ n → ∫ ω, avgI n ω ∂μ = (μ {ω | δ ≤ D 0 ω}).toReal :=
      fun n hn ↦ by
        have hsum_int : ∀ m : ℕ,
            ∫ ω, ∑ j ∈ Finset.range m, I j ω ∂μ = (m : ℝ) * (μ {ω | δ ≤ D 0 ω}).toReal ∧
            Integrable (fun ω ↦ ∑ j ∈ Finset.range m, I j ω) μ := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            simp_rw [Finset.sum_range_succ]
            have hadd := integral_add ih.2 (hI_int m)
            refine ⟨by rw [hadd, ih.1, hI_exp m]; push_cast; ring, ih.2.add (hI_int m)⟩
        rw [show avgI n = fun ω ↦ (∑ j ∈ Finset.range n, I j ω) / (n : ℝ) from rfl,
          integral_div, (hsum_int n).1]
        field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]
    have havgI_meas : ∀ n : ℕ, AEStronglyMeasurable (avgI n) μ := fun n ↦
      ((aemeasurable_finset_sum_loc (Finset.range n) (fun j ω ↦ I j ω)
        fun j _ ↦ hI_meas j).div_const _).aestronglyMeasurable
    have havgI_bound : ∀ n : ℕ, ∀ ω, 0 ≤ avgI n ω ∧ avgI n ω ≤ 1 := fun n ω ↦ by
      refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Nat.cast_nonneg n), ?_⟩
      · by_cases h : δ ≤ D j ω <;> simp [I, h]
      · by_cases hn0 : n = 0
        · subst hn0; simp [avgI]
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          refine (div_le_one hn_pos).mpr ?_
          calc ∑ j ∈ Finset.range n, I j ω
              ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                by_cases h : δ ≤ D j ω <;> simp [I, h]
            _ = (n : ℝ) := by simp
    have havgI_ae_zero : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ avgI n ω) atTop (𝓝 0) := by
      filter_upwards [ae_all_iff.mpr hces.nonneg, hces.stable_means,
        hces.ae_tendsto_sumRatio, hces.sparse_deviations] with ω hnn ⟨hx, _⟩ hcn hsp
      let ub : ℕ → ℝ := fun n ↦
        ((sparseDevSet X Y ε n ω).card : ℝ) / (n : ℝ) +
          (2 / δ) * |sumRatio X Y n ω - c| * (partialSum X n ω / (n : ℝ))
      have hub_lim : Tendsto ub atTop (𝓝 0) := by
        have hcn0 : Tendsto (fun n ↦ |sumRatio X Y n ω - c|) atTop (𝓝 0) := by
          simpa [c] using (hcn.sub_const c).abs
        have h2 : Tendsto (fun n ↦
            (2 / δ) * |sumRatio X Y n ω - c| * (partialSum X n ω / (n : ℝ))) atTop (𝓝 0) := by
          simpa using ((hcn0.const_mul (2 / δ)).mul hx)
        simpa [ub] using hsp.add h2
      refine squeeze_zero' (Eventually.of_forall fun n ↦ (havgI_bound n ω).1) ?_ hub_lim
      have heps_ev : ∀ᶠ n : ℕ in atTop, ε n < δ / 2 :=
        (tendsto_order.mp hces.eps_tendsto_zero).2 (δ / 2) (half_pos hδ)
      filter_upwards [eventually_gt_atTop 0, heps_ev] with n hn heps_lt
      have hterm : ∀ j ∈ Finset.range n,
          I j ω ≤ (if j ∈ sparseDevSet X Y ε n ω then (1 : ℝ) else 0) +
            (2 / δ) * |sumRatio X Y n ω - c| * X j ω := by
        intro j hj
        have hXj_nn : 0 ≤ X j ω := (hnn j).1
        have h2_nn : 0 ≤ (2 / δ) * |sumRatio X Y n ω - c| * X j ω :=
          mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hXj_nn
        by_cases hI : δ ≤ D j ω
        · simp only [I, hI, ↓reduceIte]
          by_cases hsp_mem : j ∈ sparseDevSet X Y ε n ω
          · simp only [hsp_mem, ↓reduceIte]; linarith
          · simp only [hsp_mem, ↓reduceIte, zero_add]
            have hle_eps := le_eps_of_notMem_sparseDevSet (Finset.mem_range.mp hj) hsp_mem
            have htri : D j ω ≤ |Y j ω - sumRatio X Y n ω * X j ω| +
                |sumRatio X Y n ω - c| * X j ω := by
              calc |Y j ω - c * X j ω|
                  = |(Y j ω - sumRatio X Y n ω * X j ω) +
                      (sumRatio X Y n ω - c) * X j ω| := by congr 1; ring
                _ ≤ |Y j ω - sumRatio X Y n ω * X j ω| +
                      |(sumRatio X Y n ω - c) * X j ω| := abs_add_le _ _
                _ = |Y j ω - sumRatio X Y n ω * X j ω| +
                      |sumRatio X Y n ω - c| * X j ω := by rw [abs_mul, abs_of_nonneg hXj_nn]
            have hprod_gt : δ / 2 < |sumRatio X Y n ω - c| * X j ω := by linarith
            calc (1 : ℝ) = (2 / δ) * (δ / 2) := by field_simp [hδ.ne']
              _ ≤ (2 / δ) * (|sumRatio X Y n ω - c| * X j ω) :=
                  mul_le_mul_of_nonneg_left hprod_gt.le (by positivity)
              _ = (2 / δ) * |sumRatio X Y n ω - c| * X j ω := (mul_assoc _ _ _).symm
        · simp only [I, hI, ↓reduceIte]
          exact add_nonneg (by split_ifs <;> norm_num) h2_nn
      have hsum_le : ∑ j ∈ Finset.range n, I j ω ≤
          ((sparseDevSet X Y ε n ω).card : ℝ) +
            (2 / δ) * |sumRatio X Y n ω - c| * partialSum X n ω := by
        calc ∑ j ∈ Finset.range n, I j ω
            ≤ ∑ j ∈ Finset.range n,
                ((if j ∈ sparseDevSet X Y ε n ω then (1 : ℝ) else 0) +
                  (2 / δ) * |sumRatio X Y n ω - c| * X j ω) := Finset.sum_le_sum hterm
          _ = (∑ j ∈ Finset.range n, if j ∈ sparseDevSet X Y ε n ω then (1 : ℝ) else 0) +
                ∑ j ∈ Finset.range n, (2 / δ) * |sumRatio X Y n ω - c| * X j ω :=
              Finset.sum_add_distrib
          _ = ((sparseDevSet X Y ε n ω).card : ℝ) +
                (2 / δ) * |sumRatio X Y n ω - c| * partialSum X n ω := by
              congr 1
              · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (sparseDevSet_subset_range X Y ε n ω),
                  Finset.sum_const, nsmul_eq_mul, mul_one]
              · rw [partialSum_def, Finset.mul_sum]
      have hdiv := div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg n)
      simpa only [avgI, ub, add_div, mul_div_assoc] using hdiv
    have hint_zero : Tendsto (fun n : ℕ ↦ ∫ ω, avgI n ω ∂μ) atTop (𝓝 0) :=
      (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) havgI_meas
        (integrable_const 1) (fun n ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (havgI_bound n ω).1]
          exact (havgI_bound n ω).2) havgI_ae_zero).trans (by simp)
    have hint_const :
        Tendsto (fun n : ℕ ↦ ∫ ω, avgI n ω ∂μ) atTop (𝓝 ((μ {ω | δ ≤ D 0 ω}).toReal)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hI_sum n hn).symm)
    have htoReal_zero : (μ {ω | δ ≤ D 0 ω}).toReal = 0 :=
      tendsto_nhds_unique hint_const hint_zero
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right (measure_ne_top μ _)
  have hY0 : Y 0 =ᵐ[μ] fun ω ↦ c * X 0 ω := by
    have hsub_union : {ω : Ω | Y 0 ω ≠ c * X 0 ω} ⊆
        ⋃ k : ℕ, {ω : Ω | (1 : ℝ) / ((k : ℝ) + 1) ≤ D 0 ω} := by
      intro ω hω
      have hpos : 0 < D 0 ω := abs_pos.mpr (sub_ne_zero.mpr hω)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.mpr ⟨k, hk.le⟩
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null hsub_union (measure_iUnion_null fun _ ↦ hD_zero _ (by positivity))
  have hYi : ∀ j : ℕ, Y j =ᵐ[μ] fun ω ↦ c * X j ω := fun j ↦ by
    have heq_j : {ω | Y j ω ≠ c * X j ω} = D j ⁻¹' Set.Ioi 0 := by
      ext ω; simp [D, Set.Ioi, sub_eq_zero]
    have heq_0 : {ω | Y 0 ω ≠ c * X 0 ω} = D 0 ⁻¹' Set.Ioi 0 := by
      ext ω; simp [D, Set.Ioi, sub_eq_zero]
    have hid := hD_con.identDistrib_coord (hD_meas j) (hD_meas 0)
    rw [EventuallyEq, ae_iff, heq_j, hid.measure_mem_eq measurableSet_Ioi, ← heq_0]
    exact ae_iff.mp hY0
  have hμ_eq : μx = μy := by
    obtain ⟨ω, hω_eq, hx, hy⟩ := ((ae_all_iff.mpr hYi).and hces.stable_means).exists
    have hy_c : Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 (c * μx)) := by
      refine (hx.const_mul c).congr fun n ↦ ?_
      have hsum : partialSum Y n ω = c * partialSum X n ω := by
        rw [partialSum_def, partialSum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hω_eq j
      rw [hsum, mul_div_assoc]
    have hμy_eq : μy = c * μx := tendsto_nhds_unique hy hy_c
    have hsq : μy * μy = μx * μx := by
      dsimp only [c] at hμy_eq
      field_simp [hces.pos_means.2.ne'] at hμy_eq
      linarith
    nlinarith [hces.pos_means.1, hces.pos_means.2]
  refine ⟨hμ_eq, fun i ↦ ?_⟩
  have hc1 : c = 1 := by simp [c, hμ_eq, div_self hces.pos_means.2.ne']
  filter_upwards [hYi i] with ω hω
  rw [hc1, one_mul] at hω
  exact hω.symm

/-- **Literal-Hypothesis Rate Decomposition** under exact bivariate exchangeability and
`CesaroRegularityAssumptions`: `ae_eq_of_cesaroRegularityAssumptions_of_exchangeable` forces
$\mu_x = \mu_y$ and $X_i = Y_i$ almost everywhere for all `i`, so $c_n - \mu_x / \mu_y = 0$
eventually almost everywhere and the three-term decomposition holds with $U_n = V_n = W_n = 0$. -/
theorem exists_rate_decomp_of_cesaroRegularityAssumptions_of_exchangeable {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {p : ℝ} {w : ℝ → ℝ}
    {μx μy wbarX wbarY : ℝ} {ε : ℕ → ℝ}
    (hXY : TauCeti.Probability.Exchangeable μ (fun i ω ↦ (X i ω, Y i ω)))
    (hces : CesaroRegularityAssumptions μ X Y p w μx μy wbarX wbarY ε) :
    μx = μy ∧ ∃ U V W : ℕ → Ω → ℝ,
      (∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, sumRatio X Y n ω - μx / μy = U n ω + V n ω + W n ω) ∧
      IsBigOInProb μ U (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
      IsDeterministicBigO μ V ε ∧
      IsBigOInProb μ W (fun n ω ↦ ((sparseDevSet X Y ε n ω).card : ℝ) / (n : ℝ)) := by
  obtain ⟨hμ_eq, hXY_eq⟩ := ae_eq_of_cesaroRegularityAssumptions_of_exchangeable hXY hces
  refine ⟨hμ_eq, 0, 0, 0, ?_, isBigOInProb_zero_left _ _, isDeterministicBigO_zero_left _ _,
    isBigOInProb_zero_left _ _⟩
  filter_upwards [ae_all_iff.mpr hXY_eq, hces.ae_eventually_partialSum_pos] with ω hω hpos
  refine hpos.mono fun n hn ↦ ?_
  have hsum : partialSum X n ω = partialSum Y n ω :=
    Finset.sum_congr rfl fun j _ ↦ hω j
  simp [sumRatio_def, hsum, hμ_eq, div_self hn.2.ne', div_self hces.pos_means.2.ne']

private def perturbedPosEv (Y₀ Y : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | 0 < partialSum Y₀ n ω ∧ 0 < partialSum Y n ω}

private def perturbedU (X₀ Y₀ : ℕ → Ω → ℝ) (μx μy : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sumRatio X₀ Y₀ n ω - μx / μy

private def perturbedV (X₀ Y₀ X Y : ℕ → Ω → ℝ) (S : ℕ → Ω → Finset ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (perturbedPosEv Y₀ Y n).indicator (fun ω' ↦
    ((partialSum Y n ω')⁻¹ * ∑ i ∈ (Finset.range n) \ S n ω', (X i ω' - X₀ i ω')) -
    (partialSum X₀ n ω' / (partialSum Y₀ n ω' * partialSum Y n ω')) *
      ∑ i ∈ (Finset.range n) \ S n ω', (Y i ω' - Y₀ i ω')) ω

private def perturbedW (X₀ Y₀ X Y : ℕ → Ω → ℝ) (S : ℕ → Ω → Finset ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (perturbedPosEv Y₀ Y n).indicator (fun ω' ↦
    ((partialSum Y n ω')⁻¹ * ∑ i ∈ S n ω', (X i ω' - X₀ i ω')) -
    (partialSum X₀ n ω' / (partialSum Y₀ n ω' * partialSum Y n ω')) *
      ∑ i ∈ S n ω', (Y i ω' - Y₀ i ω')) ω

private lemma perturbed_exchangeable_rate_spec {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₀ Y₀ X Y : ℕ → Ω → ℝ}
    (hXY₀ : TauCeti.Probability.Exchangeable μ (fun i ω ↦ (X₀ i ω, Y₀ i ω)))
    (hXY₀_meas : ∀ i : ℕ, AEMeasurable (X₀ i) μ ∧ AEMeasurable (Y₀ i) μ)
    (hX₀0 : MemLp (X₀ 0) 2 μ) (hY₀0 : MemLp (Y₀ 0) 2 μ)
    (hXY_meas : ∀ i : ℕ, AEMeasurable (X i) μ ∧ AEMeasurable (Y i) μ)
    {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    (hmeans₀ : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X₀ n ω / (n : ℝ)) atTop (𝓝 μx) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y₀ n ω / (n : ℝ)) atTop (𝓝 μy))
    (hmeans : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μy))
    (S : ℕ → Ω → Finset ℕ) (hS_sub : ∀ n ω, S n ω ⊆ Finset.range n)
    (ε : ℕ → ℝ) (hε_nn : ∀ n, 0 ≤ ε n)
    (hgood : ∀ n ω, ∀ i ∈ Finset.range n, i ∉ S n ω →
      |X i ω - X₀ i ω| ≤ ε n ∧ |Y i ω - Y₀ i ω| ≤ ε n)
    (hsparse_op : IsBigOInProb μ
      (fun n ω ↦ ∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|))
      (fun n ω ↦ ((S n ω).card : ℝ))) :
    (∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, sumRatio X Y n ω - μx / μy =
      perturbedU X₀ Y₀ μx μy n ω + perturbedV X₀ Y₀ X Y S n ω +
        perturbedW X₀ Y₀ X Y S n ω) ∧
    IsBigOInProb μ (perturbedU X₀ Y₀ μx μy) (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
    IsDeterministicBigO μ (perturbedV X₀ Y₀ X Y S) ε ∧
    IsBigOInProb μ (perturbedW X₀ Y₀ X Y S) (fun n ω ↦ ((S n ω).card : ℝ) / (n : ℝ)) := by
  have hX₀_meas : ∀ i, AEMeasurable (X₀ i) μ := fun i ↦ (hXY₀_meas i).1
  have hY₀_meas : ∀ i, AEMeasurable (Y₀ i) μ := fun i ↦ (hXY₀_meas i).2
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hXY_meas i).1
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (hXY_meas i).2
  have hpos_meas : ∀ n : ℕ, NullMeasurableSet (perturbedPosEv Y₀ Y n) μ := fun n ↦
    ((aemeasurable_finset_sum_loc (Finset.range n) (fun j ω ↦ Y₀ j ω)
      fun j _ ↦ hY₀_meas j).nullMeasurable measurableSet_Ioi).inter
    ((aemeasurable_finset_sum_loc (Finset.range n) (fun j ω ↦ Y j ω)
      fun j _ ↦ hY_meas j).nullMeasurable measurableSet_Ioi)
  let U : ℕ → Ω → ℝ := perturbedU X₀ Y₀ μx μy
  let V : ℕ → Ω → ℝ := perturbedV X₀ Y₀ X Y S
  let W : ℕ → Ω → ℝ := perturbedW X₀ Y₀ X Y S
  have hpos_ae : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∈ perturbedPosEv Y₀ Y n := by
    filter_upwards [hmeans₀, hmeans] with ω ⟨_, hy₀⟩ ⟨_, hy⟩
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hy₀).1 0 hμy,
        (tendsto_order.mp hy).1 0 hμy] with n hn h0 h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact ⟨(div_pos_iff_of_pos_right hn_pos).mp h0, (div_pos_iff_of_pos_right hn_pos).mp h1⟩
  have hU_op : IsBigOInProb μ U (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    have htight := isTightFamily_sqrt_sumRatio_sub_of_exchangeable hXY₀ hXY₀_meas hX₀0 hY₀0 hμy
      hmeans₀
    rw [isBigOInProb_const_iff_isTightFamily ((eventually_gt_atTop 0).mono fun n hn ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)]
    refine htight.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [U, perturbedU]
    rw [Real.rpow_neg hn_pos.le, inv_inv, Real.sqrt_eq_rpow]
  have hV_det : IsDeterministicBigO μ V ε := by
    filter_upwards [hmeans₀, hmeans] with ω ⟨hx₀, hy₀⟩ ⟨_, hy⟩
    refine ⟨2 / μy + 2 * (μx + 1) / (μy / 2) ^ 2, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop 0,
        (tendsto_order.mp hx₀).2 (μx + 1) (lt_add_one _),
        (tendsto_order.mp hx₀).1 0 hμx,
        (tendsto_order.mp hy₀).1 (μy / 2) (half_lt_self hμy),
        (tendsto_order.mp hy).1 (μy / 2) (half_lt_self hμy)] with n hn hx_hi hx_lo hy₀_lo hy_lo
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSX₀_pos : 0 < partialSum X₀ n ω := (div_pos_iff_of_pos_right hn_pos).mp hx_lo
    have hSX₀_hi : partialSum X₀ n ω ≤ (n : ℝ) * (μx + 1) := by
      rw [mul_comm]; exact (div_le_iff₀ hn_pos).mp hx_hi.le
    have hSY₀_ge : (n : ℝ) * (μy / 2) ≤ partialSum Y₀ n ω := by
      rw [mul_comm]; exact (le_div_iff₀ hn_pos).mp hy₀_lo.le
    have hSY_ge : (n : ℝ) * (μy / 2) ≤ partialSum Y n ω := by
      rw [mul_comm]; exact (le_div_iff₀ hn_pos).mp hy_lo.le
    have hSY₀_pos : 0 < partialSum Y₀ n ω := lt_of_lt_of_le (by positivity) hSY₀_ge
    have hSY_pos : 0 < partialSum Y n ω := lt_of_lt_of_le (by positivity) hSY_ge
    have hmem : ω ∈ perturbedPosEv Y₀ Y n := ⟨hSY₀_pos, hSY_pos⟩
    simp only [V, perturbedV, Set.indicator_of_mem hmem]
    have hcard_le : ((Finset.range n \ S n ω).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range n)
    have hgood_X : |∑ i ∈ Finset.range n \ S n ω, (X i ω - X₀ i ω)| ≤ (n : ℝ) * ε n := by
      calc |∑ i ∈ Finset.range n \ S n ω, (X i ω - X₀ i ω)|
          ≤ ∑ i ∈ Finset.range n \ S n ω, |X i ω - X₀ i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range n \ S n ω, ε n := Finset.sum_le_sum fun i hi ↦
            (hgood n ω i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2).1
        _ = ((Finset.range n \ S n ω).card : ℝ) * ε n := by simp
        _ ≤ (n : ℝ) * ε n := mul_le_mul_of_nonneg_right hcard_le (hε_nn n)
    have hgood_Y : |∑ i ∈ Finset.range n \ S n ω, (Y i ω - Y₀ i ω)| ≤ (n : ℝ) * ε n := by
      calc |∑ i ∈ Finset.range n \ S n ω, (Y i ω - Y₀ i ω)|
          ≤ ∑ i ∈ Finset.range n \ S n ω, |Y i ω - Y₀ i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range n \ S n ω, ε n := Finset.sum_le_sum fun i hi ↦
            (hgood n ω i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2).2
        _ = ((Finset.range n \ S n ω).card : ℝ) * ε n := by simp
        _ ≤ (n : ℝ) * ε n := mul_le_mul_of_nonneg_right hcard_le (hε_nn n)
    have hterm1 : |(partialSum Y n ω)⁻¹ * ∑ i ∈ Finset.range n \ S n ω, (X i ω - X₀ i ω)| ≤
        (2 / μy) * ε n := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hSY_pos)]
      calc (partialSum Y n ω)⁻¹ * |∑ i ∈ Finset.range n \ S n ω, (X i ω - X₀ i ω)|
          ≤ ((n : ℝ) * (μy / 2))⁻¹ * ((n : ℝ) * ε n) :=
            mul_le_mul (inv_anti₀ (by positivity) hSY_ge) hgood_X (abs_nonneg _) (by positivity)
        _ = (2 / μy) * ε n := by field_simp [hn_pos.ne', hμy.ne']
    have hterm2 : |(partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω)) *
          ∑ i ∈ Finset.range n \ S n ω, (Y i ω - Y₀ i ω)| ≤
        (2 * (μx + 1) / (μy / 2) ^ 2) * ε n := by
      rw [abs_mul, abs_of_pos (div_pos hSX₀_pos (mul_pos hSY₀_pos hSY_pos))]
      have hden_ge : (n : ℝ) ^ 2 * (μy / 2) ^ 2 ≤ partialSum Y₀ n ω * partialSum Y n ω := by
        nlinarith [mul_le_mul hSY₀_ge hSY_ge (by positivity) (by positivity)]
      have hratio_le : partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω) ≤
          ((μx + 1) / (μy / 2) ^ 2) * (n : ℝ)⁻¹ := by
        calc partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω)
            ≤ ((n : ℝ) * (μx + 1)) / ((n : ℝ) ^ 2 * (μy / 2) ^ 2) :=
              div_le_div₀ (by positivity) hSX₀_hi (by positivity) hden_ge
          _ = ((μx + 1) / (μy / 2) ^ 2) * (n : ℝ)⁻¹ := by
              field_simp [hn_pos.ne', hμy.ne']
      calc (partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω)) *
            |∑ i ∈ Finset.range n \ S n ω, (Y i ω - Y₀ i ω)|
          ≤ (((μx + 1) / (μy / 2) ^ 2) * (n : ℝ)⁻¹) * ((n : ℝ) * ε n) :=
            mul_le_mul hratio_le hgood_Y (abs_nonneg _) (by positivity)
        _ = ((μx + 1) / (μy / 2) ^ 2) * ε n := by field_simp [hn_pos.ne']
        _ ≤ (2 * (μx + 1) / (μy / 2) ^ 2) * ε n := by
            have hnn : 0 ≤ (μx + 1) / (μy / 2) ^ 2 * ε n :=
              mul_nonneg (by positivity) (hε_nn n)
            have h2 : (2 * (μx + 1) / (μy / 2) ^ 2) * ε n =
                2 * ((μx + 1) / (μy / 2) ^ 2 * ε n) := by ring
            linarith
    rw [abs_of_nonneg (hε_nn n)]
    calc |((partialSum Y n ω)⁻¹ * ∑ i ∈ Finset.range n \ S n ω, (X i ω - X₀ i ω)) -
            (partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω)) *
              ∑ i ∈ Finset.range n \ S n ω, (Y i ω - Y₀ i ω)|
        ≤ |(partialSum Y n ω)⁻¹ * ∑ i ∈ Finset.range n \ S n ω, (X i ω - X₀ i ω)| +
            |(partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω)) *
              ∑ i ∈ Finset.range n \ S n ω, (Y i ω - Y₀ i ω)| := abs_sub _ _
      _ ≤ (2 / μy + 2 * (μx + 1) / (μy / 2) ^ 2) * ε n := by linarith
  let Q₁ : ℕ → Ω → ℝ := fun n ω ↦
    (perturbedPosEv Y₀ Y n).indicator (fun ω' ↦ (n : ℝ) / partialSum Y n ω') ω
  let Q₂ : ℕ → Ω → ℝ := fun n ω ↦
    (perturbedPosEv Y₀ Y n).indicator
      (fun ω' ↦ (n : ℝ) * partialSum X₀ n ω' / (partialSum Y₀ n ω' * partialSum Y n ω')) ω
  have hSY_aem : ∀ n, AEMeasurable (fun ω ↦ partialSum Y n ω) μ := fun n ↦
    aemeasurable_finset_sum_loc (Finset.range n) (fun j ω ↦ Y j ω) fun j _ ↦ hY_meas j
  have hSY₀_aem : ∀ n, AEMeasurable (fun ω ↦ partialSum Y₀ n ω) μ := fun n ↦
    aemeasurable_finset_sum_loc (Finset.range n) (fun j ω ↦ Y₀ j ω) fun j _ ↦ hY₀_meas j
  have hSX₀_aem : ∀ n, AEMeasurable (fun ω ↦ partialSum X₀ n ω) μ := fun n ↦
    aemeasurable_finset_sum_loc (Finset.range n) (fun j ω ↦ X₀ j ω) fun j _ ↦ hX₀_meas j
  have hQ₁_meas : ∀ n, AEMeasurable (Q₁ n) μ := fun n ↦
    (aemeasurable_const.div (hSY_aem n)).indicator₀ (hpos_meas n)
  have hQ₂_meas : ∀ n, AEMeasurable (Q₂ n) μ := fun n ↦
    ((aemeasurable_const.mul (hSX₀_aem n)).div ((hSY₀_aem n).mul (hSY_aem n))).indicator₀
      (hpos_meas n)
  have hQ₁_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Q₁ n ω) atTop (𝓝 μy⁻¹) := by
    filter_upwards [hmeans, hpos_ae] with ω ⟨_, hy⟩ hpos
    refine (hy.inv₀ hμy.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hmem
    simp only [Q₁, Set.indicator_of_mem hmem]
    field_simp [(Nat.cast_pos.mpr hn).ne', hmem.2.ne']
  have hQ₂_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Q₂ n ω) atTop (𝓝 (μx / μy ^ 2)) := by
    filter_upwards [hmeans₀, hmeans, hpos_ae] with ω ⟨hx₀, hy₀⟩ ⟨_, hy⟩ hpos
    have hlim : Tendsto (fun n ↦
        (partialSum X₀ n ω / (n : ℝ)) / ((partialSum Y₀ n ω / (n : ℝ)) *
          (partialSum Y n ω / (n : ℝ)))) atTop (𝓝 (μx / (μy * μy))) :=
      hx₀.div (hy₀.mul hy) (mul_ne_zero hμy.ne' hμy.ne')
    rw [← sq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hmem
    simp only [Q₂, Set.indicator_of_mem hmem]
    field_simp [(Nat.cast_pos.mpr hn).ne', hmem.1.ne', hmem.2.ne']
  have hW_op : IsBigOInProb μ W (fun n ω ↦ ((S n ω).card : ℝ) / (n : ℝ)) := by
    let Z₁ : ℕ → Ω → ℝ := fun n ω ↦
      |Q₁ n ω| * ((∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|)) / (n : ℝ))
    let Z₂ : ℕ → Ω → ℝ := fun n ω ↦
      |Q₂ n ω| * ((∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|)) / (n : ℝ))
    have hZ₁ : IsBigOInProb μ Z₁ (fun n ω ↦ ((S n ω).card : ℝ) / (n : ℝ)) := by
      have hQ₁_abs : ProbabilityTheory.IsTightFamily μ atTop (fun n ω ↦ |Q₁ n ω|) :=
        ProbabilityTheory.IsTightFamily.of_tendstoInMeasure
          (tendstoInMeasure_of_tendsto_ae
            (fun n ↦ (continuous_abs.measurable.comp_aemeasurable
              (hQ₁_meas n)).aestronglyMeasurable)
            (hQ₁_ae.mono fun _ h ↦ h.abs))
          aemeasurable_const
      simpa [Z₁] using hsparse_op.div_natCast.mul_isTightFamily hQ₁_abs
    have hZ₂ : IsBigOInProb μ Z₂ (fun n ω ↦ ((S n ω).card : ℝ) / (n : ℝ)) := by
      have hQ₂_abs : ProbabilityTheory.IsTightFamily μ atTop (fun n ω ↦ |Q₂ n ω|) :=
        ProbabilityTheory.IsTightFamily.of_tendstoInMeasure
          (tendstoInMeasure_of_tendsto_ae
            (fun n ↦ (continuous_abs.measurable.comp_aemeasurable
              (hQ₂_meas n)).aestronglyMeasurable)
            (hQ₂_ae.mono fun _ h ↦ h.abs))
          aemeasurable_const
      simpa [Z₂] using hsparse_op.div_natCast.mul_isTightFamily hQ₂_abs
    refine (hZ₁.add hZ₂).mono_ae (C := 1) zero_le_one ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine Eventually.of_forall fun ω ↦ ?_
    rw [one_mul]
    by_cases hmem : ω ∈ perturbedPosEv Y₀ Y n
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [W, perturbedW, Z₁, Z₂, Q₁, Q₂, Set.indicator_of_mem hmem]
      have hsum_nn : 0 ≤ ∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|) :=
        Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hq1_eq : |((n : ℝ) / partialSum Y n ω)| *
            ((∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|)) / (n : ℝ)) =
          (partialSum Y n ω)⁻¹ * ∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|) := by
        rw [abs_of_pos (div_pos (Nat.cast_pos.mpr hn) hmem.2)]
        field_simp [hn0, hmem.2.ne']
      have hq2_eq : |((n : ℝ) * partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω))| *
            ((∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|)) / (n : ℝ)) =
          (|partialSum X₀ n ω| / (partialSum Y₀ n ω * partialSum Y n ω)) *
            ∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|) := by
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
          abs_of_pos (mul_pos hmem.1 hmem.2)]
        field_simp [hn0, hmem.1.ne', hmem.2.ne']
      have hSX_nn : |partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω)| =
          |partialSum X₀ n ω| / (partialSum Y₀ n ω * partialSum Y n ω) := by
        rw [abs_div, abs_of_pos (mul_pos hmem.1 hmem.2)]
      have hZ_nn1 : 0 ≤ |((n : ℝ) / partialSum Y n ω)| *
          ((∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|)) / (n : ℝ)) :=
        mul_nonneg (abs_nonneg _) (div_nonneg hsum_nn (Nat.cast_nonneg n))
      have hZ_nn2 : 0 ≤ |((n : ℝ) * partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω))| *
          ((∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|)) / (n : ℝ)) :=
        mul_nonneg (abs_nonneg _) (div_nonneg hsum_nn (Nat.cast_nonneg n))
      rw [abs_of_nonneg (add_nonneg hZ_nn1 hZ_nn2), hq1_eq, hq2_eq]
      have ht1 : |(partialSum Y n ω)⁻¹ * ∑ i ∈ S n ω, (X i ω - X₀ i ω)| ≤
          (partialSum Y n ω)⁻¹ * ∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hmem.2)]
        exact mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            le_add_of_nonneg_right (abs_nonneg _))) (inv_pos.mpr hmem.2).le
      have hden_pos : 0 < partialSum Y₀ n ω * partialSum Y n ω := mul_pos hmem.1 hmem.2
      have ht2 : |(partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω)) *
            ∑ i ∈ S n ω, (Y i ω - Y₀ i ω)| ≤
          (|partialSum X₀ n ω| / (partialSum Y₀ n ω * partialSum Y n ω)) *
            ∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|) := by
        rw [abs_mul, hSX_nn]
        exact mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            le_add_of_nonneg_left (abs_nonneg _)))
          (div_nonneg (abs_nonneg _) hden_pos.le)
      exact (abs_sub _ _).trans (add_le_add ht1 ht2)
    · simp [W, perturbedW, Z₁, Z₂, Q₁, Q₂, Set.indicator_of_notMem hmem]
  refine ⟨?_, hU_op, hV_det, hW_op⟩
  filter_upwards [hpos_ae] with ω hω
  filter_upwards [hω] with n hn
  have hsplitX : partialSum X n ω - partialSum X₀ n ω =
      (∑ i ∈ Finset.range n \ S n ω, (X i ω - X₀ i ω)) +
        (∑ i ∈ S n ω, (X i ω - X₀ i ω)) := by
    rw [partialSum_def, partialSum_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_sdiff (hS_sub n ω), add_comm]
  have hsplitY : partialSum Y n ω - partialSum Y₀ n ω =
      (∑ i ∈ Finset.range n \ S n ω, (Y i ω - Y₀ i ω)) +
        (∑ i ∈ S n ω, (Y i ω - Y₀ i ω)) := by
    rw [partialSum_def, partialSum_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_sdiff (hS_sub n ω), add_comm]
  simp only [perturbedU, perturbedV, perturbedW, Set.indicator_of_mem hn, sumRatio_def]
  have hdiff : partialSum X n ω / partialSum Y n ω - partialSum X₀ n ω / partialSum Y₀ n ω =
      (partialSum Y n ω)⁻¹ * (partialSum X n ω - partialSum X₀ n ω) -
      (partialSum X₀ n ω / (partialSum Y₀ n ω * partialSum Y n ω)) *
        (partialSum Y n ω - partialSum Y₀ n ω) := by
    field_simp [hn.1.ne', hn.2.ne']; ring
  rw [hsplitX, hsplitY] at hdiff
  linarith

/-- **Perturbed-Exchangeable Three-Term Convergence Rate**:
suppose `(X₀, Y₀)` is a bivariate exchangeable process with finite second moments and positive
means $\mu_x, \mu_y > 0$ (whose ratio satisfies $c_n^{(0)} - \mu_x / \mu_y = O_p(n^{-1/2})$), and
$(X, Y)$ is any measurable perturbation satisfying the alignment/sparse-deviation conditions on a
unit subset $S_n(\omega) \subseteq \{0, \dots, n-1\}$:
$|X_i - X_{0,i}| \le \varepsilon_n$ and $|Y_i - Y_{0,i}| \le \varepsilon_n$ on
$\{0,\dots,n-1\} \setminus S_n$, with
$\sum_{i \in S_n} (|X_i - X_{0,i}| + |Y_i - Y_{0,i}|) = O_p(|S_n|)$
and $S_{xn}/n \to \mu_x$, $S_{yn}/n \to \mu_y$. Then
$$c_n(X, Y) - \frac{\mu_x}{\mu_y} = U_n + V_n + W_n$$
eventually almost everywhere, where $U_n = O_p(n^{-1/2})$ (the exchangeable fluctuation),
$V_n = O(\varepsilon_n)$ (the deterministic alignment error), and $W_n = O_p(|S_n| / n)$ (the
sparse-outlier error). -/
theorem exists_rate_decomp_of_perturbed_exchangeable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₀ Y₀ X Y : ℕ → Ω → ℝ}
    (hXY₀ : TauCeti.Probability.Exchangeable μ (fun i ω ↦ (X₀ i ω, Y₀ i ω)))
    (hXY₀_meas : ∀ i : ℕ, AEMeasurable (X₀ i) μ ∧ AEMeasurable (Y₀ i) μ)
    (hX₀0 : MemLp (X₀ 0) 2 μ) (hY₀0 : MemLp (Y₀ 0) 2 μ)
    (hXY_meas : ∀ i : ℕ, AEMeasurable (X i) μ ∧ AEMeasurable (Y i) μ)
    {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    (hmeans₀ : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X₀ n ω / (n : ℝ)) atTop (𝓝 μx) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y₀ n ω / (n : ℝ)) atTop (𝓝 μy))
    (hmeans : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μy))
    (S : ℕ → Ω → Finset ℕ) (hS_sub : ∀ n ω, S n ω ⊆ Finset.range n)
    (ε : ℕ → ℝ) (hε_nn : ∀ n, 0 ≤ ε n)
    (hgood : ∀ n ω, ∀ i ∈ Finset.range n, i ∉ S n ω →
      |X i ω - X₀ i ω| ≤ ε n ∧ |Y i ω - Y₀ i ω| ≤ ε n)
    (hsparse_op : IsBigOInProb μ
      (fun n ω ↦ ∑ i ∈ S n ω, (|X i ω - X₀ i ω| + |Y i ω - Y₀ i ω|))
      (fun n ω ↦ ((S n ω).card : ℝ))) :
    ∃ U V W : ℕ → Ω → ℝ,
      (∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, sumRatio X Y n ω - μx / μy = U n ω + V n ω + W n ω) ∧
      IsBigOInProb μ U (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
      IsDeterministicBigO μ V ε ∧
      IsBigOInProb μ W (fun n ω ↦ ((S n ω).card : ℝ) / (n : ℝ)) :=
  ⟨perturbedU X₀ Y₀ μx μy, perturbedV X₀ Y₀ X Y S, perturbedW X₀ Y₀ X Y S,
    perturbed_exchangeable_rate_spec hXY₀ hXY₀_meas hX₀0 hY₀0 hXY_meas hμx hμy hmeans₀ hmeans
      S hS_sub ε hε_nn hgood hsparse_op⟩

/-- Non-degenerate three-term instantiation of `exists_rate_decomp_of_perturbed_exchangeable`
on `(benchmarkMeasure, benchmarkX, benchmarkOutlierY)` with baseline `(benchmarkX, benchmarkX)`,
outlier set $S_n = \{0\} \cap \{0, \dots, n - 1\}$, and threshold $\varepsilon_n = 0$. -/
theorem exists_rate_decomp_benchmarkOutlier :
    ∃ U V W : ℕ → BenchmarkSpace → ℝ,
      (∀ᵐ ω ∂benchmarkMeasure, ∀ᶠ n : ℕ in atTop,
        sumRatio benchmarkX benchmarkOutlierY n ω - 1 = U n ω + V n ω + W n ω) ∧
      IsBigOInProb benchmarkMeasure U (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
      IsDeterministicBigO benchmarkMeasure V (fun _ ↦ 0) ∧
      IsBigOInProb benchmarkMeasure W (fun n _ ↦
        (({0} ∩ Finset.range n : Finset ℕ).card : ℝ) / (n : ℝ)) := by
  have hXY₀ : TauCeti.Probability.Exchangeable benchmarkMeasure
      (fun i ω ↦ (benchmarkX i ω, benchmarkX i ω)) :=
    (exchangeable_benchmarkXY.map_values (measurable_fst.prodMk measurable_fst)
      fun i ↦ (measurable_benchmarkX i).aemeasurable.prodMk
        (measurable_benchmarkY i).aemeasurable)
  have hXY₀_meas : ∀ i,
      AEMeasurable (benchmarkX i) benchmarkMeasure ∧
        AEMeasurable (benchmarkX i) benchmarkMeasure :=
    fun i ↦ ⟨(measurable_benchmarkX i).aemeasurable, (measurable_benchmarkX i).aemeasurable⟩
  have hX₀0 : MemLp (benchmarkX 0) 2 benchmarkMeasure :=
    memLp_of_ae_abs_le (measurable_benchmarkX 0).aemeasurable fun ω ↦
      abs_le.mpr ⟨by linarith [(benchmarkXY_bounds 0 ω).1], (benchmarkXY_bounds 0 ω).2.1⟩
  have hXY_meas : ∀ i,
      AEMeasurable (benchmarkX i) benchmarkMeasure ∧
        AEMeasurable (benchmarkOutlierY i) benchmarkMeasure := fun i ↦ by
    refine ⟨(measurable_benchmarkX i).aemeasurable, ?_⟩
    by_cases hi : i = 0
    · have heq : benchmarkOutlierY i = fun ω ↦ benchmarkX 0 ω + 1 := by
        ext ω; simp [benchmarkOutlierY_def, hi]
      rw [heq]; exact ((measurable_benchmarkX 0).add_const 1).aemeasurable
    · have heq : benchmarkOutlierY i = benchmarkX i := by
        ext ω; simp [benchmarkOutlierY_of_ne hi]
      rw [heq]; exact (measurable_benchmarkX i).aemeasurable
  have hmeans₀ : ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ partialSum benchmarkX n ω / (n : ℝ)) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ ↦ partialSum benchmarkX n ω / (n : ℝ)) atTop (𝓝 2) :=
    ae_tendsto_partialSum_benchmarkX.mono fun _ h ↦ ⟨h, h⟩
  have hmeans : ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ partialSum benchmarkX n ω / (n : ℝ)) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ ↦ partialSum benchmarkOutlierY n ω / (n : ℝ)) atTop (𝓝 2) :=
    ae_tendsto_partialSum_benchmarkX.and
      (cesaroRegularityAssumptions_benchmarkOutlier.stable_means.mono fun _ h ↦ h.2)
  have hsparse_op : IsBigOInProb benchmarkMeasure
      (fun n ω ↦ ∑ i ∈ ({0} ∩ Finset.range n : Finset ℕ),
        (|benchmarkX i ω - benchmarkX i ω| + |benchmarkOutlierY i ω - benchmarkX i ω|))
      (fun n _ ↦ (({0} ∩ Finset.range n : Finset ℕ).card : ℝ)) := by
    have hZ : ∀ n, AEMeasurable (fun ω ↦ ∑ i ∈ ({0} ∩ Finset.range n : Finset ℕ),
        (|benchmarkX i ω - benchmarkX i ω| + |benchmarkOutlierY i ω - benchmarkX i ω|))
        benchmarkMeasure := fun n ↦ aemeasurable_finset_sum_loc _ _ fun i _ ↦
      (continuous_abs.measurable.comp_aemeasurable ((hXY_meas i).1.sub (hXY_meas i).1)).add
        (continuous_abs.measurable.comp_aemeasurable ((hXY_meas i).2.sub (hXY_meas i).1))
    refine IsBigOInProb.of_ae_exists_eventually_le (Eventually.of_forall hZ)
      (Eventually.of_forall fun _ ↦ aemeasurable_const) (Eventually.of_forall fun ω ↦ ?_)
    refine ⟨1, zero_le_one, Eventually.of_forall fun n ↦ ?_⟩
    have hsum_le : ∑ i ∈ ({0} ∩ Finset.range n : Finset ℕ),
        (|benchmarkX i ω - benchmarkX i ω| + |benchmarkOutlierY i ω - benchmarkX i ω|) ≤
        (({0} ∩ Finset.range n : Finset ℕ).card : ℝ) := by
      calc ∑ i ∈ ({0} ∩ Finset.range n : Finset ℕ),
          (|benchmarkX i ω - benchmarkX i ω| + |benchmarkOutlierY i ω - benchmarkX i ω|)
          ≤ ∑ _ ∈ ({0} ∩ Finset.range n : Finset ℕ), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hi : i = 0
            · subst hi; simp [benchmarkOutlierY_zero]
            · simp [benchmarkOutlierY_of_ne hi]
        _ = (({0} ∩ Finset.range n : Finset ℕ).card : ℝ) := by simp
    rw [one_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _)
        (abs_nonneg _)), abs_of_nonneg (Nat.cast_nonneg _)]
    exact hsum_le
  simpa using exists_rate_decomp_of_perturbed_exchangeable hXY₀ hXY₀_meas hX₀0 hX₀0 hXY_meas
    zero_lt_two zero_lt_two hmeans₀ hmeans (fun n _ ↦ {0} ∩ Finset.range n)
    (fun _ _ ↦ Finset.inter_subset_right) (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun n _ i hi hnot ↦ by
      have hi0 : i ≠ 0 := fun h0 ↦ hnot (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr h0, hi⟩)
      simp [benchmarkOutlierY_of_ne hi0])
    hsparse_op

/-- Noisy perturbed target process on `BenchmarkSpace` adding `1` at unit `0` and `(2 : ℝ)⁻¹ ^ i`
at unit `i ≥ 1` to the i.i.d. `{1, 3}` target sequence `benchmarkY`. -/
def noisyPerturbedY (i : ℕ) (ω : BenchmarkSpace) : ℝ :=
  if i = 0 then benchmarkY 0 ω + 1 else benchmarkY i ω + (2 : ℝ)⁻¹ ^ i

/-- Definitional unfolding of `noisyPerturbedY`. -/
theorem noisyPerturbedY_def (i : ℕ) (ω : BenchmarkSpace) :
    noisyPerturbedY i ω =
      if i = 0 then benchmarkY 0 ω + 1 else benchmarkY i ω + (2 : ℝ)⁻¹ ^ i := rfl

@[simp, grind =]
theorem noisyPerturbedY_eq_add_pow (i : ℕ) (ω : BenchmarkSpace) :
    noisyPerturbedY i ω = benchmarkY i ω + (2 : ℝ)⁻¹ ^ i := by
  by_cases hi : i = 0 <;> simp [noisyPerturbedY, hi]

/-- Simultaneously non-degenerate three-term instantiation of
`exists_rate_decomp_of_perturbed_exchangeable` on `(benchmarkMeasure, benchmarkX, noisyPerturbedY)`
with noisy baseline `(benchmarkX, benchmarkY)`, sparse set
$S_n = \{i < n : i \le \lfloor \log_2 n \rfloor\}$, and threshold
$\varepsilon_n = 2^{-\lfloor \log_2 n \rfloor}$, where all three components $U$, $V$, and $W$
are genuinely non-zero. -/
theorem exists_rate_decomp_noisyBenchmarkPerturbed :
    ∃ U V W : ℕ → BenchmarkSpace → ℝ,
      (∀ᵐ ω ∂benchmarkMeasure, ∀ᶠ n : ℕ in atTop,
        sumRatio benchmarkX noisyPerturbedY n ω - 1 = U n ω + V n ω + W n ω) ∧
      IsBigOInProb benchmarkMeasure U (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
      IsDeterministicBigO benchmarkMeasure V (fun n ↦ (2 : ℝ)⁻¹ ^ Nat.log 2 n) ∧
      IsBigOInProb benchmarkMeasure W (fun n _ ↦
        (((Finset.range n).filter (· ≤ Nat.log 2 n)).card : ℝ) / (n : ℝ)) ∧
      (¬ ∀ᵐ ω ∂benchmarkMeasure, U 1 ω = 0) ∧
      (∃ n : ℕ, ¬ ∀ᵐ ω ∂benchmarkMeasure, V n ω = 0) ∧
      (¬ ∀ᵐ ω ∂benchmarkMeasure, W 1 ω = 0) := by
  let S : ℕ → BenchmarkSpace → Finset ℕ := fun n _ ↦ (Finset.range n).filter (· ≤ Nat.log 2 n)
  let ε : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ Nat.log 2 n
  have hXY₀_meas : ∀ i,
      AEMeasurable (benchmarkX i) benchmarkMeasure ∧
        AEMeasurable (benchmarkY i) benchmarkMeasure :=
    fun i ↦ ⟨(measurable_benchmarkX i).aemeasurable, (measurable_benchmarkY i).aemeasurable⟩
  have hX₀0 : MemLp (benchmarkX 0) 2 benchmarkMeasure :=
    memLp_of_ae_abs_le (measurable_benchmarkX 0).aemeasurable fun ω ↦
      abs_le.mpr ⟨by linarith [(benchmarkXY_bounds 0 ω).1], (benchmarkXY_bounds 0 ω).2.1⟩
  have hY₀0 : MemLp (benchmarkY 0) 2 benchmarkMeasure :=
    memLp_of_ae_abs_le (measurable_benchmarkY 0).aemeasurable fun ω ↦
      abs_le.mpr ⟨by linarith [(benchmarkXY_bounds 0 ω).2.2.1], (benchmarkXY_bounds 0 ω).2.2.2⟩
  have hXY_meas : ∀ i,
      AEMeasurable (benchmarkX i) benchmarkMeasure ∧
        AEMeasurable (noisyPerturbedY i) benchmarkMeasure := fun i ↦ by
    refine ⟨(measurable_benchmarkX i).aemeasurable, ?_⟩
    have heq : noisyPerturbedY i = fun ω ↦ benchmarkY i ω + (2 : ℝ)⁻¹ ^ i := by
      ext ω; exact noisyPerturbedY_eq_add_pow i ω
    rw [heq]
    exact ((measurable_benchmarkY i).add_const _).aemeasurable
  have hgeom_le : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℝ)⁻¹ ^ i ≤ 2 := fun n ↦ by
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    have heq : ((2 : ℝ)⁻¹ ^ n - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * (2 : ℝ)⁻¹ ^ n := by ring
    linarith
  have hmeans₀ : ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ partialSum benchmarkX n ω / (n : ℝ)) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ ↦ partialSum benchmarkY n ω / (n : ℝ)) atTop (𝓝 2) :=
    ae_tendsto_partialSum_benchmarkX.and ae_tendsto_partialSum_benchmarkY
  have hmeans : ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ partialSum benchmarkX n ω / (n : ℝ)) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ ↦ partialSum noisyPerturbedY n ω / (n : ℝ)) atTop (𝓝 2) := by
    filter_upwards [ae_tendsto_partialSum_benchmarkX, ae_tendsto_partialSum_benchmarkY] with ω hx hy
    refine ⟨hx, ?_⟩
    have herr_lim : Tendsto (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, (2 : ℝ)⁻¹ ^ i) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg n))
        ((eventually_gt_atTop 0).mono fun n _ ↦
          div_le_div_of_nonneg_right (hgeom_le n) (Nat.cast_nonneg n)) ?_
      simpa using (tendsto_const_div_nat_add 2 0)
    have hsum_lim : Tendsto (fun n : ℕ ↦
        partialSum benchmarkY n ω / (n : ℝ) +
          (∑ i ∈ Finset.range n, (2 : ℝ)⁻¹ ^ i) / (n : ℝ)) atTop (𝓝 2) := by
      simpa using hy.add herr_lim
    refine hsum_lim.congr fun n ↦ ?_
    rw [← add_div, partialSum_def, partialSum_def, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (noisyPerturbedY_eq_add_pow i ω).symm
  have hgood : ∀ n ω, ∀ i ∈ Finset.range n, i ∉ S n ω →
      |benchmarkX i ω - benchmarkX i ω| ≤ ε n ∧
        |noisyPerturbedY i ω - benchmarkY i ω| ≤ ε n := by
    intro n ω i hi hnot
    refine ⟨by simp only [sub_self, abs_zero, ε]; positivity, ?_⟩
    have hgt : Nat.log 2 n < i := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨hi, hle⟩)
    rw [noisyPerturbedY_eq_add_pow, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt.le
  have hsparse_op : IsBigOInProb benchmarkMeasure
      (fun n ω ↦ ∑ i ∈ S n ω,
        (|benchmarkX i ω - benchmarkX i ω| + |noisyPerturbedY i ω - benchmarkY i ω|))
      (fun n ω ↦ ((S n ω).card : ℝ)) := by
    refine IsBigOInProb.of_ae_abs_le (C := 2) (by norm_num) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine Eventually.of_forall fun ω ↦ ?_
    have h0_mem : 0 ∈ S n ω :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, Nat.zero_le _⟩
    have hcard_ge1 : (1 : ℝ) ≤ ((S n ω).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, h0_mem⟩
    have hsum_le2 : ∑ i ∈ S n ω,
        (|benchmarkX i ω - benchmarkX i ω| + |noisyPerturbedY i ω - benchmarkY i ω|) ≤ 2 := by
      calc ∑ i ∈ S n ω,
            (|benchmarkX i ω - benchmarkX i ω| + |noisyPerturbedY i ω - benchmarkY i ω|)
          = ∑ i ∈ S n ω, (2 : ℝ)⁻¹ ^ i := Finset.sum_congr rfl fun i _ ↦ by
              rw [sub_self, abs_zero, zero_add, noisyPerturbedY_eq_add_pow, add_sub_cancel_left,
                abs_of_pos (by positivity)]
        _ ≤ ∑ i ∈ Finset.range n, (2 : ℝ)⁻¹ ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
        _ ≤ 2 := hgeom_le n
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)),
      abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have hspec := perturbed_exchangeable_rate_spec exchangeable_benchmarkXY hXY₀_meas hX₀0 hY₀0
    hXY_meas zero_lt_two zero_lt_two hmeans₀ hmeans S (fun _ _ ↦ Finset.filter_subset _ _)
    ε (fun _ ↦ by dsimp [ε]; positivity) hgood hsparse_op
  let U := perturbedU benchmarkX benchmarkY 2 2
  let V := perturbedV benchmarkX benchmarkY benchmarkX noisyPerturbedY S
  let W := perturbedW benchmarkX benchmarkY benchmarkX noisyPerturbedY S
  refine ⟨U, V, W, ?_, hspec.2.1, hspec.2.2.1, hspec.2.2.2, ?_, ⟨3, ?_⟩, ?_⟩
  · filter_upwards [hspec.1] with ω hω
    simpa [U, V, W] using hω
  · intro hU0
    apply not_ae_eq_benchmarkXY
    filter_upwards [hU0] with ω hω
    have hY0_pos : 0 < benchmarkY 0 ω := by linarith [(benchmarkXY_bounds 0 ω).2.2.1]
    have hdiv : benchmarkX 0 ω / benchmarkY 0 ω - 1 = 0 := by
      simpa [U, perturbedU, sumRatio_def, partialSum_def] using hω
    exact (div_eq_one_iff_eq hY0_pos.ne').mp (sub_eq_zero.mp hdiv)
  · intro hV0
    obtain ⟨ω, hω⟩ := hV0.exists
    have hSX3 : 0 < partialSum benchmarkX 3 ω :=
      partialSum_pos_of_pos (by norm_num) fun j _ ↦ by linarith [(benchmarkXY_bounds j ω).1]
    have hSY₀3 : 0 < partialSum benchmarkY 3 ω :=
      partialSum_pos_of_pos (by norm_num) fun j _ ↦ by linarith [(benchmarkXY_bounds j ω).2.2.1]
    have hSY3 : 0 < partialSum noisyPerturbedY 3 ω :=
      partialSum_pos_of_pos (by norm_num) fun j _ ↦ by
        rw [noisyPerturbedY_eq_add_pow]
        have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
        linarith [(benchmarkXY_bounds j ω).2.2.1]
    have hmem3 : ω ∈ perturbedPosEv benchmarkY noisyPerturbedY 3 := ⟨hSY₀3, hSY3⟩
    have hlog3 : Nat.log 2 3 = 1 := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)]
      norm_num
    have h2_mem : 2 ∈ Finset.range 3 \ S 3 ω := by
      simp [S, hlog3]
    have hsum_pos : 0 < ∑ i ∈ Finset.range 3 \ S 3 ω,
        (noisyPerturbedY i ω - benchmarkY i ω) := by
      have hge : (2 : ℝ)⁻¹ ^ 2 ≤ ∑ i ∈ Finset.range 3 \ S 3 ω,
          (noisyPerturbedY i ω - benchmarkY i ω) := by
        have h1 := Finset.single_le_sum
          (f := fun i ↦ noisyPerturbedY i ω - benchmarkY i ω)
          (fun i _ ↦ by rw [noisyPerturbedY_eq_add_pow, add_sub_cancel_left]; positivity)
          h2_mem
        rwa [noisyPerturbedY_eq_add_pow, add_sub_cancel_left] at h1
      linarith
    have hV3_neg : V 3 ω < 0 := by
      simp only [V, perturbedV, Set.indicator_of_mem hmem3, sub_self, Finset.sum_const_zero,
        mul_zero, zero_sub, Left.neg_neg_iff]
      exact mul_pos (div_pos hSX3 (mul_pos hSY₀3 hSY3)) hsum_pos
    linarith
  · intro hW0
    obtain ⟨ω, hω⟩ := hW0.exists
    have hSX1 : 0 < partialSum benchmarkX 1 ω :=
      partialSum_pos_of_pos zero_lt_one fun j _ ↦ by linarith [(benchmarkXY_bounds j ω).1]
    have hSY₀1 : 0 < partialSum benchmarkY 1 ω :=
      partialSum_pos_of_pos zero_lt_one fun j _ ↦ by linarith [(benchmarkXY_bounds j ω).2.2.1]
    have hSY1 : 0 < partialSum noisyPerturbedY 1 ω :=
      partialSum_pos_of_pos zero_lt_one fun j _ ↦ by
        rw [noisyPerturbedY_eq_add_pow]
        have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
        linarith [(benchmarkXY_bounds j ω).2.2.1]
    have hmem1 : ω ∈ perturbedPosEv benchmarkY noisyPerturbedY 1 := ⟨hSY₀1, hSY1⟩
    have h0_mem : 0 ∈ S 1 ω := by simp [S]
    have hsum_pos : 0 < ∑ i ∈ S 1 ω, (noisyPerturbedY i ω - benchmarkY i ω) := by
      have hge : (1 : ℝ) ≤ ∑ i ∈ S 1 ω, (noisyPerturbedY i ω - benchmarkY i ω) := by
        have h1 := Finset.single_le_sum
          (f := fun i ↦ noisyPerturbedY i ω - benchmarkY i ω)
          (fun i _ ↦ by rw [noisyPerturbedY_eq_add_pow, add_sub_cancel_left]; positivity)
          h0_mem
        simpa [noisyPerturbedY_eq_add_pow] using h1
      linarith
    have hW1_neg : W 1 ω < 0 := by
      simp only [W, perturbedW, Set.indicator_of_mem hmem1, sub_self, Finset.sum_const_zero,
        mul_zero, zero_sub, Left.neg_neg_iff]
      exact mul_pos (div_pos hSX1 (mul_pos hSY₀1 hSY1)) hsum_pos
    linarith

end CombinedRateAndBenchmarks

end Papers.arxiv_2511_14812
