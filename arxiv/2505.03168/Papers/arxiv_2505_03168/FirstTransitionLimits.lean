module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter W. Glynn, Zeyu Zheng, "Approximation
   of Markov chain expectations and the key role of stationary distribution convergence",
   arXiv:2505.03168, https://arxiv.org/abs/2505.03168, DOI:
   https://doi.org/10.1017/jpr.2026.10093. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03168.FirstTransition

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Convergence Limits for First Transition Expectations on Countable State Spaces

Formalizes the convergence theorems (Theorem 2, Proposition 3, Eq. `(3.9)`, regenerative cycle
ratios, and the countably infinite `ℕ` catastrophic-reset first-transition benchmark) from Section
3 of Peter W. Glynn and Zeyu Zheng, *Approximation of Markov Chain Expectations and the Key Role of
Stationary Distribution Convergence* (`arXiv:2505.03168`,
`main_in_template.tex`, lines 461–570), under standard Lean axioms,
building on `Papers.arxiv_2505_03168.FirstTransition`.

## Source correspondence (`arXiv:2505.03168v1`, Section 3)

* Lines 461–530 (Theorem 2 & Eqs. `(3.4)`–`(3.8)`): `lintegral_tsum_le_liminf_of_prefix_seq`,
  `tendsto_of_dominated_prefix_tsum_seq`, `tendsto_meanReturnTime_of_stationary_tendsto`,
  `tendsto_excursionDiscount`, `tendsto_firstTransitionExpectation_of_unitBounded`,
  `tendsto_firstTransitionExpectation_toReal_of_unitBounded`.
* Lines 534–570 (Proposition 3, Eq. `(3.9)`, regenerative ratio & `ℕ` benchmark):
  `tsum_invariant_mul_eq_excursion_div_meanReturnTime_of_unique`,
  `tsum_invariant_mul_eq_excursion_div_meanReturnTime`, `tendsto_excursionReward_of_weighted`,
  `tendsto_firstTransitionExpectation_of_weighted`,
  `tendsto_firstTransitionExpectation_toReal_of_weighted`,
  `tendsto_firstTransitionExpectation_resetKernel_of_unitBounded`,
  `tendsto_firstTransitionExpectation_resetKernel_linear`,
  `tendsto_firstTransitionExpectation_toReal_resetKernel_linear_univ`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_03168

/-! ### 3. Convergence of First Transition Expectations and Countable `ℕ` Benchmark -/
section ConvergenceAndBenchmark
variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma coe_lt_firstReturnTime_fin_iff {x : S} {ω : ℕ → S} {j : ℕ} :
    (j : WithTop ℕ) < firstReturnTime x ω ↔ ∀ i : Fin (j + 1), 1 ≤ i.1 → ω i.1 ≠ x := by
  rw [coe_lt_firstReturnTime_iff]
  exact ⟨fun h i hi ↦ h i.1 hi (Nat.lt_succ_iff.mp i.2),
    fun h k hk1 hkj ↦ h ⟨k, Nat.lt_succ_of_le hkj⟩ hk1⟩

/-- Fatou-type lower bound for countable sums of sequence-dependent prefix-cylinder functionals
under entrywise one-step kernel convergence. -/
theorem lintegral_tsum_le_liminf_of_prefix_seq
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (x : S) {b : ℕ → ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞}
    {b₀ : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞}
    (hb_tend : ∀ j v, Tendsto (fun n ↦ b n j v) atTop (𝓝 (b₀ j v)))
    (hb₀_fin : ∀ j v, b₀ j v ≠ ⊤) :
    (∫⁻ ω, (∑' j : ℕ, b₀ j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) P_inf) ≤
      liminf (fun n ↦ ∫⁻ ω, (∑' j : ℕ, b n j (prefixProj j ω))
        ∂markovChainLaw (Measure.dirac x) (P n)) atTop := by
  have hlint : ∀ (Q : Kernel S S) [IsMarkovKernel Q]
      (c : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞),
      (∫⁻ ω, (∑' j : ℕ, c j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) Q) =
        ∫⁻ j : ℕ, (∫⁻ v : Fin (j + 1) → S,
          c j v * ((markovChainLaw (Measure.dirac x) Q).map (prefixProj j)) {v}
            ∂Measure.count) ∂Measure.count := fun Q _ c ↦ by
    rw [lintegral_tsum (f := fun j ω ↦ c j (prefixProj j ω)) fun j ↦
      ((Measurable.of_discrete (f := c j)).comp (measurable_prefixProj j)).aemeasurable,
      lintegral_countable']
    refine tsum_congr fun j ↦ ?_
    rw [Measure.count_singleton, mul_one,
      ← lintegral_map (μ := markovChainLaw (Measure.dirac x) Q)
        (Measurable.of_discrete (f := c j)) (measurable_prefixProj j),
      lintegral_countable', lintegral_countable']
    exact tsum_congr fun v ↦ by rw [Measure.count_singleton, mul_one]
  have hrhs : (fun n ↦ ∫⁻ ω, (∑' j : ℕ, b n j (prefixProj j ω))
      ∂markovChainLaw (Measure.dirac x) (P n)) = fun n ↦
      ∫⁻ j : ℕ, (∫⁻ v : Fin (j + 1) → S,
        b n j v * ((markovChainLaw (Measure.dirac x) (P n)).map (prefixProj j)) {v}
          ∂Measure.count) ∂Measure.count := funext fun n ↦ hlint (P n) (b n)
  rw [hlint P_inf b₀, hrhs]
  have hpt : ∀ (j : ℕ) (v : Fin (j + 1) → S),
      Tendsto (fun n ↦ b n j v *
        ((markovChainLaw (Measure.dirac x) (P n)).map (prefixProj j)) {v})
        atTop (𝓝 (b₀ j v *
          ((markovChainLaw (Measure.dirac x) P_inf).map (prefixProj j)) {v})) :=
    fun j v ↦ by
      have hform : ∀ (Q : Kernel S S) [IsMarkovKernel Q],
          ((markovChainLaw (Measure.dirac x) Q).map (prefixProj j)) {v} =
            ENNReal.ofReal
              (((markovChainLaw (Measure.dirac x) Q).map (prefixProj j)).real {v}) :=
        fun Q _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      have hcyl : Tendsto (fun n ↦
          ((markovChainLaw (Measure.dirac x) (P n)).map (prefixProj j)) {v})
          atTop (𝓝 (((markovChainLaw (Measure.dirac x) P_inf).map (prefixProj j)) {v})) := by
        simp_rw [hform]
        exact ENNReal.tendsto_ofReal
          (tendsto_markovChainLaw_map_prefix_singleton P P_inf h1 x j v)
      exact ENNReal.Tendsto.mul (hb_tend j v) (Or.inr (measure_ne_top _ _)) hcyl
        (Or.inr (hb₀_fin j v))
  calc ∫⁻ j : ℕ, (∫⁻ v : Fin (j + 1) → S,
          b₀ j v * ((markovChainLaw (Measure.dirac x) P_inf).map (prefixProj j)) {v}
            ∂Measure.count) ∂Measure.count
      ≤ ∫⁻ j : ℕ, liminf (fun n ↦ ∫⁻ v : Fin (j + 1) → S,
          b n j v * ((markovChainLaw (Measure.dirac x) (P n)).map (prefixProj j)) {v}
            ∂Measure.count) atTop ∂Measure.count := lintegral_mono fun j ↦ by
        rw [lintegral_congr fun v ↦ (hpt j v).liminf_eq.symm]
        exact lintegral_liminf_le fun _ ↦ Measurable.of_discrete
    _ ≤ liminf (fun n ↦ ∫⁻ j : ℕ, (∫⁻ v : Fin (j + 1) → S,
          b n j v * ((markovChainLaw (Measure.dirac x) (P n)).map (prefixProj j)) {v}
            ∂Measure.count) ∂Measure.count) atTop :=
        lintegral_liminf_le fun _ ↦ Measurable.of_discrete

private lemma lintegral_tsum_le_liminf_of_prefix
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (x : S) {b : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞}
    (hb_fin : ∀ j v, b j v ≠ ⊤) :
    (∫⁻ ω, (∑' j : ℕ, b j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) P_inf) ≤
      liminf (fun n ↦ ∫⁻ ω, (∑' j : ℕ, b j (prefixProj j ω))
        ∂markovChainLaw (Measure.dirac x) (P n)) atTop :=
  lintegral_tsum_le_liminf_of_prefix_seq P P_inf h1 x (fun _ _ ↦ tendsto_const_nhds) hb_fin

/-- Dominated convergence theorem (Pratt's lemma) for countable sums of sequence-dependent
prefix-cylinder functionals under entrywise one-step kernel convergence. -/
theorem tendsto_of_dominated_prefix_tsum_seq
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (x : S) {bA : ℕ → ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞}
    {bA₀ : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞}
    {bB : ℕ → ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞}
    {bB₀ : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞}
    (hbA_tend : ∀ j v, Tendsto (fun n ↦ bA n j v) atTop (𝓝 (bA₀ j v)))
    (hbB_tend : ∀ j v, Tendsto (fun n ↦ bB n j v) atTop (𝓝 (bB₀ j v)))
    (hle : ∀ᶠ n in atTop, ∀ j v, bA n j v ≤ bB n j v)
    (hle₀ : ∀ j v, bA₀ j v ≤ bB₀ j v)
    (hbB₀_fin : ∀ j v, bB₀ j v ≠ ⊤)
    (hB_fin : (∫⁻ ω, (∑' j, bB₀ j (prefixProj j ω))
      ∂markovChainLaw (Measure.dirac x) P_inf) ≠ ⊤)
    (hB_tend : Tendsto
      (fun n ↦ ∫⁻ ω, (∑' j, bB n j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) (P n))
      atTop (𝓝 (∫⁻ ω, (∑' j, bB₀ j (prefixProj j ω))
        ∂markovChainLaw (Measure.dirac x) P_inf))) :
    Tendsto
      (fun n ↦ ∫⁻ ω, (∑' j, bA n j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) (P n))
      atTop (𝓝 (∫⁻ ω, (∑' j, bA₀ j (prefixProj j ω))
        ∂markovChainLaw (Measure.dirac x) P_inf)) := by
  let a : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ ω, (∑' j, bA n j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) (P n)
  let b : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ ω, (∑' j, (bB n j (prefixProj j ω) - bA n j (prefixProj j ω)))
      ∂markovChainLaw (Measure.dirac x) (P n)
  let a₀ : ℝ≥0∞ := ∫⁻ ω, (∑' j, bA₀ j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) P_inf
  let b₀ : ℝ≥0∞ := ∫⁻ ω, (∑' j, (bB₀ j (prefixProj j ω) - bA₀ j (prefixProj j ω)))
    ∂markovChainLaw (Measure.dirac x) P_inf
  have hsum : ∀ (Q : Kernel S S) [IsMarkovKernel Q]
      (cA cB : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞),
      (∀ j v, cA j v ≤ cB j v) →
      (∫⁻ ω, (∑' j, cA j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) Q) +
        (∫⁻ ω, (∑' j, (cB j (prefixProj j ω) - cA j (prefixProj j ω)))
          ∂markovChainLaw (Measure.dirac x) Q) =
        ∫⁻ ω, (∑' j, cB j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) Q :=
    fun Q _ cA cB hcle ↦ by
      have hm : Measurable (fun ω ↦ ∑' j, (cB j (prefixProj j ω) - cA j (prefixProj j ω))) :=
        Measurable.tsum fun j ↦
          (Measurable.of_discrete (f := fun v ↦ cB j v - cA j v)).comp (measurable_prefixProj j)
      rw [← lintegral_add_right _ hm]
      exact lintegral_congr fun ω ↦ by
        rw [← tsum_add]; exact tsum_congr fun j ↦ add_tsub_cancel_of_le (hcle j _)
  have hfin : a₀ + b₀ ≠ ⊤ := by dsimp [a₀, b₀]; rw [hsum P_inf bA₀ bB₀ hle₀]; exact hB_fin
  have hadd : Tendsto (fun n ↦ a n + b n) atTop (𝓝 (a₀ + b₀)) := by
    dsimp [a, b, a₀, b₀]; rw [hsum P_inf bA₀ bB₀ hle₀]
    exact hB_tend.congr' (hle.mono fun n hn ↦ (hsum (P n) (bA n) (bB n) hn).symm)
  have ha_le := lintegral_tsum_le_liminf_of_prefix_seq P P_inf h1 x hbA_tend
    (fun j v ↦ ne_top_of_le_ne_top (hbB₀_fin j v) (hle₀ j v))
  have hb_le := lintegral_tsum_le_liminf_of_prefix_seq P P_inf h1 x
    (b := fun n j v ↦ bB n j v - bA n j v) (b₀ := fun j v ↦ bB₀ j v - bA₀ j v)
    (fun j v ↦ ENNReal.Tendsto.sub (hbB_tend j v) (hbA_tend j v) (Or.inl (hbB₀_fin j v)))
    (fun j v ↦ ne_top_of_le_ne_top (hbB₀_fin j v) tsub_le_self)
  have ha₀ : a₀ ≠ ⊤ := ne_top_of_le_ne_top hfin le_self_add
  have hb₀ : b₀ ≠ ⊤ := ne_top_of_le_ne_top hfin le_add_self
  have hev_fin : ∀ᶠ n in atTop, a n + b n < ⊤ := hadd.eventually (Iio_mem_nhds hfin.lt_top)
  have hev_lb : ∀ {u : ℕ → ℝ≥0∞} {u₀ : ℝ≥0∞}, u₀ ≠ ⊤ → u₀ ≤ liminf u atTop →
      (∀ᶠ n in atTop, u n ≠ ⊤) → ∀ {δ : ℝ}, 0 < δ →
        ∀ᶠ n in atTop, u₀.toReal - δ ≤ (u n).toReal := fun {u u₀} hu₀ hu hu_fin {δ} hδ ↦ by
    by_cases hu0 : u₀ = 0
    · subst hu0; exact Filter.Eventually.of_forall fun n ↦ by
        simp; linarith [ENNReal.toReal_nonneg (a := u n)]
    · have hlt1 : ENNReal.ofReal (u₀.toReal - δ) < u₀ := by
        nth_rw 2 [← ENNReal.ofReal_toReal hu₀]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hu0 hu₀)).mpr (sub_lt_self _ hδ)
      filter_upwards [eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt1 hu), hu_fin] with n hn hfn
      exact (ENNReal.ofReal_le_iff_le_toReal hfn).mp hn.le
  have ha_fin : ∀ᶠ n in atTop, a n ≠ ⊤ :=
    hev_fin.mono fun _ hn ↦ ne_top_of_le_ne_top hn.ne le_self_add
  have hb_fin : ∀ᶠ n in atTop, b n ≠ ⊤ :=
    hev_fin.mono fun _ hn ↦ ne_top_of_le_ne_top hn.ne le_add_self
  have hadd_real : Tendsto (fun n ↦ (a n).toReal + (b n).toReal) atTop
      (𝓝 (a₀.toReal + b₀.toReal)) := by
    rw [← ENNReal.toReal_add ha₀ hb₀]
    refine ((ENNReal.tendsto_toReal hfin).comp hadd).congr' ?_
    filter_upwards [ha_fin, hb_fin] with n han hbn; exact ENNReal.toReal_add han hbn
  have ha_real : Tendsto (fun n ↦ (a n).toReal) atTop (𝓝 a₀.toReal) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hev_lb ha₀ ha_le ha_fin (by positivity : 0 < ε / 3)).and
      ((hev_lb hb₀ hb_le hb_fin (by positivity : 0 < ε / 3)).and
        (hadd_real.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3)))))
    refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨h1, h2, h3⟩ := hN n hn
    rw [Real.dist_eq, abs_lt] at h3 ⊢; constructor <;> linarith
  change Tendsto a atTop (𝓝 a₀); rw [← ENNReal.ofReal_toReal ha₀]
  refine (ENNReal.tendsto_ofReal ha_real).congr' ?_
  filter_upwards [ha_fin] with n han; exact ENNReal.ofReal_toReal han

private lemma tendsto_of_dominated_prefix_tsum
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (x : S) {bA bB : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞}
    (hle : ∀ j v, bA j v ≤ bB j v) (hbB_fin : ∀ j v, bB j v ≠ ⊤)
    (hB_fin : (∫⁻ ω, (∑' j, bB j (prefixProj j ω))
      ∂markovChainLaw (Measure.dirac x) P_inf) ≠ ⊤)
    (hB_tend : Tendsto
      (fun n ↦ ∫⁻ ω, (∑' j, bB j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) (P n))
      atTop (𝓝 (∫⁻ ω, (∑' j, bB j (prefixProj j ω))
        ∂markovChainLaw (Measure.dirac x) P_inf))) :
    Tendsto (fun n ↦ ∫⁻ ω, (∑' j, bA j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) (P n))
      atTop (𝓝 (∫⁻ ω, (∑' j, bA j (prefixProj j ω))
        ∂markovChainLaw (Measure.dirac x) P_inf)) :=
  tendsto_of_dominated_prefix_tsum_seq P P_inf h1 x (bA := fun _ ↦ bA) (bB := fun _ ↦ bB)
    (fun _ _ ↦ tendsto_const_nhds) (fun _ _ ↦ tendsto_const_nhds)
    (Eventually.of_forall fun _ ↦ hle) hle hbB_fin hB_fin hB_tend

/-- Convergence of mean return times and eventual positive recurrence from entrywise transition and
stationary distribution convergence toward an irreducible limit chain. -/
theorem tendsto_meanReturnTime_of_stationary_tendsto
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf] [P_inf.IsIrreducible Measure.count]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y}))) (x : S) :
    (∀ᶠ n in atTop, (P n).IsPositiveRecurrent x) ∧
      Tendsto (fun n ↦ (P n).meanReturnTime x) atTop (𝓝 (P_inf.meanReturnTime x)) := by
  classical
  have hπx_pos : 0 < π_inf {x} := hπ_inf.apply_singleton_pos_of_isIrreducible x
  have hπ_enn : Tendsto (fun n ↦ π n {x}) atTop (𝓝 (π_inf {x})) := by
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.tendsto_ofReal (h3 x)
  have hle_n : ∀ n, π n {x} * (P n).meanReturnTime x ≤ 1 := fun n ↦ by
    have hsmul := (Kernel.smul_excursionMeasure_le_of_invariant (hπ n) x) Set.univ
    rwa [smul_apply, smul_eq_mul, Kernel.excursionMeasure_univ, measure_univ] at hsmul
  have hev_pos : ∀ᶠ n in atTop, 0 < π n {x} := hπ_enn.eventually (Ioi_mem_nhds hπx_pos)
  have hev_pr : ∀ᶠ n in atTop, (P n).IsPositiveRecurrent x := hev_pos.mono fun n hn ↦ by
    rw [Kernel.isPositiveRecurrent_iff_ne_top]; intro htop
    have := hle_n n; rw [htop, ENNReal.mul_top hn.ne'] at this; exact absurd this (by simp)
  refine ⟨hev_pr, tendsto_of_le_liminf_of_limsup_le ?_ ?_⟩
  · have hmean_eq : ∀ (Q : Kernel S S) [IsMarkovKernel Q], Q.meanReturnTime x =
        ∫⁻ ω, (∑' j : ℕ, (if ∀ i : Fin (j + 1), 1 ≤ i.1 → prefixProj j ω i ≠ x then 1 else 0))
          ∂markovChainLaw (Measure.dirac x) Q := fun Q _ ↦ by
      rw [Kernel.meanReturnTime_def]; congr 1; ext ω
      rw [← firstReturnTime_apply x ω, ← tsum_lt_withTop_one (firstReturnTime x ω)]
      exact tsum_congr fun j ↦ by simp only [coe_lt_firstReturnTime_fin_iff, prefixProj_apply]
    simp_rw [hmean_eq]
    exact lintegral_tsum_le_liminf_of_prefix P P_inf h1 x
      (b := fun j v ↦ if ∀ i : Fin (j + 1), 1 ≤ i.1 → v i ≠ x then 1 else 0)
      (fun _ _ ↦ by split_ifs <;> simp)
  · rw [hπ_inf.meanReturnTime_eq_inv_apply_singleton x, ← (tendsto_inv_iff.mpr hπ_enn).limsup_eq]
    refine limsup_le_limsup (hev_pos.mono fun n _ ↦ ?_)
    exact ENNReal.le_inv_iff_mul_le.mpr (mul_comm (π n {x}) _ ▸ hle_n n)

/-- Regenerative cycle expectation identity under stationary uniqueness and `0 < π {x}`. -/
theorem tsum_invariant_mul_eq_excursion_div_meanReturnTime_of_unique
    (Q : Kernel S S) [IsMarkovKernel Q] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : Q.Invariant π) (huniq : ∀ μ : Measure S, IsProbabilityMeasure μ → Q.Invariant μ → μ = π)
    {x : S} (hx_pos : 0 < π {x}) {w : S → ℝ} (hw_nn : ∀ y, 0 ≤ w y)
    (hw_sum : Summable (fun y ↦ π.real {y} * w y)) :
    (∑' y : S, π.real {y} * w y) =
      (∫ ω, (∑ j ∈ Finset.range (firstReturnTime x ω).untopA, w (ω j))
        ∂markovChainLaw (Measure.dirac x) Q) / (Q.meanReturnTime x).toReal := by
  have hpr : Q.IsPositiveRecurrent x := by
    rw [Kernel.isPositiveRecurrent_iff_ne_top]; intro htop
    have h := (Kernel.smul_excursionMeasure_le_of_invariant hπ x) Set.univ
    rw [smul_apply, smul_eq_mul, Kernel.excursionMeasure_univ, htop,
      ENNReal.mul_top hx_pos.ne'] at h; exact absurd h (by simp)
  have hπ_eq : π = Q.excursionProbMeasure x :=
    (huniq _ hpr.isProbabilityMeasure_excursionProbMeasure hpr.invariant_excursionProbMeasure).symm
  have hae_fin : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) Q, firstReturnTime x ω ≠ ⊤ := by
    rw [eventually_iff, mem_ae_iff]; simp_rw [firstReturnTime_apply]
    exact (prob_compl_eq_one_iff
      (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton x) 1).compl).mp
      (by simpa [compl_compl] using Kernel.isRecurrent_iff.mp hpr.isRecurrent)
  have hexc_eq : ∫⁻ y, ENNReal.ofReal (w y) ∂Q.excursionMeasure x =
      ∫⁻ ω, ENNReal.ofReal (∑ j ∈ Finset.range (firstReturnTime x ω).untopA, w (ω j))
        ∂markovChainLaw (Measure.dirac x) Q := by
    rw [Kernel.lintegral_excursionMeasure Q x (f := fun y ↦ ENNReal.ofReal (w y))
      (ENNReal.measurable_ofReal.comp (measurable_of_countable w))]
    refine lintegral_congr_ae (hae_fin.mono fun ω hfin ↦ ?_); dsimp only
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    have huntop : (firstReturnTime x ω).untopA = m := by rw [← hm]; rfl
    rw [huntop, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hw_nn (ω j)]
    refine (tsum_eq_sum (s := Finset.range m) fun j hj ↦ indicator_of_notMem (fun hlt ↦ by
      rw [Set.mem_ofPred_eq, ← firstReturnTime_apply, ← hm, Nat.cast_withTop,
        WithTop.coe_lt_coe] at hlt
      simp at hj; omega) _).trans
      (Finset.sum_congr rfl fun j hj ↦ indicator_of_mem (by
        rw [Set.mem_ofPred_eq, ← firstReturnTime_apply, ← hm, Nat.cast_withTop, WithTop.coe_lt_coe]
        exact Finset.mem_range.mp hj) _)
  have hrel : ENNReal.ofReal (∑' y, π.real {y} * w y) = (Q.meanReturnTime x)⁻¹ *
      ∫⁻ ω, ENNReal.ofReal (∑ j ∈ Finset.range (firstReturnTime x ω).untopA, w (ω j))
        ∂markovChainLaw (Measure.dirac x) Q := by
    rw [← lintegral_ofReal_eq_ofReal_tsum π hw_nn hw_sum, ← hexc_eq, hπ_eq,
      Kernel.excursionProbMeasure_def, lintegral_smul_measure, smul_eq_mul]
  have hcyc_meas : Measurable (fun ω : ℕ → S ↦
      ∑ j ∈ Finset.range (firstReturnTime x ω).untopA, w (ω j)) :=
    measurable_stoppedValue_of_countable
      (u := fun (m : ℕ) (ω : ℕ → S) ↦ ∑ j ∈ Finset.range m, w (ω j))
      (τ := fun ω ↦ WithTop.some (firstReturnTime x ω).untopA)
      (fun _ ↦ Finset.measurable_sum _ fun j _ ↦
        (measurable_of_countable w).comp (measurable_pi_apply j))
      (by
        simp_rw [firstReturnTime_apply]
        exact (Measurable.of_discrete (f := fun t : WithTop ℕ ↦ WithTop.some t.untopA)).comp
          (measurable_hittingAfter_coord (measurableSet_singleton x) 1))
  have hexc_fin : (∫⁻ ω, ENNReal.ofReal (∑ j ∈ Finset.range (firstReturnTime x ω).untopA, w (ω j))
      ∂markovChainLaw (Measure.dirac x) Q) < ⊤ := by
    by_contra htop; push Not at htop; rw [top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hpr.meanReturnTime_ne_top)] at hrel
    exact ENNReal.ofReal_ne_top hrel
  have hcyc_int : Integrable (fun ω : ℕ → S ↦
      ∑ j ∈ Finset.range (firstReturnTime x ω).untopA, w (ω j))
      (markovChainLaw (Measure.dirac x) Q) :=
    ⟨hcyc_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw_nn _)).mpr hexc_fin⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hcyc_int
    (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw_nn _)] at hrel
  have htoR := congrArg ENNReal.toReal hrel
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (hw_nn _)),
    ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw_nn _),
    inv_mul_eq_div] at htoR
  exact htoR

/-- Regenerative cycle expectation identity for an irreducible Markov chain. -/
theorem tsum_invariant_mul_eq_excursion_div_meanReturnTime
    (Q : Kernel S S) [IsMarkovKernel Q] [Q.IsIrreducible Measure.count]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : Q.Invariant π) (x : S) {w : S → ℝ}
    (hw_nn : ∀ y, 0 ≤ w y) (hw_sum : Summable (fun y ↦ π.real {y} * w y)) :
    (∑' y : S, π.real {y} * w y) =
      (∫ ω, (∑ j ∈ Finset.range (firstReturnTime x ω).untopA, w (ω j))
        ∂markovChainLaw (Measure.dirac x) Q) / (Q.meanReturnTime x).toReal :=
  tsum_invariant_mul_eq_excursion_div_meanReturnTime_of_unique Q hπ
    (fun _ _ hμ ↦ hμ.eq_of_isProbabilityMeasure hπ) (hπ.apply_singleton_pos_of_isIrreducible x)
    hw_nn hw_sum

/-- Convergence of finite expected excursion rewards under weighted stationary moment convergence.
-/
theorem tendsto_excursionReward_of_weighted
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf] [P_inf.IsIrreducible Measure.count]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    {w : S → ℝ} (hw_sum : ∀ n, Summable (fun y ↦ (π n).real {y} * w y))
    (hw_sum_inf : Summable (fun y ↦ π_inf.real {y} * w y))
    (hw_conv : Tendsto (fun n ↦ ∑' y : S, (π n).real {y} * w y)
      atTop (𝓝 (∑' y : S, π_inf.real {y} * w y)))
    {C : Set S} {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr : r ∈ weightedBoundedSet w) (x : S) :
    excursionReward P_inf C α r x ≠ ⊤ ∧ Tendsto (fun n ↦ excursionReward (P n) C α r x) atTop
      (𝓝 (excursionReward P_inf C α r x)) := by
  classical
  have hw_nn : ∀ y, 0 ≤ w y :=
    fun y ↦ (abs_nonneg (r y)).trans ((mem_weightedBoundedSet_iff.mp hr).2 y)
  let bR : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞ := fun j v ↦
    if (∀ i : Fin j, v i.castSucc ∈ C) ∧ (∀ i : Fin (j + 1), 1 ≤ i.1 → v i ≠ x) then
      ENNReal.ofReal (Real.exp (-∑ i : Fin j, α (v i.castSucc)) * r (v (Fin.last j))) else 0
  let bW : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ≥0∞ := fun j v ↦
    if ∀ i : Fin (j + 1), 1 ≤ i.1 → v i ≠ x then ENNReal.ofReal (w (v (Fin.last j))) else 0
  have hb_le : ∀ j v, bR j v ≤ bW j v := fun j v ↦ by
    dsimp only [bR, bW]; split_ifs with h₁ h₂
    · refine ENNReal.ofReal_le_ofReal ?_
      have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin j) _ ↦ hα (v i.castSucc)))
      by_cases hnn : 0 ≤ r (v (Fin.last j))
      · exact (mul_le_of_le_one_left hnn hexp).trans
          ((le_abs_self _).trans ((mem_weightedBoundedSet_iff.mp hr).2 _))
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (le_of_lt (not_le.mp hnn))).trans
          (hw_nn _)
    · exact False.elim (h₂ h₁.2)
    · exact bot_le
    · exact bot_le
  have hR_eq : ∀ (Q : Kernel S S) [IsMarkovKernel Q], excursionReward Q C α r x =
      ∫⁻ ω, (∑' j : ℕ, bR j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) Q := fun Q _ ↦ by
    rw [excursionReward_apply]; congr 1; ext ω; rw [excursionPathReward_apply]
    refine tsum_congr fun j ↦ ?_
    have h₁ : (j : WithTop ℕ) ≤ firstExitTime C ω ↔ ∀ i : Fin j, ω i.1 ∈ C := by
      rw [coe_le_firstExitTime_iff]; exact ⟨fun h i ↦ h i.1 i.2, fun h k hk ↦ h ⟨k, hk⟩⟩
    dsimp only [bR]; simp only [prefixProj_apply, Fin.last, Fin.val_castSucc]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ α (ω k)) j]
    simp only [h₁, coe_lt_firstReturnTime_fin_iff]
  have hW_eq : ∀ (Q : Kernel S S) [IsMarkovKernel Q],
      (∫⁻ ω, (∑' j : ℕ, bW j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) Q) =
        ∫⁻ y, ENNReal.ofReal (w y) ∂Q.excursionMeasure x := fun Q _ ↦ by
    rw [Kernel.lintegral_excursionMeasure Q x (f := fun y ↦ ENNReal.ofReal (w y))
      (ENNReal.measurable_ofReal.comp (measurable_of_countable w))]
    congr 1; ext ω; refine tsum_congr fun j ↦ ?_
    dsimp only [bW]; simp only [prefixProj_apply, Fin.last]
    by_cases hj : (j : WithTop ℕ) < firstReturnTime x ω
    · have hj' : ∀ i : Fin (j + 1), 1 ≤ i.1 → ω i.1 ≠ x := coe_lt_firstReturnTime_fin_iff.mp hj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj' h, indicator_of_mem (by
        rw [Set.mem_ofPred_eq, ← firstReturnTime_apply]; exact hj)]
    · have hj' : ¬ ∀ i : Fin (j + 1), 1 ≤ i.1 → ω i.1 ≠ x := by
        rwa [← coe_lt_firstReturnTime_fin_iff]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj', indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, ← firstReturnTime_apply]; exact hj)]
  have hπx_pos : 0 < π_inf {x} := hπ_inf.apply_singleton_pos_of_isIrreducible x
  have hπ_enn : Tendsto (fun n ↦ π n {x}) atTop (𝓝 (π_inf {x})) := by
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.tendsto_ofReal (h3 x)
  have hW_inf_eq : ∫⁻ y, ENNReal.ofReal (w y) ∂P_inf.excursionMeasure x =
      (π_inf {x})⁻¹ * ENNReal.ofReal (∑' y, π_inf.real {y} * w y) := by
    have h1_lint := lintegral_ofReal_eq_ofReal_tsum π_inf hw_nn hw_sum_inf
    nth_rw 1 [hπ_inf.eq_excursionProbMeasure x] at h1_lint
    rw [Kernel.excursionProbMeasure_def, lintegral_smul_measure, smul_eq_mul,
      hπ_inf.meanReturnTime_eq_inv_apply_singleton x, inv_inv] at h1_lint
    rw [← h1_lint, ← mul_assoc, ENNReal.inv_mul_cancel hπx_pos.ne' (measure_ne_top _ _), one_mul]
  have hW_fin : (∫⁻ ω, (∑' j, bW j (prefixProj j ω))
      ∂markovChainLaw (Measure.dirac x) P_inf) ≠ ⊤ := by
    rw [hW_eq P_inf, hW_inf_eq]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hπx_pos.ne') ENNReal.ofReal_ne_top
  have hW_tend : Tendsto
      (fun n ↦ ∫⁻ ω, (∑' j, bW j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) (P n))
      atTop (𝓝 (∫⁻ ω, (∑' j, bW j (prefixProj j ω)) ∂markovChainLaw (Measure.dirac x) P_inf)) := by
    refine tendsto_of_le_liminf_of_limsup_le
      (lintegral_tsum_le_liminf_of_prefix P P_inf h1 x
        (b := bW) (fun _ _ ↦ by dsimp [bW]; split_ifs <;> simp)) ?_
    simp_rw [hW_eq]; rw [hW_inf_eq]
    have hupper : Tendsto (fun n ↦ (π n {x})⁻¹ * ENNReal.ofReal (∑' y, (π n).real {y} * w y))
        atTop (𝓝 ((π_inf {x})⁻¹ * ENNReal.ofReal (∑' y, π_inf.real {y} * w y))) :=
      ENNReal.Tendsto.mul (tendsto_inv_iff.mpr hπ_enn) (Or.inr ENNReal.ofReal_ne_top)
        (ENNReal.tendsto_ofReal hw_conv) (Or.inr (ENNReal.inv_ne_top.mpr hπx_pos.ne'))
    rw [← hupper.limsup_eq]; refine limsup_le_limsup ?_
    filter_upwards [hπ_enn.eventually (Ioi_mem_nhds hπx_pos)] with n hn
    have hsmul := lintegral_mono' (Kernel.smul_excursionMeasure_le_of_invariant (hπ n) x) le_rfl
      (f := fun y ↦ ENNReal.ofReal (w y))
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_ofReal_eq_ofReal_tsum (π n) hw_nn (hw_sum n)] at hsmul
    calc ∫⁻ y, ENNReal.ofReal (w y) ∂(P n).excursionMeasure x
        = (π n {x})⁻¹ * (π n {x} * ∫⁻ y, ENNReal.ofReal (w y) ∂(P n).excursionMeasure x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hn.ne' (measure_ne_top _ _), one_mul]
      _ ≤ (π n {x})⁻¹ * ENNReal.ofReal (∑' y, (π n).real {y} * w y) := by gcongr
  have hA_fin : excursionReward P_inf C α r x ≠ ⊤ := by
    refine ne_top_of_le_ne_top hW_fin ?_
    rw [hR_eq P_inf]; exact lintegral_mono fun ω ↦ tsum_le_tsum fun j ↦ hb_le j _
  refine ⟨hA_fin, ?_⟩; simp_rw [hR_eq]
  exact tendsto_of_dominated_prefix_tsum P P_inf h1 x hb_le
    (fun _ _ ↦ by dsimp [bW]; split_ifs <;> simp) hW_fin hW_tend

/-- Convergence of expected excursion discounts under transition and stationary convergence. -/
theorem tendsto_excursionDiscount
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf] [P_inf.IsIrreducible Measure.count]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    (C : Set S) {α : S → ℝ} (hα : ∀ y, 0 ≤ α y) (x : S) :
    Tendsto (fun n ↦ excursionDiscount (P n) C α x) atTop (𝓝 (excursionDiscount P_inf C α x)) := by
  classical
  let bRet : ∀ m : ℕ, (Fin (m + 1) → S) → ℝ≥0∞ := fun m v ↦
    if 1 ≤ m ∧ v (Fin.last m) = x ∧ ∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x then 1 else 0
  have hle : ∀ m v, cylExcursionDisc C α x m v ≤ bRet m v := fun m v ↦ by
    dsimp only [bRet]; exact cylExcursionDisc_le_ret_ite C hα x m v
  have hret_eq : ∀ (Q : Kernel S S) [IsMarkovKernel Q],
      (∫⁻ ω, (∑' m : ℕ, bRet m (prefixProj m ω)) ∂markovChainLaw (Measure.dirac x) Q) =
        markovChainLaw (Measure.dirac x) Q {w | firstReturnTime x w ≠ ⊤} := fun Q _ ↦ by
    have hmeas_ret : MeasurableSet {w : ℕ → S | firstReturnTime x w ≠ ⊤} := by
      simp_rw [firstReturnTime_apply]
      exact measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton x) 1
    rw [← lintegral_indicator_one hmeas_ret]; refine lintegral_congr fun ω ↦ ?_
    have hiff : ∀ m : ℕ, (1 ≤ m ∧ ω m = x ∧ ∀ i : Fin m, 1 ≤ i.1 → ω i.1 ≠ x) ↔
        firstReturnTime x ω = WithTop.some m := fun m ↦ by
      rw [firstReturnTime_eq_some_iff]
      exact ⟨fun ⟨h1, hmx, hne⟩ ↦ ⟨h1, hmx, fun k hk1 hkm ↦ hne ⟨k, hkm⟩ hk1⟩,
        fun ⟨h1, hmx, hne⟩ ↦ ⟨h1, hmx, fun i hi1 ↦ hne i.1 hi1 i.2⟩⟩
    by_cases hfin : firstReturnTime x ω ≠ ⊤
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [indicator_of_mem (show ω ∈ {w | firstReturnTime x w ≠ ⊤} from hfin), Pi.one_apply,
        tsum_eq_single m fun n hn ↦ ?_]
      · dsimp only [bRet]; simp only [prefixProj_apply, Fin.last, Fin.val_castSucc]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ((hiff m).mpr hm.symm) h
      · dsimp only [bRet]; simp only [prefixProj_apply, Fin.last, Fin.val_castSucc]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (hm.trans ((hiff n).mp h))
          (WithTop.coe_injective.ne (Ne.symm hn))
    · rw [indicator_of_notMem (show ω ∉ {w | firstReturnTime x w ≠ ⊤} from hfin), tsum_eq_zero_iff]
      intro m; dsimp only [bRet]; simp only [prefixProj_apply, Fin.last, Fin.val_castSucc]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hfin (((hiff m).mp h) ▸ WithTop.coe_ne_top))
  have hev_pr := (tendsto_meanReturnTime_of_stationary_tendsto P P_inf hπ hπ_inf h1 h3 x).1
  have hprob_inf : markovChainLaw (Measure.dirac x) P_inf {w | firstReturnTime x w ≠ ⊤} = 1 := by
    simp_rw [firstReturnTime_apply]
    exact Kernel.isRecurrent_iff.mp (hπ_inf.isPositiveRecurrent_of_isIrreducible x).isRecurrent
  have hdisc_tsum : ∀ (Q : Kernel S S) [IsMarkovKernel Q], excursionDiscount Q C α x =
      ∫⁻ ω, (∑' m : ℕ, cylExcursionDisc C α x m (prefixProj m ω))
        ∂markovChainLaw (Measure.dirac x) Q := fun Q _ ↦ by
    rw [excursionDiscount_apply]; exact lintegral_congr (excursionPathDiscount_eq_tsum_cyl C α x)
  simp_rw [hdisc_tsum]
  refine tendsto_of_dominated_prefix_tsum P P_inf h1 x hle
    (fun _ _ ↦ by dsimp [bRet]; split_ifs <;> simp)
    (by rw [hret_eq P_inf, hprob_inf]; exact ENNReal.one_ne_top) ?_
  simp_rw [hret_eq, hprob_inf]
  exact tendsto_const_nhds.congr' (hev_pr.mono fun n hn ↦ by
    simp_rw [firstReturnTime_apply]
    exact (Kernel.isRecurrent_iff.mp hn.isRecurrent).symm)

/-- Convergence of extended first transition expectations for unbounded `w`-dominated rewards under
transition, stationary, and `w`-moment convergence. -/
theorem tendsto_firstTransitionExpectation_of_weighted
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf] [P_inf.IsIrreducible Measure.count]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    {w : S → ℝ} (hw_sum : ∀ n, Summable (fun y ↦ (π n).real {y} * w y))
    (hw_sum_inf : Summable (fun y ↦ π_inf.real {y} * w y))
    (hw_conv : Tendsto (fun n ↦ ∑' y : S, (π n).real {y} * w y)
      atTop (𝓝 (∑' y : S, π_inf.real {y} * w y)))
    (C : Set S) {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ weightedBoundedSet w) (x : S) :
    Tendsto (fun n ↦ firstTransitionExpectation (P n) C α r x)
      atTop (𝓝 (firstTransitionExpectation P_inf C α r x)) := by
  by_cases hx : x ∈ C
  · obtain ⟨hA_fin, hA_tend⟩ := tendsto_excursionReward_of_weighted P P_inf hπ hπ_inf h1 h3
      hw_sum hw_sum_inf hw_conv hα hr x
    have h1B_tend : Tendsto (fun n ↦ 1 - excursionDiscount (P n) C α x)
        atTop (𝓝 (1 - excursionDiscount P_inf C α x)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds
        (tendsto_excursionDiscount P P_inf hπ hπ_inf h1 h3 C hα x) (Or.inl ENNReal.one_ne_top)
    have hinv_tend := tendsto_inv_iff.mpr h1B_tend
    rcases lt_or_eq_of_le (excursionDiscount_le_one P_inf C hα x) with hB_lt | hB_eq
    · simp_rw [firstTransitionExpectation_eq_inv_one_sub_mul _ α r hx]
      exact ENNReal.Tendsto.mul hinv_tend (Or.inr hA_fin) hA_tend
        (Or.inr (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hB_lt).ne'))
    · by_cases hA_zero : excursionReward P_inf C α r x = 0
      · have hr_zero : ∀ y : S, r y = 0 := by
          let P_x := markovChainLaw (Measure.dirac x) P_inf
          have hmeas_disc := measurable_excursionPathDiscount (S := S) C α x
          have hsub_zero : ∫⁻ ω, (1 - excursionPathDiscount C α x ω) ∂P_x = 0 := by
            rw [lintegral_sub hmeas_disc
              (by rw [← excursionDiscount_apply, hB_eq]; exact ENNReal.one_ne_top)
              (Filter.Eventually.of_forall (excursionPathDiscount_le_one hα x)),
              lintegral_one, measure_univ, ← excursionDiscount_apply, hB_eq, tsub_self]
          have hae_disc : ∀ᵐ ω ∂P_x, firstReturnTime x ω < firstExitTime C ω := by
            filter_upwards [(lintegral_eq_zero_iff (measurable_const.sub hmeas_disc)).mp hsub_zero]
              with ω hω
            have h1 : excursionPathDiscount C α x ω = 1 :=
              le_antisymm (excursionPathDiscount_le_one hα x ω) (tsub_eq_zero_iff_le.mp hω)
            by_contra hnot
            rw [excursionPathDiscount_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at h1
            exact zero_ne_one h1
          have hmeas_ind : Measurable (fun ω : ℕ → S ↦ ∑' n : ℕ,
              {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω}.indicator
                (fun ω ↦ ENNReal.ofReal (r (ω n))) ω) :=
            Measurable.tsum fun n ↦
              (ENNReal.measurable_ofReal.comp ((measurable_of_countable r).comp
                (measurable_pi_apply n))).indicator (measurableSet_Ioi.preimage
                  (measurable_hittingAfter_coord (measurableSet_singleton x) 1))
          have hexc_r : ∫⁻ y, ENNReal.ofReal (r y) ∂P_inf.excursionMeasure x = 0 := by
            rw [Kernel.lintegral_excursionMeasure P_inf x (f := fun y ↦ ENNReal.ofReal (r y))
              (ENNReal.measurable_ofReal.comp (measurable_of_countable r)),
              lintegral_eq_zero_iff hmeas_ind]
            filter_upwards [hae_disc,
              (lintegral_eq_zero_iff (measurable_excursionPathReward C α r x)).mp
                (excursionReward_apply P_inf C α r x ▸ hA_zero)]
              with ω hlt hrew
            dsimp only [Pi.zero_apply] at hrew ⊢
            rw [excursionPathReward_apply, tsum_eq_zero_iff] at hrew
            rw [tsum_eq_zero_iff]; intro j
            by_cases hj : (j : WithTop ℕ) < firstReturnTime x ω
            · rw [indicator_of_mem (by simpa [firstReturnTime_apply] using hj)]
              have hj_c : (j : WithTop ℕ) ≤ firstExitTime C ω ∧
                  (j : WithTop ℕ) < firstReturnTime x ω := ⟨(hj.trans hlt).le, hj⟩
              have hj0 := hrew j; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_c h] at hj0
              exact ENNReal.ofReal_eq_zero.mpr
                (nonpos_of_mul_nonpos_right (ENNReal.ofReal_eq_zero.mp hj0) (Real.exp_pos _))
            · exact indicator_of_notMem (by simpa [firstReturnTime_apply] using hj) _
          rw [lintegral_countable', tsum_eq_zero_iff] at hexc_r; intro y
          have hpos : 0 < P_inf.excursionMeasure x {y} :=
            (Kernel.excursionMeasure_singleton_pos_iff_reaches x y).mpr
              (Kernel.isIrreducible_count_iff_forall_reaches.mp inferInstance x y)
          rcases mul_eq_zero.mp (hexc_r y) with hr0 | hm0
          · exact le_antisymm (ENNReal.ofReal_eq_zero.mp hr0) (hr_nn y)
          · exact False.elim (hpos.ne' hm0)
        have hu_zero : ∀ (Q : Kernel S S) [IsMarkovKernel Q],
            firstTransitionExpectation Q C α r x = 0 := fun Q _ ↦ by
          rw [firstTransitionExpectation_apply]; convert lintegral_zero using 2; ext ω
          rw [firstTransitionPathReward_apply, tsum_eq_zero_iff]; intro j; simp [hr_zero (ω j)]
        simp_rw [hu_zero]; exact tendsto_const_nhds
      · simp_rw [firstTransitionExpectation_eq_inv_one_sub_mul _ α r hx]
        rw [hB_eq, tsub_self, ENNReal.inv_zero, ENNReal.top_mul hA_zero]
        have hhalf_pos : 0 < excursionReward P_inf C α r x / 2 :=
          ENNReal.div_pos hA_zero (by norm_num)
        have hhalf_lt := ENNReal.half_lt_self hA_zero hA_fin
        have hinv_top : Tendsto (fun n ↦ (1 - excursionDiscount (P n) C α x)⁻¹) atTop (𝓝 ⊤) := by
          convert hinv_tend; rw [hB_eq, tsub_self, ENNReal.inv_zero]
        have htop_half : Tendsto (fun n ↦ (1 - excursionDiscount (P n) C α x)⁻¹ *
            (excursionReward P_inf C α r x / 2)) atTop (𝓝 ⊤) := by
          rw [← ENNReal.top_mul hhalf_pos.ne']
          exact ENNReal.Tendsto.mul_const hinv_top (Or.inr (ne_top_of_lt hhalf_lt))
        refine tendsto_nhds_top_mono htop_half ?_
        filter_upwards [hA_tend.eventually (Ioi_mem_nhds hhalf_lt)] with n hn
        exact mul_le_mul_right hn.le _
  · simp_rw [firstTransitionExpectation_of_notMem _ α r hx]; exact tendsto_const_nhds

/-- Real-valued convergence corollary for finite `firstTransitionExpectation` under `w`-moment
convergence. -/
theorem tendsto_firstTransitionExpectation_toReal_of_weighted
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf] [P_inf.IsIrreducible Measure.count]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    {w : S → ℝ} (hw_sum : ∀ n, Summable (fun y ↦ (π n).real {y} * w y))
    (hw_sum_inf : Summable (fun y ↦ π_inf.real {y} * w y))
    (hw_conv : Tendsto (fun n ↦ ∑' y : S, (π n).real {y} * w y)
      atTop (𝓝 (∑' y : S, π_inf.real {y} * w y)))
    (C : Set S) {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ weightedBoundedSet w) {x : S}
    (hfin : firstTransitionExpectation P_inf C α r x ≠ ⊤) :
    Tendsto (fun n ↦ (firstTransitionExpectation (P n) C α r x).toReal)
      atTop (𝓝 (firstTransitionExpectation P_inf C α r x).toReal) :=
  (ENNReal.tendsto_toReal hfin).comp (tendsto_firstTransitionExpectation_of_weighted P P_inf hπ
    hπ_inf h1 h3 hw_sum hw_sum_inf hw_conv C hα hr_nn hr x)

/-- Universal convergence of extended first transition expectations for `r ∈ unitBoundedSet`. -/
theorem tendsto_firstTransitionExpectation_of_unitBounded
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf] [P_inf.IsIrreducible Measure.count]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    (C : Set S) {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ unitBoundedSet) (x : S) :
    Tendsto (fun n ↦ firstTransitionExpectation (P n) C α r x)
      atTop (𝓝 (firstTransitionExpectation P_inf C α r x)) := by
  have htsum_one : ∀ (μ : Measure S) [IsProbabilityMeasure μ],
      Summable (fun y : S ↦ μ.real {y} * 1) ∧ (∑' y : S, μ.real {y} * 1) = 1 := fun μ _ ↦ by
    simp only [mul_one]
    have h := ENNReal.tsum_toReal_eq (f := fun y : S ↦ μ {y}) (fun _ ↦ measure_ne_top _ _)
    have hsum_enn : (∑' y : S, μ {y}) = 1 := by
      simpa using (lintegral_countable' (f := fun _ : S ↦ (1 : ℝ≥0∞)) (μ := μ)).symm.trans (by simp)
    exact ⟨ENNReal.summable_toReal (by rw [hsum_enn]; exact ENNReal.one_ne_top),
      by simp [Measure.real, ← h, hsum_enn]⟩
  rw [unitBoundedSet_def] at hr
  exact tendsto_firstTransitionExpectation_of_weighted P P_inf hπ hπ_inf h1 h3
    (fun n ↦ (htsum_one (π n)).1) (htsum_one π_inf).1
    (by simp_rw [(htsum_one _).2]; exact tendsto_const_nhds) C hα hr_nn hr x

/-- Real-valued convergence corollary for finite `firstTransitionExpectation` with
`r ∈ unitBoundedSet`. -/
theorem tendsto_firstTransitionExpectation_toReal_of_unitBounded
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf] [P_inf.IsIrreducible Measure.count]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (h3 : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    (C : Set S) {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ unitBoundedSet) {x : S}
    (hfin : firstTransitionExpectation P_inf C α r x ≠ ⊤) :
    Tendsto (fun n ↦ (firstTransitionExpectation (P n) C α r x).toReal)
      atTop (𝓝 (firstTransitionExpectation P_inf C α r x).toReal) :=
  (ENNReal.tendsto_toReal hfin).comp (tendsto_firstTransitionExpectation_of_unitBounded P P_inf
    hπ hπ_inf h1 h3 C hα hr_nn hr x)

private lemma tendsto_resetKernel_real (z y : ℕ) :
    Tendsto (fun n ↦ (resetKernel n z).real {y}) atTop (𝓝 ((limitResetKernel z).real {y})) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop z).mono fun _ hn ↦ by
    simp [Measure.real, resetKernel_apply_singleton, limitResetKernel_apply_singleton,
      resetStepPMF_of_lt hn])

private lemma limitGeom_real_eq (y : ℕ) :
    limitGeomPMF.toMeasure.real {y} = (1 / 2 : ℝ) ^ (y + 1) := by
  simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    limitGeomPMF_apply]

private lemma truncGeom_real_eq_of_le {n y : ℕ} (hy : y ≤ n) :
    (truncGeomPMF n).toMeasure.real {y} = (1 / 2 : ℝ) ^ (y + 1) / (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
  have hsub_lt : (1 / 2 : ℝ≥0∞) ^ (n + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    truncGeomPMF_apply_of_le hy, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hsub_lt.le ENNReal.one_ne_top, ENNReal.toReal_pow]
  norm_num

private lemma tendsto_truncGeom_real (y : ℕ) :
    Tendsto (fun n ↦ (truncGeomPMF n).toMeasure.real {y})
      atTop (𝓝 (limitGeomPMF.toMeasure.real {y})) := by
  rw [limitGeom_real_eq]
  have hpow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (y + 1) / (1 - (1 / 2 : ℝ) ^ (n + 1)))
      atTop (𝓝 ((1 / 2 : ℝ) ^ (y + 1) / (1 - 0))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0) (by norm_num)
  rw [sub_zero, div_one] at htend
  exact htend.congr' ((eventually_ge_atTop y).mono fun _ hn ↦ (truncGeom_real_eq_of_le hn).symm)

/-- Convergence of bounded-reward first transition expectations for the catastrophic-reset
truncation sequence `resetKernel n → limitResetKernel` on `ℕ`. -/
theorem tendsto_firstTransitionExpectation_resetKernel_of_unitBounded
    (C : Set ℕ) {α r : ℕ → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ unitBoundedSet) (x : ℕ) :
    Tendsto (fun n ↦ firstTransitionExpectation (resetKernel n) C α r x)
      atTop (𝓝 (firstTransitionExpectation limitResetKernel C α r x)) :=
  tendsto_firstTransitionExpectation_of_unitBounded resetKernel limitResetKernel
    invariant_resetKernel_truncGeom invariant_limitResetKernel_limitGeom
    tendsto_resetKernel_real tendsto_truncGeom_real C hα hr_nn hr x

private lemma summable_and_tendsto_truncGeom_linear :
    (∀ n : ℕ, Summable fun y : ℕ ↦ (truncGeomPMF n).toMeasure.real {y} * ((y : ℝ) + 1)) ∧
      Summable (fun y : ℕ ↦ limitGeomPMF.toMeasure.real {y} * ((y : ℝ) + 1)) ∧
      Tendsto (fun n ↦ ∑' y : ℕ, (truncGeomPMF n).toMeasure.real {y} * ((y : ℝ) + 1))
        atTop (𝓝 (∑' y : ℕ, limitGeomPMF.toMeasure.real {y} * ((y : ℝ) + 1))) := by
  have hgt : ∀ {n y : ℕ}, n < y → (truncGeomPMF n).toMeasure.real {y} = 0 := fun {n y} hy ↦ by
    simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      truncGeomPMF_apply_of_gt hy]
  have hsum_n : ∀ n : ℕ, Summable fun y : ℕ ↦
      (truncGeomPMF n).toMeasure.real {y} * ((y : ℝ) + 1) :=
    fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun y hy ↦ by
      rw [hgt (by simp only [Finset.mem_range, not_lt] at hy; omega), zero_mul]
  have hsum_inf : Summable fun y : ℕ ↦ limitGeomPMF.toMeasure.real {y} * ((y : ℝ) + 1) := by
    simp_rw [limitGeom_real_eq]
    refine ((summable_choose_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) 1
      (by norm_num)).mul_right (1 / 2 : ℝ)).congr fun y ↦ ?_
    rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, pow_succ]; ring
  refine ⟨hsum_n, hsum_inf, ?_⟩
  have hrew : ∀ n : ℕ, (∑' y : ℕ, (truncGeomPMF n).toMeasure.real {y} * ((y : ℝ) + 1)) =
      (∑ y ∈ Finset.range (n + 1), limitGeomPMF.toMeasure.real {y} * ((y : ℝ) + 1)) *
        (1 - (1 / 2 : ℝ) ^ (n + 1))⁻¹ := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun y hy ↦ by
      rw [hgt (by simp only [Finset.mem_range, not_lt] at hy; omega), zero_mul],
      ← div_eq_mul_inv, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [truncGeom_real_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)), limitGeom_real_eq]
    ring
  simp_rw [hrew]
  have hpow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun n : ℕ ↦ (1 - (1 / 2 : ℝ) ^ (n + 1))⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).inv₀ (by norm_num)
  simpa only [sub_zero, inv_one, mul_one, Function.comp_def] using
    (hsum_inf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).mul hden

/-- Convergence of unbounded linear-reward (`r y = y + 1`) first transition expectations for
`resetKernel n → limitResetKernel` on `ℕ`. -/
theorem tendsto_firstTransitionExpectation_resetKernel_linear
    (C : Set ℕ) {α : ℕ → ℝ} (hα : ∀ y, 0 ≤ α y) (x : ℕ) :
    Tendsto (fun n ↦ firstTransitionExpectation (resetKernel n) C α (fun y : ℕ ↦ (y : ℝ) + 1) x)
      atTop (𝓝 (firstTransitionExpectation limitResetKernel C α (fun y : ℕ ↦ (y : ℝ) + 1) x)) := by
  obtain ⟨hs_n, hs_inf, hconv⟩ := summable_and_tendsto_truncGeom_linear
  exact tendsto_firstTransitionExpectation_of_weighted resetKernel limitResetKernel
    invariant_resetKernel_truncGeom invariant_limitResetKernel_limitGeom
    tendsto_resetKernel_real tendsto_truncGeom_real hs_n hs_inf hconv C hα (fun _ ↦ by positivity)
    (mem_weightedBoundedSet_iff.mpr ⟨measurable_of_countable _,
      fun y ↦ by rw [abs_of_nonneg (by positivity)]⟩) x

/-- Finite real-valued infinite-horizon discounted linear-reward convergence for
`resetKernel n → limitResetKernel` on `ℕ` at constant positive discount rate `0 < α₀`. -/
theorem tendsto_firstTransitionExpectation_toReal_resetKernel_linear_univ
    {α₀ : ℝ} (hα₀ : 0 < α₀) (x : ℕ) :
    firstTransitionExpectation limitResetKernel Set.univ (fun _ ↦ α₀)
        (fun y : ℕ ↦ (y : ℝ) + 1) x ≠ ⊤ ∧
      Tendsto (fun n ↦ (firstTransitionExpectation (resetKernel n) Set.univ (fun _ ↦ α₀)
        (fun y : ℕ ↦ (y : ℝ) + 1) x).toReal)
        atTop (𝓝 (firstTransitionExpectation limitResetKernel Set.univ (fun _ ↦ α₀)
          (fun y : ℕ ↦ (y : ℝ) + 1) x).toReal) := by
  obtain ⟨hs_n, hs_inf, hconv⟩ := summable_and_tendsto_truncGeom_linear
  have hA_fin := (tendsto_excursionReward_of_weighted resetKernel limitResetKernel
    invariant_resetKernel_truncGeom invariant_limitResetKernel_limitGeom
    tendsto_resetKernel_real tendsto_truncGeom_real hs_n hs_inf hconv (C := Set.univ)
    (r := fun y : ℕ ↦ (y : ℝ) + 1) (fun _ ↦ hα₀.le)
    (mem_weightedBoundedSet_iff.mpr ⟨measurable_of_countable _,
      fun y ↦ by rw [abs_of_nonneg (by positivity)]⟩) x).1
  have hB_lt : excursionDiscount limitResetKernel Set.univ (fun _ ↦ α₀) x < 1 := by
    have hle : excursionDiscount limitResetKernel Set.univ (fun _ ↦ α₀) x ≤
        ENNReal.ofReal (Real.exp (-α₀)) := by
      rw [excursionDiscount_apply]
      refine (lintegral_mono fun ω ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
      rw [excursionPathDiscount_apply]; split_ifs with hlt
      · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        have hm1 : 1 ≤ m := (firstReturnTime_eq_some_iff.mp hm.symm).1
        have huntop : (firstReturnTime x ω).untopA = m := by rw [← hm]; rfl
        rw [huntop]; refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hm_cast : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1; nlinarith
      · exact bot_le
    exact hle.trans_lt (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα₀)))
  have hfin : firstTransitionExpectation limitResetKernel Set.univ (fun _ ↦ α₀)
      (fun y : ℕ ↦ (y : ℝ) + 1) x ≠ ⊤ := by
    rw [firstTransitionExpectation_eq_inv_one_sub_mul _ _ _ (mem_univ x)]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hB_lt).ne') hA_fin
  exact ⟨hfin, (ENNReal.tendsto_toReal hfin).comp
    (tendsto_firstTransitionExpectation_resetKernel_linear Set.univ (fun _ ↦ hα₀.le) x)⟩

end ConvergenceAndBenchmark
end Papers.arxiv_2505_03168
