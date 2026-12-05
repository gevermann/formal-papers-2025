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

public import Papers.arxiv_2512_24128.ParametricBootstrapCdf

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Parametric Bootstrap Resampling and Unconditional Validity (`arXiv:2512.24128v1`, Subsection 2.3)

Formalizes the full two-stage conditional `Zeta(zetaMLE)` parametric bootstrap procedure and its
unconditional asymptotic validity (`\label{subsec:Boot}`,
`main.tex`, lines 615–672) of Bruno Ebner and Daniel Hlubinka,
*A goodness-of-fit test for the Zeta distribution with unknown parameter* (`arXiv:2512.24128v1`),
under standard Lean axioms:

* **Conditional & two-stage parametric bootstrap resampling measures (`main.tex:621–626`)**:
  `Papers.arxiv_2512_24128.bootstrapResampleMeasure` (`Zeta(s)^{\otimes (b × n)}`),
  `Papers.arxiv_2512_24128.bootstrapTestStats` (`T_{n,1}^*, ..., T_{n,b}^*`),
  `Papers.arxiv_2512_24128.bootstrapSampleKernel`,
  `Papers.arxiv_2512_24128.twoStageBootstrapMeasure`, and conditional Kolmogorov–Smirnov
  concentration `Papers.arxiv_2512_24128.measureReal_bootstrapResampleMeasure_sSup_ge_le`.
* **Unconditional bootstrap uniform CDF & quantile convergence (`main.tex:651–657`)**:
  `Papers.arxiv_2512_24128.tendsto_twoStageBootstrapMeasure_sSup_nullTestStatCdf` and
  `Papers.arxiv_2512_24128.tendsto_twoStageBootstrapMeasure_bootstrapQuantile`.
* **Unconditional asymptotic significance level `α` under `H_0` (`main.tex:659–662`)**:
  `Papers.arxiv_2512_24128.tendsto_twoStageBootstrapMeasure_rejection_null_triangular`,
  `Papers.arxiv_2512_24128.tendsto_integral_bootstrapResampleMeasure_rejection_null_triangular`,
  and `Papers.arxiv_2512_24128.tendsto_bootstrap_rejection_null` (covering `(n, b) → (∞, ∞)`,
  joint `b_n → ∞`, and iterated `\lim_{n \to \infty} \lim_{b \to \infty}`).
* **Unconditional omnibus power consistency `1` under fixed alternatives (`main.tex:664–668`)**:
  `tendsto_twoStageBootstrapMeasure_rejection_alternative_of_consistencyLimit_pos`,
  `tendsto_integral_bootstrapResampleMeasure_rejection_alternative_of_consistencyLimit_pos`,
  and `tendsto_bootstrap_rejection_alternative`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### 1. Parametric Bootstrap Resampling Law and Conditional KS Concentration -/

section BootstrapResampling

/-- Conditional parametric bootstrap resampling measure on `Fin b → Fin n → ℕ`, representing `b`
independent bootstrap samples `X_{i,1}^*, ..., X_{i,n}^* ~ Zeta(s)` (`main.tex:621–623`). -/
def bootstrapResampleMeasure (n b : ℕ) (s : ℝ) : Measure (Fin b → Fin n → ℕ) :=
  Measure.pi fun _ : Fin b ↦ Measure.pi fun _ : Fin n ↦ zipfMeasure s

/-- Definitional formula for `bootstrapResampleMeasure`. -/
theorem bootstrapResampleMeasure_def (n b : ℕ) (s : ℝ) :
    bootstrapResampleMeasure n b s =
      Measure.pi fun _ : Fin b ↦ Measure.pi fun _ : Fin n ↦ zipfMeasure s := rfl

/-- For `s > 1`, `bootstrapResampleMeasure n b s` is a probability measure. -/
theorem isProbabilityMeasure_bootstrapResampleMeasure {n b : ℕ} {s : ℝ} (hs : 1 < s) :
    IsProbabilityMeasure (bootstrapResampleMeasure n b s) := by
  have := isProbabilityMeasure_zipfMeasure hs
  rw [bootstrapResampleMeasure_def]
  infer_instance

/-- When `s ≤ 1`, `n ≥ 1`, and `b ≥ 1`, `bootstrapResampleMeasure n b s` vanishes
(`zipfMeasure s = 0`). -/
theorem bootstrapResampleMeasure_of_le_one {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    {s : ℝ} (hs : s ≤ 1) : bootstrapResampleMeasure n b s = 0 := by
  have hinner : (Measure.pi fun _ : Fin n ↦ zipfMeasure s) = 0 := by
    simp_rw [zipfMeasure_of_le_one hs]
    ext S _
    refine le_antisymm ((measure_mono (Set.subset_univ S)).trans_eq ?_) bot_le
    rw [show (Set.univ : Set (Fin n → ℕ)) = Set.pi Set.univ (fun _ ↦ Set.univ) by ext; simp,
      Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp)
  rw [bootstrapResampleMeasure_def, hinner]
  ext S _
  refine le_antisymm ((measure_mono (Set.subset_univ S)).trans_eq ?_) bot_le
  rw [show (Set.univ : Set (Fin b → Fin n → ℕ)) = Set.pi Set.univ (fun _ ↦ Set.univ) by ext; simp,
    Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hb⟩) (by simp)

/-- Vector of `b` parametric bootstrap test statistics
`T_{n, i}^* = T_n(X_{i,1}^*, ..., X_{i,n}^*)` with re-estimated MLE `zetaMLE n (Xstar i)` on each
bootstrap sample (`main.tex:625`). -/
def bootstrapTestStats (w : ℝ → ℝ) (n b : ℕ) (Xstar : Fin b → Fin n → ℕ) : Fin b → ℝ :=
  fun i ↦ testStatistic w n (zetaMLE n (Xstar i)) (Xstar i)

/-- Definitional formula for `bootstrapTestStats`. -/
theorem bootstrapTestStats_def (w : ℝ → ℝ) (n b : ℕ) (Xstar : Fin b → Fin n → ℕ) :
    bootstrapTestStats w n b Xstar =
      fun i ↦ testStatistic w n (zetaMLE n (Xstar i)) (Xstar i) := rfl

/-- Conditional Markov probability kernel for parametric bootstrap resampling given an observed
sample `x : Fin n → ℕ`: draws `X^* ~ Zeta(zetaMLE n x)^{\otimes (b × n)}` whenever
`1 < zetaMLE n x` (every non-degenerate sample with at least one observation `≥ 2`), and falls back
to the constant sample `1` on the degenerate all-ones event `zetaMLE n x ≤ 1`. -/
def bootstrapSampleKernel (n b : ℕ) (x : Fin n → ℕ) : Measure (Fin b → Fin n → ℕ) :=
  if 1 < zetaMLE n x then bootstrapResampleMeasure n b (zetaMLE n x)
  else Measure.dirac fun _ _ ↦ 1

/-- Definitional formula for `bootstrapSampleKernel`. -/
theorem bootstrapSampleKernel_def (n b : ℕ) (x : Fin n → ℕ) :
    bootstrapSampleKernel n b x =
      if 1 < zetaMLE n x then bootstrapResampleMeasure n b (zetaMLE n x)
      else Measure.dirac fun _ _ ↦ 1 := rfl

/-- Whenever `1 < zetaMLE n x`, `bootstrapSampleKernel n b x` coincides with
`bootstrapResampleMeasure n b (zetaMLE n x)`. -/
theorem bootstrapSampleKernel_of_one_lt {n b : ℕ} {x : Fin n → ℕ} (hx : 1 < zetaMLE n x) :
    bootstrapSampleKernel n b x = bootstrapResampleMeasure n b (zetaMLE n x) := by
  simp [bootstrapSampleKernel_def, hx]

instance instIsProbabilityMeasureBootstrapSampleKernel (n b : ℕ) (x : Fin n → ℕ) :
    IsProbabilityMeasure (bootstrapSampleKernel n b x) := by
  rw [bootstrapSampleKernel_def]
  split_ifs with hx
  · exact isProbabilityMeasure_bootstrapResampleMeasure hx
  · infer_instance

/-- Joint two-stage sample-and-bootstrap probability measure on
`(Fin n → ℕ) × (Fin b → Fin n → ℕ)` induced by an observed sample law `Q : Measure (Fin n → ℕ)` and
conditional `Zeta(zetaMLE)` bootstrap resampling. -/
def twoStageBootstrapMeasure (n b : ℕ) (Q : Measure (Fin n → ℕ)) :
    Measure ((Fin n → ℕ) × (Fin b → Fin n → ℕ)) :=
  Q.bind fun x ↦ (bootstrapSampleKernel n b x).map (Prod.mk x)

/-- Definitional formula for `twoStageBootstrapMeasure`. -/
theorem twoStageBootstrapMeasure_def (n b : ℕ) (Q : Measure (Fin n → ℕ)) :
    twoStageBootstrapMeasure n b Q =
      Q.bind fun x ↦ (bootstrapSampleKernel n b x).map (Prod.mk x) := rfl

/-- Exact disintegration of `twoStageBootstrapMeasure` on events in
`(Fin n → ℕ) × (Fin b → Fin n → ℕ)`. -/
theorem twoStageBootstrapMeasure_apply (n b : ℕ) (Q : Measure (Fin n → ℕ))
    (E : Set ((Fin n → ℕ) × (Fin b → Fin n → ℕ))) :
    twoStageBootstrapMeasure n b Q E =
      ∫⁻ x, bootstrapSampleKernel n b x {Xstar | (x, Xstar) ∈ E} ∂Q := by
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  rw [twoStageBootstrapMeasure_def,
    Measure.bind_apply hE (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) hE]
  rfl

instance instIsProbabilityMeasureTwoStageBootstrapMeasure (n b : ℕ) (Q : Measure (Fin n → ℕ))
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (twoStageBootstrapMeasure n b Q) :=
  ⟨by rw [twoStageBootstrapMeasure_apply]; simp⟩

/-- Real-valued disintegration formula for `twoStageBootstrapMeasure`. -/
theorem twoStageBootstrapMeasure_real_apply (n b : ℕ) (Q : Measure (Fin n → ℕ))
    [IsFiniteMeasure Q] (E : Set ((Fin n → ℕ) × (Fin b → Fin n → ℕ))) :
    (twoStageBootstrapMeasure n b Q).real E =
      ∫ x, (bootstrapSampleKernel n b x).real {Xstar | (x, Xstar) ∈ E} ∂Q := by
  have hf_int : Integrable (fun x : Fin n → ℕ ↦
      (bootstrapSampleKernel n b x).real {Xstar | (x, Xstar) ∈ E}) Q :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    hf_int.aestronglyMeasurable, Measure.real, twoStageBootstrapMeasure_apply]
  congr 1
  exact lintegral_congr fun x ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- First-marginal preservation: projecting `twoStageBootstrapMeasure n b Q` onto the observed
sample coordinate recovers `Q`. -/
theorem hasLaw_fst_twoStageBootstrapMeasure (n b : ℕ) (Q : Measure (Fin n → ℕ)) :
    HasLaw Prod.fst Q (twoStageBootstrapMeasure n b Q) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    ext S hS
    rw [Measure.map_apply measurable_fst hS, twoStageBootstrapMeasure_apply]
    have hker (x : Fin n → ℕ) :
        bootstrapSampleKernel n b x {Xstar | (x, Xstar) ∈ Prod.fst ⁻¹' S} =
          S.indicator 1 x := by
      by_cases hx : x ∈ S <;> simp [hx]
    simp_rw [hker]
    exact lintegral_indicator_one hS

/-- **Uniform conditional bootstrap Glivenko–Cantelli bound**: for every `s > 1`, `n : ℕ`,
`b ≥ 1`, and `ε > 0`, the conditional `Zeta(s)^{\otimes (b × n)}`-probability that
`sup_{t ∈ ℝ} |H_{n, b}^*(t) - H_{n, s}(t)| ≥ ε` is bounded by
`2 * (⌊2/ε⌋ + 2) / (b * ε^2)`, uniformly in both `n` and `s > 1`. -/
theorem measureReal_bootstrapResampleMeasure_sSup_ge_le
    (w : ℝ → ℝ) (n : ℕ) {s : ℝ} (hs : 1 < s) {b : ℕ} [NeZero b] {ε : ℝ} (hε : 0 < ε) :
    (bootstrapResampleMeasure n b s).real
      {Xstar | ε ≤ sSup (Set.range fun t : ℝ ↦
        |bootstrapEmpiricalCdf b (bootstrapTestStats w n b Xstar) t -
          nullTestStatCdf w n s t|)} ≤
      (2 * (Nat.floor (2 / ε) + 2 : ℕ) : ℝ) / ((b : ℝ) * ε ^ 2) := by
  have := isProbabilityMeasure_zipfMeasure hs
  let μn : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ zipfMeasure s
  let τ : (Fin n → ℕ) → ℝ := fun y ↦ testStatistic w n (zetaMLE n y) y
  have hτ : Measurable τ := measurable_of_countable τ
  let Qs : Measure ℝ := μn.map τ
  have : IsProbabilityMeasure Qs :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mpr inferInstance
  have hcdf_Qs (t : ℝ) : cdf Qs t = nullTestStatCdf w n s t := by
    rw [Measure.cdf_map μn τ hτ.aemeasurable t, nullTestStatCdf_def, Measure.real]
    rfl
  have hks_eq (Xstar : Fin b → Fin n → ℕ) :
      sSup (Set.range fun t : ℝ ↦
        |bootstrapEmpiricalCdf b (bootstrapTestStats w n b Xstar) t -
          nullTestStatCdf w n s t|) =
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (bootstrapTestStats w n b Xstar) :
          Measure ℝ) Qs := by
    rw [kolmogorovSmirnovDist_def]
    congr 1; ext v; simp only [Set.mem_range]
    refine exists_congr fun t ↦ ?_
    rw [bootstrapEmpiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_def, hcdf_Qs]
  have hmp : MeasurePreserving (bootstrapTestStats w n b)
      (bootstrapResampleMeasure n b s) (Measure.pi fun _ : Fin b ↦ Qs) := by
    rw [bootstrapResampleMeasure_def]
    exact MeasureTheory.measurePreserving_pi (fun _ : Fin b ↦ μn) (fun _ : Fin b ↦ Qs)
      fun _ ↦ ⟨hτ, rfl⟩
  have hpre : {Xstar | ε ≤ sSup (Set.range fun t : ℝ ↦
        |bootstrapEmpiricalCdf b (bootstrapTestStats w n b Xstar) t -
          nullTestStatCdf w n s t|)} =
      (bootstrapTestStats w n b) ⁻¹' {y : Fin b → ℝ | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) Qs} := by
    ext Xstar; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hks_eq]
  have hmeas_ks : MeasurableSet {y : Fin b → ℝ | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) Qs} :=
    measurableSet_le measurable_const
      (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Qs)
  rw [hpre, hmp.measureReal_preimage hmeas_ks.nullMeasurableSet]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le Qs hε

end BootstrapResampling

/-! ### 2. Inner `b → ∞` Limit Existence and Abstract Filter Quantile/Slutsky Engine -/

section InnerLimitAndEngine

private lemma exists_tendsto_bootstrapResampleMeasure_rejection (w : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (s t : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      (bootstrapResampleMeasure n b s).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α < t})
      atTop (𝓝 L) := by
  by_cases hs : 1 < s
  · have := isProbabilityMeasure_zipfMeasure hs
    let μn : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ zipfMeasure s
    let E : Set (Fin n → ℕ) := {y | testStatistic w n (zetaMLE n y) y < t}
    obtain ⟨L, hL⟩ := exists_tendsto_measureReal_bernoulli_ge μn (Set.to_countable E).measurableSet
      (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with b hb
    rw [bootstrapResampleMeasure_def]
    congr 1; ext Xstar; simp only [Set.mem_ofPred_eq]
    rw [bootstrapQuantile_lt_iff hb (bootstrapTestStats w n b Xstar) hα0 hα1 t]
    have hsum_eq : (∑ i : Fin b, E.indicator (1 : (Fin n → ℕ) → ℝ) (Xstar i)) =
        ∑ i : Fin b, if bootstrapTestStats w n b Xstar i < t then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : testStatistic w n (zetaMLE n (Xstar i)) (Xstar i) < t
        · have hmem : Xstar i ∈ E := h
          have hstat : bootstrapTestStats w n b Xstar i < t := h
          rw [Set.indicator_of_mem hmem, Pi.one_apply]
          simp [hstat]
        · have hmem : Xstar i ∉ E := h
          have hstat : ¬ bootstrapTestStats w n b Xstar i < t := h
          rw [Set.indicator_of_notMem hmem]
          simp [hstat]
    rw [hsum_eq]
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with b hb
    simp [bootstrapResampleMeasure_of_le_one hn hb (not_lt.mp hs)]

private lemma exists_tendsto_twoStageBootstrapMeasure_rejection (w : ℝ → ℝ) (n : ℕ)
    (Q : Measure (Fin n → ℕ)) [IsProbabilityMeasure Q] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      (twoStageBootstrapMeasure n b Q).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1})
      atTop (𝓝 L) := by
  have hpt (x : Fin n → ℕ) : ∃ Lx : ℝ, Tendsto (fun b : ℕ ↦
      (bootstrapSampleKernel n b x).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n x) x}) atTop (𝓝 Lx) := by
    simp_rw [bootstrapSampleKernel_def]
    by_cases hx : 1 < zetaMLE n x
    · simp only [hx, ↓reduceIte]
      have hn : 1 ≤ n := by
        by_contra! hn0
        interval_cases n
        simp [zetaMLE_def] at hx
        linarith
      exact exists_tendsto_bootstrapResampleMeasure_rejection w n hn (zetaMLE n x)
        (testStatistic w n (zetaMLE n x) x) hα0 hα1
    · simp only [hx, ↓reduceIte]
      let c : ℝ := if testStatistic w n (zetaMLE n fun _ ↦ 1) (fun _ ↦ 1) <
          testStatistic w n (zetaMLE n x) x then 1 else 0
      refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop 1] with b hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      have hiff : bootstrapQuantile b (bootstrapTestStats w n b fun _ _ ↦ 1) α <
          testStatistic w n (zetaMLE n x) x ↔
          testStatistic w n (zetaMLE n fun _ ↦ 1) (fun _ ↦ 1) <
            testStatistic w n (zetaMLE n x) x := by
        rw [bootstrapQuantile_lt_iff hb _ hα0 hα1]
        simp only [bootstrapTestStats_def]
        by_cases hlt : testStatistic w n (zetaMLE n fun _ ↦ 1) (fun _ ↦ 1) <
            testStatistic w n (zetaMLE n x) x
        · simp [hlt, inv_mul_cancel₀ hb_pos.ne', hα0.le]
        · simp [hlt, not_le.mpr (sub_pos.mpr hα1)]
      rw [Measure.real, Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
      by_cases hlt : testStatistic w n (zetaMLE n fun _ ↦ 1) (fun _ ↦ 1) <
          testStatistic w n (zetaMLE n x) x
      · have hmem : (fun _ _ ↦ 1) ∈ {Xstar : Fin b → Fin n → ℕ |
            bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
              testStatistic w n (zetaMLE n x) x} := hiff.mpr hlt
        simp [c, hlt, Set.indicator_of_mem hmem]
      · have hmem : (fun _ _ ↦ 1) ∉ {Xstar : Fin b → Fin n → ℕ |
            bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
              testStatistic w n (zetaMLE n x) x} := fun hm ↦ hlt (hiff.mp hm)
        simp [c, hlt, Set.indicator_of_notMem hmem]
  let g : (Fin n → ℕ) → ℝ := fun x ↦ Classical.choose (hpt x)
  refine ⟨∫ x, g x ∂Q, ?_⟩
  simp_rw [twoStageBootstrapMeasure_real_apply]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    (integrable_const 1)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    (Eventually.of_forall fun x ↦ Classical.choose_spec (hpt x))

private lemma tendsto_limUnder_of_tendsto_prod {f : ℕ → ℕ → ℝ} {target : ℝ}
    (hprod : Tendsto (fun p : ℕ × ℕ ↦ f p.1 p.2) (atTop ×ˢ atTop) (𝓝 target))
    (hex : ∀ n : ℕ, ∃ L : ℝ, Tendsto (f n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ limUnder atTop (f n)) atTop (𝓝 target) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := hprod.eventually (Metric.ball_mem_nhds target (half_pos hε))
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpa
  obtain ⟨B, hB⟩ := eventually_atTop.mp hpb
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨L, hL⟩ := hex n
  rw [hL.limUnder_eq, Real.dist_eq]
  have hle : |L - target| ≤ ε / 2 :=
    le_of_tendsto (hL.sub_const target).abs
      ((eventually_ge_atTop B).mono fun b hb ↦ by
        simpa only [Real.dist_eq] using (hpab (hN n hn) (hB b hb)).le)
  exact hle.trans_lt (half_lt_self hε)

private lemma tendsto_prob_bootstrapQuantile_and_rejection_aux
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s₀ : ℝ} (hs₀ : 1 < s₀) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {b : ι → ℕ} (hb_pos : ∀ᶠ i in l, 1 ≤ b i)
    {Tstar : (i : ι) → Ω i → Fin (b i) → ℝ}
    (hboot_unif : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ (P i).real {ω | δ ≤ sSup (Set.range fun t : ℝ ↦
      |bootstrapEmpiricalCdf (b i) (Tstar i ω) t - limitNullNormSqCdf w hw_int s₀ t|)})
      l (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |bootstrapQuantile (b i) (Tstar i ω) α -
        genInvCdf (limitNullNormSqCdf w hw_int s₀) (1 - α)|}) l (𝓝 0)) ∧
    (∀ (T_stat : (i : ι) → Ω i → ℝ),
      (∀ i, AEMeasurable (T_stat i) (P i)) →
      (∀ i, AEMeasurable (fun ω ↦ bootstrapQuantile (b i) (Tstar i ω) α) (P i)) →
      TendstoInDistribution T_stat l
        (fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2)
        P (hilbertGaussian 0 (limitNullCovOperator w hw_int s₀)) →
      Tendsto (fun i ↦ (P i).real {ω | bootstrapQuantile (b i) (Tstar i ω) α < T_stat i ω})
        l (𝓝 α)) ∧
    (∀ (T_stat : (i : ι) → Ω i → ℝ),
      (∀ i, AEMeasurable (T_stat i) (P i)) →
      (∀ i, AEMeasurable (fun ω ↦ bootstrapQuantile (b i) (Tstar i ω) α) (P i)) →
      (∀ M : ℝ, Tendsto (fun i ↦ (P i).real {ω | T_stat i ω ≤ M}) l (𝓝 0)) →
      Tendsto (fun i ↦ (P i).real {ω | bootstrapQuantile (b i) (Tstar i ω) α < T_stat i ω})
        l (𝓝 1)) := by
  let H₀ := limitNullNormSqCdf w hw_int s₀
  have hH₀_cdf : IsCdf H₀ := isCdf_limitNullNormSqCdf w hw_int s₀
  have hH₀_cont : Continuous H₀ := continuous_limitNullNormSqCdf hw_int hw_pos hs₀
  have hH₀_strict : StrictMonoOn H₀ (Set.Ici 0) :=
    strictMonoOn_limitNullNormSqCdf hw_int hw_pos hs₀
  have hu0 : 0 < 1 - α := sub_pos.mpr hα1
  have hu1 : 1 - α < 1 := sub_lt_self 1 hα0
  let c₀ : ℝ := genInvCdf H₀ (1 - α)
  have hH₀_c₀ : H₀ c₀ = 1 - α := hH₀_cdf.apply_genInvCdf hH₀_cont hu0 hu1
  have hc₀_pos : 0 < c₀ := by
    by_contra! hle
    have h0 := cdf_map_norm_sq_hilbertGaussian_of_le_zero
      (isPositive_limitNullCovOperator w hw_int s₀)
      (limitNullCovOperator_mem_traceClass w hw_int hs₀)
      (limitNullCovOperator_ne_zero hw_int hw_pos hs₀) hle
    rw [Measure.cdf_map _ (fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2)
      (by fun_prop) c₀] at h0
    have h0' : limitNullNormSqCdf w hw_int s₀ c₀ = 0 := h0
    have hH₀_c₀' : limitNullNormSqCdf w hw_int s₀ c₀ = 1 - α := hH₀_c₀
    linarith
  have hq_conv : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |bootstrapQuantile (b i) (Tstar i ω) α - c₀|}) l (𝓝 0) := by
    intro ε hε
    let δ₀ : ℝ := min (c₀ / 2) (ε / 2)
    have hδ₀ : 0 < δ₀ := lt_min (half_pos hc₀_pos) (half_pos hε)
    let η : ℝ := min ((1 - α) - H₀ (c₀ - δ₀)) (H₀ (c₀ + δ₀) - (1 - α)) / 2
    have hη : 0 < η := by
      have h1 : H₀ (c₀ - δ₀) < H₀ c₀ :=
        hH₀_strict (show 0 ≤ c₀ - δ₀ by linarith [min_le_left (c₀ / 2) (ε / 2)])
          (show 0 ≤ c₀ from hc₀_pos.le) (by linarith)
      have h2 : H₀ c₀ < H₀ (c₀ + δ₀) :=
        hH₀_strict (show 0 ≤ c₀ from hc₀_pos.le)
          (show 0 ≤ c₀ + δ₀ by linarith) (by linarith)
      dsimp only [η]
      exact half_pos (lt_min (by linarith) (by linarith))
    have hη_r : 2 * η ≤ H₀ (c₀ + δ₀) - (1 - α) := by
      dsimp only [η]
      linarith [min_le_right ((1 - α) - H₀ (c₀ - δ₀)) (H₀ (c₀ + δ₀) - (1 - α))]
    have hη_l : 2 * η ≤ (1 - α) - H₀ (c₀ - δ₀) := by
      dsimp only [η]
      linarith [min_le_left ((1 - α) - H₀ (c₀ - δ₀)) (H₀ (c₀ + δ₀) - (1 - α))]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (hb_pos.mono fun i hi ↦ measureReal_mono fun ω hω ↦ ?_)
      (hboot_unif η hη)
    have : NeZero (b i) := ⟨Nat.one_le_iff_ne_zero.mp hi⟩
    have hFi : IsCdf (bootstrapEmpiricalCdf (b i) (Tstar i ω)) :=
      isCdf_bootstrapEmpiricalCdf (Tstar i ω)
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |bootstrapEmpiricalCdf (b i) (Tstar i ω) x - H₀ x|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h1 := hFi.mem_Icc x
      have h2 := hH₀_cdf.mem_Icc x
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hpt (x : ℝ) : |bootstrapEmpiricalCdf (b i) (Tstar i ω) x - H₀ x| < η :=
      (le_csSup hbdd ⟨x, rfl⟩).trans_lt hlt
    have h_up : genInvCdf (bootstrapEmpiricalCdf (b i) (Tstar i ω)) (1 - α) ≤ c₀ + δ₀ := by
      refine hFi.genInvCdf_le_of_le hu0 ?_
      have h1 := (abs_lt.mp (hpt (c₀ + δ₀))).1
      linarith
    have h_lo : c₀ - δ₀ ≤ genInvCdf (bootstrapEmpiricalCdf (b i) (Tstar i ω)) (1 - α) := by
      rw [genInvCdf_apply]
      refine le_csInf ⟨c₀ + δ₀, ?_⟩ fun x hx ↦ ?_
      · rw [Set.mem_ofPred_eq]
        have h1 := (abs_lt.mp (hpt (c₀ + δ₀))).1
        linarith
      · by_contra! hxlt
        have hlt_H₀ : H₀ x < H₀ (c₀ - δ₀) := by
          by_cases hx0 : 0 ≤ x
          · exact hH₀_strict hx0 (show 0 ≤ c₀ - δ₀ by linarith [min_le_left (c₀ / 2) (ε / 2)]) hxlt
          · push Not at hx0
            have hHx0 : H₀ x = 0 := by
              dsimp only [H₀]
              rw [limitNullNormSqCdf_def]
              have h0 := cdf_map_norm_sq_hilbertGaussian_of_le_zero
                (isPositive_limitNullCovOperator w hw_int s₀)
                (limitNullCovOperator_mem_traceClass w hw_int hs₀)
                (limitNullCovOperator_ne_zero hw_int hw_pos hs₀) hx0.le
              rwa [Measure.cdf_map _ (fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2)
                (by fun_prop) x] at h0
            have hH0_zero : H₀ 0 = 0 := by
              dsimp only [H₀]
              rw [limitNullNormSqCdf_def]
              have h0 := cdf_map_norm_sq_hilbertGaussian_of_le_zero
                (isPositive_limitNullCovOperator w hw_int s₀)
                (limitNullCovOperator_mem_traceClass w hw_int hs₀)
                (limitNullCovOperator_ne_zero hw_int hw_pos hs₀) le_rfl
              rwa [Measure.cdf_map _ (fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2)
                (by fun_prop) 0] at h0
            rw [hHx0, ← hH0_zero]
            exact hH₀_strict le_rfl (show 0 ≤ c₀ - δ₀ by linarith [min_le_left (c₀ / 2) (ε / 2)])
              (by linarith [min_le_left (c₀ / 2) (ε / 2)])
        have h1 := (abs_lt.mp (hpt x)).2
        have hx' : 1 - α ≤ bootstrapEmpiricalCdf (b i) (Tstar i ω) x := hx
        linarith
    have habs : |bootstrapQuantile (b i) (Tstar i ω) α - c₀| ≤ δ₀ := by
      rw [bootstrapQuantile_def]
      exact abs_sub_le_iff.mpr ⟨by linarith [h_up], by linarith [h_lo]⟩
    dsimp only [δ₀] at habs
    linarith [min_le_right (c₀ / 2) (ε / 2), hε]
  refine ⟨hq_conv, ?_, ?_⟩
  · intro T_stat hT_meas hc_meas hT_lim
    let μZ : Measure (Lp ℝ 2 (unitIntervalWeightMeasure w)) :=
      hilbertGaussian 0 (limitNullCovOperator w hw_int s₀)
    have hnull_sing : NullSingletonClass (μZ.map fun z ↦ ‖z‖ ^ 2) :=
      nullSingletonClass_map_norm_sq_hilbertGaussian
        (isPositive_limitNullCovOperator w hw_int s₀)
        (limitNullCovOperator_mem_traceClass w hw_int hs₀)
        (limitNullCovOperator_ne_zero hw_int hw_pos hs₀)
    have hnull_pt (x : ℝ) : μZ {z | ‖z‖ ^ 2 = x} = 0 := by
      have h1 := hnull_sing.measure_singleton x
      rwa [Measure.map_apply (by fun_prop) (measurableSet_singleton x)] at h1
    have hdiff_lim : TendstoInDistribution
        (fun i ω ↦ T_stat i ω - bootstrapQuantile (b i) (Tstar i ω) α) l
        (fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2 - c₀) P μZ := by
      have hpair := hT_lim.prodMk_of_tendsto_measure_dist_ge hc_meas (c := c₀) fun ε hε ↦ by
        simpa only [Real.dist_eq] using hq_conv ε hε
      exact hpair.continuous_comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 - p.2)
    have hdiff_meas (i : ι) :
        AEMeasurable (fun ω ↦ T_stat i ω - bootstrapQuantile (b i) (Tstar i ω) α) (P i) :=
      (hT_meas i).sub (hc_meas i)
    have : NullSingletonClass (μZ.map fun z ↦ ‖z‖ ^ 2 - c₀) := by
      refine ⟨fun x ↦ ?_⟩
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x),
        show ((fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2 - c₀) ⁻¹' {x}) =
          {z | ‖z‖ ^ 2 = x + c₀} by ext z; simp [sub_eq_iff_eq_add]]
      exact hnull_pt (x + c₀)
    have hcdf_0 := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
      hdiff_meas (by fun_prop)).mp hdiff_lim
    have hpt0 : Tendsto
        (fun i ↦ (P i).real {ω | T_stat i ω - bootstrapQuantile (b i) (Tstar i ω) α ≤ 0})
        l (𝓝 (μZ.real {z | ‖z‖ ^ 2 - c₀ ≤ 0})) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hcdf_0
      rw [Real.norm_eq_abs]
      exact le_csSup (bddAbove_range_abs_measureReal_le_sub (P i) μZ _ _) ⟨0, rfl⟩
    have hcompl (i : ι) :
        (P i).real {ω | bootstrapQuantile (b i) (Tstar i ω) α < T_stat i ω} =
        1 - (P i).real {ω | T_stat i ω - bootstrapQuantile (b i) (Tstar i ω) α ≤ 0} := by
      have hset : {ω | bootstrapQuantile (b i) (Tstar i ω) α < T_stat i ω} =
          {ω | T_stat i ω - bootstrapQuantile (b i) (Tstar i ω) α ≤ 0}ᶜ := by
        ext ω; simp
      rw [hset, probReal_compl_eq_one_sub₀]
      exact nullMeasurableSet_le (hdiff_meas i) aemeasurable_const
    have hlim_val : μZ.real {z | ‖z‖ ^ 2 - c₀ ≤ 0} = 1 - α := by
      have hset : {z : Lp ℝ 2 (unitIntervalWeightMeasure w) | ‖z‖ ^ 2 - c₀ ≤ 0} =
          {z | ‖z‖ ^ 2 ≤ c₀} := by ext z; simp
      rw [hset]
      dsimp only [μZ]
      exact hH₀_c₀
    rw [hlim_val] at hpt0
    simp_rw [hcompl]
    simpa [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpt0
  · intro T_stat hT_meas hc_meas hT_div
    have hle_lim : Tendsto
        (fun i ↦ (P i).real {ω | T_stat i ω ≤ bootstrapQuantile (b i) (Tstar i ω) α})
        l (𝓝 0) := by
      have hsum : Tendsto (fun i ↦
          (P i).real {ω | T_stat i ω ≤ c₀ + 1} +
          (P i).real {ω | 1 ≤ |bootstrapQuantile (b i) (Tstar i ω) α - c₀|}) l (𝓝 0) := by
        simpa using (hT_div (c₀ + 1)).add (hq_conv 1 zero_lt_one)
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) hsum
      refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
      simp only [mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hlt
      have := (abs_lt.mp hlt.2).2
      linarith [hlt.1]
    have hcompl (i : ι) :
        (P i).real {ω | bootstrapQuantile (b i) (Tstar i ω) α < T_stat i ω} =
        1 - (P i).real {ω | T_stat i ω ≤ bootstrapQuantile (b i) (Tstar i ω) α} := by
      have hset : {ω | bootstrapQuantile (b i) (Tstar i ω) α < T_stat i ω} =
          {ω | T_stat i ω ≤ bootstrapQuantile (b i) (Tstar i ω) α}ᶜ := by
        ext ω; simp [not_le]
      rw [hset, probReal_compl_eq_one_sub₀]
      exact nullMeasurableSet_le (hT_meas i) (hc_meas i)
    simp_rw [hcompl]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hle_lim

end InnerLimitAndEngine

/-! ### 3. Unconditional Bootstrap Uniform CDF and Quantile Convergence (`main.tex:653–657`) -/

section UnconditionalGlivenkoCantelliAndQuantile

/-- **Parametric bootstrap Glivenko–Cantelli convergence (`main.tex:653–655`)**:
for any sequence of sample probability laws `Q : (n : ℕ) → Measure (Fin n → ℕ)` under which
`zetaMLE n →_P s₀ > 1`, as `(n, b) → (∞, ∞)` along `atTop ×ˢ atTop`, both
`sup_{t ∈ ℝ} |H_{n, b}^*(t) - H_{n, \widehat{s}_n}(t)|` and
`sup_{t ∈ ℝ} |H_{n, b}^*(t) - H_{s_0}(t)|` converge to `0` in
`twoStageBootstrapMeasure`-probability.
-/
theorem tendsto_twoStageBootstrapMeasure_sSup_nullTestStatCdf {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s₀ : ℝ} (hs₀ : 1 < s₀)
    {Q : (n : ℕ) → Measure (Fin n → ℕ)} [∀ n, IsProbabilityMeasure (Q n)]
    (hmle : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (Q n).real {x | η ≤ |zetaMLE n x - s₀|}) atTop (𝓝 0)) :
    (∀ δ : ℝ, 0 < δ → Tendsto (fun p : ℕ × ℕ ↦
      (twoStageBootstrapMeasure p.1 p.2 (Q p.1)).real
        {z | δ ≤ sSup (Set.range fun t : ℝ ↦
          |bootstrapEmpiricalCdf p.2 (bootstrapTestStats w p.1 p.2 z.2) t -
            nullTestStatCdf w p.1 (zetaMLE p.1 z.1) t|)})
      (atTop ×ˢ atTop) (𝓝 0)) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun p : ℕ × ℕ ↦
      (twoStageBootstrapMeasure p.1 p.2 (Q p.1)).real
        {z | δ ≤ sSup (Set.range fun t : ℝ ↦
          |bootstrapEmpiricalCdf p.2 (bootstrapTestStats w p.1 p.2 z.2) t -
            limitNullNormSqCdf w hw_int s₀ t|)})
      (atTop ×ˢ atTop) (𝓝 0)) := by
  have h1 : ∀ δ : ℝ, 0 < δ → Tendsto (fun p : ℕ × ℕ ↦
      (twoStageBootstrapMeasure p.1 p.2 (Q p.1)).real
        {z | δ ≤ sSup (Set.range fun t : ℝ ↦
          |bootstrapEmpiricalCdf p.2 (bootstrapTestStats w p.1 p.2 z.2) t -
            nullTestStatCdf w p.1 (zetaMLE p.1 z.1) t|)})
      (atTop ×ˢ atTop) (𝓝 0) := by
    intro δ hδ
    let r₀ : ℝ := (s₀ - 1) / 2
    have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
    let Cδ : ℝ := (2 * (Nat.floor (2 / δ) + 2 : ℕ) : ℝ) / δ ^ 2
    have hlim_rhs : Tendsto (fun p : ℕ × ℕ ↦
        (Q p.1).real {x | r₀ ≤ |zetaMLE p.1 x - s₀|} + Cδ / (p.2 : ℝ))
        (atTop ×ˢ atTop) (𝓝 0) := by
      have ha : Tendsto (fun p : ℕ × ℕ ↦ (Q p.1).real {x | r₀ ≤ |zetaMLE p.1 x - s₀|})
          (atTop ×ˢ atTop) (𝓝 0) := (hmle r₀ hr₀).comp Filter.tendsto_fst
      have hb : Tendsto (fun p : ℕ × ℕ ↦ Cδ / (p.2 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) := by
        have hinv : Tendsto (fun b : ℕ ↦ Cδ / (b : ℝ)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun b : ℕ ↦ Cδ * (b : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul Cδ
          exact h0.congr fun (b : ℕ) ↦ (div_eq_mul_inv Cδ (b : ℝ)).symm
        exact hinv.comp Filter.tendsto_snd
      simpa using ha.add hb
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim_rhs
    filter_upwards [(eventually_ge_atTop 1).prod_inl atTop,
      (eventually_ge_atTop 1).prod_inr atTop] with ⟨n, b⟩ _ hb
    dsimp only
    rw [twoStageBootstrapMeasure_real_apply]
    have : NeZero b := ⟨Nat.one_le_iff_ne_zero.mp hb⟩
    let bad : Set (Fin n → ℕ) := {x | r₀ ≤ |zetaMLE n x - s₀|}
    have hpt_le (x : Fin n → ℕ) :
        (bootstrapSampleKernel n b x).real
          {Xstar | δ ≤ sSup (Set.range fun t : ℝ ↦
            |bootstrapEmpiricalCdf b (bootstrapTestStats w n b Xstar) t -
              nullTestStatCdf w n (zetaMLE n x) t|)} ≤
          bad.indicator 1 x + Cδ / (b : ℝ) := by
      by_cases hx : x ∈ bad
      · have hC_nn : 0 ≤ Cδ / (b : ℝ) := div_nonneg (by positivity) (Nat.cast_nonneg b)
        have hm1 : (bootstrapSampleKernel n b x).real
            {Xstar | δ ≤ sSup (Set.range fun t : ℝ ↦
              |bootstrapEmpiricalCdf b (bootstrapTestStats w n b Xstar) t -
                nullTestStatCdf w n (zetaMLE n x) t|)} ≤ 1 := measureReal_le_one
        simp only [hx, Set.indicator_of_mem, Pi.one_apply]
        linarith
      · simp only [hx, not_false_eq_true, Set.indicator_of_notMem, zero_add]
        have hx_lt : |zetaMLE n x - s₀| < r₀ := not_le.mp hx
        have hx1 : 1 < zetaMLE n x := by
          rw [abs_lt] at hx_lt; dsimp [r₀] at hx_lt; linarith
        rw [bootstrapSampleKernel_of_one_lt hx1]
        exact (measureReal_bootstrapResampleMeasure_sSup_ge_le w n hx1 hδ).trans_eq
          (by dsimp [Cδ]; ring)
    calc ∫ x, (bootstrapSampleKernel n b x).real
            {Xstar | δ ≤ sSup (Set.range fun t : ℝ ↦
              |bootstrapEmpiricalCdf b (bootstrapTestStats w n b Xstar) t -
                nullTestStatCdf w n (zetaMLE n x) t|)} ∂(Q n)
        ≤ ∫ x, (bad.indicator (1 : (Fin n → ℕ) → ℝ) x + Cδ / (b : ℝ)) ∂(Q n) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ measureReal_nonneg)
            ((Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
              (Eventually.of_forall fun x ↦ by
                by_cases hx : x ∈ bad <;> simp [hx])).add (integrable_const _))
            (Eventually.of_forall hpt_le)
      _ = (Q n).real bad + Cδ / (b : ℝ) := by
          rw [integral_add
            (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
              (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ bad <;> simp [hx]))
            (integrable_const _),
            integral_indicator_one (Set.to_countable bad).measurableSet,
            integral_const, probReal_univ, one_smul]
  refine ⟨h1, fun δ hδ ↦ ?_⟩
  obtain ⟨δ_par, hδ_par, hev_null⟩ :=
    exists_nhds_eventually_sSup_abs_nullTestStatCdf_sub_lt hw_int hw_pos hs₀
      (by positivity : 0 < δ / 3)
  let r₁ : ℝ := min δ_par ((s₀ - 1) / 2)
  have hr₁ : 0 < r₁ := lt_min hδ_par (by linarith)
  have hsum : Tendsto (fun p : ℕ × ℕ ↦
      (Q p.1).real {x | r₁ ≤ |zetaMLE p.1 x - s₀|} +
      (twoStageBootstrapMeasure p.1 p.2 (Q p.1)).real
        {z | δ / 3 ≤ sSup (Set.range fun t : ℝ ↦
          |bootstrapEmpiricalCdf p.2 (bootstrapTestStats w p.1 p.2 z.2) t -
            nullTestStatCdf w p.1 (zetaMLE p.1 z.1) t|)})
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using ((hmle r₁ hr₁).comp Filter.tendsto_fst).add (h1 (δ / 3) (by positivity))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hev_null.prod_inl atTop, (eventually_ge_atTop 1).prod_inr atTop] with
    ⟨n, b⟩ hn_null hb
  dsimp only
  have : NeZero b := ⟨Nat.one_le_iff_ne_zero.mp hb⟩
  have hfst_eq : (twoStageBootstrapMeasure n b (Q n)).real
      {z | r₁ ≤ |zetaMLE n z.1 - s₀|} = (Q n).real {x | r₁ ≤ |zetaMLE n x - s₀|} := by
    have hl := hasLaw_fst_twoStageBootstrapMeasure n b (Q n)
    calc (twoStageBootstrapMeasure n b (Q n)).real {z | r₁ ≤ |zetaMLE n z.1 - s₀|}
        = ((twoStageBootstrapMeasure n b (Q n)).map Prod.fst).real
            {x | r₁ ≤ |zetaMLE n x - s₀|} := by
          rw [map_measureReal_apply measurable_fst (Set.to_countable _).measurableSet]; rfl
      _ = (Q n).real {x | r₁ ≤ |zetaMLE n x - s₀|} := by rw [hl.map_eq]
  rw [← hfst_eq]
  refine (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
  by_contra! hboth
  have hz_par : |zetaMLE n z.1 - s₀| < δ_par := hboth.1.trans_le (min_le_left _ _)
  have hz_gt1 : 1 < zetaMLE n z.1 := by
    have hlt := hboth.1.trans_le (min_le_right _ _)
    rw [abs_lt] at hlt; linarith
  have hnull_lt : sSup (Set.range fun t : ℝ ↦
      |nullTestStatCdf w n (zetaMLE n z.1) t - limitNullNormSqCdf w hw_int s₀ t|) < δ / 3 :=
    hn_null (zetaMLE n z.1) hz_par
  have hbdd1 : BddAbove (Set.range fun t : ℝ ↦
      |bootstrapEmpiricalCdf b (bootstrapTestStats w n b z.2) t -
        nullTestStatCdf w n (zetaMLE n z.1) t|) := by
    have := isProbabilityMeasure_zipfMeasure hz_gt1
    refine ⟨2, ?_⟩; rintro _ ⟨t, rfl⟩; dsimp only
    have hF := (isCdf_bootstrapEmpiricalCdf (bootstrapTestStats w n b z.2)).mem_Icc t
    have hm0 : 0 ≤ (Measure.pi fun _ : Fin n ↦ zipfMeasure (zetaMLE n z.1)).real
        {x | testStatistic w n (zetaMLE n x) x ≤ t} := measureReal_nonneg
    have hm1 : (Measure.pi fun _ : Fin n ↦ zipfMeasure (zetaMLE n z.1)).real
        {x | testStatistic w n (zetaMLE n x) x ≤ t} ≤ 1 := measureReal_le_one
    rw [nullTestStatCdf_def, abs_le]
    constructor <;> linarith [hF.1, hF.2]
  have hbdd2 : BddAbove (Set.range fun t : ℝ ↦
      |nullTestStatCdf w n (zetaMLE n z.1) t - limitNullNormSqCdf w hw_int s₀ t|) := by
    have := isProbabilityMeasure_zipfMeasure hz_gt1
    refine ⟨2, ?_⟩; rintro _ ⟨t, rfl⟩; dsimp only
    have hH := (isCdf_limitNullNormSqCdf w hw_int s₀).mem_Icc t
    have hm0 : 0 ≤ (Measure.pi fun _ : Fin n ↦ zipfMeasure (zetaMLE n z.1)).real
        {x | testStatistic w n (zetaMLE n x) x ≤ t} := measureReal_nonneg
    have hm1 : (Measure.pi fun _ : Fin n ↦ zipfMeasure (zetaMLE n z.1)).real
        {x | testStatistic w n (zetaMLE n x) x ≤ t} ≤ 1 := measureReal_le_one
    rw [nullTestStatCdf_def, abs_le]
    constructor <;> linarith [hH.1, hH.2]
  have hsup_le : sSup (Set.range fun t : ℝ ↦
      |bootstrapEmpiricalCdf b (bootstrapTestStats w n b z.2) t -
        limitNullNormSqCdf w hw_int s₀ t|) ≤ 2 * δ / 3 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩; dsimp only
    have ht1 : |bootstrapEmpiricalCdf b (bootstrapTestStats w n b z.2) t -
        nullTestStatCdf w n (zetaMLE n z.1) t| ≤ δ / 3 :=
      (le_csSup hbdd1 ⟨t, rfl⟩).trans hboth.2.le
    have ht2 : |nullTestStatCdf w n (zetaMLE n z.1) t -
        limitNullNormSqCdf w hw_int s₀ t| ≤ δ / 3 :=
      (le_csSup hbdd2 ⟨t, rfl⟩).trans hnull_lt.le
    linarith [abs_sub_le (bootstrapEmpiricalCdf b (bootstrapTestStats w n b z.2) t)
      (nullTestStatCdf w n (zetaMLE n z.1) t) (limitNullNormSqCdf w hw_int s₀ t)]
  linarith

/-- **Unconditional bootstrap quantile convergence (`main.tex:657`)**:
whenever `zetaMLE n →_P s₀ > 1`, `c_{n, b}^*(α) → H_{s_0}^{-1}(1 - α)` in
`twoStageBootstrapMeasure`-probability both as `(n, b) → (∞, ∞)` and along any sequence `b_n → ∞`.
-/
theorem tendsto_twoStageBootstrapMeasure_bootstrapQuantile {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s₀ : ℝ} (hs₀ : 1 < s₀) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Q : (n : ℕ) → Measure (Fin n → ℕ)} [∀ n, IsProbabilityMeasure (Q n)]
    (hmle : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (Q n).real {x | η ≤ |zetaMLE n x - s₀|}) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      (twoStageBootstrapMeasure p.1 p.2 (Q p.1)).real
        {z | ε ≤ |bootstrapQuantile p.2 (bootstrapTestStats w p.1 p.2 z.2) α -
          genInvCdf (limitNullNormSqCdf w hw_int s₀) (1 - α)|})
      (atTop ×ˢ atTop) (𝓝 0)) ∧
    (∀ {b : ℕ → ℕ}, Tendsto b atTop atTop → ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (twoStageBootstrapMeasure n (b n) (Q n)).real
        {z | ε ≤ |bootstrapQuantile (b n) (bootstrapTestStats w n (b n) z.2) α -
          genInvCdf (limitNullNormSqCdf w hw_int s₀) (1 - α)|})
      atTop (𝓝 0)) := by
  have hunif := (tendsto_twoStageBootstrapMeasure_sSup_nullTestStatCdf hw_int hw_pos hs₀ hmle).2
  have hq := (tendsto_prob_bootstrapQuantile_and_rejection_aux
    (l := atTop ×ˢ atTop) hw_int hw_pos hs₀ hα0 hα1
    (P := fun p : ℕ × ℕ ↦ twoStageBootstrapMeasure p.1 p.2 (Q p.1))
    (b := Prod.snd) ((eventually_ge_atTop 1).prod_inr atTop)
    (Tstar := fun p z ↦ bootstrapTestStats w p.1 p.2 z.2) hunif).1
  exact ⟨hq, fun hb ε hε ↦ (hq ε hε).comp (tendsto_id.prodMk hb)⟩

end UnconditionalGlivenkoCantelliAndQuantile

/-! ### 4. Unconditional Null Level `α` and Alternative Power `1` (`main.tex:659–668`) -/

section UnconditionalBootstrapLevelAndPower

private lemma tendsto_measureReal_map_of_ae_eventually_notMem
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : (n : ℕ) → Ω → Fin n → ℕ} (hY : ∀ n, AEMeasurable (Y n) μ)
    (B : (n : ℕ) → Set (Fin n → ℕ))
    (hae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Y n ω ∉ B n) :
    Tendsto (fun n ↦ (μ.map (Y n)).real (B n)) atTop (𝓝 0) := by
  let Y_mk : (n : ℕ) → Ω → Fin n → ℕ := fun n ↦ (hY n).mk (Y n)
  have hY_ae_all : ∀ᵐ ω ∂μ, ∀ n, Y n ω = Y_mk n ω := ae_all_iff.mpr fun n ↦ (hY n).ae_eq_mk
  have hmap_eq (n : ℕ) : (μ.map (Y n)).real (B n) =
      ∫ ω, (Y_mk n ⁻¹' B n).indicator (1 : Ω → ℝ) ω ∂μ := by
    rw [Measure.map_congr (hY n).ae_eq_mk,
      map_measureReal_apply (hY n).measurable_mk (Set.to_countable _).measurableSet,
      integral_indicator_one ((hY n).measurable_mk (Set.to_countable _).measurableSet)]
  simp_rw [hmap_eq]
  have hlim : Tendsto (fun n ↦ ∫ ω, (Y_mk n ⁻¹' B n).indicator (1 : Ω → ℝ) ω ∂μ)
      atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_const.indicator
        ((hY n).measurable_mk (Set.to_countable _).measurableSet)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        by_cases h : ω ∈ Y_mk n ⁻¹' B n <;> simp [h])
      (by
        filter_upwards [hae, hY_ae_all] with ω hω hYω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hω] with n hn
        rw [hYω n] at hn
        simp [hn])
  rwa [integral_zero] at hlim

private lemma integral_bootstrapResampleMeasure_approx
    (w : ℝ → ℝ) {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {Y : Ω₀ → Fin n → ℕ} (hY : AEMeasurable Y μ₀) (α : ℝ) :
    have : IsProbabilityMeasure (μ₀.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
    |∫ ω, (bootstrapResampleMeasure n b (zetaMLE n (Y ω))).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n (Y ω)) (Y ω)} ∂μ₀ -
      (twoStageBootstrapMeasure n b (μ₀.map Y)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}| ≤
      (μ₀.map Y).real {x | zetaMLE n x ≤ 1} := by
  intro _
  let g_raw : (Fin n → ℕ) → ℝ := fun x ↦
    (bootstrapResampleMeasure n b (zetaMLE n x)).real
      {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
        testStatistic w n (zetaMLE n x) x}
  let g_ker : (Fin n → ℕ) → ℝ := fun x ↦
    (bootstrapSampleKernel n b x).real
      {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
        testStatistic w n (zetaMLE n x) x}
  have hg_raw_bnd (x : Fin n → ℕ) : 0 ≤ g_raw x ∧ g_raw x ≤ 1 := by
    dsimp only [g_raw]
    by_cases hx : 1 < zetaMLE n x
    · have := isProbabilityMeasure_bootstrapResampleMeasure (n := n) (b := b) hx
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
    · rw [bootstrapResampleMeasure_of_le_one hn hb (not_lt.mp hx), measureReal_zero]
      exact ⟨le_rfl, zero_le_one⟩
  have hmap_int : ∫ ω, g_raw (Y ω) ∂μ₀ = ∫ x, g_raw x ∂(μ₀.map Y) :=
    (integral_map hY (measurable_of_countable g_raw).aestronglyMeasurable).symm
  change |∫ ω, g_raw (Y ω) ∂μ₀ -
      (twoStageBootstrapMeasure n b (μ₀.map Y)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}| ≤ _
  rw [hmap_int, twoStageBootstrapMeasure_real_apply]
  change |∫ x, g_raw x ∂(μ₀.map Y) - ∫ x, g_ker x ∂(μ₀.map Y)| ≤ _
  have hint_raw : Integrable g_raw (μ₀.map Y) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hg_raw_bnd x).1]; exact (hg_raw_bnd x).2)
  have hint_ker : Integrable g_ker (μ₀.map Y) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [← integral_sub hint_raw hint_ker, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ x, ‖g_raw x - g_ker x‖ ∂(μ₀.map Y)
      ≤ ∫ x, ({y : Fin n → ℕ | zetaMLE n y ≤ 1}).indicator 1 x ∂(μ₀.map Y) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦ by
              by_cases hx : zetaMLE n x ≤ 1 <;> simp [hx]))
          (Eventually.of_forall fun x ↦ by
            dsimp only
            rw [Real.norm_eq_abs]
            by_cases hx : 1 < zetaMLE n x
            · have heq : g_raw x = g_ker x := by
                dsimp [g_raw, g_ker]; rw [bootstrapSampleKernel_of_one_lt hx]
              simp [heq, not_le.mpr hx]
            · have hx_le : zetaMLE n x ≤ 1 := not_lt.mp hx
              have h0 : g_raw x = 0 := by
                dsimp only [g_raw]
                simp [bootstrapResampleMeasure_of_le_one hn hb hx_le]
              simp only [Set.mem_ofPred_eq, hx_le, Set.indicator_of_mem, Pi.one_apply, h0, zero_sub,
                abs_neg]
              dsimp only [g_ker]
              rw [abs_of_nonneg measureReal_nonneg]
              exact measureReal_le_one)
    _ = (μ₀.map Y).real {x | zetaMLE n x ≤ 1} :=
        integral_indicator_one (Set.to_countable _).measurableSet

private lemma tendsto_integral_bootstrapResampleMeasure_of_twoStage
    (w : ℝ → ℝ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → Ω n → Fin n → ℕ} (hY_meas : ∀ n, AEMeasurable (Y n) (P n))
    {α target : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (htwo : have _ : ∀ n, IsProbabilityMeasure ((P n).map (Y n)) :=
        fun n ↦ (Measure.isProbabilityMeasure_map_iff (hY_meas n)).mpr inferInstance
      Tendsto (fun p : ℕ × ℕ ↦
        (twoStageBootstrapMeasure p.1 p.2 ((P p.1).map (Y p.1))).real
          {z | bootstrapQuantile p.2 (bootstrapTestStats w p.1 p.2 z.2) α <
            testStatistic w p.1 (zetaMLE p.1 z.1) z.1})
        (atTop ×ˢ atTop) (𝓝 target))
    (hdeg_zero : Tendsto (fun n ↦ ((P n).map (Y n)).real {x | zetaMLE n x ≤ 1}) atTop (𝓝 0)) :
    (∀ {b : ℕ → ℕ}, Tendsto b atTop atTop → Tendsto (fun n ↦
      ∫ ω, (bootstrapResampleMeasure n (b n) (zetaMLE n (Y n ω))).real
        {Xstar | bootstrapQuantile (b n) (bootstrapTestStats w n (b n) Xstar) α <
          testStatistic w n (zetaMLE n (Y n ω)) (Y n ω)} ∂(P n))
      atTop (𝓝 target)) ∧
    (∀ n ≥ 1, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      ∫ ω, (bootstrapResampleMeasure n b (zetaMLE n (Y n ω))).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n (Y n ω)) (Y n ω)} ∂(P n))
      atTop (𝓝 L)) ∧
    Tendsto (fun n : ℕ ↦ limUnder atTop fun b : ℕ ↦
      ∫ ω, (bootstrapResampleMeasure n b (zetaMLE n (Y n ω))).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n (Y n ω)) (Y n ω)} ∂(P n))
      atTop (𝓝 target) := by
  let Q : (n : ℕ) → Measure (Fin n → ℕ) := fun n ↦ (P n).map (Y n)
  have : ∀ n, IsProbabilityMeasure (Q n) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hY_meas n)).mpr inferInstance
  have hprod_raw : Tendsto (fun p : ℕ × ℕ ↦
      ∫ ω, (bootstrapResampleMeasure p.1 p.2 (zetaMLE p.1 (Y p.1 ω))).real
        {Xstar | bootstrapQuantile p.2 (bootstrapTestStats w p.1 p.2 Xstar) α <
          testStatistic w p.1 (zetaMLE p.1 (Y p.1 ω)) (Y p.1 ω)} ∂(P p.1))
      (atTop ×ˢ atTop) (𝓝 target) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : Tendsto (fun p : ℕ × ℕ ↦
        (Q p.1).real {x | zetaMLE p.1 x ≤ 1} +
          |(twoStageBootstrapMeasure p.1 p.2 (Q p.1)).real
            {z | bootstrapQuantile p.2 (bootstrapTestStats w p.1 p.2 z.2) α <
              testStatistic w p.1 (zetaMLE p.1 z.1) z.1} - target|)
        (atTop ×ˢ atTop) (𝓝 0) := by
      simpa using (hdeg_zero.comp Filter.tendsto_fst).add
        (tendsto_iff_norm_sub_tendsto_zero.mp htwo)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [(eventually_ge_atTop 1).prod_inl atTop,
      (eventually_ge_atTop 1).prod_inr atTop] with ⟨n, b⟩ hn hb
    dsimp only
    rw [Real.norm_eq_abs]
    have happr := integral_bootstrapResampleMeasure_approx w (P n) hn hb (hY_meas n) α
    exact (abs_sub_le _ _ _).trans (add_le_add happr le_rfl)
  have hex_ge1 : ∀ n ≥ 1, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      ∫ ω, (bootstrapResampleMeasure n b (zetaMLE n (Y n ω))).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n (Y n ω)) (Y n ω)} ∂(P n))
      atTop (𝓝 L) := by
    intro n hn
    have hpt (x : Fin n → ℕ) : ∃ Lx : ℝ, Tendsto (fun b : ℕ ↦
        (bootstrapResampleMeasure n b (zetaMLE n x)).real
          {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
            testStatistic w n (zetaMLE n x) x}) atTop (𝓝 Lx) :=
      exists_tendsto_bootstrapResampleMeasure_rejection w n hn (zetaMLE n x)
        (testStatistic w n (zetaMLE n x) x) hα0 hα1
    let g : (Fin n → ℕ) → ℝ := fun x ↦ Classical.choose (hpt x)
    refine ⟨∫ x, g x ∂(Q n), ?_⟩
    have hlim_Q : Tendsto (fun b : ℕ ↦ ∫ x,
        (bootstrapResampleMeasure n b (zetaMLE n x)).real
          {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
            testStatistic w n (zetaMLE n x) x} ∂(Q n)) atTop (𝓝 (∫ x, g x ∂(Q n))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
        (integrable_const 1) ?_ (Eventually.of_forall fun x ↦ Classical.choose_spec (hpt x))
      intro b
      by_cases hb : 1 ≤ b
      · refine Eventually.of_forall fun x ↦ ?_
        by_cases hx : 1 < zetaMLE n x
        · have := isProbabilityMeasure_bootstrapResampleMeasure (n := n) (b := b) hx
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
        · simp [bootstrapResampleMeasure_of_le_one hn hb (not_lt.mp hx)]
      · have hb0 : b = 0 := by omega
        subst hb0
        refine Eventually.of_forall fun x ↦ ?_
        have : ∀ i : Fin 0, IsProbabilityMeasure
            (Measure.pi fun _ : Fin n ↦ zipfMeasure (zetaMLE n x)) := fun i ↦ i.elim0
        have : IsProbabilityMeasure (bootstrapResampleMeasure n 0 (zetaMLE n x)) := by
          rw [bootstrapResampleMeasure_def]; infer_instance
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    exact hlim_Q.congr fun b ↦
      integral_map (hY_meas n) (measurable_of_countable _).aestronglyMeasurable
  refine ⟨fun hb ↦ hprod_raw.comp (tendsto_id.prodMk hb), hex_ge1, ?_⟩
  let f_mod : ℕ → ℕ → ℝ := fun n b ↦
    if 1 ≤ n then
      ∫ ω, (bootstrapResampleMeasure n b (zetaMLE n (Y n ω))).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n (Y n ω)) (Y n ω)} ∂(P n)
    else target
  have hprod_mod : Tendsto (fun p : ℕ × ℕ ↦ f_mod p.1 p.2) (atTop ×ˢ atTop) (𝓝 target) :=
    hprod_raw.congr' (((eventually_ge_atTop 1).prod_inl atTop).mono fun ⟨n, b⟩ hn ↦ by
      simp [f_mod, hn])
  have hex_mod : ∀ n : ℕ, ∃ L : ℝ, Tendsto (f_mod n) atTop (𝓝 L) := fun n ↦ by
    by_cases hn : 1 ≤ n
    · simpa [f_mod, hn] using hex_ge1 n hn
    · exact ⟨target, by simp [f_mod, hn]⟩
  exact (tendsto_limUnder_of_tendsto_prod hprod_mod hex_mod).congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦ by simp [f_mod, hn])

/-- **Unconditional asymptotic significance level `α` under triangular-array `H_0`
(`main.tex:659–662`)**:
for any triangular array `X_{n,1}, ..., X_{n,n} ~ Zeta(s_n)` i.i.d. with `1 < s_n` and
`s_n → s₀ > 1`, the two-stage parametric bootstrap rejection probability converges to `α`:
1. jointly as `(n, b) → (∞, ∞)` along `atTop ×ˢ atTop`,
2. along any bootstrap size schedule `b_n → ∞`, and
3. as an iterated limit `\lim_{n \to \infty} \lim_{b \to \infty}` (with proof that the inner
   `b → ∞` limit exists for every `n : ℕ`). -/
theorem tendsto_twoStageBootstrapMeasure_rejection_null_triangular {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    Tendsto (fun p : ℕ × ℕ ↦
      (twoStageBootstrapMeasure p.1 p.2 ((P p.1).map fun ω (j : Fin p.1) ↦ X p.1 j.1 ω)).real
        {z | bootstrapQuantile p.2 (bootstrapTestStats w p.1 p.2 z.2) α <
          testStatistic w p.1 (zetaMLE p.1 z.1) z.1})
      (atTop ×ˢ atTop) (𝓝 α) ∧
    (∀ {b : ℕ → ℕ}, Tendsto b atTop atTop → Tendsto (fun n ↦
      (twoStageBootstrapMeasure n (b n) ((P n).map fun ω (j : Fin n) ↦ X n j.1 ω)).real
        {z | bootstrapQuantile (b n) (bootstrapTestStats w n (b n) z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1})
      atTop (𝓝 α)) ∧
    (∀ n : ℕ, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      (twoStageBootstrapMeasure n b ((P n).map fun ω (j : Fin n) ↦ X n j.1 ω)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 L)) ∧
    Tendsto (fun n : ℕ ↦ limUnder atTop fun b : ℕ ↦
      (twoStageBootstrapMeasure n b ((P n).map fun ω (j : Fin n) ↦ X n j.1 ω)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 α) := by
  let Q : (n : ℕ) → Measure (Fin n → ℕ) :=
    fun n ↦ (P n).map (fun ω (j : Fin n) ↦ X n j.1 ω)
  have hY_meas (n : ℕ) : AEMeasurable (fun ω (j : Fin n) ↦ X n j.1 ω) (P n) :=
    aemeasurable_pi_iff.mpr fun j ↦ (hX_law n j.1 j.2).aemeasurable
  have : ∀ n, IsProbabilityMeasure (Q n) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hY_meas n)).mpr inferInstance
  have hmle : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (Q n).real {x | η ≤ |zetaMLE n x - s₀|}) atTop (𝓝 0) := by
    intro η hη
    have hcons := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_prob_zetaMLE hs_gt hs_lim hs₀ hindep hX_law (η / 2) (half_pos hη))
    rw [ENNReal.toReal_zero] at hcons
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcons
    filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds s₀ (half_pos hη))] with n hsn
    rw [Real.dist_eq] at hsn
    have hmap_eq : (Q n).real {x | η ≤ |zetaMLE n x - s₀|} =
        (P n).real {ω | η ≤ |zetaMLE n (fun j ↦ X n j.1 ω) - s₀|} := by
      dsimp [Q, Measure.real]
      rw [Measure.map_apply_of_aemeasurable (hY_meas n) (Set.to_countable _).measurableSet]
      rfl
    rw [hmap_eq]
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith [abs_sub_le (zetaMLE n (fun j ↦ X n j.1 ω)) (s n) s₀]
  have hunif := (tendsto_twoStageBootstrapMeasure_sSup_nullTestStatCdf hw_int hw_pos hs₀ hmle).2
  have hT_null := tendstoInDistribution_testStatistic_limitNull hw_int hw_nonneg hs_gt
    hs_lim hs₀ hindep hX_law
  have hT_prod : TendstoInDistribution
      (fun (p : ℕ × ℕ) (z : (Fin p.1 → ℕ) × (Fin p.2 → Fin p.1 → ℕ)) ↦
        testStatistic w p.1 (zetaMLE p.1 z.1) z.1)
      (atTop ×ˢ atTop)
      (fun z : Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2)
      (fun p ↦ twoStageBootstrapMeasure p.1 p.2 (Q p.1))
      (hilbertGaussian 0 (limitNullCovOperator w hw_int s₀)) := by
    refine ⟨fun _ ↦ (measurable_of_countable _).aemeasurable, hT_null.aemeasurable_limit, ?_⟩
    have hcomp := hT_null.tendsto.comp
      (Filter.tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
    refine hcomp.congr fun p ↦ ?_
    ext S hS
    simp only [ProbabilityMeasure.coe_mk]
    have hl := hasLaw_fst_twoStageBootstrapMeasure p.1 p.2 (Q p.1)
    have hτ_meas : Measurable (fun x : Fin p.1 → ℕ ↦ testStatistic w p.1 (zetaMLE p.1 x) x) :=
      measurable_of_countable _
    have h1 : (twoStageBootstrapMeasure p.1 p.2 (Q p.1)).map
        (fun z ↦ testStatistic w p.1 (zetaMLE p.1 z.1) z.1) =
        (Q p.1).map (fun x ↦ testStatistic w p.1 (zetaMLE p.1 x) x) := by
      have hcomp_eq : (fun z : (Fin p.1 → ℕ) × (Fin p.2 → Fin p.1 → ℕ) ↦
          testStatistic w p.1 (zetaMLE p.1 z.1) z.1) =
          (fun x : Fin p.1 → ℕ ↦ testStatistic w p.1 (zetaMLE p.1 x) x) ∘ Prod.fst := rfl
      rw [hcomp_eq, ← Measure.map_map hτ_meas measurable_fst, hl.map_eq]
    have h2 : (Q p.1).map (fun x ↦ testStatistic w p.1 (zetaMLE p.1 x) x) =
        (P p.1).map (fun ω ↦ testStatistic w p.1
          (zetaMLE p.1 (fun j ↦ X p.1 j.1 ω)) (fun j ↦ X p.1 j.1 ω)) := by
      dsimp [Q]
      rw [AEMeasurable.map_map_of_aemeasurable hτ_meas.aemeasurable (hY_meas p.1)]
      rfl
    rw [h1, h2]
    rfl
  have hprod := (tendsto_prob_bootstrapQuantile_and_rejection_aux
    (l := atTop ×ˢ atTop) hw_int hw_pos hs₀ hα0 hα1
    (P := fun p : ℕ × ℕ ↦ twoStageBootstrapMeasure p.1 p.2 (Q p.1))
    (b := Prod.snd) ((eventually_ge_atTop 1).prod_inr atTop)
    (Tstar := fun p z ↦ bootstrapTestStats w p.1 p.2 z.2) hunif).2.1
    (fun p z ↦ testStatistic w p.1 (zetaMLE p.1 z.1) z.1)
    (fun _ ↦ (measurable_of_countable _).aemeasurable)
    (fun _ ↦ (measurable_of_countable _).aemeasurable) hT_prod
  have hex : ∀ n : ℕ, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      (twoStageBootstrapMeasure n b (Q n)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 L) :=
    fun n ↦ exists_tendsto_twoStageBootstrapMeasure_rejection w n (Q n) hα0 hα1
  exact ⟨hprod, fun hb ↦ hprod.comp (tendsto_id.prodMk hb), hex,
    tendsto_limUnder_of_tendsto_prod hprod hex⟩

/-- **Conditional product-measure form of asymptotic level `α` under triangular-array `H_0`
(`main.tex:661`)**:
the expected conditional `Zeta(zetaMLE)^{\otimes (b × n)}` rejection probability
`∫ ω, (bootstrapResampleMeasure n b (zetaMLE n X)).real {T_n > c_{n,b}^*(α)} ∂(P n)` converges to
`α` both along any `b_n → ∞` and as an iterated limit `\lim_{n \to \infty} \lim_{b \to \infty}`. -/
theorem tendsto_integral_bootstrapResampleMeasure_rejection_null_triangular {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    (∀ {b : ℕ → ℕ}, Tendsto b atTop atTop → Tendsto (fun n ↦
      ∫ ω, (bootstrapResampleMeasure n (b n) (zetaMLE n (fun j ↦ X n j.1 ω))).real
        {Xstar | bootstrapQuantile (b n) (bootstrapTestStats w n (b n) Xstar) α <
          testStatistic w n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω)} ∂(P n))
      atTop (𝓝 α)) ∧
    (∀ n ≥ 1, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      ∫ ω, (bootstrapResampleMeasure n b (zetaMLE n (fun j ↦ X n j.1 ω))).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω)} ∂(P n))
      atTop (𝓝 L)) ∧
    Tendsto (fun n : ℕ ↦ limUnder atTop fun b : ℕ ↦
      ∫ ω, (bootstrapResampleMeasure n b (zetaMLE n (fun j ↦ X n j.1 ω))).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω)} ∂(P n))
      atTop (𝓝 α) := by
  have htwo := tendsto_twoStageBootstrapMeasure_rejection_null_triangular hw_int hw_nonneg hw_pos
    hs_gt hs_lim hs₀ hα0 hα1 hindep hX_law
  let Q : (n : ℕ) → Measure (Fin n → ℕ) :=
    fun n ↦ (P n).map (fun ω (j : Fin n) ↦ X n j.1 ω)
  have hY_meas (n : ℕ) : AEMeasurable (fun ω (j : Fin n) ↦ X n j.1 ω) (P n) :=
    aemeasurable_pi_iff.mpr fun j ↦ (hX_law n j.1 j.2).aemeasurable
  have : ∀ n, IsProbabilityMeasure (Q n) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hY_meas n)).mpr inferInstance
  have hdeg_zero : Tendsto (fun n ↦ (Q n).real {x | zetaMLE n x ≤ 1}) atTop (𝓝 0) := by
    let r₀ : ℝ := (s₀ - 1) / 2
    have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
    have hcons := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_prob_zetaMLE hs_gt hs_lim hs₀ hindep hX_law (r₀ / 2) (half_pos hr₀))
    rw [ENNReal.toReal_zero] at hcons
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcons
    filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds s₀ (half_pos hr₀))] with n hsn
    rw [Real.dist_eq] at hsn
    have hmap_eq : (Q n).real {x | zetaMLE n x ≤ 1} =
        (P n).real {ω | zetaMLE n (fun j ↦ X n j.1 ω) ≤ 1} := by
      dsimp [Q, Measure.real]
      rw [Measure.map_apply_of_aemeasurable (hY_meas n) (Set.to_countable _).measurableSet]
      rfl
    rw [hmap_eq]
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_lt] at hsn; dsimp [r₀] at hsn ⊢
    have hlt : zetaMLE n (fun j ↦ X n j.1 ω) - s n ≤ -((s₀ - 1) / 4) := by linarith
    exact (by linarith : (s₀ - 1) / 2 / 2 ≤ -(zetaMLE n (fun j ↦ X n j.1 ω) - s n)).trans
      (neg_le_abs _)
  exact tendsto_integral_bootstrapResampleMeasure_of_twoStage w hY_meas hα0 hα1 htwo.1 hdeg_zero

/-- **Canonical i.i.d. `Zeta(s₀)` bootstrap level-`α` theorem (`main.tex:661`)**:
for `X_1, ..., X_n ~ Zeta(s₀)` (`s₀ > 1`), both the iterated limit
`\lim_{n \to \infty} \lim_{b \to \infty} \mathbb{P}_{s_0}(T_n > c_{n, b}^*(\alpha))` and the joint
limit along any `b_n → ∞` equal the nominal significance level `α`. -/
theorem tendsto_bootstrap_rejection_null {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s₀ : ℝ} (hs₀ : 1 < s₀) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ {b : ℕ → ℕ}, Tendsto b atTop atTop → Tendsto (fun n ↦
      (twoStageBootstrapMeasure n (b n) (Measure.pi fun _ : Fin n ↦ zipfMeasure s₀)).real
        {z | bootstrapQuantile (b n) (bootstrapTestStats w n (b n) z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1})
      atTop (𝓝 α)) ∧
    (∀ n : ℕ, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      (twoStageBootstrapMeasure n b (Measure.pi fun _ : Fin n ↦ zipfMeasure s₀)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 L)) ∧
    Tendsto (fun n : ℕ ↦ limUnder atTop fun b : ℕ ↦
      (twoStageBootstrapMeasure n b (Measure.pi fun _ : Fin n ↦ zipfMeasure s₀)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 α) := by
  let Q : (n : ℕ) → Measure (Fin n → ℕ) := fun n ↦ Measure.pi fun _ : Fin n ↦ zipfMeasure s₀
  have := isProbabilityMeasure_zipfMeasure hs₀
  let X : (n : ℕ) → ℕ → (Fin n → ℕ) → ℕ := fun n j x ↦ if hj : j < n then x ⟨j, hj⟩ else 0
  have hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (Q n) :=
    fun n ↦ iIndepFun_restrict_zipfPi hs₀
  have hlaw : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure s₀) (Q n) :=
    fun n _ hj ↦ hasLaw_eval_zipfPi hs₀ hj
  have hQ_id (n : ℕ) : (Q n).map (fun x (j : Fin n) ↦ X n j.1 x) = Q n := by
    have heq : (fun (x : Fin n → ℕ) (j : Fin n) ↦ X n j.1 x) = id := by
      ext x j; simp [X, j.2]
    rw [heq, Measure.map_id]
  have hres := tendsto_twoStageBootstrapMeasure_rejection_null_triangular hw_int hw_nonneg hw_pos
    (fun _ ↦ hs₀) tendsto_const_nhds hs₀ hα0 hα1 hindep hlaw
  simp only [hQ_id] at hres
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- **Unconditional fixed-alternative parametric bootstrap power consistency (`main.tex:664–668`)**:
under a fixed alternative distribution `P` on `ℕ` with `E_P[X] < ∞`, `zetaMLE n → s₀ > 1` almost
surely, and `0 < consistencyLimit w s₀ P`, the two-stage parametric bootstrap test rejects `H_0`
with probability tending to `1` along `atTop ×ˢ atTop`, along any `b_n → ∞`, and as an iterated
limit `\lim_{n \to \infty} \lim_{b \to \infty}`. -/
theorem tendsto_twoStageBootstrapMeasure_rejection_alternative_of_consistencyLimit_pos {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {P : Measure ℕ} [IsProbabilityMeasure P]
    (hX_int : Integrable (fun x : ℕ ↦ (x : ℝ)) P)
    {s₀ : ℝ} (hs₀ : 1 < s₀) (hΛ_pos : 0 < consistencyLimit w s₀ P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X μ) (hX_law : ∀ j, HasLaw (X j) P μ)
    (hs_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ zetaMLE n (fun j : Fin n ↦ X j.1 ω)) atTop (𝓝 s₀)) :
    Tendsto (fun p : ℕ × ℕ ↦
      (twoStageBootstrapMeasure p.1 p.2 (μ.map fun ω (j : Fin p.1) ↦ X j.1 ω)).real
        {z | bootstrapQuantile p.2 (bootstrapTestStats w p.1 p.2 z.2) α <
          testStatistic w p.1 (zetaMLE p.1 z.1) z.1})
      (atTop ×ˢ atTop) (𝓝 1) ∧
    (∀ {b : ℕ → ℕ}, Tendsto b atTop atTop → Tendsto (fun n ↦
      (twoStageBootstrapMeasure n (b n) (μ.map fun ω (j : Fin n) ↦ X j.1 ω)).real
        {z | bootstrapQuantile (b n) (bootstrapTestStats w n (b n) z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1})
      atTop (𝓝 1)) ∧
    (∀ n : ℕ, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      (twoStageBootstrapMeasure n b (μ.map fun ω (j : Fin n) ↦ X j.1 ω)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 L)) ∧
    Tendsto (fun n : ℕ ↦ limUnder atTop fun b : ℕ ↦
      (twoStageBootstrapMeasure n b (μ.map fun ω (j : Fin n) ↦ X j.1 ω)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 1) := by
  let Q : (n : ℕ) → Measure (Fin n → ℕ) := fun n ↦ μ.map (fun ω (j : Fin n) ↦ X j.1 ω)
  let Y : (n : ℕ) → Ω → Fin n → ℕ := fun n ω j ↦ X j.1 ω
  have hY_meas (n : ℕ) : AEMeasurable (Y n) μ :=
    aemeasurable_pi_iff.mpr fun j ↦ (hX_law j.1).aemeasurable
  have : ∀ n, IsProbabilityMeasure (Q n) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hY_meas n)).mpr inferInstance
  have hmle : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (Q n).real {x | η ≤ |zetaMLE n x - s₀|}) atTop (𝓝 0) := fun η hη ↦
    tendsto_measureReal_map_of_ae_eventually_notMem hY_meas
      (fun n ↦ {x | η ≤ |zetaMLE n x - s₀|}) <| by
        filter_upwards [hs_ae] with ω hω
        filter_upwards [hω.eventually (Metric.ball_mem_nhds s₀ hη)] with n hn
        rw [Real.dist_eq] at hn
        exact not_le.mpr hn
  have hcons := liminf_testStatistic_div_atTop_ge hindep hX_law hX_int hw_nonneg hw_int hs_ae
  have hT_div_Q : ∀ M : ℝ, Tendsto (fun n ↦
      (Q n).real {x | testStatistic w n (zetaMLE n x) x ≤ M}) atTop (𝓝 0) := fun M ↦
    tendsto_measureReal_map_of_ae_eventually_notMem hY_meas
      (fun n ↦ {x | testStatistic w n (zetaMLE n x) x ≤ M}) <| by
        filter_upwards [hcons] with ω hω
        have hlt : ENNReal.ofReal (consistencyLimit w s₀ P / 2) <
            Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
              (testStatistic w n (zetaMLE n (Y n ω)) (Y n ω) / (n : ℝ))) atTop :=
          ((ENNReal.ofReal_lt_ofReal_iff hΛ_pos).mpr (half_lt_self hΛ_pos)).trans_le hω
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max M 0 / (consistencyLimit w s₀ P / 2))
        filter_upwards [eventually_lt_of_lt_liminf hlt,
          eventually_ge_atTop (max N₀ 1)] with n hn_lim hn_ge
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hT_nn : 0 ≤ testStatistic w n (zetaMLE n (Y n ω)) (Y n ω) := by
          rw [testStatistic_eq_norm_sq_empiricalSteinLp hw_int
            (ae_restrict_of_forall_mem measurableSet_Icc hw_nonneg)]
          exact sq_nonneg _
        have hdiv_ge : consistencyLimit w s₀ P / 2 ≤
            testStatistic w n (zetaMLE n (Y n ω)) (Y n ω) / (n : ℝ) :=
          (ENNReal.ofReal_le_ofReal_iff (div_nonneg hT_nn hn_pos.le)).mp hn_lim.le
        have hmul_ge : (n : ℝ) * (consistencyLimit w s₀ P / 2) ≤
            testStatistic w n (zetaMLE n (Y n ω)) (Y n ω) := by
          rwa [le_div_iff₀ hn_pos, mul_comm] at hdiv_ge
        have hM_lt : M < (n : ℝ) * (consistencyLimit w s₀ P / 2) := by
          have h1 : max M 0 / (consistencyLimit w s₀ P / 2) < (n : ℝ) :=
            hN₀.trans_le (by exact_mod_cast (le_trans (le_max_left N₀ 1) hn_ge))
          rw [div_lt_iff₀ (half_pos hΛ_pos)] at h1
          exact (le_max_left M 0).trans_lt h1
        exact not_le.mpr (by linarith)
  have hunif := (tendsto_twoStageBootstrapMeasure_sSup_nullTestStatCdf hw_int hw_pos hs₀ hmle).2
  have hT_div_prod : ∀ M : ℝ, Tendsto (fun p : ℕ × ℕ ↦
      (twoStageBootstrapMeasure p.1 p.2 (Q p.1)).real
        {z | testStatistic w p.1 (zetaMLE p.1 z.1) z.1 ≤ M})
      (atTop ×ˢ atTop) (𝓝 0) := by
    intro M
    refine ((hT_div_Q M).comp Filter.tendsto_fst).congr fun p ↦ ?_
    have hl := hasLaw_fst_twoStageBootstrapMeasure p.1 p.2 (Q p.1)
    symm
    calc (twoStageBootstrapMeasure p.1 p.2 (Q p.1)).real
          {z | testStatistic w p.1 (zetaMLE p.1 z.1) z.1 ≤ M}
        = ((twoStageBootstrapMeasure p.1 p.2 (Q p.1)).map Prod.fst).real
            {x | testStatistic w p.1 (zetaMLE p.1 x) x ≤ M} := by
          rw [map_measureReal_apply measurable_fst (Set.to_countable _).measurableSet]; rfl
      _ = (Q p.1).real {x | testStatistic w p.1 (zetaMLE p.1 x) x ≤ M} := by
          rw [hl.map_eq]
  have hprod := (tendsto_prob_bootstrapQuantile_and_rejection_aux
    (l := atTop ×ˢ atTop) hw_int hw_pos hs₀ hα0 hα1
    (P := fun p : ℕ × ℕ ↦ twoStageBootstrapMeasure p.1 p.2 (Q p.1))
    (b := Prod.snd) ((eventually_ge_atTop 1).prod_inr atTop)
    (Tstar := fun p z ↦ bootstrapTestStats w p.1 p.2 z.2) hunif).2.2
    (fun p z ↦ testStatistic w p.1 (zetaMLE p.1 z.1) z.1)
    (fun _ ↦ (measurable_of_countable _).aemeasurable)
    (fun _ ↦ (measurable_of_countable _).aemeasurable) hT_div_prod
  have hex : ∀ n : ℕ, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      (twoStageBootstrapMeasure n b (Q n)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 L) :=
    fun n ↦ exists_tendsto_twoStageBootstrapMeasure_rejection w n (Q n) hα0 hα1
  exact ⟨hprod, fun hb ↦ hprod.comp (tendsto_id.prodMk hb), hex,
    tendsto_limUnder_of_tendsto_prod hprod hex⟩

/-- **Conditional product-measure form of fixed-alternative bootstrap power consistency
(`main.tex:667`)**:
`∫ ω, (bootstrapResampleMeasure n b (zetaMLE n X)).real {T_n > c_{n,b}^*(α)} ∂μ → 1` both along any
`b_n → ∞` and as an iterated limit `\lim_{n \to \infty} \lim_{b \to \infty}`. -/
theorem tendsto_integral_bootstrapResampleMeasure_rejection_alternative_of_consistencyLimit_pos
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {P : Measure ℕ} [IsProbabilityMeasure P]
    (hX_int : Integrable (fun x : ℕ ↦ (x : ℝ)) P)
    {s₀ : ℝ} (hs₀ : 1 < s₀) (hΛ_pos : 0 < consistencyLimit w s₀ P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X μ) (hX_law : ∀ j, HasLaw (X j) P μ)
    (hs_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ zetaMLE n (fun j : Fin n ↦ X j.1 ω)) atTop (𝓝 s₀)) :
    (∀ {b : ℕ → ℕ}, Tendsto b atTop atTop → Tendsto (fun n ↦
      ∫ ω, (bootstrapResampleMeasure n (b n) (zetaMLE n (fun j : Fin n ↦ X j.1 ω))).real
        {Xstar | bootstrapQuantile (b n) (bootstrapTestStats w n (b n) Xstar) α <
          testStatistic w n (zetaMLE n (fun j : Fin n ↦ X j.1 ω)) (fun j : Fin n ↦ X j.1 ω)} ∂μ)
      atTop (𝓝 1)) ∧
    (∀ n ≥ 1, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      ∫ ω, (bootstrapResampleMeasure n b (zetaMLE n (fun j : Fin n ↦ X j.1 ω))).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n (fun j : Fin n ↦ X j.1 ω)) (fun j : Fin n ↦ X j.1 ω)} ∂μ)
      atTop (𝓝 L)) ∧
    Tendsto (fun n : ℕ ↦ limUnder atTop fun b : ℕ ↦
      ∫ ω, (bootstrapResampleMeasure n b (zetaMLE n (fun j : Fin n ↦ X j.1 ω))).real
        {Xstar | bootstrapQuantile b (bootstrapTestStats w n b Xstar) α <
          testStatistic w n (zetaMLE n (fun j : Fin n ↦ X j.1 ω)) (fun j : Fin n ↦ X j.1 ω)} ∂μ)
      atTop (𝓝 1) := by
  have htwo := tendsto_twoStageBootstrapMeasure_rejection_alternative_of_consistencyLimit_pos
    hw_int hw_nonneg hw_pos hX_int hs₀ hΛ_pos hα0 hα1 hindep hX_law hs_ae
  let Y : (n : ℕ) → Ω → Fin n → ℕ := fun n ω j ↦ X j.1 ω
  have hY_meas (n : ℕ) : AEMeasurable (Y n) μ :=
    aemeasurable_pi_iff.mpr fun j ↦ (hX_law j.1).aemeasurable
  have hdeg_zero : Tendsto (fun n ↦ (μ.map (Y n)).real {x | zetaMLE n x ≤ 1}) atTop (𝓝 0) :=
    tendsto_measureReal_map_of_ae_eventually_notMem hY_meas
      (fun n ↦ {x | zetaMLE n x ≤ 1}) <| by
        filter_upwards [hs_ae] with ω hω
        filter_upwards [hω.eventually (Ioi_mem_nhds hs₀)] with n hn
        exact not_le.mpr hn
  exact tendsto_integral_bootstrapResampleMeasure_of_twoStage w (P := fun _ ↦ μ) hY_meas
    hα0 hα1 htwo.1 hdeg_zero

/-- **End-to-end unconditional omnibus bootstrap consistency against every non-Zeta alternative
(`main.tex:664–668`)**:
for any probability law `P` on `ℕ` supported on `{1, 2, ...}` (`P {0} = 0`) that is not degenerate
at `1` (`P {1} < 1`), has finite first moment `E_P[X] < ∞`, and is not a Zeta distribution
(`∀ s > 1, P ≠ zipfMeasure s`), the parametric bootstrap test is consistent (`power → 1`) both
along any `b_n → ∞` and as an iterated limit `\lim_{n \to \infty} \lim_{b \to \infty}`. -/
theorem tendsto_bootstrap_rejection_alternative {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {P : Measure ℕ} [IsProbabilityMeasure P]
    (hP0 : P {0} = 0) (hP1 : P {1} < 1)
    (hX_int : Integrable (fun x : ℕ ↦ (x : ℝ)) P)
    (hP_ne : ∀ s > 1, P ≠ zipfMeasure s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X μ) (hX_law : ∀ j, HasLaw (X j) P μ) :
    (∀ {b : ℕ → ℕ}, Tendsto b atTop atTop → Tendsto (fun n ↦
      (twoStageBootstrapMeasure n (b n) (μ.map fun ω (j : Fin n) ↦ X j.1 ω)).real
        {z | bootstrapQuantile (b n) (bootstrapTestStats w n (b n) z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1})
      atTop (𝓝 1)) ∧
    (∀ n : ℕ, ∃ L : ℝ, Tendsto (fun b : ℕ ↦
      (twoStageBootstrapMeasure n b (μ.map fun ω (j : Fin n) ↦ X j.1 ω)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 L)) ∧
    Tendsto (fun n : ℕ ↦ limUnder atTop fun b : ℕ ↦
      (twoStageBootstrapMeasure n b (μ.map fun ω (j : Fin n) ↦ X j.1 ω)).real
        {z | bootstrapQuantile b (bootstrapTestStats w n b z.2) α <
          testStatistic w n (zetaMLE n z.1) z.1}) atTop (𝓝 1) := by
  have hlog_int : Integrable (fun x : ℕ ↦ Real.log (x : ℝ)) P := by
    refine hX_int.mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg x)]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
      linarith [Real.log_le_sub_one_of_pos hx_pos]
  obtain ⟨hs₀, hs_ae⟩ := ae_tendsto_zetaMLE_of_iIndepFun hP0 hP1 hlog_int hindep hX_law
  have hΛ_pos := consistencyLimit_pos_of_ne_zipfMeasure hP0 hs₀
    (hP_ne _ hs₀) hw_nonneg hw_int hw_pos
  have hres := tendsto_twoStageBootstrapMeasure_rejection_alternative_of_consistencyLimit_pos
    hw_int hw_nonneg hw_pos hX_int hs₀ hΛ_pos hα0 hα1 hindep hX_law hs_ae
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩

end UnconditionalBootstrapLevelAndPower

end Papers.arxiv_2512_24128
