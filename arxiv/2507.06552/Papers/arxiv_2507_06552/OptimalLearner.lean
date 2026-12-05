module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06552.Posterior

/-!
# Risk Decompositions and Bayes-Optimal Learners for UDA

This module formalizes Lemma 1 (`lem:key`), Theorem 1 (`thm:optimal_mn`), and Corollary 1
(`coro:optimal_infty`) from Section 3.2 and Appendices B–C of Dong, Liu, and Mao
(`arXiv:2507.06552v1`) under standard Lean axioms, together with the general measure-theoretic
sample-wise optimality theorem (`measureOptimalSampleWiseRisk_le_measureSampleWiseRisk`).

## Main declarations

- `Papers.arxiv_2507_06552.measureSampleWiseRisk_harden_eq`,
  `Papers.arxiv_2507_06552.measureOptimalSampleWiseRisk_le_measureSampleWiseRisk`:
  general measurable-space attainment and sample-wise optimality of the hardened aggregated
  posterior classifier $(\mu^{\mathrm{A}})^{\mathrm{H}}$ for arbitrary probability measures $\mu$
  and target distributions $q$.
- `Papers.arxiv_2507_06552.infiniteOverallRisk_eq_expectation_infiniteSampleWiseRisk`:
  unconditional infinite-sample risk decomposition $R(\mathscr{A}_\infty) =
  \mathbb{E}_{(p, q, f) \sim \pi} e(\mathscr{A}_\infty; p, q, f_p)$ (Lemma 1, $\infty$-version).
- `Papers.arxiv_2507_06552.overallRisk_eq_expectation_sampleWiseRisk_of_targetDist_eq`,
  `Papers.arxiv_2507_06552.overallRisk_eq_expectation_sampleWiseRisk_of_subsingleton`,
  `Papers.arxiv_2507_06552.overallRisk_eq_expectation_targetCondSampleWiseRisk`:
  finite-sample risk decomposition (Lemma 1, $(m, n)$-version) when the target distribution is
  constant across $\alpha$ (including single-pair UDA classes), plus the general target-conditioned
  decomposition for arbitrary multi-target UDA classes.
- `Papers.arxiv_2507_06552.optimalSampleWiseRisk_eq`,
  `Papers.arxiv_2507_06552.optimalSampleWiseRisk_le_sampleWiseRisk`,
  `Papers.arxiv_2507_06552.overallRisk_optimalLearner_le_of_targetDist_eq`,
  `Papers.arxiv_2507_06552.overallRisk_optimalLearner_le_of_subsingleton`:
  Theorem 1 (`thm:optimal_mn`),
  closed-form $e^*(s_{m,n}, q) = 1 - \mathbb{E}_{x \sim q} \max_y \rho^{\mathrm{A}}(y \mid x,
  s_{m,n})$, sample-wise optimality, and overall optimality under shared target distributions.
- `Papers.arxiv_2507_06552.optimalInfiniteSampleWiseRisk_eq`,
  `Papers.arxiv_2507_06552.optimalInfiniteSampleWiseRisk_le_infiniteSampleWiseRisk`,
  `Papers.arxiv_2507_06552.infiniteOverallRisk_optimalInfiniteLearner_le`: Corollary 1
  (`coro:optimal_infty`), closed-form $e^*(p, q, f_p)$, sample-wise optimality, and unconditional
  overall optimality of $\mathscr{A}^*_\infty$.

## Source correspondence

- Section 3.2 (`sec/3opt.tex`), Lemma 1 (`lem:key`), Appendix B (`apx:decp`):
  `infiniteOverallRisk_eq_expectation_infiniteSampleWiseRisk`,
  `overallRisk_eq_expectation_sampleWiseRisk_of_targetDist_eq`,
  `overallRisk_eq_expectation_sampleWiseRisk_of_subsingleton`,
  `overallRisk_eq_expectation_targetCondSampleWiseRisk`.
- Section 3.2 (`sec/3opt.tex`), Theorem 1 (`thm:optimal_mn`), Appendix C (`apx:optimal`):
  `optimalSampleWiseRisk_eq`, `optimalSampleWiseRisk_le_sampleWiseRisk`,
  `overallRisk_optimalLearner_le_of_targetDist_eq`,
  `overallRisk_optimalLearner_le_of_subsingleton`,
  `measureOptimalSampleWiseRisk_le_measureSampleWiseRisk`.
- Section 3.2 (`sec/3opt.tex`), Corollary 1 (`coro:optimal_infty`), Appendix C (`apx:optimal`):
  `optimalInfiniteSampleWiseRisk_eq`, `optimalInfiniteSampleWiseRisk_le_infiniteSampleWiseRisk`,
  `infiniteOverallRisk_optimalInfiniteLearner_le`.

## Formalization Notes

- Multi-target counterexamples refuting the unconditioned finite-sample Lemma 1 identity and the
  unconditioned overall optimality of `optimalLearner` for multi-target UDA classes are formalized
  in `Papers.arxiv_2507_06552.DecompositionCounterexample`.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_06552

variable {α X Y Θ Ξ : Type*} {m n : ℕ}

/-! ### General Measure-Theoretic Sample-Wise Optimality -/

private theorem measureReal_ne_eq_one_sub_aggregateClassifierMeas
    [MeasurableSpace Θ] [Fintype Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (x : X) (y : Y) :
    μ.real {θ : Θ | F θ x ≠ y} = 1 - (aggregateClassifierMeas μ F hF x y).toReal := by
  have hcompl : {θ : Θ | F θ x ≠ y} = {θ : Θ | F θ x = y}ᶜ := by ext θ; simp
  rw [hcompl, Measure.real, measure_compl (hF x y) (measure_ne_top μ _), measure_univ,
    ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      ENNReal.one_ne_top,
    ENNReal.toReal_one, aggregateClassifierMeas_toReal, Measure.real]

/-- The deterministic hardened aggregated posterior classifier
$(\mu^{\mathrm{A}})^{\mathrm{H}}$ attains `measureOptimalSampleWiseRisk μ F hF q` whenever
`x ↦ max_y μ^A(y | x)` is `q`-integrable. -/
theorem measureSampleWiseRisk_harden_eq
    [MeasurableSpace Θ] [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y})
    (q : Measure X) [IsProbabilityMeasure q]
    (hIntOpt : Integrable (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal)) q) :
    measureSampleWiseRisk μ F (Measure.dirac ())
        (fun _ ↦ hardenClassifier (aggregateClassifierMeas μ F hF)) q =
      measureOptimalSampleWiseRisk μ F hF q := by
  rw [measureSampleWiseRisk_def, measureOptimalSampleWiseRisk_def]
  have hinner : ∀ x : X,
      (∫ _ : Unit,
        μ.real {θ : Θ | F θ x ≠ hardenClassifier (aggregateClassifierMeas μ F hF) x}
          ∂(Measure.dirac ())) =
        1 - Finset.univ.sup' Finset.univ_nonempty
          (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal) := by
    intro x
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul,
      measureReal_ne_eq_one_sub_aggregateClassifierMeas, hardenClassifier_prob_eq_sup']
  simp_rw [hinner]
  rw [integral_sub (integrable_const (1 : ℝ)) hIntOpt, integral_const, smul_eq_mul,
    probReal_univ, mul_one]

/-- General measure-theoretic sample-wise optimality: under integrability of the pointwise
probabilities and errors, the hardened aggregated classifier achieves at least as small a
`measureSampleWiseRisk` as any measurable learner output `ν`. -/
theorem measureOptimalSampleWiseRisk_le_measureSampleWiseRisk
    [MeasurableSpace Θ] [MeasurableSpace Ξ] [MeasurableSpace X]
    [Fintype Y] [Nonempty Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y})
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (G : Ξ → X → Y)
    (q : Measure X) [IsProbabilityMeasure q]
    (hIntOpt : Integrable (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal)) q)
    (hIntG : Integrable (fun x ↦ ∫ ξ, μ.real {θ : Θ | F θ x ≠ G ξ x} ∂ν) q)
    (hMeasG : ∀ x : X, Integrable (fun ξ ↦ μ.real {θ : Θ | F θ x ≠ G ξ x}) ν) :
    measureOptimalSampleWiseRisk μ F hF q ≤ measureSampleWiseRisk μ F ν G q := by
  rw [measureOptimalSampleWiseRisk_def, measureSampleWiseRisk_def]
  have hsub :
      1 - ∫ x, Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal) ∂q =
      ∫ x, (1 - Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal)) ∂q := by
    rw [integral_sub (integrable_const (1 : ℝ)) hIntOpt, integral_const, smul_eq_mul,
      probReal_univ, mul_one]
  rw [hsub]
  refine integral_mono ((integrable_const (1 : ℝ)).sub hIntOpt) hIntG fun x ↦ ?_
  have hconst :
      (1 - Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal)) =
      ∫ _ : Ξ, (1 - Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal)) ∂ν := by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [hconst]
  refine integral_mono (integrable_const _) (hMeasG x) fun ξ ↦ ?_
  rw [measureReal_ne_eq_one_sub_aggregateClassifierMeas]
  exact sub_le_sub_left
    (Finset.le_sup' (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal)
      (Finset.mem_univ (G ξ x)))
    1

/-! ### Lemma 1: Risk Decompositions (Finite-Sample and Infinite-Sample) -/

section Decompositions
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Infinite-sample risk decomposition (Lemma 1, $\infty$-version): for every UDA class $\pi$ and
every infinite-sample learner $\mathscr{A}_\infty$, the overall target domain risk
$R(\mathscr{A}_\infty)$ equals the expectation of the infinite-sample sample-wise risk
$e(\mathscr{A}_\infty; p_a, q_a, f_{p_a})$. -/
theorem infiniteOverallRisk_eq_expectation_infiniteSampleWiseRisk
    (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) :
    infiniteOverallRisk π A =
      ∑ a : α, ∑ f : X → Y,
        (π.prior (a, f)).toReal *
          infiniteSampleWiseRisk π A a (restrictToSupport (π.sourceDist a) f) := by
  simp only [infiniteOverallRisk_def, infiniteLearnerInstanceRisk_def,
    infiniteSampleWiseRisk_eq_sum_targetRisk]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_); symm
  trans (∑ f' : X → Y, ∑ f : X → Y,
    (π.prior (a, f)).toReal *
      ((infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f) f').toReal *
        ∑ g : X → Y, (A a (restrictToSupport (π.sourceDist a) f) g).toReal *
          targetRisk (π.targetDist a) f' g))
  · rw [← Finset.sum_comm]; exact Finset.sum_congr rfl (fun f _ ↦ Finset.mul_sum _ _ _)
  · refine Finset.sum_congr rfl (fun f' _ ↦ ?_)
    have hterm : ∀ f : X → Y,
        (π.prior (a, f)).toReal *
          ((infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f) f').toReal *
            ∑ g : X → Y, (A a (restrictToSupport (π.sourceDist a) f) g).toReal *
              targetRisk (π.targetDist a) f' g) =
        (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f') f).toReal *
          ((π.prior (a, f')).toReal *
            ∑ g : X → Y, (A a (restrictToSupport (π.sourceDist a) f') g).toReal *
              targetRisk (π.targetDist a) f' g) := fun f ↦ by
      have h1 := prior_mul_infinitePosteriorClassifier_congr_obs π a f f'
        (fun fp ↦ ∑ g : X → Y, (A a fp g).toReal * targetRisk (π.targetDist a) f' g)
      linarith
    rw [Finset.sum_congr rfl (fun f _ ↦ hterm f), ← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- Finite-sample risk decomposition (Lemma 1, $(m, n)$-version) when the target distribution is
constant across $\alpha$: $R(\mathscr{A}_{m,n}) = \mathbb{E}_{(p, q, f) \sim \pi}
\mathbb{E}_{s_{m,n} \sim (p, q, f)} e(\mathscr{A}_{m,n}; s_{m,n}, q)$. -/
theorem overallRisk_eq_expectation_sampleWiseRisk_of_targetDist_eq
    (π : UDAClass α X Y) (A : Learner X Y m n)
    (hq : ∀ a b : α, π.targetDist a = π.targetDist b) :
    overallRisk π A =
      ∑ a : α, ∑ f : X → Y, (π.prior (a, f)).toReal *
        ∑ s : UDASample X Y m n,
          sampleProb (π.sourceDist a) (π.targetDist a) f s *
            sampleWiseRisk π A s (π.targetDist a) := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    have hq₀ : ∀ a : α, π.targetDist a = π.targetDist a₀ := fun a ↦ hq a a₀
    simp only [overallRisk_def, learnerInstanceRisk_def]
    have hswap : ∀ Φ : (X → Y) → UDASample X Y m n → ℝ,
        (∑ a : α, ∑ f : X → Y, (π.prior (a, f)).toReal *
          ∑ s : UDASample X Y m n, sampleProb (π.sourceDist a) (π.targetDist a) f s * Φ f s) =
        ∑ s : UDASample X Y m n, ∑ f : X → Y, (∑ a : α, jointSampleWeight π a f s) * Φ f s := by
      intro Φ
      trans (∑ a : α, ∑ s : UDASample X Y m n, ∑ f : X → Y, jointSampleWeight π a f s * Φ f s)
      · refine Finset.sum_congr rfl (fun a _ ↦ ?_); rw [← Finset.sum_comm]
        refine Finset.sum_congr rfl (fun f _ ↦ ?_); rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s _ ↦ by rw [jointSampleWeight_def, mul_assoc])
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun s _ ↦ ?_)
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun f _ ↦ (Finset.sum_mul _ _ _).symm)
    have hL : (∑ a : α, ∑ f : X → Y, (π.prior (a, f)).toReal *
        ∑ s : UDASample X Y m n, sampleProb (π.sourceDist a) (π.targetDist a) f s *
          ∑ g : X → Y, (A s g).toReal * targetRisk (π.targetDist a) f g) =
      ∑ s : UDASample X Y m n, ∑ f : X → Y, (∑ a : α, jointSampleWeight π a f s) *
        ∑ g : X → Y, (A s g).toReal * targetRisk (π.targetDist a₀) f g := by
      refine Eq.trans (Finset.sum_congr rfl (fun a _ ↦ ?_)) (hswap _)
      refine Finset.sum_congr rfl (fun f _ ↦ congr_arg ((π.prior (a, f)).toReal * ·) ?_)
      exact Finset.sum_congr rfl (fun s _ ↦ by rw [hq₀ a])
    have hR : (∑ a : α, ∑ f : X → Y, (π.prior (a, f)).toReal *
        ∑ s : UDASample X Y m n, sampleProb (π.sourceDist a) (π.targetDist a) f s *
          sampleWiseRisk π A s (π.targetDist a)) =
      ∑ s : UDASample X Y m n, ∑ f : X → Y, (∑ a : α, jointSampleWeight π a f s) *
        sampleWiseRisk π A s (π.targetDist a₀) := by
      refine Eq.trans (Finset.sum_congr rfl (fun a _ ↦ ?_)) (hswap _)
      refine Finset.sum_congr rfl (fun f _ ↦ congr_arg ((π.prior (a, f)).toReal * ·) ?_)
      exact Finset.sum_congr rfl (fun s _ ↦ by rw [hq₀ a])
    rw [hL, hR]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    rw [← Finset.sum_mul, Finset.sum_comm, ← sampleMarginalWeight_def,
      sampleWiseRisk_eq_sum_targetRisk, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f _ ↦ ?_)
    rw [← mul_assoc, mul_comm (sampleMarginalWeight π s),
      posteriorClassifier_toReal_mul_sampleMarginalWeight]
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [overallRisk_def]

/-- Finite-sample risk decomposition (Lemma 1, $(m, n)$-version) when `[Subsingleton α]` (a single
source-target distribution pair $(p, q)$). -/
theorem overallRisk_eq_expectation_sampleWiseRisk_of_subsingleton [Subsingleton α]
    (π : UDAClass α X Y) (A : Learner X Y m n) :
    overallRisk π A =
      ∑ a : α, ∑ f : X → Y, (π.prior (a, f)).toReal *
        ∑ s : UDASample X Y m n,
          sampleProb (π.sourceDist a) (π.targetDist a) f s *
            sampleWiseRisk π A s (π.targetDist a) :=
  overallRisk_eq_expectation_sampleWiseRisk_of_targetDist_eq π A
    (fun a b ↦ congr_arg π.targetDist (Subsingleton.elim a b))

/-- General target-conditioned finite-sample risk decomposition for arbitrary UDA classes $\pi$:
$R(\mathscr{A}_{m,n})$ equals the expected target-conditioned sample-wise risk. -/
theorem overallRisk_eq_expectation_targetCondSampleWiseRisk
    (π : UDAClass α X Y) (A : Learner X Y m n) :
    overallRisk π A =
      ∑ a : α, ∑ f : X → Y, (π.prior (a, f)).toReal *
        ∑ s : UDASample X Y m n,
          sampleProb (π.sourceDist a) (π.targetDist a) f s *
            targetCondSampleWiseRisk π A a s := by
  simp only [overallRisk_def, learnerInstanceRisk_def]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  have hswap : ∀ Φ : (X → Y) → UDASample X Y m n → ℝ,
      (∑ f : X → Y, (π.prior (a, f)).toReal *
        ∑ s : UDASample X Y m n, sampleProb (π.sourceDist a) (π.targetDist a) f s * Φ f s) =
      ∑ s : UDASample X Y m n, ∑ f : X → Y, jointSampleWeight π a f s * Φ f s := by
    intro Φ; rw [← Finset.sum_comm]; refine Finset.sum_congr rfl (fun f _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ ↦ by rw [jointSampleWeight_def, mul_assoc])
  rw [hswap, hswap]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  rw [← Finset.sum_mul, ← instanceSampleMarginalWeight_def,
    targetCondSampleWiseRisk_eq_sum_targetRisk, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f _ ↦ ?_)
  rw [← mul_assoc, mul_comm (instanceSampleMarginalWeight π a s),
    targetCondPosteriorClassifier_toReal_mul_instanceSampleMarginalWeight]

end Decompositions

/-! ### Theorem 1 and Corollary 1: Bayes-Optimal Learners and Optimal Sample-Wise Risks -/

section OptimalInfiniteLearners
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

private theorem posteriorDisagreement_pure_hardenClassifier_eq
    (ρ : PMF (X → Y)) (q : PMF X) :
    posteriorDisagreement ρ (PMF.pure (hardenClassifier (aggregateClassifier ρ))) q =
      1 - ∑ x : X, (q x).toReal *
        Finset.univ.sup' Finset.univ_nonempty
          (fun y ↦ (aggregateClassifier ρ x y).toReal) := by
  rw [posteriorDisagreement_eq_one_sub_aggregateClassifier]
  refine congr_arg (1 - ·) (Finset.sum_congr rfl (fun x _ ↦ congr_arg ((q x).toReal * ·) ?_))
  rw [Finset.sum_eq_single (hardenClassifier (aggregateClassifier ρ))]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hardenClassifier_prob_eq_sup']
  · intro g _ hg; simp [PMF.pure_apply, hg]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem posteriorDisagreement_pure_hardenClassifier_le
    (ρ μ : PMF (X → Y)) (q : PMF X) :
    posteriorDisagreement ρ (PMF.pure (hardenClassifier (aggregateClassifier ρ))) q ≤
      posteriorDisagreement ρ μ q := by
  rw [posteriorDisagreement_pure_hardenClassifier_eq,
    posteriorDisagreement_eq_one_sub_aggregateClassifier]
  refine sub_le_sub_left ?_ 1
  refine Finset.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  calc
    ∑ g : X → Y, (μ g).toReal * (aggregateClassifier ρ x (g x)).toReal ≤
        ∑ g : X → Y, (μ g).toReal *
          Finset.univ.sup' Finset.univ_nonempty
            (fun y ↦ (aggregateClassifier ρ x y).toReal) :=
      Finset.sum_le_sum (fun g _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun y ↦ (aggregateClassifier ρ x y).toReal) (Finset.mem_univ (g x)))
        ENNReal.toReal_nonneg)
    _ = Finset.univ.sup' Finset.univ_nonempty
          (fun y ↦ (aggregateClassifier ρ x y).toReal) := by
      rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- Closed-form optimal infinite-sample sample-wise risk (Corollary 1, `coro:optimal_infty`):
$e^*(p_a, q_a, \hat{f}) = 1 - \mathbb{E}_{x \sim q_a} \max_{y \in \mathcal{Y}}
\rho^{\mathrm{A}}(y \mid x, p_a, q_a, \hat{f})$. -/
theorem optimalInfiniteSampleWiseRisk_eq (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    optimalInfiniteSampleWiseRisk π a fp =
      1 - ∑ x : X, (π.targetDist a x).toReal *
        Finset.univ.sup' Finset.univ_nonempty
          (fun y ↦ (aggregateClassifier (infinitePosteriorClassifier π a fp) x y).toReal) := by
  rw [optimalInfiniteSampleWiseRisk_def, infiniteSampleWiseRisk_def, optimalInfiniteLearner_def,
    infinitePosteriorHardenedClassifier_def, infinitePosteriorAggregatedClassifier_def]
  exact posteriorDisagreement_pure_hardenClassifier_eq
    (infinitePosteriorClassifier π a fp) (π.targetDist a)

/-- Sample-wise optimality of $\mathscr{A}^*_\infty$ (Corollary 1, `coro:optimal_infty`): for every
infinite-sample learner $\mathscr{A}_\infty$ and infinite-sample observation $(a, \hat{f})$,
$e^*(p_a, q_a, \hat{f}) \le e(\mathscr{A}_\infty; p_a, q_a, \hat{f})$. -/
theorem optimalInfiniteSampleWiseRisk_le_infiniteSampleWiseRisk
    (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    optimalInfiniteSampleWiseRisk π a fp ≤ infiniteSampleWiseRisk π A a fp := by
  rw [optimalInfiniteSampleWiseRisk_def, infiniteSampleWiseRisk_def, infiniteSampleWiseRisk_def,
    optimalInfiniteLearner_def, infinitePosteriorHardenedClassifier_def,
    infinitePosteriorAggregatedClassifier_def]
  exact posteriorDisagreement_pure_hardenClassifier_le
    (infinitePosteriorClassifier π a fp) (A a fp) (π.targetDist a)

end OptimalInfiniteLearners

section OptimalLearners
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Closed-form optimal finite-sample sample-wise risk (Theorem 1, `thm:optimal_mn`):
$e^*(s_{m,n}, q) = 1 - \mathbb{E}_{x \sim q} \max_{y \in \mathcal{Y}}
\rho^{\mathrm{A}}(y \mid x, s_{m,n})$. -/
theorem optimalSampleWiseRisk_eq (π : UDAClass α X Y) (s : UDASample X Y m n) (q : PMF X) :
    optimalSampleWiseRisk π s q =
      1 - ∑ x : X, (q x).toReal *
        Finset.univ.sup' Finset.univ_nonempty
          (fun y ↦ (aggregateClassifier (posteriorClassifier π s) x y).toReal) := by
  rw [optimalSampleWiseRisk_def, sampleWiseRisk_def, optimalLearner_def,
    posteriorHardenedClassifier_def, posteriorAggregatedClassifier_def]
  exact posteriorDisagreement_pure_hardenClassifier_eq (posteriorClassifier π s) q

/-- Sample-wise optimality of $\mathscr{A}^*_{m,n}$ (Theorem 1, `thm:optimal_mn`): for every
learner $\mathscr{A}_{m,n}$, sample $s_{m,n}$, and target distribution $q$,
$e^*(s_{m,n}, q) \le e(\mathscr{A}_{m,n}; s_{m,n}, q)$. -/
theorem optimalSampleWiseRisk_le_sampleWiseRisk
    (π : UDAClass α X Y) (A : Learner X Y m n) (s : UDASample X Y m n) (q : PMF X) :
    optimalSampleWiseRisk π s q ≤ sampleWiseRisk π A s q := by
  rw [optimalSampleWiseRisk_def, sampleWiseRisk_def, sampleWiseRisk_def, optimalLearner_def,
    posteriorHardenedClassifier_def, posteriorAggregatedClassifier_def]
  exact posteriorDisagreement_pure_hardenClassifier_le (posteriorClassifier π s) (A s) q

/-- Overall optimality of $\mathscr{A}^*_{m,n}$ (Theorem 1, `thm:optimal_mn`) when the target
distribution is constant across $\alpha$: $R(\mathscr{A}^*_{m,n}) \le R(\mathscr{A}_{m,n})$ for
every learner $\mathscr{A}_{m,n}$. -/
theorem overallRisk_optimalLearner_le_of_targetDist_eq
    (π : UDAClass α X Y) (A : Learner X Y m n)
    (hq : ∀ a b : α, π.targetDist a = π.targetDist b) :
    overallRisk π (optimalLearner π : Learner X Y m n) ≤ overallRisk π A := by
  rw [overallRisk_eq_expectation_sampleWiseRisk_of_targetDist_eq π (optimalLearner π) hq,
    overallRisk_eq_expectation_sampleWiseRisk_of_targetDist_eq π A hq]
  refine Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (fun f _ ↦
    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg))
  refine Finset.sum_le_sum (fun s _ ↦
    mul_le_mul_of_nonneg_left ?_ (sampleProb_nonneg (π.sourceDist a) (π.targetDist a) f s))
  rw [← optimalSampleWiseRisk_def]
  exact optimalSampleWiseRisk_le_sampleWiseRisk π A s (π.targetDist a)

/-- Overall optimality of $\mathscr{A}^*_{m,n}$ (Theorem 1, `thm:optimal_mn`) when
`[Subsingleton α]` (a single source-target distribution pair). -/
theorem overallRisk_optimalLearner_le_of_subsingleton [Subsingleton α]
    (π : UDAClass α X Y) (A : Learner X Y m n) :
    overallRisk π (optimalLearner π : Learner X Y m n) ≤ overallRisk π A :=
  overallRisk_optimalLearner_le_of_targetDist_eq π A
    (fun a b ↦ congr_arg π.targetDist (Subsingleton.elim a b))

/-- Overall optimality of $\mathscr{A}^*_\infty$ (Corollary 1, `coro:optimal_infty`): for every
UDA class $\pi$ and every infinite-sample learner $\mathscr{A}_\infty$,
$R(\mathscr{A}^*_\infty) \le R(\mathscr{A}_\infty)$. -/
theorem infiniteOverallRisk_optimalInfiniteLearner_le
    (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) :
    infiniteOverallRisk π (optimalInfiniteLearner π) ≤ infiniteOverallRisk π A := by
  rw [infiniteOverallRisk_eq_expectation_infiniteSampleWiseRisk π (optimalInfiniteLearner π),
    infiniteOverallRisk_eq_expectation_infiniteSampleWiseRisk π A]
  refine Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (fun f _ ↦
    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg))
  rw [← optimalInfiniteSampleWiseRisk_def]
  exact optimalInfiniteSampleWiseRisk_le_infiniteSampleWiseRisk
    π A a (restrictToSupport (π.sourceDist a) f)

end OptimalLearners

end Papers.arxiv_2507_06552

end
