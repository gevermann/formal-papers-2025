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

public import Papers.arxiv_2507_06552.Defs

/-!
# Posterior Classifier Distributions, Sample-Wise Risks, PTLU, and EPTLU

This module defines the finite-sample and infinite-sample posterior distributions over hard
classifiers, sample-wise risks, optimal Bayes classifiers, Posterior Target Label Uncertainty
(PTLU), and Empirical Posterior Target Label Uncertainty (EPTLU) from Sections 3.1–3.3 and 5.1 of
Dong, Liu, and Mao (`arXiv:2507.06552v1`), together with exact bridges to the measure-theoretic
definitions in `Papers.arxiv_2507_06552.Defs`.

## Main declarations

- `Papers.arxiv_2507_06552.sampleMarginalWeight`, `Papers.arxiv_2507_06552.posteriorWeight`,
  `Papers.arxiv_2507_06552.posteriorClassifier`,
  `Papers.arxiv_2507_06552.posteriorAggregatedClassifier`,
  `Papers.arxiv_2507_06552.posteriorHardenedClassifier`,
  `Papers.arxiv_2507_06552.optimalLearner`: finite-sample posterior $\rho(\cdot \mid s_{m,n})$,
  aggregated/hardened classifiers $\rho^{\mathrm{A}}$, $(\rho^{\mathrm{A}})^{\mathrm{H}}$, and
  optimal learner $\mathscr{A}^*_{m,n}$.
- `Papers.arxiv_2507_06552.infiniteJointWeight`,
  `Papers.arxiv_2507_06552.infiniteMarginalWeight`,
  `Papers.arxiv_2507_06552.infinitePosteriorWeight`,
  `Papers.arxiv_2507_06552.infinitePosteriorClassifier`,
  `Papers.arxiv_2507_06552.infinitePosteriorAggregatedClassifier`,
  `Papers.arxiv_2507_06552.infinitePosteriorHardenedClassifier`,
  `Papers.arxiv_2507_06552.optimalInfiniteLearner`: infinite-sample posterior
  $\rho_\infty(\cdot \mid p_a, q_a, \hat{f})$ and optimal learner $\mathscr{A}^*_\infty$.
- `Papers.arxiv_2507_06552.instanceSampleMarginalWeight`,
  `Papers.arxiv_2507_06552.targetCondPosteriorWeight`,
  `Papers.arxiv_2507_06552.targetCondPosteriorClassifier`,
  `Papers.arxiv_2507_06552.targetCondSampleWiseRisk`: target-conditioned posterior and
  sample-wise risk $\pi_{F \mid P, Q, S}(\cdot \mid p_a, q_a, s_{m,n})$.
- `Papers.arxiv_2507_06552.sampleWiseRisk`,
  `Papers.arxiv_2507_06552.infiniteSampleWiseRisk`,
  `Papers.arxiv_2507_06552.optimalSampleWiseRisk`,
  `Papers.arxiv_2507_06552.optimalInfiniteSampleWiseRisk`: sample-wise risks and optimal
  sample-wise risks with measure-theoretic bridges.
- `Papers.arxiv_2507_06552.ptlu`, `Papers.arxiv_2507_06552.infinitePtlu`,
  `Papers.arxiv_2507_06552.eptlu`: PTLU $U(s_{m,n}, q)$, infinite-sample PTLU $U(p, q, f_p)$,
  and EPTLU $\widetilde{U}(s_{m,n})$, plus bridges to `ptluMeas` and `eptluMeas`.

## Source correspondence

- Section 3.1 (`sec/3opt.tex`, Equations (10)–(13)): `sampleMarginalWeight`, `posteriorWeight`,
  `posteriorClassifier`, `infiniteJointWeight`, `infiniteMarginalWeight`, `infinitePosteriorWeight`,
  `infinitePosteriorClassifier`.
- Section 3.2 (`sec/3opt.tex`, Equations (14)–(21)): `posteriorAggregatedClassifier`,
  `posteriorHardenedClassifier`, `optimalLearner`, `infinitePosteriorAggregatedClassifier`,
  `infinitePosteriorHardenedClassifier`, `optimalInfiniteLearner`, `sampleWiseRisk`,
  `infiniteSampleWiseRisk`, `optimalSampleWiseRisk`, `optimalInfiniteSampleWiseRisk`.
- Section 3.3 (`sec/3opt.tex`, Equations (22)–(23)) and Section 5.1 (`sec/5EPTLU.tex`,
  Equation (28)): `ptlu`, `infinitePtlu`, `eptlu`.

## Formalization Notes

- For general multi-target UDA classes, the unconditioned posterior `posteriorClassifier` differs
  from `targetCondPosteriorClassifier` needed in the exact finite-sample risk decomposition; both
  are provided explicitly here.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_06552

variable {α X Y : Type*} {m n : ℕ}

private theorem pmf_toReal_le_one (p : PMF α) (a : α) : (p a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)

/-! ### Finite-Sample Marginal Weights and Classifier Posterior -/

section FinitePosterior
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The marginal sample probability $\pi_S(s_{m,n}) = \sum_{a, f} \pi_{PQFS}(p_a, q_a, f, s_{m,n})$.
-/
def sampleMarginalWeight (π : UDAClass α X Y) (s : UDASample X Y m n) : ℝ :=
  ∑ a : α, ∑ f : X → Y, jointSampleWeight π a f s

/-- Definitional unfolding of `sampleMarginalWeight`. -/
theorem sampleMarginalWeight_def (π : UDAClass α X Y) (s : UDASample X Y m n) :
    sampleMarginalWeight π s = ∑ a : α, ∑ f : X → Y, jointSampleWeight π a f s := by rfl

/-- `sampleMarginalWeight` is nonnegative. -/
theorem sampleMarginalWeight_nonneg (π : UDAClass α X Y) (s : UDASample X Y m n) :
    0 ≤ sampleMarginalWeight π s :=
  Finset.sum_nonneg (fun a _ ↦ Finset.sum_nonneg (fun f _ ↦ jointSampleWeight_nonneg π a f s))

/-- Marginal sample weights sum to `1` over all $(m, n)$-samples. -/
@[simp] theorem sum_sampleMarginalWeight (π : UDAClass α X Y) (m n : ℕ) :
    ∑ s : UDASample X Y m n, sampleMarginalWeight π s = 1 := by
  simp only [sampleMarginalWeight_def]; rw [Finset.sum_comm]
  have h1 : ∀ a : α, (∑ s : UDASample X Y m n, ∑ f : X → Y, jointSampleWeight π a f s) =
      ∑ f : X → Y, (π.prior (a, f)).toReal := fun a ↦ by rw [Finset.sum_comm]; simp
  simp_rw [h1, sum_prior_pair]

/-- If `sampleMarginalWeight π s = 0`, every joint sample weight at `s` vanishes. -/
theorem jointSampleWeight_eq_zero_of_sampleMarginalWeight_eq_zero
    {π : UDAClass α X Y} {s : UDASample X Y m n} (hs : sampleMarginalWeight π s = 0)
    (a : α) (f : X → Y) : jointSampleWeight π a f s = 0 := by
  have h1 : ∑ f' : X → Y, jointSampleWeight π a f' s = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ ↦
      Finset.sum_nonneg (fun f' _ ↦ jointSampleWeight_nonneg π a' f' s))).mp hs a
      (Finset.mem_univ a)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun f' _ ↦
    jointSampleWeight_nonneg π a f' s)).mp h1 f (Finset.mem_univ f)

/-- The posterior probability weight
$\rho(f \mid s_{m,n}) = \frac{\sum_a \pi_{PQFS}(p_a, q_a, f, s_{m,n})}{\pi_S(s_{m,n})}$
of classifier $f$ given sample $s_{m,n}$. -/
def posteriorWeight (π : UDAClass α X Y) (s : UDASample X Y m n) (f : X → Y) : ℝ :=
  (∑ a : α, jointSampleWeight π a f s) / sampleMarginalWeight π s

/-- Definitional unfolding of `posteriorWeight`. -/
theorem posteriorWeight_def (π : UDAClass α X Y) (s : UDASample X Y m n) (f : X → Y) :
    posteriorWeight π s f = (∑ a : α, jointSampleWeight π a f s) / sampleMarginalWeight π s := by
  rfl

/-- `posteriorWeight` is nonnegative. -/
theorem posteriorWeight_nonneg (π : UDAClass α X Y) (s : UDASample X Y m n) (f : X → Y) :
    0 ≤ posteriorWeight π s f :=
  div_nonneg (Finset.sum_nonneg (fun a _ ↦ jointSampleWeight_nonneg π a f s))
    (sampleMarginalWeight_nonneg π s)

/-- Posterior weights sum to `1` when `0 < sampleMarginalWeight π s`. -/
theorem sum_posteriorWeight (π : UDAClass α X Y) {s : UDASample X Y m n}
    (hs : 0 < sampleMarginalWeight π s) : ∑ f : X → Y, posteriorWeight π s f = 1 := by
  simp only [posteriorWeight_def, ← Finset.sum_div]
  rw [Finset.sum_comm]; exact div_self (ne_of_gt hs)

end FinitePosterior

section FinitePosteriorPMF
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- The posterior distribution $\rho(\cdot \mid s_{m,n}) \in \Delta(\mathcal{F})$ over hard
classifiers conditioned on an observed $(m, n)$-sample $s_{m,n}$ (falling back to a point mass on a
default constant classifier on zero-probability samples). -/
def posteriorClassifier (π : UDAClass α X Y) (s : UDASample X Y m n) : PMF (X → Y) :=
  if hs : 0 < sampleMarginalWeight π s then
    pmfOfRealWeights (posteriorWeight π s) (posteriorWeight_nonneg π s) (sum_posteriorWeight π hs)
  else
    PMF.pure (fun _ ↦ Classical.arbitrary Y)

/-- Definitional unfolding of `posteriorClassifier`. -/
theorem posteriorClassifier_def (π : UDAClass α X Y) (s : UDASample X Y m n) :
    posteriorClassifier π s =
      if hs : 0 < sampleMarginalWeight π s then
        pmfOfRealWeights (posteriorWeight π s)
          (posteriorWeight_nonneg π s) (sum_posteriorWeight π hs)
      else
        PMF.pure (fun _ ↦ Classical.arbitrary Y) := by rfl

/-- Evaluation of `posteriorClassifier` when `0 < sampleMarginalWeight π s`. -/
@[simp] theorem posteriorClassifier_toReal_of_pos (π : UDAClass α X Y) {s : UDASample X Y m n}
    (hs : 0 < sampleMarginalWeight π s) (f : X → Y) :
    (posteriorClassifier π s f).toReal = posteriorWeight π s f := by
  simp [posteriorClassifier_def, hs]

/-- Unconditional Bayes product rule for the finite-sample posterior:
$\rho(f \mid s_{m,n}) \pi_S(s_{m,n}) = \sum_a \pi_{PQFS}(p_a, q_a, f, s_{m,n})$ for every sample
$s_{m,n}$. -/
theorem posteriorClassifier_toReal_mul_sampleMarginalWeight
    (π : UDAClass α X Y) (s : UDASample X Y m n) (f : X → Y) :
    (posteriorClassifier π s f).toReal * sampleMarginalWeight π s =
      ∑ a : α, jointSampleWeight π a f s := by
  by_cases hs : 0 < sampleMarginalWeight π s
  · rw [posteriorClassifier_toReal_of_pos π hs, posteriorWeight_def,
      div_mul_cancel₀ _ (ne_of_gt hs)]
  · have hs0 : sampleMarginalWeight π s = 0 :=
      le_antisymm (not_lt.mp hs) (sampleMarginalWeight_nonneg π s)
    rw [hs0, mul_zero]; symm
    exact Finset.sum_eq_zero (fun a _ ↦
      jointSampleWeight_eq_zero_of_sampleMarginalWeight_eq_zero hs0 a f)

/-- The posterior aggregated soft classifier $\rho^{\mathrm{A}}(\cdot \mid \cdot, s_{m,n})$ given an
observed $(m, n)$-sample $s_{m,n}$. -/
def posteriorAggregatedClassifier (π : UDAClass α X Y)
    (s : UDASample X Y m n) : SoftClassifier X Y :=
  aggregateClassifier (posteriorClassifier π s)

/-- Definitional unfolding of `posteriorAggregatedClassifier`. -/
theorem posteriorAggregatedClassifier_def (π : UDAClass α X Y) (s : UDASample X Y m n) :
    posteriorAggregatedClassifier π s = aggregateClassifier (posteriorClassifier π s) := by rfl

/-- The posterior hardened classifier $(\rho^{\mathrm{A}})^{\mathrm{H}}(\cdot \mid s_{m,n})$ given
an observed $(m, n)$-sample $s_{m,n}$. -/
def posteriorHardenedClassifier (π : UDAClass α X Y) (s : UDASample X Y m n) : X → Y :=
  hardenClassifier (posteriorAggregatedClassifier π s)

/-- Definitional unfolding of `posteriorHardenedClassifier`. -/
theorem posteriorHardenedClassifier_def (π : UDAClass α X Y) (s : UDASample X Y m n) :
    posteriorHardenedClassifier π s = hardenClassifier (posteriorAggregatedClassifier π s) := by
  rfl

/-- The Bayes-optimal finite-sample learner $\mathscr{A}^*_{m,n}$, which deterministically returns
the hardened posterior aggregated classifier $(\rho^{\mathrm{A}})^{\mathrm{H}}(\cdot \mid s_{m,n})$
on every sample $s_{m,n}$. -/
def optimalLearner (π : UDAClass α X Y) : Learner X Y m n :=
  fun s ↦ PMF.pure (posteriorHardenedClassifier π s)

/-- Definitional unfolding of `optimalLearner`. -/
theorem optimalLearner_def (π : UDAClass α X Y) (s : UDASample X Y m n) :
    optimalLearner π s = PMF.pure (posteriorHardenedClassifier π s) := by rfl

end FinitePosteriorPMF

/-! ### Infinite-Sample Classifier Posterior and Optimal Learner -/

/-- Unnormalized infinite-sample weight $\pi_{PQF}(p_a, q_a, f) \mathbbm{1}\{f_{p_a} = \hat{f}\}$
for classifier $f$ given index $a$ and observed support restriction $\hat{f}$. -/
def infiniteJointWeight (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) (f : X → Y) : ℝ := by
  classical exact if restrictToSupport (π.sourceDist a) f = fp then (π.prior (a, f)).toReal else 0

/-- Evaluation of `infiniteJointWeight` when `restrictToSupport (π.sourceDist a) f = fp`. -/
theorem infiniteJointWeight_of_eq (π : UDAClass α X Y) {a : α}
    {fp : RestrictedClassifier (π.sourceDist a) Y} {f : X → Y}
    (h : restrictToSupport (π.sourceDist a) f = fp) :
    infiniteJointWeight π a fp f = (π.prior (a, f)).toReal := by
  classical simp [infiniteJointWeight, h]

/-- Evaluation of `infiniteJointWeight` when `restrictToSupport (π.sourceDist a) f ≠ fp`. -/
theorem infiniteJointWeight_of_ne (π : UDAClass α X Y) {a : α}
    {fp : RestrictedClassifier (π.sourceDist a) Y} {f : X → Y}
    (h : restrictToSupport (π.sourceDist a) f ≠ fp) :
    infiniteJointWeight π a fp f = 0 := by
  classical simp [infiniteJointWeight, h]

/-- `infiniteJointWeight` is nonnegative. -/
theorem infiniteJointWeight_nonneg (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) (f : X → Y) :
    0 ≤ infiniteJointWeight π a fp f := by
  by_cases h : restrictToSupport (π.sourceDist a) f = fp
  · rw [infiniteJointWeight_of_eq π h]; exact ENNReal.toReal_nonneg
  · rw [infiniteJointWeight_of_ne π h]

section InfinitePosteriorWeights
variable [Fintype X] [DecidableEq X] [Fintype Y]

/-- Marginal weight $\sum_{f'} \pi_{PQF}(p_a, q_a, f') \mathbbm{1}\{f'_{p_a} = \hat{f}\}$ of an
infinite-sample observation $(a, \hat{f})$. -/
def infiniteMarginalWeight (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) : ℝ :=
  ∑ f : X → Y, infiniteJointWeight π a fp f

/-- Definitional unfolding of `infiniteMarginalWeight`. -/
theorem infiniteMarginalWeight_def (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    infiniteMarginalWeight π a fp = ∑ f : X → Y, infiniteJointWeight π a fp f := by rfl

/-- `infiniteMarginalWeight` is nonnegative. -/
theorem infiniteMarginalWeight_nonneg (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) : 0 ≤ infiniteMarginalWeight π a fp :=
  Finset.sum_nonneg (fun f _ ↦ infiniteJointWeight_nonneg π a fp f)

/-- If `infiniteMarginalWeight π a fp = 0`, every joint weight vanishes. -/
theorem infiniteJointWeight_eq_zero_of_infiniteMarginalWeight_eq_zero
    {π : UDAClass α X Y} {a : α} {fp : RestrictedClassifier (π.sourceDist a) Y}
    (h : infiniteMarginalWeight π a fp = 0) (f : X → Y) : infiniteJointWeight π a fp f = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun f' _ ↦
    infiniteJointWeight_nonneg π a fp f')).mp h f (Finset.mem_univ f)

/-- The infinite-sample posterior weight $\rho_\infty(f \mid p_a, q_a, \hat{f}) =
\frac{\pi_{PQF}(p_a, q_a, f) \mathbbm{1}\{f_{p_a} = \hat{f}\}}{\sum_{f'} \pi_{PQF}(p_a, q_a, f')
\mathbbm{1}\{f'_{p_a} = \hat{f}\}}$. -/
def infinitePosteriorWeight (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) (f : X → Y) : ℝ :=
  infiniteJointWeight π a fp f / infiniteMarginalWeight π a fp

/-- Definitional unfolding of `infinitePosteriorWeight`. -/
theorem infinitePosteriorWeight_def (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) (f : X → Y) :
    infinitePosteriorWeight π a fp f =
      infiniteJointWeight π a fp f / infiniteMarginalWeight π a fp := by rfl

/-- `infinitePosteriorWeight` is nonnegative. -/
theorem infinitePosteriorWeight_nonneg (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) (f : X → Y) :
    0 ≤ infinitePosteriorWeight π a fp f :=
  div_nonneg (infiniteJointWeight_nonneg π a fp f) (infiniteMarginalWeight_nonneg π a fp)

/-- Infinite posterior weights sum to `1` when `0 < infiniteMarginalWeight π a fp`. -/
theorem sum_infinitePosteriorWeight (π : UDAClass α X Y)
    {a : α} {fp : RestrictedClassifier (π.sourceDist a) Y}
    (h : 0 < infiniteMarginalWeight π a fp) :
    ∑ f : X → Y, infinitePosteriorWeight π a fp f = 1 := by
  simp only [infinitePosteriorWeight_def, ← Finset.sum_div]; exact div_self (ne_of_gt h)

end InfinitePosteriorWeights

section InfinitePosteriorAndLearner
variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- The infinite-sample posterior distribution $\rho_\infty(\cdot \mid p_a, q_a, \hat{f}) \in
\Delta(\mathcal{F})$ over hard classifiers conditioned on an infinite-sample observation
$(p_a, q_a, \hat{f})$. -/
def infinitePosteriorClassifier (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) : PMF (X → Y) :=
  if h : 0 < infiniteMarginalWeight π a fp then
    pmfOfRealWeights (infinitePosteriorWeight π a fp)
      (infinitePosteriorWeight_nonneg π a fp) (sum_infinitePosteriorWeight π h)
  else
    PMF.pure (fun _ ↦ Classical.arbitrary Y)

/-- Definitional unfolding of `infinitePosteriorClassifier`. -/
theorem infinitePosteriorClassifier_def (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    infinitePosteriorClassifier π a fp =
      if h : 0 < infiniteMarginalWeight π a fp then
        pmfOfRealWeights (infinitePosteriorWeight π a fp)
          (infinitePosteriorWeight_nonneg π a fp) (sum_infinitePosteriorWeight π h)
      else
        PMF.pure (fun _ ↦ Classical.arbitrary Y) := by rfl

/-- Evaluation of `infinitePosteriorClassifier` when `0 < infiniteMarginalWeight π a fp`. -/
@[simp] theorem infinitePosteriorClassifier_toReal_of_pos (π : UDAClass α X Y)
    {a : α} {fp : RestrictedClassifier (π.sourceDist a) Y}
    (h : 0 < infiniteMarginalWeight π a fp) (f : X → Y) :
    (infinitePosteriorClassifier π a fp f).toReal = infinitePosteriorWeight π a fp f := by
  simp [infinitePosteriorClassifier_def, h]

/-- Unconditional Bayes product rule for the infinite-sample posterior:
$\rho_\infty(f \mid p_a, q_a, \hat{f}) \cdot \text{marginal}(a, \hat{f}) =
\pi_{PQF}(p_a, q_a, f) \mathbbm{1}\{f_{p_a} = \hat{f}\}$. -/
theorem infinitePosteriorClassifier_toReal_mul_infiniteMarginalWeight
    (π : UDAClass α X Y) (a : α) (fp : RestrictedClassifier (π.sourceDist a) Y) (f : X → Y) :
    (infinitePosteriorClassifier π a fp f).toReal * infiniteMarginalWeight π a fp =
      infiniteJointWeight π a fp f := by
  by_cases h : 0 < infiniteMarginalWeight π a fp
  · rw [infinitePosteriorClassifier_toReal_of_pos π h, infinitePosteriorWeight_def,
      div_mul_cancel₀ _ (ne_of_gt h)]
  · have h0 : infiniteMarginalWeight π a fp = 0 :=
      le_antisymm (not_lt.mp h) (infiniteMarginalWeight_nonneg π a fp)
    rw [h0, mul_zero]; symm
    exact infiniteJointWeight_eq_zero_of_infiniteMarginalWeight_eq_zero h0 f

/-- Symmetry of prior-weighted infinite posterior observations across `f` and `f'`. -/
theorem prior_mul_infinitePosteriorClassifier_congr_obs
    (π : UDAClass α X Y) (a : α) (f f' : X → Y)
    (Φ : RestrictedClassifier (π.sourceDist a) Y → ℝ) :
    (π.prior (a, f)).toReal *
        (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f) f').toReal *
        Φ (restrictToSupport (π.sourceDist a) f) =
      (π.prior (a, f')).toReal *
        (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f') f).toReal *
        Φ (restrictToSupport (π.sourceDist a) f') := by
  have hzero : ∀ (g g' : X → Y),
      (restrictToSupport (π.sourceDist a) g' ≠ restrictToSupport (π.sourceDist a) g) →
      (π.prior (a, g)).toReal *
        (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) g) g').toReal = 0 := by
    intro g g' hne
    by_cases hpos : 0 < infiniteMarginalWeight π a (restrictToSupport (π.sourceDist a) g)
    · rw [infinitePosteriorClassifier_toReal_of_pos π hpos, infinitePosteriorWeight_def,
        infiniteJointWeight_of_ne π hne, zero_div, mul_zero]
    · have hm0 : infiniteMarginalWeight π a (restrictToSupport (π.sourceDist a) g) = 0 :=
        le_antisymm (not_lt.mp hpos) (infiniteMarginalWeight_nonneg π a _)
      have hpg : (π.prior (a, g)).toReal = 0 := by
        simpa [infiniteJointWeight_of_eq π rfl] using
          infiniteJointWeight_eq_zero_of_infiniteMarginalWeight_eq_zero hm0 g
      simp [hpg]
  by_cases hfp : restrictToSupport (π.sourceDist a) f' = restrictToSupport (π.sourceDist a) f
  · by_cases hpos : 0 < infiniteMarginalWeight π a (restrictToSupport (π.sourceDist a) f)
    · have hpos' : 0 < infiniteMarginalWeight π a (restrictToSupport (π.sourceDist a) f') :=
        hfp ▸ hpos
      rw [infinitePosteriorClassifier_toReal_of_pos π hpos,
        infinitePosteriorClassifier_toReal_of_pos π hpos', infinitePosteriorWeight_def,
        infinitePosteriorWeight_def, infiniteJointWeight_of_eq π hfp,
        infiniteJointWeight_of_eq π hfp.symm, hfp]
      ring
    · have hm0 : infiniteMarginalWeight π a (restrictToSupport (π.sourceDist a) f) = 0 :=
        le_antisymm (not_lt.mp hpos) (infiniteMarginalWeight_nonneg π a _)
      have hpf : (π.prior (a, f)).toReal = 0 := by
        simpa [infiniteJointWeight_of_eq π rfl] using
          infiniteJointWeight_eq_zero_of_infiniteMarginalWeight_eq_zero hm0 f
      have hpf' : (π.prior (a, f')).toReal = 0 := by
        simpa [infiniteJointWeight_of_eq π hfp] using
          infiniteJointWeight_eq_zero_of_infiniteMarginalWeight_eq_zero hm0 f'
      simp [hpf, hpf']
  · rw [hzero f f' hfp, hzero f' f (Ne.symm hfp), zero_mul, zero_mul]

/-- The infinite-sample posterior aggregated soft classifier
$\rho^{\mathrm{A}}(\cdot \mid \cdot, p_a, q_a, \hat{f})$. -/
def infinitePosteriorAggregatedClassifier (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) : SoftClassifier X Y :=
  aggregateClassifier (infinitePosteriorClassifier π a fp)

/-- Definitional unfolding of `infinitePosteriorAggregatedClassifier`. -/
theorem infinitePosteriorAggregatedClassifier_def (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    infinitePosteriorAggregatedClassifier π a fp =
      aggregateClassifier (infinitePosteriorClassifier π a fp) := by rfl

/-- The infinite-sample posterior hardened classifier
$(\rho^{\mathrm{A}})^{\mathrm{H}}(\cdot \mid p_a, q_a, \hat{f})$. -/
def infinitePosteriorHardenedClassifier (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) : X → Y :=
  hardenClassifier (infinitePosteriorAggregatedClassifier π a fp)

/-- Definitional unfolding of `infinitePosteriorHardenedClassifier`. -/
theorem infinitePosteriorHardenedClassifier_def (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    infinitePosteriorHardenedClassifier π a fp =
      hardenClassifier (infinitePosteriorAggregatedClassifier π a fp) := by rfl

/-- The Bayes-optimal infinite-sample learner $\mathscr{A}^*_\infty$, which deterministically
returns the hardened posterior aggregated classifier
$(\rho^{\mathrm{A}})^{\mathrm{H}}(\cdot \mid p_a, q_a, f_{p_a})$ on every infinite-sample
observation. -/
def optimalInfiniteLearner (π : UDAClass α X Y) : InfiniteLearner α π.sourceDist Y :=
  fun a fp ↦ PMF.pure (infinitePosteriorHardenedClassifier π a fp)

/-- Definitional unfolding of `optimalInfiniteLearner`. -/
theorem optimalInfiniteLearner_def (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    optimalInfiniteLearner π a fp =
      PMF.pure (infinitePosteriorHardenedClassifier π a fp) := by rfl

end InfinitePosteriorAndLearner

/-! ### Target-Conditioned Posteriors and Sample-Wise Risks -/

section TargetConditionedPosterior
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Conditional sample marginal weight $\sum_{f'} \pi_{PQFS}(p_a, q_a, f', s_{m,n})$ at fixed
source-target index $a \in \alpha$. -/
def instanceSampleMarginalWeight (π : UDAClass α X Y) (a : α) (s : UDASample X Y m n) : ℝ :=
  ∑ f : X → Y, jointSampleWeight π a f s

/-- Definitional unfolding of `instanceSampleMarginalWeight`. -/
theorem instanceSampleMarginalWeight_def (π : UDAClass α X Y) (a : α)
    (s : UDASample X Y m n) :
    instanceSampleMarginalWeight π a s = ∑ f : X → Y, jointSampleWeight π a f s := by rfl

/-- `instanceSampleMarginalWeight` is nonnegative. -/
theorem instanceSampleMarginalWeight_nonneg (π : UDAClass α X Y) (a : α)
    (s : UDASample X Y m n) : 0 ≤ instanceSampleMarginalWeight π a s :=
  Finset.sum_nonneg (fun f _ ↦ jointSampleWeight_nonneg π a f s)

/-- Conditional posterior weight $\pi_{F \mid P, Q, S}(f \mid p_a, q_a, s_{m,n})$ of classifier
$f$ conditioned on both $(p_a, q_a)$ and $s_{m,n}$. -/
def targetCondPosteriorWeight (π : UDAClass α X Y) (a : α)
    (s : UDASample X Y m n) (f : X → Y) : ℝ :=
  jointSampleWeight π a f s / instanceSampleMarginalWeight π a s

/-- Definitional unfolding of `targetCondPosteriorWeight`. -/
theorem targetCondPosteriorWeight_def (π : UDAClass α X Y) (a : α)
    (s : UDASample X Y m n) (f : X → Y) :
    targetCondPosteriorWeight π a s f =
      jointSampleWeight π a f s / instanceSampleMarginalWeight π a s := by rfl

/-- `targetCondPosteriorWeight` is nonnegative. -/
theorem targetCondPosteriorWeight_nonneg (π : UDAClass α X Y) (a : α)
    (s : UDASample X Y m n) (f : X → Y) : 0 ≤ targetCondPosteriorWeight π a s f :=
  div_nonneg (jointSampleWeight_nonneg π a f s) (instanceSampleMarginalWeight_nonneg π a s)

/-- Target-conditioned posterior weights sum to `1` when
`0 < instanceSampleMarginalWeight π a s`. -/
theorem sum_targetCondPosteriorWeight (π : UDAClass α X Y) {a : α} {s : UDASample X Y m n}
    (hs : 0 < instanceSampleMarginalWeight π a s) :
    ∑ f : X → Y, targetCondPosteriorWeight π a s f = 1 := by
  simp only [targetCondPosteriorWeight_def, ← Finset.sum_div]; exact div_self (ne_of_gt hs)

end TargetConditionedPosterior

section PosteriorDisagreement
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- General finite-domain posterior disagreement risk between a classifier distribution `ρ` and
a learner output distribution `μ` under target distribution `q`. -/
def posteriorDisagreement (ρ μ : PMF (X → Y)) (q : PMF X) : ℝ :=
  ∑ x : X, (q x).toReal *
    ∑ f : X → Y, (ρ f).toReal * ∑ g : X → Y, (μ g).toReal * (if g x ≠ f x then 1 else 0)

/-- Definitional unfolding of `posteriorDisagreement`. -/
theorem posteriorDisagreement_def (ρ μ : PMF (X → Y)) (q : PMF X) :
    posteriorDisagreement ρ μ q =
      ∑ x : X, (q x).toReal *
        ∑ f : X → Y, (ρ f).toReal *
          ∑ g : X → Y, (μ g).toReal * (if g x ≠ f x then 1 else 0) := by rfl

/-- Express `posteriorDisagreement ρ μ q` as expected target domain risk `targetRisk q f g`. -/
theorem posteriorDisagreement_eq_sum_targetRisk (ρ μ : PMF (X → Y)) (q : PMF X) :
    posteriorDisagreement ρ μ q =
      ∑ f : X → Y, (ρ f).toReal * ∑ g : X → Y, (μ g).toReal * targetRisk q f g := by
  simp only [posteriorDisagreement_def, targetRisk_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ ↦ ?_); rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun g _ ↦ Finset.sum_congr rfl (fun x _ ↦ by ring))

/-- Express `posteriorDisagreement ρ μ q` via the aggregated classifier $\rho^{\mathrm{A}}$. -/
theorem posteriorDisagreement_eq_one_sub_aggregateClassifier
    (ρ μ : PMF (X → Y)) (q : PMF X) :
    posteriorDisagreement ρ μ q =
      1 - ∑ x : X, (q x).toReal *
        ∑ g : X → Y, (μ g).toReal * (aggregateClassifier ρ x (g x)).toReal := by
  simp only [posteriorDisagreement_def]
  have hpoint : ∀ (x : X) (g : X → Y),
      (∑ f : X → Y, (ρ f).toReal * (if g x ≠ f x then 1 else 0)) =
        1 - (aggregateClassifier ρ x (g x)).toReal := by
    intro x g
    rw [aggregateClassifier_toReal_apply, ← sum_pmf_toReal ρ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun f _ ↦ ?_)
    by_cases hfg : f x = g x
    · simp [hfg]
    · simp [hfg, Ne.symm hfg, sum_pmf_toReal]
  have hswap : ∀ x : X,
      (∑ f : X → Y, (ρ f).toReal * ∑ g : X → Y, (μ g).toReal * (if g x ≠ f x then 1 else 0)) =
        1 - ∑ g : X → Y, (μ g).toReal * (aggregateClassifier ρ x (g x)).toReal := by
    intro x; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have h2 : ∀ g : X → Y,
        (∑ f : X → Y, (ρ f).toReal * ((μ g).toReal * (if g x ≠ f x then 1 else 0))) =
          (μ g).toReal * (1 - (aggregateClassifier ρ x (g x)).toReal) := fun g ↦ by
      rw [← hpoint x g, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun f _ ↦ by ring)
    simp_rw [h2, mul_sub, mul_one, Finset.sum_sub_distrib, sum_pmf_toReal]
  simp_rw [hswap, mul_sub, mul_one, Finset.sum_sub_distrib, sum_pmf_toReal]

/-- Compatibility between `measureSampleWiseRisk` on `PMF.toMeasure` and `posteriorDisagreement`.
-/
theorem measureSampleWiseRisk_toMeasure_eq_posteriorDisagreement
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ μ : PMF (X → Y)) (q : PMF X) :
    measureSampleWiseRisk ρ.toMeasure id μ.toMeasure id q.toMeasure =
      posteriorDisagreement ρ μ q := by
  rw [measureSampleWiseRisk_def, posteriorDisagreement_def]
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)]
  congr 1
  rw [integral_fintype (Integrable.of_finite)]
  have hinner : ∀ g : X → Y,
      μ.toMeasure.real {g} • ρ.toMeasure.real {θ : X → Y | id θ x ≠ id g x} =
        ∑ f : X → Y, (ρ f).toReal * ((μ g).toReal * if g x ≠ f x then (1 : ℝ) else 0) := by
    intro g
    rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton μ g (measurableSet_singleton g)]
    rw [Measure.real, PMF.toMeasure_apply ρ (by
      have h1 : Measurable (fun f : X → Y ↦ f x) := measurable_pi_apply x
      simpa [Set.compl_def, Set.preimage] using
        ((measurableSet_singleton (g x)).preimage h1).compl)]
    rw [tsum_fintype (L := .unconditional _), ENNReal.toReal_sum (fun f _ ↦ by
      by_cases hf : f ∈ {θ : X → Y | θ x ≠ g x} <;> simp [hf, ρ.apply_ne_top f]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hfg : f x = g x
    · simp [hfg]
    · simp [hfg, Ne.symm hfg, mul_comm]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦ (Finset.mul_sum _ _ _).symm

end PosteriorDisagreement

section InfiniteSampleRisks
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- The infinite-sample sample-wise risk $e(\mathscr{A}_\infty; p_a, q_a, f_{p_a}) =
\mathbb{E}_{x \sim q_a} \Pr_{f \sim \rho_\infty(\cdot \mid p_a, q_a, f_{p_a}),
g \sim \mathscr{A}_\infty(\cdot \mid p_a, q_a, f_{p_a})}(f(x) \ne g(x))$. -/
def infiniteSampleWiseRisk (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) : ℝ :=
  posteriorDisagreement (infinitePosteriorClassifier π a fp) (A a fp) (π.targetDist a)

/-- Definitional unfolding of `infiniteSampleWiseRisk`. -/
theorem infiniteSampleWiseRisk_def (π : UDAClass α X Y)
    (A : InfiniteLearner α π.sourceDist Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    infiniteSampleWiseRisk π A a fp =
      posteriorDisagreement (infinitePosteriorClassifier π a fp) (A a fp) (π.targetDist a) := by
  rfl

/-- `infiniteSampleWiseRisk` as infinite-posterior expectation of `targetRisk`. -/
theorem infiniteSampleWiseRisk_eq_sum_targetRisk (π : UDAClass α X Y)
    (A : InfiniteLearner α π.sourceDist Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    infiniteSampleWiseRisk π A a fp =
      ∑ f : X → Y, (infinitePosteriorClassifier π a fp f).toReal *
        ∑ g : X → Y, (A a fp g).toReal * targetRisk (π.targetDist a) f g :=
  posteriorDisagreement_eq_sum_targetRisk
    (infinitePosteriorClassifier π a fp) (A a fp) (π.targetDist a)

/-- `infiniteSampleWiseRisk` in terms of `aggregateClassifier (infinitePosteriorClassifier ...)`. -/
theorem infiniteSampleWiseRisk_eq_one_sub_aggregateClassifier (π : UDAClass α X Y)
    (A : InfiniteLearner α π.sourceDist Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    infiniteSampleWiseRisk π A a fp =
      1 - ∑ x : X, (π.targetDist a x).toReal *
        ∑ g : X → Y, (A a fp g).toReal *
          (aggregateClassifier (infinitePosteriorClassifier π a fp) x (g x)).toReal :=
  posteriorDisagreement_eq_one_sub_aggregateClassifier
    (infinitePosteriorClassifier π a fp) (A a fp) (π.targetDist a)

/-- `infiniteSampleWiseRisk` is nonnegative. -/
theorem infiniteSampleWiseRisk_nonneg (π : UDAClass α X Y)
    (A : InfiniteLearner α π.sourceDist Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) : 0 ≤ infiniteSampleWiseRisk π A a fp := by
  rw [infiniteSampleWiseRisk_eq_sum_targetRisk]
  exact Finset.sum_nonneg (fun f _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg (fun g _ ↦
      mul_nonneg ENNReal.toReal_nonneg (targetRisk_nonneg (π.targetDist a) f g))))

/-- `infiniteSampleWiseRisk` is at most `1`. -/
theorem infiniteSampleWiseRisk_le_one (π : UDAClass α X Y)
    (A : InfiniteLearner α π.sourceDist Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) : infiniteSampleWiseRisk π A a fp ≤ 1 := by
  rw [infiniteSampleWiseRisk_eq_one_sub_aggregateClassifier]
  have hnonneg : 0 ≤ ∑ x : X, (π.targetDist a x).toReal *
      ∑ g : X → Y, (A a fp g).toReal *
        (aggregateClassifier (infinitePosteriorClassifier π a fp) x (g x)).toReal :=
    Finset.sum_nonneg (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg (fun g _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
  linarith

/-- Bridge between `measureSampleWiseRisk` and `infiniteSampleWiseRisk`. -/
theorem measureSampleWiseRisk_toMeasure_eq_infiniteSampleWiseRisk
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    measureSampleWiseRisk (infinitePosteriorClassifier π a fp).toMeasure id
      (A a fp).toMeasure id (π.targetDist a).toMeasure = infiniteSampleWiseRisk π A a fp :=
  measureSampleWiseRisk_toMeasure_eq_posteriorDisagreement
    (infinitePosteriorClassifier π a fp) (A a fp) (π.targetDist a)

/-- Target-conditioned posterior classifier distribution $\pi_{F \mid P, Q, S}(\cdot \mid p_a, q_a,
s_{m,n}) \in \Delta(\mathcal{F})$. -/
def targetCondPosteriorClassifier (π : UDAClass α X Y) (a : α)
    (s : UDASample X Y m n) : PMF (X → Y) :=
  if hs : 0 < instanceSampleMarginalWeight π a s then
    pmfOfRealWeights (targetCondPosteriorWeight π a s)
      (targetCondPosteriorWeight_nonneg π a s) (sum_targetCondPosteriorWeight π hs)
  else
    PMF.pure (fun _ ↦ Classical.arbitrary Y)

/-- Definitional unfolding of `targetCondPosteriorClassifier`. -/
theorem targetCondPosteriorClassifier_def (π : UDAClass α X Y) (a : α)
    (s : UDASample X Y m n) :
    targetCondPosteriorClassifier π a s =
      if hs : 0 < instanceSampleMarginalWeight π a s then
        pmfOfRealWeights (targetCondPosteriorWeight π a s)
          (targetCondPosteriorWeight_nonneg π a s) (sum_targetCondPosteriorWeight π hs)
      else
        PMF.pure (fun _ ↦ Classical.arbitrary Y) := by rfl

/-- Unconditional Bayes product rule for the target-conditioned posterior. -/
theorem targetCondPosteriorClassifier_toReal_mul_instanceSampleMarginalWeight
    (π : UDAClass α X Y) (a : α) (s : UDASample X Y m n) (f : X → Y) :
    (targetCondPosteriorClassifier π a s f).toReal * instanceSampleMarginalWeight π a s =
      jointSampleWeight π a f s := by
  by_cases hs : 0 < instanceSampleMarginalWeight π a s
  · simp [targetCondPosteriorClassifier_def, hs, targetCondPosteriorWeight_def,
      div_mul_cancel₀ _ (ne_of_gt hs)]
  · have hs0 : instanceSampleMarginalWeight π a s = 0 :=
      le_antisymm (not_lt.mp hs) (instanceSampleMarginalWeight_nonneg π a s)
    rw [hs0, mul_zero]; symm
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun f' _ ↦
      jointSampleWeight_nonneg π a f' s)).mp hs0 f (Finset.mem_univ f)

/-- Target-conditioned sample-wise risk of learner $\mathscr{A}_{m,n}$ at index $a \in \alpha$ and
sample $s_{m,n}$, using the posterior $\pi_{F \mid P, Q, S}(\cdot \mid p_a, q_a, s_{m,n})$. -/
def targetCondSampleWiseRisk (π : UDAClass α X Y) (A : Learner X Y m n)
    (a : α) (s : UDASample X Y m n) : ℝ :=
  posteriorDisagreement (targetCondPosteriorClassifier π a s) (A s) (π.targetDist a)

/-- Definitional unfolding of `targetCondSampleWiseRisk`. -/
theorem targetCondSampleWiseRisk_def (π : UDAClass α X Y) (A : Learner X Y m n)
    (a : α) (s : UDASample X Y m n) :
    targetCondSampleWiseRisk π A a s =
      posteriorDisagreement (targetCondPosteriorClassifier π a s) (A s) (π.targetDist a) := by
  rfl

/-- `targetCondSampleWiseRisk` as target-conditioned expectation of `targetRisk`. -/
theorem targetCondSampleWiseRisk_eq_sum_targetRisk (π : UDAClass α X Y) (A : Learner X Y m n)
    (a : α) (s : UDASample X Y m n) :
    targetCondSampleWiseRisk π A a s =
      ∑ f : X → Y, (targetCondPosteriorClassifier π a s f).toReal *
        ∑ g : X → Y, (A s g).toReal * targetRisk (π.targetDist a) f g :=
  posteriorDisagreement_eq_sum_targetRisk
    (targetCondPosteriorClassifier π a s) (A s) (π.targetDist a)

/-- The optimal infinite-sample sample-wise risk $e^*(p_a, q_a, f_{p_a}) =
e(\mathscr{A}^*_\infty; p_a, q_a, f_{p_a})$. -/
def optimalInfiniteSampleWiseRisk (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) : ℝ :=
  infiniteSampleWiseRisk π (optimalInfiniteLearner π) a fp

/-- Definitional unfolding of `optimalInfiniteSampleWiseRisk`. -/
theorem optimalInfiniteSampleWiseRisk_def (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    optimalInfiniteSampleWiseRisk π a fp =
      infiniteSampleWiseRisk π (optimalInfiniteLearner π) a fp := by rfl

end InfiniteSampleRisks

section FiniteSampleRisks
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- The sample-wise risk $e(\mathscr{A}_{m,n}; s_{m,n}, q) = \mathbb{E}_{x \sim q}
\Pr_{f \sim \rho(\cdot \mid s_{m,n}), g \sim \mathscr{A}_{m,n}(\cdot \mid s_{m,n})}(f(x) \ne g(x))$
of learner $\mathscr{A}_{m,n}$ on observed sample $s_{m,n}$ and target distribution $q$. -/
def sampleWiseRisk (π : UDAClass α X Y) (A : Learner X Y m n)
    (s : UDASample X Y m n) (q : PMF X) : ℝ :=
  posteriorDisagreement (posteriorClassifier π s) (A s) q

/-- Definitional unfolding of `sampleWiseRisk`. -/
theorem sampleWiseRisk_def (π : UDAClass α X Y) (A : Learner X Y m n)
    (s : UDASample X Y m n) (q : PMF X) :
    sampleWiseRisk π A s q = posteriorDisagreement (posteriorClassifier π s) (A s) q := by rfl

/-- `sampleWiseRisk` as posterior expectation of `targetRisk`. -/
theorem sampleWiseRisk_eq_sum_targetRisk (π : UDAClass α X Y) (A : Learner X Y m n)
    (s : UDASample X Y m n) (q : PMF X) :
    sampleWiseRisk π A s q =
      ∑ f : X → Y, (posteriorClassifier π s f).toReal *
        ∑ g : X → Y, (A s g).toReal * targetRisk q f g :=
  posteriorDisagreement_eq_sum_targetRisk (posteriorClassifier π s) (A s) q

/-- `sampleWiseRisk` in terms of `aggregateClassifier (posteriorClassifier π s)`. -/
theorem sampleWiseRisk_eq_one_sub_aggregateClassifier (π : UDAClass α X Y) (A : Learner X Y m n)
    (s : UDASample X Y m n) (q : PMF X) :
    sampleWiseRisk π A s q =
      1 - ∑ x : X, (q x).toReal *
        ∑ g : X → Y, (A s g).toReal *
          (aggregateClassifier (posteriorClassifier π s) x (g x)).toReal :=
  posteriorDisagreement_eq_one_sub_aggregateClassifier (posteriorClassifier π s) (A s) q

/-- `sampleWiseRisk` is nonnegative. -/
theorem sampleWiseRisk_nonneg (π : UDAClass α X Y) (A : Learner X Y m n)
    (s : UDASample X Y m n) (q : PMF X) : 0 ≤ sampleWiseRisk π A s q := by
  rw [sampleWiseRisk_eq_sum_targetRisk]
  exact Finset.sum_nonneg (fun f _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg (fun g _ ↦ mul_nonneg ENNReal.toReal_nonneg (targetRisk_nonneg q f g))))

/-- `sampleWiseRisk` is at most `1`. -/
theorem sampleWiseRisk_le_one (π : UDAClass α X Y) (A : Learner X Y m n)
    (s : UDASample X Y m n) (q : PMF X) : sampleWiseRisk π A s q ≤ 1 := by
  rw [sampleWiseRisk_eq_one_sub_aggregateClassifier]
  have hnonneg : 0 ≤ ∑ x : X, (q x).toReal *
      ∑ g : X → Y, (A s g).toReal *
        (aggregateClassifier (posteriorClassifier π s) x (g x)).toReal :=
    Finset.sum_nonneg (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg (fun g _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
  linarith

/-- Bridge between `measureSampleWiseRisk` and `sampleWiseRisk`. -/
theorem measureSampleWiseRisk_toMeasure_eq_sampleWiseRisk
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (π : UDAClass α X Y) (A : Learner X Y m n) (s : UDASample X Y m n) (q : PMF X) :
    measureSampleWiseRisk (posteriorClassifier π s).toMeasure id (A s).toMeasure id q.toMeasure =
      sampleWiseRisk π A s q :=
  measureSampleWiseRisk_toMeasure_eq_posteriorDisagreement (posteriorClassifier π s) (A s) q

/-- The optimal finite-sample sample-wise risk $e^*(s_{m,n}, q) =
e(\mathscr{A}^*_{m,n}; s_{m,n}, q)$. -/
def optimalSampleWiseRisk (π : UDAClass α X Y) (s : UDASample X Y m n) (q : PMF X) : ℝ :=
  sampleWiseRisk π (optimalLearner π) s q

/-- Definitional unfolding of `optimalSampleWiseRisk`. -/
theorem optimalSampleWiseRisk_def (π : UDAClass α X Y) (s : UDASample X Y m n) (q : PMF X) :
    optimalSampleWiseRisk π s q = sampleWiseRisk π (optimalLearner π) s q := by rfl

end FiniteSampleRisks

/-! ### Finite-Domain PTLU and EPTLU and Measure-Theoretic Bridges -/

/-- `shannonEntropyBits` is nonnegative. -/
theorem shannonEntropyBits_nonneg [Fintype Y] (p : PMF Y) : 0 ≤ shannonEntropyBits p := by
  rw [shannonEntropyBits_def]
  exact div_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg p) (Real.log_pos one_lt_two).le

/-- `shannonEntropyBits` is bounded above by `Real.log (Fintype.card Y) / Real.log 2`. -/
theorem shannonEntropyBits_le_log_card [Fintype Y] (p : PMF Y) :
    shannonEntropyBits p ≤ Real.log (Fintype.card Y) / Real.log 2 := by
  rw [shannonEntropyBits_def]
  exact div_le_div_of_nonneg_right (InformationTheory.pmfShannonEntropyReal_le_log_card p)
    (Real.log_pos one_lt_two).le

section FinitePTLU
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Posterior Target Label Uncertainty (PTLU, in bits) on an $(m, n)$-sample $s_{m,n}$ and target
distribution $q$: $U(s_{m,n}, q) = \mathbb{E}_{x \sim q} \mathscr{H}_2(\rho^{\mathrm{A}}(\cdot
\mid x, s_{m,n}))$. -/
def ptlu (π : UDAClass α X Y) (s : UDASample X Y m n) (q : PMF X) : ℝ :=
  ∑ x : X, (q x).toReal * shannonEntropyBits (aggregateClassifier (posteriorClassifier π s) x)

/-- Definitional unfolding of `ptlu`. -/
theorem ptlu_def (π : UDAClass α X Y) (s : UDASample X Y m n) (q : PMF X) :
    ptlu π s q = ∑ x : X, (q x).toReal *
      shannonEntropyBits (aggregateClassifier (posteriorClassifier π s) x) := by rfl

/-- `ptlu` is nonnegative. -/
theorem ptlu_nonneg (π : UDAClass α X Y) (s : UDASample X Y m n) (q : PMF X) :
    0 ≤ ptlu π s q :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (shannonEntropyBits_nonneg _)

/-- Bridge between `ptluMeas` on `PMF.toMeasure` and `ptlu`. -/
theorem ptluMeas_toMeasure_eq_ptlu
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (π : UDAClass α X Y) (s : UDASample X Y m n) (q : PMF X) :
    ptluMeas (posteriorClassifier π s).toMeasure id
      (fun x y ↦ by
        simpa [Set.preimage] using (measurableSet_singleton y).preimage (measurable_pi_apply x))
      q.toMeasure = ptlu π s q := by
  rw [ptluMeas_def, ptlu_def, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton q x (measurableSet_singleton x),
    aggregateClassifierMeas_toMeasure_eq_aggregateClassifier]

/-- Empirical Posterior Target Label Uncertainty (EPTLU, in bits) evaluated on an $(m, n)$-sample
$s_{m,n} = ({\bf x}_{\mathrm{s}}, {\bf x}_{\mathrm{t}}, {\bf y}_{\mathrm{s}})$:
$\widetilde{U}(s_{m,n}) = \frac{1}{n} \sum_{i=1}^n \mathscr{H}_2(\rho^{\mathrm{A}}(\cdot \mid x'_i,
s_{m,n}))$. -/
def eptlu (π : UDAClass α X Y) (s : UDASample X Y m n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    shannonEntropyBits (aggregateClassifier (posteriorClassifier π s) (s.2.1 i))

/-- Definitional unfolding of `eptlu`. -/
theorem eptlu_def (π : UDAClass α X Y) (s : UDASample X Y m n) :
    eptlu π s = (n : ℝ)⁻¹ * ∑ i : Fin n,
      shannonEntropyBits (aggregateClassifier (posteriorClassifier π s) (s.2.1 i)) := by rfl

/-- `eptlu` is nonnegative. -/
theorem eptlu_nonneg (π : UDAClass α X Y) (s : UDASample X Y m n) :
    0 ≤ eptlu π s :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ shannonEntropyBits_nonneg _)

/-- Bridge between `eptluMeas` on `PMF.toMeasure` and `eptlu`. -/
theorem eptluMeas_toMeasure_eq_eptlu
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (π : UDAClass α X Y) (s : UDASample X Y m n) :
    eptluMeas (posteriorClassifier π s).toMeasure id
      (fun x y ↦ by
        simpa [Set.preimage] using (measurableSet_singleton y).preimage (measurable_pi_apply x))
      s.2.1 = eptlu π s := by
  rw [eptluMeas_def, eptlu_def, aggregateClassifierMeas_toMeasure_eq_aggregateClassifier]

end FinitePTLU

section InfinitePTLU
variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- Infinite-sample Posterior Target Label Uncertainty (PTLU, in bits):
$U(p_a, q_a, \hat{f}) = \mathbb{E}_{x \sim q_a} \mathscr{H}_2(\rho^{\mathrm{A}}(\cdot \mid x,
p_a, q_a, \hat{f}))$. -/
def infinitePtlu (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) (q : PMF X) : ℝ :=
  ∑ x : X, (q x).toReal *
    shannonEntropyBits (aggregateClassifier (infinitePosteriorClassifier π a fp) x)

/-- Definitional unfolding of `infinitePtlu`. -/
theorem infinitePtlu_def (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) (q : PMF X) :
    infinitePtlu π a fp q = ∑ x : X, (q x).toReal *
      shannonEntropyBits (aggregateClassifier (infinitePosteriorClassifier π a fp) x) := by rfl

/-- `infinitePtlu` is nonnegative. -/
theorem infinitePtlu_nonneg (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) (q : PMF X) :
    0 ≤ infinitePtlu π a fp q :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (shannonEntropyBits_nonneg _)

/-- Bridge between `ptluMeas` on `PMF.toMeasure` and `infinitePtlu`. -/
theorem ptluMeas_toMeasure_eq_infinitePtlu
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (π : UDAClass α X Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) (q : PMF X) :
    ptluMeas (infinitePosteriorClassifier π a fp).toMeasure id
      (fun x y ↦ by
        simpa [Set.preimage] using (measurableSet_singleton y).preimage (measurable_pi_apply x))
      q.toMeasure = infinitePtlu π a fp q := by
  rw [ptluMeas_def, infinitePtlu_def, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton q x (measurableSet_singleton x),
    aggregateClassifierMeas_toMeasure_eq_aggregateClassifier]

end InfinitePTLU

end Papers.arxiv_2507_06552

end
