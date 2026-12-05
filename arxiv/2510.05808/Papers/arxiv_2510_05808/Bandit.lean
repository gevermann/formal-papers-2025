module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Risk level dependent Minimax Quantile lower bounds for
   Interactive Statistical Decision Making", arXiv:2510.05808 (v1),
   https://arxiv.org/abs/2510.05808v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2510_05808.LeCam

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Two-Armed Gaussian Bandit Minimax Quantile Lower Bounds

Formalization of Section 5 (interactive two-armed Gaussian bandit model, KL divergence
decomposition, and Theorem 5) of Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and
Mikael Skoglund, *Risk level dependent Minimax Quantile lower bounds for Interactive Statistical
Decision Making* (`arXiv:2510.05808v1`, `ICASSP.tex`), together with an expected-regret corollary
via Section 3.1 Theorem 1 and a bounded-gap finite-quantile non-vacuity witness.

## Main declarations

- **Interactive two-armed Gaussian bandit carriers, pull counts, and regret**:
  - `Papers.arxiv_2510_05808.BanditHistory`, `Papers.arxiv_2510_05808.BanditPolicy`,
    `Papers.arxiv_2510_05808.constBanditPolicy`, `Papers.arxiv_2510_05808.banditObsKernel`,
    `Papers.arxiv_2510_05808.historySuccMeasurableEquiv`,
    `Papers.arxiv_2510_05808.banditStepMeasure`,
    `Papers.arxiv_2510_05808.banditTrajectoryMeasure`.
  - `Papers.arxiv_2510_05808.banditRegret`, `Papers.arxiv_2510_05808.banditRegret_nonneg`,
    `Papers.arxiv_2510_05808.measurable_banditRegret`.
  - `Papers.arxiv_2510_05808.banditPullCount`, `Papers.arxiv_2510_05808.banditPullCount_def`,
    `Papers.arxiv_2510_05808.measurable_banditPullCount`,
    `Papers.arxiv_2510_05808.sum_banditPullCount`.
- **Divergence decomposition**:
  - `Papers.arxiv_2510_05808.klDiv_banditTrajectoryMeasure_eq_sum`,
    `Papers.arxiv_2510_05808.klDiv_banditTrajectoryMeasure_symm`.
- **Minimax quantile and minimax risk lower bounds**:
  - `Papers.arxiv_2510_05808.gaussianBandit_lowerMinimaxQuantile`,
    `Papers.arxiv_2510_05808.gaussianBandit_minimaxQuantile`,
    `Papers.arxiv_2510_05808.gaussianBandit_minimaxRisk`.
- **Bounded-gap finite-quantile non-vacuity witness**:
  - `Papers.arxiv_2510_05808.gaussianBandit_bounded_minimaxQuantile_le`,
    `Papers.arxiv_2510_05808.gaussianBandit_bounded_lowerMinimaxQuantile_le`,
    `Papers.arxiv_2510_05808.gaussianBandit_bounded_minimaxQuantile_ne_top`,
    `Papers.arxiv_2510_05808.gaussianBandit_bounded_lowerMinimaxQuantile_ne_top`,
    `Papers.arxiv_2510_05808.gaussianBandit_bounded_toReal_ge`,
    `Papers.arxiv_2510_05808.gaussianBandit_bounded_minimaxQuantile_toReal_ge`,
    `Papers.arxiv_2510_05808.exists_gaussianBandit_bounded_finite_witness`.

## Source correspondence

- `ICASSP.tex` Section 5 (interactive two-armed Gaussian bandit model and regret, lines 548–567):
  `BanditHistory`, `BanditPolicy`, `constBanditPolicy`, `banditObsKernel`,
  `historySuccMeasurableEquiv`, `banditStepMeasure`, `banditTrajectoryMeasure`, `banditRegret`.
- `ICASSP.tex` Section 5 (arm pull counts and divergence decomposition, line 574):
  `banditPullCount`, `sum_banditPullCount`, `klDiv_banditTrajectoryMeasure_eq_sum`,
  `klDiv_banditTrajectoryMeasure_symm`.
- `ICASSP.tex` Section 5 (Theorem 5, lines 568–577):
  `gaussianBandit_lowerMinimaxQuantile`, `gaussianBandit_minimaxQuantile`,
  `gaussianBandit_minimaxRisk`.

## Formalization notes

All formal statements in `ICASSP.tex` Section 5 (lines 544–581) hold
unconditionally as stated. Note two minor editorial points: on line 546, the prose refers to
`\label{thm:hp-lecam}` (Theorem 4) as "Theorem 5"; and on the unrestricted parameter space
$\mathbb{R}^2$, worst-case regret quantiles can be $+\infty$, whereas restricting to bounded-gap
pairs $\{\mu \in \mathbb{R}^2 : |\mu_1 - \mu_2| \le B\}$ with
$B \ge \sqrt{2 \log(1 / (4\delta(1-\delta))) / T}$ retains the lower bound while guaranteeing
$\mathfrak{M}_{-}(\delta) \le \mathfrak{M}(\delta) \le T B < \infty$.
-/

namespace Papers.arxiv_2510_05808

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

public section

/-! ### Interactive Two-Armed Gaussian Bandit Carriers and Regret -/

/-- Length-`t` interaction history `(a_0, o_0, ..., a_{t-1}, o_{t-1})` of arm choices in `Fin 2`
and real-valued rewards. -/
abbrev BanditHistory (t : ℕ) : Type := Fin t → Fin 2 × ℝ

/-- Interactive `T`-round randomized bandit policy consisting of a Markov kernel from length-`t`
histories to `Fin 2` at each round `t : Fin T`. -/
@[ext]
structure BanditPolicy (T : ℕ) where
  /-- Action-selection Markov kernel at round `t` conditioned on the length-`t` history. -/
  kernel : ∀ t : Fin T, Kernel (BanditHistory t) (Fin 2)
  /-- Proof that each round's action-selection kernel is a Markov kernel. -/
  instMarkov : ∀ t : Fin T, IsMarkovKernel (kernel t)

/-- Every decision kernel `alg.kernel t` of a `BanditPolicy` is a Markov kernel. -/
instance instIsMarkovKernelBanditPolicy {T : ℕ} (alg : BanditPolicy T) (t : Fin T) :
    IsMarkovKernel (alg.kernel t) :=
  alg.instMarkov t

/-- Deterministic constant policy that always selects arm `a : Fin 2` at every round. -/
noncomputable def constBanditPolicy (T : ℕ) (a : Fin 2) : BanditPolicy T where
  kernel _ := Kernel.const _ (Measure.dirac a)
  instMarkov _ := inferInstance

/-- Evaluation of the constant policy `constBanditPolicy T a` at round `t`. -/
@[simp, grind =]
theorem constBanditPolicy_kernel (T : ℕ) (a : Fin 2) (t : Fin T) :
    (constBanditPolicy T a).kernel t = Kernel.const (BanditHistory t) (Measure.dirac a) := by
  rfl

/-- `BanditPolicy T` is inhabited, witnessed by `constBanditPolicy T 0`. -/
noncomputable instance instInhabitedBanditPolicy (T : ℕ) : Inhabited (BanditPolicy T) :=
  ⟨constBanditPolicy T 0⟩

/-- Gaussian reward observation kernel at round `t`: given history `h` and chosen arm `a`, the
reward is distributed as $\mathcal{N}(\mu_a, 1)$ independently of `h`. -/
noncomputable def banditObsKernel (μ : Fin 2 → ℝ) (t : ℕ) : Kernel (BanditHistory t × Fin 2) ℝ :=
  Kernel.mk (fun p ↦ gaussianReal (μ p.2) 1)
    ((Measurable.of_discrete (f := fun a : Fin 2 ↦ gaussianReal (μ a) 1)).comp measurable_snd)

/-- Evaluation of `banditObsKernel μ t` at `(h, a)` is `gaussianReal (μ a) 1`. -/
@[simp, grind =]
theorem banditObsKernel_apply (μ : Fin 2 → ℝ) (t : ℕ) (p : BanditHistory t × Fin 2) :
    banditObsKernel μ t p = gaussianReal (μ p.2) 1 := by
  rfl

/-- `banditObsKernel μ t` is a Markov kernel for every mean vector `μ` and round `t`. -/
instance instIsMarkovKernelBanditObsKernel (μ : Fin 2 → ℝ) (t : ℕ) :
    IsMarkovKernel (banditObsKernel μ t) :=
  ⟨fun p ↦ by rw [banditObsKernel_apply]; infer_instance⟩

/-- Measurable equivalence appending one `(action, reward)` pair to a length-`t` history to form
a length-`(t + 1)` history. -/
def historySuccMeasurableEquiv (t : ℕ) :
    (BanditHistory t × Fin 2) × ℝ ≃ᵐ BanditHistory (t + 1) where
  toFun p := Fin.snoc p.1.1 (p.1.2, p.2)
  invFun h' := ((Fin.init h', (h' (Fin.last t)).1), (h' (Fin.last t)).2)
  left_inv p := by
    rcases p with ⟨⟨h, a⟩, o⟩
    simp
  right_inv h' := by
    simp
  measurable_toFun := by
    change Measurable fun p : (BanditHistory t × Fin 2) × ℝ ↦
      (Fin.snoc p.1.1 (p.1.2, p.2) : BanditHistory (t + 1))
    rw [measurable_pi_iff]
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact (measurable_snd.comp measurable_fst).prodMk measurable_snd
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
  measurable_invFun := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
    · rw [measurable_pi_iff]
      intro j
      exact measurable_pi_apply (Fin.castSucc j)
    · exact measurable_fst.comp (measurable_pi_apply (Fin.last t))
    · exact measurable_snd.comp (measurable_pi_apply (Fin.last t))

/-- Forward evaluation of `historySuccMeasurableEquiv t`. -/
@[simp, grind =]
theorem historySuccMeasurableEquiv_apply (t : ℕ) (h : BanditHistory t) (a : Fin 2) (o : ℝ) :
    historySuccMeasurableEquiv t ((h, a), o) = Fin.snoc h (a, o) := by
  rfl

/-- Inverse evaluation of `historySuccMeasurableEquiv t`. -/
@[simp, grind =]
theorem historySuccMeasurableEquiv_symm_apply (t : ℕ) (h' : BanditHistory (t + 1)) :
    (historySuccMeasurableEquiv t).symm h' =
      ((Fin.init h', (h' (Fin.last t)).1), (h' (Fin.last t)).2) := by
  rfl

/-- One-step transition from a distribution `P` over length-`t` histories and an action kernel `π`
to a distribution over length-`(t + 1)` histories under mean vector `μ`. -/
noncomputable def banditStepMeasure (μ : Fin 2 → ℝ) (t : ℕ)
    (P : Measure (BanditHistory t)) (π : Kernel (BanditHistory t) (Fin 2)) :
    Measure (BanditHistory (t + 1)) :=
  ((P ⊗ₘ π) ⊗ₘ banditObsKernel μ t).map (historySuccMeasurableEquiv t)

/-- Definitional unfolding of `banditStepMeasure`. -/
theorem banditStepMeasure_def (μ : Fin 2 → ℝ) (t : ℕ)
    (P : Measure (BanditHistory t)) (π : Kernel (BanditHistory t) (Fin 2)) :
    banditStepMeasure μ t P π =
      ((P ⊗ₘ π) ⊗ₘ banditObsKernel μ t).map (historySuccMeasurableEquiv t) := by
  rfl

/-- `banditStepMeasure μ t P π` is a probability measure whenever `P` is a probability measure
and `π` is a Markov kernel. -/
instance instIsProbabilityMeasureBanditStepMeasure (μ : Fin 2 → ℝ) (t : ℕ)
    (P : Measure (BanditHistory t)) (π : Kernel (BanditHistory t) (Fin 2))
    [IsProbabilityMeasure P] [IsMarkovKernel π] :
    IsProbabilityMeasure (banditStepMeasure μ t P π) := by
  rw [banditStepMeasure_def]
  infer_instance

/-- Induced trajectory distribution on `BanditHistory t` for `t ≤ T` under mean vector `μ` and
interactive policy `alg : BanditPolicy T`. -/
noncomputable def banditTrajectoryMeasure (μ : Fin 2 → ℝ) {T : ℕ} (alg : BanditPolicy T) :
    ∀ t : ℕ, t ≤ T → Measure (BanditHistory t)
  | 0, _ => Measure.dirac Fin.elim0
  | t + 1, ht =>
    banditStepMeasure μ t (banditTrajectoryMeasure μ alg t (Nat.le_of_succ_le ht))
      (alg.kernel ⟨t, ht⟩)

/-- At `t = 0`, `banditTrajectoryMeasure` is the Dirac mass at the empty history `Fin.elim0`. -/
@[simp, grind =]
theorem banditTrajectoryMeasure_zero (μ : Fin 2 → ℝ) {T : ℕ} (alg : BanditPolicy T)
    (h0 : 0 ≤ T) :
    banditTrajectoryMeasure μ alg 0 h0 = Measure.dirac Fin.elim0 := by
  rfl

/-- At `t + 1 ≤ T`, `banditTrajectoryMeasure` advances by one `banditStepMeasure` step. -/
@[simp, grind =]
theorem banditTrajectoryMeasure_succ (μ : Fin 2 → ℝ) {T : ℕ} (alg : BanditPolicy T)
    (t : ℕ) (ht : t + 1 ≤ T) :
    banditTrajectoryMeasure μ alg (t + 1) ht =
      banditStepMeasure μ t (banditTrajectoryMeasure μ alg t (Nat.le_of_succ_le ht))
        (alg.kernel ⟨t, ht⟩) := by
  rfl

/-- `banditTrajectoryMeasure μ alg t ht` is a probability measure for every `t ≤ T`. -/
instance instIsProbabilityMeasureBanditTrajectoryMeasure (μ : Fin 2 → ℝ) {T : ℕ}
    (alg : BanditPolicy T) (t : ℕ) (ht : t ≤ T) :
    IsProbabilityMeasure (banditTrajectoryMeasure μ alg t ht) := by
  induction t with
  | zero =>
    rw [banditTrajectoryMeasure_zero]
    infer_instance
  | succ t ih =>
    rw [banditTrajectoryMeasure_succ]
    have hprob : IsProbabilityMeasure
        (banditTrajectoryMeasure μ alg t (Nat.le_of_succ_le ht)) :=
      ih (Nat.le_of_succ_le ht)
    exact @instIsProbabilityMeasureBanditStepMeasure μ t _ _ hprob (alg.instMarkov ⟨t, ht⟩)

/-- Cumulative pseudo-regret $\sum_{t=0}^{T-1} (\max(\mu_0, \mu_1) - \mu_{a_t})$ of a
length-`T` transcript `x` under two-armed reward means `μ : Fin 2 → ℝ`. -/
def banditRegret {T : ℕ} (μ : Fin 2 → ℝ) (x : BanditHistory T) : ℝ :=
  ∑ t : Fin T, (max (μ 0) (μ 1) - μ (x t).1)

/-- Definitional unfolding of `banditRegret`. -/
theorem banditRegret_def {T : ℕ} (μ : Fin 2 → ℝ) (x : BanditHistory T) :
    banditRegret μ x = ∑ t : Fin T, (max (μ 0) (μ 1) - μ (x t).1) := by
  rfl

/-- Cumulative regret `banditRegret μ x` is everywhere non-negative. -/
theorem banditRegret_nonneg {T : ℕ} (μ : Fin 2 → ℝ) (x : BanditHistory T) :
    0 ≤ banditRegret μ x := by
  rw [banditRegret_def]
  refine Finset.sum_nonneg fun t _ ↦ sub_nonneg.2 ?_
  generalize (x t).1 = a
  fin_cases a
  · exact le_max_left (μ 0) (μ 1)
  · exact le_max_right (μ 0) (μ 1)

/-- Cumulative regret `banditRegret μ` is measurable on `BanditHistory T`. -/
@[fun_prop]
theorem measurable_banditRegret {T : ℕ} (μ : Fin 2 → ℝ) :
    Measurable (banditRegret (T := T) μ) := by
  change Measurable fun x : BanditHistory T ↦ ∑ t : Fin T, (max (μ 0) (μ 1) - μ (x t).1)
  refine Finset.measurable_sum Finset.univ fun t _ ↦ measurable_const.sub ?_
  exact (Measurable.of_discrete (f := μ)).comp (measurable_fst.comp (measurable_pi_apply t))

/-- Number of rounds in a length-`T` transcript `x` in which arm `a : Fin 2` is selected. -/
def banditPullCount {T : ℕ} (x : BanditHistory T) (a : Fin 2) : ℕ :=
  (Finset.univ.filter (fun t : Fin T ↦ (x t).1 = a)).card

/-- Definitional unfolding of `banditPullCount`. -/
theorem banditPullCount_def {T : ℕ} (x : BanditHistory T) (a : Fin 2) :
    banditPullCount x a = (Finset.univ.filter (fun t : Fin T ↦ (x t).1 = a)).card := by
  rfl

/-- Pull count `fun x ↦ banditPullCount x a` is measurable on `BanditHistory T`. -/
@[fun_prop]
theorem measurable_banditPullCount {T : ℕ} (a : Fin 2) :
    Measurable (fun x : BanditHistory T ↦ banditPullCount x a) := by
  simp only [banditPullCount_def, Finset.card_filter]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  exact (Measurable.of_discrete (f := fun b : Fin 2 ↦ if b = a then 1 else 0)).comp
    (measurable_fst.comp (measurable_pi_apply t))

/-- The pull counts across both arms sum to the horizon `T`. -/
theorem sum_banditPullCount {T : ℕ} (x : BanditHistory T) :
    ∑ a : Fin 2, banditPullCount x a = T := by
  simp only [banditPullCount_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-! ### KL Divergence Decomposition and Minimax Quantile Lower Bounds -/

private lemma measurable_natCast_banditPullCount {T : ℕ} (a : Fin 2) :
    Measurable (fun x : BanditHistory T ↦ (banditPullCount x a : ℝ≥0∞)) :=
  (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp (measurable_banditPullCount a)

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    InformationTheory.klDiv (P.map e) (Q.map e) = InformationTheory.klDiv P Q := by
  refine le_antisymm (InformationTheory.klDiv_map_le P Q e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (P.map e) (Q.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at h

private lemma banditPullCount_historySucc {t : ℕ} (h : BanditHistory t) (b : Fin 2) (o : ℝ)
    (a : Fin 2) :
    banditPullCount (historySuccMeasurableEquiv t ((h, b), o)) a =
      banditPullCount h a + if b = a then 1 else 0 := by
  simp only [banditPullCount_def, historySuccMeasurableEquiv_apply, Finset.card_filter,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma lintegral_banditPullCount_banditStepMeasure (μ : Fin 2 → ℝ) (t : ℕ)
    (P : Measure (BanditHistory t)) [IsProbabilityMeasure P]
    (π : Kernel (BanditHistory t) (Fin 2)) [IsMarkovKernel π] (a : Fin 2) :
    (∫⁻ x : BanditHistory (t + 1), (banditPullCount x a : ℝ≥0∞)
        ∂(banditStepMeasure μ t P π)) =
      (∫⁻ h : BanditHistory t, (banditPullCount h a : ℝ≥0∞) ∂P) +
        ∫⁻ p : BanditHistory t × Fin 2, (if p.2 = a then (1 : ℝ≥0∞) else 0) ∂(P ⊗ₘ π) := by
  rw [banditStepMeasure_def, lintegral_map_equiv]
  have h_meas₁ : Measurable fun z : (BanditHistory t × Fin 2) × ℝ ↦
      (banditPullCount (historySuccMeasurableEquiv t z) a : ℝ≥0∞) :=
    (measurable_natCast_banditPullCount a).comp (historySuccMeasurableEquiv t).measurable
  rw [Measure.lintegral_compProd h_meas₁]
  have h_inner : ∀ p : BanditHistory t × Fin 2,
      (∫⁻ o : ℝ, (banditPullCount (historySuccMeasurableEquiv t (p, o)) a : ℝ≥0∞)
          ∂(banditObsKernel μ t p)) =
        (banditPullCount p.1 a : ℝ≥0∞) + if p.2 = a then (1 : ℝ≥0∞) else 0 := fun p ↦ by
    simp_rw [banditPullCount_historySucc p.1 p.2 _ a]
    rw [lintegral_const, measure_univ, mul_one, Nat.cast_add]
    split_ifs <;> simp
  simp_rw [h_inner]
  have h_meas₂ : Measurable fun p : BanditHistory t × Fin 2 ↦
      (banditPullCount p.1 a : ℝ≥0∞) :=
    (measurable_natCast_banditPullCount a).comp measurable_fst
  rw [lintegral_add_left h_meas₂, Measure.lintegral_compProd h_meas₂]
  congr 1
  refine lintegral_congr fun h ↦ ?_
  simp only [lintegral_const, measure_univ, mul_one]

/-- **General divergence decomposition for two-armed Gaussian bandits**: for any two mean vectors
`μ₁, μ₂ : Fin 2 → ℝ` with unit observation variance and any interactive policy
`alg : BanditPolicy T`, the trajectory Kullback–Leibler divergence decomposes as
$\mathrm{KL}(\mathbb{P}^{\mu_1,\mathrm{ALG}} \Vert \mathbb{P}^{\mu_2,\mathrm{ALG}}) =
\sum_{a=0}^1 \mathbb{E}_{\mu_1,\mathrm{ALG}}[N_a(T)] \,
\mathrm{KL}(\mathcal{N}(\mu_{1,a}, 1) \Vert \mathcal{N}(\mu_{2,a}, 1))$. -/
theorem klDiv_banditTrajectoryMeasure_eq_sum (T : ℕ) (μ₁ μ₂ : Fin 2 → ℝ) (alg : BanditPolicy T) :
    InformationTheory.klDiv
      (banditTrajectoryMeasure μ₁ alg T le_rfl)
      (banditTrajectoryMeasure μ₂ alg T le_rfl) =
    ∑ a : Fin 2,
      (∫⁻ x : BanditHistory T, (banditPullCount x a : ℝ≥0∞)
        ∂(banditTrajectoryMeasure μ₁ alg T le_rfl)) *
      InformationTheory.klDiv (gaussianReal (μ₁ a) 1) (gaussianReal (μ₂ a) 1) := by
  let φ : Fin 2 → ℝ≥0∞ := fun a ↦
    InformationTheory.klDiv (gaussianReal (μ₁ a) 1) (gaussianReal (μ₂ a) 1)
  change InformationTheory.klDiv
      (banditTrajectoryMeasure μ₁ alg T le_rfl)
      (banditTrajectoryMeasure μ₂ alg T le_rfl) =
    ∑ a : Fin 2,
      (∫⁻ x : BanditHistory T, (banditPullCount x a : ℝ≥0∞)
        ∂(banditTrajectoryMeasure μ₁ alg T le_rfl)) * φ a
  have h_ind : ∀ (t : ℕ) (ht : t ≤ T),
      InformationTheory.klDiv
        (banditTrajectoryMeasure μ₁ alg t ht)
        (banditTrajectoryMeasure μ₂ alg t ht) =
      ∑ a : Fin 2,
        (∫⁻ x : BanditHistory t, (banditPullCount x a : ℝ≥0∞)
          ∂(banditTrajectoryMeasure μ₁ alg t ht)) * φ a := by
    intro t
    induction t with
    | zero =>
      intro h0
      rw [banditTrajectoryMeasure_zero, banditTrajectoryMeasure_zero, InformationTheory.klDiv_self]
      have h_zero : ∀ a : Fin 2,
          (∫⁻ x : BanditHistory 0, (banditPullCount x a : ℝ≥0∞)
            ∂(Measure.dirac (Fin.elim0 : BanditHistory 0))) = 0 := fun a ↦ by
        rw [lintegral_dirac]
        simp [banditPullCount_def]
      simp [h_zero]
    | succ t ih =>
      intro ht
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      set P₁ := banditTrajectoryMeasure μ₁ alg t ht'
      set P₂ := banditTrajectoryMeasure μ₂ alg t ht'
      set π := alg.kernel ⟨t, ht⟩
      have hP₁ : IsProbabilityMeasure P₁ :=
        instIsProbabilityMeasureBanditTrajectoryMeasure μ₁ alg t ht'
      have hP₂ : IsProbabilityMeasure P₂ :=
        instIsProbabilityMeasureBanditTrajectoryMeasure μ₂ alg t ht'
      have hπ : IsMarkovKernel π := alg.instMarkov ⟨t, ht⟩
      rw [banditTrajectoryMeasure_succ, banditTrajectoryMeasure_succ]
      have h_kl_step :
          InformationTheory.klDiv
            (banditStepMeasure μ₁ t P₁ π) (banditStepMeasure μ₂ t P₂ π) =
          InformationTheory.klDiv P₁ P₂ +
            ∑ a : Fin 2,
              (∫⁻ p : BanditHistory t × Fin 2, (if p.2 = a then (1 : ℝ≥0∞) else 0) ∂(P₁ ⊗ₘ π)) *
                φ a := by
        rw [banditStepMeasure_def, banditStepMeasure_def,
          klDiv_map_measurableEquiv (historySuccMeasurableEquiv t),
          TauCeti.klDiv_compProd_eq_add_lintegral, InformationTheory.klDiv_compProd_left]
        congr 1
        have h_obs : ∀ p : BanditHistory t × Fin 2,
            InformationTheory.klDiv (banditObsKernel μ₁ t p) (banditObsKernel μ₂ t p) =
              ∑ a : Fin 2, (if p.2 = a then (1 : ℝ≥0∞) else 0) * φ a := fun p ↦ by
          rw [banditObsKernel_apply, banditObsKernel_apply]
          change φ p.2 = ∑ a : Fin 2, (if p.2 = a then (1 : ℝ≥0∞) else 0) * φ a
          generalize p.2 = b
          fin_cases b <;> simp
        simp_rw [h_obs, Fin.sum_univ_two]
        have hm0' : Measurable fun p : BanditHistory t × Fin 2 ↦
            if p.2 = 0 then (1 : ℝ≥0∞) else 0 :=
          (Measurable.of_discrete (f := fun b : Fin 2 ↦
            if b = 0 then (1 : ℝ≥0∞) else 0)).comp measurable_snd
        have hm1' : Measurable fun p : BanditHistory t × Fin 2 ↦
            if p.2 = 1 then (1 : ℝ≥0∞) else 0 :=
          (Measurable.of_discrete (f := fun b : Fin 2 ↦
            if b = 1 then (1 : ℝ≥0∞) else 0)).comp measurable_snd
        rw [lintegral_add_left (hm0'.mul_const (φ 0)),
          lintegral_mul_const (φ 0) hm0', lintegral_mul_const (φ 1) hm1']
      rw [h_kl_step, ih ht', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← add_mul, lintegral_banditPullCount_banditStepMeasure μ₁ t P₁ π a]
  exact h_ind T le_rfl

/-- **Divergence decomposition for symmetric two-armed Gaussian bandits**: under mean vectors
`μ₁ = ![g / 2, -(g / 2)]` and `μ₂ = ![-(g / 2), g / 2]` with unit observation variance, every
interactive policy `alg : BanditPolicy T` induces trajectory laws satisfying
$\mathrm{KL}(\mathbb{P}^{\mu_1,\mathrm{ALG}} \Vert \mathbb{P}^{\mu_2,\mathrm{ALG}}) = g^2 T / 2$. -/
theorem klDiv_banditTrajectoryMeasure_symm (T : ℕ) (g : ℝ) (alg : BanditPolicy T) :
    let μ₁ : Fin 2 → ℝ := ![g / 2, -(g / 2)]
    let μ₂ : Fin 2 → ℝ := ![-(g / 2), g / 2]
    InformationTheory.klDiv
      (banditTrajectoryMeasure μ₁ alg T le_rfl)
      (banditTrajectoryMeasure μ₂ alg T le_rfl) = ENNReal.ofReal (g ^ 2 * T / 2) := by
  intro μ₁ μ₂
  rw [klDiv_banditTrajectoryMeasure_eq_sum T μ₁ μ₂ alg]
  have h_arm : ∀ a : Fin 2,
      InformationTheory.klDiv (gaussianReal (μ₁ a) 1) (gaussianReal (μ₂ a) 1) =
        ENNReal.ofReal (g ^ 2 / 2) := fun a ↦ by
    rw [InformationTheory.klDiv_gaussianReal_same_var (μ₁ a) (μ₂ a) one_ne_zero]
    congr 1
    fin_cases a <;> dsimp [μ₁, μ₂] <;> ring
  simp_rw [h_arm, Fin.sum_univ_two]
  rw [← add_mul, ← lintegral_add_left (measurable_natCast_banditPullCount 0)]
  have h_sum_x : ∀ x : BanditHistory T,
      (banditPullCount x 0 : ℝ≥0∞) + (banditPullCount x 1 : ℝ≥0∞) = (T : ℝ≥0∞) := fun x ↦ by
    have hT := sum_banditPullCount x
    simp only [Fin.sum_univ_two] at hT
    exact_mod_cast hT
  simp_rw [h_sum_x, lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
  congr 1
  ring

private lemma two_mul_regret_symm (T : ℕ) {g : ℝ} (hg : 0 < g) (x : BanditHistory T) :
    2 * (g * T / 2) ≤
      banditRegret ![g / 2, -(g / 2)] x + banditRegret ![-(g / 2), g / 2] x := by
  let μ₁ : Fin 2 → ℝ := ![g / 2, -(g / 2)]
  let μ₂ : Fin 2 → ℝ := ![-(g / 2), g / 2]
  change 2 * (g * T / 2) ≤ banditRegret μ₁ x + banditRegret μ₂ x
  have h_max₁ : max (μ₁ 0) (μ₁ 1) = g / 2 := max_eq_left (by dsimp [μ₁]; linarith)
  have h_max₂ : max (μ₂ 0) (μ₂ 1) = g / 2 := max_eq_right (by dsimp [μ₂]; linarith)
  rw [banditRegret_def, banditRegret_def, ← Finset.sum_add_distrib]
  have h_term : ∀ t : Fin T,
      (max (μ₁ 0) (μ₁ 1) - μ₁ (x t).1) + (max (μ₂ 0) (μ₂ 1) - μ₂ (x t).1) = g := fun t ↦ by
    rw [h_max₁, h_max₂]
    generalize (x t).1 = a
    fin_cases a <;> dsimp [μ₁, μ₂] <;> ring
  simp_rw [h_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

private lemma log_inv_four_mul_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    0 < Real.log (1 / (4 * δ * (1 - δ))) := by
  have h1δ : 0 < 1 - δ := by linarith
  have h_pos : 0 < 4 * δ * (1 - δ) := by positivity
  have h_lt : 4 * δ * (1 - δ) < 1 := by nlinarith
  exact Real.log_pos ((one_lt_div h_pos).2 h_lt)

private lemma lowerMinimaxQuantile_ge_of_symm_mem {M : Type*} (toMean : M → Fin 2 → ℝ)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (h_mem : ∀ n : ℕ,
      let g : ℝ := (1 - 1 / ((n : ℝ) + 2)) *
        Real.sqrt (2 * Real.log (1 / (4 * δ * (1 - δ))) / T)
      ∃ m₁ m₂ : M, toMean m₁ = ![g / 2, -(g / 2)] ∧ toMean m₂ = ![-(g / 2), g / 2]) :
    ENNReal.ofReal (Real.sqrt (T * Real.log (1 / (4 * δ * (1 - δ))) / 2)) ≤
      isdmLowerMinimaxQuantile
        (fun (m : M) (alg : BanditPolicy T) ↦ banditTrajectoryMeasure (toMean m) alg T le_rfl)
        (fun m x ↦ banditRegret (toMean m) x) δ := by
  set Λ : ℝ := Real.log (1 / (4 * δ * (1 - δ)))
  have hΛ : 0 < Λ := log_inv_four_mul_pos hδ0 hδ1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have h_step : ∀ n : ℕ,
      ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) * Real.sqrt (T * Λ / 2)) ≤
        isdmLowerMinimaxQuantile
          (fun (m : M) (alg : BanditPolicy T) ↦ banditTrajectoryMeasure (toMean m) alg T le_rfl)
          (fun m x ↦ banditRegret (toMean m) x) δ := by
    intro n
    set η : ℝ := 1 / ((n : ℝ) + 2)
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 := (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    set g : ℝ := (1 - η) * Real.sqrt (2 * Λ / T)
    have hg_pos : 0 < g := mul_pos (sub_pos.2 hη1) (Real.sqrt_pos.2 (by positivity))
    obtain ⟨m₁, m₂, hm₁, hm₂⟩ := h_mem n
    have h_sep : ∀ x, 2 * (g * T / 2) ≤ banditRegret (toMean m₁) x + banditRegret (toMean m₂) x :=
      fun x ↦ by rw [hm₁, hm₂]; exact two_mul_regret_symm T hg_pos x
    have h_kl : ∀ alg : BanditPolicy T,
        InformationTheory.klDiv
          (banditTrajectoryMeasure (toMean m₁) alg T le_rfl)
          (banditTrajectoryMeasure (toMean m₂) alg T le_rfl) < ENNReal.ofReal Λ := by
      intro alg
      rw [hm₁, hm₂, klDiv_banditTrajectoryMeasure_symm T g alg, ENNReal.ofReal_lt_ofReal_iff hΛ]
      have hg_sq : g ^ 2 * T / 2 = (1 - η) ^ 2 * Λ := by
        dsimp [g]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hT_pos.ne']
      rw [hg_sq]
      exact mul_lt_of_lt_one_left hΛ (by nlinarith)
    have h_le := leCam_kl_forall_le_isdmLowerMinimaxQuantile
      (fun (m : M) (alg : BanditPolicy T) ↦ banditTrajectoryMeasure (toMean m) alg T le_rfl)
      (fun m x ↦ banditRegret (toMean m) x)
      (fun m ↦ measurable_banditRegret (toMean m))
      (fun m x ↦ banditRegret_nonneg (toMean m) x)
      hδ0 hδ1 m₁ m₂ h_sep h_kl
    have h_sqrt : Real.sqrt (2 * Λ / T) * (T / 2) = Real.sqrt (T * Λ / 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (T : ℝ) / 2), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hT_pos.ne']
    have h_eq : g * T / 2 = (1 - η) * Real.sqrt (T * Λ / 2) := by
      calc g * T / 2 = (1 - η) * (Real.sqrt (2 * Λ / T) * (T / 2)) := by dsimp [g]; ring
        _ = (1 - η) * Real.sqrt (T * Λ / 2) := by rw [h_sqrt]
    rwa [h_eq] at h_le
  have h_tend : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) * Real.sqrt (T * Λ / 2)))
      Filter.atTop (𝓝 (ENNReal.ofReal (Real.sqrt (T * Λ / 2)))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h_inv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h_inv).mul_const (Real.sqrt (T * Λ / 2))
  exact le_of_tendsto h_tend (Filter.Eventually.of_forall h_step)

/-- **Two-armed Gaussian bandit lower minimax quantile bound**: for horizon `T ≥ 1` and risk
level `δ ∈ (0, 1/2)`, the lower minimax regret quantile satisfies
$\mathfrak{M}_{-}(\delta) \ge \sqrt{T \log(1 / (4\delta(1-\delta))) / 2}$. -/
theorem gaussianBandit_lowerMinimaxQuantile {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ENNReal.ofReal (Real.sqrt (T * Real.log (1 / (4 * δ * (1 - δ))) / 2)) ≤
      isdmLowerMinimaxQuantile
        (fun (μ : Fin 2 → ℝ) (alg : BanditPolicy T) ↦ banditTrajectoryMeasure μ alg T le_rfl)
        banditRegret δ :=
  lowerMinimaxQuantile_ge_of_symm_mem id hT hδ0 hδ1 fun n ↦
    let g : ℝ := (1 - 1 / ((n : ℝ) + 2)) *
      Real.sqrt (2 * Real.log (1 / (4 * δ * (1 - δ))) / T)
    ⟨![g / 2, -(g / 2)], ![-(g / 2), g / 2], rfl, rfl⟩

/-- **Two-armed Gaussian bandit strict minimax quantile bound**: for horizon `T ≥ 1` and risk
level `δ ∈ (0, 1/2)`, the strict minimax regret quantile satisfies
$\mathfrak{M}(\delta) \ge \sqrt{T \log(1 / (4\delta(1-\delta))) / 2}$. -/
theorem gaussianBandit_minimaxQuantile {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ENNReal.ofReal (Real.sqrt (T * Real.log (1 / (4 * δ * (1 - δ))) / 2)) ≤
      isdmMinimaxQuantile
        (fun (μ : Fin 2 → ℝ) (alg : BanditPolicy T) ↦ banditTrajectoryMeasure μ alg T le_rfl)
        banditRegret δ :=
  (gaussianBandit_lowerMinimaxQuantile hT hδ0 hδ1).trans
    (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile _ _ δ)

/-- **Quantile-to-expectation minimax regret lower bound for two-armed Gaussian bandits**:
combining `gaussianBandit_minimaxQuantile` with `isdmMinimaxQuantile_mul_le_isdmMinimaxRisk`
yields $\mathfrak{M} \ge \delta \sqrt{T \log(1 / (4\delta(1-\delta))) / 2}$ for every
`T ≥ 1` and `δ ∈ (0, 1/2)`. -/
theorem gaussianBandit_minimaxRisk {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ENNReal.ofReal (δ * Real.sqrt (T * Real.log (1 / (4 * δ * (1 - δ))) / 2)) ≤
      isdmMinimaxRisk
        (fun (μ : Fin 2 → ℝ) (alg : BanditPolicy T) ↦ banditTrajectoryMeasure μ alg T le_rfl)
        banditRegret := by
  rw [ENNReal.ofReal_mul hδ0.le]
  exact (mul_le_mul_of_nonneg_left (gaussianBandit_minimaxQuantile hT hδ0 hδ1) zero_le).trans
    (isdmMinimaxQuantile_mul_le_isdmMinimaxRisk _ banditRegret
      (fun μ ↦ measurable_banditRegret μ) (fun μ x ↦ banditRegret_nonneg μ x) hδ0)

/-! ### Bounded-Gap Finite-Quantile Non-Vacuity Witness -/

private lemma banditRegret_le_of_abs_sub_le (T : ℕ) {B : ℝ}
    (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (x : BanditHistory T) :
    banditRegret μ.1 x ≤ T * B := by
  rw [banditRegret_def]
  have h_step : ∀ t : Fin T, max (μ.1 0) (μ.1 1) - μ.1 (x t).1 ≤ B := fun t ↦ by
    generalize (x t).1 = a
    fin_cases a
    · simp only [Fin.zero_eta]
      rcases le_total (μ.1 0) (μ.1 1) with h01 | h10
      · rw [max_eq_right h01]
        exact (le_abs_self _).trans (abs_sub_comm (μ.1 1) (μ.1 0) ▸ μ.2)
      · rw [max_eq_left h10, sub_self]
        exact (abs_nonneg _).trans μ.2
    · simp only [Fin.mk_one]
      rcases le_total (μ.1 0) (μ.1 1) with h01 | h10
      · rw [max_eq_right h01, sub_self]
        exact (abs_nonneg _).trans μ.2
      · rw [max_eq_left h10]
        exact (le_abs_self _).trans μ.2
  calc ∑ t : Fin T, (max (μ.1 0) (μ.1 1) - μ.1 (x t).1)
    _ ≤ ∑ _ : Fin T, B := Finset.sum_le_sum fun t _ ↦ h_step t
    _ = (T : ℝ) * B := by simp

/-- Upper bound on the strict minimax regret quantile for bounded-gap two-armed Gaussian bandits:
when `|μ 0 - μ 1| ≤ B` for every model `μ`, `isdmMinimaxQuantile` is at most
`ENNReal.ofReal (T * B)`. -/
theorem gaussianBandit_bounded_minimaxQuantile_le (T : ℕ) (δ B : ℝ) :
    isdmMinimaxQuantile
      (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (alg : BanditPolicy T) ↦
        banditTrajectoryMeasure μ.1 alg T le_rfl)
      (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (x : BanditHistory T) ↦
        banditRegret μ.1 x) δ ≤ ENNReal.ofReal (T * B) := by
  rw [isdmMinimaxQuantile_def]
  refine iInf_le_of_le (constBanditPolicy T 0) (iSup_le fun μ ↦ (lossQuantile_le_iff _ _ _ _).2 ?_)
  have h_empty :
      {x : BanditHistory T | ENNReal.ofReal (T * B) < ENNReal.ofReal (banditRegret μ.1 x)} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact ENNReal.ofReal_le_ofReal (banditRegret_le_of_abs_sub_le T μ x)
  rw [h_empty, measure_empty]
  exact zero_le

/-- Upper bound on the lower minimax regret quantile for bounded-gap two-armed Gaussian bandits:
when `|μ 0 - μ 1| ≤ B` for every model `μ`, `isdmLowerMinimaxQuantile` is at most
`ENNReal.ofReal (T * B)`. -/
theorem gaussianBandit_bounded_lowerMinimaxQuantile_le (T : ℕ) (δ B : ℝ) :
    isdmLowerMinimaxQuantile
      (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (alg : BanditPolicy T) ↦
        banditTrajectoryMeasure μ.1 alg T le_rfl)
      (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (x : BanditHistory T) ↦
        banditRegret μ.1 x) δ ≤ ENNReal.ofReal (T * B) :=
  (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile _ _ δ).trans
    (gaussianBandit_bounded_minimaxQuantile_le T δ B)

/-- Finiteness of the strict minimax regret quantile on bounded-gap two-armed Gaussian bandits
`{μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}`. -/
theorem gaussianBandit_bounded_minimaxQuantile_ne_top (T : ℕ) (δ B : ℝ) :
    isdmMinimaxQuantile
      (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (alg : BanditPolicy T) ↦
        banditTrajectoryMeasure μ.1 alg T le_rfl)
      (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (x : BanditHistory T) ↦
        banditRegret μ.1 x) δ ≠ ⊤ :=
  (gaussianBandit_bounded_minimaxQuantile_le T δ B).trans_lt ENNReal.ofReal_lt_top |>.ne

/-- Finiteness of the lower minimax regret quantile on bounded-gap two-armed Gaussian bandits
`{μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}`. -/
theorem gaussianBandit_bounded_lowerMinimaxQuantile_ne_top (T : ℕ) (δ B : ℝ) :
    isdmLowerMinimaxQuantile
      (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (alg : BanditPolicy T) ↦
        banditTrajectoryMeasure μ.1 alg T le_rfl)
      (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (x : BanditHistory T) ↦
        banditRegret μ.1 x) δ ≠ ⊤ :=
  (gaussianBandit_bounded_lowerMinimaxQuantile_le T δ B).trans_lt ENNReal.ofReal_lt_top |>.ne

/-- Real-valued minimax quantile lower bound on bounded-gap two-armed Gaussian bandits: whenever
`1 ≤ T`, `δ ∈ (0, 1/2)`, and `√(2 log(1 / (4δ(1-δ))) / T) ≤ B`, the finite real-valued lower
minimax quantile over `{μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}` is at least
`√(T log(1 / (4δ(1-δ))) / 2)`. -/
theorem gaussianBandit_bounded_toReal_ge {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (B : ℝ)
    (hB : Real.sqrt (2 * Real.log (1 / (4 * δ * (1 - δ))) / T) ≤ B) :
    Real.sqrt (T * Real.log (1 / (4 * δ * (1 - δ))) / 2) ≤
      (isdmLowerMinimaxQuantile
        (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (alg : BanditPolicy T) ↦
          banditTrajectoryMeasure μ.1 alg T le_rfl)
        (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (x : BanditHistory T) ↦
          banditRegret μ.1 x) δ).toReal := by
  refine (ENNReal.ofReal_le_iff_le_toReal
    (gaussianBandit_bounded_lowerMinimaxQuantile_ne_top T δ B)).1 ?_
  refine lowerMinimaxQuantile_ge_of_symm_mem Subtype.val hT hδ0 hδ1 fun n ↦ ?_
  set Λ : ℝ := Real.log (1 / (4 * δ * (1 - δ)))
  have hΛ : 0 < Λ := log_inv_four_mul_pos hδ0 hδ1
  set η : ℝ := 1 / ((n : ℝ) + 2)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  set g : ℝ := (1 - η) * Real.sqrt (2 * Λ / T)
  have hg_pos : 0 < g := mul_pos (sub_pos.2 hη1) (Real.sqrt_pos.2 (by positivity))
  have hg_le : g ≤ B := by
    have h1 : g ≤ 1 * Real.sqrt (2 * Λ / T) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  refine ⟨⟨![g / 2, -(g / 2)], ?_⟩, ⟨![-(g / 2), g / 2], ?_⟩, rfl, rfl⟩
  · simpa [abs_of_pos hg_pos] using hg_le
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -(g / 2) - g / 2 = -g by ring, abs_neg, abs_of_pos hg_pos]
    exact hg_le

/-- Real-valued strict minimax quantile lower bound on bounded-gap two-armed Gaussian bandits:
whenever `1 ≤ T`, `δ ∈ (0, 1/2)`, and `√(2 log(1 / (4δ(1-δ))) / T) ≤ B`, the finite real-valued
strict minimax quantile over `{μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}` is at least
`√(T log(1 / (4δ(1-δ))) / 2)`. -/
theorem gaussianBandit_bounded_minimaxQuantile_toReal_ge {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (B : ℝ)
    (hB : Real.sqrt (2 * Real.log (1 / (4 * δ * (1 - δ))) / T) ≤ B) :
    Real.sqrt (T * Real.log (1 / (4 * δ * (1 - δ))) / 2) ≤
      (isdmMinimaxQuantile
        (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (alg : BanditPolicy T) ↦
          banditTrajectoryMeasure μ.1 alg T le_rfl)
        (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (x : BanditHistory T) ↦
          banditRegret μ.1 x) δ).toReal :=
  (gaussianBandit_bounded_toReal_ge hT hδ0 hδ1 B hB).trans
    (ENNReal.toReal_mono (gaussianBandit_bounded_minimaxQuantile_ne_top T δ B)
      (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile _ _ δ))

/-- **Bounded-gap finite-quantile non-vacuity witness**: there exist horizon `T ≥ 1`, risk level
`δ ∈ (0, 1/2)`, and gap bound `B > 0` (witnessed by `T = 1`, `δ = 1 / 4`, `B = 2`) satisfying the
threshold `√(2 log(1 / (4δ(1-δ))) / T) ≤ B`, for which the bounded-gap model class
`{μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}` is nonempty and both the lower and strict minimax regret
quantiles are strictly positive and finite. -/
theorem exists_gaussianBandit_bounded_finite_witness :
    ∃ (T : ℕ) (δ B : ℝ),
      1 ≤ T ∧
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      Real.sqrt (2 * Real.log (1 / (4 * δ * (1 - δ))) / T) ≤ B ∧
      Nonempty {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B} ∧
      0 < Real.sqrt (T * Real.log (1 / (4 * δ * (1 - δ))) / 2) ∧
      ENNReal.ofReal (Real.sqrt (T * Real.log (1 / (4 * δ * (1 - δ))) / 2)) ≤
        isdmLowerMinimaxQuantile
          (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (alg : BanditPolicy T) ↦
            banditTrajectoryMeasure μ.1 alg T le_rfl)
          (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (x : BanditHistory T) ↦
            banditRegret μ.1 x) δ ∧
      isdmMinimaxQuantile
        (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (alg : BanditPolicy T) ↦
          banditTrajectoryMeasure μ.1 alg T le_rfl)
        (fun (μ : {μ : Fin 2 → ℝ // |μ 0 - μ 1| ≤ B}) (x : BanditHistory T) ↦
          banditRegret μ.1 x) δ < ⊤ := by
  have hΛ : 0 < Real.log (1 / (4 * (1 / 4 : ℝ) * (1 - 1 / 4))) :=
    log_inv_four_mul_pos (by norm_num) (by norm_num)
  have h_log_le : Real.log (1 / (4 * (1 / 4 : ℝ) * (1 - 1 / 4))) ≤ 1 / 3 := by
    rw [show (1 : ℝ) / (4 * (1 / 4) * (1 - 1 / 4)) = 4 / 3 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hB : Real.sqrt (2 * Real.log (1 / (4 * (1 / 4 : ℝ) * (1 - 1 / 4))) / (1 : ℕ)) ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [Nat.cast_one, div_one]
    linarith
  refine ⟨1, 1 / 4, 2, le_rfl, ⟨by norm_num, by norm_num⟩, hB, ⟨⟨0, by simp⟩⟩,
    Real.sqrt_pos.2 (by positivity), ?_, ?_⟩
  · exact (ENNReal.ofReal_le_iff_le_toReal
      (gaussianBandit_bounded_lowerMinimaxQuantile_ne_top 1 (1 / 4) 2)).2
      (gaussianBandit_bounded_toReal_ge le_rfl (by norm_num) (by norm_num) 2 hB)
  · exact (gaussianBandit_bounded_minimaxQuantile_le 1 (1 / 4) 2).trans_lt ENNReal.ofReal_lt_top

end

end Papers.arxiv_2510_05808
