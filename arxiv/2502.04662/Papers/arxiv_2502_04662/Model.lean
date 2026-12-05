module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

/-!
# Policy Evaluation Model, Linear Function Approximation, and Single-Sample TD(0)

This module formalizes the Markov reward process model, discounted value function, trajectory
expectation representation, linear value function approximation, and single-sample $\mathrm{TD}(0)$
operators and norm bounds of Sreejeet Maity and Aritra Mitra, *Adversarially-Robust TD Learning
with Markovian Data: Finite-Time Rates and Fundamental Limits*
(`Main.tex`, `arXiv:2502.04662v1`).

## Main declarations

- `Papers.arxiv_2502_04662.policyBellman`, `Papers.arxiv_2502_04662.valueFunction`,
  `Papers.arxiv_2502_04662.policyBellman_valueFunction`,
  `Papers.arxiv_2502_04662.valueFunction_eq_integral_markovChainLaw`:
  policy Bellman operator, discounted value function, Bellman fixed-point identity, and trajectory
  expectation representation under `TauCeti.Probability.markovChainLaw`.
- `Papers.arxiv_2502_04662.featureMatrix`, `Papers.arxiv_2502_04662.approxValue`,
  `Papers.arxiv_2502_04662.IsNormalizedFeature`, `Papers.arxiv_2502_04662.HasFullColumnRank`:
  linear value function approximation $\hat{V}_\theta(s) = \langle \phi(s), \theta \rangle$.
- `Papers.arxiv_2502_04662.tdMatrix`, `Papers.arxiv_2502_04662.tdRewardVec`,
  `Papers.arxiv_2502_04662.tdDirection`, `Papers.arxiv_2502_04662.tdStep`,
  `Papers.arxiv_2502_04662.norm_tdMatrix_le_two`:
  single-sample $\mathrm{TD}(0)$ operators $A_t, b_t, g_t$, parameter update, and operator norm
  bound $\|A_t\|_2 \le 2$.

## Source correspondence

- `\label{sec:model}`, `\label{eqn:v_cum}` (`Main.tex:201–218`):
  `policyBellman`, `valueFunction`, `policyBellman_valueFunction`,
  `valueFunction_eq_integral_markovChainLaw`, `featureMatrix`, `approxValue`,
  `IsNormalizedFeature`, `HasFullColumnRank`.
- `\label{eqn:TD(0)update}` (`Main.tex:219–229`):
  `tdMatrix`, `tdRewardVec`, `tdDirection`, `tdStep`.
- `\label{eqn:norms}` (`Main.tex:518–521`, single-sample part):
  `norm_tdMatrix_le`, `norm_tdMatrix_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04662

open scoped BigOperators Matrix InnerProductSpace Topology NNReal ENNReal
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Markov Reward Process and Discounted Value Function -/

section ValueFunction

variable {S : Type*} [Fintype S]

/-- Single-step policy Bellman operator $(\mathcal{T}_\mu V)(s) = R_\mu(s) + \gamma (P_\mu V)(s)$
on a finite state space `S`. -/
def policyBellman (P : Matrix S S ℝ) (R : S → ℝ) (γ : ℝ) (V : S → ℝ) : S → ℝ :=
  fun s ↦ R s + γ * (P *ᵥ V) s

lemma policyBellman_def (P : Matrix S S ℝ) (R : S → ℝ) (γ : ℝ) (V : S → ℝ) :
    policyBellman P R γ V = fun s ↦ R s + γ * (P *ᵥ V) s := by
  rfl

@[simp, grind =]
lemma policyBellman_apply (P : Matrix S S ℝ) (R : S → ℝ) (γ : ℝ) (V : S → ℝ) (s : S) :
    policyBellman P R γ V s = R s + γ * (P *ᵥ V) s := by
  rfl

/-- Iterated expected reward vector $t \mapsto P_\mu^t R_\mu$ defined without `DecidableEq S` via
iterated matrix-vector multiplication. -/
def iterExpectedReward (P : Matrix S S ℝ) (R : S → ℝ) (t : ℕ) : S → ℝ :=
  (fun V ↦ P *ᵥ V)^[t] R

lemma iterExpectedReward_def (P : Matrix S S ℝ) (R : S → ℝ) (t : ℕ) :
    iterExpectedReward P R t = (fun V ↦ P *ᵥ V)^[t] R := by
  rfl

@[simp, grind =]
lemma iterExpectedReward_zero (P : Matrix S S ℝ) (R : S → ℝ) :
    iterExpectedReward P R 0 = R := by
  rfl

@[simp, grind =]
lemma iterExpectedReward_succ (P : Matrix S S ℝ) (R : S → ℝ) (t : ℕ) :
    iterExpectedReward P R (t + 1) = P *ᵥ iterExpectedReward P R t := by
  rw [iterExpectedReward_def, iterExpectedReward_def, Function.iterate_succ_apply']

/-- Equivalence of `iterExpectedReward P R t` with matrix-power multiplication `(P ^ t) *ᵥ R`. -/
theorem iterExpectedReward_eq_pow_mulVec [DecidableEq S] (P : Matrix S S ℝ) (R : S → ℝ) (t : ℕ) :
    iterExpectedReward P R t = (P ^ t) *ᵥ R := by
  induction t with
  | zero => simp
  | succ t ih => rw [iterExpectedReward_succ, ih, pow_succ', ← Matrix.mulVec_mulVec]

/-- Discounted cumulative value function
$V_\mu(s) = \sum_{t=0}^\infty \gamma^t (P_\mu^t R_\mu)(s)$ of a Markov reward process
$(P_\mu, R_\mu, \gamma)$. -/
noncomputable def valueFunction (P : Matrix S S ℝ) (R : S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  ∑' t : ℕ, γ ^ t * iterExpectedReward P R t s

lemma valueFunction_def (P : Matrix S S ℝ) (R : S → ℝ) (γ : ℝ) :
    valueFunction P R γ = fun s ↦ ∑' t : ℕ, γ ^ t * iterExpectedReward P R t s := by
  rfl

@[simp, grind =]
lemma valueFunction_apply (P : Matrix S S ℝ) (R : S → ℝ) (γ : ℝ) (s : S) :
    valueFunction P R γ s = ∑' t : ℕ, γ ^ t * iterExpectedReward P R t s := by
  rfl

private lemma abs_mulVec_le_of_isStochasticMatrix {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {R : S → ℝ} {rBar : ℝ}
    (hR : ∀ s, |R s| ≤ rBar) (s : S) :
    |(P *ᵥ R) s| ≤ rBar := by
  simp only [Matrix.mulVec, dotProduct]
  calc
    |∑ s' : S, P s s' * R s'|
      ≤ ∑ s' : S, |P s s' * R s'| := abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, P s s' * |R s'| := by
        refine sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hP.nonneg s s')]
    _ ≤ ∑ s' : S, P s s' * rBar :=
        sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hR s') (hP.nonneg s s')
    _ = (∑ s' : S, P s s') * rBar := (sum_mul ..).symm
    _ = rBar := by rw [hP.row_sum s, one_mul]

/-- Uniform bound $|(P_\mu^t R_\mu)(s)| \le \bar{r}$ for any row-stochastic matrix `P` and reward
vector bounded pointwise by `rBar`. -/
theorem abs_iterExpectedReward_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {R : S → ℝ} {rBar : ℝ} (hR : ∀ s, |R s| ≤ rBar) (t : ℕ) (s : S) :
    |iterExpectedReward P R t s| ≤ rBar := by
  induction t generalizing s with
  | zero => simpa using hR s
  | succ t ih =>
    rw [iterExpectedReward_succ]
    exact abs_mulVec_le_of_isStochasticMatrix hP ih s

omit [Fintype S] in
private lemma exists_nonneg_bound_finite [Finite S] (R : S → ℝ) :
    ∃ rBar : ℝ, 0 ≤ rBar ∧ ∀ s, |R s| ≤ rBar := by
  cases nonempty_fintype S
  by_cases hS : Nonempty S
  · refine ⟨univ.sup' univ_nonempty (fun s ↦ |R s|), ?_,
      fun s ↦ le_sup' (fun x ↦ |R x|) (mem_univ s)⟩
    exact (abs_nonneg (R (Classical.arbitrary S))).trans
      (le_sup' (fun x ↦ |R x|) (mem_univ (Classical.arbitrary S)))
  · refine ⟨0, le_rfl, fun s ↦ False.elim (hS ⟨s⟩)⟩

/-- Summability of the discounted expected reward series
$\sum_{t=0}^\infty \gamma^t (P_\mu^t R_\mu)(s)$ for any row-stochastic matrix `P` and
discount factor `|γ| < 1`. -/
theorem summable_discountedReward {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (R : S → ℝ) {γ : ℝ} (hγ : |γ| < 1) (s : S) :
    Summable (fun t : ℕ ↦ γ ^ t * iterExpectedReward P R t s) := by
  obtain ⟨rBar, _, hR⟩ := exists_nonneg_bound_finite R
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right rBar) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_iterExpectedReward_le hP hR t s)
    (pow_nonneg (abs_nonneg γ) t)

/-- The discounted cumulative value function $V_\mu$ is a fixed point of the policy Bellman
operator $\mathcal{T}_\mu$: $\mathcal{T}_\mu V_\mu = V_\mu$. -/
theorem policyBellman_valueFunction {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (R : S → ℝ) {γ : ℝ} (hγ : |γ| < 1) :
    policyBellman P R γ (valueFunction P R γ) = valueFunction P R γ := by
  ext s
  rw [policyBellman_apply, valueFunction_apply]
  have hsum_s := summable_discountedReward hP R hγ s
  have hsplit := hsum_s.tsum_eq_zero_add
  simp only [pow_zero, one_mul, iterExpectedReward_zero] at hsplit
  rw [hsplit]
  congr 1
  simp only [Matrix.mulVec, dotProduct, valueFunction_apply]
  have hsum_pair :
      ∀ s' : S, Summable (fun t : ℕ ↦ P s s' * (γ ^ t * iterExpectedReward P R t s')) :=
    fun s' ↦ (summable_discountedReward hP R hγ s').mul_left (P s s')
  have hcomm :
      ∑ s' : S, P s s' * (∑' t : ℕ, γ ^ t * iterExpectedReward P R t s') =
        ∑' t : ℕ, ∑ s' : S, P s s' * (γ ^ t * iterExpectedReward P R t s') := by
    calc
      ∑ s' : S, P s s' * (∑' t : ℕ, γ ^ t * iterExpectedReward P R t s')
        = ∑ s' : S, ∑' t : ℕ, P s s' * (γ ^ t * iterExpectedReward P R t s') :=
          sum_congr rfl fun s' _ ↦
            ((summable_discountedReward hP R hγ s').tsum_mul_left (P s s')).symm
      _ = ∑' t : ℕ, ∑ s' : S, P s s' * (γ ^ t * iterExpectedReward P R t s') :=
          (Summable.tsum_finsetSum fun s' _ ↦ hsum_pair s').symm
  rw [hcomm, ← (summable_sum fun s' _ ↦ hsum_pair s').tsum_mul_left γ]
  refine tsum_congr fun t ↦ ?_
  rw [pow_succ', iterExpectedReward_succ, Matrix.mulVec, dotProduct]
  simp only [mul_assoc, mul_left_comm, mul_sum]

/-- Matrix fixed-point identity $(I - \gamma P_\mu) V_\mu = R_\mu$ for the discounted value
function $V_\mu$. -/
theorem one_sub_smul_mulVec_valueFunction [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (R : S → ℝ) {γ : ℝ} (hγ : |γ| < 1) :
    (1 - γ • P) *ᵥ valueFunction P R γ = R := by
  have hfp := congrFun (policyBellman_valueFunction hP R hγ)
  ext s
  have hs := hfp s
  simp only [policyBellman_apply] at hs
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linarith

/-- Canonical `Matrix.rowStochastic ℝ≥0 S` element attached to a real row-stochastic matrix `P`. -/
noncomputable def toRowStochasticNNReal [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun i j ↦ Real.toNNReal (P i j), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ NNReal.zero_le_coe, fun i ↦ NNReal.eq ?_⟩
    push_cast
    exact (sum_congr rfl fun j _ ↦ Real.coe_toNNReal _ (hP.nonneg i j)).trans (hP.row_sum i)⟩

/-- Canonical Markov transition kernel `Kernel S S` induced by a row-stochastic matrix `P`. -/
noncomputable def markovKernel [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) : Kernel S S :=
  Matrix.rowStochastic.toKernel (toRowStochasticNNReal hP)

/-- `markovKernel hP` is a Markov kernel. -/
instance instIsMarkovKernel_markovKernel [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    IsMarkovKernel (markovKernel hP) := by
  rw [markovKernel]
  infer_instance

/-- Singleton transition probability of `markovKernel hP` equals `ENNReal.ofReal (P s s')`. -/
@[simp]
lemma markovKernel_apply_singleton [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (s s' : S) :
    markovKernel hP s {s'} = ENNReal.ofReal (P s s') := by
  simp [markovKernel, toRowStochasticNNReal, ENNReal.ofReal]

/-- Trajectory-space expectation identity
$V_\mu(s) = \mathbb{E}_{s_0 = s}\!\left[\sum_{t=0}^\infty \gamma^t R_\mu(s_t)\right]$ connecting
`valueFunction` to the canonical Markov chain path measure `markovChainLaw`. -/
theorem valueFunction_eq_integral_markovChainLaw [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (R : S → ℝ) {γ : ℝ} (hγ : |γ| < 1) (s : S) :
    valueFunction P R γ s =
      ∫ ω, (∑' t : ℕ, γ ^ t * R (ω t))
        ∂(markovChainLaw (Measure.dirac s) (markovKernel hP)) := by
  let μ := markovChainLaw (Measure.dirac s) (markovKernel hP)
  obtain ⟨rBar, _, hR⟩ := exists_nonneg_bound_finite R
  have hmeas_eval : ∀ t : ℕ, Measurable (fun ω : ℕ → S ↦ γ ^ t * R (ω t)) := fun t ↦
    measurable_const.mul ((Measurable.of_discrete (f := R)).comp (measurable_pi_apply t))
  have hint_term : ∀ t : ℕ, Integrable (fun ω : ℕ → S ↦ γ ^ t * R (ω t)) μ := fun t ↦
    Integrable.of_bound (hmeas_eval t).aestronglyMeasurable (|γ| ^ t * rBar)
      (Eventually.of_forall fun ω ↦ by
        change ‖γ ^ t * R (ω t)‖ ≤ |γ| ^ t * rBar
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (hR (ω t)) (pow_nonneg (abs_nonneg γ) t))
  have hsum_norm : Summable (fun t : ℕ ↦ ∫ ω, ‖γ ^ t * R (ω t)‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right rBar)
    calc
      ∫ ω, ‖γ ^ t * R (ω t)‖ ∂μ
        ≤ ∫ _ : ℕ → S, (|γ| ^ t * rBar) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ω ↦ by
              change ‖γ ^ t * R (ω t)‖ ≤ |γ| ^ t * rBar
              rw [Real.norm_eq_abs, abs_mul, abs_pow]
              exact mul_le_mul_of_nonneg_left (hR (ω t)) (pow_nonneg (abs_nonneg γ) t))
      _ = |γ| ^ t * rBar := by simp [μ]
  change valueFunction P R γ s = ∫ ω, (∑' t : ℕ, γ ^ t * R (ω t)) ∂μ
  rw [← integral_tsum_of_summable_integral_norm hint_term hsum_norm, valueFunction_apply]
  refine tsum_congr fun t ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hmap : μ.map (fun ω : ℕ → S ↦ ω t) = ((markovKernel hP ^ t) ∘ₘ Measure.dirac s) :=
    MeasureTheory.Measure.markovChainLaw_map_eval (Measure.dirac s) (markovKernel hP) t
  have hint_R : Integrable R (μ.map (fun ω : ℕ → S ↦ ω t)) :=
    Integrable.of_bound (Measurable.of_discrete (f := R)).aestronglyMeasurable rBar
      (Eventually.of_forall fun s' ↦ by simpa [Real.norm_eq_abs] using hR s')
  rw [← integral_map (measurable_pi_apply t).aemeasurable hint_R.aestronglyMeasurable,
    integral_fintype hint_R, iterExpectedReward_eq_pow_mulVec, Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun s' _ ↦ ?_
  have hsing : (μ.map (fun ω : ℕ → S ↦ ω t)).real {s'} = (P ^ t) s s' := by
    rw [hmap, Measure.real_def,
      Measure.bind_apply (measurableSet_singleton s') (markovKernel hP ^ t).aemeasurable,
      lintegral_dirac' _ Measurable.of_discrete, markovKernel,
      ← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      ENNReal.coe_toReal]
    have hpow : ∀ (k : ℕ) (i j : S),
        (((toRowStochasticNNReal hP) ^ k).val i j : ℝ) = (P ^ k) i j := by
      intro k
      induction k with
      | zero =>
        intro i j
        simp only [pow_zero, Submonoid.coe_one, Matrix.one_apply]
        split_ifs <;> simp
      | succ k ih =>
        intro i j
        simp only [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_mul]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [ih i u]
        simp [toRowStochasticNNReal, Real.coe_toNNReal _ (hP.nonneg u j)]
    exact hpow t s s'
  rw [hsing, smul_eq_mul]

end ValueFunction

/-! ### 2. Linear Function Approximation -/

section LinearFunctionApproximation

variable {S : Type*} {K : ℕ}

/-- Feature matrix $\Phi \in \mathbb{R}^{S \times \mathrm{Fin}\,K}$ whose $s$-th row is the
feature vector $\phi(s) \in \mathbb{R}^K$. -/
def featureMatrix (ϕ : S → EuclideanSpace ℝ (Fin K)) : Matrix S (Fin K) ℝ :=
  Matrix.of fun s k ↦ ϕ s k

lemma featureMatrix_def (ϕ : S → EuclideanSpace ℝ (Fin K)) :
    featureMatrix ϕ = Matrix.of fun s k ↦ ϕ s k := by
  rfl

@[simp, grind =]
lemma featureMatrix_apply (ϕ : S → EuclideanSpace ℝ (Fin K)) (s : S) (k : Fin K) :
    featureMatrix ϕ s k = ϕ s k := by
  rfl

/-- Parametric linear value function approximation
$\hat{V}_\theta(s) = \langle \phi(s), \theta \rangle$. -/
noncomputable def approxValue (ϕ : S → EuclideanSpace ℝ (Fin K))
    (θ : EuclideanSpace ℝ (Fin K)) (s : S) : ℝ :=
  ⟪ϕ s, θ⟫_ℝ

lemma approxValue_def (ϕ : S → EuclideanSpace ℝ (Fin K)) (θ : EuclideanSpace ℝ (Fin K)) :
    approxValue ϕ θ = fun s ↦ ⟪ϕ s, θ⟫_ℝ := by
  rfl

@[simp, grind =]
lemma approxValue_apply (ϕ : S → EuclideanSpace ℝ (Fin K)) (θ : EuclideanSpace ℝ (Fin K))
    (s : S) : approxValue ϕ θ s = ⟪ϕ s, θ⟫_ℝ := by
  rfl

/-- Matrix-vector representation $\hat{V}_\theta(s) = (\Phi\theta)(s)$. -/
theorem approxValue_eq_mulVec (ϕ : S → EuclideanSpace ℝ (Fin K)) (θ : EuclideanSpace ℝ (Fin K))
    (s : S) : approxValue ϕ θ s = ((featureMatrix ϕ) *ᵥ (fun k ↦ θ k)) s := by
  rw [approxValue_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.mulVec, dotProduct, dotProduct]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [featureMatrix_apply, mul_comm]

/-- Feature normalization hypothesis $\|\phi(s)\|_2 \le 1$ for all $s \in S$. -/
def IsNormalizedFeature (ϕ : S → EuclideanSpace ℝ (Fin K)) : Prop :=
  ∀ s : S, ‖ϕ s‖ ≤ 1

lemma isNormalizedFeature_def (ϕ : S → EuclideanSpace ℝ (Fin K)) :
    IsNormalizedFeature ϕ = ∀ s : S, ‖ϕ s‖ ≤ 1 := by
  rfl

@[simp, grind =]
lemma isNormalizedFeature_iff (ϕ : S → EuclideanSpace ℝ (Fin K)) :
    IsNormalizedFeature ϕ ↔ ∀ s : S, ‖ϕ s‖ ≤ 1 := by
  rfl

/-- Pointwise norm bound $\|\phi(s)\|_2 \le 1$ extracted from `IsNormalizedFeature ϕ`. -/
theorem IsNormalizedFeature.norm_le_one {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) (s : S) : ‖ϕ s‖ ≤ 1 :=
  hϕ s

/-- Equivalence between $\|\phi(s)\|_2 \le 1$ and $\|\phi(s)\|_2^2 \le 1$. -/
theorem isNormalizedFeature_iff_sq_le_one (ϕ : S → EuclideanSpace ℝ (Fin K)) :
    IsNormalizedFeature ϕ ↔ ∀ s : S, ‖ϕ s‖ ^ 2 ≤ 1 := by
  refine forall_congr' fun s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> nlinarith [norm_nonneg (ϕ s)]

/-- Full column rank hypothesis on the feature map $\phi$: if $\langle \phi(s), \theta \rangle = 0$
for all $s \in S$, then $\theta = 0$. -/
def HasFullColumnRank (ϕ : S → EuclideanSpace ℝ (Fin K)) : Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin K), (∀ s : S, ⟪ϕ s, θ⟫_ℝ = 0) → θ = 0

lemma hasFullColumnRank_def (ϕ : S → EuclideanSpace ℝ (Fin K)) :
    HasFullColumnRank ϕ = ∀ θ : EuclideanSpace ℝ (Fin K), (∀ s : S, ⟪ϕ s, θ⟫_ℝ = 0) → θ = 0 := by
  rfl

@[simp, grind =]
lemma hasFullColumnRank_iff (ϕ : S → EuclideanSpace ℝ (Fin K)) :
    HasFullColumnRank ϕ ↔ ∀ θ : EuclideanSpace ℝ (Fin K), (∀ s : S, ⟪ϕ s, θ⟫_ℝ = 0) → θ = 0 := by
  rfl

/-- Injectivity implication extracted from `HasFullColumnRank ϕ`. -/
theorem HasFullColumnRank.eq_zero {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (h : HasFullColumnRank ϕ) {θ : EuclideanSpace ℝ (Fin K)}
    (h0 : ∀ s : S, ⟪ϕ s, θ⟫_ℝ = 0) : θ = 0 :=
  h θ h0

/-- Coordinatewise bound $|[\phi(s)]_i| \le 1$ under feature normalization. -/
theorem abs_apply_le_one_of_isNormalizedFeature {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) (s : S) (i : Fin K) :
    |ϕ s i| ≤ 1 := by
  have h1 : |ϕ s i| ≤ ‖ϕ s‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (ϕ s) i
  exact h1.trans (hϕ s)

end LinearFunctionApproximation

/-! ### 3. Single-Sample TD(0) Operators -/

section SingleSampleTD

variable {S : Type*} {K : ℕ}

/-- Single-sample TD linear operator
$A(s, s') = \gamma \phi(s)\phi(s')^\top - \phi(s)\phi(s)^\top$ on
`EuclideanSpace ℝ (Fin K)`. -/
noncomputable def tdMatrix (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  ((γ • innerSL ℝ (ϕ s')) - innerSL ℝ (ϕ s)).smulRight (ϕ s)

lemma tdMatrix_def (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S) :
    tdMatrix ϕ γ s s' = ((γ • innerSL ℝ (ϕ s')) - innerSL ℝ (ϕ s)).smulRight (ϕ s) := by
  rfl

@[simp, grind =]
lemma tdMatrix_apply (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S)
    (θ : EuclideanSpace ℝ (Fin K)) :
    tdMatrix ϕ γ s s' θ = (γ * ⟪ϕ s', θ⟫_ℝ - ⟪ϕ s, θ⟫_ℝ) • ϕ s := by
  simp [tdMatrix_def, sub_smul]

/-- Single-sample TD reward vector $b(s, r) = r \phi(s)$. -/
def tdRewardVec (ϕ : S → EuclideanSpace ℝ (Fin K)) (s : S) (r : ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  r • ϕ s

lemma tdRewardVec_def (ϕ : S → EuclideanSpace ℝ (Fin K)) (s : S) (r : ℝ) :
    tdRewardVec ϕ s r = r • ϕ s := by
  rfl

@[simp, grind =]
lemma tdRewardVec_apply (ϕ : S → EuclideanSpace ℝ (Fin K)) (s : S) (r : ℝ) :
    tdRewardVec ϕ s r = r • ϕ s := by
  rfl

/-- Single-sample $\mathrm{TD}(0)$ update direction
$g(s, s', r, \theta) = (r + \gamma \langle \phi(s'), \theta \rangle -
\langle \phi(s), \theta \rangle)\phi(s)$. -/
noncomputable def tdDirection (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  (r + γ * ⟪ϕ s', θ⟫_ℝ - ⟪ϕ s, θ⟫_ℝ) • ϕ s

lemma tdDirection_def (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    tdDirection ϕ γ s s' r θ = (r + γ * ⟪ϕ s', θ⟫_ℝ - ⟪ϕ s, θ⟫_ℝ) • ϕ s := by
  rfl

@[simp, grind =]
lemma tdDirection_apply (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    tdDirection ϕ γ s s' r θ = (r + γ * ⟪ϕ s', θ⟫_ℝ - ⟪ϕ s, θ⟫_ℝ) • ϕ s := by
  rfl

/-- Affine decomposition $g(s, s', r, \theta) = A(s, s')\theta + b(s, r)$ of the single-sample
$\mathrm{TD}(0)$ update direction. -/
theorem tdDirection_eq_tdMatrix_add_tdRewardVec (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ)
    (s s' : S) (r : ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    tdDirection ϕ γ s s' r θ = tdMatrix ϕ γ s s' θ + tdRewardVec ϕ s r := by
  rw [tdDirection_def, tdMatrix_apply, tdRewardVec_def, ← add_smul]
  congr 1
  ring

/-- Single-step $\mathrm{TD}(0)$ parameter update
$\theta' = \theta + \alpha g(s, s', r, \theta)$. -/
noncomputable def tdStep (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S) (r α : ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  θ + α • tdDirection ϕ γ s s' r θ

lemma tdStep_def (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S) (r α : ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    tdStep ϕ γ s s' r α θ = θ + α • tdDirection ϕ γ s s' r θ := by
  rfl

/-- Operator norm bound $\|A(s, s')\|_2 \le 1 + \gamma$ under feature normalization and
$\gamma \ge 0$. -/
theorem norm_tdMatrix_le {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {γ : ℝ} (hγ : 0 ≤ γ) (s s' : S) :
    ‖tdMatrix ϕ γ s s'‖ ≤ 1 + γ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun θ ↦ ?_
  rw [tdMatrix_apply, norm_smul, Real.norm_eq_abs]
  have hcs1 : |⟪ϕ s', θ⟫_ℝ| ≤ ‖θ‖ :=
    (abs_real_inner_le_norm (ϕ s') θ).trans
      ((mul_le_mul_of_nonneg_right (hϕ s') (norm_nonneg θ)).trans (by rw [one_mul]))
  have hcs2 : |⟪ϕ s, θ⟫_ℝ| ≤ ‖θ‖ :=
    (abs_real_inner_le_norm (ϕ s) θ).trans
      ((mul_le_mul_of_nonneg_right (hϕ s) (norm_nonneg θ)).trans (by rw [one_mul]))
  have h1 : |γ * ⟪ϕ s', θ⟫_ℝ - ⟪ϕ s, θ⟫_ℝ| ≤ (1 + γ) * ‖θ‖ := by
    calc
      |γ * ⟪ϕ s', θ⟫_ℝ - ⟪ϕ s, θ⟫_ℝ|
        ≤ |γ * ⟪ϕ s', θ⟫_ℝ| + |⟪ϕ s, θ⟫_ℝ| := abs_sub _ _
      _ = γ * |⟪ϕ s', θ⟫_ℝ| + |⟪ϕ s, θ⟫_ℝ| := by rw [abs_mul, abs_of_nonneg hγ]
      _ ≤ γ * ‖θ‖ + ‖θ‖ := add_le_add (mul_le_mul_of_nonneg_left hcs1 hγ) hcs2
      _ = (1 + γ) * ‖θ‖ := by ring
  calc
    |γ * ⟪ϕ s', θ⟫_ℝ - ⟪ϕ s, θ⟫_ℝ| * ‖ϕ s‖
      ≤ |γ * ⟪ϕ s', θ⟫_ℝ - ⟪ϕ s, θ⟫_ℝ| * 1 :=
        mul_le_mul_of_nonneg_left (hϕ s) (abs_nonneg _)
    _ = |γ * ⟪ϕ s', θ⟫_ℝ - ⟪ϕ s, θ⟫_ℝ| := mul_one _
    _ ≤ (1 + γ) * ‖θ‖ := h1

/-- Operator norm bound $\|A(s, s')\|_2 \le 2$ under feature normalization and
$\gamma \in [0, 1]$. -/
theorem norm_tdMatrix_le_two {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (s s' : S) :
    ‖tdMatrix ϕ γ s s'‖ ≤ 2 :=
  (norm_tdMatrix_le hϕ hγ0 s s').trans (by linarith)

end SingleSampleTD

end Papers.arxiv_2502_04662
