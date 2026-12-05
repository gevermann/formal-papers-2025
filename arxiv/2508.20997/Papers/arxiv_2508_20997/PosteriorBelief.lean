module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2508_20997.SystemModel

/-!
# Posterior Belief State & Block Conditional Entropy (`arXiv:2508.20997`, Section III-A)

Formalization of the simplified block conditional entropy expansion,
Bayes posterior cancellation, posterior belief state process
(`Definition 4`), recursive Bayes update, and
exact bridges to `SystemModel.blockJointPMF` and `condEntropyRVReal` from Siyao Li, Shuangyang Li,
and Giuseppe Caire, *On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block
Memory and Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.pathLikelihood`,
  `Papers.arxiv_2508_20997.posteriorStateSimplified`,
  `Papers.arxiv_2508_20997.posteriorState_cancel_directedPolicy`,
  `Papers.arxiv_2508_20997.blockCondEntropyExpansion`,
  `Papers.arxiv_2508_20997.blockCondEntropyExpansion_eq_sum_neg_log`,
  `Papers.arxiv_2508_20997.blockCondEntropyExpansion_eq_sum_negMulLog`.
- `Papers.arxiv_2508_20997.uniformInitialBelief`,
  `Papers.arxiv_2508_20997.bayesStepFunc`,
  `Papers.arxiv_2508_20997.bayesStep_cancel_policyProb`,
  `Papers.arxiv_2508_20997.iteratedBayesStep`,
  `Papers.arxiv_2508_20997.iteratedPosteriorBelief`,
  `Papers.arxiv_2508_20997.iteratedPosteriorBelief_eq_posteriorStateSimplified`.
- `Papers.arxiv_2508_20997.blockJointPMF_posterior_eq_posteriorStateSimplified`,
  `Papers.arxiv_2508_20997.blockJointPMF_posterior_eq_iteratedPosteriorBelief`,
  `Papers.arxiv_2508_20997.condEntropyRVReal_blockJointPMF_eq_blockCondEntropyExpansion`.

## Source correspondence

- Equation (10) (`\label{eq:mutual-info}`, lines 490–494): `blockCondEntropyExpansion`,
  `blockCondEntropyExpansion_eq_sum_neg_log`, `blockCondEntropyExpansion_eq_sum_negMulLog`,
  `condEntropyRVReal_blockJointPMF_eq_blockCondEntropyExpansion`.
- Equation (11) (`\label{eq:state-simplified}`, lines 501–508): `pathLikelihood`,
  `posteriorStateSimplified`, `posteriorState_cancel_directedPolicy`,
  `blockJointPMF_posterior_eq_posteriorStateSimplified`.
- Definition 4 (`\label{def:Ki}`, lines 515–527): `uniformInitialBelief`,
  `iteratedPosteriorBelief`, `blockJointPMF_posterior_eq_iteratedPosteriorBelief`.
- Equation (12) (`\label{eq:psp-recursive}`, lines 540–545): `bayesStepFunc`,
  `bayesStep_cancel_policyProb`, `iteratedPosteriorBelief_eq_posteriorStateSimplified`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_20997

/-! ### 1. Block Conditional Entropy & Bayes Posterior -/

section PosteriorAndBlockEntropy

variable {M Q : ℕ} {X : Type*}

/-- Per-block feedback likelihood product $\prod_{j=1}^{\mathsf{Q}} W(z_j \mid x_j, m)$
for state $m \in \mathrm{Fin}\,M$, input sequence $x \in \mathrm{Fin}\,Q \to X$, and binary feedback
sequence $z \in \mathrm{Fin}\,Q \to \mathrm{Bool}$. -/
def pathLikelihood (W : Bool → X → Fin M → ℝ) (x : Fin Q → X) (z : Fin Q → Bool)
    (m : Fin M) : ℝ :=
  ∏ j : Fin Q, W (z j) (x j) m

/-- Definitional unfolding of `pathLikelihood`. -/
lemma pathLikelihood_def (W : Bool → X → Fin M → ℝ) (x : Fin Q → X) (z : Fin Q → Bool)
    (m : Fin M) :
    pathLikelihood W x z m = ∏ j : Fin Q, W (z j) (x j) m := rfl

/-- Pointwise evaluation of `pathLikelihood`. -/
@[simp, grind =]
lemma pathLikelihood_apply (W : Bool → X → Fin M → ℝ) (x : Fin Q → X) (z : Fin Q → Bool)
    (m : Fin M) :
    pathLikelihood W x z m = ∏ j : Fin Q, W (z j) (x j) m := rfl

/-- On an empty block ($Q = 0$), the path likelihood product equals $1$. -/
lemma pathLikelihood_zero (W : Bool → X → Fin M → ℝ) (x : Fin 0 → X) (z : Fin 0 → Bool)
    (m : Fin M) :
    pathLikelihood W x z m = 1 := by simp

/-- Decomposition of `pathLikelihood` over `Fin (Q + 1)` into `Fin.init` and `Fin.last Q`. -/
lemma pathLikelihood_succ (W : Bool → X → Fin M → ℝ) (x : Fin (Q + 1) → X)
    (z : Fin (Q + 1) → Bool) (m : Fin M) :
    pathLikelihood W x z m =
      pathLikelihood W (Fin.init x) (Fin.init z) m *
        W (z (Fin.last Q)) (x (Fin.last Q)) m := by
  rw [pathLikelihood_def, Fin.prod_univ_castSucc]; rfl

/-- Nonnegativity of `pathLikelihood` when each slot likelihood is nonnegative. -/
theorem pathLikelihood_nonneg (W : Bool → X → Fin M → ℝ) (x : Fin Q → X) (z : Fin Q → Bool)
    (m : Fin M) (hW : ∀ j, 0 ≤ W (z j) (x j) m) :
    0 ≤ pathLikelihood W x z m :=
  Finset.prod_nonneg fun j _ ↦ hW j

/-- Simplified posterior state probability
$P_{\underline{S} \mid \underline{X}^{\mathsf{Q}}, Z^{\mathsf{Q}}}$ given by
$\frac{\prod_j W(z_j \mid x_j, m)}{\sum_{m'} \prod_j W(z_j \mid x_j, m')}$
(Equation (11)). -/
def posteriorStateSimplified (W : Bool → X → Fin M → ℝ) (x : Fin Q → X) (z : Fin Q → Bool)
    (m : Fin M) : ℝ :=
  pathLikelihood W x z m / ∑ m' : Fin M, pathLikelihood W x z m'

/-- Definitional unfolding of `posteriorStateSimplified`. -/
lemma posteriorStateSimplified_def (W : Bool → X → Fin M → ℝ) (x : Fin Q → X)
    (z : Fin Q → Bool) (m : Fin M) :
    posteriorStateSimplified W x z m =
      pathLikelihood W x z m / ∑ m' : Fin M, pathLikelihood W x z m' := rfl

/-- Pointwise evaluation of `posteriorStateSimplified`. -/
@[simp, grind =]
lemma posteriorStateSimplified_apply (W : Bool → X → Fin M → ℝ) (x : Fin Q → X)
    (z : Fin Q → Bool) (m : Fin M) :
    posteriorStateSimplified W x z m =
      pathLikelihood W x z m / ∑ m' : Fin M, pathLikelihood W x z m' := rfl

/-- Nonnegativity of `posteriorStateSimplified` when the slot likelihoods are nonnegative. -/
theorem posteriorStateSimplified_nonneg (W : Bool → X → Fin M → ℝ) (x : Fin Q → X)
    (z : Fin Q → Bool) (hW : ∀ j m', 0 ≤ W (z j) (x j) m') (m : Fin M) :
    0 ≤ posteriorStateSimplified W x z m :=
  div_nonneg (pathLikelihood_nonneg W x z m (fun j ↦ hW j m))
    (Finset.sum_nonneg fun m' _ ↦ pathLikelihood_nonneg W x z m' (fun j ↦ hW j m'))

/-- The simplified posterior state distribution sums to $1$ whenever the denominator is nonzero. -/
theorem sum_posteriorStateSimplified_eq_one (W : Bool → X → Fin M → ℝ) (x : Fin Q → X)
    (z : Fin Q → Bool) (hsum : ∑ m' : Fin M, pathLikelihood W x z m' ≠ 0) :
    ∑ m : Fin M, posteriorStateSimplified W x z m = 1 := by
  simp only [posteriorStateSimplified_def, ← Finset.sum_div]
  exact div_self hsum

/-- **Equation (11): Cancellation of the directed policy and
uniform state prior in the Bayes posterior**. -/
theorem posteriorState_cancel_directedPolicy [NeZero M] (W : Bool → X → Fin M → ℝ)
    (D : (Fin Q → X) → (Fin Q → Bool) → ℝ) (x : Fin Q → X) (z : Fin Q → Bool)
    (hD : D x z ≠ 0) (m : Fin M) :
    (pathLikelihood W x z m * D x z * (M : ℝ)⁻¹) /
        (∑ m' : Fin M, pathLikelihood W x z m' * D x z * (M : ℝ)⁻¹) =
      posteriorStateSimplified W x z m := by
  have hDM : D x z * (M : ℝ)⁻¹ ≠ 0 :=
    mul_ne_zero hD (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M)))
  have hnum : pathLikelihood W x z m * D x z * (M : ℝ)⁻¹ =
      pathLikelihood W x z m * (D x z * (M : ℝ)⁻¹) := mul_assoc _ _ _
  have hden : (∑ m' : Fin M, pathLikelihood W x z m' * D x z * (M : ℝ)⁻¹) =
      (∑ m' : Fin M, pathLikelihood W x z m') * (D x z * (M : ℝ)⁻¹) := by
    simp only [mul_assoc, ← Finset.sum_mul]
  rw [hnum, hden, mul_div_mul_right _ _ hDM, posteriorStateSimplified_def]

/-- Conditional entropy expansion $H(\underline{S} \mid \underline{X}^{\mathsf{Q}}, Z^{\mathsf{Q}})$
from Equation (10) (`\label{eq:mutual-info}`, lines 493–494) for uniform prior $M^{-1}$ and
directed causal policy $D(x^{\mathsf{Q}} \| z^{\mathsf{Q}})$. -/
def blockCondEntropyExpansion [Fintype X] (W : Bool → X → Fin M → ℝ)
    (D : (Fin Q → X) → (Fin Q → Bool) → ℝ) : ℝ :=
  ∑ x : Fin Q → X, ∑ z : Fin Q → Bool, ∑ m : Fin M,
    (M : ℝ)⁻¹ * D x z * pathLikelihood W x z m *
      Real.log ((∑ m' : Fin M, pathLikelihood W x z m') / pathLikelihood W x z m)

/-- Definitional unfolding of `blockCondEntropyExpansion`. -/
lemma blockCondEntropyExpansion_def [Fintype X] (W : Bool → X → Fin M → ℝ)
    (D : (Fin Q → X) → (Fin Q → Bool) → ℝ) :
    blockCondEntropyExpansion W D =
      ∑ x : Fin Q → X, ∑ z : Fin Q → Bool, ∑ m : Fin M,
        (M : ℝ)⁻¹ * D x z * pathLikelihood W x z m *
          Real.log ((∑ m' : Fin M, pathLikelihood W x z m') / pathLikelihood W x z m) := rfl

/-- **Equation (10): Equivalence between the log-ratio conditional
entropy expansion and the negative log-posterior sum**. -/
theorem blockCondEntropyExpansion_eq_sum_neg_log [Fintype X] (W : Bool → X → Fin M → ℝ)
    (D : (Fin Q → X) → (Fin Q → Bool) → ℝ) :
    blockCondEntropyExpansion W D =
      -∑ x : Fin Q → X, ∑ z : Fin Q → Bool, ∑ m : Fin M,
        (M : ℝ)⁻¹ * D x z * pathLikelihood W x z m *
          Real.log (posteriorStateSimplified W x z m) := by
  rw [blockCondEntropyExpansion_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [posteriorStateSimplified_def,
    show (∑ m' : Fin M, pathLikelihood W x z m') / pathLikelihood W x z m =
      (pathLikelihood W x z m / ∑ m' : Fin M, pathLikelihood W x z m')⁻¹ by rw [inv_div],
    Real.log_inv]
  ring

/-- Expression of `blockCondEntropyExpansion` in terms of `Real.negMulLog` of
`posteriorStateSimplified`. -/
theorem blockCondEntropyExpansion_eq_sum_negMulLog [Fintype X] (W : Bool → X → Fin M → ℝ)
    (D : (Fin Q → X) → (Fin Q → Bool) → ℝ)
    (hW : ∀ (x : Fin Q → X) (z : Fin Q → Bool) (j : Fin Q) (m : Fin M), 0 ≤ W (z j) (x j) m) :
    blockCondEntropyExpansion W D =
      ∑ x : Fin Q → X, ∑ z : Fin Q → Bool,
        (M : ℝ)⁻¹ * D x z * (∑ m' : Fin M, pathLikelihood W x z m') *
          ∑ m : Fin M, Real.negMulLog (posteriorStateSimplified W x z m) := by
  rw [blockCondEntropyExpansion_eq_sum_neg_log, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set S : ℝ := ∑ m' : Fin M, pathLikelihood W x z m'
  by_cases hS : S = 0
  · have hm0 : pathLikelihood W x z m = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦
        pathLikelihood_nonneg W x z m' (fun j ↦ hW x z j m')).1 hS m (Finset.mem_univ m)
    rw [posteriorStateSimplified_def, hm0, zero_div, Real.log_zero, Real.negMulLog_zero]
    ring
  · rw [Real.negMulLog, posteriorStateSimplified_def]
    change -((M : ℝ)⁻¹ * D x z * pathLikelihood W x z m *
        Real.log (pathLikelihood W x z m / S)) =
      (M : ℝ)⁻¹ * D x z * S *
        (-(pathLikelihood W x z m / S) * Real.log (pathLikelihood W x z m / S))
    field_simp [hS]

end PosteriorAndBlockEntropy

/-! ### 2. Definition 4 & Recursive Bayes Update -/

section RecursiveBayesBelief

variable {M : ℕ} {X : Type*}

/-- Uniform initial belief vector $k_0(m) = M^{-1}$ for $m \in \mathrm{Fin}\,M$
(Definition 4, line 521). -/
def uniformInitialBelief (M : ℕ) : Fin M → ℝ := fun _ ↦ (M : ℝ)⁻¹

/-- Definitional unfolding of `uniformInitialBelief`. -/
lemma uniformInitialBelief_def (M : ℕ) : uniformInitialBelief M = fun _ ↦ (M : ℝ)⁻¹ := rfl

/-- Pointwise evaluation of `uniformInitialBelief`. -/
@[simp, grind =]
lemma uniformInitialBelief_apply (M : ℕ) (m : Fin M) :
    uniformInitialBelief M m = (M : ℝ)⁻¹ := rfl

/-- Every entry of `uniformInitialBelief M` is nonnegative. -/
theorem uniformInitialBelief_nonneg (M : ℕ) (m : Fin M) :
    0 ≤ uniformInitialBelief M m := by simp

/-- For `[NeZero M]`, the entries of `uniformInitialBelief M` sum to $1$. -/
theorem sum_uniformInitialBelief (M : ℕ) [NeZero M] :
    ∑ m : Fin M, uniformInitialBelief M m = 1 := by
  rw [uniformInitialBelief_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

/-- One-step recursive Bayes belief update
$\underline{k}_i = \mathrm{Func}(\underline{k}_{i-1}, x_i, z_i)$ given by
$k_i(m) = \frac{k_{i-1}(m) W(z_i \mid x_i, m)}{\sum_{m'} k_{i-1}(m') W(z_i \mid x_i, m')}$
(Equation (12), lines 540–544 and 578). -/
def bayesStepFunc (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X) (z : Bool) : Fin M → ℝ :=
  fun m ↦ (k m * W z x m) / ∑ m' : Fin M, k m' * W z x m'

/-- Definitional unfolding of `bayesStepFunc`. -/
lemma bayesStepFunc_def (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X) (z : Bool) :
    bayesStepFunc W k x z = fun m ↦ (k m * W z x m) / ∑ m' : Fin M, k m' * W z x m' := rfl

/-- Pointwise evaluation of `bayesStepFunc`. -/
@[simp, grind =]
lemma bayesStepFunc_apply (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X) (z : Bool)
    (m : Fin M) :
    bayesStepFunc W k x z m = (k m * W z x m) / ∑ m' : Fin M, k m' * W z x m' := rfl

/-- `bayesStepFunc` preserves nonnegativity of the belief vector. -/
theorem bayesStepFunc_nonneg (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X) (z : Bool)
    (hk : ∀ m', 0 ≤ k m') (hW : ∀ m', 0 ≤ W z x m') (m : Fin M) :
    0 ≤ bayesStepFunc W k x z m :=
  div_nonneg (mul_nonneg (hk m) (hW m))
    (Finset.sum_nonneg fun m' _ ↦ mul_nonneg (hk m') (hW m'))

/-- `bayesStepFunc` normalizes to sum $1$ whenever the marginal feedback probability is nonzero. -/
theorem sum_bayesStepFunc_eq_one (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X) (z : Bool)
    (hsum : ∑ m' : Fin M, k m' * W z x m' ≠ 0) :
    ∑ m : Fin M, bayesStepFunc W k x z m = 1 := by
  simp only [bayesStepFunc_apply, ← Finset.sum_div]; exact div_self hsum

/-- **Equation (12): Policy probability cancellation in the recursive
Bayes update**. -/
theorem bayesStep_cancel_policyProb (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ)
    (x : X) (z : Bool) {px : ℝ} (hpx : px ≠ 0) (m : Fin M) :
    (k m * W z x m * px) / (∑ m' : Fin M, k m' * W z x m' * px) =
      bayesStepFunc W k x z m := by
  rw [← Finset.sum_mul, mul_div_mul_right _ _ hpx, bayesStepFunc_apply]

/-- Iterated recursive Bayes belief trajectory $\underline{k}_Q$ starting from initial belief $k_0$
along input prefix $x : \mathrm{Fin}\,Q \to X$ and feedback prefix
$z : \mathrm{Fin}\,Q \to \mathrm{Bool}$. -/
def iteratedBayesStep (W : Bool → X → Fin M → ℝ) (k₀ : Fin M → ℝ) :
    {Q : ℕ} → (Fin Q → X) → (Fin Q → Bool) → Fin M → ℝ
  | 0, _, _ => k₀
  | Q + 1, x, z =>
    bayesStepFunc W (iteratedBayesStep W k₀ (Fin.init x) (Fin.init z))
      (x (Fin.last Q)) (z (Fin.last Q))

/-- At $Q = 0$, `iteratedBayesStep` returns $k_0$. -/
@[simp, grind =]
lemma iteratedBayesStep_zero (W : Bool → X → Fin M → ℝ) (k₀ : Fin M → ℝ)
    (x : Fin 0 → X) (z : Fin 0 → Bool) :
    iteratedBayesStep W k₀ x z = k₀ := rfl

/-- At $Q + 1$, `iteratedBayesStep` applies `bayesStepFunc` to `Fin.init` and `Fin.last Q`. -/
@[simp, grind =]
lemma iteratedBayesStep_succ {Q : ℕ} (W : Bool → X → Fin M → ℝ) (k₀ : Fin M → ℝ)
    (x : Fin (Q + 1) → X) (z : Fin (Q + 1) → Bool) :
    iteratedBayesStep W k₀ x z =
      bayesStepFunc W (iteratedBayesStep W k₀ (Fin.init x) (Fin.init z))
        (x (Fin.last Q)) (z (Fin.last Q)) := rfl

/-- Appending $(x_Q, z_Q)$ via `Fin.snoc` advances `iteratedBayesStep` by `bayesStepFunc`. -/
lemma iteratedBayesStep_snoc {Q : ℕ} (W : Bool → X → Fin M → ℝ) (k₀ : Fin M → ℝ)
    (x : Fin Q → X) (z : Fin Q → Bool) (x_last : X) (z_last : Bool) :
    iteratedBayesStep W k₀ (Fin.snoc x x_last) (Fin.snoc z z_last) =
      bayesStepFunc W (iteratedBayesStep W k₀ x z) x_last z_last := by
  rw [iteratedBayesStep_succ, Fin.init_snoc, Fin.init_snoc, Fin.snoc_last, Fin.snoc_last]

private lemma fin_init_cons {α : Type*} {Q : ℕ} (a : α) (f : Fin (Q + 1) → α) :
    Fin.init (Fin.cons (α := fun _ : Fin (Q + 2) ↦ α) a f) =
      Fin.cons (α := fun _ : Fin (Q + 1) ↦ α) a (Fin.init f) := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Prepending $(x_0, z_0)$ via `Fin.cons` shifts the initial belief of `iteratedBayesStep` to
`bayesStepFunc W k₀ x₀ z₀`. -/
lemma iteratedBayesStep_cons {Q : ℕ} (W : Bool → X → Fin M → ℝ) (k₀ : Fin M → ℝ)
    (x₀ : X) (z₀ : Bool) (x : Fin Q → X) (z : Fin Q → Bool) :
    iteratedBayesStep W k₀ (Fin.cons x₀ x) (Fin.cons z₀ z) =
      iteratedBayesStep W (bayesStepFunc W k₀ x₀ z₀) x z := by
  induction Q with
  | zero => ext m; simp [iteratedBayesStep, Fin.last]
  | succ Q ih =>
    rw [iteratedBayesStep_succ, fin_init_cons, fin_init_cons, ih, Fin.cons_last, Fin.cons_last,
      ← iteratedBayesStep_succ]

/-- Iterated posterior belief $\underline{k}_Q$ starting from `uniformInitialBelief M`
(Definition 4, and Equation (12)). -/
def iteratedPosteriorBelief (W : Bool → X → Fin M → ℝ) {Q : ℕ}
    (x : Fin Q → X) (z : Fin Q → Bool) : Fin M → ℝ :=
  iteratedBayesStep W (uniformInitialBelief M) x z

/-- Definitional unfolding of `iteratedPosteriorBelief`. -/
lemma iteratedPosteriorBelief_def {Q : ℕ} (W : Bool → X → Fin M → ℝ)
    (x : Fin Q → X) (z : Fin Q → Bool) :
    iteratedPosteriorBelief W x z = iteratedBayesStep W (uniformInitialBelief M) x z := rfl

/-- At $Q = 0$, `iteratedPosteriorBelief` is `uniformInitialBelief M`. -/
@[simp, grind =]
lemma iteratedPosteriorBelief_zero (W : Bool → X → Fin M → ℝ)
    (x : Fin 0 → X) (z : Fin 0 → Bool) :
    iteratedPosteriorBelief W x z = uniformInitialBelief M := rfl

/-- At $Q + 1$, `iteratedPosteriorBelief` applies `bayesStepFunc` to `Fin.init` and `Fin.last Q`. -/
@[simp, grind =]
lemma iteratedPosteriorBelief_succ {Q : ℕ} (W : Bool → X → Fin M → ℝ)
    (x : Fin (Q + 1) → X) (z : Fin (Q + 1) → Bool) :
    iteratedPosteriorBelief W x z =
      bayesStepFunc W (iteratedPosteriorBelief W (Fin.init x) (Fin.init z))
        (x (Fin.last Q)) (z (Fin.last Q)) := rfl

/-- Appending $(x_Q, z_Q)$ via `Fin.snoc` updates `iteratedPosteriorBelief` by `bayesStepFunc`. -/
lemma iteratedPosteriorBelief_snoc {Q : ℕ} (W : Bool → X → Fin M → ℝ)
    (x : Fin Q → X) (z : Fin Q → Bool) (x_last : X) (z_last : Bool) :
    iteratedPosteriorBelief W (Fin.snoc x x_last) (Fin.snoc z z_last) =
      bayesStepFunc W (iteratedPosteriorBelief W x z) x_last z_last :=
  iteratedBayesStep_snoc W (uniformInitialBelief M) x z x_last z_last

/-- **Equivalence of the recursive Bayes trajectory (Equation (12))
and the direct block posterior formula (Equation (11))**. -/
theorem iteratedPosteriorBelief_eq_posteriorStateSimplified {Q : ℕ}
    (W : Bool → X → Fin M → ℝ) (x : Fin Q → X) (z : Fin Q → Bool)
    (hW : ∀ j m, 0 ≤ W (z j) (x j) m)
    (hsum : ∑ m' : Fin M, pathLikelihood W x z m' ≠ 0) (m : Fin M) :
    iteratedPosteriorBelief W x z m = posteriorStateSimplified W x z m := by
  induction Q generalizing m with
  | zero =>
    simp only [iteratedPosteriorBelief_zero, uniformInitialBelief_apply,
      posteriorStateSimplified_def, pathLikelihood_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, one_div]
  | succ Q ih =>
    have hW_init : ∀ (j : Fin Q) (m' : Fin M), 0 ≤ W (Fin.init z j) (Fin.init x j) m' :=
      fun j m' ↦ hW j.castSucc m'
    have hsum_init : ∑ m' : Fin M, pathLikelihood W (Fin.init x) (Fin.init z) m' ≠ 0 := by
      intro h0; apply hsum
      have hall0 : ∀ m' : Fin M, pathLikelihood W (Fin.init x) (Fin.init z) m' = 0 :=
        fun m' ↦ (Finset.sum_eq_zero_iff_of_nonneg fun m'' _ ↦
          pathLikelihood_nonneg W (Fin.init x) (Fin.init z) m'' (fun j ↦ hW_init j m'')).1
          h0 m' (Finset.mem_univ m')
      exact Finset.sum_eq_zero fun m' _ ↦ by rw [pathLikelihood_succ, hall0 m', zero_mul]
    rw [iteratedPosteriorBelief_succ, bayesStepFunc_apply]
    have hih : ∀ m' : Fin M,
        iteratedPosteriorBelief W (Fin.init x) (Fin.init z) m' =
          posteriorStateSimplified W (Fin.init x) (Fin.init z) m' :=
      fun m' ↦ ih (Fin.init x) (Fin.init z) hW_init hsum_init m'
    simp_rw [hih, posteriorStateSimplified_def]
    set S_init : ℝ := ∑ m' : Fin M, pathLikelihood W (Fin.init x) (Fin.init z) m'
    have hnum : pathLikelihood W (Fin.init x) (Fin.init z) m / S_init *
        W (z (Fin.last Q)) (x (Fin.last Q)) m = pathLikelihood W x z m * S_init⁻¹ := by
      rw [pathLikelihood_succ, div_eq_mul_inv]; ring
    have hden : (∑ m' : Fin M, pathLikelihood W (Fin.init x) (Fin.init z) m' / S_init *
        W (z (Fin.last Q)) (x (Fin.last Q)) m') =
        (∑ m' : Fin M, pathLikelihood W x z m') * S_init⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [pathLikelihood_succ, div_eq_mul_inv]; ring
    rw [hnum, hden, mul_div_mul_right _ _ (inv_ne_zero hsum_init)]

end RecursiveBayesBelief

/-! ### 3. Bridges to `SystemModel.blockJointPMF` and `condEntropyRVReal` -/

section CanonicalJointLawBridges

private lemma blockJointPMF_toReal_eq {M Q : ℕ} [NeZero M] {X : Type*}
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy Q X)
    (s : Fin M) (x : Fin Q → X) (z : Fin Q → Bool) :
    (blockJointPMF M K π (s, x, z)).toReal =
      (M : ℝ)⁻¹ * (directedPolicyProb π x z).toReal *
        pathLikelihood (fun z' x' m' ↦ (K x' m' z').toReal) x z s := by
  rw [blockJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_prod]
  rfl

private lemma blockJointPMF_xz_real_eq {M Q : ℕ} [NeZero M] {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy Q X)
    (x : Fin Q → X) (z : Fin Q → Bool) :
    (blockJointPMF M K π).toMeasure.real ((fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) =
      ∑ m' : Fin M, (M : ℝ)⁻¹ * (directedPolicyProb π x z).toReal *
        pathLikelihood (fun z' x' m'' ↦ (K x' m'' z').toReal) x z m' := by
  classical
  let P := (blockJointPMF M K π).toMeasure
  have hdisj : Pairwise fun s₁ s₂ : Fin M ↦
      Disjoint ((fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s₁} ∩
        (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)})
        ((fun p ↦ p.1) ⁻¹' {s₂} ∩ (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) :=
    fun _ _ hs ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hs (hp₁.1.symm.trans hp₂.1)
  have hunion : (⋃ s : Fin M,
      (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s} ∩
        (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) =
      (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)} := by ext p; simp
  conv_lhs => rw [← hunion]
  rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  have hpre : (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {m'} ∩
      (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)} = {(m', x, z)} := by
    ext ⟨s', x', z'⟩; simp [eq_comm]
  rw [hpre, Measure.real,
    (blockJointPMF M K π).toMeasure_apply_singleton _ (measurableSet_singleton _),
    blockJointPMF_toReal_eq]

/-- **Posterior state bridge (`\label{eq:state-simplified}` on `blockJointPMF`)**:
for every observation $(x, z)$ of positive marginal probability under `blockJointPMF M K π`, the
exact conditional state probability equals `posteriorStateSimplified` for the likelihood kernel
$W(z' \mid x', m') = (K(x', m')(z'))_{\mathbb{R}}$. -/
theorem blockJointPMF_posterior_eq_posteriorStateSimplified {M Q : ℕ} [NeZero M] {X : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy Q X)
    (x : Fin Q → X) (z : Fin Q → Bool)
    (hxz : (blockJointPMF M K π).toMeasure.real
      ((fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) ≠ 0) (m : Fin M) :
    (blockJointPMF M K π).toMeasure.real
        ((fun p ↦ p.1) ⁻¹' {m} ∩ (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) /
      (blockJointPMF M K π).toMeasure.real ((fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) =
      posteriorStateSimplified (fun z' x' m' ↦ (K x' m' z').toReal) x z m := by
  let W : Bool → X → Fin M → ℝ := fun z' x' m' ↦ (K x' m' z').toReal
  have hD : (directedPolicyProb π x z).toReal ≠ 0 := by
    intro h0
    apply hxz
    rw [blockJointPMF_xz_real_eq]
    simp [h0]
  have hpre : (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {m} ∩
      (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)} = {(m, x, z)} := by
    ext ⟨s', x', z'⟩; simp [eq_comm]
  rw [hpre, Measure.real,
    (blockJointPMF M K π).toMeasure_apply_singleton _ (measurableSet_singleton _),
    blockJointPMF_toReal_eq, blockJointPMF_xz_real_eq]
  have hcomm : ∀ m' : Fin M,
      (M : ℝ)⁻¹ * (directedPolicyProb π x z).toReal *
          pathLikelihood (fun z' x' m'' ↦ (K x' m'' z').toReal) x z m' =
        pathLikelihood W x z m' * (directedPolicyProb π x z).toReal * (M : ℝ)⁻¹ := fun m' ↦ by
    dsimp only [W]; ring
  simp_rw [hcomm]
  exact posteriorState_cancel_directedPolicy W (fun x' z' ↦ (directedPolicyProb π x' z').toReal)
    x z hD m

/-- **Posterior belief trajectory bridge (`Definition 4`, `\label{def:Ki}` on `blockJointPMF`)**:
for every $(x, z)$ of positive marginal probability under `blockJointPMF M K π`, the exact
conditional state probability equals `iteratedPosteriorBelief`. -/
theorem blockJointPMF_posterior_eq_iteratedPosteriorBelief {M Q : ℕ} [NeZero M] {X : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy Q X)
    (x : Fin Q → X) (z : Fin Q → Bool)
    (hxz : (blockJointPMF M K π).toMeasure.real
      ((fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) ≠ 0) (m : Fin M) :
    (blockJointPMF M K π).toMeasure.real
        ((fun p ↦ p.1) ⁻¹' {m} ∩ (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) /
      (blockJointPMF M K π).toMeasure.real ((fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) =
      iteratedPosteriorBelief (fun z' x' m' ↦ (K x' m' z').toReal) x z m := by
  let W : Bool → X → Fin M → ℝ := fun z' x' m' ↦ (K x' m' z').toReal
  have hsum : ∑ m' : Fin M, pathLikelihood W x z m' ≠ 0 := by
    intro h0
    apply hxz
    rw [blockJointPMF_xz_real_eq]
    rw [← Finset.mul_sum]
    change (M : ℝ)⁻¹ * (directedPolicyProb π x z).toReal *
        (∑ m' : Fin M, pathLikelihood W x z m') = 0
    rw [h0, mul_zero]
  rw [blockJointPMF_posterior_eq_posteriorStateSimplified K π x z hxz m]
  exact (iteratedPosteriorBelief_eq_posteriorStateSimplified W x z
    (fun _ _ ↦ ENNReal.toReal_nonneg) hsum m).symm

/-- **Exact Equation (10) bridge (`\label{eq:mutual-info}` on `blockJointPMF`)**:
for any finite input alphabet $X$, `condEntropyRVReal S (X^Q, Z^Q)` under `blockJointPMF M K π`
coincides unconditionally with `blockCondEntropyExpansion`. -/
theorem condEntropyRVReal_blockJointPMF_eq_blockCondEntropyExpansion {M Q : ℕ} [NeZero M]
    {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy Q X) :
    condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
        (blockJointPMF M K π).toMeasure =
      blockCondEntropyExpansion (fun z x m ↦ (K x m z).toReal)
        (fun x z ↦ (directedPolicyProb π x z).toReal) := by
  let P := (blockJointPMF M K π).toMeasure
  let W : Bool → X → Fin M → ℝ := fun z x m ↦ (K x m z).toReal
  let ρ := P.map fun p ↦ (p.1, (p.2.1, p.2.2))
  rw [condEntropyRVReal_def, condEntropyReal_def, blockCondEntropyExpansion_def,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  have hnum : ρ.real {(m, (x, z))} =
      (M : ℝ)⁻¹ * (directedPolicyProb π x z).toReal * pathLikelihood W x z m := by
    rw [Measure.real_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre : (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦
        (p.1, (p.2.1, p.2.2))) ⁻¹' {(m, (x, z))} = {(m, x, z)} := by
      ext ⟨s', x', z'⟩; simp
    rw [hpre, (blockJointPMF M K π).toMeasure_apply_singleton _ (measurableSet_singleton _),
      blockJointPMF_toReal_eq]
  have hsnd : ρ.snd.real {(x, z)} =
      (M : ℝ)⁻¹ * (directedPolicyProb π x z).toReal * ∑ m' : Fin M, pathLikelihood W x z m' := by
    have hsnd_map : ρ.snd = P.map (fun p ↦ (p.2.1, p.2.2)) :=
      Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable
    rw [hsnd_map, Measure.real_def,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      ← Measure.real_def, blockJointPMF_xz_real_eq, Finset.mul_sum]
  rw [hnum, hsnd]
  set c : ℝ := (M : ℝ)⁻¹ * (directedPolicyProb π x z).toReal
  by_cases hc : c = 0
  · simp [hc]
  · rw [mul_div_mul_left _ _ hc]

end CanonicalJointLawBridges

end Papers.arxiv_2508_20997

end
