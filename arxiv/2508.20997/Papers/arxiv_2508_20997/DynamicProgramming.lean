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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2508_20997.PosteriorBelief

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dynamic Programming Formulation (`arXiv:2508.20997`, Section III-A)

Formalization of the belief-simplex entropy (`ProbabilityTheory.IsProbDist`, `beliefEntropy`,
`beliefEntropy_eq_pmfShannonEntropyReal`), stage joint law and mutual-information reward
(`stageFeedbackProb`, `stageJointProb`, `stageMutualInfoReward`), posterior belief sufficiency
(`\label{lemma:input-dis-replace}`, Part 1), and the backward Bellman value iteration from Siyao
Li, Shuangyang Li, and Giuseppe Caire, *On the
Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and Feedback*
(`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.isProbDist_uniformInitialBelief`,
  `Papers.arxiv_2508_20997.isProbDist_bayesStepFunc`,
  `Papers.arxiv_2508_20997.beliefEntropy`,
  `Papers.arxiv_2508_20997.beliefEntropy_eq_pmfShannonEntropyReal`,
  `Papers.arxiv_2508_20997.beliefEntropy_nonneg_of_isProbDist`,
  `Papers.arxiv_2508_20997.stageFeedbackProb`, `Papers.arxiv_2508_20997.stageJointProb`,
  `Papers.arxiv_2508_20997.stageMutualInfoReward`,
  `Papers.arxiv_2508_20997.stageMutualInfoReward_eq_sum_log`,
  `Papers.arxiv_2508_20997.stageMutualInfoReward_nonneg`,
  `Papers.arxiv_2508_20997.stageReward_depends_only_on_belief`.
- `Papers.arxiv_2508_20997.admissibleStagePolicies`,
  `Papers.arxiv_2508_20997.dpActionValue`, `Papers.arxiv_2508_20997.dpBellmanStep`,
  `Papers.arxiv_2508_20997.dpBellmanValue`, `Papers.arxiv_2508_20997.dpPolicyValue`,
  `Papers.arxiv_2508_20997.dpTerminalCondEntropy`,
  `Papers.arxiv_2508_20997.dpPolicyValue_eq_initial_sub_terminal_entropy`,
  `Papers.arxiv_2508_20997.exists_optimal_stagePolicy_of_admissibleStagePolicies`.

## Source correspondence

- Lemma 1 (`\label{lemma:input-dis-replace}`, Part 1, lines 551–560):
  `stageReward_depends_only_on_belief`.
- Stage mutual-information reward and telescoping identity (lines 589–608): `stageJointProb`,
  `stageMutualInfoReward`, `stageMutualInfoReward_eq_sum_log`, `stageMutualInfoReward_nonneg`,
  `dpPolicyValue_eq_initial_sub_terminal_entropy`.
- Algorithm 1 (`\label{alg:dynamic-programming}`, lines 610–663): `admissibleStagePolicies`,
  `dpActionValue`, `dpBellmanStep`, `dpBellmanValue`, `dpPolicyValue`, `dpTerminalCondEntropy`,
  `exists_optimal_stagePolicy_of_admissibleStagePolicies`.

## Formalization Notes

None (see `Papers/arxiv_2508_20997/PowerConstraints.lean` for the marginal vs. per-belief power
constraint discrepancy between `\label{def:sensing-rate}` and `\label{alg:dynamic-programming}`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory

namespace Papers.arxiv_2508_20997

section DynamicProgramming

variable {M : ℕ} {X : Type*}

/-- `uniformInitialBelief M` is a probability distribution (`ProbabilityTheory.IsProbDist`) for
`[NeZero M]`. -/
theorem isProbDist_uniformInitialBelief (M : ℕ) [NeZero M] :
    IsProbDist (uniformInitialBelief M) :=
  ⟨uniformInitialBelief_nonneg M, sum_uniformInitialBelief M⟩

/-- `bayesStepFunc` preserves `ProbabilityTheory.IsProbDist` when the marginal feedback probability
is nonzero. -/
theorem isProbDist_bayesStepFunc {k : Fin M → ℝ} (hk : IsProbDist k)
    (W : Bool → X → Fin M → ℝ) (x : X) (z : Bool)
    (hW : ∀ m, 0 ≤ W z x m) (hsum : ∑ m' : Fin M, k m' * W z x m' ≠ 0) :
    IsProbDist (bayesStepFunc W k x z) :=
  ⟨bayesStepFunc_nonneg W k x z hk.1 hW, sum_bayesStepFunc_eq_one W k x z hsum⟩

/-- Discrete Shannon entropy $H(k) = \sum_{m} \mathrm{Real.negMulLog}(k(m))$ of a belief $k$. -/
def beliefEntropy (k : Fin M → ℝ) : ℝ := ∑ m : Fin M, Real.negMulLog (k m)

/-- Definitional unfolding of `beliefEntropy`. -/
lemma beliefEntropy_def (k : Fin M → ℝ) :
    beliefEntropy k = ∑ m : Fin M, Real.negMulLog (k m) := rfl

/-- On any probability distribution `hk : IsProbDist k`, `beliefEntropy k` coincides with
`InformationTheory.pmfShannonEntropyReal hk.toPMF`. -/
theorem beliefEntropy_eq_pmfShannonEntropyReal {k : Fin M → ℝ} (hk : IsProbDist k) :
    beliefEntropy k = pmfShannonEntropyReal hk.toPMF := by
  rw [beliefEntropy_def, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hk.toReal_toPMF_apply]

/-- For $k$ satisfying `IsProbDist k`, `beliefEntropy k` is nonnegative. -/
theorem beliefEntropy_nonneg_of_isProbDist {k : Fin M → ℝ} (hk : IsProbDist k) :
    0 ≤ beliefEntropy k := by
  rw [beliefEntropy_eq_pmfShannonEntropyReal hk]
  exact pmfShannonEntropyReal_nonneg hk.toPMF

/-- The Shannon entropy of `uniformInitialBelief M` equals $\log M$ for `[NeZero M]`. -/
@[simp, grind =]
theorem beliefEntropy_uniformInitialBelief (M : ℕ) [NeZero M] :
    beliefEntropy (uniformInitialBelief M) = Real.log M := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [beliefEntropy_def]
  simp only [uniformInitialBelief_apply, Real.negMulLog, Real.log_inv, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM]

/-- Conditional feedback probability $P(Z_t = z \mid \underline{X}_t = x, \underline{K}_{t-1} = k)
= \sum_{m \in \mathrm{Fin}\,M} k(m) W(z \mid x, m)$. -/
def stageFeedbackProb (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X) (z : Bool) : ℝ :=
  ∑ m : Fin M, k m * W z x m

/-- Definitional unfolding of `stageFeedbackProb`. -/
lemma stageFeedbackProb_def (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X) (z : Bool) :
    stageFeedbackProb W k x z = ∑ m : Fin M, k m * W z x m := rfl

/-- Pointwise evaluation of `stageFeedbackProb`. -/
@[simp, grind =]
lemma stageFeedbackProb_apply (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X) (z : Bool) :
    stageFeedbackProb W k x z = ∑ m : Fin M, k m * W z x m := rfl

/-- Nonnegativity of `stageFeedbackProb` for nonnegative belief and likelihood. -/
theorem stageFeedbackProb_nonneg (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X) (z : Bool)
    (hk : ∀ m, 0 ≤ k m) (hW : ∀ m, 0 ≤ W z x m) :
    0 ≤ stageFeedbackProb W k x z :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hk m) (hW m)

/-- Sum of `stageFeedbackProb` over `Bool` equals $\sum_m k(m)$ when $W(1|x,m) + W(0|x,m) = 1$. -/
theorem sum_bool_stageFeedbackProb (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (x : X)
    (hW_sum : ∀ m, W true x m + W false x m = 1) :
    (∑ z : Bool, stageFeedbackProb W k x z) = ∑ m : Fin M, k m := by
  rw [Fintype.sum_bool, stageFeedbackProb_def, stageFeedbackProb_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [← mul_add, hW_sum m, mul_one]

/-- Stage conditional joint probability
$P_{\underline{S}, \underline{X}_t, Z_t \mid \underline{K}_{t-1}}(m, x_t, z_t \mid k_{t-1})
= k_{t-1}(m) \pi_t(x_t) W(z_t \mid x_t, m)$ (lines 597–601). -/
def stageJointProb (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (π : PMF X)
    (m : Fin M) (x : X) (z : Bool) : ℝ :=
  k m * (π x).toReal * W z x m

/-- Definitional unfolding of `stageJointProb`. -/
lemma stageJointProb_def (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (π : PMF X)
    (m : Fin M) (x : X) (z : Bool) :
    stageJointProb W k π m x z = k m * (π x).toReal * W z x m := rfl

/-- Pointwise evaluation of `stageJointProb`. -/
@[simp, grind =]
lemma stageJointProb_apply (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (π : PMF X)
    (m : Fin M) (x : X) (z : Bool) :
    stageJointProb W k π m x z = k m * (π x).toReal * W z x m := rfl

/-- Nonnegativity of `stageJointProb` for nonnegative belief and likelihood. -/
theorem stageJointProb_nonneg (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) (π : PMF X)
    (m : Fin M) (x : X) (z : Bool) (hk : 0 ≤ k m) (hW : 0 ≤ W z x m) :
    0 ≤ stageJointProb W k π m x z :=
  mul_nonneg (mul_nonneg hk ENNReal.toReal_nonneg) hW

/-- For `[Fintype X]`, `stageJointProb` sums to $1$ over $(m, x, z)$ when `IsProbDist k`. -/
theorem sum_stageJointProb_eq_one [Fintype X] (W : Bool → X → Fin M → ℝ)
    (hW_sum : ∀ x m, W true x m + W false x m = 1)
    {k : Fin M → ℝ} (hk : IsProbDist k) (π : PMF X) :
    (∑ m : Fin M, ∑ x : X, ∑ z : Bool, stageJointProb W k π m x z) = 1 := by
  have h1 : ∀ (m : Fin M) (x : X),
      (∑ z : Bool, stageJointProb W k π m x z) = k m * (π x).toReal := fun m x ↦ by
    rw [Fintype.sum_bool, stageJointProb_def, stageJointProb_def, ← mul_add, hW_sum x m, mul_one]
  simp_rw [h1, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, hk.2]

/-- Stage mutual-information reward
$r_t(\underline{k}_{t-1}, \pi_t) =
I(\underline{S}; \underline{X}_t, Z_t \mid \underline{K}_{t-1} = \underline{k}_{t-1})$
(lines 590–593). -/
def stageMutualInfoReward [Fintype X] (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ)
    (π : PMF X) : ℝ :=
  beliefEntropy k -
    ∑ x : X, (π x).toReal * ∑ z : Bool,
      stageFeedbackProb W k x z * beliefEntropy (bayesStepFunc W k x z)

/-- Definitional unfolding of `stageMutualInfoReward`. -/
lemma stageMutualInfoReward_def [Fintype X] (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ)
    (π : PMF X) :
    stageMutualInfoReward W k π =
      beliefEntropy k -
        ∑ x : X, (π x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z * beliefEntropy (bayesStepFunc W k x z) := rfl

/-- **Explicit log-ratio mutual information formula for `stageMutualInfoReward`** (lines 591–601):
$r_t(k, \pi) = \sum_{m, x, z} k(m) \pi(x) W(z \mid x, m)
\log \frac{W(z \mid x, m)}{\sum_{m'} k(m') W(z \mid x, m')}$. -/
theorem stageMutualInfoReward_eq_sum_log [Fintype X] (W : Bool → X → Fin M → ℝ)
    (hW_nonneg : ∀ z x m, 0 ≤ W z x m) (hW_sum : ∀ x m, W true x m + W false x m = 1)
    (k : Fin M → ℝ) (hk_nonneg : ∀ m, 0 ≤ k m) (π : PMF X) :
    stageMutualInfoReward W k π =
      ∑ m : Fin M, ∑ x : X, ∑ z : Bool,
        k m * (π x).toReal * W z x m *
          Real.log (W z x m / stageFeedbackProb W k x z) := by
  have h_init : beliefEntropy k =
      ∑ x : X, (π x).toReal * ∑ z : Bool, ∑ m : Fin M,
        k m * W z x m * (-Real.log (k m)) := by
    have h_inner : ∀ x : X,
        (∑ z : Bool, ∑ m : Fin M, k m * W z x m * (-Real.log (k m))) = beliefEntropy k :=
      fun x ↦ by
        rw [Finset.sum_comm, beliefEntropy_def]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Fintype.sum_bool, Real.negMulLog]
        linarith [congrArg (fun u ↦ k m * u * (-Real.log (k m))) (hW_sum x m)]
    simp_rw [h_inner, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have h_point : ∀ (x : X) (z : Bool) (m : Fin M),
      k m * W z x m * (-Real.log (k m)) -
        stageFeedbackProb W k x z * Real.negMulLog (bayesStepFunc W k x z m) =
        k m * W z x m * Real.log (W z x m / stageFeedbackProb W k x z) := fun x z m ↦ by
    set Pz : ℝ := stageFeedbackProb W k x z
    by_cases hkmW : k m * W z x m = 0
    · rcases mul_eq_zero.1 hkmW with hkm | hWm
      · simp [bayesStepFunc_apply, hkm]
      · simp [bayesStepFunc_apply, hWm]
    · have hkm : k m ≠ 0 := left_ne_zero_of_mul hkmW
      have hWm : W z x m ≠ 0 := right_ne_zero_of_mul hkmW
      have hPz_pos : 0 < Pz := lt_of_lt_of_le
        (lt_of_le_of_ne (mul_nonneg (hk_nonneg m) (hW_nonneg z x m)) (Ne.symm hkmW))
        (Finset.single_le_sum (fun m' _ ↦ mul_nonneg (hk_nonneg m') (hW_nonneg z x m'))
          (Finset.mem_univ m))
      have hPz_ne : Pz ≠ 0 := hPz_pos.ne'
      rw [bayesStepFunc_apply, Real.negMulLog]
      change k m * W z x m * (-Real.log (k m)) -
          Pz * (-(k m * W z x m / Pz) * Real.log (k m * W z x m / Pz)) =
        k m * W z x m * Real.log (W z x m / Pz)
      have hcancel : Pz * (-(k m * W z x m / Pz) * Real.log (k m * W z x m / Pz)) =
          -(k m * W z x m) * Real.log (k m * (W z x m / Pz)) := by
        rw [mul_div_assoc]; field_simp [hPz_ne]
      rw [hcancel, Real.log_mul hkm (div_ne_zero hWm hPz_ne)]; ring
  rw [stageMutualInfoReward_def, h_init, ← Finset.sum_sub_distrib]
  have h_sum_x : (∑ x : X, ((π x).toReal * ∑ z : Bool, ∑ m : Fin M,
        k m * W z x m * (-Real.log (k m)) -
      (π x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z * beliefEntropy (bayesStepFunc W k x z))) =
      ∑ x : X, ∑ m : Fin M, ∑ z : Bool,
        k m * (π x).toReal * W z x m *
          Real.log (W z x m / stageFeedbackProb W k x z) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [beliefEntropy_def, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [h_point x z m]; ring
  rw [h_sum_x, Finset.sum_comm]

/-- **Nonnegativity of the stage mutual-information reward**
$I(\underline{S}; \underline{X}_t, Z_t \mid \underline{k}_{t-1}) \ge 0$. -/
theorem stageMutualInfoReward_nonneg [Fintype X] (W : Bool → X → Fin M → ℝ)
    (hW_nonneg : ∀ z x m, 0 ≤ W z x m) (hW_sum : ∀ x m, W true x m + W false x m = 1)
    {k : Fin M → ℝ} (hk : IsProbDist k) (π : PMF X) :
    0 ≤ stageMutualInfoReward W k π := by
  rw [stageMutualInfoReward_eq_sum_log W hW_nonneg hW_sum k hk.1 π]
  have h_ineq : ∀ (x : X) (z : Bool) (m : Fin M),
      k m * (π x).toReal * (W z x m - stageFeedbackProb W k x z) ≤
        k m * (π x).toReal * W z x m * Real.log (W z x m / stageFeedbackProb W k x z) :=
    fun x z m ↦ by
      set Pz : ℝ := stageFeedbackProb W k x z
      by_cases hPz : Pz = 0
      · have hkmW : k m * W z x m = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦
            mul_nonneg (hk.1 m') (hW_nonneg z x m')).1 hPz m (Finset.mem_univ m)
        have hprod0 : k m * (π x).toReal * W z x m = 0 := by
          calc k m * (π x).toReal * W z x m = (k m * W z x m) * (π x).toReal := by ring
            _ = 0 := by rw [hkmW, zero_mul]
        change k m * (π x).toReal * (W z x m - Pz) ≤
          k m * (π x).toReal * W z x m * Real.log (W z x m / Pz)
        rw [hPz, sub_zero, hprod0, zero_mul]
      · have hPz_pos : 0 < Pz :=
          lt_of_le_of_ne (stageFeedbackProb_nonneg W k x z hk.1 (hW_nonneg z x)) (Ne.symm hPz)
        have hlog := Real.self_sub_one_le_mul_log (div_nonneg (hW_nonneg z x m) hPz_pos.le)
        have hc_nn : 0 ≤ k m * (π x).toReal * Pz :=
          mul_nonneg (mul_nonneg (hk.1 m) (ENNReal.toReal_nonneg (a := π x))) hPz_pos.le
        have hmul := mul_le_mul_of_nonneg_left hlog hc_nn
        have hL : k m * (π x).toReal * Pz * (W z x m / Pz - 1) =
            k m * (π x).toReal * (W z x m - Pz) := by field_simp [hPz]
        have hR : k m * (π x).toReal * Pz * (W z x m / Pz * Real.log (W z x m / Pz)) =
            k m * (π x).toReal * W z x m * Real.log (W z x m / Pz) := by field_simp [hPz]
        linarith
  have h_sum_zero : (∑ m : Fin M, ∑ x : X, ∑ z : Bool,
      k m * (π x).toReal * (W z x m - stageFeedbackProb W k x z)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have h1 : (∑ m : Fin M, k m * (π x).toReal * (W z x m - stageFeedbackProb W k x z)) =
        (π x).toReal * (∑ m : Fin M, k m * W z x m) -
          (π x).toReal * ((∑ m : Fin M, k m) * stageFeedbackProb W k x z) := by
      simp_rw [show ∀ m : Fin M,
          k m * (π x).toReal * (W z x m - stageFeedbackProb W k x z) =
            (π x).toReal * (k m * W z x m) -
              (π x).toReal * (k m * stageFeedbackProb W k x z) from fun m ↦ by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, hk.2, one_mul, stageFeedbackProb_def, sub_self]
  rw [← h_sum_zero]
  exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun x _ ↦
    Finset.sum_le_sum fun z _ ↦ h_ineq x z m

/-- **Lemma 1 (`\label{lemma:input-dis-replace}`, Part 1: Posterior Belief Sufficiency for Stage
Quantities)**.
If two observation histories $(x_1^{t-1}, z_1^{t-1})$ and $(x_2^{t-1}, z_2^{t-1})$ induce the same
posterior belief $\underline{k}_{t-1}$, then for any input distribution $\pi_t \in \mathrm{PMF}\,X$,
the stage joint distribution, stage mutual-information reward, and one-step updated posterior belief
$\underline{k}_t$ at $(x_t, z_t)$ are identical for both histories. -/
theorem stageReward_depends_only_on_belief [Fintype X] {t : ℕ}
    (W : Bool → X → Fin M → ℝ) (x₁ x₂ : Fin t → X) (z₁ z₂ : Fin t → Bool)
    (hbelief : iteratedPosteriorBelief W x₁ z₁ = iteratedPosteriorBelief W x₂ z₂) (π : PMF X) :
    stageJointProb W (iteratedPosteriorBelief W x₁ z₁) π =
        stageJointProb W (iteratedPosteriorBelief W x₂ z₂) π ∧
      stageMutualInfoReward W (iteratedPosteriorBelief W x₁ z₁) π =
        stageMutualInfoReward W (iteratedPosteriorBelief W x₂ z₂) π ∧
      ∀ (x_t : X) (z_t : Bool),
        iteratedPosteriorBelief W (Fin.snoc x₁ x_t) (Fin.snoc z₁ z_t) =
          iteratedPosteriorBelief W (Fin.snoc x₂ x_t) (Fin.snoc z₂ z_t) := by
  refine ⟨by rw [hbelief], by rw [hbelief], fun x_t z_t ↦ ?_⟩
  rw [iteratedPosteriorBelief_snoc, iteratedPosteriorBelief_snoc, hbelief]

/-- Admissible stage input distribution set $\mathcal{B} = \{ \pi \in \mathrm{PMF}\,X \mid
\mathbb{E}_{\pi}[b(\underline{X}_t)] \le B \}$ under per-slot average cost constraint $B$
(line 613 and Definition 2). -/
def admissibleStagePolicies [Fintype X] (b : X → ℝ) (B : ℝ) : Set (PMF X) :=
  {π : PMF X | ∑ x : X, (π x).toReal * b x ≤ B}

/-- Membership characterization for `admissibleStagePolicies`. -/
@[simp, grind =]
lemma mem_admissibleStagePolicies_iff [Fintype X] (b : X → ℝ) (B : ℝ) (π : PMF X) :
    π ∈ admissibleStagePolicies b B ↔ ∑ x : X, (π x).toReal * b x ≤ B := Iff.rfl

/-- Bellman stage action value
$r_t(k, \pi) +
\sum_{x \in X} \pi(x) \sum_{z \in \mathrm{Bool}} P(z \mid x, k) V(\mathrm{Func}(k, x, z))$
(lines 624–626, 651–652). -/
def dpActionValue [Fintype X] (W : Bool → X → Fin M → ℝ) (V : (Fin M → ℝ) → ℝ)
    (k : Fin M → ℝ) (π : PMF X) : ℝ :=
  stageMutualInfoReward W k π +
    ∑ x : X, (π x).toReal * ∑ z : Bool,
      stageFeedbackProb W k x z * V (bayesStepFunc W k x z)

/-- Definitional unfolding of `dpActionValue`. -/
lemma dpActionValue_def [Fintype X] (W : Bool → X → Fin M → ℝ) (V : (Fin M → ℝ) → ℝ)
    (k : Fin M → ℝ) (π : PMF X) :
    dpActionValue W V k π =
      stageMutualInfoReward W k π +
        ∑ x : X, (π x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z * V (bayesStepFunc W k x z) := rfl

/-- Monotonicity of `dpActionValue` in $V$ on reachable next-stage beliefs. -/
theorem dpActionValue_mono [Fintype X] (W : Bool → X → Fin M → ℝ)
    {V₁ V₂ : (Fin M → ℝ) → ℝ} {k : Fin M → ℝ}
    (hk : ∀ m, 0 ≤ k m) (hW : ∀ z x m, 0 ≤ W z x m)
    (hV : ∀ x z, stageFeedbackProb W k x z ≠ 0 →
      V₁ (bayesStepFunc W k x z) ≤ V₂ (bayesStepFunc W k x z))
    (π : PMF X) :
    dpActionValue W V₁ k π ≤ dpActionValue W V₂ k π := by
  rw [dpActionValue_def, dpActionValue_def]
  refine add_le_add_right (Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ ?_) ENNReal.toReal_nonneg) _
  by_cases hPz : stageFeedbackProb W k x z = 0
  · rw [hPz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hV x z hPz)
      (stageFeedbackProb_nonneg W k x z hk (hW z x))

/-- On a finite signal alphabet `X`, `dpActionValue W V k '' A` is always bounded above. -/
theorem bddAbove_dpActionValue_image [Fintype X] (W : Bool → X → Fin M → ℝ)
    (V : (Fin M → ℝ) → ℝ) (k : Fin M → ℝ) (A : Set (PMF X)) :
    BddAbove (dpActionValue W V k '' A) := by
  let g : X → ℝ := fun x ↦ ∑ z : Bool, stageFeedbackProb W k x z *
    (V (bayesStepFunc W k x z) - beliefEntropy (bayesStepFunc W k x z))
  refine ⟨beliefEntropy k + ∑ x' : X, |g x'|, ?_⟩
  rintro _ ⟨π, _, rfl⟩
  have h_eq : dpActionValue W V k π = beliefEntropy k + ∑ x : X, (π x).toReal * g x := by
    rw [dpActionValue_def, stageMutualInfoReward_def]
    have hsum : (∑ x : X, (π x).toReal * g x) =
        (∑ x : X, (π x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z * V (bayesStepFunc W k x z)) -
        (∑ x : X, (π x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z * beliefEntropy (bayesStepFunc W k x z)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((π x).toReal * ·) (Finset.sum_congr rfl fun z _ ↦ by ring)
    linarith
  rw [h_eq]; refine add_le_add_right ?_ _
  calc ∑ x : X, (π x).toReal * g x
      ≤ ∑ x : X, (π x).toReal * (∑ x' : X, |g x'|) := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left ((le_abs_self (g x)).trans
          (Finset.single_le_sum (fun x' _ ↦ abs_nonneg (g x')) (Finset.mem_univ x)))
          ENNReal.toReal_nonneg
    _ = ∑ x' : X, |g x'| := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- One-step Bellman optimality operator
$(\mathcal{T} V)(k) = \sup_{\pi \in A} \mathrm{dpActionValue}\,W\,V\,k\,\pi$
(lines 624–626 and Algorithm 1, line 651). -/
def dpBellmanStep [Fintype X] (W : Bool → X → Fin M → ℝ) (A : Set (PMF X))
    (V : (Fin M → ℝ) → ℝ) (k : Fin M → ℝ) : ℝ :=
  sSup (dpActionValue W V k '' A)

/-- Definitional unfolding of `dpBellmanStep`. -/
lemma dpBellmanStep_def [Fintype X] (W : Bool → X → Fin M → ℝ) (A : Set (PMF X))
    (V : (Fin M → ℝ) → ℝ) (k : Fin M → ℝ) :
    dpBellmanStep W A V k = sSup (dpActionValue W V k '' A) := rfl

/-- Any admissible stage distribution $\pi \in A$ achieves at most `dpBellmanStep W A V k`. -/
theorem dpActionValue_le_dpBellmanStep [Fintype X] (W : Bool → X → Fin M → ℝ)
    (A : Set (PMF X)) (V : (Fin M → ℝ) → ℝ) (k : Fin M → ℝ) {π : PMF X} (hπ : π ∈ A) :
    dpActionValue W V k π ≤ dpBellmanStep W A V k :=
  le_csSup (bddAbove_dpActionValue_image W V k A) ⟨π, hπ, rfl⟩

/-- Dynamic programming backward value recursion $V_r(k)$ over $r$ remaining slots
(Algorithm 1, lines 630–663). -/
def dpBellmanValue [Fintype X] (W : Bool → X → Fin M → ℝ) (A : Set (PMF X)) :
    ℕ → (Fin M → ℝ) → ℝ
  | 0, _ => 0
  | r + 1, k => dpBellmanStep W A (dpBellmanValue W A r) k

/-- At $0$ remaining slots, `dpBellmanValue` is $0$. -/
@[simp, grind =]
lemma dpBellmanValue_zero [Fintype X] (W : Bool → X → Fin M → ℝ) (A : Set (PMF X))
    (k : Fin M → ℝ) : dpBellmanValue W A 0 k = 0 := rfl

/-- At $r + 1$ remaining slots, `dpBellmanValue` applies `dpBellmanStep`. -/
@[simp, grind =]
lemma dpBellmanValue_succ [Fintype X] (W : Bool → X → Fin M → ℝ) (A : Set (PMF X))
    (r : ℕ) (k : Fin M → ℝ) :
    dpBellmanValue W A (r + 1) k = dpBellmanStep W A (dpBellmanValue W A r) k := rfl

/-- Reward-to-go $V^{\underline{\pi}}(k)$ of a belief-Markov policy sequence $\underline{\pi}$
starting from belief $k$ (lines 606–621). -/
def dpPolicyValue [Fintype X] (W : Bool → X → Fin M → ℝ) :
    {Q : ℕ} → (Fin Q → (Fin M → ℝ) → PMF X) → (Fin M → ℝ) → ℝ
  | 0, _, _ => 0
  | _ + 1, π, k => dpActionValue W (dpPolicyValue W (Fin.tail π)) k (π 0 k)

/-- At $Q = 0$, `dpPolicyValue` is $0$. -/
@[simp, grind =]
lemma dpPolicyValue_zero [Fintype X] (W : Bool → X → Fin M → ℝ)
    (π : Fin 0 → (Fin M → ℝ) → PMF X) (k : Fin M → ℝ) : dpPolicyValue W π k = 0 := rfl

/-- At $Q + 1$, `dpPolicyValue` unfolds via `dpActionValue` and `Fin.tail π`. -/
@[simp, grind =]
lemma dpPolicyValue_succ [Fintype X] {Q : ℕ} (W : Bool → X → Fin M → ℝ)
    (π : Fin (Q + 1) → (Fin M → ℝ) → PMF X) (k : Fin M → ℝ) :
    dpPolicyValue W π k = dpActionValue W (dpPolicyValue W (Fin.tail π)) k (π 0 k) := rfl

/-- Expected terminal conditional state entropy
$H(\underline{S} \mid \underline{X}^{\mathsf{Q}}, Z^{\mathsf{Q}})$ after executing a belief-Markov
policy sequence $\underline{\pi}$ from initial belief $k$. -/
def dpTerminalCondEntropy [Fintype X] (W : Bool → X → Fin M → ℝ) :
    {Q : ℕ} → (Fin Q → (Fin M → ℝ) → PMF X) → (Fin M → ℝ) → ℝ
  | 0, _, k => beliefEntropy k
  | _ + 1, π, k =>
    ∑ x : X, (π 0 k x).toReal * ∑ z : Bool,
      stageFeedbackProb W k x z * dpTerminalCondEntropy W (Fin.tail π) (bayesStepFunc W k x z)

/-- At $Q = 0$, `dpTerminalCondEntropy` equals `beliefEntropy k`. -/
@[simp, grind =]
lemma dpTerminalCondEntropy_zero [Fintype X] (W : Bool → X → Fin M → ℝ)
    (π : Fin 0 → (Fin M → ℝ) → PMF X) (k : Fin M → ℝ) :
    dpTerminalCondEntropy W π k = beliefEntropy k := rfl

/-- At $Q + 1$, `dpTerminalCondEntropy` averages remaining terminal entropy over $(x, z)$. -/
@[simp, grind =]
lemma dpTerminalCondEntropy_succ [Fintype X] {Q : ℕ} (W : Bool → X → Fin M → ℝ)
    (π : Fin (Q + 1) → (Fin M → ℝ) → PMF X) (k : Fin M → ℝ) :
    dpTerminalCondEntropy W π k =
      ∑ x : X, (π 0 k x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z * dpTerminalCondEntropy W (Fin.tail π) (bayesStepFunc W k x z) :=
  rfl

/-- **Telescoping entropy identity for belief-Markov policies** (line 603):
$J(\underline{\pi}, k) =
H(k) - H(\underline{S} \mid \underline{X}^{\mathsf{Q}}, Z^{\mathsf{Q}})$. -/
theorem dpPolicyValue_eq_initial_sub_terminal_entropy [Fintype X] {Q : ℕ}
    (W : Bool → X → Fin M → ℝ) (π : Fin Q → (Fin M → ℝ) → PMF X) (k : Fin M → ℝ) :
    dpPolicyValue W π k = beliefEntropy k - dpTerminalCondEntropy W π k := by
  induction Q generalizing k with
  | zero => simp
  | succ Q ih =>
    rw [dpPolicyValue_succ, dpActionValue_def, stageMutualInfoReward_def,
      dpTerminalCondEntropy_succ]
    have hsum : (∑ x : X, (π 0 k x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z * dpPolicyValue W (Fin.tail π) (bayesStepFunc W k x z)) =
      (∑ x : X, (π 0 k x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z * beliefEntropy (bayesStepFunc W k x z)) -
      (∑ x : X, (π 0 k x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z *
          dpTerminalCondEntropy W (Fin.tail π) (bayesStepFunc W k x z)) := by
      simp_rw [ih, mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    linarith

private lemma isCompact_admissibleSimplex [Fintype X] (b : X → ℝ) (B : ℝ) :
    IsCompact {p : X → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x : X, p x) = 1 ∧ (∑ x : X, p x * b x) ≤ B} := by
  have hsub : {p : X → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x : X, p x) = 1 ∧ (∑ x : X, p x * b x) ≤ B} ⊆
      Set.univ.pi (fun _ : X ↦ Set.Icc (0 : ℝ) 1) := by
    intro p ⟨hnn, hsum, _⟩ x _
    refine ⟨hnn x, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun y _ ↦ hnn y) (Finset.mem_univ x)
  have hclosed1 : IsClosed {p : X → ℝ | ∀ x, 0 ≤ p x} := by
    rw [show {p : X → ℝ | ∀ x, 0 ≤ p x} = ⋂ x : X, {p : X → ℝ | 0 ≤ p x} by ext; simp]
    exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
  have hclosed2 : IsClosed {p : X → ℝ | (∑ x : X, p x) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hclosed3 : IsClosed {p : X → ℝ | (∑ x : X, p x * b x) ≤ B} :=
    isClosed_le (by fun_prop) continuous_const
  have hclosed :
      IsClosed {p : X → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x : X, p x) = 1 ∧ (∑ x : X, p x * b x) ≤ B} :=
    hclosed1.inter (hclosed2.inter hclosed3)
  exact (isCompact_univ_pi fun _ : X ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- **Exact stage-maximizer attainment (Algorithm 1, lines
644–659)**: on a finite signal alphabet `X`, whenever `admissibleStagePolicies b B` is nonempty,
there exists an admissible stage distribution $\pi^\star \in \mathcal{B}$ attaining
`dpBellmanStep W (admissibleStagePolicies b B) V k` exactly. -/
theorem exists_optimal_stagePolicy_of_admissibleStagePolicies [Fintype X]
    (W : Bool → X → Fin M → ℝ) (V : (Fin M → ℝ) → ℝ) (k : Fin M → ℝ) (b : X → ℝ) (B : ℝ)
    (hA : (admissibleStagePolicies b B).Nonempty) :
    ∃ π ∈ admissibleStagePolicies b B,
      dpActionValue W V k π = dpBellmanStep W (admissibleStagePolicies b B) V k := by
  let S : Set (X → ℝ) :=
    {p : X → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x : X, p x) = 1 ∧ (∑ x : X, p x * b x) ≤ B}
  let g : X → ℝ := fun x ↦ ∑ z : Bool, stageFeedbackProb W k x z *
    (V (bayesStepFunc W k x z) - beliefEntropy (bayesStepFunc W k x z))
  let f : (X → ℝ) → ℝ := fun p ↦ beliefEntropy k + ∑ x : X, p x * g x
  have hact_eq : ∀ π : PMF X, dpActionValue W V k π = f (fun x ↦ (π x).toReal) := fun π ↦ by
    rw [dpActionValue_def, stageMutualInfoReward_def]
    dsimp only [f, g]
    have hsum : (∑ x : X, (π x).toReal * ∑ z : Bool, stageFeedbackProb W k x z *
        (V (bayesStepFunc W k x z) - beliefEntropy (bayesStepFunc W k x z))) =
        (∑ x : X, (π x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z * V (bayesStepFunc W k x z)) -
        (∑ x : X, (π x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z * beliefEntropy (bayesStepFunc W k x z)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((π x).toReal * ·) (Finset.sum_congr rfl fun z _ ↦ by ring)
    linarith
  have hS_ne : S.Nonempty := by
    obtain ⟨π₀, hπ₀⟩ := hA
    exact ⟨fun x ↦ (π₀ x).toReal, fun _ ↦ ENNReal.toReal_nonneg, π₀.sum_toReal_eq_one, hπ₀⟩
  have hcont : ContinuousOn f S := by
    change ContinuousOn (fun p : X → ℝ ↦ beliefEntropy k + ∑ x : X, p x * g x) S
    fun_prop
  obtain ⟨p_star, hp_mem, hp_max⟩ :=
    (isCompact_admissibleSimplex b B).exists_isMaxOn hS_ne hcont
  let π_star : PMF X := ⟨fun x ↦ ENNReal.ofReal (p_star x), by
    have hsum1 : ∑ x : X, ENNReal.ofReal (p_star x) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hp_mem.1 x), hp_mem.2.1, ENNReal.ofReal_one]
    exact hsum1 ▸ hasSum_fintype (fun x ↦ ENNReal.ofReal (p_star x))⟩
  have hπ_toReal : ∀ x : X, (π_star x).toReal = p_star x := fun x ↦
    ENNReal.toReal_ofReal (hp_mem.1 x)
  have hπ_adm : π_star ∈ admissibleStagePolicies b B := by
    rw [mem_admissibleStagePolicies_iff]
    simp_rw [hπ_toReal]
    exact hp_mem.2.2
  refine ⟨π_star, hπ_adm, le_antisymm
    (dpActionValue_le_dpBellmanStep W (admissibleStagePolicies b B) V k hπ_adm) ?_⟩
  rw [dpBellmanStep_def]
  refine csSup_le (hA.image _) ?_
  rintro _ ⟨π, hπ, rfl⟩
  rw [hact_eq π, hact_eq π_star]
  have hp_eq : (fun x ↦ (π_star x).toReal) = p_star := funext hπ_toReal
  rw [hp_eq]
  exact hp_max ⟨fun _ ↦ ENNReal.toReal_nonneg, π.sum_toReal_eq_one, hπ⟩

end DynamicProgramming

end Papers.arxiv_2508_20997

end
