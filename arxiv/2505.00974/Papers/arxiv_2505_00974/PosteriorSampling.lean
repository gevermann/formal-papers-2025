module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xuzhe Xia, Nicholas Kwan, and Lele Wang,
"On the Worst-Case Complexity of Gibbs Decoding for Reed--Muller Codes", arXiv:2505.00974 (v1),
https://arxiv.org/abs/2505.00974. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2505.00974/README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Decoding by Posterior Sampling and MAP Error Bounds

This module formalizes Section I-A (Decoding by Posterior Sampling, including the
Liu–Cuff–Verdú / Kudekar error-probability sandwich, Lemma 1) of `arXiv:2505.00974v1`,
over canonical `InformationTheory.DiscreteChannel` and `InformationTheory.dmcExtend` carriers.

## Main declarations

* `Papers.«arxiv-2505.00974».mapSuccessProb`, `Papers.«arxiv-2505.00974».mapErrorProb`,
  `Papers.«arxiv-2505.00974».posteriorSamplingSuccessProb`,
  `Papers.«arxiv-2505.00974».posteriorSamplingErrorProb`,
  `Papers.«arxiv-2505.00974».posteriorSamplingErrorProb_eq_sum_ne`,
  `Papers.«arxiv-2505.00974».mapErrorProb_le_one_sub`,
  `Papers.«arxiv-2505.00974».posteriorSamplingErrorProb_bounds`: pointwise MAP and
  posterior-sampling error probabilities and $P_e^*(q) \le P_e^{\mathrm{PS}}(q) \le 2 P_e^*(q)$.
* `Papers.«arxiv-2505.00974».channelMarginalProb`,
  `Papers.«arxiv-2505.00974».channelMapErrorProb`,
  `Papers.«arxiv-2505.00974».channelMapErrorProb_le_avgDecoderErrProb`,
  `Papers.«arxiv-2505.00974».exists_decoder_eq_channelMapErrorProb`,
  `Papers.«arxiv-2505.00974».channelPosteriorDist`,
  `Papers.«arxiv-2505.00974».channelPosteriorSamplingErrorProb`,
  `Papers.«arxiv-2505.00974».channelPosteriorSamplingErrorProb_bounds`,
  `Papers.«arxiv-2505.00974».dmcPosteriorSamplingErrorProb_bounds`: channel-averaged MAP block
  error optimality and **Lemma 1** ($P_e^* \le \Pr[M' \ne \mathbf{m}] \le 2 P_e^*$) for discrete
  channels and $n$-use discrete memoryless channels.

## Source correspondence

* `main.tex` (Section I-A, lines 159–167, Lemma 1).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00974

open Finset InformationTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Pointwise MAP and Posterior-Sampling Error Probabilities -/

section PointwisePosteriorSampling

variable {M : Type*}

/-- The Maximum a Posteriori (MAP) success probability $\max_{m \in M} q(m)$ for a posterior
distribution $q : M \to \mathbb{R}$ on a finite nonempty message space $M$. -/
def mapSuccessProb [Fintype M] [Nonempty M] (q : M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty q

/-- Definitional formula for `mapSuccessProb`. -/
theorem mapSuccessProb_def [Fintype M] [Nonempty M] (q : M → ℝ) :
    mapSuccessProb q = Finset.univ.sup' Finset.univ_nonempty q :=
  by rfl

/-- Every message posterior weight $q(m)$ is bounded above by `mapSuccessProb q`. -/
theorem le_mapSuccessProb [Fintype M] [Nonempty M] (q : M → ℝ) (m : M) :
    q m ≤ mapSuccessProb q :=
  Finset.le_sup' q (Finset.mem_univ m)

/-- On a finite nonempty message space $M$, `mapSuccessProb q` is attained at some message
$m^* \in M$. -/
theorem exists_eq_mapSuccessProb [Fintype M] [Nonempty M] (q : M → ℝ) :
    ∃ m : M, q m = mapSuccessProb q := by
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  exact ⟨m, hm.symm⟩

/-- For a probability distribution $q$ on $M$, `0 ≤ mapSuccessProb q`. -/
theorem mapSuccessProb_nonneg [Fintype M] [Nonempty M] {q : M → ℝ} (hq : IsProbDist q) :
    0 ≤ mapSuccessProb q := by
  obtain ⟨m⟩ := ‹Nonempty M›
  exact (hq.nonneg m).trans (le_mapSuccessProb q m)

/-- For a probability distribution $q$ on $M$, `mapSuccessProb q ≤ 1`. -/
theorem mapSuccessProb_le_one [Fintype M] [Nonempty M] {q : M → ℝ} (hq : IsProbDist q) :
    mapSuccessProb q ≤ 1 := by
  rw [mapSuccessProb_def, Finset.sup'_le_iff]
  intro m _
  exact hq.le_one m

/-- The pointwise Maximum a Posteriori (MAP) error probability
$P_e^*(q) = 1 - \max_{m \in M} q(m)$. -/
def mapErrorProb [Fintype M] [Nonempty M] (q : M → ℝ) : ℝ :=
  1 - mapSuccessProb q

/-- Definitional formula for `mapErrorProb`. -/
theorem mapErrorProb_def [Fintype M] [Nonempty M] (q : M → ℝ) :
    mapErrorProb q = 1 - mapSuccessProb q :=
  by rfl

/-- For a probability distribution $q$ on $M$, `0 ≤ mapErrorProb q`. -/
theorem mapErrorProb_nonneg [Fintype M] [Nonempty M] {q : M → ℝ} (hq : IsProbDist q) :
    0 ≤ mapErrorProb q :=
  sub_nonneg.mpr (mapSuccessProb_le_one hq)

/-- For a probability distribution $q$ on $M$, `mapErrorProb q ≤ 1`. -/
theorem mapErrorProb_le_one [Fintype M] [Nonempty M] {q : M → ℝ} (hq : IsProbDist q) :
    mapErrorProb q ≤ 1 :=
  sub_le_self 1 (mapSuccessProb_nonneg hq)

/-- **Pointwise MAP optimality**: for any deterministic message estimate $\hat{m} \in M$, the MAP
error probability `mapErrorProb q` does not exceed the conditional error probability
$1 - q(\hat{m})$. -/
theorem mapErrorProb_le_one_sub [Fintype M] [Nonempty M] (q : M → ℝ) (m_hat : M) :
    mapErrorProb q ≤ 1 - q m_hat :=
  sub_le_sub_left (le_mapSuccessProb q m_hat) 1

/-- Existence of an optimal MAP estimate $\hat{m} \in M$ attaining
`mapErrorProb q = 1 - q m_hat`. -/
theorem exists_mapErrorProb_eq_one_sub [Fintype M] [Nonempty M] (q : M → ℝ) :
    ∃ m_hat : M, mapErrorProb q = 1 - q m_hat := by
  obtain ⟨m, hm⟩ := exists_eq_mapSuccessProb q
  exact ⟨m, by rw [mapErrorProb_def, hm]⟩

/-- The posterior-sampling success probability $\sum_{m \in M} q(m)^2$ when the true message and
the posterior sample are drawn independently from $q$. -/
def posteriorSamplingSuccessProb [Fintype M] (q : M → ℝ) : ℝ :=
  ∑ m : M, q m ^ 2

/-- Definitional formula for `posteriorSamplingSuccessProb`. -/
theorem posteriorSamplingSuccessProb_def [Fintype M] (q : M → ℝ) :
    posteriorSamplingSuccessProb q = ∑ m : M, q m ^ 2 :=
  by rfl

/-- The posterior-sampling success probability is always nonnegative. -/
theorem posteriorSamplingSuccessProb_nonneg [Fintype M] (q : M → ℝ) :
    0 ≤ posteriorSamplingSuccessProb q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For a probability distribution $q$ on $M$, `posteriorSamplingSuccessProb q ≤ 1`. -/
theorem posteriorSamplingSuccessProb_le_one [Fintype M] {q : M → ℝ} (hq : IsProbDist q) :
    posteriorSamplingSuccessProb q ≤ 1 := by
  rw [posteriorSamplingSuccessProb_def, ← hq.sum_eq_one]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [sq]
  exact mul_le_of_le_one_left (hq.nonneg m) (hq.le_one m)

/-- The pointwise posterior-sampling error probability
$\Pr[M' \ne m \mid Y = y] = 1 - \sum_{m \in M} q(m)^2$. -/
def posteriorSamplingErrorProb [Fintype M] (q : M → ℝ) : ℝ :=
  1 - posteriorSamplingSuccessProb q

/-- Definitional formula for `posteriorSamplingErrorProb`. -/
theorem posteriorSamplingErrorProb_def [Fintype M] (q : M → ℝ) :
    posteriorSamplingErrorProb q = 1 - posteriorSamplingSuccessProb q :=
  by rfl

/-- For a probability distribution $q$ on $M$, `0 ≤ posteriorSamplingErrorProb q`. -/
theorem posteriorSamplingErrorProb_nonneg [Fintype M] {q : M → ℝ} (hq : IsProbDist q) :
    0 ≤ posteriorSamplingErrorProb q :=
  sub_nonneg.mpr (posteriorSamplingSuccessProb_le_one hq)

/-- The posterior-sampling error probability is at most $1$. -/
theorem posteriorSamplingErrorProb_le_one [Fintype M] (q : M → ℝ) :
    posteriorSamplingErrorProb q ≤ 1 :=
  sub_le_self 1 (posteriorSamplingSuccessProb_nonneg q)

/-- Off-diagonal expansion of `posteriorSamplingErrorProb q` for a probability distribution $q$:
$1 - \sum_{m \in M} q(m)^2 = \sum_{m \in M} \sum_{m' \ne m} q(m) q(m')$. -/
theorem posteriorSamplingErrorProb_eq_sum_ne [Fintype M] [DecidableEq M] {q : M → ℝ}
    (hq : IsProbDist q) :
    posteriorSamplingErrorProb q =
      ∑ m : M, ∑ m' ∈ Finset.univ.erase m, q m * q m' := by
  rw [posteriorSamplingErrorProb_def, posteriorSamplingSuccessProb_def]
  have hrow : ∀ m : M,
      q m ^ 2 + ∑ m' ∈ Finset.univ.erase m, q m * q m' = q m := fun m ↦ by
    have hsplit := Finset.add_sum_erase Finset.univ (fun m' : M ↦ q m * q m') (Finset.mem_univ m)
    rw [← sq] at hsplit
    rw [hsplit, ← Finset.mul_sum, hq.sum_eq_one, mul_one]
  have hsum : (∑ m : M, q m ^ 2) + ∑ m : M, ∑ m' ∈ Finset.univ.erase m, q m * q m' = 1 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ ↦ hrow m, hq.sum_eq_one]
  linarith

/-- The posterior-sampling success probability never exceeds the MAP success probability:
$\sum_{m \in M} q(m)^2 \le \max_{m \in M} q(m)$. -/
theorem posteriorSamplingSuccessProb_le_mapSuccessProb [Fintype M] [Nonempty M] {q : M → ℝ}
    (hq : IsProbDist q) :
    posteriorSamplingSuccessProb q ≤ mapSuccessProb q := by
  rw [posteriorSamplingSuccessProb_def]
  calc
    ∑ m : M, q m ^ 2 ≤ ∑ m : M, mapSuccessProb q * q m := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (le_mapSuccessProb q m) (hq.nonneg m)
    _ = mapSuccessProb q * ∑ m : M, q m := (Finset.mul_sum _ _ _).symm
    _ = mapSuccessProb q := by rw [hq.sum_eq_one, mul_one]

/-- The squared MAP success probability bounds the posterior-sampling success probability from
below: $(\max_{m \in M} q(m))^2 \le \sum_{m \in M} q(m)^2$. -/
theorem sq_mapSuccessProb_le_posteriorSamplingSuccessProb [Fintype M] [Nonempty M] (q : M → ℝ) :
    mapSuccessProb q ^ 2 ≤ posteriorSamplingSuccessProb q := by
  obtain ⟨m, hm⟩ := exists_eq_mapSuccessProb q
  rw [← hm, posteriorSamplingSuccessProb_def]
  exact Finset.single_le_sum (fun m' _ ↦ sq_nonneg (q m')) (Finset.mem_univ m)

/-- **Pointwise Lemma 1 (lower bound)**: for any posterior distribution $q$ on $M$, the MAP error
probability is at most the posterior-sampling error probability. -/
theorem mapErrorProb_le_posteriorSamplingErrorProb [Fintype M] [Nonempty M] {q : M → ℝ}
    (hq : IsProbDist q) :
    mapErrorProb q ≤ posteriorSamplingErrorProb q :=
  sub_le_sub_left (posteriorSamplingSuccessProb_le_mapSuccessProb hq) 1

/-- **Pointwise Lemma 1 (upper bound)**: the posterior-sampling error probability is at most twice
the MAP error probability. -/
theorem posteriorSamplingErrorProb_le_two_mul_mapErrorProb [Fintype M] [Nonempty M] (q : M → ℝ) :
    posteriorSamplingErrorProb q ≤ 2 * mapErrorProb q := by
  have hsq := sq_mapSuccessProb_le_posteriorSamplingSuccessProb q
  have hnonneg : 0 ≤ (1 - mapSuccessProb q) ^ 2 := sq_nonneg _
  rw [posteriorSamplingErrorProb_def, mapErrorProb_def]
  nlinarith

/-- **Pointwise Lemma 1 (Liu–Cuff–Verdú / Kudekar sandwich)**: for any probability distribution
$q : M \to \mathbb{R}$ on a finite nonempty message space $M$,
$P_e^*(q) \le P_e^{\mathrm{PS}}(q) \le 2 P_e^*(q)$. -/
theorem posteriorSamplingErrorProb_bounds [Fintype M] [Nonempty M] {q : M → ℝ}
    (hq : IsProbDist q) :
    mapErrorProb q ≤ posteriorSamplingErrorProb q ∧
      posteriorSamplingErrorProb q ≤ 2 * mapErrorProb q :=
  ⟨mapErrorProb_le_posteriorSamplingErrorProb hq,
    posteriorSamplingErrorProb_le_two_mul_mapErrorProb q⟩

end PointwisePosteriorSampling

/-! ### 2. Channel-Averaged MAP Optimality and Lemma 1 -/

section ChannelPosteriorSampling

variable {M X Y : Type*}

/-- Marginal output probability $p(y) = \frac{1}{|M|} \sum_{m \in M} W(y \mid \mathrm{enc}(m))$
under a uniform message prior on $M$, encoder $\mathrm{enc} : M \to X$, and discrete channel
$W : X \to \mathrm{PMF}\,Y$. -/
def channelMarginalProb [Fintype M] (enc : M → X) (W : DiscreteChannel X Y) (y : Y) : ℝ :=
  (∑ m : M, (W (enc m) y).toReal) / (Fintype.card M : ℝ)

/-- Definitional formula for `channelMarginalProb`. -/
theorem channelMarginalProb_def [Fintype M] (enc : M → X) (W : DiscreteChannel X Y) (y : Y) :
    channelMarginalProb enc W y = (∑ m : M, (W (enc m) y).toReal) / (Fintype.card M : ℝ) :=
  by rfl

/-- Every marginal output probability `channelMarginalProb enc W y` is nonnegative. -/
theorem channelMarginalProb_nonneg [Fintype M] (enc : M → X) (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ channelMarginalProb enc W y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg _)

/-- On a finite nonempty message space $M$ and finite output space $Y$, the marginal output
probabilities sum to $1$. -/
theorem sum_channelMarginalProb [Fintype M] [Nonempty M] [Fintype Y] (enc : M → X)
    (W : DiscreteChannel X Y) :
    ∑ y : Y, channelMarginalProb enc W y = 1 := by
  have hM : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [channelMarginalProb_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [PMF.sum_toReal_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self hM.ne'

/-- On a finite nonempty message space $M$ and finite output space $Y$, `channelMarginalProb enc W`
is a probability distribution on $Y$. -/
theorem isProbDist_channelMarginalProb [Fintype M] [Nonempty M] [Fintype Y] (enc : M → X)
    (W : DiscreteChannel X Y) :
    IsProbDist (channelMarginalProb enc W) :=
  ⟨channelMarginalProb_nonneg enc W, sum_channelMarginalProb enc W⟩

/-- The optimal Maximum a Posteriori (MAP) block error probability
$P_e^* = 1 - \frac{1}{|M|} \sum_{y \in Y} \max_{m \in M} W(y \mid \mathrm{enc}(m))$ under a uniform
message prior on $M$. -/
def channelMapErrorProb [Fintype M] [Nonempty M] [Fintype Y] (enc : M → X)
    (W : DiscreteChannel X Y) : ℝ :=
  1 - (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal)) /
    (Fintype.card M : ℝ)

/-- Definitional formula for `channelMapErrorProb`. -/
theorem channelMapErrorProb_def [Fintype M] [Nonempty M] [Fintype Y] (enc : M → X)
    (W : DiscreteChannel X Y) :
    channelMapErrorProb enc W =
      1 - (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal)) /
        (Fintype.card M : ℝ) :=
  by rfl

/-- The optimal MAP block error probability is nonnegative. -/
theorem channelMapErrorProb_nonneg [Fintype M] [Nonempty M] [Fintype Y] (enc : M → X)
    (W : DiscreteChannel X Y) :
    0 ≤ channelMapErrorProb enc W := by
  rw [channelMapErrorProb_def, sub_nonneg]
  have hM : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hM]
  calc
    ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal)
      ≤ ∑ y : Y, ∑ m : M, (W (enc m) y).toReal := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [Finset.sup'_le_iff]
        intro m hm
        exact Finset.single_le_sum (f := fun m' : M ↦ (W (enc m') y).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) hm
    _ = ∑ m : M, ∑ y : Y, (W (enc m) y).toReal := Finset.sum_comm
    _ = Fintype.card M := by simp [PMF.sum_toReal_eq_one]

/-- The optimal MAP block error probability is at most $1$. -/
theorem channelMapErrorProb_le_one [Fintype M] [Nonempty M] [Fintype Y] (enc : M → X)
    (W : DiscreteChannel X Y) :
    channelMapErrorProb enc W ≤ 1 := by
  rw [channelMapErrorProb_def]
  refine sub_le_self 1 (div_nonneg (Finset.sum_nonneg fun y _ ↦ ?_) (Nat.cast_nonneg _))
  obtain ⟨m⟩ := ‹Nonempty M›
  exact ENNReal.toReal_nonneg.trans
    (Finset.le_sup' (fun m' : M ↦ (W (enc m') y).toReal) (Finset.mem_univ m))

/-- **MAP decoder optimality**: under a uniform prior on $M$, every deterministic block decoder
$\mathrm{dec} : Y \to M$ has average decoding error probability at least
`channelMapErrorProb enc W`. -/
theorem channelMapErrorProb_le_avgDecoderErrProb [Fintype M] [Nonempty M] [DecidableEq M]
    [Fintype Y] (enc : M → X) (W : DiscreteChannel X Y) (dec : Y → M) :
    channelMapErrorProb enc W ≤
      (∑ m : M, ∑ y : Y, if dec y ≠ m then (W (enc m) y).toReal else 0) /
        (Fintype.card M : ℝ) := by
  have hM : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hsplit : ∀ m : M,
      (∑ y : Y, if dec y ≠ m then (W (enc m) y).toReal else 0) +
        (∑ y : Y, if dec y = m then (W (enc m) y).toReal else 0) = 1 := fun m ↦ by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ y : Y,
        (if dec y ≠ m then (W (enc m) y).toReal else 0) +
          (if dec y = m then (W (enc m) y).toReal else 0) = (W (enc m) y).toReal := fun y ↦ by
      by_cases h : dec y = m <;> simp [h]
    simp_rw [hterm, PMF.sum_toReal_eq_one]
  have hsucc :
      (∑ m : M, ∑ y : Y, if dec y = m then (W (enc m) y).toReal else 0) =
        ∑ y : Y, (W (enc (dec y)) y).toReal := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (dec y) (fun m ↦ (W (enc m) y).toReal)]
    simp
  have herr :
      (∑ m : M, ∑ y : Y, if dec y ≠ m then (W (enc m) y).toReal else 0) =
        (Fintype.card M : ℝ) - ∑ y : Y, (W (enc (dec y)) y).toReal := by
    have htot :
        (∑ m : M, ∑ y : Y, if dec y ≠ m then (W (enc m) y).toReal else 0) +
          (∑ m : M, ∑ y : Y, if dec y = m then (W (enc m) y).toReal else 0) =
          (Fintype.card M : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ ↦ hsplit m]
      simp
    linarith
  rw [herr, sub_div, div_self hM.ne', channelMapErrorProb_def]
  refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ hM.le) 1
  exact Finset.sum_le_sum fun y _ ↦
    Finset.le_sup' (fun m : M ↦ (W (enc m) y).toReal) (Finset.mem_univ (dec y))

/-- **Existence of an optimal MAP decoder**: there exists a deterministic decoder
$\mathrm{dec} : Y \to M$ (selecting $\arg\max_{m \in M} W(y \mid \mathrm{enc}(m))$ for each
$y \in Y$) whose average decoding error probability equals `channelMapErrorProb enc W`. -/
theorem exists_decoder_eq_channelMapErrorProb [Fintype M] [Nonempty M] [DecidableEq M]
    [Fintype Y] (enc : M → X) (W : DiscreteChannel X Y) :
    ∃ dec : Y → M,
      (∑ m : M, ∑ y : Y, if dec y ≠ m then (W (enc m) y).toReal else 0) /
        (Fintype.card M : ℝ) = channelMapErrorProb enc W := by
  have hM : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hex : ∀ y : Y, ∃ m : M,
      (W (enc m) y).toReal =
        Finset.univ.sup' Finset.univ_nonempty (fun m' : M ↦ (W (enc m') y).toReal) := fun y ↦
    exists_eq_mapSuccessProb (fun m' : M ↦ (W (enc m') y).toReal)
  choose dec hdec using hex
  refine ⟨dec, ?_⟩
  have hsplit : ∀ m : M,
      (∑ y : Y, if dec y ≠ m then (W (enc m) y).toReal else 0) +
        (∑ y : Y, if dec y = m then (W (enc m) y).toReal else 0) = 1 := fun m ↦ by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ y : Y,
        (if dec y ≠ m then (W (enc m) y).toReal else 0) +
          (if dec y = m then (W (enc m) y).toReal else 0) = (W (enc m) y).toReal := fun y ↦ by
      by_cases h : dec y = m <;> simp [h]
    simp_rw [hterm, PMF.sum_toReal_eq_one]
  have hsucc :
      (∑ m : M, ∑ y : Y, if dec y = m then (W (enc m) y).toReal else 0) =
        ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun m' : M ↦ (W (enc m') y).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (dec y) (fun m ↦ (W (enc m) y).toReal)]
    simp [hdec y]
  have herr :
      (∑ m : M, ∑ y : Y, if dec y ≠ m then (W (enc m) y).toReal else 0) =
        (Fintype.card M : ℝ) -
          ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun m' : M ↦ (W (enc m') y).toReal) := by
    have htot :
        (∑ m : M, ∑ y : Y, if dec y ≠ m then (W (enc m) y).toReal else 0) +
          (∑ m : M, ∑ y : Y, if dec y = m then (W (enc m) y).toReal else 0) =
          (Fintype.card M : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ ↦ hsplit m]
      simp
    linarith
  rw [herr, sub_div, div_self hM.ne', channelMapErrorProb_def]

/-- The posterior probability distribution $p(m \mid y)$ on the message space $M$ given channel
output $y \in Y$ under a uniform prior on $M$:
$p(m \mid y) = \frac{W(y \mid \mathrm{enc}(m))}{\sum_{m' \in M} W(y \mid \mathrm{enc}(m'))}$. -/
def channelPosteriorDist [Fintype M] (enc : M → X) (W : DiscreteChannel X Y) (y : Y)
    (m : M) : ℝ :=
  (W (enc m) y).toReal / ∑ m' : M, (W (enc m') y).toReal

/-- Definitional formula for `channelPosteriorDist`. -/
theorem channelPosteriorDist_def [Fintype M] (enc : M → X) (W : DiscreteChannel X Y) (y : Y) :
    channelPosteriorDist enc W y =
      fun m ↦ (W (enc m) y).toReal / ∑ m' : M, (W (enc m') y).toReal :=
  by rfl

/-- Pointwise evaluation of `channelPosteriorDist`. -/
@[simp, grind =]
theorem channelPosteriorDist_apply [Fintype M] (enc : M → X) (W : DiscreteChannel X Y) (y : Y)
    (m : M) :
    channelPosteriorDist enc W y m =
      (W (enc m) y).toReal / ∑ m' : M, (W (enc m') y).toReal :=
  by rfl

/-- Whenever output $y \in Y$ has positive total likelihood
$\sum_{m' \in M} W(y \mid \mathrm{enc}(m')) > 0$, `channelPosteriorDist enc W y` is a probability
distribution on $M$. -/
theorem isProbDist_channelPosteriorDist [Fintype M] {enc : M → X} {W : DiscreteChannel X Y}
    {y : Y} (hy : 0 < ∑ m' : M, (W (enc m') y).toReal) :
    IsProbDist (channelPosteriorDist enc W y) := by
  refine ⟨fun m ↦ div_nonneg ENNReal.toReal_nonneg hy.le, ?_⟩
  simp_rw [channelPosteriorDist_apply, ← Finset.sum_div]
  exact div_self hy.ne'

/-- When output $y \in Y$ has positive total likelihood, the marginal-weighted pointwise MAP error
equals the average likelihood deficit from the maximum likelihood at $y$. -/
theorem channelMarginalProb_mul_mapErrorProb_channelPosteriorDist [Fintype M] [Nonempty M]
    (enc : M → X) (W : DiscreteChannel X Y) {y : Y}
    (hy : 0 < ∑ m' : M, (W (enc m') y).toReal) :
    channelMarginalProb enc W y * mapErrorProb (channelPosteriorDist enc W y) =
      ((∑ m : M, (W (enc m) y).toReal) -
        Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal)) /
        (Fintype.card M : ℝ) := by
  obtain ⟨m_star, hm_star⟩ :=
    exists_eq_mapSuccessProb (fun m : M ↦ (W (enc m) y).toReal)
  rw [mapSuccessProb_def] at hm_star
  have hsup :
      mapSuccessProb (channelPosteriorDist enc W y) =
        Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal) /
          ∑ m' : M, (W (enc m') y).toReal := by
    refine le_antisymm ?_ ?_
    · rw [mapSuccessProb_def, Finset.sup'_le_iff]
      intro m hm
      rw [channelPosteriorDist_apply]
      exact div_le_div_of_nonneg_right
        (Finset.le_sup' (fun m' : M ↦ (W (enc m') y).toReal) hm) hy.le
    · rw [← hm_star, ← channelPosteriorDist_apply]
      exact le_mapSuccessProb (channelPosteriorDist enc W y) m_star
  rw [channelMarginalProb_def, mapErrorProb_def, hsup]
  have hne : (∑ m' : M, (W (enc m') y).toReal) ≠ 0 := hy.ne'
  calc
    (∑ m : M, (W (enc m) y).toReal) / (Fintype.card M : ℝ) *
        (1 - Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal) /
          ∑ m' : M, (W (enc m') y).toReal)
      = ((∑ m : M, (W (enc m) y).toReal) *
          (1 - Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal) /
            ∑ m' : M, (W (enc m') y).toReal)) / (Fintype.card M : ℝ) :=
        (mul_div_right_comm _ _ _).symm
    _ = ((∑ m : M, (W (enc m) y).toReal) -
          Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal)) /
          (Fintype.card M : ℝ) := by
        congr 1
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hne]

/-- The channel-averaged posterior-sampling block error probability
$\Pr[M' \ne \mathbf{m}] = \sum_{y \in Y} p(y) (1 - \sum_{m \in M} p(m \mid y)^2)$ under a uniform
message prior on $M$. -/
def channelPosteriorSamplingErrorProb [Fintype M] [Fintype Y] (enc : M → X)
    (W : DiscreteChannel X Y) : ℝ :=
  ∑ y : Y, channelMarginalProb enc W y *
    @ite ℝ (∑ m' : M, (W (enc m') y).toReal = 0) (Classical.propDecidable _) 0
      (posteriorSamplingErrorProb (channelPosteriorDist enc W y))

/-- Definitional formula for `channelPosteriorSamplingErrorProb`. -/
theorem channelPosteriorSamplingErrorProb_def [Fintype M] [Fintype Y] (enc : M → X)
    (W : DiscreteChannel X Y) :
    channelPosteriorSamplingErrorProb enc W =
      ∑ y : Y, channelMarginalProb enc W y *
        @ite ℝ (∑ m' : M, (W (enc m') y).toReal = 0) (Classical.propDecidable _) 0
          (posteriorSamplingErrorProb (channelPosteriorDist enc W y)) :=
  by rfl

/-- Expressing `channelMapErrorProb enc W` as the output-marginal average of the pointwise MAP
error probabilities `mapErrorProb (channelPosteriorDist enc W y)`. -/
theorem channelMapErrorProb_eq_sum_channelMarginalProb_mul [Fintype M] [Nonempty M] [Fintype Y]
    (enc : M → X) (W : DiscreteChannel X Y) :
    channelMapErrorProb enc W =
      ∑ y : Y, channelMarginalProb enc W y *
        @ite ℝ (∑ m' : M, (W (enc m') y).toReal = 0) (Classical.propDecidable _) 0
          (mapErrorProb (channelPosteriorDist enc W y)) := by
  classical
  have hterm : ∀ y : Y,
      channelMarginalProb enc W y *
        (if ∑ m' : M, (W (enc m') y).toReal = 0 then 0
          else mapErrorProb (channelPosteriorDist enc W y)) =
      ((∑ m : M, (W (enc m) y).toReal) -
        Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal)) /
        (Fintype.card M : ℝ) := fun y ↦ by
    by_cases hy0 : ∑ m' : M, (W (enc m') y).toReal = 0
    · rw [ite_eq_left hy0, mul_zero]
      have hall0 : ∀ m : M, (W (enc m) y).toReal = 0 := fun m ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hy0 m
          (Finset.mem_univ m)
      have hsup0 :
          Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ (W (enc m) y).toReal) = 0 := by
        simp_rw [hall0]
        exact Finset.sup'_const Finset.univ_nonempty 0
      rw [hy0, hsup0, sub_self, zero_div]
    · rw [ite_eq_right hy0]
      have hy_pos : 0 < ∑ m' : M, (W (enc m') y).toReal :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Ne.symm hy0)
      exact channelMarginalProb_mul_mapErrorProb_channelPosteriorDist enc W hy_pos
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib]
  have htot : (∑ y : Y, ∑ m : M, (W (enc m) y).toReal) = Fintype.card M := by
    rw [Finset.sum_comm]
    simp [PMF.sum_toReal_eq_one]
  have hM : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  rw [htot, sub_div, div_self hM.ne', channelMapErrorProb_def]

/-- **Channel-averaged Lemma 1 (lower bound)**: under a uniform message prior on $M$, the optimal
MAP block error probability is at most the posterior-sampling block error probability:
$P_e^* \le \Pr[M' \ne \mathbf{m}]$. -/
theorem channelMapErrorProb_le_channelPosteriorSamplingErrorProb [Fintype M] [Nonempty M]
    [Fintype Y] (enc : M → X) (W : DiscreteChannel X Y) :
    channelMapErrorProb enc W ≤ channelPosteriorSamplingErrorProb enc W := by
  classical
  rw [channelMapErrorProb_eq_sum_channelMarginalProb_mul, channelPosteriorSamplingErrorProb_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy0 : ∑ m' : M, (W (enc m') y).toReal = 0
  · simp [hy0]
  · rw [ite_eq_right hy0, ite_eq_right hy0]
    have hy_pos : 0 < ∑ m' : M, (W (enc m') y).toReal :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Ne.symm hy0)
    exact mul_le_mul_of_nonneg_left
      (mapErrorProb_le_posteriorSamplingErrorProb (isProbDist_channelPosteriorDist hy_pos))
      (channelMarginalProb_nonneg enc W y)

/-- **Channel-averaged Lemma 1 (upper bound)**: under a uniform message prior on $M$, the
posterior-sampling block error probability is at most twice the optimal MAP block error probability:
$\Pr[M' \ne \mathbf{m}] \le 2 P_e^*$. -/
theorem channelPosteriorSamplingErrorProb_le_two_mul_channelMapErrorProb [Fintype M] [Nonempty M]
    [Fintype Y] (enc : M → X) (W : DiscreteChannel X Y) :
    channelPosteriorSamplingErrorProb enc W ≤ 2 * channelMapErrorProb enc W := by
  classical
  rw [channelMapErrorProb_eq_sum_channelMarginalProb_mul, channelPosteriorSamplingErrorProb_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy0 : ∑ m' : M, (W (enc m') y).toReal = 0
  · simp [hy0]
  · rw [ite_eq_right hy0, ite_eq_right hy0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (posteriorSamplingErrorProb_le_two_mul_mapErrorProb (channelPosteriorDist enc W y))
      (channelMarginalProb_nonneg enc W y)

/-- **Lemma 1 (Liu–Cuff–Verdú / Kudekar posterior-sampling error bounds)**: for any finite nonempty
message space $M$, finite output space $Y$, encoder $\mathrm{enc} : M \to X$, and discrete channel
$W : X \to \mathrm{PMF}\,Y$ under a uniform message prior,
$P_e^* \le \Pr[M' \ne \mathbf{m}] \le 2 P_e^*$. -/
theorem channelPosteriorSamplingErrorProb_bounds [Fintype M] [Nonempty M] [Fintype Y]
    (enc : M → X) (W : DiscreteChannel X Y) :
    channelMapErrorProb enc W ≤ channelPosteriorSamplingErrorProb enc W ∧
      channelPosteriorSamplingErrorProb enc W ≤ 2 * channelMapErrorProb enc W :=
  ⟨channelMapErrorProb_le_channelPosteriorSamplingErrorProb enc W,
    channelPosteriorSamplingErrorProb_le_two_mul_channelMapErrorProb enc W⟩

/-- **Lemma 1 specialized to an $n$-use discrete memoryless channel** (`main.tex` lines 161–165):
for any finite nonempty message space $M$, finite output alphabet $Y$, block encoder
$\mathrm{enc} : M \to (\mathrm{Fin}\,n \to X)$, and discrete memoryless channel
$W : X \to \mathrm{PMF}\,Y$,
$P_e^* \le \Pr[M' \ne \mathbf{m}] \le 2 P_e^*$. -/
theorem dmcPosteriorSamplingErrorProb_bounds [Fintype M] [Nonempty M] [Fintype Y] (n : ℕ)
    (enc : M → (Fin n → X)) (W : DiscreteChannel X Y) :
    channelMapErrorProb enc (dmcExtend n W) ≤
        channelPosteriorSamplingErrorProb enc (dmcExtend n W) ∧
      channelPosteriorSamplingErrorProb enc (dmcExtend n W) ≤
        2 * channelMapErrorProb enc (dmcExtend n W) :=
  channelPosteriorSamplingErrorProb_bounds enc (dmcExtend n W)

end ChannelPosteriorSampling

end Papers.arxiv_2505_00974
