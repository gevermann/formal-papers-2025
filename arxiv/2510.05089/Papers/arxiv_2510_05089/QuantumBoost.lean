module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amira Abbas, Yanlin Chen, Tuyen Nguyen,
   Ronald de Wolf, "QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak
   hypotheses", arXiv:2510.05089v1, https://arxiv.org/abs/2510.05089v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.Boosting.AdaBoost
public import Papers.arxiv_2510_05089.Bregman
public import Papers.arxiv_2510_05089.PACLearning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# QuantumBoost: Algorithm, Regret Bound, Empirical Error, and Projection Scaling

This module formalizes the core deterministic boosting analysis of Section 3 of `arXiv:2510.05089`:

- **Algorithm 1 (`alg:kale_smoothboost`, `main.tex:443-454`)** and **Algorithm 2 (`alg:lqb`,
  `main.tex:481-503`)**: recursive implicit measure updates (`implicitMeasure`, where `K = 1`
  recovers Kale's SmoothBoost and `K = ⌈1 / γ⌉₊` is lazy QuantumBoost).
- **Theorem 13 (`thm:regret_lqb`, `main.tex:528-568`)**: generalized regret bound for QuantumBoost.
- **Theorem 14 (`thm:error_bound`, `main.tex:572-620`)**: strict empirical error bound `< ε` in
  `T = ⌊4 log (1 / ε) / γ²⌋₊ + 1` iterations.
- **Universal scaling bound (`main.tex:666-672`)**: `exp (-3) ≤ (1 - γ)^K` and universal exact
  Bregman projection scaling bound `1 ≤ c_t ≤ 21` (`ρ = 20`) at every projection step.

Monadic execution (`quantumBoostPMF`), Corollary 15 (`cor:generror`), and Theorem 17
(`quantumBoost_runtime`) live in `Papers.«arxiv-2510.05089».QuantumBoostAnalysis`.

## Main definitions

- `lossVec`, `lossReal`, `innerDist`, `multUpdate`, `implicitMeasure`: `01`-loss vector
  `ℓ(x) = [h(x) = y]`, multiplicative update, and implicit `O(t)` measure evaluator.
- `projCount`, `ValidProjScales`, `qbInterval`, `qbPrecision`, `qbIterations`, `qbOutput`.

## Main results

- `innerDist_lossReal_eq_one_sub_weightedError`: bridge to `CslibFrontier`'s `weightedError`.
- `quantumBoost_regret_bound`: **Theorem 13 (`thm:regret_lqb`)**.
- `quantumBoost_empirical_error`: **Theorem 14 (`thm:error_bound`)**.
- `exp_neg_three_le_one_sub_pow_qbInterval`, `exists_bregmanProjection_scale_le_21`: universal
  checkpoint decay and exact Bregman projection scale bound `c ≤ 21`.
-/

public section

open Finset Real Cslib.MachineLearning.PACLearning Cslib.MachineLearning.Boosting
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_05089

/-! ### Loss Vectors, Multiplicative Updates, and Implicit Measures (Algorithms 1 & 2) -/

section AlgorithmDefs

/-- The `01`-loss vector `ℓ(x_i) = [h(x_i) = y_i]` (`eq:loss_def`, `main.tex:457-458`), which equals
`true` (loss `1`) on correctly classified training points so that they are down-weighted. -/
@[expose] def lossVec {α : Type*} {m : ℕ} (S : LabeledSample α Bool m) (h : α → Bool) :
    Fin m → Bool :=
  fun i => decide (h (S i).1 = (S i).2)

/-- Real-valued `{0, 1}` indicator of a Boolean loss vector. -/
@[expose] def lossReal {m : ℕ} (l : Fin m → Bool) : Fin m → ℝ :=
  fun i => if l i then 1 else 0

/-- Inner product `⟨D, f⟩ = ∑_i D_i f_i` on `Fin m`. -/
@[expose] def innerDist {m : ℕ} (D f : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, D i * f i

/-- Exact correspondence between QuantumBoost's `⟨D, ℓ⟩` and `CslibFrontier`'s
`Boosting.weightedError`: for any distribution `D`, `⟨D, ℓ⟩ = 1 - weightedError S D h`. -/
theorem innerDist_lossReal_eq_one_sub_weightedError {α : Type*} {m : ℕ}
    (S : LabeledSample α Bool m) {D : Fin m → ℝ} (hD : IsDistribution D) (h : α → Bool) :
    innerDist D (lossReal (lossVec S h)) = 1 - weightedError S D h := by
  have hsum : innerDist D (lossReal (lossVec S h)) + weightedError S D h = ∑ i : Fin m, D i := by
    simp only [innerDist, lossReal, lossVec, weightedError, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases heq : h (S i).1 = (S i).2 <;> simp [heq]
  linarith [hD.2]

/-- Single multiplicative-update step `N^{t+1}(i) = M^t(i) * (1 - γ)^{ℓ^t(i)}`
(`alg:kale_smoothboost`, `alg:lqb`). -/
@[expose] noncomputable def multUpdate {m : ℕ} (γ : ℝ) (M : Fin m → ℝ) (l : Fin m → Bool) :
    Fin m → ℝ :=
  fun i => M i * (1 - γ) ^ (if l i then (1 : ℕ) else 0)

/-- Linear form of the multiplicative update: `M(i) * (1 - γ)^{ℓ(i)} = M(i) * (1 - γ * ℓ(i))`. -/
theorem multUpdate_eq_mul_one_sub {m : ℕ} (γ : ℝ) (M : Fin m → ℝ) (l : Fin m → Bool) (i : Fin m) :
    multUpdate γ M l i = M i * (1 - γ * lossReal l i) := by
  simp only [multUpdate, lossReal]
  cases l i <;> simp

/-- Recursive implicit measure `M^{t+1}` (0-indexed: `t = 0` is `M^1 = const ε`, `t` is `M^{t+1}`).
Computing a single entry `implicitMeasure ε γ K losses scales t i` performs `O(t)` scalar
operations without materializing an `m`-dimensional vector. Setting `K = 1` gives Kale's
SmoothBoost (Algorithm 1, `alg:kale_smoothboost`), while `K = ⌈1 / γ⌉₊` gives lazy QuantumBoost
(Algorithm 2, `alg:lqb`). -/
@[expose] noncomputable def implicitMeasure {m : ℕ} (ε γ : ℝ) (K : ℕ)
    (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ) : ℕ → Fin m → ℝ
  | 0 => fun _ => ε
  | t + 1 =>
      let M := implicitMeasure ε γ K losses scales t
      let N := multUpdate γ M (losses t)
      if K ∣ (t + 1) then scaleClip (scales t) N else N

/-- Exact number of projection steps among iterations `t ∈ {0, ..., T - 1}` (1-based `t + 1`
divisible by `K`). -/
@[expose] def projCount (T K : ℕ) : ℕ :=
  ((Finset.range T).filter fun t => K ∣ (t + 1)).card

/-- For `K > 0`, `projCount T K = T / K` exactly. -/
theorem projCount_eq_div {T K : ℕ} (hK : 0 < K) : projCount T K = T / K := by
  induction T with
  | zero => simp [projCount]
  | succ T ih =>
    simp only [projCount] at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : K ∣ (T + 1)
    · rw [ite_eq_left hd, Finset.card_insert_of_notMem (by simp), ih]
      have hdiv : (T + 1) / K = T / K + 1 := by
        obtain ⟨q, hq⟩ := hd
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hq'
          · omega
          · exact hq'
        have h1 : (T + 1) / K = q := by rw [hq, Nat.mul_div_cancel_left q hK]
        have h2 : T = K * (q - 1) + (K - 1) := by
          have : K * (q - 1) + K = K * q := by
            rw [← Nat.mul_succ, show (q - 1).succ = q by omega]
          omega
        have h3 : T / K = q - 1 := by
          rw [h2, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega), add_zero]
        omega
      omega
    · rw [ite_eq_right hd, ih]
      have hdiv : (T + 1) / K = T / K := by
        have hmod : (T + 1) % K ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have h1 : T % K + 1 < K := by
          have hlt := Nat.mod_lt T hK
          by_contra hge
          push Not at hge
          have hTmod : T % K = K - 1 := by omega
          have hmod0 : (T + 1) % K = 0 := by
            rw [Nat.add_mod, hTmod]
            have : K - 1 + 1 % K = K ∨ K = 1 := by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with rfl | hK2
              · right; rfl
              · left; rw [Nat.mod_eq_of_lt hK2]; omega
            rcases this with h | rfl
            · rw [h, Nat.mod_self]
            · simp
          exact hmod hmod0
        have hT : T = K * (T / K) + T % K := (Nat.div_add_mod T K).symm
        have hT1 : T + 1 = K * (T / K) + (T % K + 1) := by omega
        rw [hT1, Nat.mul_add_div hK, Nat.div_eq_of_lt h1, add_zero]
      omega

/-- Validity predicate for the approximate-projection scaling constants `scales` in Algorithm 2:
at every projection step `K ∣ (t + 1)` (`t < T`), `scales t ≥ 1` and `scaleClip (scales t) N`
has density in `[ε, (1 + ζ) ε]`. -/
@[expose] def ValidProjScales {m : ℕ} (ε γ ζ : ℝ) (K T : ℕ)
    (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ) : Prop :=
  ∀ t < T, K ∣ (t + 1) →
    let N := multUpdate γ (implicitMeasure ε γ K losses scales t) (losses t)
    1 ≤ scales t ∧
      ε ≤ density (scaleClip (scales t) N) ∧
      density (scaleClip (scales t) N) ≤ (1 + ζ) * ε

/-- Projection interval `K = ⌈1 / γ⌉₊` of QuantumBoost (`alg:lqb`). -/
@[expose] noncomputable def qbInterval (γ : ℝ) : ℕ := ⌈1 / γ⌉₊

/-- Approximate-projection precision `ζ = γ / 4` of QuantumBoost (`alg:lqb`). -/
@[expose] noncomputable def qbPrecision (γ : ℝ) : ℝ := γ / 4

/-- Iteration count `T = ⌊4 log (1 / ε) / γ²⌋₊ + 1` of QuantumBoost (`thm:error_bound`). -/
@[expose] noncomputable def qbIterations (ε γ : ℝ) : ℕ := ⌊4 * Real.log (1 / ε) / γ ^ 2⌋₊ + 1

/-- Final unweighted majority hypothesis `H(x) = MAJ(h_1(x), ..., h_T(x))` of QuantumBoost. -/
@[expose] def qbOutput {α : Type*} {T : ℕ} (hs : Fin T → α → Bool) : α → Bool :=
  fun x => majVote T (fun t => hs t x)

/-- Multiplicative update preserves discrete measures when `0 ≤ γ ≤ 1`. -/
theorem multUpdate_isDiscreteMeasure {m : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {M : Fin m → ℝ} (hM : IsDiscreteMeasure M) (l : Fin m → Bool) :
    IsDiscreteMeasure (multUpdate γ M l) := fun i => by
  simp only [multUpdate]
  cases l i
  · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]
    exact hM i
  · simp only [↓reduceIte, pow_one]
    exact ⟨mul_nonneg (hM i).1 (by linarith), by nlinarith [(hM i).1, (hM i).2]⟩

/-- Multiplicative update never increases any entry when `γ ≥ 0` and `M ≥ 0`. -/
theorem multUpdate_le_self {m : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) {M : Fin m → ℝ} (hM : ∀ i, 0 ≤ M i)
    (l : Fin m → Bool) (i : Fin m) : multUpdate γ M l i ≤ M i := by
  simp only [multUpdate]
  cases l i
  · simp
  · simp only [↓reduceIte, pow_one]; nlinarith [hM i]

/-- Each multiplicative update shrinks every entry by at most a factor `1 - γ`. -/
theorem one_sub_mul_le_multUpdate {m : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) {M : Fin m → ℝ}
    (hM : ∀ i, 0 ≤ M i) (l : Fin m → Bool) (i : Fin m) : (1 - γ) * M i ≤ multUpdate γ M l i := by
  simp only [multUpdate]
  cases l i
  · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]; nlinarith [hM i]
  · simp only [↓reduceIte, pow_one, mul_comm, le_rfl]

/-- Base equation `M^1 = const ε` of `implicitMeasure`. -/
theorem implicitMeasure_zero {m : ℕ} (ε γ : ℝ) (K : ℕ)
    (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ) :
    implicitMeasure ε γ K losses scales 0 = fun _ => ε := rfl

/-- Step equation of `implicitMeasure` at iteration `t + 1`. -/
theorem implicitMeasure_succ {m : ℕ} (ε γ : ℝ) (K : ℕ)
    (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ) (t : ℕ) :
    implicitMeasure ε γ K losses scales (t + 1) =
      let N := multUpdate γ (implicitMeasure ε γ K losses scales t) (losses t)
      if K ∣ (t + 1) then scaleClip (scales t) N else N := rfl

/-- Positivity of QuantumBoost's projection precision `ζ = γ / 4`. -/
theorem qbPrecision_pos {γ : ℝ} (hγ : 0 < γ) : 0 < qbPrecision γ := by
  simp only [qbPrecision]; positivity

/-- Upper bound `ζ = γ / 4 < 1 / 2` for `γ < 1 / 2`. -/
theorem qbPrecision_lt_half {γ : ℝ} (hγ : γ < 1 / 2) : qbPrecision γ < 1 / 2 := by
  simp only [qbPrecision]; linarith

/-- Scaling identity `4 * qbPrecision γ = γ`. -/
theorem four_mul_qbPrecision (γ : ℝ) : 4 * qbPrecision γ = γ := by
  simp only [qbPrecision]; ring

/-- Division identity `a / qbPrecision γ = 4 * a / γ`. -/
theorem div_qbPrecision (a γ : ℝ) : a / qbPrecision γ = 4 * a / γ := by
  simp only [qbPrecision]; ring

/-- Explicit upper bound `qbIterations ε γ ≤ 4 * log (1 / ε) / γ² + 1`. -/
theorem qbIterations_le {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ0 : 0 < γ) :
    (qbIterations ε γ : ℝ) ≤ 4 * Real.log (1 / ε) / γ ^ 2 + 1 := by
  simp only [qbIterations, Nat.cast_add, Nat.cast_one]
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  linarith [Nat.floor_le (by positivity : 0 ≤ 4 * Real.log (1 / ε) / γ ^ 2)]

/-- Every entry of `implicitMeasure` is strictly positive and at most `1` for all `t ≤ T`. -/
theorem implicitMeasure_pos_and_le_one {m : ℕ} {ε γ ζ : ℝ} {K T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {losses : ℕ → Fin m → Bool} {scales : ℕ → ℝ}
    (hval : ValidProjScales ε γ ζ K T losses scales) :
    ∀ t ≤ T, ∀ i : Fin m,
      0 < implicitMeasure ε γ K losses scales t i ∧
        implicitMeasure ε γ K losses scales t i ≤ 1 := by
  intro t
  induction t with
  | zero =>
    intro _ i
    exact ⟨hε0, hε1⟩
  | succ t ih =>
    intro ht i
    have hprev := ih (Nat.le_of_succ_le ht) i
    have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
    have hNpos : 0 < multUpdate γ (implicitMeasure ε γ K losses scales t) (losses t) i := by
      simp only [multUpdate]
      cases losses t i
      · simpa using hprev.1
      · simpa using mul_pos hprev.1 h1m
    have hNle : multUpdate γ (implicitMeasure ε γ K losses scales t) (losses t) i ≤ 1 := by
      simp only [multUpdate]
      cases losses t i
      · simpa using hprev.2
      · simp only [↓reduceIte, pow_one]
        nlinarith [hprev.1, hprev.2]
    simp only [implicitMeasure]
    split_ifs with hd
    · have hc1 : 1 ≤ scales t := (hval t (Nat.lt_of_succ_le ht) hd).1
      exact ⟨lt_min zero_lt_one (mul_pos (lt_of_lt_of_le zero_lt_one hc1) hNpos), min_le_left _ _⟩
    · exact ⟨hNpos, hNle⟩

theorem implicitMeasure_isDiscreteMeasure {m : ℕ} {ε γ ζ : ℝ} {K T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {losses : ℕ → Fin m → Bool} {scales : ℕ → ℝ}
    (hval : ValidProjScales ε γ ζ K T losses scales) {t : ℕ} (ht : t ≤ T) :
    IsDiscreteMeasure (implicitMeasure ε γ K losses scales t) := fun i =>
  ⟨(implicitMeasure_pos_and_le_one hε0 hε1 hγ0 hγ1 hval t ht i).1.le,
    (implicitMeasure_pos_and_le_one hε0 hε1 hγ0 hγ1 hval t ht i).2⟩

/-- Pointwise and density upper bound `density M^t ≤ (1 + ζ) ε` for all `t ≤ T`. -/
theorem implicitMeasure_density_le {m : ℕ} (hm : 0 < m) {ε γ ζ : ℝ} {K T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hζ : 0 ≤ ζ)
    {losses : ℕ → Fin m → Bool} {scales : ℕ → ℝ}
    (hval : ValidProjScales ε γ ζ K T losses scales) :
    ∀ t ≤ T, density (implicitMeasure ε γ K losses scales t) ≤ (1 + ζ) * ε := by
  intro t
  induction t with
  | zero =>
    intro _
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hdens : density (implicitMeasure ε γ K losses scales 0) = ε := by
      rw [implicitMeasure_zero, density_const]
    rw [hdens]; nlinarith
  | succ t ih =>
    intro ht
    have hprev := ih (Nat.le_of_succ_le ht)
    simp only [implicitMeasure]
    split_ifs with hd
    · exact (hval t (Nat.lt_of_succ_le ht) hd).2.2
    · have hpt : ∀ i : Fin m,
          multUpdate γ (implicitMeasure ε γ K losses scales t) (losses t) i ≤
            implicitMeasure ε γ K losses scales t i := fun i => by
        have hpos := (implicitMeasure_pos_and_le_one hε0 hε1 hγ0 hγ1 hval t
          (Nat.le_of_succ_le ht) i).1
        simp only [multUpdate]
        cases losses t i
        · simp
        · simp only [↓reduceIte, pow_one]; nlinarith
      have hdens_le : density (multUpdate γ (implicitMeasure ε γ K losses scales t) (losses t)) ≤
          density (implicitMeasure ε γ K losses scales t) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hpt i) (Nat.cast_nonneg _)
      exact hdens_le.trans hprev

/-- Pointwise decay from the last projection checkpoint `t₀ = t - t % K`: for every `t ≤ T`,
there is a checkpoint `t₀ ≤ t` (`t₀ = t - t % K`) with `IsHighDensity ε (M^{t₀})` such that
`M^t i ≥ (1 - γ) ^ (t % K) * M^{t₀} i` for EVERY `i : Fin m`. -/
theorem implicitMeasure_pointwise_ge_checkpoint {m : ℕ} (hm : 0 < m) {ε γ ζ : ℝ} {K T : ℕ}
    (hK : 0 < K) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {losses : ℕ → Fin m → Bool} {scales : ℕ → ℝ}
    (hval : ValidProjScales ε γ ζ K T losses scales) :
    ∀ t ≤ T,
      IsHighDensity ε (implicitMeasure ε γ K losses scales (t - t % K)) ∧
      ∀ i : Fin m,
        (1 - γ) ^ (t % K) * implicitMeasure ε γ K losses scales (t - t % K) i ≤
          implicitMeasure ε γ K losses scales t i := by
  have h1m : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1.le
  intro t
  induction t with
  | zero =>
    intro _
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hdens : density (implicitMeasure ε γ K losses scales 0) = ε := by
      rw [implicitMeasure_zero, density_const]
    refine ⟨⟨implicitMeasure_isDiscreteMeasure hε0 hε1 hγ0 hγ1 hval (Nat.zero_le T), hdens.ge⟩,
      fun i => by simp⟩
  | succ t ih =>
    intro ht
    by_cases hd : K ∣ (t + 1)
    · have hmod0 : (t + 1) % K = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hmod0, Nat.sub_zero, pow_zero, one_mul]
      have hhd : IsHighDensity ε (implicitMeasure ε γ K losses scales (t + 1)) := by
        refine ⟨implicitMeasure_isDiscreteMeasure hε0 hε1 hγ0 hγ1 hval ht, ?_⟩
        simp only [implicitMeasure, hd, ↓reduceIte]
        exact (hval t (Nat.lt_of_succ_le ht) hd).2.1
      exact ⟨hhd, fun _ => le_rfl⟩
    · have hmod_eq : (t + 1) % K = t % K + 1 := by
        have hlt := Nat.mod_lt t hK
        have hne : (t + 1) % K ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have hlt2 : t % K + 1 < K := by
          by_contra hge
          push Not at hge
          have heq : t % K = K - 1 := by omega
          have h0 : (t + 1) % K = 0 := by
            rw [Nat.add_mod, heq]
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with rfl | hK2
            · simp
            · rw [Nat.mod_eq_of_lt hK2, show K - 1 + 1 = K by omega, Nat.mod_self]
          exact hne h0
        have h1 : t = K * (t / K) + t % K := (Nat.div_add_mod t K).symm
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
      have hsub_eq : (t + 1) - (t + 1) % K = t - t % K := by
        rw [hmod_eq]; omega
      obtain ⟨hhd, hpt⟩ := ih (Nat.le_of_succ_le ht)
      rw [hsub_eq, hmod_eq]
      refine ⟨hhd, fun i => ?_⟩
      simp only [implicitMeasure, hd, ↓reduceIte, multUpdate]
      have hM0 : 0 ≤ implicitMeasure ε γ K losses scales t i :=
        (implicitMeasure_pos_and_le_one hε0 hε1 hγ0 hγ1 hval t (Nat.le_of_succ_le ht) i).1.le
      have hstep : (1 - γ) * implicitMeasure ε γ K losses scales t i ≤
          implicitMeasure ε γ K losses scales t i * (1 - γ) ^ (if losses t i then 1 else 0) := by
        cases losses t i
        · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]; nlinarith
        · simp only [↓reduceIte, pow_one, mul_comm, le_rfl]
      calc (1 - γ) ^ (t % K + 1) * implicitMeasure ε γ K losses scales (t - t % K) i
          = (1 - γ) * ((1 - γ) ^ (t % K) * implicitMeasure ε γ K losses scales (t - t % K) i) := by
            rw [pow_succ']; ring
        _ ≤ (1 - γ) * implicitMeasure ε γ K losses scales t i :=
            mul_le_mul_of_nonneg_left (hpt i) h1m
        _ ≤ implicitMeasure ε γ K losses scales t i *
              (1 - γ) ^ (if losses t i then 1 else 0) := hstep

end AlgorithmDefs

/-! ### Generalized Regret Bound (Theorem 13, `thm:regret_lqb`) -/

section RegretBound

/-- Elementary log bound `-log (1 - γ) ≤ γ * (1 + γ)` for `γ ∈ [0, 1/2]` (`main.tex:548`). -/
private theorem neg_log_one_sub_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) :
    -Real.log (1 - γ) ≤ γ * (1 + γ) := by
  have h1m : 0 < 1 - γ := by linarith
  have h1 : 1 / (1 - γ) ≤ 1 + γ + 2 * γ ^ 2 := by
    rw [div_le_iff₀ h1m]; nlinarith [sq_nonneg γ]
  -- Even tighter: `(1 - γ) * exp (γ * (1 + γ)) ≥ (1 - γ) * (1 + γ + γ² + γ²/2) ≥ 1`!
  have hexp : 1 + γ * (1 + γ) + (γ * (1 + γ)) ^ 2 / 2 ≤ Real.exp (γ * (1 + γ)) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ γ * (1 + γ)) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h
    linarith
  have hprod : 1 ≤ (1 - γ) * Real.exp (γ * (1 + γ)) := by
    have hpoly : 1 ≤ (1 - γ) * (1 + γ * (1 + γ) + (γ * (1 + γ)) ^ 2 / 2) := by
      have hid : (1 - γ) * (1 + γ * (1 + γ) + (γ * (1 + γ)) ^ 2 / 2) - 1 =
          γ ^ 2 * (1 / 2 - γ / 2 - γ ^ 2 / 2 - γ ^ 3 / 2) := by ring
      have hfac : 0 ≤ 1 / 2 - γ / 2 - γ ^ 2 / 2 - γ ^ 3 / 2 := by nlinarith
      nlinarith [sq_nonneg γ]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp h1m.le)
  have hlog := Real.log_le_log zero_lt_one hprod
  rw [Real.log_one, Real.log_mul h1m.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

/-- Single multiplicative-update potential bound (`eq:upderrorUP`, `main.tex:540-551`):
for any distribution `D`, strictly positive measure `M`, Boolean loss `l`, and `γ ∈ (0, 1/2]`,
`RE(D || D̂) - RE(D || D_M) ≤ γ * ((1 + γ) ⟨D, l⟩ - ⟨D_M, l⟩)`. -/
theorem potential_update_step {m : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    {D M : Fin m → ℝ} (hD : IsDistribution D) (hMpos : ∀ i, 0 < M i) (l : Fin m → Bool) :
    let N := multUpdate γ M l
    relEntropy D (inducedDist N) - relEntropy D (inducedDist M) ≤
      γ * ((1 + γ) * innerDist D (lossReal l) - innerDist (inducedDist M) (lossReal l)) := by
  intro N
  have h1m : 0 < 1 - γ := by linarith
  have hNpos : ∀ i, 0 < N i := fun i => by
    simp only [N, multUpdate]
    cases l i
    · simpa using hMpos i
    · simpa using mul_pos (hMpos i) h1m
  have hm_nonempty : Nonempty (Fin m) := by
    by_contra hne
    have hm0 : m = 0 := by
      by_contra h
      exact hne ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
    subst hm0
    have hsum := hD.2
    simp at hsum
  have hwM : 0 < weight M := Finset.sum_pos (fun i _ => hMpos i) Finset.univ_nonempty
  have hwN : 0 < weight N := Finset.sum_pos (fun i _ => hNpos i) Finset.univ_nonempty
  set Z : ℝ := 1 - γ * innerDist (inducedDist M) (lossReal l)
  have hZ_eq : weight N / weight M = Z := by
    rw [div_eq_iff hwM.ne']
    have h1 : weight N = weight M - γ * ∑ i : Fin m, M i * lossReal l i := by
      simp only [weight, N]
      simp_rw [multUpdate_eq_mul_one_sub]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : weight M * innerDist (inducedDist M) (lossReal l) = ∑ i : Fin m, M i * lossReal l i :=
      weight_mul_sum_inducedDist hwM.ne'
    simp only [Z]
    linear_combination h1 + γ * h2
  have hZpos : 0 < Z := hZ_eq ▸ div_pos hwN hwM
  have hdiff : relEntropy D (inducedDist N) - relEntropy D (inducedDist M) =
      Real.log Z - innerDist D (lossReal l) * Real.log (1 - γ) := by
    rw [relEntropy_sub_relEntropy]
    have hterm : ∀ i : Fin m,
        D i * Real.log (D i / inducedDist N i) - D i * Real.log (D i / inducedDist M i) =
        D i * Real.log Z - D i * lossReal l i * Real.log (1 - γ) := fun i => by
      rcases eq_or_lt_of_le (hD.1 i) with hDi0 | hDi_pos
      · simp [← hDi0]
      · have hdM : 0 < inducedDist M i := div_pos (hMpos i) hwM
        have hdN : 0 < inducedDist N i := div_pos (hNpos i) hwN
        have hrat : inducedDist M i / inducedDist N i =
            Z / (1 - γ) ^ (if l i then (1 : ℕ) else 0) := by
          rw [inducedDist_div_inducedDist, hZ_eq]
          simp only [N, multUpdate]
          have hpow_ne : (1 - γ) ^ (if l i then (1 : ℕ) else 0) ≠ 0 := pow_ne_zero _ h1m.ne'
          field_simp [(hMpos i).ne', hpow_ne]
        have hlog : Real.log (D i / inducedDist N i) - Real.log (D i / inducedDist M i) =
            Real.log Z - lossReal l i * Real.log (1 - γ) := by
          rw [Real.log_div hDi_pos.ne' hdN.ne', Real.log_div hDi_pos.ne' hdM.ne']
          have hsub : Real.log (D i) - Real.log (inducedDist N i) -
              (Real.log (D i) - Real.log (inducedDist M i)) =
              Real.log (inducedDist M i / inducedDist N i) := by
            rw [Real.log_div hdM.ne' hdN.ne']; ring
          rw [hsub, hrat, Real.log_div hZpos.ne' (pow_ne_zero _ h1m.ne'), Real.log_pow]
          cases hli : l i <;> simp [hli, lossReal]
        calc D i * Real.log (D i / inducedDist N i) - D i * Real.log (D i / inducedDist M i)
            = D i * (Real.log (D i / inducedDist N i) - Real.log (D i / inducedDist M i)) := by
              ring
          _ = D i * (Real.log Z - lossReal l i * Real.log (1 - γ)) := by rw [hlog]
          _ = D i * Real.log Z - D i * lossReal l i * Real.log (1 - γ) := by ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hD.2, one_mul, ← Finset.sum_mul, innerDist]
  rw [hdiff]
  have hlogZ : Real.log Z ≤ -(γ * innerDist (inducedDist M) (lossReal l)) := by
    have h := Real.log_le_sub_one_of_pos hZpos
    simp only [Z] at h
    linarith
  have hinner_nonneg : 0 ≤ innerDist D (lossReal l) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (hD.1 i) (by simp only [lossReal]; split_ifs <;> norm_num)
  have hlog1m := neg_log_one_sub_le hγ0 hγ1
  have hmul := mul_le_mul_of_nonneg_left hlog1m hinner_nonneg
  nlinarith

/-- **Theorem 13 (`thm:regret_lqb`, `main.tex:528-568`)**: Generalized Regret Bound.
For every `γ ∈ (0, 1/2)`, `ε ∈ (0, 1)`, `ζ ≥ 0`, `K > 0`, `T`, every sequence of Boolean loss
vectors `losses` and valid approximate-projection scales `scales`, and every `ε`-smooth
distribution `D ∈ P_ε`:
`∑_{t < T} ⟨D^t, ℓ^t⟩ ≤ (1 + γ) ∑_{t < T} ⟨D, ℓ^t⟩ + R ζ / γ + RE(D || D^1) / γ`
where `R = projCount T K = T / K` is the exact number of approximate Bregman projections
performed (and hence the bound also holds with `⌈T / K⌉`). -/
theorem quantumBoost_regret_bound {m : ℕ} (hm : 0 < m) {ε γ ζ : ℝ} {K T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hζ : 0 ≤ ζ)
    (losses : ℕ → Fin m → Bool) (scales : ℕ → ℝ)
    (hval : ValidProjScales ε γ ζ K T losses scales)
    {D : Fin m → ℝ} (hD : IsSmooth ε D) :
    let M := implicitMeasure ε γ K losses scales
    let R := projCount T K
    ∑ t : Fin T, innerDist (inducedDist (M t)) (lossReal (losses t)) ≤
      (1 + γ) * (∑ t : Fin T, innerDist D (lossReal (losses t))) +
        (R : ℝ) * ζ / γ + relEntropy D (inducedDist (M 0)) / γ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  intro M R
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hγ_lt1 : γ < 1 := by linarith
  -- Associate the weight-`ε m` measure `M_D(i) = ε * m * D(i)` to `D ∈ P_ε`.
  let M_D : Fin m → ℝ := fun i => ε * (m : ℝ) * D i
  have hMD_disc : IsDiscreteMeasure M_D := fun i => by
    refine ⟨mul_nonneg (mul_nonneg hε0.le hm0.le) (hD.1.1 i), ?_⟩
    have hle := hD.2 i
    simp only [Fintype.card_fin] at hle
    have h1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hε0.le hm0.le)
    have h2 : ε * (m : ℝ) * (1 / (ε * (m : ℝ))) = 1 := by field_simp [hε0.ne', hm0.ne']
    linarith
  have hMD_w : weight M_D = ε * (Fintype.card (Fin m) : ℝ) := by
    simp only [weight, M_D, ← Finset.mul_sum, hD.1.2, mul_one, Fintype.card_fin]
  have hMD_dist : inducedDist M_D = D :=
    inducedDist_smul_eq (mul_ne_zero hε0.ne' hm0.ne') hD.1.2
  -- Bound the potential change `RE(D || D^{t+1}) - RE(D || D^t)` at each step `t < T`.
  have hstep : ∀ t : Fin T,
      relEntropy D (inducedDist (M (t.val + 1))) - relEntropy D (inducedDist (M t.val)) ≤
        γ * ((1 + γ) * innerDist D (lossReal (losses t.val)) -
          innerDist (inducedDist (M t.val)) (lossReal (losses t.val))) +
          if K ∣ (t.val + 1) then ζ else 0 := fun t => by
    have hMt_pos : ∀ i, 0 < M t.val i := fun i =>
      (implicitMeasure_pos_and_le_one hε0 hε1 hγ0.le hγ_lt1 hval t.val t.isLt.le i).1
    set N := multUpdate γ (M t.val) (losses t.val)
    have hupd := potential_update_step hγ0.le hγ1 hD.1 hMt_pos (losses t.val)
    have hproj_step :
        relEntropy D (inducedDist (M (t.val + 1))) - relEntropy D (inducedDist N) ≤
          if K ∣ (t.val + 1) then ζ else 0 := by
      by_cases hd : K ∣ (t.val + 1)
      · simp only [hd, ↓reduceIte]
        have hMnext : M (t.val + 1) = scaleClip (scales t.val) N := by
          simp only [M, implicitMeasure, hd, ↓reduceIte, N]
        rw [hMnext]
        have hNpos : ∀ i, 0 < N i := fun i => by
          simp only [N, multUpdate]
          cases losses t.val i
          · simpa using hMt_pos i
          · simpa using mul_pos (hMt_pos i) (by linarith)
        have hNle1 : ∀ i, N i ≤ 1 := fun i => by
          have hle :=
            (implicitMeasure_pos_and_le_one hε0 hε1 hγ0.le hγ_lt1 hval t.val t.isLt.le i).2
          simp only [N, multUpdate]
          cases losses t.val i
          · simpa using hle
          · simp only [↓reduceIte, pow_one]; nlinarith [hMt_pos i]
        have hNdisc : IsDiscreteMeasure N := fun i => ⟨(hNpos i).le, hNle1 i⟩
        have hwN : 0 < weight N := Finset.sum_pos (fun i _ => hNpos i) Finset.univ_nonempty
        have hsupp : ε * (Fintype.card (Fin m) : ℝ) ≤ (supportCard N : ℝ) := by
          have h1 : weight (fun _ : Fin m => (1 : ℝ)) ≤ (supportCard N : ℝ) :=
            weight_le_supportCard (fun _ => ⟨zero_le_one, le_rfl⟩)
              (fun i hi => absurd hi (not_le.mpr (hNpos i)))
          have hw1 : weight (fun _ : Fin m => (1 : ℝ)) = (Fintype.card (Fin m) : ℝ) := by
            simp [weight]
          rw [hw1] at h1
          have hcard_pos : (0 : ℝ) < Fintype.card (Fin m) := Nat.cast_pos.mpr Fintype.card_pos
          nlinarith
        obtain ⟨Mstar, hproj, -⟩ := existsUnique_bregmanProjection hε0 hNdisc hsupp
        obtain ⟨hc1, hlo, hhi⟩ := hval t.val t.isLt hd
        have hre := (re_approx_of_scaleClip hε0 hζ hc1 hMD_disc hMD_w hNdisc hwN hsupp hproj
          hlo hhi (fun i h0 => absurd h0 (hNpos i).ne')).2
        rwa [hMD_dist] at hre
      · simp only [hd, ↓reduceIte]
        have hMnext : M (t.val + 1) = N := by
          simp only [M, implicitMeasure, hd, ↓reduceIte, N]
        rw [hMnext, sub_self]
    linarith
  -- Telescope over `t = 0, ..., T - 1`.
  have htelesc : ∑ t : Fin T, (relEntropy D (inducedDist (M (t.val + 1))) -
        relEntropy D (inducedDist (M t.val))) =
      relEntropy D (inducedDist (M T)) - relEntropy D (inducedDist (M 0)) := by
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      relEntropy D (inducedDist (M (t + 1))) - relEntropy D (inducedDist (M t)))]
    exact Finset.sum_range_sub (fun t => relEntropy D (inducedDist (M t))) T
  have hsum_step : relEntropy D (inducedDist (M T)) - relEntropy D (inducedDist (M 0)) ≤
      γ * ((1 + γ) * (∑ t : Fin T, innerDist D (lossReal (losses t.val))) -
        ∑ t : Fin T, innerDist (inducedDist (M t.val)) (lossReal (losses t.val))) +
        (R : ℝ) * ζ := by
    rw [← htelesc]
    calc ∑ t : Fin T, (relEntropy D (inducedDist (M (t.val + 1))) -
            relEntropy D (inducedDist (M t.val)))
        ≤ ∑ t : Fin T, (γ * ((1 + γ) * innerDist D (lossReal (losses t.val)) -
            innerDist (inducedDist (M t.val)) (lossReal (losses t.val))) +
            if K ∣ (t.val + 1) then ζ else 0) :=
          Finset.sum_le_sum fun t _ => hstep t
      _ = γ * ((1 + γ) * (∑ t : Fin T, innerDist D (lossReal (losses t.val))) -
            ∑ t : Fin T, innerDist (inducedDist (M t.val)) (lossReal (losses t.val))) +
            ∑ t : Fin T, (if K ∣ (t.val + 1) then ζ else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = γ * ((1 + γ) * (∑ t : Fin T, innerDist D (lossReal (losses t.val))) -
            ∑ t : Fin T, innerDist (inducedDist (M t.val)) (lossReal (losses t.val))) +
            (R : ℝ) * ζ := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun t => if K ∣ (t + 1) then ζ else 0),
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rfl
  -- Non-negativity of `Ψ^{T+1}(D) = RE(D || D^{T+1})`.
  have hMT_pos : ∀ i, 0 < M T i := fun i =>
    (implicitMeasure_pos_and_le_one hε0 hε1 hγ0.le hγ_lt1 hval T le_rfl i).1
  have hwMT : 0 < weight (M T) := Finset.sum_pos (fun i _ => hMT_pos i) Finset.univ_nonempty
  have hre_nonneg : 0 ≤ relEntropy D (inducedDist (M T)) :=
    relEntropy_nonneg hD.1 (inducedDist_isDistribution (fun i => (hMT_pos i).le) hwMT)
      (fun i h0 => absurd h0 (div_pos (hMT_pos i) hwMT).ne')
  have hmul_le : γ * (∑ t : Fin T, innerDist (inducedDist (M t.val)) (lossReal (losses t.val))) ≤
      γ * ((1 + γ) * (∑ t : Fin T, innerDist D (lossReal (losses t.val)))) +
        (R : ℝ) * ζ + relEntropy D (inducedDist (M 0)) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul_le hγ0.le
  rw [mul_div_cancel_left₀ _ hγ0.ne', add_div, add_div, mul_div_cancel_left₀ _ hγ0.ne'] at hdiv
  exact hdiv

end RegretBound

/-! ### Empirical Error Bound (Theorem 14, `thm:error_bound`) -/

section EmpiricalError

/-- **Theorem 14 (`thm:error_bound`, `main.tex:572-620`)**:
With `K = ⌈1 / γ⌉₊`, `ζ = γ / 4`, and `T = ⌊4 log (1 / ε) / γ²⌋₊ + 1` iterations, if every
hypothesis `h_t` achieves `γ`-weak-learner accuracy `⟨D^t, ℓ^t⟩ ≥ 1 / 2 + γ` and the approximate
projections satisfy `ValidProjScales`, then the final majority hypothesis `H = qbOutput hs` has
strict empirical error `< ε`:
`(empiricalMiscount (qbOutput hs) S : ℝ) / m < ε`. -/
theorem quantumBoost_empirical_error {α : Type*} {m : ℕ} (hm : 0 < m)
    {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (S : LabeledSample α Bool m)
    (hs : Fin (qbIterations ε γ) → α → Bool)
    (scales : ℕ → ℝ)
    (hval : ValidProjScales ε γ (qbPrecision γ) (qbInterval γ) (qbIterations ε γ)
      (fun t => if ht : t < qbIterations ε γ then lossVec S (hs ⟨t, ht⟩) else fun _ => false)
      scales)
    (hweak : ∀ t : Fin (qbIterations ε γ),
      (1 / 2 : ℝ) + γ ≤
        innerDist
          (inducedDist (implicitMeasure ε γ (qbInterval γ)
            (fun r => if hr : r < qbIterations ε γ then lossVec S (hs ⟨r, hr⟩) else fun _ => false)
            scales t.val))
          (lossReal (lossVec S (hs t)))) :
    (empiricalMiscount (qbOutput hs) S : ℝ) / (m : ℝ) < ε := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let K := qbInterval γ
  let ζ := qbPrecision γ
  let T := qbIterations ε γ
  let losses : ℕ → Fin m → Bool :=
    fun r => if hr : r < T then lossVec S (hs ⟨r, hr⟩) else fun _ => false
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hTpos : 0 < T := Nat.succ_pos _
  have hζ0 : 0 ≤ ζ := by simp only [ζ, qbPrecision]; positivity
  by_contra hge
  push Not at hge
  set E : Finset (Fin m) := Finset.univ.filter fun i => qbOutput hs (S i).1 ≠ (S i).2
  have hEcard_eq : E.card = empiricalMiscount (qbOutput hs) S := rfl
  have hE_ge : ε * (m : ℝ) ≤ (E.card : ℝ) := by
    rw [hEcard_eq]; exact (le_div_iff₀ hm0).mp hge
  have hE_pos : (0 : ℝ) < E.card := lt_of_lt_of_le (mul_pos hε0 hm0) hE_ge
  -- Uniform distribution `D_E` over misclassified indices `E`.
  let D_E : Fin m → ℝ := fun i => if i ∈ E then (E.card : ℝ)⁻¹ else 0
  have hDE_dist : IsDistribution D_E := by
    refine ⟨fun i => by simp only [D_E]; split_ifs <;> positivity, ?_⟩
    simp only [D_E, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hE_pos.ne'
  have hDE_smooth : IsSmooth ε D_E := by
    refine ⟨hDE_dist, fun i => ?_⟩
    simp only [D_E, Fintype.card_fin]
    split_ifs
    · rw [one_div]; exact inv_anti₀ (mul_pos hε0 hm0) hE_ge
    · positivity
  -- Apply Theorem 13 (`quantumBoost_regret_bound`) to `D_E`.
  have hreg := quantumBoost_regret_bound hm hε0 hε1.le hγ0 hγ1 hζ0 losses scales hval
    hDE_smooth
  -- Lower bound on LHS from weak-learner edge `1 / 2 + γ`.
  have hlhs : (T : ℝ) * (1 / 2 + γ) ≤
      ∑ t : Fin T, innerDist (inducedDist (implicitMeasure ε γ K losses scales t.val))
        (lossReal (losses t.val)) := by
    calc (T : ℝ) * (1 / 2 + γ) = ∑ _t : Fin T, (1 / 2 + γ : ℝ) := by simp; ring
      _ ≤ ∑ t : Fin T, innerDist (inducedDist (implicitMeasure ε γ K losses scales t.val))
            (lossReal (losses t.val)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hloss_eq : losses t.val = lossVec S (hs t) := by
            simp only [losses, t.isLt, ↓reduceDIte, Fin.eta]
          rw [hloss_eq]
          exact hweak t
  -- Upper bound `∑_t ⟨D_E, ℓ^t⟩ ≤ T / 2` since every `i ∈ E` is misclassified by `majVote`.
  have hrhs_loss : ∑ t : Fin T, innerDist D_E (lossReal (losses t.val)) ≤ (T : ℝ) / 2 := by
    simp only [innerDist]
    rw [Finset.sum_comm]
    have hpt : ∀ i : Fin m, ∑ t : Fin T, D_E i * lossReal (losses t.val) i ≤
        D_E i * ((T : ℝ) / 2) := fun i => by
      rw [← Finset.mul_sum]
      by_cases hi : i ∈ E
      · have hne : majVote T (fun t => hs t (S i).1) ≠ (S i).2 := (Finset.mem_filter.mp hi).2
        have hcard := card_agree_le_half_of_majVote_ne hne
        have hsum_eq : ∑ t : Fin T, lossReal (losses t.val) i =
            ((Finset.univ.filter fun t : Fin T => hs t (S i).1 = (S i).2).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hloss_eq : losses t.val = lossVec S (hs t) := by
            simp only [losses, t.isLt, ↓reduceDIte, Fin.eta]
          rw [hloss_eq]
          simp only [lossReal, lossVec]
          by_cases h : hs t (S i).1 = (S i).2 <;> simp [h]
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left hcard (hDE_dist.1 i)
      · simp [D_E, hi]
    calc ∑ i : Fin m, ∑ t : Fin T, D_E i * lossReal (losses t.val) i
        ≤ ∑ i : Fin m, D_E i * ((T : ℝ) / 2) := Finset.sum_le_sum fun i _ => hpt i
      _ = (T : ℝ) / 2 := by rw [← Finset.sum_mul, hDE_dist.2, one_mul]
  -- Bound `R * ζ ≤ T * γ² / 4`.
  have hRζ : (projCount T K : ℝ) * ζ ≤ (T : ℝ) * γ ^ 2 / 4 := by
    rw [projCount_eq_div hKpos]
    have hdiv_le : ((T / K : ℕ) : ℝ) ≤ (T : ℝ) / K := by
      have h := Nat.div_mul_le_self T K
      have hR : ((T / K : ℕ) : ℝ) * K ≤ (T : ℝ) := by exact_mod_cast h
      exact (le_div_iff₀ hK0).mpr hR
    have hK_ge : 1 / γ ≤ (K : ℝ) := Nat.le_ceil _
    have hinvK : (T : ℝ) / K ≤ (T : ℝ) * γ := by
      rw [div_le_iff₀ hK0]
      have h1 : 1 ≤ γ * (K : ℝ) := by
        have := mul_le_mul_of_nonneg_left hK_ge hγ0.le
        rwa [mul_one_div_cancel hγ0.ne'] at this
      nlinarith
    simp only [ζ, qbPrecision]
    nlinarith [hdiv_le.trans hinvK]
  -- Bound `RE(D_E || D^1) ≤ log (1 / ε)`.
  have hre0 : relEntropy D_E (inducedDist (implicitMeasure ε γ K losses scales 0)) ≤
      Real.log (1 / ε) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hd0 : inducedDist (implicitMeasure ε γ K losses scales 0) =
        fun _ : Fin m => (Fintype.card (Fin m) : ℝ)⁻¹ :=
      funext fun i => by rw [implicitMeasure_zero, inducedDist_const hε0.ne' i]
    have hre_eq : relEntropy D_E (inducedDist (implicitMeasure ε γ K losses scales 0)) =
        Real.log ((m : ℝ) / (E.card : ℝ)) := by
      rw [hd0]
      simpa only [D_E, Fintype.card_fin] using
        relEntropy_uniform_subset (Finset.card_pos.mp (Nat.cast_pos.mp hE_pos))
    rw [hre_eq]
    refine Real.log_le_log (div_pos hm0 hE_pos) ?_
    rw [div_le_div_iff₀ hE_pos hε0, one_mul]
    linarith
  -- Combine bounds to get `T * γ² / 4 ≤ log (1 / ε)`, contradicting `T = ⌊4 log (1/ε)/γ²⌋₊ + 1`.
  have hT_le : (T : ℝ) * γ ^ 2 / 4 ≤ Real.log (1 / ε) := by
    have h1 : (T : ℝ) * (1 / 2 + γ) ≤
        (1 + γ) * ((T : ℝ) / 2) + ((T : ℝ) * γ ^ 2 / 4) / γ + Real.log (1 / ε) / γ := by
      have hsub1 : (1 + γ) * (∑ t : Fin T, innerDist D_E (lossReal (losses t.val))) ≤
          (1 + γ) * ((T : ℝ) / 2) := mul_le_mul_of_nonneg_left hrhs_loss (by linarith)
      have hsub2 : (projCount T K : ℝ) * ζ / γ ≤ ((T : ℝ) * γ ^ 2 / 4) / γ :=
        div_le_div_of_nonneg_right hRζ hγ0.le
      have hsub3 : relEntropy D_E (inducedDist (implicitMeasure ε γ K losses scales 0)) / γ ≤
          Real.log (1 / ε) / γ := div_le_div_of_nonneg_right hre0 hγ0.le
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hγ0.le
    rw [add_mul, add_mul, div_mul_cancel₀ _ hγ0.ne', div_mul_cancel₀ _ hγ0.ne'] at hmul
    nlinarith
  have hT_gt : 4 * Real.log (1 / ε) / γ ^ 2 < (T : ℝ) := by
    simp only [T, qbIterations, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hmul_gt : 4 * Real.log (1 / ε) < (T : ℝ) * γ ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hγ0)).mp hT_gt
  linarith

end EmpiricalError

/-! ### Universal Projection Scaling Bound (`main.tex:666-672`) -/

section ProjectionScalingBound

/-- Exponential decay bound `(1 - γ) ^ ⌈1 / γ⌉₊ ≥ exp (-3)` for `γ ∈ (0, 1/2)`. -/
theorem exp_neg_three_le_one_sub_pow_qbInterval {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    Real.exp (-3) ≤ (1 - γ) ^ qbInterval γ := by
  have h1m : 0 < 1 - γ := by linarith
  have hexp_step : Real.exp (-(2 * γ)) ≤ 1 - γ := by
    have h1 : 1 / (1 - γ) ≤ Real.exp (2 * γ) := by
      have hlin : 1 / (1 - γ) ≤ 1 + 2 * γ := by
        rw [div_le_iff₀ h1m]; nlinarith
      exact hlin.trans (by linarith [Real.add_one_le_exp (2 * γ)])
    rw [Real.exp_neg, ← one_div]
    have hinv := inv_anti₀ (div_pos one_pos h1m) h1
    simpa only [one_div, inv_inv] using hinv
  have hK_lt : (qbInterval γ : ℝ) < 1 / γ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2γK : 2 * γ * (qbInterval γ : ℝ) ≤ 3 := by
    have hmul := mul_lt_mul_of_pos_left hK_lt (by positivity : 0 < 2 * γ)
    have hsimp : 2 * γ * (1 / γ + 1) = 2 + 2 * γ := by field_simp [hγ0.ne']
    linarith
  calc Real.exp (-3) ≤ Real.exp (-(2 * γ * (qbInterval γ : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-(2 * γ))) ^ qbInterval γ := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 - γ) ^ qbInterval γ :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_step _

/-- Universal scaling upper bound `c ≤ 21 = 1 + 20` for exact Bregman projection at every
projection step of QuantumBoost: if `M₀ ∈ Γ_ε` and `N i ≥ (1 - γ)^K * M₀ i` pointwise, then the
exact Bregman projection `M* = scaleClip c N` onto `Γ_ε` has `1 ≤ c ≤ 21`. -/
theorem exists_bregmanProjection_scale_le_21 {m : ℕ} (hm : 0 < m) {ε γ : ℝ}
    (hε0 : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    {M₀ N : Fin m → ℝ} (hM₀ : IsHighDensity ε M₀) (hN : IsDiscreteMeasure N)
    (hpt : ∀ i : Fin m, (1 - γ) ^ qbInterval γ * M₀ i ≤ N i) :
    ∃ (c : ℝ) (Mstar : Fin m → ℝ),
      1 ≤ c ∧ c ≤ 21 ∧ Mstar = scaleClip c N ∧ IsBregmanProjection ε N Mstar := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hdecay : Real.exp (-3) ≤ (1 - γ) ^ qbInterval γ :=
    exp_neg_three_le_one_sub_pow_qbInterval hγ0 hγ1
  have h21 : Real.exp 3 ≤ 21 := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he3]
    have hpow : (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
    norm_num at hpow ⊢
    linarith
  -- Show `density (scaleClip 21 N) ≥ ε`.
  have hsc21 : ε ≤ density (scaleClip 21 N) := by
    have hpt21 : ∀ i : Fin m, M₀ i ≤ scaleClip 21 N i := fun i => by
      refine le_scaleClip (hM₀.1 i).2 ?_
      have h1 : Real.exp (-3) * M₀ i ≤ N i :=
        (mul_le_mul_of_nonneg_right hdecay (hM₀.1 i).1).trans (hpt i)
      have h2 : M₀ i ≤ Real.exp 3 * N i := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 3).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
        exact hmul
      exact h2.trans (mul_le_mul_of_nonneg_right h21 (hN i).1)
    exact hM₀.2.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hpt21 i)
      (Nat.cast_nonneg _))
  -- Also `supportCard N ≥ ε * m` since `M₀ i > 0 → N i > 0`.
  have hsupp : ε * (Fintype.card (Fin m) : ℝ) ≤ (supportCard N : ℝ) := by
    refine (weight_ge_mul_card_of_isHighDensity hM₀).trans
      (weight_le_supportCard hM₀.1 fun i hi => ?_)
    have h0 : (1 - γ) ^ qbInterval γ * M₀ i ≤ 0 := (hpt i).trans hi
    have hpos : 0 < (1 - γ) ^ qbInterval γ := pow_pos (by linarith) _
    exact le_antisymm (le_of_mul_le_mul_left (by simpa using h0) hpos) (hM₀.1 i).1
  by_cases hNle : density N ≤ ε
  · obtain ⟨c, hc1, hdens, hmin⟩ := exists_smallest_scaleClip_density_eq hε0 hN hNle hsupp
    have hcont : ContinuousOn (fun s : ℝ => density (scaleClip s N)) (Set.Icc 1 21) :=
      (continuous_density_scaleClip N).continuousOn
    have hmem : ε ∈ Set.Icc (density (scaleClip 1 N)) (density (scaleClip 21 N)) :=
      ⟨by rwa [scaleClip_one hN], hsc21⟩
    obtain ⟨c', hc'mem, hc'eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 21) hcont hmem
    have hc_le : c ≤ 21 := (hmin c' hc'mem.1 hc'eq).trans hc'mem.2
    exact ⟨c, scaleClip c N, hc1, hc_le, rfl, isBregmanProjection_scaleClip hc1 hN hdens⟩
  · push Not at hNle
    exact ⟨1, N, le_rfl, by norm_num, (scaleClip_one hN).symm,
      isBregmanProjection_self ⟨hN, hNle.le⟩⟩

end ProjectionScalingBound

end Papers.arxiv_2510_05089
