module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Mohit Gurumukhani,
   Noam Ringach, Rocco A. Servedio, "Improved Bounds for Coin Flipping, Leader Election, and
   Random Selection", arXiv:2504.01856, https://arxiv.org/abs/2504.01856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.BooleanAnalysis.CoalitionalInfluence
public import CslibFrontier.Foundations.Data.Nat.IterLog
public import CslibFrontier.Probability.Chernoff
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Multi-Round Coin Flipping and Leader Election

This module formalizes the core definitions and preliminary claims of Section 2
(`sections/preliminaries.tex`) of Chattopadhyay–Gurumukhani–Ringach–Servedio (`arXiv:2504.01856`):
full-information protocols with variable per-round message lengths, adaptive adversarial
strategies, collective coin flipping and leader election resilience, reverse Markov, the lower
tail Chernoff bound, the leader-election-to-coin-flipping reduction (`claim: leader to coin flip`
and `cor: coin lb implies leader lb`), iterated base-2 logarithms, and strategy-composition
infrastructure used throughout the lower-bound proofs.

## Main definitions

* `Papers.arxiv_2504_01856.iterLogReal`: iterated base-2 real logarithm `log₂^(k)(x)`.
* `Papers.arxiv_2504_01856.Protocol`, `Papers.arxiv_2504_01856.Strategy`,
  `Papers.arxiv_2504_01856.exec`, `Papers.arxiv_2504_01856.execDist`,
  `Papers.arxiv_2504_01856.execProb`: full-information `k`-round protocols over `ℓ` players.
* `Papers.arxiv_2504_01856.CanBiasBool`, `Papers.arxiv_2504_01856.CanBiasProtocol`:
  adversarial biasing of Boolean functions and multi-round protocols.
* `Papers.arxiv_2504_01856.IsCoinFlipResilient`,
  `Papers.arxiv_2504_01856.IsLeaderElectionResilient`: `(b, γ)`-resilience definitions.

## Main results

* `Papers.arxiv_2504_01856.reverse_markov`: Reverse Markov inequality (`claim:reverse-markov`).
* `Papers.arxiv_2504_01856.lower_tail_chernoff`: Lower tail Chernoff bound for independent
  Bernoulli trials (`claim: lower tail chernoff`).
* `Papers.arxiv_2504_01856.leader_to_coin_flip`: Leader election implies collective coin
  flipping with one extra round (`claim: leader to coin flip`).
* `Papers.arxiv_2504_01856.coin_lb_implies_leader_lb`: Coin flipping lower bounds imply leader
  election lower bounds (`cor: coin lb implies leader lb`).
* `Papers.arxiv_2504_01856.protocol_bias_compose`,
  `Papers.arxiv_2504_01856.protocol_bias_combine_last_round`: composition of adversarial
  strategies across rounds and successive biasing stages.
-/

public section

namespace Papers.arxiv_2504_01856

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Iterated base-2 real logarithm -/

/-- Iterated base-2 real logarithm `log₂^(k)(x)`, clamped to `0` once an iterate reaches `≤ 1`
so that Lean's totalized `Real.log (-y) = Real.log y` never creates spurious positive values past
the natural domain `log₂^(j)(x) > 1` (`j < k`). -/
@[expose] noncomputable def iterLogReal : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => if iterLogReal k x ≤ 1 then 0 else Real.logb 2 (iterLogReal k x)

@[simp]
theorem iterLogReal_zero (x : ℝ) : iterLogReal 0 x = x := rfl

/-- Step equation for `iterLogReal` on its natural domain `1 < iterLogReal k x`. -/
theorem iterLogReal_succ_of_one_lt {k : ℕ} {x : ℝ} (h : 1 < iterLogReal k x) :
    iterLogReal (k + 1) x = Real.logb 2 (iterLogReal k x) := by
  simp [iterLogReal, not_le.mpr h]

/-- Step equation when `iterLogReal k x ≤ 1`: all further iterates vanish. -/
theorem iterLogReal_succ_of_le_one {k : ℕ} {x : ℝ} (h : iterLogReal k x ≤ 1) :
    iterLogReal (k + 1) x = 0 := by
  simp [iterLogReal, h]

/-- Every positive iterate (`k ≥ 1`) is nonnegative. -/
theorem iterLogReal_nonneg {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : 0 ≤ iterLogReal k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  dsimp only [iterLogReal]
  split_ifs with h
  · exact le_rfl
  · exact Real.logb_nonneg one_lt_two (not_le.mp h).le

/-- Positive `iterLogReal (k + 1) x` forces `1 < iterLogReal k x` and `iterLogReal (k + 1) x =
Real.logb 2 (iterLogReal k x)`. -/
theorem one_lt_of_iterLogReal_succ_pos {k : ℕ} {x : ℝ} (h : 0 < iterLogReal (k + 1) x) :
    1 < iterLogReal k x := by
  by_contra hle
  rw [iterLogReal_succ_of_le_one (not_lt.mp hle)] at h
  exact lt_irrefl 0 h

/-- For `iterLogReal (k + 1) x > 0`, `2 ^ iterLogReal (k + 1) x = iterLogReal k x`. -/
theorem two_rpow_iterLogReal_succ {k : ℕ} {x : ℝ} (hpos : 0 < iterLogReal (k + 1) x) :
    (2 : ℝ) ^ iterLogReal (k + 1) x = iterLogReal k x := by
  have h1 : 1 < iterLogReal k x := one_lt_of_iterLogReal_succ_pos hpos
  rw [iterLogReal_succ_of_one_lt h1]
  exact Real.rpow_logb two_pos one_lt_two.ne' (by linarith)

/-- `iterLogReal k` is unconditionally monotone in `x`. -/
theorem iterLogReal_mono (k : ℕ) : Monotone (iterLogReal k) := by
  intro x y hxy
  induction k with
  | zero => exact hxy
  | succ k ih =>
    dsimp only [iterLogReal]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Real.logb_nonneg one_lt_two (not_le.mp hy).le
    · exfalso; exact hx (ih.trans hy)
    · exact Real.logb_le_logb_of_le one_lt_two (by linarith [not_le.mp hx]) ih

/-- Strict monotonicity of `iterLogReal k` when the lower argument keeps `0 < iterLogReal k x`. -/
theorem iterLogReal_lt_iterLogReal {k : ℕ} {x y : ℝ}
    (hx : 0 < iterLogReal k x) (hxy : x < y) :
    iterLogReal k x < iterLogReal k y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    have hx1 : 1 < iterLogReal k x := one_lt_of_iterLogReal_succ_pos hx
    have hlt : iterLogReal k x < iterLogReal k y := ih (by linarith)
    rw [iterLogReal_succ_of_one_lt hx1, iterLogReal_succ_of_one_lt (hx1.trans hlt)]
    exact Real.logb_lt_logb one_lt_two (by linarith) hlt

/-- Applying `Real.logb 2` once on `1 < x` shifts `iterLogReal`. -/
theorem iterLogReal_succ_apply_of_one_lt {k : ℕ} {x : ℝ} (hx : 1 < x) :
    iterLogReal (k + 1) x = iterLogReal k (Real.logb 2 x) := by
  induction k with
  | zero => exact iterLogReal_succ_of_one_lt hx
  | succ k ih =>
    change (if iterLogReal (k + 1) x ≤ 1 then 0 else Real.logb 2 (iterLogReal (k + 1) x)) =
      if iterLogReal k (Real.logb 2 x) ≤ 1 then 0 else Real.logb 2 (iterLogReal k (Real.logb 2 x))
    simp only [ih]

/-- Base-2 iterated logarithm of a tower of twos:
`iterLogReal k (twoTower (k + m)) = twoTower m`. -/
theorem iterLogReal_twoTower_add (k m : ℕ) :
    iterLogReal k ((Nat.twoTower (k + m) : ℕ) : ℝ) = (Nat.twoTower m : ℝ) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hgt : (1 : ℝ) < (Nat.twoTower (k + 1 + m) : ℕ) := by
      have h1 : 1 < Nat.twoTower (k + 1 + m) := by
        rw [Nat.add_right_comm, Nat.twoTower_succ]
        have := Nat.twoTower_pos (k + m)
        exact Nat.one_lt_pow (by omega) one_lt_two
      exact_mod_cast h1
    rw [iterLogReal_succ_apply_of_one_lt hgt, Nat.add_right_comm, Nat.twoTower_succ,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
    exact ih m

/-- If `Nat.twoTower (k + m) ≤ ℓ`, then `Nat.twoTower m ≤ iterLogReal k ℓ`. -/
theorem twoTower_le_iterLogReal {k m ℓ : ℕ} (h : Nat.twoTower (k + m) ≤ ℓ) :
    (Nat.twoTower m : ℝ) ≤ iterLogReal k (ℓ : ℝ) := by
  rw [← iterLogReal_twoTower_add k m]
  exact iterLogReal_mono k (Nat.cast_le.mpr h)

/-- If `k + m + 1 ≤ Nat.logStar ℓ` and `1 < ℓ`, then `Nat.twoTower m < iterLogReal k ℓ`. -/
theorem twoTower_lt_iterLogReal_of_logStar {k m ℓ : ℕ} (hℓ : 1 < ℓ)
    (hk : k + m + 1 ≤ Nat.logStar ℓ) :
    (Nat.twoTower m : ℝ) < iterLogReal k (ℓ : ℝ) := by
  have hlt : Nat.twoTower (k + m) < ℓ :=
    lt_of_le_of_lt (Nat.twoTower_monotone (by omega)) (Nat.twoTower_logStar_pred_lt hℓ)
  rw [← iterLogReal_twoTower_add k m]
  exact iterLogReal_lt_iterLogReal
    (by rw [iterLogReal_twoTower_add]; exact Nat.cast_pos.mpr (Nat.twoTower_pos m))
    (Nat.cast_lt.mpr hlt)

/-- For `x > 0`, `Real.logb 2 x ≤ x`. -/
theorem logb_two_le_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx.ne' two_ne_zero] at h1
  have h2lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  nlinarith

/-- For `1 ≤ Real.logb 2 x` with `0 < x`, we have `2 ≤ x`. -/
theorem two_le_of_one_le_logb_two {x : ℝ} (hx : 0 < x) (h : 1 ≤ Real.logb 2 x) : 2 ≤ x := by
  rw [← Real.rpow_logb two_pos one_lt_two.ne' hx]
  calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ (2 : ℝ) ^ Real.logb 2 x := Real.rpow_le_rpow_of_exponent_le one_le_two h

/-- If `1 ≤ iterLogReal (k + 1) x`, then `2 ≤ iterLogReal k x`. -/
theorem two_le_of_one_le_iterLogReal_succ {k : ℕ} {x : ℝ} (h : 1 ≤ iterLogReal (k + 1) x) :
    2 ≤ iterLogReal k x := by
  have h1 : 1 < iterLogReal k x := one_lt_of_iterLogReal_succ_pos (by linarith)
  rw [iterLogReal_succ_of_one_lt h1] at h
  exact two_le_of_one_le_logb_two (by linarith) h

/-- `iterLogReal (k + 1) x ≤ iterLogReal k x` whenever `0 ≤ iterLogReal k x`. -/
theorem iterLogReal_succ_le {k : ℕ} {x : ℝ} (hx : 0 ≤ iterLogReal k x) :
    iterLogReal (k + 1) x ≤ iterLogReal k x := by
  dsimp only [iterLogReal]
  split_ifs with h
  · exact hx
  · exact logb_two_le_self (by linarith [not_le.mp h])

/-- `iterLogReal k x` is antitone in `k` for `0 ≤ x`. -/
theorem iterLogReal_anti {j k : ℕ} {x : ℝ} (hx : 0 ≤ x) (hjk : j ≤ k) :
    iterLogReal k x ≤ iterLogReal j x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simp
  | succ d ih =>
    have hnn : 0 ≤ iterLogReal (j + d) x := by
      rcases Nat.eq_zero_or_pos (j + d) with h0 | hpos
      · rwa [h0, iterLogReal_zero]
      · exact iterLogReal_nonneg hpos x
    exact (iterLogReal_succ_le hnn).trans ih

/-- If `1 ≤ iterLogReal k x`, then `1 ≤ iterLogReal j x` for all `j ≤ k`. -/
theorem one_le_iterLogReal_of_le {k j : ℕ} {x : ℝ} (hjk : j ≤ k) (hk : 1 ≤ iterLogReal k x) :
    1 ≤ iterLogReal j x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    have h2 : 2 ≤ iterLogReal (j + d) x := two_le_of_one_le_iterLogReal_succ hk
    exact ih (by linarith)

/-! ### Reverse Markov (`claim:reverse-markov`) and Chernoff (`claim: lower tail chernoff`) -/

/-- **Reverse Markov inequality** (`claim:reverse-markov`, `sections/preliminaries.tex:48-54`):
for a random variable `X ≤ 1` under a discrete distribution `μ` on a finite space and `p < E[X]`,
`Pr[X > p] ≥ (E[X] - p) / (1 - p)` (generalizing `X ∈ [0, 1]` and `0 ≤ p`). -/
theorem reverse_markov {α : Type*} [Fintype α] (μ : PMF α) (X : α → ℝ)
    (hX1 : ∀ a, X a ≤ 1) {p : ℝ} (hp : p < ∑ a, (μ a).toReal * X a) :
    ((∑ a, (μ a).toReal * X a) - p) / (1 - p) ≤
      (μ.toOuterMeasure {a | p < X a}).toReal := by
  classical
  have hEX1 : ∑ a, (μ a).toReal * X a ≤ 1 := sum_mul_le μ X 1 hX1
  have h1p : 0 < 1 - p := by linarith
  rw [div_le_iff₀ h1p, toOuterMeasure_toReal_eq_sum_ite]
  have hpt (a : α) : (μ a).toReal * X a ≤
      (μ a).toReal * (p + (1 - p) * if p < X a then (1 : ℝ) else 0) := by
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases ha : p < X a
    · simp only [ha, ↓reduceIte, mul_one]; linarith [hX1 a]
    · simp only [ha, ↓reduceIte, mul_zero, add_zero]; exact not_lt.mp ha
  have hsum := (sum_le_sum fun a _ => hpt a).trans_eq
    (sum_affine μ p (1 - p) (fun a => if p < X a then (1 : ℝ) else 0))
  simp only [Set.mem_ofPred_eq]
  linarith

/-- Non-strict variant of `reverse_markov`: `Pr[X ≥ p] ≥ (E[X] - p) / (1 - p)` for `0 ≤ p < 1`. -/
theorem reverse_markov_ge {α : Type*} [Fintype α] (μ : PMF α) (X : α → ℝ)
    (hX1 : ∀ a, X a ≤ 1) {p : ℝ} (hp1 : p < 1) :
    ((∑ a, (μ a).toReal * X a) - p) / (1 - p) ≤
      (μ.toOuterMeasure {a | p ≤ X a}).toReal := by
  classical
  have h1p : 0 < 1 - p := by linarith
  rw [div_le_iff₀ h1p, toOuterMeasure_toReal_eq_sum_ite]
  have hpt (a : α) : (μ a).toReal * X a ≤
      (μ a).toReal * (p + (1 - p) * if p ≤ X a then (1 : ℝ) else 0) := by
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases ha : p ≤ X a
    · simp only [ha, ↓reduceIte, mul_one]; linarith [hX1 a]
    · simp only [ha, ↓reduceIte, mul_zero, add_zero]; exact (not_le.mp ha).le
  have hsum := (sum_le_sum fun a _ => hpt a).trans_eq
    (sum_affine μ p (1 - p) (fun a => if p ≤ X a then (1 : ℝ) else 0))
  simp only [Set.mem_ofPred_eq]
  linarith

/-- Bernoulli distribution on `Bool` with `Pr[true] = p` for `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
      norm_num)

/-- **Lower tail Chernoff bound** (`claim: lower tail chernoff`,
`sections/preliminaries.tex:58-66`): for independent `Bernoulli(p)` trials `X₁, …, Xₙ` with mean
`μ = p * n` and `δ ≥ 0`, `Pr[∑ i, X_i ≤ (1 - δ) * μ] ≤ exp (-δ² * μ / 2)`. Direct instantiation of
`Cslib.Probability.PMF.pi_sum_le_one_sub_mul`. -/
theorem lower_tail_chernoff {n : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) :
    ((PMF.pi (fun _ : Fin n => bernoulliPMF hp0 hp1)).toOuterMeasure
        {x : Fin n → Bool | ∑ i : Fin n, bitVal ℝ (x i) ≤ (1 - δ) * (p * n)}).toReal ≤
      Real.exp (-(δ ^ 2 * (p * n) / 2)) := by
  refine pi_sum_le_one_sub_mul (fun _ : Fin n => bernoulliPMF hp0 hp1) (fun _ b => bitVal ℝ b)
    (fun _ b _ => by cases b <;> simp [bitVal]) ?_ hδ0
  have hterm : ∑ b : Bool, (bernoulliPMF hp0 hp1 b).toReal * bitVal ℝ b = p := by
    rw [Fintype.sum_bool]
    simp [bernoulliPMF, bitVal, ENNReal.toReal_ofReal hp0]
  simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-! ### Protocols in the full information model -/

/-- A full transcript of a `k`-round protocol over `ℓ` players where each player sends `r i` bits
in round `i`. -/
abbrev Transcript (k ℓ : ℕ) (r : Fin k → ℕ) : Type :=
  (i : Fin k) → Fin ℓ → BitString (r i)

/-- The good players' transcript when `B ⊆ Fin ℓ` is the set of bad players. -/
abbrev GoodTranscript (k ℓ : ℕ) (r : Fin k → ℕ) (B : Finset (Fin ℓ)) : Type :=
  (i : Fin k) → ↥Bᶜ → BitString (r i)

/-- A `k`-round full-information protocol over `ℓ` players with output domain `Y` where each player
sends `r i` bits in round `i`. -/
abbrev Protocol (k ℓ : ℕ) (r : Fin k → ℕ) (Y : Type*) : Type _ :=
  Transcript k ℓ r → Y

/-- A `k`-round full-information protocol where each player sends `r` bits per round. -/
abbrev UniformProtocol (k ℓ r : ℕ) (Y : Type*) : Type _ :=
  Protocol k ℓ (fun _ => r) Y

/-- A `k`-round full-information protocol where each player sends `1` bit per round. -/
abbrev OneBitProtocol (k ℓ : ℕ) (Y : Type*) : Type _ :=
  UniformProtocol k ℓ 1 Y

/-- An adaptive adversarial strategy for a coalition `B ⊆ Fin ℓ` in a `k`-round protocol: in round
`i`, the bad players observe the good players' messages from rounds `j ≤ i` and choose all bits
sent by players in `B` in round `i`. -/
abbrev Strategy (k ℓ : ℕ) (r : Fin k → ℕ) (B : Finset (Fin ℓ)) : Type :=
  (i : Fin k) → ((j : {j : Fin k // j ≤ i}) → ↥Bᶜ → BitString (r j.1)) → (↥B → BitString (r i))

/-- Combine good players' transcript `α` with the adversarial strategy `σ` for `B` into a full
`k`-round transcript. -/
@[expose] def mergeTranscript {k ℓ : ℕ} {r : Fin k → ℕ} (B : Finset (Fin ℓ))
    (σ : Strategy k ℓ r B) (α : GoodTranscript k ℓ r B) : Transcript k ℓ r :=
  fun i p =>
    if h : p ∈ B then σ i (fun j => α j.1) ⟨p, h⟩ else α i ⟨p, mem_compl.mpr h⟩

/-- Execute protocol `π` under coalition `B` and strategy `σ` on good-player randomness `α`. -/
@[expose] def exec {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*} (π : Protocol k ℓ r Y)
    (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) (α : GoodTranscript k ℓ r B) : Y :=
  π (mergeTranscript B σ α)

theorem mergeTranscript_apply_of_mem {k ℓ : ℕ} {r : Fin k → ℕ} {B : Finset (Fin ℓ)}
    (σ : Strategy k ℓ r B) (α : GoodTranscript k ℓ r B) (i : Fin k) {p : Fin ℓ} (hp : p ∈ B) :
    mergeTranscript B σ α i p = σ i (fun j => α j.1) ⟨p, hp⟩ := by
  simp [mergeTranscript, hp]

theorem mergeTranscript_apply_of_notMem {k ℓ : ℕ} {r : Fin k → ℕ} {B : Finset (Fin ℓ)}
    (σ : Strategy k ℓ r B) (α : GoodTranscript k ℓ r B) (i : Fin k) {p : Fin ℓ} (hp : p ∉ B) :
    mergeTranscript B σ α i p = α i ⟨p, mem_compl.mpr hp⟩ := by
  simp [mergeTranscript, hp]

theorem exec_apply_of_mergeTranscript_eq {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*}
    (π : Protocol k ℓ r Y) (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B)
    (α : GoodTranscript k ℓ r B) {t : Transcript k ℓ r} (ht : mergeTranscript B σ α = t) :
    exec π B σ α = π t := by
  rw [exec, ht]

theorem exec_comp {k ℓ : ℕ} {r : Fin k → ℕ} {Y Z : Type*} (g : Y → Z) (π : Protocol k ℓ r Y)
    (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) (α : GoodTranscript k ℓ r B) :
    exec (fun t => g (π t)) B σ α = g (exec π B σ α) := by
  rfl

theorem exec_const {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*} (y : Y)
    (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) (α : GoodTranscript k ℓ r B) :
    exec (fun _ => y) B σ α = y := by
  rfl

theorem exec_id {k ℓ : ℕ} {r : Fin k → ℕ} (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B)
    (α : GoodTranscript k ℓ r B) :
    exec id B σ α = mergeTranscript B σ α := by
  rfl

/-- Output distribution of `π` when good players `Bᶜ` draw uniformly random messages and bad
players `B` play strategy `σ`. -/
noncomputable def execDist {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*} (π : Protocol k ℓ r Y)
    (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) : PMF Y :=
  (PMF.uniformOfFintype (GoodTranscript k ℓ r B)).map (exec π B σ)

/-- Real-valued probability that `π` under `(B, σ)` outputs an element of `E`. -/
noncomputable def execProb {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*} (π : Protocol k ℓ r Y)
    (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) (E : Set Y) : ℝ :=
  ((execDist π B σ).toOuterMeasure E).toReal

/-- Unbiased output probability `Pr[π ∈ E]` when all players play uniformly at random. -/
noncomputable def unbiasedProb {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*} (π : Protocol k ℓ r Y)
    (E : Set Y) : ℝ :=
  (((PMF.uniformOfFintype (Transcript k ℓ r)).map π).toOuterMeasure E).toReal

/-- `execProb` written as a uniform average over good-player transcripts. -/
theorem execProb_eq_expect {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*} (π : Protocol k ℓ r Y)
    (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) (E : Set Y) [DecidablePred (· ∈ E)] :
    execProb π B σ E = 𝔼 α : GoodTranscript k ℓ r B, if exec π B σ α ∈ E then (1 : ℝ) else 0 := by
  classical
  unfold execProb execDist
  rw [PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite, expect_eq_sum_div_card,
    div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun α _ => ?_
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_univ,
    Set.mem_preimage]

/-- `unbiasedProb` written as a uniform average over full transcripts. -/
theorem unbiasedProb_eq_expect {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*} (π : Protocol k ℓ r Y)
    (E : Set Y) [DecidablePred (· ∈ E)] :
    unbiasedProb π E = 𝔼 x : Transcript k ℓ r, if π x ∈ E then (1 : ℝ) else 0 := by
  classical
  unfold unbiasedProb
  rw [PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite, expect_eq_sum_div_card,
    div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_univ,
    Set.mem_preimage]

/-- `execProb` is nonnegative. -/
theorem execProb_nonneg {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*} (π : Protocol k ℓ r Y)
    (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) (E : Set Y) :
    0 ≤ execProb π B σ E := ENNReal.toReal_nonneg

/-- `execProb` is at most `1`. -/
theorem execProb_le_one {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*} (π : Protocol k ℓ r Y)
    (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) (E : Set Y) :
    execProb π B σ E ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one

theorem execProb_not_true {k ℓ : ℕ} {r : Fin k → ℕ} (π : Protocol k ℓ r Bool)
    (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) :
    execProb (fun t => !π t) B σ {true} = execProb π B σ {false} := by
  rw [execProb_eq_expect, execProb_eq_expect]
  refine expect_congr rfl fun α _ => ?_
  simp only [exec_comp (g := (!·)), Set.mem_singleton_iff, Bool.not_eq_true']

theorem execProb_decide_mem {k ℓ : ℕ} {r : Fin k → ℕ} (S : Set (Transcript k ℓ r))
    [DecidablePred (· ∈ S)] (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) :
    execProb (fun t => decide (t ∈ S)) B σ {true} = execProb id B σ S := by
  rw [execProb_eq_expect, execProb_eq_expect]
  refine expect_congr rfl fun α _ => if_congr (by simp [exec]) rfl rfl

/-- `unbiasedProb` equals `execProb` for the empty coalition `∅`. -/
theorem unbiasedProb_eq_execProb_empty {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*}
    (π : Protocol k ℓ r Y) (σ : Strategy k ℓ r ∅) (E : Set Y) :
    unbiasedProb π E = execProb π ∅ σ E := by
  classical
  rw [unbiasedProb_eq_expect, execProb_eq_expect]
  let e : GoodTranscript k ℓ r ∅ ≃ Transcript k ℓ r :=
    Equiv.piCongrRight fun i =>
      Equiv.arrowCongr
        { toFun := fun p => p.1
          invFun := fun p => ⟨p, mem_compl.mpr (notMem_empty p)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
        (Equiv.refl _)
  refine (Fintype.expect_equiv e _ _ fun α => ?_).symm
  have hmerge : mergeTranscript ∅ σ α = e α := by
    funext i p
    simp [mergeTranscript, e]
  simp [exec, hmerge]

/-- A set `S ⊆ Fin ℓ` can `p`-bias a Boolean function `f : (Fin ℓ → Bool) → Bool` towards `o`
if there exists an adversary `A : (↥Sᶜ → Bool) → (↥S → Bool)` making `Pr[f(A(y), y) = o] ≥ p`. -/
@[expose] def CanBiasBool {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool) (S : Finset (Fin ℓ))
    (o : Bool) (p : ℝ) : Prop :=
  ∃ A : (↥Sᶜ → Bool) → (↥S → Bool),
    p ≤ 𝔼 y : ↥Sᶜ → Bool,
      if f (fun i => if h : i ∈ S then A y ⟨i, h⟩ else y ⟨i, mem_compl.mpr h⟩) = o then (1 : ℝ)
      else 0

/-- A coalition `B ⊆ Fin ℓ` can `p`-bias a coin-flipping protocol `π` towards `o` if there exists
an adaptive strategy `σ` achieving `Pr[π|_{B, σ} = o] ≥ p`. -/
@[expose] def CanBiasProtocol {k ℓ : ℕ} {r : Fin k → ℕ} (π : Protocol k ℓ r Bool)
    (B : Finset (Fin ℓ)) (o : Bool) (p : ℝ) : Prop :=
  ∃ σ : Strategy k ℓ r B, p ≤ execProb π B σ {o}

/-- A collective coin flipping protocol `π` is `(b, γ)`-resilient if for every coalition `B` of
size at most `b`, every strategy `σ`, and every outcome `o`, `Pr[π|_{B, σ} = o] ≤ 1 - γ`. -/
@[expose] def IsCoinFlipResilient {k ℓ : ℕ} {r : Fin k → ℕ} (π : Protocol k ℓ r Bool)
    (b : ℕ) (γ : ℝ) : Prop :=
  ∀ B : Finset (Fin ℓ), #B ≤ b → ∀ σ : Strategy k ℓ r B, ∀ o : Bool,
    execProb π B σ {o} ≤ 1 - γ

/-- A leader election protocol `π` is `(b, γ)`-resilient if for every coalition `B` of size at most
`b` and every strategy `σ`, `Pr[π|_{B, σ} ∈ B] ≤ 1 - γ` (equivalently, a good leader is chosen with
probability at least `γ`). -/
@[expose] def IsLeaderElectionResilient {k ℓ : ℕ} {r : Fin k → ℕ} (π : Protocol k ℓ r (Fin ℓ))
    (b : ℕ) (γ : ℝ) : Prop :=
  ∀ B : Finset (Fin ℓ), #B ≤ b → ∀ σ : Strategy k ℓ r B,
    execProb π B σ (B : Set (Fin ℓ)) ≤ 1 - γ

/-- The optimal single-round adversarial Boolean function `f|_S^{(o)}`: evaluates to `true` on `z`
iff `S` can set its bits to make `f` output `o`. -/
@[expose] def biasFunc {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool)
    (S : Finset ι) (o : Bool) (z : ι → Bool) : Bool :=
  decide (∃ y : ι → Bool, f (S.piecewise y z) = o)

/-- Equivalence between `CanBiasBool f S o p` and the uniform expectation of `biasFunc f S o`,
equivalently `Pr[f = o] + coalitionInfluenceToward o S f ≥ p`. -/
theorem canBiasBool_iff_expect_biasFunc {ℓ : ℕ} (f : (Fin ℓ → Bool) → Bool)
    (S : Finset (Fin ℓ)) (o : Bool) (p : ℝ) :
    CanBiasBool f S o p ↔
      p ≤ 𝔼 z : Fin ℓ → Bool, if biasFunc f S o z = true then (1 : ℝ) else 0 := by
  classical
  let e : (Fin ℓ → Bool) ≃ (↥S → Bool) × (↥Sᶜ → Bool) :=
    { toFun := fun z => (fun i => z i.1, fun i => z i.1)
      invFun := fun uv i => if h : i ∈ S then uv.1 ⟨i, h⟩ else uv.2 ⟨i, mem_compl.mpr h⟩
      left_inv := fun z => funext fun i => by by_cases h : i ∈ S <;> simp [h]
      right_inv := fun ⟨u, v⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [mem_compl.mp hi]) }
  have hex (z : Fin ℓ → Bool) :
      (∃ y : Fin ℓ → Bool, f (S.piecewise y z) = o) ↔
        ∃ u : ↥S → Bool,
          f (fun i => if h : i ∈ S then u ⟨i, h⟩ else z i) = o := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun i => y i.1, ?_⟩
      convert hy using 2
      funext i
      by_cases h : i ∈ S <;> simp [piecewise, h]
    · rintro ⟨u, hu⟩
      refine ⟨fun i => if h : i ∈ S then u ⟨i, h⟩ else false, ?_⟩
      convert hu using 2
      funext i
      by_cases h : i ∈ S <;> simp [piecewise, h]
  have hRHS :
      (𝔼 z : Fin ℓ → Bool, if biasFunc f S o z = true then (1 : ℝ) else 0) =
        𝔼 y : ↥Sᶜ → Bool,
          if ∃ u : ↥S → Bool,
            f (fun i => if h : i ∈ S then u ⟨i, h⟩ else y ⟨i, mem_compl.mpr h⟩) = o
          then (1 : ℝ) else 0 := by
    rw [Fintype.expect_equiv e _
      (fun uv => if ∃ u : ↥S → Bool,
          f (fun i => if h : i ∈ S then u ⟨i, h⟩ else uv.2 ⟨i, mem_compl.mpr h⟩) = o
        then (1 : ℝ) else 0) fun z => ?_]
    · rw [Fintype.expect_prod_type]
      simp
    · simp only [biasFunc, decide_eq_true_eq, hex, e, Equiv.coe_fn_mk]
  rw [hRHS]
  constructor
  · rintro ⟨A, hA⟩
    refine hA.trans (expect_le_expect fun y _ => ?_)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨A y, h1⟩ h2
    · exact zero_le_one
    · exact le_rfl
  · intro hp
    let A : (↥Sᶜ → Bool) → (↥S → Bool) := fun y =>
      if h : ∃ u : ↥S → Bool,
          f (fun i => if hi : i ∈ S then u ⟨i, hi⟩ else y ⟨i, mem_compl.mpr hi⟩) = o
      then h.choose else fun _ => false
    refine ⟨A, hp.trans_eq (expect_congr rfl fun y _ => ?_)⟩
    by_cases h : ∃ u : ↥S → Bool,
        f (fun i => if hi : i ∈ S then u ⟨i, hi⟩ else y ⟨i, mem_compl.mpr hi⟩) = o
    · simp only [h, ↓reduceIte, A, ↓reduceDIte, h.choose_spec]
    · have hA : f (fun i => if hi : i ∈ S then A y ⟨i, hi⟩ else y ⟨i, mem_compl.mpr hi⟩) ≠ o :=
        fun heq => h ⟨A y, heq⟩
      simp [h, hA]

/-- Adding one coordinate `i` to `S` increases `Pr[biasFunc f S o = true]` by
`I_i(biasFunc f S o) / 2`. -/
theorem expect_biasFunc_insert {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) (o : Bool) (i : ι) :
    (𝔼 z : ι → Bool, if biasFunc f (insert i S) o z = true then (1 : ℝ) else 0) =
      (𝔼 z : ι → Bool, if biasFunc f S o z = true then (1 : ℝ) else 0) +
        influence i (fun x => signVal (biasFunc f S o x)) / 2 := by
  have hstep : coalitionInfluenceToward true {i} (biasFunc f S o) =
      influence i (fun x => signVal (biasFunc f S o x)) / 2 :=
    coalitionInfluenceToward_singleton true i (biasFunc f S o)
  rw [coalitionInfluenceToward] at hstep
  have hcongr (z : ι → Bool) :
      (∃ y : ι → Bool, biasFunc f S o (({i} : Finset ι).piecewise y z) = true) ↔
        biasFunc f (insert i S) o z = true := by
    simp only [biasFunc, decide_eq_true_eq]
    constructor
    · rintro ⟨y₁, y₂, hy⟩
      refine ⟨fun j => if j ∈ S then y₂ j else y₁ j, ?_⟩
      convert hy using 2
      funext j
      by_cases hjS : j ∈ S
      · by_cases hji : j = i
        · subst hji; simp [piecewise, hjS]
        · simp [piecewise, hjS, hji]
      · by_cases hji : j = i
        · subst hji; simp [piecewise, hjS]
        · simp [piecewise, hjS, hji]
    · rintro ⟨y, hy⟩
      refine ⟨y, y, ?_⟩
      convert hy using 2
      funext j
      by_cases hjS : j ∈ S <;> by_cases hji : j = i <;> simp [piecewise, hjS, hji]
  have heq : (𝔼 z : ι → Bool,
      if ∃ y, biasFunc f S o (({i} : Finset ι).piecewise y z) = true then (1 : ℝ) else 0) =
      𝔼 z : ι → Bool, if biasFunc f (insert i S) o z = true then (1 : ℝ) else 0 :=
    expect_congr rfl fun z _ => if_congr (hcongr z) rfl rfl
  linarith

/-- Coordinates already in `S` have zero influence on `biasFunc f S o`. -/
theorem influence_biasFunc_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {S : Finset ι} {i : ι} (hi : i ∈ S) (o : Bool) :
    influence i (fun x => signVal (biasFunc f S o x)) = 0 := by
  rw [influence_signVal]
  have hzero (x : ι → Bool) :
      (if biasFunc f S o (Function.update x i (!x i)) = biasFunc f S o x then (0 : ℝ) else 1) =
        0 := by
    have hupd : biasFunc f S o (Function.update x i (!x i)) = biasFunc f S o x := by
      simp only [biasFunc, decide_eq_decide]
      refine exists_congr fun y => ?_
      have hpw : S.piecewise y (Function.update x i (!x i)) = S.piecewise y x := by
        funext j
        by_cases hj : j ∈ S
        · simp [piecewise, hj]
        · have hji : j ≠ i := fun h => hj (h ▸ hi)
          simp [piecewise, hj, Function.update_of_ne hji]
      rw [hpw]
    simp [hupd]
  exact (expect_congr rfl fun x _ => hzero x).trans (Fintype.expect_const 0)

/-- `biasFunc f S o` is monotone in `S`: larger coalitions make `o` achievable at more points. -/
theorem expect_biasFunc_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {S T : Finset ι} (hST : S ⊆ T) (o : Bool) :
    (𝔼 z : ι → Bool, if biasFunc f S o z = true then (1 : ℝ) else 0) ≤
      𝔼 z : ι → Bool, if biasFunc f T o z = true then (1 : ℝ) else 0 := by
  refine expect_le_expect fun z _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    simp only [biasFunc, decide_eq_true_eq] at h1 ⊢
    obtain ⟨y, hy⟩ := h1
    refine ⟨S.piecewise y z, ?_⟩
    convert hy using 2
    funext j
    by_cases hjS : j ∈ S
    · simp [piecewise, hjS, hST hjS]
    · by_cases hjT : j ∈ T <;> simp [piecewise, hjS, hjT]
  · exact zero_le_one
  · exact le_rfl

/-- At `S = ∅`, `biasFunc f ∅ o z = decide (f z = o)`. -/
theorem expect_biasFunc_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (o : Bool) :
    (𝔼 z : ι → Bool, if biasFunc f ∅ o z = true then (1 : ℝ) else 0) =
      𝔼 z : ι → Bool, if f z = o then (1 : ℝ) else 0 := by
  refine expect_congr rfl fun z _ => ?_
  simp [biasFunc]

/-- At `S = univ`, if `Pr[f = o] > 0` then `Pr[biasFunc f univ o = true] = 1`. -/
theorem expect_biasFunc_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (o : Bool)
    (hpos : 0 < 𝔼 z : ι → Bool, if f z = o then (1 : ℝ) else 0) :
    (𝔼 z : ι → Bool, if biasFunc f univ o z = true then (1 : ℝ) else 0) = 1 := by
  have hex : ∃ y, f y = o := by
    by_contra h
    push Not at h
    have : (𝔼 z : ι → Bool, if f z = o then (1 : ℝ) else 0) = 0 := by
      simp [h]
    linarith
  obtain ⟨y, hy⟩ := hex
  refine (expect_congr rfl fun z _ => ?_).trans (Fintype.expect_const 1)
  have h1 : biasFunc f univ o z = true := by
    simp only [biasFunc, decide_eq_true_eq]
    exact ⟨y, by simpa [piecewise] using hy⟩
  simp [h1]

/-! ### Leader election to collective coin flipping -/

/-- **Leader election implies collective coin flipping** (`claim: leader to coin flip`,
`sections/preliminaries.tex:134-142`): a `k`-round `(b, γ)`-resilient leader election protocol
with `r ≥ 1` bits per player per round yields a `(k + 1)`-round `(b, γ / 2)`-resilient collective
coin flipping protocol by letting the elected leader output its first bit in round `k + 1`. -/
theorem leader_to_coin_flip {k ℓ r b : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (π : UniformProtocol k ℓ r (Fin ℓ))
    (hπ : IsLeaderElectionResilient π b γ) :
    ∃ π' : UniformProtocol (k + 1) ℓ r Bool, IsCoinFlipResilient π' b (γ / 2) := by
  let π' : UniformProtocol (k + 1) ℓ r Bool := fun t =>
    let leader := π (fun i => t i.castSucc)
    t (Fin.last k) leader ⟨0, hr⟩
  refine ⟨π', fun B hB σ' o => ?_⟩
  classical
  -- Restrict `σ'` to the first `k` rounds to get a valid strategy for `π`.
  let σ : Strategy k ℓ (fun _ => r) B := fun i hist =>
    σ' i.castSucc (fun j =>
      if hj : j.1.1 < k then hist ⟨⟨j.1.1, hj⟩, Fin.mk_le_mk.mpr j.2⟩
      else False.elim (by have := j.1.isLt; have : j.1.1 ≤ i.1 := j.2; omega))
  -- Split a `(k+1)`-round good transcript into the first `k` rounds and the last round.
  let e : GoodTranscript (k + 1) ℓ (fun _ => r) B ≃
      GoodTranscript k ℓ (fun _ => r) B × (↥Bᶜ → BitString r) :=
    { toFun := fun α => (fun i => α i.castSucc, α (Fin.last k))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun α => Fin.snoc_init_self α
      right_inv := fun ⟨α₁, α₂⟩ => Prod.ext (funext fun i => by simp) (by simp) }
  have he_symm (α₁ : GoodTranscript k ℓ (fun _ => r) B) (α₂ : ↥Bᶜ → BitString r) :
      e.symm (α₁, α₂) = Fin.snoc α₁ α₂ := rfl
  have hmerge_init (α₁ : GoodTranscript k ℓ (fun _ => r) B) (α₂ : ↥Bᶜ → BitString r)
      (i : Fin k) :
      mergeTranscript B σ' (e.symm (α₁, α₂)) i.castSucc = mergeTranscript B σ α₁ i := by
    funext p
    rw [he_symm]
    dsimp only [mergeTranscript, σ]
    split_ifs with hp
    · congr 1
      funext ⟨j, hji⟩
      have hjk : j.1 < k := Nat.lt_of_le_of_lt hji i.isLt
      have hjcast : (⟨j.1, hjk⟩ : Fin k).castSucc = j := Fin.ext rfl
      simp only [hjk, ↓reduceDIte]
      have h1 : Fin.snoc (α := fun _ : Fin (k + 1) => ↥Bᶜ → BitString r) α₁ α₂ j =
          Fin.snoc (α := fun _ : Fin (k + 1) => ↥Bᶜ → BitString r) α₁ α₂
            (⟨j.1, hjk⟩ : Fin k).castSucc :=
        congrArg _ hjcast.symm
      rw [h1, Fin.snoc_castSucc]
    · simp only [Fin.snoc_castSucc]
  -- For any first-`k`-round good transcript `α₁` whose elected leader `ldr` is good (`ldr ∉ B`),
  -- the output in round `k + 1` is `α₂ ⟨ldr, _⟩ ⟨0, hr⟩`, which equals `o` for half of `α₂`.
  have hgood (α₁ : GoodTranscript k ℓ (fun _ => r) B) (hldr : exec π B σ α₁ ∉ B) :
      (𝔼 α₂ : ↥Bᶜ → BitString r,
        if exec π' B σ' (e.symm (α₁, α₂)) = o then (1 : ℝ) else 0) = 1 / 2 := by
    set ldr := exec π B σ α₁
    have hval (α₂ : ↥Bᶜ → BitString r) :
        exec π' B σ' (e.symm (α₁, α₂)) = α₂ ⟨ldr, mem_compl.mpr hldr⟩ ⟨0, hr⟩ := by
      have hlead : π (fun i => mergeTranscript B σ' (e.symm (α₁, α₂)) i.castSucc) = ldr := by
        simp only [hmerge_init]; rfl
      change mergeTranscript B σ' (e.symm (α₁, α₂)) (Fin.last k)
          (π (fun i => mergeTranscript B σ' (e.symm (α₁, α₂)) i.castSucc)) ⟨0, hr⟩ = _
      rw [hlead, he_symm]
      simp [mergeTranscript, hldr]
    simp_rw [hval]
    let p₀ : ↥Bᶜ := ⟨ldr, mem_compl.mpr hldr⟩
    let flip : (↥Bᶜ → BitString r) ≃ (↥Bᶜ → BitString r) :=
      { toFun := fun α₂ => Function.update α₂ p₀ (Function.update (α₂ p₀) ⟨0, hr⟩ (!α₂ p₀ ⟨0, hr⟩))
        invFun := fun α₂ => Function.update α₂ p₀ (Function.update (α₂ p₀) ⟨0, hr⟩ (!α₂ p₀ ⟨0, hr⟩))
        left_inv := fun α₂ => by
          funext q j
          by_cases hq : q = p₀
          · subst hq
            by_cases hj : j = ⟨0, hr⟩
            · subst hj; simp
            · simp
          · simp [Function.update_of_ne hq]
        right_inv := fun α₂ => by
          funext q j
          by_cases hq : q = p₀
          · subst hq
            by_cases hj : j = ⟨0, hr⟩
            · subst hj; simp
            · simp
          · simp [Function.update_of_ne hq] }
    have hsym := Fintype.expect_equiv flip
      (fun α₂ => if α₂ p₀ ⟨0, hr⟩ = o then (1 : ℝ) else 0)
      (fun α₂ => if !α₂ p₀ ⟨0, hr⟩ = o then (1 : ℝ) else 0)
      fun α₂ => by simp [flip]
    have hsum :
        (𝔼 α₂ : ↥Bᶜ → BitString r, if α₂ p₀ ⟨0, hr⟩ = o then (1 : ℝ) else 0) +
        (𝔼 α₂ : ↥Bᶜ → BitString r, if !α₂ p₀ ⟨0, hr⟩ = o then (1 : ℝ) else 0) = 1 := by
      rw [← expect_add_distrib]
      refine (expect_congr rfl fun α₂ _ => ?_).trans (Fintype.expect_const 1)
      cases α₂ p₀ ⟨0, hr⟩ <;> cases o <;> norm_num
    linarith
  have hbad_prob : execProb π B σ (B : Set (Fin ℓ)) ≤ 1 - γ := hπ B hB σ
  rw [execProb_eq_expect] at hbad_prob ⊢
  rw [Fintype.expect_equiv e _
    (fun p => if exec π' B σ' (e.symm p) = o then (1 : ℝ) else 0)
    fun α => by simp, Fintype.expect_prod_type]
  have hbound (α₁ : GoodTranscript k ℓ (fun _ => r) B) :
      (𝔼 α₂ : ↥Bᶜ → BitString r,
        if exec π' B σ' (e.symm (α₁, α₂)) = o then (1 : ℝ) else 0) ≤
      1 / 2 + (1 / 2) * if exec π B σ α₁ ∈ (B : Set (Fin ℓ)) then (1 : ℝ) else 0 := by
    by_cases hldr : exec π B σ α₁ ∈ B
    · have hmem : exec π B σ α₁ ∈ (B : Set (Fin ℓ)) := hldr
      simp only [hmem, ↓reduceIte, mul_one]
      have : (𝔼 α₂ : ↥Bᶜ → BitString r,
          if exec π' B σ' (e.symm (α₁, α₂)) = o then (1 : ℝ) else 0) ≤ 1 :=
        expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
      linarith
    · have hmem : exec π B σ α₁ ∉ (B : Set (Fin ℓ)) := hldr
      simp only [hmem, ↓reduceIte, mul_zero, add_zero, hgood α₁ hldr]
      exact le_rfl
  calc (𝔼 α₁ : GoodTranscript k ℓ (fun _ => r) B,
          𝔼 α₂ : ↥Bᶜ → BitString r,
            if exec π' B σ' (e.symm (α₁, α₂)) = o then (1 : ℝ) else 0)
      ≤ 𝔼 α₁ : GoodTranscript k ℓ (fun _ => r) B,
          (1 / 2 + (1 / 2) * if exec π B σ α₁ ∈ (B : Set (Fin ℓ)) then (1 : ℝ) else 0) :=
        expect_le_expect fun α₁ _ => hbound α₁
    _ = 1 / 2 + (1 / 2) * 𝔼 α₁ : GoodTranscript k ℓ (fun _ => r) B,
          (if exec π B σ α₁ ∈ (B : Set (Fin ℓ)) then (1 : ℝ) else 0) := by
        rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
    _ ≤ 1 - γ / 2 := by linarith

/-- **Coin flipping lower bounds imply leader election lower bounds**
(`cor: coin lb implies leader lb`, `sections/preliminaries.tex:144-147`): if every `(k + 1)`-round
coin flipping protocol over `ℓ` players with `r ≥ 1` bits per round can be `(1 - γ)`-biased by at
most `b` bad players, then for every `k`-round leader election protocol there exist at most `b` bad
players and a strategy electing a good leader with probability at most `2 * γ`. -/
theorem coin_lb_implies_leader_lb {k ℓ r b : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hlb : ∀ π' : UniformProtocol (k + 1) ℓ r Bool,
      ∃ B : Finset (Fin ℓ), #B ≤ b ∧ ∃ o : Bool, CanBiasProtocol π' B o (1 - γ))
    (π : UniformProtocol k ℓ r (Fin ℓ)) :
    ∃ B : Finset (Fin ℓ), #B ≤ b ∧ ∃ σ : Strategy k ℓ (fun _ => r) B,
      execProb π B σ ((B : Set (Fin ℓ))ᶜ) ≤ 2 * γ := by
  by_contra hno
  push Not at hno
  -- Since the set of pairs `(B, σ)` with `#B ≤ b` is finite, there exists `γ' > 2 * γ` such that
  -- every `(B, σ)` elects a good leader with probability at least `γ'`.
  let S : Finset (Σ B : Finset (Fin ℓ), Strategy k ℓ (fun _ => r) B) :=
    univ.filter fun p => #p.1 ≤ b
  have hS : S.Nonempty := ⟨⟨∅, fun _ _ p => False.elim (notMem_empty p.1 p.2)⟩, by simp [S]⟩
  obtain ⟨⟨B₀, σ₀⟩, hB₀mem, hmin⟩ :=
    exists_min_image S (fun p => execProb π p.1 p.2 ((p.1 : Set (Fin ℓ))ᶜ)) hS
  set γ' := execProb π B₀ σ₀ ((B₀ : Set (Fin ℓ))ᶜ)
  have hγ' : 2 * γ < γ' := hno B₀ (mem_filter.mp hB₀mem).2 σ₀
  have hres : IsLeaderElectionResilient π b γ' := by
    intro B hB σ
    have hcomp : execProb π B σ (B : Set (Fin ℓ)) +
        execProb π B σ ((B : Set (Fin ℓ))ᶜ) = 1 :=
      toOuterMeasure_toReal_add_compl _ _
    have hge : γ' ≤ execProb π B σ ((B : Set (Fin ℓ))ᶜ) :=
      hmin ⟨B, σ⟩ (mem_filter.mpr ⟨mem_univ _, hB⟩)
    linarith
  obtain ⟨π', hπ'⟩ := leader_to_coin_flip hr π hres
  obtain ⟨B, hB, o, σ', hσ'⟩ := hlb π'
  have hle := hπ' B hB σ' o
  linarith

/-! ### Strategy composition and monotonicity for multi-round protocols -/

/-- Fixing coalition `B` and strategy `σ` on `π` produces a new protocol on all `ℓ` players that
ignores the messages of players in `B`. -/
@[expose] def applyStrategy {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*}
    (π : Protocol k ℓ r Y) (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) : Protocol k ℓ r Y :=
  fun x => exec π B σ (fun i p => x i p.1)

/-- The unbiased probability of `applyStrategy π B σ` equals `execProb π B σ`. -/
theorem unbiasedProb_applyStrategy {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*}
    (π : Protocol k ℓ r Y) (B : Finset (Fin ℓ)) (σ : Strategy k ℓ r B) (E : Set Y) :
    unbiasedProb (applyStrategy π B σ) E = execProb π B σ E := by
  classical
  rw [unbiasedProb_eq_expect, execProb_eq_expect]
  let e : Transcript k ℓ r ≃
      GoodTranscript k ℓ r B × ((i : Fin k) → ↥B → BitString (r i)) :=
    { toFun := fun x => (fun i p => x i p.1, fun i p => x i p.1)
      invFun := fun uv i p => if h : p ∈ B then uv.2 i ⟨p, h⟩ else uv.1 i ⟨p, mem_compl.mpr h⟩
      left_inv := fun x => funext fun i => funext fun p => by by_cases h : p ∈ B <;> simp [h]
      right_inv := fun ⟨u, v⟩ => Prod.ext
        (funext fun i => funext fun ⟨p, hp⟩ => by simp [mem_compl.mp hp])
        (funext fun i => funext fun ⟨p, hp⟩ => by simp [hp]) }
  rw [Fintype.expect_equiv e _
    (fun uv => if exec π B σ uv.1 ∈ E then (1 : ℝ) else 0)
    fun x => by simp only [applyStrategy, e, Equiv.coe_fn_mk]; exact if_congr Iff.rfl rfl rfl,
    Fintype.expect_prod_type]
  refine expect_congr rfl fun α _ => by
    dsimp only
    exact (Fintype.expect_const _).trans (if_congr Iff.rfl rfl rfl)

/-- **Composition of adversarial strategies**: if `(B₁, σ₁)` yields `π₁ = applyStrategy π B₁ σ₁`,
and `(B₂, σ₂)` biases `π₁` into `E` with probability at least `p`, then `B₁ ∪ B₂` has a valid
adaptive strategy biasing `π` into `E` with probability at least `p`. -/
theorem protocol_bias_compose {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*}
    (π : Protocol k ℓ r Y) (B₁ B₂ : Finset (Fin ℓ))
    (σ₁ : Strategy k ℓ r B₁) (σ₂ : Strategy k ℓ r B₂) (E : Set Y) :
    ∃ σ : Strategy k ℓ r (B₁ ∪ B₂),
      execProb (applyStrategy π B₁ σ₁) B₂ σ₂ E ≤ execProb π (B₁ ∪ B₂) σ E := by
  classical
  -- Split `GoodTranscript k ℓ r B₂` into `(B₁ ∪ B₂)ᶜ` and `B₁ \ B₂`.
  let D := B₁ \ B₂
  let splitGood : GoodTranscript k ℓ r B₂ ≃
      GoodTranscript k ℓ r (B₁ ∪ B₂) × ((i : Fin k) → ↥D → BitString (r i)) :=
    { toFun := fun α =>
        (fun i p => α i ⟨p.1, mem_compl.mpr fun h => mem_compl.mp p.2 (mem_union_right _ h)⟩,
         fun i p => α i ⟨p.1, mem_compl.mpr (mem_sdiff.mp p.2).2⟩)
      invFun := fun uv i p =>
        if h : p.1 ∈ B₁ then uv.2 i ⟨p.1, mem_sdiff.mpr ⟨h, mem_compl.mp p.2⟩⟩
        else uv.1 i ⟨p.1, mem_compl.mpr (by simp [h, mem_compl.mp p.2])⟩
      left_inv := fun α => funext fun i => funext fun ⟨p, hp⟩ => by
        by_cases h : p ∈ B₁ <;> simp [h]
      right_inv := fun ⟨u, v⟩ => Prod.ext
        (funext fun i => funext fun ⟨p, hp⟩ => by
          have h1 : p ∉ B₁ := fun h => mem_compl.mp hp (mem_union_left _ h)
          simp [h1])
        (funext fun i => funext fun ⟨p, hp⟩ => by
          have h1 : p ∈ B₁ := (mem_sdiff.mp hp).1
          simp [h1]) }
  -- Average over `d : (i : Fin k) → ↥D → BitString (r i)` to find a fixed `d*`.
  have havg :
      execProb (applyStrategy π B₁ σ₁) B₂ σ₂ E =
        𝔼 d : (i : Fin k) → ↥D → BitString (r i),
          𝔼 α : GoodTranscript k ℓ r (B₁ ∪ B₂),
            if exec (applyStrategy π B₁ σ₁) B₂ σ₂ (splitGood.symm (α, d)) ∈ E then (1 : ℝ)
            else 0 := by
    rw [execProb_eq_expect,
      Fintype.expect_equiv splitGood _
        (fun uv => if exec (applyStrategy π B₁ σ₁) B₂ σ₂ (splitGood.symm uv) ∈ E then (1 : ℝ)
          else 0)
        fun α => by simp,
      Fintype.expect_prod_type, expect_comm]
  obtain ⟨d₀, -, hd₀⟩ := exists_max_image (univ : Finset ((i : Fin k) → ↥D → BitString (r i)))
    (fun d => 𝔼 α : GoodTranscript k ℓ r (B₁ ∪ B₂),
      if exec (applyStrategy π B₁ σ₁) B₂ σ₂ (splitGood.symm (α, d)) ∈ E then (1 : ℝ) else 0)
    univ_nonempty
  have hd₀_ge : execProb (applyStrategy π B₁ σ₁) B₂ σ₂ E ≤
      𝔼 α : GoodTranscript k ℓ r (B₁ ∪ B₂),
        if exec (applyStrategy π B₁ σ₁) B₂ σ₂ (splitGood.symm (α, d₀)) ∈ E then (1 : ℝ) else 0 := by
    rw [havg]
    exact expect_le univ_nonempty fun d _ => hd₀ d (mem_univ d)
  -- Build the combined adaptive strategy `σ` for `B₁ ∪ B₂` using `d₀` on `B₁ \ B₂`.
  let mkHist₂ (i : Fin k)
      (hist : (j : {j : Fin k // j ≤ i}) → ↥(B₁ ∪ B₂)ᶜ → BitString (r j.1)) :
      (j : {j : Fin k // j ≤ i}) → ↥B₂ᶜ → BitString (r j.1) :=
    fun j p =>
      if h : p.1 ∈ B₁ then d₀ j.1 ⟨p.1, mem_sdiff.mpr ⟨h, mem_compl.mp p.2⟩⟩
      else hist j ⟨p.1, mem_compl.mpr (by simp [h, mem_compl.mp p.2])⟩
  let mkHist₁ (i : Fin k)
      (hist : (j : {j : Fin k // j ≤ i}) → ↥(B₁ ∪ B₂)ᶜ → BitString (r j.1)) :
      (j : {j : Fin k // j ≤ i}) → ↥B₁ᶜ → BitString (r j.1) :=
    fun j p =>
      if h : p.1 ∈ B₂ then
        σ₂ j.1 (fun t => mkHist₂ i hist ⟨t.1, t.2.trans j.2⟩) ⟨p.1, h⟩
      else hist j ⟨p.1, mem_compl.mpr (by simp [h, mem_compl.mp p.2])⟩
  let σ : Strategy k ℓ r (B₁ ∪ B₂) := fun i hist p =>
    if h1 : p.1 ∈ B₁ then σ₁ i (mkHist₁ i hist) ⟨p.1, h1⟩
    else σ₂ i (mkHist₂ i hist) ⟨p.1, (mem_union.mp p.2).resolve_left h1⟩
  refine ⟨σ, hd₀_ge.trans_eq ?_⟩
  rw [execProb_eq_expect]
  refine expect_congr rfl fun α _ => ?_
  have htr : mergeTranscript (B₁ ∪ B₂) σ α =
      mergeTranscript B₁ σ₁ (fun i p => mergeTranscript B₂ σ₂ (splitGood.symm (α, d₀)) i p.1) := by
    funext i p
    simp only [mergeTranscript]
    by_cases hp1 : p ∈ B₁
    · have hp12 : p ∈ B₁ ∪ B₂ := mem_union_left B₂ hp1
      simp only [hp12, ↓reduceDIte, hp1, σ]
      congr 1
      funext ⟨j, hji⟩ q
      simp only [mkHist₁]
      by_cases hq2 : q.1 ∈ B₂
      · simp only [hq2, ↓reduceDIte]
        congr 1
      · simp only [hq2, ↓reduceDIte, splitGood, Equiv.coe_fn_symm_mk]
        have hq1 : q.1 ∉ B₁ := mem_compl.mp q.2
        simp [hq1]
    · by_cases hp2 : p ∈ B₂
      · have hp12 : p ∈ B₁ ∪ B₂ := mem_union_right B₁ hp2
        simp only [hp12, ↓reduceDIte, hp1, σ, hp2]
        congr 1
      · have hp12 : p ∉ B₁ ∪ B₂ := by simp [hp1, hp2]
        simp [hp12, hp1, hp2, splitGood]
  simp only [exec, applyStrategy, htr]
  exact if_congr Iff.rfl rfl rfl

/-- **Monotonicity of protocol biasing**: a larger coalition `B' ⊇ B` can achieve at least the
same success probability. -/
theorem protocol_bias_mono {k ℓ : ℕ} {r : Fin k → ℕ} {Y : Type*}
    (π : Protocol k ℓ r Y) {B B' : Finset (Fin ℓ)} (hBB' : B ⊆ B')
    (σ : Strategy k ℓ r B) (E : Set Y) :
    ∃ σ' : Strategy k ℓ r B', execProb π B σ E ≤ execProb π B' σ' E := by
  classical
  let D := B' \ B
  let splitG : GoodTranscript k ℓ r B ≃
      GoodTranscript k ℓ r B' × ((i : Fin k) → ↥D → BitString (r i)) :=
    { toFun := fun α =>
        (fun i p => α i ⟨p.1, mem_compl.mpr fun h => mem_compl.mp p.2 (hBB' h)⟩,
         fun i p => α i ⟨p.1, mem_compl.mpr (mem_sdiff.mp p.2).2⟩)
      invFun := fun uv i p =>
        if h : p.1 ∈ B' then uv.2 i ⟨p.1, mem_sdiff.mpr ⟨h, mem_compl.mp p.2⟩⟩
        else uv.1 i ⟨p.1, mem_compl.mpr h⟩
      left_inv := fun α => funext fun i => funext fun ⟨p, hp⟩ => by
        by_cases h : p ∈ B' <;> simp [h]
      right_inv := fun ⟨u, v⟩ => Prod.ext
        (funext fun i => funext fun ⟨p, hp⟩ => by simp [mem_compl.mp hp])
        (funext fun i => funext fun ⟨p, hp⟩ => by simp [(mem_sdiff.mp hp).1]) }
  have havg :
      execProb π B σ E =
        𝔼 d : (i : Fin k) → ↥D → BitString (r i),
          𝔼 α : GoodTranscript k ℓ r B',
            if exec π B σ (splitG.symm (α, d)) ∈ E then (1 : ℝ) else 0 := by
    rw [execProb_eq_expect,
      Fintype.expect_equiv splitG _
        (fun uv => if exec π B σ (splitG.symm uv) ∈ E then (1 : ℝ) else 0)
        fun α => by simp,
      Fintype.expect_prod_type, expect_comm]
  obtain ⟨d₀, -, hd₀⟩ := exists_max_image (univ : Finset ((i : Fin k) → ↥D → BitString (r i)))
    (fun d => 𝔼 α : GoodTranscript k ℓ r B',
      if exec π B σ (splitG.symm (α, d)) ∈ E then (1 : ℝ) else 0)
    univ_nonempty
  let mkHist (i : Fin k) (hist : (j : {j : Fin k // j ≤ i}) → ↥B'ᶜ → BitString (r j.1)) :
      (j : {j : Fin k // j ≤ i}) → ↥Bᶜ → BitString (r j.1) :=
    fun j p =>
      if h : p.1 ∈ B' then d₀ j.1 ⟨p.1, mem_sdiff.mpr ⟨h, mem_compl.mp p.2⟩⟩
      else hist j ⟨p.1, mem_compl.mpr h⟩
  let σ' : Strategy k ℓ r B' := fun i hist p =>
    if h : p.1 ∈ B then σ i (mkHist i hist) ⟨p.1, h⟩
    else d₀ i ⟨p.1, mem_sdiff.mpr ⟨p.2, h⟩⟩
  refine ⟨σ', ?_⟩
  have hle : execProb π B σ E ≤
      𝔼 α : GoodTranscript k ℓ r B',
        if exec π B σ (splitG.symm (α, d₀)) ∈ E then (1 : ℝ) else 0 := by
    rw [havg]; exact expect_le univ_nonempty fun d _ => hd₀ d (mem_univ d)
  refine hle.trans_eq ?_
  rw [execProb_eq_expect]
  refine expect_congr rfl fun α _ => ?_
  have htr : mergeTranscript B' σ' α = mergeTranscript B σ (splitG.symm (α, d₀)) := by
    funext i p
    simp only [mergeTranscript]
    by_cases hpB : p ∈ B
    · simp only [hBB' hpB, ↓reduceDIte, hpB, σ']
      congr 1
    · by_cases hpB' : p ∈ B'
      · simp [hpB', hpB, σ', splitG]
      · simp [hpB', hpB, splitG]
  simp only [exec, htr]
  exact if_congr Iff.rfl rfl rfl

/-- Flatten a round's `ℓ` players × `r` bits into `Fin (ℓ * r) → Bool`. -/
@[expose] def flattenRound {ℓ r : ℕ} : (Fin ℓ → BitString r) ≃ (Fin (ℓ * r) → Bool) :=
  (Equiv.curry (Fin ℓ) (Fin r) Bool).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

/-- Players controlling at least one bit in a bit-level coalition `S ⊆ Fin (ℓ * r)`. -/
@[expose] def playersOfBits {ℓ r : ℕ} (S : Finset (Fin (ℓ * r))) : Finset (Fin ℓ) :=
  S.image fun k => (finProdFinEquiv.symm k).1

/-- The number of players controlling `S` is at most `#S`. -/
theorem card_playersOfBits_le {ℓ r : ℕ} (S : Finset (Fin (ℓ * r))) :
    #(playersOfBits S) ≤ #S := card_image_le

/-- If a bit-level coalition `S ⊆ Fin (ℓ * r)` can `p`-bias `f ∘ flattenRound.symm` towards `o`,
then the player-level coalition `playersOfBits S` (and any superset `B ⊇ playersOfBits S`) has a
single-round strategy biasing `f` towards `o` with probability at least `p`. -/
theorem exists_round_strategy_of_canBiasBool {ℓ r : ℕ} (f : (Fin ℓ → BitString r) → Bool)
    (S : Finset (Fin (ℓ * r))) {B : Finset (Fin ℓ)} (hSB : playersOfBits S ⊆ B)
    (o : Bool) {p : ℝ}
    (hbias : CanBiasBool (fun z => f (flattenRound.symm z)) S o p) :
    ∃ A : (↥Bᶜ → BitString r) → (↥B → BitString r),
      p ≤ 𝔼 y : ↥Bᶜ → BitString r,
        if f (fun q => if h : q ∈ B then A y ⟨q, h⟩ else y ⟨q, mem_compl.mpr h⟩) = o
        then (1 : ℝ) else 0 := by
  classical
  -- Enlarge `S` to all bits owned by players in `B`.
  let S' : Finset (Fin (ℓ * r)) := univ.filter fun k => (finProdFinEquiv.symm k).1 ∈ B
  have hSS' : S ⊆ S' := fun k hk => mem_filter.mpr ⟨mem_univ k, hSB (mem_image_of_mem _ hk)⟩
  have hmemS' (q : Fin ℓ) (j : Fin r) : finProdFinEquiv (q, j) ∈ S' ↔ q ∈ B := by
    simp only [S', mem_filter, mem_univ, true_and, finProdFinEquiv.symm_apply_apply]
  rw [canBiasBool_iff_expect_biasFunc] at hbias
  have hbias' : CanBiasBool (fun z => f (flattenRound.symm z)) S' o p :=
    (canBiasBool_iff_expect_biasFunc _ _ _ _).mpr (hbias.trans (expect_biasFunc_mono _ hSS' o))
  obtain ⟨A', hA'⟩ := hbias'
  -- Equivalence between `(↥S'ᶜ → Bool)` and `(↥Bᶜ → BitString r)`.
  let eGood : (↥S'ᶜ → Bool) ≃ (↥Bᶜ → BitString r) :=
    { toFun := fun y q j =>
        y ⟨finProdFinEquiv (q.1, j), mem_compl.mpr (by rw [hmemS']; exact mem_compl.mp q.2)⟩
      invFun := fun y k =>
        y ⟨(finProdFinEquiv.symm k.1).1, mem_compl.mpr (by
          have hk := mem_compl.mp k.2
          simpa [S'] using hk)⟩ (finProdFinEquiv.symm k.1).2
      left_inv := fun y => funext fun ⟨k, hk⟩ => congrArg y (Subtype.ext (by
        exact finProdFinEquiv.apply_symm_apply k))
      right_inv := fun y => funext fun ⟨q, hq⟩ => funext fun j => by
        simp only [finProdFinEquiv.symm_apply_apply] }
  let A : (↥Bᶜ → BitString r) → (↥B → BitString r) := fun y q j =>
    A' (eGood.symm y) ⟨finProdFinEquiv (q.1, j), (hmemS' q.1 j).mpr q.2⟩
  refine ⟨A, hA'.trans_eq ?_⟩
  refine Fintype.expect_equiv eGood _ _ fun y => ?_
  have hfl : flattenRound.symm (fun k =>
      if h : k ∈ S' then A' y ⟨k, h⟩ else y ⟨k, mem_compl.mpr h⟩) =
      fun q => if h : q ∈ B then A (eGood y) ⟨q, h⟩ else eGood y ⟨q, mem_compl.mpr h⟩ := by
    funext q j
    change (if h : finProdFinEquiv (q, j) ∈ S' then A' y ⟨finProdFinEquiv (q, j), h⟩
      else y ⟨finProdFinEquiv (q, j), mem_compl.mpr h⟩) = _
    by_cases hq : q ∈ B
    · have hk : finProdFinEquiv (q, j) ∈ S' := (hmemS' q j).mpr hq
      simp [hq, hk, A]
    · have hk : finProdFinEquiv (q, j) ∉ S' := by rwa [hmemS']
      simp [hq, hk, eGood]
  simp [hfl]

/-- **Combining a `(k)`-round prefix strategy with a last-round biasing map**: for a `(k + 1)`-round
protocol `π`, suppose `(B_I, σ_I)` biases the first `k` rounds into an event `Good` with
probability `p₁`, and for every prefix transcript `α ∈ Good`, `B_last` can bias the induced
round-`(k+1)` function `π_α` towards `o` with probability `p₂`. Then `B_I ∪ B_last` has a
`(k + 1)`-round strategy biasing `π` towards `o` with probability at least `p₁ * p₂`. -/
theorem protocol_bias_combine_last_round {k ℓ : ℕ} {r : Fin (k + 1) → ℕ}
    (π : Protocol (k + 1) ℓ r Bool)
    (Good : Set (Transcript k ℓ (fun i => r i.castSucc)))
    (B_I B_last : Finset (Fin ℓ))
    (σ_I : Strategy k ℓ (fun i => r i.castSucc) B_I)
    (o : Bool) {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂)
    (hI : p₁ ≤ execProb (id : Protocol k ℓ (fun i => r i.castSucc) _) B_I σ_I Good)
    (hlast : ∀ α ∈ Good,
      ∃ A : (↥(B_I ∪ B_last)ᶜ → BitString (r (Fin.last k))) →
            (↥(B_I ∪ B_last) → BitString (r (Fin.last k))),
        p₂ ≤ 𝔼 y : ↥(B_I ∪ B_last)ᶜ → BitString (r (Fin.last k)),
          if π (Fin.snoc α (fun q =>
              if h : q ∈ B_I ∪ B_last then A y ⟨q, h⟩ else y ⟨q, mem_compl.mpr h⟩)) = o
          then (1 : ℝ) else 0) :
    CanBiasProtocol π (B_I ∪ B_last) o (p₁ * p₂) := by
  classical
  set B := B_I ∪ B_last
  obtain ⟨σ_pre, hσ_pre⟩ := protocol_bias_mono (id : Protocol k ℓ (fun i => r i.castSucc) _)
    (subset_union_left (s₁ := B_I) (s₂ := B_last)) σ_I Good
  have hpre : p₁ ≤ execProb (id : Protocol k ℓ (fun i => r i.castSucc) _) B σ_pre Good :=
    hI.trans hσ_pre
  let chooseA (α : Transcript k ℓ (fun j => r j.castSucc)) :
      (↥Bᶜ → BitString (r (Fin.last k))) → (↥B → BitString (r (Fin.last k))) :=
    if hα : α ∈ Good then (hlast α hα).choose else fun _ _ _ => false
  let σ : Strategy (k + 1) ℓ r B := fun i =>
    Fin.lastCases
      (motive := fun i =>
        ((j : {j : Fin (k + 1) // j ≤ i}) → ↥Bᶜ → BitString (r j.1)) → ↥B → BitString (r i))
      (fun hist =>
        let α_good : GoodTranscript k ℓ (fun j => r j.castSucc) B := fun j =>
          hist ⟨j.castSucc, Fin.le_last _⟩
        chooseA (mergeTranscript B σ_pre α_good) (hist ⟨Fin.last k, le_rfl⟩))
      (fun i' hist =>
        σ_pre i' (fun j => hist ⟨j.1.castSucc, Fin.mk_le_mk.mpr j.2⟩))
      i
  refine ⟨σ, ?_⟩
  let snocG (α₁ : GoodTranscript k ℓ (fun j => r j.castSucc) B)
      (α₂ : ↥Bᶜ → BitString (r (Fin.last k))) : GoodTranscript (k + 1) ℓ r B :=
    Fin.snoc (α := fun i => ↥Bᶜ → BitString (r i)) α₁ α₂
  let e : GoodTranscript (k + 1) ℓ r B ≃
      GoodTranscript k ℓ (fun j => r j.castSucc) B × (↥Bᶜ → BitString (r (Fin.last k))) :=
    { toFun := fun α => (fun j => α j.castSucc, α (Fin.last k))
      invFun := fun p => snocG p.1 p.2
      left_inv := fun α => Fin.snoc_init_self α
      right_inv := fun ⟨α₁, α₂⟩ => Prod.ext (funext fun i => by simp [snocG]) (by simp [snocG]) }
  have he_symm (α₁ : GoodTranscript k ℓ (fun j => r j.castSucc) B)
      (α₂ : ↥Bᶜ → BitString (r (Fin.last k))) :
      e.symm (α₁, α₂) = snocG α₁ α₂ := rfl
  have htr_init (α₁ : GoodTranscript k ℓ (fun j => r j.castSucc) B)
      (α₂ : ↥Bᶜ → BitString (r (Fin.last k))) (j : Fin k) :
      mergeTranscript B σ (snocG α₁ α₂) j.castSucc = mergeTranscript B σ_pre α₁ j := by
    funext p
    dsimp only [mergeTranscript]
    split_ifs with hp
    · change (σ j.castSucc (fun l => snocG α₁ α₂ l.1)) ⟨p, hp⟩ = _
      simp only [σ, Fin.lastCases_castSucc, snocG, Fin.snoc_castSucc]
    · simp only [snocG, Fin.snoc_castSucc]
  have htr_last (α₁ : GoodTranscript k ℓ (fun j => r j.castSucc) B)
      (α₂ : ↥Bᶜ → BitString (r (Fin.last k)))
      (hgood : mergeTranscript B σ_pre α₁ ∈ Good) :
      mergeTranscript B σ (snocG α₁ α₂) (Fin.last k) =
        fun q => if h : q ∈ B then (hlast _ hgood).choose α₂ ⟨q, h⟩
          else α₂ ⟨q, mem_compl.mpr h⟩ := by
    funext q
    dsimp only [mergeTranscript]
    split_ifs with hq
    · change (σ (Fin.last k) (fun l => snocG α₁ α₂ l.1)) ⟨q, hq⟩ = _
      simp only [σ, Fin.lastCases_last, snocG, Fin.snoc_castSucc, Fin.snoc_last]
      change chooseA (mergeTranscript B σ_pre α₁) α₂ ⟨q, hq⟩ = _
      simp only [chooseA, hgood, ↓reduceDIte]
    · simp only [snocG, Fin.snoc_last]
  rw [execProb_eq_expect, Fintype.expect_equiv e _
    (fun uv => if exec π B σ (e.symm uv) = o then (1 : ℝ) else 0)
    fun α => by simp, Fintype.expect_prod_type]
  rw [execProb_eq_expect] at hpre
  calc p₁ * p₂
      ≤ (𝔼 α₁ : GoodTranscript k ℓ (fun j => r j.castSucc) B,
          if mergeTranscript B σ_pre α₁ ∈ Good then (1 : ℝ) else 0) * p₂ :=
        mul_le_mul_of_nonneg_right hpre hp₂
    _ = 𝔼 α₁ : GoodTranscript k ℓ (fun j => r j.castSucc) B,
          (if mergeTranscript B σ_pre α₁ ∈ Good then (1 : ℝ) else 0) * p₂ := by
        rw [expect_mul]
    _ ≤ 𝔼 α₁ : GoodTranscript k ℓ (fun j => r j.castSucc) B,
          𝔼 α₂ : ↥Bᶜ → BitString (r (Fin.last k)),
            if exec π B σ (e.symm (α₁, α₂)) = o then (1 : ℝ) else 0 := by
        refine expect_le_expect fun α₁ _ => ?_
        by_cases hgood : mergeTranscript B σ_pre α₁ ∈ Good
        · simp only [hgood, ↓reduceIte, one_mul]
          refine (hlast _ hgood).choose_spec.trans_eq (expect_congr rfl fun α₂ _ => ?_)
          have hsnoc : mergeTranscript B σ (e.symm (α₁, α₂)) =
              Fin.snoc (mergeTranscript B σ_pre α₁)
                (fun q => if h : q ∈ B then (hlast _ hgood).choose α₂ ⟨q, h⟩
                  else α₂ ⟨q, mem_compl.mpr h⟩) := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · rw [he_symm, Fin.snoc_last, htr_last α₁ α₂ hgood]
            · intro j; rw [he_symm, Fin.snoc_castSucc, htr_init α₁ α₂ j]
          simp [exec, hsnoc]
        · simp only [hgood, ↓reduceIte, zero_mul]
          exact expect_nonneg fun _ _ => by split_ifs <;> norm_num

end Papers.arxiv_2504_01856
