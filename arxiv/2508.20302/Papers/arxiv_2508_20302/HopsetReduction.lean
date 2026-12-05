module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_20302.OnePhase

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Graph Hopset Reduction to Shallow Graphs (Theorem 3.1)

Formalizes Section 3.2's multi-epoch reduction (`main.tex:375-384`, `main.tex:503-528`), showing
that a shallow-graph hopset oracle `A₀` on `λ h`-hopbound graphs implies a general-graph hopset
algorithm with `O(log_λ n)` epochs, `((1 + ε)^{O(log_λ² n)}, h)` hopset quality with high
probability `≥ 1 - 1 / n^c`, exact general-`a` and small-`a` size bounds, and `Õ(1)` sequential
oracle calls with `Õ(m + S(m) + n)` additional work and `Õ(λ h)` additional depth.

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.hopsetLambdaConst`: explicit threshold `c₀`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.epochCount`: epoch count `T_ep = ⌈log_{λ'} n⌉ + 1`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.oneEpochHopsetPMF`: single epoch over `J` scale phases.
- `Papers.«arxiv-2508.20302».WeightedDigraph.hopsetReductionPMF`: full Theorem 3.1 algorithm.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.lamPrime_ge_two_and_cube_ge`: `λ' ≥ 2` and `λ ≤ λ'³`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.oneEpochHopsetPMF_spec`: single-epoch invariants and
  `1 - (1 / 2)^R` path shortcutting across all `J` scales.
- `Papers.«arxiv-2508.20302».WeightedDigraph.hopsetReduction_spec`: **Theorem 3.1**
  (`lem:hopsetreduction`).
- `Papers.«arxiv-2508.20302».WeightedDigraph.hopsetReduction_subpoly_prefactor`: `n^δ`
  specialization of the general-`a` prefactor when `λ'` is super-polylogarithmic (`main.tex:520`).
-/

public section

namespace Papers.arxiv_2508_20302

open Cslib.Probability.PMF
open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Walk-Lifting and Parameter-Regime Helpers -/

/-- Transport a walk across a definitional/propositional graph equality preserving hoplength
and weight. -/
theorem walk_cast_eq {G₁ G₂ : WeightedDigraph V} (h : G₁ = G₂) {u v : V} (p : Walk G₁ u v) :
    ∃ q : Walk G₂ u v, q.hopLength = p.hopLength ∧ q.weight = p.weight := by
  subst h
  exact ⟨p, rfl, rfl⟩

/-- Lift a walk in `G` to `G.union H` preserving hoplength and not increasing weight. -/
theorem walk_lift_union_left {G H : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    ∃ q : Walk (G.union H) u v, q.hopLength = p.hopLength ∧ q.weight ≤ p.weight := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl, le_rfl⟩
  | cons hadj rest ih =>
    obtain ⟨q, hlen, hwt⟩ := ih
    refine ⟨Walk.cons (adj_union_left hadj) q, by simp [hlen], ?_⟩
    have hle : ((G.union H).edgeLen (adj_union_left hadj) : ℕ) ≤ (G.edgeLen hadj : ℕ) :=
      edgeLen_union_le_left (H := H) hadj
    simp only [Walk.weight_cons]; omega

/-- Lift a walk in `G.union E₁` to `G.union (E₁.union E₂)` preserving hoplength and not
increasing weight. -/
theorem walk_lift_union_assoc_left {G E₁ E₂ : WeightedDigraph V} {u v : V}
    (p : Walk (G.union E₁) u v) :
    ∃ q : Walk (G.union (E₁.union E₂)) u v, q.hopLength = p.hopLength ∧ q.weight ≤ p.weight := by
  rw [← union_assoc]
  exact walk_lift_union_left p

/-- Lift a walk in `G.union E₂` to `G.union (E₁.union E₂)` preserving hoplength and not
increasing weight. -/
theorem walk_lift_union_assoc_right {G E₁ E₂ : WeightedDigraph V} {u v : V}
    (p : Walk (G.union E₂) u v) :
    ∃ q : Walk (G.union (E₁.union E₂)) u v, q.hopLength = p.hopLength ∧ q.weight ≤ p.weight := by
  rw [union_comm E₁ E₂, ← union_assoc]
  exact walk_lift_union_left p

/-- Explicit constant `c₀ = 14,000,000` in Theorem 3.1's `λ ≥ c₀ (log n)³ (1 / ε² + 1)`
condition (`main.tex:376`), ensuring `λ' ≥ 2` and `λ ≤ λ'³` (hence `log_{λ'} n ≤ 3 log_λ n`). -/
@[expose]
def hopsetLambdaConst : ℝ := 14000000

/-- For `n ≥ 9`, `lam ≥ 9`, `eps > 0`, and `lam ≥ c₀ * (log n)^3 * (1 / eps^2 + 1)`, the
effective reduction factor `λ' = lamPrime n 1 lam eps` satisfies `2 ≤ λ'`, `λ ≤ λ'³`, and
`log n / log λ' ≤ 3 * (log n / log λ)` (`main.tex:515`). -/
theorem lamPrime_ge_two_and_cube_ge {n lam : ℕ} {eps : ℝ}
    (hn : 9 ≤ n) (hlam : 9 ≤ lam) (heps : 0 < eps)
    (hcond : hopsetLambdaConst * (Real.log (n : ℝ)) ^ 3 * (1 / eps ^ 2 + 1) ≤ (lam : ℝ)) :
    2 ≤ lamPrime n 1 lam eps ∧
    (lam : ℝ) ≤ (lamPrime n 1 lam eps) ^ 3 ∧
    Real.log (n : ℝ) / Real.log (lamPrime n 1 lam eps) ≤
      3 * (Real.log (n : ℝ) / Real.log (lam : ℝ)) := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog3 : (2 : ℝ) / 3 ≤ Real.log 3 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      have : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; ring
    have h1 : Real.log 9 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 9) (by exact_mod_cast hn : (9 : ℝ) ≤ n)
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hmin_pos : 0 < min eps 1 := lt_min heps zero_lt_one
  have hmin_prod1 : (1 : ℝ) ≤ min eps 1 * (1 / eps ^ 2 + 1) := by
    by_cases h1 : eps ≤ 1
    · rw [min_eq_left h1]
      have hsq : eps ^ 2 ≤ eps := by nlinarith
      have hinv : 1 ≤ eps * (1 / eps ^ 2) := by
        have hpos : 0 < eps ^ 2 := by positivity
        rw [mul_one_div, one_le_div hpos]
        exact hsq
      nlinarith
    · push Not at h1
      rw [min_eq_right h1.le, one_mul]
      have : (0 : ℝ) ≤ 1 / eps ^ 2 := by positivity
      linarith
  have hmin_cube : (1 : ℝ) ≤ (min eps 1) ^ 3 * (1 / eps ^ 2 + 1) ^ 2 := by
    by_cases h1 : eps ≤ 1
    · rw [min_eq_left h1]
      have h0 : 0 ≤ 1 / eps ^ 2 := by positivity
      have hge : (1 / eps ^ 2) ^ 2 ≤ (1 / eps ^ 2 + 1) ^ 2 := by nlinarith
      have hmul : eps ^ 3 * (1 / eps ^ 2) ^ 2 = 1 / eps := by field_simp
      have hinv : (1 : ℝ) ≤ 1 / eps := (one_le_div heps).mpr h1
      have hstep : eps ^ 3 * (1 / eps ^ 2) ^ 2 ≤ eps ^ 3 * (1 / eps ^ 2 + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      linarith
    · push Not at h1
      rw [min_eq_right h1.le, one_pow, one_mul]
      have : (0 : ℝ) ≤ 1 / eps ^ 2 := by positivity
      nlinarith
  have hden_eq : (14400 * ((1 + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) =
      57600 * (Real.log (n : ℝ)) ^ 2 := by norm_num
  have hden_pos : 0 < 57600 * (Real.log (n : ℝ)) ^ 2 := by positivity
  have hlp_eq : lamPrime n 1 lam eps =
      min eps 1 * (lam : ℝ) / (57600 * (Real.log (n : ℝ)) ^ 2) := by
    rw [lamPrime_eq, hden_eq]
  have hge2 : 2 ≤ lamPrime n 1 lam eps := by
    rw [hlp_eq, le_div_iff₀ hden_pos]
    have hlog_sq_le_cb : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith
    have hmul1 : hopsetLambdaConst * (Real.log (n : ℝ)) ^ 3 *
        (min eps 1 * (1 / eps ^ 2 + 1)) ≤ min eps 1 * (lam : ℝ) := by
      have := mul_le_mul_of_nonneg_left hcond hmin_pos.le
      linarith
    have hmul2 : hopsetLambdaConst * (Real.log (n : ℝ)) ^ 3 ≤
        hopsetLambdaConst * (Real.log (n : ℝ)) ^ 3 * (min eps 1 * (1 / eps ^ 2 + 1)) := by
      have : 0 ≤ hopsetLambdaConst * (Real.log (n : ℝ)) ^ 3 := by
        unfold hopsetLambdaConst; positivity
      nlinarith
    unfold hopsetLambdaConst at hmul1 hmul2
    nlinarith
  have hcube : (lam : ℝ) ≤ (lamPrime n 1 lam eps) ^ 3 := by
    rw [hlp_eq, div_pow, le_div_iff₀ (by positivity)]
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
    have hsq_bound : (57600 : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 6 ≤
        (min eps 1) ^ 3 * (lam : ℝ) ^ 2 := by
      have hlam_sq : (hopsetLambdaConst * (Real.log (n : ℝ)) ^ 3 * (1 / eps ^ 2 + 1)) ^ 2 ≤
          (lam : ℝ) ^ 2 := by
        have hlhs_nn : 0 ≤ hopsetLambdaConst * (Real.log (n : ℝ)) ^ 3 * (1 / eps ^ 2 + 1) := by
          unfold hopsetLambdaConst; positivity
        nlinarith
      have hmul : (min eps 1) ^ 3 *
            (hopsetLambdaConst * (Real.log (n : ℝ)) ^ 3 * (1 / eps ^ 2 + 1)) ^ 2 ≤
          (min eps 1) ^ 3 * (lam : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hlam_sq (by positivity)
      have hrew : (min eps 1) ^ 3 *
            (hopsetLambdaConst * (Real.log (n : ℝ)) ^ 3 * (1 / eps ^ 2 + 1)) ^ 2 =
          hopsetLambdaConst ^ 2 * (Real.log (n : ℝ)) ^ 6 *
            ((min eps 1) ^ 3 * (1 / eps ^ 2 + 1) ^ 2) := by ring
      have hconst : (57600 : ℝ) ^ 3 ≤ hopsetLambdaConst ^ 2 := by
        unfold hopsetLambdaConst; norm_num
      have hlog6_nn : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 6 := by positivity
      have hstep1 : (57600 : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 6 ≤
          hopsetLambdaConst ^ 2 * (Real.log (n : ℝ)) ^ 6 :=
        mul_le_mul_of_nonneg_right hconst hlog6_nn
      have hstep2 : hopsetLambdaConst ^ 2 * (Real.log (n : ℝ)) ^ 6 ≤
          hopsetLambdaConst ^ 2 * (Real.log (n : ℝ)) ^ 6 *
            ((min eps 1) ^ 3 * (1 / eps ^ 2 + 1) ^ 2) := by
        have hpos2 : 0 ≤ hopsetLambdaConst ^ 2 * (Real.log (n : ℝ)) ^ 6 := by
          unfold hopsetLambdaConst; positivity
        nlinarith
      linarith
    have hfinal := mul_le_mul_of_nonneg_right hsq_bound hlam_pos.le
    calc (lam : ℝ) * (57600 * Real.log (n : ℝ) ^ 2) ^ 3
        = ((57600 : ℝ) ^ 3 * Real.log (n : ℝ) ^ 6) * (lam : ℝ) := by ring
      _ ≤ ((min eps 1) ^ 3 * (lam : ℝ) ^ 2) * (lam : ℝ) := hfinal
      _ = (min eps 1 * (lam : ℝ)) ^ 3 := by ring
  refine ⟨hge2, hcube, ?_⟩
  have hlog_lp_pos : 0 < Real.log (lamPrime n 1 lam eps) := Real.log_pos (by linarith)
  have hlog_lam_pos : 0 < Real.log (lam : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < lam) : (1 : ℝ) < lam)
  have hlog_le : Real.log (lam : ℝ) ≤ 3 * Real.log (lamPrime n 1 lam eps) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < lam) : (0 : ℝ) < lam) hcube
    rw [Real.log_pow] at h1
    simpa using h1
  rw [div_le_iff₀ hlog_lp_pos]
  have hmul : Real.log (n : ℝ) * Real.log (lam : ℝ) ≤
      Real.log (n : ℝ) * (3 * Real.log (lamPrime n 1 lam eps)) :=
    mul_le_mul_of_nonneg_left hlog_le hlog_pos.le
  have heq : 3 * (Real.log (n : ℝ) / Real.log (lam : ℝ)) * Real.log (lamPrime n 1 lam eps) =
      (Real.log (n : ℝ) * (3 * Real.log (lamPrime n 1 lam eps))) / Real.log (lam : ℝ) := by ring
  rw [heq, le_div_iff₀ hlog_lam_pos]
  exact hmul

/-- Number of epochs `T_ep = ⌈log n / log λ'⌉ + 1`. -/
noncomputable def epochCount (n : ℕ) (lam' : ℝ) : ℕ :=
  Nat.ceil (Real.log (n : ℝ) / Real.log lam') + 1

/-- Properties of `epochCount`: `1 ≤ T_ep`, `T_ep ≤ 5 * max 1 (log n / log λ)`, and
`n ≤ λ' ^ T_ep`. -/
theorem epochCount_spec {n lam : ℕ} {lam' : ℝ}
    (hn : 9 ≤ n) (hlam : 9 ≤ lam) (hge2 : 2 ≤ lam') (hcube : (lam : ℝ) ≤ lam' ^ 3) :
    1 ≤ epochCount n lam' ∧
    (epochCount n lam' : ℝ) ≤ 5 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) ∧
    (n : ℝ) ≤ lam' ^ epochCount n lam' := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  have hlog_lp_pos : 0 < Real.log lam' := Real.log_pos (by linarith)
  have hlog_lam_pos : 0 < Real.log (lam : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < lam) : (1 : ℝ) < lam)
  have hlog_ratio : Real.log (n : ℝ) / Real.log lam' ≤
      3 * (Real.log (n : ℝ) / Real.log (lam : ℝ)) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < lam) : (0 : ℝ) < lam) hcube
    rw [Real.log_pow] at h1
    have hlog_le : Real.log (lam : ℝ) ≤ 3 * Real.log lam' := by simpa using h1
    rw [div_le_iff₀ hlog_lp_pos]
    have hmul : Real.log (n : ℝ) * Real.log (lam : ℝ) ≤
        Real.log (n : ℝ) * (3 * Real.log lam') :=
      mul_le_mul_of_nonneg_left hlog_le hlog_n_pos.le
    have heq : 3 * (Real.log (n : ℝ) / Real.log (lam : ℝ)) * Real.log lam' =
        (Real.log (n : ℝ) * (3 * Real.log lam')) / Real.log (lam : ℝ) := by ring
    rw [heq, le_div_iff₀ hlog_lam_pos]
    exact hmul
  refine ⟨by simp [epochCount], ?_, ?_⟩
  · have hceil : ((Nat.ceil (Real.log (n : ℝ) / Real.log lam') : ℕ) : ℝ) <
        Real.log (n : ℝ) / Real.log lam' + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog_n_pos.le hlog_lp_pos.le)
    have hmax1 : (1 : ℝ) ≤ max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) := le_max_left _ _
    have hmax2 : Real.log (n : ℝ) / Real.log (lam : ℝ) ≤
        max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) := le_max_right _ _
    simp only [epochCount, Nat.cast_add, Nat.cast_one]
    linarith
  · have hceil_ge : Real.log (n : ℝ) / Real.log lam' ≤ (epochCount n lam' : ℝ) := by
      have h1 := Nat.le_ceil (Real.log (n : ℝ) / Real.log lam')
      simp only [epochCount, Nat.cast_add, Nat.cast_one]
      linarith
    have hlog_le : Real.log (n : ℝ) ≤ (epochCount n lam' : ℝ) * Real.log lam' :=
      (div_le_iff₀ hlog_lp_pos).mp hceil_ge
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hn_pos] at hexp
    have hpow : Real.exp ((epochCount n lam' : ℝ) * Real.log lam') = lam' ^ epochCount n lam' := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]
    rwa [hpow] at hexp

/-- Hopbound recurrence across `k` epochs: `H_0 = n`, `H_{k+1} = H_k / λ' + h`. -/
noncomputable def epochHopBound (n h : ℕ) (lam' : ℝ) : ℕ → ℝ
  | 0 => (n : ℝ)
  | k + 1 => epochHopBound n h lam' k / lam' + (h : ℝ)

/-- Base case of `epochHopBound`. -/
theorem epochHopBound_zero (n h : ℕ) (lam' : ℝ) :
    epochHopBound n h lam' 0 = (n : ℝ) := by
  rfl

/-- Step case of `epochHopBound`. -/
theorem epochHopBound_succ (n h : ℕ) (lam' : ℝ) (k : ℕ) :
    epochHopBound n h lam' (k + 1) = epochHopBound n h lam' k / lam' + (h : ℝ) := by
  rfl

/-- Closed-form upper bound on `epochHopBound` for `lam' ≥ 2`:
`epochHopBound n h lam' k ≤ n / lam'^k + 2 * h * (1 - (1 / lam')^k) ≤ n / lam'^k + 2 * h`. -/
theorem epochHopBound_le (n h : ℕ) {lam' : ℝ} (hge2 : 2 ≤ lam') (k : ℕ) :
    epochHopBound n h lam' k ≤ (n : ℝ) / lam' ^ k + 2 * (h : ℝ) := by
  have hstrong : epochHopBound n h lam' k ≤
      (n : ℝ) / lam' ^ k + 2 * (h : ℝ) * (1 - (1 / lam') ^ k) := by
    have hpos : 0 < lam' := by linarith
    induction k with
    | zero => simp [epochHopBound]
    | succ k ih =>
      simp only [epochHopBound]
      have hstep : epochHopBound n h lam' k / lam' ≤
          ((n : ℝ) / lam' ^ k + 2 * (h : ℝ) * (1 - (1 / lam') ^ k)) / lam' :=
        div_le_div_of_nonneg_right ih hpos.le
      have hdiv_pow : (n : ℝ) / lam' ^ k / lam' = (n : ℝ) / lam' ^ (k + 1) := by
        rw [pow_succ, div_div]
      have hinv_le : 1 / lam' ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
      have halg : 2 * (h : ℝ) * (1 - (1 / lam') ^ k) / lam' + (h : ℝ) =
          2 * (h : ℝ) * (1 - (1 / lam') ^ (k + 1)) - (h : ℝ) * (1 - 2 * (1 / lam')) := by
        rw [pow_succ]
        field_simp
        ring
      have hrem : 0 ≤ (h : ℝ) * (1 - 2 * (1 / lam')) := mul_nonneg hh_nn (by linarith)
      rw [add_div, hdiv_pow] at hstep
      linarith
  have hpow_nn : (0 : ℝ) ≤ (1 / lam') ^ k := by positivity
  have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- After `T_ep = epochCount n lam'` epochs, `epochHopBound n h lam' T_ep ≤ 2 * h + 1`. -/
theorem epochHopBound_final_le {n lam h : ℕ} {lam' : ℝ}
    (hn : 9 ≤ n) (hlam : 9 ≤ lam) (hge2 : 2 ≤ lam') (hcube : (lam : ℝ) ≤ lam' ^ 3) :
    epochHopBound n h lam' (epochCount n lam') ≤ 2 * (h : ℝ) + 1 := by
  have hle := epochHopBound_le n h hge2 (epochCount n lam')
  have hpow_ge := (epochCount_spec hn hlam hge2 hcube).2.2
  have hdiv1 : (n : ℝ) / lam' ^ epochCount n lam' ≤ 1 :=
    (div_le_one (by positivity)).mpr hpow_ge
  linarith

/-- Number of independent LDD repetitions `R = O((c + 3) log n + log T_ep)` per phase needed to
union-bound over all `n²` vertex pairs and `T_ep` epochs with failure probability `≤ 1 / n^c`. -/
noncomputable def repCount (n T_ep c : ℕ) : ℕ :=
  Nat.ceil (((c + 3 : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log 2) +
    Real.log ((T_ep + 1 : ℕ) : ℝ) / Real.log 2) + 1

/-- `repCount` is always at least `1`. -/
theorem one_le_repCount (n T_ep c : ℕ) : 1 ≤ repCount n T_ep c := by
  simp [repCount]

/-- High-probability amplification bound: `n² * T_ep * (1 / 2)^R ≤ 1 / n^c`. -/
theorem repCount_pow_half_le {n T_ep : ℕ} (c : ℕ) (hn : 9 ≤ n) :
    (n : ℝ) ^ 2 * (T_ep : ℝ) * (1 / 2 : ℝ) ^ repCount n T_ep c ≤ 1 / (n : ℝ) ^ c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  have hR_ge : ((c + 3 : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log 2) +
      Real.log ((T_ep + 1 : ℕ) : ℝ) / Real.log 2 ≤ (repCount n T_ep c : ℝ) := by
    set X : ℝ := ((c + 3 : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log 2) +
      Real.log ((T_ep + 1 : ℕ) : ℝ) / Real.log 2
    have h1 : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
    change X ≤ ((Nat.ceil X + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hlog_prod : Real.log (((T_ep + 1 : ℕ) : ℝ) * (n : ℝ) ^ (c + 3)) ≤
      (repCount n T_ep c : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_right hR_ge hlog2_pos.le
    have hsimp : (((c + 3 : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log 2) +
        Real.log ((T_ep + 1 : ℕ) : ℝ) / Real.log 2) * Real.log 2 =
        ((c + 3 : ℕ) : ℝ) * Real.log (n : ℝ) + Real.log ((T_ep + 1 : ℕ) : ℝ) := by
      field_simp
    linarith
  have hpow2_ge : ((T_ep + 1 : ℕ) : ℝ) * (n : ℝ) ^ (c + 3) ≤ (2 : ℝ) ^ repCount n T_ep c := by
    have hexp := Real.exp_le_exp.mpr hlog_prod
    rw [Real.exp_log (by positivity)] at hexp
    have h2 : Real.exp ((repCount n T_ep c : ℝ) * Real.log 2) = (2 : ℝ) ^ repCount n T_ep c := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rwa [h2] at hexp
  have hT_le : (T_ep : ℝ) * (n : ℝ) ^ (c + 2) ≤ ((T_ep + 1 : ℕ) : ℝ) * (n : ℝ) ^ (c + 3) := by
    have h1 : (T_ep : ℝ) ≤ ((T_ep + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ T_ep
    have h2 : (n : ℝ) ^ (c + 2) ≤ (n : ℝ) ^ (c + 3) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpow_ge : (T_ep : ℝ) * (n : ℝ) ^ (c + 2) ≤ (2 : ℝ) ^ repCount n T_ep c :=
    le_trans hT_le hpow2_ge
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (n : ℝ) ^ 2 * (T_ep : ℝ) * (n : ℝ) ^ c
      = (T_ep : ℝ) * (n : ℝ) ^ (c + 2) := by rw [pow_add]; ring
    _ ≤ (2 : ℝ) ^ repCount n T_ep c := hpow_ge
    _ = 1 * (2 : ℝ) ^ repCount n T_ep c := by ring

/-- Number of scale phases `J` per epoch needed to cover every intermediate path length-to-hop
ratio `ℓ(p) / |p| ∈ [1, (1 + ε)^{T_ep * (T_DAG + 2)} * n * N]`. -/
noncomputable def scalePhaseCount (n N T_ep T_DAG : ℕ) (eps : ℝ) : ℕ :=
  Nat.ceil (((T_ep * (T_DAG + 2) : ℕ) : ℝ) * Real.log (1 + eps) / Real.log 2 +
    Real.log ((n * max 1 N : ℕ) : ℝ) / Real.log 2) + 1

/-- Every positive walk with weight at most `(1 + ε)^{T_ep * (T_DAG + 2)} * (n * N)` falls into
some scale bucket `j < scalePhaseCount n N T_ep T_DAG eps`. -/
theorem exists_scale_index {n N T_ep T_DAG hp w : ℕ} {eps : ℝ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (heps : 0 < eps) (hplen : 1 ≤ hp) (hplew : hp ≤ w)
    (hw_le : (w : ℝ) ≤ (1 + eps) ^ (T_ep * (T_DAG + 2)) * ((n * N : ℕ) : ℝ)) :
    ∃ j < scalePhaseCount n N T_ep T_DAG eps,
      (hp : ℝ) * (2 : ℝ) ^ j ≤ (w : ℝ) ∧ (w : ℝ) ≤ (hp : ℝ) * (2 : ℝ) ^ (j + 1) := by
  have hhp_pos : (0 : ℝ) < (hp : ℝ) := by exact_mod_cast hplen
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set r : ℝ := (w : ℝ) / (hp : ℝ)
  have hr1 : (1 : ℝ) ≤ r := (one_le_div hhp_pos).mpr (by exact_mod_cast hplew)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hlogr_nn : 0 ≤ Real.log r / Real.log 2 :=
    div_nonneg (Real.log_nonneg hr1) hlog2_pos.le
  set j : ℕ := Nat.floor (Real.log r / Real.log 2)
  have hj_le : (j : ℝ) ≤ Real.log r / Real.log 2 := Nat.floor_le hlogr_nn
  have hj_lt : Real.log r / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow_lo : (2 : ℝ) ^ j ≤ r := by
    have h1 : (j : ℝ) * Real.log 2 ≤ Real.log r := (le_div_iff₀ hlog2_pos).mp hj_le
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hr_pos] at h2
    have h3 : Real.exp ((j : ℝ) * Real.log 2) = (2 : ℝ) ^ j := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rwa [h3] at h2
  have hpow_hi : r ≤ (2 : ℝ) ^ (j + 1) := by
    have h1 : Real.log r ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_add, Nat.cast_one]
      exact ((div_lt_iff₀ hlog2_pos).mp hj_lt).le
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hr_pos] at h2
    have h3 : Real.exp (((j + 1 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (j + 1) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rwa [h3] at h2
  have hmaxN : max 1 N = N := max_eq_right hN
  have hr_le_max : r ≤ (1 + eps) ^ (T_ep * (T_DAG + 2)) * ((n * max 1 N : ℕ) : ℝ) := by
    rw [hmaxN]
    have h1 : r ≤ (w : ℝ) := div_le_self (Nat.cast_nonneg w) (by exact_mod_cast hplen)
    exact le_trans h1 hw_le
  have hj_lt_J : j < scalePhaseCount n N T_ep T_DAG eps := by
    have hlog_le : Real.log r ≤
        ((T_ep * (T_DAG + 2) : ℕ) : ℝ) * Real.log (1 + eps) +
          Real.log ((n * max 1 N : ℕ) : ℝ) := by
      have h1 := Real.log_le_log hr_pos hr_le_max
      have hnN_pos : (0 : ℝ) < ((n * max 1 N : ℕ) : ℝ) := by
        have : 0 < n * max 1 N := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast this
      rw [Real.log_mul (by positivity) (ne_of_gt hnN_pos), Real.log_pow] at h1
      exact h1
    have hdiv_le : Real.log r / Real.log 2 ≤
        ((T_ep * (T_DAG + 2) : ℕ) : ℝ) * Real.log (1 + eps) / Real.log 2 +
          Real.log ((n * max 1 N : ℕ) : ℝ) / Real.log 2 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_le hlog2_pos.le
    have hceil := Nat.le_ceil (((T_ep * (T_DAG + 2) : ℕ) : ℝ) * Real.log (1 + eps) / Real.log 2 +
      Real.log ((n * max 1 N : ℕ) : ℝ) / Real.log 2)
    have hjR : (j : ℝ) < (scalePhaseCount n N T_ep T_DAG eps : ℝ) := by
      simp only [scalePhaseCount, Nat.cast_add, Nat.cast_one]
      linarith
    exact_mod_cast hjR
  refine ⟨j, hj_lt_J, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hpow_lo hhp_pos.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hhp_pos)] at h
  · have h := mul_le_mul_of_nonneg_left hpow_hi hhp_pos.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hhp_pos)] at h

/-! ### Single-Epoch Multi-Scale Hopset Construction -/

/-- Recursive parallel composition of scale phases `0, 1, ..., J - 1` on `G` (`main.tex:445`). -/
noncomputable def oneEpochHopsetPMF [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) (deg R : ℕ) : ℕ → PMF (WeightedDigraph V × ParCost)
  | 0 => PMF.pure (empty V, ParCost.zero)
  | j + 1 =>
    (oneEpochHopsetPMF oracle G deg R j).bind fun acc ↦
    (onePhasePMF oracle G deg j R).map fun cur ↦
      (acc.1.union cur.1, ParCost.par acc.2 cur.2)

/-- Specification of `oneEpochHopsetPMF oracle G deg R J`: deterministic distance preservation,
size bounds, parallel cost bounds, and `1 - (1 / 2)^R` path shortcutting for every walk covered by
some scale `j < J`. -/
theorem oneEpochHopsetPMF_spec [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) {deg : ℕ} (R J : ℕ)
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (heps : 0 < eps) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd_le : lam * h / 2 ≤ Fintype.card V ^ deg) :
    let T_DAG := dagIters (groupFactor lam h) (Fintype.card V)
    let μ := oneEpochHopsetPMF oracle G deg R J
    (∀ res ∈ μ.support,
      (∀ u v : V, G.dist u v ≤ (G.union res.1).dist u v) ∧
      (res.1.edgeCount : ℝ) ≤ (J : ℝ) * ((R : ℝ) * (2 * (G.nonIsolated.card : ℝ) +
        (1 + a) ^ T_DAG * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) +
          (T_DAG : ℝ) * b))) ∧
      (a * (T_DAG : ℝ) ≤ 1 →
        (res.1.edgeCount : ℝ) ≤ (J : ℝ) * ((R : ℝ) * (2 * (G.nonIsolated.card : ℝ) +
          3 * (T_DAG : ℝ) * (a * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ)) + b)))) ∧
      res.2.seqOracleCalls ≤ J * (R * T_DAG) ∧
      res.2.maxOracleEdges ≤ res.1.edgeCount + G.edgeCount + 2 * G.nonIsolated.card ∧
      res.2.addWork ≤ J * (R * ((lddLevels (Fintype.card V) + 1) *
        (4 * lddSampleCount (Fintype.card V) deg * (G.edgeCount + Fintype.card V)))) ∧
      res.2.addDepth ≤ (lddLevels (Fintype.card V) + 1) * (lam * h / 2 + 1)) ∧
    (∀ {u v : V} (p : Walk G u v),
      1 ≤ p.hopLength →
      (∃ j < J, (p.hopLength : ℝ) * (2 : ℝ) ^ j ≤ (p.weight : ℝ) ∧
        (p.weight : ℝ) ≤ (p.hopLength : ℝ) * (2 : ℝ) ^ (j + 1)) →
      (μ.toOuterMeasure {res | ¬∃ q : Walk (G.union res.1) u v,
        (q.hopLength : ℝ) ≤
          (p.hopLength : ℝ) / lamPrime (Fintype.card V) deg lam eps + (h : ℝ) ∧
        (q.weight : ℝ) ≤ (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ)}).toReal ≤
        (1 / 2 : ℝ) ^ R) := by
  intro T_DAG
  induction J with
  | zero =>
    dsimp only [oneEpochHopsetPMF]
    constructor
    · intro res hres
      rw [PMF.mem_support_pure_iff] at hres
      subst hres
      refine ⟨fun u v ↦ by simp, by simp, fun _ ↦ by simp, by simp [ParCost.zero],
        by simp [ParCost.zero], by simp [ParCost.zero], by simp [ParCost.zero]⟩
    · rintro u v p _ ⟨j, hj, _⟩
      omega
  | succ k ih =>
    have hph := onePhasePMF_spec oracle G k R hn hlam hh heps ha hb hd_le
    dsimp only [oneEpochHopsetPMF]
    constructor
    · intro res hres
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
      rcases hres with ⟨acc, hacc, cur, hcur, rfl⟩
      obtain ⟨hd1, hgen1, hsm1, hcal1, hmax1, hwk1, hdp1⟩ := ih.1 acc hacc
      obtain ⟨hd2, hgen2, hsm2, hcal2, hmax2, hwk2, hdp2⟩ := hph.1 cur hcur
      have hed_le : (acc.1.union cur.1).edgeCount ≤ acc.1.edgeCount + cur.1.edgeCount :=
        edgeCount_union_le acc.1 cur.1
      have hed_leR : ((acc.1.union cur.1).edgeCount : ℝ) ≤
          (acc.1.edgeCount : ℝ) + (cur.1.edgeCount : ℝ) := by exact_mod_cast hed_le
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine dist_le_dist_union_of_edge_ge fun {x y} hxy ↦ ?_
        rcases edgeLen_union_eq_left_or_right hxy with ⟨hL, heq⟩ | ⟨hR, heq⟩
        · rw [heq]; exact le_trans (hd1 x y) (le_trans (dist_union_le_right G acc.1 x y)
            (dist_le_edgeLen hL))
        · rw [heq]; exact le_trans (hd2 x y) (le_trans (dist_union_le_right G cur.1 x y)
            (dist_le_edgeLen hR))
      · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
      · intro haT
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [hsm1 haT, hsm2 haT]
      · simp only [ParCost.par]
        rw [Nat.add_mul, Nat.one_mul]
        dsimp only [T_DAG] at hcal1 ⊢
        omega
      · simp only [ParCost.par]
        have hl := edgeCount_le_union_left acc.1 cur.1
        have hr := edgeCount_le_union_right acc.1 cur.1
        omega
      · simp only [ParCost.par]
        rw [Nat.add_mul, Nat.one_mul]
        dsimp only [T_DAG] at hcal1 ⊢
        omega
      · simp only [ParCost.par]
        exact max_le hdp1 hdp2
    · intro u v p hplen ⟨j, hj, hlo, hhi⟩
      set Ebad : Set (WeightedDigraph V × ParCost) :=
        {res | ¬∃ q : Walk (G.union res.1) u v,
          (q.hopLength : ℝ) ≤
            (p.hopLength : ℝ) / lamPrime (Fintype.card V) deg lam eps + (h : ℝ) ∧
          (q.weight : ℝ) ≤ (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ)}
      by_cases hjk : j < k
      · trans (((oneEpochHopsetPMF oracle G deg R k).toOuterMeasure Ebadᶜᶜ).toReal + 0)
        · rw [compl_compl]
          have hstep := toOuterMeasure_bind_failure_toReal_le
            (oneEpochHopsetPMF oracle G deg R k)
            (fun acc ↦ (onePhasePMF oracle G deg k R).map fun cur ↦
              (acc.1.union cur.1, ParCost.par acc.2 cur.2))
            Ebadᶜ Ebad (error := 0) le_rfl (by
              intro acc _ hgood
              have hex : ∃ q : Walk (G.union acc.1) u v,
                  (q.hopLength : ℝ) ≤
                    (p.hopLength : ℝ) / lamPrime (Fintype.card V) deg lam eps + (h : ℝ) ∧
                  (q.weight : ℝ) ≤ (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ) := by
                simpa [Ebad] using hgood
              obtain ⟨q, hql, hqw⟩ := hex
              have hzero : ((onePhasePMF oracle G deg k R).map fun cur ↦
                  (acc.1.union cur.1, ParCost.par acc.2 cur.2)).toOuterMeasure Ebad = 0 := by
                rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_zero_iff,
                  Set.disjoint_left]
                intro cur _ hfail
                obtain ⟨q', hq'l, hq'w⟩ := walk_lift_union_assoc_left (E₂ := cur.1) q
                have hq'wR : (q'.weight : ℝ) ≤ (q.weight : ℝ) := by exact_mod_cast hq'w
                exact hfail ⟨q', by rw [hq'l]; exact hql, le_trans hq'wR hqw⟩
              rw [hzero, ENNReal.toReal_zero])
          simpa only [compl_compl] using hstep
        · rw [compl_compl, add_zero]
          exact ih.2 p hplen ⟨j, hjk, hlo, hhi⟩
      · have hjeq : j = k := by omega
        subst hjeq
        have hstep := toOuterMeasure_bind_failure_toReal_le
          (oneEpochHopsetPMF oracle G deg R j)
          (fun acc ↦ (onePhasePMF oracle G deg j R).map fun cur ↦
            (acc.1.union cur.1, ParCost.par acc.2 cur.2))
          Set.univ Ebad (error := (1 / 2 : ℝ) ^ R) (by positivity) (by
            intro acc _ _
            rw [PMF.toOuterMeasure_map_apply]
            have hsub : (fun cur : WeightedDigraph V × ParCost ↦
                (acc.1.union cur.1, ParCost.par acc.2 cur.2)) ⁻¹' Ebad ⊆ Ebad := by
              intro cur hfail hgood
              obtain ⟨q, hql, hqw⟩ := hgood
              obtain ⟨q', hq'l, hq'w⟩ := walk_lift_union_assoc_right (E₁ := acc.1) q
              have hq'wR : (q'.weight : ℝ) ≤ (q.weight : ℝ) := by exact_mod_cast hq'w
              exact hfail ⟨q', by rw [hq'l]; exact hql, le_trans hq'wR hqw⟩
            exact le_trans
              (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                (((onePhasePMF oracle G deg j R).toOuterMeasure).mono hsub))
              (hph.2 p hplen hlo hhi))
        simpa only [Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero,
          zero_add] using hstep

/-! ### Multi-Epoch Hopset Reduction (Theorem 3.1, `lem:hopsetreduction`) -/

/-- Sequential composition of `k` epochs starting from `G₀`, accumulating hopset edges and
sequential `ParCost` (`main.tex:503-513`). -/
noncomputable def hopsetEpochsPMF [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G₀ : WeightedDigraph V) (deg J R : ℕ) : ℕ → PMF (WeightedDigraph V × ParCost)
  | 0 => PMF.pure (empty V, ParCost.zero)
  | k + 1 =>
    (hopsetEpochsPMF oracle G₀ deg J R k).bind fun acc ↦
    (oneEpochHopsetPMF oracle (G₀.union acc.1) deg R J).map fun ep ↦
      (acc.1.union ep.1, ParCost.seq acc.2 ep.2)

/-- Full randomized general-graph hopset reduction algorithm of **Theorem 3.1**
(`lem:hopsetreduction`, `main.tex:375-384`):
- If `|V| - 1 ≤ λ * h`, calls `oracle.run 1 G` directly (1 call, exact `1 + ε` stretch).
- Otherwise (`λ * h / 2 < |V|`, so `deg = 1`), runs `T_ep = epochCount |V| λ'` epochs of
  `J = scalePhaseCount` scale phases and `R = repCount` independent repetitions, followed by one
  final call to `oracle` (whenever the `T_ep`-epoch graph has `α_ep`-approx hopbound `λ * h`, which
  occurs with probability `≥ 1 - 1 / n^c`) to bring the hopbound down to exact `h`. -/
noncomputable def hopsetReductionPMF [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) (N c : ℕ) : PMF (WeightedDigraph V × ParCost) := by
  classical
  exact
    let n := Fintype.card V
    if n - 1 ≤ lam * h then
      PMF.pure (oracle.run 1 G, ParCost.oracleCall G.edgeCount)
    else
      let T_DAG := dagIters (groupFactor lam h) n
      let lam' := lamPrime n 1 lam eps
      let T_ep := epochCount n lam'
      let J := scalePhaseCount n N T_ep T_DAG eps
      let R := repCount n T_ep c
      let α_ep := (1 + eps) ^ (T_ep * (T_DAG + 2))
      (hopsetEpochsPMF oracle G 1 J R T_ep).map fun acc ↦
        if (G.union acc.1).HasApproxHopbound α_ep (lam * h) then
          let E_fin := oracle.run α_ep (G.union acc.1)
          (acc.1.union E_fin,
            ParCost.seq acc.2 (ParCost.oracleCall (G.union acc.1).edgeCount))
        else
          acc

/-- Finite union bound over a `Finset` of bad events for any `PMF`. -/
theorem pmf_toOuterMeasure_exists_finset_le {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (bad : ι → Set α) {B : ℝ} (hbad : ∀ i ∈ s, (μ.toOuterMeasure (bad i)).toReal ≤ B) :
    (μ.toOuterMeasure {a | ∃ i ∈ s, a ∈ bad i}).toReal ≤ (s.card : ℝ) * B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : {a : α | ∃ i ∈ (∅ : Finset ι), a ∈ bad i} = ∅ := by ext a; simp
    rw [he, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    simp
  | @insert i s hi ih =>
    have hunion : {a : α | ∃ j ∈ insert i s, a ∈ bad j} =
        bad i ∪ {a : α | ∃ j ∈ s, a ∈ bad j} := by
      ext a; simp [Finset.mem_insert]
    rw [hunion, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 : μ.toOuterMeasure (bad i ∪ {a : α | ∃ j ∈ s, a ∈ bad j}) ≤
        μ.toOuterMeasure (bad i) + μ.toOuterMeasure {a : α | ∃ j ∈ s, a ∈ bad j} :=
      MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _
    have hnt1 := toOuterMeasure_ne_top μ (bad i)
    have hnt2 := toOuterMeasure_ne_top μ {a : α | ∃ j ∈ s, a ∈ bad j}
    have h2 : (μ.toOuterMeasure (bad i ∪ {a : α | ∃ j ∈ s, a ∈ bad j})).toReal ≤
        (μ.toOuterMeasure (bad i)).toReal +
          (μ.toOuterMeasure {a : α | ∃ j ∈ s, a ∈ bad j}).toReal := by
      simpa only [ENNReal.toReal_add hnt1 hnt2] using
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hnt1, hnt2⟩) h1
    have hi_le := hbad i (Finset.mem_insert_self i s)
    have hs_le := ih fun j hj ↦ hbad j (Finset.mem_insert_of_mem hj)
    linarith

/-- Deterministic invariants of `hopsetEpochsPMF` after `k` epochs. -/
private theorem hopsetEpochsPMF_det [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G₀ : WeightedDigraph V) {deg : ℕ} (J R k : ℕ)
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (heps : 0 < eps) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd_le : lam * h / 2 ≤ Fintype.card V ^ deg) :
    let n := Fintype.card V
    let T_DAG := dagIters (groupFactor lam h) n
    let K : ℝ := 1 + 9 * (J : ℝ) * (R : ℝ) * (1 + a) ^ T_DAG
    let α_s : ℝ := 3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * a
    let β_s : ℝ := (J : ℝ) * (R : ℝ) * (8 * (n : ℝ) + 3 * (T_DAG : ℝ) * b)
    ∀ res ∈ (hopsetEpochsPMF oracle G₀ deg J R k).support,
      (∀ u v : V, G₀.dist u v ≤ (G₀.union res.1).dist u v) ∧
      ((G₀.union res.1).edgeCount : ℝ) ≤
        K ^ k * ((G₀.edgeCount : ℝ) + (k : ℝ) * (T_DAG : ℝ) * b) ∧
      (a * (T_DAG : ℝ) ≤ 1 →
        (res.1.edgeCount : ℝ) ≤
          ((1 + α_s) ^ k - 1) * (G₀.edgeCount : ℝ) + (k : ℝ) * (1 + α_s) ^ k * β_s) ∧
      res.2.seqOracleCalls ≤ k * (J * (R * T_DAG)) ∧
      res.2.maxOracleEdges ≤ 2 * res.1.edgeCount + G₀.edgeCount + 2 * n ∧
      res.2.addWork ≤ k * (J * (R * ((lddLevels n + 1) *
        (4 * lddSampleCount n deg * (res.1.edgeCount + G₀.edgeCount + n))))) ∧
      res.2.addDepth ≤ k * ((lddLevels n + 1) * (lam * h / 2 + 1)) := by
  intro n T_DAG K α_s β_s
  have hK_ge1 : (1 : ℝ) ≤ K := by
    have : 0 ≤ 9 * (J : ℝ) * (R : ℝ) * (1 + a) ^ T_DAG := by positivity
    linarith
  have hαs_nn : 0 ≤ α_s := by positivity
  have hβs_nn : 0 ≤ β_s := by positivity
  induction k with
  | zero =>
    intro res hres
    simp only [hopsetEpochsPMF, PMF.mem_support_pure_iff] at hres
    subst hres
    refine ⟨fun u v ↦ by simp, by simp, fun _ ↦ by simp, by simp [ParCost.zero],
      by simp [ParCost.zero], by simp [ParCost.zero], by simp [ParCost.zero]⟩
  | succ k ih =>
    intro res hres
    simp only [hopsetEpochsPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
    rcases hres with ⟨acc, hacc, ep, hep, rfl⟩
    obtain ⟨hd1, hgen1, hsm1, hcal1, hmax1, hwk1, hdp1⟩ := ih acc hacc
    have hepspec := oneEpochHopsetPMF_spec oracle (G₀.union acc.1) R J hn hlam hh heps ha hb hd_le
    obtain ⟨hd2, hgen2, hsm2, hcal2, hmax2, hwk2, hdp2⟩ := hepspec.1 ep hep
    have hunion_eq : G₀.union (acc.1.union ep.1) = (G₀.union acc.1).union ep.1 :=
      (union_assoc G₀ acc.1 ep.1).symm
    have hni_le_n : (G₀.union acc.1).nonIsolated.card ≤ n :=
      (card_nonIsolated_le_min (G₀.union acc.1)).1
    have hni_le_2m : (G₀.union acc.1).nonIsolated.card ≤ 2 * (G₀.union acc.1).edgeCount :=
      (card_nonIsolated_le_min (G₀.union acc.1)).2
    have hacc_le_u : acc.1.edgeCount ≤ (acc.1.union ep.1).edgeCount :=
      edgeCount_le_union_left acc.1 ep.1
    have hep_le_u : ep.1.edgeCount ≤ (acc.1.union ep.1).edgeCount :=
      edgeCount_le_union_right acc.1 ep.1
    have hm_acc_le : (G₀.union acc.1).edgeCount ≤ acc.1.edgeCount + G₀.edgeCount := by
      rw [add_comm]; exact edgeCount_union_le G₀ acc.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      rw [hunion_eq]
      exact le_trans (hd1 u v) (hd2 u v)
    · have hu_le : ((G₀.union (acc.1.union ep.1)).edgeCount : ℝ) ≤
          ((G₀.union acc.1).edgeCount : ℝ) + (ep.1.edgeCount : ℝ) := by
        rw [hunion_eq]
        exact_mod_cast edgeCount_union_le (G₀.union acc.1) ep.1
      have hni2R : ((G₀.union acc.1).nonIsolated.card : ℝ) ≤
          2 * ((G₀.union acc.1).edgeCount : ℝ) := by exact_mod_cast hni_le_2m
      have hpow1 : (1 : ℝ) ≤ (1 + a) ^ T_DAG := one_le_pow₀ (by linarith)
      have hep_bound : (ep.1.edgeCount : ℝ) ≤
          9 * (J : ℝ) * (R : ℝ) * (1 + a) ^ T_DAG *
            (((G₀.union acc.1).edgeCount : ℝ) + (T_DAG : ℝ) * b) := by
        have hinner : 2 * ((G₀.union acc.1).nonIsolated.card : ℝ) +
            (1 + a) ^ T_DAG * (((G₀.union acc.1).edgeCount : ℝ) +
              2 * ((G₀.union acc.1).nonIsolated.card : ℝ) + (T_DAG : ℝ) * b) ≤
            9 * (1 + a) ^ T_DAG * (((G₀.union acc.1).edgeCount : ℝ) + (T_DAG : ℝ) * b) := by
          have hm_nn : (0 : ℝ) ≤ ((G₀.union acc.1).edgeCount : ℝ) := Nat.cast_nonneg _
          have h4m : 2 * ((G₀.union acc.1).nonIsolated.card : ℝ) ≤
              4 * (1 + a) ^ T_DAG * ((G₀.union acc.1).edgeCount : ℝ) := by nlinarith
          have h5m : (1 + a) ^ T_DAG * (((G₀.union acc.1).edgeCount : ℝ) +
                2 * ((G₀.union acc.1).nonIsolated.card : ℝ) + (T_DAG : ℝ) * b) ≤
              (1 + a) ^ T_DAG * (5 * ((G₀.union acc.1).edgeCount : ℝ) + (T_DAG : ℝ) * b) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have htb_nn : (0 : ℝ) ≤ (1 + a) ^ T_DAG * ((T_DAG : ℝ) * b) := by positivity
          nlinarith
        have hJR_nn : (0 : ℝ) ≤ (J : ℝ) * (R : ℝ) := by positivity
        calc (ep.1.edgeCount : ℝ)
            ≤ (J : ℝ) * ((R : ℝ) * (2 * ((G₀.union acc.1).nonIsolated.card : ℝ) +
                (1 + a) ^ T_DAG * (((G₀.union acc.1).edgeCount : ℝ) +
                  2 * ((G₀.union acc.1).nonIsolated.card : ℝ) + (T_DAG : ℝ) * b))) := hgen2
          _ = (J : ℝ) * (R : ℝ) * (2 * ((G₀.union acc.1).nonIsolated.card : ℝ) +
                (1 + a) ^ T_DAG * (((G₀.union acc.1).edgeCount : ℝ) +
                  2 * ((G₀.union acc.1).nonIsolated.card : ℝ) + (T_DAG : ℝ) * b)) := by ring
          _ ≤ (J : ℝ) * (R : ℝ) * (9 * (1 + a) ^ T_DAG *
                (((G₀.union acc.1).edgeCount : ℝ) + (T_DAG : ℝ) * b)) :=
              mul_le_mul_of_nonneg_left hinner hJR_nn
          _ = 9 * (J : ℝ) * (R : ℝ) * (1 + a) ^ T_DAG *
                (((G₀.union acc.1).edgeCount : ℝ) + (T_DAG : ℝ) * b) := by ring
      have hK_step : ((G₀.union (acc.1.union ep.1)).edgeCount : ℝ) ≤
          K * ((G₀.union acc.1).edgeCount : ℝ) + K * ((T_DAG : ℝ) * b) := by
        have htb_nn : (0 : ℝ) ≤ (T_DAG : ℝ) * b := by positivity
        have hK_eq : K = 1 + 9 * (J : ℝ) * (R : ℝ) * (1 + a) ^ T_DAG := rfl
        nlinarith
      have hKk : K ≤ K ^ (k + 1) := by
        rw [pow_succ]
        have h1 : (1 : ℝ) ≤ K ^ k := one_le_pow₀ hK_ge1
        nlinarith
      have h1 := mul_le_mul_of_nonneg_left hgen1 (by linarith : 0 ≤ K)
      have h2 : K * ((T_DAG : ℝ) * b) ≤ K ^ (k + 1) * ((T_DAG : ℝ) * b) :=
        mul_le_mul_of_nonneg_right hKk (by positivity)
      calc ((G₀.union (acc.1.union ep.1)).edgeCount : ℝ)
          ≤ K * (K ^ k * ((G₀.edgeCount : ℝ) + (k : ℝ) * (T_DAG : ℝ) * b)) +
              K ^ (k + 1) * ((T_DAG : ℝ) * b) := by linarith
        _ = K ^ (k + 1) * ((G₀.edgeCount : ℝ) + ((k + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b) := by
            rw [pow_succ, Nat.cast_add, Nat.cast_one]; ring
    · intro haT
      have hsm_ep := hsm2 haT
      have hniR : ((G₀.union acc.1).nonIsolated.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hni_le_n
      have hmR : ((G₀.union acc.1).edgeCount : ℝ) ≤ (G₀.edgeCount : ℝ) + (acc.1.edgeCount : ℝ) := by
        exact_mod_cast (by omega : (G₀.union acc.1).edgeCount ≤ G₀.edgeCount + acc.1.edgeCount)
      have h3aTn : 3 * (T_DAG : ℝ) * (a * (2 * (n : ℝ))) ≤ 6 * (n : ℝ) := by
        have : 6 * (a * (T_DAG : ℝ)) * (n : ℝ) ≤ 6 * 1 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
        linarith
      have hep_lin : (ep.1.edgeCount : ℝ) ≤
          α_s * ((G₀.edgeCount : ℝ) + (acc.1.edgeCount : ℝ)) + β_s := by
        have hinner : 2 * ((G₀.union acc.1).nonIsolated.card : ℝ) +
            3 * (T_DAG : ℝ) * (a * (((G₀.union acc.1).edgeCount : ℝ) +
              2 * ((G₀.union acc.1).nonIsolated.card : ℝ)) + b) ≤
            3 * (T_DAG : ℝ) * a * ((G₀.edgeCount : ℝ) + (acc.1.edgeCount : ℝ)) +
              (8 * (n : ℝ) + 3 * (T_DAG : ℝ) * b) := by
          have h1 : a * (((G₀.union acc.1).edgeCount : ℝ) +
                2 * ((G₀.union acc.1).nonIsolated.card : ℝ)) ≤
              a * (((G₀.edgeCount : ℝ) + (acc.1.edgeCount : ℝ)) + 2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) ha
          have h2 : 3 * (T_DAG : ℝ) * (a * (((G₀.union acc.1).edgeCount : ℝ) +
                2 * ((G₀.union acc.1).nonIsolated.card : ℝ)) + b) ≤
              3 * (T_DAG : ℝ) * (a * (((G₀.edgeCount : ℝ) + (acc.1.edgeCount : ℝ)) + 2 * (n : ℝ)) +
                b) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hJR_nn : (0 : ℝ) ≤ (J : ℝ) * (R : ℝ) := by positivity
        calc (ep.1.edgeCount : ℝ)
            ≤ (J : ℝ) * (R : ℝ) * (2 * ((G₀.union acc.1).nonIsolated.card : ℝ) +
                3 * (T_DAG : ℝ) * (a * (((G₀.union acc.1).edgeCount : ℝ) +
                  2 * ((G₀.union acc.1).nonIsolated.card : ℝ)) + b)) := by
              linarith
          _ ≤ (J : ℝ) * (R : ℝ) * (3 * (T_DAG : ℝ) * a * ((G₀.edgeCount : ℝ) +
                (acc.1.edgeCount : ℝ)) + (8 * (n : ℝ) + 3 * (T_DAG : ℝ) * b)) :=
              mul_le_mul_of_nonneg_left hinner hJR_nn
          _ = α_s * ((G₀.edgeCount : ℝ) + (acc.1.edgeCount : ℝ)) + β_s := by
              simp only [α_s, β_s]; ring
      have hacc'_le : ((acc.1.union ep.1).edgeCount : ℝ) ≤
          (acc.1.edgeCount : ℝ) + (α_s * ((G₀.edgeCount : ℝ) + (acc.1.edgeCount : ℝ)) + β_s) := by
        have h1 : ((acc.1.union ep.1).edgeCount : ℝ) ≤
            (acc.1.edgeCount : ℝ) + (ep.1.edgeCount : ℝ) := by
          exact_mod_cast edgeCount_union_le acc.1 ep.1
        linarith
      exact size_recurrence_step hαs_nn hβs_nn hacc'_le (hsm1 haT)
    · simp only [ParCost.seq]
      rw [Nat.add_mul, Nat.one_mul]
      dsimp only [T_DAG, n] at hcal1 ⊢
      omega
    · simp only [ParCost.seq]
      omega
    · simp only [ParCost.seq]
      have hw1' : acc.2.addWork ≤ k * (J * (R * ((lddLevels n + 1) *
          (4 * lddSampleCount n deg * ((acc.1.union ep.1).edgeCount + G₀.edgeCount + n))))) :=
        le_trans hwk1 (Nat.mul_le_mul_left k (Nat.mul_le_mul_left J (Nat.mul_le_mul_left R
          (Nat.mul_le_mul_left (lddLevels n + 1) (Nat.mul_le_mul_left (4 * lddSampleCount n deg)
            (by omega))))))
      have hw2' : ep.2.addWork ≤ J * (R * ((lddLevels n + 1) *
          (4 * lddSampleCount n deg * ((acc.1.union ep.1).edgeCount + G₀.edgeCount + n)))) :=
        le_trans hwk2 (Nat.mul_le_mul_left J (Nat.mul_le_mul_left R
          (Nat.mul_le_mul_left (lddLevels n + 1) (Nat.mul_le_mul_left (4 * lddSampleCount n deg)
            (by omega)))))
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [ParCost.seq]
      rw [Nat.add_mul, Nat.one_mul]
      dsimp only [n] at hdp1 ⊢
      omega

/-- Per-pair failure probability bound across `k ≤ T_ep` epochs of `hopsetEpochsPMF`
(`main.tex:503`): for any reachable pair `(u, v)` in `G₀`, after `k` epochs `G₀ ∪ E` fails to
contain a walk of hoplength `≤ epochHopBound n h λ' k` and weight
`≤ (1 + ε)^{k * (T_DAG + 2)} * dist_{G₀}(u, v)` with probability at most `k * (1 / 2)^R`. -/
private theorem hopsetEpochsPMF_pair_prob [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G₀ : WeightedDigraph V) {N R T_ep : ℕ}
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (heps : 0 < eps) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN1 : 1 ≤ N) (hN : G₀.maxEdgeWeight ≤ N)
    (hd_le : lam * h / 2 ≤ Fintype.card V)
    {u v : V} (hreach : G₀.Reachable u v) :
    let n := Fintype.card V
    let T_DAG := dagIters (groupFactor lam h) n
    let lam' := lamPrime n 1 lam eps
    let J := scalePhaseCount n N T_ep T_DAG eps
    ∀ k ≤ T_ep,
      ((hopsetEpochsPMF oracle G₀ 1 J R k).toOuterMeasure
        {res | ¬∃ p : Walk (G₀.union res.1) u v,
          (p.hopLength : ℝ) ≤ epochHopBound n h lam' k ∧
          (p.weight : ℝ) ≤
            (1 + eps) ^ (k * (T_DAG + 2)) * ((G₀.dist u v).toNat : ℝ)}).toReal ≤
        (k : ℝ) * (1 / 2 : ℝ) ^ R := by
  intro n T_DAG lam' J
  have hd_le1 : lam * h / 2 ≤ Fintype.card V ^ 1 := by simpa using hd_le
  have hlp_pos : 0 < lam' := lamPrime_pos hn (by omega) heps
  -- Upper bound on `(G₀.dist u v).toNat`: at most `n * N`.
  have hdist_le_nN : (G₀.dist u v).toNat ≤ n * N := by
    obtain ⟨p₀, hnodup, hp₀⟩ := exists_walk_weight_eq_dist hreach
    have htoNat : (G₀.dist u v).toNat = p₀.weight := by rw [← hp₀]; simp
    rw [htoNat]
    have h1 := Walk.weight_le_hopLength_mul_maxEdgeWeight p₀
    have h2 := Walk.hopLength_le_card_sub_one p₀ hnodup
    have h3 : p₀.hopLength ≤ n := by omega
    exact le_trans h1 (Nat.mul_le_mul h3 hN)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [hopsetEpochsPMF, zero_mul, pow_zero, one_mul, Nat.cast_zero]
    have hzero : (PMF.pure (empty V, ParCost.zero)).toOuterMeasure
        {res | ¬∃ p : Walk (G₀.union res.1) u v,
          (p.hopLength : ℝ) ≤ epochHopBound n h lam' 0 ∧
          (p.weight : ℝ) ≤ ((G₀.dist u v).toNat : ℝ)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro res hres hfail
      rw [PMF.mem_support_pure_iff] at hres
      subst hres
      obtain ⟨p₀, hnodup, hp₀⟩ := exists_walk_weight_eq_dist hreach
      have htoNat : (G₀.dist u v).toNat = p₀.weight := by rw [← hp₀]; simp
      have hlen : p₀.hopLength ≤ n := by
        have := Walk.hopLength_le_card_sub_one p₀ hnodup; omega
      apply hfail
      obtain ⟨p₀', hp₀'l, hp₀'w⟩ := walk_cast_eq (union_empty G₀).symm p₀
      refine ⟨p₀', ?_, ?_⟩
      · rw [hp₀'l, epochHopBound]
        exact_mod_cast hlen
      · rw [hp₀'w, htoNat]
    rw [hzero, ENNReal.toReal_zero]
  | succ k ih =>
    intro hk_le
    set GoodK : Set (WeightedDigraph V × ParCost) :=
      {acc | ∃ p : Walk (G₀.union acc.1) u v,
        (p.hopLength : ℝ) ≤ epochHopBound n h lam' k ∧
        (p.weight : ℝ) ≤ (1 + eps) ^ (k * (T_DAG + 2)) * ((G₀.dist u v).toNat : ℝ)}
    set BadNext : Set (WeightedDigraph V × ParCost) :=
      {res | ¬∃ q : Walk (G₀.union res.1) u v,
        (q.hopLength : ℝ) ≤ epochHopBound n h lam' (k + 1) ∧
        (q.weight : ℝ) ≤
          (1 + eps) ^ ((k + 1) * (T_DAG + 2)) * ((G₀.dist u v).toNat : ℝ)}
    dsimp only [hopsetEpochsPMF]
    trans (((hopsetEpochsPMF oracle G₀ 1 J R k).toOuterMeasure GoodKᶜ).toReal + (1 / 2 : ℝ) ^ R)
    · apply toOuterMeasure_bind_failure_toReal_le _ _ GoodK BadNext (error := (1 / 2 : ℝ) ^ R)
        (by positivity)
      intro acc _ hgood
      obtain ⟨p, hplen_le, hpwt_le⟩ := hgood
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hp0 : p.hopLength = 0
      · -- `p` is the empty walk (`u = v`), so `Walk.nil` works deterministically!
        cases p with
        | nil =>
          have hzero : (oneEpochHopsetPMF oracle (G₀.union acc.1) 1 R J).toOuterMeasure
              ((fun ep : WeightedDigraph V × ParCost ↦
                (acc.1.union ep.1, ParCost.seq acc.2 ep.2)) ⁻¹' BadNext) = 0 := by
            rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
            intro ep _ hfail
            apply hfail
            refine ⟨Walk.nil, ?_, ?_⟩
            · simp only [Walk.hopLength_nil, Nat.cast_zero, epochHopBound]
              have h0_le : (0 : ℝ) ≤ epochHopBound n h lam' k := by
                have htmp := hplen_le
                simp only [Walk.hopLength_nil, Nat.cast_zero] at htmp
                exact htmp
              positivity
            · simp only [Walk.weight_nil, Nat.cast_zero]; positivity
          rw [hzero, ENNReal.toReal_zero]
          positivity
        | cons _ _ => simp at hp0
      · have hp1 : 1 ≤ p.hopLength := by omega
        have hp_le_wt : p.hopLength ≤ p.weight := by
          have hgen : ∀ {a b : V} (q : Walk (G₀.union acc.1) a b), q.hopLength ≤ q.weight := by
            intro a b q
            induction q with
            | nil => simp
            | cons hadj rest ihw =>
              have h1 := one_le_edgeLen _ hadj
              simp only [Walk.hopLength_cons, Walk.weight_cons]; omega
          exact hgen p
        have hpwt_bound : (p.weight : ℝ) ≤
            (1 + eps) ^ (T_ep * (T_DAG + 2)) * ((n * N : ℕ) : ℝ) := by
          have hpow_le : (1 + eps) ^ (k * (T_DAG + 2)) ≤ (1 + eps) ^ (T_ep * (T_DAG + 2)) :=
            pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (by omega))
          have hdn : ((G₀.dist u v).toNat : ℝ) ≤ ((n * N : ℕ) : ℝ) := by exact_mod_cast hdist_le_nN
          exact le_trans hpwt_le (mul_le_mul hpow_le hdn (Nat.cast_nonneg _) (by positivity))
        have hscale := exists_scale_index (by omega : 1 ≤ n) hN1 heps hp1 hp_le_wt hpwt_bound
        have hepspec :=
          oneEpochHopsetPMF_spec oracle (G₀.union acc.1) R J hn hlam hh heps ha hb hd_le1
        have hsub : ((fun ep : WeightedDigraph V × ParCost ↦
              (acc.1.union ep.1, ParCost.seq acc.2 ep.2)) ⁻¹' BadNext) ⊆
            {ep | ¬∃ q : Walk ((G₀.union acc.1).union ep.1) u v,
              (q.hopLength : ℝ) ≤ (p.hopLength : ℝ) / lam' + (h : ℝ) ∧
              (q.weight : ℝ) ≤ (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ)} := by
          intro ep hfail hgood_ep
          obtain ⟨q, hql, hqw⟩ := hgood_ep
          obtain ⟨q', hq'l, hq'w⟩ := walk_cast_eq (union_assoc G₀ acc.1 ep.1) q
          apply hfail
          refine ⟨q', ?_, ?_⟩
          · rw [hq'l, epochHopBound]
            have hdiv : (p.hopLength : ℝ) / lam' ≤ epochHopBound n h lam' k / lam' :=
              div_le_div_of_nonneg_right hplen_le hlp_pos.le
            linarith
          · rw [hq'w]
            have hmul : (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ) ≤
                (1 + eps) ^ (T_DAG + 2) *
                  ((1 + eps) ^ (k * (T_DAG + 2)) * ((G₀.dist u v).toNat : ℝ)) :=
              mul_le_mul_of_nonneg_left hpwt_le (by positivity)
            have hexp : (1 + eps) ^ (T_DAG + 2) * (1 + eps) ^ (k * (T_DAG + 2)) =
                (1 + eps) ^ ((k + 1) * (T_DAG + 2)) := by
              rw [← pow_add]; congr 1; ring
            calc (q.weight : ℝ) ≤ (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ) := hqw
              _ ≤ (1 + eps) ^ (T_DAG + 2) *
                    ((1 + eps) ^ (k * (T_DAG + 2)) * ((G₀.dist u v).toNat : ℝ)) := hmul
              _ = (1 + eps) ^ ((k + 1) * (T_DAG + 2)) * ((G₀.dist u v).toNat : ℝ) := by
                  rw [← mul_assoc, hexp]
        exact le_trans
          (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            (((oneEpochHopsetPMF oracle (G₀.union acc.1) 1 R J).toOuterMeasure).mono hsub))
          (hepspec.2 p hp1 hscale)
    · have hcompl : GoodKᶜ = {res | ¬∃ p : Walk (G₀.union res.1) u v,
          (p.hopLength : ℝ) ≤ epochHopBound n h lam' k ∧
          (p.weight : ℝ) ≤ (1 + eps) ^ (k * (T_DAG + 2)) * ((G₀.dist u v).toNat : ℝ)} := by
        ext res; simp [GoodK]
      rw [hcompl, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [ih (by omega)]

/-- Algebraic closing step for the multi-epoch general-`a` and small-`a` size recurrences
(`main.tex:509-510`) after the final conditional oracle call. -/
theorem finalEpochSizeBounds {n m acc_e mG fin_e J R T_DAG T_ep : ℕ} {a b : ℝ}
    (hJ1 : 1 ≤ J) (hR1 : 1 ≤ R) (hTDAG1 : 1 ≤ T_DAG) (hTep1 : 1 ≤ T_ep)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hacc_mG : (acc_e : ℝ) ≤ (mG : ℝ))
    (hmG_le : (mG : ℝ) ≤ (m : ℝ) + (acc_e : ℝ))
    (hfin_le : (fin_e : ℝ) ≤ (acc_e : ℝ) + a * (mG : ℝ) + b)
    (hgen_acc : (mG : ℝ) ≤ (1 + 9 * (J : ℝ) * (R : ℝ) * (1 + a) ^ T_DAG) ^ T_ep *
      ((m : ℝ) + (T_ep : ℝ) * (T_DAG : ℝ) * b))
    (hsm_acc : a * (T_DAG : ℝ) ≤ 1 → (acc_e : ℝ) ≤
      ((1 + 3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * a) ^ T_ep - 1) * (m : ℝ) +
      (T_ep : ℝ) * (1 + 3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * a) ^ T_ep *
        ((J : ℝ) * (R : ℝ) * (8 * (n : ℝ) + 3 * (T_DAG : ℝ) * b))) :
    (fin_e : ℝ) ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) *
        ((m : ℝ) + ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b) ∧
    (3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * a ≤ 1 →
      (fin_e : ℝ) ≤ 50 * ((J * R * T_DAG * T_ep : ℕ) : ℝ) * (a * (m : ℝ) + b + (n : ℝ))) := by
  have hprod1 : 1 ≤ J * R * T_DAG * T_ep :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hJ1 hR1) hTDAG1) hTep1
  have hpref_ge1 : (1 : ℝ) ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep := by
    have hbase : (1 : ℝ) ≤ 10 * max 1 ((J * R : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ max 1 ((J * R : ℕ) : ℝ) := le_max_left _ _
      linarith
    exact one_le_pow₀ hbase
  have h1a_ge1 : (1 : ℝ) ≤ (1 + a) ^ (T_ep * T_DAG + 1) := one_le_pow₀ (by linarith)
  constructor
  · set K : ℝ := 1 + 9 * (J : ℝ) * (R : ℝ) * (1 + a) ^ T_DAG
    have hK_le : K ≤ 10 * max 1 ((J * R : ℕ) : ℝ) * (1 + a) ^ T_DAG := by
      have h1 : (1 : ℝ) ≤ max 1 ((J * R : ℕ) : ℝ) := le_max_left _ _
      have hJR : (J : ℝ) * (R : ℝ) ≤ max 1 ((J * R : ℕ) : ℝ) := by
        have : ((J * R : ℕ) : ℝ) = (J : ℝ) * (R : ℝ) := by push_cast; ring
        rw [← this]; exact le_max_right _ _
      have h1a : (1 : ℝ) ≤ (1 + a) ^ T_DAG := one_le_pow₀ (by linarith)
      have hstep : 9 * (J : ℝ) * (R : ℝ) * (1 + a) ^ T_DAG ≤
          9 * max 1 ((J * R : ℕ) : ℝ) * (1 + a) ^ T_DAG := by
        have : 9 * ((J : ℝ) * (R : ℝ)) ≤ 9 * max 1 ((J * R : ℕ) : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (1 + a) ^ T_DAG)
        linarith
      have h1le : (1 : ℝ) ≤ max 1 ((J * R : ℕ) : ℝ) * (1 + a) ^ T_DAG :=
        one_le_mul_of_one_le_of_one_le h1 h1a
      simp only [K]; linarith
    have hK_pow : K ^ T_ep ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep *
        (1 + a) ^ (T_ep * T_DAG) := by
      calc K ^ T_ep
          ≤ (10 * max 1 ((J * R : ℕ) : ℝ) * (1 + a) ^ T_DAG) ^ T_ep :=
            pow_le_pow_left₀ (by unfold K; positivity) hK_le T_ep
        _ = (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * ((1 + a) ^ T_DAG) ^ T_ep := mul_pow _ _ _
        _ = (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG) := by
            rw [← pow_mul, mul_comm T_DAG T_ep]
    have hu_le : (fin_e : ℝ) ≤ (1 + a) * (mG : ℝ) + b := by linarith
    have h1 : (1 + a) * (mG : ℝ) ≤
        (1 + a) * (K ^ T_ep * ((m : ℝ) + (T_ep : ℝ) * (T_DAG : ℝ) * b)) :=
      mul_le_mul_of_nonneg_left hgen_acc (by linarith)
    have h2 : (1 + a) * K ^ T_ep ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep *
        (1 + a) ^ (T_ep * T_DAG + 1) := by
      have := mul_le_mul_of_nonneg_left hK_pow (by linarith : 0 ≤ 1 + a)
      rw [pow_succ]; linarith
    have h3 : (1 + a) * (K ^ T_ep * ((m : ℝ) + (T_ep : ℝ) * (T_DAG : ℝ) * b)) ≤
        (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) *
          ((m : ℝ) + (T_ep : ℝ) * (T_DAG : ℝ) * b) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hb_extra : b ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep *
        (1 + a) ^ (T_ep * T_DAG + 1) * ((T_DAG : ℝ) * b) := by
      have hTD1 : (1 : ℝ) ≤ (T_DAG : ℝ) := by exact_mod_cast hTDAG1
      have h1p : (1 : ℝ) ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep *
          (1 + a) ^ (T_ep * T_DAG + 1) := one_le_mul_of_one_le_of_one_le hpref_ge1 h1a_ge1
      have hb1 : b ≤ (T_DAG : ℝ) * b := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hTD1 hb
      calc b = 1 * b := (one_mul b).symm
        _ ≤ ((10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1)) *
              ((T_DAG : ℝ) * b) := mul_le_mul h1p hb1 hb (by positivity)
    have hexpand : (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) *
          ((m : ℝ) + ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b) =
        (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) *
          ((m : ℝ) + (T_ep : ℝ) * (T_DAG : ℝ) * b) +
        (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) *
          ((T_DAG : ℝ) * b) := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    linarith
  · intro ha_sm
    have hTDAG_ge1 : (1 : ℝ) ≤ (T_DAG : ℝ) := by exact_mod_cast hTDAG1
    have hcast : ((J * R * T_DAG * T_ep : ℕ) : ℝ) =
        (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) := by push_cast; ring
    have haT : a * (T_DAG : ℝ) ≤ 1 := by
      have h1nat : 1 ≤ 3 * (J * R * T_ep) :=
        Nat.mul_pos (by omega : 0 < 3) (Nat.mul_pos (Nat.mul_pos hJ1 hR1) hTep1)
      have h1 : (1 : ℝ) ≤ 3 * (J : ℝ) * (R : ℝ) * (T_ep : ℝ) := by
        have hR : ((3 * (J * R * T_ep) : ℕ) : ℝ) = 3 * (J : ℝ) * (R : ℝ) * (T_ep : ℝ) := by
          push_cast; ring
        rw [← hR]; exact_mod_cast h1nat
      have h2 : a * (T_DAG : ℝ) ≤ 3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * a := by
        have hstep := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha (Nat.cast_nonneg T_DAG))
        have hlhs : a * (T_DAG : ℝ) * 1 = a * (T_DAG : ℝ) := mul_one _
        have hrhs : a * (T_DAG : ℝ) * (3 * (J : ℝ) * (R : ℝ) * (T_ep : ℝ)) =
            3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * a := by ring
        linarith
      exact le_trans h2 ha_sm
    have ha_le1 : a ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) := by
        have hpos : 1 ≤ 3 * (J * R * T_DAG * T_ep) := Nat.mul_pos (by omega : 0 < 3) hprod1
        have hR : ((3 * (J * R * T_DAG * T_ep) : ℕ) : ℝ) =
            3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) := by push_cast; ring
        rw [← hR]; exact_mod_cast hpos
      have hmul := mul_le_mul_of_nonneg_right h1 ha
      rw [one_mul] at hmul
      exact le_trans hmul ha_sm
    set α_s : ℝ := 3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * a
    set β_s : ℝ := (J : ℝ) * (R : ℝ) * (8 * (n : ℝ) + 3 * (T_DAG : ℝ) * b)
    have hαs_T : α_s * (T_ep : ℝ) ≤ 1 := by simp only [α_s]; linarith
    have ⟨hle3, hdiff3⟩ := one_add_pow_le_three_of_mul_le_one (by positivity) hαs_T
    have hsm0 := hsm_acc haT
    have h1 : ((1 + α_s) ^ T_ep - 1) * (m : ℝ) ≤ 3 * (T_ep : ℝ) * α_s * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hdiff3 (Nat.cast_nonneg _)
    have h2 : (T_ep : ℝ) * (1 + α_s) ^ T_ep * β_s ≤ (T_ep : ℝ) * 3 * β_s := by
      have := mul_le_mul_of_nonneg_left hle3 (Nat.cast_nonneg T_ep)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hterm_n : (J : ℝ) * (R : ℝ) * (T_ep : ℝ) * (n : ℝ) ≤
        (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * (n : ℝ) := by
      have hstep := mul_le_mul_of_nonneg_left hTDAG_ge1
        (by positivity : 0 ≤ (J : ℝ) * (R : ℝ) * (T_ep : ℝ) * (n : ℝ))
      have hrhs : (J : ℝ) * (R : ℝ) * (T_ep : ℝ) * (n : ℝ) * (T_DAG : ℝ) =
          (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * (n : ℝ) := by ring
      linarith
    have h3Tα : 3 * (T_ep : ℝ) * α_s * (m : ℝ) =
        9 * ((J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ)) * (a * (m : ℝ)) := by
      simp only [α_s]; ring
    have h3Tβ : (T_ep : ℝ) * 3 * β_s =
        24 * ((J : ℝ) * (R : ℝ) * (T_ep : ℝ) * (n : ℝ)) +
          9 * ((J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ)) * b := by
      simp only [β_s]; ring
    have hsmall_acc : (acc_e : ℝ) ≤
        24 * ((J * R * T_DAG * T_ep : ℕ) : ℝ) * (a * (m : ℝ) + b + (n : ℝ)) := by
      rw [hcast]
      have hm_nn : 0 ≤ (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * (a * (m : ℝ)) := by positivity
      have hb_nn : 0 ≤ (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * b := by positivity
      linarith
    have ha_mG : a * (mG : ℝ) ≤ a * (m : ℝ) + (acc_e : ℝ) := by
      have h3 : a * (mG : ℝ) ≤ a * ((m : ℝ) + (acc_e : ℝ)) := mul_le_mul_of_nonneg_left hmG_le ha
      have h4 : a * (acc_e : ℝ) ≤ (acc_e : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ha_le1 (Nat.cast_nonneg acc_e)
      linarith
    have hpR : (1 : ℝ) ≤ ((J * R * T_DAG * T_ep : ℕ) : ℝ) := by exact_mod_cast hprod1
    have hnn : 0 ≤ a * (m : ℝ) + b + (n : ℝ) := by positivity
    have htail : a * (m : ℝ) + b ≤
        ((J * R * T_DAG * T_ep : ℕ) : ℝ) * (a * (m : ℝ) + b + (n : ℝ)) := by
      have hle1 : a * (m : ℝ) + b ≤ a * (m : ℝ) + b + (n : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact le_trans hle1 (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpR hnn)
    linarith

/-- **Theorem 3.1 (`lem:hopsetreduction`, `main.tex:375-384`, `main.tex:503-528`)**:
given `n, lam, h ≥ 9`, `ε > 0`, `a, b ≥ 0`, `1 ≤ N`, `G.maxEdgeWeight ≤ N`,
`lam ≥ hopsetLambdaConst * (log n)³ * (1 / ε² + 1)`, and a shallow-graph hopset oracle
`oracle : HopsetOracle V lam h eps a b`, the randomized algorithm `hopsetReductionPMF oracle G N c`
returns `(E, cost)` such that:
1. `T_DAG ≤ 4 * max 1 (log_λ n)` and `T_ep ≤ 5 * max 1 (log_λ n)` (hence total stretch exponent
   `T_ep * (T_DAG + 2) + 1 = O(log_λ² n)`).
2. With probability at least `1 - 1 / n^c`, `E` is a `((1 + ε)^{T_ep * (T_DAG + 2) + 1}, h)`-hopset
   for `G`.
3. Deterministically on the entire support:
   - `G.dist u v ≤ (G.union E).dist u v` for all `u, v : V`,
   - general-`a` size bound `main.tex:509`:
     `|E| ≤ (10 * max 1 (J * R))^{T_ep} * (1 + a)^{T_ep * T_DAG + 1} *`
     `(m + (T_ep + 1) * T_DAG * b)`,
   - small-`a` size bound (`main.tex:381,510`): whenever `3 * J * R * T_DAG * T_ep * a ≤ 1`,
     `|E| ≤ 50 * (J * R * T_DAG * T_ep) * (a * m + b + n)`,
   - sequential oracle calls `≤ T_ep * J * R * T_DAG + 1`,
   - max oracle input edges `≤ 2 * |E| + m + 2 * n`,
   - additional work `≤ T_ep * J * R * ((lddLevels n + 1) * (4 * lddSampleCount n 1 *`
     `(|E| + m + n)))`,
   - additional depth `≤ T_ep * ((lddLevels n + 1) * (lam * h / 2 + 1))`. -/
theorem hopsetReduction_spec [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) {N : ℕ} (c : ℕ)
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (heps : 0 < eps) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN1 : 1 ≤ N) (hN : G.maxEdgeWeight ≤ N)
    (hcond : hopsetLambdaConst * (Real.log (Fintype.card V : ℝ)) ^ 3 * (1 / eps ^ 2 + 1) ≤
      (lam : ℝ)) :
    let n := Fintype.card V
    let T_DAG := dagIters (groupFactor lam h) n
    let lam' := lamPrime n 1 lam eps
    let T_ep := epochCount n lam'
    let J := scalePhaseCount n N T_ep T_DAG eps
    let R := repCount n T_ep c
    let α_final := (1 + eps) ^ (T_ep * (T_DAG + 2) + 1)
    let μ := hopsetReductionPMF oracle G N c
    (T_DAG : ℝ) ≤ 4 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) ∧
    (T_ep : ℝ) ≤ 5 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) ∧
    (μ.toOuterMeasure {res | ¬IsHopset G res.1 α_final h}).toReal ≤ 1 / (n : ℝ) ^ c ∧
    (∀ res ∈ μ.support,
      (∀ u v : V, G.dist u v ≤ (G.union res.1).dist u v) ∧
      (res.1.edgeCount : ℝ) ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep *
        (1 + a) ^ (T_ep * T_DAG + 1) *
          ((G.edgeCount : ℝ) + ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b) ∧
      (3 * (J : ℝ) * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * a ≤ 1 →
        (res.1.edgeCount : ℝ) ≤
          50 * ((J * R * T_DAG * T_ep : ℕ) : ℝ) *
            (a * (G.edgeCount : ℝ) + b + (n : ℝ))) ∧
      res.2.seqOracleCalls ≤ T_ep * (J * (R * T_DAG)) + 1 ∧
      res.2.maxOracleEdges ≤ 2 * res.1.edgeCount + G.edgeCount + 2 * n ∧
      res.2.addWork ≤ T_ep * (J * (R * ((lddLevels n + 1) *
        (4 * lddSampleCount n 1 * (res.1.edgeCount + G.edgeCount + n))))) ∧
      res.2.addDepth ≤ T_ep * ((lddLevels n + 1) * (lam * h / 2 + 1))) := by
  intro n T_DAG lam' T_ep J R α_final μ
  classical
  obtain ⟨hge2, hcube, _⟩ := lamPrime_ge_two_and_cube_ge hn hlam heps hcond
  obtain ⟨hTep1, hTep_le, _⟩ := epochCount_spec hn hlam hge2 hcube
  have hTDAG_le : (T_DAG : ℝ) ≤ 4 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) :=
    dagIters_groupFactor_le hlam hh le_rfl
  have hTDAG1 : 1 ≤ T_DAG := by
    have hk2 : 2 ≤ groupFactor lam h := by have := eight_le_groupFactor hlam hh; omega
    have h1 := dagIters_mono hk2 (by omega : 1 ≤ n)
    simpa [dagIters_one] using h1
  have hJ1 : 1 ≤ J := by simp [J, scalePhaseCount]
  have hR1 : 1 ≤ R := by simp [R, repCount]
  have hprod1 : 1 ≤ J * R * T_DAG * T_ep := by
    have h1 : 1 ≤ J * R := Nat.mul_pos hJ1 hR1
    have h2 : 1 ≤ J * R * T_DAG := Nat.mul_pos h1 hTDAG1
    exact Nat.mul_pos h2 hTep1
  have hpref_ge1 : (1 : ℝ) ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep := by
    have hbase : (1 : ℝ) ≤ 10 * max 1 ((J * R : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ max 1 ((J * R : ℕ) : ℝ) := le_max_left _ _
      linarith
    exact one_le_pow₀ hbase
  have h1a_ge1 : (1 : ℝ) ≤ (1 + a) ^ (T_ep * T_DAG + 1) := one_le_pow₀ (by linarith)
  refine ⟨hTDAG_le, hTep_le, ?_⟩
  by_cases hfast : n - 1 ≤ lam * h
  · -- Fast-path: `G` already has `1`-approx hopbound `lam * h`, so 1 oracle call suffices!
    have hμ_eq : μ = PMF.pure (oracle.run 1 G, ParCost.oracleCall G.edgeCount) := by
      simp only [μ, hopsetReductionPMF]
      exact ite_eq_left hfast
    have hGhop : G.HasApproxHopbound 1 (lam * h) :=
      (hasApproxHopbound_card_sub_one G).mono le_rfl hfast
    have hhop1 := oracle.is_hopset 1 G le_rfl hGhop
    have hsz1 := oracle.size_le 1 G le_rfl hGhop
    have hhop_fin : IsHopset G (oracle.run 1 G) α_final h := by
      refine ⟨hhop1.dist_le, fun u v ↦ ?_⟩
      have h1e : 1 * (1 + eps) ≤ α_final := by
        rw [one_mul]
        calc 1 + eps = (1 + eps) ^ 1 := (pow_one _).symm
          _ ≤ (1 + eps) ^ (T_ep * (T_DAG + 2) + 1) :=
              pow_le_pow_right₀ (by linarith) (by omega)
      exact le_trans (hhop1.hopDist_le u v)
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h1e) bot_le)
    rw [hμ_eq]
    constructor
    · have hzero : (PMF.pure (oracle.run 1 G, ParCost.oracleCall G.edgeCount)).toOuterMeasure
          {res | ¬IsHopset G res.1 α_final h} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro res hres hfail
        rw [PMF.mem_support_pure_iff] at hres
        subst hres
        exact hfail hhop_fin
      rw [hzero, ENNReal.toReal_zero]
      positivity
    · intro res hres
      rw [PMF.mem_support_pure_iff] at hres
      subst hres
      refine ⟨hhop1.dist_le, ?_, ?_, by simp [ParCost.oracleCall],
        by simp [ParCost.oracleCall]; omega, by simp [ParCost.oracleCall],
        by simp [ParCost.oracleCall]⟩
      · have h1a_le : 1 + a ≤ (1 + a) ^ (T_ep * T_DAG + 1) := by
          calc 1 + a = (1 + a) ^ 1 := (pow_one _).symm
            _ ≤ (1 + a) ^ (T_ep * T_DAG + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        have ha_le : a ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) := by
          have : a ≤ 1 + a := by linarith
          nlinarith
        have h1_le : (1 : ℝ) ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep *
            (1 + a) ^ (T_ep * T_DAG + 1) := by nlinarith
        have hb_le : b ≤ ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b := by
          have h1 : (1 : ℝ) ≤ ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) := by
            have : 1 ≤ (T_ep + 1) * T_DAG := Nat.mul_pos (by omega) hTDAG1
            exact_mod_cast this
          nlinarith
        have hm_nn : (0 : ℝ) ≤ (G.edgeCount : ℝ) := Nat.cast_nonneg _
        have hmul1 : a * (G.edgeCount : ℝ) ≤
            (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) *
              (G.edgeCount : ℝ) :=
          mul_le_mul_of_nonneg_right ha_le hm_nn
        have hmul2 : b ≤ (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep *
            (1 + a) ^ (T_ep * T_DAG + 1) * (((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b) := by
          have hnn : 0 ≤ ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b := by positivity
          nlinarith
        linarith
      · intro _
        have hpR : (1 : ℝ) ≤ ((J * R * T_DAG * T_ep : ℕ) : ℝ) := by exact_mod_cast hprod1
        have hnn : 0 ≤ a * (G.edgeCount : ℝ) + b + (n : ℝ) := by positivity
        nlinarith
  · -- General path: `lam * h < n - 1`, so `lam * h / 2 ≤ n = n^1`.
    have hd_le : lam * h / 2 ≤ Fintype.card V := by omega
    have hd_le1 : lam * h / 2 ≤ Fintype.card V ^ 1 := by simpa using hd_le
    set α_ep := (1 + eps) ^ (T_ep * (T_DAG + 2))
    have hαep_ge1 : 1 ≤ α_ep := one_le_pow₀ (by linarith)
    set stepFn : WeightedDigraph V × ParCost → WeightedDigraph V × ParCost := fun acc ↦
      if (G.union acc.1).HasApproxHopbound α_ep (lam * h) then
        let E_fin := oracle.run α_ep (G.union acc.1)
        (acc.1.union E_fin, ParCost.seq acc.2 (ParCost.oracleCall (G.union acc.1).edgeCount))
      else acc
    have hμ_eq : μ = (hopsetEpochsPMF oracle G 1 J R T_ep).map stepFn := by
      simp only [μ, hopsetReductionPMF]
      exact ite_eq_right hfast
    have hdet := hopsetEpochsPMF_det oracle G J R T_ep hn hlam hh heps ha hb hd_le1
    rw [hμ_eq]
    constructor
    · -- High-probability hopset correctness via union bound over all `V × V` pairs.
      set D := hopsetEpochsPMF oracle G 1 J R T_ep
      let pairBad : V × V → Set (WeightedDigraph V × ParCost) := fun uv ↦
        {acc | G.Reachable uv.1 uv.2 ∧
          ¬∃ p : Walk (G.union acc.1) uv.1 uv.2,
            (p.hopLength : ℝ) ≤ epochHopBound n h lam' T_ep ∧
            (p.weight : ℝ) ≤ α_ep * ((G.dist uv.1 uv.2).toNat : ℝ)}
      have hpair_le : ∀ uv ∈ (Finset.univ : Finset (V × V)),
          (D.toOuterMeasure (pairBad uv)).toReal ≤ (T_ep : ℝ) * (1 / 2 : ℝ) ^ R := by
        intro uv _
        by_cases hr : G.Reachable uv.1 uv.2
        · have heq : pairBad uv = {acc | ¬∃ p : Walk (G.union acc.1) uv.1 uv.2,
              (p.hopLength : ℝ) ≤ epochHopBound n h lam' T_ep ∧
              (p.weight : ℝ) ≤ α_ep * ((G.dist uv.1 uv.2).toNat : ℝ)} := by
            ext acc; simp [pairBad, hr]
          rw [heq]
          exact hopsetEpochsPMF_pair_prob oracle G hn hlam hh heps ha hb hN1 hN hd_le hr T_ep
            le_rfl
        · have hemp : pairBad uv = ∅ := by ext acc; simp [pairBad, hr]
          rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
          positivity
      have hunion := pmf_toOuterMeasure_exists_finset_le D (Finset.univ : Finset (V × V)) pairBad
        hpair_le
      have hcard_prod : ((Finset.univ : Finset (V × V)).card : ℝ) = (n : ℝ) ^ 2 := by
        simp [n, pow_two]
      rw [hcard_prod, ← mul_assoc] at hunion
      have hsub : (stepFn ⁻¹' {res | ¬IsHopset G res.1 α_final h}) ∩ D.support ⊆
          {acc | ∃ uv ∈ (Finset.univ : Finset (V × V)), acc ∈ pairBad uv} ∩ D.support := by
        intro acc ⟨hfail, hacc⟩
        refine ⟨?_, hacc⟩
        by_contra hnone
        simp only [Set.mem_ofPred_eq, not_exists, not_and] at hnone
        have hdist_pres := (hdet acc hacc).1
        have hdist_eq : ∀ u v : V, (G.union acc.1).dist u v = G.dist u v := fun u v ↦
          le_antisymm (dist_union_le_left G acc.1 u v) (hdist_pres u v)
        have hhop_ep : (G.union acc.1).HasApproxHopbound α_ep (lam * h) := by
          rw [hasApproxHopbound_iff_walks (lt_of_lt_of_le zero_lt_one hαep_ge1)]
          intro u v hr_u
          have hrG : G.Reachable u v := by
            rw [← dist_lt_top_iff, ← hdist_eq u v, dist_lt_top_iff]; exact hr_u
          have hnotbad := hnone (u, v) (Finset.mem_univ _)
          simp only [pairBad, Set.mem_ofPred_eq, hrG, true_and, not_not] at hnotbad
          obtain ⟨p, hpl, hpw⟩ := hnotbad
          have hfin_le := epochHopBound_final_le (h := h) hn hlam hge2 hcube
          have hpl_nat : p.hopLength ≤ 2 * h + 1 := by
            have hleR : (p.hopLength : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
              linarith
            exact_mod_cast hleR
          have hpl_lh : p.hopLength ≤ lam * h := by nlinarith
          refine ⟨p, hpl_lh, ?_⟩
          rwa [hdist_eq u v]
        have hstep_eq : stepFn acc = (acc.1.union (oracle.run α_ep (G.union acc.1)),
            ParCost.seq acc.2 (ParCost.oracleCall (G.union acc.1).edgeCount)) := by
          simp only [stepFn, ite_eq_left hhop_ep]
        have hfin_hop := oracle.is_hopset α_ep (G.union acc.1) hαep_ge1 hhop_ep
        have hres_hop : IsHopset G (stepFn acc).1 α_final h := by
          rw [hstep_eq]
          refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
          · rw [← union_assoc]
            exact le_trans (hdist_pres u v) (hfin_hop.dist_le u v)
          · rw [← union_assoc, ← hdist_eq u v]
            have hα_eq : α_ep * (1 + eps) = α_final := by
              simp only [α_ep, α_final, pow_succ]
            rw [← hα_eq]
            exact hfin_hop.hopDist_le u v
        exact hfail hres_hop
      rw [PMF.toOuterMeasure_map_apply]
      have hmono : D.toOuterMeasure (stepFn ⁻¹' {res | ¬IsHopset G res.1 α_final h}) ≤
          D.toOuterMeasure {acc | ∃ uv ∈ (Finset.univ : Finset (V × V)), acc ∈ pairBad uv} := by
        calc D.toOuterMeasure (stepFn ⁻¹' {res | ¬IsHopset G res.1 α_final h})
            = D.toOuterMeasure ((stepFn ⁻¹' {res | ¬IsHopset G res.1 α_final h}) ∩ D.support) := by
              apply D.toOuterMeasure_apply_eq_of_inter_support_eq
              ext acc; simp
          _ ≤ D.toOuterMeasure
                ({acc | ∃ uv ∈ (Finset.univ : Finset (V × V)), acc ∈ pairBad uv} ∩ D.support) :=
              (D.toOuterMeasure).mono hsub
          _ = D.toOuterMeasure {acc | ∃ uv ∈ (Finset.univ : Finset (V × V)), acc ∈ pairBad uv} := by
              apply D.toOuterMeasure_apply_eq_of_inter_support_eq
              ext acc; simp
      exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hmono)
        (le_trans hunion (repCount_pow_half_le c hn))
    · -- Deterministic support invariants on all of `support`.
      intro res hres
      rw [PMF.mem_support_map_iff] at hres
      rcases hres with ⟨acc, hacc, rfl⟩
      obtain ⟨hd_acc, hgen_acc, hsm_acc, hcal_acc, hmax_acc, hwk_acc, hdp_acc⟩ := hdet acc hacc
      have hacc_mG : (acc.1.edgeCount : ℝ) ≤ ((G.union acc.1).edgeCount : ℝ) := by
        exact_mod_cast edgeCount_le_union_right G acc.1
      have hmG_le : ((G.union acc.1).edgeCount : ℝ) ≤
          (G.edgeCount : ℝ) + (acc.1.edgeCount : ℝ) := by
        exact_mod_cast edgeCount_union_le G acc.1
      by_cases hhop_ep : (G.union acc.1).HasApproxHopbound α_ep (lam * h)
      · simp only [stepFn, ite_eq_left hhop_ep]
        have hfin_hop := oracle.is_hopset α_ep (G.union acc.1) hαep_ge1 hhop_ep
        have hfin_sz := oracle.size_le α_ep (G.union acc.1) hαep_ge1 hhop_ep
        have hacc_le_fin : acc.1.edgeCount ≤
            (acc.1.union (oracle.run α_ep (G.union acc.1))).edgeCount :=
          edgeCount_le_union_left _ _
        have hfin_le : ((acc.1.union (oracle.run α_ep (G.union acc.1))).edgeCount : ℝ) ≤
            (acc.1.edgeCount : ℝ) + a * ((G.union acc.1).edgeCount : ℝ) + b := by
          have h1 : ((acc.1.union (oracle.run α_ep (G.union acc.1))).edgeCount : ℝ) ≤
              (acc.1.edgeCount : ℝ) + ((oracle.run α_ep (G.union acc.1)).edgeCount : ℝ) := by
            exact_mod_cast edgeCount_union_le acc.1 _
          linarith
        obtain ⟨hgen_fin, hsm_fin⟩ := finalEpochSizeBounds hJ1 hR1 hTDAG1 hTep1 ha hb
          hacc_mG hmG_le hfin_le hgen_acc hsm_acc
        refine ⟨?_, hgen_fin, hsm_fin, ?_, ?_, ?_, ?_⟩
        · intro u v
          rw [← union_assoc]
          exact le_trans (hd_acc u v) (hfin_hop.dist_le u v)
        · simp only [ParCost.seq, ParCost.oracleCall]
          exact Nat.add_le_add_right hcal_acc 1
        · simp only [ParCost.seq, ParCost.oracleCall]
          have hGacc : (G.union acc.1).edgeCount ≤ G.edgeCount + acc.1.edgeCount :=
            edgeCount_union_le G acc.1
          omega
        · simp only [ParCost.seq, ParCost.oracleCall, add_zero]
          exact le_trans hwk_acc (Nat.mul_le_mul_left T_ep (Nat.mul_le_mul_left J
            (Nat.mul_le_mul_left R (Nat.mul_le_mul_left (lddLevels n + 1)
              (Nat.mul_le_mul_left (4 * lddSampleCount n 1) (by omega))))))
        · simp only [ParCost.seq, ParCost.oracleCall, add_zero]
          exact hdp_acc
      · simp only [stepFn, ite_eq_right hhop_ep]
        have hfin_le : (acc.1.edgeCount : ℝ) ≤
            (acc.1.edgeCount : ℝ) + a * ((G.union acc.1).edgeCount : ℝ) + b := by
          have : 0 ≤ a * ((G.union acc.1).edgeCount : ℝ) + b := by positivity
          linarith
        obtain ⟨hgen_fin, hsm_fin⟩ := finalEpochSizeBounds hJ1 hR1 hTDAG1 hTep1 ha hb
          hacc_mG hmG_le hfin_le hgen_acc hsm_acc
        exact ⟨hd_acc, hgen_fin, hsm_fin, Nat.le_succ_of_le hcal_acc, hmax_acc, hwk_acc, hdp_acc⟩

/-- Subpolynomial (`n^δ`) specialization of Theorem 3.1's general-`a` prefactor (`main.tex:520`):
for any `δ > 0`, whenever `T_ep * log (10 * max 1 (J * R)) ≤ δ * log n` (which holds whenever `λ'`
grows super-polylogarithmically relative to `log (J * R)`), the prefactor satisfies
`(10 * max 1 (J * R)) ^ T_ep ≤ (n : ℝ) ^ δ`. -/
theorem hopsetReduction_subpoly_prefactor {n T_ep J R : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hcond : (T_ep : ℝ) * Real.log (10 * max 1 ((J * R : ℕ) : ℝ)) ≤
      δ * Real.log (n : ℝ)) :
    (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep ≤ (n : ℝ) ^ δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < 10 * max 1 ((J * R : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ max 1 ((J * R : ℕ) : ℝ) := le_max_left _ _
    linarith
  have hexp := Real.exp_le_exp.mpr hcond
  have hlhs : Real.exp ((T_ep : ℝ) * Real.log (10 * max 1 ((J * R : ℕ) : ℝ))) =
      (10 * max 1 ((J * R : ℕ) : ℝ)) ^ T_ep := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hb_pos, Real.rpow_natCast]
  have hrhs : Real.exp (δ * Real.log (n : ℝ)) = (n : ℝ) ^ δ := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos]
  rwa [hlhs, hrhs] at hexp

end WeightedDigraph

end Papers.arxiv_2508_20302
