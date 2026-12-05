module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stephenson, Alex Newcombe, Eric
   Piette, Dennis Soemers, "Best Agent Identification for General Game Playing",
   arXiv:2507.00451 (v1), https://arxiv.org/abs/2507.00451. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Bandit Best Arm Identification Problem Setup

Formalizes Section 2 (`sec:Problem Setup`) and the Bhatia-Davis variance bound of Section 3.3
(`Confidence Intervals`) from `arXiv:2507.00451v1` (*Best Agent Identification for General Game
Playing*).

## Main declarations

* `Papers.«arxiv-2507.00451».MultiBanditEnv`: Multi-bandit environment with `M` bandits,
  bandit-specific arm counts `K m`, and stationary reward means in `[0, bound]`.
* `Papers.«arxiv-2507.00451».MultiBanditEnv.bestMean`: Maximum mean reward `μ_m^⋆` of bandit `m`.
* `Papers.«arxiv-2507.00451».MultiBanditEnv.optimalArms`: Set of optimal arms `argmax_k μ_{mk}`.
* `Papers.«arxiv-2507.00451».totalArms`: Total arm count `K_total = ∑ m, K m`.
* `Papers.«arxiv-2507.00451».pullCount`, `Papers.«arxiv-2507.00451».sampleMean`, and
  `Papers.«arxiv-2507.00451».empiricalMean`: Pull counts `T_{mk}(t)` and sample mean rewards
  `μ̂_{mk}(t)`.
* `Papers.«arxiv-2507.00451».empiricalBestMean` and
  `Papers.«arxiv-2507.00451».empiricalOptimalArms`: Empirical maximum mean `μ̂_m^⋆(t)` and set of
  empirically optimal arms `argmax_k μ̂_{mk}(t)`.
* `Papers.«arxiv-2507.00451».MultiBanditEnv.simpleRegret`: Simple regret `r(n)`.
* `Papers.«arxiv-2507.00451».MultiBanditEnv.avgProbError`: Average probability of error `e(n)`
  allowing multiple optimal arms.
* `Papers.«arxiv-2507.00451».bhatiaDavis_unit_interval`: Bhatia-Davis variance inequality
  `Var[X; P] ≤ P[X] * (1 - P[X])` for `[0, 1]`-bounded random variables.

## Source correspondence

* Section 2.1 (`sec:Problem Setup`): `MultiBanditEnv`, `pullCount`, `empiricalMean`,
  `empiricalBestMean`, `empiricalOptimalArms`, `simpleRegret`, `avgProbErrorUnique`.
* Section 2.2.1–2.2.3 (`Best Agent Identification for General Game Playing`): `IsUnitBounded`,
  bandit-specific arm counts `K : Fin M → ℕ`, `totalArms`, and `avgProbError` with non-unique
  optimal arms.
* Section 3.3 (`Confidence Intervals`): `bhatiaDavis_unit_interval`,
  `variance_le_quarter_of_mem_unit_interval`.
-/

public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace Papers.arxiv_2507_00451

/-- A multi-bandit environment with `M` bandits where bandit `m` has `K m` available arms and
each bandit-arm pair `(m, k)` has stationary mean reward `mean m k ∈ [0, bound]`. -/
@[ext]
structure MultiBanditEnv (M : ℕ) (K : Fin M → ℕ) where
  /-- Common upper bound `b ≥ 0` on reward distributions. -/
  bound : ℝ
  /-- Non-negativity of the reward upper bound `b`. -/
  bound_nonneg : 0 ≤ bound
  /-- Expected reward `μ_{mk}` of arm `k` in bandit `m`. -/
  mean : (m : Fin M) → Fin (K m) → ℝ
  /-- Every arm's expected reward lies in `[0, bound]`. -/
  mean_mem_Icc : ∀ m k, mean m k ∈ Set.Icc 0 bound

/-- Total number of bandit-arm pairs `K_total = ∑ m, K m` across all `M` bandits (Algorithm 1). -/
def totalArms {M : ℕ} (K : Fin M → ℕ) : ℕ :=
  ∑ m : Fin M, K m

theorem totalArms_def {M : ℕ} (K : Fin M → ℕ) :
    totalArms K = ∑ m : Fin M, K m := by
  rfl

@[simp]
theorem totalArms_const (M K₀ : ℕ) :
    totalArms (fun _ : Fin M ↦ K₀) = M * K₀ := by
  simp [totalArms]

/-- Total arm count is positive whenever there is at least one bandit and every bandit has at least
one arm. -/
theorem totalArms_pos {M : ℕ} (K : Fin M → ℕ) [NeZero M] [∀ m, NeZero (K m)] :
    0 < totalArms K := by
  have h0 : (0 : Fin M) ∈ Finset.univ := Finset.mem_univ _
  exact Finset.sum_pos' (fun m _ ↦ Nat.zero_le (K m)) ⟨0, h0, NeZero.pos (K 0)⟩

namespace MultiBanditEnv

variable {M : ℕ} {K : Fin M → ℕ}

/-- General game playing reward normalization `b = 1` (rewards bounded in `[0, 1]`). -/
def IsUnitBounded (env : MultiBanditEnv M K) : Prop :=
  env.bound = 1

@[simp, grind =]
theorem isUnitBounded_iff (env : MultiBanditEnv M K) :
    env.IsUnitBounded ↔ env.bound = 1 := by
  rfl

/-- Optimal mean reward `μ_m^⋆ = max_{k} μ_{mk}` for bandit `m`. -/
noncomputable def bestMean (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ env.mean m k)

theorem bestMean_def (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)] :
    env.bestMean m = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ env.mean m k) := by
  rfl

/-- Every arm's expected reward is at most `bestMean m`. -/
theorem mean_le_bestMean (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)]
    (k : Fin (K m)) :
    env.mean m k ≤ env.bestMean m :=
  Finset.le_sup' (fun j ↦ env.mean m j) (Finset.mem_univ k)

/-- Upper bound characterization of `bestMean m`. -/
@[simp, grind =]
theorem bestMean_le_iff (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)] {x : ℝ} :
    env.bestMean m ≤ x ↔ ∀ k : Fin (K m), env.mean m k ≤ x := by
  simp [bestMean]

/-- There exists an arm attaining `bestMean m`. -/
theorem exists_mean_eq_bestMean (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)] :
    ∃ k : Fin (K m), env.mean m k = env.bestMean m := by
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ env.mean m j)
  exact ⟨k, hk.symm⟩

/-- The optimal mean reward `μ_m^⋆` lies in `[0, bound]`. -/
theorem bestMean_mem_Icc (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)] :
    env.bestMean m ∈ Set.Icc 0 env.bound := by
  obtain ⟨k, hk⟩ := env.exists_mean_eq_bestMean m
  rw [← hk]
  exact env.mean_mem_Icc m k

/-- The set of optimal arms `argmax_k μ_{mk}` for bandit `m`. -/
noncomputable def optimalArms (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)] :
    Finset (Fin (K m)) :=
  Finset.univ.filter (fun k ↦ env.mean m k = env.bestMean m)

theorem optimalArms_def (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)] :
    env.optimalArms m = Finset.univ.filter (fun k ↦ env.mean m k = env.bestMean m) := by
  rfl

@[simp, grind =]
theorem mem_optimalArms_iff (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)]
    (k : Fin (K m)) :
    k ∈ env.optimalArms m ↔ env.mean m k = env.bestMean m := by
  simp [optimalArms]

/-- Characterization of `optimalArms m` as arms dominating all other arms in bandit `m`. -/
theorem mem_optimalArms_iff_forall_le (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)]
    (k : Fin (K m)) :
    k ∈ env.optimalArms m ↔ ∀ j : Fin (K m), env.mean m j ≤ env.mean m k := by
  rw [mem_optimalArms_iff]
  refine ⟨fun hk j ↦ hk ▸ env.mean_le_bestMean m j, fun h ↦ ?_⟩
  exact le_antisymm (env.mean_le_bestMean m k) ((env.bestMean_le_iff m).mpr h)

/-- Every non-empty bandit has at least one optimal arm. -/
theorem optimalArms_nonempty (env : MultiBanditEnv M K) (m : Fin M) [NeZero (K m)] :
    (env.optimalArms m).Nonempty := by
  obtain ⟨k, hk⟩ := env.exists_mean_eq_bestMean m
  exact ⟨k, (env.mem_optimalArms_iff m k).mpr hk⟩

/-- Simple regret `r(n) = (1 / M) * ∑ m, (μ_m^⋆ - μ_{m, J_m})` of a recommendation tuple `J`
(defined for `M ≥ 1`, evaluating to `0` when `M = 0`). -/
noncomputable def simpleRegret (env : MultiBanditEnv M K) [∀ m, NeZero (K m)]
    (J : (m : Fin M) → Fin (K m)) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, (env.bestMean m - env.mean m (J m))

theorem simpleRegret_def (env : MultiBanditEnv M K) [∀ m, NeZero (K m)]
    (J : (m : Fin M) → Fin (K m)) :
    env.simpleRegret J = (1 / (M : ℝ)) * ∑ m : Fin M, (env.bestMean m - env.mean m (J m)) := by
  rfl

/-- Simple regret is always non-negative. -/
theorem simpleRegret_nonneg (env : MultiBanditEnv M K) [∀ m, NeZero (K m)]
    (J : (m : Fin M) → Fin (K m)) :
    0 ≤ env.simpleRegret J := by
  rw [simpleRegret_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ?_)
  exact sub_nonneg.mpr (env.mean_le_bestMean m (J m))

/-- Simple regret never exceeds the reward upper bound `bound`. -/
theorem simpleRegret_le_bound (env : MultiBanditEnv M K) [NeZero M] [∀ m, NeZero (K m)]
    (J : (m : Fin M) → Fin (K m)) :
    env.simpleRegret J ≤ env.bound := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [simpleRegret_def]
  have hsum : ∑ m : Fin M, (env.bestMean m - env.mean m (J m)) ≤ (M : ℝ) * env.bound := by
    calc
      ∑ m : Fin M, (env.bestMean m - env.mean m (J m))
        ≤ ∑ _m : Fin M, env.bound := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hb1 := (env.bestMean_mem_Icc m).2
          have hb2 := (env.mean_mem_Icc m (J m)).1
          linarith
      _ = (M : ℝ) * env.bound := by simp
  calc
    (1 / (M : ℝ)) * ∑ m : Fin M, (env.bestMean m - env.mean m (J m))
      ≤ (1 / (M : ℝ)) * ((M : ℝ) * env.bound) := by gcongr
    _ = env.bound := by field_simp

/-- Simple regret is zero if and only if every recommended arm is optimal. -/
@[simp, grind =]
theorem simpleRegret_eq_zero_iff (env : MultiBanditEnv M K) [NeZero M] [∀ m, NeZero (K m)]
    (J : (m : Fin M) → Fin (K m)) :
    env.simpleRegret J = 0 ↔ ∀ m, J m ∈ env.optimalArms m := by
  rw [simpleRegret_def, mul_eq_zero, one_div, inv_eq_zero, Nat.cast_eq_zero,
    or_iff_right (NeZero.ne M), Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left, sub_eq_zero, mem_optimalArms_iff]
    exact forall_congr' fun _ ↦ eq_comm
  · intro m _
    exact sub_nonneg.mpr (env.mean_le_bestMean m (J m))

/-- Expected simple regret `𝔼[r(n)]` of a randomized recommendation rule `J`. -/
noncomputable def expectedSimpleRegret (env : MultiBanditEnv M K) [∀ m, NeZero (K m)]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : Ω → (m : Fin M) → Fin (K m)) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, P[fun ω ↦ env.bestMean m - env.mean m (J ω m)]

theorem expectedSimpleRegret_def (env : MultiBanditEnv M K) [∀ m, NeZero (K m)]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : Ω → (m : Fin M) → Fin (K m)) :
    env.expectedSimpleRegret P J =
      (1 / (M : ℝ)) * ∑ m : Fin M, P[fun ω ↦ env.bestMean m - env.mean m (J ω m)] := by
  rfl

/-- Average probability of error `e(n) = (1 / M) * ∑ m, ℙ(μ_m^⋆ ≠ μ_{m, J_m(n)})` allowing multiple
optimal arms (Section 2.2.3). -/
noncomputable def avgProbError (env : MultiBanditEnv M K) [∀ m, NeZero (K m)]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : Ω → (m : Fin M) → Fin (K m)) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, P.real {ω | env.bestMean m ≠ env.mean m (J ω m)}

theorem avgProbError_def (env : MultiBanditEnv M K) [∀ m, NeZero (K m)]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : Ω → (m : Fin M) → Fin (K m)) :
    env.avgProbError P J =
      (1 / (M : ℝ)) * ∑ m : Fin M, P.real {ω | env.bestMean m ≠ env.mean m (J ω m)} := by
  rfl

/-- Average probability of error `e(n) = (1 / M) * ∑ m, ℙ(J_m(n) ≠ k_m^⋆)` with designated best
arms `k_m^⋆` (Section 2.1). -/
noncomputable def avgProbErrorUnique {M : ℕ} {K : Fin M → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (kStar : (m : Fin M) → Fin (K m)) (J : Ω → (m : Fin M) → Fin (K m)) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, P.real {ω | J ω m ≠ kStar m}

theorem avgProbErrorUnique_def {M : ℕ} {K : Fin M → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (kStar : (m : Fin M) → Fin (K m)) (J : Ω → (m : Fin M) → Fin (K m)) :
    avgProbErrorUnique P kStar J =
      (1 / (M : ℝ)) * ∑ m : Fin M, P.real {ω | J ω m ≠ kStar m} := by
  rfl

/-- Average probability of error is non-negative. -/
theorem avgProbError_nonneg (env : MultiBanditEnv M K) [∀ m, NeZero (K m)]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : Ω → (m : Fin M) → Fin (K m)) :
    0 ≤ env.avgProbError P J := by
  rw [avgProbError]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ?_)
  exact ENNReal.toReal_nonneg

/-- Average probability of error on a probability space is at most `1`. -/
theorem avgProbError_le_one (env : MultiBanditEnv M K) [NeZero M] [∀ m, NeZero (K m)]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (J : Ω → (m : Fin M) → Fin (K m)) :
    env.avgProbError P J ≤ 1 := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [avgProbError]
  have hsum : ∑ m : Fin M, P.real {ω | env.bestMean m ≠ env.mean m (J ω m)} ≤ (M : ℝ) := by
    calc
      ∑ m : Fin M, P.real {ω | env.bestMean m ≠ env.mean m (J ω m)}
        ≤ ∑ _m : Fin M, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ measureReal_le_one
      _ = (M : ℝ) := by simp
  calc
    (1 / (M : ℝ)) * ∑ m : Fin M, P.real {ω | env.bestMean m ≠ env.mean m (J ω m)}
      ≤ (1 / (M : ℝ)) * (M : ℝ) := by gcongr
    _ = 1 := by field_simp

/-- Average probability of error is bounded above by the familywise error probability
`ℙ(∃ m, J ω m ∉ optimalArms m)`. -/
theorem avgProbError_le_prob_exists_notMem_optimalArms (env : MultiBanditEnv M K) [NeZero M]
    [∀ m, NeZero (K m)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (J : Ω → (m : Fin M) → Fin (K m)) :
    env.avgProbError P J ≤ P.real {ω | ∃ m, J ω m ∉ env.optimalArms m} := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [avgProbError]
  have hsum :
      ∑ m : Fin M, P.real {ω | env.bestMean m ≠ env.mean m (J ω m)} ≤
        (M : ℝ) * P.real {ω | ∃ m, J ω m ∉ env.optimalArms m} := by
    calc
      ∑ m : Fin M, P.real {ω | env.bestMean m ≠ env.mean m (J ω m)}
        ≤ ∑ _m : Fin M, P.real {ω | ∃ m', J ω m' ∉ env.optimalArms m'} := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
          exact ⟨m, fun hm ↦ hω ((env.mem_optimalArms_iff m (J ω m)).mp hm).symm⟩
      _ = (M : ℝ) * P.real {ω | ∃ m, J ω m ∉ env.optimalArms m} := by simp
  calc
    (1 / (M : ℝ)) * ∑ m : Fin M, P.real {ω | env.bestMean m ≠ env.mean m (J ω m)}
      ≤ (1 / (M : ℝ)) * ((M : ℝ) * P.real {ω | ∃ m, J ω m ∉ env.optimalArms m}) := by gcongr
    _ = P.real {ω | ∃ m, J ω m ∉ env.optimalArms m} := by field_simp

/-- When `kStar m` is an optimal arm for each `m`, the value-based error probability `avgProbError`
is bounded above by the index-based error probability `avgProbErrorUnique`. -/
theorem avgProbError_le_avgProbErrorUnique (env : MultiBanditEnv M K)
    [∀ m, NeZero (K m)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {kStar : (m : Fin M) → Fin (K m)} (hk : ∀ m, kStar m ∈ env.optimalArms m)
    (J : Ω → (m : Fin M) → Fin (K m)) :
    env.avgProbError P J ≤ avgProbErrorUnique P kStar J := by
  rw [avgProbError, avgProbErrorUnique]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
  refine measureReal_mono (fun ω hω hEq ↦ hω ?_) (measure_ne_top P _)
  rw [hEq]
  exact ((env.mem_optimalArms_iff m (kStar m)).mp (hk m)).symm

/-- When each bandit has a unique optimal arm `kStar m`, the two error definitions coincide. -/
theorem avgProbError_eq_avgProbErrorUnique (env : MultiBanditEnv M K)
    [∀ m, NeZero (K m)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {kStar : (m : Fin M) → Fin (K m)} (hk : ∀ m, env.optimalArms m = {kStar m})
    (J : Ω → (m : Fin M) → Fin (K m)) :
    env.avgProbError P J = avgProbErrorUnique P kStar J := by
  rw [avgProbError, avgProbErrorUnique]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, ne_eq]
  constructor
  · intro hne hEq
    apply hne
    have hmem : kStar m ∈ env.optimalArms m := by simp [hk m]
    rw [hEq]
    exact ((env.mem_optimalArms_iff m (kStar m)).mp hmem).symm
  · intro hne hEq
    apply hne
    have hmem : J ω m ∈ env.optimalArms m := (env.mem_optimalArms_iff m (J ω m)).mpr hEq.symm
    rw [hk m, Finset.mem_singleton] at hmem
    exact hmem

/-- Expected simple regret is bounded above by `bound * avgProbError`. -/
theorem expectedSimpleRegret_le_bound_mul_avgProbError (env : MultiBanditEnv M K)
    [∀ m, NeZero (K m)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {J : Ω → (m : Fin M) → Fin (K m)} (hJ : ∀ m, Measurable fun ω ↦ J ω m) :
    env.expectedSimpleRegret P J ≤ env.bound * env.avgProbError P J := by
  rw [expectedSimpleRegret, avgProbError]
  have h1 : (1 / (M : ℝ)) * ∑ m : Fin M, P[fun ω ↦ env.bestMean m - env.mean m (J ω m)] ≤
      (1 / (M : ℝ)) * ∑ m : Fin M,
        env.bound * P.real {ω | env.bestMean m ≠ env.mean m (J ω m)} := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
    let f : Ω → ℝ := fun ω ↦ env.mean m (J ω m)
    have hf_meas : Measurable f := (measurable_of_finite (env.mean m)).comp (hJ m)
    let s : Set Ω := {ω | env.bestMean m ≠ env.mean m (J ω m)}
    have hs_eq : s = (f ⁻¹' {env.bestMean m})ᶜ := by
      ext ω
      simp [s, f, eq_comm]
    have hs : MeasurableSet s := by
      rw [hs_eq]
      exact (hf_meas (measurableSet_singleton _)).compl
    have hle_ind :
        ∀ ω, env.bestMean m - env.mean m (J ω m) ≤ s.indicator (fun _ ↦ env.bound) ω := by
      intro ω
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω]
        have hb1 := (env.bestMean_mem_Icc m).2
        have hb2 := (env.mean_mem_Icc m (J ω m)).1
        linarith
      · rw [Set.indicator_of_notMem hω]
        simp only [s, Set.mem_ofPred_eq, ne_eq, not_not] at hω
        linarith
    have hint1 : Integrable (fun ω ↦ env.bestMean m - env.mean m (J ω m)) P := by
      refine Integrable.of_mem_Icc 0 env.bound (measurable_const.sub hf_meas).aemeasurable ?_
      refine Filter.Eventually.of_forall fun ω ↦
        ⟨sub_nonneg.mpr (env.mean_le_bestMean m (J ω m)), ?_⟩
      have hb1 := (env.bestMean_mem_Icc m).2
      have hb2 := (env.mean_mem_Icc m (J ω m)).1
      linarith
    have hint2 : Integrable (s.indicator (fun _ ↦ env.bound)) P :=
      (integrable_const env.bound).indicator hs
    exact (integral_mono hint1 hint2 hle_ind).trans_eq
      (by rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm])
  calc
    (1 / (M : ℝ)) * ∑ m : Fin M, P[fun ω ↦ env.bestMean m - env.mean m (J ω m)]
      ≤ (1 / (M : ℝ)) * ∑ m : Fin M,
          env.bound * P.real {ω | env.bestMean m ≠ env.mean m (J ω m)} := h1
    _ = env.bound * ((1 / (M : ℝ)) *
          ∑ m : Fin M, P.real {ω | env.bestMean m ≠ env.mean m (J ω m)}) := by
        rw [← Finset.mul_sum]
        ring

end MultiBanditEnv

/-- Dependent bandit-arm pair `(m, k)` for `m : Fin M` and `k : Fin (K m)`. -/
abbrev ArmIndex {M : ℕ} (K : Fin M → ℕ) := Σ m : Fin M, Fin (K m)

/-- Cardinality of `ArmIndex K` equals `totalArms K`. -/
theorem card_armIndex {M : ℕ} (K : Fin M → ℕ) :
    Fintype.card (ArmIndex K) = totalArms K := by
  simp [ArmIndex, totalArms]

/-- Number of times `T_{mk}(t)` that bandit-arm pair `(m, k)` has been pulled in the first `t`
rounds under selection sequence `I : ℕ → ArmIndex K`. -/
def pullCount {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K) (t : ℕ)
    (m : Fin M) (k : Fin (K m)) : ℕ :=
  ((Finset.range t).filter (fun s ↦ I s = ⟨m, k⟩)).card

theorem pullCount_def {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K) (t : ℕ)
    (m : Fin M) (k : Fin (K m)) :
    pullCount I t m k = ((Finset.range t).filter (fun s ↦ I s = ⟨m, k⟩)).card := by
  rfl

@[simp, grind =]
theorem pullCount_zero {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K)
    (m : Fin M) (k : Fin (K m)) :
    pullCount I 0 m k = 0 := by
  simp [pullCount]

theorem pullCount_succ {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K) (t : ℕ)
    (m : Fin M) (k : Fin (K m)) :
    pullCount I (t + 1) m k = pullCount I t m k + if I t = ⟨m, k⟩ then 1 else 0 := by
  simp only [pullCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- Pull count of any arm after `t` rounds never exceeds `t`. -/
theorem pullCount_le {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K) (t : ℕ)
    (m : Fin M) (k : Fin (K m)) :
    pullCount I t m k ≤ t := by
  calc
    pullCount I t m k ≤ (Finset.range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

/-- Pull counts are monotone non-decreasing in the round index `t`. -/
theorem pullCount_monotone {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K)
    (m : Fin M) (k : Fin (K m)) :
    Monotone (fun t ↦ pullCount I t m k) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [pullCount_succ]
    omega

/-- Total number of pulls across all bandit-arm pairs after `t` rounds equals `t`. -/
@[simp]
theorem sum_pullCount {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K) (t : ℕ) :
    ∑ p : ArmIndex K, pullCount I t p.1 p.2 = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp_rw [pullCount_succ]
    rw [Finset.sum_add_distrib, ih]
    have hite :
        (∑ p : ArmIndex K, if I t = ⟨p.1, p.2⟩ then 1 else 0) =
          ∑ p : ArmIndex K, if I t = p then 1 else 0 :=
      rfl
    rw [hite, Finset.sum_ite_eq Finset.univ (I t)]
    simp

/-- Sample mean `(1 / n) ∑_{s < n} X s` of the first `n` observations of a reward stream `X`,
defaulting to `0` when `n = 0` (Algorithm 1 initialization). -/
noncomputable def sampleMean (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (∑ s ∈ Finset.range n, X s) / (n : ℝ)

theorem sampleMean_def (X : ℕ → ℝ) (n : ℕ) :
    sampleMean X n = if n = 0 then 0 else (∑ s ∈ Finset.range n, X s) / (n : ℝ) := by
  rfl

@[simp, grind =]
theorem sampleMean_zero (X : ℕ → ℝ) :
    sampleMean X 0 = 0 := by
  simp [sampleMean]

theorem sampleMean_of_ne_zero (X : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    sampleMean X n = (∑ s ∈ Finset.range n, X s) / (n : ℝ) := by
  simp [sampleMean, hn]

/-- If every sample lies in `[0, b]` with `0 ≤ b`, then `sampleMean X n ∈ [0, b]`. -/
theorem sampleMean_mem_Icc (X : ℕ → ℝ) {b : ℝ} (hb0 : 0 ≤ b)
    (hX : ∀ s, X s ∈ Set.Icc 0 b) (n : ℕ) :
    sampleMean X n ∈ Set.Icc 0 b := by
  unfold sampleMean
  split_ifs with h0
  · exact ⟨le_rfl, hb0⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    refine ⟨div_nonneg (Finset.sum_nonneg fun s _ ↦ (hX s).1) hn_pos.le, ?_⟩
    rw [div_le_iff₀ hn_pos]
    calc
      ∑ s ∈ Finset.range n, X s
        ≤ ∑ _s ∈ Finset.range n, b := Finset.sum_le_sum fun s _ ↦ (hX s).2
      _ = b * (n : ℝ) := by simp [mul_comm]

/-- Incremental update formula for `sampleMean`. -/
theorem sampleMean_succ (X : ℕ → ℝ) (n : ℕ) :
    sampleMean X (n + 1) = sampleMean X n + (X n - sampleMean X n) / ((n : ℝ) + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [sampleMean]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [sampleMean, Nat.succ_ne_zero, hn0, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      Finset.sum_range_succ]
    field_simp
    ring

/-- Empirical mean reward `μ̂_{mk}(t) = (1 / T_{mk}(t)) ∑_{s=1}^{T_{mk}(t)} X_{mk}(s)` after `t`
rounds, defaulting to `0` when `T_{mk}(t) = 0`. -/
noncomputable def empiricalMean {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) (m : Fin M) (k : Fin (K m)) : ℝ :=
  sampleMean (X m k) (pullCount I t m k)

theorem empiricalMean_def {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    empiricalMean I X t m k = sampleMean (X m k) (pullCount I t m k) := by
  rfl

@[simp, grind =]
theorem empiricalMean_zero {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (m : Fin M) (k : Fin (K m)) :
    empiricalMean I X 0 m k = 0 := by
  simp [empiricalMean]

/-- If every sample reward lies in `[0, b]` with `0 ≤ b`, then
`empiricalMean I X t m k ∈ [0, b]`. -/
theorem empiricalMean_mem_Icc {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {b : ℝ} (hb0 : 0 ≤ b)
    (hX : ∀ m k s, X m k s ∈ Set.Icc 0 b) (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    empiricalMean I X t m k ∈ Set.Icc 0 b :=
  sampleMean_mem_Icc (X m k) hb0 (hX m k) (pullCount I t m k)

/-- Incremental mean update identity (Algorithm 1): pulling `(m, k)` at round `t` updates
`μ̂_{mk}(t)` to `μ̂_{mk}(t) + (X_{mk}(T_{mk}(t)) - μ̂_{mk}(t)) / (T_{mk}(t) + 1)`. -/
theorem empiricalMean_succ_of_eq {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ} {m : Fin M} {k : Fin (K m)}
    (hI : I t = ⟨m, k⟩) :
    empiricalMean I X (t + 1) m k =
      empiricalMean I X t m k +
        (X m k (pullCount I t m k) - empiricalMean I X t m k) /
          ((pullCount I t m k : ℝ) + 1) := by
  have hcnt : pullCount I (t + 1) m k = pullCount I t m k + 1 := by
    simp [pullCount_succ, hI]
  rw [empiricalMean_def, hcnt, sampleMean_succ, ← empiricalMean_def]

/-- Unselected arms retain their previous empirical mean. -/
theorem empiricalMean_succ_of_ne {M : ℕ} {K : Fin M → ℕ} (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ} {m : Fin M} {k : Fin (K m)}
    (hI : I t ≠ ⟨m, k⟩) :
    empiricalMean I X (t + 1) m k = empiricalMean I X t m k := by
  have hcnt : pullCount I (t + 1) m k = pullCount I t m k := by
    simp [pullCount_succ, hI]
  rw [empiricalMean_def, hcnt, ← empiricalMean_def]

/-- Empirical best mean `μ̂_m^⋆ = max_k μ̂_{mk}` of a vector of arm estimates `muHat`. -/
noncomputable def empiricalBestMean {K_m : ℕ} [NeZero K_m] (muHat : Fin K_m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty muHat

theorem empiricalBestMean_def {K_m : ℕ} [NeZero K_m] (muHat : Fin K_m → ℝ) :
    empiricalBestMean muHat = Finset.univ.sup' Finset.univ_nonempty muHat := by
  rfl

theorem le_empiricalBestMean {K_m : ℕ} [NeZero K_m] (muHat : Fin K_m → ℝ) (k : Fin K_m) :
    muHat k ≤ empiricalBestMean muHat :=
  Finset.le_sup' muHat (Finset.mem_univ k)

/-- Set of empirically optimal arms `argmax_k μ̂_{mk}` attaining `empiricalBestMean muHat`. -/
noncomputable def empiricalOptimalArms {K_m : ℕ} [NeZero K_m]
    (muHat : Fin K_m → ℝ) : Finset (Fin K_m) :=
  Finset.univ.filter (fun k ↦ muHat k = empiricalBestMean muHat)

@[simp, grind =]
theorem mem_empiricalOptimalArms_iff {K_m : ℕ} [NeZero K_m]
    (muHat : Fin K_m → ℝ) (k : Fin K_m) :
    k ∈ empiricalOptimalArms muHat ↔ muHat k = empiricalBestMean muHat := by
  simp [empiricalOptimalArms]

theorem empiricalOptimalArms_nonempty {K_m : ℕ} [NeZero K_m] (muHat : Fin K_m → ℝ) :
    (empiricalOptimalArms muHat).Nonempty := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty muHat
  exact ⟨k, (mem_empiricalOptimalArms_iff muHat k).mpr hk.symm⟩

/-- **Bhatia-Davis variance inequality on `[0, 1]`** (Section 3.3): if `X` takes values in `[0, 1]`
almost surely under probability measure `P`, then `Var[X; P] ≤ P[X] * (1 - P[X])`. -/
theorem bhatiaDavis_unit_interval {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.variance X P ≤ P[X] * (1 - P[X]) := by
  calc
    ProbabilityTheory.variance X P
      ≤ (1 - P[X]) * (P[X] - 0) := ProbabilityTheory.variance_le_sub_mul_sub hb hX
    _ = P[X] * (1 - P[X]) := by ring

/-- Any `[0, 1]`-valued random variable has variance at most `1 / 4`. -/
theorem variance_le_quarter_of_mem_unit_interval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.variance X P ≤ 1 / 4 := by
  have h := bhatiaDavis_unit_interval hX hb
  nlinarith [sq_nonneg (P[X] - 1 / 2)]

end Papers.arxiv_2507_00451
