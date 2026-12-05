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

public import Papers.arxiv_2507_00451.ProblemSetup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Regret Change Potential (RCP) Algorithm and Uniform Bandit Variant

Formalizes Section 4 (`sec:RCP`), Algorithm 1 (`alg:ows`), round-independent confidence-bound
invariance from Section 5.1 (`sec:Experiments`), stop-anytime horizon/resumption properties from
Section 4.1.1, dynamic bandit/arm addition, and the Uniform Bandit Selection variant of Section 4.2
(`uni_bandit`) from `arXiv:2507.00451v1` (*Best Agent Identification for General Game Playing*).

## Main declarations

* `Papers.«arxiv-2507.00451».regretChangePotential`,
  `Papers.«arxiv-2507.00451».regretChangePotentialByArm`: Value-based and index-based `Δ_{mk}`.
* `Papers.«arxiv-2507.00451».defaultChooseInBandit`, `Papers.«arxiv-2507.00451».defaultChooseArm`:
  Canonical smallest-index argmax selectors within a bandit and across `ArmIndex K`.
* `Papers.«arxiv-2507.00451».rcpPotentialAt`, `Papers.«arxiv-2507.00451».rcpIncrementalCounts`,
  `Papers.«arxiv-2507.00451».rcpIncrementalMean`, `Papers.«arxiv-2507.00451».rcpPullSeq`:
  Incremental and batch formulations of Algorithm 1 and their equivalence.
* `Papers.«arxiv-2507.00451».rcpRecommend`, `Papers.«arxiv-2507.00451».rcpRun`,
  `Papers.«arxiv-2507.00451».rcpContinueCounts`, `Papers.«arxiv-2507.00451».rcpContinueMean`,
  `Papers.«arxiv-2507.00451».rcpContinuePullSeq`: Stop-anytime execution and resumption.
* `Papers.«arxiv-2507.00451».embedEnvironmentArm`: Dynamic addition of bandits and arms.
* `Papers.«arxiv-2507.00451».banditPullCount`, `Papers.«arxiv-2507.00451».roundRobinBandit`,
  `Papers.«arxiv-2507.00451».uniformBanditRCPSeq`: Uniform Bandit Selection variant and bounds.

## Source correspondence

* Section 4 (`sec:RCP`, `alg:ows`): `regretChangePotential`, `regretChangePotentialByArm`,
  `rcpPotentialAt`, `rcpIncrementalCounts`, `rcpIncrementalMean`, `rcpPullSeq`, `rcpRecommend`,
  `embedEnvironmentArm`.
* Section 4.1.1–4.1.2: `rcpRun`, `rcpRun_fst_eq_of_le`, `rcpRun_congr_observed`,
  `rcpRecommend_congr_prefix`, `rcpContinue_eq_single_run`, `regretChangePotential_mono_bounds`.
* Section 4.2 (`uni_bandit`) & Section 5.1 (`sec:Experiments`): `banditPullCount`,
  `uniformBanditRCPSeq`, `ci_succ_eq_of_ne`, `rcpPotentialAt_succ_of_bandit_ne`.

## Formalization notes

* Algorithm 1 (`alg:ows`) branches on `μ̂_{mk}(t-1) = μ̂_m^⋆`, whereas Section 4 prose branches on
  `k = k̂_m^⋆`; both are formalized and proved equal when `empiricalOptimalArms` is a singleton.
* At `T_{mk} = 0` with `(0, 1)` bounds, an unpulled arm with `μ̂_{mk} < μ̂_m^⋆` has `Δ_{mk} =
  1 - μ̂_m^⋆`, dominating all non-best arms in bandit `m` with upper bounds `≤ 1` (if `μ̂_m^⋆ = 0`,
  `μ̂_{mk} = 0` enters the best-arm branch and evaluates to `0`).
-/

public section

open Finset

namespace Papers.arxiv_2507_00451

/-! ### Regret Change Potential `Δ_{mk}` -/

/-- Regret change potential `Δ_{mk}` comparing an arm's empirical mean `muHat` and confidence
bounds `(bLower, bUpper)` against the bandit's empirical best mean `muHatStar`. -/
noncomputable def regretChangePotential (muHatStar muHat bLower bUpper : ℝ) : ℝ :=
  if muHat = muHatStar then muHatStar - bLower else bUpper - muHatStar

theorem regretChangePotential_def (muHatStar muHat bLower bUpper : ℝ) :
    regretChangePotential muHatStar muHat bLower bUpper =
      if muHat = muHatStar then muHatStar - bLower else bUpper - muHatStar := by rfl

@[simp, grind =]
theorem regretChangePotential_self (muHatStar bLower bUpper : ℝ) :
    regretChangePotential muHatStar muHatStar bLower bUpper = muHatStar - bLower := by
  simp [regretChangePotential]

/-- Best-arm evaluation of `regretChangePotential` when `muHat = muHatStar`. -/
theorem regretChangePotential_of_eq {muHatStar muHat bLower bUpper : ℝ} (h : muHat = muHatStar) :
    regretChangePotential muHatStar muHat bLower bUpper = muHatStar - bLower := by
  simp [regretChangePotential, h]

@[simp, grind =]
theorem regretChangePotential_of_ne {muHatStar muHat bLower bUpper : ℝ} (h : muHat ≠ muHatStar) :
    regretChangePotential muHatStar muHat bLower bUpper = bUpper - muHatStar := by
  simp [regretChangePotential, h]

/-- Tie-broken arm-index variant of regret change potential comparing `k` against `kHatStar`. -/
def regretChangePotentialByArm {K_m : ℕ} (kHatStar k : Fin K_m) (muHatStar bLower bUpper : ℝ) :
    ℝ := if k = kHatStar then muHatStar - bLower else bUpper - muHatStar

theorem regretChangePotentialByArm_def {K_m : ℕ} (kHatStar k : Fin K_m) (muHatStar bL bU : ℝ) :
    regretChangePotentialByArm kHatStar k muHatStar bL bU =
      if k = kHatStar then muHatStar - bL else bU - muHatStar := by rfl

@[simp, grind =]
theorem regretChangePotentialByArm_self {K_m : ℕ} (kHatStar : Fin K_m) (muHatStar bL bU : ℝ) :
    regretChangePotentialByArm kHatStar kHatStar muHatStar bL bU = muHatStar - bL := by
  simp [regretChangePotentialByArm]

/-- Best-arm evaluation of `regretChangePotentialByArm` when `k = kHatStar`. -/
theorem regretChangePotentialByArm_of_eq {K_m : ℕ} {kHatStar k : Fin K_m} (h : k = kHatStar)
    (muHatStar bL bU : ℝ) :
    regretChangePotentialByArm kHatStar k muHatStar bL bU = muHatStar - bL := by
  simp [regretChangePotentialByArm, h]

@[simp, grind =]
theorem regretChangePotentialByArm_of_ne {K_m : ℕ} {kHatStar k : Fin K_m} (h : k ≠ kHatStar)
    (muHatStar bL bU : ℝ) :
    regretChangePotentialByArm kHatStar k muHatStar bL bU = bU - muHatStar := by
  simp [regretChangePotentialByArm, h]

/-- Equivalence of `regretChangePotential` and `regretChangePotentialByArm` under a unique
empirically optimal arm. -/
theorem regretChangePotential_eq_byArm_of_unique {K_m : ℕ} [NeZero K_m] {muHat : Fin K_m → ℝ}
    {kHatStar : Fin K_m} (huniq : empiricalOptimalArms muHat = {kHatStar}) (k : Fin K_m)
    (bLower bUpper : ℝ) :
    regretChangePotential (empiricalBestMean muHat) (muHat k) bLower bUpper =
      regretChangePotentialByArm kHatStar k (empiricalBestMean muHat) bLower bUpper := by
  have hk_iff : muHat k = empiricalBestMean muHat ↔ k = kHatStar := by
    rw [← mem_empiricalOptimalArms_iff, huniq, Finset.mem_singleton]
  by_cases hk : k = kHatStar
  · rw [regretChangePotential_of_eq (hk_iff.mpr hk), regretChangePotentialByArm_of_eq hk]
  · rw [regretChangePotential_of_ne (mt hk_iff.mp hk), regretChangePotentialByArm_of_ne hk]

/-- Best-arm bound: for `muHat = muHatStar` and `0 ≤ bLower ≤ muHat`, `Δ ∈ [0, muHatStar]`. -/
theorem regretChangePotential_mem_Icc_of_eq {muHatStar muHat bLower : ℝ} (bUpper : ℝ)
    (hEq : muHat = muHatStar) (hb0 : 0 ≤ bLower) (hbL : bLower ≤ muHat) :
    regretChangePotential muHatStar muHat bLower bUpper ∈ Set.Icc 0 muHatStar := by
  rw [regretChangePotential_of_eq hEq]; exact ⟨by linarith, by linarith⟩

/-- Non-best-arm bound: for `muHat ≠ muHatStar` and `bUpper ≤ 1`, `Δ ≤ 1 - muHatStar`. -/
theorem regretChangePotential_le_one_sub_of_ne {muHatStar muHat bUpper : ℝ} (bLower : ℝ)
    (hNe : muHat ≠ muHatStar) (hbU : bUpper ≤ 1) :
    regretChangePotential muHatStar muHat bLower bUpper ≤ 1 - muHatStar := by
  rw [regretChangePotential_of_ne hNe]; linarith

/-- Strict suboptimal-arm upper bound `≤ 1 - muHatStar` for `muHat < muHatStar` and `bUpper ≤ 1`. -/
theorem regretChangePotential_le_one_sub_of_lt {muHatStar muHat bUpper : ℝ} (bLower : ℝ)
    (hLt : muHat < muHatStar) (hbU : bUpper ≤ 1) :
    regretChangePotential muHatStar muHat bLower bUpper ≤ 1 - muHatStar :=
  regretChangePotential_le_one_sub_of_ne bLower hLt.ne hbU

/-- For `muHat ≠ muHatStar`, `0 ≤ regretChangePotential` iff `muHatStar ≤ bUpper`. -/
theorem regretChangePotential_nonneg_iff_of_ne {muHatStar muHat bLower bUpper : ℝ}
    (hNe : muHat ≠ muHatStar) :
    0 ≤ regretChangePotential muHatStar muHat bLower bUpper ↔ muHatStar ≤ bUpper := by
  rw [regretChangePotential_of_ne hNe, sub_nonneg]

/-- Under `[0, 1]` bounds (`0 ≤ bLower`, `bUpper ≤ 1`, `0 ≤ muHatStar ≤ 1`), `Δ ≤ 1`. -/
theorem regretChangePotential_le_one {muHatStar muHat bLower bUpper : ℝ}
    (hb0 : 0 ≤ bLower) (hbU : bUpper ≤ 1) (hStar0 : 0 ≤ muHatStar) (hStar1 : muHatStar ≤ 1) :
    regretChangePotential muHatStar muHat bLower bUpper ≤ 1 := by
  by_cases hEq : muHat = muHatStar <;> simp [regretChangePotential, hEq] <;> linarith

/-- Widening a confidence interval monotonically increases `regretChangePotential`. -/
theorem regretChangePotential_mono_bounds (muHatStar muHat : ℝ)
    {bLower bUpper bLower' bUpper' : ℝ} (hL : bLower' ≤ bLower) (hU : bUpper ≤ bUpper') :
    regretChangePotential muHatStar muHat bLower bUpper ≤
      regretChangePotential muHatStar muHat bLower' bUpper' := by
  by_cases hEq : muHat = muHatStar <;> simp [regretChangePotential, hEq] <;> linarith

/-- Widening a confidence interval monotonically increases `regretChangePotentialByArm`. -/
theorem regretChangePotentialByArm_mono_bounds {K_m : ℕ} (kHatStar k : Fin K_m) (muHatStar : ℝ)
    {bLower bUpper bLower' bUpper' : ℝ} (hL : bLower' ≤ bLower) (hU : bUpper ≤ bUpper') :
    regretChangePotentialByArm kHatStar k muHatStar bLower bUpper ≤
      regretChangePotentialByArm kHatStar k muHatStar bLower' bUpper' := by
  by_cases hk : k = kHatStar <;> simp [regretChangePotentialByArm, hk] <;> linarith

/-- Unpulled non-best arm (`muHat < muHatStar`) with `(0, 1)` bounds attains `1 - muHatStar` and
dominates every non-best arm in the bandit with `bUpper ≤ 1`. -/
theorem regretChangePotential_le_unpulled_of_ne {muStar muU muO bL bU : ℝ} (hLt : muU < muStar)
    (hNe : muO ≠ muStar) (hbU : bU ≤ 1) :
    regretChangePotential muStar muO bL bU ≤ regretChangePotential muStar muU 0 1 ∧
      regretChangePotential muStar muU 0 1 = 1 - muStar :=
  ⟨(regretChangePotential_le_one_sub_of_ne bL hNe hbU).trans_eq
    (regretChangePotential_of_ne hLt.ne).symm, regretChangePotential_of_ne hLt.ne⟩

/-! ### Canonical Argmax Selectors -/

private theorem maximizers_nonempty {n : ℕ} [NeZero n] (score : Fin n → ℝ) :
    (Finset.univ.filter (fun k : Fin n ↦ ∀ j : Fin n, score j ≤ score k)).Nonempty := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun j ↦ hk j (Finset.mem_univ j)⟩⟩

/-- Canonical tie-broken argmax selector within a bandit, returning the least maximizing index. -/
noncomputable def defaultChooseInBandit {n : ℕ} [NeZero n] (score : Fin n → ℝ) : Fin n :=
  (Finset.univ.filter (fun k : Fin n ↦ ∀ j : Fin n, score j ≤ score k)).min'
    (maximizers_nonempty score)

/-- The arm chosen by `defaultChooseInBandit` dominates every arm's score. -/
theorem le_defaultChooseInBandit {n : ℕ} [NeZero n] (score : Fin n → ℝ) (j : Fin n) :
    score j ≤ score (defaultChooseInBandit score) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (maximizers_nonempty score))).2 j

/-- Evaluating `muHat` at `defaultChooseInBandit muHat` yields `empiricalBestMean muHat`. -/
theorem muHat_defaultChooseInBandit {K_m : ℕ} [NeZero K_m] (muHat : Fin K_m → ℝ) :
    muHat (defaultChooseInBandit muHat) = empiricalBestMean muHat :=
  le_antisymm (le_empiricalBestMean muHat _) ((empiricalBestMean_def muHat).symm ▸
    Finset.sup'_le _ _ fun j _ ↦ le_defaultChooseInBandit muHat j)

/-- The arm selected by `defaultChooseInBandit muHat` belongs to `empiricalOptimalArms muHat`. -/
theorem defaultChooseInBandit_mem_empiricalOptimalArms {K_m : ℕ} [NeZero K_m]
    (muHat : Fin K_m → ℝ) : defaultChooseInBandit muHat ∈ empiricalOptimalArms muHat :=
  (mem_empiricalOptimalArms_iff muHat _).mpr (muHat_defaultChooseInBandit muHat)

/-- Tie-breaking characterization: `defaultChooseInBandit score = k` iff `k` is the least index
maximizing `score`. -/
theorem defaultChooseInBandit_eq_iff {n : ℕ} [NeZero n] (score : Fin n → ℝ) (k : Fin n) :
    defaultChooseInBandit score = k ↔
      (∀ j : Fin n, score j ≤ score k) ∧
        ∀ i : Fin n, i < k → ¬∀ j : Fin n, score j ≤ score i := by
  unfold defaultChooseInBandit
  rw [Finset.min'_eq_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hk, hle⟩ ↦ ⟨hk, fun i hi hmax ↦ not_le_of_gt hi (hle i hmax)⟩,
    fun ⟨hk, hlt⟩ ↦ ⟨hk, fun i hmax ↦ le_of_not_gt fun hi ↦ hlt i hi hmax⟩⟩

section MultiBandit

variable {M : ℕ} {K : Fin M → ℕ}

/-- Canonical tie-broken argmax selector across `ArmIndex K`. -/
noncomputable def defaultChooseArm [NeZero M] [∀ m, NeZero (K m)]
    (Δ : ArmIndex K → ℝ) : ArmIndex K :=
  let kStar : (m : Fin M) → Fin (K m) := fun m ↦ defaultChooseInBandit (fun k ↦ Δ ⟨m, k⟩)
  ⟨defaultChooseInBandit (fun m ↦ Δ ⟨m, kStar m⟩),
    kStar (defaultChooseInBandit (fun m ↦ Δ ⟨m, kStar m⟩))⟩

theorem defaultChooseArm_def [NeZero M] [∀ m, NeZero (K m)] (Δ : ArmIndex K → ℝ) :
    defaultChooseArm Δ =
      let kStar : (m : Fin M) → Fin (K m) := fun m ↦ defaultChooseInBandit (fun k ↦ Δ ⟨m, k⟩)
      ⟨defaultChooseInBandit (fun m ↦ Δ ⟨m, kStar m⟩),
        kStar (defaultChooseInBandit (fun m ↦ Δ ⟨m, kStar m⟩))⟩ := by
  rfl

/-- Canonical argmax inhabitation: `defaultChooseArm Δ` maximizes `Δ` across all `ArmIndex K`. -/
theorem le_defaultChooseArm [NeZero M] [∀ m, NeZero (K m)]
    (Δ : ArmIndex K → ℝ) (p : ArmIndex K) : Δ p ≤ Δ (defaultChooseArm Δ) :=
  let kStar : (m : Fin M) → Fin (K m) := fun m ↦ defaultChooseInBandit (fun k ↦ Δ ⟨m, k⟩)
  (le_defaultChooseInBandit (fun k ↦ Δ ⟨p.1, k⟩) p.2).trans
    (le_defaultChooseInBandit (fun m ↦ Δ ⟨m, kStar m⟩) p.1)

/-! ### RCP Trajectory, Incremental State Equivalence, and Stop-Anytime Properties -/

/-- Regret change potential of `p` computed directly from `counts` and `means` at step `t`. -/
noncomputable def rcpStepPotential [∀ m, NeZero (K m)] (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
    (counts : (m : Fin M) → Fin (K m) → ℕ) (means : (m : Fin M) → Fin (K m) → ℝ)
    (t : ℕ) (p : ArmIndex K) : ℝ :=
  let bounds := ci (means p.1 p.2) (counts p.1 p.2) (t + 1)
  regretChangePotential (empiricalBestMean (means p.1)) (means p.1 p.2) bounds.1 bounds.2

/-- Batch regret change potential `Δ_{p.1, p.2}` at step `t` (round `t + 1`) along `I` and `X`. -/
noncomputable def rcpPotentialAt [∀ m, NeZero (K m)] (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
    (I : ℕ → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) (p : ArmIndex K) : ℝ :=
  rcpStepPotential ci (pullCount I t) (empiricalMean I X t) t p

theorem rcpPotentialAt_def [∀ m, NeZero (K m)] (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
    (I : ℕ → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) (p : ArmIndex K) :
    rcpPotentialAt ci I X t p =
      let muHat := empiricalMean I X t p.1
      let bounds := ci (muHat p.2) (pullCount I t p.1 p.2) (t + 1)
      regretChangePotential (empiricalBestMean muHat) (muHat p.2) bounds.1 bounds.2 := by rfl

/-- Pointwise equality between `rcpPotentialAt` and `rcpStepPotential` at batch counts and means. -/
theorem rcpPotentialAt_eq_rcpStepPotential [∀ m, NeZero (K m)] (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
    (I : ℕ → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) :
    rcpPotentialAt ci I X t = rcpStepPotential ci (pullCount I t) (empiricalMean I X t) t := by rfl

/-- If `ci` returns `(0, 1)` at `n = 0`, any unpulled arm `k` in bandit `m` with positive
`empiricalBestMean` dominates every non-best arm `j` in bandit `m` with upper bound `≤ 1`. -/
theorem rcpPotentialAt_le_unpulled_of_ne [∀ m, NeZero (K m)]
    {ci : ℝ → ℕ → ℕ → ℝ × ℝ} (hci0 : ∀ mu r, ci mu 0 r = (0, 1))
    (I : ℕ → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ)
    {t : ℕ} {m : Fin M} {k j : Fin (K m)} (hk0 : pullCount I t m k = 0)
    (hPos : 0 < empiricalBestMean (empiricalMean I X t m))
    (hjNe : empiricalMean I X t m j ≠ empiricalBestMean (empiricalMean I X t m))
    (hjU : (ci (empiricalMean I X t m j) (pullCount I t m j) (t + 1)).2 ≤ 1) :
    rcpPotentialAt ci I X t ⟨m, j⟩ ≤ rcpPotentialAt ci I X t ⟨m, k⟩ ∧
      rcpPotentialAt ci I X t ⟨m, k⟩ = 1 - empiricalBestMean (empiricalMean I X t m) := by
  have hkMean : empiricalMean I X t m k = 0 := by rw [empiricalMean_def, hk0, sampleMean_zero]
  have hkBounds : ci (empiricalMean I X t m k) (pullCount I t m k) (t + 1) = (0, 1) := by
    rw [hk0, hci0]
  simp only [rcpPotentialAt_def, hkBounds]
  exact regretChangePotential_le_unpulled_of_ne (hkMean.trans_lt hPos) hjNe hjU

private noncomputable def incrementalLoop
    (stepPick : ℕ → ((m : Fin M) → Fin (K m) → ℕ) → ((m : Fin M) → Fin (K m) → ℝ) → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ)
    (initCounts : (m : Fin M) → Fin (K m) → ℕ) (initMeans : (m : Fin M) → Fin (K m) → ℝ) :
    ℕ → ((m : Fin M) → Fin (K m) → ℕ) × ((m : Fin M) → Fin (K m) → ℝ)
  | 0 => (initCounts, initMeans)
  | s + 1 =>
    let prev := incrementalLoop stepPick X initCounts initMeans s
    let chosen := stepPick s prev.1 prev.2
    (fun m k ↦ prev.1 m k + if chosen = ⟨m, k⟩ then 1 else 0,
     fun m k ↦ if chosen = ⟨m, k⟩ then
       prev.2 m k + (X m k (prev.1 m k) - prev.2 m k) / ((prev.1 m k : ℝ) + 1) else prev.2 m k)

private theorem incrementalLoop_eq_batch
    (stepPick : ℕ → ((m : Fin M) → Fin (K m) → ℕ) → ((m : Fin M) → Fin (K m) → ℝ) → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) :
    let seq : ℕ → ArmIndex K := fun s ↦
      let st := incrementalLoop stepPick X (fun _ _ ↦ 0) (fun _ _ ↦ 0) s
      stepPick s st.1 st.2
    ∀ t, (incrementalLoop stepPick X (fun _ _ ↦ 0) (fun _ _ ↦ 0) t).1 = pullCount seq t ∧
      (incrementalLoop stepPick X (fun _ _ ↦ 0) (fun _ _ ↦ 0) t).2 = empiricalMean seq X t := by
  intro seq t; induction t with
  | zero => exact ⟨funext fun m ↦ funext fun k ↦ (pullCount_zero seq m k).symm,
      funext fun m ↦ funext fun k ↦ (empiricalMean_zero seq X m k).symm⟩
  | succ t ih =>
    obtain ⟨ihC, ihM⟩ := ih
    refine ⟨funext fun m ↦ funext fun k ↦ ?_, funext fun m ↦ funext fun k ↦ ?_⟩
    · change (incrementalLoop stepPick X _ _ t).1 m k +
        (if seq t = ⟨m, k⟩ then 1 else 0) = pullCount seq (t + 1) m k
      rw [ihC, pullCount_succ]
    · change (if seq t = ⟨m, k⟩ then _ else _) = empiricalMean seq X (t + 1) m k
      rw [ihC, ihM]; by_cases hEq : seq t = ⟨m, k⟩
      · simp only [hEq, ↓reduceIte, empiricalMean_succ_of_eq seq X hEq]
      · simp only [hEq, ↓reduceIte, empiricalMean_succ_of_ne seq X hEq]

section RCPExecution

variable [∀ m, NeZero (K m)] (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
  (chooseArm : (ArmIndex K → ℝ) → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ)

/-- Resumed RCP pull-count table from round offset `t₀` and `(initCounts, initMeans)`. -/
noncomputable def rcpContinueCounts (t₀ : ℕ) (initCounts : (m : Fin M) → Fin (K m) → ℕ)
    (initMeans : (m : Fin M) → Fin (K m) → ℝ) (s : ℕ) (m : Fin M) (k : Fin (K m)) : ℕ :=
  (incrementalLoop (fun r c μ ↦ chooseArm (rcpStepPotential ci c μ (t₀ + r)))
    X initCounts initMeans s).1 m k

/-- Resumed RCP empirical-mean table from round offset `t₀` and `(initCounts, initMeans)`. -/
noncomputable def rcpContinueMean (t₀ : ℕ) (initCounts : (m : Fin M) → Fin (K m) → ℕ)
    (initMeans : (m : Fin M) → Fin (K m) → ℝ) (s : ℕ) (m : Fin M) (k : Fin (K m)) : ℝ :=
  (incrementalLoop (fun r c μ ↦ chooseArm (rcpStepPotential ci c μ (t₀ + r)))
    X initCounts initMeans s).2 m k

/-- Arm-pull trajectory of RCP resumed from round offset `t₀` and `(initCounts, initMeans)`. -/
noncomputable def rcpContinuePullSeq (t₀ : ℕ) (initCounts : (m : Fin M) → Fin (K m) → ℕ)
    (initMeans : (m : Fin M) → Fin (K m) → ℝ) (s : ℕ) : ArmIndex K :=
  chooseArm (rcpStepPotential ci (rcpContinueCounts ci chooseArm X t₀ initCounts initMeans s)
    (rcpContinueMean ci chooseArm X t₀ initCounts initMeans s) (t₀ + s))

@[simp, grind =]
theorem rcpContinueCounts_zero (t₀ : ℕ) (initCounts : (m : Fin M) → Fin (K m) → ℕ)
    (initMeans : (m : Fin M) → Fin (K m) → ℝ) (m : Fin M) (k : Fin (K m)) :
    rcpContinueCounts ci chooseArm X t₀ initCounts initMeans 0 m k = initCounts m k := by rfl

@[simp, grind =]
theorem rcpContinueMean_zero (t₀ : ℕ) (initCounts : (m : Fin M) → Fin (K m) → ℕ)
    (initMeans : (m : Fin M) → Fin (K m) → ℝ) (m : Fin M) (k : Fin (K m)) :
    rcpContinueMean ci chooseArm X t₀ initCounts initMeans 0 m k = initMeans m k := by rfl

theorem rcpContinueCounts_succ (t₀ : ℕ) (initCounts : (m : Fin M) → Fin (K m) → ℕ)
    (initMeans : (m : Fin M) → Fin (K m) → ℝ) (s : ℕ) (m : Fin M) (k : Fin (K m)) :
    rcpContinueCounts ci chooseArm X t₀ initCounts initMeans (s + 1) m k =
      rcpContinueCounts ci chooseArm X t₀ initCounts initMeans s m k +
        if rcpContinuePullSeq ci chooseArm X t₀ initCounts initMeans s = ⟨m, k⟩ then 1 else 0 := by
  rfl

theorem rcpContinueMean_succ (t₀ : ℕ) (initCounts : (m : Fin M) → Fin (K m) → ℕ)
    (initMeans : (m : Fin M) → Fin (K m) → ℝ) (s : ℕ) (m : Fin M) (k : Fin (K m)) :
    rcpContinueMean ci chooseArm X t₀ initCounts initMeans (s + 1) m k =
      if rcpContinuePullSeq ci chooseArm X t₀ initCounts initMeans s = ⟨m, k⟩ then
        rcpContinueMean ci chooseArm X t₀ initCounts initMeans s m k +
          (X m k (rcpContinueCounts ci chooseArm X t₀ initCounts initMeans s m k) -
            rcpContinueMean ci chooseArm X t₀ initCounts initMeans s m k) /
            ((rcpContinueCounts ci chooseArm X t₀ initCounts initMeans s m k : ℝ) + 1)
      else rcpContinueMean ci chooseArm X t₀ initCounts initMeans s m k := by
  rfl

theorem rcpContinuePullSeq_def (t₀ : ℕ) (initCounts : (m : Fin M) → Fin (K m) → ℕ)
    (initMeans : (m : Fin M) → Fin (K m) → ℝ) (s : ℕ) :
    rcpContinuePullSeq ci chooseArm X t₀ initCounts initMeans s =
      chooseArm (rcpStepPotential ci (rcpContinueCounts ci chooseArm X t₀ initCounts initMeans s)
        (rcpContinueMean ci chooseArm X t₀ initCounts initMeans s) (t₀ + s)) := by
  rfl

/-- Incrementally maintained pull counts `T_{mk}(t)` of zero-initialized RCP. -/
noncomputable def rcpIncrementalCounts (t : ℕ) (m : Fin M) (k : Fin (K m)) : ℕ :=
  rcpContinueCounts ci chooseArm X 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) t m k

/-- Incrementally maintained empirical means `μ̂_{mk}(t)` of zero-initialized RCP. -/
noncomputable def rcpIncrementalMean (t : ℕ) (m : Fin M) (k : Fin (K m)) : ℝ :=
  rcpContinueMean ci chooseArm X 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) t m k

/-- Arm-pull sequence `I(t)` generated by zero-initialized RCP. -/
noncomputable def rcpPullSeq (t : ℕ) : ArmIndex K :=
  rcpContinuePullSeq ci chooseArm X 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) t

@[simp, grind =]
theorem rcpIncrementalCounts_zero (m : Fin M) (k : Fin (K m)) :
    rcpIncrementalCounts ci chooseArm X 0 m k = 0 := by rfl

@[simp, grind =]
theorem rcpIncrementalMean_zero (m : Fin M) (k : Fin (K m)) :
    rcpIncrementalMean ci chooseArm X 0 m k = 0 := by rfl

/-- Single-step O(1) incremental count update rule of RCP. -/
theorem rcpIncrementalCounts_succ (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    rcpIncrementalCounts ci chooseArm X (t + 1) m k =
      rcpIncrementalCounts ci chooseArm X t m k +
        if rcpPullSeq ci chooseArm X t = ⟨m, k⟩ then 1 else 0 := by rfl

/-- Single-step O(1) incremental empirical-mean update rule of RCP. -/
theorem rcpIncrementalMean_succ (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    rcpIncrementalMean ci chooseArm X (t + 1) m k =
      if rcpPullSeq ci chooseArm X t = ⟨m, k⟩ then
        rcpIncrementalMean ci chooseArm X t m k +
          (X m k (rcpIncrementalCounts ci chooseArm X t m k) -
            rcpIncrementalMean ci chooseArm X t m k) /
            ((rcpIncrementalCounts ci chooseArm X t m k : ℝ) + 1)
      else rcpIncrementalMean ci chooseArm X t m k := by rfl

/-- **Incremental-to-batch count equivalence**: `rcpIncrementalCounts` equals `pullCount`. -/
theorem rcpIncrementalCounts_eq_pullCount (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    rcpIncrementalCounts ci chooseArm X t m k = pullCount (rcpPullSeq ci chooseArm X) t m k :=
  congr_fun (congr_fun (incrementalLoop_eq_batch
    (fun r c μ ↦ chooseArm (rcpStepPotential ci c μ (0 + r))) X t).1 m) k

/-- **Incremental-to-batch mean equivalence**: `rcpIncrementalMean` equals `empiricalMean`. -/
theorem rcpIncrementalMean_eq_empiricalMean (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    rcpIncrementalMean ci chooseArm X t m k = empiricalMean (rcpPullSeq ci chooseArm X) X t m k :=
  congr_fun (congr_fun (incrementalLoop_eq_batch
    (fun r c μ ↦ chooseArm (rcpStepPotential ci c μ (0 + r))) X t).2 m) k

/-- Self-referential batch selection equation for `rcpPullSeq` at step `t`. -/
theorem rcpPullSeq_eq_chooseArm (t : ℕ) :
    rcpPullSeq ci chooseArm X t =
      chooseArm (rcpPotentialAt ci (rcpPullSeq ci chooseArm X) X t) := by
  unfold rcpPullSeq rcpContinuePullSeq
  have hC : rcpContinueCounts ci chooseArm X 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) t =
      pullCount (rcpPullSeq ci chooseArm X) t :=
    funext fun m ↦ funext fun k ↦ rcpIncrementalCounts_eq_pullCount ci chooseArm X t m k
  have hM : rcpContinueMean ci chooseArm X 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) t =
      empiricalMean (rcpPullSeq ci chooseArm X) X t :=
    funext fun m ↦ funext fun k ↦ rcpIncrementalMean_eq_empiricalMean ci chooseArm X t m k
  rw [hC, hM, Nat.zero_add]; rfl

/-- Empirical best-arm recommendation `J_m(n) ∈ empiricalOptimalArms` after `n` rounds. -/
noncomputable def rcpRecommend (n : ℕ) (m : Fin M) : Fin (K m) :=
  defaultChooseInBandit (empiricalMean (rcpPullSeq ci chooseArm X) X n m)

theorem rcpRecommend_def (n : ℕ) (m : Fin M) :
    rcpRecommend ci chooseArm X n m =
      defaultChooseInBandit (empiricalMean (rcpPullSeq ci chooseArm X) X n m) := by rfl

/-- Every recommended arm `rcpRecommend ci chooseArm X n m` belongs to `empiricalOptimalArms`. -/
theorem rcpRecommend_mem_empiricalOptimalArms (n : ℕ) (m : Fin M) :
    rcpRecommend ci chooseArm X n m ∈
      empiricalOptimalArms (empiricalMean (rcpPullSeq ci chooseArm X) X n m) :=
  defaultChooseInBandit_mem_empiricalOptimalArms _

/-- Finite-horizon `n`-round RCP execution returning pull prefix and recommendations `J_m(n)`. -/
noncomputable def rcpRun (n : ℕ) : (Fin n → ArmIndex K) × ((m : Fin M) → Fin (K m)) :=
  (fun s ↦ rcpPullSeq ci chooseArm X s.val, rcpRecommend ci chooseArm X n)

theorem rcpRun_def (n : ℕ) :
    rcpRun ci chooseArm X n =
      (fun s ↦ rcpPullSeq ci chooseArm X s.val, rcpRecommend ci chooseArm X n) := by rfl

/-- **Horizon invariance of arm pulls** across any horizon extension `n₁ ≤ n₂`. -/
theorem rcpRun_fst_eq_of_le {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (s : Fin n₁) :
    (rcpRun ci chooseArm X n₂).1 (Fin.castLE hn s) = (rcpRun ci chooseArm X n₁).1 s := by rfl

private theorem incrementalLoop_resume_eq (n₁ n₂ : ℕ) :
    let I := rcpPullSeq ci chooseArm X
    incrementalLoop (fun r c μ ↦ chooseArm (rcpStepPotential ci c μ (n₁ + r)))
        X (pullCount I n₁) (empiricalMean I X n₁) n₂ =
      (pullCount I (n₁ + n₂), empiricalMean I X (n₁ + n₂)) := by
  intro I; let step := fun r c μ ↦ chooseArm (rcpStepPotential ci c μ (n₁ + r))
  induction n₂ with
  | zero => rfl
  | succ s ih =>
    have hCh : step s (incrementalLoop step X (pullCount I n₁) (empiricalMean I X n₁) s).1
        (incrementalLoop step X (pullCount I n₁) (empiricalMean I X n₁) s).2 = I (n₁ + s) := by
      dsimp only [step]; rw [ih]; exact (rcpPullSeq_eq_chooseArm ci chooseArm X (n₁ + s)).symm
    ext m k
    · change (incrementalLoop step X (pullCount I n₁) (empiricalMean I X n₁) s).1 m k +
        (if step s _ _ = ⟨m, k⟩ then 1 else 0) = pullCount I (n₁ + (s + 1)) m k
      rw [hCh, ih, ← Nat.add_assoc, pullCount_succ]
    · change (if step s _ _ = ⟨m, k⟩ then _ else _) = empiricalMean I X (n₁ + (s + 1)) m k
      rw [hCh, ih, ← Nat.add_assoc]; by_cases hEq : I (n₁ + s) = ⟨m, k⟩
      · simp only [hEq, ↓reduceIte, empiricalMean_succ_of_eq I X hEq]
      · simp only [hEq, ↓reduceIte, empiricalMean_succ_of_ne I X hEq]

/-- **Stop-and-resume equivalence**: stopping after `n₁` rounds and continuing for `n₂` rounds
matches a single `(n₁ + n₂)`-round run in pulls, counts, empirical means, and recommendations. -/
theorem rcpContinue_eq_single_run (n₁ n₂ : ℕ) :
    let I := rcpPullSeq ci chooseArm X
    let c₁ := pullCount I n₁
    let μ₁ := empiricalMean I X n₁
    (∀ s, rcpContinuePullSeq ci chooseArm X n₁ c₁ μ₁ s = I (n₁ + s)) ∧
      rcpContinueCounts ci chooseArm X n₁ c₁ μ₁ n₂ = pullCount I (n₁ + n₂) ∧
      rcpContinueMean ci chooseArm X n₁ c₁ μ₁ n₂ = empiricalMean I X (n₁ + n₂) ∧
      (fun m ↦ defaultChooseInBandit (rcpContinueMean ci chooseArm X n₁ c₁ μ₁ n₂ m)) =
        rcpRecommend ci chooseArm X (n₁ + n₂) := by
  intro I c₁ μ₁
  have hC : ∀ s, rcpContinueCounts ci chooseArm X n₁ c₁ μ₁ s = pullCount I (n₁ + s) := fun s ↦
    funext fun m ↦ funext fun k ↦ congr_fun
      (congr_fun (congr_arg Prod.fst (incrementalLoop_resume_eq ci chooseArm X n₁ s)) m) k
  have hM : ∀ s, rcpContinueMean ci chooseArm X n₁ c₁ μ₁ s = empiricalMean I X (n₁ + s) := fun s ↦
    funext fun m ↦ funext fun k ↦ congr_fun
      (congr_fun (congr_arg Prod.snd (incrementalLoop_resume_eq ci chooseArm X n₁ s)) m) k
  refine ⟨fun s ↦ ?_, hC n₂, hM n₂, funext fun m ↦ by rw [hM n₂, rcpRecommend_def]⟩
  unfold rcpContinuePullSeq; rw [hC s, hM s]
  exact (rcpPullSeq_eq_chooseArm ci chooseArm X (n₁ + s)).symm

end RCPExecution

/-- At every step `t`, `rcpPullSeq` maximizes `rcpPotentialAt` across `ArmIndex K`. -/
theorem rcpPotentialAt_le_rcpPullSeq [∀ m, NeZero (K m)] (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
    {chooseArm : (ArmIndex K → ℝ) → ArmIndex K}
    (hChoose : ∀ (Δ : ArmIndex K → ℝ) (p : ArmIndex K), Δ p ≤ Δ (chooseArm Δ))
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) (p : ArmIndex K) :
    rcpPotentialAt ci (rcpPullSeq ci chooseArm X) X t p ≤
      rcpPotentialAt ci (rcpPullSeq ci chooseArm X) X t (rcpPullSeq ci chooseArm X t) := by
  conv_rhs => rw [rcpPullSeq_eq_chooseArm]
  exact hChoose _ p

/-- **Causal observation-prefix invariance**: if `X₁` and `X₂` agree on every sample observed up to
round `t`, then `rcpPullSeq` agrees for `s < t` and `pullCount`, `empiricalMean`, and `rcpRun`
agree at round `t`. -/
theorem rcpRun_congr_observed [∀ m, NeZero (K m)] (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
    (chooseArm : (ArmIndex K → ℝ) → ArmIndex K) {X₁ X₂ : (m : Fin M) → Fin (K m) → ℕ → ℝ} {t : ℕ}
    (hObs : ∀ m k s, s < pullCount (rcpPullSeq ci chooseArm X₁) t m k → X₁ m k s = X₂ m k s) :
    (∀ s < t, rcpPullSeq ci chooseArm X₁ s = rcpPullSeq ci chooseArm X₂ s) ∧
      pullCount (rcpPullSeq ci chooseArm X₁) t = pullCount (rcpPullSeq ci chooseArm X₂) t ∧
      empiricalMean (rcpPullSeq ci chooseArm X₁) X₁ t =
        empiricalMean (rcpPullSeq ci chooseArm X₂) X₂ t ∧
      rcpRun ci chooseArm X₁ t = rcpRun ci chooseArm X₂ t := by
  have hStep : ∀ r ≤ t, (∀ s < r, rcpPullSeq ci chooseArm X₁ s = rcpPullSeq ci chooseArm X₂ s) ∧
      pullCount (rcpPullSeq ci chooseArm X₁) r = pullCount (rcpPullSeq ci chooseArm X₂) r ∧
      empiricalMean (rcpPullSeq ci chooseArm X₁) X₁ r =
        empiricalMean (rcpPullSeq ci chooseArm X₂) X₂ r := by
    intro r hr; induction r with
    | zero => exact ⟨fun _ hs ↦ absurd hs (Nat.not_lt_zero _),
        funext fun _ ↦ funext fun _ ↦ by simp, funext fun _ ↦ funext fun _ ↦ by simp⟩
    | succ r ih =>
      obtain ⟨ihP, ihC, ihM⟩ := ih (Nat.le_of_succ_le hr)
      have hPr : rcpPullSeq ci chooseArm X₁ r = rcpPullSeq ci chooseArm X₂ r := by
        rw [rcpPullSeq_eq_chooseArm, rcpPullSeq_eq_chooseArm]
        congr 1; ext p; simp only [rcpPotentialAt, ihC, ihM]
      refine ⟨fun s hs ↦ (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (ihP s) (· ▸ hPr),
        funext fun m ↦ funext fun k ↦ by rw [pullCount_succ, pullCount_succ, ihC, hPr],
        funext fun m ↦ funext fun k ↦ ?_⟩
      by_cases hEq : rcpPullSeq ci chooseArm X₁ r = ⟨m, k⟩
      · have h1 : pullCount (rcpPullSeq ci chooseArm X₁) (r + 1) m k =
            pullCount (rcpPullSeq ci chooseArm X₁) r m k + 1 := by simp [pullCount_succ, hEq]
        have h2 : pullCount (rcpPullSeq ci chooseArm X₁) (r + 1) m k ≤
            pullCount (rcpPullSeq ci chooseArm X₁) t m k := pullCount_monotone _ m k hr
        rw [empiricalMean_succ_of_eq _ _ hEq, empiricalMean_succ_of_eq _ _ (hPr.symm.trans hEq),
          hObs m k _ (by omega), ihC, ihM]
      · rw [empiricalMean_succ_of_ne _ _ hEq,
          empiricalMean_succ_of_ne _ _ (fun h2 ↦ hEq (hPr.trans h2)), ihM]
  obtain ⟨hPull, hC, hM⟩ := hStep t le_rfl
  refine ⟨hPull, hC, hM, ?_⟩
  rw [rcpRun_def, rcpRun_def, Prod.mk.injEq]
  exact ⟨funext fun s ↦ hPull s.val s.isLt,
    funext fun m ↦ by rw [rcpRecommend_def, rcpRecommend_def, hM]⟩

/-- Intermediate recommendations `J_m(t)` depend only on the first `t` reward samples per arm. -/
theorem rcpRecommend_congr_prefix [∀ m, NeZero (K m)] (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
    (chooseArm : (ArmIndex K → ℝ) → ArmIndex K) {X₁ X₂ : (m : Fin M) → Fin (K m) → ℕ → ℝ} {t : ℕ}
    (hPrefix : ∀ m k, ∀ s < t, X₁ m k s = X₂ m k s) :
    rcpRecommend ci chooseArm X₁ t = rcpRecommend ci chooseArm X₂ t :=
  congr_arg Prod.snd (rcpRun_congr_observed ci chooseArm (t := t) fun m k s hs ↦
    hPrefix m k s (lt_of_lt_of_le hs (pullCount_le _ t m k))).2.2.2

/-! ### Round-Independent O(1) Confidence Bound Invariance -/

/-- For round-independent `ci`, unselected pairs `⟨m, k⟩ ≠ I t` keep identical bounds. -/
theorem ci_succ_eq_of_ne {ci : ℝ → ℕ → ℕ → ℝ × ℝ} (hci : ∀ mu n r₁ r₂, ci mu n r₁ = ci mu n r₂)
    (I : ℕ → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ)
    {t : ℕ} {m : Fin M} {k : Fin (K m)} (hNe : I t ≠ ⟨m, k⟩) :
    ci (empiricalMean I X (t + 1) m k) (pullCount I (t + 1) m k) (t + 2) =
      ci (empiricalMean I X t m k) (pullCount I t m k) (t + 1) := by
  have hcnt : pullCount I (t + 1) m k = pullCount I t m k := by simp [pullCount_succ, hNe]
  rw [hcnt, empiricalMean_succ_of_ne I X hNe, hci]

/-- For any bandit `m` not pulled at step `t`, `empiricalBestMean` in bandit `m` is unchanged. -/
theorem empiricalBestMean_succ_of_bandit_ne [∀ m, NeZero (K m)]
    (I : ℕ → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ)
    {t : ℕ} {m : Fin M} (hm : (I t).1 ≠ m) :
    empiricalBestMean (empiricalMean I X (t + 1) m) =
      empiricalBestMean (empiricalMean I X t m) := by
  have hEq : empiricalMean I X (t + 1) m = empiricalMean I X t m :=
    funext fun _ ↦ empiricalMean_succ_of_ne I X (fun h ↦ hm (congr_arg Sigma.fst h))
  rw [hEq]

/-- For round-independent `ci` and any bandit `m ≠ (I t).1`, every `rcpPotentialAt` in bandit `m`
is invariant between step `t` and step `t + 1`. -/
theorem rcpPotentialAt_succ_of_bandit_ne [∀ m, NeZero (K m)]
    {ci : ℝ → ℕ → ℕ → ℝ × ℝ} (hci : ∀ mu n r₁ r₂, ci mu n r₁ = ci mu n r₂)
    (I : ℕ → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ)
    {t : ℕ} {m : Fin M} (hm : (I t).1 ≠ m) (k : Fin (K m)) :
    rcpPotentialAt ci I X (t + 1) ⟨m, k⟩ = rcpPotentialAt ci I X t ⟨m, k⟩ := by
  have hNe : I t ≠ ⟨m, k⟩ := fun hEq ↦ hm (congr_arg Sigma.fst hEq)
  have hci_eq : ci (empiricalMean I X (t + 1) m k) (pullCount I (t + 1) m k) (t + 1 + 1) =
      ci (empiricalMean I X t m k) (pullCount I t m k) (t + 1) := ci_succ_eq_of_ne hci I X hNe
  simp only [rcpPotentialAt_def]
  rw [hci_eq, empiricalBestMean_succ_of_bandit_ne I X hm, empiricalMean_succ_of_ne I X hNe]

/-! ### Dynamic Bandit and Arm Addition Initialization -/

section DynamicAddition

variable {M' : ℕ} {K' : Fin M' → ℕ} (hM : M ≤ M') (hK : ∀ m : Fin M, K m ≤ K' (Fin.castLE hM m))

/-- Embedding of `ArmIndex K` into an expanded environment with `M ≤ M'` and `K m ≤ K' m`. -/
def embedEnvironmentArm (p : ArmIndex K) : ArmIndex K' :=
  ⟨Fin.castLE hM p.1, Fin.castLE (hK p.1) p.2⟩

private theorem embedEnvironmentArm_inj : Function.Injective (embedEnvironmentArm hM hK) := by
  rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ hEq
  have hm : m₁ = m₂ := Fin.castLE_injective hM (congr_arg Sigma.fst hEq)
  subst hm
  exact Sigma.ext rfl (heq_of_eq (Fin.castLE_injective (hK m₁) (eq_of_heq (Sigma.mk.inj hEq).2)))

/-- Adding new bandits or arms preserves `pullCount` and `empiricalMean` of all existing arms. -/
theorem embedEnvironmentArm_preserves_existing (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (X' : (m' : Fin M') → Fin (K' m') → ℕ → ℝ)
    (hX : ∀ m k s, X' (Fin.castLE hM m) (Fin.castLE (hK m) k) s = X m k s)
    (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    let I' := fun s ↦ embedEnvironmentArm hM hK (I s)
    pullCount I' t (Fin.castLE hM m) (Fin.castLE (hK m) k) = pullCount I t m k ∧
      empiricalMean I' X' t (Fin.castLE hM m) (Fin.castLE (hK m) k) = empiricalMean I X t m k := by
  intro I'
  have hCnt : pullCount I' t (Fin.castLE hM m) (Fin.castLE (hK m) k) = pullCount I t m k := by
    rw [pullCount_def, pullCount_def]; congr 1; ext s
    change s ∈ (Finset.range t).filter
        (fun r ↦ embedEnvironmentArm hM hK (I r) = embedEnvironmentArm hM hK ⟨m, k⟩) ↔ _
    simp only [Finset.mem_filter, (embedEnvironmentArm_inj hM hK).eq_iff]
  exact ⟨hCnt, by rw [empiricalMean_def, empiricalMean_def, hCnt, funext (hX m k)]⟩

/-- Newly added bandits (`M ≤ m'.val`) have `pullCount = 0` and `empiricalMean = 0`. -/
theorem embedEnvironmentArm_new_bandit_zero (I : ℕ → ArmIndex K)
    (X' : (m' : Fin M') → Fin (K' m') → ℕ → ℝ) (t : ℕ) {m' : Fin M'} (hm' : M ≤ m'.val)
    (k' : Fin (K' m')) :
    let I' := fun s ↦ embedEnvironmentArm hM hK (I s)
    pullCount I' t m' k' = 0 ∧ empiricalMean I' X' t m' k' = 0 := by
  intro I'
  have hCnt : pullCount I' t m' k' = 0 := by
    rw [pullCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _ hEq
    have hlt : (I' s).1.val < M := (I s).1.isLt
    rw [hEq] at hlt; dsimp only at hlt; omega
  exact ⟨hCnt, by rw [empiricalMean_def, hCnt, sampleMean_zero]⟩

/-- Newly added arms (`K m ≤ k'.val`) in existing bandit `m` have zero counts and zero means. -/
theorem embedEnvironmentArm_new_arm_zero (I : ℕ → ArmIndex K)
    (X' : (m' : Fin M') → Fin (K' m') → ℕ → ℝ) (t : ℕ) (m : Fin M)
    {k' : Fin (K' (Fin.castLE hM m))} (hk' : K m ≤ k'.val) :
    let I' := fun s ↦ embedEnvironmentArm hM hK (I s)
    pullCount I' t (Fin.castLE hM m) k' = 0 ∧
      empiricalMean I' X' t (Fin.castLE hM m) k' = 0 := by
  intro I'
  have hCnt : pullCount I' t (Fin.castLE hM m) k' = 0 := by
    rw [pullCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _ hEq
    have hm : (I s).1 = m := Fin.castLE_injective hM (congr_arg Sigma.fst hEq)
    subst hm
    have hkEq : Fin.castLE (hK (I s).1) (I s).2 = k' := eq_of_heq (Sigma.mk.inj hEq).2
    have hlt : (Fin.castLE (hK (I s).1) (I s).2).val < K (I s).1 := (I s).2.isLt
    rw [hkEq] at hlt; omega
  exact ⟨hCnt, by rw [empiricalMean_def, hCnt, sampleMean_zero]⟩

end DynamicAddition

/-! ### Uniform Bandit Selection Variant -/

/-- Total number of pulls `∑ k, T_{mk}(t)` allocated to bandit `m` during the first `t` rounds. -/
def banditPullCount (I : ℕ → ArmIndex K) (t : ℕ) (m : Fin M) : ℕ := ∑ k, pullCount I t m k

theorem banditPullCount_def (I : ℕ → ArmIndex K) (t : ℕ) (m : Fin M) :
    banditPullCount I t m = ∑ k : Fin (K m), pullCount I t m k := by rfl

@[simp, grind =]
theorem banditPullCount_zero (I : ℕ → ArmIndex K) (m : Fin M) :
    banditPullCount I 0 m = 0 := by simp [banditPullCount]

/-- One-step update of `banditPullCount`: increments by `1` if `(I t).1 = m` and `0` otherwise. -/
theorem banditPullCount_succ (I : ℕ → ArmIndex K) (t : ℕ) (m : Fin M) :
    banditPullCount I (t + 1) m = banditPullCount I t m + if (I t).1 = m then 1 else 0 := by
  simp only [banditPullCount]; simp_rw [pullCount_succ]; rw [Finset.sum_add_distrib]; congr 1
  rcases I t with ⟨m₀, k₀⟩; by_cases hm : m₀ = m
  · subst hm
    have hite : (∑ k : Fin (K m₀), if (⟨m₀, k₀⟩ : ArmIndex K) = ⟨m₀, k⟩ then 1 else 0) =
        ∑ k : Fin (K m₀), if k₀ = k then 1 else 0 := Finset.sum_congr rfl fun k _ ↦ by simp
    simp only [↓reduceIte, hite, Finset.sum_ite_eq Finset.univ k₀, Finset.mem_univ]
  · simp only [hm, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (⟨m₀, k₀⟩ : ArmIndex K) ≠ ⟨m, k⟩ := fun hEq ↦ hm (congr_arg Sigma.fst hEq)
    simp only [hne, ↓reduceIte]

/-- Total `banditPullCount` summed across all `M` bandits after `t` rounds equals `t`. -/
@[simp]
theorem sum_banditPullCount (I : ℕ → ArmIndex K) (t : ℕ) :
    ∑ m : Fin M, banditPullCount I t m = t :=
  (Fintype.sum_sigma (f := fun p : ArmIndex K ↦ pullCount I t p.1 p.2)).symm.trans
    (sum_pullCount I t)

/-- Round-robin bandit index `⟨t % M, ...⟩` selected at 0-indexed step `t`. -/
def roundRobinBandit (M : ℕ) [NeZero M] (t : ℕ) : Fin M := ⟨t % M, Nat.mod_lt t (NeZero.pos M)⟩

@[simp]
theorem val_roundRobinBandit (M : ℕ) [NeZero M] (t : ℕ) :
    (roundRobinBandit M t).val = t % M := by rfl

private theorem banditPullCount_roundRobin_block [NeZero M]
    {I : ℕ → ArmIndex K} (hRR : ∀ s, (I s).1 = roundRobinBandit M s)
    (q : ℕ) {r : ℕ} (hr : r ≤ M) (m : Fin M) :
    banditPullCount I (q * M + r) m = banditPullCount I (q * M) m + if m.val < r then 1 else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr_lt : r < M := Nat.lt_of_succ_le hr
    rw [← Nat.add_assoc, banditPullCount_succ, ih (Nat.le_of_succ_le hr), hRR]
    have hmod : (q * M + r) % M = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    have hEq_iff : roundRobinBandit M (q * M + r) = m ↔ r = m.val := by
      rw [Fin.ext_iff, val_roundRobinBandit, hmod]
    by_cases hEq : roundRobinBandit M (q * M + r) = m
    · have _ := hEq_iff.mp hEq; simp only [hEq, ↓reduceIte]; split_ifs <;> omega
    · have _ := mt hEq_iff.mpr hEq; simp only [hEq, ↓reduceIte]; split_ifs <;> omega

private theorem banditPullCount_roundRobin_mul [NeZero M]
    {I : ℕ → ArmIndex K} (hRR : ∀ s, (I s).1 = roundRobinBandit M s) (q : ℕ) (m : Fin M) :
    banditPullCount I (q * M) m = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, banditPullCount_roundRobin_block hRR q (le_refl M) m, ih]; simp [m.isLt]

section UniformBandit

variable [NeZero M] [∀ m, NeZero (K m)] (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
  (chooseInBandit : (m : Fin M) → (Fin (K m) → ℝ) → Fin (K m))
  (X : (m : Fin M) → Fin (K m) → ℕ → ℝ)

/-- Arm-pull trajectory of the Uniform Bandit Selection RCP variant. -/
noncomputable def uniformBanditRCPSeq (t : ℕ) : ArmIndex K :=
  let stepPick := fun s c μ ↦
    let m := roundRobinBandit M s
    (⟨m, chooseInBandit m (fun k ↦ rcpStepPotential ci c μ s ⟨m, k⟩)⟩ : ArmIndex K)
  let st := incrementalLoop stepPick X (fun _ _ ↦ 0) (fun _ _ ↦ 0) t
  stepPick t st.1 st.2

@[simp]
theorem fst_uniformBanditRCPSeq (t : ℕ) :
    (uniformBanditRCPSeq ci chooseInBandit X t).1 = roundRobinBandit M t := by rfl

/-- Batch characterization of `uniformBanditRCPSeq` at step `t`. -/
theorem uniformBanditRCPSeq_eq (t : ℕ) :
    uniformBanditRCPSeq ci chooseInBandit X t =
      ⟨roundRobinBandit M t, chooseInBandit (roundRobinBandit M t)
        (fun k ↦ rcpPotentialAt ci (uniformBanditRCPSeq ci chooseInBandit X) X t
          ⟨roundRobinBandit M t, k⟩)⟩ := by
  let stepPick := fun s c μ ↦
    let m := roundRobinBandit M s
    (⟨m, chooseInBandit m (fun k ↦ rcpStepPotential ci c μ s ⟨m, k⟩)⟩ : ArmIndex K)
  obtain ⟨hC, hM⟩ := incrementalLoop_eq_batch stepPick X t
  unfold uniformBanditRCPSeq; change stepPick t _ _ = _; dsimp only [stepPick]; rw [hC, hM]; rfl

/-- Closed-form bandit pull count under `uniformBanditRCPSeq` at any round `t`. -/
theorem banditPullCount_uniformBanditRCPSeq_eq (t : ℕ) (m : Fin M) :
    banditPullCount (uniformBanditRCPSeq ci chooseInBandit X) t m =
      t / M + if m.val < t % M then 1 else 0 := by
  have hRR := fst_uniformBanditRCPSeq ci chooseInBandit X
  have hdiv : (t / M) * M + t % M = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t M
  conv_lhs => rw [← hdiv]
  rw [banditPullCount_roundRobin_block hRR (t / M) (Nat.le_of_lt (Nat.mod_lt t (NeZero.pos M))) m,
    banditPullCount_roundRobin_mul hRR (t / M) m]

/-- Exact balanced allocation: after `q * M` rounds, every bandit has been pulled `q` times. -/
@[simp]
theorem banditPullCount_uniformBanditRCPSeq_mul (q : ℕ) (m : Fin M) :
    banditPullCount (uniformBanditRCPSeq ci chooseInBandit X) (q * M) m = q :=
  banditPullCount_roundRobin_mul (fst_uniformBanditRCPSeq ci chooseInBandit X) q m

/-- At every round `t`, any two bandits differ in pull count by at most `1`. -/
theorem banditPullCount_uniformBanditRCPSeq_le_add_one (t : ℕ) (m₁ m₂ : Fin M) :
    banditPullCount (uniformBanditRCPSeq ci chooseInBandit X) t m₁ ≤
      banditPullCount (uniformBanditRCPSeq ci chooseInBandit X) t m₂ + 1 := by
  rw [banditPullCount_uniformBanditRCPSeq_eq, banditPullCount_uniformBanditRCPSeq_eq]
  split_ifs <;> omega

end UniformBandit

/-- Within `m_t = roundRobinBandit M t`, `uniformBanditRCPSeq` maximizes `rcpPotentialAt`. -/
theorem rcpPotentialAt_le_uniformBanditRCPSeq [NeZero M] [∀ m, NeZero (K m)]
    (ci : ℝ → ℕ → ℕ → ℝ × ℝ) {chooseInBandit : (m : Fin M) → (Fin (K m) → ℝ) → Fin (K m)}
    (hChoose : ∀ (m : Fin M) (Δ : Fin (K m) → ℝ) (k : Fin (K m)), Δ k ≤ Δ (chooseInBandit m Δ))
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) (k : Fin (K (roundRobinBandit M t))) :
    rcpPotentialAt ci (uniformBanditRCPSeq ci chooseInBandit X) X t ⟨roundRobinBandit M t, k⟩ ≤
      rcpPotentialAt ci (uniformBanditRCPSeq ci chooseInBandit X) X t
        (uniformBanditRCPSeq ci chooseInBandit X t) := by
  conv_rhs => rw [uniformBanditRCPSeq_eq]
  exact hChoose (roundRobinBandit M t)
    (fun j ↦ rcpPotentialAt ci (uniformBanditRCPSeq ci chooseInBandit X) X t
      ⟨roundRobinBandit M t, j⟩) k

end MultiBandit

end Papers.arxiv_2507_00451
