module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.SuperStableMatching
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Tactic

/-!
# Problem Formulation, Regret Measures, and Gap Completeness (`arxiv-2506.15926`, §§2–3.1)

This module formalizes Section 2 (*Problem Formulation*) and Section 3.1 (*Gap Definitions and
Admissible Set Completeness*) of Soumya Basu, *"Competing Bandits in Matching Markets via Super
Stability"* (`arXiv:2506.15926v2`):

1. **Two-sided valuations, strict rankings, pessimal stable rewards, and regrets (§2)**:
   `HasNoTies`, `trueUserRank`, `trueArmRank`, `trueStableMatchings`, `userPessimalMatching`,
   `armPessimalMatching`, `userPessimalReward`, `armPessimalReward`, `userMinReward`,
   `armMinReward`, `expectedUserRegret`, `expectedArmRegret`, `expectedBinaryStableRegret`, and
   the `[0, 1]`-bounded and normalized pessimal-vs-binary regret domination inequalities.
2. **Spieker's proposition and super-stability corollary (§2.1)**:
   `prop_spieker` (Proposition 2.1, `\label{prop:spieker}`) and `corr_super_stable`
   (Corollary 2.1.1, `\label{corr:super-stable}`).
3. **Minimum gap, admissible gap, overlap width, Lemma 3.1, and gap separation (§3.1, App. A)**:
   `comparableGaps`, `minGap`, `admissibleGap`, `fullMinGap`, `overlapWidth`, positivity and
   attainment on `1 ≤ N` and `2 ≤ K`, `lemm_structural_main` (Lemma 3.1,
   `\label{lemm:structural-main}`), `fullMinGap_le_admissibleGap`, and the cyclic separation
   family `motivatingUserMean`, `motivatingArmMean`, `motivatingUserDag`, `motivatingArmDag`,
   `hasNoTies_motivatingMean`, `motivatingMean_mem_Ioo`, `superStableMatchings_motivatingDag_eq`,
   `motivatingSeparation_superStable_and_gap`, and `motivatingSeparation_ratio`
   (`centralized.tex:87–100`).

## Main declarations

- `Papers.«arxiv-2506.15926».HasNoTies`, `Papers.«arxiv-2506.15926».trueUserRank`,
  `Papers.«arxiv-2506.15926».trueArmRank`, `Papers.«arxiv-2506.15926».trueStableMatchings`.
- `Papers.«arxiv-2506.15926».userPessimalMatching`, `Papers.«arxiv-2506.15926».armPessimalMatching`,
  `Papers.«arxiv-2506.15926».userPessimalReward`, `Papers.«arxiv-2506.15926».armPessimalReward`,
  `Papers.«arxiv-2506.15926».expectedUserRegret`, `Papers.«arxiv-2506.15926».expectedArmRegret`,
  `Papers.«arxiv-2506.15926».expectedBinaryStableRegret`,
  `Papers.«arxiv-2506.15926».expectedUserRegret_le_binaryRegret_of_Icc`,
  `Papers.«arxiv-2506.15926».expectedArmRegret_le_binaryRegret_of_Icc`.
- `Papers.«arxiv-2506.15926».prop_spieker`, `Papers.«arxiv-2506.15926».corr_super_stable`.
- `Papers.«arxiv-2506.15926».minGap`, `Papers.«arxiv-2506.15926».admissibleGap`,
  `Papers.«arxiv-2506.15926».overlapWidth`, `Papers.«arxiv-2506.15926».lemm_structural_main`,
  `Papers.«arxiv-2506.15926».hasNoTies_motivatingMean`,
  `Papers.«arxiv-2506.15926».motivatingMean_mem_Ioo`,
  `Papers.«arxiv-2506.15926».superStableMatchings_motivatingDag_eq`,
  `Papers.«arxiv-2506.15926».motivatingSeparation_superStable_and_gap`,
  `Papers.«arxiv-2506.15926».motivatingSeparation_ratio`.
-/

public section

open scoped BigOperators
open MeasureTheory Relation GameTheory

namespace Papers.arxiv_2506_15926

private theorem finite_pequiv (α β : Type*) [Finite α] [Finite β] : Finite (α ≃. β) :=
  Finite.of_injective (fun M : α ≃. β ↦ (M : α → Option β)) fun _ _ h ↦ PEquiv.ext (congrFun h)

section ProblemFormulation

/-- Underlying mean reward tables `(μ, γ)` have no ties if every user `i ∈ [N]` assigns distinct
mean rewards across arms `[K]` and every arm `j ∈ [K]` assigns distinct mean rewards across users
`[N]`. -/
def HasNoTies {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) : Prop :=
  (∀ i : Fin N, Function.Injective (μ i)) ∧ ∀ j : Fin K, Function.Injective (γ j)

theorem hasNoTies_def {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) :
    HasNoTies μ γ =
      ((∀ i : Fin N, Function.Injective (μ i)) ∧ ∀ j : Fin K, Function.Injective (γ j)) := by rfl

@[simp, grind =]
theorem hasNoTies_iff {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} :
    HasNoTies μ γ ↔
      (∀ i : Fin N, Function.Injective (μ i)) ∧ ∀ j : Fin K, Function.Injective (γ j) := by rfl

theorem HasNoTies.user_inj {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    (hnt : HasNoTies μ γ) (i : Fin N) : Function.Injective (μ i) :=
  (hasNoTies_iff.mp hnt).1 i

theorem HasNoTies.arm_inj {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    (hnt : HasNoTies μ γ) (j : Fin K) : Function.Injective (γ j) :=
  (hasNoTies_iff.mp hnt).2 j

/-- True strict preference linear order `F*_{u, i}` of user `i ∈ [N]` induced by no-tie valuations
`(μ, γ)`. -/
@[instance_reducible]
noncomputable def trueUserRank {N K : ℕ} (μ : Fin N → Fin K → ℝ) {γ : Fin K → Fin N → ℝ}
    (hnt : HasNoTies μ γ) (i : Fin N) : LinearOrder (Fin K) :=
  LinearOrder.lift' (μ i) (hnt.user_inj i)

@[simp]
theorem trueUserRank_lt_iff {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {hnt : HasNoTies μ γ} {i : Fin N} {j₁ j₂ : Fin K} :
    @LT.lt (Fin K) (trueUserRank μ hnt i).toLT j₁ j₂ ↔ μ i j₁ < μ i j₂ := by
  unfold trueUserRank
  rfl

@[simp]
theorem trueUserRank_le_iff {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {hnt : HasNoTies μ γ} {i : Fin N} {j₁ j₂ : Fin K} :
    @LE.le (Fin K) (trueUserRank μ hnt i).toLE j₁ j₂ ↔ μ i j₁ ≤ μ i j₂ := by
  unfold trueUserRank
  rfl

/-- True strict preference linear order `F*_{a, j}` of arm `j ∈ [K]` induced by no-tie valuations
`(μ, γ)`. -/
@[instance_reducible]
noncomputable def trueArmRank {N K : ℕ} {μ : Fin N → Fin K → ℝ} (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) (j : Fin K) : LinearOrder (Fin N) :=
  LinearOrder.lift' (γ j) (hnt.arm_inj j)

@[simp]
theorem trueArmRank_lt_iff {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {hnt : HasNoTies μ γ} {j : Fin K} {i₁ i₂ : Fin N} :
    @LT.lt (Fin N) (trueArmRank γ hnt j).toLT i₁ i₂ ↔ γ j i₁ < γ j i₂ := by
  unfold trueArmRank
  rfl

@[simp]
theorem trueArmRank_le_iff {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {hnt : HasNoTies μ γ} {j : Fin K} {i₁ i₂ : Fin N} :
    @LE.le (Fin N) (trueArmRank γ hnt j).toLE i₁ i₂ ↔ γ j i₁ ≤ γ j i₂ := by
  unfold trueArmRank
  rfl

/-- Set of stable matchings `Stable(F*_u, F*_a)` under no-tie mean valuations `(μ, γ)`
(Definition 1, `problem.tex:20–22`). -/
noncomputable def trueStableMatchings {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) : Set (Fin N ≃. Fin K) :=
  stableMatchings (trueUserRank μ hnt) (trueArmRank γ hnt)

theorem trueStableMatchings_def {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) :
    trueStableMatchings μ γ hnt =
      stableMatchings (trueUserRank μ hnt) (trueArmRank γ hnt) := by rfl

@[simp]
theorem mem_trueStableMatchings_iff {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {hnt : HasNoTies μ γ} {M : Fin N ≃. Fin K} :
    M ∈ trueStableMatchings μ γ hnt ↔
      IsStableMatching (trueUserRank μ hnt) (trueArmRank γ hnt) M := by
  unfold trueStableMatchings
  exact mem_stableMatchings_iff

/-- User-pessimal (arm-optimal) stable matching `M(u) ∈ Stable(F*_u, F*_a)` (`problem.tex:23–24`).
-/
noncomputable def userPessimalMatching {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) : Fin N ≃. Fin K :=
  armOptimalMatching (trueUserRank μ hnt) (trueArmRank γ hnt)

theorem userPessimalMatching_mem {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) :
    userPessimalMatching μ γ hnt ∈ trueStableMatchings μ γ hnt := by
  unfold userPessimalMatching trueStableMatchings
  exact mem_stableMatchings_iff.mpr
    (isStableMatching_armOptimalMatching (trueUserRank μ hnt) (trueArmRank γ hnt))

/-- Arm-pessimal (user-optimal) stable matching `M(a) ∈ Stable(F*_u, F*_a)` (`problem.tex:24`). -/
noncomputable def armPessimalMatching {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) : Fin N ≃. Fin K :=
  userOptimalMatching (trueUserRank μ hnt) (trueArmRank γ hnt)

theorem armPessimalMatching_mem {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) :
    armPessimalMatching μ γ hnt ∈ trueStableMatchings μ γ hnt := by
  unfold armPessimalMatching trueStableMatchings
  exact mem_stableMatchings_iff.mpr
    (isStableMatching_userOptimalMatching (trueUserRank μ hnt) (trueArmRank γ hnt))

/-- Expected single-round reward of user `i` under matching `M` (`0` if unmatched). -/
def userMatchReward {N K : ℕ} (μ : Fin N → Fin K → ℝ) (M : Fin N ≃. Fin K) (i : Fin N) : ℝ :=
  match M i with
  | none => 0
  | some j => μ i j

@[simp]
theorem userMatchReward_none {N K : ℕ} (μ : Fin N → Fin K → ℝ) {M : Fin N ≃. Fin K} {i : Fin N}
    (h : M i = none) : userMatchReward μ M i = 0 := by
  simp [userMatchReward, h]

@[simp]
theorem userMatchReward_some {N K : ℕ} (μ : Fin N → Fin K → ℝ) {M : Fin N ≃. Fin K} {i : Fin N}
    {j : Fin K} (h : M i = some j) : userMatchReward μ M i = μ i j := by
  simp [userMatchReward, h]

/-- Expected single-round reward of arm `j` under matching `M` (`0` if unmatched). -/
def armMatchReward {N K : ℕ} (γ : Fin K → Fin N → ℝ) (M : Fin N ≃. Fin K) (j : Fin K) : ℝ :=
  match M.symm j with
  | none => 0
  | some i => γ j i

@[simp]
theorem armMatchReward_none {N K : ℕ} (γ : Fin K → Fin N → ℝ) {M : Fin N ≃. Fin K} {j : Fin K}
    (h : M.symm j = none) : armMatchReward γ M j = 0 := by
  simp [armMatchReward, h]

@[simp]
theorem armMatchReward_some {N K : ℕ} (γ : Fin K → Fin N → ℝ) {M : Fin N ≃. Fin K} {j : Fin K}
    {i : Fin N} (h : M.symm j = some i) : armMatchReward γ M j = γ j i := by
  simp [armMatchReward, h]

/-- User-pessimal stable reward `μ_{i, pess} = μ_{i, M_i(u)}` (`problem.tex:24`). -/
noncomputable def userPessimalReward {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) (i : Fin N) : ℝ :=
  userMatchReward μ (userPessimalMatching μ γ hnt) i

/-- Arm-pessimal stable reward `γ_{j, pess} = γ_{j, M^{-1}_j(a)}` (`problem.tex:24`). -/
noncomputable def armPessimalReward {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) (j : Fin K) : ℝ :=
  armMatchReward γ (armPessimalMatching μ γ hnt) j

/-- Minimum possible single-round user expected reward `μ_{i, min}` across matched arms `[K]` and
unmatched outcome `∅` (`0` reward per `problem.tex:8`). -/
noncomputable def userMinReward {N K : ℕ} (μ : Fin N → Fin K → ℝ) (i : Fin N) : ℝ :=
  (Finset.univ.image (μ i) ∪ {0}).min' (by simp)

/-- Minimum possible single-round arm expected reward `γ_{j, min}` across matched users `[N]` and
unmatched outcome `∅` (`0` reward per `problem.tex:9`). -/
noncomputable def armMinReward {N K : ℕ} (γ : Fin K → Fin N → ℝ) (j : Fin K) : ℝ :=
  (Finset.univ.image (γ j) ∪ {0}).min' (by simp)

theorem userMinReward_le_userMatchReward {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (M : Fin N ≃. Fin K) (i : Fin N) :
    userMinReward μ i ≤ userMatchReward μ M i := by
  unfold userMinReward userMatchReward
  cases M i with
  | none => exact Finset.min'_le _ 0 (by simp)
  | some j => exact Finset.min'_le _ (μ i j) (by simp)

theorem armMinReward_le_armMatchReward {N K : ℕ} (γ : Fin K → Fin N → ℝ)
    (M : Fin N ≃. Fin K) (j : Fin K) :
    armMinReward γ j ≤ armMatchReward γ M j := by
  unfold armMinReward armMatchReward
  cases M.symm j with
  | none => exact Finset.min'_le _ 0 (by simp)
  | some i => exact Finset.min'_le _ (γ j i) (by simp)

theorem userMinReward_le_userPessimalReward {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) (i : Fin N) :
    userMinReward μ i ≤ userPessimalReward μ γ hnt i :=
  userMinReward_le_userMatchReward μ (userPessimalMatching μ γ hnt) i

theorem armMinReward_le_armPessimalReward {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) (j : Fin K) :
    armMinReward γ j ≤ armPessimalReward μ γ hnt j :=
  armMinReward_le_armMatchReward γ (armPessimalMatching μ γ hnt) j

theorem userPessimalReward_le_of_mem_trueStableMatchings {N K : ℕ}
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} {hnt : HasNoTies μ γ}
    {M : Fin N ≃. Fin K} (hM : M ∈ trueStableMatchings μ γ hnt) (i : Fin N) :
    userPessimalReward μ γ hnt i ≤ userMatchReward μ M i := by
  have hM' : IsStableMatching (trueUserRank μ hnt) (trueArmRank γ hnt) M :=
    mem_trueStableMatchings_iff.mp hM
  have hpess : IsStableMatching (trueUserRank μ hnt) (trueArmRank γ hnt)
      (userPessimalMatching μ γ hnt) :=
    mem_trueStableMatchings_iff.mp (userPessimalMatching_mem μ γ hnt)
  unfold userPessimalReward
  cases hp : userPessimalMatching μ γ hnt i with
  | none =>
    have his := isSome_eq_of_isStableMatching hM' hpess i
    rw [hp, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at his
    simp [hp, his]
  | some j₀ =>
    obtain ⟨j, hj, hle⟩ := armOptimalMatching_userPessimal hM' hp
    rw [trueUserRank_le_iff] at hle
    simpa [hp, hj] using hle

theorem armPessimalReward_le_of_mem_trueStableMatchings {N K : ℕ}
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} {hnt : HasNoTies μ γ}
    {M : Fin N ≃. Fin K} (hM : M ∈ trueStableMatchings μ γ hnt) (j : Fin K) :
    armPessimalReward μ γ hnt j ≤ armMatchReward γ M j := by
  have hM' : IsStableMatching (trueUserRank μ hnt) (trueArmRank γ hnt) M :=
    mem_trueStableMatchings_iff.mp hM
  have hpess : IsStableMatching (trueUserRank μ hnt) (trueArmRank γ hnt)
      (armPessimalMatching μ γ hnt) :=
    mem_trueStableMatchings_iff.mp (armPessimalMatching_mem μ γ hnt)
  unfold armPessimalReward
  cases hp : (armPessimalMatching μ γ hnt).symm j with
  | none =>
    have his := symm_isSome_eq_of_isStableMatching hM' hpess j
    rw [hp, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at his
    simp [hp, his]
  | some i₀ =>
    obtain ⟨i, hi, hle⟩ := userOptimalMatching_armPessimal hM' hp
    rw [trueArmRank_le_iff] at hle
    simpa [hp, hi] using hle

/-- Expected user pessimal stable regret `E[R_{u, i}(T)]` in `T` rounds (`problem.tex:26`):
`T * μ_{i, pess} - ∑_{t < T} ∑_{j ∈ [K]} μ_{i, j} * P(m_i(t) = some j)`. -/
noncomputable def expectedUserRegret {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ)
    (T : ℕ) (m : Fin T → Ω → (Fin N ≃. Fin K)) (i : Fin N) : ℝ :=
  (T : ℝ) * userPessimalReward μ γ hnt i -
    ∑ t : Fin T, ∑ j : Fin K, μ i j * ℙ.real {ω | m t ω i = some j}

theorem expectedUserRegret_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ)
    (T : ℕ) (m : Fin T → Ω → (Fin N ≃. Fin K)) (i : Fin N) :
    expectedUserRegret ℙ μ γ hnt T m i =
      (T : ℝ) * userPessimalReward μ γ hnt i -
        ∑ t : Fin T, ∑ j : Fin K, μ i j * ℙ.real {ω | m t ω i = some j} := by rfl

/-- Expected arm pessimal stable regret `E[R_{a, j}(T)]` in `T` rounds (`problem.tex:26`):
`T * γ_{j, pess} - ∑_{t < T} ∑_{i ∈ [N]} γ_{j, i} * P(m^{-1}_j(t) = some i)`. -/
noncomputable def expectedArmRegret {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ)
    (T : ℕ) (m : Fin T → Ω → (Fin N ≃. Fin K)) (j : Fin K) : ℝ :=
  (T : ℝ) * armPessimalReward μ γ hnt j -
    ∑ t : Fin T, ∑ i : Fin N, γ j i * ℙ.real {ω | (m t ω).symm j = some i}

theorem expectedArmRegret_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ)
    (T : ℕ) (m : Fin T → Ω → (Fin N ≃. Fin K)) (j : Fin K) :
    expectedArmRegret ℙ μ γ hnt T m j =
      (T : ℝ) * armPessimalReward μ γ hnt j -
        ∑ t : Fin T, ∑ i : Fin N, γ j i * ℙ.real {ω | (m t ω).symm j = some i} := by rfl

/-- Expected binary stable regret `E[R_{0/1}(T)] = ∑_{t < T} P(m(t) ∉ Stable(F*_u, F*_a))`
(`problem.tex:30`). -/
noncomputable def expectedBinaryStableRegret {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ)
    (T : ℕ) (m : Fin T → Ω → (Fin N ≃. Fin K)) : ℝ :=
  ∑ t : Fin T, ℙ.real {ω | m t ω ∉ trueStableMatchings μ γ hnt}

theorem expectedBinaryStableRegret_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ)
    (T : ℕ) (m : Fin T → Ω → (Fin N ≃. Fin K)) :
    expectedBinaryStableRegret ℙ μ γ hnt T m =
      ∑ t : Fin T, ℙ.real {ω | m t ω ∉ trueStableMatchings μ γ hnt} := by rfl

theorem expectedBinaryStableRegret_nonneg {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ)
    (T : ℕ) (m : Fin T → Ω → (Fin N ≃. Fin K)) :
    0 ≤ expectedBinaryStableRegret ℙ μ γ hnt T m := by
  rw [expectedBinaryStableRegret_def]
  exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

private theorem measureReal_preimage_finset_eq_sum {Ω α : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] {f : Ω → α}
    (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) (S : Finset α) :
    ℙ.real {ω | f ω ∈ S} = ∑ a ∈ S, ℙ.real {ω | f ω = a} := by
  classical
  have heq : {ω | f ω ∈ S} = ⋃ a ∈ S, {ω | f ω = a} := by
    ext ω
    simp
  rw [heq]
  refine measureReal_biUnion_finset ?_ fun a _ ↦ hf a
  intro a _ b _ hab
  exact Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)

/-- Pessimal user regret in `T` rounds is bounded by `(μ_{i, pess} - μ_{i, min}) * E[R_{0/1}(T)]`
(`problem.tex:23–30`, `appendix_upper.tex:111`). -/
theorem expectedUserRegret_le_mul_binaryRegret {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) (T : ℕ)
    (m : Fin T → Ω → (Fin N ≃. Fin K))
    (hm : ∀ (t : Fin T) (M : Fin N ≃. Fin K), MeasurableSet {ω | m t ω = M}) (i : Fin N) :
    expectedUserRegret ℙ μ γ hnt T m i ≤
      (userPessimalReward μ γ hnt i - userMinReward μ i) *
        expectedBinaryStableRegret ℙ μ γ hnt T m := by
  classical
  have _ : Finite (Fin N ≃. Fin K) := finite_pequiv (Fin N) (Fin K)
  cases nonempty_fintype (Fin N ≃. Fin K)
  unfold expectedUserRegret expectedBinaryStableRegret
  rw [Finset.mul_sum]
  have hT : (T : ℝ) * userPessimalReward μ γ hnt i =
      ∑ _t : Fin T, userPessimalReward μ γ hnt i := by simp
  rw [hT, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have huniv : ∑ M : Fin N ≃. Fin K, ℙ.real {ω | m t ω = M} = 1 := by
    have h := measureReal_preimage_finset_eq_sum ℙ (hm t) Finset.univ
    simpa using h.symm
  have hrew : ∑ j : Fin K, μ i j * ℙ.real {ω | m t ω i = some j} =
      ∑ M : Fin N ≃. Fin K, userMatchReward μ M i * ℙ.real {ω | m t ω = M} := by
    calc
      ∑ j : Fin K, μ i j * ℙ.real {ω | m t ω i = some j}
        = ∑ j : Fin K, μ i j *
            ∑ M ∈ Finset.univ.filter (fun M : Fin N ≃. Fin K ↦ M i = some j),
              ℙ.real {ω | m t ω = M} := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (μ i j * ·) ?_
          have h := measureReal_preimage_finset_eq_sum ℙ (hm t)
            (Finset.univ.filter fun M : Fin N ≃. Fin K ↦ M i = some j)
          simpa using h
      _ = ∑ j : Fin K, ∑ M : Fin N ≃. Fin K,
            (if M i = some j then μ i j * ℙ.real {ω | m t ω = M} else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ M : Fin N ≃. Fin K, ∑ j : Fin K,
            (if M i = some j then μ i j * ℙ.real {ω | m t ω = M} else 0) := Finset.sum_comm
      _ = ∑ M : Fin N ≃. Fin K, userMatchReward μ M i * ℙ.real {ω | m t ω = M} := by
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          cases hM : M i <;> simp [userMatchReward, hM]
  have hbad : ℙ.real {ω | m t ω ∉ trueStableMatchings μ γ hnt} =
      ∑ M ∈ Finset.univ.filter (fun M : Fin N ≃. Fin K ↦ M ∉ trueStableMatchings μ γ hnt),
        ℙ.real {ω | m t ω = M} := by
    have h := measureReal_preimage_finset_eq_sum ℙ (hm t)
      (Finset.univ.filter fun M : Fin N ≃. Fin K ↦ M ∉ trueStableMatchings μ γ hnt)
    simpa using h
  calc
    userPessimalReward μ γ hnt i - ∑ j : Fin K, μ i j * ℙ.real {ω | m t ω i = some j}
      = userPessimalReward μ γ hnt i * (∑ M : Fin N ≃. Fin K, ℙ.real {ω | m t ω = M}) -
          ∑ M : Fin N ≃. Fin K, userMatchReward μ M i * ℙ.real {ω | m t ω = M} := by
        rw [huniv, mul_one, hrew]
    _ = ∑ M : Fin N ≃. Fin K,
          (userPessimalReward μ γ hnt i - userMatchReward μ M i) * ℙ.real {ω | m t ω = M} := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun M _ ↦ by ring
    _ ≤ ∑ M : Fin N ≃. Fin K,
          if M ∈ trueStableMatchings μ γ hnt then 0
          else (userPessimalReward μ γ hnt i - userMinReward μ i) * ℙ.real {ω | m t ω = M} := by
        refine Finset.sum_le_sum fun M _ ↦ ?_
        have hp_nonneg : 0 ≤ ℙ.real {ω | m t ω = M} := measureReal_nonneg
        split_ifs with hmem
        · exact mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (userPessimalReward_le_of_mem_trueStableMatchings hmem i)) hp_nonneg
        · exact mul_le_mul_of_nonneg_right
            (sub_le_sub_left (userMinReward_le_userMatchReward μ M i) _) hp_nonneg
    _ = (userPessimalReward μ γ hnt i - userMinReward μ i) *
          ℙ.real {ω | m t ω ∉ trueStableMatchings μ γ hnt} := by
        rw [hbad, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        split_ifs <;> rfl

/-- Normalized user pessimal regret `E[R_{u, i}(T)] / (μ_{i, pess} - μ_{i, min})` is bounded by
`E[R_{0/1}(T)]` whenever `μ_{i, min} < μ_{i, pess}` (`problem.tex:24–30`). -/
theorem expectedUserRegret_div_le_binaryRegret {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) (T : ℕ)
    (m : Fin T → Ω → (Fin N ≃. Fin K))
    (hm : ∀ (t : Fin T) (M : Fin N ≃. Fin K), MeasurableSet {ω | m t ω = M})
    {i : Fin N} (hpos : userMinReward μ i < userPessimalReward μ γ hnt i) :
    expectedUserRegret ℙ μ γ hnt T m i / (userPessimalReward μ γ hnt i - userMinReward μ i) ≤
      expectedBinaryStableRegret ℙ μ γ hnt T m := by
  rw [div_le_iff₀ (sub_pos.mpr hpos), mul_comm]
  exact expectedUserRegret_le_mul_binaryRegret ℙ μ γ hnt T m hm i

/-- Un-normalized pessimal user regret in `T` rounds is bounded by `E[R_{0/1}(T)]` whenever all
user mean rewards for user `i` lie in `[0, 1]` (`centralized.tex:79`, `appendix_upper.tex:111`). -/
theorem expectedUserRegret_le_binaryRegret_of_Icc {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) (T : ℕ)
    (m : Fin T → Ω → (Fin N ≃. Fin K))
    (hm : ∀ (t : Fin T) (M : Fin N ≃. Fin K), MeasurableSet {ω | m t ω = M})
    {i : Fin N} (hμ : ∀ j : Fin K, μ i j ∈ Set.Icc (0 : ℝ) 1) :
    expectedUserRegret ℙ μ γ hnt T m i ≤ expectedBinaryStableRegret ℙ μ γ hnt T m := by
  have hpess_le : userPessimalReward μ γ hnt i ≤ 1 := by
    unfold userPessimalReward userMatchReward
    cases userPessimalMatching μ γ hnt i with
    | none => norm_num
    | some j => exact (hμ j).2
  have hmin_nonneg : 0 ≤ userMinReward μ i := by
    unfold userMinReward
    rw [Finset.le_min'_iff]
    intro x hx
    rcases Finset.mem_union.mp hx with him | h0
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp him
      exact (hμ j).1
    · rw [Finset.mem_singleton.mp h0]
  have hdiff_le : userPessimalReward μ γ hnt i - userMinReward μ i ≤ 1 := by linarith
  exact (expectedUserRegret_le_mul_binaryRegret ℙ μ γ hnt T m hm i).trans
    (mul_le_of_le_one_left (expectedBinaryStableRegret_nonneg ℙ μ γ hnt T m) hdiff_le)

/-- Pessimal arm regret in `T` rounds is bounded by `(γ_{j, pess} - γ_{j, min}) * E[R_{0/1}(T)]`
(`problem.tex:23–30`, `appendix_upper.tex:111`). -/
theorem expectedArmRegret_le_mul_binaryRegret {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) (T : ℕ)
    (m : Fin T → Ω → (Fin N ≃. Fin K))
    (hm : ∀ (t : Fin T) (M : Fin N ≃. Fin K), MeasurableSet {ω | m t ω = M}) (j : Fin K) :
    expectedArmRegret ℙ μ γ hnt T m j ≤
      (armPessimalReward μ γ hnt j - armMinReward γ j) *
        expectedBinaryStableRegret ℙ μ γ hnt T m := by
  classical
  have _ : Finite (Fin N ≃. Fin K) := finite_pequiv (Fin N) (Fin K)
  cases nonempty_fintype (Fin N ≃. Fin K)
  unfold expectedArmRegret expectedBinaryStableRegret
  rw [Finset.mul_sum]
  have hT : (T : ℝ) * armPessimalReward μ γ hnt j =
      ∑ _t : Fin T, armPessimalReward μ γ hnt j := by simp
  rw [hT, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have huniv : ∑ M : Fin N ≃. Fin K, ℙ.real {ω | m t ω = M} = 1 := by
    have h := measureReal_preimage_finset_eq_sum ℙ (hm t) Finset.univ
    simpa using h.symm
  have hrew : ∑ i : Fin N, γ j i * ℙ.real {ω | (m t ω).symm j = some i} =
      ∑ M : Fin N ≃. Fin K, armMatchReward γ M j * ℙ.real {ω | m t ω = M} := by
    calc
      ∑ i : Fin N, γ j i * ℙ.real {ω | (m t ω).symm j = some i}
        = ∑ i : Fin N, γ j i *
            ∑ M ∈ Finset.univ.filter (fun M : Fin N ≃. Fin K ↦ M.symm j = some i),
              ℙ.real {ω | m t ω = M} := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (γ j i * ·) ?_
          have h := measureReal_preimage_finset_eq_sum ℙ (hm t)
            (Finset.univ.filter fun M : Fin N ≃. Fin K ↦ M.symm j = some i)
          simpa using h
      _ = ∑ i : Fin N, ∑ M : Fin N ≃. Fin K,
            (if M.symm j = some i then γ j i * ℙ.real {ω | m t ω = M} else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ M : Fin N ≃. Fin K, ∑ i : Fin N,
            (if M.symm j = some i then γ j i * ℙ.real {ω | m t ω = M} else 0) := Finset.sum_comm
      _ = ∑ M : Fin N ≃. Fin K, armMatchReward γ M j * ℙ.real {ω | m t ω = M} := by
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          cases hM : M.symm j <;> simp [armMatchReward, hM]
  have hbad : ℙ.real {ω | m t ω ∉ trueStableMatchings μ γ hnt} =
      ∑ M ∈ Finset.univ.filter (fun M : Fin N ≃. Fin K ↦ M ∉ trueStableMatchings μ γ hnt),
        ℙ.real {ω | m t ω = M} := by
    have h := measureReal_preimage_finset_eq_sum ℙ (hm t)
      (Finset.univ.filter fun M : Fin N ≃. Fin K ↦ M ∉ trueStableMatchings μ γ hnt)
    simpa using h
  calc
    armPessimalReward μ γ hnt j - ∑ i : Fin N, γ j i * ℙ.real {ω | (m t ω).symm j = some i}
      = armPessimalReward μ γ hnt j * (∑ M : Fin N ≃. Fin K, ℙ.real {ω | m t ω = M}) -
          ∑ M : Fin N ≃. Fin K, armMatchReward γ M j * ℙ.real {ω | m t ω = M} := by
        rw [huniv, mul_one, hrew]
    _ = ∑ M : Fin N ≃. Fin K,
          (armPessimalReward μ γ hnt j - armMatchReward γ M j) * ℙ.real {ω | m t ω = M} := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun M _ ↦ by ring
    _ ≤ ∑ M : Fin N ≃. Fin K,
          if M ∈ trueStableMatchings μ γ hnt then 0
          else (armPessimalReward μ γ hnt j - armMinReward γ j) * ℙ.real {ω | m t ω = M} := by
        refine Finset.sum_le_sum fun M _ ↦ ?_
        have hp_nonneg : 0 ≤ ℙ.real {ω | m t ω = M} := measureReal_nonneg
        split_ifs with hmem
        · exact mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (armPessimalReward_le_of_mem_trueStableMatchings hmem j)) hp_nonneg
        · exact mul_le_mul_of_nonneg_right
            (sub_le_sub_left (armMinReward_le_armMatchReward γ M j) _) hp_nonneg
    _ = (armPessimalReward μ γ hnt j - armMinReward γ j) *
          ℙ.real {ω | m t ω ∉ trueStableMatchings μ γ hnt} := by
        rw [hbad, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        split_ifs <;> rfl

/-- Normalized arm pessimal regret `E[R_{a, j}(T)] / (γ_{j, pess} - γ_{j, min})` is bounded by
`E[R_{0/1}(T)]` whenever `γ_{j, min} < γ_{j, pess}` (`problem.tex:24–30`). -/
theorem expectedArmRegret_div_le_binaryRegret {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) (T : ℕ)
    (m : Fin T → Ω → (Fin N ≃. Fin K))
    (hm : ∀ (t : Fin T) (M : Fin N ≃. Fin K), MeasurableSet {ω | m t ω = M})
    {j : Fin K} (hpos : armMinReward γ j < armPessimalReward μ γ hnt j) :
    expectedArmRegret ℙ μ γ hnt T m j / (armPessimalReward μ γ hnt j - armMinReward γ j) ≤
      expectedBinaryStableRegret ℙ μ γ hnt T m := by
  rw [div_le_iff₀ (sub_pos.mpr hpos), mul_comm]
  exact expectedArmRegret_le_mul_binaryRegret ℙ μ γ hnt T m hm j

/-- Un-normalized pessimal arm regret in `T` rounds is bounded by `E[R_{0/1}(T)]` whenever all
arm mean rewards for arm `j` lie in `[0, 1]` (`centralized.tex:79`, `appendix_upper.tex:111`). -/
theorem expectedArmRegret_le_binaryRegret_of_Icc {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) (T : ℕ)
    (m : Fin T → Ω → (Fin N ≃. Fin K))
    (hm : ∀ (t : Fin T) (M : Fin N ≃. Fin K), MeasurableSet {ω | m t ω = M})
    {j : Fin K} (hγ : ∀ i : Fin N, γ j i ∈ Set.Icc (0 : ℝ) 1) :
    expectedArmRegret ℙ μ γ hnt T m j ≤ expectedBinaryStableRegret ℙ μ γ hnt T m := by
  have hpess_le : armPessimalReward μ γ hnt j ≤ 1 := by
    unfold armPessimalReward armMatchReward
    cases (armPessimalMatching μ γ hnt).symm j with
    | none => norm_num
    | some i => exact (hγ i).2
  have hmin_nonneg : 0 ≤ armMinReward γ j := by
    unfold armMinReward
    rw [Finset.le_min'_iff]
    intro x hx
    rcases Finset.mem_union.mp hx with him | h0
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp him
      exact (hγ i).1
    · rw [Finset.mem_singleton.mp h0]
  have hdiff_le : armPessimalReward μ γ hnt j - armMinReward γ j ≤ 1 := by linarith
  exact (expectedArmRegret_le_mul_binaryRegret ℙ μ γ hnt T m hm j).trans
    (mul_le_of_le_one_left (expectedBinaryStableRegret_nonneg ℙ μ γ hnt T m) hdiff_le)

/-- **Proposition 2.1 (`\label{prop:spieker}`, `problem.tex:52–57`)**: for any partial ranking
`(P_u, P_a)` on `[N]` users and `[K]` arms, `SuperStable(P_u, P_a)` equals the intersection of
`Stable(F_u, F_a)` over all compatible full rankings `(F_u, F_a) ∈ FullRank(P_u, P_a)`. -/
theorem prop_spieker {N K : ℕ} {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa) :
    superStableMatchings Pu Pa = ⋂ F ∈ compatibleFullRanks Pu Pa, stableMatchings F.1 F.2 :=
  superStableMatchings_eq_iInter_compatibleFullRanks hP

/-- **Corollary 2.1.1 (`\label{corr:super-stable}`, `problem.tex:64–67`)**: for any full rank
`(F_u, F_a)`, any admissible partial ranking `(P_u, P_a) ∈ A(F_u, F_a)`, and every super-stable
matching `M ∈ SuperStable(P_u, P_a)`, one has `M ∈ Stable(F_u, F_a)`. -/
theorem corr_super_stable {N K : ℕ} {Fu : Fin N → LinearOrder (Fin K)}
    {Fa : Fin K → LinearOrder (Fin N)}
    {P : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))}
    (hP : P ∈ admissiblePartialRanks Fu Fa)
    {M : Fin N ≃. Fin K} (hM : M ∈ superStableMatchings P.1 P.2) :
    M ∈ stableMatchings Fu Fa :=
  superStableMatchings_subset_stableMatchings_of_mem_admissible hP hM

end ProblemFormulation

section GapsAndCompleteness

/-- Finite set of absolute valuation differences across all strictly comparable pairs in `(Pu, Pa)`
(`centralized.tex:53–55`). -/
noncomputable def comparableGaps {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) :
    Finset ℝ := by
  classical
  exact
    ((Finset.univ.filter fun p : Fin N × Fin K × Fin K ↦ userStrictPref Pu p.1 p.2.1 p.2.2).image
      fun p ↦ |μ p.1 p.2.1 - μ p.1 p.2.2|) ∪
    ((Finset.univ.filter fun q : Fin K × Fin N × Fin N ↦ armStrictPref Pa q.1 q.2.1 q.2.2).image
      fun q ↦ |γ q.1 q.2.1 - γ q.1 q.2.2|)

@[simp]
theorem mem_comparableGaps_iff {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} {x : ℝ} :
    x ∈ comparableGaps Pu Pa μ γ ↔
      (∃ (i : Fin N) (j j' : Fin K), userStrictPref Pu i j j' ∧ |μ i j - μ i j'| = x) ∨
      (∃ (j : Fin K) (i i' : Fin N), armStrictPref Pa j i i' ∧ |γ j i - γ j i'| = x) := by
  classical
  unfold comparableGaps
  rw [Finset.mem_union]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

/-- Minimum gap `Δ_min(P_u, P_a; μ, γ)` across all comparable pairs in `(P_u, P_a)`
(Definition 6, `centralized.tex:50–56`; `0` if `(P_u, P_a)` has no comparable pairs). -/
noncomputable def minGap {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) : ℝ := by
  classical
  exact if h : (comparableGaps Pu Pa μ γ).Nonempty then
    (comparableGaps Pu Pa μ γ).min' h
  else 0

theorem le_minGap_of_forall {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} {c : ℝ}
    (hne : (comparableGaps Pu Pa μ γ).Nonempty)
    (hu : ∀ (i : Fin N) (j j' : Fin K), userStrictPref Pu i j j' → c ≤ |μ i j - μ i j'|)
    (ha : ∀ (j : Fin K) (i i' : Fin N), armStrictPref Pa j i i' → c ≤ |γ j i - γ j i'|) :
    c ≤ minGap Pu Pa μ γ := by
  classical
  unfold minGap
  rw [dite_eq_left hne, Finset.le_min'_iff]
  intro x hx
  rcases mem_comparableGaps_iff.mp hx with ⟨i, j, j', hp, rfl⟩ | ⟨j, i, i', hp, rfl⟩
  · exact hu i j j' hp
  · exact ha j i i' hp

theorem minGap_le_user_of_strictPref {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {i : Fin N} {j j' : Fin K} (hp : userStrictPref Pu i j j') :
    minGap Pu Pa μ γ ≤ |μ i j - μ i j'| := by
  classical
  have hmem : |μ i j - μ i j'| ∈ comparableGaps Pu Pa μ γ := by
    unfold comparableGaps
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j, j'), ?_, rfl⟩)
    simp [hp]
  have hne : (comparableGaps Pu Pa μ γ).Nonempty := ⟨_, hmem⟩
  unfold minGap
  split_ifs
  exact Finset.min'_le _ _ hmem

theorem minGap_le_arm_of_strictPref {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {j : Fin K} {i i' : Fin N} (hp : armStrictPref Pa j i i') :
    minGap Pu Pa μ γ ≤ |γ j i - γ j i'| := by
  classical
  have hmem : |γ j i - γ j i'| ∈ comparableGaps Pu Pa μ γ := by
    unfold comparableGaps
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i, i'), ?_, rfl⟩)
    simp [hp]
  have hne : (comparableGaps Pu Pa μ γ).Nonempty := ⟨_, hmem⟩
  unfold minGap
  split_ifs
  exact Finset.min'_le _ _ hmem

private noncomputable def allValuationGaps {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) : Finset ℝ := by
  classical
  exact {0} ∪
    (Finset.univ.image fun p : Fin N × Fin K × Fin K ↦ |μ p.1 p.2.1 - μ p.1 p.2.2|) ∪
    (Finset.univ.image fun q : Fin K × Fin N × Fin N ↦ |γ q.1 q.2.1 - γ q.1 q.2.2|)

private theorem minGap_mem_allValuationGaps {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) :
    minGap Pu Pa μ γ ∈ allValuationGaps μ γ := by
  classical
  unfold minGap allValuationGaps
  split_ifs with hne
  · have hmem := Finset.min'_mem (comparableGaps Pu Pa μ γ) hne
    rcases Finset.mem_union.mp hmem with hxu | hxa
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hxu
      rw [← hp]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp)))
    · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hxa
      rw [← hq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
  · simp

private noncomputable def admissibleGapFinset {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) : Finset ℝ := by
  classical
  exact (allValuationGaps μ γ).filter fun g ↦
    ∃ P ∈ admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt),
      minGap P.1 P.2 μ γ = g

private theorem admissibleGapFinset_nonempty {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) :
    (admissibleGapFinset μ γ hnt).Nonempty := by
  classical
  let P₀ := (strictToDigraph (trueUserRank μ hnt), strictToDigraph (trueArmRank γ hnt))
  refine ⟨minGap P₀.1 P₀.2 μ γ, ?_⟩
  unfold admissibleGapFinset
  rw [Finset.mem_filter]
  exact ⟨minGap_mem_allValuationGaps P₀.1 P₀.2 μ γ, P₀,
    strictToDigraph_mem_admissible (trueUserRank μ hnt) (trueArmRank γ hnt), rfl⟩

/-- Admissible gap `Δ_A(μ, γ) = max_{(P_u, P_a) ∈ A(F*_u, F*_a)} Δ_min(P_u, P_a; μ, γ)`
(Definition 7, `centralized.tex:58–61`). -/
noncomputable def admissibleGap {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) : ℝ :=
  (admissibleGapFinset μ γ hnt).max' (admissibleGapFinset_nonempty μ γ hnt)

theorem minGap_le_admissibleGap_of_mem {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {hnt : HasNoTies μ γ} {P : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))}
    (hP : P ∈ admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt)) :
    minGap P.1 P.2 μ γ ≤ admissibleGap μ γ hnt := by
  classical
  unfold admissibleGap
  refine Finset.le_max' _ _ ?_
  unfold admissibleGapFinset
  rw [Finset.mem_filter]
  exact ⟨minGap_mem_allValuationGaps P.1 P.2 μ γ, P, hP, rfl⟩

theorem exists_mem_admissible_minGap_eq_admissibleGap {N K : ℕ} (μ : Fin N → Fin K → ℝ)
    (γ : Fin K → Fin N → ℝ) (hnt : HasNoTies μ γ) :
    ∃ P ∈ admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt),
      minGap P.1 P.2 μ γ = admissibleGap μ γ hnt := by
  classical
  have hmem := Finset.max'_mem (admissibleGapFinset μ γ hnt) (admissibleGapFinset_nonempty μ γ hnt)
  unfold admissibleGapFinset at hmem
  exact (Finset.mem_filter.mp hmem).2

/-- Full-ranking minimum gap `Δ_min(μ, γ) := Δ_min(F*_u, F*_a; μ, γ)` (`centralized.tex:62`). -/
noncomputable def fullMinGap {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) : ℝ :=
  minGap (strictToDigraph (trueUserRank μ hnt)) (strictToDigraph (trueArmRank γ hnt)) μ γ

theorem fullMinGap_def {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) :
    fullMinGap μ γ hnt =
      minGap (strictToDigraph (trueUserRank μ hnt)) (strictToDigraph (trueArmRank γ hnt)) μ γ := by
  rfl

theorem fullMinGap_le_admissibleGap {N K : ℕ} (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (hnt : HasNoTies μ γ) :
    fullMinGap μ γ hnt ≤ admissibleGap μ γ hnt := by
  unfold fullMinGap
  exact minGap_le_admissibleGap_of_mem
    (P := (strictToDigraph (trueUserRank μ hnt), strictToDigraph (trueArmRank γ hnt)))
    (strictToDigraph_mem_admissible (trueUserRank μ hnt) (trueArmRank γ hnt))

/-- Whenever `1 ≤ N` and `2 ≤ K`, the empty partial ranking `(⊥, ⊥)` admits no super-stable
matching. -/
theorem superStableMatchings_bot_eq_empty_of_two_le {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) :
    superStableMatchings (⊥ : Fin N → Digraph (Fin K)) (⊥ : Fin K → Digraph (Fin N)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro M hM
  let i₀ : Fin N := ⟨0, by omega⟩
  let j₀ : Fin K := ⟨0, by omega⟩
  let j₁ : Fin K := ⟨1, by omega⟩
  have hex_j : ∃ j : Fin K, M i₀ ≠ some j := by
    cases hm : M i₀ with
    | none => exact ⟨j₀, by simp⟩
    | some j =>
      by_cases hj : j = j₀
      · subst hj
        exact ⟨j₁, fun h ↦ by have := Option.some.inj h; simp [j₀, j₁] at this⟩
      · exact ⟨j₀, fun h ↦ hj (Option.some.inj h)⟩
  obtain ⟨j, hj_ne⟩ := hex_j
  have hsymm_ne : M.symm j ≠ some i₀ := fun hs ↦ hj_ne (M.mem_iff_mem.mp hs)
  exact isSuperStableMatching_iff.mp (mem_superStableMatchings_iff.mp hM) i₀ j
    (isWeakBlockingPair_iff.mpr
      ⟨userWeaklyPrefers_iff.mpr ⟨hj_ne, fun _ _ ↦ userStrictPref_bot _ _ _⟩,
        armWeaklyPrefers_iff.mpr ⟨hsymm_ne, fun _ _ ↦ armStrictPref_bot _ _ _⟩⟩)

theorem comparableGaps_nonempty_of_superStable_nonempty {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hss : (superStableMatchings Pu Pa).Nonempty)
    (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) :
    (comparableGaps Pu Pa μ γ).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hu_bot : Pu = ⊥ := by
    ext i j j'
    change (Pu i).Adj j j' ↔ False
    simp only [iff_false]
    intro hadj
    have hmem : |μ i j - μ i j'| ∈ comparableGaps Pu Pa μ γ := by
      unfold comparableGaps
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j, j'), ?_, rfl⟩)
      simp [userStrictPref_def, TransGen.single hadj]
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have ha_bot : Pa = ⊥ := by
    ext j i i'
    change (Pa j).Adj i i' ↔ False
    simp only [iff_false]
    intro hadj
    have hmem : |γ j i - γ j i'| ∈ comparableGaps Pu Pa μ γ := by
      unfold comparableGaps
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i, i'), ?_, rfl⟩)
      simp [armStrictPref_def, TransGen.single hadj]
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  rw [hu_bot, ha_bot, superStableMatchings_bot_eq_empty_of_two_le hN hK] at hss
  exact Set.not_nonempty_empty hss

theorem minGap_pos_of_isPartialRank_of_superStable_nonempty {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa) (hss : (superStableMatchings Pu Pa).Nonempty)
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ) :
    0 < minGap Pu Pa μ γ := by
  classical
  rcases isPartialRank_iff.mp hP with ⟨hPu, hPa⟩
  have hne := comparableGaps_nonempty_of_superStable_nonempty hN hK hss μ γ
  unfold minGap
  split_ifs
  rw [Finset.lt_min'_iff]
  intro x hx
  unfold comparableGaps at hx
  rcases Finset.mem_union.mp hx with hxu | hxa
  · obtain ⟨⟨i, j, j'⟩, hf, rfl⟩ := Finset.mem_image.mp hxu
    have hp : TransGen (Pu i).Adj j j' :=
      userStrictPref_def Pu i j j' ▸ (Finset.mem_filter.mp hf).2
    have hne_jj' : j ≠ j' := (hPu i).ne_of_transGen hp
    exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hne_jj' (hnt.user_inj i heq))
  · obtain ⟨⟨j, i, i'⟩, hf, rfl⟩ := Finset.mem_image.mp hxa
    have hp : TransGen (Pa j).Adj i i' :=
      armStrictPref_def Pa j i i' ▸ (Finset.mem_filter.mp hf).2
    have hne_ii' : i ≠ i' := (hPa j).ne_of_transGen hp
    exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hne_ii' (hnt.arm_inj j heq))

/-- Whenever `1 ≤ N`, `2 ≤ K`, and `(μ, γ)` has no ties, `0 < Δ_min(μ, γ) ≤ Δ_A(μ, γ)`. -/
theorem fullMinGap_pos {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ) :
    0 < fullMinGap μ γ hnt := by
  unfold fullMinGap
  refine minGap_pos_of_isPartialRank_of_superStable_nonempty hN hK
    (isPartialRank_strictToDigraph _ _) ?_ hnt
  rw [superStableMatchings_strictToDigraph]
  exact nonempty_stableMatchings _ _

theorem admissibleGap_pos {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ) :
    0 < admissibleGap μ γ hnt :=
  lt_of_lt_of_le (fullMinGap_pos hN hK hnt) (fullMinGap_le_admissibleGap μ γ hnt)

/-- Finite set of absolute valuation differences across all overlapping / incomparable pairs in
`(Pu, Pa)` (`centralized.tex:66–67`). -/
noncomputable def overlapGaps {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) :
    Finset ℝ := by
  classical
  exact
    ((Finset.univ.filter fun p : Fin N × Fin K × Fin K ↦
        ¬ userStrictPref Pu p.1 p.2.1 p.2.2 ∧ ¬ userStrictPref Pu p.1 p.2.2 p.2.1).image
      fun p ↦ |μ p.1 p.2.1 - μ p.1 p.2.2|) ∪
    ((Finset.univ.filter fun q : Fin K × Fin N × Fin N ↦
        ¬ armStrictPref Pa q.1 q.2.1 q.2.2 ∧ ¬ armStrictPref Pa q.1 q.2.2 q.2.1).image
      fun q ↦ |γ q.1 q.2.1 - γ q.1 q.2.2|)

/-- Overlap width `W_ov(P_u, P_a; μ, γ)` (Definition 8, `centralized.tex:63–68`). -/
noncomputable def overlapWidth {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) : ℝ := by
  classical
  exact if h : (overlapGaps Pu Pa μ γ).Nonempty then
    (overlapGaps Pu Pa μ γ).max' h
  else 0

theorem abs_sub_user_le_overlapWidth {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {i : Fin N} {j j' : Fin K}
    (h₁ : ¬ userStrictPref Pu i j j') (h₂ : ¬ userStrictPref Pu i j' j) :
    |μ i j - μ i j'| ≤ overlapWidth Pu Pa μ γ := by
  classical
  have hmem : |μ i j - μ i j'| ∈ overlapGaps Pu Pa μ γ := by
    unfold overlapGaps
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j, j'), ?_, rfl⟩)
    simp [h₁, h₂]
  have hne : (overlapGaps Pu Pa μ γ).Nonempty := ⟨_, hmem⟩
  unfold overlapWidth
  split_ifs
  exact Finset.le_max' _ _ hmem

theorem abs_sub_arm_le_overlapWidth {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {j : Fin K} {i i' : Fin N}
    (h₁ : ¬ armStrictPref Pa j i i') (h₂ : ¬ armStrictPref Pa j i' i) :
    |γ j i - γ j i'| ≤ overlapWidth Pu Pa μ γ := by
  classical
  have hmem : |γ j i - γ j i'| ∈ overlapGaps Pu Pa μ γ := by
    unfold overlapGaps
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i, i'), ?_, rfl⟩)
    simp [h₁, h₂]
  have hne : (overlapGaps Pu Pa μ γ).Nonempty := ⟨_, hmem⟩
  unfold overlapWidth
  split_ifs
  exact Finset.le_max' _ _ hmem

/-- **Lemma 3.1 (`\label{lemm:structural-main}`, `centralized.tex:70–72`,
`appendix_upper.tex:2–25`)**: for any acyclic partial ranking `(P_u, P_a)`, if
`(F*_u, F*_a) ∈ FullRank(P_u, P_a)` and `W_ov(P_u, P_a; μ, γ) < Δ_A(μ, γ)`, then
`(P_u, P_a) ∈ A(F*_u, F*_a)`. -/
theorem lemm_structural_main {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    (hnt : HasNoTies μ γ) {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa)
    (hcompat : (trueUserRank μ hnt, trueArmRank γ hnt) ∈ compatibleFullRanks Pu Pa)
    (hw : overlapWidth Pu Pa μ γ < admissibleGap μ γ hnt) :
    (Pu, Pa) ∈ admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt) := by
  obtain ⟨P', hP'_adm, hP'_gap⟩ := exists_mem_admissible_minGap_eq_admissibleGap μ γ hnt
  rcases isAdmissiblePartialRank_iff.mp (mem_admissiblePartialRanks_iff.mp hP'_adm) with
    ⟨hP'_acyc, hP'_compat, hP'_ss⟩
  have hcompat_iff := (isCompatibleFullRank_iff hP).mp (mem_compatibleFullRanks_iff.mp hcompat)
  have hP'_compat_iff :=
    (isCompatibleFullRank_iff hP'_acyc).mp (mem_compatibleFullRanks_iff.mp hP'_compat)
  have hu_imp : ∀ (i : Fin N) (j j' : Fin K),
      userStrictPref P'.1 i j j' → userStrictPref Pu i j j' := by
    intro i j j' hp'
    have hgap : admissibleGap μ γ hnt ≤ |μ i j - μ i j'| := by
      rw [← hP'_gap]
      exact minGap_le_user_of_strictPref hp'
    have hcomp_Pu : userStrictPref Pu i j j' ∨ userStrictPref Pu i j' j := by
      by_contra hnot
      push Not at hnot
      have hle := abs_sub_user_le_overlapWidth (Pu := Pu) (Pa := Pa) (μ := μ) (γ := γ) hnot.1 hnot.2
      linarith
    rcases hcomp_Pu with h1 | h2
    · exact h1
    · have hlt₁ : μ i j' < μ i j :=
        (trueUserRank_lt_iff (hnt := hnt)).mp (hP'_compat_iff.1 i j j' hp')
      have hlt₂ : μ i j < μ i j' :=
        (trueUserRank_lt_iff (hnt := hnt)).mp (hcompat_iff.1 i j' j h2)
      linarith
  have ha_imp : ∀ (j : Fin K) (i i' : Fin N),
      armStrictPref P'.2 j i i' → armStrictPref Pa j i i' := by
    intro j i i' hp'
    have hgap : admissibleGap μ γ hnt ≤ |γ j i - γ j i'| := by
      rw [← hP'_gap]
      exact minGap_le_arm_of_strictPref hp'
    have hcomp_Pa : armStrictPref Pa j i i' ∨ armStrictPref Pa j i' i := by
      by_contra hnot
      push Not at hnot
      have hle := abs_sub_arm_le_overlapWidth (Pu := Pu) (Pa := Pa) (μ := μ) (γ := γ) hnot.1 hnot.2
      linarith
    rcases hcomp_Pa with h1 | h2
    · exact h1
    · have hlt₁ : γ j i' < γ j i :=
        (trueArmRank_lt_iff (hnt := hnt)).mp (hP'_compat_iff.2 j i i' hp')
      have hlt₂ : γ j i < γ j i' :=
        (trueArmRank_lt_iff (hnt := hnt)).mp (hcompat_iff.2 j i' i h2)
      linarith
  have hfull_sub : compatibleFullRanks Pu Pa ⊆ compatibleFullRanks P'.1 P'.2 := by
    intro F hF
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP] at hF
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP'_acyc]
    exact ⟨fun i j j' hp' ↦ hF.1 i j j' (hu_imp i j j' hp'),
      fun j i i' hp' ↦ hF.2 j i i' (ha_imp j i i' hp')⟩
  have hss_sub : superStableMatchings P'.1 P'.2 ⊆ superStableMatchings Pu Pa := by
    rw [superStableMatchings_eq_iInter_compatibleFullRanks hP'_acyc,
      superStableMatchings_eq_iInter_compatibleFullRanks hP]
    exact Set.biInter_subset_biInter_left hfull_sub
  exact mem_admissiblePartialRanks_iff.mpr
    (isAdmissiblePartialRank_iff.mpr ⟨hP, hcompat, hP'_ss.mono hss_sub⟩)

end GapsAndCompleteness

section MotivatingSeparation

/-- Next cyclic index `(i + 1) mod N` on `Fin N` (`centralized.tex:88`). -/
def cyclicNext {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Previous cyclic index `(j - 1) mod N` on `Fin N` (`centralized.tex:88`). -/
def cyclicPrev {N : ℕ} [NeZero N] (j : Fin N) : Fin N :=
  ⟨(j.1 + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

private theorem cyclicPrev_cyclicNext {N : ℕ} [NeZero N] (i : Fin N) :
    cyclicPrev (cyclicNext i) = i := by
  ext
  unfold cyclicPrev cyclicNext
  dsimp
  have hpos : 0 < N := NeZero.pos N
  by_cases h : i.1 + 1 < N
  · rw [Nat.mod_eq_of_lt h]
    have : i.1 + 1 + N - 1 = i.1 + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have hi : i.1 + 1 = N := by omega
    rw [hi, Nat.mod_self]
    have hsub : 0 + N - 1 = i.1 := by omega
    rw [hsub, Nat.mod_eq_of_lt i.2]

private theorem cyclicNext_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    cyclicNext i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  unfold cyclicNext at hval
  dsimp at hval
  by_cases hlt : i.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hi : i.1 + 1 = N := by omega
    rw [hi, Nat.mod_self] at hval
    omega

private theorem cyclicPrev_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : Fin N) :
    cyclicPrev j ≠ j := by
  intro h
  have hval := congrArg Fin.val h
  unfold cyclicPrev at hval
  dsimp at hval
  by_cases hj : j.1 = 0
  · rw [hj, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · have hj_eq : (j.1 + N - 1) % N = j.1 - 1 := by
      have : j.1 + N - 1 = (j.1 - 1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hj_eq] at hval
    omega

/-- User mean valuations in the motivating cyclic gap-separation family with `O(ε^2)` tie-breaking
(`centralized.tex:88`). -/
noncomputable def motivatingUserMean {N : ℕ} [NeZero N] (ε : ℝ) (i j : Fin N) : ℝ :=
  if j = i then 1 - ε
  else if j = cyclicNext i then 1 - 2 * ε
  else ε + ε ^ 2 * ((j.1 + 1 : ℝ) / (N + 1))

theorem motivatingUserMean_def {N : ℕ} [NeZero N] (ε : ℝ) :
    motivatingUserMean (N := N) ε = fun i j ↦
      if j = i then 1 - ε
      else if j = cyclicNext i then 1 - 2 * ε
      else ε + ε ^ 2 * ((j.1 + 1 : ℝ) / (N + 1)) := by rfl

/-- Arm mean valuations in the motivating cyclic gap-separation family with `O(ε^2)` tie-breaking
(`centralized.tex:88`). -/
noncomputable def motivatingArmMean {N : ℕ} [NeZero N] (ε : ℝ) (j i : Fin N) : ℝ :=
  if i = cyclicPrev j then ε
  else 1 - ε + ε ^ 2 * ((i.1 + 1 : ℝ) / (N + 1))

theorem motivatingArmMean_def {N : ℕ} [NeZero N] (ε : ℝ) :
    motivatingArmMean (N := N) ε = fun j i ↦
      if i = cyclicPrev j then ε
      else 1 - ε + ε ^ 2 * ((i.1 + 1 : ℝ) / (N + 1)) := by rfl

/-- User partial preference DAG `P_{u, i}` in the motivating separation family
(`centralized.tex:91–94`). -/
def motivatingUserDag {N : ℕ} [NeZero N] (i : Fin N) : Digraph (Fin N) :=
  ⟨fun a b ↦ (a = i ∨ a = cyclicNext i) ∧ b ≠ i ∧ b ≠ cyclicNext i⟩

/-- Arm partial preference DAG `P_{a, j}` in the motivating separation family
(`centralized.tex:95–98`). -/
def motivatingArmDag {N : ℕ} [NeZero N] (j : Fin N) : Digraph (Fin N) :=
  ⟨fun a b ↦ a ≠ cyclicPrev j ∧ b = cyclicPrev j⟩

private theorem motivatingUserDag_strictPref_imp {N : ℕ} [NeZero N] {i a b : Fin N}
    (hp : userStrictPref (motivatingUserDag (N := N)) i a b) :
    (a = i ∨ a = cyclicNext i) ∧ b ≠ i ∧ b ≠ cyclicNext i := by
  rw [userStrictPref_def] at hp
  induction hp with
  | single h => exact h
  | tail _ h ih =>
    rcases h.1 with rfl | rfl
    · exact absurd rfl ih.2.1
    · exact absurd rfl ih.2.2

private theorem motivatingArmDag_strictPref_imp {N : ℕ} [NeZero N] {j a b : Fin N}
    (hp : armStrictPref (motivatingArmDag (N := N)) j a b) :
    a ≠ cyclicPrev j ∧ b = cyclicPrev j := by
  rw [armStrictPref_def] at hp
  induction hp with
  | single h => exact h
  | tail _ h ih => exact absurd ih.2 h.1

theorem isPartialRank_motivatingDag {N : ℕ} [NeZero N] :
    IsPartialRank (motivatingUserDag (N := N)) (motivatingArmDag (N := N)) := by
  rw [isPartialRank_iff]
  refine ⟨fun i v hv ↦ ?_, fun j v hv ↦ ?_⟩
  · have h := motivatingUserDag_strictPref_imp (userStrictPref_def _ _ _ _ ▸ hv)
    rcases h.1 with rfl | rfl
    · exact h.2.1 rfl
    · exact h.2.2 rfl
  · have h := motivatingArmDag_strictPref_imp (armStrictPref_def _ _ _ _ ▸ hv)
    exact h.1 h.2

private theorem motivatingRatio_pos {N : ℕ} (j : Fin N) :
    0 < ((j.1 + 1 : ℝ) / (N + 1)) := by
  positivity

private theorem motivatingRatio_lt_one {N : ℕ} (j : Fin N) :
    ((j.1 + 1 : ℝ) / (N + 1)) < 1 := by
  rw [div_lt_one (by positivity)]
  have hj : (j.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr j.2
  linarith

private theorem motivatingRatio_inj {N : ℕ} {j₁ j₂ : Fin N}
    (h : ((j₁.1 + 1 : ℝ) / (N + 1)) = ((j₂.1 + 1 : ℝ) / (N + 1))) : j₁ = j₂ := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hnum : (j₁.1 : ℝ) + 1 = (j₂.1 : ℝ) + 1 := (div_left_inj₀ hN.ne').mp h
  have hcast : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hcast)

private theorem eps_sq_lt_sixteenth {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) :
    ε ^ 2 < 1 / 16 := by
  have h : ε * ε < (1 / 4) * (1 / 4) := mul_lt_mul'' hε_lt hε_lt hε_pos.le hε_pos.le
  linarith only [show ε ^ 2 = ε * ε from sq ε, h]

private theorem eps_sq_lt_eps {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) :
    ε ^ 2 < ε := by
  have h1 : ε < 1 := by linarith only [hε_lt]
  have h2 : ε * ε < 1 * ε := mul_lt_mul_of_pos_right h1 hε_pos
  linarith only [show ε ^ 2 = ε * ε from sq ε, h2]

/-- For every `ε ∈ (0, 1/4)`, the `O(ε^2)` tie-breaking terms ensure strict preferences
(`HasNoTies`) on both sides of the motivating separation family (`centralized.tex:88–89`). -/
theorem hasNoTies_motivatingMean {N : ℕ} [NeZero N] {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) :
    HasNoTies (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_lt : ε ^ 2 < 1 / 16 := eps_sq_lt_sixteenth hε_pos hε_lt
  rw [hasNoTies_iff]
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_⟩
  · unfold motivatingUserMean at h
    split_ifs at h with h1 h2 h2' h1' h2'' h1'' h2'''
    · exact h1.trans h2.symm
    · linarith only [hε_pos, h]
    · have hr := mul_lt_of_lt_one_right hε2_pos (motivatingRatio_lt_one j₂)
      linarith only [hε_lt, hε2_lt, hr, h]
    · linarith only [hε_pos, h]
    · exact h1'.trans h1''.symm
    · have hr := mul_lt_of_lt_one_right hε2_pos (motivatingRatio_lt_one j₂)
      linarith only [hε_lt, hε2_lt, hr, h]
    · have hr := mul_lt_of_lt_one_right hε2_pos (motivatingRatio_lt_one j₁)
      linarith only [hε_lt, hε2_lt, hr, h]
    · have hr := mul_lt_of_lt_one_right hε2_pos (motivatingRatio_lt_one j₁)
      linarith only [hε_lt, hε2_lt, hr, h]
    · have hmul : ε ^ 2 * ((j₁.1 + 1 : ℝ) / (N + 1)) =
          ε ^ 2 * ((j₂.1 + 1 : ℝ) / (N + 1)) := by linarith only [h]
      exact motivatingRatio_inj (mul_left_cancel₀ hε2_pos.ne' hmul)
  · unfold motivatingArmMean at h
    split_ifs at h with h1 h2 h2'
    · exact h1.trans h2.symm
    · have hr := mul_pos hε2_pos (motivatingRatio_pos i₂)
      linarith only [hε_lt, hr, h]
    · have hr := mul_pos hε2_pos (motivatingRatio_pos i₁)
      linarith only [hε_lt, hr, h]
    · have hmul : ε ^ 2 * ((i₁.1 + 1 : ℝ) / (N + 1)) =
          ε ^ 2 * ((i₂.1 + 1 : ℝ) / (N + 1)) := by linarith only [h]
      exact motivatingRatio_inj (mul_left_cancel₀ hε2_pos.ne' hmul)

/-- For every `ε ∈ (0, 1/4)`, all user and arm mean rewards in the motivating separation family lie
in the open unit interval `(0, 1)` (`centralized.tex:88`). -/
theorem motivatingMean_mem_Ioo {N : ℕ} [NeZero N] {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (i j : Fin N) :
    motivatingUserMean (N := N) ε i j ∈ Set.Ioo (0 : ℝ) 1 ∧
      motivatingArmMean (N := N) ε j i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_lt : ε ^ 2 < 1 / 16 := eps_sq_lt_sixteenth hε_pos hε_lt
  have hε2_lt_ε : ε ^ 2 < ε := eps_sq_lt_eps hε_pos hε_lt
  refine ⟨?_, ?_⟩
  · unfold motivatingUserMean
    split_ifs with h1 h2
    · exact ⟨by linarith only [hε_lt], by linarith only [hε_pos]⟩
    · exact ⟨by linarith only [hε_lt], by linarith only [hε_pos]⟩
    · have hr0 : 0 < ε ^ 2 * ((j.1 + 1 : ℝ) / (N + 1)) :=
        mul_pos hε2_pos (motivatingRatio_pos j)
      have hr1 : ε ^ 2 * ((j.1 + 1 : ℝ) / (N + 1)) < ε ^ 2 :=
        mul_lt_of_lt_one_right hε2_pos (motivatingRatio_lt_one j)
      exact ⟨by linarith only [hε_pos, hr0], by linarith only [hε_lt, hε2_lt, hr1]⟩
  · unfold motivatingArmMean
    split_ifs with h1
    · exact ⟨hε_pos, by linarith only [hε_lt]⟩
    · have hr0 : 0 < ε ^ 2 * ((i.1 + 1 : ℝ) / (N + 1)) :=
        mul_pos hε2_pos (motivatingRatio_pos i)
      have hr1 : ε ^ 2 * ((i.1 + 1 : ℝ) / (N + 1)) < ε ^ 2 :=
        mul_lt_of_lt_one_right hε2_pos (motivatingRatio_lt_one i)
      exact ⟨by linarith only [hε_lt, hr0], by linarith only [hε2_lt_ε, hr1]⟩

/-- For `N ≥ 2`, the identity matching `{(i, i) : i ∈ [N]}` is the unique super-stable matching of
`(motivatingUserDag, motivatingArmDag)` (`centralized.tex:99–100`). -/
theorem superStableMatchings_motivatingDag_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    superStableMatchings (motivatingUserDag (N := N)) (motivatingArmDag (N := N)) =
      {(Equiv.refl (Fin N)).toPEquiv} := by
  ext M
  rw [Set.mem_singleton_iff]
  refine ⟨fun hM ↦ PEquiv.ext fun i ↦ ?_, fun hM ↦ ?_⟩
  · by_contra hne
    have hsymm_ne : M.symm i ≠ some i := fun hs ↦ hne (M.mem_iff_mem.mp hs)
    exact isSuperStableMatching_iff.mp (mem_superStableMatchings_iff.mp hM) i i
      (isWeakBlockingPair_iff.mpr
        ⟨userWeaklyPrefers_iff.mpr ⟨hne,
          fun j₀ _ hp ↦ (motivatingUserDag_strictPref_imp hp).2.1 rfl⟩,
          armWeaklyPrefers_iff.mpr ⟨hsymm_ne, fun i₀ _ hp ↦
            cyclicPrev_ne_self hN i (motivatingArmDag_strictPref_imp hp).2.symm⟩⟩)
  · subst hM
    rw [mem_superStableMatchings_iff, isSuperStableMatching_iff]
    intro i j hwk
    rcases isWeakBlockingPair_iff.mp hwk with ⟨hu_w, ha_w⟩
    rcases userWeaklyPrefers_iff.mp hu_w with ⟨hne_u, hu⟩
    rcases armWeaklyPrefers_iff.mp ha_w with ⟨_, ha⟩
    have hji : j ≠ i := fun heq ↦ hne_u (by simp [heq])
    by_cases hj_next : j = cyclicNext i
    · subst hj_next
      have hnext_ne_prev : cyclicNext i ≠ cyclicPrev (cyclicNext i) := by
        rw [cyclicPrev_cyclicNext]
        exact cyclicNext_ne_self hN i
      exact ha (cyclicNext i) (by simp)
        ((armStrictPref_def (motivatingArmDag (N := N)) (cyclicNext i) (cyclicNext i) i).symm ▸
          TransGen.single ⟨hnext_ne_prev, (cyclicPrev_cyclicNext i).symm⟩)
    · exact hu i (by simp)
        ((userStrictPref_def (motivatingUserDag (N := N)) i i j).symm ▸
          TransGen.single ⟨Or.inl rfl, hji, hj_next⟩)

/-- For `N ≥ 2` and `ε ∈ (0, 1/4)`, `(motivatingUserDag, motivatingArmDag)` is an admissible
partial ranking for the true strict preferences of `(motivatingUserMean ε, motivatingArmMean ε)`
(`centralized.tex:99–100`). -/
theorem motivatingDag_mem_admissiblePartialRanks {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hnt : HasNoTies (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) :=
      hasNoTies_motivatingMean hε_pos hε_lt) :
    (motivatingUserDag (N := N), motivatingArmDag (N := N)) ∈
      admissiblePartialRanks
        (trueUserRank (motivatingUserMean (N := N) ε) hnt)
        (trueArmRank (motivatingArmMean (N := N) ε) hnt) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_lt : ε ^ 2 < 1 / 16 := eps_sq_lt_sixteenth hε_pos hε_lt
  refine mem_admissiblePartialRanks_iff.mpr (isAdmissiblePartialRank_iff.mpr
    ⟨isPartialRank_motivatingDag, ?_, ?_⟩)
  · rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff isPartialRank_motivatingDag]
    refine ⟨fun i a b hp ↦ ?_, fun j a b hp ↦ ?_⟩
    · rw [trueUserRank_lt_iff (hnt := hnt)]
      have hab := motivatingUserDag_strictPref_imp hp
      have hmb : motivatingUserMean (N := N) ε i b = ε + ε ^ 2 * ((b.1 + 1 : ℝ) / (N + 1)) := by
        simp [motivatingUserMean, hab.2.1, hab.2.2]
      have hrb : ε ^ 2 * ((b.1 + 1 : ℝ) / (N + 1)) < ε ^ 2 :=
        mul_lt_of_lt_one_right hε2_pos (motivatingRatio_lt_one b)
      rcases hab.1 with rfl | rfl
      · have hma : motivatingUserMean (N := N) ε a a = 1 - ε := by simp [motivatingUserMean]
        linarith only [hε_lt, hε2_lt, hma, hmb, hrb]
      · have hma : motivatingUserMean (N := N) ε i (cyclicNext i) = 1 - 2 * ε := by
          simp [motivatingUserMean, cyclicNext_ne_self hN i]
        linarith only [hε_lt, hε2_lt, hma, hmb, hrb]
    · rw [trueArmRank_lt_iff (hnt := hnt)]
      have hab := motivatingArmDag_strictPref_imp hp
      have hma : motivatingArmMean (N := N) ε j a =
          1 - ε + ε ^ 2 * ((a.1 + 1 : ℝ) / (N + 1)) := by
        simp [motivatingArmMean, hab.1]
      have hmb : motivatingArmMean (N := N) ε j b = ε := by
        simp [motivatingArmMean, hab.2]
      have hra : 0 < ε ^ 2 * ((a.1 + 1 : ℝ) / (N + 1)) :=
        mul_pos hε2_pos (motivatingRatio_pos a)
      linarith only [hε_lt, hma, hmb, hra]
  · exact ⟨(Equiv.refl (Fin N)).toPEquiv,
      (superStableMatchings_motivatingDag_eq hN).symm ▸ Set.mem_singleton _⟩

/-- On the motivating separation family (`N ≥ 3`, `ε ∈ (0, 1/4)`),
`1 - 3ε - ε^2 ≤ Δ_min(P_u, P_a; μ, γ)` (`centralized.tex:99`). -/
theorem le_minGap_motivatingDag {N : ℕ} [NeZero N] (hN : 3 ≤ N) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) :
    1 - 3 * ε - ε ^ 2 ≤
      minGap (motivatingUserDag (N := N)) (motivatingArmDag (N := N))
        (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_lt : ε ^ 2 < 1 / 16 := eps_sq_lt_sixteenth hε_pos hε_lt
  have hss : (superStableMatchings (motivatingUserDag (N := N))
      (motivatingArmDag (N := N))).Nonempty :=
    ⟨(Equiv.refl (Fin N)).toPEquiv,
      (superStableMatchings_motivatingDag_eq (N := N) (by omega)).symm ▸ Set.mem_singleton _⟩
  have hne := comparableGaps_nonempty_of_superStable_nonempty (N := N) (K := N)
    (by omega) (by omega) hss (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε)
  refine le_minGap_of_forall hne (fun i a b hp ↦ ?_) (fun j a b hp ↦ ?_)
  · have hab := motivatingUserDag_strictPref_imp hp
    have hmb : motivatingUserMean (N := N) ε i b = ε + ε ^ 2 * ((b.1 + 1 : ℝ) / (N + 1)) := by
      simp [motivatingUserMean, hab.2.1, hab.2.2]
    have hrb1 : ε ^ 2 * ((b.1 + 1 : ℝ) / (N + 1)) < ε ^ 2 :=
      mul_lt_of_lt_one_right hε2_pos (motivatingRatio_lt_one b)
    rcases hab.1 with rfl | rfl
    · have hma : motivatingUserMean (N := N) ε a a = 1 - ε := by simp [motivatingUserMean]
      rw [hma, hmb, abs_of_pos (by linarith only [hε_lt, hε2_lt, hrb1])]
      linarith only [hε_pos, hrb1]
    · have hma : motivatingUserMean (N := N) ε i (cyclicNext i) = 1 - 2 * ε := by
        simp [motivatingUserMean, cyclicNext_ne_self (by omega) i]
      rw [hma, hmb, abs_of_pos (by linarith only [hε_lt, hε2_lt, hrb1])]
      linarith only [hrb1]
  · have hab := motivatingArmDag_strictPref_imp hp
    have hma : motivatingArmMean (N := N) ε j a =
        1 - ε + ε ^ 2 * ((a.1 + 1 : ℝ) / (N + 1)) := by
      simp [motivatingArmMean, hab.1]
    have hmb : motivatingArmMean (N := N) ε j b = ε := by
      simp [motivatingArmMean, hab.2]
    have hra0 : 0 < ε ^ 2 * ((a.1 + 1 : ℝ) / (N + 1)) :=
      mul_pos hε2_pos (motivatingRatio_pos a)
    rw [hma, hmb, abs_of_pos (by linarith only [hε_lt, hra0])]
    linarith only [hε_pos, hε2_pos, hra0]

/-- On the motivating separation family (`N ≥ 3`, `ε ∈ (0, 1/4)`),
`1 - 3ε - ε^2 ≤ Δ_A(μ, γ)` (`centralized.tex:100`). -/
theorem le_admissibleGap_motivatingMean {N : ℕ} [NeZero N] (hN : 3 ≤ N) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hnt : HasNoTies (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) :=
      hasNoTies_motivatingMean hε_pos hε_lt) :
    1 - 3 * ε - ε ^ 2 ≤
      admissibleGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt := by
  exact le_trans (le_minGap_motivatingDag hN hε_pos hε_lt)
    (minGap_le_admissibleGap_of_mem
      (P := (motivatingUserDag (N := N), motivatingArmDag (N := N))) (hnt := hnt)
      (motivatingDag_mem_admissiblePartialRanks (N := N) (by omega) hε_pos hε_lt hnt))

/-- On the motivating separation family (`N ≥ 2`, `ε ∈ (0, 1/4)`),
`Δ_min(μ, γ) ≤ ε` (`centralized.tex:89`). -/
theorem fullMinGap_motivatingMean_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hnt : HasNoTies (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) :=
      hasNoTies_motivatingMean hε_pos hε_lt) :
    fullMinGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt ≤ ε := by
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  let j₁ : Fin N := cyclicNext i₀
  have hj_ne : j₁ ≠ i₀ := cyclicNext_ne_self hN i₀
  have hm1 : motivatingUserMean (N := N) ε i₀ i₀ = 1 - ε := by simp [motivatingUserMean]
  have hm2 : motivatingUserMean (N := N) ε i₀ j₁ = 1 - 2 * ε := by
    simp [motivatingUserMean, j₁, hj_ne]
  have hp : userStrictPref (strictToDigraph (trueUserRank (motivatingUserMean (N := N) ε) hnt))
      i₀ i₀ j₁ := by
    rw [userStrictPref_strictToDigraph, trueUserRank_lt_iff (hnt := hnt), hm1, hm2]
    linarith only [hε_pos]
  have hle := minGap_le_user_of_strictPref
    (Pa := strictToDigraph (trueArmRank (motivatingArmMean (N := N) ε) hnt))
    (μ := motivatingUserMean (N := N) ε) (γ := motivatingArmMean (N := N) ε) hp
  rw [← fullMinGap_def] at hle
  have hdiff : |motivatingUserMean (N := N) ε i₀ i₀ - motivatingUserMean (N := N) ε i₀ j₁| = ε := by
    rw [hm1, hm2, show (1 - ε) - (1 - 2 * ε) = ε by ring, abs_of_pos hε_pos]
  exact hle.trans_eq hdiff

/-- On the motivating cyclic separation instance (`N ≥ 3`, `ε ∈ (0, 1/4)`):
1. `(μ, γ)` has strict preferences (`HasNoTies`) and lies in `(0, 1)^{2 N^2}`;
2. `(motivatingUserDag, motivatingArmDag)` has unique super-stable matching `{(i, i) : i ∈ [N]}`
   and is admissible for `(μ, γ)` (in particular `{(i, i)}` is a true stable matching);
3. `1 - 3ε - ε^2 ≤ Δ_min(P_u, P_a; μ, γ) ≤ Δ_A(μ, γ)` while `Δ_min(μ, γ) ≤ ε`
   (`centralized.tex:87–100`). -/
theorem motivatingSeparation_superStable_and_gap {N : ℕ} [NeZero N] (hN : 3 ≤ N) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) :
    HasNoTies (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) ∧
      (∀ i j : Fin N, motivatingUserMean (N := N) ε i j ∈ Set.Ioo (0 : ℝ) 1 ∧
          motivatingArmMean (N := N) ε j i ∈ Set.Ioo (0 : ℝ) 1) ∧
        superStableMatchings (motivatingUserDag (N := N)) (motivatingArmDag (N := N)) =
          {(Equiv.refl (Fin N)).toPEquiv} ∧
        (Equiv.refl (Fin N)).toPEquiv ∈
          trueStableMatchings (motivatingUserMean (N := N) ε)
            (motivatingArmMean (N := N) ε) (hasNoTies_motivatingMean hε_pos hε_lt) ∧
        (motivatingUserDag (N := N), motivatingArmDag (N := N)) ∈
          admissiblePartialRanks
            (trueUserRank (motivatingUserMean (N := N) ε)
              (hasNoTies_motivatingMean hε_pos hε_lt))
            (trueArmRank (motivatingArmMean (N := N) ε)
              (hasNoTies_motivatingMean hε_pos hε_lt)) ∧
        1 - 3 * ε - ε ^ 2 ≤
          minGap (motivatingUserDag (N := N)) (motivatingArmDag (N := N))
            (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) ∧
        1 - 3 * ε - ε ^ 2 ≤
          admissibleGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε)
            (hasNoTies_motivatingMean hε_pos hε_lt) ∧
        fullMinGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε)
          (hasNoTies_motivatingMean hε_pos hε_lt) ≤ ε := by
  have hnt := hasNoTies_motivatingMean (N := N) hε_pos hε_lt
  have hadm := motivatingDag_mem_admissiblePartialRanks (by omega) hε_pos hε_lt hnt
  have hss := superStableMatchings_motivatingDag_eq (N := N) (by omega)
  have hmem_ss : (Equiv.refl (Fin N)).toPEquiv ∈
      superStableMatchings (motivatingUserDag (N := N)) (motivatingArmDag (N := N)) :=
    hss.symm ▸ Set.mem_singleton _
  have hmem_st : (Equiv.refl (Fin N)).toPEquiv ∈
      trueStableMatchings (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt := by
    rw [trueStableMatchings_def]
    exact corr_super_stable hadm hmem_ss
  exact ⟨hnt, motivatingMean_mem_Ioo hε_pos hε_lt, hss, hmem_st, hadm,
    le_minGap_motivatingDag hN hε_pos hε_lt,
    le_admissibleGap_motivatingMean hN hε_pos hε_lt hnt,
    fullMinGap_motivatingMean_le (by omega) hε_pos hε_lt hnt⟩

/-- For `N ≥ 3`, the separation ratio `Δ_A / Δ_min` satisfies `(1 - 3ε - ε^2) / ε ≤ Δ_A / Δ_min`
for all `ε ∈ (0, 1/4)` and is unbounded as `ε → 0+` (`centralized.tex:100`). -/
theorem motivatingSeparation_ratio {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      ∀ hnt : HasNoTies (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε),
      (1 - 3 * ε - ε ^ 2) / ε ≤
        admissibleGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt /
        fullMinGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt) ∧
    (∀ C : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      ∀ hnt : HasNoTies (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε),
      C ≤ admissibleGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt /
        fullMinGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt) := by
  have hbound : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      ∀ hnt : HasNoTies (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε),
      (1 - 3 * ε - ε ^ 2) / ε ≤
        admissibleGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt /
        fullMinGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt := by
    intro ε hε_pos hε_lt hnt
    have hpos_full : 0 < fullMinGap (motivatingUserMean (N := N) ε)
        (motivatingArmMean (N := N) ε) hnt := fullMinGap_pos (by omega) (by omega) hnt
    have hle_full : fullMinGap (motivatingUserMean (N := N) ε)
        (motivatingArmMean (N := N) ε) hnt ≤ ε :=
      fullMinGap_motivatingMean_le (by omega) hε_pos hε_lt hnt
    have hle_adm : 1 - 3 * ε - ε ^ 2 ≤
        admissibleGap (motivatingUserMean (N := N) ε) (motivatingArmMean (N := N) ε) hnt :=
      le_admissibleGap_motivatingMean hN hε_pos hε_lt hnt
    have hε2_lt := eps_sq_lt_sixteenth hε_pos hε_lt
    have hnum_nn : 0 ≤ 1 - 3 * ε - ε ^ 2 := by linarith only [hε_lt, hε2_lt]
    exact (div_le_div_of_nonneg_left hnum_nn hpos_full hle_full).trans
      (div_le_div_of_nonneg_right hle_adm hpos_full.le)
  refine ⟨fun hε_pos hε_lt hnt ↦ hbound hε_pos hε_lt hnt, fun C ↦ ?_⟩
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hMC : C ≤ M := le_max_left C 1
  let ε : ℝ := 1 / (8 * M)
  have hε_pos : 0 < ε := by positivity
  have hε_le8 : ε ≤ 1 / 8 := by
    dsimp only [ε]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hM1])
  have hε_lt : ε < 1 / 4 := by linarith only [hε_le8]
  refine ⟨ε, hε_pos, hε_lt, fun hnt ↦ ?_⟩
  have hsq : ε ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le8 2
  have hhalf : (1 : ℝ) / 2 ≤ 1 - 3 * ε - ε ^ 2 := by linarith only [hε_le8, hsq]
  have hC_le : C ≤ (1 - 3 * ε - ε ^ 2) / ε := by
    rw [le_div_iff₀ hε_pos]
    have hMeps : M * ε = 1 / 8 := by
      dsimp only [ε]
      field_simp
    have hC_mul : C * ε ≤ M * ε := mul_le_mul_of_nonneg_right hMC hε_pos.le
    linarith only [hhalf, hMeps, hC_mul]
  exact hC_le.trans (hbound hε_pos hε_lt hnt)

end MotivatingSeparation

end Papers.arxiv_2506_15926
