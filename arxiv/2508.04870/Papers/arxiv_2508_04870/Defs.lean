module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Jawhar, Evangelos Kranakis, "Linear
   Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model",
   arXiv:2508.04870, https://arxiv.org/abs/2508.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Search for an Oblivious Mobile Target in the Sender/Receiver Model: Core Definitions

Core definitions, canonical `LipschitzWith 1` robot trajectories, target motion models
(toward and away from the origin), offline optimal capture times, and online algorithm
interfaces for all three knowledge models (`NoDistance`, `NoSpeed`, `NoKnowledge`) in
Khaled Jawhar and Evangelos Kranakis, *Linear Search for Capturing an Oblivious Mobile Target
in the Sender/Receiver Model* (`arXiv:2508.04870`, Section 1.1).

## Main definitions

- `Direction`: choice of half-line (`left` or `right`) with `Direction.sign` (`-1` or `1`).
- `TargetInstance`, `AwayInstance`: initial side, distance `d > 0`, and speed `v ≥ 0`
  (with `v < 1` in the away model).
- `targetPosToward`, `targetPosAway`: linear target trajectories `σ (d - v t)` and `σ (d + v t)`.
- `tOptToward`, `tOptAway`: offline optimal capture times `d / (1 + v)` and `d / (1 - v)`.
- `RobotTrajectory`: `1`-Lipschitz continuous trajectory starting at the origin.
- `CapturesAt`: simultaneous co-location of sender `S`, receiver `R`, and target at time `T ≥ 0`.
- `NoSpeedTowardAlgorithm`, `NoSpeedAwayAlgorithm`, `NoKnowledgeTowardAlgorithm`:
  causal online algorithm structures for the lower-bound theorems.

## Main results

- `tOptToward_le_captureTime`, `tOptAway_le_captureTime`: offline optimality of `d / (1 + v)`
  and `d / (1 - v)` over all `1`-Lipschitz trajectories.
- `lipschitzWith_one_ite_le`, `lipschitzWith_one_of_partition`: reusable gluing lemmas for
  constructing piecewise-linear `1`-Lipschitz robot trajectories.
-/

namespace Papers.arxiv_2508_04870

public section

/-- Which half-line of the bidirectional infinite line the target starts on. -/
inductive Direction : Type
  /-- The negative half-line (`-d`). -/
  | left
  /-- The positive half-line (`+d`). -/
  | right
  deriving DecidableEq, Repr

namespace Direction

/-- Unit sign of a direction: `-1` for `left`, `+1` for `right`. -/
@[expose] def sign : Direction → ℝ
  | left => -1
  | right => 1

/-- Opposite direction on the real line. -/
@[expose] def opp : Direction → Direction
  | left => right
  | right => left

@[simp] theorem sign_left : sign left = -1 := rfl
@[simp] theorem sign_right : sign right = 1 := rfl
@[simp] theorem opp_left : opp left = right := rfl
@[simp] theorem opp_right : opp right = left := rfl

@[simp] theorem opp_opp (σ : Direction) : σ.opp.opp = σ := by
  cases σ <;> rfl

@[simp] theorem sign_opp (σ : Direction) : σ.opp.sign = -σ.sign := by
  cases σ <;> norm_num

@[simp] theorem abs_sign (σ : Direction) : |σ.sign| = 1 := by
  cases σ <;> norm_num

@[simp] theorem sign_mul_sign (σ : Direction) : σ.sign * σ.sign = 1 := by
  cases σ <;> norm_num

theorem sign_ne_zero (σ : Direction) : σ.sign ≠ 0 := by
  cases σ <;> norm_num

end Direction

/-- An instance of the oblivious mobile target in the toward model (or general speed `v ≥ 0`). -/
@[ext]
structure TargetInstance where
  /-- Initial half-line of the target (`left` or `right`). -/
  dir : Direction
  /-- Initial distance `d > 0` from the origin. -/
  dist : ℝ
  /-- Speed `v ≥ 0` of the mobile target. -/
  speed : ℝ
  /-- Positivity of the initial distance. -/
  dist_pos : 0 < dist
  /-- Nonnegativity of the target speed. -/
  speed_nonneg : 0 ≤ speed

/-- An instance of the oblivious mobile target in the away model (`0 ≤ v < 1`). -/
@[ext]
structure AwayInstance extends TargetInstance where
  /-- In the away model, the target moves strictly slower than the robots (`v < 1`). -/
  speed_lt_one : speed < 1

/-- Target position at time `t` when moving toward the origin at speed `I.speed`. -/
@[expose] def targetPosToward (I : TargetInstance) (t : ℝ) : ℝ :=
  I.dir.sign * (I.dist - I.speed * t)

/-- Target position at time `t` when moving away from the origin at speed `I.speed`. -/
@[expose] def targetPosAway (I : AwayInstance) (t : ℝ) : ℝ :=
  I.dir.sign * (I.dist + I.speed * t)

@[simp] theorem targetPosToward_zero (I : TargetInstance) :
    targetPosToward I 0 = I.dir.sign * I.dist := by
  simp [targetPosToward]

@[simp] theorem targetPosAway_zero (I : AwayInstance) :
    targetPosAway I 0 = I.dir.sign * I.dist := by
  simp [targetPosAway]

theorem targetPosToward_left (I : TargetInstance) (h : I.dir = .left) (t : ℝ) :
    targetPosToward I t = -I.dist + I.speed * t := by
  simp [targetPosToward, h]; ring

theorem targetPosToward_right (I : TargetInstance) (h : I.dir = .right) (t : ℝ) :
    targetPosToward I t = I.dist - I.speed * t := by
  simp [targetPosToward, h]

theorem targetPosAway_left (I : AwayInstance) (h : I.dir = .left) (t : ℝ) :
    targetPosAway I t = -I.dist - I.speed * t := by
  simp [targetPosAway, h]; ring

theorem targetPosAway_right (I : AwayInstance) (h : I.dir = .right) (t : ℝ) :
    targetPosAway I t = I.dist + I.speed * t := by
  simp [targetPosAway, h]

theorem targetPosToward_div_speed (I : TargetInstance) (hv : 0 < I.speed) :
    targetPosToward I (I.dist / I.speed) = 0 := by
  simp only [targetPosToward]
  rw [mul_div_cancel₀ _ hv.ne', sub_self, mul_zero]

theorem abs_targetPosToward_eq (I : TargetInstance) (t : ℝ) :
    |targetPosToward I t| = |I.dist - I.speed * t| := by
  rw [targetPosToward, abs_mul, I.dir.abs_sign, one_mul]

theorem abs_targetPosAway_eq (I : AwayInstance) {t : ℝ} (ht : 0 ≤ t) :
    |targetPosAway I t| = I.dist + I.speed * t := by
  have hpos : 0 ≤ I.dist + I.speed * t := by nlinarith [I.dist_pos, I.speed_nonneg]
  rw [targetPosAway, abs_mul, I.dir.abs_sign, one_mul, abs_of_nonneg hpos]

/-- Offline optimal capture time `d / (1 + v)` in the toward model. -/
@[expose] noncomputable def tOptToward (I : TargetInstance) : ℝ :=
  I.dist / (1 + I.speed)

/-- Offline optimal capture time `d / (1 - v)` in the away model. -/
@[expose] noncomputable def tOptAway (I : AwayInstance) : ℝ :=
  I.dist / (1 - I.speed)

theorem tOptToward_pos (I : TargetInstance) : 0 < tOptToward I :=
  div_pos I.dist_pos (by linarith [I.speed_nonneg])

theorem tOptAway_pos (I : AwayInstance) : 0 < tOptAway I :=
  div_pos I.dist_pos (by linarith [I.speed_lt_one])

theorem tOptAway_le_abs_targetPosAway (I : AwayInstance) {t : ℝ} (ht : 0 ≤ t)
    (hle : tOptAway I ≤ t) : tOptAway I ≤ |targetPosAway I t| := by
  have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
  rw [abs_targetPosAway_eq I ht, tOptAway]
  have hmul : I.dist ≤ (1 - I.speed) * t := by
    have h := (div_le_iff₀ h1v).mp hle
    linarith
  rw [div_le_iff₀ h1v]
  nlinarith [I.speed_nonneg]

/-- Competitive ratio `T / T_opt` of capture time `T` relative to offline optimum `tOpt`. -/
@[expose] noncomputable def competitiveRatio (T tOpt : ℝ) : ℝ := T / tOpt

theorem competitiveRatio_toward_eq (I : TargetInstance) (T : ℝ) :
    competitiveRatio T (tOptToward I) = T * (1 + I.speed) / I.dist := by
  rw [competitiveRatio, tOptToward, div_div_eq_mul_div]

theorem competitiveRatio_away_eq (I : AwayInstance) (T : ℝ) :
    competitiveRatio T (tOptAway I) = T * (1 - I.speed) / I.dist := by
  rw [competitiveRatio, tOptAway, div_div_eq_mul_div]

theorem le_competitiveRatio_toward_iff (I : TargetInstance) (T c : ℝ) :
    c ≤ competitiveRatio T (tOptToward I) ↔ c * I.dist ≤ T * (1 + I.speed) := by
  rw [competitiveRatio_toward_eq, le_div_iff₀ I.dist_pos]

theorem lt_competitiveRatio_toward_iff (I : TargetInstance) (T c : ℝ) :
    c < competitiveRatio T (tOptToward I) ↔ c * I.dist < T * (1 + I.speed) := by
  rw [competitiveRatio_toward_eq, lt_div_iff₀ I.dist_pos]

theorem le_competitiveRatio_away_iff (I : AwayInstance) (T c : ℝ) :
    c ≤ competitiveRatio T (tOptAway I) ↔ c * I.dist ≤ T * (1 - I.speed) := by
  rw [competitiveRatio_away_eq, le_div_iff₀ I.dist_pos]

/-- A unit-speed robot trajectory on `ℝ`, starting at the origin at `t = 0`. -/
@[ext]
structure RobotTrajectory where
  /-- Position of the robot on the infinite line as a function of time. -/
  pos : ℝ → ℝ
  /-- Unit maximum speed (`1`-Lipschitz with respect to time). -/
  lip : LipschitzWith 1 pos
  /-- Initial position at the origin. -/
  start_zero : pos 0 = 0

namespace RobotTrajectory

/-- Continuity of every robot trajectory. -/
@[fun_prop]
theorem continuous (p : RobotTrajectory) : Continuous p.pos :=
  p.lip.continuous

/-- Equivalent absolute-value form of the unit-speed bound. -/
theorem abs_sub_le (p : RobotTrajectory) (t₁ t₂ : ℝ) :
    |p.pos t₁ - p.pos t₂| ≤ |t₁ - t₂| := by
  have h := p.lip.dist_le_mul t₁ t₂
  simpa [Real.dist_eq] using h

/-- At any time `t ≥ 0`, a robot starting at `0` is at distance at most `t` from the origin. -/
theorem abs_pos_le (p : RobotTrajectory) {t : ℝ} (ht : 0 ≤ t) : |p.pos t| ≤ t := by
  have h := p.abs_sub_le t 0
  rwa [p.start_zero, sub_zero, sub_zero, abs_of_nonneg ht] at h

/-- Upper displacement bound over `[t₁, t₂]`. -/
theorem sub_le_sub (p : RobotTrajectory) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    p.pos t₂ - p.pos t₁ ≤ t₂ - t₁ := by
  have hab := p.abs_sub_le t₂ t₁
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hab
  exact (abs_le.mp hab).2

/-- Lower displacement bound over `[t₁, t₂]`. -/
theorem neg_sub_le_sub (p : RobotTrajectory) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    p.pos t₁ - p.pos t₂ ≤ t₂ - t₁ := by
  have hab := p.abs_sub_le t₁ t₂
  rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h)] at hab
  exact (abs_le.mp hab).2

/-- Construct a `RobotTrajectory` from an explicit `|f t₁ - f t₂| ≤ |t₁ - t₂|` bound. -/
def ofAbsSubLe (f : ℝ → ℝ) (hf : ∀ t₁ t₂, |f t₁ - f t₂| ≤ |t₁ - t₂|) (h0 : f 0 = 0) :
    RobotTrajectory where
  pos := f
  lip := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    simpa [Real.dist_eq] using hf t₁ t₂
  start_zero := h0

@[simp] theorem ofAbsSubLe_pos (f : ℝ → ℝ)
    (hf : ∀ t₁ t₂, |f t₁ - f t₂| ≤ |t₁ - t₂|) (h0 : f 0 = 0) (t : ℝ) :
    (ofAbsSubLe f hf h0).pos t = f t := by rfl

/-- Stationary trajectory remaining at the origin forever (used by the waiting algorithm). -/
def constZero : RobotTrajectory :=
  ofAbsSubLe (fun _ ↦ 0) (fun _ _ ↦ by simp) rfl

@[simp] theorem constZero_pos (t : ℝ) : constZero.pos t = 0 := by rfl

/-- Constant-velocity trajectory `t ↦ c * t` with `|c| ≤ 1`. -/
def constVel (c : ℝ) (hc : |c| ≤ 1) : RobotTrajectory :=
  ofAbsSubLe (fun t ↦ c * t)
    (fun t₁ t₂ ↦ by
      rw [← mul_sub, abs_mul]
      calc |c| * |t₁ - t₂| ≤ 1 * |t₁ - t₂| :=
            mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = |t₁ - t₂| := one_mul _)
    (mul_zero c)

@[simp] theorem constVel_pos (c : ℝ) (hc : |c| ≤ 1) (t : ℝ) :
    (constVel c hc).pos t = c * t := by rfl

end RobotTrajectory

/-- Any affine function `t ↦ a * t + b` with `|a| ≤ 1` is `1`-Lipschitz. -/
theorem lipschitzWith_one_affine (a b : ℝ) (ha : |a| ≤ 1) :
    LipschitzWith 1 (fun t : ℝ ↦ a * t + b) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : (a * t₁ + b) - (a * t₂ + b) = a * (t₁ - t₂) := by ring
    rw [hsub, abs_mul]
    calc |a| * |t₁ - t₂| ≤ 1 * |t₁ - t₂| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ = (1 : NNReal) * |t₁ - t₂| := by simp

/-- Gluing two `1`-Lipschitz functions at a continuous breakpoint `t₀` preserves
`1`-Lipschitzness. -/
theorem lipschitzWith_one_ite_le (f g : ℝ → ℝ) (t₀ : ℝ)
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (hmatch : f t₀ = g t₀) :
    LipschitzWith 1 (fun t ↦ if t ≤ t₀ then f t else g t) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  have hf' : ∀ x y, |f x - f y| ≤ |x - y| := fun x y ↦ by
    simpa [Real.dist_eq] using hf.dist_le_mul x y
  have hg' : ∀ x y, |g x - g y| ≤ |x - y| := fun x y ↦ by
    simpa [Real.dist_eq] using hg.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq]
  simp only [NNReal.coe_one, one_mul]
  split_ifs with h₁ h₂ h₂
  · exact hf' t₁ t₂
  · push Not at h₂
    calc |f t₁ - g t₂|
        = |(f t₁ - f t₀) + (g t₀ - g t₂)| := by rw [hmatch]; ring_nf
      _ ≤ |f t₁ - f t₀| + |g t₀ - g t₂| := abs_add_le _ _
      _ ≤ |t₁ - t₀| + |t₀ - t₂| := add_le_add (hf' t₁ t₀) (hg' t₀ t₂)
      _ = (t₀ - t₁) + (t₂ - t₀) := by
          rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h₂.le)]
          ring
      _ = t₂ - t₁ := by ring
      _ ≤ |t₁ - t₂| := by rw [abs_sub_comm]; exact le_abs_self _
  · push Not at h₁
    calc |g t₁ - f t₂|
        = |(g t₁ - g t₀) + (f t₀ - f t₂)| := by rw [hmatch]; ring_nf
      _ ≤ |g t₁ - g t₀| + |f t₀ - f t₂| := abs_add_le _ _
      _ ≤ |t₁ - t₀| + |t₀ - t₂| := add_le_add (hg' t₁ t₀) (hf' t₀ t₂)
      _ = (t₁ - t₀) + (t₀ - t₂) := by
          rw [abs_of_nonneg (sub_nonneg.mpr h₁.le), abs_of_nonneg (sub_nonneg.mpr h₂)]
      _ = t₁ - t₂ := by ring
      _ ≤ |t₁ - t₂| := le_abs_self _
  · exact hg' t₁ t₂

private theorem abs_sub_le_of_partition_aux {τ : ℕ → ℝ} {f : ℝ → ℝ}
    (hmono : Monotone τ)
    (hseg : ∀ n t₁ t₂, τ n ≤ t₁ → t₁ ≤ τ (n + 1) → τ n ≤ t₂ → t₂ ≤ τ (n + 1) →
      |f t₁ - f t₂| ≤ |t₁ - t₂|) :
    ∀ k n t₁ t₂, τ n ≤ t₁ → t₁ ≤ τ (n + 1) → τ (n + k) ≤ t₂ → t₂ ≤ τ (n + k + 1) →
      t₁ ≤ t₂ → |f t₁ - f t₂| ≤ t₂ - t₁ := by
  intro k
  induction k with
  | zero =>
    intro n t₁ t₂ h1a h1b h2a h2b hle
    have h := hseg n t₁ t₂ h1a h1b (by simpa using h2a) (by simpa using h2b)
    rwa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)] at h
  | succ k ih =>
    intro n t₁ t₂ h1a h1b h2a h2b _
    have hmid_le : τ (n + k + 1) ≤ t₂ := by simpa [Nat.add_assoc] using h2a
    have h1_le_mid : t₁ ≤ τ (n + k + 1) :=
      le_trans h1b (hmono (by omega : n + 1 ≤ n + k + 1))
    have hleft : |f t₁ - f (τ (n + k + 1))| ≤ τ (n + k + 1) - t₁ :=
      ih n t₁ (τ (n + k + 1)) h1a h1b (hmono (by omega)) le_rfl h1_le_mid
    have hright : |f (τ (n + k + 1)) - f t₂| ≤ t₂ - τ (n + k + 1) := by
      have h := hseg (n + k + 1) (τ (n + k + 1)) t₂ le_rfl (hmono (by omega))
        hmid_le (by simpa [Nat.add_assoc] using h2b)
      rwa [abs_sub_comm (τ (n + k + 1)) t₂, abs_of_nonneg (sub_nonneg.mpr hmid_le)] at h
    calc |f t₁ - f t₂|
        = |(f t₁ - f (τ (n + k + 1))) + (f (τ (n + k + 1)) - f t₂)| := by ring_nf
      _ ≤ |f t₁ - f (τ (n + k + 1))| + |f (τ (n + k + 1)) - f t₂| := abs_add_le _ _
      _ ≤ (τ (n + k + 1) - t₁) + (t₂ - τ (n + k + 1)) := add_le_add hleft hright
      _ = t₂ - t₁ := by ring

/-- A function that is constant on `(-∞, 0]` and `1`-Lipschitz on every interval `[τ n, τ (n + 1)]`
of an unbounded monotone partition `0 = τ 0 ≤ τ 1 ≤ ⋯` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_of_partition {τ : ℕ → ℝ} {f : ℝ → ℝ}
    (h0 : τ 0 = 0) (hmono : Monotone τ) (hunb : ∀ t : ℝ, ∃ n, t ≤ τ n)
    (hneg : ∀ t ≤ 0, f t = f 0)
    (hseg : ∀ n t₁ t₂, τ n ≤ t₁ → t₁ ≤ τ (n + 1) → τ n ≤ t₂ → t₂ ≤ τ (n + 1) →
      |f t₁ - f t₂| ≤ |t₁ - t₂|) :
    LipschitzWith 1 f := by
  have hnonneg : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → |f t₁ - f t₂| ≤ t₂ - t₁ := by
    intro t₁ t₂ ht₁ hle
    classical
    have hfind : ∀ t, 0 ≤ t → ∃ n, τ n ≤ t ∧ t ≤ τ (n + 1) := by
      intro t ht
      have hm : t ≤ τ (Nat.find (hunb t)) := Nat.find_spec (hunb t)
      cases hEq : Nat.find (hunb t) with
      | zero =>
        rw [hEq, h0] at hm
        have ht0 : t = 0 := le_antisymm hm ht
        exact ⟨0, by rw [h0, ht0], by rw [ht0, ← h0]; exact hmono (Nat.zero_le 1)⟩
      | succ k =>
        rw [hEq] at hm
        have hk : ¬ t ≤ τ k := Nat.find_min (hunb t) (hEq ▸ Nat.lt_succ_self k)
        exact ⟨k, le_of_not_ge hk, hm⟩
    obtain ⟨n₁, h1a, h1b⟩ := hfind t₁ ht₁
    obtain ⟨n₂, h2a, h2b⟩ := hfind t₂ (le_trans ht₁ hle)
    by_cases hnm : n₁ ≤ n₂
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact abs_sub_le_of_partition_aux hmono hseg k n₁ t₁ t₂ h1a h1b h2a h2b hle
    · have hn : n₂ + 1 ≤ n₁ := by omega
      have h12 : t₁ = t₂ := le_antisymm hle (le_trans h2b (le_trans (hmono hn) h1a))
      simp [h12]
  have hordered : ∀ t₁ t₂, t₁ ≤ t₂ → |f t₁ - f t₂| ≤ t₂ - t₁ := by
    intro t₁ t₂ hle
    by_cases h1 : 0 ≤ t₁
    · exact hnonneg t₁ t₂ h1 hle
    · by_cases h2 : 0 ≤ t₂
      · rw [hneg t₁ (le_of_not_ge h1)]
        calc |f 0 - f t₂| ≤ t₂ - 0 := hnonneg 0 t₂ le_rfl h2
          _ ≤ t₂ - t₁ := by linarith
      · rw [hneg t₁ (le_of_not_ge h1), hneg t₂ (le_of_not_ge h2), sub_self, abs_zero]
        linarith
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total t₁ t₂ with h | h
  · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hordered t₁ t₂ h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact hordered t₂ t₁ h

/-- Both robots `pS` and `pR` capture the target trajectory `pT` simultaneously at time `T ≥ 0`. -/
@[expose] def CapturesAt (pS pR : RobotTrajectory) (pT : ℝ → ℝ) (T : ℝ) : Prop :=
  0 ≤ T ∧ pS.pos T = pT T ∧ pR.pos T = pT T

/-- Offline optimality in the toward model: no `1`-Lipschitz trajectory can meet the target
before `tOptToward I = d / (1 + v)`. -/
theorem tOptToward_le_meetTime (I : TargetInstance) (p : RobotTrajectory) {T : ℝ}
    (hT : 0 ≤ T) (hmeet : p.pos T = targetPosToward I T) :
    tOptToward I ≤ T := by
  have h1 : |p.pos T| ≤ T := p.abs_pos_le hT
  have h2 : I.dist - I.speed * T ≤ |targetPosToward I T| := by
    rw [targetPosToward, abs_mul, I.dir.abs_sign, one_mul]
    exact le_abs_self _
  have h3 : I.dist ≤ (1 + I.speed) * T := by
    rw [← hmeet] at h2
    linarith
  have hden : 0 < 1 + I.speed := by linarith [I.speed_nonneg]
  rw [tOptToward, div_le_iff₀ hden]
  linarith

/-- Offline optimality of `tOptToward I` for two-robot capture. -/
theorem tOptToward_le_captureTime (I : TargetInstance) (pS pR : RobotTrajectory) {T : ℝ}
    (hcap : CapturesAt pS pR (targetPosToward I) T) :
    tOptToward I ≤ T :=
  tOptToward_le_meetTime I pS hcap.1 hcap.2.1

/-- Offline optimality in the away model: no `1`-Lipschitz trajectory can meet the target
before `tOptAway I = d / (1 - v)`. -/
theorem tOptAway_le_meetTime (I : AwayInstance) (p : RobotTrajectory) {T : ℝ}
    (hT : 0 ≤ T) (hmeet : p.pos T = targetPosAway I T) :
    tOptAway I ≤ T := by
  have h1 : |p.pos T| ≤ T := p.abs_pos_le hT
  have h2 : I.dist + I.speed * T ≤ |targetPosAway I T| := by
    rw [targetPosAway, abs_mul, I.dir.abs_sign, one_mul]
    exact le_abs_self _
  have h3 : I.dist ≤ (1 - I.speed) * T := by
    rw [← hmeet] at h2
    linarith
  have hden : 0 < 1 - I.speed := by linarith [I.speed_lt_one]
  rw [tOptAway, div_le_iff₀ hden]
  linarith

/-- Offline optimality of `tOptAway I` for two-robot capture. -/
theorem tOptAway_le_captureTime (I : AwayInstance) (pS pR : RobotTrajectory) {T : ℝ}
    (hcap : CapturesAt pS pR (targetPosAway I) T) :
    tOptAway I ≤ T :=
  tOptAway_le_meetTime I pS hcap.1 hcap.2.1

/-- Offline optimal trajectory: both robots move at unit speed toward `I.dir`, achieving
`tOptToward I` exactly. -/
theorem offline_achieves_tOptToward (I : TargetInstance) :
    CapturesAt (RobotTrajectory.constVel I.dir.sign (by simp))
      (RobotTrajectory.constVel I.dir.sign (by simp))
      (targetPosToward I) (tOptToward I) := by
  refine ⟨(tOptToward_pos I).le, ?_, ?_⟩ <;>
  · simp only [RobotTrajectory.constVel_pos, targetPosToward, tOptToward]
    have hden : (1 + I.speed : ℝ) ≠ 0 := by linarith [I.speed_nonneg]
    field_simp [hden]
    ring

/-- Offline optimal trajectory in the away model: both robots move at unit speed toward `I.dir`,
achieving `tOptAway I` exactly. -/
theorem offline_achieves_tOptAway (I : AwayInstance) :
    CapturesAt (RobotTrajectory.constVel I.dir.sign (by simp))
      (RobotTrajectory.constVel I.dir.sign (by simp))
      (targetPosAway I) (tOptAway I) := by
  refine ⟨(tOptAway_pos I).le, ?_, ?_⟩ <;>
  · simp only [RobotTrajectory.constVel_pos, targetPosAway, tOptAway]
    have hden : (1 - I.speed : ℝ) ≠ 0 := by linarith [I.speed_lt_one]
    field_simp [hden]
    ring

/-- A causal online two-robot algorithm in the `NoSpeed` toward model (`d > 0` known,
`v ≥ 0` and direction unknown). Before either robot first encounters the target, both robots
follow pre-detection trajectories `preS` and `preR` depending only on `d`. -/
structure NoSpeedTowardAlgorithm (d : ℝ) (hd : 0 < d) where
  /-- Sender trajectory prior to first target detection. -/
  preS : RobotTrajectory
  /-- Receiver trajectory prior to first target detection. -/
  preR : RobotTrajectory
  /-- Executed sender trajectory on any instance with initial distance `d`. -/
  trajS : (I : TargetInstance) → I.dist = d → RobotTrajectory
  /-- Executed receiver trajectory on any instance with initial distance `d`. -/
  trajR : (I : TargetInstance) → I.dist = d → RobotTrajectory
  /-- Causality: if neither pre-detection trajectory has met the target up to time `t`,
  then the executed trajectories coincide with `preS` and `preR` at time `t`. -/
  causal : ∀ (I : TargetInstance) (hI : I.dist = d) (t : ℝ), 0 ≤ t →
    (∀ s, 0 ≤ s → s ≤ t → preS.pos s ≠ targetPosToward I s ∧ preR.pos s ≠ targetPosToward I s) →
    (trajS I hI).pos t = preS.pos t ∧ (trajR I hI).pos t = preR.pos t
  /-- Capture time on each instance with initial distance `d`. -/
  captureTime : (I : TargetInstance) → I.dist = d → ℝ
  /-- Soundness: both robots capture the target at `captureTime`. -/
  captures : ∀ (I : TargetInstance) (hI : I.dist = d),
    CapturesAt (trajS I hI) (trajR I hI) (targetPosToward I) (captureTime I hI)

/-- A causal online two-robot algorithm in the `NoSpeed` away model (`d > 0` known,
`0 ≤ v < 1` and direction unknown). -/
structure NoSpeedAwayAlgorithm (d : ℝ) (hd : 0 < d) where
  /-- Sender trajectory prior to first target detection. -/
  preS : RobotTrajectory
  /-- Receiver trajectory prior to first target detection. -/
  preR : RobotTrajectory
  /-- Executed sender trajectory on any away instance with initial distance `d`. -/
  trajS : (I : AwayInstance) → I.dist = d → RobotTrajectory
  /-- Executed receiver trajectory on any away instance with initial distance `d`. -/
  trajR : (I : AwayInstance) → I.dist = d → RobotTrajectory
  /-- Causality prior to first target detection. -/
  causal : ∀ (I : AwayInstance) (hI : I.dist = d) (t : ℝ), 0 ≤ t →
    (∀ s, 0 ≤ s → s ≤ t → preS.pos s ≠ targetPosAway I s ∧ preR.pos s ≠ targetPosAway I s) →
    (trajS I hI).pos t = preS.pos t ∧ (trajR I hI).pos t = preR.pos t
  /-- Capture time on each away instance with initial distance `d`. -/
  captureTime : (I : AwayInstance) → I.dist = d → ℝ
  /-- Soundness: both robots capture the target at `captureTime`. -/
  captures : ∀ (I : AwayInstance) (hI : I.dist = d),
    CapturesAt (trajS I hI) (trajR I hI) (targetPosAway I) (captureTime I hI)

/-- A causal online two-robot algorithm in the `NoKnowledge` toward model (neither `d > 0`
nor `v > 0` nor direction is known). -/
structure NoKnowledgeTowardAlgorithm where
  /-- Sender trajectory prior to first target detection. -/
  preS : RobotTrajectory
  /-- Receiver trajectory prior to first target detection. -/
  preR : RobotTrajectory
  /-- Executed sender trajectory on any instance with strictly positive speed `v > 0`. -/
  trajS : (I : TargetInstance) → 0 < I.speed → RobotTrajectory
  /-- Executed receiver trajectory on any instance with strictly positive speed `v > 0`. -/
  trajR : (I : TargetInstance) → 0 < I.speed → RobotTrajectory
  /-- Causality prior to first target detection. -/
  causal : ∀ (I : TargetInstance) (hv : 0 < I.speed) (t : ℝ), 0 ≤ t →
    (∀ s, 0 ≤ s → s ≤ t → preS.pos s ≠ targetPosToward I s ∧ preR.pos s ≠ targetPosToward I s) →
    (trajS I hv).pos t = preS.pos t ∧ (trajR I hv).pos t = preR.pos t
  /-- Capture time on each instance with `v > 0`. -/
  captureTime : (I : TargetInstance) → 0 < I.speed → ℝ
  /-- Soundness: both robots capture the target at `captureTime`. -/
  captures : ∀ (I : TargetInstance) (hv : 0 < I.speed),
    CapturesAt (trajS I hv) (trajR I hv) (targetPosToward I) (captureTime I hv)

/-- Non-Zeno (discrete first-step) condition on a pre-detection trajectory `p`: either `p`
stays at the origin forever, or it makes a first nonzero excursion staying on one half-line
(matching the standard linear-search assumption in `main.tex:675`). -/
@[expose] def HasFirstExcursionOrWaits (p : RobotTrajectory) : Prop :=
  (∀ t, 0 ≤ t → p.pos t = 0) ∨
  (∃ t₁ > 0, (0 < p.pos t₁ ∧ ∀ s, 0 ≤ s → s ≤ t₁ → 0 ≤ p.pos s) ∨
             (p.pos t₁ < 0 ∧ ∀ s, 0 ≤ s → s ≤ t₁ → p.pos s ≤ 0))

end

end Papers.arxiv_2508_04870
