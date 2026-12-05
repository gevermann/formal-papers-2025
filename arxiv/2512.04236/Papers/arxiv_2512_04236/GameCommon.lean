module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lambert, David Simmons, Jiajie Zheng,
   "McMullen's game for equicontinuously-twisted badly approximable points in continued
   fractions and beta expansions", arXiv:2512.04236 (v1), https://arxiv.org/abs/2512.04236.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04236.Defs

/-! # Interval Geometry, Stateful Controllers, and Thickened Median Halving on `[0, 1]`

Shared geometric and game-theoretic infrastructure on `UnitInterval = Set.Icc (0 : ℝ) 1` used by
both the System I (`SystemI.lean`) and System II (`SystemII.lean`) McMullen winning strategies of
`arXiv:2512.04236v1`:

1. **Interior closed balls (`IsInteriorBall`)**: Once Alice spends two preliminary moves removing
   `0` (`unitZero`) and `1` (`unitOne`), every subsequent Bob ball `P` satisfies
   `0 < (P.center : ℝ) - P.radius` and `(P.center : ℝ) + P.radius < 1`. For such unclipped balls,
   `Subtype.val '' P.toSet = Set.Icc (P.center - P.radius) (P.center + P.radius)`,
   `Metric.diam P.toSet = 2 * P.radius` (and `Metric.diam (Subtype.val '' P.toSet) = 2 * P.radius`),
   and any nested ball `Q.toSet ⊆ P.toSet` with `0 ≤ Q.radius` satisfies `Q.radius ≤ P.radius`.
2. **Stateful Moore-machine strategies (`machineStrategy`, `machineState`)**: Packaging a center
   transition rule `step : S → ClosedBall UnitInterval → UnitInterval × S` into a full-history
   `AliceStrategy UnitInterval` that always plays radius `β * P.radius` (`β > 0`). Legality
   (`IsLegalAbsAliceStrategy β`) holds unconditionally in a few lines, and along any infinite play
   `B : ℕ → ClosedBall UnitInterval` the state trajectory `s : ℕ → S` satisfies `s 0 = s₀`,
   `s (t + 1) = (step (s t) (B t)).2`, and `playAlice = ⟨(step (s t) (B t)).1, β * (B t).radius⟩`.
3. **Endpoint trimming (`trimLeftStep`, `trimRightStep`)**: Removing `B_0` around `0` and `B_1`
   around `1` forces `IsInteriorBall (B 2)` with `B 2.radius ≥ β^2 * B 0.radius`, and removing an
   endpoint of an interior ball pushes Bob's next ball strictly inward by at least `β * P.radius`.
4. **Thickened median halving (`thickenedSet`, `medianPoint`, `card_filter_thickened_le_half`)**:
   Centering Alice's ball of radius `β * P.radius` at the median of
   `F.filter (fun z ↦ (z : ℝ) ∈ thickenedSet β P)` halves the number of active targets in every
   single round (`card ≤ card / 2`), and once the filtered `Finset` is empty, **every** `z ∈ F`
   satisfies `∀ x ∈ P.toSet, (β / 2) * P.radius < dist x z`.
5. **Monotone interval clamp (`clampUnit`)**: For any continuous monotone map onto `[u, v]` and any
   target `y ∈ [0, 1]`, clamping `y` to `[u, v]` produces a single point `z` in the domain interval
   with `|g z - y| + |g x - g z| = |g x - y|` (hence `|g x - g z| ≤ |g x - y|` unconditionally).
6. **Play-intersection center bound (`dist_mem_iInter_center_le`)**: Every point
   `x ∈ ⋂ k, (B k).toSet` satisfies `dist x (B m).center ≤ (B m).radius` for every round `m`,
   used in `MainTheorem.lean` to deduce uniqueness of the intersection point when
   `(B_start m).radius → 0`.
-/

public section

namespace Papers.arxiv_2512_04236

open Filter Function Metric MeasureTheory Set Topology
open MetricSchmidtGame McMullenGame

/-! ### Real clamping to `[0, 1]` and monotone clamp inequality -/

/-- Projection `y ↦ max 0 (min 1 y)` from `ℝ` onto `UnitInterval`. -/
def clampToUnit (y : ℝ) : UnitInterval :=
  ⟨max 0 (min 1 y), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clampToUnit_def (y : ℝ) :
    clampToUnit y = ⟨max 0 (min 1 y), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ := by
  rfl

@[simp, grind =] theorem coe_clampToUnit (y : ℝ) :
    (clampToUnit y : ℝ) = max 0 (min 1 y) := by rfl

theorem coe_clampToUnit_of_mem {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (clampToUnit y : ℝ) = y := by
  rw [coe_clampToUnit, min_eq_right hy1, max_eq_right hy0]

/-- Unconditional interval-clamp inequality: if `u ≤ x ≤ v` and `z = max u (min v y)` is the
projection of an arbitrary `y : ℝ` onto `[u, v]`, then `z ∈ [u, v]` and `|x - z| ≤ |x - y|`. -/
theorem abs_sub_clamp_le {u v x y : ℝ} (hux : u ≤ x) (hxv : x ≤ v) :
    u ≤ max u (min v y) ∧ max u (min v y) ≤ v ∧ |x - max u (min v y)| ≤ |x - y| := by
  have huv : u ≤ v := hux.trans hxv
  refine ⟨le_max_left _ _, max_le huv (min_le_left _ _), ?_⟩
  by_cases hy_hi : v ≤ y
  · rw [min_eq_left hy_hi, max_eq_right huv,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · push Not at hy_hi
    rw [min_eq_right hy_hi.le]
    by_cases hy_lo : y ≤ u
    · rw [max_eq_left hy_lo, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at hy_lo
      rw [max_eq_right hy_lo.le]

/-! ### Unclipped interior balls in `UnitInterval` -/

/-- Left real endpoint `(P.center : ℝ) - P.radius` of a `ClosedBall UnitInterval`. -/
def ballLeft (P : ClosedBall UnitInterval) : ℝ := (P.center : ℝ) - P.radius

/-- Right real endpoint `(P.center : ℝ) + P.radius` of a `ClosedBall UnitInterval`. -/
def ballRight (P : ClosedBall UnitInterval) : ℝ := (P.center : ℝ) + P.radius

@[simp, grind =] theorem ballLeft_def (P : ClosedBall UnitInterval) :
    ballLeft P = (P.center : ℝ) - P.radius := by rfl

@[simp, grind =] theorem ballRight_def (P : ClosedBall UnitInterval) :
    ballRight P = (P.center : ℝ) + P.radius := by rfl

theorem ballRight_sub_ballLeft (P : ClosedBall UnitInterval) :
    ballRight P - ballLeft P = 2 * P.radius := by
  simp only [ballLeft_def, ballRight_def]; ring

/-- A closed ball `P` in `UnitInterval` is an *interior ball* if `0 < P.radius`,
`0 < ballLeft P`, and `ballRight P < 1`, so `P` does not clip against `{0, 1}`. -/
def IsInteriorBall (P : ClosedBall UnitInterval) : Prop :=
  0 < P.radius ∧ 0 < ballLeft P ∧ ballRight P < 1

theorem isInteriorBall_def (P : ClosedBall UnitInterval) :
    IsInteriorBall P = (0 < P.radius ∧ 0 < ballLeft P ∧ ballRight P < 1) := by rfl

@[simp, grind =] theorem isInteriorBall_iff {P : ClosedBall UnitInterval} :
    IsInteriorBall P ↔ 0 < P.radius ∧ 0 < ballLeft P ∧ ballRight P < 1 := .rfl

theorem IsInteriorBall.isPosBall {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) :
    IsPosBall P := hP.1

theorem IsInteriorBall.ballLeft_lt_ballRight {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) :
    ballLeft P < ballRight P := by
  simp only [ballLeft_def, ballRight_def]; linarith [hP.1]

/-- Characterization of `x ∈ P.toSet` in real coordinates. -/
theorem mem_ball_toSet_iff {P : ClosedBall UnitInterval} {x : UnitInterval} :
    x ∈ P.toSet ↔ ballLeft P ≤ (x : ℝ) ∧ (x : ℝ) ≤ ballRight P := by
  rw [ClosedBall.mem_toSet_iff, dist_unitInterval_eq, abs_le]
  simp only [ballLeft_def, ballRight_def]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Every positive-radius ball `P` disjoint from `{unitZero, unitOne}` is an `IsInteriorBall`. -/
theorem isInteriorBall_of_notMem_endpoints {P : ClosedBall UnitInterval} (hpos : IsPosBall P)
    (h0 : unitZero ∉ P.toSet) (h1 : unitOne ∉ P.toSet) : IsInteriorBall P := by
  refine ⟨hpos, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    apply h0
    rw [mem_ball_toSet_iff, coe_unitZero]
    exact ⟨hle, by simp only [ballRight_def]; linarith [P.center.2.1, hpos.radius_pos]⟩
  · by_contra hge
    push Not at hge
    apply h1
    rw [mem_ball_toSet_iff, coe_unitOne]
    exact ⟨by simp only [ballLeft_def]; linarith [P.center.2.2, hpos.radius_pos], hge⟩

/-- Every positive-radius ball `Q` nested inside an `IsInteriorBall P` is itself an
`IsInteriorBall`, with `ballLeft P ≤ ballLeft Q`, `ballRight Q ≤ ballRight P`, and
`Q.radius ≤ P.radius`. -/
theorem IsInteriorBall.of_subset {P Q : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    (hQpos : IsPosBall Q) (hsub : Q.toSet ⊆ P.toSet) :
    IsInteriorBall Q ∧ ballLeft P ≤ ballLeft Q ∧ ballRight Q ≤ ballRight P ∧
      Q.radius ≤ P.radius := by
  have h0 : unitZero ∉ P.toSet := by
    rw [mem_ball_toSet_iff, coe_unitZero]; intro h; linarith [hP.2.1]
  have h1 : unitOne ∉ P.toSet := by
    rw [mem_ball_toSet_iff, coe_unitOne]; intro h; linarith [hP.2.2]
  have hQ : IsInteriorBall Q :=
    isInteriorBall_of_notMem_endpoints hQpos (fun h ↦ h0 (hsub h)) (fun h ↦ h1 (hsub h))
  let xL : UnitInterval := ⟨ballLeft Q, hQ.2.1.le, (hQ.ballLeft_lt_ballRight.trans hQ.2.2).le⟩
  let xR : UnitInterval := ⟨ballRight Q, (hQ.2.1.trans hQ.ballLeft_lt_ballRight).le, hQ.2.2.le⟩
  have hxL_Q : xL ∈ Q.toSet := by
    rw [mem_ball_toSet_iff]; exact ⟨le_rfl, hQ.ballLeft_lt_ballRight.le⟩
  have hxR_Q : xR ∈ Q.toSet := by
    rw [mem_ball_toSet_iff]; exact ⟨hQ.ballLeft_lt_ballRight.le, le_rfl⟩
  have hL : ballLeft P ≤ ballLeft Q := (mem_ball_toSet_iff.mp (hsub hxL_Q)).1
  have hR : ballRight Q ≤ ballRight P := (mem_ball_toSet_iff.mp (hsub hxR_Q)).2
  have hrad : Q.radius ≤ P.radius := by
    have h1 := ballRight_sub_ballLeft Q
    have h2 := ballRight_sub_ballLeft P
    linarith
  exact ⟨hQ, hL, hR, hrad⟩

/-- For an `IsInteriorBall P`, `Subtype.val '' P.toSet = Set.Icc (ballLeft P) (ballRight P)`. -/
theorem IsInteriorBall.image_coe_toSet {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) :
    (Subtype.val '' P.toSet : Set ℝ) = Set.Icc (ballLeft P) (ballRight P) := by
  ext y
  simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right, Set.mem_Icc]
  constructor
  · rintro ⟨hy, hmem⟩
    exact mem_ball_toSet_iff.mp hmem
  · rintro ⟨hlo, hhi⟩
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hP.2.1.le.trans hlo, hhi.trans hP.2.2.le⟩
    exact ⟨hy, mem_ball_toSet_iff.mpr ⟨hlo, hhi⟩⟩

/-- For an `IsInteriorBall P`, every `x ∈ P.toSet` satisfies `0 < (x : ℝ)` and `(x : ℝ) < 1`. -/
theorem IsInteriorBall.coe_mem_Ioo {P : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    {x : UnitInterval} (hx : x ∈ P.toSet) : 0 < (x : ℝ) ∧ (x : ℝ) < 1 := by
  obtain ⟨hlo, hhi⟩ := mem_ball_toSet_iff.mp hx
  exact ⟨lt_of_lt_of_le hP.2.1 hlo, lt_of_le_of_lt hhi hP.2.2⟩

/-- For an `IsInteriorBall P`, both `Metric.diam P.toSet` and `Metric.diam (Subtype.val '' P.toSet)`
equal `2 * P.radius` (`ballRight P - ballLeft P`). -/
theorem IsInteriorBall.diam_toSet {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) :
    Metric.diam P.toSet = 2 * P.radius := by
  have hiso : Isometry (Subtype.val : UnitInterval → ℝ) := Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [← hiso.diam_image, hP.image_coe_toSet, Real.diam_Icc hP.ballLeft_lt_ballRight.le,
    ballRight_sub_ballLeft]

/-- Left endpoint of `P.toSet` as an element of `UnitInterval` when `IsInteriorBall P`. -/
def IsInteriorBall.leftUnit {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) : UnitInterval :=
  ⟨ballLeft P, hP.2.1.le, (hP.ballLeft_lt_ballRight.trans hP.2.2).le⟩

/-- Right endpoint of `P.toSet` as an element of `UnitInterval` when `IsInteriorBall P`. -/
def IsInteriorBall.rightUnit {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) : UnitInterval :=
  ⟨ballRight P, (hP.2.1.trans hP.ballLeft_lt_ballRight).le, hP.2.2.le⟩

@[simp, grind =] theorem IsInteriorBall.coe_leftUnit {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) : (hP.leftUnit : ℝ) = ballLeft P := by rfl

@[simp, grind =] theorem IsInteriorBall.coe_rightUnit {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) : (hP.rightUnit : ℝ) = ballRight P := by rfl

theorem IsInteriorBall.leftUnit_mem {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) :
    hP.leftUnit ∈ P.toSet :=
  mem_ball_toSet_iff.mpr ⟨le_rfl, hP.ballLeft_lt_ballRight.le⟩

theorem IsInteriorBall.rightUnit_mem {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) :
    hP.rightUnit ∈ P.toSet :=
  mem_ball_toSet_iff.mpr ⟨hP.ballLeft_lt_ballRight.le, le_rfl⟩

/-- Removing `B(leftUnit, β * P.radius)` forces Bob's next ball `Q` to have
`ballLeft P + β * P.radius < ballLeft Q`. -/
theorem IsInteriorBall.ballLeft_Trim_lt {β : ℝ} {P Q : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hQ : IsLegalAbsBobMove β P ⟨hP.leftUnit, β * P.radius⟩ Q) :
    ballLeft P + β * P.radius < ballLeft Q := by
  obtain ⟨hQi, hL_le, _⟩ := hP.of_subset hQ.1 (hQ.2.1.trans Set.sdiff_subset)
  have hxL_mem : hQi.leftUnit ∈ P.toSet \ (⟨hP.leftUnit, β * P.radius⟩ : ClosedBall _).toSet :=
    hQ.2.1 hQi.leftUnit_mem
  have hnotA := hxL_mem.2
  rw [ClosedBall.mem_toSet_iff, dist_unitInterval_eq, hQi.coe_leftUnit, hP.coe_leftUnit,
    abs_of_nonneg (sub_nonneg.mpr hL_le), not_le] at hnotA
  linarith

/-- Removing `B(rightUnit, β * P.radius)` forces Bob's next ball `Q` to have
`ballRight Q < ballRight P - β * P.radius`. -/
theorem IsInteriorBall.ballRight_Trim_lt {β : ℝ} {P Q : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hQ : IsLegalAbsBobMove β P ⟨hP.rightUnit, β * P.radius⟩ Q) :
    ballRight Q < ballRight P - β * P.radius := by
  obtain ⟨hQi, _, hR_le, _⟩ := hP.of_subset hQ.1 (hQ.2.1.trans Set.sdiff_subset)
  have hxR_mem : hQi.rightUnit ∈ P.toSet \ (⟨hP.rightUnit, β * P.radius⟩ : ClosedBall _).toSet :=
    hQ.2.1 hQi.rightUnit_mem
  have hnotA := hxR_mem.2
  rw [ClosedBall.mem_toSet_iff, dist_unitInterval_eq, hQi.coe_rightUnit, hP.coe_rightUnit,
    abs_of_nonpos (sub_nonpos.mpr hR_le), neg_sub, not_le] at hnotA
  linarith

/-- Initial two-step boundary trim: if Alice centers `A 0 = ⟨unitZero, β * (B 0).radius⟩` and
`A 1 = ⟨unitOne, β * (B 1).radius⟩` with `0 < β`, then Bob's ball `B 2` is an `IsInteriorBall`
with `β ^ 2 * (B 0).radius ≤ (B 2).radius`. -/
theorem isInteriorBall_after_boundary_trim {β : ℝ} (hβ : 0 < β)
    {B0 B1 B2 : ClosedBall UnitInterval} (h0pos : IsPosBall B0)
    (h1 : IsLegalAbsBobMove β B0 ⟨unitZero, β * B0.radius⟩ B1)
    (h2 : IsLegalAbsBobMove β B1 ⟨unitOne, β * B1.radius⟩ B2) :
    IsInteriorBall B2 ∧ β ^ 2 * B0.radius ≤ B2.radius := by
  have h0_notin_B1 : unitZero ∉ B1.toSet := fun hmem ↦
    (h1.2.1 hmem).2 (ClosedBall.center_mem_toSet (mul_pos hβ h0pos.radius_pos).le)
  have h0_notin_B2 : unitZero ∉ B2.toSet := fun hmem ↦
    h0_notin_B1 ((h2.2.1 hmem).1)
  have h1_notin_B2 : unitOne ∉ B2.toSet := fun hmem ↦
    (h2.2.1 hmem).2 (ClosedBall.center_mem_toSet (mul_pos hβ h1.1.radius_pos).le)
  refine ⟨isInteriorBall_of_notMem_endpoints h2.1 h0_notin_B2 h1_notin_B2, ?_⟩
  calc β ^ 2 * B0.radius = β * (β * B0.radius) := by ring
    _ ≤ β * B1.radius := mul_le_mul_of_nonneg_left h1.2.2 hβ.le
    _ ≤ B2.radius := h2.2.2

/-! ### Stateful Moore-machine Alice strategies -/

/-- State trajectory of a Moore-machine controller `step : S → ClosedBall X → X × S` driven by an
infinite sequence of Bob balls `B : ℕ → ClosedBall X`. -/
def machineState {X S : Type*} (s₀ : S) (step : S → ClosedBall X → X × S)
    (B : ℕ → ClosedBall X) : ℕ → S
  | 0 => s₀
  | n + 1 => (step (machineState s₀ step B n) (B n)).2

@[simp, grind =] theorem machineState_zero {X S : Type*} (s₀ : S)
    (step : S → ClosedBall X → X × S) (B : ℕ → ClosedBall X) :
    machineState s₀ step B 0 = s₀ := by rfl

@[simp, grind =] theorem machineState_succ {X S : Type*} (s₀ : S)
    (step : S → ClosedBall X → X × S) (B : ℕ → ClosedBall X) (n : ℕ) :
    machineState s₀ step B (n + 1) = (step (machineState s₀ step B n) (B n)).2 := by rfl

/-- Finite-prefix state computation for `machineStrategy`. -/
def machinePrefixState {X S : Type*} (s₀ : S) (step : S → ClosedBall X → X × S) :
    (n : ℕ) → (Fin n → ClosedBall X) → S
  | 0, _ => s₀
  | n + 1, B =>
    let s := machinePrefixState s₀ step n (fun i ↦ B i.castSucc)
    (step s (B (Fin.last n))).2

private lemma machinePrefixState_eq_machineState {X S : Type*} (s₀ : S)
    (step : S → ClosedBall X → X × S) (B : ℕ → ClosedBall X) (n : ℕ) :
    machinePrefixState s₀ step n (fun i : Fin n ↦ B i.val) = machineState s₀ step B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (step (machinePrefixState s₀ step n (fun i : Fin n ↦ B i.val)) (B n)).2 = _
    rw [ih, machineState_succ]

/-- Full-history `AliceStrategy X` induced by a stateful center controller
`step : S → ClosedBall X → X × S`, playing maximal legal McMullen radius `β * P.radius` at every
round. -/
def machineStrategy {X S : Type*} (β : ℝ) (s₀ : S) (step : S → ClosedBall X → X × S) :
    AliceStrategy X :=
  fun n B ↦
    let s := machinePrefixState s₀ step n (fun i : Fin n ↦ B i.castSucc)
    ⟨(step s (B (Fin.last n))).1, β * (B (Fin.last n)).radius⟩

theorem machineStrategy_def {X S : Type*} (β : ℝ) (s₀ : S) (step : S → ClosedBall X → X × S) :
    machineStrategy β s₀ step = fun n B ↦
      let s := machinePrefixState s₀ step n (fun i : Fin n ↦ B i.castSucc)
      ⟨(step s (B (Fin.last n))).1, β * (B (Fin.last n)).radius⟩ := by rfl

/-- For every `β > 0`, `machineStrategy β s₀ step` is unconditionally a legal McMullen strategy! -/
theorem isLegalAbsAliceStrategy_machineStrategy {X S : Type*} [MetricSpace X] {β : ℝ} (hβ : 0 < β)
    (s₀ : S) (step : S → ClosedBall X → X × S) :
    IsLegalAbsAliceStrategy β (machineStrategy β s₀ step) := by
  intro n B hpre
  have hpos : IsPosBall (B (Fin.last n)) := by
    cases n with
    | zero => exact hpre.1
    | succ k => exact (hpre.2.2 (Fin.last k)).1
  exact ⟨mul_pos hβ hpos.radius_pos, le_rfl⟩

/-- Simp-normal-form evaluation of `machineStrategy β s₀ step n (fun i ↦ B i.val)`. -/
@[simp] theorem machineStrategy_apply_coe {X S : Type*} (β : ℝ) (s₀ : S)
    (step : S → ClosedBall X → X × S) (B : ℕ → ClosedBall X) (n : ℕ) :
    machineStrategy β s₀ step n (fun i : Fin (n + 1) ↦ B i.val) =
      ⟨(step (machineState s₀ step B n) (B n)).1, β * (B n).radius⟩ := by
  rw [machineStrategy_def]
  dsimp only
  have hst := machinePrefixState_eq_machineState s₀ step B n
  change ClosedBall.mk (step (machinePrefixState s₀ step n (fun i : Fin n ↦ B i.val)) (B n)).1
      (β * (B n).radius) = _
  rw [hst]

/-- Exact formula for `playAlice (machineStrategy β s₀ step) B n` in terms of `machineState`. -/
theorem playAlice_machineStrategy {X S : Type*} (β : ℝ) (s₀ : S)
    (step : S → ClosedBall X → X × S) (B : ℕ → ClosedBall X) (n : ℕ) :
    playAlice (machineStrategy β s₀ step) B n =
      ⟨(step (machineState s₀ step B n) (B n)).1, β * (B n).radius⟩ := by
  simp

/-- On any complete metric space (such as `UnitInterval`), if the radii of Bob's balls in a legal
McMullen play tend to `0` (or even if `⋂ n, (B n).toSet` is merely considered on compact
`UnitInterval`), any decreasing sequence of nonempty closed sets in `UnitInterval` has nonempty
intersection. -/
theorem nonempty_iInter_bob_unitInterval {β : ℝ} {B A : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B A) : (⋂ n, (B n).toSet).Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ (B n).toSet) (fun n ↦ hplay.antitone_bob (Nat.le_succ n))
    (fun n ↦ (hplay.isPosBall_bob n).nonempty_toSet)
    (B 0).isClosed_toSet.isCompact
    (fun n ↦ (B n).isClosed_toSet)

/-- If `(B (t n)).radius → 0` along a subsequence `t : ℕ → ℕ` of a legal McMullen play, then
`diam (B (t n)).toSet ≤ 2 * (B (t n)).radius → 0`, so every `x ∈ ⋂ k, (B k).toSet` satisfies
`dist x (B (t n)).center ≤ (B (t n)).radius`. -/
private lemma dist_mem_iInter_center_le {X : Type*} [MetricSpace X] {B : ℕ → ClosedBall X} {x : X}
    (hx : x ∈ ⋂ k, (B k).toSet) (m : ℕ) : dist x (B m).center ≤ (B m).radius :=
  ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hx m)

/-! ### Thickened interval median halving -/

/-- Closed `(β / 2) * P.radius`-thickening `[ballLeft P - (β/2) r, ballRight P + (β/2) r]` of `P`
in `ℝ`. -/
noncomputable def thickenedInterval (β : ℝ) (P : ClosedBall UnitInterval) : Set ℝ :=
  Set.Icc (ballLeft P - (β / 2) * P.radius) (ballRight P + (β / 2) * P.radius)

theorem thickenedInterval_def (β : ℝ) (P : ClosedBall UnitInterval) :
    thickenedInterval β P =
      Set.Icc (ballLeft P - (β / 2) * P.radius) (ballRight P + (β / 2) * P.radius) := by rfl

/-- Decidable membership filter of a `Finset UnitInterval` against `thickenedInterval β P`. -/
noncomputable def activeTargets (β : ℝ) (P : ClosedBall UnitInterval)
    (F : Finset UnitInterval) : Finset UnitInterval := by
  classical
  exact F.filter (fun z ↦ ballLeft P - (β / 2) * P.radius ≤ (z : ℝ) ∧
    (z : ℝ) ≤ ballRight P + (β / 2) * P.radius)

theorem mem_activeTargets_iff {β : ℝ} {P : ClosedBall UnitInterval} {F : Finset UnitInterval}
    {z : UnitInterval} :
    z ∈ activeTargets β P F ↔ z ∈ F ∧
      ballLeft P - (β / 2) * P.radius ≤ (z : ℝ) ∧
        (z : ℝ) ≤ ballRight P + (β / 2) * P.radius := by
  classical
  simp [activeTargets]

/-- Monotonicity of `activeTargets` across nested interior balls when `0 ≤ β`. -/
theorem activeTargets_subset_of_nested {β : ℝ} (hβ : 0 ≤ β) {P Q : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hQpos : IsPosBall Q) (hsub : Q.toSet ⊆ P.toSet)
    (F : Finset UnitInterval) :
    activeTargets β Q F ⊆ activeTargets β P F := by
  obtain ⟨_, hL, hR, hrad⟩ := hP.of_subset hQpos hsub
  intro z hz
  rw [mem_activeTargets_iff] at hz ⊢
  refine ⟨hz.1, ?_, ?_⟩
  · have : (β / 2) * Q.radius ≤ (β / 2) * P.radius :=
      mul_le_mul_of_nonneg_left hrad (by positivity)
    linarith
  · have : (β / 2) * Q.radius ≤ (β / 2) * P.radius :=
      mul_le_mul_of_nonneg_left hrad (by positivity)
    linarith

/-- Separation guarantee once `activeTargets β P F = ∅`: every `z ∈ F` and every `x ∈ P.toSet`
satisfy `(β / 2) * P.radius < dist x z` whenever `0 < β` and `0 < P.radius`. -/
theorem dist_gt_of_activeTargets_empty {β : ℝ} (hβ : 0 < β) {P : ClosedBall UnitInterval}
    (hPr : 0 < P.radius) {F : Finset UnitInterval} (hemp : activeTargets β P F = ∅)
    {z : UnitInterval} (hz : z ∈ F) {x : UnitInterval} (hx : x ∈ P.toSet) :
    (β / 2) * P.radius < dist x z := by
  have hpos : 0 < (β / 2) * P.radius := by positivity
  obtain ⟨hxL, hxR⟩ := mem_ball_toSet_iff.mp hx
  have hz_not : z ∉ activeTargets β P F := by simp [hemp]
  rw [mem_activeTargets_iff, not_and_or] at hz_not
  rcases hz_not with hnotF | hnotIcc
  · exact absurd hz hnotF
  · rw [not_and_or] at hnotIcc
    rw [dist_unitInterval_eq]
    rcases hnotIcc with hlt | hgt
    · push Not at hlt
      rw [abs_of_nonneg (by linarith)]
      linarith
    · push Not at hgt
      rw [abs_of_nonpos (by linarith), neg_sub]
      linarith

/-- Median element of a nonempty `Finset UnitInterval` (ordered by real coercion), defaulting to
`fallback` when the `Finset` is empty. -/
noncomputable def finsetMedian (fallback : UnitInterval) (S : Finset UnitInterval) :
    UnitInterval :=
  let L := S.sort (· ≤ ·)
  if h : L.length = 0 then fallback
  else L[L.length / 2]'(Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide))

private lemma card_filter_lt_median_le_half (fallback : UnitInterval) (S : Finset UnitInterval) :
    (S.filter (fun z ↦ z < finsetMedian fallback S)).card ≤ S.card / 2 := by
  by_cases hemp : S = ∅
  · subst hemp; simp
  · set L := S.sort (· ≤ ·)
    have hlen_eq : L.length = S.card := Finset.length_sort (· ≤ ·)
    have hpos : 0 < L.length :=
      hlen_eq ▸ Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
    have hne0 : L.length ≠ 0 := hpos.ne'
    let k := L.length / 2
    have hk_lt : k < L.length := Nat.div_lt_self hpos (by decide)
    have hmed : finsetMedian fallback S = L[k]'hk_lt := by
      dsimp only [finsetMedian]
      rw [dite_eq_right hne0]
    have hsort : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    let leftList := L.take k
    have hsub : S.filter (fun z ↦ z < finsetMedian fallback S) ⊆ leftList.toFinset := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hzL : z ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hz.1
      obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hzL
      rw [List.mem_toFinset, List.mem_take_iff_getElem]
      have hi_lt_k : i < k := by
        by_contra hge
        push Not at hge
        have hle : L[k]'hk_lt ≤ L[i]'hi_lt := by
          rcases eq_or_lt_of_le hge with rfl | hlt_i
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hsort k i hk_lt hi_lt hlt_i
        exact not_lt_of_ge hle (hmed ▸ hz.2)
      exact ⟨i, by simpa [Nat.min_eq_left hk_lt.le] using hi_lt_k, rfl⟩
    calc (S.filter (fun z ↦ z < finsetMedian fallback S)).card
        ≤ leftList.toFinset.card := Finset.card_le_card hsub
      _ ≤ leftList.length := List.toFinset_card_le leftList
      _ = k := List.length_take_of_le hk_lt.le
      _ = S.card / 2 := by rw [← hlen_eq]

private lemma card_filter_gt_median_le_half (fallback : UnitInterval) (S : Finset UnitInterval) :
    (S.filter (fun z ↦ finsetMedian fallback S < z)).card ≤ S.card / 2 := by
  by_cases hemp : S = ∅
  · subst hemp; simp
  · set L := S.sort (· ≤ ·)
    have hlen_eq : L.length = S.card := Finset.length_sort (· ≤ ·)
    have hpos : 0 < L.length :=
      hlen_eq ▸ Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
    have hne0 : L.length ≠ 0 := hpos.ne'
    let k := L.length / 2
    have hk_lt : k < L.length := Nat.div_lt_self hpos (by decide)
    have hmed : finsetMedian fallback S = L[k]'hk_lt := by
      dsimp only [finsetMedian]
      rw [dite_eq_right hne0]
    have hsort : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    let rightList := L.drop (k + 1)
    have hsub : S.filter (fun z ↦ finsetMedian fallback S < z) ⊆ rightList.toFinset := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hzL : z ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hz.1
      obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hzL
      rw [List.mem_toFinset]
      have hk_lt_i : k < i := by
        by_contra hle_k
        push Not at hle_k
        have hle : L[i]'hi_lt ≤ L[k]'hk_lt := by
          rcases eq_or_lt_of_le hle_k with rfl | hlt_k
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hsort i k hi_lt hk_lt hlt_k
        exact not_lt_of_ge hle (hmed ▸ hz.2)
      have hi_sub : i - (k + 1) < rightList.length := by
        rw [List.length_drop]; omega
      have hget : rightList[i - (k + 1)]'hi_sub = L[i]'hi_lt := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hget]
      exact List.getElem_mem hi_sub
    calc (S.filter (fun z ↦ finsetMedian fallback S < z)).card
        ≤ rightList.toFinset.card := Finset.card_le_card hsub
      _ ≤ rightList.length := List.toFinset_card_le rightList
      _ = L.length - (k + 1) := List.length_drop
      _ ≤ S.card / 2 := by rw [← hlen_eq]; omega

/-- **Thickened median halving step**: if `P` is an `IsInteriorBall`, `0 < β`, and Alice centers
`A = ⟨finsetMedian P.center (activeTargets β P F), β * P.radius⟩`, then for **every** legal Bob
move `Q` (`IsLegalAbsBobMove β P A Q`), the active target count halves:
`(activeTargets β Q F).card ≤ (activeTargets β P F).card / 2`. -/
theorem card_activeTargets_le_half {β : ℝ} (hβ : 0 < β) {P Q : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (F : Finset UnitInterval)
    (hQ : IsLegalAbsBobMove β P ⟨finsetMedian P.center (activeTargets β P F), β * P.radius⟩ Q) :
    (activeTargets β Q F).card ≤ (activeTargets β P F).card / 2 := by
  have hβP : 0 < β * P.radius := mul_pos hβ hP.1
  set S := activeTargets β P F
  set m := finsetMedian P.center S
  obtain ⟨hQi, _, _, hrad⟩ := hP.of_subset hQ.1 (hQ.2.1.trans Set.sdiff_subset)
  have hsub_S : activeTargets β Q F ⊆ S :=
    activeTargets_subset_of_nested hβ.le hP hQ.1 (hQ.2.1.trans Set.sdiff_subset) F
  have hcenter_not_A : Q.center ∉ (⟨m, β * P.radius⟩ : ClosedBall UnitInterval).toSet :=
    (hQ.2.1 (ClosedBall.center_mem_toSet hQ.1.radius_nonneg)).2
  rw [ClosedBall.mem_toSet_iff, dist_unitInterval_eq, not_le] at hcenter_not_A
  by_cases hside : (Q.center : ℝ) ≤ (m : ℝ)
  · -- `Q` is strictly to the left of `m - β * P.radius`
    have hQR_lt : ballRight Q < (m : ℝ) - β * P.radius := by
      have hQR_mem : hQi.rightUnit ∈ P.toSet \ (⟨m, β * P.radius⟩ : ClosedBall _).toSet :=
        hQ.2.1 hQi.rightUnit_mem
      have hnotR := hQR_mem.2
      rw [ClosedBall.mem_toSet_iff, dist_unitInterval_eq, hQi.coe_rightUnit, not_le] at hnotR
      have hR_le_m : ballRight Q ≤ (m : ℝ) := by
        by_contra hgt; push Not at hgt
        have hm_in_Q : m ∈ Q.toSet :=
          mem_ball_toSet_iff.mpr ⟨by simp only [ballLeft_def]; linarith [hQ.1.radius_pos], hgt.le⟩
        exact (hQ.2.1 hm_in_Q).2 (ClosedBall.center_mem_toSet hβP.le)
      rw [abs_of_nonpos (by linarith)] at hnotR
      linarith
    have hfilt : activeTargets β Q F ⊆ S.filter (fun z ↦ z < m) := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨hsub_S hz, ?_⟩
      have hz_hi := (mem_activeTargets_iff.mp hz).2.2
      have hhalf : (β / 2) * Q.radius ≤ (β / 2) * P.radius :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
      change (z : ℝ) < (m : ℝ)
      linarith
    exact (Finset.card_le_card hfilt).trans (card_filter_lt_median_le_half P.center S)
  · -- `Q` is strictly to the right of `m + β * P.radius`
    push Not at hside
    have hQL_gt : (m : ℝ) + β * P.radius < ballLeft Q := by
      have hQL_mem : hQi.leftUnit ∈ P.toSet \ (⟨m, β * P.radius⟩ : ClosedBall _).toSet :=
        hQ.2.1 hQi.leftUnit_mem
      have hnotL := hQL_mem.2
      rw [ClosedBall.mem_toSet_iff, dist_unitInterval_eq, hQi.coe_leftUnit, not_le] at hnotL
      have hm_le_L : (m : ℝ) ≤ ballLeft Q := by
        by_contra hlt; push Not at hlt
        have hm_in_Q : m ∈ Q.toSet :=
          mem_ball_toSet_iff.mpr ⟨hlt.le, by simp only [ballRight_def]; linarith [hQ.1.radius_pos]⟩
        exact (hQ.2.1 hm_in_Q).2 (ClosedBall.center_mem_toSet hβP.le)
      rw [abs_of_nonneg (by linarith)] at hnotL
      linarith
    have hfilt : activeTargets β Q F ⊆ S.filter (fun z ↦ m < z) := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨hsub_S hz, ?_⟩
      have hz_lo := (mem_activeTargets_iff.mp hz).2.1
      have hhalf : (β / 2) * Q.radius ≤ (β / 2) * P.radius :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
      change (m : ℝ) < (z : ℝ)
      linarith
    exact (Finset.card_le_card hfilt).trans (card_filter_gt_median_le_half P.center S)

/-- Arithmetic bound for repeated halving: if `c (k + 1) ≤ c k / 2` for `0 ≤ k < K` and
`c 0 < 2 ^ K`, then `c K = 0`. -/
theorem eq_zero_of_halving_steps {c : ℕ → ℕ} {K : ℕ}
    (hstep : ∀ k < K, c (k + 1) ≤ c k / 2) (h0 : c 0 < 2 ^ K) : c K = 0 := by
  have hbound : ∀ k ≤ K, c k ≤ c 0 / 2 ^ k := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ j ih =>
      have hj := ih (Nat.le_of_succ_le hk)
      calc c (j + 1) ≤ c j / 2 := hstep j (Nat.lt_of_succ_le hk)
        _ ≤ (c 0 / 2 ^ j) / 2 := Nat.div_le_div_right hj
        _ = c 0 / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  exact Nat.eq_zero_of_le_zero ((hbound K le_rfl).trans (Nat.div_eq_zero_iff.mpr (Or.inr h0)).le)

/-- Single-round shrinking bound in McMullen's game when Alice centers at `P.center`: for an
`IsInteriorBall P` with `0 < β` and any `Q` satisfying
`IsLegalAbsBobMove β P ⟨P.center, β * P.radius⟩ Q`, `Q.radius ≤ ((1 - β) / 2) * P.radius`. -/
theorem radius_le_half_of_center_move {β : ℝ} (hβ0 : 0 < β) {P Q : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hQ : IsLegalAbsBobMove β P ⟨P.center, β * P.radius⟩ Q) :
    Q.radius ≤ ((1 - β) / 2) * P.radius := by
  obtain ⟨hQi, hL, hR, _⟩ := hP.of_subset hQ.1 (hQ.2.1.trans Set.sdiff_subset)
  have hc_not_A : Q.center ∉ (⟨P.center, β * P.radius⟩ : ClosedBall UnitInterval).toSet :=
    (hQ.2.1 (ClosedBall.center_mem_toSet hQ.1.radius_nonneg)).2
  rw [ClosedBall.mem_toSet_iff, dist_unitInterval_eq, not_le] at hc_not_A
  by_cases hside : (Q.center : ℝ) ≤ (P.center : ℝ)
  · have hQR_lt : ballRight Q < (P.center : ℝ) - β * P.radius := by
      have hQR_mem := hQ.2.1 hQi.rightUnit_mem
      have hnotR := hQR_mem.2
      rw [ClosedBall.mem_toSet_iff, dist_unitInterval_eq, hQi.coe_rightUnit, not_le] at hnotR
      have hR_le : ballRight Q ≤ (P.center : ℝ) := by
        by_contra hgt; push Not at hgt
        have hP_in_Q : P.center ∈ Q.toSet :=
          mem_ball_toSet_iff.mpr ⟨by simp only [ballLeft_def]; linarith [hQ.1.radius_pos], hgt.le⟩
        exact (hQ.2.1 hP_in_Q).2 (ClosedBall.center_mem_toSet (mul_pos hβ0 hP.1).le)
      rw [abs_of_nonpos (by linarith)] at hnotR
      linarith
    simp only [ballLeft_def, ballRight_def] at hL hQR_lt
    linarith
  · push Not at hside
    have hQL_gt : (P.center : ℝ) + β * P.radius < ballLeft Q := by
      have hQL_mem := hQ.2.1 hQi.leftUnit_mem
      have hnotL := hQL_mem.2
      rw [ClosedBall.mem_toSet_iff, dist_unitInterval_eq, hQi.coe_leftUnit, not_le] at hnotL
      have hL_ge : (P.center : ℝ) ≤ ballLeft Q := by
        by_contra hlt; push Not at hlt
        have hP_in_Q : P.center ∈ Q.toSet :=
          mem_ball_toSet_iff.mpr ⟨hlt.le, by simp only [ballRight_def]; linarith [hQ.1.radius_pos]⟩
        exact (hQ.2.1 hP_in_Q).2 (ClosedBall.center_mem_toSet (mul_pos hβ0 hP.1).le)
      rw [abs_of_nonneg (by linarith)] at hnotL
      linarith
    simp only [ballLeft_def, ballRight_def] at hR hQL_gt
    linarith

end Papers.arxiv_2512_04236
