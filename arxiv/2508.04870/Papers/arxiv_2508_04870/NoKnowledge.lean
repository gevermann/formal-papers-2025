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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_04870.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The NoKnowledge Model (Section 4, Theorems 8 & 9)

Formalization of Section 4 of Khaled Jawhar and Evangelos Kranakis, *Linear Search for Capturing
an Oblivious Mobile Target in the Sender/Receiver Model* (`arXiv:2508.04870`, `main.tex:666-831`):

- **Section 4.1 — Target Moving Toward the Origin (Theorem 8, `main.tex:669-681`)**:
  - `noKnowledgeTowardWaitingAlg`: the Waiting Algorithm packaged as a genuine causal
    `NoKnowledgeTowardAlgorithm`, achieving exact competitive ratio `1 + 1 / v` for every `v > 0`.
  - `noKnowledgeToward_colocated_before_detection`: any causal `NoKnowledgeTowardAlgorithm`
    capturing all `(d > 0, v > 0)` must keep `S` and `R` co-located prior to detection
    (`preS.pos t = preR.pos t` for all `t ≥ 0`), proved via high-speed (`v = 2`) targets.
  - `noKnowledgeToward_lower_bound`: under the non-Zeno first-step condition
    `HasFirstExcursionOrWaits A.preS` (`main.tex:675`), every causal `NoKnowledgeTowardAlgorithm`
    incurs competitive ratio at least `1 + 1 / v` for every `v > 0`.
- **Section 4.2 — Target Moving Away from the Origin (Algorithm `NoKnowledgeAway S/R`,
  Theorem 9, `main.tex:683-831`)**:
  - Explicit `1`-Lipschitz S/R pre-detection trajectories `noKnowledgeAwayPreS` and
    `noKnowledgeAwayPreR` with `f_k = g_k = 2^k` (`main.tex:811`), exact capture time
    `noKnowledgeAwayCaptureTime`, and trajectory soundness `noKnowledgeAway_captures`.
  - `noKnowledgeAway_poly_bound`: for all `I : AwayInstance` with `1 ≤ I.dist`, the competitive
    ratio satisfies the stronger bound `CR ≤ 1 + 64 * M ^ 5` where `M = max I.dist (1 / (1 - v))`.
  - `noKnowledgeAway_upper_bound`: Theorem 9 (`CR ≤ 1 + 64 * M^(16/3) * log M * (log log M)^(3/2)`
    for `1 ≤ I.dist` and `16 ≤ M`).
  - `noKnowledgeAway_unbounded_small_dist`: boundary witness showing that without a lower bound on
    `I.dist` (`0 < d < 1`, `v = 0`), `M = 1` stays bounded while `CR = 1 + 8 / d` is unbounded.

## Main definitions

- `noKnowledgeTowardWaitingAlg`: causal Waiting Algorithm in the NoKnowledge toward model.
- `noKnowledgeAwayTime`, `noKnowledgeAwayDistS`, `noKnowledgeAwayDistR1`,
  `noKnowledgeAwayMidTime`, `noKnowledgeAwayDistR2`: schedule for `NoKnowledgeAway S/R`.
- `noKnowledgeAwayPreS`, `noKnowledgeAwayPreR`, `noKnowledgeAwayCaptureIter`,
  `noKnowledgeAwayCaptureTime`: genuine `1`-Lipschitz trajectories and exact capture time.

## Main results

- `noKnowledgeToward_waiting_upper_bound`, `noKnowledgeToward_colocated_before_detection`,
  `noKnowledgeToward_lower_bound`: Theorem 8 (upper bound, co-location lemma, and lower bound).
- `noKnowledgeAway_captures`, `noKnowledgeAway_poly_bound`, `noKnowledgeAway_upper_bound`,
  `noKnowledgeAway_unbounded_small_dist`: Algorithm `NoKnowledgeAway S/R` soundness, Theorem 9,
  and small-distance boundary counterexample.
-/

namespace Papers.arxiv_2508_04870

public section

/-! ### Section 4.1: Target Moving Toward the Origin (Theorem 8) -/

private theorem eq_at_of_eq_on_Ico_nk {p q : RobotTrajectory} {t₁ : ℝ} (ht₁ : 0 < t₁)
    (heq : ∀ s, 0 ≤ s → s < t₁ → p.pos s = q.pos s) :
    p.pos t₁ = q.pos t₁ := by
  by_contra hne
  have hpos : 0 < |p.pos t₁ - q.pos t₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ := min (t₁ / 2) (|p.pos t₁ - q.pos t₁| / 3)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hs0 : 0 ≤ t₁ - δ := by have : δ ≤ t₁ / 2 := min_le_left _ _; linarith
  have heq_s : p.pos (t₁ - δ) = q.pos (t₁ - δ) := heq (t₁ - δ) hs0 (by linarith)
  have hp : |p.pos t₁ - p.pos (t₁ - δ)| ≤ δ := by
    have h := p.abs_sub_le t₁ (t₁ - δ)
    rwa [sub_sub_cancel, abs_of_pos hδ_pos] at h
  have hq : |q.pos (t₁ - δ) - q.pos t₁| ≤ δ := by
    have h := q.abs_sub_le (t₁ - δ) t₁
    have hsub : t₁ - δ - t₁ = -δ := by ring
    rwa [hsub, abs_neg, abs_of_pos hδ_pos] at h
  have htri : |p.pos t₁ - q.pos t₁| ≤ 2 * δ := by
    calc |p.pos t₁ - q.pos t₁|
        = |(p.pos t₁ - p.pos (t₁ - δ)) + (q.pos (t₁ - δ) - q.pos t₁)| := by
            rw [heq_s]; ring_nf
      _ ≤ |p.pos t₁ - p.pos (t₁ - δ)| + |q.pos (t₁ - δ) - q.pos t₁| := abs_add_le _ _
      _ ≤ δ + δ := add_le_add hp hq
      _ = 2 * δ := by ring
  have hδ_bound : δ ≤ |p.pos t₁ - q.pos t₁| / 3 := min_le_right _ _
  linarith

/-- The Waiting Algorithm in the NoKnowledge toward model: both robots stay at the origin until
the target arrives at time `I.dist / I.speed`. -/
noncomputable def noKnowledgeTowardWaitingAlg : NoKnowledgeTowardAlgorithm where
  preS := RobotTrajectory.constZero
  preR := RobotTrajectory.constZero
  trajS := fun _ _ ↦ RobotTrajectory.constZero
  trajR := fun _ _ ↦ RobotTrajectory.constZero
  causal := fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩
  captureTime := fun I _ ↦ I.dist / I.speed
  captures := fun I hv ↦ by
    refine ⟨div_nonneg I.dist_pos.le hv.le, ?_, ?_⟩ <;>
    · rw [RobotTrajectory.constZero_pos, targetPosToward_div_speed I hv]

/-- Upper bound of **Theorem 8 (`\label{thm:Target moving toward the origin}`,
`main.tex:669-681`)**: the Waiting Algorithm achieves exact competitive ratio `1 + 1 / I.speed`
for every instance with `0 < I.speed`. -/
theorem noKnowledgeToward_waiting_upper_bound (I : TargetInstance) (hv : 0 < I.speed) :
    competitiveRatio (noKnowledgeTowardWaitingAlg.captureTime I hv) (tOptToward I) =
      1 + 1 / I.speed := by
  rw [competitiveRatio_toward_eq]
  simp only [noKnowledgeTowardWaitingAlg]
  have h1v : (1 + I.speed : ℝ) ≠ 0 := by linarith
  field_simp [I.dist_pos.ne', hv.ne', h1v]
  ring

/-- Non-vacuity witness confirming `noKnowledgeTowardWaitingAlg` satisfies
`HasFirstExcursionOrWaits`. -/
theorem noKnowledgeTowardWaitingAlg_hasFirstExcursionOrWaits :
    HasFirstExcursionOrWaits noKnowledgeTowardWaitingAlg.preS :=
  Or.inl fun _ _ ↦ by simp [noKnowledgeTowardWaitingAlg, RobotTrajectory.constZero_pos]

private theorem noKnowledgeToward_not_lt (A : NoKnowledgeTowardAlgorithm) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hlt : A.preS.pos t₀ < A.preR.pos t₀) : False := by
  have hR_le : |A.preR.pos t₀| ≤ t₀ := A.preR.abs_pos_le ht₀.le
  have hR_ge : -t₀ ≤ A.preR.pos t₀ := (abs_le.mp hR_le).1
  let d : ℝ := A.preR.pos t₀ + 2 * t₀
  have hd : 0 < d := by simp only [d]; linarith
  let I : TargetInstance := ⟨.right, d, 2, hd, by norm_num⟩
  have hv : 0 < I.speed := by simp only [I]; norm_num
  have hno_lt : ∀ s, 0 ≤ s → s < t₀ →
      A.preS.pos s ≠ targetPosToward I s ∧ A.preR.pos s ≠ targetPosToward I s := by
    intro s hs hslt
    have hRlip := A.preR.abs_sub_le t₀ s
    rw [abs_of_nonneg (sub_nonneg.mpr hslt.le)] at hRlip
    have hSlip := A.preS.abs_sub_le t₀ s
    rw [abs_of_nonneg (sub_nonneg.mpr hslt.le)] at hSlip
    have hRdiff : -(t₀ - s) ≤ A.preR.pos t₀ - A.preR.pos s := (abs_le.mp hRlip).1
    have hSdiff : -(t₀ - s) ≤ A.preS.pos t₀ - A.preS.pos s := (abs_le.mp hSlip).1
    have hR_lo : A.preR.pos s < targetPosToward I s := by
      rw [targetPosToward_right I rfl]; simp only [I, d]; linarith
    have hS_lo : A.preS.pos s < targetPosToward I s := by
      rw [targetPosToward_right I rfl]; simp only [I, d]; linarith
    exact ⟨ne_of_lt hS_lo, ne_of_lt hR_lo⟩
  set T := A.captureTime I hv
  have hcap := A.captures I hv
  have hT_ge : t₀ ≤ T := by
    by_contra hTlt
    push Not at hTlt
    have hc := A.causal I hv T hcap.1 fun s hs hle ↦ hno_lt s hs (lt_of_le_of_lt hle hTlt)
    exact (hno_lt T hcap.1 hTlt).1 (hc.1.symm.trans hcap.2.1)
  have hS_eq : (A.trajS I hv).pos t₀ = A.preS.pos t₀ :=
    eq_at_of_eq_on_Ico_nk ht₀ fun s hs hlt' ↦
      (A.causal I hv s hs fun u hu hle ↦ hno_lt u hu (lt_of_le_of_lt hle hlt')).1
  have hR_eq : (A.trajR I hv).pos t₀ = A.preR.pos t₀ :=
    eq_at_of_eq_on_Ico_nk ht₀ fun s hs hlt' ↦
      (A.causal I hv s hs fun u hu hle ↦ hno_lt u hu (lt_of_le_of_lt hle hlt')).2
  rcases eq_or_lt_of_le hT_ge with hEq | hTgt
  · have hmeetS : A.preS.pos t₀ = targetPosToward I t₀ := by
      rw [← hS_eq, hEq]; exact hcap.2.1
    have htar : targetPosToward I t₀ = A.preR.pos t₀ := by
      rw [targetPosToward_right I rfl]; simp only [I, d]; ring
    linarith
  · have hlip := (A.trajR I hv).abs_sub_le T t₀
    rw [abs_of_nonneg (sub_nonneg.mpr hTgt.le)] at hlip
    have hlow : (A.trajR I hv).pos t₀ - (A.trajR I hv).pos T ≤ T - t₀ := by
      have := (abs_le.mp hlip).1; linarith
    rw [hR_eq, hcap.2.2, targetPosToward_right I rfl] at hlow
    simp only [I, d] at hlow
    linarith

private theorem noKnowledgeToward_not_gt (A : NoKnowledgeTowardAlgorithm) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hgt : A.preR.pos t₀ < A.preS.pos t₀) : False := by
  have hS_le : |A.preS.pos t₀| ≤ t₀ := A.preS.abs_pos_le ht₀.le
  have hS_ge : -t₀ ≤ A.preS.pos t₀ := (abs_le.mp hS_le).1
  let d : ℝ := A.preS.pos t₀ + 2 * t₀
  have hd : 0 < d := by simp only [d]; linarith
  let I : TargetInstance := ⟨.right, d, 2, hd, by norm_num⟩
  have hv : 0 < I.speed := by simp only [I]; norm_num
  have hno_lt : ∀ s, 0 ≤ s → s < t₀ →
      A.preS.pos s ≠ targetPosToward I s ∧ A.preR.pos s ≠ targetPosToward I s := by
    intro s hs hslt
    have hRlip := A.preR.abs_sub_le t₀ s
    rw [abs_of_nonneg (sub_nonneg.mpr hslt.le)] at hRlip
    have hSlip := A.preS.abs_sub_le t₀ s
    rw [abs_of_nonneg (sub_nonneg.mpr hslt.le)] at hSlip
    have hRdiff : -(t₀ - s) ≤ A.preR.pos t₀ - A.preR.pos s := (abs_le.mp hRlip).1
    have hSdiff : -(t₀ - s) ≤ A.preS.pos t₀ - A.preS.pos s := (abs_le.mp hSlip).1
    have hS_lo : A.preS.pos s < targetPosToward I s := by
      rw [targetPosToward_right I rfl]; simp only [I, d]; linarith
    have hR_lo : A.preR.pos s < targetPosToward I s := by
      rw [targetPosToward_right I rfl]; simp only [I, d]; linarith
    exact ⟨ne_of_lt hS_lo, ne_of_lt hR_lo⟩
  set T := A.captureTime I hv
  have hcap := A.captures I hv
  have hT_ge : t₀ ≤ T := by
    by_contra hTlt
    push Not at hTlt
    have hc := A.causal I hv T hcap.1 fun s hs hle ↦ hno_lt s hs (lt_of_le_of_lt hle hTlt)
    exact (hno_lt T hcap.1 hTlt).2 (hc.2.symm.trans hcap.2.2)
  have hS_eq : (A.trajS I hv).pos t₀ = A.preS.pos t₀ :=
    eq_at_of_eq_on_Ico_nk ht₀ fun s hs hlt' ↦
      (A.causal I hv s hs fun u hu hle ↦ hno_lt u hu (lt_of_le_of_lt hle hlt')).1
  have hR_eq : (A.trajR I hv).pos t₀ = A.preR.pos t₀ :=
    eq_at_of_eq_on_Ico_nk ht₀ fun s hs hlt' ↦
      (A.causal I hv s hs fun u hu hle ↦ hno_lt u hu (lt_of_le_of_lt hle hlt')).2
  rcases eq_or_lt_of_le hT_ge with hEq | hTgt
  · have hmeetR : A.preR.pos t₀ = targetPosToward I t₀ := by
      rw [← hR_eq, hEq]; exact hcap.2.2
    have htar : targetPosToward I t₀ = A.preS.pos t₀ := by
      rw [targetPosToward_right I rfl]; simp only [I, d]; ring
    linarith
  · have hlip := (A.trajS I hv).abs_sub_le T t₀
    rw [abs_of_nonneg (sub_nonneg.mpr hTgt.le)] at hlip
    have hlow : (A.trajS I hv).pos t₀ - (A.trajS I hv).pos T ≤ T - t₀ := by
      have := (abs_le.mp hlip).1; linarith
    rw [hS_eq, hcap.2.1, targetPosToward_right I rfl] at hlow
    simp only [I, d] at hlow
    linarith

/-- **Co-location lemma**: in the NoKnowledge toward model, any causal two-robot algorithm that
captures every target with `v > 0` must keep `S` and `R` co-located prior to target detection
(`A.preS.pos t = A.preR.pos t` for all `t ≥ 0`). If the robots ever separated, a fast (`v = 2`)
target reaching the leading robot first could never be caught again by that robot before it meets
the trailing robot. -/
theorem noKnowledgeToward_colocated_before_detection (A : NoKnowledgeTowardAlgorithm)
    {t : ℝ} (ht : 0 ≤ t) : A.preS.pos t = A.preR.pos t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [A.preS.start_zero, A.preR.start_zero]
  · rcases lt_trichotomy (A.preS.pos t) (A.preR.pos t) with hlt | heq | hgt
    · exact False.elim (noKnowledgeToward_not_lt A htpos hlt)
    · exact heq
    · exact False.elim (noKnowledgeToward_not_gt A htpos hgt)

/-- **Theorem 8 (`\label{thm:Target moving toward the origin}`, `main.tex:669-681`)**:
For every causal `NoKnowledgeTowardAlgorithm` satisfying the non-Zeno first-step condition
`HasFirstExcursionOrWaits A.preS` (`main.tex:675`) and every target speed `v > 0`, there exists
an instance `I` with `I.speed = v` on which `A` incurs competitive ratio at least `1 + 1 / v`. -/
theorem noKnowledgeToward_lower_bound (A : NoKnowledgeTowardAlgorithm)
    (hstep : HasFirstExcursionOrWaits A.preS) {v : ℝ} (hv : 0 < v) :
    ∃ (I : TargetInstance) (hI : 0 < I.speed), I.speed = v ∧
      1 + 1 / v ≤ competitiveRatio (A.captureTime I hI) (tOptToward I) := by
  have h1v : 0 < 1 + v := by linarith
  rcases hstep with hwait | ⟨t₁, ht₁, hpos | hneg⟩
  · -- Case 1: `A` waits at the origin forever (`CR ≥ 1 + 1 / v`).
    let I : TargetInstance := ⟨.right, v, v, hv, hv.le⟩
    refine ⟨I, hv, rfl, ?_⟩
    set T := A.captureTime I hv
    have hcap := A.captures I hv
    have hno_lt : ∀ s, 0 ≤ s → s < 1 →
        A.preS.pos s ≠ targetPosToward I s ∧ A.preR.pos s ≠ targetPosToward I s := by
      intro s hs hslt
      have hS0 : A.preS.pos s = 0 := hwait s hs
      have hR0 : A.preR.pos s = 0 :=
        (noKnowledgeToward_colocated_before_detection A hs).symm.trans hS0
      have htar : 0 < targetPosToward I s := by
        rw [targetPosToward_right I rfl]; simp only [I]; nlinarith
      exact ⟨by linarith, by linarith⟩
    have hT_ge : 1 ≤ T := by
      by_contra hlt
      push Not at hlt
      have hc := A.causal I hv T hcap.1 fun s hs hle ↦ hno_lt s hs (lt_of_le_of_lt hle hlt)
      exact (hno_lt T hcap.1 hlt).1 (hc.1.symm.trans hcap.2.1)
    rw [le_competitiveRatio_toward_iff]
    simp only [I]
    have hEq : (1 + 1 / v) * v = 1 + v := by field_simp [hv.ne']; ring
    nlinarith
  · -- Case 2a: First excursion goes right (`0 < preS(t₁)` and `preS ≥ 0` on `[0, t₁]`).
    obtain ⟨hx_pos, hge0⟩ := hpos
    let d : ℝ := v * t₁
    have hd : 0 < d := mul_pos hv ht₁
    let I : TargetInstance := ⟨.left, d, v, hd, hv.le⟩
    refine ⟨I, hv, rfl, ?_⟩
    set T := A.captureTime I hv
    have hcap := A.captures I hv
    have hno_lt : ∀ s, 0 ≤ s → s < t₁ →
        A.preS.pos s ≠ targetPosToward I s ∧ A.preR.pos s ≠ targetPosToward I s := by
      intro s hs hslt
      have hS0 : 0 ≤ A.preS.pos s := hge0 s hs hslt.le
      have hR0 : 0 ≤ A.preR.pos s := by
        rwa [← noKnowledgeToward_colocated_before_detection A hs]
      have htar : targetPosToward I s < 0 := by
        rw [targetPosToward_left I rfl]; simp only [I, d]; nlinarith
      exact ⟨by linarith, by linarith⟩
    have hT_ge : t₁ ≤ T := by
      by_contra hlt
      push Not at hlt
      have hc := A.causal I hv T hcap.1 fun s hs hle ↦ hno_lt s hs (lt_of_le_of_lt hle hlt)
      exact (hno_lt T hcap.1 hlt).1 (hc.1.symm.trans hcap.2.1)
    have hS_t₁ : (A.trajS I hv).pos t₁ = A.preS.pos t₁ :=
      eq_at_of_eq_on_Ico_nk ht₁ fun s hs hlt' ↦
        (A.causal I hv s hs fun u hu hle ↦ hno_lt u hu (lt_of_le_of_lt hle hlt')).1
    have hlip := (A.trajS I hv).abs_sub_le T t₁
    rw [abs_of_nonneg (sub_nonneg.mpr hT_ge)] at hlip
    have hlow : (A.trajS I hv).pos t₁ - (A.trajS I hv).pos T ≤ T - t₁ := by
      have := (abs_le.mp hlip).1; linarith
    rw [hS_t₁, hcap.2.1] at hlow
    have htar_T : targetPosToward I T = v * (T - t₁) := by
      rw [targetPosToward_left I rfl]; simp only [I, d]; ring
    rw [le_competitiveRatio_toward_iff]
    simp only [I, d]
    have hEq : (1 + 1 / v) * (v * t₁) = t₁ * (1 + v) := by field_simp [hv.ne']; ring
    nlinarith
  · -- Case 2b: First excursion goes left (`preS(t₁) < 0` and `preS ≤ 0` on `[0, t₁]`).
    obtain ⟨hx_neg, hle0⟩ := hneg
    let d : ℝ := v * t₁
    have hd : 0 < d := mul_pos hv ht₁
    let I : TargetInstance := ⟨.right, d, v, hd, hv.le⟩
    refine ⟨I, hv, rfl, ?_⟩
    set T := A.captureTime I hv
    have hcap := A.captures I hv
    have hno_lt : ∀ s, 0 ≤ s → s < t₁ →
        A.preS.pos s ≠ targetPosToward I s ∧ A.preR.pos s ≠ targetPosToward I s := by
      intro s hs hslt
      have hS0 : A.preS.pos s ≤ 0 := hle0 s hs hslt.le
      have hR0 : A.preR.pos s ≤ 0 := by
        rwa [← noKnowledgeToward_colocated_before_detection A hs]
      have htar : 0 < targetPosToward I s := by
        rw [targetPosToward_right I rfl]; simp only [I, d]; nlinarith
      exact ⟨by linarith, by linarith⟩
    have hT_ge : t₁ ≤ T := by
      by_contra hlt
      push Not at hlt
      have hc := A.causal I hv T hcap.1 fun s hs hle ↦ hno_lt s hs (lt_of_le_of_lt hle hlt)
      exact (hno_lt T hcap.1 hlt).1 (hc.1.symm.trans hcap.2.1)
    have hS_t₁ : (A.trajS I hv).pos t₁ = A.preS.pos t₁ :=
      eq_at_of_eq_on_Ico_nk ht₁ fun s hs hlt' ↦
        (A.causal I hv s hs fun u hu hle ↦ hno_lt u hu (lt_of_le_of_lt hle hlt')).1
    have hlip := (A.trajS I hv).abs_sub_le T t₁
    rw [abs_of_nonneg (sub_nonneg.mpr hT_ge)] at hlip
    have hhi : (A.trajS I hv).pos T - (A.trajS I hv).pos t₁ ≤ T - t₁ := (abs_le.mp hlip).2
    rw [hS_t₁, hcap.2.1] at hhi
    have htar_T : targetPosToward I T = -v * (T - t₁) := by
      rw [targetPosToward_right I rfl]; simp only [I, d]; ring
    rw [le_competitiveRatio_toward_iff]
    simp only [I, d]
    have hEq : (1 + 1 / v) * (v * t₁) = t₁ * (1 + v) := by field_simp [hv.ne']; ring
    nlinarith

/-! ### Section 4.2: Algorithm `NoKnowledgeAway S/R` and Theorem 9 -/

/-- Parameter scale `p_k = 2^(2^k)` used for both speed guesses `v_k = 1 - 1 / p_k` and
distance guesses `d_k = p_k` in `NoKnowledgeAway S/R` (`main.tex:811`). -/
@[expose] def nkScale (k : ℕ) : ℝ := (2 : ℝ) ^ (2 ^ k)

/-- Speed guess `v_k = 1 - 2^(-2^k)` in `NoKnowledgeAway S/R`. -/
@[expose] noncomputable def nkGuessSpeed (k : ℕ) : ℝ := 1 - 1 / nkScale k

/-- Elapsed time `T_m` before iteration `m` of `NoKnowledgeAway S/R` (`main.tex:692-748`). -/
@[expose] def noKnowledgeAwayTime : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    let T := noKnowledgeAwayTime m
    let p := nkScale (2 * m + 1)
    let D1 := p ^ 2 + (p - 1) * T
    let Tmid := T + 2 * D1
    let D2 := p ^ 2 + (p - 1) * Tmid
    Tmid + 2 * D2

/-- Left excursion length `D_S(m) = (d_{2m} + v_{2m} T_m) / (1 - v_{2m})` of `S` in Phase 1
of iteration `m`. -/
@[expose] def noKnowledgeAwayDistS (m : ℕ) : ℝ :=
  (nkScale (2 * m)) ^ 2 + (nkScale (2 * m) - 1) * noKnowledgeAwayTime m

/-- Right excursion length `D_1(m) = (d_{2m+1} + v_{2m+1} T_m) / (1 - v_{2m+1})` of `R` in
Phase 1 of iteration `m`. -/
@[expose] def noKnowledgeAwayDistR1 (m : ℕ) : ℝ :=
  (nkScale (2 * m + 1)) ^ 2 + (nkScale (2 * m + 1) - 1) * noKnowledgeAwayTime m

/-- Time `T_mid(m) = T_m + 2 D_1(m)` when `S` and `R` cross the origin together into Phase 2
of iteration `m`. -/
@[expose] def noKnowledgeAwayMidTime (m : ℕ) : ℝ :=
  noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistR1 m

/-- Left confirmation excursion length `D_2(m)` in Phase 2 of iteration `m`. -/
@[expose] def noKnowledgeAwayDistR2 (m : ℕ) : ℝ :=
  (nkScale (2 * m + 1)) ^ 2 + (nkScale (2 * m + 1) - 1) * noKnowledgeAwayMidTime m

theorem noKnowledgeAwayTime_succ (m : ℕ) :
    noKnowledgeAwayTime (m + 1) = noKnowledgeAwayMidTime m + 2 * noKnowledgeAwayDistR2 m := rfl

private theorem nkScale_ge_two (k : ℕ) : (2 : ℝ) ≤ nkScale k := by
  unfold nkScale
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two h1)

private theorem nkScale_succ (k : ℕ) : nkScale (k + 1) = (nkScale k) ^ 2 := by
  unfold nkScale
  rw [← pow_mul]
  congr 1

private theorem nkScale_strictMono : StrictMono nkScale := by
  intro i j hij
  unfold nkScale
  exact pow_lt_pow_right₀ one_lt_two (Nat.pow_lt_pow_right one_lt_two hij)

theorem noKnowledgeAwayTime_nonneg (m : ℕ) : 0 ≤ noKnowledgeAwayTime m := by
  induction m with
  | zero => simp [noKnowledgeAwayTime]
  | succ m ih =>
    rw [noKnowledgeAwayTime_succ]
    have hp := nkScale_ge_two (2 * m + 1)
    have hD1 : 0 ≤ noKnowledgeAwayDistR1 m := by unfold noKnowledgeAwayDistR1; nlinarith
    have hmid : 0 ≤ noKnowledgeAwayMidTime m := by unfold noKnowledgeAwayMidTime; linarith
    have hD2 : 0 ≤ noKnowledgeAwayDistR2 m := by unfold noKnowledgeAwayDistR2; nlinarith
    linarith

theorem noKnowledgeAwayDistS_pos (m : ℕ) : 0 < noKnowledgeAwayDistS m := by
  unfold noKnowledgeAwayDistS
  have hp := nkScale_ge_two (2 * m)
  have hT := noKnowledgeAwayTime_nonneg m
  nlinarith

theorem noKnowledgeAwayDistS_lt_R1 (m : ℕ) : noKnowledgeAwayDistS m < noKnowledgeAwayDistR1 m := by
  unfold noKnowledgeAwayDistS noKnowledgeAwayDistR1
  have hlt : nkScale (2 * m) < nkScale (2 * m + 1) := nkScale_strictMono (Nat.lt_succ_self (2 * m))
  have hp := nkScale_ge_two (2 * m)
  have hT := noKnowledgeAwayTime_nonneg m
  nlinarith

theorem noKnowledgeAwayDistR2_pos (m : ℕ) : 0 < noKnowledgeAwayDistR2 m := by
  have hp := nkScale_ge_two (2 * m + 1)
  have hT := noKnowledgeAwayTime_nonneg m
  have hD1 : 0 ≤ noKnowledgeAwayDistR1 m := by unfold noKnowledgeAwayDistR1; nlinarith
  have hmid : 0 ≤ noKnowledgeAwayMidTime m := by unfold noKnowledgeAwayMidTime; linarith
  unfold noKnowledgeAwayDistR2
  nlinarith

private theorem noKnowledgeAwayTime_ge_nat (m : ℕ) : (m : ℝ) ≤ noKnowledgeAwayTime m := by
  induction m with
  | zero => simp [noKnowledgeAwayTime]
  | succ m ih =>
    rw [noKnowledgeAwayTime_succ]
    have hp := nkScale_ge_two (2 * m + 1)
    have hT := noKnowledgeAwayTime_nonneg m
    have hD1 : 1 ≤ noKnowledgeAwayDistR1 m := by unfold noKnowledgeAwayDistR1; nlinarith
    have hmid : noKnowledgeAwayTime m + 2 ≤ noKnowledgeAwayMidTime m := by
      unfold noKnowledgeAwayMidTime; linarith
    have hD2 := noKnowledgeAwayDistR2_pos m
    push_cast
    linarith

/-- Breakpoint times for `S` in `NoKnowledgeAway S/R` (4 linear segments per iteration). -/
@[expose] def noKnowledgeAwayTimeS (k : ℕ) : ℝ :=
  let m := k / 4
  match k % 4 with
  | 0 => noKnowledgeAwayTime m
  | 1 => noKnowledgeAwayTime m + noKnowledgeAwayDistS m
  | 2 => noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m + noKnowledgeAwayDistS m
  | _ => noKnowledgeAwayMidTime m + noKnowledgeAwayDistR2 m

/-- Breakpoint times for `R` in `NoKnowledgeAway S/R` (3 linear segments per iteration). -/
@[expose] def noKnowledgeAwayTimeR (k : ℕ) : ℝ :=
  let m := k / 3
  match k % 3 with
  | 0 => noKnowledgeAwayTime m
  | 1 => noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m
  | _ => noKnowledgeAwayMidTime m + noKnowledgeAwayDistR2 m

private theorem noKnowledgeAwayTimeS_strictMono : StrictMono noKnowledgeAwayTimeS := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hDS := noKnowledgeAwayDistS_pos (k / 4)
  have hSR := noKnowledgeAwayDistS_lt_R1 (k / 4)
  have hD2 := noKnowledgeAwayDistR2_pos (k / 4)
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h1 : (k + 1) / 4 = k / 4 := by omega
    have h2 : (k + 1) % 4 = 1 := by omega
    simp only [noKnowledgeAwayTimeS, h, h1, h2]; linarith
  · have h1 : (k + 1) / 4 = k / 4 := by omega
    have h2 : (k + 1) % 4 = 2 := by omega
    simp only [noKnowledgeAwayTimeS, h, h1, h2]; linarith
  · have h1 : (k + 1) / 4 = k / 4 := by omega
    have h2 : (k + 1) % 4 = 3 := by omega
    simp only [noKnowledgeAwayTimeS, h, h1, h2, noKnowledgeAwayMidTime]; linarith
  · have h1 : (k + 1) / 4 = k / 4 + 1 := by omega
    have h2 : (k + 1) % 4 = 0 := by omega
    simp only [noKnowledgeAwayTimeS, h, h1, h2, noKnowledgeAwayTime_succ]; linarith

private theorem noKnowledgeAwayTimeR_strictMono : StrictMono noKnowledgeAwayTimeR := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hDR1 : 0 < noKnowledgeAwayDistR1 (k / 3) :=
    lt_trans (noKnowledgeAwayDistS_pos (k / 3)) (noKnowledgeAwayDistS_lt_R1 (k / 3))
  have hD2 := noKnowledgeAwayDistR2_pos (k / 3)
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have h1 : (k + 1) / 3 = k / 3 := by omega
    have h2 : (k + 1) % 3 = 1 := by omega
    simp only [noKnowledgeAwayTimeR, h, h1, h2]; linarith
  · have h1 : (k + 1) / 3 = k / 3 := by omega
    have h2 : (k + 1) % 3 = 2 := by omega
    simp only [noKnowledgeAwayTimeR, h, h1, h2, noKnowledgeAwayMidTime]; linarith
  · have h1 : (k + 1) / 3 = k / 3 + 1 := by omega
    have h2 : (k + 1) % 3 = 0 := by omega
    simp only [noKnowledgeAwayTimeR, h, h1, h2, noKnowledgeAwayTime_succ]; linarith

private theorem noKnowledgeAwayTimeS_unb (t : ℝ) : ∃ k, t ≤ noKnowledgeAwayTimeS k := by
  obtain ⟨m, hm⟩ := exists_nat_gt t
  refine ⟨4 * m, ?_⟩
  simp only [noKnowledgeAwayTimeS, show 4 * m / 4 = m by omega, show 4 * m % 4 = 0 by omega]
  linarith [noKnowledgeAwayTime_ge_nat m]

private theorem noKnowledgeAwayTimeR_unb (t : ℝ) : ∃ k, t ≤ noKnowledgeAwayTimeR k := by
  obtain ⟨m, hm⟩ := exists_nat_gt t
  refine ⟨3 * m, ?_⟩
  simp only [noKnowledgeAwayTimeR, show 3 * m / 3 = m by omega, show 3 * m % 3 = 0 by omega]
  linarith [noKnowledgeAwayTime_ge_nat m]

private theorem find_eq_succ_nk {τ : ℕ → ℝ} {t : ℝ} (hsm : StrictMono τ)
    (hunb : ∃ k, t ≤ τ k) {n : ℕ} (hlo : τ n < t) (hhi : t ≤ τ (n + 1)) :
    Nat.find hunb = n + 1 := by
  apply le_antisymm
  · exact Nat.find_min' hunb hhi
  · by_contra hlt
    push Not at hlt
    have hle : Nat.find hunb ≤ n := Nat.lt_succ_iff.mp hlt
    have hspec := Nat.find_spec hunb
    have hmon := hsm.monotone hle
    linarith

/-- Raw pre-detection position function of `S` in `NoKnowledgeAway S/R`. -/
noncomputable def noKnowledgeAwayPreSPos (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let n := Nat.find (noKnowledgeAwayTimeS_unb t) - 1
    let m := n / 4
    match n % 4 with
    | 0 => -(t - noKnowledgeAwayTime m)
    | 1 => t - (noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m)
    | 2 => noKnowledgeAwayMidTime m - t
    | _ => t - noKnowledgeAwayTime (m + 1)

/-- Raw pre-detection position function of `R` in `NoKnowledgeAway S/R`. -/
noncomputable def noKnowledgeAwayPreRPos (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let n := Nat.find (noKnowledgeAwayTimeR_unb t) - 1
    let m := n / 3
    match n % 3 with
    | 0 => t - noKnowledgeAwayTime m
    | 1 => noKnowledgeAwayMidTime m - t
    | _ => t - noKnowledgeAwayTime (m + 1)

private theorem noKnowledgeAwayPreSPos_seg0 (m : ℕ) {t : ℝ}
    (hlo : noKnowledgeAwayTime m ≤ t)
    (hhi : t ≤ noKnowledgeAwayTime m + noKnowledgeAwayDistS m) :
    noKnowledgeAwayPreSPos t = -(t - noKnowledgeAwayTime m) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · cases m with
    | zero => simp [noKnowledgeAwayPreSPos, noKnowledgeAwayTime]
    | succ m =>
      have hpos : 0 < noKnowledgeAwayTime (m + 1) := by
        have h0 := noKnowledgeAwayTimeS_strictMono (show 0 < 4 * (m + 1) by omega)
        simp only [noKnowledgeAwayTimeS, Nat.zero_div, Nat.zero_mod, noKnowledgeAwayTime,
          show 4 * (m + 1) / 4 = m + 1 by omega, show 4 * (m + 1) % 4 = 0 by omega] at h0
        exact h0
      unfold noKnowledgeAwayPreSPos
      simp only [not_le.mpr hpos, ↓reduceIte]
      have hfind : Nat.find (noKnowledgeAwayTimeS_unb (noKnowledgeAwayTime (m + 1))) =
          (4 * m + 3) + 1 := by
        apply find_eq_succ_nk noKnowledgeAwayTimeS_strictMono
        · have hlt' := noKnowledgeAwayTimeS_strictMono (show 4 * m + 3 < 4 * (m + 1) by omega)
          simp only [noKnowledgeAwayTimeS, show 4 * (m + 1) / 4 = m + 1 by omega,
            show 4 * (m + 1) % 4 = 0 by omega] at hlt'
          exact hlt'
        · simp only [noKnowledgeAwayTimeS, show (4 * m + 3 + 1) / 4 = m + 1 by omega,
            show (4 * m + 3 + 1) % 4 = 0 by omega, le_rfl]
      rw [hfind]
      simp only [add_tsub_cancel_right, show (4 * m + 3) / 4 = m by omega,
        show (4 * m + 3) % 4 = 3 by omega, sub_self, neg_zero]
  · have hpos : 0 < t := lt_of_le_of_lt (noKnowledgeAwayTime_nonneg m) hlt
    unfold noKnowledgeAwayPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noKnowledgeAwayTimeS_unb t) = 4 * m + 1 := by
      apply find_eq_succ_nk noKnowledgeAwayTimeS_strictMono
      · simp only [noKnowledgeAwayTimeS, show 4 * m / 4 = m by omega, show 4 * m % 4 = 0 by omega]
        exact hlt
      · simp only [noKnowledgeAwayTimeS, show (4 * m + 1) / 4 = m by omega,
          show (4 * m + 1) % 4 = 1 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show 4 * m / 4 = m by omega, show 4 * m % 4 = 0 by omega]

private theorem noKnowledgeAwayPreSPos_seg1 (m : ℕ) {t : ℝ}
    (hlo : noKnowledgeAwayTime m + noKnowledgeAwayDistS m ≤ t)
    (hhi : t ≤ noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m + noKnowledgeAwayDistS m) :
    noKnowledgeAwayPreSPos t = t - (noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noKnowledgeAwayPreSPos_seg0 m (by linarith [noKnowledgeAwayDistS_pos m]) le_rfl]
    ring
  · have hpos : 0 < t := by
      linarith [noKnowledgeAwayTime_nonneg m, noKnowledgeAwayDistS_pos m]
    unfold noKnowledgeAwayPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noKnowledgeAwayTimeS_unb t) = (4 * m + 1) + 1 := by
      apply find_eq_succ_nk noKnowledgeAwayTimeS_strictMono
      · simp only [noKnowledgeAwayTimeS, show (4 * m + 1) / 4 = m by omega,
          show (4 * m + 1) % 4 = 1 by omega]
        exact hlt
      · simp only [noKnowledgeAwayTimeS, show (4 * m + 1 + 1) / 4 = m by omega,
          show (4 * m + 1 + 1) % 4 = 2 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (4 * m + 1) / 4 = m by omega,
      show (4 * m + 1) % 4 = 1 by omega]

private theorem noKnowledgeAwayPreSPos_seg2 (m : ℕ) {t : ℝ}
    (hlo : noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m + noKnowledgeAwayDistS m ≤ t)
    (hhi : t ≤ noKnowledgeAwayMidTime m + noKnowledgeAwayDistR2 m) :
    noKnowledgeAwayPreSPos t = noKnowledgeAwayMidTime m - t := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noKnowledgeAwayPreSPos_seg1 m
      (by linarith [noKnowledgeAwayDistS_pos m, noKnowledgeAwayDistS_lt_R1 m]) le_rfl]
    unfold noKnowledgeAwayMidTime; ring
  · have hpos : 0 < t := by
      linarith [noKnowledgeAwayTime_nonneg m, noKnowledgeAwayDistS_pos m,
        noKnowledgeAwayDistS_lt_R1 m]
    unfold noKnowledgeAwayPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noKnowledgeAwayTimeS_unb t) = (4 * m + 2) + 1 := by
      apply find_eq_succ_nk noKnowledgeAwayTimeS_strictMono
      · simp only [noKnowledgeAwayTimeS, show (4 * m + 2) / 4 = m by omega,
          show (4 * m + 2) % 4 = 2 by omega]
        exact hlt
      · simp only [noKnowledgeAwayTimeS, show (4 * m + 2 + 1) / 4 = m by omega,
          show (4 * m + 2 + 1) % 4 = 3 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (4 * m + 2) / 4 = m by omega,
      show (4 * m + 2) % 4 = 2 by omega]

private theorem noKnowledgeAwayPreSPos_seg3 (m : ℕ) {t : ℝ}
    (hlo : noKnowledgeAwayMidTime m + noKnowledgeAwayDistR2 m ≤ t)
    (hhi : t ≤ noKnowledgeAwayTime (m + 1)) :
    noKnowledgeAwayPreSPos t = t - noKnowledgeAwayTime (m + 1) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noKnowledgeAwayPreSPos_seg2 m (by
      unfold noKnowledgeAwayMidTime
      linarith [noKnowledgeAwayDistS_lt_R1 m, noKnowledgeAwayDistR2_pos m]) le_rfl]
    rw [noKnowledgeAwayTime_succ]; ring
  · have hpos : 0 < t := by
      unfold noKnowledgeAwayMidTime at hlt
      linarith [noKnowledgeAwayTime_nonneg m, noKnowledgeAwayDistS_pos m,
        noKnowledgeAwayDistS_lt_R1 m, noKnowledgeAwayDistR2_pos m]
    unfold noKnowledgeAwayPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noKnowledgeAwayTimeS_unb t) = (4 * m + 3) + 1 := by
      apply find_eq_succ_nk noKnowledgeAwayTimeS_strictMono
      · simp only [noKnowledgeAwayTimeS, show (4 * m + 3) / 4 = m by omega,
          show (4 * m + 3) % 4 = 3 by omega]
        exact hlt
      · simp only [noKnowledgeAwayTimeS, show (4 * m + 3 + 1) / 4 = m + 1 by omega,
          show (4 * m + 3 + 1) % 4 = 0 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (4 * m + 3) / 4 = m by omega,
      show (4 * m + 3) % 4 = 3 by omega]

private theorem noKnowledgeAwayPreRPos_seg0 (m : ℕ) {t : ℝ}
    (hlo : noKnowledgeAwayTime m ≤ t)
    (hhi : t ≤ noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m) :
    noKnowledgeAwayPreRPos t = t - noKnowledgeAwayTime m := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · cases m with
    | zero => simp [noKnowledgeAwayPreRPos, noKnowledgeAwayTime]
    | succ m =>
      have hpos : 0 < noKnowledgeAwayTime (m + 1) := by
        have h0 := noKnowledgeAwayTimeR_strictMono (show 0 < 3 * (m + 1) by omega)
        simp only [noKnowledgeAwayTimeR, Nat.zero_div, Nat.zero_mod, noKnowledgeAwayTime,
          show 3 * (m + 1) / 3 = m + 1 by omega, show 3 * (m + 1) % 3 = 0 by omega] at h0
        exact h0
      unfold noKnowledgeAwayPreRPos
      simp only [not_le.mpr hpos, ↓reduceIte]
      have hfind : Nat.find (noKnowledgeAwayTimeR_unb (noKnowledgeAwayTime (m + 1))) =
          (3 * m + 2) + 1 := by
        apply find_eq_succ_nk noKnowledgeAwayTimeR_strictMono
        · have hlt' := noKnowledgeAwayTimeR_strictMono (show 3 * m + 2 < 3 * (m + 1) by omega)
          simp only [noKnowledgeAwayTimeR, show 3 * (m + 1) / 3 = m + 1 by omega,
            show 3 * (m + 1) % 3 = 0 by omega] at hlt'
          exact hlt'
        · simp only [noKnowledgeAwayTimeR, show (3 * m + 2 + 1) / 3 = m + 1 by omega,
            show (3 * m + 2 + 1) % 3 = 0 by omega, le_rfl]
      rw [hfind]
      simp only [add_tsub_cancel_right, show (3 * m + 2) / 3 = m by omega,
        show (3 * m + 2) % 3 = 2 by omega, sub_self]
  · have hpos : 0 < t := lt_of_le_of_lt (noKnowledgeAwayTime_nonneg m) hlt
    unfold noKnowledgeAwayPreRPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noKnowledgeAwayTimeR_unb t) = 3 * m + 1 := by
      apply find_eq_succ_nk noKnowledgeAwayTimeR_strictMono
      · simp only [noKnowledgeAwayTimeR, show 3 * m / 3 = m by omega, show 3 * m % 3 = 0 by omega]
        exact hlt
      · simp only [noKnowledgeAwayTimeR, show (3 * m + 1) / 3 = m by omega,
          show (3 * m + 1) % 3 = 1 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show 3 * m / 3 = m by omega, show 3 * m % 3 = 0 by omega]

private theorem noKnowledgeAwayPreRPos_seg1 (m : ℕ) {t : ℝ}
    (hlo : noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m ≤ t)
    (hhi : t ≤ noKnowledgeAwayMidTime m + noKnowledgeAwayDistR2 m) :
    noKnowledgeAwayPreRPos t = noKnowledgeAwayMidTime m - t := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noKnowledgeAwayPreRPos_seg0 m
      (by linarith [noKnowledgeAwayDistS_pos m, noKnowledgeAwayDistS_lt_R1 m]) le_rfl]
    unfold noKnowledgeAwayMidTime; ring
  · have hpos : 0 < t := by
      linarith [noKnowledgeAwayTime_nonneg m, noKnowledgeAwayDistS_pos m,
        noKnowledgeAwayDistS_lt_R1 m]
    unfold noKnowledgeAwayPreRPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noKnowledgeAwayTimeR_unb t) = (3 * m + 1) + 1 := by
      apply find_eq_succ_nk noKnowledgeAwayTimeR_strictMono
      · simp only [noKnowledgeAwayTimeR, show (3 * m + 1) / 3 = m by omega,
          show (3 * m + 1) % 3 = 1 by omega]
        exact hlt
      · simp only [noKnowledgeAwayTimeR, show (3 * m + 1 + 1) / 3 = m by omega,
          show (3 * m + 1 + 1) % 3 = 2 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (3 * m + 1) / 3 = m by omega,
      show (3 * m + 1) % 3 = 1 by omega]

private theorem noKnowledgeAwayPreRPos_seg2 (m : ℕ) {t : ℝ}
    (hlo : noKnowledgeAwayMidTime m + noKnowledgeAwayDistR2 m ≤ t)
    (hhi : t ≤ noKnowledgeAwayTime (m + 1)) :
    noKnowledgeAwayPreRPos t = t - noKnowledgeAwayTime (m + 1) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noKnowledgeAwayPreRPos_seg1 m (by
      unfold noKnowledgeAwayMidTime
      linarith [noKnowledgeAwayDistS_pos m, noKnowledgeAwayDistS_lt_R1 m,
        noKnowledgeAwayDistR2_pos m]) le_rfl]
    rw [noKnowledgeAwayTime_succ]; ring
  · have hpos : 0 < t := by
      unfold noKnowledgeAwayMidTime at hlt
      linarith [noKnowledgeAwayTime_nonneg m, noKnowledgeAwayDistS_pos m,
        noKnowledgeAwayDistS_lt_R1 m, noKnowledgeAwayDistR2_pos m]
    unfold noKnowledgeAwayPreRPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noKnowledgeAwayTimeR_unb t) = (3 * m + 2) + 1 := by
      apply find_eq_succ_nk noKnowledgeAwayTimeR_strictMono
      · simp only [noKnowledgeAwayTimeR, show (3 * m + 2) / 3 = m by omega,
          show (3 * m + 2) % 3 = 2 by omega]
        exact hlt
      · simp only [noKnowledgeAwayTimeR, show (3 * m + 2 + 1) / 3 = m + 1 by omega,
          show (3 * m + 2 + 1) % 3 = 0 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (3 * m + 2) / 3 = m by omega,
      show (3 * m + 2) % 3 = 2 by omega]

/-- Genuine `1`-Lipschitz pre-detection trajectory of `S` in `NoKnowledgeAway S/R`. -/
noncomputable def noKnowledgeAwayPreS : RobotTrajectory where
  pos := noKnowledgeAwayPreSPos
  lip := lipschitzWith_one_of_partition (τ := noKnowledgeAwayTimeS)
    (by simp [noKnowledgeAwayTimeS, noKnowledgeAwayTime])
    noKnowledgeAwayTimeS_strictMono.monotone
    noKnowledgeAwayTimeS_unb
    (fun t ht ↦ by simp [noKnowledgeAwayPreSPos, ht])
    (fun k t₁ t₂ h1a h1b h2a h2b ↦ by
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have h1 : (k + 1) / 4 = k / 4 := by omega
        have h2 : (k + 1) % 4 = 1 := by omega
        simp only [noKnowledgeAwayTimeS, h, h1, h2] at h1a h1b h2a h2b
        rw [noKnowledgeAwayPreSPos_seg0 (k / 4) h1a h1b,
            noKnowledgeAwayPreSPos_seg0 (k / 4) h2a h2b]
        have : -(t₁ - noKnowledgeAwayTime (k / 4)) -
            -(t₂ - noKnowledgeAwayTime (k / 4)) = -(t₁ - t₂) := by ring
        rw [this, abs_neg]
      · have h1 : (k + 1) / 4 = k / 4 := by omega
        have h2 : (k + 1) % 4 = 2 := by omega
        simp only [noKnowledgeAwayTimeS, h, h1, h2] at h1a h1b h2a h2b
        rw [noKnowledgeAwayPreSPos_seg1 (k / 4) h1a h1b,
            noKnowledgeAwayPreSPos_seg1 (k / 4) h2a h2b]
        have : t₁ - (noKnowledgeAwayTime (k / 4) + 2 * noKnowledgeAwayDistS (k / 4)) -
            (t₂ - (noKnowledgeAwayTime (k / 4) + 2 * noKnowledgeAwayDistS (k / 4))) =
            t₁ - t₂ := by ring
        rw [this]
      · have h1 : (k + 1) / 4 = k / 4 := by omega
        have h2 : (k + 1) % 4 = 3 := by omega
        simp only [noKnowledgeAwayTimeS, h, h1, h2] at h1a h1b h2a h2b
        rw [noKnowledgeAwayPreSPos_seg2 (k / 4) h1a h1b,
            noKnowledgeAwayPreSPos_seg2 (k / 4) h2a h2b]
        have : noKnowledgeAwayMidTime (k / 4) - t₁ -
            (noKnowledgeAwayMidTime (k / 4) - t₂) = -(t₁ - t₂) := by ring
        rw [this, abs_neg]
      · have h1 : (k + 1) / 4 = k / 4 + 1 := by omega
        have h2 : (k + 1) % 4 = 0 := by omega
        simp only [noKnowledgeAwayTimeS, h, h1, h2] at h1a h1b h2a h2b
        rw [noKnowledgeAwayPreSPos_seg3 (k / 4) h1a h1b,
            noKnowledgeAwayPreSPos_seg3 (k / 4) h2a h2b]
        have : t₁ - noKnowledgeAwayTime (k / 4 + 1) -
            (t₂ - noKnowledgeAwayTime (k / 4 + 1)) = t₁ - t₂ := by ring
        rw [this])
  start_zero := by simp [noKnowledgeAwayPreSPos]

/-- Genuine `1`-Lipschitz pre-detection trajectory of `R` in `NoKnowledgeAway S/R`. -/
noncomputable def noKnowledgeAwayPreR : RobotTrajectory where
  pos := noKnowledgeAwayPreRPos
  lip := lipschitzWith_one_of_partition (τ := noKnowledgeAwayTimeR)
    (by simp [noKnowledgeAwayTimeR, noKnowledgeAwayTime])
    noKnowledgeAwayTimeR_strictMono.monotone
    noKnowledgeAwayTimeR_unb
    (fun t ht ↦ by simp [noKnowledgeAwayPreRPos, ht])
    (fun k t₁ t₂ h1a h1b h2a h2b ↦ by
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h | h | h
      · have h1 : (k + 1) / 3 = k / 3 := by omega
        have h2 : (k + 1) % 3 = 1 := by omega
        simp only [noKnowledgeAwayTimeR, h, h1, h2] at h1a h1b h2a h2b
        rw [noKnowledgeAwayPreRPos_seg0 (k / 3) h1a h1b,
            noKnowledgeAwayPreRPos_seg0 (k / 3) h2a h2b]
        have : t₁ - noKnowledgeAwayTime (k / 3) -
            (t₂ - noKnowledgeAwayTime (k / 3)) = t₁ - t₂ := by ring
        rw [this]
      · have h1 : (k + 1) / 3 = k / 3 := by omega
        have h2 : (k + 1) % 3 = 2 := by omega
        simp only [noKnowledgeAwayTimeR, h, h1, h2] at h1a h1b h2a h2b
        rw [noKnowledgeAwayPreRPos_seg1 (k / 3) h1a h1b,
            noKnowledgeAwayPreRPos_seg1 (k / 3) h2a h2b]
        have : noKnowledgeAwayMidTime (k / 3) - t₁ -
            (noKnowledgeAwayMidTime (k / 3) - t₂) = -(t₁ - t₂) := by ring
        rw [this, abs_neg]
      · have h1 : (k + 1) / 3 = k / 3 + 1 := by omega
        have h2 : (k + 1) % 3 = 0 := by omega
        simp only [noKnowledgeAwayTimeR, h, h1, h2] at h1a h1b h2a h2b
        rw [noKnowledgeAwayPreRPos_seg2 (k / 3) h1a h1b,
            noKnowledgeAwayPreRPos_seg2 (k / 3) h2a h2b]
        have : t₁ - noKnowledgeAwayTime (k / 3 + 1) -
            (t₂ - noKnowledgeAwayTime (k / 3 + 1)) = t₁ - t₂ := by ring
        rw [this])
  start_zero := by simp [noKnowledgeAwayPreRPos]

/-- Exact geometric condition that iteration `m` catches `I` in `NoKnowledgeAway S/R`. -/
def noKnowledgeAwayHitsIn (I : AwayInstance) (m : ℕ) : Prop :=
  match I.dir with
  | .right => (I.dist + I.speed * noKnowledgeAwayTime m) / (1 - I.speed) ≤ noKnowledgeAwayDistR1 m
  | .left =>
    (I.dist + I.speed * noKnowledgeAwayTime m) / (1 - I.speed) ≤ noKnowledgeAwayDistS m ∨
    (I.dist + I.speed * noKnowledgeAwayMidTime m) / (1 - I.speed) ≤ noKnowledgeAwayDistR2 m

private theorem nk_div_le_of_le_scale {I : AwayInstance} {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hd : I.dist ≤ nkScale k) (hu : 1 / (1 - I.speed) ≤ nkScale k) :
    (I.dist + I.speed * T) / (1 - I.speed) ≤ (nkScale k) ^ 2 + (nkScale k - 1) * T := by
  have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
  have hp : 1 ≤ nkScale k := le_trans one_le_two (nkScale_ge_two k)
  have h1v_ge : 1 / nkScale k ≤ 1 - I.speed := by
    rw [div_le_iff₀ (by linarith)]
    have hmul := (div_le_iff₀ h1v).mp hu
    linarith
  have hv_le : I.speed ≤ 1 - 1 / nkScale k := by linarith
  have hnum : I.dist + I.speed * T ≤ nkScale k + (1 - 1 / nkScale k) * T := by
    have := mul_le_mul_of_nonneg_right hv_le hT
    linarith
  have hnum_nn : 0 ≤ I.dist + I.speed * T := by nlinarith [I.dist_pos, I.speed_nonneg]
  have hstep : (I.dist + I.speed * T) / (1 - I.speed) ≤
      (nkScale k + (1 - 1 / nkScale k) * T) * nkScale k := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hnum hu (by positivity) (by nlinarith)
  have hEq : (nkScale k + (1 - 1 / nkScale k) * T) * nkScale k =
      (nkScale k) ^ 2 + (nkScale k - 1) * T := by
    field_simp [(by linarith : nkScale k ≠ 0)]
  linarith

private theorem exists_noKnowledgeAwayHitsIn (I : AwayInstance) :
    ∃ m : ℕ, noKnowledgeAwayHitsIn I m := by
  let M := max I.dist (1 / (1 - I.speed))
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine ⟨N, ?_⟩
  have hM_le : M ≤ nkScale (2 * N + 1) := by
    unfold nkScale
    have h1 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : N ≤ 2 ^ (2 * N + 1) := le_trans (by omega : N ≤ 2 * N + 1) Nat.lt_two_pow_self.le
    have h3 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (2 ^ (2 * N + 1)) := pow_le_pow_right₀ one_le_two h2
    linarith
  have hd : I.dist ≤ nkScale (2 * N + 1) := le_trans (le_max_left _ _) hM_le
  have hu : 1 / (1 - I.speed) ≤ nkScale (2 * N + 1) := le_trans (le_max_right _ _) hM_le
  unfold noKnowledgeAwayHitsIn
  cases I.dir with
  | right =>
    exact nk_div_le_of_le_scale (noKnowledgeAwayTime_nonneg N) hd hu
  | left =>
    refine Or.inr ?_
    have hmid_nn : 0 ≤ noKnowledgeAwayMidTime N := by
      unfold noKnowledgeAwayMidTime
      linarith [noKnowledgeAwayTime_nonneg N, noKnowledgeAwayDistS_pos N,
        noKnowledgeAwayDistS_lt_R1 N]
    exact nk_div_le_of_le_scale hmid_nn hd hu

/-- First iteration in which `NoKnowledgeAway S/R` catches `I`. -/
noncomputable def noKnowledgeAwayCaptureIter (I : AwayInstance) : ℕ :=
  @Nat.find _ (Classical.decPred (noKnowledgeAwayHitsIn I)) (exists_noKnowledgeAwayHitsIn I)

/-- Exact capture time of `NoKnowledgeAway S/R` across all three subcases (`main.tex:692-724`). -/
noncomputable def noKnowledgeAwayCaptureTime (I : AwayInstance) : ℝ :=
  let m := noKnowledgeAwayCaptureIter I
  let d := I.dist
  let v := I.speed
  match I.dir with
  | .right => (d + noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m) / (1 - v)
  | .left =>
    if (d + v * noKnowledgeAwayTime m) / (1 - v) ≤ noKnowledgeAwayDistS m then
      let t₁ := (d + noKnowledgeAwayTime m) / (1 - v)
      t₁ + 2 * (t₁ - noKnowledgeAwayTime m) / (1 - v)
    else
      (d + noKnowledgeAwayMidTime m) / (1 - v)

/-- Soundness of `NoKnowledgeAway S/R`: for every away instance `I`, there exist genuine
`1`-Lipschitz S/R trajectories `(pS, pR)` respecting the S/R communication schedule (neither robot
detects `I` in iterations `< m`; on a right target `S` follows `noKnowledgeAwayPreS` through its
left turnpoint `-D_S(m)` without wireless notification from `R`) that capture `I` at
`noKnowledgeAwayCaptureTime I`. -/
theorem noKnowledgeAway_captures (I : AwayInstance) :
    let m := noKnowledgeAwayCaptureIter I
    ∃ (pS pR : RobotTrajectory),
      CapturesAt pS pR (targetPosAway I) (noKnowledgeAwayCaptureTime I) ∧
      (∀ t, 0 ≤ t → t ≤ noKnowledgeAwayTime m →
        pS.pos t = noKnowledgeAwayPreS.pos t ∧ pR.pos t = noKnowledgeAwayPreR.pos t) ∧
      (I.dir = .right → ∀ t, 0 ≤ t → t ≤ noKnowledgeAwayTime m + noKnowledgeAwayDistS m →
        pS.pos t = noKnowledgeAwayPreS.pos t) := by
  classical
  set m := noKnowledgeAwayCaptureIter I
  set T := noKnowledgeAwayCaptureTime I
  have hm_hit : noKnowledgeAwayHitsIn I m := by
    simpa [m, noKnowledgeAwayCaptureIter] using Nat.find_spec (exists_noKnowledgeAwayHitsIn I)
  have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
  have hd : 0 < I.dist := I.dist_pos
  have hv0 : 0 ≤ I.speed := I.speed_nonneg
  have hTm : 0 ≤ noKnowledgeAwayTime m := noKnowledgeAwayTime_nonneg m
  have hv_abs : |I.speed| ≤ 1 := by rw [abs_of_nonneg hv0]; exact I.speed_lt_one.le
  have hnv_abs : |(-I.speed)| ≤ 1 := by rw [abs_neg]; exact hv_abs
  cases hdir : I.dir with
  | right =>
    have hhitR : (I.dist + I.speed * noKnowledgeAwayTime m) / (1 - I.speed) ≤
        noKnowledgeAwayDistR1 m := by simpa [noKnowledgeAwayHitsIn, hdir] using hm_hit
    have hT_eq : T = (I.dist + noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m) /
        (1 - I.speed) := by simp [T, m, noKnowledgeAwayCaptureTime, hdir]
    let tR := (I.dist + noKnowledgeAwayTime m) / (1 - I.speed)
    let tS := noKnowledgeAwayTime m + noKnowledgeAwayDistS m
    have hDS := noKnowledgeAwayDistS_pos m
    have htR_lo : noKnowledgeAwayTime m ≤ tR := by
      simp only [tR]; rw [le_div_iff₀ h1v]; nlinarith
    have htR_hi : tR ≤ noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m := by
      simp only [tR]
      rw [div_le_iff₀ h1v] at hhitR ⊢
      linarith
    have htS_le_T : tS ≤ T := by
      rw [hT_eq, le_div_iff₀ h1v]; simp only [tS]; nlinarith
    have htR_le_T : tR ≤ T := by
      rw [hT_eq]; simp only [tR]; rw [div_le_div_iff_of_pos_right h1v]; linarith
    have hpS_match : noKnowledgeAwayPreS.pos tS =
        1 * tS + (-(noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m)) := by
      simp only [noKnowledgeAwayPreS]
      rw [noKnowledgeAwayPreSPos_seg0 m (by linarith) le_rfl]
      simp only [tS]; ring
    have hpR_match : noKnowledgeAwayPreR.pos tR = I.speed * tR + I.dist := by
      simp only [noKnowledgeAwayPreR]
      rw [noKnowledgeAwayPreRPos_seg0 m htR_lo htR_hi]
      simp only [tR]; field_simp [h1v.ne']; ring
    have htS_nn : 0 ≤ tS := by simp only [tS]; linarith
    have htR_nn : 0 ≤ tR := le_trans hTm htR_lo
    let pS : RobotTrajectory :=
      { pos := fun t ↦ if t ≤ tS then noKnowledgeAwayPreS.pos t
          else 1 * t + (-(noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m))
        lip := lipschitzWith_one_ite_le _ _ tS noKnowledgeAwayPreS.lip
          (lipschitzWith_one_affine 1 _ (by norm_num)) hpS_match
        start_zero := by simp [htS_nn, noKnowledgeAwayPreS.start_zero] }
    let pR : RobotTrajectory :=
      { pos := fun t ↦ if t ≤ tR then noKnowledgeAwayPreR.pos t else I.speed * t + I.dist
        lip := lipschitzWith_one_ite_le _ _ tR noKnowledgeAwayPreR.lip
          (lipschitzWith_one_affine I.speed I.dist hv_abs) hpR_match
        start_zero := by simp [htR_nn, noKnowledgeAwayPreR.start_zero] }
    refine ⟨pS, pR, ⟨le_trans htS_nn htS_le_T, ?_, ?_⟩, ?_, ?_⟩
    · change (if T ≤ tS then _ else _) = targetPosAway I T
      rw [targetPosAway_right I hdir]
      split_ifs with hle
      · have hEq : T = tS := le_antisymm hle htS_le_T
        rw [hEq, hpS_match]
        have hcross : T * (1 - I.speed) =
            I.dist + noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m :=
          (eq_div_iff h1v.ne').mp hT_eq
        rw [hEq] at hcross; linarith
      · rw [hT_eq]; field_simp [h1v.ne']; ring
    · change (if T ≤ tR then _ else _) = targetPosAway I T
      rw [targetPosAway_right I hdir]
      split_ifs with hle
      · have hEq : T = tR := le_antisymm hle htR_le_T
        rw [hEq, hpR_match]; ring
      · ring
    · intro t _ htle
      have h1 : t ≤ tS := le_trans htle (by simp only [tS]; linarith)
      have h2 : t ≤ tR := le_trans htle htR_lo
      exact ⟨by simp [pS, h1], by simp [pR, h2]⟩
    · intro _ t _ htle
      change t ≤ tS at htle
      simp [pS, htle]
  | left =>
    have hhitL : (I.dist + I.speed * noKnowledgeAwayTime m) / (1 - I.speed) ≤
          noKnowledgeAwayDistS m ∨
        (I.dist + I.speed * noKnowledgeAwayMidTime m) / (1 - I.speed) ≤
          noKnowledgeAwayDistR2 m := by simpa [noKnowledgeAwayHitsIn, hdir] using hm_hit
    by_cases hvS : (I.dist + I.speed * noKnowledgeAwayTime m) / (1 - I.speed) ≤
        noKnowledgeAwayDistS m
    · let t₁ := (I.dist + noKnowledgeAwayTime m) / (1 - I.speed)
      have hT_eq : T = t₁ + 2 * (t₁ - noKnowledgeAwayTime m) / (1 - I.speed) := by
        simp [T, m, t₁, noKnowledgeAwayCaptureTime, hdir, hvS]
      have ht₁_lo : noKnowledgeAwayTime m ≤ t₁ := by
        simp only [t₁]; rw [le_div_iff₀ h1v]; nlinarith
      have ht₁_hiS : t₁ ≤ noKnowledgeAwayTime m + noKnowledgeAwayDistS m := by
        simp only [t₁]; rw [div_le_iff₀ h1v] at hvS ⊢; linarith
      have ht₁_hiR : t₁ ≤ noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m :=
        le_trans ht₁_hiS (by linarith [noKnowledgeAwayDistS_lt_R1 m])
      have ht₁_nn : 0 ≤ t₁ := le_trans hTm ht₁_lo
      have ht₁_le_T : t₁ ≤ T := by
        rw [hT_eq]
        have : 0 ≤ 2 * (t₁ - noKnowledgeAwayTime m) / (1 - I.speed) :=
          div_nonneg (by linarith) h1v.le
        linarith
      have hpS_match : noKnowledgeAwayPreS.pos t₁ = (-I.speed) * t₁ + (-I.dist) := by
        simp only [noKnowledgeAwayPreS]
        rw [noKnowledgeAwayPreSPos_seg0 m ht₁_lo ht₁_hiS]
        simp only [t₁]; field_simp [h1v.ne']; ring
      have hpR_match : noKnowledgeAwayPreR.pos t₁ =
          (-1) * t₁ + (2 * t₁ - noKnowledgeAwayTime m) := by
        simp only [noKnowledgeAwayPreR]
        rw [noKnowledgeAwayPreRPos_seg0 m ht₁_lo ht₁_hiR]; ring
      let pS : RobotTrajectory :=
        { pos := fun t ↦ if t ≤ t₁ then noKnowledgeAwayPreS.pos t
            else (-I.speed) * t + (-I.dist)
          lip := lipschitzWith_one_ite_le _ _ t₁ noKnowledgeAwayPreS.lip
            (lipschitzWith_one_affine (-I.speed) (-I.dist) hnv_abs) hpS_match
          start_zero := by simp [ht₁_nn, noKnowledgeAwayPreS.start_zero] }
      let pR : RobotTrajectory :=
        { pos := fun t ↦ if t ≤ t₁ then noKnowledgeAwayPreR.pos t
            else (-1) * t + (2 * t₁ - noKnowledgeAwayTime m)
          lip := lipschitzWith_one_ite_le _ _ t₁ noKnowledgeAwayPreR.lip
            (lipschitzWith_one_affine (-1) _ (by norm_num)) hpR_match
          start_zero := by simp [ht₁_nn, noKnowledgeAwayPreR.start_zero] }
      refine ⟨pS, pR, ⟨le_trans ht₁_nn ht₁_le_T, ?_, ?_⟩, ?_, fun h ↦ by simp at h⟩
      · change (if T ≤ t₁ then _ else _) = targetPosAway I T
        rw [targetPosAway_left I hdir]
        split_ifs with hle
        · have hEq : T = t₁ := le_antisymm hle ht₁_le_T
          rw [hEq, hpS_match]; ring
        · ring
      · change (if T ≤ t₁ then _ else _) = targetPosAway I T
        rw [targetPosAway_left I hdir]
        split_ifs with hle
        · have hEq : T = t₁ := le_antisymm hle ht₁_le_T
          rw [hEq, hpR_match]
          rw [hEq] at hT_eq
          have hzero : t₁ = noKnowledgeAwayTime m := by
            have : 2 * (t₁ - noKnowledgeAwayTime m) / (1 - I.speed) = 0 := by linarith
            have := (div_eq_zero_iff.mp this).resolve_right h1v.ne'
            linarith
          simp only [t₁] at hzero
          have := (div_eq_iff h1v.ne').mp hzero
          nlinarith
        · rw [hT_eq]; simp only [t₁]; field_simp [h1v.ne']; ring
      · intro t _ htle
        exact ⟨by simp [pS, le_trans htle ht₁_lo], by simp [pR, le_trans htle ht₁_lo]⟩
    · have hhit2 : (I.dist + I.speed * noKnowledgeAwayMidTime m) / (1 - I.speed) ≤
          noKnowledgeAwayDistR2 m := hhitL.resolve_left hvS
      have hT_eq : T = (I.dist + noKnowledgeAwayMidTime m) / (1 - I.speed) := by
        simp [T, m, noKnowledgeAwayCaptureTime, hdir, hvS]
      have hTmid_nn : 0 ≤ noKnowledgeAwayMidTime m := by
        unfold noKnowledgeAwayMidTime
        linarith [noKnowledgeAwayDistS_pos m, noKnowledgeAwayDistS_lt_R1 m]
      have hT_lo_mid : noKnowledgeAwayMidTime m ≤ T := by
        rw [hT_eq, le_div_iff₀ h1v]; nlinarith
      have hT_loS :
          noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m + noKnowledgeAwayDistS m ≤ T := by
        have : noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m + noKnowledgeAwayDistS m ≤
            noKnowledgeAwayMidTime m := by
          unfold noKnowledgeAwayMidTime; linarith [noKnowledgeAwayDistS_lt_R1 m]
        linarith
      have hT_loR : noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m ≤ T := by
        have : noKnowledgeAwayTime m + noKnowledgeAwayDistR1 m ≤ noKnowledgeAwayMidTime m := by
          unfold noKnowledgeAwayMidTime
          linarith [noKnowledgeAwayDistS_pos m, noKnowledgeAwayDistS_lt_R1 m]
        linarith
      have hT_hi : T ≤ noKnowledgeAwayMidTime m + noKnowledgeAwayDistR2 m := by
        rw [div_le_iff₀ h1v] at hhit2
        rw [hT_eq, div_le_iff₀ h1v]
        linarith
      refine ⟨noKnowledgeAwayPreS, noKnowledgeAwayPreR,
        ⟨le_trans hTmid_nn hT_lo_mid, ?_, ?_⟩,
        fun _ _ _ ↦ ⟨rfl, rfl⟩, fun h ↦ by simp at h⟩
      · simp only [noKnowledgeAwayPreS, targetPosAway_left I hdir]
        rw [noKnowledgeAwayPreSPos_seg2 m hT_loS hT_hi, hT_eq]
        field_simp [h1v.ne']; ring
      · simp only [noKnowledgeAwayPreR, targetPosAway_left I hdir]
        rw [noKnowledgeAwayPreRPos_seg1 m hT_loR hT_hi, hT_eq]
        field_simp [h1v.ne']; ring

/-! ### Exponential Schedule Bound and Theorem 9 -/

private theorem noKnowledgeAwayTime_bounds :
    ∀ m : ℕ, 1 ≤ m →
      noKnowledgeAwayTime m ≤ 16 * (nkScale (2 * m - 1)) ^ 3 ∧
      noKnowledgeAwayTime m ≤ nkScale (2 * m + 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hT1 : noKnowledgeAwayTime 1 = 256 := by
        simp [noKnowledgeAwayTime, nkScale]; norm_num
      have hsc1 : nkScale 1 = 4 := by simp [nkScale]; norm_num
      have hsc3 : nkScale 3 = 256 := by simp [nkScale]; norm_num
      rw [hT1, show 2 * 1 - 1 = 1 by omega, show 2 * 1 + 1 = 3 by omega, hsc1, hsc3]
      norm_num
    | succ k =>
      set n := k + 1
      have hn1 : 1 ≤ n := by omega
      obtain ⟨_, hTn_le_p⟩ := ih hn1
      set p := nkScale (2 * n + 1)
      have hp_ge : 256 ≤ p := by
        have h3 : nkScale 3 = 256 := by simp [nkScale]; norm_num
        have hmon : nkScale 3 ≤ nkScale (2 * n + 1) := nkScale_strictMono.monotone (by omega)
        linarith
      have hTn_nn := noKnowledgeAwayTime_nonneg n
      have hD1 : noKnowledgeAwayDistR1 n ≤ 2 * p ^ 2 := by
        unfold noKnowledgeAwayDistR1
        have hEq : nkScale (2 * n + 1) = p := rfl
        rw [hEq]; nlinarith
      have hmid : noKnowledgeAwayMidTime n ≤ 5 * p ^ 2 := by
        unfold noKnowledgeAwayMidTime; nlinarith
      have hD2 : noKnowledgeAwayDistR2 n ≤ 6 * p ^ 3 := by
        unfold noKnowledgeAwayDistR2
        have hEq : nkScale (2 * n + 1) = p := rfl
        rw [hEq]
        have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
        nlinarith
      have hT_next : noKnowledgeAwayTime (n + 1) ≤ 16 * p ^ 3 := by
        rw [noKnowledgeAwayTime_succ]
        have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
        nlinarith
      have hp_next : nkScale (2 * (n + 1) + 1) = p ^ 4 := by
        have h1 : 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 := by omega
        rw [h1, nkScale_succ, nkScale_succ]
        have hEq : nkScale (2 * n + 1) = p := rfl
        rw [hEq]; ring
      have hidx : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      refine ⟨by rw [hidx]; exact hT_next, ?_⟩
      rw [hp_next]
      have hp3 : 0 ≤ p ^ 3 := by positivity
      nlinarith

/-- Stronger polynomial bound for `NoKnowledgeAway S/R` (`main.tex:726-831`): for EVERY away
instance `I` with `1 ≤ I.dist` (and ANY speed `0 ≤ I.speed < 1` on EITHER side),
`CR ≤ 1 + 64 * M ^ 5` where `M = max I.dist (1 / (1 - I.speed))`. -/
theorem noKnowledgeAway_poly_bound (I : AwayInstance) (hd1 : 1 ≤ I.dist) :
    let M := max I.dist (1 / (1 - I.speed))
    competitiveRatio (noKnowledgeAwayCaptureTime I) (tOptAway I) ≤ 1 + 64 * M ^ 5 := by
  classical
  set m := noKnowledgeAwayCaptureIter I
  set u := 1 / (1 - I.speed)
  set M := max I.dist u
  have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
  have hd : 0 < I.dist := I.dist_pos
  have hu1 : 1 ≤ u := by simp only [u]; rw [le_div_iff₀ h1v]; linarith [I.speed_nonneg]
  have hM1 : 1 ≤ M := le_trans hd1 (le_max_left _ _)
  have huM : u ≤ M := le_max_right _ _
  have hdM : I.dist ≤ M := le_max_left _ _
  have hM_pows : M ≤ M ^ 5 ∧ M ^ 2 ≤ M ^ 5 ∧ M ^ 3 ≤ M ^ 5 ∧ M ^ 4 ≤ M ^ 5 := by
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have hM4 : M ^ 3 ≤ M ^ 4 := by nlinarith
    have hM5 : M ^ 4 ≤ M ^ 5 := by nlinarith
    exact ⟨by linarith, by linarith, by linarith, hM5⟩
  -- Helper: if `m = k + 1`, then `nkScale (2 * k + 1) < M`.
  have hscale_lt_of_succ : ∀ k : ℕ, m = k + 1 → nkScale (2 * k + 1) < M := by
    intro k hmEq
    by_contra hle
    push Not at hle
    have hdk : I.dist ≤ nkScale (2 * k + 1) := le_trans hdM hle
    have huk : u ≤ nkScale (2 * k + 1) := le_trans huM hle
    have hhit_k : noKnowledgeAwayHitsIn I k := by
      unfold noKnowledgeAwayHitsIn
      cases I.dir with
      | right => exact nk_div_le_of_le_scale (noKnowledgeAwayTime_nonneg k) hdk huk
      | left =>
        refine Or.inr ?_
        have hmid_nn : 0 ≤ noKnowledgeAwayMidTime k := by
          unfold noKnowledgeAwayMidTime
          linarith [noKnowledgeAwayTime_nonneg k, noKnowledgeAwayDistS_pos k,
            noKnowledgeAwayDistS_lt_R1 k]
        exact nk_div_le_of_le_scale hmid_nn hdk huk
    have hnot : ¬ noKnowledgeAwayHitsIn I k := by
      unfold m noKnowledgeAwayCaptureIter at hmEq
      exact Nat.find_min (exists_noKnowledgeAwayHitsIn I)
        (by rw [hmEq]; exact Nat.lt_succ_self k)
    exact hnot hhit_k
  cases hdir : I.dir with
  | right =>
    have hCR_eq : competitiveRatio (noKnowledgeAwayCaptureTime I) (tOptAway I) =
        1 + (noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m) / I.dist := by
      rw [competitiveRatio_away_eq]
      simp only [noKnowledgeAwayCaptureTime, hdir]
      change ((I.dist + noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m) / (1 - I.speed)) *
        (1 - I.speed) / I.dist = _
      field_simp [hd.ne', h1v.ne']
      ring
    rw [hCR_eq, add_le_add_iff_left]
    have hdiv_le : (noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m) / I.dist ≤
        noKnowledgeAwayTime m + 2 * noKnowledgeAwayDistS m :=
      div_le_self (by linarith [noKnowledgeAwayTime_nonneg m, noKnowledgeAwayDistS_pos m]) hd1
    refine le_trans hdiv_le ?_
    cases hmEq : m with
    | zero =>
      simp only [noKnowledgeAwayTime, noKnowledgeAwayDistS, nkScale]
      norm_num
      nlinarith
    | succ k =>
      set n := k + 1
      have hq_lt : nkScale (2 * k + 1) < M := hscale_lt_of_succ k hmEq
      set q := nkScale (2 * k + 1)
      have hq_pos : 0 < q := by linarith [nkScale_ge_two (2 * k + 1)]
      have hTn_le : noKnowledgeAwayTime n ≤ 16 * q ^ 3 := by
        have h := (noKnowledgeAwayTime_bounds n (by omega)).1
        rwa [show 2 * n - 1 = 2 * k + 1 by omega] at h
      have hpS_eq : nkScale (2 * n) = q ^ 2 := by
        rw [show 2 * n = (2 * k + 1) + 1 by omega, nkScale_succ]
      have hDS_le : noKnowledgeAwayDistS n ≤ q ^ 4 + 16 * q ^ 5 := by
        unfold noKnowledgeAwayDistS
        rw [hpS_eq]
        have hTm_nn := noKnowledgeAwayTime_nonneg n
        have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
        nlinarith
      have hq3 : q ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hq_pos.le hq_lt.le 3
      have hq4 : q ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ hq_pos.le hq_lt.le 4
      have hq5 : q ^ 5 ≤ M ^ 5 := pow_le_pow_left₀ hq_pos.le hq_lt.le 5
      linarith
  | left =>
    by_cases hvS : (I.dist + I.speed * noKnowledgeAwayTime m) / (1 - I.speed) ≤
        noKnowledgeAwayDistS m
    · have hCR_eq : competitiveRatio (noKnowledgeAwayCaptureTime I) (tOptAway I) =
          1 + noKnowledgeAwayTime m / I.dist +
            2 * u * (1 + I.speed * noKnowledgeAwayTime m / I.dist) := by
        rw [competitiveRatio_away_eq]
        simp only [noKnowledgeAwayCaptureTime, hdir]
        change (if (I.dist + I.speed * noKnowledgeAwayTime m) / (1 - I.speed) ≤
            noKnowledgeAwayDistS m then _ else _) * (1 - I.speed) / I.dist = _
        simp only [hvS, ↓reduceIte, u]
        field_simp [hd.ne', h1v.ne']
        ring
      rw [hCR_eq]
      have hTm_nn := noKnowledgeAwayTime_nonneg m
      have hTm_div : noKnowledgeAwayTime m / I.dist ≤ noKnowledgeAwayTime m :=
        div_le_self hTm_nn hd1
      have hv_div : I.speed * noKnowledgeAwayTime m / I.dist ≤ noKnowledgeAwayTime m := by
        have h1 : I.speed * noKnowledgeAwayTime m ≤ noKnowledgeAwayTime m := by
          nlinarith [I.speed_lt_one]
        exact le_trans (div_le_self (mul_nonneg I.speed_nonneg hTm_nn) hd1) h1
      have hCR_le : 1 + noKnowledgeAwayTime m / I.dist +
          2 * u * (1 + I.speed * noKnowledgeAwayTime m / I.dist) ≤
          1 + noKnowledgeAwayTime m + 2 * M * (1 + noKnowledgeAwayTime m) := by
        have hnn : 0 ≤ I.speed * noKnowledgeAwayTime m / I.dist :=
          div_nonneg (mul_nonneg I.speed_nonneg hTm_nn) hd.le
        have h1 : 2 * u * (1 + I.speed * noKnowledgeAwayTime m / I.dist) ≤
            2 * M * (1 + noKnowledgeAwayTime m) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        linarith
      refine le_trans hCR_le ?_
      cases hmEq : m with
      | zero =>
        simp only [noKnowledgeAwayTime]; linarith
      | succ k =>
        set n := k + 1
        have hq_lt : nkScale (2 * k + 1) < M := hscale_lt_of_succ k hmEq
        set q := nkScale (2 * k + 1)
        have hq_pos : 0 < q := by linarith [nkScale_ge_two (2 * k + 1)]
        have hTn_le : noKnowledgeAwayTime n ≤ 16 * M ^ 3 := by
          have h := (noKnowledgeAwayTime_bounds n (by omega)).1
          rw [show 2 * n - 1 = 2 * k + 1 by omega] at h
          have hq3 : q ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hq_pos.le hq_lt.le 3
          linarith
        have hprod : 2 * M * (1 + noKnowledgeAwayTime n) ≤ 2 * M + 32 * M ^ 4 := by
          have h1 : 2 * M * (1 + noKnowledgeAwayTime n) ≤ 2 * M * (1 + 16 * M ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        linarith
    · -- Subcase L2 (`S` missed in Phase 1 → `nkScale (2 * m) < M`!).
      have hpS_lt : nkScale (2 * m) < M := by
        by_contra hle
        push Not at hle
        have h1 := nk_div_le_of_le_scale (noKnowledgeAwayTime_nonneg m)
          (le_trans hdM hle) (le_trans huM hle)
        exact hvS h1
      have hCR_eq : competitiveRatio (noKnowledgeAwayCaptureTime I) (tOptAway I) =
          1 + noKnowledgeAwayMidTime m / I.dist := by
        rw [competitiveRatio_away_eq]
        simp only [noKnowledgeAwayCaptureTime, hdir]
        change (if (I.dist + I.speed * noKnowledgeAwayTime m) / (1 - I.speed) ≤
              noKnowledgeAwayDistS m then _
            else (I.dist + noKnowledgeAwayMidTime m) / (1 - I.speed)) * (1 - I.speed) / I.dist = _
        simp only [hvS, ↓reduceIte]
        field_simp [hd.ne', h1v.ne']
      rw [hCR_eq, add_le_add_iff_left]
      have hmid_nn : 0 ≤ noKnowledgeAwayMidTime m := by
        unfold noKnowledgeAwayMidTime
        linarith [noKnowledgeAwayTime_nonneg m, noKnowledgeAwayDistS_pos m,
          noKnowledgeAwayDistS_lt_R1 m]
      refine le_trans (div_le_self hmid_nn hd1) ?_
      cases hmEq : m with
      | zero =>
        simp only [noKnowledgeAwayMidTime, noKnowledgeAwayTime, noKnowledgeAwayDistR1, nkScale]
        norm_num
        nlinarith
      | succ k =>
        set n := k + 1
        rw [hmEq] at hpS_lt
        set s := nkScale (2 * n)
        have hs_pos : 0 < s := by linarith [nkScale_ge_two (2 * n)]
        have hp_eq : nkScale (2 * n + 1) = s ^ 2 := nkScale_succ (2 * n)
        have hTn_le : noKnowledgeAwayTime n ≤ 16 * s ^ 2 := by
          have h := (noKnowledgeAwayTime_bounds n (by omega)).1
          set q := nkScale (2 * n - 1)
          have hq_ge : 1 ≤ q := le_trans one_le_two (nkScale_ge_two (2 * n - 1))
          have hs_eq : s = q ^ 2 := by
            simp only [s, q]
            conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega]
            exact nkScale_succ (2 * n - 1)
          have hq3_le : q ^ 3 ≤ q ^ 4 := by
            have hq3 : 0 ≤ q ^ 3 := by positivity
            nlinarith
          have hs2 : s ^ 2 = q ^ 4 := by rw [hs_eq]; ring
          linarith
        have hD1_le : noKnowledgeAwayDistR1 n ≤ 17 * s ^ 4 := by
          unfold noKnowledgeAwayDistR1
          rw [hp_eq]
          have hTm_nn := noKnowledgeAwayTime_nonneg n
          have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
          nlinarith
        have hs2_le : s ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hs_pos.le hpS_lt.le 2
        have hs4_le : s ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ hs_pos.le hpS_lt.le 4
        unfold noKnowledgeAwayMidTime
        linarith

/-- **Theorem 9 (`\label{thm:NoKnowledgeAwayS/RAlgorithm}`, `main.tex:726-831`)**:
For every away instance `I` with `1 ≤ I.dist` and `16 ≤ M` (where
`M = max I.dist (1 / (1 - I.speed))` so `log M > e` and `log log M > 1`), Algorithm
`NoKnowledgeAway S/R` achieves `CR ≤ 1 + 64 * M^(16/3) * log M * (log log M)^(3/2)`. -/
theorem noKnowledgeAway_upper_bound (I : AwayInstance) (hd1 : 1 ≤ I.dist)
    (hM16 : 16 ≤ max I.dist (1 / (1 - I.speed))) :
    let M := max I.dist (1 / (1 - I.speed))
    competitiveRatio (noKnowledgeAwayCaptureTime I) (tOptAway I) ≤
      1 + 64 * M ^ ((16 : ℝ) / 3) * Real.log M * (Real.log (Real.log M)) ^ ((3 : ℝ) / 2) := by
  set M := max I.dist (1 / (1 - I.speed))
  have hpoly := noKnowledgeAway_poly_bound I hd1
  have hM_pos : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hlogM_ge : Real.exp 1 ≤ Real.log M := by
    have h16 : Real.log 16 ≤ Real.log M := Real.log_le_log (by norm_num) hM16
    have h16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog2 := Real.log_two_gt_d9
    have hexp1 := Real.exp_one_lt_d9
    linarith
  have hlogM1 : 1 ≤ Real.log M := le_trans (by linarith [Real.exp_one_gt_d9]) hlogM_ge
  have hloglogM1 : 1 ≤ Real.log (Real.log M) := by
    have h := Real.log_le_log (Real.exp_pos 1) hlogM_ge
    rwa [Real.log_exp] at h
  have hloglog_pow : 1 ≤ (Real.log (Real.log M)) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow hloglogM1 (by norm_num)
  have hM5_le : M ^ (5 : ℕ) ≤ M ^ ((16 : ℝ) / 3) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hM16_nn : 0 ≤ M ^ ((16 : ℝ) / 3) := by positivity
  have hstep1 : M ^ ((16 : ℝ) / 3) ≤ M ^ ((16 : ℝ) / 3) * Real.log M :=
    le_mul_of_one_le_right hM16_nn hlogM1
  have hstep2 : M ^ ((16 : ℝ) / 3) * Real.log M ≤
      M ^ ((16 : ℝ) / 3) * Real.log M * (Real.log (Real.log M)) ^ ((3 : ℝ) / 2) :=
    le_mul_of_one_le_right (mul_nonneg hM16_nn (by linarith)) hloglog_pow
  linarith

/-- Boundary witness for **Theorem 9 (`main.tex:726-736`)**: without a lower bound on `I.dist`
(e.g. `1 ≤ I.dist`), for static targets (`I.speed = 0`) with `0 < I.dist < 1`, the parameter
`M = max I.dist (1 / (1 - I.speed)) = 1` stays constant while `NoKnowledgeAway S/R` incurs
`CR = 1 + 8 / I.dist`, exceeding any prescribed bound `B : ℝ`. -/
theorem noKnowledgeAway_unbounded_small_dist (B : ℝ) :
    ∃ I : AwayInstance, I.dist < 1 ∧ I.speed = 0 ∧
      max I.dist (1 / (1 - I.speed)) = 1 ∧
      B < competitiveRatio (noKnowledgeAwayCaptureTime I) (tOptAway I) := by
  let d : ℝ := min (1 / 2) (8 / (max B 1))
  have hB1 : 1 ≤ max B 1 := le_max_right B 1
  have hd_pos : 0 < d := lt_min (by norm_num) (div_pos (by norm_num) (by linarith))
  have hd_lt1 : d < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let I : AwayInstance := ⟨⟨.right, d, 0, hd_pos, le_rfl⟩, zero_lt_one⟩
  have hhit0 : noKnowledgeAwayHitsIn I 0 := by
    simp only [noKnowledgeAwayHitsIn, I, noKnowledgeAwayTime, noKnowledgeAwayDistR1, nkScale]
    norm_num
    linarith
  have hm0 : noKnowledgeAwayCaptureIter I = 0 := by
    classical
    unfold noKnowledgeAwayCaptureIter
    exact Nat.le_zero.mp (Nat.find_min' _ hhit0)
  have hCR : competitiveRatio (noKnowledgeAwayCaptureTime I) (tOptAway I) = 1 + 8 / d := by
    rw [competitiveRatio_away_eq]
    simp only [noKnowledgeAwayCaptureTime, hm0, I,
      noKnowledgeAwayTime, noKnowledgeAwayDistS, nkScale]
    field_simp [hd_pos.ne']
    norm_num
  have h8d : max B 1 ≤ 8 / d := by
    have hd_le : d ≤ 8 / (max B 1) := min_le_right _ _
    rw [le_div_iff₀ hd_pos]
    have hmul := (le_div_iff₀ (by linarith : (0 : ℝ) < max B 1)).mp hd_le
    linarith
  refine ⟨I, hd_lt1, rfl, ?_, ?_⟩
  · simp only [I, sub_zero, div_one]
    exact max_eq_right hd_lt1.le
  · rw [hCR]
    have hB_le : B ≤ max B 1 := le_max_left B 1
    linarith

end

end Papers.arxiv_2508_04870
