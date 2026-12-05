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

public import Papers.arxiv_2508_04870.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The NoSpeed Toward Model (Section 3.1, Algorithm 5 & Theorem 5)

Formalization of Algorithm 5 (`NoSpeedToward S/R`, `main.tex:477-487`) and Theorem 5
(`\label{NSTowardS/RTheorem}`, `main.tex:489-511`) from Khaled Jawhar and Evangelos Kranakis,
*Linear Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model*
(`arXiv:2508.04870`).

## Main definitions

- `noSpeedTowardTraj`: common `1`-Lipschitz trajectory of Algorithm 5 (move right to `+d`,
  then reverse left at unit speed).
- `noSpeedTowardAlg`: packaged `NoSpeedTowardAlgorithm d hd` witnessing Algorithm 5.

## Main results

- `noSpeedToward_upper_bound`: Theorem 5 upper bound (`\label{NSTowardS/RTheorem}`,
  `main.tex:489-492`): Algorithm 5 has competitive ratio at most `3` for every `d > 0` and
  every target speed `v ≥ 0` (including `v ≥ 2`, where a left-side target overtakes both
  co-located robots before time `d` with ratio `(v + 1) / (v - 1) ≤ 3`).
- `noSpeedToward_lower_bound`: Theorem 5 optimality (`\label{NSTowardS/RTheorem}`,
  `main.tex:501-510`): every causal `NoSpeedTowardAlgorithm d hd` incurs competitive ratio
  at least `3` (proved both at `v = 0` and, via `noSpeedToward_lower_bound_pos_speed`, as a
  supremum over strictly positive speeds `v > 0`).
-/

namespace Papers.arxiv_2508_04870

public section

/-- Common trajectory of both robots in Algorithm 5 (`NoSpeedToward S/R`, `main.tex:477-487`):
move right at unit speed to `+d`, then reverse and move left at unit speed. -/
noncomputable def noSpeedTowardTraj (d : ℝ) (hd : 0 < d) : RobotTrajectory where
  pos := fun t ↦ if t ≤ d then 1 * t + 0 else (-1) * t + 2 * d
  lip := lipschitzWith_one_ite_le _ _ d
    (lipschitzWith_one_affine 1 0 (by norm_num))
    (lipschitzWith_one_affine (-1) (2 * d) (by norm_num)) (by ring)
  start_zero := by simp [hd.le]

/-- Exact capture time of Algorithm 5 on any toward instance `I`.
For `I.dir = .left` and `I.speed ≥ 2`, the target overtakes the co-located robots from
behind at time `d / (v - 1) ≤ d`. -/
@[expose] noncomputable def noSpeedTowardCaptureTime (I : TargetInstance) : ℝ :=
  match I.dir with
  | .right => I.dist / (1 + I.speed)
  | .left => if I.speed < 2 then 3 * I.dist / (1 + I.speed) else I.dist / (I.speed - 1)

/-- Algorithm 5 packaged as a causal `NoSpeedTowardAlgorithm d hd`. -/
noncomputable def noSpeedTowardAlg (d : ℝ) (hd : 0 < d) : NoSpeedTowardAlgorithm d hd where
  preS := noSpeedTowardTraj d hd
  preR := noSpeedTowardTraj d hd
  trajS := fun _ _ ↦ noSpeedTowardTraj d hd
  trajR := fun _ _ ↦ noSpeedTowardTraj d hd
  causal := fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩
  captureTime := fun I _ ↦ noSpeedTowardCaptureTime I
  captures := fun I hI ↦ by
    have hv0 : 0 ≤ I.speed := I.speed_nonneg
    have h1v : 0 < 1 + I.speed := by linarith
    cases hdir : I.dir with
    | right =>
      have hT_nonneg : 0 ≤ I.dist / (1 + I.speed) := div_nonneg I.dist_pos.le h1v.le
      have hT_le : I.dist / (1 + I.speed) ≤ d := by
        rw [div_le_iff₀ h1v, hI]
        nlinarith
      refine ⟨?_, ?_, ?_⟩
      · simp [noSpeedTowardCaptureTime, hdir, hT_nonneg]
      · simp only [noSpeedTowardTraj, noSpeedTowardCaptureTime, hdir, hT_le, ↓reduceIte,
          targetPosToward_right I hdir]
        field_simp [h1v.ne']
        ring
      · simp only [noSpeedTowardTraj, noSpeedTowardCaptureTime, hdir, hT_le, ↓reduceIte,
          targetPosToward_right I hdir]
        field_simp [h1v.ne']
        ring
    | left =>
      by_cases hv2 : I.speed < 2
      · have hT_nonneg : 0 ≤ 3 * I.dist / (1 + I.speed) :=
          div_nonneg (by linarith [I.dist_pos]) h1v.le
        have hT_gt : d < 3 * I.dist / (1 + I.speed) := by
          rw [lt_div_iff₀ h1v, hI]
          nlinarith
        refine ⟨?_, ?_, ?_⟩
        · simp [noSpeedTowardCaptureTime, hdir, hv2, hT_nonneg]
        · simp only [noSpeedTowardTraj, noSpeedTowardCaptureTime, hdir, hv2, ↓reduceIte,
            not_le.mpr hT_gt, targetPosToward_left I hdir]
          rw [hI]
          field_simp [h1v.ne']
          ring
        · simp only [noSpeedTowardTraj, noSpeedTowardCaptureTime, hdir, hv2, ↓reduceIte,
            not_le.mpr hT_gt, targetPosToward_left I hdir]
          rw [hI]
          field_simp [h1v.ne']
          ring
      · push Not at hv2
        have hv1 : 0 < I.speed - 1 := by linarith
        have hT_nonneg : 0 ≤ I.dist / (I.speed - 1) := div_nonneg I.dist_pos.le hv1.le
        have hT_le : I.dist / (I.speed - 1) ≤ d := by
          rw [div_le_iff₀ hv1, hI]
          nlinarith
        refine ⟨?_, ?_, ?_⟩
        · simp [noSpeedTowardCaptureTime, hdir, not_lt.mpr hv2, hT_nonneg]
        · simp only [noSpeedTowardTraj, noSpeedTowardCaptureTime, hdir, not_lt.mpr hv2,
            hT_le, ↓reduceIte, targetPosToward_left I hdir]
          field_simp [hv1.ne']
          ring
        · simp only [noSpeedTowardTraj, noSpeedTowardCaptureTime, hdir, not_lt.mpr hv2,
            hT_le, ↓reduceIte, targetPosToward_left I hdir]
          field_simp [hv1.ne']
          ring

/-- **Theorem 5 upper bound (`\label{NSTowardS/RTheorem}`, `main.tex:489-492`)**:
Algorithm 5 (`NoSpeedToward S/R`) achieves competitive ratio at most `3` for every `d > 0`,
every direction, and every target speed `v ≥ 0`. -/
theorem noSpeedToward_upper_bound {d : ℝ} (hd : 0 < d) (I : TargetInstance) (hI : I.dist = d) :
    competitiveRatio ((noSpeedTowardAlg d hd).captureTime I hI) (tOptToward I) ≤ 3 := by
  have h1v : 0 < 1 + I.speed := by linarith [I.speed_nonneg]
  have hopt : 0 < tOptToward I := tOptToward_pos I
  cases hdir : I.dir with
  | right =>
    have hEq : competitiveRatio ((noSpeedTowardAlg d hd).captureTime I hI) (tOptToward I) = 1 := by
      rw [competitiveRatio_toward_eq]
      simp only [noSpeedTowardAlg, noSpeedTowardCaptureTime, hdir]
      field_simp [h1v.ne', I.dist_pos.ne']
    linarith
  | left =>
    by_cases hv2 : I.speed < 2
    · have hEq :
          competitiveRatio ((noSpeedTowardAlg d hd).captureTime I hI) (tOptToward I) = 3 := by
        rw [competitiveRatio_toward_eq]
        simp only [noSpeedTowardAlg, noSpeedTowardCaptureTime, hdir, hv2, ↓reduceIte]
        field_simp [h1v.ne', I.dist_pos.ne']
      linarith
    · push Not at hv2
      have hv1 : 0 < I.speed - 1 := by linarith
      have hEq :
          competitiveRatio ((noSpeedTowardAlg d hd).captureTime I hI) (tOptToward I) =
            (1 + I.speed) / (I.speed - 1) := by
        rw [competitiveRatio_toward_eq]
        simp only [noSpeedTowardAlg, noSpeedTowardCaptureTime, hdir, not_lt.mpr hv2, ↓reduceIte]
        field_simp [h1v.ne', hv1.ne', I.dist_pos.ne']
      rw [hEq, div_le_iff₀ hv1]
      linarith

/-- Non-vacuity and sharpness of Theorem 5: Algorithm 5 attains competitive ratio `3` on a
left-moving static target. -/
theorem noSpeedToward_attains_three {d : ℝ} (hd : 0 < d) :
    let I : TargetInstance := ⟨.left, d, 0, hd, le_rfl⟩
    competitiveRatio ((noSpeedTowardAlg d hd).captureTime I rfl) (tOptToward I) = 3 := by
  dsimp only
  rw [competitiveRatio_toward_eq]
  simp only [noSpeedTowardAlg, noSpeedTowardCaptureTime]
  norm_num
  field_simp [hd.ne']

/-- Helper: if two trajectories agree on `[0, t₁)` with `0 < t₁`, then by continuity they
agree at `t₁`. -/
private theorem eq_at_of_eq_on_Ico {p q : RobotTrajectory} {t₁ : ℝ} (ht₁ : 0 < t₁)
    (heq : ∀ s, 0 ≤ s → s < t₁ → p.pos s = q.pos s) :
    p.pos t₁ = q.pos t₁ := by
  by_contra hne
  have hpos : 0 < |p.pos t₁ - q.pos t₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ := min (t₁ / 2) (|p.pos t₁ - q.pos t₁| / 3)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hs0 : 0 ≤ t₁ - δ := by
    have : δ ≤ t₁ / 2 := min_le_left _ _
    linarith
  have hs1 : t₁ - δ < t₁ := by linarith
  have heq_s : p.pos (t₁ - δ) = q.pos (t₁ - δ) := heq (t₁ - δ) hs0 hs1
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

/-- **Theorem 5 lower bound (`\label{NSTowardS/RTheorem}`, `main.tex:501-510`)**:
Every causal `NoSpeedTowardAlgorithm d hd` has an instance `I` with `I.dist = d` (and
`I.speed = 0`) whose competitive ratio is at least `3`. -/
theorem noSpeedToward_lower_bound {d : ℝ} (hd : 0 < d) (A : NoSpeedTowardAlgorithm d hd) :
    ∃ (I : TargetInstance) (hI : I.dist = d),
      3 ≤ competitiveRatio (A.captureTime I hI) (tOptToward I) := by
  let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ (d ≤ |A.preS.pos t| ∨ d ≤ |A.preR.pos t|) }
  have hS_nonempty : S.Nonempty := by
    let I₀ : TargetInstance := ⟨.right, d, 0, hd, le_rfl⟩
    let T₀ := A.captureTime I₀ rfl
    have hcap₀ := A.captures I₀ rfl
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hno : ∀ s, 0 ≤ s → s ≤ T₀ →
        A.preS.pos s ≠ targetPosToward I₀ s ∧ A.preR.pos s ≠ targetPosToward I₀ s := by
      intro s hs _
      have hnot : s ∉ S := by rw [hemp]; exact Set.notMem_empty s
      simp only [S, Set.mem_ofPred_eq, not_and, not_or, not_le] at hnot
      obtain ⟨hSlt, hRlt⟩ := hnot hs
      refine ⟨?_, ?_⟩
      · intro heq
        have : targetPosToward I₀ s = d := by
          rw [targetPosToward_right I₀ rfl]; simp [I₀]
        rw [this] at heq
        rw [heq, abs_of_pos hd] at hSlt
        exact lt_irrefl d hSlt
      · intro heq
        have : targetPosToward I₀ s = d := by
          rw [targetPosToward_right I₀ rfl]; simp [I₀]
        rw [this] at heq
        rw [heq, abs_of_pos hd] at hRlt
        exact lt_irrefl d hRlt
    have hc := A.causal I₀ rfl T₀ hcap₀.1 hno
    have hpos : A.preS.pos T₀ = targetPosToward I₀ T₀ := hc.1.symm.trans hcap₀.2.1
    exact (hno T₀ hcap₀.1 le_rfl).1 hpos
  have hS_bdd : ∀ t ∈ S, d ≤ t := by
    intro t ⟨ht0, hmax⟩
    rcases hmax with hS | hR
    · exact le_trans hS (A.preS.abs_pos_le ht0)
    · exact le_trans hR (A.preR.abs_pos_le ht0)
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { t : ℝ | 0 ≤ t } := isClosed_Ici
    have h2 : IsClosed { t : ℝ | d ≤ |A.preS.pos t| } :=
      isClosed_le continuous_const (continuous_abs.comp A.preS.continuous)
    have h3 : IsClosed { t : ℝ | d ≤ |A.preR.pos t| } :=
      isClosed_le continuous_const (continuous_abs.comp A.preR.continuous)
    exact h1.inter (h2.union h3)
  let t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_nonempty ⟨d, hS_bdd⟩
  have hd_le_t₁ : d ≤ t₁ := hS_bdd t₁ ht₁_mem
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hd hd_le_t₁
  have hstrict : ∀ s, 0 ≤ s → s < t₁ → |A.preS.pos s| < d ∧ |A.preR.pos s| < d := by
    intro s hs hlt
    have hnot : s ∉ S := fun hmem ↦ not_le.mpr hlt (csInf_le ⟨d, hS_bdd⟩ hmem)
    simp only [S, Set.mem_ofPred_eq, not_and, not_or, not_le] at hnot
    exact hnot hs
  -- Helper proving the lower bound once one robot reaches `±d` at time `t₁`.
  have hfinish : ∀ (p_pre : RobotTrajectory)
      (p_traj : (I : TargetInstance) → I.dist = d → RobotTrajectory)
      (hc_proj : ∀ I hI t, 0 ≤ t →
        (∀ s, 0 ≤ s → s ≤ t → A.preS.pos s ≠ targetPosToward I s ∧
          A.preR.pos s ≠ targetPosToward I s) → (p_traj I hI).pos t = p_pre.pos t)
      (hcap_proj : ∀ I hI, (p_traj I hI).pos (A.captureTime I hI) =
        targetPosToward I (A.captureTime I hI)),
      d ≤ |p_pre.pos t₁| →
      ∃ (I : TargetInstance) (hI : I.dist = d),
        3 ≤ competitiveRatio (A.captureTime I hI) (tOptToward I) := by
    intro p_pre p_traj hc_proj hcap_proj hreach
    let σ : Direction := if 0 ≤ p_pre.pos t₁ then .left else .right
    let I : TargetInstance := ⟨σ, d, 0, hd, le_rfl⟩
    refine ⟨I, rfl, ?_⟩
    have hT := A.captureTime I rfl
    have hT0 : 0 ≤ A.captureTime I rfl := (A.captures I rfl).1
    have hno_lt : ∀ s, 0 ≤ s → s < t₁ →
        A.preS.pos s ≠ targetPosToward I s ∧ A.preR.pos s ≠ targetPosToward I s := by
      intro s hs hlt
      obtain ⟨hSlt, hRlt⟩ := hstrict s hs hlt
      have habT : |targetPosToward I s| = d := by
        rw [abs_targetPosToward_eq]; simp [I, abs_of_pos hd]
      exact ⟨fun h ↦ by rw [h, habT] at hSlt; exact lt_irrefl d hSlt,
             fun h ↦ by rw [h, habT] at hRlt; exact lt_irrefl d hRlt⟩
    have hT_ge : t₁ ≤ A.captureTime I rfl := by
      by_contra hlt
      push Not at hlt
      have hc := A.causal I rfl (A.captureTime I rfl) hT0
        (fun s hs hle ↦ hno_lt s hs (lt_of_le_of_lt hle hlt))
      have hmeet : A.preS.pos (A.captureTime I rfl) = targetPosToward I (A.captureTime I rfl) :=
        hc.1.symm.trans (A.captures I rfl).2.1
      exact (hno_lt (A.captureTime I rfl) hT0 hlt).1 hmeet
    have heq_t₁ : (p_traj I rfl).pos t₁ = p_pre.pos t₁ :=
      eq_at_of_eq_on_Ico ht₁_pos fun s hs hlt ↦
        hc_proj I rfl s hs fun u hu hle ↦ hno_lt u hu (lt_of_le_of_lt hle hlt)
    have hmeet_T : (p_traj I rfl).pos (A.captureTime I rfl) =
        targetPosToward I (A.captureTime I rfl) :=
      hcap_proj I rfl
    have hsep : 2 * d ≤ |(p_traj I rfl).pos (A.captureTime I rfl) - (p_traj I rfl).pos t₁| := by
      rw [heq_t₁, hmeet_T]
      by_cases hp : 0 ≤ p_pre.pos t₁
      · have hpos : d ≤ p_pre.pos t₁ := by rwa [abs_of_nonneg hp] at hreach
        have hσ : targetPosToward I (A.captureTime I rfl) = -d := by
          rw [targetPosToward_left I (by simp [I, σ, hp])]; simp [I]
        rw [hσ, abs_of_nonpos (by linarith)]
        linarith
      · push Not at hp
        have hneg : p_pre.pos t₁ ≤ -d := by
          rw [abs_of_neg hp] at hreach; linarith
        have hσ : targetPosToward I (A.captureTime I rfl) = d := by
          rw [targetPosToward_right I (by simp [I, σ, not_le.mpr hp])]; simp [I]
        rw [hσ, abs_of_nonneg (by linarith)]
        linarith
    have hlip := (p_traj I rfl).abs_sub_le (A.captureTime I rfl) t₁
    rw [abs_of_nonneg (sub_nonneg.mpr hT_ge)] at hlip
    have hT_ge_3d : 3 * d ≤ A.captureTime I rfl := by linarith
    rw [le_competitiveRatio_toward_iff]
    simp only [I, add_zero, mul_one]
    linarith
  rcases ht₁_mem.2 with hSreach | hRreach
  · exact hfinish A.preS A.trajS (fun I hI t ht hno ↦ (A.causal I hI t ht hno).1)
      (fun I hI ↦ (A.captures I hI).2.1) hSreach
  · exact hfinish A.preR A.trajR (fun I hI t ht hno ↦ (A.causal I hI t ht hno).2)
      (fun I hI ↦ (A.captures I hI).2.2) hRreach

/-- Strictly positive speed variant of Theorem 5's lower bound: for every `ε > 0`, every
causal `NoSpeedTowardAlgorithm d hd` incurs competitive ratio at least `3 - ε` on some
instance with `I.dist = d` and strictly positive speed `0 < I.speed`. -/
theorem noSpeedToward_lower_bound_pos_speed {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (A : NoSpeedTowardAlgorithm d hd) :
    ∃ (I : TargetInstance) (hI : I.dist = d), 0 < I.speed ∧
      3 - ε ≤ competitiveRatio (A.captureTime I hI) (tOptToward I) := by
  let δ := min (d / 2) (d * ε / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_lt : δ < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdδ_pos : 0 < d - δ := sub_pos.mpr hδ_lt
  let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ (d - δ ≤ |A.preS.pos t| ∨ d - δ ≤ |A.preR.pos t|) }
  by_cases hS_ne : S.Nonempty
  · have hS_bdd : ∀ t ∈ S, d - δ ≤ t := by
      intro t ⟨ht0, hmax⟩
      rcases hmax with hS | hR
      · exact le_trans hS (A.preS.abs_pos_le ht0)
      · exact le_trans hR (A.preR.abs_pos_le ht0)
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter
        ((isClosed_le continuous_const (continuous_abs.comp A.preS.continuous)).union
         (isClosed_le continuous_const (continuous_abs.comp A.preR.continuous)))
    let t₁ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne ⟨d - δ, hS_bdd⟩
    have hdδ_le_t₁ : d - δ ≤ t₁ := hS_bdd t₁ ht₁_mem
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hdδ_pos hdδ_le_t₁
    have hstrict : ∀ s, 0 ≤ s → s < t₁ → |A.preS.pos s| < d - δ ∧ |A.preR.pos s| < d - δ := by
      intro s hs hlt
      have hnot : s ∉ S := fun hmem ↦ not_le.mpr hlt (csInf_le ⟨d - δ, hS_bdd⟩ hmem)
      simp only [S, Set.mem_ofPred_eq, not_and, not_or, not_le] at hnot
      exact hnot hs
    let v := δ / (2 * (t₁ + 1))
    have hv_pos : 0 < v := div_pos hδ_pos (by linarith)
    have hvt₁ : v * t₁ < δ := by
      simp only [v]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    have hfinish : ∀ (p_pre : RobotTrajectory)
        (p_traj : (I : TargetInstance) → I.dist = d → RobotTrajectory)
        (hc_proj : ∀ I hI t, 0 ≤ t →
          (∀ s, 0 ≤ s → s ≤ t → A.preS.pos s ≠ targetPosToward I s ∧
            A.preR.pos s ≠ targetPosToward I s) → (p_traj I hI).pos t = p_pre.pos t)
        (hcap_proj : ∀ I hI, (p_traj I hI).pos (A.captureTime I hI) =
          targetPosToward I (A.captureTime I hI)),
        d - δ ≤ |p_pre.pos t₁| →
        ∃ (I : TargetInstance) (hI : I.dist = d), 0 < I.speed ∧
          3 - ε ≤ competitiveRatio (A.captureTime I hI) (tOptToward I) := by
      intro p_pre p_traj hc_proj hcap_proj hreach
      let σ : Direction := if 0 ≤ p_pre.pos t₁ then .left else .right
      let I : TargetInstance := ⟨σ, d, v, hd, hv_pos.le⟩
      refine ⟨I, rfl, hv_pos, ?_⟩
      have hT0 : 0 ≤ A.captureTime I rfl := (A.captures I rfl).1
      have hno_lt : ∀ s, 0 ≤ s → s ≤ t₁ →
          A.preS.pos s ≠ targetPosToward I s ∧ A.preR.pos s ≠ targetPosToward I s := by
        intro s hs hle
        have hTdist : d - δ < |targetPosToward I s| := by
          have hvs : v * s ≤ v * t₁ := mul_le_mul_of_nonneg_left hle hv_pos.le
          have hpos_inner : 0 < d - v * s := by linarith
          rw [abs_targetPosToward_eq]
          simp only [I, abs_of_pos hpos_inner]
          linarith
        rcases eq_or_lt_of_le hle with rfl | hlt
        · have hS_le : |A.preS.pos t₁| ≤ d - δ := by
            by_contra hgt
            push Not at hgt
            -- Use left-continuity at t₁: |p s| < d - δ for s < t₁ implies |p t₁| ≤ d - δ.
            have hlim : |A.preS.pos t₁| ≤ d - δ := by
              by_contra hbad
              push Not at hbad
              let η := min (t₁ / 2) ((|A.preS.pos t₁| - (d - δ)) / 2)
              have hη : 0 < η := lt_min (by linarith) (by linarith)
              have hs0 : 0 ≤ t₁ - η := by
                have : η ≤ t₁ / 2 := min_le_left _ _; linarith
              have hlt' := (hstrict (t₁ - η) hs0 (by linarith)).1
              have hlip := A.preS.abs_sub_le t₁ (t₁ - η)
              rw [sub_sub_cancel, abs_of_pos hη] at hlip
              have htri := abs_sub_abs_le_abs_sub (A.preS.pos t₁) (A.preS.pos (t₁ - η))
              have hη2 : η ≤ (|A.preS.pos t₁| - (d - δ)) / 2 := min_le_right _ _
              linarith
            linarith
          have hR_le : |A.preR.pos t₁| ≤ d - δ := by
            by_contra hbad
            push Not at hbad
            let η := min (t₁ / 2) ((|A.preR.pos t₁| - (d - δ)) / 2)
            have hη : 0 < η := lt_min (by linarith) (by linarith)
            have hs0 : 0 ≤ t₁ - η := by
              have : η ≤ t₁ / 2 := min_le_left _ _; linarith
            have hlt' := (hstrict (t₁ - η) hs0 (by linarith)).2
            have hlip := A.preR.abs_sub_le t₁ (t₁ - η)
            rw [sub_sub_cancel, abs_of_pos hη] at hlip
            have htri := abs_sub_abs_le_abs_sub (A.preR.pos t₁) (A.preR.pos (t₁ - η))
            have hη2 : η ≤ (|A.preR.pos t₁| - (d - δ)) / 2 := min_le_right _ _
            linarith
          exact ⟨fun h ↦ by rw [h] at hS_le; linarith,
                 fun h ↦ by rw [h] at hR_le; linarith⟩
        · obtain ⟨hSlt, hRlt⟩ := hstrict s hs hlt
          exact ⟨fun h ↦ by rw [h] at hSlt; linarith,
                 fun h ↦ by rw [h] at hRlt; linarith⟩
      have hT_ge : t₁ ≤ A.captureTime I rfl := by
        by_contra hlt
        push Not at hlt
        have hc := A.causal I rfl (A.captureTime I rfl) hT0
          (fun s hs hle ↦ hno_lt s hs (le_trans hle hlt.le))
        have hmeet : A.preS.pos (A.captureTime I rfl) =
            targetPosToward I (A.captureTime I rfl) :=
          hc.1.symm.trans (A.captures I rfl).2.1
        exact (hno_lt (A.captureTime I rfl) hT0 hlt.le).1 hmeet
      have heq_t₁ : (p_traj I rfl).pos t₁ = p_pre.pos t₁ :=
        hc_proj I rfl t₁ ht₁_pos.le hno_lt
      have hmeet_T := hcap_proj I rfl
      have hlip := (p_traj I rfl).abs_sub_le (A.captureTime I rfl) t₁
      rw [abs_of_nonneg (sub_nonneg.mpr hT_ge)] at hlip
      have hbound : (1 + v) * A.captureTime I rfl ≥ 3 * d - 2 * δ := by
        by_cases hp : 0 ≤ p_pre.pos t₁
        · have hpos : d - δ ≤ p_pre.pos t₁ := by rwa [abs_of_nonneg hp] at hreach
          have hσ : targetPosToward I (A.captureTime I rfl) = -d + v * A.captureTime I rfl := by
            rw [targetPosToward_left I (by simp [I, σ, hp])]
          have hlow : (p_traj I rfl).pos t₁ - (p_traj I rfl).pos (A.captureTime I rfl) ≤
              A.captureTime I rfl - t₁ := by
            have := (abs_le.mp hlip).1; linarith
          rw [heq_t₁, hmeet_T, hσ] at hlow
          linarith
        · push Not at hp
          have hneg : p_pre.pos t₁ ≤ -(d - δ) := by
            rw [abs_of_neg hp] at hreach; linarith
          have hσ : targetPosToward I (A.captureTime I rfl) = d - v * A.captureTime I rfl := by
            rw [targetPosToward_right I (by simp [I, σ, not_le.mpr hp])]
          have hhi : (p_traj I rfl).pos (A.captureTime I rfl) - (p_traj I rfl).pos t₁ ≤
              A.captureTime I rfl - t₁ := (abs_le.mp hlip).2
          rw [heq_t₁, hmeet_T, hσ] at hhi
          linarith
      have h1v : 0 < 1 + v := by linarith
      have hδ_eps : 2 * δ ≤ d * ε := by
        have : δ ≤ d * ε / 4 := min_le_right _ _
        linarith
      rw [le_competitiveRatio_toward_iff]
      simp only [I]
      nlinarith
    rcases ht₁_mem.2 with hSreach | hRreach
    · exact hfinish A.preS A.trajS (fun I hI t ht hno ↦ (A.causal I hI t ht hno).1)
        (fun I hI ↦ (A.captures I hI).2.1) hSreach
    · exact hfinish A.preR A.trajR (fun I hI t ht hno ↦ (A.causal I hI t ht hno).2)
        (fun I hI ↦ (A.captures I hI).2.2) hRreach
  · -- Neither robot ever reaches distance `d - δ`; pick tiny `v = δ / (3 * d)`!
    rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    let v := δ / (3 * d)
    have hv_pos : 0 < v := div_pos hδ_pos (by linarith)
    let I : TargetInstance := ⟨.right, d, v, hd, hv_pos.le⟩
    refine ⟨I, rfl, hv_pos, ?_⟩
    have hT0 : 0 ≤ A.captureTime I rfl := (A.captures I rfl).1
    have hT_ge : δ / v ≤ A.captureTime I rfl := by
      by_contra hlt
      push Not at hlt
      have hno : ∀ s, 0 ≤ s → s ≤ A.captureTime I rfl →
          A.preS.pos s ≠ targetPosToward I s ∧ A.preR.pos s ≠ targetPosToward I s := by
        intro s hs hle
        have hnot : s ∉ S := by rw [hS_ne]; exact Set.notMem_empty s
        simp only [S, Set.mem_ofPred_eq, not_and, not_or, not_le] at hnot
        obtain ⟨hSlt, hRlt⟩ := hnot hs
        have hvs : v * s < δ := by
          have : s < δ / v := lt_of_le_of_lt hle hlt
          rwa [lt_div_iff₀ hv_pos, mul_comm] at this
        have hTval : targetPosToward I s = d - v * s := by
          rw [targetPosToward_right I rfl]
        have hpos : 0 < d - v * s := by linarith
        refine ⟨?_, ?_⟩
        · intro h
          rw [h, hTval, abs_of_pos hpos] at hSlt
          linarith
        · intro h
          rw [h, hTval, abs_of_pos hpos] at hRlt
          linarith
      have hc := A.causal I rfl (A.captureTime I rfl) hT0 hno
      have hmeet : A.preS.pos (A.captureTime I rfl) = targetPosToward I (A.captureTime I rfl) :=
        hc.1.symm.trans (A.captures I rfl).2.1
      exact (hno (A.captureTime I rfl) hT0 le_rfl).1 hmeet
    have hδv : δ / v = 3 * d := by
      simp only [v]
      field_simp [hδ_pos.ne', hd.ne']
    have h1v : 0 < 1 + v := by linarith
    rw [le_competitiveRatio_toward_iff]
    simp only [I]
    rw [hδv] at hT_ge
    nlinarith

end

end Papers.arxiv_2508_04870
