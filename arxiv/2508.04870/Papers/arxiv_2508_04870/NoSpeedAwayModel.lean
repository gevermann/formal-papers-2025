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
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The NoSpeed Away Model: Lower Bound and Algorithm 6 Trajectories (Section 3.2)

Formalization of Theorem 7 and the causal `1`-Lipschitz S/R trajectory construction for
Algorithm 6 (`NoSpeedAway S/R`) from Section 3.2 of Khaled Jawhar and Evangelos Kranakis,
*Linear Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model*
(`arXiv:2508.04870`, `main.tex:515-662`).

## Main definitions

- `guessSpeed`: guessed target speed `v_k = 1 - 2^(-f k)`.
- `noSpeedAwayUnitTime`, `noSpeedAwayUnitDistS`, `noSpeedAwayUnitDistR1`,
  `noSpeedAwayUnitMidTime`, `noSpeedAwayUnitDistR2`: unit-distance iteration schedule.
- `noSpeedAwayPreS`, `noSpeedAwayPreR`: genuine `1`-Lipschitz pre-detection trajectories.
- `noSpeedAwayCaptureIter`, `noSpeedAwayCaptureTime`: exact capture iteration and capture time.

## Main results

- `noSpeedAway_lower_bound`: Theorem 7 (`\label{thm:NoSpeedAwayS/RAlgorithmLB}`,
  `main.tex:637-662`), proving every causal `NoSpeedAwayAlgorithm d hd` incurs competitive ratio
  at least `1 + 2 / (1 - v) - ε` for every `v ∈ [0, 1)` and `ε > 0`.
- `noSpeedAway_captures`: soundness of Algorithm 6 with genuine `1`-Lipschitz S/R trajectories
  respecting the S/R communication constraint across all target sides and speeds `0 ≤ v < 1`.
-/

namespace Papers.arxiv_2508_04870

public section

/-! ### Theorem 7: Lower Bound for the NoSpeed Away Model -/

private theorem eq_at_of_eq_on_Ico_away {p q : RobotTrajectory} {t₁ : ℝ} (ht₁ : 0 < t₁)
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

/-- Helper: if a `1`-Lipschitz trajectory has `|p.pos s| < d / (1 - v)`, then it cannot
equal `targetPosAway I s` at time `s ≥ 0`. -/
private theorem ne_targetPosAway_of_abs_lt {I : AwayInstance} {p : RobotTrajectory} {s : ℝ}
    (hs : 0 ≤ s) (hlt : |p.pos s| < tOptAway I) :
    p.pos s ≠ targetPosAway I s := by
  intro heq
  have hle : tOptAway I ≤ s := tOptAway_le_meetTime I p hs heq
  have hT_ge : tOptAway I ≤ |targetPosAway I s| := tOptAway_le_abs_targetPosAway I hs hle
  rw [← heq] at hT_ge
  linarith

/-- **Theorem 7 (`\label{thm:NoSpeedAwayS/RAlgorithmLB}`, `main.tex:637-662`)**:
For every known initial distance `d > 0`, every causal `NoSpeedAwayAlgorithm d hd`, every
away speed `v ∈ [0, 1)`, and every `ε > 0`, there is an away instance with distance `d` and
speed `v` whose competitive ratio is at least `1 + 2 / (1 - v) - ε`. -/
theorem noSpeedAway_lower_bound {d v ε : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hε : 0 < ε) (A : NoSpeedAwayAlgorithm d hd) :
    ∃ (I : AwayInstance) (hI : I.dist = d), I.speed = v ∧
      1 + 2 / (1 - v) - ε ≤ competitiveRatio (A.captureTime I hI) (tOptAway I) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  let δ := min (d / (2 * (1 - v))) (d * ε / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hd (by linarith)) (by positivity)
  have hδ_lt : δ < d / (1 - v) := by
    have hle : δ ≤ d / (2 * (1 - v)) := min_le_left _ _
    have hhalf : d / (2 * (1 - v)) < d / (1 - v) := by
      rw [div_lt_div_iff₀ (by linarith) h1v]; nlinarith
    linarith
  let X := d / (1 - v) - δ
  have hX_pos : 0 < X := sub_pos.mpr hδ_lt
  have hX_lt : X < d / (1 - v) := by simp only [X]; linarith
  let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ (X ≤ |A.preS.pos t| ∨ X ≤ |A.preR.pos t|) }
  have hS_nonempty : S.Nonempty := by
    let I₀ : AwayInstance := ⟨⟨.right, d, v, hd, hv0⟩, hv1⟩
    let T₀ := A.captureTime I₀ rfl
    have hcap₀ := A.captures I₀ rfl
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hno : ∀ s, 0 ≤ s → s ≤ T₀ →
        A.preS.pos s ≠ targetPosAway I₀ s ∧ A.preR.pos s ≠ targetPosAway I₀ s := by
      intro s hs _
      have hnot : s ∉ S := by rw [hemp]; exact Set.notMem_empty s
      simp only [S, Set.mem_ofPred_eq, not_and, not_or, not_le] at hnot
      obtain ⟨hSlt, hRlt⟩ := hnot hs
      have hopt : tOptAway I₀ = d / (1 - v) := rfl
      exact ⟨ne_targetPosAway_of_abs_lt hs (by rw [hopt]; linarith),
             ne_targetPosAway_of_abs_lt hs (by rw [hopt]; linarith)⟩
    have hc := A.causal I₀ rfl T₀ hcap₀.1 hno
    exact (hno T₀ hcap₀.1 le_rfl).1 (hc.1.symm.trans hcap₀.2.1)
  have hS_bdd : ∀ t ∈ S, X ≤ t := by
    intro t ⟨ht0, hmax⟩
    rcases hmax with hS | hR
    · exact le_trans hS (A.preS.abs_pos_le ht0)
    · exact le_trans hR (A.preR.abs_pos_le ht0)
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter
      ((isClosed_le continuous_const (continuous_abs.comp A.preS.continuous)).union
       (isClosed_le continuous_const (continuous_abs.comp A.preR.continuous)))
  let t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_nonempty ⟨X, hS_bdd⟩
  have hX_le_t₁ : X ≤ t₁ := hS_bdd t₁ ht₁_mem
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hX_pos hX_le_t₁
  have hstrict : ∀ s, 0 ≤ s → s < t₁ → |A.preS.pos s| < X ∧ |A.preR.pos s| < X := by
    intro s hs hlt
    have hnot : s ∉ S := fun hmem ↦ not_le.mpr hlt (csInf_le ⟨X, hS_bdd⟩ hmem)
    simp only [S, Set.mem_ofPred_eq, not_and, not_or, not_le] at hnot
    exact hnot hs
  have hfinish : ∀ (p_pre : RobotTrajectory)
      (p_traj : (I : AwayInstance) → I.dist = d → RobotTrajectory)
      (hc_proj : ∀ I hI t, 0 ≤ t →
        (∀ s, 0 ≤ s → s ≤ t → A.preS.pos s ≠ targetPosAway I s ∧
          A.preR.pos s ≠ targetPosAway I s) → (p_traj I hI).pos t = p_pre.pos t)
      (hcap_proj : ∀ I hI, (p_traj I hI).pos (A.captureTime I hI) =
        targetPosAway I (A.captureTime I hI)),
      X ≤ |p_pre.pos t₁| →
      ∃ (I : AwayInstance) (hI : I.dist = d), I.speed = v ∧
        1 + 2 / (1 - v) - ε ≤ competitiveRatio (A.captureTime I hI) (tOptAway I) := by
    intro p_pre p_traj hc_proj hcap_proj hreach
    let σ : Direction := if 0 ≤ p_pre.pos t₁ then .left else .right
    let I : AwayInstance := ⟨⟨σ, d, v, hd, hv0⟩, hv1⟩
    refine ⟨I, rfl, rfl, ?_⟩
    have hT0 : 0 ≤ A.captureTime I rfl := (A.captures I rfl).1
    have hopt : tOptAway I = d / (1 - v) := rfl
    have hno_lt : ∀ s, 0 ≤ s → s < t₁ →
        A.preS.pos s ≠ targetPosAway I s ∧ A.preR.pos s ≠ targetPosAway I s := by
      intro s hs hlt
      obtain ⟨hSlt, hRlt⟩ := hstrict s hs hlt
      exact ⟨ne_targetPosAway_of_abs_lt hs (by rw [hopt]; linarith),
             ne_targetPosAway_of_abs_lt hs (by rw [hopt]; linarith)⟩
    have hT_ge : t₁ ≤ A.captureTime I rfl := by
      by_contra hlt
      push Not at hlt
      have hc := A.causal I rfl (A.captureTime I rfl) hT0
        (fun s hs hle ↦ hno_lt s hs (lt_of_le_of_lt hle hlt))
      have hmeet : A.preS.pos (A.captureTime I rfl) = targetPosAway I (A.captureTime I rfl) :=
        hc.1.symm.trans (A.captures I rfl).2.1
      exact (hno_lt (A.captureTime I rfl) hT0 hlt).1 hmeet
    have heq_t₁ : (p_traj I rfl).pos t₁ = p_pre.pos t₁ :=
      eq_at_of_eq_on_Ico_away ht₁_pos fun s hs hlt ↦
        hc_proj I rfl s hs fun u hu hle ↦ hno_lt u hu (lt_of_le_of_lt hle hlt)
    have hmeet_T := hcap_proj I rfl
    have hlip := (p_traj I rfl).abs_sub_le (A.captureTime I rfl) t₁
    rw [abs_of_nonneg (sub_nonneg.mpr hT_ge)] at hlip
    have hT_bound : d + 2 * X ≤ (1 - v) * A.captureTime I rfl := by
      by_cases hp : 0 ≤ p_pre.pos t₁
      · have hpos : X ≤ p_pre.pos t₁ := by rwa [abs_of_nonneg hp] at hreach
        have hσ : targetPosAway I (A.captureTime I rfl) = -d - v * A.captureTime I rfl := by
          rw [targetPosAway_left I (by simp [I, σ, hp])]
        have hlow : (p_traj I rfl).pos t₁ - (p_traj I rfl).pos (A.captureTime I rfl) ≤
            A.captureTime I rfl - t₁ := by have := (abs_le.mp hlip).1; linarith
        rw [heq_t₁, hmeet_T, hσ] at hlow
        linarith
      · push Not at hp
        have hneg : p_pre.pos t₁ ≤ -X := by rw [abs_of_neg hp] at hreach; linarith
        have hσ : targetPosAway I (A.captureTime I rfl) = d + v * A.captureTime I rfl := by
          rw [targetPosAway_right I (by simp [I, σ, not_le.mpr hp])]
        have hhi : (p_traj I rfl).pos (A.captureTime I rfl) - (p_traj I rfl).pos t₁ ≤
            A.captureTime I rfl - t₁ := (abs_le.mp hlip).2
        rw [heq_t₁, hmeet_T, hσ] at hhi
        linarith
    have hδ_eps : 2 * δ ≤ d * ε := by have : δ ≤ d * ε / 2 := min_le_right _ _; linarith
    have hX_val : d + 2 * X = d + 2 * d / (1 - v) - 2 * δ := by simp only [X]; ring
    rw [le_competitiveRatio_away_iff]
    simp only [I]
    rw [hX_val] at hT_bound
    have hmul : (1 + 2 / (1 - v) - ε) * d = d + 2 * d / (1 - v) - d * ε := by
      field_simp [h1v.ne']
    linarith
  rcases ht₁_mem.2 with hSreach | hRreach
  · exact hfinish A.preS A.trajS (fun I hI t ht hno ↦ (A.causal I hI t ht hno).1)
      (fun I hI ↦ (A.captures I hI).2.1) hSreach
  · exact hfinish A.preR A.trajR (fun I hI t ht hno ↦ (A.causal I hI t ht hno).2)
      (fun I hI ↦ (A.captures I hI).2.2) hRreach

/-! ### Algorithm 6 (`NoSpeedAway S/R`) Schedule & Trajectories -/

/-- Speed guess `v_k = 1 - 2^(-f k)` used in Algorithm 6 (`main.tex:525,539,564`). -/
@[expose] noncomputable def guessSpeed (f : ℕ → ℕ) (k : ℕ) : ℝ :=
  1 - 1 / (2 : ℝ) ^ f k

theorem guessSpeed_lt_one (f : ℕ → ℕ) (k : ℕ) : guessSpeed f k < 1 := by
  unfold guessSpeed
  have : (0 : ℝ) < 1 / (2 : ℝ) ^ f k := by positivity
  linarith

theorem guessSpeed_nonneg (f : ℕ → ℕ) (k : ℕ) : 0 ≤ guessSpeed f k := by
  unfold guessSpeed
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ f k := one_le_pow₀ (by norm_num)
  have : 1 / (2 : ℝ) ^ f k ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  linarith

theorem guessSpeed_strictMono {f : ℕ → ℕ} (hf : StrictMono f) : StrictMono (guessSpeed f) := by
  intro i j hij
  unfold guessSpeed
  have hlt : (2 : ℝ) ^ f i < (2 : ℝ) ^ f j :=
    pow_lt_pow_right₀ one_lt_two (hf hij)
  have hdiv : 1 / (2 : ℝ) ^ f j < 1 / (2 : ℝ) ^ f i :=
    div_lt_div_of_pos_left zero_lt_one (by positivity) hlt
  linarith

theorem guessSpeed_lt_iff {f : ℕ → ℕ} {k : ℕ} {v : ℝ} :
    guessSpeed f k < v ↔ 1 - v < 1 / (2 : ℝ) ^ f k := by
  unfold guessSpeed; constructor <;> intro h <;> linarith

theorem le_guessSpeed_iff {f : ℕ → ℕ} {k : ℕ} {v : ℝ} :
    v ≤ guessSpeed f k ↔ 1 / (2 : ℝ) ^ f k ≤ 1 - v := by
  unfold guessSpeed; constructor <;> intro h <;> linarith

/-- Unit-distance (`d = 1`) elapsed time `T_m` before iteration `m` of Algorithm 6
(`main.tex:575-580`). -/
@[expose] def noSpeedAwayUnitTime (f : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    let T := noSpeedAwayUnitTime f m
    let p := (2 : ℝ) ^ f (2 * m + 1)
    let D1 := p + (p - 1) * T
    let Tmid := T + 2 * D1
    let D2 := p + (p - 1) * Tmid
    Tmid + 2 * D2

/-- Unit-distance left excursion length `D_S(m) = (1 + v_{2m} T_m) / (1 - v_{2m})` of `S`
in iteration `m` of Algorithm 6. -/
@[expose] def noSpeedAwayUnitDistS (f : ℕ → ℕ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ f (2 * m) + ((2 : ℝ) ^ f (2 * m) - 1) * noSpeedAwayUnitTime f m

/-- Unit-distance right excursion length `D_1(m) = (1 + v_{2m+1} T_m) / (1 - v_{2m+1})` of `R`
in Phase 1 of iteration `m` of Algorithm 6. -/
@[expose] def noSpeedAwayUnitDistR1 (f : ℕ → ℕ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ f (2 * m + 1) + ((2 : ℝ) ^ f (2 * m + 1) - 1) * noSpeedAwayUnitTime f m

/-- Unit-distance time `T_mid(m) = T_m + 2 D_1(m)` when `S` and `R` cross the origin
together into Phase 2 of iteration `m`. -/
@[expose] def noSpeedAwayUnitMidTime (f : ℕ → ℕ) (m : ℕ) : ℝ :=
  noSpeedAwayUnitTime f m + 2 * noSpeedAwayUnitDistR1 f m

/-- Unit-distance left confirmation excursion length `D_2(m)` in Phase 2 of iteration `m`. -/
@[expose] def noSpeedAwayUnitDistR2 (f : ℕ → ℕ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ f (2 * m + 1) + ((2 : ℝ) ^ f (2 * m + 1) - 1) * noSpeedAwayUnitMidTime f m

theorem noSpeedAwayUnitTime_zero (f : ℕ → ℕ) : noSpeedAwayUnitTime f 0 = 0 := rfl

theorem noSpeedAwayUnitTime_succ (f : ℕ → ℕ) (m : ℕ) :
    noSpeedAwayUnitTime f (m + 1) =
      noSpeedAwayUnitMidTime f m + 2 * noSpeedAwayUnitDistR2 f m := rfl

theorem noSpeedAwayUnitTime_one (f : ℕ → ℕ) :
    noSpeedAwayUnitTime f 1 =
      4 * (2 : ℝ) ^ f 1 + 4 * (2 : ℝ) ^ f 1 * ((2 : ℝ) ^ f 1 - 1) := by
  simp only [noSpeedAwayUnitTime, mul_zero, zero_add, add_zero]
  ring

theorem noSpeedAwayUnitTime_one_pow2 :
    noSpeedAwayUnitTime (fun k ↦ 2 ^ k) 1 = 64 := by
  rw [noSpeedAwayUnitTime_one]; norm_num

theorem noSpeedAwayUnitTime_two_pow2 :
    noSpeedAwayUnitTime (fun k ↦ 2 ^ k) 2 = 16973888 := by
  simp only [noSpeedAwayUnitTime]
  norm_num

theorem noSpeedAwayUnitDistS_zero (f : ℕ → ℕ) :
    noSpeedAwayUnitDistS f 0 = (2 : ℝ) ^ f 0 := by
  simp [noSpeedAwayUnitDistS, noSpeedAwayUnitTime]

theorem noSpeedAwayUnitMidTime_zero (f : ℕ → ℕ) :
    noSpeedAwayUnitMidTime f 0 = 2 * (2 : ℝ) ^ f 1 := by
  simp [noSpeedAwayUnitMidTime, noSpeedAwayUnitDistR1, noSpeedAwayUnitTime]

theorem noSpeedAwayUnitDistS_eq_div (f : ℕ → ℕ) (m : ℕ) :
    noSpeedAwayUnitDistS f m =
      (1 + guessSpeed f (2 * m) * noSpeedAwayUnitTime f m) / (1 - guessSpeed f (2 * m)) := by
  unfold noSpeedAwayUnitDistS guessSpeed
  have hp : (2 : ℝ) ^ f (2 * m) ≠ 0 := by positivity
  field_simp [hp]
  ring

theorem noSpeedAwayUnitDistR1_eq_div (f : ℕ → ℕ) (m : ℕ) :
    noSpeedAwayUnitDistR1 f m =
      (1 + guessSpeed f (2 * m + 1) * noSpeedAwayUnitTime f m) /
        (1 - guessSpeed f (2 * m + 1)) := by
  unfold noSpeedAwayUnitDistR1 guessSpeed
  have hp : (2 : ℝ) ^ f (2 * m + 1) ≠ 0 := by positivity
  field_simp [hp]
  ring

theorem noSpeedAwayUnitDistR2_eq_div (f : ℕ → ℕ) (m : ℕ) :
    noSpeedAwayUnitDistR2 f m =
      (1 + guessSpeed f (2 * m + 1) * noSpeedAwayUnitMidTime f m) /
        (1 - guessSpeed f (2 * m + 1)) := by
  unfold noSpeedAwayUnitDistR2 guessSpeed
  have hp : (2 : ℝ) ^ f (2 * m + 1) ≠ 0 := by positivity
  field_simp [hp]
  ring

theorem noSpeedAwayUnitTime_nonneg (f : ℕ → ℕ) (m : ℕ) : 0 ≤ noSpeedAwayUnitTime f m := by
  induction m with
  | zero => simp [noSpeedAwayUnitTime]
  | succ m ih =>
    rw [noSpeedAwayUnitTime_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ f (2 * m + 1) := one_le_pow₀ (by norm_num)
    have hD1 : 0 ≤ noSpeedAwayUnitDistR1 f m := by unfold noSpeedAwayUnitDistR1; nlinarith
    have hmid : 0 ≤ noSpeedAwayUnitMidTime f m := by unfold noSpeedAwayUnitMidTime; linarith
    have hD2 : 0 ≤ noSpeedAwayUnitDistR2 f m := by unfold noSpeedAwayUnitDistR2; nlinarith
    linarith

theorem noSpeedAwayUnitDistS_pos (f : ℕ → ℕ) (m : ℕ) : 0 < noSpeedAwayUnitDistS f m := by
  unfold noSpeedAwayUnitDistS
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ f (2 * m) := one_le_pow₀ (by norm_num)
  have hT := noSpeedAwayUnitTime_nonneg f m
  nlinarith

theorem noSpeedAwayUnitDistS_lt_R1 {f : ℕ → ℕ} (hf : StrictMono f) (m : ℕ) :
    noSpeedAwayUnitDistS f m < noSpeedAwayUnitDistR1 f m := by
  unfold noSpeedAwayUnitDistS noSpeedAwayUnitDistR1
  have hlt : (2 : ℝ) ^ f (2 * m) < (2 : ℝ) ^ f (2 * m + 1) :=
    pow_lt_pow_right₀ one_lt_two (hf (Nat.lt_succ_self (2 * m)))
  have hT := noSpeedAwayUnitTime_nonneg f m
  nlinarith

theorem noSpeedAwayUnitDistR2_pos (f : ℕ → ℕ) (m : ℕ) : 0 < noSpeedAwayUnitDistR2 f m := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ f (2 * m + 1) := one_le_pow₀ (by norm_num)
  have hT := noSpeedAwayUnitTime_nonneg f m
  have hD1 : 0 ≤ noSpeedAwayUnitDistR1 f m := by unfold noSpeedAwayUnitDistR1; nlinarith
  have hmid : 0 ≤ noSpeedAwayUnitMidTime f m := by unfold noSpeedAwayUnitMidTime; linarith
  unfold noSpeedAwayUnitDistR2
  nlinarith

theorem two_mul_noSpeedAwayUnitDistS_ge {f : ℕ → ℕ} {m : ℕ} (hf : 1 ≤ f (2 * m)) :
    (2 : ℝ) ^ f (2 * m) * noSpeedAwayUnitTime f m ≤ 2 * noSpeedAwayUnitDistS f m := by
  unfold noSpeedAwayUnitDistS
  have hp : (2 : ℝ) ≤ (2 : ℝ) ^ f (2 * m) :=
    le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hf)
  have hT := noSpeedAwayUnitTime_nonneg f m
  nlinarith

theorem noSpeedAwayUnitDistS_le_pow_mul (f : ℕ → ℕ) (m : ℕ) :
    noSpeedAwayUnitDistS f m ≤ (2 : ℝ) ^ f (2 * m) * (1 + noSpeedAwayUnitTime f m) := by
  unfold noSpeedAwayUnitDistS
  linarith [noSpeedAwayUnitTime_nonneg f m]

theorem two_mul_noSpeedAwayUnitDistR1_ge {f : ℕ → ℕ} {m : ℕ} (hf : 1 ≤ f (2 * m + 1)) :
    (2 : ℝ) ^ f (2 * m + 1) * noSpeedAwayUnitTime f m ≤ 2 * noSpeedAwayUnitDistR1 f m := by
  unfold noSpeedAwayUnitDistR1
  have hp : (2 : ℝ) ≤ (2 : ℝ) ^ f (2 * m + 1) :=
    le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hf)
  have hT := noSpeedAwayUnitTime_nonneg f m
  nlinarith

theorem noSpeedAwayUnitMidTime_ge_pow_mul {f : ℕ → ℕ} {m : ℕ} (hf : 1 ≤ f (2 * m + 1)) :
    (2 : ℝ) ^ f (2 * m + 1) * noSpeedAwayUnitTime f m ≤ noSpeedAwayUnitMidTime f m := by
  have hD1 := two_mul_noSpeedAwayUnitDistR1_ge hf
  have hT := noSpeedAwayUnitTime_nonneg f m
  unfold noSpeedAwayUnitMidTime
  linarith

theorem two_mul_noSpeedAwayUnitDistR2_ge {f : ℕ → ℕ} {m : ℕ} (hf : 1 ≤ f (2 * m + 1)) :
    (2 : ℝ) ^ f (2 * m + 1) * noSpeedAwayUnitMidTime f m ≤ 2 * noSpeedAwayUnitDistR2 f m := by
  have hmid : 0 ≤ noSpeedAwayUnitMidTime f m :=
    le_trans (mul_nonneg (by positivity) (noSpeedAwayUnitTime_nonneg f m))
      (noSpeedAwayUnitMidTime_ge_pow_mul hf)
  have hp : (2 : ℝ) ≤ (2 : ℝ) ^ f (2 * m + 1) :=
    le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hf)
  unfold noSpeedAwayUnitDistR2
  nlinarith

theorem noSpeedAwayUnitMidTime_le_pow_mul (f : ℕ → ℕ) (m : ℕ) :
    noSpeedAwayUnitMidTime f m ≤
      noSpeedAwayUnitTime f m +
        2 * (2 : ℝ) ^ f (2 * m + 1) * (1 + noSpeedAwayUnitTime f m) := by
  unfold noSpeedAwayUnitMidTime noSpeedAwayUnitDistR1
  have hT := noSpeedAwayUnitTime_nonneg f m
  nlinarith

theorem noSpeedAwayUnitTime_succ_le_quad (f : ℕ → ℕ) (m : ℕ) :
    let P := (2 : ℝ) ^ f (2 * m + 1)
    noSpeedAwayUnitTime f (m + 1) ≤
      4 * P ^ 2 * noSpeedAwayUnitTime f m + 8 * P * noSpeedAwayUnitTime f m +
      4 * P ^ 2 + 4 * P := by
  set P := (2 : ℝ) ^ f (2 * m + 1)
  have hD1_eq : noSpeedAwayUnitDistR1 f m = P + (P - 1) * noSpeedAwayUnitTime f m := rfl
  have hmid_eq : noSpeedAwayUnitMidTime f m =
      noSpeedAwayUnitTime f m + 2 * (P + (P - 1) * noSpeedAwayUnitTime f m) := by
    unfold noSpeedAwayUnitMidTime; rw [hD1_eq]
  rw [noSpeedAwayUnitTime_succ, noSpeedAwayUnitDistR2, hmid_eq]
  have hP_eq : (2 : ℝ) ^ f (2 * m + 1) = P := rfl
  rw [hP_eq]
  have hT := noSpeedAwayUnitTime_nonneg f m
  have hP1 : 1 ≤ P := one_le_pow₀ one_le_two
  nlinarith

private theorem noSpeedAwayUnitTime_ge_nat (f : ℕ → ℕ) (m : ℕ) :
    (m : ℝ) ≤ noSpeedAwayUnitTime f m := by
  induction m with
  | zero => simp [noSpeedAwayUnitTime]
  | succ m ih =>
    rw [noSpeedAwayUnitTime_succ]
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ f (2 * m + 1) := one_le_pow₀ (by norm_num)
    have hT := noSpeedAwayUnitTime_nonneg f m
    have hD1 : 1 ≤ noSpeedAwayUnitDistR1 f m := by unfold noSpeedAwayUnitDistR1; nlinarith
    have hmid : noSpeedAwayUnitTime f m + 2 ≤ noSpeedAwayUnitMidTime f m := by
      unfold noSpeedAwayUnitMidTime; linarith
    have hD2 : 0 < noSpeedAwayUnitDistR2 f m := noSpeedAwayUnitDistR2_pos f m
    push_cast
    linarith

/-- Pre-detection breakpoint times for `S` in Algorithm 6 (4 segments per iteration). -/
@[expose] def noSpeedAwayTimeS (f : ℕ → ℕ) (d : ℝ) (k : ℕ) : ℝ :=
  let m := k / 4
  match k % 4 with
  | 0 => d * noSpeedAwayUnitTime f m
  | 1 => d * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistS f m)
  | 2 => d * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m + noSpeedAwayUnitDistS f m)
  | _ => d * (noSpeedAwayUnitMidTime f m + noSpeedAwayUnitDistR2 f m)

/-- Pre-detection breakpoint times for `R` in Algorithm 6 (3 segments per iteration). -/
@[expose] def noSpeedAwayTimeR (f : ℕ → ℕ) (d : ℝ) (k : ℕ) : ℝ :=
  let m := k / 3
  match k % 3 with
  | 0 => d * noSpeedAwayUnitTime f m
  | 1 => d * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m)
  | _ => d * (noSpeedAwayUnitMidTime f m + noSpeedAwayUnitDistR2 f m)

private theorem noSpeedAwayTimeS_strictMono {f : ℕ → ℕ} (hf : StrictMono f) {d : ℝ} (hd : 0 < d) :
    StrictMono (noSpeedAwayTimeS f d) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hDS := noSpeedAwayUnitDistS_pos f (k / 4)
  have hSR := noSpeedAwayUnitDistS_lt_R1 hf (k / 4)
  have hD2 := noSpeedAwayUnitDistR2_pos f (k / 4)
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h1 : (k + 1) / 4 = k / 4 := by omega
    have h2 : (k + 1) % 4 = 1 := by omega
    simp only [noSpeedAwayTimeS, h, h1, h2]
    nlinarith
  · have h1 : (k + 1) / 4 = k / 4 := by omega
    have h2 : (k + 1) % 4 = 2 := by omega
    simp only [noSpeedAwayTimeS, h, h1, h2]
    nlinarith
  · have h1 : (k + 1) / 4 = k / 4 := by omega
    have h2 : (k + 1) % 4 = 3 := by omega
    simp only [noSpeedAwayTimeS, h, h1, h2, noSpeedAwayUnitMidTime]
    nlinarith
  · have h1 : (k + 1) / 4 = k / 4 + 1 := by omega
    have h2 : (k + 1) % 4 = 0 := by omega
    simp only [noSpeedAwayTimeS, h, h1, h2, noSpeedAwayUnitTime_succ]
    nlinarith

private theorem noSpeedAwayTimeR_strictMono {f : ℕ → ℕ} (hf : StrictMono f) {d : ℝ} (hd : 0 < d) :
    StrictMono (noSpeedAwayTimeR f d) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hDR1 : 0 < noSpeedAwayUnitDistR1 f (k / 3) :=
    lt_trans (noSpeedAwayUnitDistS_pos f (k / 3)) (noSpeedAwayUnitDistS_lt_R1 hf (k / 3))
  have hD2 := noSpeedAwayUnitDistR2_pos f (k / 3)
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have h1 : (k + 1) / 3 = k / 3 := by omega
    have h2 : (k + 1) % 3 = 1 := by omega
    simp only [noSpeedAwayTimeR, h, h1, h2]
    nlinarith
  · have h1 : (k + 1) / 3 = k / 3 := by omega
    have h2 : (k + 1) % 3 = 2 := by omega
    simp only [noSpeedAwayTimeR, h, h1, h2, noSpeedAwayUnitMidTime]
    nlinarith
  · have h1 : (k + 1) / 3 = k / 3 + 1 := by omega
    have h2 : (k + 1) % 3 = 0 := by omega
    simp only [noSpeedAwayTimeR, h, h1, h2, noSpeedAwayUnitTime_succ]
    nlinarith

private theorem noSpeedAwayTimeS_unb (f : ℕ → ℕ) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∃ k, t ≤ noSpeedAwayTimeS f d k := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t / d)
  refine ⟨4 * m, ?_⟩
  have hdiv : 4 * m / 4 = m := by omega
  have hmod : 4 * m % 4 = 0 := by omega
  simp only [noSpeedAwayTimeS, hdiv, hmod]
  have h1 : t < d * (m : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hm
  have h2 := noSpeedAwayUnitTime_ge_nat f m
  nlinarith

private theorem noSpeedAwayTimeR_unb (f : ℕ → ℕ) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∃ k, t ≤ noSpeedAwayTimeR f d k := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t / d)
  refine ⟨3 * m, ?_⟩
  have hdiv : 3 * m / 3 = m := by omega
  have hmod : 3 * m % 3 = 0 := by omega
  simp only [noSpeedAwayTimeR, hdiv, hmod]
  have h1 : t < d * (m : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hm
  have h2 := noSpeedAwayUnitTime_ge_nat f m
  nlinarith

private theorem find_eq_succ_of_strictMono {τ : ℕ → ℝ} {t : ℝ} (hsm : StrictMono τ)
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

/-- Raw pre-detection position function of `S` in Algorithm 6. -/
noncomputable def noSpeedAwayPreSPos (f : ℕ → ℕ) (d : ℝ) (hd : 0 < d) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let n := Nat.find (noSpeedAwayTimeS_unb f hd t) - 1
    let m := n / 4
    match n % 4 with
    | 0 => -(t - d * noSpeedAwayUnitTime f m)
    | 1 => t - d * (noSpeedAwayUnitTime f m + 2 * noSpeedAwayUnitDistS f m)
    | 2 => d * noSpeedAwayUnitMidTime f m - t
    | _ => t - d * noSpeedAwayUnitTime f (m + 1)

/-- Raw pre-detection position function of `R` in Algorithm 6. -/
noncomputable def noSpeedAwayPreRPos (f : ℕ → ℕ) (d : ℝ) (hd : 0 < d) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let n := Nat.find (noSpeedAwayTimeR_unb f hd t) - 1
    let m := n / 3
    match n % 3 with
    | 0 => t - d * noSpeedAwayUnitTime f m
    | 1 => d * noSpeedAwayUnitMidTime f m - t
    | _ => t - d * noSpeedAwayUnitTime f (m + 1)

private theorem noSpeedAwayPreSPos_seg0 {f : ℕ → ℕ} (hf : StrictMono f) {d : ℝ} (hd : 0 < d)
    (m : ℕ) {t : ℝ}
    (hlo : d * noSpeedAwayUnitTime f m ≤ t)
    (hhi : t ≤ d * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistS f m)) :
    noSpeedAwayPreSPos f d hd t = -(t - d * noSpeedAwayUnitTime f m) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · cases m with
    | zero => simp [noSpeedAwayPreSPos, noSpeedAwayUnitTime]
    | succ m =>
      have hpos : 0 < d * noSpeedAwayUnitTime f (m + 1) := by
        have h0 : noSpeedAwayTimeS f d 0 < noSpeedAwayTimeS f d (4 * (m + 1)) :=
          noSpeedAwayTimeS_strictMono hf hd (by omega)
        simp only [noSpeedAwayTimeS, Nat.zero_div, Nat.zero_mod, noSpeedAwayUnitTime,
          mul_zero, show 4 * (m + 1) / 4 = m + 1 by omega,
          show 4 * (m + 1) % 4 = 0 by omega] at h0
        exact h0
      unfold noSpeedAwayPreSPos
      simp only [not_le.mpr hpos, ↓reduceIte]
      have hfind : Nat.find (noSpeedAwayTimeS_unb f hd (d * noSpeedAwayUnitTime f (m + 1))) =
          (4 * m + 3) + 1 := by
        apply find_eq_succ_of_strictMono (noSpeedAwayTimeS_strictMono hf hd)
        · have hlt' := noSpeedAwayTimeS_strictMono hf hd (show 4 * m + 3 < 4 * (m + 1) by omega)
          simp only [noSpeedAwayTimeS, show 4 * (m + 1) / 4 = m + 1 by omega,
            show 4 * (m + 1) % 4 = 0 by omega] at hlt'
          exact hlt'
        · simp only [noSpeedAwayTimeS, show (4 * m + 3 + 1) / 4 = m + 1 by omega,
            show (4 * m + 3 + 1) % 4 = 0 by omega, le_rfl]
      rw [hfind]
      simp only [add_tsub_cancel_right, show (4 * m + 3) / 4 = m by omega,
        show (4 * m + 3) % 4 = 3 by omega, sub_self, neg_zero]
  · have hpos : 0 < t := lt_of_le_of_lt (mul_nonneg hd.le (noSpeedAwayUnitTime_nonneg f m)) hlt
    unfold noSpeedAwayPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noSpeedAwayTimeS_unb f hd t) = 4 * m + 1 := by
      apply find_eq_succ_of_strictMono (noSpeedAwayTimeS_strictMono hf hd)
      · simp only [noSpeedAwayTimeS, show 4 * m / 4 = m by omega, show 4 * m % 4 = 0 by omega]
        exact hlt
      · simp only [noSpeedAwayTimeS, show (4 * m + 1) / 4 = m by omega,
          show (4 * m + 1) % 4 = 1 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show 4 * m / 4 = m by omega, show 4 * m % 4 = 0 by omega]

private theorem noSpeedAwayPreSPos_seg1 {f : ℕ → ℕ} (hf : StrictMono f) {d : ℝ} (hd : 0 < d)
    (m : ℕ) {t : ℝ}
    (hlo : d * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistS f m) ≤ t)
    (hhi : t ≤ d * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m +
      noSpeedAwayUnitDistS f m)) :
    noSpeedAwayPreSPos f d hd t =
      t - d * (noSpeedAwayUnitTime f m + 2 * noSpeedAwayUnitDistS f m) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noSpeedAwayPreSPos_seg0 hf hd m
      (by nlinarith [noSpeedAwayUnitDistS_pos f m]) le_rfl]
    ring
  · have hpos : 0 < t := by
      have := noSpeedAwayUnitTime_nonneg f m
      have := noSpeedAwayUnitDistS_pos f m
      nlinarith
    unfold noSpeedAwayPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noSpeedAwayTimeS_unb f hd t) = (4 * m + 1) + 1 := by
      apply find_eq_succ_of_strictMono (noSpeedAwayTimeS_strictMono hf hd)
      · simp only [noSpeedAwayTimeS, show (4 * m + 1) / 4 = m by omega,
          show (4 * m + 1) % 4 = 1 by omega]
        exact hlt
      · simp only [noSpeedAwayTimeS, show (4 * m + 1 + 1) / 4 = m by omega,
          show (4 * m + 1 + 1) % 4 = 2 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (4 * m + 1) / 4 = m by omega,
      show (4 * m + 1) % 4 = 1 by omega]

private theorem noSpeedAwayPreSPos_seg2 {f : ℕ → ℕ} (hf : StrictMono f) {d : ℝ} (hd : 0 < d)
    (m : ℕ) {t : ℝ}
    (hlo : d * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m +
      noSpeedAwayUnitDistS f m) ≤ t)
    (hhi : t ≤ d * (noSpeedAwayUnitMidTime f m + noSpeedAwayUnitDistR2 f m)) :
    noSpeedAwayPreSPos f d hd t = d * noSpeedAwayUnitMidTime f m - t := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noSpeedAwayPreSPos_seg1 hf hd m
      (by nlinarith [noSpeedAwayUnitDistS_pos f m, noSpeedAwayUnitDistS_lt_R1 hf m]) le_rfl]
    unfold noSpeedAwayUnitMidTime
    ring
  · have hpos : 0 < t := by
      have := noSpeedAwayUnitTime_nonneg f m
      have := noSpeedAwayUnitDistS_pos f m
      have := noSpeedAwayUnitDistS_lt_R1 hf m
      nlinarith
    unfold noSpeedAwayPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noSpeedAwayTimeS_unb f hd t) = (4 * m + 2) + 1 := by
      apply find_eq_succ_of_strictMono (noSpeedAwayTimeS_strictMono hf hd)
      · simp only [noSpeedAwayTimeS, show (4 * m + 2) / 4 = m by omega,
          show (4 * m + 2) % 4 = 2 by omega]
        exact hlt
      · simp only [noSpeedAwayTimeS, show (4 * m + 2 + 1) / 4 = m by omega,
          show (4 * m + 2 + 1) % 4 = 3 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (4 * m + 2) / 4 = m by omega,
      show (4 * m + 2) % 4 = 2 by omega]

private theorem noSpeedAwayPreSPos_seg3 {f : ℕ → ℕ} (hf : StrictMono f) {d : ℝ} (hd : 0 < d)
    (m : ℕ) {t : ℝ}
    (hlo : d * (noSpeedAwayUnitMidTime f m + noSpeedAwayUnitDistR2 f m) ≤ t)
    (hhi : t ≤ d * noSpeedAwayUnitTime f (m + 1)) :
    noSpeedAwayPreSPos f d hd t = t - d * noSpeedAwayUnitTime f (m + 1) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noSpeedAwayPreSPos_seg2 hf hd m (by
      have := noSpeedAwayUnitDistS_lt_R1 hf m
      have := noSpeedAwayUnitDistR2_pos f m
      unfold noSpeedAwayUnitMidTime; nlinarith) le_rfl]
    rw [noSpeedAwayUnitTime_succ]
    ring
  · have hpos : 0 < t := by
      have := noSpeedAwayUnitTime_nonneg f m
      have := noSpeedAwayUnitDistS_pos f m
      have := noSpeedAwayUnitDistS_lt_R1 hf m
      have := noSpeedAwayUnitDistR2_pos f m
      unfold noSpeedAwayUnitMidTime at hlt; nlinarith
    unfold noSpeedAwayPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noSpeedAwayTimeS_unb f hd t) = (4 * m + 3) + 1 := by
      apply find_eq_succ_of_strictMono (noSpeedAwayTimeS_strictMono hf hd)
      · simp only [noSpeedAwayTimeS, show (4 * m + 3) / 4 = m by omega,
          show (4 * m + 3) % 4 = 3 by omega]
        exact hlt
      · simp only [noSpeedAwayTimeS, show (4 * m + 3 + 1) / 4 = m + 1 by omega,
          show (4 * m + 3 + 1) % 4 = 0 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (4 * m + 3) / 4 = m by omega,
      show (4 * m + 3) % 4 = 3 by omega]

private theorem noSpeedAwayPreRPos_seg0 {f : ℕ → ℕ} (hf : StrictMono f) {d : ℝ} (hd : 0 < d)
    (m : ℕ) {t : ℝ}
    (hlo : d * noSpeedAwayUnitTime f m ≤ t)
    (hhi : t ≤ d * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m)) :
    noSpeedAwayPreRPos f d hd t = t - d * noSpeedAwayUnitTime f m := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · cases m with
    | zero => simp [noSpeedAwayPreRPos, noSpeedAwayUnitTime]
    | succ m =>
      have hpos : 0 < d * noSpeedAwayUnitTime f (m + 1) := by
        have h0 : noSpeedAwayTimeR f d 0 < noSpeedAwayTimeR f d (3 * (m + 1)) :=
          noSpeedAwayTimeR_strictMono hf hd (by omega)
        simp only [noSpeedAwayTimeR, Nat.zero_div, Nat.zero_mod, noSpeedAwayUnitTime,
          mul_zero, show 3 * (m + 1) / 3 = m + 1 by omega,
          show 3 * (m + 1) % 3 = 0 by omega] at h0
        exact h0
      unfold noSpeedAwayPreRPos
      simp only [not_le.mpr hpos, ↓reduceIte]
      have hfind : Nat.find (noSpeedAwayTimeR_unb f hd (d * noSpeedAwayUnitTime f (m + 1))) =
          (3 * m + 2) + 1 := by
        apply find_eq_succ_of_strictMono (noSpeedAwayTimeR_strictMono hf hd)
        · have hlt' := noSpeedAwayTimeR_strictMono hf hd (show 3 * m + 2 < 3 * (m + 1) by omega)
          simp only [noSpeedAwayTimeR, show 3 * (m + 1) / 3 = m + 1 by omega,
            show 3 * (m + 1) % 3 = 0 by omega] at hlt'
          exact hlt'
        · simp only [noSpeedAwayTimeR, show (3 * m + 2 + 1) / 3 = m + 1 by omega,
            show (3 * m + 2 + 1) % 3 = 0 by omega, le_rfl]
      rw [hfind]
      simp only [add_tsub_cancel_right, show (3 * m + 2) / 3 = m by omega,
        show (3 * m + 2) % 3 = 2 by omega, sub_self]
  · have hpos : 0 < t := lt_of_le_of_lt (mul_nonneg hd.le (noSpeedAwayUnitTime_nonneg f m)) hlt
    unfold noSpeedAwayPreRPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noSpeedAwayTimeR_unb f hd t) = 3 * m + 1 := by
      apply find_eq_succ_of_strictMono (noSpeedAwayTimeR_strictMono hf hd)
      · simp only [noSpeedAwayTimeR, show 3 * m / 3 = m by omega, show 3 * m % 3 = 0 by omega]
        exact hlt
      · simp only [noSpeedAwayTimeR, show (3 * m + 1) / 3 = m by omega,
          show (3 * m + 1) % 3 = 1 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show 3 * m / 3 = m by omega, show 3 * m % 3 = 0 by omega]

private theorem noSpeedAwayPreRPos_seg1 {f : ℕ → ℕ} (hf : StrictMono f) {d : ℝ} (hd : 0 < d)
    (m : ℕ) {t : ℝ}
    (hlo : d * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m) ≤ t)
    (hhi : t ≤ d * (noSpeedAwayUnitMidTime f m + noSpeedAwayUnitDistR2 f m)) :
    noSpeedAwayPreRPos f d hd t = d * noSpeedAwayUnitMidTime f m - t := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noSpeedAwayPreRPos_seg0 hf hd m (by
      have := noSpeedAwayUnitDistS_pos f m
      have := noSpeedAwayUnitDistS_lt_R1 hf m
      nlinarith) le_rfl]
    unfold noSpeedAwayUnitMidTime
    ring
  · have hpos : 0 < t := by
      have := noSpeedAwayUnitTime_nonneg f m
      have := noSpeedAwayUnitDistS_pos f m
      have := noSpeedAwayUnitDistS_lt_R1 hf m
      nlinarith
    unfold noSpeedAwayPreRPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noSpeedAwayTimeR_unb f hd t) = (3 * m + 1) + 1 := by
      apply find_eq_succ_of_strictMono (noSpeedAwayTimeR_strictMono hf hd)
      · simp only [noSpeedAwayTimeR, show (3 * m + 1) / 3 = m by omega,
          show (3 * m + 1) % 3 = 1 by omega]
        exact hlt
      · simp only [noSpeedAwayTimeR, show (3 * m + 1 + 1) / 3 = m by omega,
          show (3 * m + 1 + 1) % 3 = 2 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (3 * m + 1) / 3 = m by omega,
      show (3 * m + 1) % 3 = 1 by omega]

private theorem noSpeedAwayPreRPos_seg2 {f : ℕ → ℕ} (hf : StrictMono f) {d : ℝ} (hd : 0 < d)
    (m : ℕ) {t : ℝ}
    (hlo : d * (noSpeedAwayUnitMidTime f m + noSpeedAwayUnitDistR2 f m) ≤ t)
    (hhi : t ≤ d * noSpeedAwayUnitTime f (m + 1)) :
    noSpeedAwayPreRPos f d hd t = t - d * noSpeedAwayUnitTime f (m + 1) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [noSpeedAwayPreRPos_seg1 hf hd m (by
      have := noSpeedAwayUnitDistS_pos f m
      have := noSpeedAwayUnitDistS_lt_R1 hf m
      have := noSpeedAwayUnitDistR2_pos f m
      unfold noSpeedAwayUnitMidTime; nlinarith) le_rfl]
    rw [noSpeedAwayUnitTime_succ]
    ring
  · have hpos : 0 < t := by
      have := noSpeedAwayUnitTime_nonneg f m
      have := noSpeedAwayUnitDistS_pos f m
      have := noSpeedAwayUnitDistS_lt_R1 hf m
      have := noSpeedAwayUnitDistR2_pos f m
      unfold noSpeedAwayUnitMidTime at hlt; nlinarith
    unfold noSpeedAwayPreRPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (noSpeedAwayTimeR_unb f hd t) = (3 * m + 2) + 1 := by
      apply find_eq_succ_of_strictMono (noSpeedAwayTimeR_strictMono hf hd)
      · simp only [noSpeedAwayTimeR, show (3 * m + 2) / 3 = m by omega,
          show (3 * m + 2) % 3 = 2 by omega]
        exact hlt
      · simp only [noSpeedAwayTimeR, show (3 * m + 2 + 1) / 3 = m + 1 by omega,
          show (3 * m + 2 + 1) % 3 = 0 by omega]
        exact hhi
    rw [hfind]
    simp only [add_tsub_cancel_right, show (3 * m + 2) / 3 = m by omega,
      show (3 * m + 2) % 3 = 2 by omega]

/-- Genuine `1`-Lipschitz pre-detection trajectory of `S` in Algorithm 6. -/
noncomputable def noSpeedAwayPreS (f : ℕ → ℕ) (hf : StrictMono f) (d : ℝ) (hd : 0 < d) :
    RobotTrajectory where
  pos := noSpeedAwayPreSPos f d hd
  lip := lipschitzWith_one_of_partition (τ := noSpeedAwayTimeS f d)
    (by simp [noSpeedAwayTimeS, noSpeedAwayUnitTime])
    (noSpeedAwayTimeS_strictMono hf hd).monotone
    (noSpeedAwayTimeS_unb f hd)
    (fun t ht ↦ by simp [noSpeedAwayPreSPos, ht])
    (fun k t₁ t₂ h1a h1b h2a h2b ↦ by
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have h1 : (k + 1) / 4 = k / 4 := by omega
        have h2 : (k + 1) % 4 = 1 := by omega
        simp only [noSpeedAwayTimeS, h, h1, h2] at h1a h1b h2a h2b
        rw [noSpeedAwayPreSPos_seg0 hf hd (k / 4) h1a h1b,
            noSpeedAwayPreSPos_seg0 hf hd (k / 4) h2a h2b]
        have : -(t₁ - d * noSpeedAwayUnitTime f (k / 4)) -
            -(t₂ - d * noSpeedAwayUnitTime f (k / 4)) = -(t₁ - t₂) := by ring
        rw [this, abs_neg]
      · have h1 : (k + 1) / 4 = k / 4 := by omega
        have h2 : (k + 1) % 4 = 2 := by omega
        simp only [noSpeedAwayTimeS, h, h1, h2] at h1a h1b h2a h2b
        rw [noSpeedAwayPreSPos_seg1 hf hd (k / 4) h1a h1b,
            noSpeedAwayPreSPos_seg1 hf hd (k / 4) h2a h2b]
        have : t₁ - d * (noSpeedAwayUnitTime f (k / 4) + 2 * noSpeedAwayUnitDistS f (k / 4)) -
            (t₂ - d * (noSpeedAwayUnitTime f (k / 4) + 2 * noSpeedAwayUnitDistS f (k / 4))) =
            t₁ - t₂ := by ring
        rw [this]
      · have h1 : (k + 1) / 4 = k / 4 := by omega
        have h2 : (k + 1) % 4 = 3 := by omega
        simp only [noSpeedAwayTimeS, h, h1, h2] at h1a h1b h2a h2b
        rw [noSpeedAwayPreSPos_seg2 hf hd (k / 4) h1a h1b,
            noSpeedAwayPreSPos_seg2 hf hd (k / 4) h2a h2b]
        have : d * noSpeedAwayUnitMidTime f (k / 4) - t₁ -
            (d * noSpeedAwayUnitMidTime f (k / 4) - t₂) = -(t₁ - t₂) := by ring
        rw [this, abs_neg]
      · have h1 : (k + 1) / 4 = k / 4 + 1 := by omega
        have h2 : (k + 1) % 4 = 0 := by omega
        simp only [noSpeedAwayTimeS, h, h1, h2] at h1a h1b h2a h2b
        rw [noSpeedAwayPreSPos_seg3 hf hd (k / 4) h1a h1b,
            noSpeedAwayPreSPos_seg3 hf hd (k / 4) h2a h2b]
        have : t₁ - d * noSpeedAwayUnitTime f (k / 4 + 1) -
            (t₂ - d * noSpeedAwayUnitTime f (k / 4 + 1)) = t₁ - t₂ := by ring
        rw [this])
  start_zero := by simp [noSpeedAwayPreSPos]

/-- Genuine `1`-Lipschitz pre-detection trajectory of `R` in Algorithm 6. -/
noncomputable def noSpeedAwayPreR (f : ℕ → ℕ) (hf : StrictMono f) (d : ℝ) (hd : 0 < d) :
    RobotTrajectory where
  pos := noSpeedAwayPreRPos f d hd
  lip := lipschitzWith_one_of_partition (τ := noSpeedAwayTimeR f d)
    (by simp [noSpeedAwayTimeR, noSpeedAwayUnitTime])
    (noSpeedAwayTimeR_strictMono hf hd).monotone
    (noSpeedAwayTimeR_unb f hd)
    (fun t ht ↦ by simp [noSpeedAwayPreRPos, ht])
    (fun k t₁ t₂ h1a h1b h2a h2b ↦ by
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h | h | h
      · have h1 : (k + 1) / 3 = k / 3 := by omega
        have h2 : (k + 1) % 3 = 1 := by omega
        simp only [noSpeedAwayTimeR, h, h1, h2] at h1a h1b h2a h2b
        rw [noSpeedAwayPreRPos_seg0 hf hd (k / 3) h1a h1b,
            noSpeedAwayPreRPos_seg0 hf hd (k / 3) h2a h2b]
        have : t₁ - d * noSpeedAwayUnitTime f (k / 3) -
            (t₂ - d * noSpeedAwayUnitTime f (k / 3)) = t₁ - t₂ := by ring
        rw [this]
      · have h1 : (k + 1) / 3 = k / 3 := by omega
        have h2 : (k + 1) % 3 = 2 := by omega
        simp only [noSpeedAwayTimeR, h, h1, h2] at h1a h1b h2a h2b
        rw [noSpeedAwayPreRPos_seg1 hf hd (k / 3) h1a h1b,
            noSpeedAwayPreRPos_seg1 hf hd (k / 3) h2a h2b]
        have : d * noSpeedAwayUnitMidTime f (k / 3) - t₁ -
            (d * noSpeedAwayUnitMidTime f (k / 3) - t₂) = -(t₁ - t₂) := by ring
        rw [this, abs_neg]
      · have h1 : (k + 1) / 3 = k / 3 + 1 := by omega
        have h2 : (k + 1) % 3 = 0 := by omega
        simp only [noSpeedAwayTimeR, h, h1, h2] at h1a h1b h2a h2b
        rw [noSpeedAwayPreRPos_seg2 hf hd (k / 3) h1a h1b,
            noSpeedAwayPreRPos_seg2 hf hd (k / 3) h2a h2b]
        have : t₁ - d * noSpeedAwayUnitTime f (k / 3 + 1) -
            (t₂ - d * noSpeedAwayUnitTime f (k / 3 + 1)) = t₁ - t₂ := by ring
        rw [this])
  start_zero := by simp [noSpeedAwayPreRPos]

theorem exists_guessSpeed_ge {f : ℕ → ℕ} (hf : StrictMono f) {v : ℝ} (hv : v < 1) :
    ∃ m : ℕ, v ≤ guessSpeed f (2 * m + 1) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - v))
  refine ⟨N, ?_⟩
  unfold guessSpeed
  have hid : 2 * N + 1 ≤ f (2 * N + 1) := hf.id_le (2 * N + 1)
  have hf_ge : N ≤ f (2 * N + 1) := by omega
  have h2N : (N : ℝ) < (2 : ℝ) ^ f (2 * N + 1) := by
    have h1 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ f (2 * N + 1) := pow_le_pow_right₀ one_le_two hf_ge
    linarith
  have hdiv : 1 / (2 : ℝ) ^ f (2 * N + 1) < 1 - v := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : 1 < (N : ℝ) * (1 - v) := (div_lt_iff₀ h1v).mp hN
    nlinarith
  linarith

/-- First iteration index `m` in which Algorithm 6 catches a target of speed `I.speed`. -/
noncomputable def noSpeedAwayCaptureIter {f : ℕ → ℕ} (hf : StrictMono f) (I : AwayInstance) : ℕ :=
  @Nat.find _ (Classical.decPred (fun m ↦ I.speed ≤ guessSpeed f (2 * m + 1)))
    (exists_guessSpeed_ge hf I.speed_lt_one)

theorem noSpeedAwayCaptureIter_spec {f : ℕ → ℕ} (hf : StrictMono f) (I : AwayInstance) :
    I.speed ≤ guessSpeed f (2 * noSpeedAwayCaptureIter hf I + 1) := by
  classical
  simpa [noSpeedAwayCaptureIter] using Nat.find_spec (exists_guessSpeed_ge hf I.speed_lt_one)

theorem noSpeedAwayCaptureIter_min {f : ℕ → ℕ} (hf : StrictMono f) (I : AwayInstance)
    {k : ℕ} (hk : k < noSpeedAwayCaptureIter hf I) :
    guessSpeed f (2 * k + 1) < I.speed := by
  classical
  have hnot : ¬ I.speed ≤ guessSpeed f (2 * k + 1) := by
    unfold noSpeedAwayCaptureIter at hk
    exact Nat.find_min (exists_guessSpeed_ge hf I.speed_lt_one) hk
  exact lt_of_not_ge hnot

theorem noSpeedAwayCaptureIter_eq {f : ℕ → ℕ} (hf : StrictMono f) {I : AwayInstance} {m : ℕ}
    (hle : I.speed ≤ guessSpeed f (2 * m + 1))
    (hmin : ∀ k < m, guessSpeed f (2 * k + 1) < I.speed) :
    noSpeedAwayCaptureIter hf I = m := by
  classical
  apply le_antisymm
  · unfold noSpeedAwayCaptureIter
    exact Nat.find_min' _ hle
  · by_contra hlt
    push Not at hlt
    have h1 := noSpeedAwayCaptureIter_spec hf I
    have h2 := hmin (noSpeedAwayCaptureIter hf I) hlt
    linarith

/-- Exact capture time of Algorithm 6 across all three subcases (`main.tex:515-564`). -/
noncomputable def noSpeedAwayCaptureTime {f : ℕ → ℕ} (hf : StrictMono f) (I : AwayInstance) : ℝ :=
  let m := noSpeedAwayCaptureIter hf I
  let d := I.dist
  let v := I.speed
  match I.dir with
  | .right => d * (1 + noSpeedAwayUnitTime f m + 2 * noSpeedAwayUnitDistS f m) / (1 - v)
  | .left =>
    if v ≤ guessSpeed f (2 * m) then
      let t₁ := d * (1 + noSpeedAwayUnitTime f m) / (1 - v)
      t₁ + 2 * (t₁ - d * noSpeedAwayUnitTime f m) / (1 - v)
    else
      d * (1 + noSpeedAwayUnitMidTime f m) / (1 - v)

theorem noSpeedAwayCaptureTime_right {f : ℕ → ℕ} (hf : StrictMono f) {I : AwayInstance}
    (hdir : I.dir = .right) :
    noSpeedAwayCaptureTime hf I =
      I.dist * (1 + noSpeedAwayUnitTime f (noSpeedAwayCaptureIter hf I) +
        2 * noSpeedAwayUnitDistS f (noSpeedAwayCaptureIter hf I)) / (1 - I.speed) := by
  simp [noSpeedAwayCaptureTime, hdir]

theorem noSpeedAwayCaptureTime_left_le {f : ℕ → ℕ} (hf : StrictMono f) {I : AwayInstance}
    (hdir : I.dir = .left) (hle : I.speed ≤ guessSpeed f (2 * noSpeedAwayCaptureIter hf I)) :
    let m := noSpeedAwayCaptureIter hf I
    let t₁ := I.dist * (1 + noSpeedAwayUnitTime f m) / (1 - I.speed)
    noSpeedAwayCaptureTime hf I =
      t₁ + 2 * (t₁ - I.dist * noSpeedAwayUnitTime f m) / (1 - I.speed) := by
  simp [noSpeedAwayCaptureTime, hdir, hle]

theorem noSpeedAwayCaptureTime_left_gt {f : ℕ → ℕ} (hf : StrictMono f) {I : AwayInstance}
    (hdir : I.dir = .left) (hgt : guessSpeed f (2 * noSpeedAwayCaptureIter hf I) < I.speed) :
    noSpeedAwayCaptureTime hf I =
      I.dist * (1 + noSpeedAwayUnitMidTime f (noSpeedAwayCaptureIter hf I)) / (1 - I.speed) := by
  simp [noSpeedAwayCaptureTime, hdir, not_le.mpr hgt]

/-- Soundness of Algorithm 6: for every away instance `I` (`0 ≤ v < 1`, `d > 0`), there exist
genuine `1`-Lipschitz S/R trajectories `(pS, pR)` respecting Algorithm 6's S/R communication
schedule (neither robot detects `I` before iteration `m`; on a right target `S` follows
`noSpeedAwayPreS` through its left turnpoint `-d * D_S(m)` without wireless notification from
`R`) that capture `I` at `noSpeedAwayCaptureTime hf I`. -/
theorem noSpeedAway_captures {f : ℕ → ℕ} (hf : StrictMono f) (I : AwayInstance) :
    let m := noSpeedAwayCaptureIter hf I
    ∃ (pS pR : RobotTrajectory),
      CapturesAt pS pR (targetPosAway I) (noSpeedAwayCaptureTime hf I) ∧
      (∀ t, 0 ≤ t → t ≤ I.dist * noSpeedAwayUnitTime f m →
        pS.pos t = (noSpeedAwayPreS f hf I.dist I.dist_pos).pos t ∧
        pR.pos t = (noSpeedAwayPreR f hf I.dist I.dist_pos).pos t) ∧
      (I.dir = .right → ∀ t, 0 ≤ t →
        t ≤ I.dist * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistS f m) →
        pS.pos t = (noSpeedAwayPreS f hf I.dist I.dist_pos).pos t) := by
  set m := noSpeedAwayCaptureIter hf I
  set T := noSpeedAwayCaptureTime hf I
  have hm_spec : I.speed ≤ guessSpeed f (2 * m + 1) := noSpeedAwayCaptureIter_spec hf I
  have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
  have hd : 0 < I.dist := I.dist_pos
  have hv0 : 0 ≤ I.speed := I.speed_nonneg
  have hTm : 0 ≤ noSpeedAwayUnitTime f m := noSpeedAwayUnitTime_nonneg f m
  have hdTm : 0 ≤ I.dist * noSpeedAwayUnitTime f m := mul_nonneg hd.le hTm
  have hv_abs : |I.speed| ≤ 1 := by rw [abs_of_nonneg hv0]; exact I.speed_lt_one.le
  have hnv_abs : |(-I.speed)| ≤ 1 := by rw [abs_neg]; exact hv_abs
  cases hdir : I.dir with
  | right =>
    have hT_eq : T = I.dist * (1 + noSpeedAwayUnitTime f m + 2 * noSpeedAwayUnitDistS f m) /
        (1 - I.speed) := noSpeedAwayCaptureTime_right hf hdir
    let tR := I.dist * (1 + noSpeedAwayUnitTime f m) / (1 - I.speed)
    let tS := I.dist * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistS f m)
    have hDS : 0 < noSpeedAwayUnitDistS f m := noSpeedAwayUnitDistS_pos f m
    have hdDS : 0 < I.dist * noSpeedAwayUnitDistS f m := mul_pos hd hDS
    have htR_lo : I.dist * noSpeedAwayUnitTime f m ≤ tR := by
      simp only [tR]; rw [le_div_iff₀ h1v]; nlinarith
    have htR_hi : tR ≤ I.dist * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m) := by
      simp only [tR]
      rw [div_le_iff₀ h1v, noSpeedAwayUnitDistR1_eq_div]
      have h1g : 0 < 1 - guessSpeed f (2 * m + 1) := sub_pos.mpr (guessSpeed_lt_one f _)
      have hstep : (1 + I.speed * noSpeedAwayUnitTime f m) / (1 - I.speed) ≤
          (1 + guessSpeed f (2 * m + 1) * noSpeedAwayUnitTime f m) /
            (1 - guessSpeed f (2 * m + 1)) := by
        rw [div_le_div_iff₀ h1v h1g]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hstep hd.le
      have hLHS : I.dist * ((1 + I.speed * noSpeedAwayUnitTime f m) / (1 - I.speed)) =
          (I.dist * (1 + noSpeedAwayUnitTime f m) -
            I.dist * noSpeedAwayUnitTime f m * (1 - I.speed)) / (1 - I.speed) := by ring
      rw [hLHS, div_le_iff₀ h1v] at hmul
      linarith
    have htS_le_T : tS ≤ T := by
      rw [hT_eq, le_div_iff₀ h1v]
      simp only [tS]
      nlinarith
    have htR_le_T : tR ≤ T := by
      rw [hT_eq]; simp only [tR]
      rw [div_le_div_iff_of_pos_right h1v]
      nlinarith
    have hpS_match : (noSpeedAwayPreS f hf I.dist hd).pos tS =
        1 * tS + (-I.dist * (noSpeedAwayUnitTime f m + 2 * noSpeedAwayUnitDistS f m)) := by
      simp only [noSpeedAwayPreS]
      rw [noSpeedAwayPreSPos_seg0 hf hd m (by nlinarith) le_rfl]
      simp only [tS]; ring
    have hpR_match : (noSpeedAwayPreR f hf I.dist hd).pos tR = I.speed * tR + I.dist := by
      simp only [noSpeedAwayPreR]
      rw [noSpeedAwayPreRPos_seg0 hf hd m htR_lo htR_hi]
      simp only [tR]; field_simp [h1v.ne']; ring
    have htS_nn : 0 ≤ tS := by simp only [tS]; nlinarith
    have htR_nn : 0 ≤ tR := le_trans hdTm htR_lo
    let pS : RobotTrajectory :=
      { pos := fun t ↦ if t ≤ tS then (noSpeedAwayPreS f hf I.dist hd).pos t
          else 1 * t + (-I.dist * (noSpeedAwayUnitTime f m + 2 * noSpeedAwayUnitDistS f m))
        lip := lipschitzWith_one_ite_le _ _ tS (noSpeedAwayPreS f hf I.dist hd).lip
          (lipschitzWith_one_affine 1 _ (by norm_num)) hpS_match
        start_zero := by simp [htS_nn, (noSpeedAwayPreS f hf I.dist hd).start_zero] }
    let pR : RobotTrajectory :=
      { pos := fun t ↦ if t ≤ tR then (noSpeedAwayPreR f hf I.dist hd).pos t
          else I.speed * t + I.dist
        lip := lipschitzWith_one_ite_le _ _ tR (noSpeedAwayPreR f hf I.dist hd).lip
          (lipschitzWith_one_affine I.speed I.dist hv_abs) hpR_match
        start_zero := by simp [htR_nn, (noSpeedAwayPreR f hf I.dist hd).start_zero] }
    refine ⟨pS, pR, ⟨le_trans htS_nn htS_le_T, ?_, ?_⟩, ?_, ?_⟩
    · change (if T ≤ tS then _ else _) = targetPosAway I T
      rw [targetPosAway_right I hdir]
      split_ifs with hle
      · have hEq : T = tS := le_antisymm hle htS_le_T
        rw [hEq, hpS_match]
        have hcross : T * (1 - I.speed) =
            I.dist * (1 + noSpeedAwayUnitTime f m + 2 * noSpeedAwayUnitDistS f m) :=
          (eq_div_iff h1v.ne').mp hT_eq
        rw [hEq] at hcross
        linarith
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
      simp [pS, pR, h1, h2]
    · intro _ t _ htle
      change t ≤ tS at htle
      simp [pS, htle]
  | left =>
    by_cases hvS : I.speed ≤ guessSpeed f (2 * m)
    · let t₁ := I.dist * (1 + noSpeedAwayUnitTime f m) / (1 - I.speed)
      have hT_eq : T = t₁ + 2 * (t₁ - I.dist * noSpeedAwayUnitTime f m) / (1 - I.speed) :=
        noSpeedAwayCaptureTime_left_le hf hdir hvS
      have ht₁_lo : I.dist * noSpeedAwayUnitTime f m ≤ t₁ := by
        simp only [t₁]; rw [le_div_iff₀ h1v]; nlinarith
      have ht₁_hiS : t₁ ≤ I.dist * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistS f m) := by
        simp only [t₁]
        rw [div_le_iff₀ h1v, noSpeedAwayUnitDistS_eq_div]
        have h1g : 0 < 1 - guessSpeed f (2 * m) := sub_pos.mpr (guessSpeed_lt_one f _)
        have hstep : (1 + I.speed * noSpeedAwayUnitTime f m) / (1 - I.speed) ≤
            (1 + guessSpeed f (2 * m) * noSpeedAwayUnitTime f m) / (1 - guessSpeed f (2 * m)) := by
          rw [div_le_div_iff₀ h1v h1g]; nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep hd.le
        have hLHS : I.dist * ((1 + I.speed * noSpeedAwayUnitTime f m) / (1 - I.speed)) =
            (I.dist * (1 + noSpeedAwayUnitTime f m) -
              I.dist * noSpeedAwayUnitTime f m * (1 - I.speed)) / (1 - I.speed) := by ring
        rw [hLHS, div_le_iff₀ h1v] at hmul
        linarith
      have ht₁_hiR : t₁ ≤ I.dist * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m) :=
        le_trans ht₁_hiS (by nlinarith [noSpeedAwayUnitDistS_lt_R1 hf m])
      have ht₁_nn : 0 ≤ t₁ := le_trans hdTm ht₁_lo
      have ht₁_le_T : t₁ ≤ T := by
        rw [hT_eq]
        have : 0 ≤ 2 * (t₁ - I.dist * noSpeedAwayUnitTime f m) / (1 - I.speed) :=
          div_nonneg (by linarith) h1v.le
        linarith
      have hpS_match : (noSpeedAwayPreS f hf I.dist hd).pos t₁ = (-I.speed) * t₁ + (-I.dist) := by
        simp only [noSpeedAwayPreS]
        rw [noSpeedAwayPreSPos_seg0 hf hd m ht₁_lo ht₁_hiS]
        simp only [t₁]; field_simp [h1v.ne']; ring
      have hpR_match : (noSpeedAwayPreR f hf I.dist hd).pos t₁ =
          (-1) * t₁ + (2 * t₁ - I.dist * noSpeedAwayUnitTime f m) := by
        simp only [noSpeedAwayPreR]
        rw [noSpeedAwayPreRPos_seg0 hf hd m ht₁_lo ht₁_hiR]
        ring
      let pS : RobotTrajectory :=
        { pos := fun t ↦ if t ≤ t₁ then (noSpeedAwayPreS f hf I.dist hd).pos t
            else (-I.speed) * t + (-I.dist)
          lip := lipschitzWith_one_ite_le _ _ t₁ (noSpeedAwayPreS f hf I.dist hd).lip
            (lipschitzWith_one_affine (-I.speed) (-I.dist) hnv_abs) hpS_match
          start_zero := by simp [ht₁_nn, (noSpeedAwayPreS f hf I.dist hd).start_zero] }
      let pR : RobotTrajectory :=
        { pos := fun t ↦ if t ≤ t₁ then (noSpeedAwayPreR f hf I.dist hd).pos t
            else (-1) * t + (2 * t₁ - I.dist * noSpeedAwayUnitTime f m)
          lip := lipschitzWith_one_ite_le _ _ t₁ (noSpeedAwayPreR f hf I.dist hd).lip
            (lipschitzWith_one_affine (-1) _ (by norm_num)) hpR_match
          start_zero := by simp [ht₁_nn, (noSpeedAwayPreR f hf I.dist hd).start_zero] }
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
          have hzero : t₁ = I.dist * noSpeedAwayUnitTime f m := by
            have : 2 * (t₁ - I.dist * noSpeedAwayUnitTime f m) / (1 - I.speed) = 0 := by linarith
            have := (div_eq_zero_iff.mp this).resolve_right h1v.ne'
            linarith
          simp only [t₁] at hzero
          have := (div_eq_iff h1v.ne').mp hzero
          nlinarith
        · rw [hT_eq]; simp only [t₁]; field_simp [h1v.ne']; ring
      · intro t _ htle
        have hle1 : t ≤ t₁ := le_trans htle ht₁_lo
        simp [pS, pR, hle1]
    · push Not at hvS
      have hT_eq : T = I.dist * (1 + noSpeedAwayUnitMidTime f m) / (1 - I.speed) :=
        noSpeedAwayCaptureTime_left_gt hf hdir hvS
      have hTmid_nn : 0 ≤ noSpeedAwayUnitMidTime f m := by
        unfold noSpeedAwayUnitMidTime
        have := noSpeedAwayUnitDistS_pos f m
        have := noSpeedAwayUnitDistS_lt_R1 hf m
        linarith
      have hdTmid : 0 ≤ I.dist * noSpeedAwayUnitMidTime f m := mul_nonneg hd.le hTmid_nn
      have hT_lo_mid : I.dist * noSpeedAwayUnitMidTime f m ≤ T := by
        rw [hT_eq, le_div_iff₀ h1v]; nlinarith
      have hT_loS : I.dist * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m +
          noSpeedAwayUnitDistS f m) ≤ T := by
        have hle : noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m +
            noSpeedAwayUnitDistS f m ≤ noSpeedAwayUnitMidTime f m := by
          unfold noSpeedAwayUnitMidTime; linarith [noSpeedAwayUnitDistS_lt_R1 hf m]
        nlinarith
      have hT_loR : I.dist * (noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m) ≤ T := by
        have hle : noSpeedAwayUnitTime f m + noSpeedAwayUnitDistR1 f m ≤
            noSpeedAwayUnitMidTime f m := by
          unfold noSpeedAwayUnitMidTime
          linarith [noSpeedAwayUnitDistS_pos f m, noSpeedAwayUnitDistS_lt_R1 hf m]
        nlinarith
      have hT_hi : T ≤ I.dist * (noSpeedAwayUnitMidTime f m + noSpeedAwayUnitDistR2 f m) := by
        rw [hT_eq, div_le_iff₀ h1v, noSpeedAwayUnitDistR2_eq_div]
        have h1g : 0 < 1 - guessSpeed f (2 * m + 1) := sub_pos.mpr (guessSpeed_lt_one f _)
        have hstep : (1 + I.speed * noSpeedAwayUnitMidTime f m) / (1 - I.speed) ≤
            (1 + guessSpeed f (2 * m + 1) * noSpeedAwayUnitMidTime f m) /
              (1 - guessSpeed f (2 * m + 1)) := by
          rw [div_le_div_iff₀ h1v h1g]; nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep hd.le
        have hLHS : I.dist * ((1 + I.speed * noSpeedAwayUnitMidTime f m) / (1 - I.speed)) =
            (I.dist * (1 + noSpeedAwayUnitMidTime f m) -
              I.dist * noSpeedAwayUnitMidTime f m * (1 - I.speed)) / (1 - I.speed) := by ring
        rw [hLHS, div_le_iff₀ h1v] at hmul
        linarith
      refine ⟨noSpeedAwayPreS f hf I.dist hd, noSpeedAwayPreR f hf I.dist hd,
        ⟨le_trans hdTmid hT_lo_mid, ?_, ?_⟩,
        fun _ _ _ ↦ ⟨rfl, rfl⟩, fun h ↦ by simp at h⟩
      · simp only [noSpeedAwayPreS, targetPosAway_left I hdir]
        rw [noSpeedAwayPreSPos_seg2 hf hd m hT_loS hT_hi, hT_eq]
        field_simp [h1v.ne']; ring
      · simp only [noSpeedAwayPreR, targetPosAway_left I hdir]
        rw [noSpeedAwayPreRPos_seg1 hf hd m hT_loR hT_hi, hT_eq]
        field_simp [h1v.ne']; ring

/-- Co-located doubling search algorithm (both robots follow `noSpeedAwayPreR`), witnessing
that `NoSpeedAwayAlgorithm d hd` is constructively inhabited for every `d > 0` (non-vacuity
for Theorem 7 `noSpeedAway_lower_bound`). -/
noncomputable def noSpeedAwayCoLocatedAlg (d : ℝ) (hd : 0 < d) : NoSpeedAwayAlgorithm d hd where
  preS := noSpeedAwayPreR (fun k ↦ 2 ^ k) (fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h) d hd
  preR := noSpeedAwayPreR (fun k ↦ 2 ^ k) (fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h) d hd
  trajS := fun _ _ ↦
    noSpeedAwayPreR (fun k ↦ 2 ^ k) (fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h) d hd
  trajR := fun _ _ ↦
    noSpeedAwayPreR (fun k ↦ 2 ^ k) (fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h) d hd
  causal := fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩
  captureTime := fun I _ ↦
    let hf : StrictMono (fun k : ℕ ↦ 2 ^ k) := fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h
    let m := noSpeedAwayCaptureIter hf I
    match I.dir with
    | .right => I.dist * (1 + noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m) / (1 - I.speed)
    | .left => I.dist * (1 + noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m) / (1 - I.speed)
  captures := fun I hI ↦ by
    set hf : StrictMono (fun k : ℕ ↦ 2 ^ k) := fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h
    set m := noSpeedAwayCaptureIter hf I
    have hm_spec : I.speed ≤ guessSpeed (fun k ↦ 2 ^ k) (2 * m + 1) :=
      noSpeedAwayCaptureIter_spec hf I
    have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
    have hTm : 0 ≤ noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m := noSpeedAwayUnitTime_nonneg _ m
    have hdTm : 0 ≤ I.dist * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m :=
      mul_nonneg I.dist_pos.le hTm
    subst hI
    cases hdir : I.dir with
    | right =>
      set tR := I.dist * (1 + noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m) / (1 - I.speed)
      have htR_lo : I.dist * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m ≤ tR := by
        simp only [tR]; rw [le_div_iff₀ h1v]; nlinarith [I.dist_pos, I.speed_nonneg]
      have htR_hi :
          tR ≤ I.dist * (noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m +
            noSpeedAwayUnitDistR1 (fun k ↦ 2 ^ k) m) := by
        simp only [tR]
        rw [div_le_iff₀ h1v, noSpeedAwayUnitDistR1_eq_div]
        have h1g : 0 < 1 - guessSpeed (fun k ↦ 2 ^ k) (2 * m + 1) :=
          sub_pos.mpr (guessSpeed_lt_one _ _)
        have hstep : (1 + I.speed * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m) / (1 - I.speed) ≤
            (1 + guessSpeed (fun k ↦ 2 ^ k) (2 * m + 1) * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m) /
              (1 - guessSpeed (fun k ↦ 2 ^ k) (2 * m + 1)) := by
          rw [div_le_div_iff₀ h1v h1g]; nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep I.dist_pos.le
        have hLHS : I.dist * ((1 + I.speed * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m) /
            (1 - I.speed)) =
            (I.dist * (1 + noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m) -
              I.dist * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m * (1 - I.speed)) / (1 - I.speed) := by
          ring
        rw [hLHS, div_le_iff₀ h1v] at hmul; linarith
      have hmeet : (noSpeedAwayPreR (fun k ↦ 2 ^ k) hf I.dist hd).pos tR =
          targetPosAway I tR := by
        simp only [noSpeedAwayPreR, targetPosAway_right I hdir]
        rw [noSpeedAwayPreRPos_seg0 hf hd m htR_lo htR_hi]
        simp only [tR]; field_simp [h1v.ne']; ring
      exact ⟨le_trans hdTm htR_lo, hmeet, hmeet⟩
    | left =>
      set T := I.dist * (1 + noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m) / (1 - I.speed)
      have hTmid_nn : 0 ≤ noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m := by
        unfold noSpeedAwayUnitMidTime
        linarith [noSpeedAwayUnitDistS_pos (fun k ↦ 2 ^ k) m,
          noSpeedAwayUnitDistS_lt_R1 hf m]
      have hdTmid : 0 ≤ I.dist * noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m :=
        mul_nonneg I.dist_pos.le hTmid_nn
      have hT_lo_mid : I.dist * noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m ≤ T := by
        simp only [T]; rw [le_div_iff₀ h1v]; nlinarith [I.dist_pos, I.speed_nonneg]
      have hT_loR : I.dist * (noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m +
          noSpeedAwayUnitDistR1 (fun k ↦ 2 ^ k) m) ≤ T := by
        have hle : noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m +
            noSpeedAwayUnitDistR1 (fun k ↦ 2 ^ k) m ≤
            noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m := by
          unfold noSpeedAwayUnitMidTime
          linarith [noSpeedAwayUnitDistS_pos (fun k ↦ 2 ^ k) m,
            noSpeedAwayUnitDistS_lt_R1 hf m]
        nlinarith [I.dist_pos]
      have hT_hi : T ≤ I.dist * (noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m +
          noSpeedAwayUnitDistR2 (fun k ↦ 2 ^ k) m) := by
        simp only [T]
        rw [div_le_iff₀ h1v, noSpeedAwayUnitDistR2_eq_div]
        have h1g : 0 < 1 - guessSpeed (fun k ↦ 2 ^ k) (2 * m + 1) :=
          sub_pos.mpr (guessSpeed_lt_one _ _)
        have hstep : (1 + I.speed * noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m) / (1 - I.speed) ≤
            (1 + guessSpeed (fun k ↦ 2 ^ k) (2 * m + 1) *
              noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m) /
              (1 - guessSpeed (fun k ↦ 2 ^ k) (2 * m + 1)) := by
          rw [div_le_div_iff₀ h1v h1g]; nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep I.dist_pos.le
        have hLHS : I.dist * ((1 + I.speed * noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m) /
            (1 - I.speed)) =
            (I.dist * (1 + noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m) -
              I.dist * noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m * (1 - I.speed)) /
              (1 - I.speed) := by ring
        rw [hLHS, div_le_iff₀ h1v] at hmul; linarith
      have hmeet : (noSpeedAwayPreR (fun k ↦ 2 ^ k) hf I.dist hd).pos T =
          targetPosAway I T := by
        simp only [noSpeedAwayPreR, targetPosAway_left I hdir]
        rw [noSpeedAwayPreRPos_seg1 hf hd m hT_loR hT_hi]
        simp only [T]; field_simp [h1v.ne']; ring
      exact ⟨le_trans hdTmid hT_lo_mid, hmeet, hmeet⟩

end

end Papers.arxiv_2508_04870
