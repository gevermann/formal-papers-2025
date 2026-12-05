module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_00301.RecurrenceMonotonicity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotonicity of Recurrence (R), Bounding Sequences, and Existence of Stationary Trajectories

This module formalizes Section 3.2 (`main.tex` lines 556–660 and 809–811) of `arXiv:2504.00301`
under standard Lean axioms:

1. **Inverse-time integral identity and position-speed step formula**: for any sequence satisfying
   `IsRecurrenceR`, the passage time between positions $0 \le a \le b$ equals
   $\int_a^b (v_k(t_k(s)))^{-1}\,ds$, and the speed-at-position $v_{k+1}(t_{k+1}(x))$ equals
   $q_{j_k(x)}$ on cumulative stage-distance intervals.
2. **Monotonicity of Recurrence (R)**: order preservation of speed-at-position
   `IsRecurrenceR.rightDeriv_trajInv_le` and trajectory comparison
   `IsRecurrenceR.le_of_rightDeriv_trajInv_le`.
3. **Minimal and maximal bounding sequences**: `lowerSpeed0`, `upperSpeed0`, `lowerTraj0`,
   `upperTraj0`, `lowerTrajSeq` ($y_k^-$), `upperTrajSeq` ($y_k^+$), their initial
   speed-at-position formulas, and sandwiching of any compatible `IsRecurrenceR` sequence (in
   particular any stationary trajectory).
4. **Monotone convergence and existence of stationary trajectories**: monotonicity in $k$ of
   `lowerTrajSeq` and `upperTrajSeq`, convergence to pointwise limits `lowerLimitTraj`
   ($y_\infty^-$) and `upperLimitTraj` ($y_\infty^+$), and proof that both limits satisfy
   `IsStationaryTrajectory`.

## Main declarations

- `Papers.arxiv_2504_00301.IsRecurrenceR.trajInv_sub_eq_integral`,
  `Papers.arxiv_2504_00301.stageDist`, `Papers.arxiv_2504_00301.cumStageDist`,
  `Papers.arxiv_2504_00301.speedStageIdx`,
  `Papers.arxiv_2504_00301.IsRecurrenceR.rightDeriv_trajInv_succ_eq`
- `Papers.arxiv_2504_00301.IsRecurrenceR.rightDeriv_trajInv_le`,
  `Papers.arxiv_2504_00301.IsRecurrenceR.trajInv_loc_sub_le`,
  `Papers.arxiv_2504_00301.IsRecurrenceR.le_of_rightDeriv_trajInv_le`
- `Papers.arxiv_2504_00301.lowerSpeed0`, `Papers.arxiv_2504_00301.upperSpeed0`,
  `Papers.arxiv_2504_00301.lowerTraj0`, `Papers.arxiv_2504_00301.upperTraj0`,
  `Papers.arxiv_2504_00301.lowerSpeedAtPos`,
  `Papers.arxiv_2504_00301.lowerTrajSeq`, `Papers.arxiv_2504_00301.upperTrajSeq`,
  `Papers.arxiv_2504_00301.lowerTrajSeq_le_and_le_upperTrajSeq`,
  `Papers.arxiv_2504_00301.lowerTrajSeq_le_of_isStationaryTrajectory`,
  `Papers.arxiv_2504_00301.le_upperTrajSeq_of_isStationaryTrajectory`
- `Papers.arxiv_2504_00301.lowerTrajSeq_le_succ`,
  `Papers.arxiv_2504_00301.upperTrajSeq_succ_le`,
  `Papers.arxiv_2504_00301.lowerLimitTraj`, `Papers.arxiv_2504_00301.upperLimitTraj`,
  `Papers.arxiv_2504_00301.tendsto_lowerTrajSeq`,
  `Papers.arxiv_2504_00301.tendsto_upperTrajSeq`,
  `Papers.arxiv_2504_00301.isStationaryTrajectory_lowerLimitTraj`,
  `Papers.arxiv_2504_00301.isStationaryTrajectory_upperLimitTraj`,
  `Papers.arxiv_2504_00301.exists_isStationaryTrajectory`

## Source correspondence

- `main.tex`:
  - `\label{lemma:increasingDynamics}`,
    `\label{eq:formulaMonotonicity4}` (lines 556–594):
    `IsRecurrenceR.trajInv_sub_eq_integral`, `stageDist`, `cumStageDist`, `speedStageIdx`,
    `IsRecurrenceR.rightDeriv_trajInv_succ_eq`, `IsRecurrenceR.rightDeriv_trajInv_le`.
  - `\label{proposition:increasingDynamics}` (lines 598–611):
    `IsRecurrenceR.trajInv_loc_sub_le`, `IsRecurrenceR.le_of_rightDeriv_trajInv_le`.
  - `\label{def:SpeedMajMin}`,
    `\label{proposition:boundingTrajectories}` (lines 614–660, 809–811):
    `lowerSpeed0`, `upperSpeed0`, `lowerTraj0`, `upperTraj0`, `lowerSpeedAtPos`, `lowerTrajSeq`,
    `upperTrajSeq`, `isRecurrenceR_lowerTrajSeq`, `isRecurrenceR_upperTrajSeq`,
    `rightDeriv_lowerTrajSeq_zero_trajInv`, `rightDeriv_upperTrajSeq_zero_trajInv`,
    `lowerTrajSeq_le_and_le_upperTrajSeq`, `lowerTrajSeq_le_of_isStationaryTrajectory`,
    `le_upperTrajSeq_of_isStationaryTrajectory`, `lowerTrajSeq_le_succ`, `upperTrajSeq_succ_le`,
    `lowerLimitTraj`, `upperLimitTraj`, `tendsto_lowerTrajSeq`, `tendsto_upperTrajSeq`,
    `isStationaryTrajectory_lowerLimitTraj`, `isStationaryTrajectory_upperLimitTraj`,
    `exists_isStationaryTrajectory`.

## Formalization Notes

None. (In the prose remark `\label{eq:formulaMonotonicity4}` before the proof of
`\label{lemma:increasingDynamics}`, right-differentiation makes the speed jump at each stage
threshold $\Delta_{k,j}$ rather than strictly after it, so `speedStageIdx` uses strict upper
threshold comparison $x < \Delta_{k,j}$, equivalently $\Delta_{k,j-1} \le x$;
`\label{lemma:increasingDynamics}` and `\label{proposition:increasingDynamics}` hold verbatim.)
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function MeasureTheory Set Topology

/-! ### 1. Inverse-time integral identity and monotonicity of Recurrence (R) -/

private lemma inv_integral_of_card_le {f : ℝ → ℝ} (hcar : IsCarTrajectory f)
    {B : Finset ℝ}
    (haff : ∀ u v : ℝ, 0 ≤ u → u < v → (∀ t ∈ Ioo u v, t ∉ B) →
      (∀ s ∈ Icc u v, f s = f u + rightDeriv f u * (s - u)) ∧
        ∀ t ∈ Ico u v, rightDeriv f t = rightDeriv f u)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < rightDeriv f t) :
    ∀ (n : ℕ) {a b : ℝ}, 0 ≤ a → a ≤ b →
      (B.filter fun t ↦ trajInv f a < t ∧ t < trajInv f b).card ≤ n →
        IntervalIntegrable (fun s ↦ (rightDeriv f (trajInv f s))⁻¹) volume a b ∧
          trajInv f b - trajInv f a = ∫ s in a..b, (rightDeriv f (trajInv f s))⁻¹
  | 0, a, b, ha, hab, hcard => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨IntervalIntegrable.refl, by simp⟩
    · let t₁ := trajInv f a
      let t₂ := trajInv f b
      have ht₁ : 0 ≤ t₁ := trajInv_nonneg hcar a
      have ht₁₂ : t₁ < t₂ := strictMonoOn_trajInv hcar ha (ha.trans hab) hlt
      have hemp : (B.filter fun t ↦ t₁ < t ∧ t < t₂) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hdisj : ∀ t ∈ Ioo t₁ t₂, t ∉ B := fun t ht hb ↦ by
        have hmem : t ∈ B.filter fun x ↦ t₁ < x ∧ x < t₂ :=
          Finset.mem_filter.mpr ⟨hb, ht.1, ht.2⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty t hmem
      obtain ⟨hf_aff, hd_const⟩ := haff t₁ t₂ ht₁ ht₁₂ hdisj
      let c := rightDeriv f t₁
      have hc_pos : 0 < c := hpos t₁ ht₁
      have heq_on : EqOn (fun _ : ℝ ↦ c⁻¹) (fun s ↦ (rightDeriv f (trajInv f s))⁻¹) (Ioo a b) := by
        intro s hs
        have hs0 : 0 ≤ s := ha.trans hs.1.le
        have hts : trajInv f s ∈ Ico t₁ t₂ :=
          ⟨(strictMonoOn_trajInv hcar ha hs0 hs.1).le,
            strictMonoOn_trajInv hcar hs0 (ha.trans hab) hs.2⟩
        simp only [c, hd_const (trajInv f s) hts]
      have huIoo : EqOn (fun _ : ℝ ↦ c⁻¹) (fun s ↦ (rightDeriv f (trajInv f s))⁻¹) (uIoo a b) := by
        rwa [uIoo_of_le hab]
      have hint : IntervalIntegrable (fun s ↦ (rightDeriv f (trajInv f s))⁻¹) volume a b :=
        (intervalIntegrable_const (c := c⁻¹)).congr_uIoo huIoo
      refine ⟨hint, ?_⟩
      rw [← intervalIntegral.integral_congr_Ioo_of_le hab heq_on,
        intervalIntegral.integral_const, smul_eq_mul]
      have hft₂ := hf_aff t₂ ⟨ht₁₂.le, le_rfl⟩
      rw [apply_trajInv hcar (ha.trans hab), apply_trajInv hcar ha] at hft₂
      have hba : b - a = c * (t₂ - t₁) := by dsimp [c]; linarith
      rw [hba, mul_right_comm, mul_inv_cancel₀ hc_pos.ne', one_mul]
  | n + 1, a, b, ha, hab, hcard => by
    by_cases hemp : (B.filter fun t ↦ trajInv f a < t ∧ t < trajInv f b) = ∅
    · exact inv_integral_of_card_le hcar haff hpos 0 ha hab (by simp [hemp])
    · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨_, hat₀, ht₀b⟩ := Finset.mem_filter.mp ht₀
      have ht₀_nn : 0 ≤ t₀ := (trajInv_nonneg hcar a).trans hat₀.le
      let m := f t₀
      have ham : a < m := by
        have hlt := hcar.strictMonoOn (trajInv_nonneg hcar a) ht₀_nn hat₀
        rwa [apply_trajInv hcar ha] at hlt
      have hmb : m < b := by
        have hlt := hcar.strictMonoOn ht₀_nn (trajInv_nonneg hcar b) ht₀b
        rwa [apply_trajInv hcar (ha.trans hab)] at hlt
      have htm : trajInv f m = t₀ := trajInv_apply hcar ht₀_nn
      have hcard₁ : (B.filter fun t ↦ trajInv f a < t ∧ t < trajInv f m).card ≤ n := by
        rw [htm]
        have hlt : (B.filter fun t ↦ trajInv f a < t ∧ t < t₀).card <
            (B.filter fun t ↦ trajInv f a < t ∧ t < trajInv f b).card :=
          Finset.card_lt_card ⟨fun x hx ↦ by
            obtain ⟨hxB, h1, h2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxB, h1, h2.trans ht₀b⟩,
            fun hsub ↦ (Finset.mem_filter.mp (hsub ht₀)).2.2.false⟩
        omega
      have hcard₂ : (B.filter fun t ↦ trajInv f m < t ∧ t < trajInv f b).card ≤ n := by
        rw [htm]
        have hlt : (B.filter fun t ↦ t₀ < t ∧ t < trajInv f b).card <
            (B.filter fun t ↦ trajInv f a < t ∧ t < trajInv f b).card :=
          Finset.card_lt_card ⟨fun x hx ↦ by
            obtain ⟨hxB, h1, h2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxB, hat₀.trans h1, h2⟩,
            fun hsub ↦ (Finset.mem_filter.mp (hsub ht₀)).2.1.false⟩
        omega
      obtain ⟨hint₁, heq₁⟩ := inv_integral_of_card_le hcar haff hpos n ha ham.le hcard₁
      obtain ⟨hint₂, heq₂⟩ :=
        inv_integral_of_card_le hcar haff hpos n (ha.trans ham.le) hmb.le hcard₂
      refine ⟨hint₁.trans hint₂, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂, ← heq₁, ← heq₂]
      ring

/-- Interval integrability of $(D^+ y_k(t_k(s)))^{-1}$ on $[a, b] \subseteq [0, \infty)$ under
`IsRecurrenceR w hN y`. -/
theorem IsRecurrenceR.intervalIntegrable_inv_rightDeriv_trajInv {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ (rightDeriv (y k) (trajInv (y k) s))⁻¹) volume a b := by
  classical
  obtain ⟨B, _, _, haff⟩ := (hy.isPiecewiseLinearOnIci k).exists_finset_affine_rightDeriv
  exact (inv_integral_of_card_le (hy.isCarTrajectory k) haff
    (fun _ ht ↦ hy.rightDeriv_pos k ht)
    (B.filter fun t ↦ trajInv (y k) a < t ∧ t < trajInv (y k) b).card ha hab le_rfl).1

/-- Inverse-time integral identity $t_k(b) - t_k(a) = \int_a^b (v_k(t_k(s)))^{-1}\,ds$ for
$0 \le a \le b$ under `IsRecurrenceR w hN y`. -/
theorem IsRecurrenceR.trajInv_sub_eq_integral {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    trajInv (y k) b - trajInv (y k) a =
      ∫ s in a..b, (rightDeriv (y k) (trajInv (y k) s))⁻¹ := by
  classical
  obtain ⟨B, _, _, haff⟩ := (hy.isPiecewiseLinearOnIci k).exists_finset_affine_rightDeriv
  exact (inv_integral_of_card_le (hy.isCarTrajectory k) haff
    (fun _ ht ↦ hy.rightDeriv_pos k ht)
    (B.filter fun t ↦ trajInv (y k) a < t ∧ t < trajInv (y k) b).card ha hab le_rfl).2

/-- Distance $\delta_{k,j} = q_j (t_k(a_{j+1}) - t_k(a_j))$ traveled by car $k + 1$ at speed $q_j$
for $j + 1 < N$ (with $0$ as totalized sentinel at the unbounded last stage $j = N - 1$). -/
noncomputable def stageDist {N : ℕ} (w : ParamSpace N) (y : ℕ → ℝ → ℝ) (k : ℕ) (j : Fin N) : ℝ :=
  if h : j.val + 1 < N then
    w.cum j * (trajInv (y k) (w.loc ⟨j.val + 1, h⟩) - trajInv (y k) (w.loc j))
  else 0

/-- Definitional formula for `stageDist`. -/
theorem stageDist_def {N : ℕ} (w : ParamSpace N) (y : ℕ → ℝ → ℝ) (k : ℕ) (j : Fin N) :
    stageDist w y k j =
      if h : j.val + 1 < N then
        w.cum j * (trajInv (y k) (w.loc ⟨j.val + 1, h⟩) - trajInv (y k) (w.loc j))
      else 0 := by rfl

/-- Cumulative stage distance $\Delta_{k,i} = \sum_{j < i} \delta_{k,j}$ reached by car $k + 1$
before switching above speed $q_i$. -/
noncomputable def cumStageDist {N : ℕ} (w : ParamSpace N) (y : ℕ → ℝ → ℝ) (k : ℕ)
    (i : Fin N) : ℝ :=
  ∑ j : Fin N with j < i, stageDist w y k j

/-- Definitional formula for `cumStageDist`. -/
theorem cumStageDist_def {N : ℕ} (w : ParamSpace N) (y : ℕ → ℝ → ℝ) (k : ℕ) (i : Fin N) :
    cumStageDist w y k i = ∑ j : Fin N with j < i, stageDist w y k j := by rfl

/-- Nonemptiness of the upper-threshold index filter defining `speedStageIdx`. -/
theorem speedStageSet_nonempty {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : ℕ → ℝ → ℝ)
    (k : ℕ) (x : ℝ) :
    (Finset.univ.filter fun j : Fin N ↦
      ∀ h : j.val + 1 < N, x < cumStageDist w y k ⟨j.val + 1, h⟩).Nonempty := by
  classical
  refine ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩⟩
  dsimp at h
  omega

/-- Stage index $j_k(x) \in \mathrm{Fin}\,N$ giving the active speed $q_{j_k(x)}$ of car $k + 1$
at position $x \ge 0$, defined as the least $j$ with $x < \Delta_{k, j+1}$ (unbounded for
$j = N - 1$). -/
noncomputable def speedStageIdx {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : ℕ → ℝ → ℝ) (k : ℕ)
    (x : ℝ) : Fin N := by
  classical
  exact (Finset.univ.filter fun j : Fin N ↦
    ∀ h : j.val + 1 < N, x < cumStageDist w y k ⟨j.val + 1, h⟩).min'
    (speedStageSet_nonempty w hN y k x)

/-- Definitional formula for `speedStageIdx`. -/
theorem speedStageIdx_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : ℕ → ℝ → ℝ) (k : ℕ)
    (x : ℝ) :
    speedStageIdx w hN y k x =
      by
        classical
        exact (Finset.univ.filter fun j : Fin N ↦
          ∀ h : j.val + 1 < N, x < cumStageDist w y k ⟨j.val + 1, h⟩).min'
          (speedStageSet_nonempty w hN y k x) := by rfl

private lemma rampStep_sub_succ_mono {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s : Fin N → ℝ}
    (hs : Monotone s) (m : ℕ) (hm : m + 1 < N) :
    rampStep w hN s (s ⟨m + 1, hm⟩ - s ⟨0, hN⟩) -
        rampStep w hN s (s ⟨m, Nat.lt_of_succ_lt hm⟩ - s ⟨0, hN⟩) =
      w.cum ⟨m, Nat.lt_of_succ_lt hm⟩ *
        (s ⟨m + 1, hm⟩ - s ⟨m, Nat.lt_of_succ_lt hm⟩) := by
  let i₀ : Fin N := ⟨m, Nat.lt_of_succ_lt hm⟩
  let i₁ : Fin N := ⟨m + 1, hm⟩
  rw [rampStep_def, rampStep_def, ← Finset.sum_sub_distrib, w.cum_def, cumRate_def, Finset.sum_mul,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j ≤ i₀
  · have hj₁ : s j ≤ s i₁ := hs (hji.trans (Fin.mk_le_mk.mpr (Nat.le_succ m)))
    have hj₀ : s j ≤ s i₀ := hs hji
    rw [ite_eq_left hji, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have hij : i₁ ≤ j := Fin.mk_le_mk.mpr (by
      have := not_le.mp hji; rw [Fin.lt_def] at this; dsimp [i₀] at this; omega)
    have hj₁ : s i₁ ≤ s j := hs hij
    have hj₀ : s i₀ ≤ s j := hs ((Fin.mk_le_mk.mpr (Nat.le_succ m)).trans hij)
    rw [ite_eq_right hji, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

private lemma apply_succ_loc_sub_eq_cumStageDist_mk {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) (k : ℕ) :
    ∀ (m : ℕ) (hm : m < N),
      y (k + 1) (trajInv (y k) (w.loc ⟨m, hm⟩) - trajInv (y k) (w.loc ⟨0, hN⟩)) =
        cumStageDist w y k ⟨m, hm⟩
  | 0, hm => by
    have hzero : (⟨0, hm⟩ : Fin N) = ⟨0, hN⟩ := rfl
    rw [hzero, sub_self, (hy.isCarTrajectory (k + 1)).apply_zero, cumStageDist_def]
    exact (Finset.sum_eq_zero fun j hj ↦ by simp [Fin.lt_def] at hj).symm
  | m + 1, hm => by
    let s : Fin N → ℝ := fun j ↦ trajInv (y k) (w.loc j)
    have hs : Monotone s := (monotone_trajInv (hy.isCarTrajectory k)).comp w.loc_strictMono.monotone
    have ht₁ : 0 ≤ s ⟨m + 1, hm⟩ - s ⟨0, hN⟩ :=
      sub_nonneg.mpr (hs (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have ht₀ : 0 ≤ s ⟨m, Nat.lt_of_succ_lt hm⟩ - s ⟨0, hN⟩ :=
      sub_nonneg.mpr (hs (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hih := apply_succ_loc_sub_eq_cumStageDist_mk hy k m (Nat.lt_of_succ_lt hm)
    rw [hy.eq_rampStep (Nat.succ_pos k) ht₁]
    rw [hy.eq_rampStep (Nat.succ_pos k) ht₀] at hih
    simp only [Nat.succ_sub_one] at hih ⊢
    have hstep := rampStep_sub_succ_mono w hN hs m hm
    have hset : ({j : Fin N | j < ⟨m + 1, hm⟩} : Finset (Fin N)) =
        insert ⟨m, Nat.lt_of_succ_lt hm⟩
          ({j : Fin N | j < ⟨m, Nat.lt_of_succ_lt hm⟩} : Finset (Fin N)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.lt_def]
      omega
    have hnot : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin N) ∉
        ({j : Fin N | j < ⟨m, Nat.lt_of_succ_lt hm⟩} : Finset (Fin N)) := by simp
    have hsd : stageDist w y k ⟨m, Nat.lt_of_succ_lt hm⟩ =
        w.cum ⟨m, Nat.lt_of_succ_lt hm⟩ * (s ⟨m + 1, hm⟩ - s ⟨m, Nat.lt_of_succ_lt hm⟩) := by
      simp [stageDist_def, hm, s]
    rw [cumStageDist_def, hset, Finset.sum_insert hnot, ← cumStageDist_def, hsd]
    dsimp [s] at hih hstep ⊢
    linarith

/-- At switching time $t_k(a_i) - t_k(a_1)$, trajectory $y_{k+1}$ reaches position
`cumStageDist w y k i`. -/
theorem IsRecurrenceR.apply_succ_trajInv_sub_eq_cumStageDist {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) (k : ℕ) (i : Fin N) :
    y (k + 1) (trajInv (y k) (w.loc i) - trajInv (y k) (w.loc ⟨0, hN⟩)) =
      cumStageDist w y k i :=
  apply_succ_loc_sub_eq_cumStageDist_mk hy k i.val i.isLt

private lemma strictMono_cumStageDist {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) : StrictMono (cumStageDist w y k) := by
  intro i₁ i₂ hlt
  rw [← hy.apply_succ_trajInv_sub_eq_cumStageDist k i₁,
    ← hy.apply_succ_trajInv_sub_eq_cumStageDist k i₂]
  have hcar_k := hy.isCarTrajectory k
  have hcar_succ := hy.isCarTrajectory (k + 1)
  have hs_lt : trajInv (y k) (w.loc i₁) < trajInv (y k) (w.loc i₂) :=
    strictMonoOn_trajInv hcar_k (w.loc_pos i₁).le (w.loc_pos i₂).le (w.loc_strictMono hlt)
  have ht₁ : 0 ≤ trajInv (y k) (w.loc i₁) - trajInv (y k) (w.loc ⟨0, hN⟩) :=
    sub_nonneg.mpr (monotone_trajInv hcar_k (w.loc_strictMono.monotone
      (Fin.mk_le_mk.mpr (Nat.zero_le _))))
  exact hcar_succ.strictMonoOn ht₁ (ht₁.trans (by linarith)) (by linarith)

/-- Step-sum representation of $v_{k+1}(t_{k+1}(x))$ in terms of `cumStageDist` for $x \ge 0$. -/
theorem IsRecurrenceR.rightDeriv_trajInv_succ_eq_sum {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    rightDeriv (y (k + 1)) (trajInv (y (k + 1)) x) =
      ∑ i : Fin N with cumStageDist w y k i ≤ x, w.rate i := by
  have hcar_k := hy.isCarTrajectory k
  have hcar_succ := hy.isCarTrajectory (k + 1)
  rw [hy.rightDeriv_eq (Nat.succ_pos k) (trajInv_nonneg hcar_succ x)]
  simp only [Nat.succ_sub_one]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsi : 0 ≤ trajInv (y k) (w.loc i) - trajInv (y k) (w.loc ⟨0, hN⟩) :=
    sub_nonneg.mpr (monotone_trajInv hcar_k (w.loc_strictMono.monotone
      (Fin.mk_le_mk.mpr (Nat.zero_le _))))
  rw [le_trajInv_iff hcar_succ hsi hx, hy.apply_succ_trajInv_sub_eq_cumStageDist k i]

/-- Position-speed step formula $v_{k+1}(t_{k+1}(x)) = q_{j_k(x)}$ for $x \ge 0$ under
`IsRecurrenceR w hN y`. -/
theorem IsRecurrenceR.rightDeriv_trajInv_succ_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    rightDeriv (y (k + 1)) (trajInv (y (k + 1)) x) = w.cum (speedStageIdx w hN y k x) := by
  classical
  rw [hy.rightDeriv_trajInv_succ_eq_sum k hx, w.cum_def, cumRate_def]
  let S := Finset.univ.filter fun j : Fin N ↦
    ∀ h : j.val + 1 < N, x < cumStageDist w y k ⟨j.val + 1, h⟩
  let j₀ := speedStageIdx w hN y k x
  have hj₀_mem : j₀ ∈ S := S.min'_mem (speedStageSet_nonempty w hN y k x)
  have hj₀_upper : ∀ h : j₀.val + 1 < N, x < cumStageDist w y k ⟨j₀.val + 1, h⟩ :=
    (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_lower : cumStageDist w y k j₀ ≤ x := by
    by_cases hz : j₀.val = 0
    · have hj₀_eq : j₀ = ⟨0, hN⟩ := Fin.ext hz
      rw [hj₀_eq, cumStageDist_def]
      suffices (∑ j : Fin N with j < ⟨0, hN⟩, stageDist w y k j) = 0 by linarith
      exact Finset.sum_eq_zero fun j hj ↦ by simp [Fin.lt_def] at hj
    · let j_prev : Fin N := ⟨j₀.val - 1, by omega⟩
      have hlt_prev : j_prev < j₀ := by rw [Fin.lt_def]; dsimp [j_prev]; omega
      have hnot_mem : j_prev ∉ S := fun hm ↦
        (not_le.mpr hlt_prev) (S.min'_le j_prev hm)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hnot_mem
      obtain ⟨hprev, hle⟩ := hnot_mem
      have heq_idx : (⟨j_prev.val + 1, hprev⟩ : Fin N) = j₀ := by
        ext; dsimp [j_prev]; omega
      rwa [heq_idx] at hle
  have hmono_cum := (strictMono_cumStageDist hy k).monotone
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hix ↦ ?_, fun hij₀ ↦ (hmono_cum hij₀).trans hj₀_lower⟩
  by_contra! hgt
  have hlt1 : j₀.val + 1 < N := by rw [Fin.lt_def] at hgt; omega
  have hle_i : (⟨j₀.val + 1, hlt1⟩ : Fin N) ≤ i := by
    rw [Fin.le_def]; rw [Fin.lt_def] at hgt; dsimp; omega
  have := (hj₀_upper hlt1).trans_le (hmono_cum hle_i)
  linarith

private lemma trajInv_sub_le_of_step {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y₁ y₂ : ℕ → ℝ → ℝ} (hy₁ : IsRecurrenceR w hN y₁) (hy₂ : IsRecurrenceR w hN y₂) {k : ℕ}
    (hk : ∀ x : ℝ, 0 ≤ x →
      rightDeriv (y₁ k) (trajInv (y₁ k) x) ≤ rightDeriv (y₂ k) (trajInv (y₂ k) x))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    trajInv (y₂ k) b - trajInv (y₂ k) a ≤ trajInv (y₁ k) b - trajInv (y₁ k) a := by
  rw [hy₂.trajInv_sub_eq_integral k ha hab, hy₁.trajInv_sub_eq_integral k ha hab]
  refine intervalIntegral.integral_mono_on hab
    (hy₂.intervalIntegrable_inv_rightDeriv_trajInv k ha hab)
    (hy₁.intervalIntegrable_inv_rightDeriv_trajInv k ha hab) fun s hs ↦ ?_
  have hs0 : 0 ≤ s := ha.trans hs.1
  exact inv_anti₀ (hy₁.rightDeriv_pos k (trajInv_nonneg (hy₁.isCarTrajectory k) s)) (hk s hs0)

/-- Monotonicity of speed-at-position under Recurrence (R): if
$v_0^{(1)} \circ t_0^{(1)} \le v_0^{(2)} \circ t_0^{(2)}$ on $[0, \infty)$, then
$v_k^{(1)} \circ t_k^{(1)} \le v_k^{(2)} \circ t_k^{(2)}$ on $[0, \infty)$ for all
$k \in \mathbb{N}$. -/
theorem IsRecurrenceR.rightDeriv_trajInv_le {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y₁ y₂ : ℕ → ℝ → ℝ} (hy₁ : IsRecurrenceR w hN y₁) (hy₂ : IsRecurrenceR w hN y₂)
    (h0 : ∀ x : ℝ, 0 ≤ x →
      rightDeriv (y₁ 0) (trajInv (y₁ 0) x) ≤ rightDeriv (y₂ 0) (trajInv (y₂ 0) x)) :
    ∀ k : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      rightDeriv (y₁ k) (trajInv (y₁ k) x) ≤ rightDeriv (y₂ k) (trajInv (y₂ k) x)
  | 0, _, hx => h0 _ hx
  | k + 1, x, hx => by
    have ih : ∀ s : ℝ, 0 ≤ s →
        rightDeriv (y₁ k) (trajInv (y₁ k) s) ≤ rightDeriv (y₂ k) (trajInv (y₂ k) s) :=
      fun _ hs ↦ hy₁.rightDeriv_trajInv_le hy₂ h0 k hs
    have hsd : ∀ j : Fin N, stageDist w y₂ k j ≤ stageDist w y₁ k j := by
      intro j
      rw [stageDist_def, stageDist_def]
      split_ifs with hj
      · refine mul_le_mul_of_nonneg_left ?_ (w.cum_pos j).le
        exact trajInv_sub_le_of_step hy₁ hy₂ ih (w.loc_pos j).le
          (w.loc_strictMono (by rw [Fin.lt_def]; dsimp; omega)).le
      · exact le_rfl
    have hcum : ∀ i : Fin N, cumStageDist w y₂ k i ≤ cumStageDist w y₁ k i := fun i ↦
      Finset.sum_le_sum fun j _ ↦ hsd j
    rw [hy₁.rightDeriv_trajInv_succ_eq k hx, hy₂.rightDeriv_trajInv_succ_eq k hx]
    refine w.cum_strictMono.monotone ?_
    classical
    let S₁ := Finset.univ.filter fun j : Fin N ↦
      ∀ h : j.val + 1 < N, x < cumStageDist w y₁ k ⟨j.val + 1, h⟩
    let S₂ := Finset.univ.filter fun j : Fin N ↦
      ∀ h : j.val + 1 < N, x < cumStageDist w y₂ k ⟨j.val + 1, h⟩
    have hj₂_mem : speedStageIdx w hN y₂ k x ∈ S₂ :=
      S₂.min'_mem (speedStageSet_nonempty w hN y₂ k x)
    refine S₁.min'_le (speedStageIdx w hN y₂ k x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    intro h
    exact ((Finset.mem_filter.mp hj₂_mem).2 h).trans_le (hcum ⟨_, h⟩)

/-- Passage-time increment comparison $t_k^{(2)}(b) - t_k^{(2)}(a) \le t_k^{(1)}(b) - t_k^{(1)}(a)$
for $0 \le a \le b$ under initial speed-at-position dominance. -/
theorem IsRecurrenceR.trajInv_sub_le_of_rightDeriv_trajInv_le {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y₁ y₂ : ℕ → ℝ → ℝ} (hy₁ : IsRecurrenceR w hN y₁)
    (hy₂ : IsRecurrenceR w hN y₂)
    (h0 : ∀ x : ℝ, 0 ≤ x →
      rightDeriv (y₁ 0) (trajInv (y₁ 0) x) ≤ rightDeriv (y₂ 0) (trajInv (y₂ 0) x))
    (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    trajInv (y₂ k) b - trajInv (y₂ k) a ≤ trajInv (y₁ k) b - trajInv (y₁ k) a :=
  trajInv_sub_le_of_step hy₁ hy₂ (fun _ hs ↦ hy₁.rightDeriv_trajInv_le hy₂ h0 k hs) ha hab

/-- Arrival-time gap comparison
$t_k^{(2)}(a_j) - t_k^{(2)}(a_1) \le t_k^{(1)}(a_j) - t_k^{(1)}(a_1)$ for all $k \in \mathbb{N}$
and $j \in \mathrm{Fin}\,N$. -/
theorem IsRecurrenceR.trajInv_loc_sub_le {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y₁ y₂ : ℕ → ℝ → ℝ} (hy₁ : IsRecurrenceR w hN y₁) (hy₂ : IsRecurrenceR w hN y₂)
    (h0 : ∀ x : ℝ, 0 ≤ x →
      rightDeriv (y₁ 0) (trajInv (y₁ 0) x) ≤ rightDeriv (y₂ 0) (trajInv (y₂ 0) x))
    (k : ℕ) (j : Fin N) :
    trajInv (y₂ k) (w.loc j) - trajInv (y₂ k) (w.loc ⟨0, hN⟩) ≤
      trajInv (y₁ k) (w.loc j) - trajInv (y₁ k) (w.loc ⟨0, hN⟩) :=
  hy₁.trajInv_sub_le_of_rightDeriv_trajInv_le hy₂ h0 k (w.loc_pos ⟨0, hN⟩).le
    (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))

/-- Trajectory monotonicity under Recurrence (R): if
$v_0^{(1)} \circ t_0^{(1)} \le v_0^{(2)} \circ t_0^{(2)}$ on $[0, \infty)$, then
$y_k^{(1)}(t) \le y_k^{(2)}(t)$ for all $k \in \mathbb{N}$ and all $t \ge 0$. -/
theorem IsRecurrenceR.le_of_rightDeriv_trajInv_le {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y₁ y₂ : ℕ → ℝ → ℝ} (hy₁ : IsRecurrenceR w hN y₁) (hy₂ : IsRecurrenceR w hN y₂)
    (h0 : ∀ x : ℝ, 0 ≤ x →
      rightDeriv (y₁ 0) (trajInv (y₁ 0) x) ≤ rightDeriv (y₂ 0) (trajInv (y₂ 0) x))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    y₁ k t ≤ y₂ k t := by
  rcases k with _ | k
  · have hx : 0 ≤ y₁ 0 t := (hy₁.isCarTrajectory 0).apply_nonneg ht
    have hinv := hy₁.trajInv_sub_le_of_rightDeriv_trajInv_le hy₂ h0 0 le_rfl hx
    rw [trajInv_zero, sub_zero, trajInv_zero, sub_zero,
      trajInv_apply (hy₁.isCarTrajectory 0) ht] at hinv
    exact (trajInv_le_iff (hy₂.isCarTrajectory 0) hx ht).mp hinv
  · rw [hy₁.eq_rampStep (Nat.succ_pos k) ht, hy₂.eq_rampStep (Nat.succ_pos k) ht, rampStep_def,
      rampStep_def]
    simp only [Nat.succ_sub_one]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (w.rate_pos j).le
    have hgap := hy₁.trajInv_loc_sub_le hy₂ h0 k j
    exact max_le_max_right 0 (by linarith)

/-! ### 2. Minimal and maximal bounding sequences $y_k^-, y_k^+$ -/

/-- Lower initial speed function
$v_0^-(t) = p_1 + \sum_{i=2}^N p_i \mathbf{1}_{t - d_1 q_1^{-1} \ge \sum_{j=2}^i d_j q_{j-1}^{-1}}$.
-/
noncomputable def lowerSpeed0 {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) : ℝ :=
  w.rate ⟨0, hN⟩ +
    ∑ i : Fin N with
      0 < i.val ∧
        (∑ j : Fin N with 0 < j.val ∧ j ≤ i,
          w.step j * (w.cum ⟨j.val - 1, by omega⟩)⁻¹) ≤
          t - w.step ⟨0, hN⟩ * (w.cum ⟨0, hN⟩)⁻¹,
      w.rate i

/-- Definitional formula for `lowerSpeed0`. -/
theorem lowerSpeed0_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    lowerSpeed0 w hN t =
      w.rate ⟨0, hN⟩ +
        ∑ i : Fin N with
          0 < i.val ∧
            (∑ j : Fin N with 0 < j.val ∧ j ≤ i,
              w.step j * (w.cum ⟨j.val - 1, by omega⟩)⁻¹) ≤
              t - w.step ⟨0, hN⟩ * (w.cum ⟨0, hN⟩)⁻¹,
          w.rate i := by rfl

/-- Upper initial speed function $v_0^+(t) = q_N$. -/
noncomputable def upperSpeed0 {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (_ : ℝ) : ℝ :=
  w.cum ⟨N - 1, by omega⟩

/-- Definitional formula for `upperSpeed0`. -/
theorem upperSpeed0_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    upperSpeed0 w hN t = w.cum ⟨N - 1, by omega⟩ := by rfl

/-- Evaluation of `upperSpeed0` at any $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem upperSpeed0_apply {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    upperSpeed0 w hN t = w.cum ⟨N - 1, by omega⟩ := by rfl

/-- Lower initial trajectory $y_0^-(t) = \int_0^t v_0^-(s)\,ds$. -/
noncomputable def lowerTraj0 {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) : ℝ :=
  ∫ s in 0..t, lowerSpeed0 w hN s

/-- Definitional formula for `lowerTraj0`. -/
theorem lowerTraj0_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    lowerTraj0 w hN t = ∫ s in 0..t, lowerSpeed0 w hN s := by rfl

/-- Upper initial trajectory $y_0^+(t) = \int_0^t v_0^+(s)\,ds$. -/
noncomputable def upperTraj0 {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) : ℝ :=
  ∫ s in 0..t, upperSpeed0 w hN s

/-- Definitional formula for `upperTraj0`. -/
theorem upperTraj0_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    upperTraj0 w hN t = ∫ s in 0..t, upperSpeed0 w hN s := by rfl

/-- Minimal speed-at-position step function
$p_1 + \sum_{i=2}^N p_i \mathbf{1}_{x \ge a_i}$ on $[0, \infty)$. -/
noncomputable def lowerSpeedAtPos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : ℝ) : ℝ :=
  w.rate ⟨0, hN⟩ + ∑ i : Fin N with 0 < i.val ∧ w.loc i ≤ x, w.rate i

/-- Definitional formula for `lowerSpeedAtPos`. -/
theorem lowerSpeedAtPos_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : ℝ) :
    lowerSpeedAtPos w hN x =
      w.rate ⟨0, hN⟩ + ∑ i : Fin N with 0 < i.val ∧ w.loc i ≤ x, w.rate i := by rfl

/-- Recursive sequence builder starting from `y₀` and iterating `rampStep`. -/
private noncomputable def recurrenceIter {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0 => y₀
  | k + 1 => rampStep w hN (fun j ↦ trajInv (recurrenceIter w hN y₀ k) (w.loc j))

/-- Minimal bounding trajectory sequence $(y_k^-)_{k \ge 0}$ generated by Recurrence (R) from
`lowerTraj0`. -/
noncomputable def lowerTrajSeq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℕ → ℝ → ℝ :=
  recurrenceIter w hN (lowerTraj0 w hN)

/-- Initial term `lowerTrajSeq w hN 0 = lowerTraj0 w hN`. -/
@[simp, grind =]
theorem lowerTrajSeq_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    lowerTrajSeq w hN 0 = lowerTraj0 w hN := by rfl

/-- Recursive step formula for `lowerTrajSeq w hN (k + 1)`. -/
theorem lowerTrajSeq_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (k : ℕ) :
    lowerTrajSeq w hN (k + 1) =
      rampStep w hN (fun j ↦ trajInv (lowerTrajSeq w hN k) (w.loc j)) := by rfl

/-- Maximal bounding trajectory sequence $(y_k^+)_{k \ge 0}$ generated by Recurrence (R) from
`upperTraj0`. -/
noncomputable def upperTrajSeq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℕ → ℝ → ℝ :=
  recurrenceIter w hN (upperTraj0 w hN)

/-- Initial term `upperTrajSeq w hN 0 = upperTraj0 w hN`. -/
@[simp, grind =]
theorem upperTrajSeq_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    upperTrajSeq w hN 0 = upperTraj0 w hN := by rfl

/-- Recursive step formula for `upperTrajSeq w hN (k + 1)`. -/
theorem upperTrajSeq_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (k : ℕ) :
    upperTrajSeq w hN (k + 1) =
      rampStep w hN (fun j ↦ trajInv (upperTrajSeq w hN k) (w.loc j)) := by rfl

/-- Arrival times $\tau_i = d_1 q_1^{-1} + \sum_{2 \le j \le i} d_j q_{j-1}^{-1}$ of `lowerTraj0`
at road signs $a_i$. -/
private noncomputable def lowerArrival {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) : ℝ :=
  w.step ⟨0, hN⟩ * (w.cum ⟨0, hN⟩)⁻¹ +
    ∑ j : Fin N with 0 < j.val ∧ j ≤ i, w.step j * (w.cum ⟨j.val - 1, by omega⟩)⁻¹

private lemma lowerArrival_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    0 < lowerArrival w hN i := by
  refine add_pos_of_pos_of_nonneg (mul_pos (w.step_pos _) (inv_pos.mpr (w.cum_pos _))) ?_
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (w.step_pos j).le (inv_pos.mpr (w.cum_pos _)).le

private lemma lowerArrival_mk_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    lowerArrival w hN ⟨0, hN⟩ = w.step ⟨0, hN⟩ * (w.cum ⟨0, hN⟩)⁻¹ := by
  simp only [lowerArrival, add_eq_left]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj
  omega

private lemma lowerArrival_mk_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (m : ℕ)
    (hm : m + 1 < N) :
    lowerArrival w hN ⟨m + 1, hm⟩ =
      lowerArrival w hN ⟨m, Nat.lt_of_succ_lt hm⟩ +
        w.step ⟨m + 1, hm⟩ * (w.cum ⟨m, Nat.lt_of_succ_lt hm⟩)⁻¹ := by
  have hset : ({j : Fin N | 0 < j.val ∧ j ≤ ⟨m + 1, hm⟩} : Finset (Fin N)) =
      insert ⟨m + 1, hm⟩
        ({j : Fin N | 0 < j.val ∧ j ≤ ⟨m, Nat.lt_of_succ_lt hm⟩} : Finset (Fin N)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.le_def]
    omega
  have hnot : (⟨m + 1, hm⟩ : Fin N) ∉
      ({j : Fin N | 0 < j.val ∧ j ≤ ⟨m, Nat.lt_of_succ_lt hm⟩} : Finset (Fin N)) := by
    simp [Fin.le_def]
  simp only [lowerArrival, hset, Finset.sum_insert hnot]
  dsimp
  ring

private lemma strictMono_lowerArrival {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    StrictMono (lowerArrival w hN) := by
  intro i₁ i₂ hlt
  simp only [lowerArrival, add_lt_add_iff_left]
  refine Finset.sum_lt_sum_of_subset
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1, hj.2.trans hlt.le⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, by rw [Fin.lt_def] at hlt; omega, le_rfl⟩)
    (by simp [not_le.mpr hlt])
    (mul_pos (w.step_pos i₂) (inv_pos.mpr (w.cum_pos _)))
    (fun j _ _ ↦ mul_nonneg (w.step_pos j).le (inv_pos.mpr (w.cum_pos _)).le)

private lemma intervalIntegral_ite_ge {c r t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦ if c ≤ s then r else 0) volume 0 t ∧
      (∫ s in 0..t, (if c ≤ s then r else 0)) = r * max (t - c) 0 := by
  by_cases htc : t ≤ c
  · have heq : EqOn (fun _ : ℝ ↦ (0 : ℝ)) (fun s : ℝ ↦ if c ≤ s then r else 0) (Ioo 0 t) := by
      intro s hs
      exact (ite_eq_right (not_le.mpr (hs.2.trans_le htc))).symm
    have hint : IntervalIntegrable (fun s : ℝ ↦ if c ≤ s then r else 0) volume 0 t :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo (by rwa [uIoo_of_le ht])
    refine ⟨hint, ?_⟩
    rw [← intervalIntegral.integral_congr_Ioo_of_le ht heq, intervalIntegral.integral_zero,
      max_eq_right (by linarith), mul_zero]
  · push Not at htc
    have heq₀ : EqOn (fun _ : ℝ ↦ (0 : ℝ)) (fun s : ℝ ↦ if c ≤ s then r else 0) (Ioo 0 c) :=
      fun s hs ↦ (ite_eq_right (not_le.mpr hs.2)).symm
    have hint₀ : IntervalIntegrable (fun s : ℝ ↦ if c ≤ s then r else 0) volume 0 c :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo (by rwa [uIoo_of_le hc])
    have heq₁ : EqOn (fun _ : ℝ ↦ r) (fun s : ℝ ↦ if c ≤ s then r else 0) (Ioo c t) :=
      fun s hs ↦ (ite_eq_left hs.1.le).symm
    have hint₁ : IntervalIntegrable (fun s : ℝ ↦ if c ≤ s then r else 0) volume c t :=
      (intervalIntegrable_const (c := r)).congr_uIoo (by rwa [uIoo_of_le htc.le])
    refine ⟨hint₀.trans hint₁, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₀ hint₁,
      ← intervalIntegral.integral_congr_Ioo_of_le hc heq₀, intervalIntegral.integral_zero, zero_add,
      ← intervalIntegral.integral_congr_Ioo_of_le htc.le heq₁, intervalIntegral.integral_const,
      smul_eq_mul, max_eq_left (by linarith), mul_comm]

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    (∫ s in a..b, ∑ i ∈ S, f i s) = ∑ i ∈ S, ∫ s in a..b, f i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have hj_int : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j T)
    have hT_int : ∀ i ∈ T, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun s ↦ ∑ i ∈ T, f i s) volume a b :=
      (IntervalIntegrable.sum T hT_int).congr fun s _ ↦ Finset.sum_apply s T f
    have hcongr : (∫ s in a..b, ∑ i ∈ insert j T, f i s) =
        ∫ s in a..b, (f j s + ∑ i ∈ T, f i s) :=
      intervalIntegral.integral_congr fun s _ ↦ Finset.sum_insert hj
    rw [hcongr, intervalIntegral.integral_add hj_int hsum_int, Finset.sum_insert hj, ih hT_int]

private noncomputable def lowerShiftVec {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) : ℝ :=
  if i.val = 0 then 0 else lowerArrival w hN i

private lemma monotone_lowerShiftVec {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    Monotone (lowerShiftVec w hN) := by
  intro i₁ i₂ hle
  simp only [lowerShiftVec]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact (lowerArrival_pos w hN i₂).le
  · exfalso; rw [Fin.le_def] at hle; omega
  · exact (strictMono_lowerArrival w hN).monotone hle

private lemma lowerTraj0_eq_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ}
    (ht : 0 ≤ t) :
    lowerTraj0 w hN t = rampStep w hN (lowerShiftVec w hN) t := by
  have hcongr :
      EqOn (lowerSpeed0 w hN)
        (fun s : ℝ ↦ ∑ i : Fin N, if lowerShiftVec w hN i ≤ s then w.rate i else 0)
        (uIcc 0 t) := by
    intro s hs
    dsimp only
    rw [uIcc_of_le ht] at hs
    rw [lowerSpeed0_def]
    have hsplit : (Finset.univ : Finset (Fin N)) =
        insert ⟨0, hN⟩ (Finset.univ.filter fun i : Fin N ↦ 0 < i.val) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff]
      omega
    have hnot : (⟨0, hN⟩ : Fin N) ∉ (Finset.univ.filter fun i : Fin N ↦ 0 < i.val) := by simp
    conv_rhs => rw [hsplit, Finset.sum_insert hnot]
    have h0 : (if lowerShiftVec w hN ⟨0, hN⟩ ≤ s then w.rate ⟨0, hN⟩ else 0) = w.rate ⟨0, hN⟩ := by
      simp [lowerShiftVec, hs.1]
    rw [h0]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi_pos : 0 < i.val
    · have hsh : lowerShiftVec w hN i = lowerArrival w hN i := by
        simp [lowerShiftVec, hi_pos.ne']
      have hiff :
          (0 < i.val ∧
            (∑ j : Fin N with 0 < j.val ∧ j ≤ i, w.step j * (w.cum ⟨j.val - 1, by omega⟩)⁻¹) ≤
              s - w.step ⟨0, hN⟩ * (w.cum ⟨0, hN⟩)⁻¹) ↔
            lowerShiftVec w hN i ≤ s := by
        rw [hsh, lowerArrival, and_iff_right hi_pos, add_comm]
        exact le_sub_iff_add_le
      rw [ite_eq_left hi_pos]
      by_cases hc : lowerShiftVec w hN i ≤ s
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
    · rw [ite_eq_right hi_pos, ite_eq_right fun h ↦ hi_pos h.1]
  have hshift_nn : ∀ i : Fin N, 0 ≤ lowerShiftVec w hN i := fun i ↦ by
    simp only [lowerShiftVec]
    split_ifs
    · exact le_rfl
    · exact (lowerArrival_pos w hN i).le
  rw [lowerTraj0_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral_finset_sum Finset.univ
      (fun i _ ↦ (intervalIntegral_ite_ge (hshift_nn i) ht).1),
    rampStep_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(intervalIntegral_ite_ge (hshift_nn i) ht).2]
  simp [lowerShiftVec]

private lemma upperTraj0_eq_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ}
    (ht : 0 ≤ t) :
    upperTraj0 w hN t = rampStep w hN (fun _ ↦ 0) t := by
  have hqN : w.cum ⟨N - 1, by omega⟩ = ∑ j : Fin N, w.rate j := by
    rw [← w.pref_succ_eq_cum ⟨N - 1, by omega⟩]
    exact w.pref_of_le (by dsimp; omega)
  rw [upperTraj0_def, show upperSpeed0 w hN = fun _ ↦ w.cum ⟨N - 1, by omega⟩ from
    funext (upperSpeed0_def w hN), intervalIntegral.integral_const, smul_eq_mul, rampStep_def, hqN,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_zero, add_zero, max_eq_left ht, mul_comm]

private lemma isRecurrenceR_recurrenceIter_of_eqOn {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {y₀ : ℝ → ℝ} {s₀ : Fin N → ℝ} (hs₀ : Monotone s₀)
    (heq : EqOn (rampStep w hN s₀) y₀ (Ici 0)) :
    IsRecurrenceR w hN (recurrenceIter w hN y₀) := by
  have hs_le : ∀ j : Fin N, s₀ ⟨0, hN⟩ ≤ s₀ j := fun j ↦
    hs₀ (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [isRecurrenceR_iff]
  simp only [recurrenceIter]
  refine ⟨by rw [← heq (mem_Ici.mpr le_rfl), rampStep_zero_of_le w hN hs_le],
    (isPiecewiseLinearOnIci_rampStep w hN s₀).congr heq, ⟨?_, ?_⟩, fun k hk t _ ↦ ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hle
    rw [← rightDeriv_congr_Ici heq ht₁, ← rightDeriv_congr_Ici heq ht₂]
    exact monotone_rightDeriv_rampStep w hN s₀ hle
  · intro t ht
    rw [← rightDeriv_congr_Ici heq ht]
    exact rightDeriv_rampStep_mem_range_cum w hN hs₀ ht
  · rcases k with _ | k
    · omega
    · rw [Nat.add_sub_cancel, recurrenceIter, rampStep_def]

/-- The minimal bounding sequence `lowerTrajSeq w hN` satisfies `IsRecurrenceR w hN`. -/
theorem isRecurrenceR_lowerTrajSeq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    IsRecurrenceR w hN (lowerTrajSeq w hN) :=
  isRecurrenceR_recurrenceIter_of_eqOn w hN (monotone_lowerShiftVec w hN)
    fun _ ht ↦ (lowerTraj0_eq_rampStep w hN ht).symm

/-- The maximal bounding sequence `upperTrajSeq w hN` satisfies `IsRecurrenceR w hN`. -/
theorem isRecurrenceR_upperTrajSeq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    IsRecurrenceR w hN (upperTrajSeq w hN) :=
  isRecurrenceR_recurrenceIter_of_eqOn w hN monotone_const
    fun _ ht ↦ (upperTraj0_eq_rampStep w hN ht).symm

private lemma lowerTraj0_lowerArrival_mk {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    ∀ (m : ℕ) (hm : m < N), lowerTraj0 w hN (lowerArrival w hN ⟨m, hm⟩) = w.loc ⟨m, hm⟩
  | 0, hm => by
    have hzero : (⟨0, hm⟩ : Fin N) = ⟨0, hN⟩ := rfl
    have hpos := (lowerArrival_pos w hN ⟨0, hN⟩).le
    rw [hzero, lowerTraj0_eq_rampStep w hN hpos, rampStep_def]
    have hsplit : (Finset.univ : Finset (Fin N)) =
        insert ⟨0, hN⟩ (Finset.univ.filter fun i : Fin N ↦ 0 < i.val) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff]
      omega
    have hnot : (⟨0, hN⟩ : Fin N) ∉ (Finset.univ.filter fun i : Fin N ↦ 0 < i.val) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hrest : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 < i.val),
        w.rate i *
          max (lowerArrival w hN ⟨0, hN⟩ - lowerShiftVec w hN i +
            lowerShiftVec w hN ⟨0, hN⟩) 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_pos : 0 < i.val := (Finset.mem_filter.mp hi).2
      have hlt : lowerArrival w hN ⟨0, hN⟩ < lowerArrival w hN i :=
        strictMono_lowerArrival w hN (by rw [Fin.lt_def]; exact hi_pos)
      have hsh : lowerShiftVec w hN i = lowerArrival w hN i := by simp [lowerShiftVec, hi_pos.ne']
      have hsh0 : lowerShiftVec w hN ⟨0, hN⟩ = 0 := by simp [lowerShiftVec]
      rw [hsh, hsh0, add_zero, max_eq_right (by linarith), mul_zero]
    rw [hrest, add_zero]
    have hsh0 : lowerShiftVec w hN ⟨0, hN⟩ = 0 := by simp [lowerShiftVec]
    rw [hsh0, sub_zero, add_zero, max_eq_left hpos, lowerArrival_mk_zero, ← w.cum_mk_zero hN,
      mul_comm, mul_assoc, inv_mul_cancel₀ (w.cum_pos _).ne', mul_one, w.step_mk_zero hN]
  | m + 1, hm => by
    let i₀ : Fin N := ⟨m, Nat.lt_of_succ_lt hm⟩
    let i₁ : Fin N := ⟨m + 1, hm⟩
    have ht₀ : 0 ≤ lowerArrival w hN i₀ := (lowerArrival_pos w hN i₀).le
    have ht₁ : 0 ≤ lowerArrival w hN i₁ := (lowerArrival_pos w hN i₁).le
    have hih := lowerTraj0_lowerArrival_mk w hN m (Nat.lt_of_succ_lt hm)
    rw [lowerTraj0_eq_rampStep w hN ht₁]
    rw [lowerTraj0_eq_rampStep w hN ht₀] at hih
    have hdiff :
        rampStep w hN (lowerShiftVec w hN) (lowerArrival w hN i₁) -
          rampStep w hN (lowerShiftVec w hN) (lowerArrival w hN i₀) =
          w.cum i₀ * (lowerArrival w hN i₁ - lowerArrival w hN i₀) := by
      rw [rampStep_def, rampStep_def, ← Finset.sum_sub_distrib, w.cum_def, cumRate_def,
        Finset.sum_mul, Finset.sum_filter]
      have hsh0 : lowerShiftVec w hN ⟨0, hN⟩ = 0 := by simp [lowerShiftVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsh0, add_zero, add_zero]
      by_cases hji : j ≤ i₀
      · have hj₀ : lowerShiftVec w hN j ≤ lowerArrival w hN i₀ := by
          simp only [lowerShiftVec]
          split_ifs
          · exact ht₀
          · exact (strictMono_lowerArrival w hN).monotone hji
        have hj₁ : lowerShiftVec w hN j ≤ lowerArrival w hN i₁ :=
          hj₀.trans ((strictMono_lowerArrival w hN).monotone (Fin.mk_le_mk.mpr (Nat.le_succ m)))
        rw [ite_eq_left hji, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · have hij : i₁ ≤ j := Fin.mk_le_mk.mpr (by
          have := not_le.mp hji; rw [Fin.lt_def] at this; dsimp [i₀] at this; omega)
        have hj_pos : 0 < j.val := by rw [Fin.le_def] at hij; dsimp [i₁] at hij; omega
        have hshj : lowerShiftVec w hN j = lowerArrival w hN j := by
          simp [lowerShiftVec, hj_pos.ne']
        have hj₁ : lowerArrival w hN i₁ ≤ lowerArrival w hN j :=
          (strictMono_lowerArrival w hN).monotone hij
        have hj₀ : lowerArrival w hN i₀ ≤ lowerArrival w hN j :=
          ((strictMono_lowerArrival w hN).monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))).trans hj₁
        rw [ite_eq_right hji, hshj, max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    have hstep_arr := lowerArrival_mk_succ w hN m hm
    have hstep_loc := w.step_mk_succ m hm
    have hprod :
        w.cum i₀ * (lowerArrival w hN i₁ - lowerArrival w hN i₀) = w.loc i₁ - w.loc i₀ := by
      have hsub : lowerArrival w hN i₁ - lowerArrival w hN i₀ =
          w.step i₁ * (w.cum i₀)⁻¹ := by
        dsimp [i₀, i₁]; linarith
      rw [hsub, mul_comm, mul_assoc, inv_mul_cancel₀ (w.cum_pos i₀).ne', mul_one]
      exact hstep_loc
    dsimp [i₀] at hih
    linarith

private lemma trajInv_lowerTraj0_loc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    trajInv (lowerTraj0 w hN) (w.loc i) = lowerArrival w hN i := by
  have hcar : IsCarTrajectory (lowerTraj0 w hN) :=
    (isRecurrenceR_lowerTrajSeq w hN).isCarTrajectory 0
  exact (trajInv_eq_iff hcar (w.loc_pos i).le (lowerArrival_pos w hN i).le).mpr
    (lowerTraj0_lowerArrival_mk w hN i.val i.isLt)

/-- Evaluation of $v_0^-(t_0^-(x))$ on $[0, \infty)$ as the position step function
`lowerSpeedAtPos w hN x`. -/
theorem lowerSpeed0_trajInv_lowerTraj0 {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {x : ℝ}
    (hx : 0 ≤ x) :
    lowerSpeed0 w hN (trajInv (lowerTraj0 w hN) x) = lowerSpeedAtPos w hN x := by
  have hcar : IsCarTrajectory (lowerTraj0 w hN) :=
    (isRecurrenceR_lowerTrajSeq w hN).isCarTrajectory 0
  rw [lowerSpeed0_def, lowerSpeedAtPos_def]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ?_
  have harr :
      (∑ j : Fin N with 0 < j.val ∧ j ≤ i, w.step j * (w.cum ⟨j.val - 1, by omega⟩)⁻¹) ≤
        trajInv (lowerTraj0 w hN) x - w.step ⟨0, hN⟩ * (w.cum ⟨0, hN⟩)⁻¹ ↔
        lowerArrival w hN i ≤ trajInv (lowerTraj0 w hN) x := by
    rw [lowerArrival, add_comm]
    exact le_sub_iff_add_le
  rw [harr, le_trajInv_iff hcar (lowerArrival_pos w hN i).le hx,
    lowerTraj0_lowerArrival_mk w hN i.val i.isLt]

/-- Right-derivative speed-at-position formula
$D^+ y_0^-(t_0^-(x)) = p_1 + \sum_{i=2}^N p_i \mathbf{1}_{x \ge a_i}$ for all $x \ge 0$. -/
theorem rightDeriv_lowerTrajSeq_zero_trajInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {x : ℝ}
    (hx : 0 ≤ x) :
    rightDeriv (lowerTrajSeq w hN 0) (trajInv (lowerTrajSeq w hN 0) x) =
      w.rate ⟨0, hN⟩ + ∑ i : Fin N with 0 < i.val ∧ w.loc i ≤ x, w.rate i := by
  have hcar : IsCarTrajectory (lowerTraj0 w hN) :=
    (isRecurrenceR_lowerTrajSeq w hN).isCarTrajectory 0
  have ht : 0 ≤ trajInv (lowerTraj0 w hN) x := trajInv_nonneg hcar x
  rw [lowerTrajSeq_zero,
    rightDeriv_congr_Ici (fun _ hu ↦ lowerTraj0_eq_rampStep w hN hu) ht,
    rightDeriv_rampStep]
  have hsh0 : lowerShiftVec w hN ⟨0, hN⟩ = 0 := by simp [lowerShiftVec]
  have hsplit : (Finset.univ.filter fun j : Fin N ↦
      lowerShiftVec w hN j - lowerShiftVec w hN ⟨0, hN⟩ ≤ trajInv (lowerTraj0 w hN) x) =
      insert ⟨0, hN⟩ (Finset.univ.filter fun i : Fin N ↦ 0 < i.val ∧ w.loc i ≤ x) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hsh0, sub_zero]
    by_cases hi0 : i = ⟨0, hN⟩
    · subst hi0; simp [lowerShiftVec, ht]
    · have hipos : 0 < i.val := by
        have : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        omega
      simp only [hi0, false_or, hipos, true_and, lowerShiftVec, hipos.ne', ↓reduceIte]
      rw [le_trajInv_iff hcar (lowerArrival_pos w hN i).le hx,
        lowerTraj0_lowerArrival_mk w hN i.val i.isLt]
  have hnot : (⟨0, hN⟩ : Fin N) ∉
      (Finset.univ.filter fun i : Fin N ↦ 0 < i.val ∧ w.loc i ≤ x) := by simp
  rw [hsplit, Finset.sum_insert hnot]

/-- Evaluation of $v_0^+(t_0^+(x)) = q_N$. -/
theorem upperSpeed0_trajInv_upperTraj0 {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : ℝ) :
    upperSpeed0 w hN (trajInv (upperTraj0 w hN) x) = w.cum ⟨N - 1, by omega⟩ :=
  upperSpeed0_apply w hN _

/-- Right-derivative speed-at-position formula $D^+ y_0^+(t_0^+(x)) = q_N$. -/
theorem rightDeriv_upperTrajSeq_zero_trajInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : ℝ) :
    rightDeriv (upperTrajSeq w hN 0) (trajInv (upperTrajSeq w hN 0) x) =
      w.cum ⟨N - 1, by omega⟩ := by
  have hcar : IsCarTrajectory (upperTraj0 w hN) :=
    (isRecurrenceR_upperTrajSeq w hN).isCarTrajectory 0
  have ht : 0 ≤ trajInv (upperTraj0 w hN) x := trajInv_nonneg hcar x
  rw [upperTrajSeq_zero,
    rightDeriv_congr_Ici (fun _ hu ↦ upperTraj0_eq_rampStep w hN hu) ht,
    rightDeriv_rampStep]
  have hqN : w.cum ⟨N - 1, by omega⟩ = ∑ j : Fin N, w.rate j := by
    rw [← w.pref_succ_eq_cum ⟨N - 1, by omega⟩]
    exact w.pref_of_le (by dsimp; omega)
  rw [hqN]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [ht]

/-- Lower bound `lowerTrajSeq w hN k t ≤ y k t` for any `IsRecurrenceR w hN y` whose initial
speed-at-position dominates `lowerSpeedAtPos w hN`. -/
theorem lowerTrajSeq_le_of_lowerSpeedAtPos_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y)
    (hlo : ∀ x : ℝ, 0 ≤ x → lowerSpeedAtPos w hN x ≤ rightDeriv (y 0) (trajInv (y 0) x))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lowerTrajSeq w hN k t ≤ y k t := by
  refine (isRecurrenceR_lowerTrajSeq w hN).le_of_rightDeriv_trajInv_le hy (fun x hx ↦ ?_) k ht
  rw [rightDeriv_lowerTrajSeq_zero_trajInv w hN hx, ← lowerSpeedAtPos_def]
  exact hlo x hx

/-- Upper bound `y k t ≤ upperTrajSeq w hN k t` for every `IsRecurrenceR w hN y`,
$k \in \mathbb{N}$, and $t \ge 0$. -/
theorem le_upperTrajSeq_of_isRecurrenceR {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    y k t ≤ upperTrajSeq w hN k t := by
  refine hy.le_of_rightDeriv_trajInv_le (isRecurrenceR_upperTrajSeq w hN) (fun x _ ↦ ?_) k ht
  rw [rightDeriv_upperTrajSeq_zero_trajInv w hN x]
  exact hy.rightDeriv_le_cum_last 0 (trajInv_nonneg (hy.isCarTrajectory 0) x)

/-- Two-sided sandwich `lowerTrajSeq w hN k t ≤ y k t ≤ upperTrajSeq w hN k t` for any sequence
`IsRecurrenceR w hN y` whose initial speed-at-position dominates `lowerSpeedAtPos w hN`. -/
theorem lowerTrajSeq_le_and_le_upperTrajSeq {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y)
    (hlo : ∀ x : ℝ, 0 ≤ x → lowerSpeedAtPos w hN x ≤ rightDeriv (y 0) (trajInv (y 0) x))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lowerTrajSeq w hN k t ≤ y k t ∧ y k t ≤ upperTrajSeq w hN k t :=
  ⟨lowerTrajSeq_le_of_lowerSpeedAtPos_le w hN hy hlo k ht,
    le_upperTrajSeq_of_isRecurrenceR w hN hy k ht⟩

/-- Every stationary trajectory satisfies `lowerSpeedAtPos w hN x ≤ D^+ y_inf (t_inf x)`. -/
theorem IsStationaryTrajectory.lowerSpeedAtPos_le_rightDeriv_trajInv {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) (x : ℝ) :
    lowerSpeedAtPos w hN x ≤ rightDeriv y_inf (trajInv y_inf x) := by
  have hcar := hy.isCarTrajectory
  have ht : 0 ≤ trajInv y_inf x := trajInv_nonneg hcar x
  rw [hy.rightDeriv_eq ht, lowerSpeedAtPos_def]
  have hnot : (⟨0, hN⟩ : Fin N) ∉
      (Finset.univ.filter fun i : Fin N ↦ 0 < i.val ∧ w.loc i ≤ x) := by simp
  rw [← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ (w.rate_pos j).le
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rcases hj with rfl | ⟨_, hloc⟩
  · linarith
  · have h1 : trajInv y_inf (w.loc j) ≤ trajInv y_inf x := monotone_trajInv hcar hloc
    have h0 : 0 ≤ trajInv y_inf (w.loc ⟨0, hN⟩) := trajInv_nonneg hcar _
    linarith

/-- Lower bound `lowerTrajSeq w hN k t ≤ y_inf t` for any stationary trajectory `y_inf`,
$k \in \mathbb{N}$, and $t \ge 0$. -/
theorem lowerTrajSeq_le_of_isStationaryTrajectory {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lowerTrajSeq w hN k t ≤ y_inf t :=
  lowerTrajSeq_le_of_lowerSpeedAtPos_le w hN hy.isRecurrenceR_const
    (fun x _ ↦ hy.lowerSpeedAtPos_le_rightDeriv_trajInv x) k ht

/-- Upper bound `y_inf t ≤ upperTrajSeq w hN k t` for any stationary trajectory `y_inf`,
$k \in \mathbb{N}$, and $t \ge 0$. -/
theorem le_upperTrajSeq_of_isStationaryTrajectory {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y_inf : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y_inf) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    y_inf t ≤ upperTrajSeq w hN k t :=
  le_upperTrajSeq_of_isRecurrenceR w hN hy.isRecurrenceR_const k ht

/-! ### 3. Monotonicity in $k$, pointwise limits, and existence of stationary trajectories -/

private lemma cumStageDist_lowerTrajSeq_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    ∀ (m : ℕ) (hm : m < N),
      cumStageDist w (lowerTrajSeq w hN) 0 ⟨m, hm⟩ = w.loc ⟨m, hm⟩ - w.loc ⟨0, hN⟩
  | 0, hm => by
    have hzero : (⟨0, hm⟩ : Fin N) = ⟨0, hN⟩ := rfl
    rw [hzero, sub_self, cumStageDist_def]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [Fin.lt_def] at hj
  | m + 1, hm => by
    have hih := cumStageDist_lowerTrajSeq_zero w hN m (Nat.lt_of_succ_lt hm)
    have hset : ({j : Fin N | j < ⟨m + 1, hm⟩} : Finset (Fin N)) =
        insert ⟨m, Nat.lt_of_succ_lt hm⟩
          ({j : Fin N | j < ⟨m, Nat.lt_of_succ_lt hm⟩} : Finset (Fin N)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.lt_def]
      omega
    have hnot : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin N) ∉
        ({j : Fin N | j < ⟨m, Nat.lt_of_succ_lt hm⟩} : Finset (Fin N)) := by simp
    have hsd : stageDist w (lowerTrajSeq w hN) 0 ⟨m, Nat.lt_of_succ_lt hm⟩ =
        w.loc ⟨m + 1, hm⟩ - w.loc ⟨m, Nat.lt_of_succ_lt hm⟩ := by
      simp only [stageDist_def, hm, ↓reduceDIte, lowerTrajSeq_zero]
      rw [trajInv_lowerTraj0_loc, trajInv_lowerTraj0_loc, lowerArrival_mk_succ w hN m hm,
        add_sub_cancel_left, mul_comm, mul_assoc, inv_mul_cancel₀ (w.cum_pos _).ne', mul_one,
        w.step_mk_succ m hm]
    rw [cumStageDist_def, hset, Finset.sum_insert hnot, ← cumStageDist_def, hih, hsd]
    ring

/-- Monotonicity $y_k^-(t) \le y_{k+1}^-(t)$ for all $k \in \mathbb{N}$ and $t \ge 0$. -/
theorem lowerTrajSeq_le_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (k : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    lowerTrajSeq w hN k t ≤ lowerTrajSeq w hN (k + 1) t := by
  have hy := isRecurrenceR_lowerTrajSeq w hN
  refine lowerTrajSeq_le_of_lowerSpeedAtPos_le w hN hy.shift_one (fun x hx ↦ ?_) k ht
  rw [hy.rightDeriv_trajInv_succ_eq_sum 0 hx, lowerSpeedAtPos_def]
  have hnot : (⟨0, hN⟩ : Fin N) ∉
      (Finset.univ.filter fun i : Fin N ↦ 0 < i.val ∧ w.loc i ≤ x) := by simp
  rw [← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ (w.rate_pos j).le
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rw [cumStageDist_lowerTrajSeq_zero w hN j.val j.isLt]
  rcases hj with rfl | ⟨_, hloc⟩
  · linarith
  · linarith [w.loc_pos ⟨0, hN⟩]

/-- Antitonicity $y_{k+1}^+(t) \le y_k^+(t)$ for all $k \in \mathbb{N}$ and $t \ge 0$. -/
theorem upperTrajSeq_succ_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (k : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    upperTrajSeq w hN (k + 1) t ≤ upperTrajSeq w hN k t :=
  le_upperTrajSeq_of_isRecurrenceR w hN (isRecurrenceR_upperTrajSeq w hN).shift_one k ht

/-- Pointwise limit $y_\infty^-(t) = \sup_{k \ge 0} y_k^-(t)$ (for $t > 0$, and $0$ for $t \le 0$)
of the minimal bounding sequence. -/
noncomputable def lowerLimitTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else ⨆ k : ℕ, lowerTrajSeq w hN k t

/-- Definitional formula for `lowerLimitTraj`. -/
theorem lowerLimitTraj_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    lowerLimitTraj w hN t = if t ≤ 0 then 0 else ⨆ k : ℕ, lowerTrajSeq w hN k t := by rfl

/-- Pointwise limit $y_\infty^+(t) = \inf_{k \ge 0} y_k^+(t)$ (for $t > 0$, and $0$ for $t \le 0$)
of the maximal bounding sequence. -/
noncomputable def upperLimitTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else ⨅ k : ℕ, upperTrajSeq w hN k t

/-- Definitional formula for `upperLimitTraj`. -/
theorem upperLimitTraj_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    upperLimitTraj w hN t = if t ≤ 0 then 0 else ⨅ k : ℕ, upperTrajSeq w hN k t := by rfl

/-- Pointwise convergence $y_k^-(t) \to y_\infty^-(t)$ as $k \to \infty$ for all $t \in \mathbb{R}$.
-/
theorem tendsto_lowerTrajSeq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    Tendsto (fun k ↦ lowerTrajSeq w hN k t) atTop (𝓝 (lowerLimitTraj w hN t)) := by
  rw [lowerLimitTraj_def]
  split_ifs with ht
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rcases k with _ | k
    · omega
    · rw [lowerTrajSeq_succ]
      have hcar := (isRecurrenceR_lowerTrajSeq w hN).isCarTrajectory k
      exact (rampStep_of_nonpos w hN (fun j ↦ monotone_trajInv hcar
        (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))) ht).symm
  · push Not at ht
    have hmono : Monotone fun k ↦ lowerTrajSeq w hN k t :=
      monotone_nat_of_le_succ fun k ↦ lowerTrajSeq_le_succ w hN k ht.le
    have hbdd : BddAbove (Set.range fun k ↦ lowerTrajSeq w hN k t) := by
      refine ⟨upperTrajSeq w hN 0 t, ?_⟩
      rintro _ ⟨k, rfl⟩
      have h1 : lowerTrajSeq w hN k t ≤ upperTrajSeq w hN k t :=
        le_upperTrajSeq_of_isRecurrenceR w hN (isRecurrenceR_lowerTrajSeq w hN) k ht.le
      have hanti : Antitone fun m ↦ upperTrajSeq w hN m t :=
        antitone_nat_of_succ_le fun m ↦ upperTrajSeq_succ_le w hN m ht.le
      exact h1.trans (hanti (Nat.zero_le k))
    exact tendsto_atTop_ciSup hmono hbdd

/-- Pointwise convergence $y_k^+(t) \to y_\infty^+(t)$ as $k \to \infty$ for all $t \in \mathbb{R}$.
-/
theorem tendsto_upperTrajSeq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    Tendsto (fun k ↦ upperTrajSeq w hN k t) atTop (𝓝 (upperLimitTraj w hN t)) := by
  rw [upperLimitTraj_def]
  split_ifs with ht
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rcases k with _ | k
    · omega
    · rw [upperTrajSeq_succ]
      have hcar := (isRecurrenceR_upperTrajSeq w hN).isCarTrajectory k
      exact (rampStep_of_nonpos w hN (fun j ↦ monotone_trajInv hcar
        (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))) ht).symm
  · push Not at ht
    have hanti : Antitone fun k ↦ upperTrajSeq w hN k t :=
      antitone_nat_of_succ_le fun k ↦ upperTrajSeq_succ_le w hN k ht.le
    have hbdd : BddBelow (Set.range fun k ↦ upperTrajSeq w hN k t) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact ((isRecurrenceR_upperTrajSeq w hN).isCarTrajectory k).apply_nonneg ht.le
    exact tendsto_atTop_ciInf hanti hbdd

private lemma tendsto_finset_sum_nat {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ S, f i k) atTop (𝓝 (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j T)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any pointwise limit on $[0, \infty)$ of a sequence satisfying `IsRecurrenceR w hN` is a
stationary trajectory. -/
theorem IsRecurrenceR.isStationaryTrajectory_of_tendsto {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) {y_inf : ℝ → ℝ}
    (htend : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k ↦ y k t) atTop (𝓝 (y_inf t))) :
    IsStationaryTrajectory w hN y_inf := by
  have hlo : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      w.cum ⟨0, hN⟩ * (t₂ - t₁) ≤ y_inf t₂ - y_inf t₁ := fun ht₁ hle ↦
    le_of_tendsto_of_tendsto tendsto_const_nhds ((htend _ (ht₁.trans hle)).sub (htend _ ht₁))
      (Filter.Eventually.of_forall fun k ↦ hy.sub_ge k ht₁ hle)
  have hhi : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      y_inf t₂ - y_inf t₁ ≤ w.cum ⟨N - 1, by omega⟩ * (t₂ - t₁) := fun ht₁ hle ↦
    le_of_tendsto_of_tendsto ((htend _ (ht₁.trans hle)).sub (htend _ ht₁)) tendsto_const_nhds
      (Filter.Eventually.of_forall fun k ↦ hy.sub_le k ht₁ hle)
  have hy0 : y_inf 0 = 0 := by
    refine tendsto_nhds_unique (htend 0 le_rfl) ?_
    simp [(hy.isCarTrajectory _).apply_zero]
  have hcont : ContinuousOn y_inf (Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    let M := w.cum ⟨N - 1, by omega⟩
    have hM : 0 < M := w.cum_pos _
    refine ⟨ε / M, div_pos hε hM, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have habs : |y_inf t - y_inf t₀| ≤ M * |t - t₀| := by
      rcases le_total t₀ t with hle | hle
      · have hnn : 0 ≤ y_inf t - y_inf t₀ :=
          (mul_nonneg (w.cum_pos _).le (sub_nonneg.mpr hle)).trans (hlo ht₀ hle)
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hhi ht₀ hle
      · have hnn : 0 ≤ y_inf t₀ - y_inf t :=
          (mul_nonneg (w.cum_pos _).le (sub_nonneg.mpr hle)).trans (hlo ht hle)
        rw [abs_sub_comm, abs_sub_comm t t₀, abs_of_nonneg hnn,
          abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hhi ht hle
    have hlt : M * |t - t₀| < ε := by
      rwa [lt_div_iff₀ hM, mul_comm] at hdist
    exact habs.trans_lt hlt
  have hcar_inf : IsCarTrajectory y_inf := by
    rw [isCarTrajectory_def]
    refine ⟨hy0, hcont, fun t₁ ht₁ t₂ _ hlt ↦ ?_, Filter.tendsto_atTop.mpr fun B ↦ ?_⟩
    · have hge := hlo ht₁ hlt.le
      have hpos : 0 < w.cum ⟨0, hN⟩ * (t₂ - t₁) := mul_pos (w.cum_pos _) (sub_pos.mpr hlt)
      linarith
    · have hq0 : 0 < w.cum ⟨0, hN⟩ := w.cum_pos _
      refine eventually_atTop.mpr ⟨max (B / w.cum ⟨0, hN⟩) 0, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      have htB : B ≤ w.cum ⟨0, hN⟩ * t := by
        have hdiv : B / w.cum ⟨0, hN⟩ ≤ t := (le_max_left _ _).trans ht
        rwa [div_le_iff₀ hq0, mul_comm] at hdiv
      have hge := hlo le_rfl ht0
      rw [hy0, sub_zero, sub_zero] at hge
      linarith
  have htend_inv : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun k ↦ trajInv (y k) x) atTop (𝓝 (trajInv y_inf x)) := by
    intro x hx
    let t_inf := trajInv y_inf x
    have ht_inf : 0 ≤ t_inf := trajInv_nonneg hcar_inf x
    have hq0 : 0 < w.cum ⟨0, hN⟩ := w.cum_pos _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ (w.cum ⟨0, hN⟩)⁻¹ * |y k t_inf - y_inf t_inf|)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      have hcar_k := hy.isCarTrajectory k
      have hge : w.cum ⟨0, hN⟩ * |trajInv (y k) x - t_inf| ≤ |y k t_inf - y_inf t_inf| :=
        calc
          w.cum ⟨0, hN⟩ * |trajInv (y k) x - t_inf|
            ≤ |y k (trajInv (y k) x) - y k t_inf| :=
              hy.abs_sub_ge k ht_inf (trajInv_nonneg hcar_k x)
          _ = |x - y k t_inf| := by rw [apply_trajInv hcar_k hx]
          _ = |y_inf t_inf - y k t_inf| := by rw [apply_trajInv hcar_inf hx]
          _ = |y k t_inf - y_inf t_inf| := abs_sub_comm _ _
      exact (le_inv_mul_iff₀ hq0).mpr hge
    · have hnorm0 := tendsto_iff_norm_sub_tendsto_zero.mp (htend t_inf ht_inf)
      simpa [Real.norm_eq_abs] using hnorm0.const_mul (w.cum ⟨0, hN⟩)⁻¹
  refine (isStationaryTrajectory_iff_isCarTrajectory w hN y_inf).mpr ⟨hcar_inf, fun t ht ↦ ?_⟩
  have hlhs : Tendsto (fun k ↦ y (k + 1) t) atTop (𝓝 (y_inf t)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (htend t ht)
  have hrhs : Tendsto (fun k ↦ rampStep w hN (fun j ↦ trajInv (y k) (w.loc j)) t) atTop
      (𝓝 (rampStep w hN (fun j ↦ trajInv y_inf (w.loc j)) t)) := by
    simp only [rampStep_def]
    refine tendsto_finset_sum_nat Finset.univ fun j _ ↦ ?_
    exact (((tendsto_const_nhds.sub (htend_inv (w.loc j) (w.loc_pos j).le)).add
      (htend_inv (w.loc ⟨0, hN⟩) (w.loc_pos _).le)).max tendsto_const_nhds).const_mul (w.rate j)
  have heq : ∀ k : ℕ, y (k + 1) t = rampStep w hN (fun j ↦ trajInv (y k) (w.loc j)) t := fun k ↦ by
    simpa [Nat.add_sub_cancel] using hy.eq_rampStep (Nat.succ_pos k) ht
  exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (heq k).symm)

/-- The lower limit trajectory `lowerLimitTraj w hN` ($y_\infty^-$) is a stationary trajectory. -/
theorem isStationaryTrajectory_lowerLimitTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    IsStationaryTrajectory w hN (lowerLimitTraj w hN) :=
  (isRecurrenceR_lowerTrajSeq w hN).isStationaryTrajectory_of_tendsto
    fun t _ ↦ tendsto_lowerTrajSeq w hN t

/-- The upper limit trajectory `upperLimitTraj w hN` ($y_\infty^+$) is a stationary trajectory. -/
theorem isStationaryTrajectory_upperLimitTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    IsStationaryTrajectory w hN (upperLimitTraj w hN) :=
  (isRecurrenceR_upperTrajSeq w hN).isStationaryTrajectory_of_tendsto
    fun t _ ↦ tendsto_upperTrajSeq w hN t

/-- Existence of a stationary trajectory for every parameter point $w \in P^{2N}$ with $0 < N$. -/
theorem exists_isStationaryTrajectory {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    ∃ y : ℝ → ℝ, IsStationaryTrajectory w hN y :=
  ⟨lowerLimitTraj w hN, isStationaryTrajectory_lowerLimitTraj w hN⟩

end Papers.arxiv_2504_00301

end
