module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Othman Cherkaoui Dekkaki,
   "Hamilton-Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems
   under Adversarial Uncertainty", arXiv:2510.11396, https://arxiv.org/abs/2510.11396, DOI:
   https://doi.org/10.1016/j.ejcon.2026.101501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11396.Trajectories

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Waste-to-Energy Robust Backward Reachable Sets, Value Functions, and Shrinkage

Open-loop and Elliott–Kalton non-anticipative backward reachable sets, signed-distance reach-avoid
value functions, clamped Lipschitz value functions, robust minimum hitting time, uncertainty
shrinkage, coordinate invariant-box barriers, and concrete reachability witnesses for the WtE
control system of Bouhmady and Cherkaoui Dekkaki (`arXiv:2510.11396`, Sections 2.3, 3.2–3.4, 4.6).

## Main declarations (all inside `namespace Papers.arxiv_2510_11396`)

- **Time-restriction congruence**: `wteTraj_eqOn_of_le`, `wteClampedTraj_eqOn_of_le`.
- **Cost functionals and uniform bounds**: `abs_gD_le_of_norm_le`, `abs_gQ_le_of_norm_le`,
  `wteDomainDistBound`, `trajMaxConstraintCost`, `trajReachCost`, `trajClampedMaxConstraintCost`,
  `trajClampedReachCost`.
- **Open-loop BRS and value function**: `openLoopBRS`, `openLoopValue`,
  `openLoopValue_nonpos_of_mem_openLoopBRS`, `mem_openLoopBRS_of_openLoopValue_nonpos`,
  `mem_openLoopBRS_iff_openLoopValue_nonpos`, `openLoopBRS_eq_sublevel`.
- **Non-anticipative strategies, BRS, and clamped value**:
  `NonAnticipativeStrategy`, `nonAnticipativeBRS`, `openLoopBRS_subset_nonAnticipativeBRS`,
  `nonAnticipativeValue`, `nonAnticipativeValue_le_openLoopValue`, `nonAnticipativeClampedValue`,
  `nonAnticipativeClampedValue_lipschitz_state`,
  `nonAnticipativeClampedValue_eq_nonAnticipativeValue`.
- **Uncertainty shrinkage, barriers, minimum hitting time, and witness**:
  `WteParams.withEta`, `openLoopBRS_subset_of_disturbBox_subset`,
  `nonAnticipativeBRS_subset_of_disturbBox_subset`, `openLoopValue_le_of_disturbBox_subset`,
  `nonAnticipativeValue_le_of_disturbBox_subset`, `openLoopBRS_withEta_subset`,
  `nonAnticipativeBRS_withEta_subset`, `openLoopValue_le_withEta`,
  `nonAnticipativeValue_le_withEta`, `wteTraj_one_mem_Icc_of_bounds`,
  `wteTraj_zero_mem_Icc_of_bounds`, `wteTraj_two_mem_Icc_of_bounds`, `trajHitTime`,
  `robustMinTime`, `robustMinTime_le_of_mem_openLoopBRS`, `table2Params_openLoopBRS_witness`.

## Source correspondence

Formalizes `elsarticle-template-num.tex`:
- Section 2.3: robust minimum-time reachability problem `\mathcal{T}(\mathbf{z}_0)`
  (`trajHitTime`, `robustMinTime`).
- Section 3.2: `openLoopBRS` and `nonAnticipativeBRS`.
- Section 3.3:
  `openLoopValue`, `nonAnticipativeValue`, `openLoopBRS_eq_sublevel`.
- Section 3.4: `nonAnticipativeClampedValue` coinciding with `nonAnticipativeValue` on
  `feasibleDomain`.
- Section 4.6: shrinkage under disturbance enlargement and
  `table2Params_openLoopBRS_witness`.

## Formalization Notes

- Proposition `\label{prop:BRS}` (`\mathcal{R}_Q(t) = \{y \in \mathcal{D} : V(t, y) \le 0\}`)
  requires weak-$*$ sequential compactness of controls in $L^\infty([t, T]; \mathcal{U})$, proved
  for `openLoopBRS` and `openLoopValue`. For non-anticipative strategies,
  `nonAnticipativeValue_nonpos_of_mem_nonAnticipativeBRS` and
  `mem_nonAnticipativeBRS_of_nonAnticipativeValue_lt_zero` establish the forward implication and
  strict-negativity converse without claiming infimum attainment at `0`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11396

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Trajectory Time-Restriction Congruence -/

section TimeRestriction

/-- Restricting the horizon of `wteTraj` from `[t₀, T]` to `[t₀, t₁]` agrees on `[t₀, t₁]`. -/
theorem wteTraj_eqOn_of_le (p : WteParams) {t₀ t₁ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    EqOn (wteTraj p t₀ T y u η) (wteTraj p t₀ t₁ y u η) (Icc t₀ t₁) := by
  have ht := ht₀₁.trans ht₁
  exact eqOn_wteTraj_of_picard p ht₀ ht₀₁ y hu hη
    ((continuousOn_wteTraj p ht₀ ht y hu hη).mono (Icc_subset_Icc_right ht₁))
    fun s hs ↦ wteTraj_eq_picard p ht₀ ht y hu hη s ⟨hs.1, hs.2.trans ht₁⟩

/-- Restricting the horizon of `wteClampedTraj` from `[t₀, T]` to `[t₀, t₁]` agrees on `[t₀, t₁]`.
-/
theorem wteClampedTraj_eqOn_of_le (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ t₁ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    EqOn (wteClampedTraj p hR t₀ T y u η) (wteClampedTraj p hR t₀ t₁ y u η) (Icc t₀ t₁) :=
  eqOn_wteClampedTraj_of_picard p hR ht₀ ht₀₁ y hu hη
    ((continuousOn_wteClampedTraj p hR ht₀ (ht₀₁.trans ht₁) y hu hη).mono
      (Icc_subset_Icc_right ht₁))
    fun s hs ↦ wteClampedTraj_eq_picard p hR ht₀ (ht₀₁.trans ht₁) y hu hη s ⟨hs.1, hs.2.trans ht₁⟩

end TimeRestriction

/-! ### 2. Signed-Distance Cost Functionals and Uniform Bounds -/

section CostFunctionals

private lemma abs_lip_one_sub_le {f : State3 → ℝ} (hf : LipschitzWith 1 f) (x y : State3) :
    |f x - f y| ≤ ‖x - y‖ := by
  rw [← Real.dist_eq, ← dist_eq_norm x y]
  simpa only [NNReal.coe_one, one_mul] using hf.dist_le_mul x y

private lemma abs_sub_zero_le_of_lipschitz {f : State3 → ℝ} (hf : LipschitzWith 1 f)
    {z : State3} {R : ℝ} (hz : ‖z‖ ≤ R) : |f z| ≤ |f 0| + R := by
  have hdist : |f z - f 0| ≤ ‖z‖ := by simpa using abs_lip_one_sub_le hf z 0
  calc |f z| = |(f z - f 0) + f 0| := by ring_nf
    _ ≤ |f z - f 0| + |f 0| := abs_add_le _ _
    _ ≤ |f 0| + R := by linarith

/-- Bound on `|gD p z|` in terms of `‖z‖ ≤ R`. -/
theorem abs_gD_le_of_norm_le (p : WteParams) {z : State3} {R : ℝ} (hz : ‖z‖ ≤ R) :
    |gD p z| ≤ |gD p 0| + R := abs_sub_zero_le_of_lipschitz (lipschitzWith_one_gD p) hz

/-- Bound on `|gQ p z|` in terms of `‖z‖ ≤ R`. -/
theorem abs_gQ_le_of_norm_le (p : WteParams) {z : State3} {R : ℝ} (hz : ‖z‖ ≤ R) :
    |gQ p z| ≤ |gQ p 0| + R := abs_sub_zero_le_of_lipschitz (lipschitzWith_one_gQ p) hz

/-- Uniform bound on signed distance values along any exact trajectory starting in
`feasibleDomain p` over horizon `T`. -/
noncomputable def wteDomainDistBound (p : WteParams) (T : ℝ) : ℝ :=
  max |gD p 0| |gQ p 0| + wteDomainTrajBound p T

/-- Definitional formula for `wteDomainDistBound`. -/
theorem wteDomainDistBound_def (p : WteParams) (T : ℝ) :
    wteDomainDistBound p T = max |gD p 0| |gQ p 0| + wteDomainTrajBound p T := rfl

/-- Nonnegativity of `wteDomainDistBound p T`. -/
theorem wteDomainDistBound_nonneg (p : WteParams) (T : ℝ) : 0 ≤ wteDomainDistBound p T := by
  have := wteDomainTrajBound_nonneg p T; rw [wteDomainDistBound_def]; positivity

/-- Maximum feasible-domain violation `sup_{s ∈ [t, T]} gD(z s)` along a curve `z`. -/
noncomputable def trajMaxConstraintCost (p : WteParams) (t T : ℝ) (z : ℝ → State3) : ℝ :=
  sSup ((fun s ↦ gD p (z s)) '' Icc t T)

/-- Definitional formula for `trajMaxConstraintCost`. -/
theorem trajMaxConstraintCost_def (p : WteParams) (t T : ℝ) (z : ℝ → State3) :
    trajMaxConstraintCost p t T z = sSup ((fun s ↦ gD p (z s)) '' Icc t T) := rfl

/-- Upper boundedness of `s ↦ gD p (z s)` on `Icc t T` when `z` is continuous on `Icc t T`. -/
theorem bddAbove_gD_image_of_continuousOn (p : WteParams) {t T : ℝ} {z : ℝ → State3}
    (hz : ContinuousOn z (Icc t T)) : BddAbove ((fun s ↦ gD p (z s)) '' Icc t T) :=
  (isCompact_Icc.image_of_continuousOn
    ((lipschitzWith_one_gD p).continuous.comp_continuousOn hz)).bddAbove

/-- Pointwise lower bound `gD p (z s) ≤ trajMaxConstraintCost p t T z` for continuous curves. -/
theorem le_trajMaxConstraintCost (p : WteParams) {t T s : ℝ} {z : ℝ → State3}
    (hz : ContinuousOn z (Icc t T)) (hs : s ∈ Icc t T) :
    gD p (z s) ≤ trajMaxConstraintCost p t T z :=
  le_csSup (bddAbove_gD_image_of_continuousOn p hz) (mem_image_of_mem _ hs)

/-- Upper bound on `trajMaxConstraintCost p t T z` from a pointwise bound on `Icc t T`. -/
theorem trajMaxConstraintCost_le (p : WteParams) {t T c : ℝ} {z : ℝ → State3}
    (ht : t ≤ T) (hc : ∀ s ∈ Icc t T, gD p (z s) ≤ c) : trajMaxConstraintCost p t T z ≤ c :=
  csSup_le ((nonempty_Icc.mpr ht).image _) fun _ ⟨s, hs, heq⟩ ↦ heq ▸ hc s hs

/-- Nonpositivity of `trajMaxConstraintCost` characterizes feasibility on `[t, T]` for continuous
curves. -/
theorem trajMaxConstraintCost_nonpos_iff (p : WteParams) {t T : ℝ} {z : ℝ → State3}
    (ht : t ≤ T) (hz : ContinuousOn z (Icc t T)) :
    trajMaxConstraintCost p t T z ≤ 0 ↔ ∀ s ∈ Icc t T, z s ∈ feasibleDomain p :=
  ⟨fun h s hs ↦ (gD_nonpos_iff p (z s)).mp ((le_trajMaxConstraintCost p hz hs).trans h),
   fun h ↦ trajMaxConstraintCost_le p ht fun s hs ↦ (gD_nonpos_iff p (z s)).mpr (h s hs)⟩

@[simp, grind =]
theorem trajMaxConstraintCost_self (p : WteParams) (T : ℝ) (z : ℝ → State3) :
    trajMaxConstraintCost p T T z = gD p (z T) := by
  rw [trajMaxConstraintCost_def, Icc_self, image_singleton, csSup_singleton]

/-- Signed reach-avoid cost `max (gQ (z T)) (sup_{s ∈ [t, T]} gD (z s))`. -/
noncomputable def trajReachCost (p : WteParams) (t T : ℝ) (z : ℝ → State3) : ℝ :=
  max (gQ p (z T)) (trajMaxConstraintCost p t T z)

/-- Definitional formula for `trajReachCost`. -/
theorem trajReachCost_def (p : WteParams) (t T : ℝ) (z : ℝ → State3) :
    trajReachCost p t T z = max (gQ p (z T)) (trajMaxConstraintCost p t T z) := rfl

/-- Nonpositivity of `trajReachCost` characterizes feasible reach-avoid trajectories on `[t, T]`. -/
theorem trajReachCost_nonpos_iff (p : WteParams) {t T : ℝ} {z : ℝ → State3}
    (ht : t ≤ T) (hz : ContinuousOn z (Icc t T)) :
    trajReachCost p t T z ≤ 0 ↔
      (∀ s ∈ Icc t T, z s ∈ feasibleDomain p) ∧ z T ∈ targetRegion p := by
  rw [trajReachCost_def, max_le_iff, gQ_nonpos_iff, trajMaxConstraintCost_nonpos_iff p ht hz]
  exact and_comm

@[simp, grind =]
theorem trajReachCost_self (p : WteParams) (T : ℝ) (z : ℝ → State3) :
    trajReachCost p T T z = gQ p (z T) := by
  rw [trajReachCost_def, trajMaxConstraintCost_self, max_eq_left (gD_le_gQ p (z T))]

private lemma abs_trajReachCost_of_traj_bound (p : WteParams) {t T R : ℝ} (ht : t ≤ T)
    {z : ℝ → State3} (hz_cont : ContinuousOn z (Icc t T)) (hz_b : ∀ s ∈ Icc t T, ‖z s‖ ≤ R) :
    |trajReachCost p t T z| ≤ max |gD p 0| |gQ p 0| + R := by
  set M := max |gD p 0| |gQ p 0| + R
  have hQ_b : |gQ p (z T)| ≤ M := (abs_gQ_le_of_norm_le p (hz_b T (right_mem_Icc.mpr ht))).trans
    (add_le_add (le_max_right _ _) le_rfl)
  have hmax_b : |trajMaxConstraintCost p t T z| ≤ M := abs_le.mpr
    ⟨((abs_le.mp ((abs_gD_le_of_norm_le p (hz_b t (left_mem_Icc.mpr ht))).trans
        (add_le_add (le_max_left _ _) le_rfl))).1).trans
      (le_trajMaxConstraintCost p hz_cont (left_mem_Icc.mpr ht)),
      trajMaxConstraintCost_le p ht fun s hs ↦ (abs_le.mp ((abs_gD_le_of_norm_le p
        (hz_b s hs)).trans (add_le_add (le_max_left _ _) le_rfl))).2⟩
  rw [trajReachCost_def, abs_le]
  exact ⟨(abs_le.mp hQ_b).1.trans (le_max_left _ _), max_le (abs_le.mp hQ_b).2 (abs_le.mp hmax_b).2⟩

/-- Uniform bound `|trajReachCost p t T (wteTraj p t T y u η)| ≤ wteDomainDistBound p T` for
trajectories starting in `feasibleDomain p`. -/
theorem abs_trajReachCost_wteTraj_le (p : WteParams) {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T)
    {y : State3} (hy : y ∈ feasibleDomain p) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    |trajReachCost p t T (wteTraj p t T y u η)| ≤ wteDomainDistBound p T := by
  rw [wteDomainDistBound_def]
  exact abs_trajReachCost_of_traj_bound p ht (continuousOn_wteTraj p ht₀ ht y hu hη)
    (norm_wteTraj_le_domain p ht₀ ht hy hu hη)

/-- Clamped maximum feasible-domain violation `sup_{s ∈ [t, T]} gDClamped(z s)` along `z`. -/
noncomputable def trajClampedMaxConstraintCost (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    (t T : ℝ) (z : ℝ → State3) : ℝ := sSup ((fun s ↦ gDClamped p hM (z s)) '' Icc t T)

/-- Definitional formula for `trajClampedMaxConstraintCost`. -/
theorem trajClampedMaxConstraintCost_def (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    (t T : ℝ) (z : ℝ → State3) :
    trajClampedMaxConstraintCost p hM t T z = sSup ((fun s ↦ gDClamped p hM (z s)) '' Icc t T) :=
  rfl

/-- Unconditional upper boundedness of `s ↦ gDClamped p hM (z s)` on `Icc t T`. -/
theorem bddAbove_gDClamped_image (p : WteParams) {M : ℝ} (hM : 0 ≤ M) (t T : ℝ) (z : ℝ → State3) :
    BddAbove ((fun s ↦ gDClamped p hM (z s)) '' Icc t T) :=
  ⟨M, fun _ ⟨s, _, heq⟩ ↦ heq ▸ (abs_le.mp (abs_gDClamped_le p hM (z s))).2⟩

/-- Pointwise lower bound `gDClamped p hM (z s) ≤ trajClampedMaxConstraintCost p hM t T z`. -/
theorem le_trajClampedMaxConstraintCost (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    {t T s : ℝ} {z : ℝ → State3} (hs : s ∈ Icc t T) :
    gDClamped p hM (z s) ≤ trajClampedMaxConstraintCost p hM t T z :=
  le_csSup (bddAbove_gDClamped_image p hM t T z) (mem_image_of_mem _ hs)

/-- Upper bound on `trajClampedMaxConstraintCost` from a pointwise bound on `Icc t T`. -/
theorem trajClampedMaxConstraintCost_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    {t T c : ℝ} {z : ℝ → State3} (ht : t ≤ T) (hc : ∀ s ∈ Icc t T, gDClamped p hM (z s) ≤ c) :
    trajClampedMaxConstraintCost p hM t T z ≤ c :=
  csSup_le ((nonempty_Icc.mpr ht).image _) fun _ ⟨s, hs, heq⟩ ↦ heq ▸ hc s hs

/-- Uniform absolute bound `|trajClampedMaxConstraintCost p hM t T z| ≤ M`. -/
theorem abs_trajClampedMaxConstraintCost_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    (t T : ℝ) (z : ℝ → State3) : |trajClampedMaxConstraintCost p hM t T z| ≤ M := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_cases ht : t ≤ T
    · exact (abs_le.mp (abs_gDClamped_le p hM (z t))).1.trans
        (le_trajClampedMaxConstraintCost p hM (left_mem_Icc.mpr ht))
    · rw [trajClampedMaxConstraintCost_def, Icc_eq_empty ht, image_empty, Real.sSup_empty]
      exact neg_nonpos.mpr hM
  · rw [trajClampedMaxConstraintCost_def]
    exact Real.sSup_le (fun _ ⟨s, _, heq⟩ ↦ heq ▸ (abs_le.mp (abs_gDClamped_le p hM (z s))).2) hM

/-- Nonpositivity of `trajClampedMaxConstraintCost` characterizes feasibility on `[t, T]` when
`0 < M`. -/
theorem trajClampedMaxConstraintCost_nonpos_iff (p : WteParams) {M : ℝ} (hM : 0 < M)
    {t T : ℝ} {z : ℝ → State3} (ht : t ≤ T) :
    trajClampedMaxConstraintCost p hM.le t T z ≤ 0 ↔ ∀ s ∈ Icc t T, z s ∈ feasibleDomain p :=
  ⟨fun h s hs ↦ (gDClamped_nonpos_iff p hM (z s)).mp
    ((le_trajClampedMaxConstraintCost p hM.le hs).trans h),
   fun h ↦ trajClampedMaxConstraintCost_le p hM.le ht fun s hs ↦
    (gDClamped_nonpos_iff p hM (z s)).mpr (h s hs)⟩

@[simp, grind =]
theorem trajClampedMaxConstraintCost_self (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    (T : ℝ) (z : ℝ → State3) : trajClampedMaxConstraintCost p hM T T z = gDClamped p hM (z T) := by
  rw [trajClampedMaxConstraintCost_def, Icc_self, image_singleton, csSup_singleton]

/-- Congruence of `trajClampedMaxConstraintCost` under `EqOn` on `[t, T]`. -/
theorem trajClampedMaxConstraintCost_congr (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    {t T : ℝ} {z₁ z₂ : ℝ → State3} (hz : EqOn z₁ z₂ (Icc t T)) :
    trajClampedMaxConstraintCost p hM t T z₁ = trajClampedMaxConstraintCost p hM t T z₂ := by
  simp only [trajClampedMaxConstraintCost_def]; congr 1; ext r
  exact ⟨fun ⟨s, hs, hr⟩ ↦ ⟨s, hs, (congrArg (gDClamped p hM) (hz hs).symm).trans hr⟩,
    fun ⟨s, hs, hr⟩ ↦ ⟨s, hs, (congrArg (gDClamped p hM) (hz hs)).trans hr⟩⟩

private lemma abs_sSup_image_sub_le' {α : Type*} {s : Set α} (hs : s.Nonempty) (f g : α → ℝ)
    (c : ℝ) (hf : BddAbove (f '' s)) (hg : BddAbove (g '' s))
    (h : ∀ a ∈ s, |f a - g a| ≤ c) : |sSup (f '' s) - sSup (g '' s)| ≤ c := by
  have h1 : ∀ f' g' : α → ℝ, BddAbove (g' '' s) → (∀ a ∈ s, f' a ≤ g' a + c) →
      sSup (f' '' s) ≤ sSup (g' '' s) + c := fun f' g' hg' hle ↦ by
    refine csSup_le (hs.image f') ?_; rintro _ ⟨a, ha, rfl⟩
    exact (hle a ha).trans (add_le_add (le_csSup hg' (mem_image_of_mem g' ha)) le_rfl)
  exact abs_sub_le_iff.mpr
    ⟨by linarith [h1 f g hg fun a ha ↦ by linarith [(abs_le.mp (h a ha)).2]],
     by linarith [h1 g f hf fun a ha ↦ by linarith [(abs_le.mp (h a ha)).1]]⟩

/-- Uniform sensitivity bound on `trajClampedMaxConstraintCost` under uniform trajectory difference
`‖z₁ s - z₂ s‖ ≤ c`. -/
theorem abs_trajClampedMaxConstraintCost_sub_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    {t T c : ℝ} {z₁ z₂ : ℝ → State3} (ht : t ≤ T) (hz : ∀ s ∈ Icc t T, ‖z₁ s - z₂ s‖ ≤ c) :
    |trajClampedMaxConstraintCost p hM t T z₁ - trajClampedMaxConstraintCost p hM t T z₂| ≤ c := by
  rw [trajClampedMaxConstraintCost_def, trajClampedMaxConstraintCost_def]
  exact abs_sSup_image_sub_le' (nonempty_Icc.mpr ht) _ _ c
    (bddAbove_gDClamped_image p hM t T z₁) (bddAbove_gDClamped_image p hM t T z₂) fun s hs ↦
    (abs_lip_one_sub_le (lipschitzWith_one_gDClamped p hM) (z₁ s) (z₂ s)).trans (hz s hs)

/-- Clamped signed reach-avoid cost `max (gQClamped (z T)) (trajClampedMaxConstraintCost)`. -/
noncomputable def trajClampedReachCost (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    (t T : ℝ) (z : ℝ → State3) : ℝ :=
  max (gQClamped p hM (z T)) (trajClampedMaxConstraintCost p hM t T z)

/-- Definitional formula for `trajClampedReachCost`. -/
theorem trajClampedReachCost_def (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    (t T : ℝ) (z : ℝ → State3) : trajClampedReachCost p hM t T z =
    max (gQClamped p hM (z T)) (trajClampedMaxConstraintCost p hM t T z) := rfl

/-- Uniform absolute bound `|trajClampedReachCost p hM t T z| ≤ M`. -/
theorem abs_trajClampedReachCost_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    (t T : ℝ) (z : ℝ → State3) : |trajClampedReachCost p hM t T z| ≤ M := by
  have hQ := abs_le.mp (abs_gQClamped_le p hM (z T))
  have hD := abs_le.mp (abs_trajClampedMaxConstraintCost_le p hM t T z)
  rw [trajClampedReachCost_def, abs_le]; exact ⟨hQ.1.trans (le_max_left _ _), max_le hQ.2 hD.2⟩

/-- Nonpositivity of `trajClampedReachCost` characterizes feasible reach-avoid trajectories on
`[t, T]` when `0 < M`. -/
theorem trajClampedReachCost_nonpos_iff (p : WteParams) {M : ℝ} (hM : 0 < M)
    {t T : ℝ} {z : ℝ → State3} (ht : t ≤ T) :
    trajClampedReachCost p hM.le t T z ≤ 0 ↔
      (∀ s ∈ Icc t T, z s ∈ feasibleDomain p) ∧ z T ∈ targetRegion p := by
  rw [trajClampedReachCost_def, max_le_iff, gQClamped_nonpos_iff p hM,
    trajClampedMaxConstraintCost_nonpos_iff p hM ht]
  exact and_comm

@[simp, grind =]
theorem trajClampedReachCost_self (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    (T : ℝ) (z : ℝ → State3) : trajClampedReachCost p hM T T z = gQClamped p hM (z T) := by
  rw [trajClampedReachCost_def, trajClampedMaxConstraintCost_self,
    max_eq_left (gDClamped_le_gQClamped p hM (z T))]

/-- Concatenation splitting of `trajClampedReachCost` at an intermediate time `t₁ ∈ [t₀, T]`. -/
theorem trajClampedReachCost_concat (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    {t₀ t₁ T : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (z : ℝ → State3) :
    trajClampedReachCost p hM t₀ T z =
      max (trajClampedReachCost p hM t₁ T z) (trajClampedMaxConstraintCost p hM t₀ t₁ z) := by
  have hIcc : Icc t₀ T = Icc t₀ t₁ ∪ Icc t₁ T := by
    ext s; simp only [mem_Icc, mem_union]
    exact ⟨fun ⟨h0, hT⟩ ↦ (le_total s t₁).imp (fun h1 ↦ ⟨h0, h1⟩) (fun h1 ↦ ⟨h1, hT⟩),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, h1.trans ht₁⟩) (fun ⟨h1, hT⟩ ↦ ⟨ht₀₁.trans h1, hT⟩)⟩
  have hsplit : trajClampedMaxConstraintCost p hM t₀ T z =
      max (trajClampedMaxConstraintCost p hM t₀ t₁ z)
        (trajClampedMaxConstraintCost p hM t₁ T z) := by
    rw [trajClampedMaxConstraintCost_def, trajClampedMaxConstraintCost_def,
      trajClampedMaxConstraintCost_def, hIcc, image_union]
    exact csSup_union (bddAbove_gDClamped_image p hM t₀ t₁ z) ((nonempty_Icc.mpr ht₀₁).image _)
      (bddAbove_gDClamped_image p hM t₁ T z) ((nonempty_Icc.mpr ht₁).image _)
  rw [trajClampedReachCost_def, trajClampedReachCost_def, hsplit]; ac_rfl

/-- Congruence of `trajClampedReachCost` under `EqOn` on `[t, T]`. -/
theorem trajClampedReachCost_congr (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    {t T : ℝ} (ht : t ≤ T) {z₁ z₂ : ℝ → State3} (hz : EqOn z₁ z₂ (Icc t T)) :
    trajClampedReachCost p hM t T z₁ = trajClampedReachCost p hM t T z₂ := by
  rw [trajClampedReachCost_def, trajClampedReachCost_def, hz (right_mem_Icc.mpr ht),
    trajClampedMaxConstraintCost_congr p hM hz]

/-- Uniform sensitivity bound on `trajClampedReachCost` under uniform trajectory difference
`‖z₁ s - z₂ s‖ ≤ c`. -/
theorem abs_trajClampedReachCost_sub_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    {t T c : ℝ} {z₁ z₂ : ℝ → State3} (ht : t ≤ T) (hz : ∀ s ∈ Icc t T, ‖z₁ s - z₂ s‖ ≤ c) :
    |trajClampedReachCost p hM t T z₁ - trajClampedReachCost p hM t T z₂| ≤ c := by
  have hQ := (abs_lip_one_sub_le (lipschitzWith_one_gQClamped p hM) (z₁ T) (z₂ T)).trans
    (hz T (right_mem_Icc.mpr ht))
  rw [trajClampedReachCost_def, trajClampedReachCost_def]
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le hQ (abs_trajClampedMaxConstraintCost_sub_le p hM ht hz))

/-- Exact coincidence of `trajClampedReachCost` and `trajReachCost` when signed distances remain
within `[-M, M]`. -/
theorem trajClampedReachCost_eq_trajReachCost (p : WteParams) {M : ℝ} (hM : 0 ≤ M)
    (t T : ℝ) (z : ℝ → State3) (hQ : |gQ p (z T)| ≤ M) (hD : ∀ s ∈ Icc t T, |gD p (z s)| ≤ M) :
    trajClampedReachCost p hM t T z = trajReachCost p t T z := by
  rw [trajClampedReachCost_def, trajReachCost_def, gQClamped_eq_gQ_of_abs_le p hM hQ,
    trajClampedMaxConstraintCost_def, trajMaxConstraintCost_def]
  congr 2; ext r
  exact ⟨fun ⟨s, hs, hr⟩ ↦ ⟨s, hs, (gDClamped_eq_gD_of_abs_le p hM (hD s hs)).symm.trans hr⟩,
    fun ⟨s, hs, hr⟩ ↦ ⟨s, hs, (gDClamped_eq_gD_of_abs_le p hM (hD s hs)).trans hr⟩⟩

end CostFunctionals

/-! ### 3. Open-Loop Backward Reachable Set and Value Function -/

section OpenLoopReachability

private lemma nonempty_admissibleControl (p : WteParams) :
    {u : ℝ → ℝ × ℝ | IsAdmissibleControl p u}.Nonempty :=
  ⟨fun _ ↦ (0, 0), isAdmissibleControl_const p (zero_mem_controlBox p)⟩

private lemma nonempty_admissibleDisturb (p : WteParams) :
    {η : ℝ → ℝ | IsAdmissibleDisturb p η}.Nonempty :=
  ⟨fun _ ↦ p.etaMin, isAdmissibleDisturb_const p (etaMin_mem_disturbBox p)⟩

private lemma abs_sInf_image_sub_le' {α : Type*} {s : Set α} (hs : s.Nonempty)
    (f g : α → ℝ) (c : ℝ) (hf : BddBelow (f '' s)) (hg : BddBelow (g '' s))
    (h : ∀ a ∈ s, |f a - g a| ≤ c) : |sInf (f '' s) - sInf (g '' s)| ≤ c := by
  have h1 : ∀ f' g' : α → ℝ, BddBelow (f' '' s) → (∀ a ∈ s, f' a ≤ g' a + c) →
      sInf (f' '' s) ≤ sInf (g' '' s) + c := fun f' g' hf' hle ↦ by
    have hle' : sInf (f' '' s) - c ≤ sInf (g' '' s) := by
      refine le_csInf (hs.image g') ?_; rintro _ ⟨a, ha, rfl⟩
      linarith [csInf_le hf' (mem_image_of_mem f' ha), hle a ha]
    linarith
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [h1 f g hf fun a ha ↦ by linarith [(abs_le.mp (h a ha)).2]]
  · linarith [h1 g f hg fun a ha ↦ by linarith [(abs_le.mp (h a ha)).1]]

private lemma sInf_sSup_const_eq {α β : Type*} {S₁ : Set α} {S₂ : Set β}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (F : α → β → ℝ) (c : ℝ)
    (hF : ∀ a ∈ S₁, ∀ b ∈ S₂, F a b = c) :
    sInf ((fun a ↦ sSup ((fun b ↦ F a b) '' S₂)) '' S₁) = c := by
  have hinner : ∀ a ∈ S₁, sSup ((fun b ↦ F a b) '' S₂) = c := fun a ha ↦ by
    have himg : (fun b ↦ F a b) '' S₂ = {c} := by
      ext r; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨b, hb, heq⟩ ↦ heq ▸ hF a ha b hb, fun hr ↦
        ⟨hS₂.some, hS₂.some_mem, (hF a ha hS₂.some hS₂.some_mem).trans hr.symm⟩⟩
    rw [himg, csSup_singleton]
  have himg : (fun a ↦ sSup ((fun b ↦ F a b) '' S₂)) '' S₁ = {c} := by
    ext r; simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ hinner a ha, fun hr ↦
      ⟨hS₁.some, hS₁.some_mem, (hinner hS₁.some hS₁.some_mem).trans hr.symm⟩⟩
  rw [himg, csInf_singleton]

private lemma abs_sInf_sSup_le {α β : Type*} {S₁ : Set α} {S₂ : Set β}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (F : α → β → ℝ) (M : ℝ)
    (hbdd_sup : ∀ a ∈ S₁, BddAbove ((fun b ↦ F a b) '' S₂))
    (hbdd_inf : BddBelow ((fun a ↦ sSup ((fun b ↦ F a b) '' S₂)) '' S₁))
    (hF : ∀ a ∈ S₁, ∀ b ∈ S₂, |F a b| ≤ M) :
    |sInf ((fun a ↦ sSup ((fun b ↦ F a b) '' S₂)) '' S₁)| ≤ M := by
  rw [abs_le]
  refine ⟨le_csInf (hS₁.image _) ?_, (csInf_le hbdd_inf (mem_image_of_mem _ hS₁.some_mem)).trans
    (csSup_le (hS₂.image _) ?_)⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (abs_le.mp (hF a ha hS₂.some hS₂.some_mem)).1.trans
      (le_csSup (hbdd_sup a ha) (mem_image_of_mem _ hS₂.some_mem))
  · rintro _ ⟨b, hb, rfl⟩; exact (abs_le.mp (hF hS₁.some hS₁.some_mem b hb)).2

/-- Open-loop robust backward reachable set `ℛ_Q(t)` on `[t, T]`. -/
def openLoopBRS (p : WteParams) (T t : ℝ) : Set State3 :=
  {y ∈ feasibleDomain p | ∃ u, IsAdmissibleControl p u ∧
    ∀ η, IsAdmissibleDisturb p η →
      (∀ s ∈ Icc t T, wteTraj p t T y u η s ∈ feasibleDomain p) ∧
      wteTraj p t T y u η T ∈ targetRegion p}

/-- Definitional formula for `openLoopBRS`. -/
theorem openLoopBRS_def (p : WteParams) (T t : ℝ) : openLoopBRS p T t =
    {y ∈ feasibleDomain p | ∃ u, IsAdmissibleControl p u ∧ ∀ η, IsAdmissibleDisturb p η →
      (∀ s ∈ Icc t T, wteTraj p t T y u η s ∈ feasibleDomain p) ∧
      wteTraj p t T y u η T ∈ targetRegion p} := rfl

@[simp, grind =]
theorem mem_openLoopBRS_iff (p : WteParams) (T t : ℝ) (y : State3) :
    y ∈ openLoopBRS p T t ↔ y ∈ feasibleDomain p ∧ ∃ u, IsAdmissibleControl p u ∧
      ∀ η, IsAdmissibleDisturb p η →
        (∀ s ∈ Icc t T, wteTraj p t T y u η s ∈ feasibleDomain p) ∧
        wteTraj p t T y u η T ∈ targetRegion p := Iff.rfl

/-- Inclusion `openLoopBRS p T t ⊆ feasibleDomain p`. -/
theorem openLoopBRS_subset_feasibleDomain (p : WteParams) (T t : ℝ) :
    openLoopBRS p T t ⊆ feasibleDomain p := fun _ hy ↦ hy.1

/-- At terminal time `t = T`, `openLoopBRS p T T` equals `targetRegion p`. -/
theorem openLoopBRS_self (p : WteParams) (T : ℝ) : openLoopBRS p T T = targetRegion p := by
  ext y; rw [mem_openLoopBRS_iff]
  refine ⟨fun ⟨_, u, _, h⟩ ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨η₀, hη₀⟩ := nonempty_admissibleDisturb p
    simpa only [wteTraj_self] using (h η₀ hη₀).2
  · obtain ⟨u₀, hu₀⟩ := nonempty_admissibleControl p
    refine ⟨targetRegion_subset_feasibleDomain p hy, u₀, hu₀, fun η _ ↦ ⟨fun s hs ↦ ?_, ?_⟩⟩
    · rw [hs.1.antisymm hs.2, wteTraj_self]; exact targetRegion_subset_feasibleDomain p hy
    · simpa only [wteTraj_self] using hy

/-- Open-loop robust reach-avoid value function `inf_u sup_η trajReachCost`. -/
noncomputable def openLoopValue (p : WteParams) (T t : ℝ) (y : State3) : ℝ :=
  sInf ((fun u ↦ sSup ((fun η ↦ trajReachCost p t T (wteTraj p t T y u η)) ''
    {η | IsAdmissibleDisturb p η})) '' {u | IsAdmissibleControl p u})

/-- Definitional formula for `openLoopValue`. -/
theorem openLoopValue_def (p : WteParams) (T t : ℝ) (y : State3) : openLoopValue p T t y =
    sInf ((fun u ↦ sSup ((fun η ↦ trajReachCost p t T (wteTraj p t T y u η)) ''
      {η | IsAdmissibleDisturb p η})) '' {u | IsAdmissibleControl p u}) := rfl

private lemma abs_trajReachCost_wteTraj_le_any (p : WteParams) {t T : ℝ} (ht₀ : 0 ≤ t)
    (ht : t ≤ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    |trajReachCost p t T (wteTraj p t T y u η)| ≤
      max |gD p 0| |gQ p 0| + wteTrajBound p T ‖y‖ :=
  abs_trajReachCost_of_traj_bound p ht (continuousOn_wteTraj p ht₀ ht y hu hη)
    (norm_wteTraj_le p ht₀ ht le_rfl hu hη)

/-- Upper boundedness of the disturbance supremum inside `openLoopValue`. -/
theorem bddAbove_trajReachCost_disturb (p : WteParams) {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl p u) :
    BddAbove ((fun η ↦ trajReachCost p t T (wteTraj p t T y u η)) ''
      {η | IsAdmissibleDisturb p η}) := by
  refine ⟨max |gD p 0| |gQ p 0| + wteTrajBound p T ‖y‖, ?_⟩
  rintro _ ⟨η, hη, rfl⟩; exact (abs_le.mp (abs_trajReachCost_wteTraj_le_any p ht₀ ht y hu hη)).2

/-- Lower boundedness of the control infimum inside `openLoopValue`. -/
theorem bddBelow_sup_trajReachCost_control (p : WteParams) {t T : ℝ} (ht₀ : 0 ≤ t)
    (ht : t ≤ T) (y : State3) :
    BddBelow ((fun u ↦ sSup ((fun η ↦ trajReachCost p t T (wteTraj p t T y u η)) ''
      {η | IsAdmissibleDisturb p η})) '' {u | IsAdmissibleControl p u}) := by
  refine ⟨-(max |gD p 0| |gQ p 0| + wteTrajBound p T ‖y‖), ?_⟩
  rintro _ ⟨u, hu, rfl⟩; obtain ⟨η₀, hη₀⟩ := nonempty_admissibleDisturb p
  exact (abs_le.mp (abs_trajReachCost_wteTraj_le_any p ht₀ ht y hu hη₀)).1.trans
    (le_csSup (bddAbove_trajReachCost_disturb p ht₀ ht y hu) ⟨η₀, hη₀, rfl⟩)

/-- Uniform absolute bound `|openLoopValue p T t y| ≤ wteDomainDistBound p T` for
`y ∈ feasibleDomain p`. -/
theorem abs_openLoopValue_le (p : WteParams) {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T)
    {y : State3} (hy : y ∈ feasibleDomain p) :
    |openLoopValue p T t y| ≤ wteDomainDistBound p T := by
  rw [openLoopValue_def]
  exact abs_sInf_sSup_le (nonempty_admissibleControl p) (nonempty_admissibleDisturb p)
    (fun u η ↦ trajReachCost p t T (wteTraj p t T y u η)) (wteDomainDistBound p T)
    (fun _ hu ↦ bddAbove_trajReachCost_disturb p ht₀ ht y hu)
    (bddBelow_sup_trajReachCost_control p ht₀ ht y)
    (fun _ hu _ hη ↦ abs_trajReachCost_wteTraj_le p ht₀ ht hy hu hη)

@[simp, grind =]
theorem openLoopValue_self (p : WteParams) (T : ℝ) (y : State3) :
    openLoopValue p T T y = gQ p y := by
  rw [openLoopValue_def]
  exact sInf_sSup_const_eq (nonempty_admissibleControl p) (nonempty_admissibleDisturb p)
    (fun u η ↦ trajReachCost p T T (wteTraj p T T y u η)) (gQ p y)
    fun _ _ _ _ ↦ by rw [trajReachCost_self, wteTraj_self]

/-- Forward implication of BRS characterization:
`y ∈ openLoopBRS p T t → openLoopValue p T t y ≤ 0`. -/
theorem openLoopValue_nonpos_of_mem_openLoopBRS (p : WteParams) {t T : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ T) {y : State3} (hy : y ∈ openLoopBRS p T t) :
    openLoopValue p T t y ≤ 0 := by
  obtain ⟨_, u, hu, hreach⟩ := (mem_openLoopBRS_iff p T t y).mp hy; rw [openLoopValue_def]
  exact (csInf_le (bddBelow_sup_trajReachCost_control p ht₀ ht y) ⟨u, hu, rfl⟩).trans
    (csSup_le ((nonempty_admissibleDisturb p).image _) fun _ ⟨η, hη, heq⟩ ↦
      heq ▸ (trajReachCost_nonpos_iff p ht (continuousOn_wteTraj p ht₀ ht y hu hη)).mpr
        (hreach η hη))

/-- Converse implication of BRS characterization via weak-$*$ $L^\infty$ control compactness:
`y ∈ feasibleDomain p → openLoopValue p T t y ≤ 0 → y ∈ openLoopBRS p T t`. -/
theorem mem_openLoopBRS_of_openLoopValue_nonpos (p : WteParams) {t T : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ T) {y : State3} (hyD : y ∈ feasibleDomain p)
    (hval : openLoopValue p T t y ≤ 0) : y ∈ openLoopBRS p T t := by
  classical
  rcases ht.eq_or_lt with rfl | hlt
  · rw [openLoopValue_self, gQ_nonpos_iff] at hval; rwa [openLoopBRS_self]
  have happrox : ∀ n : ℕ, ∃ u, IsAdmissibleControl p u ∧
      sSup ((fun η ↦ trajReachCost p t T (wteTraj p t T y u η)) ''
        {η | IsAdmissibleDisturb p η}) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt' : openLoopValue p T t y < 1 / ((n : ℝ) + 1) := hval.trans_lt (by positivity)
    rw [openLoopValue_def] at hlt'
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt_u⟩ :=
      exists_lt_of_csInf_lt ((nonempty_admissibleControl p).image _) hlt'
    exact ⟨u, hu, hlt_u⟩
  choose uSeq huSeq hsup using happrox
  let U : Set (Fin 2 → ℝ) := {v | v 0 ∈ Icc 0 p.qMax ∧ v 1 ∈ Icc 0 p.IMax}
  have hU_comp : IsCompact U := (isCompact_closedBall (0 : Fin 2 → ℝ)
      (max p.qMax p.IMax)).of_isClosed_subset ((isClosed_Icc.preimage (continuous_apply 0)).inter
        (isClosed_Icc.preimage (continuous_apply 1))) fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (p.qMax_nonneg.trans (le_max_left _ _))]
    intro i; fin_cases i
    · change |v 0| ≤ _; rw [abs_of_nonneg hv.1.1]; exact hv.1.2.trans (le_max_left _ _)
    · change |v 1| ≤ _; rw [abs_of_nonneg hv.2.1]; exact hv.2.2.trans (le_max_right _ _)
  have hU_conv : Convex ℝ U := fun x hx y' hy' a b ha hb hab ↦
    ⟨convex_Icc 0 p.qMax hx.1 hy'.1 ha hb hab, convex_Icc 0 p.IMax hx.2 hy'.2 ha hb hab⟩
  let uVec : ℕ → ℝ → (Fin 2 → ℝ) := fun n τ ↦ ![(uSeq n τ).1, (uSeq n τ).2]
  have huVec_meas : ∀ n, AEStronglyMeasurable (uVec n) (volume.restrict (Icc t T)) := fun n ↦ by
    refine (measurable_pi_iff.mpr fun i ↦ ?_).aestronglyMeasurable.restrict; fin_cases i
    · exact measurable_fst.comp ((isAdmissibleControl_iff p _).mp (huSeq n)).1
    · exact measurable_snd.comp ((isAdmissibleControl_iff p _).mp (huSeq n)).1
  have huVec_mem : ∀ n, ∀ᵐ τ ∂volume.restrict (Icc t T), uVec n τ ∈ U := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (mem_controlBox_iff p _).mp
      (((isAdmissibleControl_iff p _).mp (huSeq n)).2 τ (ht₀.trans hτ.1))
  obtain ⟨φ, u_lim, hφ_mono, hu_lim_meas, hu_lim_mem, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hlt.le hU_comp hU_conv huVec_meas huVec_mem
  let uTilde := hu_lim_meas.mk u_lim
  have huTilde_meas : Measurable uTilde := hu_lim_meas.stronglyMeasurable_mk.measurable
  let S : Set ℝ := Icc t T ∩ {τ | (uTilde τ 0, uTilde τ 1) ∈ controlBox p}
  have hS_meas : MeasurableSet S := measurableSet_Icc.inter
    ((isClosed_controlBox p).measurableSet.preimage
      (((measurable_pi_apply 0).comp huTilde_meas).prodMk
        ((measurable_pi_apply 1).comp huTilde_meas)))
  let uLim : ℝ → ℝ × ℝ := fun τ ↦ if τ ∈ S then (uTilde τ 0, uTilde τ 1) else (0, 0)
  have huLim_adm : IsAdmissibleControl p uLim := by
    refine ⟨Measurable.ite hS_meas (((measurable_pi_apply 0).comp huTilde_meas).prodMk
      ((measurable_pi_apply 1).comp huTilde_meas)) measurable_const, fun τ _ ↦ ?_⟩
    by_cases hτ : τ ∈ S
    · simp only [uLim, hτ, ↓reduceIte]; exact hτ.2
    · simp only [uLim, hτ, ↓reduceIte]; exact zero_mem_controlBox p
  have huLim_ae : ∀ᵐ τ ∂volume.restrict (Icc t T), uLim τ = (u_lim τ 0, u_lim τ 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_lim_meas.ae_eq_mk, hu_lim_mem]
      with τ hτ heq hU
    change u_lim τ = uTilde τ at heq
    have hτS : τ ∈ S := ⟨hτ, by
      change (uTilde τ 0, uTilde τ 1) ∈ controlBox p; rw [← heq, mem_controlBox_iff]; exact hU⟩
    simp only [uLim, hτS, ↓reduceIte, heq]
  have hweak_coord : ∀ (k : Fin 2) (f : ℝ → ℝ),
      (∀ᵐ τ ∂volume.restrict (Icc t T), f τ = u_lim τ k) → ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc t T) →
      Tendsto (fun r ↦ ∫ τ in t..T, uVec (φ r) τ k * ψ τ) atTop
        (𝓝 (∫ τ in t..T, f τ * ψ τ)) := fun k f hf ψ hψ ↦ by
    have hlim_eq : ∫ τ in t..T, f τ * ψ τ = ∫ τ in t..T, u_lim τ k * ψ τ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hlt.le, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf] with τ hτ
      rw [hτ]
    rw [hlim_eq]; exact hweak k ψ hψ
  refine ⟨hyD, uLim, huLim_adm, fun η hη ↦ ?_⟩
  have hunif := tendstoUniformlyOn_wteTraj_of_weak p ht₀ hlt.le y (fun r ↦ huSeq (φ r)) huLim_adm
    hη (hweak_coord 0 _ (huLim_ae.mono fun _ h ↦ by rw [h]))
    (hweak_coord 1 _ (huLim_ae.mono fun _ h ↦ by rw [h]))
  have hr_bd : ∀ r : ℕ, trajReachCost p t T (wteTraj p t T y (uSeq (φ r)) η) ≤
      1 / ((r : ℝ) + 1) := fun r ↦
    ((le_csSup (bddAbove_trajReachCost_disturb p ht₀ hlt.le y (huSeq (φ r)))
      ⟨η, hη, rfl⟩).trans (hsup (φ r)).le).trans (by gcongr; exact_mod_cast hφ_mono.id_le r)
  refine ⟨fun s hs ↦ (gD_nonpos_iff p _).mp ?_, (gQ_nonpos_iff p _).mp ?_⟩
  · refine le_of_tendsto_of_tendsto' (((lipschitzWith_one_gD p).continuous.tendsto _).comp
      (hunif.tendsto_at hs)) tendsto_one_div_add_atTop_nhds_zero_nat fun r ↦
        ((le_trajMaxConstraintCost p (continuousOn_wteTraj p ht₀ hlt.le y (huSeq (φ r)) hη)
          hs).trans (le_max_right _ _)).trans (hr_bd r)
  · refine le_of_tendsto_of_tendsto' (((lipschitzWith_one_gQ p).continuous.tendsto _).comp
      (hunif.tendsto_at (right_mem_Icc.mpr hlt.le))) tendsto_one_div_add_atTop_nhds_zero_nat
        fun r ↦ (le_max_left _ _).trans (hr_bd r)

/-- Exact characterization of `openLoopBRS p T t` as the zero-sublevel set of
`openLoopValue p T t`. -/
theorem mem_openLoopBRS_iff_openLoopValue_nonpos (p : WteParams) {t T : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ T) (y : State3) :
    y ∈ openLoopBRS p T t ↔ y ∈ feasibleDomain p ∧ openLoopValue p T t y ≤ 0 :=
  ⟨fun hy ↦ ⟨hy.1, openLoopValue_nonpos_of_mem_openLoopBRS p ht₀ ht hy⟩,
   fun ⟨hyD, hval⟩ ↦ mem_openLoopBRS_of_openLoopValue_nonpos p ht₀ ht hyD hval⟩

/-- Set equality `openLoopBRS p T t = {y ∈ feasibleDomain p | openLoopValue p T t y ≤ 0}`. -/
theorem openLoopBRS_eq_sublevel (p : WteParams) {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T) :
    openLoopBRS p T t = {y ∈ feasibleDomain p | openLoopValue p T t y ≤ 0} := by
  ext y; exact mem_openLoopBRS_iff_openLoopValue_nonpos p ht₀ ht y

end OpenLoopReachability

/-! ### 4. Non-Anticipative Strategies, BRS, and Clamped Value Function -/

section NonAnticipativeReachability

/-- Elliott–Kalton non-anticipative strategy mapping admissible disturbances on `[t₀, T]` to
admissible controls depending causally on past disturbances on `[t₀, τ]`. -/
@[ext]
structure NonAnticipativeStrategy (p : WteParams) (t₀ T : ℝ) where
  /-- Underlying map from disturbance trajectories to control trajectories. -/
  toFun : (ℝ → ℝ) → (ℝ → ℝ × ℝ)
  /-- Admissibility preservation: admissible disturbances map to admissible controls. -/
  admissible : ∀ η, IsAdmissibleDisturb p η → IsAdmissibleControl p (toFun η)
  /-- Non-anticipativity: outputs agree a.e. on `[t₀, τ]` whenever inputs agree a.e. on
  `[t₀, τ]` for `τ ∈ [t₀, T]`. -/
  nonanticipative : ∀ τ ∈ Icc t₀ T, ∀ η₁ η₂,
    IsAdmissibleDisturb p η₁ → IsAdmissibleDisturb p η₂ →
    η₁ =ᵐ[volume.restrict (Icc t₀ τ)] η₂ →
    toFun η₁ =ᵐ[volume.restrict (Icc t₀ τ)] toFun η₂

/-- Coercion of a `NonAnticipativeStrategy` to a map `(ℝ → ℝ) → (ℝ → ℝ × ℝ)`. -/
instance (p : WteParams) (t₀ T : ℝ) :
    CoeFun (NonAnticipativeStrategy p t₀ T) (fun _ ↦ (ℝ → ℝ) → (ℝ → ℝ × ℝ)) := ⟨(·.toFun)⟩

@[simp]
theorem NonAnticipativeStrategy.coe_mk (p : WteParams) (t₀ T : ℝ) (f : (ℝ → ℝ) → (ℝ → ℝ × ℝ))
    (hadm : ∀ η, IsAdmissibleDisturb p η → IsAdmissibleControl p (f η))
    (hnon : ∀ τ ∈ Icc t₀ T, ∀ η₁ η₂, IsAdmissibleDisturb p η₁ → IsAdmissibleDisturb p η₂ →
      η₁ =ᵐ[volume.restrict (Icc t₀ τ)] η₂ → f η₁ =ᵐ[volume.restrict (Icc t₀ τ)] f η₂) :
    ((⟨f, hadm, hnon⟩ : NonAnticipativeStrategy p t₀ T) : (ℝ → ℝ) → (ℝ → ℝ × ℝ)) = f := rfl

/-- Constant non-anticipative strategy induced by an open-loop admissible control `u`. -/
def NonAnticipativeStrategy.const (p : WteParams) (t₀ T : ℝ) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl p u) : NonAnticipativeStrategy p t₀ T :=
  ⟨fun _ ↦ u, fun _ _ ↦ hu, fun _ _ _ _ _ _ _ ↦ EventuallyEq.rfl⟩

/-- Definitional formula for `NonAnticipativeStrategy.const`. -/
theorem NonAnticipativeStrategy.const_def (p : WteParams) (t₀ T : ℝ) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl p u) : NonAnticipativeStrategy.const p t₀ T hu =
    ⟨fun _ ↦ u, fun _ _ ↦ hu, fun _ _ _ _ _ _ _ ↦ EventuallyEq.rfl⟩ := rfl

@[simp, grind =]
theorem NonAnticipativeStrategy.const_apply (p : WteParams) (t₀ T : ℝ) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl p u) (η : ℝ → ℝ) :
    NonAnticipativeStrategy.const p t₀ T hu η = u := rfl

/-- Nonemptiness of the space of non-anticipative strategies. -/
theorem nonempty_nonAnticipativeStrategy (p : WteParams) (t₀ T : ℝ) :
    Nonempty (NonAnticipativeStrategy p t₀ T) :=
  ⟨NonAnticipativeStrategy.const p t₀ T (isAdmissibleControl_const p (zero_mem_controlBox p))⟩

private lemma univ_nonempty_strategy (p : WteParams) (t₀ T : ℝ) :
    (Set.univ : Set (NonAnticipativeStrategy p t₀ T)).Nonempty :=
  ⟨(nonempty_nonAnticipativeStrategy p t₀ T).some, Set.mem_univ _⟩

/-- Non-anticipative (Elliott–Kalton) backward reachable set on `[t, T]`. -/
def nonAnticipativeBRS (p : WteParams) (T t : ℝ) : Set State3 :=
  {y ∈ feasibleDomain p | ∃ α : NonAnticipativeStrategy p t T, ∀ η, IsAdmissibleDisturb p η →
    (∀ s ∈ Icc t T, wteTraj p t T y (α η) η s ∈ feasibleDomain p) ∧
    wteTraj p t T y (α η) η T ∈ targetRegion p}

/-- Definitional formula for `nonAnticipativeBRS`. -/
theorem nonAnticipativeBRS_def (p : WteParams) (T t : ℝ) : nonAnticipativeBRS p T t =
    {y ∈ feasibleDomain p | ∃ α : NonAnticipativeStrategy p t T, ∀ η, IsAdmissibleDisturb p η →
      (∀ s ∈ Icc t T, wteTraj p t T y (α η) η s ∈ feasibleDomain p) ∧
      wteTraj p t T y (α η) η T ∈ targetRegion p} := rfl

@[simp, grind =]
theorem mem_nonAnticipativeBRS_iff (p : WteParams) (T t : ℝ) (y : State3) :
    y ∈ nonAnticipativeBRS p T t ↔
      y ∈ feasibleDomain p ∧ ∃ α : NonAnticipativeStrategy p t T, ∀ η, IsAdmissibleDisturb p η →
        (∀ s ∈ Icc t T, wteTraj p t T y (α η) η s ∈ feasibleDomain p) ∧
        wteTraj p t T y (α η) η T ∈ targetRegion p := Iff.rfl

/-- Inclusion `nonAnticipativeBRS p T t ⊆ feasibleDomain p`. -/
theorem nonAnticipativeBRS_subset_feasibleDomain (p : WteParams) (T t : ℝ) :
    nonAnticipativeBRS p T t ⊆ feasibleDomain p := fun _ hy ↦ hy.1

/-- Inclusion `openLoopBRS p T t ⊆ nonAnticipativeBRS p T t`. -/
theorem openLoopBRS_subset_nonAnticipativeBRS (p : WteParams) (T t : ℝ) :
    openLoopBRS p T t ⊆ nonAnticipativeBRS p T t := fun y hy ↦ by
  obtain ⟨hyD, u, hu, hreach⟩ := (mem_openLoopBRS_iff p T t y).mp hy
  refine ⟨hyD, NonAnticipativeStrategy.const p t T hu, fun η hη ↦ ?_⟩
  simpa only [NonAnticipativeStrategy.const_apply] using hreach η hη

/-- At terminal time `t = T`, `nonAnticipativeBRS p T T` equals `targetRegion p`. -/
theorem nonAnticipativeBRS_self (p : WteParams) (T : ℝ) :
    nonAnticipativeBRS p T T = targetRegion p := by
  ext y; rw [mem_nonAnticipativeBRS_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun hy ↦ openLoopBRS_subset_nonAnticipativeBRS p T T
    (by rwa [openLoopBRS_self])⟩
  obtain ⟨η₀, hη₀⟩ := nonempty_admissibleDisturb p
  simpa only [wteTraj_self] using (h η₀ hη₀).2

/-- Non-anticipative (Elliott–Kalton) reach-avoid value function `inf_α sup_η trajReachCost`. -/
noncomputable def nonAnticipativeValue (p : WteParams) (T t : ℝ) (y : State3) : ℝ :=
  sInf ((fun α : NonAnticipativeStrategy p t T ↦
    sSup ((fun η ↦ trajReachCost p t T (wteTraj p t T y (α η) η)) ''
      {η | IsAdmissibleDisturb p η})) '' Set.univ)

/-- Definitional formula for `nonAnticipativeValue`. -/
theorem nonAnticipativeValue_def (p : WteParams) (T t : ℝ) (y : State3) :
    nonAnticipativeValue p T t y = sInf ((fun α : NonAnticipativeStrategy p t T ↦
      sSup ((fun η ↦ trajReachCost p t T (wteTraj p t T y (α η) η)) ''
        {η | IsAdmissibleDisturb p η})) '' Set.univ) := rfl

/-- Upper boundedness of the disturbance supremum inside `nonAnticipativeValue`. -/
theorem bddAbove_trajReachCost_strategy (p : WteParams) {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T)
    (y : State3) (α : NonAnticipativeStrategy p t T) :
    BddAbove ((fun η ↦ trajReachCost p t T (wteTraj p t T y (α η) η)) ''
      {η | IsAdmissibleDisturb p η}) := by
  refine ⟨max |gD p 0| |gQ p 0| + wteTrajBound p T ‖y‖, ?_⟩; rintro _ ⟨η, hη, rfl⟩
  exact (abs_le.mp (abs_trajReachCost_wteTraj_le_any p ht₀ ht y (α.admissible η hη) hη)).2

/-- Lower boundedness of the strategy infimum inside `nonAnticipativeValue`. -/
theorem bddBelow_sup_trajReachCost_strategy (p : WteParams) {t T : ℝ} (ht₀ : 0 ≤ t)
    (ht : t ≤ T) (y : State3) :
    BddBelow ((fun α : NonAnticipativeStrategy p t T ↦
      sSup ((fun η ↦ trajReachCost p t T (wteTraj p t T y (α η) η)) ''
        {η | IsAdmissibleDisturb p η})) '' Set.univ) := by
  refine ⟨-(max |gD p 0| |gQ p 0| + wteTrajBound p T ‖y‖), ?_⟩
  rintro _ ⟨α, _, rfl⟩; obtain ⟨η₀, hη₀⟩ := nonempty_admissibleDisturb p
  exact (abs_le.mp
    (abs_trajReachCost_wteTraj_le_any p ht₀ ht y (α.admissible η₀ hη₀) hη₀)).1.trans
    (le_csSup (bddAbove_trajReachCost_strategy p ht₀ ht y α) ⟨η₀, hη₀, rfl⟩)

/-- Uniform absolute bound `|nonAnticipativeValue p T t y| ≤ wteDomainDistBound p T` for
`y ∈ feasibleDomain p`. -/
theorem abs_nonAnticipativeValue_le (p : WteParams) {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T)
    {y : State3} (hy : y ∈ feasibleDomain p) :
    |nonAnticipativeValue p T t y| ≤ wteDomainDistBound p T := by
  rw [nonAnticipativeValue_def]
  exact abs_sInf_sSup_le (univ_nonempty_strategy p t T) (nonempty_admissibleDisturb p)
    (fun α η ↦ trajReachCost p t T (wteTraj p t T y (α η) η)) (wteDomainDistBound p T)
    (fun α _ ↦ bddAbove_trajReachCost_strategy p ht₀ ht y α)
    (bddBelow_sup_trajReachCost_strategy p ht₀ ht y)
    (fun α _ η hη ↦ abs_trajReachCost_wteTraj_le p ht₀ ht hy (α.admissible η hη) hη)

/-- Ordering `nonAnticipativeValue p T t y ≤ openLoopValue p T t y`. -/
theorem nonAnticipativeValue_le_openLoopValue (p : WteParams) {t T : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ T) (y : State3) :
    nonAnticipativeValue p T t y ≤ openLoopValue p T t y := by
  rw [nonAnticipativeValue_def, openLoopValue_def]
  refine le_csInf ((nonempty_admissibleControl p).image _) fun _ ⟨u, hu, heq⟩ ↦ ?_
  refine heq ▸ (csInf_le (bddBelow_sup_trajReachCost_strategy p ht₀ ht y)
    ⟨NonAnticipativeStrategy.const p t T hu, mem_univ _, rfl⟩).trans_eq ?_
  simp only [NonAnticipativeStrategy.const_apply]

@[simp, grind =]
theorem nonAnticipativeValue_self (p : WteParams) (T : ℝ) (y : State3) :
    nonAnticipativeValue p T T y = gQ p y := by
  rw [nonAnticipativeValue_def]
  exact sInf_sSup_const_eq (univ_nonempty_strategy p T T) (nonempty_admissibleDisturb p)
    (fun α η ↦ trajReachCost p T T (wteTraj p T T y (α η) η)) (gQ p y)
    fun _ _ _ _ ↦ by rw [trajReachCost_self, wteTraj_self]

/-- Forward implication for non-anticipative BRS: `y ∈ nonAnticipativeBRS p T t →
nonAnticipativeValue p T t y ≤ 0`. -/
theorem nonAnticipativeValue_nonpos_of_mem_nonAnticipativeBRS (p : WteParams) {t T : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ T) {y : State3} (hy : y ∈ nonAnticipativeBRS p T t) :
    nonAnticipativeValue p T t y ≤ 0 := by
  obtain ⟨_, α, hreach⟩ := (mem_nonAnticipativeBRS_iff p T t y).mp hy; rw [nonAnticipativeValue_def]
  exact (csInf_le (bddBelow_sup_trajReachCost_strategy p ht₀ ht y) ⟨α, mem_univ _, rfl⟩).trans
    (csSup_le ((nonempty_admissibleDisturb p).image _) fun _ ⟨η, hη, heq⟩ ↦ heq ▸
      (trajReachCost_nonpos_iff p ht (continuousOn_wteTraj p ht₀ ht y (α.admissible η hη) hη)).mpr
        (hreach η hη))

/-- Strict negativity of `nonAnticipativeValue p T t y` implies `y ∈ nonAnticipativeBRS p T t`. -/
theorem mem_nonAnticipativeBRS_of_nonAnticipativeValue_lt_zero (p : WteParams) {t T : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ T) {y : State3} (hyD : y ∈ feasibleDomain p)
    (hval : nonAnticipativeValue p T t y < 0) : y ∈ nonAnticipativeBRS p T t := by
  rw [nonAnticipativeValue_def] at hval
  obtain ⟨_, ⟨α, _, rfl⟩, hsup⟩ :=
    exists_lt_of_csInf_lt ((univ_nonempty_strategy p t T).image _) hval
  exact ⟨hyD, α, fun η hη ↦ (trajReachCost_nonpos_iff p ht
    (continuousOn_wteTraj p ht₀ ht y (α.admissible η hη) hη)).mp
    ((le_csSup (bddAbove_trajReachCost_strategy p ht₀ ht y α) ⟨η, hη, rfl⟩).trans hsup.le)⟩

/-- Globally bounded, globally Lipschitz clamped non-anticipative value function. -/
noncomputable def nonAnticipativeClampedValue (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (T t : ℝ) (y : State3) : ℝ :=
  sInf ((fun α : NonAnticipativeStrategy p t T ↦
    sSup ((fun η ↦ trajClampedReachCost p hM t T (wteClampedTraj p hR t T y (α η) η)) ''
      {η | IsAdmissibleDisturb p η})) '' Set.univ)

/-- Definitional formula for `nonAnticipativeClampedValue`. -/
theorem nonAnticipativeClampedValue_def (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (T t : ℝ) (y : State3) :
    nonAnticipativeClampedValue p hR hM T t y = sInf ((fun α : NonAnticipativeStrategy p t T ↦
      sSup ((fun η ↦ trajClampedReachCost p hM t T (wteClampedTraj p hR t T y (α η) η)) ''
        {η | IsAdmissibleDisturb p η})) '' Set.univ) := rfl

/-- Upper boundedness of the disturbance supremum inside `nonAnticipativeClampedValue`. -/
theorem bddAbove_trajClampedReachCost_strategy (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (t T : ℝ) (y : State3) (α : NonAnticipativeStrategy p t T) :
    BddAbove ((fun η ↦ trajClampedReachCost p hM t T (wteClampedTraj p hR t T y (α η) η)) ''
      {η | IsAdmissibleDisturb p η}) :=
  ⟨M, fun _ ⟨_, _, heq⟩ ↦ heq ▸ (abs_le.mp (abs_trajClampedReachCost_le p hM t T _)).2⟩

/-- Lower boundedness of the strategy infimum inside `nonAnticipativeClampedValue`. -/
theorem bddBelow_sup_trajClampedReachCost_strategy (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (t T : ℝ) (y : State3) :
    BddBelow ((fun α : NonAnticipativeStrategy p t T ↦
      sSup ((fun η ↦ trajClampedReachCost p hM t T (wteClampedTraj p hR t T y (α η) η)) ''
        {η | IsAdmissibleDisturb p η})) '' Set.univ) := by
  refine ⟨-M, ?_⟩; rintro _ ⟨α, _, rfl⟩; obtain ⟨η₀, hη₀⟩ := nonempty_admissibleDisturb p
  exact (abs_le.mp (abs_trajClampedReachCost_le p hM t T _)).1.trans
    (le_csSup (bddAbove_trajClampedReachCost_strategy p hR hM t T y α) ⟨η₀, hη₀, rfl⟩)

/-- Uniform global bound `|nonAnticipativeClampedValue p hR hM T t y| ≤ M`. -/
theorem abs_nonAnticipativeClampedValue_le (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (T t : ℝ) (y : State3) :
    |nonAnticipativeClampedValue p hR hM T t y| ≤ M := by
  rw [nonAnticipativeClampedValue_def]
  exact abs_sInf_sSup_le (univ_nonempty_strategy p t T) (nonempty_admissibleDisturb p)
    (fun α η ↦ trajClampedReachCost p hM t T (wteClampedTraj p hR t T y (α η) η)) M
    (fun α _ ↦ bddAbove_trajClampedReachCost_strategy p hR hM t T y α)
    (bddBelow_sup_trajClampedReachCost_strategy p hR hM t T y)
    (fun _ _ _ _ ↦ abs_trajClampedReachCost_le p hM t T _)

@[simp, grind =]
theorem nonAnticipativeClampedValue_self (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (T : ℝ) (y : State3) :
    nonAnticipativeClampedValue p hR hM T T y = gQClamped p hM y := by
  rw [nonAnticipativeClampedValue_def]
  exact sInf_sSup_const_eq (univ_nonempty_strategy p T T) (nonempty_admissibleDisturb p)
    (fun α η ↦ trajClampedReachCost p hM T T (wteClampedTraj p hR T T y (α η) η))
    (gQClamped p hM y) fun _ _ _ _ ↦ by rw [trajClampedReachCost_self, wteClampedTraj_self]

/-- State obstacle lower bound `gDClamped p hM y ≤ nonAnticipativeClampedValue p hR hM T t y` for
`t ≤ T`. -/
theorem gDClamped_le_nonAnticipativeClampedValue (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {t T : ℝ} (ht : t ≤ T) (y : State3) :
    gDClamped p hM y ≤ nonAnticipativeClampedValue p hR hM T t y := by
  rw [nonAnticipativeClampedValue_def]
  refine le_csInf ((univ_nonempty_strategy p t T).image _) fun _ ⟨α, _, heq⟩ ↦ ?_
  obtain ⟨η₀, hη₀⟩ := nonempty_admissibleDisturb p
  refine heq ▸ le_trans ?_ (le_csSup
    (bddAbove_trajClampedReachCost_strategy p hR hM t T y α) ⟨η₀, hη₀, rfl⟩)
  exact (by rw [wteClampedTraj_self] : gDClamped p hM y =
    gDClamped p hM (wteClampedTraj p hR t T y (α η₀) η₀ t)).trans_le
    ((le_trajClampedMaxConstraintCost p hM (left_mem_Icc.mpr ht)).trans (le_max_right _ _))

/-- Exponential state Lipschitz estimate for `nonAnticipativeClampedValue p hR hM T t`. -/
theorem nonAnticipativeClampedValue_lipschitz_state (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T) (y₁ y₂ : State3) :
    |nonAnticipativeClampedValue p hR hM T t y₁ - nonAnticipativeClampedValue p hR hM T t y₂| ≤
      Real.exp ((wteClampedLipConst p R : ℝ) * (T - t)) * ‖y₁ - y₂‖ := by
  rw [nonAnticipativeClampedValue_def, nonAnticipativeClampedValue_def]
  refine abs_sInf_image_sub_le' (univ_nonempty_strategy p t T) _ _ _
    (bddBelow_sup_trajClampedReachCost_strategy p hR hM t T y₁)
    (bddBelow_sup_trajClampedReachCost_strategy p hR hM t T y₂) fun α _ ↦
    abs_sSup_image_sub_le' (nonempty_admissibleDisturb p) _ _ _
      (bddAbove_trajClampedReachCost_strategy p hR hM t T y₁ α)
      (bddAbove_trajClampedReachCost_strategy p hR hM t T y₂ α) fun η hη ↦
      abs_trajClampedReachCost_sub_le p hM ht fun s hs ↦
        (norm_wteClampedTraj_sub_le_of_init p hR ht₀ ht y₁ y₂ (α.admissible η hη) hη s hs).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t) (wteClampedLipConst p R).2))
            (norm_nonneg _))

/-- Exact coincidence of `nonAnticipativeClampedValue` and `nonAnticipativeValue` on
`feasibleDomain p` whenever `R ≥ wteDomainTrajBound p T` and `M ≥ wteDomainDistBound p T`. -/
theorem nonAnticipativeClampedValue_eq_nonAnticipativeValue (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T) {y : State3}
    (hy : y ∈ feasibleDomain p) (hR_bd : wteDomainTrajBound p T ≤ R)
    (hM_bd : wteDomainDistBound p T ≤ M) :
    nonAnticipativeClampedValue p hR hM T t y = nonAnticipativeValue p T t y := by
  have hy_norm : ‖y‖ ≤ p.xMax + p.KMax + p.EMax := by
    have hD := (mem_feasibleDomain_iff p y).mp hy
    have hsq : ‖y‖ ^ 2 ≤ (p.xMax + p.KMax + p.EMax) ^ 2 := by
      conv_lhs => rw [state3_eq_mkState3 y]
      rw [norm_mkState3_sq]; nlinarith [hD.1.1, hD.1.2, hD.2.1.1, hD.2.1.2, hD.2.2.1, hD.2.2.2]
    exact (sq_le_sq₀ (norm_nonneg _) (by
      have := p.xMax_pos; have := p.KMax_pos; have := p.EMax_pos; positivity)).mp hsq
  have hbound : wteTrajBound p T ‖y‖ ≤ R :=
    (wteTrajBound_mono p le_rfl hy_norm).trans (by rwa [← wteDomainTrajBound_def])
  have heq : ∀ (α : NonAnticipativeStrategy p t T) (η : ℝ → ℝ), IsAdmissibleDisturb p η →
      trajClampedReachCost p hM t T (wteClampedTraj p hR t T y (α η) η) =
        trajReachCost p t T (wteTraj p t T y (α η) η) := fun α η hη ↦ by
    have hu := α.admissible η hη; have hdom_bd := norm_wteTraj_le_domain p ht₀ ht hy hu hη
    rw [trajClampedReachCost_congr p hM ht
      (wteClampedTraj_eq_wteTraj_of_bound p hR ht₀ ht y hu hη hbound)]
    exact trajClampedReachCost_eq_trajReachCost p hM t T _
      (((abs_gQ_le_of_norm_le p (hdom_bd T (right_mem_Icc.mpr ht))).trans
        (by rw [wteDomainDistBound_def]; exact add_le_add (le_max_right _ _) le_rfl)).trans hM_bd)
      fun s hs ↦ ((abs_gD_le_of_norm_le p (hdom_bd s hs)).trans
        (by rw [wteDomainDistBound_def]; exact add_le_add (le_max_left _ _) le_rfl)).trans hM_bd
  rw [nonAnticipativeClampedValue_def, nonAnticipativeValue_def]
  congr 1; ext _; simp only [mem_image, mem_univ, true_and]
  constructor <;> rintro ⟨α, rfl⟩ <;> refine ⟨α, ?_⟩ <;>
    (congr 1; ext _; simp only [mem_image, mem_ofPred_eq]; constructor <;>
      rintro ⟨η, hη, rfl⟩ <;> exact ⟨η, hη, by rw [heq α η hη]⟩)

end NonAnticipativeReachability

/-! ### 5. Uncertainty Shrinkage, Coordinate Interval Barriers, and Concrete Witness -/

section ShrinkageBarriersAndWitness

/-- Replaces the disturbance bounds `[etaMin, etaMax]` of `p` with `[etaMin', etaMax']`. -/
def WteParams.withEta (p : WteParams) (etaMin' etaMax' : ℝ)
    (hpos : 0 < etaMin') (hle : etaMin' ≤ etaMax') : WteParams :=
  { p with etaMin := etaMin', etaMax := etaMax', etaMin_pos := hpos, etaMin_le_etaMax := hle }

/-- Definitional formula for `WteParams.withEta`. -/
theorem WteParams.withEta_def (p : WteParams) (etaMin' etaMax' : ℝ)
    (hpos : 0 < etaMin') (hle : etaMin' ≤ etaMax') : p.withEta etaMin' etaMax' hpos hle =
    { p with etaMin := etaMin', etaMax := etaMax', etaMin_pos := hpos, etaMin_le_etaMax := hle } :=
  rfl

section WithEtaSimp

variable (p : WteParams) (a b : ℝ) (hp : 0 < a) (hl : a ≤ b)

@[simp] theorem WteParams.withEta_etaMin : (p.withEta a b hp hl).etaMin = a := rfl
@[simp] theorem WteParams.withEta_etaMax : (p.withEta a b hp hl).etaMax = b := rfl
@[simp] theorem WteParams.withEta_qMax : (p.withEta a b hp hl).qMax = p.qMax := rfl
@[simp] theorem WteParams.withEta_IMax : (p.withEta a b hp hl).IMax = p.IMax := rfl
@[simp] theorem WteParams.withEta_beta : (p.withEta a b hp hl).beta = p.beta := rfl
@[simp] theorem WteParams.withEta_gamma : (p.withEta a b hp hl).gamma = p.gamma := rfl
@[simp] theorem WteParams.withEta_mu : (p.withEta a b hp hl).mu = p.mu := rfl
@[simp] theorem WteParams.withEta_alpha : (p.withEta a b hp hl).alpha = p.alpha := rfl
@[simp] theorem WteParams.withEta_alphaK : (p.withEta a b hp hl).alphaK = p.alphaK := rfl
@[simp] theorem WteParams.withEta_xMax : (p.withEta a b hp hl).xMax = p.xMax := rfl
@[simp] theorem WteParams.withEta_KMax : (p.withEta a b hp hl).KMax = p.KMax := rfl
@[simp] theorem WteParams.withEta_EMax : (p.withEta a b hp hl).EMax = p.EMax := rfl
@[simp] theorem WteParams.withEta_Q : (p.withEta a b hp hl).Q = p.Q := rfl
@[simp] theorem WteParams.withEta_Keff : (p.withEta a b hp hl).Keff = p.Keff := rfl
@[simp] theorem WteParams.withEta_Emin : (p.withEta a b hp hl).Emin = p.Emin := rfl
@[simp] theorem controlBox_withEta : controlBox (p.withEta a b hp hl) = controlBox p := rfl
@[simp] theorem disturbBox_withEta : disturbBox (p.withEta a b hp hl) = Icc a b := rfl
@[simp] theorem feasibleDomain_withEta :
    feasibleDomain (p.withEta a b hp hl) = feasibleDomain p := rfl
@[simp] theorem targetRegion_withEta : targetRegion (p.withEta a b hp hl) = targetRegion p := rfl
@[simp] theorem wteField_withEta : wteField (p.withEta a b hp hl) = wteField p := rfl

end WithEtaSimp

private lemma isAdmissibleControl_eq_of_controlBox_eq {p₁ p₂ : WteParams}
    (hctrl : controlBox p₁ = controlBox p₂) (u : ℝ → ℝ × ℝ) :
    IsAdmissibleControl p₁ u ↔ IsAdmissibleControl p₂ u := by
  simp only [isAdmissibleControl_iff, hctrl]

private lemma isAdmissibleDisturb_mono {p₁ p₂ : WteParams}
    (hsub : disturbBox p₁ ⊆ disturbBox p₂) {η : ℝ → ℝ} (hη : IsAdmissibleDisturb p₁ η) :
    IsAdmissibleDisturb p₂ η := by
  rw [isAdmissibleDisturb_iff] at hη ⊢; exact ⟨hη.1, fun t ht ↦ hsub (hη.2 t ht)⟩

private lemma wteTraj_eq_of_wteField_eq {p₁ p₂ : WteParams} (hfield : wteField p₁ = wteField p₂)
    (t₀ T : ℝ) (y : State3) (u : ℝ → ℝ × ℝ) (η : ℝ → ℝ) :
    wteTraj p₁ t₀ T y u η = wteTraj p₂ t₀ T y u η := by rw [wteTraj_def, wteTraj_def, hfield]

private lemma trajReachCost_eq_of_sets_eq {p₁ p₂ : WteParams}
    (hdom : feasibleDomain p₁ = feasibleDomain p₂) (htarg : targetRegion p₁ = targetRegion p₂)
    (t T : ℝ) (z : ℝ → State3) : trajReachCost p₁ t T z = trajReachCost p₂ t T z := by
  simp only [trajReachCost_def, trajMaxConstraintCost_def, gQ_def, gD_def, hdom, htarg]

private def restrictStrategy {p₁ p₂ : WteParams} {t T : ℝ} (hsub : disturbBox p₁ ⊆ disturbBox p₂)
    (hctrl : controlBox p₁ = controlBox p₂) (α : NonAnticipativeStrategy p₂ t T) :
    NonAnticipativeStrategy p₁ t T :=
  ⟨α, fun η hη ↦ (isAdmissibleControl_eq_of_controlBox_eq hctrl _).mpr
    (α.admissible η (isAdmissibleDisturb_mono hsub hη)),
   fun τ hτ η₁ η₂ hη₁ hη₂ hae ↦ α.nonanticipative τ hτ η₁ η₂
    (isAdmissibleDisturb_mono hsub hη₁) (isAdmissibleDisturb_mono hsub hη₂) hae⟩

/-- Enlarging the disturbance box shrinks `openLoopBRS`. -/
theorem openLoopBRS_subset_of_disturbBox_subset {p₁ p₂ : WteParams} (T t : ℝ)
    (hsub : disturbBox p₁ ⊆ disturbBox p₂) (hctrl : controlBox p₁ = controlBox p₂)
    (hdom : feasibleDomain p₁ = feasibleDomain p₂) (htarg : targetRegion p₁ = targetRegion p₂)
    (hfield : wteField p₁ = wteField p₂) : openLoopBRS p₂ T t ⊆ openLoopBRS p₁ T t := fun y hy ↦ by
  obtain ⟨hyD, u, hu, hreach⟩ := (mem_openLoopBRS_iff p₂ T t y).mp hy
  refine ⟨hdom ▸ hyD, u, (isAdmissibleControl_eq_of_controlBox_eq hctrl u).mpr hu, fun η hη ↦ ?_⟩
  have h := hreach η (isAdmissibleDisturb_mono hsub hη)
  rw [wteTraj_eq_of_wteField_eq hfield, hdom, htarg]; exact h

/-- Enlarging the disturbance box shrinks `nonAnticipativeBRS`. -/
theorem nonAnticipativeBRS_subset_of_disturbBox_subset {p₁ p₂ : WteParams} (T t : ℝ)
    (hsub : disturbBox p₁ ⊆ disturbBox p₂) (hctrl : controlBox p₁ = controlBox p₂)
    (hdom : feasibleDomain p₁ = feasibleDomain p₂) (htarg : targetRegion p₁ = targetRegion p₂)
    (hfield : wteField p₁ = wteField p₂) :
    nonAnticipativeBRS p₂ T t ⊆ nonAnticipativeBRS p₁ T t := fun y hy ↦ by
  obtain ⟨hyD, α, hreach⟩ := (mem_nonAnticipativeBRS_iff p₂ T t y).mp hy
  refine ⟨hdom ▸ hyD, restrictStrategy hsub hctrl α, fun η hη ↦ ?_⟩
  have h := hreach η (isAdmissibleDisturb_mono hsub hη)
  change (∀ s ∈ Icc t T, wteTraj p₁ t T y (α η) η s ∈ feasibleDomain p₁) ∧
    wteTraj p₁ t T y (α η) η T ∈ targetRegion p₁
  rw [wteTraj_eq_of_wteField_eq hfield, hdom, htarg]; exact h

/-- Enlarging the disturbance box increases `openLoopValue`. -/
theorem openLoopValue_le_of_disturbBox_subset {p₁ p₂ : WteParams} {t T : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ T) (y : State3) (hsub : disturbBox p₁ ⊆ disturbBox p₂)
    (hctrl : controlBox p₁ = controlBox p₂) (hdom : feasibleDomain p₁ = feasibleDomain p₂)
    (htarg : targetRegion p₁ = targetRegion p₂) (hfield : wteField p₁ = wteField p₂) :
    openLoopValue p₁ T t y ≤ openLoopValue p₂ T t y := by
  rw [openLoopValue_def, openLoopValue_def]
  refine le_csInf ((nonempty_admissibleControl p₂).image _) fun _ ⟨u, hu₂, heq⟩ ↦ ?_
  have hu₁ := (isAdmissibleControl_eq_of_controlBox_eq hctrl u).mpr hu₂
  refine heq ▸ (csInf_le (bddBelow_sup_trajReachCost_control p₁ ht₀ ht y) ⟨u, hu₁, rfl⟩).trans ?_
  refine csSup_le ((nonempty_admissibleDisturb p₁).image _) ?_; rintro _ ⟨η, hη, rfl⟩
  have hη₂ := isAdmissibleDisturb_mono hsub hη; dsimp only
  rw [trajReachCost_eq_of_sets_eq hdom htarg, wteTraj_eq_of_wteField_eq hfield]
  exact le_csSup (bddAbove_trajReachCost_disturb p₂ ht₀ ht y hu₂) ⟨η, hη₂, rfl⟩

/-- Enlarging the disturbance box increases `nonAnticipativeValue`. -/
theorem nonAnticipativeValue_le_of_disturbBox_subset {p₁ p₂ : WteParams} {t T : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ T) (y : State3) (hsub : disturbBox p₁ ⊆ disturbBox p₂)
    (hctrl : controlBox p₁ = controlBox p₂) (hdom : feasibleDomain p₁ = feasibleDomain p₂)
    (htarg : targetRegion p₁ = targetRegion p₂) (hfield : wteField p₁ = wteField p₂) :
    nonAnticipativeValue p₁ T t y ≤ nonAnticipativeValue p₂ T t y := by
  rw [nonAnticipativeValue_def, nonAnticipativeValue_def]
  refine le_csInf ((univ_nonempty_strategy p₂ t T).image _) fun _ ⟨α, _, heq⟩ ↦ ?_
  refine heq ▸ (csInf_le (bddBelow_sup_trajReachCost_strategy p₁ ht₀ ht y)
    ⟨restrictStrategy hsub hctrl α, mem_univ _, rfl⟩).trans ?_
  refine csSup_le ((nonempty_admissibleDisturb p₁).image _) ?_; rintro _ ⟨η, hη, rfl⟩
  have hη₂ := isAdmissibleDisturb_mono hsub hη; dsimp only [restrictStrategy]
  rw [trajReachCost_eq_of_sets_eq hdom htarg, wteTraj_eq_of_wteField_eq hfield]
  exact le_csSup (bddAbove_trajReachCost_strategy p₂ ht₀ ht y α) ⟨η, hη₂, rfl⟩

/-- Shrinkage of `openLoopBRS` under widening `[etaMin, etaMax] ⊆ [etaMin', etaMax']`. -/
theorem openLoopBRS_withEta_subset (p : WteParams) {etaMin' etaMax' : ℝ}
    (hpos : 0 < etaMin') (hle : etaMin' ≤ etaMax') (hmin : etaMin' ≤ p.etaMin)
    (hmax : p.etaMax ≤ etaMax') (T t : ℝ) :
    openLoopBRS (p.withEta etaMin' etaMax' hpos hle) T t ⊆ openLoopBRS p T t :=
  openLoopBRS_subset_of_disturbBox_subset T t
    (by rw [disturbBox_def, disturbBox_withEta]; exact Icc_subset_Icc hmin hmax) rfl rfl rfl rfl

/-- Shrinkage of `nonAnticipativeBRS` under widening `[etaMin, etaMax] ⊆ [etaMin', etaMax']`. -/
theorem nonAnticipativeBRS_withEta_subset (p : WteParams) {etaMin' etaMax' : ℝ}
    (hpos : 0 < etaMin') (hle : etaMin' ≤ etaMax') (hmin : etaMin' ≤ p.etaMin)
    (hmax : p.etaMax ≤ etaMax') (T t : ℝ) :
    nonAnticipativeBRS (p.withEta etaMin' etaMax' hpos hle) T t ⊆ nonAnticipativeBRS p T t :=
  nonAnticipativeBRS_subset_of_disturbBox_subset T t
    (by rw [disturbBox_def, disturbBox_withEta]; exact Icc_subset_Icc hmin hmax) rfl rfl rfl rfl

/-- Monotonicity of `openLoopValue` under widening `[etaMin, etaMax] ⊆ [etaMin', etaMax']`. -/
theorem openLoopValue_le_withEta (p : WteParams) {etaMin' etaMax' : ℝ} (hpos : 0 < etaMin')
    (hle : etaMin' ≤ etaMax') (hmin : etaMin' ≤ p.etaMin) (hmax : p.etaMax ≤ etaMax')
    {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T) (y : State3) :
    openLoopValue p T t y ≤ openLoopValue (p.withEta etaMin' etaMax' hpos hle) T t y :=
  openLoopValue_le_of_disturbBox_subset ht₀ ht y
    (by rw [disturbBox_def, disturbBox_withEta]; exact Icc_subset_Icc hmin hmax) rfl rfl rfl rfl

/-- Monotonicity of `nonAnticipativeValue` under widening `[etaMin, etaMax] ⊆ [etaMin', etaMax']`.
-/
theorem nonAnticipativeValue_le_withEta (p : WteParams) {etaMin' etaMax' : ℝ} (hpos : 0 < etaMin')
    (hle : etaMin' ≤ etaMax') (hmin : etaMin' ≤ p.etaMin) (hmax : p.etaMax ≤ etaMax')
    {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T) (y : State3) :
    nonAnticipativeValue p T t y ≤
      nonAnticipativeValue (p.withEta etaMin' etaMax' hpos hle) T t y :=
  nonAnticipativeValue_le_of_disturbBox_subset ht₀ ht y
    (by rw [disturbBox_def, disturbBox_withEta]; exact Icc_subset_Icc hmin hmax) rfl rfl rfl rfl

/-! #### Coordinate Interval Barriers for `wteTraj` -/

private lemma nonneg_of_linear_picard {t₀ T u₀ : ℝ} {c h u : ℝ → ℝ}
    (ht : t₀ ≤ T) (hc : IntegrableOn c (Icc t₀ T)) (hh : IntegrableOn h (Icc t₀ T))
    (hu : ContinuousOn u (Icc t₀ T)) (hu₀ : 0 ≤ u₀) (hh_nn : ∀ τ ∈ Icc t₀ T, 0 ≤ h τ)
    (heq : ∀ s ∈ Icc t₀ T, u s = u₀ + ∫ τ in t₀..s, (h τ - c τ * u τ)) :
    ∀ s ∈ Icc t₀ T, 0 ≤ u s := by
  have hc_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hc
  have hcu_i : IntervalIntegrable (fun τ ↦ h τ - c τ * u τ) volume t₀ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    refine hh.sub ((hc.norm.mul_const (max M 0)).mono'
      (hc.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _)
  let C : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, c τ
  have hprod_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (C s) * u s) t₀ T :=
    ((hc_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt).mul
      ((((LipschitzWith.const u₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hcu_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
        fun s hs ↦ (heq s (uIcc_of_le ht ▸ hs)).symm)
  have hne_a : ∀ᵐ τ : ℝ, τ ≠ t₀ := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ τ : ℝ, τ ≠ T := by simp [ae_iff, measure_singleton]
  have hderiv_ae : ∀ᵐ τ, τ ∈ uIoc t₀ T →
      HasDerivAt (fun s ↦ Real.exp (C s) * u s) (Real.exp (C τ) * h τ) τ := by
    filter_upwards [hc_i.ae_hasDerivAt_integral, hcu_i.ae_hasDerivAt_integral,
      hne_a, hne_b] with τ hτc hτu hτa hτb hmem
    have hτ : τ ∈ Icc t₀ T := (uIcc_of_le ht) ▸ (uIoc_subset_uIcc hmem)
    have hdu : HasDerivAt u (h τ - c τ * u τ) τ := by
      refine ((hτu (uIcc_of_le ht ▸ hτ) t₀ left_mem_uIcc).const_add u₀).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (hτ.1.lt_of_ne' hτa) (hτ.2.lt_of_ne hτb)] with r hr
      exact heq r (Ioo_subset_Icc_self hr)
    exact ((hτc (uIcc_of_le ht ▸ hτ) t₀ left_mem_uIcc).exp.mul hdu).congr_deriv (by ring)
  intro s hs
  have hderiv_s : ∀ᵐ τ, τ ∈ uIoc t₀ s →
      HasDerivAt (fun r ↦ Real.exp (C r) * u r) (Real.exp (C τ) * h τ) τ := by
    filter_upwards [hderiv_ae] with τ hτ hmem
    rw [uIoc_of_le hs.1] at hmem; exact hτ (uIoc_of_le ht ▸ ⟨hmem.1, hmem.2.trans hs.2⟩)
  have hsub : uIcc t₀ s ⊆ uIcc t₀ T := by
    rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2
  have hftc := (hprod_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt hderiv_s
  have hua : u t₀ = u₀ := by simpa using heq t₀ (left_mem_Icc.mpr ht)
  have hinit : Real.exp (C t₀) * u t₀ = u₀ := by simp [C, hua]
  have hrhs : 0 ≤ Real.exp (C s) * u s := by
    have h0 : 0 ≤ u₀ + ∫ τ in t₀..s, Real.exp (C τ) * h τ :=
      add_nonneg hu₀ (intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
        mul_nonneg (Real.exp_nonneg _) (hh_nn τ ⟨hτ.1, hτ.2.trans hs.2⟩))
    linarith
  exact nonneg_of_mul_nonneg_right hrhs (Real.exp_pos _)

private lemma mem_Icc_of_linear_picard {t₀ T a b w₀ : ℝ} {c g w : ℝ → ℝ}
    (ht : t₀ ≤ T) (hc : IntegrableOn c (Icc t₀ T)) (hg : IntegrableOn g (Icc t₀ T))
    (hw : ContinuousOn w (Icc t₀ T)) (hw₀ : w₀ ∈ Icc a b)
    (hbound : ∀ τ ∈ Icc t₀ T, a * c τ ≤ g τ ∧ g τ ≤ b * c τ)
    (heq : ∀ s ∈ Icc t₀ T, w s = w₀ + ∫ τ in t₀..s, (g τ - c τ * w τ)) :
    ∀ s ∈ Icc t₀ T, w s ∈ Icc a b := fun s hs ↦ by
  have hlo : 0 ≤ w s - a := by
    refine nonneg_of_linear_picard ht hc (hg.sub (hc.const_mul a)) (hw.sub continuousOn_const)
      (sub_nonneg.mpr hw₀.1) (fun τ hτ ↦ sub_nonneg.mpr (hbound τ hτ).1) (fun s' hs' ↦ ?_) s hs
    have hcongr : ∫ τ in t₀..s', (g τ - a * c τ - c τ * (w τ - a)) =
        ∫ τ in t₀..s', (g τ - c τ * w τ) := intervalIntegral.integral_congr fun τ _ ↦ by ring
    simp only [Pi.sub_apply] at hcongr ⊢; rw [heq s' hs', hcongr]; ring
  have hhi : 0 ≤ b - w s := by
    refine nonneg_of_linear_picard ht hc ((hc.const_mul b).sub hg) (continuousOn_const.sub hw)
      (sub_nonneg.mpr hw₀.2) (fun τ hτ ↦ sub_nonneg.mpr (hbound τ hτ).2) (fun s' hs' ↦ ?_) s hs
    have hcongr : ∫ τ in t₀..s', (b * c τ - g τ - c τ * (b - w τ)) =
        ∫ τ in t₀..s', -(g τ - c τ * w τ) := intervalIntegral.integral_congr fun τ _ ↦ by ring
    simp only [Pi.sub_apply] at hcongr ⊢; rw [heq s' hs', hcongr, intervalIntegral.integral_neg]
    ring
  exact ⟨sub_nonneg.mp hlo, sub_nonneg.mp hhi⟩

private lemma coord_continuousOn {t₀ T : ℝ} {z : ℝ → State3} (hz : ContinuousOn z (Icc t₀ T))
    (i : Fin 3) : ContinuousOn (fun τ ↦ z τ i) (Icc t₀ T) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hz

private lemma aesm_control_fst' (p : WteParams) {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl p u)
    (S : Set ℝ) : AEStronglyMeasurable (fun τ ↦ (u τ).1) (volume.restrict S) :=
  (measurable_fst.comp ((isAdmissibleControl_iff p u).mp hu).1).aestronglyMeasurable.restrict

private lemma integrableOn_wteField_traj (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    IntegrableOn (fun τ ↦ wteField p (wteTraj p t₀ T y u η τ) (η τ) (u τ)) (Icc t₀ T) := by
  have hz_cont := continuousOn_wteTraj p ht₀ ht y hu hη
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := wteClampedBound p (max C 0))).mono'
    ((continuous_wteField p).comp_aestronglyMeasurable
      ((hz_cont.aestronglyMeasurable measurableSet_Icc).prodMk
        (((isAdmissibleDisturb_iff p η).mp hη).1.aestronglyMeasurable.restrict.prodMk
          ((isAdmissibleControl_iff p u).mp hu).1.aestronglyMeasurable.restrict))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [wteField_eq_wteClampedField_of_norm_le p (le_max_right C 0)
    ((hC τ hτ).trans (le_max_left C 0))]
  exact norm_wteClampedField_le p (le_max_right C 0) _
    ((isAdmissibleDisturb_iff p η).mp hη |>.2 τ (ht₀.trans hτ.1))
    ((isAdmissibleControl_iff p u).mp hu |>.2 τ (ht₀.trans hτ.1))

private lemma wteTraj_coord_picard (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    (i : Fin 3) {s : ℝ} (hs : s ∈ Icc t₀ T) :
    wteTraj p t₀ T y u η s i =
      y i + ∫ τ in t₀..s, wteField p (wteTraj p t₀ T y u η τ) (η τ) (u τ) i := by
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    ((integrableOn_wteField_traj p ht₀ ht y hu hη).mono_set (Icc_subset_Icc_right hs.2))
  have hcomm : (∫ τ in t₀..s, wteField p (wteTraj p t₀ T y u η τ) (η τ) (u τ)) i =
      ∫ τ in t₀..s, wteField p (wteTraj p t₀ T y u η τ) (η τ) (u τ) i :=
    (ContinuousLinearMap.intervalIntegral_comp_comm
      (L := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : State3 →L[ℝ] ℝ)) hint).symm
  have hpic := congrArg (fun w : State3 ↦ w i) (wteTraj_eq_picard p ht₀ ht y hu hη s hs)
  rwa [ODE.picard_apply, PiLp.add_apply, hcomm] at hpic

/-- Invariant interval `[a, b]` for the processing capital coordinate `K(s) = wteTraj ... s 1`. -/
theorem wteTraj_one_mem_Icc_of_bounds (p : WteParams) {t₀ T a b : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) {y : State3} (hy1 : y 1 ∈ Icc a b)
    {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ} (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    (hbound : ∀ τ ∈ Icc t₀ T, a * p.gamma ≤ (u τ).2 ∧ (u τ).2 ≤ b * p.gamma) :
    ∀ s ∈ Icc t₀ T, wteTraj p t₀ T y u η s 1 ∈ Icc a b := by
  have hu2_int : IntegrableOn (fun τ ↦ (u τ).2) (Icc t₀ T) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := p.IMax)).mono'
      ((measurable_snd.comp ((isAdmissibleControl_iff p u).mp hu).1).aestronglyMeasurable.restrict)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hb := ((mem_controlBox_iff p (u τ)).mp
      (((isAdmissibleControl_iff p u).mp hu).2 τ (ht₀.trans hτ.1))).2
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  refine mem_Icc_of_linear_picard (c := fun _ ↦ p.gamma) ht
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hu2_int
    (coord_continuousOn (continuousOn_wteTraj p ht₀ ht y hu hη) 1) hy1 hbound fun s hs ↦ ?_
  simpa only [wteField_one] using wteTraj_coord_picard p ht₀ ht y hu hη 1 hs

/-- Invariant interval `[a, b]` for the waste stock coordinate `x(s) = wteTraj ... s 0`. -/
theorem wteTraj_zero_mem_Icc_of_bounds (p : WteParams) {t₀ T a b : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) {y : State3} (hy0 : y 0 ∈ Icc a b)
    {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ} (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    (hbound : ∀ τ ∈ Icc t₀ T,
      a * (p.beta + (u τ).1 * wteTraj p t₀ T y u η τ 1) ≤ η τ ∧
        η τ ≤ b * (p.beta + (u τ).1 * wteTraj p t₀ T y u η τ 1)) :
    ∀ s ∈ Icc t₀ T, wteTraj p t₀ T y u η s 0 ∈ Icc a b := by
  have hz_cont := continuousOn_wteTraj p ht₀ ht y hu hη
  have hK_cont := coord_continuousOn hz_cont 1
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont
  have hc_int : IntegrableOn (fun τ ↦ p.beta + (u τ).1 * wteTraj p t₀ T y u η τ 1) (Icc t₀ T) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := p.beta + p.qMax * max CK 0)).mono' (aestronglyMeasurable_const.add
        ((aesm_control_fst' p hu _).mul (hK_cont.aestronglyMeasurable (μ := volume)
          measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hq := ((mem_controlBox_iff p (u τ)).mp
      (((isAdmissibleControl_iff p u).mp hu).2 τ (ht₀.trans hτ.1))).1
    calc ‖p.beta + (u τ).1 * wteTraj p t₀ T y u η τ 1‖
        ≤ p.beta + (u τ).1 * |wteTraj p t₀ T y u η τ 1| := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg p.beta_nonneg, abs_mul,
            abs_of_nonneg hq.1] using abs_add_le p.beta ((u τ).1 * wteTraj p t₀ T y u η τ 1)
      _ ≤ p.beta + p.qMax * max CK 0 := add_le_add le_rfl (mul_le_mul hq.2
          ((hCK τ hτ).trans (le_max_left CK 0)) (abs_nonneg _) p.qMax_nonneg)
  have hη_int : IntegrableOn η (Icc t₀ T) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := p.etaMax)).mono'
      ((isAdmissibleDisturb_iff p η).mp hη).1.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hb := (mem_disturbBox_iff p (η τ)).mp
      (((isAdmissibleDisturb_iff p η).mp hη).2 τ (ht₀.trans hτ.1))
    rw [Real.norm_eq_abs, abs_of_nonneg (p.etaMin_nonneg.trans hb.1)]; exact hb.2
  refine mem_Icc_of_linear_picard ht hc_int hη_int (coord_continuousOn hz_cont 0) hy0 hbound
    fun s hs ↦ ?_
  simpa only [wteField_zero] using wteTraj_coord_picard p ht₀ ht y hu hη 0 hs

/-- Invariant interval `[a, b]` for the cumulative energy coordinate `E(s) = wteTraj ... s 2`. -/
theorem wteTraj_two_mem_Icc_of_bounds (p : WteParams) {t₀ T a b : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) {y : State3} (hy2 : y 2 ∈ Icc a b)
    {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ} (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    (hbound : ∀ τ ∈ Icc t₀ T,
      a * p.alpha ≤ p.mu * (u τ).1 * wteTraj p t₀ T y u η τ 1 * wteTraj p t₀ T y u η τ 0 -
          p.alphaK * wteTraj p t₀ T y u η τ 1 ∧
        p.mu * (u τ).1 * wteTraj p t₀ T y u η τ 1 * wteTraj p t₀ T y u η τ 0 -
          p.alphaK * wteTraj p t₀ T y u η τ 1 ≤ b * p.alpha) :
    ∀ s ∈ Icc t₀ T, wteTraj p t₀ T y u η s 2 ∈ Icc a b := by
  have hz_cont := continuousOn_wteTraj p ht₀ ht y hu hη
  have hf2_int : IntegrableOn (fun τ ↦ wteField p (wteTraj p t₀ T y u η τ) (η τ) (u τ) 2)
      (Icc t₀ T) :=
    ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2 : State3 →L[ℝ] ℝ).integrable_comp
      (integrableOn_wteField_traj p ht₀ ht y hu hη))
  have hgE_int : IntegrableOn (fun τ ↦
      p.mu * (u τ).1 * wteTraj p t₀ T y u η τ 1 * wteTraj p t₀ T y u η τ 0 -
        p.alphaK * wteTraj p t₀ T y u η τ 1) (Icc t₀ T) :=
    (hf2_int.add (((coord_continuousOn hz_cont 2).integrableOn_Icc
      (μ := volume)).const_mul p.alpha)).congr_fun
      (fun τ _ ↦ by dsimp only [Pi.add_apply]; rw [wteField_two]; ring) measurableSet_Icc
  refine mem_Icc_of_linear_picard (c := fun _ ↦ p.alpha) ht
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hgE_int (coord_continuousOn hz_cont 2) hy2
    hbound fun s hs ↦ ?_
  rw [wteTraj_coord_picard p ht₀ ht y hu hη 2 hs]; congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_; rw [wteField_two]; ring

/-- Concrete non-vacuity reachability witness on `table2Params`: starting from `(10, 5, 0)` on
horizon `[0, 1]`, the constant full-processing control `(1, 0)` keeps all trajectories inside
`feasibleDomain table2Params` and reaches `targetRegion table2Params` against every admissible
disturbance, witnessing membership in both BRSs and coincidence of clamped and unclamped values. -/
theorem table2Params_openLoopBRS_witness :
    let y := mkState3 10 5 0
    y ∈ feasibleDomain table2Params ∧ y ∈ openLoopBRS table2Params 1 0 ∧
      y ∈ nonAnticipativeBRS table2Params 1 0 ∧ openLoopValue table2Params 1 0 y ≤ 0 ∧
      nonAnticipativeValue table2Params 1 0 y ≤ 0 ∧
      nonAnticipativeClampedValue table2Params (wteDomainTrajBound_nonneg table2Params 1)
        (wteDomainDistBound_nonneg table2Params 1) 1 0 y =
        nonAnticipativeValue table2Params 1 0 y := by
  intro y
  have hxM : table2Params.xMax = 50 := rfl; have hKM : table2Params.KMax = 50 := rfl
  have hEM : table2Params.EMax = 50 := rfl; have hQ : table2Params.Q = 15 := rfl
  have hKeff : table2Params.Keff = 10 := rfl; have hEmin : table2Params.Emin = 0 := rfl
  have hβ : table2Params.beta = 0.2 := rfl; have hγ : table2Params.gamma = 0.2 := rfl
  have hμ : table2Params.mu = 0.8 := rfl; have hα : table2Params.alpha = 0.2 := rfl
  have hαK : table2Params.alphaK = 0.2 := rfl; have hqM : table2Params.qMax = 1 := rfl
  have hIM : table2Params.IMax = 1 := rfl
  have hηmin : table2Params.etaMin = 22.5 := rfl; have hηmax : table2Params.etaMax = 27.5 := rfl
  have hyD : y ∈ feasibleDomain table2Params := by
    rw [mem_feasibleDomain_iff]
    simp only [y, mkState3_zero, mkState3_one, mkState3_two, hxM, hKM, hEM]; norm_num
  let u : ℝ → ℝ × ℝ := fun _ ↦ (1, 0)
  have hu : IsAdmissibleControl table2Params u :=
    isAdmissibleControl_const table2Params (by rw [mem_controlBox_iff, hqM, hIM]; norm_num)
  have hbrs : y ∈ openLoopBRS table2Params 1 0 := by
    refine ⟨hyD, u, hu, fun η hη ↦ ?_⟩
    let z := wteTraj table2Params 0 1 y u η
    have hK_mem : ∀ s ∈ Icc 0 1, z s 1 ∈ Icc 4 5 := fun s hs ↦ by
      have hvar := wteTraj_one_eq_variation table2Params le_rfl zero_le_one y hu hη hs
      simp only [u, mul_zero, intervalIntegral.integral_zero, add_zero, sub_zero, y,
        mkState3_one, hγ] at hvar
      change z s 1 = Real.exp (-0.2 * s) * 5 at hvar; rw [hvar]
      have hlo : (0.8 : ℝ) ≤ Real.exp (-0.2 * s) :=
        (by linarith [Real.add_one_le_exp (-0.2 : ℝ)] : (0.8 : ℝ) ≤ Real.exp (-0.2)).trans
          (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2]))
      have hhi : Real.exp (-0.2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      exact ⟨by linarith, by linarith⟩
    have hx_mem : ∀ s ∈ Icc 0 1, z s 0 ∈ Icc 4 10 := by
      refine wteTraj_zero_mem_Icc_of_bounds table2Params le_rfl zero_le_one
        ⟨by simp only [y, mkState3_zero]; norm_num, by simp only [y, mkState3_zero]; norm_num⟩
        hu hη fun τ hτ ↦ ?_
      have hηb := (mem_disturbBox_iff table2Params (η τ)).mp
        (((isAdmissibleDisturb_iff table2Params η).mp hη).2 τ hτ.1)
      rw [hηmin, hηmax] at hηb; have hKτ := hK_mem τ hτ
      change 4 * (table2Params.beta + 1 * z τ 1) ≤ η τ ∧
        η τ ≤ 10 * (table2Params.beta + 1 * z τ 1)
      rw [hβ]; exact ⟨by linarith [hKτ.2, hηb.1], by linarith [hKτ.1, hηb.2]⟩
    have hgE_mem : ∀ τ ∈ Icc 0 1,
        table2Params.mu * (u τ).1 * z τ 1 * z τ 0 - table2Params.alphaK * z τ 1 ∈
          Icc 0 40 := fun τ hτ ↦ by
      have hKτ := hK_mem τ hτ; have hxτ := hx_mem τ hτ
      change table2Params.mu * 1 * z τ 1 * z τ 0 - table2Params.alphaK * z τ 1 ∈ Icc 0 40
      rw [hμ, hαK]; exact ⟨by nlinarith [hKτ.1, hxτ.1], by nlinarith [hKτ.1, hKτ.2, hxτ.2]⟩
    have hE_nonneg : ∀ s ∈ Icc 0 1, z s 2 ∈ Icc 0 200 :=
      wteTraj_two_mem_Icc_of_bounds table2Params le_rfl zero_le_one
        ⟨by simp only [y, mkState3_two]; norm_num, by simp only [y, mkState3_two]; norm_num⟩
        hu hη fun τ hτ ↦ by rw [hα]; exact ⟨by linarith [(hgE_mem τ hτ).1],
          by linarith [(hgE_mem τ hτ).2]⟩
    have hE_le : ∀ s ∈ Icc 0 1, z s 2 ≤ 40 := fun s hs ↦ by
      have hvar := wteTraj_coord_picard table2Params le_rfl zero_le_one y hu hη 2 hs
      simp only [y, mkState3_two, zero_add] at hvar
      change z s 2 = ∫ τ in 0..s, wteField table2Params (z τ) (η τ) (u τ) 2 at hvar
      have hint_int : IntervalIntegrable (fun τ ↦ wteField table2Params (z τ) (η τ) (u τ) 2)
          volume 0 s := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2 : State3 →L[ℝ] ℝ).integrable_comp
          ((integrableOn_wteField_traj table2Params le_rfl zero_le_one y hu hη).mono_set
            (Icc_subset_Icc_right hs.2)))
      rw [hvar]
      calc ∫ τ in 0..s, wteField table2Params (z τ) (η τ) (u τ) 2
          ≤ ∫ _ in 0..s, (40 : ℝ) := intervalIntegral.integral_mono_on hs.1 hint_int
            intervalIntegrable_const fun τ hτ ↦ by
              have hτ' : τ ∈ Icc 0 1 := ⟨hτ.1, hτ.2.trans hs.2⟩
              rw [wteField_two, hα]; linarith [(hgE_mem τ hτ').2, (hE_nonneg τ hτ').1]
        _ = 40 * s := by simp [smul_eq_mul, mul_comm]
        _ ≤ 40 := by linarith [hs.2]
    have hfeas : ∀ s ∈ Icc 0 1, z s ∈ feasibleDomain table2Params := fun s hs ↦ by
      rw [mem_feasibleDomain_iff, hxM, hKM, hEM]
      exact ⟨⟨by linarith [(hx_mem s hs).1], by linarith [(hx_mem s hs).2]⟩,
        ⟨by linarith [(hK_mem s hs).1], by linarith [(hK_mem s hs).2]⟩,
        ⟨(hE_nonneg s hs).1, (hE_le s hs).trans (by norm_num)⟩⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    exact ⟨hfeas, hfeas 1 h1, by rw [hQ]; linarith [(hx_mem 1 h1).2],
      by rw [hKeff]; linarith [(hK_mem 1 h1).2], by rw [hEmin]; exact (hE_nonneg 1 h1).1⟩
  have hnbrs := openLoopBRS_subset_nonAnticipativeBRS table2Params 1 0 hbrs
  exact ⟨hyD, hbrs, hnbrs,
    openLoopValue_nonpos_of_mem_openLoopBRS table2Params le_rfl zero_le_one hbrs,
    nonAnticipativeValue_nonpos_of_mem_nonAnticipativeBRS table2Params le_rfl zero_le_one hnbrs,
    nonAnticipativeClampedValue_eq_nonAnticipativeValue table2Params
      (wteDomainTrajBound_nonneg table2Params 1) (wteDomainDistBound_nonneg table2Params 1)
      le_rfl zero_le_one hyD le_rfl le_rfl⟩

end ShrinkageBarriersAndWitness

/-! ### 6. Robust Minimum Hitting Time (Section 2.3) -/

section MinTimeReachability

/-- First hitting time (in `ℝ≥0∞`, `⊤` if never reached while remaining inside
`feasibleDomain p`) of `targetRegion p` along `wteTraj p 0 t y u η`. -/
noncomputable def trajHitTime (p : WteParams) (y : State3) (u : ℝ → ℝ × ℝ) (η : ℝ → ℝ) :
    ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = τ ∧
    (∀ s ∈ Icc 0 t, wteTraj p 0 t y u η s ∈ feasibleDomain p) ∧
    wteTraj p 0 t y u η t ∈ targetRegion p}

/-- Definitional formula for `trajHitTime`. -/
theorem trajHitTime_def (p : WteParams) (y : State3) (u : ℝ → ℝ × ℝ) (η : ℝ → ℝ) :
    trajHitTime p y u η = sInf {τ : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = τ ∧
      (∀ s ∈ Icc 0 t, wteTraj p 0 t y u η s ∈ feasibleDomain p) ∧
      wteTraj p 0 t y u η t ∈ targetRegion p} := rfl

/-- Robust minimum-time reachability value `\mathcal{T}(y) = \inf_u \sup_η trajHitTime`. -/
noncomputable def robustMinTime (p : WteParams) (y : State3) : ℝ≥0∞ :=
  ⨅ u : {u : ℝ → ℝ × ℝ // IsAdmissibleControl p u},
    ⨆ η : {η : ℝ → ℝ // IsAdmissibleDisturb p η}, trajHitTime p y u.1 η.1

/-- Definitional formula for `robustMinTime`. -/
theorem robustMinTime_def (p : WteParams) (y : State3) :
    robustMinTime p y = ⨅ u : {u : ℝ → ℝ × ℝ // IsAdmissibleControl p u},
      ⨆ η : {η : ℝ → ℝ // IsAdmissibleDisturb p η}, trajHitTime p y u.1 η.1 := rfl

/-- If `y ∈ targetRegion p`, every trajectory hits `targetRegion p` at `t = 0`. -/
theorem trajHitTime_eq_zero_of_mem_targetRegion (p : WteParams) {y : State3}
    (hy : y ∈ targetRegion p) (u : ℝ → ℝ × ℝ) (η : ℝ → ℝ) :
    trajHitTime p y u η = 0 := by
  rw [trajHitTime_def, ← le_zero_iff]
  refine sInf_le ⟨0, le_rfl, ENNReal.ofReal_zero, fun s hs ↦ ?_, ?_⟩
  · have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0; rw [wteTraj_self]; exact targetRegion_subset_feasibleDomain p hy
  · rwa [wteTraj_self]

/-- If `y ∈ targetRegion p`, the robust minimum hitting time is `0`. -/
theorem robustMinTime_eq_zero_of_mem_targetRegion (p : WteParams) {y : State3}
    (hy : y ∈ targetRegion p) : robustMinTime p y = 0 := by
  rw [robustMinTime_def, ← le_zero_iff]
  obtain ⟨u₀, hu₀⟩ := nonempty_admissibleControl p
  refine iInf_le_of_le ⟨u₀, hu₀⟩ (iSup_le fun η ↦ ?_)
  exact (trajHitTime_eq_zero_of_mem_targetRegion p hy u₀ η.1).le

/-- A feasible reaching trajectory at horizon `T ≥ 0` bounds `trajHitTime` by `ENNReal.ofReal T`.
-/
theorem trajHitTime_le_of_reach (p : WteParams) {T : ℝ} (hT : 0 ≤ T) {y : State3}
    {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hfeas : ∀ s ∈ Icc 0 T, wteTraj p 0 T y u η s ∈ feasibleDomain p)
    (htarg : wteTraj p 0 T y u η T ∈ targetRegion p) :
    trajHitTime p y u η ≤ ENNReal.ofReal T :=
  sInf_le ⟨T, hT, rfl, hfeas, htarg⟩

/-- Any state in `openLoopBRS p T 0` for `0 ≤ T` satisfies `robustMinTime p y ≤ ENNReal.ofReal T`.
-/
theorem robustMinTime_le_of_mem_openLoopBRS (p : WteParams) {T : ℝ} (hT : 0 ≤ T) {y : State3}
    (hy : y ∈ openLoopBRS p T 0) :
    robustMinTime p y ≤ ENNReal.ofReal T := by
  obtain ⟨_, u, hu, hreach⟩ := (mem_openLoopBRS_iff p T 0 y).mp hy
  rw [robustMinTime_def]
  refine iInf_le_of_le ⟨u, hu⟩ (iSup_le fun η ↦ ?_)
  exact trajHitTime_le_of_reach p hT (hreach η.1 η.2).1 (hreach η.1 η.2).2

/-- Outside `feasibleDomain p`, no trajectory stays feasible on `[0, t]`, so `robustMinTime = ⊤`.
-/
theorem robustMinTime_eq_top_of_not_mem_feasibleDomain (p : WteParams) {y : State3}
    (hy : y ∉ feasibleDomain p) :
    robustMinTime p y = ⊤ := by
  rw [robustMinTime_def, eq_top_iff]
  obtain ⟨η₀, hη₀⟩ := nonempty_admissibleDisturb p
  refine le_iInf fun u ↦ le_iSup_of_le ⟨η₀, hη₀⟩ ?_
  rw [trajHitTime_def, le_sInf_iff]
  rintro τ ⟨t, ht, _, hfeas, _⟩
  exact absurd (by simpa only [wteTraj_self] using hfeas 0 (left_mem_Icc.mpr ht)) hy

end MinTimeReachability

end Papers.arxiv_2510_11396
