module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Kelly Chen, Sören Dittmer, Kinga
   Bernatowicz, Josep Arús-Pous, Kamen Bliznashki, John Aston, James H. F. Rudd, Carola-Bibiane
   Schönlieb, James Jones, Michael Roberts, "SurvSurf: a partially monotonic neural network for
   first-hitting time prediction of intermittently observed discrete and continuous sequential
   events", arXiv:2504.04997, https://arxiv.org/abs/2504.04997v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yichen Kelly Chen, Sören Dittmer,
Kinga Bernatowicz, Josep Arús-Pous, Kamen Bliznashki, John Aston, James H.F. Rudd,
Carola-Bibiane Schönlieb, James Jones, Michael Roberts, "SurvSurf: a partially monotonic neural
network for first-hitting time prediction of intermittently observed discrete and continuous
sequential events", arXiv:2504.04997 (v1), https://arxiv.org/abs/2504.04997v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2504_04997/README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.BrierScore
public import PaperLib.Statistics.Survival.KaplanMeier.Basic
public import PaperLib.Statistics.Survival.ProductIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implied-Truth-Imputed IPCW Brier Score, Integrated Brier Score, and Simulated MSE

This module formalizes the model evaluation metrics from Sections 3.3 and 4.1–4.2 of
`arXiv:2504.04997v1` under standard Lean axioms:

1. **Predicted survival and censoring indicator**:
   $\hat{S}_{\mathrm{event}=g}(t, x) = 1 - \widehat{\mathrm{CIF}}(t, g, x)$ and
   $\varsigma_i = \mathbb{I}(T_i \le C_i)$, together with monotonicity and range properties.
2. **Intermittent-observation implied truths**:
   An explicit intermittent monitoring trajectory `IntermittentObs G` records finite pairs
   `(monitoringTime, maxGradeObservedByTime)` up to the whole-trajectory censoring time $C_i$.
   From the observed records alone, `ImpliedNotOccurred` and `ImpliedOccurred` formalize the two
   implied truths of Section 3.3, prove soundness with respect to any consistent sequential
   hitting-time process `T : G → ℝ`, establish the exact open uncertainty interval
   $(t_{\mathrm{early}}, t_{\mathrm{late}})$ for an unobserved intermediate event, characterize
   right-censoring certainty as $t \le C_i$, and provide a concrete non-vacuity witness.
3. **Implied-truth-imputed IPCW Brier score, IBS, Kaplan–Meier bridge, and MSE**:
   Pointwise and cohort-level $\mathrm{BS}^{\mathrm{ipcw}}_{\mathrm{iti}}(t)$ and
   $\mathrm{IBS}^{\mathrm{ipcw}}_{\mathrm{iti}}$ (Equations 5–6), exact agreement with the true
   IPCW Brier contribution on observably certain subjects, non-negativity when instantiated with
   the canonical Kaplan–Meier censoring survival estimators `ProbabilityTheory.censorKaplanMeier`
   and `ProbabilityTheory.kaplanMeier`, equivalence of the unweighted score `brierScoreIti` with
   the canonical `Statistics.brierScore` (yielding the $[0, 1]$ bound), and simulated-data
   cumulative incidence $\mathrm{MSE}$.
-/

public section

namespace Papers.arxiv_2504_04997

/-! ### Section 1: Predicted Survival Probability and Censoring Indicator -/

section PredictedSurvivalAndCensoring

variable {X : Type*}

/-- Predicted survival probability
$\hat{S}_{\mathrm{event}=g}(t, x) = 1 - \widehat{\mathrm{CIF}}_{\mathrm{event}=g}(t, x)$
for event grade `g` at evaluation time `t` and subject covariates `x`. -/
def predictedSurvival (cifHat : ℝ → ℝ → X → ℝ) (t g : ℝ) (x : X) : ℝ :=
  1 - cifHat t g x

/-- Definitional unfolding of `predictedSurvival`. -/
@[simp, grind =]
theorem predictedSurvival_def (cifHat : ℝ → ℝ → X → ℝ) (t g : ℝ) (x : X) :
    predictedSurvival cifHat t g x = 1 - cifHat t g x := by
  rfl

/-- The predicted survival probability and predicted cumulative incidence sum to `1`. -/
theorem predictedSurvival_add_cifHat (cifHat : ℝ → ℝ → X → ℝ) (t g : ℝ) (x : X) :
    predictedSurvival cifHat t g x + cifHat t g x = 1 :=
  sub_add_cancel 1 (cifHat t g x)

/-- If the predicted cumulative incidence function `cifHat · g x` is non-decreasing in time `t`,
then `predictedSurvival cifHat · g x` is antitone (non-increasing) in time `t`. -/
theorem predictedSurvival_anti_time {cifHat : ℝ → ℝ → X → ℝ} {t₁ t₂ g : ℝ} {x : X}
    (hmono : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ ≤ s₂ → cifHat s₁ g x ≤ cifHat s₂ g x) (ht : t₁ ≤ t₂) :
    predictedSurvival cifHat t₂ g x ≤ predictedSurvival cifHat t₁ g x :=
  sub_le_sub_left (hmono ht) 1

/-- If the predicted cumulative incidence function `cifHat t · x` is antitone in event grade `g`,
then `predictedSurvival cifHat t · x` is non-decreasing in event grade `g`. -/
theorem predictedSurvival_mono_grade {cifHat : ℝ → ℝ → X → ℝ} {t g₁ g₂ : ℝ} {x : X}
    (hanti : ∀ ⦃k₁ k₂ : ℝ⦄, k₁ ≤ k₂ → cifHat t k₂ x ≤ cifHat t k₁ x) (hg : g₁ ≤ g₂) :
    predictedSurvival cifHat t g₁ x ≤ predictedSurvival cifHat t g₂ x :=
  sub_le_sub_left (hanti hg) 1

/-- If $\widehat{\mathrm{CIF}}(t, g, x) \in [0, 1]$, then $\hat{S}(t, g, x) \in [0, 1]$. -/
theorem predictedSurvival_mem_Icc {cifHat : ℝ → ℝ → X → ℝ} {t g : ℝ} {x : X}
    (h : cifHat t g x ∈ Set.Icc (0 : ℝ) 1) :
    predictedSurvival cifHat t g x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [predictedSurvival_def, Set.mem_Icc]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Proposition stating that a subject's first hitting time `Ti` precedes or coincides with the
whole-trajectory last observation (censoring) time `Ci`. -/
def isUncensoredHittingTime (Ti Ci : ℝ) : Prop :=
  Ti ≤ Ci

/-- Characterization of `isUncensoredHittingTime`. -/
@[simp, grind =]
theorem isUncensoredHittingTime_iff (Ti Ci : ℝ) :
    isUncensoredHittingTime Ti Ci ↔ Ti ≤ Ci := by
  rfl

/-- Scalar whole-trajectory censoring indicator $\varsigma_i = \mathbb{I}(T_i \le C_i)$, where
$T_i$ is the event first hitting time and $C_i$ is the last observation time. -/
noncomputable def censoringIndicator (Ti Ci : ℝ) : ℝ :=
  if Ti ≤ Ci then 1 else 0

/-- Definitional unfolding of `censoringIndicator`. -/
@[simp, grind =]
theorem censoringIndicator_def (Ti Ci : ℝ) :
    censoringIndicator Ti Ci = if Ti ≤ Ci then 1 else 0 := by
  rfl

/-- When $T_i \le C_i$, the censoring indicator $\varsigma_i$ equals `1`. -/
theorem censoringIndicator_of_le {Ti Ci : ℝ} (h : Ti ≤ Ci) :
    censoringIndicator Ti Ci = 1 := by
  simp [censoringIndicator_def, h]

/-- When $C_i < T_i$, the censoring indicator $\varsigma_i$ equals `0`. -/
theorem censoringIndicator_of_gt {Ti Ci : ℝ} (h : Ci < Ti) :
    censoringIndicator Ti Ci = 0 := by
  simp [censoringIndicator_def, not_le.mpr h]

/-- The censoring indicator $\varsigma_i$ is always non-negative. -/
theorem censoringIndicator_nonneg (Ti Ci : ℝ) :
    0 ≤ censoringIndicator Ti Ci := by
  rw [censoringIndicator_def]
  split_ifs <;> norm_num

end PredictedSurvivalAndCensoring

/-! ### Section 2: Intermittent-Observation Implied Truths -/

section IntermittentObservationImpliedTruths

variable {G Ω : Type*}

/-- An intermittent observation trajectory for sequential events ordered by grade type `G`.
Each record `(tObs, gMax) ∈ records` states that at monitoring time `tObs`, the most severe
event grade observed up to `tObs` (inclusive) is `gMax`; `censorTime` is the whole-trajectory
last observation (censoring) time $C_i$. -/
@[ext]
structure IntermittentObs (G : Type*) where
  /-- Finite set of `(monitoringTime, maxGradeObservedByTime)` observation records. -/
  records : Finset (ℝ × G)
  /-- Whole-trajectory last observation (censoring) time $C_i$. -/
  censorTime : ℝ

/-- Consistency of an intermittent observation record `obs` with a true sequential first-hitting
time function `T : G → ℝ`: every monitoring time occurs at or before `obs.censorTime`, every
grade `k ≤ r.2` has already been hit by `r.1`, and every grade `r.2 < k` has not yet been hit
at `r.1`. -/
def IntermittentObs.ConsistentWith [Preorder G] (obs : IntermittentObs G) (T : G → ℝ) : Prop :=
  (∀ r ∈ obs.records, r.1 ≤ obs.censorTime) ∧
    (∀ r ∈ obs.records, ∀ k : G, k ≤ r.2 → T k ≤ r.1) ∧
    (∀ r ∈ obs.records, ∀ k : G, r.2 < k → r.1 < T k)

/-- Definitional characterization of `IntermittentObs.ConsistentWith`. -/
theorem IntermittentObs.consistentWith_iff [Preorder G] (obs : IntermittentObs G) (T : G → ℝ) :
    obs.ConsistentWith T ↔
      (∀ r ∈ obs.records, r.1 ≤ obs.censorTime) ∧
        (∀ r ∈ obs.records, ∀ k : G, k ≤ r.2 → T k ≤ r.1) ∧
        (∀ r ∈ obs.records, ∀ k : G, r.2 < k → r.1 < T k) := by
  rfl

/-- Observable Implied Truth 1 (Section 3.3): event grade `k` is implied not to have occurred by
time `t` if there is a monitoring record `(tObs, gMax) ∈ obs.records` at time `tObs ≥ t` with
most severe observed grade `gMax < k`. -/
def ImpliedNotOccurred [Preorder G] (obs : IntermittentObs G) (k : G) (t : ℝ) : Prop :=
  ∃ r ∈ obs.records, t ≤ r.1 ∧ r.2 < k

/-- Definitional characterization of `ImpliedNotOccurred`. -/
theorem impliedNotOccurred_iff [Preorder G] (obs : IntermittentObs G) (k : G) (t : ℝ) :
    ImpliedNotOccurred obs k t ↔ ∃ r ∈ obs.records, t ≤ r.1 ∧ r.2 < k := by
  rfl

/-- Observable Implied Truth 2 (Section 3.3): event grade `k` is implied to have occurred by
time `t` (and hence before censoring) if there is a monitoring record `(tObs, gMax) ∈ obs.records`
at time `tObs ≤ t` with observed grade `gMax ≥ k`. -/
def ImpliedOccurred [Preorder G] (obs : IntermittentObs G) (k : G) (t : ℝ) : Prop :=
  ∃ r ∈ obs.records, r.1 ≤ t ∧ k ≤ r.2

/-- Definitional characterization of `ImpliedOccurred`. -/
theorem impliedOccurred_iff [Preorder G] (obs : IntermittentObs G) (k : G) (t : ℝ) :
    ImpliedOccurred obs k t ↔ ∃ r ∈ obs.records, r.1 ≤ t ∧ k ≤ r.2 := by
  rfl

/-- Observable certainty predicate for event grade `k` at evaluation time `t`: the intermittent
observation record `obs` implies either that event `k` has occurred by `t` or that event `k` has
not occurred by `t`. -/
def IsObservablyCertain [Preorder G] (obs : IntermittentObs G) (k : G) (t : ℝ) : Prop :=
  ImpliedOccurred obs k t ∨ ImpliedNotOccurred obs k t

/-- Definitional characterization of `IsObservablyCertain`. -/
theorem isObservablyCertain_iff [Preorder G] (obs : IntermittentObs G) (k : G) (t : ℝ) :
    IsObservablyCertain obs k t ↔ ImpliedOccurred obs k t ∨ ImpliedNotOccurred obs k t := by
  rfl

/-- `ImpliedNotOccurred` propagates upward to more severe event grades `k' ≥ k`. -/
theorem impliedNotOccurred_mono_grade [Preorder G] {obs : IntermittentObs G} {k k' : G} {t : ℝ}
    (hk : k ≤ k') (h : ImpliedNotOccurred obs k t) :
    ImpliedNotOccurred obs k' t := by
  rcases h with ⟨r, hr, ht, hlt⟩
  exact ⟨r, hr, ht, lt_of_lt_of_le hlt hk⟩

/-- `ImpliedNotOccurred` propagates backward to earlier evaluation times `t₁ ≤ t₂`. -/
theorem impliedNotOccurred_anti_time [Preorder G] {obs : IntermittentObs G} {k : G} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (h : ImpliedNotOccurred obs k t₂) :
    ImpliedNotOccurred obs k t₁ := by
  rcases h with ⟨r, hr, hle, hlt⟩
  exact ⟨r, hr, le_trans ht hle, hlt⟩

/-- `ImpliedOccurred` propagates downward to less severe event grades `k₁ ≤ k₂`. -/
theorem impliedOccurred_anti_grade [Preorder G] {obs : IntermittentObs G} {k₁ k₂ : G} {t : ℝ}
    (hk : k₁ ≤ k₂) (h : ImpliedOccurred obs k₂ t) :
    ImpliedOccurred obs k₁ t := by
  rcases h with ⟨r, hr, hle, hkg⟩
  exact ⟨r, hr, hle, le_trans hk hkg⟩

/-- `ImpliedOccurred` propagates forward to later evaluation times `t₁ ≤ t₂`. -/
theorem impliedOccurred_mono_time [Preorder G] {obs : IntermittentObs G} {k : G} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (h : ImpliedOccurred obs k t₁) :
    ImpliedOccurred obs k t₂ := by
  rcases h with ⟨r, hr, hle, hkg⟩
  exact ⟨r, hr, le_trans hle ht, hkg⟩

/-- Soundness of Implied Truth 1: if `obs` is consistent with true hitting times `T`, then
`ImpliedNotOccurred obs k t` implies `t < T k`. -/
theorem impliedNotOccurred_sound [Preorder G] {obs : IntermittentObs G} {T : G → ℝ}
    (hcon : obs.ConsistentWith T) {k : G} {t : ℝ} (h : ImpliedNotOccurred obs k t) :
    t < T k := by
  rcases h with ⟨r, hr, ht, hlt⟩
  exact lt_of_le_of_lt ht (hcon.2.2 r hr k hlt)

/-- Sequential-event form of Implied Truth 1: if event grade `k` has not occurred by monitoring
time `tObs ≥ t`, then every later event grade `k' ≥ k` in the sequence has not occurred by `t`. -/
theorem impliedTruth_not_occurred_of_later_grade [Preorder G] {T : G → Ω → ℝ}
    (hT : ∀ ⦃g₁ g₂ : G⦄, g₁ ≤ g₂ → ∀ ω, T g₁ ω ≤ T g₂ ω) {ω : Ω} {t tObs : ℝ} {k k' : G}
    (ht : t ≤ tObs) (hnot : tObs < T k ω) (hk : k ≤ k') :
    t < T k' ω :=
  lt_of_le_of_lt ht (lt_of_lt_of_le hnot (hT hk ω))

/-- Soundness of Implied Truth 2: if `obs` is consistent with true hitting times `T`, then
`ImpliedOccurred obs k t` implies both `T k ≤ t` and uncensored occurrence
`T k ≤ obs.censorTime`. -/
theorem impliedOccurred_sound [Preorder G] {obs : IntermittentObs G} {T : G → ℝ}
    (hcon : obs.ConsistentWith T) {k : G} {t : ℝ} (h : ImpliedOccurred obs k t) :
    T k ≤ t ∧ T k ≤ obs.censorTime := by
  rcases h with ⟨r, hr, ht, hkg⟩
  have hTk : T k ≤ r.1 := hcon.2.1 r hr k hkg
  exact ⟨le_trans hTk ht, le_trans hTk (hcon.1 r hr)⟩

/-- Sequential-event form of Implied Truth 2: if a more severe event `gObs ≥ k` has occurred by
monitoring time `tObs ≤ t` within follow-up `tObs ≤ C ω`, then the earlier or intermediate event
`k` has occurred by `t` and before censoring `C ω`. -/
theorem impliedTruth_occurred_of_more_severe_observed [Preorder G] {T : G → Ω → ℝ}
    (hT : ∀ ⦃g₁ g₂ : G⦄, g₁ ≤ g₂ → ∀ ω, T g₁ ω ≤ T g₂ ω) {C : Ω → ℝ} {ω : Ω} {t tObs : ℝ}
    {k gObs : G} (hk : k ≤ gObs) (hHit : T gObs ω ≤ tObs) (ht : tObs ≤ t) (hC : tObs ≤ C ω) :
    T k ω ≤ t ∧ T k ω ≤ C ω :=
  ⟨le_trans (hT hk ω) (le_trans hHit ht), le_trans (hT hk ω) (le_trans hHit hC)⟩

/-- Under a consistent observation trajectory, `ImpliedOccurred` and `ImpliedNotOccurred` are
mutually exclusive. -/
theorem not_impliedOccurred_and_impliedNotOccurred [Preorder G] {obs : IntermittentObs G}
    {T : G → ℝ} (hcon : obs.ConsistentWith T) {k : G} {t : ℝ} :
    ¬ (ImpliedOccurred obs k t ∧ ImpliedNotOccurred obs k t) := by
  rintro ⟨hOcc, hNot⟩
  have hle : T k ≤ t := (impliedOccurred_sound hcon hOcc).1
  have hlt : t < T k := impliedNotOccurred_sound hcon hNot
  exact not_lt_of_ge hle hlt

/-- Exact uncertainty interval for a missing intermediate event (Section 3.3): if
`(tEarly, gEarly)` is the latest monitoring record with observed grade strictly below `k` and
`(tLate, gLate)` is the earliest monitoring record with observed grade at least `k`, then
evaluation time `t` lacks observable certainty for event `k` if and only if
`t ∈ Set.Ioo tEarly tLate`. -/
theorem missingIntermediateEvent_not_certain_iff_mem_Ioo [Preorder G] {obs : IntermittentObs G}
    {k gEarly gLate : G} {tEarly tLate : ℝ}
    (hEarlyMem : (tEarly, gEarly) ∈ obs.records) (hEarlyGrade : gEarly < k)
    (hEarlyMax : ∀ r ∈ obs.records, r.2 < k → r.1 ≤ tEarly)
    (hLateMem : (tLate, gLate) ∈ obs.records) (hLateGrade : k ≤ gLate)
    (hLateMin : ∀ r ∈ obs.records, k ≤ r.2 → tLate ≤ r.1) (t : ℝ) :
    ¬ IsObservablyCertain obs k t ↔ t ∈ Set.Ioo tEarly tLate := by
  constructor
  · intro hUncert
    rw [isObservablyCertain_iff, not_or] at hUncert
    refine ⟨?_, ?_⟩
    · by_contra hle
      exact hUncert.2 ⟨(tEarly, gEarly), hEarlyMem, not_lt.mp hle, hEarlyGrade⟩
    · by_contra hle
      exact hUncert.1 ⟨(tLate, gLate), hLateMem, not_lt.mp hle, hLateGrade⟩
  · rintro ⟨hgtEarly, hltLate⟩ (⟨r, hr, hrt, hkr⟩ | ⟨r, hr, htr, hrk⟩)
    · have hLateLe : tLate ≤ r.1 := hLateMin r hr hkr
      linarith
    · have hEarlyGe : r.1 ≤ tEarly := hEarlyMax r hr hrk
      linarith

/-- At every evaluation time `t ≤ tEarly` up to an earlier-order observation `(tEarly, gEarly)`
with `gEarly < k`, event `k` is implied not to have occurred and is observably certain. -/
theorem missingIntermediateEvent_certain_of_le_early [Preorder G] {obs : IntermittentObs G}
    {k gEarly : G} {tEarly : ℝ} (hEarlyMem : (tEarly, gEarly) ∈ obs.records)
    (hEarlyGrade : gEarly < k) :
    ∀ t ≤ tEarly, ImpliedNotOccurred obs k t ∧ IsObservablyCertain obs k t := by
  intro t ht
  have hNot : ImpliedNotOccurred obs k t := ⟨(tEarly, gEarly), hEarlyMem, ht, hEarlyGrade⟩
  exact ⟨hNot, Or.inr hNot⟩

/-- At every evaluation time `t ≥ tLate` from a later-order observation `(tLate, gLate)` with
`k ≤ gLate` onward, event `k` is implied to have occurred and is observably certain. -/
theorem missingIntermediateEvent_certain_of_ge_late [Preorder G] {obs : IntermittentObs G}
    {k gLate : G} {tLate : ℝ} (hLateMem : (tLate, gLate) ∈ obs.records)
    (hLateGrade : k ≤ gLate) :
    ∀ t ≥ tLate, ImpliedOccurred obs k t ∧ IsObservablyCertain obs k t := by
  intro t ht
  have hOcc : ImpliedOccurred obs k t := ⟨(tLate, gLate), hLateMem, ht, hLateGrade⟩
  exact ⟨hOcc, Or.inl hOcc⟩

/-- Right-censoring certainty characterization: if every observation record lies at or before
`obs.censorTime` with grade strictly below `k`, and a final observation occurs at
`obs.censorTime`, then event `k` is observably certain at time `t` if and only if
`t ≤ obs.censorTime`. -/
theorem isObservablyCertain_iff_le_censorTime_of_never_reached [Preorder G]
    {obs : IntermittentObs G} {k gLast : G}
    (hBeforeCensor : ∀ r ∈ obs.records, r.1 ≤ obs.censorTime)
    (hNeverReached : ∀ r ∈ obs.records, r.2 < k)
    (hLastMem : (obs.censorTime, gLast) ∈ obs.records) (t : ℝ) :
    IsObservablyCertain obs k t ↔ t ≤ obs.censorTime := by
  constructor
  · rintro (⟨r, hr, _, hkr⟩ | ⟨r, hr, htr, _⟩)
    · exact absurd (hNeverReached r hr) (not_lt_of_ge hkr)
    · exact le_trans htr (hBeforeCensor r hr)
  · intro ht
    exact Or.inr ⟨(obs.censorTime, gLast), hLastMem, ht, hNeverReached _ hLastMem⟩

/-- Concrete non-vacuity witness for missing-intermediate-event uncertainty: an intermittent
trajectory with records `{(1, 0), (2, 1), (5, 3)}` and censoring time `5` is consistent with a
monotone hitting-time sequence `T` (`T 0 = 0`, `T 1 = 2`, `T 2 = 3.5`, `T 3 = 5`, `T (n+4) = 6`),
and its exact uncertainty region for the unobserved intermediate event grade `2` is the open
interval `(2, 5)`. -/
theorem exists_missingIntermediateEvent_uncertainty_witness :
    ∃ (obs : IntermittentObs ℕ) (T : ℕ → ℝ),
      Monotone T ∧
        obs.ConsistentWith T ∧
        (∀ t : ℝ, ¬ IsObservablyCertain obs 2 t ↔ t ∈ Set.Ioo (2 : ℝ) 5) ∧
        ImpliedNotOccurred obs 2 2 ∧
        ImpliedOccurred obs 2 5 ∧
        ¬ IsObservablyCertain obs 2 (3.5 : ℝ) := by
  let obs : IntermittentObs ℕ :=
    ⟨{((1 : ℝ), (0 : ℕ)), ((2 : ℝ), (1 : ℕ)), ((5 : ℝ), (3 : ℕ))}, (5 : ℝ)⟩
  let T : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | 1 => 2
    | 2 => 3.5
    | 3 => 5
    | _ + 4 => 6
  have hMono : Monotone T := monotone_nat_of_le_succ fun n ↦ by
    match n with
    | 0 | 1 | 2 | 3 | _ + 4 => norm_num [T]
  have hCon : obs.ConsistentWith T := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      simp only [obs, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num
    · intro r hr k hk
      simp only [obs, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;>
        (rcases k with _ | _ | _ | _ | k <;> dsimp only [T] at hk ⊢ <;> first | omega | norm_num)
    · intro r hr k hk
      simp only [obs, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;>
        (rcases k with _ | _ | _ | _ | k <;> dsimp only [T] at hk ⊢ <;> first | omega | norm_num)
  have hEarlyMem : ((2 : ℝ), (1 : ℕ)) ∈ obs.records := by simp [obs]
  have hLateMem : ((5 : ℝ), (3 : ℕ)) ∈ obs.records := by simp [obs]
  have hIoo : ∀ t : ℝ, ¬ IsObservablyCertain obs 2 t ↔ t ∈ Set.Ioo (2 : ℝ) 5 := by
    intro t
    refine missingIntermediateEvent_not_certain_iff_mem_Ioo hEarlyMem (by norm_num) ?_
      hLateMem (by norm_num) ?_ t
    · intro r hr hrk
      simp only [obs, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only at hrk ⊢ <;> first | omega | norm_num
    · intro r hr hkr
      simp only [obs, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only at hkr ⊢ <;> first | omega | norm_num
  have hNot2 : ImpliedNotOccurred obs 2 2 :=
    (missingIntermediateEvent_certain_of_le_early hEarlyMem (by norm_num) 2 le_rfl).1
  have hOcc5 : ImpliedOccurred obs 2 5 :=
    (missingIntermediateEvent_certain_of_ge_late hLateMem (by norm_num) 5 le_rfl).1
  have hUncertMid : ¬ IsObservablyCertain obs 2 (3.5 : ℝ) :=
    (hIoo (3.5 : ℝ)).mpr ⟨by norm_num, by norm_num⟩
  exact ⟨obs, T, hMono, hCon, hIoo, hNot2, hOcc5, hUncertMid⟩

end IntermittentObservationImpliedTruths

/-! ### Section 3: Implied-Truth-Imputed IPCW Brier Score, IBS, Kaplan–Meier Bridge, and MSE -/

section ImpliedTruthImputedBrierScore

variable {X G ι : Type*}

/-- Per-subject IPCW Brier loss contribution at evaluation time `t` (Section 3.3, Equation 6):
$$\frac{(0 - \hat{S}(t, x_i))^2 \cdot \mathbb{I}_{T_i \le t, \varsigma_i = 1}}{\hat{G}(T_i)} +
  \frac{(1 - \hat{S}(t, x_i))^2 \cdot \mathbb{I}_{T_i > t}}{\hat{G}(t)}.$$ -/
noncomputable def subjectBrierIPCW (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ) (Ti Ci : ℝ) (x : X)
    (t : ℝ) : ℝ :=
  (if Ti ≤ t ∧ Ti ≤ Ci then (0 - sHat t x) ^ 2 / gHat Ti else 0) +
    (if t < Ti then (1 - sHat t x) ^ 2 / gHat t else 0)

/-- Definitional unfolding of `subjectBrierIPCW`. -/
theorem subjectBrierIPCW_def (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ) (Ti Ci : ℝ) (x : X) (t : ℝ) :
    subjectBrierIPCW sHat gHat Ti Ci x t =
      (if Ti ≤ t ∧ Ti ≤ Ci then (0 - sHat t x) ^ 2 / gHat Ti else 0) +
        (if t < Ti then (1 - sHat t x) ^ 2 / gHat t else 0) := by
  rfl

/-- When the event occurred by `t` prior to censoring ($T_i \le t \wedge T_i \le C_i$),
`subjectBrierIPCW` reduces to $(0 - \hat{S}(t, x))^2 / \hat{G}(T_i)$. -/
theorem subjectBrierIPCW_of_occurred (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ) {Ti Ci : ℝ} (x : X)
    {t : ℝ} (hHit : Ti ≤ t) (hUncens : Ti ≤ Ci) :
    subjectBrierIPCW sHat gHat Ti Ci x t = (0 - sHat t x) ^ 2 / gHat Ti := by
  have hnotlt : ¬ (t < Ti) := not_lt_of_ge hHit
  simp [subjectBrierIPCW_def, hHit, hUncens, hnotlt]

/-- When the event has not occurred by `t` ($t < T_i$), `subjectBrierIPCW` reduces to
$(1 - \hat{S}(t, x))^2 / \hat{G}(t)$. -/
theorem subjectBrierIPCW_of_not_occurred (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ) {Ti : ℝ} (Ci : ℝ)
    (x : X) {t : ℝ} (hNotHit : t < Ti) :
    subjectBrierIPCW sHat gHat Ti Ci x t = (1 - sHat t x) ^ 2 / gHat t := by
  have hnotle : ¬ (Ti ≤ t) := not_le_of_gt hNotHit
  simp [subjectBrierIPCW_def, hNotHit, hnotle]

/-- `subjectBrierIPCW` is non-negative whenever the censoring survival weights $\hat{G}(T_i)$ and
$\hat{G}(t)$ are non-negative. -/
theorem subjectBrierIPCW_nonneg (sHat : ℝ → X → ℝ) {gHat : ℝ → ℝ} {Ti Ci : ℝ} (x : X) {t : ℝ}
    (hGTi : 0 ≤ gHat Ti) (hGt : 0 ≤ gHat t) :
    0 ≤ subjectBrierIPCW sHat gHat Ti Ci x t := by
  rw [subjectBrierIPCW_def]
  apply add_nonneg
  · split_ifs
    · exact div_nonneg (sq_nonneg _) hGTi
    · exact le_rfl
  · split_ifs
    · exact div_nonneg (sq_nonneg _) hGt
    · exact le_rfl

/-- If the predicted survival probability matches the true binary survival status at time `t`, then
`subjectBrierIPCW` vanishes. -/
theorem subjectBrierIPCW_eq_zero_of_perfect (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ) (Ti Ci : ℝ)
    (x : X) (t : ℝ) (h0 : Ti ≤ t ∧ Ti ≤ Ci → sHat t x = 0) (h1 : t < Ti → sHat t x = 1) :
    subjectBrierIPCW sHat gHat Ti Ci x t = 0 := by
  rw [subjectBrierIPCW_def]
  have hfirst : (if Ti ≤ t ∧ Ti ≤ Ci then (0 - sHat t x) ^ 2 / gHat Ti else 0) = 0 := by
    split_ifs with h
    · simp [h0 h]
    · rfl
  have hsecond : (if t < Ti then (1 - sHat t x) ^ 2 / gHat t else 0) = 0 := by
    split_ifs with h
    · simp [h1 h]
    · rfl
  rw [hfirst, hsecond, add_zero]

/-- Observational per-subject IPCW Brier contribution computed from an intermittent observation
trajectory `obs` via the observable implied-truth indicators `ImpliedOccurred` and
`ImpliedNotOccurred`. -/
noncomputable def subjectBrierIPCWObs [Preorder G] (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ)
    (obs : IntermittentObs G) (k : G) (Ti : ℝ) (x : X) (t : ℝ) : ℝ := by
  classical
  exact (if ImpliedOccurred obs k t then (0 - sHat t x) ^ 2 / gHat Ti else 0) +
    (if ImpliedNotOccurred obs k t then (1 - sHat t x) ^ 2 / gHat t else 0)

/-- Definitional unfolding of `subjectBrierIPCWObs`. -/
theorem subjectBrierIPCWObs_def [Preorder G] (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ)
    (obs : IntermittentObs G) (k : G) (Ti : ℝ) (x : X) (t : ℝ)
    [Decidable (ImpliedOccurred obs k t)] [Decidable (ImpliedNotOccurred obs k t)] :
    subjectBrierIPCWObs sHat gHat obs k Ti x t =
      (if ImpliedOccurred obs k t then (0 - sHat t x) ^ 2 / gHat Ti else 0) +
        (if ImpliedNotOccurred obs k t then (1 - sHat t x) ^ 2 / gHat t else 0) := by
  unfold subjectBrierIPCWObs
  congr 1 <;> (split_ifs <;> rfl)

/-- Under consistency with `T`, if `ImpliedOccurred obs k t` holds, then `subjectBrierIPCWObs`
reduces to `(0 - sHat t x) ^ 2 / gHat Ti`. -/
theorem subjectBrierIPCWObs_of_impliedOccurred [Preorder G] (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ)
    {obs : IntermittentObs G} {T : G → ℝ} (hcon : obs.ConsistentWith T) {k : G} (Ti : ℝ)
    (x : X) {t : ℝ} (hOcc : ImpliedOccurred obs k t) :
    subjectBrierIPCWObs sHat gHat obs k Ti x t = (0 - sHat t x) ^ 2 / gHat Ti := by
  classical
  have hNot : ¬ ImpliedNotOccurred obs k t := fun hn ↦
    not_impliedOccurred_and_impliedNotOccurred hcon ⟨hOcc, hn⟩
  simp [subjectBrierIPCWObs_def, hOcc, hNot]

/-- Under consistency with `T`, if `ImpliedNotOccurred obs k t` holds, then `subjectBrierIPCWObs`
reduces to `(1 - sHat t x) ^ 2 / gHat t`. -/
theorem subjectBrierIPCWObs_of_impliedNotOccurred [Preorder G] (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ)
    {obs : IntermittentObs G} {T : G → ℝ} (hcon : obs.ConsistentWith T) {k : G} (Ti : ℝ)
    (x : X) {t : ℝ} (hNot : ImpliedNotOccurred obs k t) :
    subjectBrierIPCWObs sHat gHat obs k Ti x t = (1 - sHat t x) ^ 2 / gHat t := by
  classical
  have hOcc : ¬ ImpliedOccurred obs k t := fun ho ↦
    not_impliedOccurred_and_impliedNotOccurred hcon ⟨ho, hNot⟩
  simp [subjectBrierIPCWObs_def, hOcc, hNot]

/-- On any observably certain time `t` under a consistent trajectory `obs`, the observational
IPCW Brier contribution `subjectBrierIPCWObs` agrees identically with the true hitting-time IPCW
Brier contribution `subjectBrierIPCW`. -/
theorem subjectBrierIPCWObs_eq_subjectBrierIPCW_of_certain [Preorder G] (sHat : ℝ → X → ℝ)
    (gHat : ℝ → ℝ) {obs : IntermittentObs G} {T : G → ℝ} (hcon : obs.ConsistentWith T) {k : G}
    (x : X) {t : ℝ} (hcert : IsObservablyCertain obs k t) :
    subjectBrierIPCWObs sHat gHat obs k (T k) x t =
      subjectBrierIPCW sHat gHat (T k) obs.censorTime x t := by
  rcases hcert with hOcc | hNot
  · have hSound := impliedOccurred_sound hcon hOcc
    rw [subjectBrierIPCWObs_of_impliedOccurred sHat gHat hcon (T k) x hOcc,
      subjectBrierIPCW_of_occurred sHat gHat x hSound.1 hSound.2]
  · have hSound := impliedNotOccurred_sound hcon hNot
    rw [subjectBrierIPCWObs_of_impliedNotOccurred sHat gHat hcon (T k) x hNot,
      subjectBrierIPCW_of_not_occurred sHat gHat obs.censorTime x hSound]

/-- When a subject lacks observable certainty at time `t`, both implied-truth indicator terms
vanish and `subjectBrierIPCWObs` equals `0`. -/
theorem subjectBrierIPCWObs_of_not_certain [Preorder G] (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ)
    {obs : IntermittentObs G} {k : G} (Ti : ℝ) (x : X) {t : ℝ}
    (hUncert : ¬ IsObservablyCertain obs k t) :
    subjectBrierIPCWObs sHat gHat obs k Ti x t = 0 := by
  classical
  rw [isObservablyCertain_iff, not_or] at hUncert
  simp [subjectBrierIPCWObs_def, hUncert.1, hUncert.2]

/-- The observational per-subject IPCW Brier contribution is non-negative whenever the censoring
survival estimates $\hat{G}(T_i)$ and $\hat{G}(t)$ are non-negative. -/
theorem subjectBrierIPCWObs_nonneg [Preorder G] (sHat : ℝ → X → ℝ) {gHat : ℝ → ℝ}
    (obs : IntermittentObs G) (k : G) {Ti : ℝ} (x : X) {t : ℝ}
    (hGTi : 0 ≤ gHat Ti) (hGt : 0 ≤ gHat t) :
    0 ≤ subjectBrierIPCWObs sHat gHat obs k Ti x t := by
  classical
  rw [subjectBrierIPCWObs_def]
  apply add_nonneg
  · split_ifs
    · exact div_nonneg (sq_nonneg _) hGTi
    · exact le_rfl
  · split_ifs
    · exact div_nonneg (sq_nonneg _) hGt
    · exact le_rfl

/-- The subset of subjects in `cohort` whose status for event grade `k` at evaluation time `t`
is observably certain from their intermittent observation records. -/
noncomputable def certainObsSubjects [Preorder G] (cohort : Finset ι)
    (obs : ι → IntermittentObs G) (k : G) (t : ℝ) : Finset ι := by
  classical
  exact cohort.filter (fun i ↦ IsObservablyCertain (obs i) k t)

/-- Definitional unfolding of `certainObsSubjects`. -/
theorem certainObsSubjects_def [Preorder G] (cohort : Finset ι)
    (obs : ι → IntermittentObs G) (k : G) (t : ℝ)
    [DecidablePred (fun i ↦ IsObservablyCertain (obs i) k t)] :
    certainObsSubjects cohort obs k t =
      cohort.filter (fun i ↦ IsObservablyCertain (obs i) k t) := by
  classical
  ext i
  simp [certainObsSubjects]

/-- Membership characterization for `certainObsSubjects`. -/
@[simp, grind =]
theorem mem_certainObsSubjects_iff [Preorder G] {cohort : Finset ι}
    {obs : ι → IntermittentObs G} {k : G} {t : ℝ} {i : ι} :
    i ∈ certainObsSubjects cohort obs k t ↔ i ∈ cohort ∧ IsObservablyCertain (obs i) k t := by
  classical
  rw [certainObsSubjects_def, Finset.mem_filter]

/-- The count $N_{\mathrm{certain}}(t)$ of observably certain subjects in `cohort` for event
grade `k` at evaluation time `t`. -/
noncomputable def numCertainObsSubjects [Preorder G] (cohort : Finset ι)
    (obs : ι → IntermittentObs G) (k : G) (t : ℝ) : ℕ :=
  (certainObsSubjects cohort obs k t).card

/-- Definitional unfolding of `numCertainObsSubjects`. -/
theorem numCertainObsSubjects_def [Preorder G] (cohort : Finset ι)
    (obs : ι → IntermittentObs G) (k : G) (t : ℝ) :
    numCertainObsSubjects cohort obs k t = (certainObsSubjects cohort obs k t).card := by
  rfl

/-- Summing `subjectBrierIPCWObs` over `certainObsSubjects` coincides with summing over the entire
`cohort`, since uncertain subjects contribute `0`. -/
theorem sum_certainObsSubjects_eq_sum_cohort [Preorder G] (cohort : Finset ι)
    (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ) (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ)
    (x : ι → X) (t : ℝ) :
    ∑ i ∈ certainObsSubjects cohort obs k t,
        subjectBrierIPCWObs sHat gHat (obs i) k (Ti i) (x i) t =
      ∑ i ∈ cohort, subjectBrierIPCWObs sHat gHat (obs i) k (Ti i) (x i) t := by
  classical
  rw [certainObsSubjects_def]
  refine Finset.sum_filter_of_ne (fun i _ hne ↦ ?_)
  by_contra hUncert
  exact hne (subjectBrierIPCWObs_of_not_certain sHat gHat (Ti i) (x i) hUncert)

/-- The implied-truth-imputed IPCW Brier score $\mathrm{BS}^{\mathrm{ipcw}}_{\mathrm{iti}}(t)$
for event grade `k` at evaluation time `t` (Section 3.3, Equation 6):
$$\mathrm{BS}^{\mathrm{ipcw}}_{\mathrm{iti}}(t) =
  \frac{1}{N_{\mathrm{certain}}(t)} \sum_{i \in \mathrm{certain}(t)}
    \mathrm{subjectBrierIPCWObs}_i(t).$$ -/
noncomputable def brierScoreIPCWIti [Preorder G] (cohort : Finset ι) (sHat : ℝ → X → ℝ)
    (gHat : ℝ → ℝ) (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X)
    (t : ℝ) : ℝ :=
  (numCertainObsSubjects cohort obs k t : ℝ)⁻¹ *
    ∑ i ∈ certainObsSubjects cohort obs k t,
      subjectBrierIPCWObs sHat gHat (obs i) k (Ti i) (x i) t

/-- Definitional unfolding of `brierScoreIPCWIti`. -/
theorem brierScoreIPCWIti_def [Preorder G] (cohort : Finset ι) (sHat : ℝ → X → ℝ)
    (gHat : ℝ → ℝ) (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X)
    (t : ℝ) :
    brierScoreIPCWIti cohort sHat gHat obs k Ti x t =
      (numCertainObsSubjects cohort obs k t : ℝ)⁻¹ *
        ∑ i ∈ certainObsSubjects cohort obs k t,
          subjectBrierIPCWObs sHat gHat (obs i) k (Ti i) (x i) t := by
  rfl

/-- `brierScoreIPCWIti` is non-negative whenever the censoring survival weights $\hat{G}(T_i)$
and $\hat{G}(t)$ are non-negative. -/
theorem brierScoreIPCWIti_nonneg [Preorder G] {cohort : Finset ι} (sHat : ℝ → X → ℝ)
    {gHat : ℝ → ℝ} (obs : ι → IntermittentObs G) (k : G) {Ti : ι → ℝ} (x : ι → X) {t : ℝ}
    (hGTi : ∀ i ∈ cohort, 0 ≤ gHat (Ti i)) (hGt : 0 ≤ gHat t) :
    0 ≤ brierScoreIPCWIti cohort sHat gHat obs k Ti x t := by
  rw [brierScoreIPCWIti_def, sum_certainObsSubjects_eq_sum_cohort]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun i hi ↦
    subjectBrierIPCWObs_nonneg sHat (obs i) k (x i) (hGTi i hi) hGt)

/-- Implied-truth-imputed IPCW integrated Brier score $\mathrm{IBS}^{\mathrm{ipcw}}_{\mathrm{iti}}$
over $[t_{\min}, t_{\max}]$ (Section 3.3, Equation 5):
$$\mathrm{IBS}^{\mathrm{ipcw}}_{\mathrm{iti}} =
  \int_{t_{\min}}^{t_{\max}}
    \frac{\mathrm{BS}^{\mathrm{ipcw}}_{\mathrm{iti}}(t)}{t_{\max}}\, dt.$$ -/
noncomputable def integratedBrierScoreIPCWIti [Preorder G] (cohort : Finset ι)
    (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ) (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ)
    (x : ι → X) (tMin tMax : ℝ) : ℝ :=
  ∫ t in tMin..tMax, brierScoreIPCWIti cohort sHat gHat obs k Ti x t / tMax

/-- Definitional unfolding of `integratedBrierScoreIPCWIti`. -/
theorem integratedBrierScoreIPCWIti_def [Preorder G] (cohort : Finset ι)
    (sHat : ℝ → X → ℝ) (gHat : ℝ → ℝ) (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ)
    (x : ι → X) (tMin tMax : ℝ) :
    integratedBrierScoreIPCWIti cohort sHat gHat obs k Ti x tMin tMax =
      ∫ t in tMin..tMax, brierScoreIPCWIti cohort sHat gHat obs k Ti x t / tMax := by
  rfl

/-- `integratedBrierScoreIPCWIti` is non-negative when $t_{\min} \le t_{\max}$, $t_{\max} > 0$,
and $\hat{G}$ is non-negative on the cohort hitting times and on $[t_{\min}, t_{\max}]$. -/
theorem integratedBrierScoreIPCWIti_nonneg [Preorder G] {cohort : Finset ι} (sHat : ℝ → X → ℝ)
    {gHat : ℝ → ℝ} (obs : ι → IntermittentObs G) (k : G) {Ti : ι → ℝ} (x : ι → X)
    {tMin tMax : ℝ} (ht : tMin ≤ tMax) (htMax : 0 < tMax)
    (hGTi : ∀ i ∈ cohort, 0 ≤ gHat (Ti i)) (hGt : ∀ t ∈ Set.Icc tMin tMax, 0 ≤ gHat t) :
    0 ≤ integratedBrierScoreIPCWIti cohort sHat gHat obs k Ti x tMin tMax := by
  rw [integratedBrierScoreIPCWIti_def]
  refine intervalIntegral.integral_nonneg ht (fun t htMem ↦ ?_)
  exact div_nonneg (brierScoreIPCWIti_nonneg sHat obs k x hGTi (hGt t htMem)) (le_of_lt htMax)

/-! #### Canonical Kaplan–Meier Censoring Survival Instantiations -/

/-- Non-negativity of `brierScoreIPCWIti` instantiated with the canonical censoring Kaplan–Meier
survival estimator `ProbabilityTheory.censorKaplanMeier` (no external non-negativity assumptions
on $\hat{G}$ required). -/
theorem brierScoreIPCWIti_censorKaplanMeier_nonneg [Preorder G] {ι' : Type*} [Fintype ι']
    (cohort : Finset ι) (sHat : ℝ → X → ℝ) (obsTime : ι' → ℝ) (eventInd : ι' → Bool)
    (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X) (t : ℝ) :
    0 ≤ brierScoreIPCWIti cohort sHat
      (ProbabilityTheory.censorKaplanMeier obsTime eventInd) obs k Ti x t :=
  brierScoreIPCWIti_nonneg sHat obs k x
    (fun i _ ↦ ProbabilityTheory.censorKaplanMeier_nonneg obsTime eventInd (Ti i))
    (ProbabilityTheory.censorKaplanMeier_nonneg obsTime eventInd t)

/-- Non-negativity of `integratedBrierScoreIPCWIti` instantiated with the canonical censoring
Kaplan–Meier survival estimator `ProbabilityTheory.censorKaplanMeier`. -/
theorem integratedBrierScoreIPCWIti_censorKaplanMeier_nonneg [Preorder G] {ι' : Type*}
    [Fintype ι'] (cohort : Finset ι) (sHat : ℝ → X → ℝ) (obsTime : ι' → ℝ)
    (eventInd : ι' → Bool) (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X)
    {tMin tMax : ℝ} (ht : tMin ≤ tMax) (htMax : 0 < tMax) :
    0 ≤ integratedBrierScoreIPCWIti cohort sHat
      (ProbabilityTheory.censorKaplanMeier obsTime eventInd) obs k Ti x tMin tMax :=
  integratedBrierScoreIPCWIti_nonneg sHat obs k x ht htMax
    (fun i _ ↦ ProbabilityTheory.censorKaplanMeier_nonneg obsTime eventInd (Ti i))
    (fun t _ ↦ ProbabilityTheory.censorKaplanMeier_nonneg obsTime eventInd t)

/-- Non-negativity of `brierScoreIPCWIti` instantiated with the canonical whole-trajectory
censoring Kaplan–Meier survival estimator `ProbabilityTheory.kaplanMeier C δ`. -/
theorem brierScoreIPCWIti_kaplanMeier_nonneg [Preorder G] {ι' : Type*} [Fintype ι']
    (cohort : Finset ι) (sHat : ℝ → X → ℝ) (C : ι' → ℝ) (δ : ι' → Bool)
    (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X) (t : ℝ) :
    0 ≤ brierScoreIPCWIti cohort sHat (ProbabilityTheory.kaplanMeier C δ) obs k Ti x t :=
  brierScoreIPCWIti_nonneg sHat obs k x
    (fun i _ ↦ ProbabilityTheory.kaplanMeier_nonneg C δ (Ti i))
    (ProbabilityTheory.kaplanMeier_nonneg C δ t)

/-- Non-negativity of `integratedBrierScoreIPCWIti` instantiated with the canonical
whole-trajectory censoring Kaplan–Meier survival estimator `ProbabilityTheory.kaplanMeier C δ`. -/
theorem integratedBrierScoreIPCWIti_kaplanMeier_nonneg [Preorder G] {ι' : Type*} [Fintype ι']
    (cohort : Finset ι) (sHat : ℝ → X → ℝ) (C : ι' → ℝ) (δ : ι' → Bool)
    (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X)
    {tMin tMax : ℝ} (ht : tMin ≤ tMax) (htMax : 0 < tMax) :
    0 ≤ integratedBrierScoreIPCWIti cohort sHat
      (ProbabilityTheory.kaplanMeier C δ) obs k Ti x tMin tMax :=
  integratedBrierScoreIPCWIti_nonneg sHat obs k x ht htMax
    (fun i _ ↦ ProbabilityTheory.kaplanMeier_nonneg C δ (Ti i))
    (fun t _ ↦ ProbabilityTheory.kaplanMeier_nonneg C δ t)

/-! #### Unweighted Implied-Truth-Imputed Brier Score and `Statistics.brierScore` Bridge -/

/-- Unweighted (IPCW-less) implied-truth-imputed Brier score $\mathrm{BS}_{\mathrm{iti}}(t)$
obtained by setting $\hat{G} \equiv 1$ (Section 4.2). -/
noncomputable def brierScoreIti [Preorder G] (cohort : Finset ι) (sHat : ℝ → X → ℝ)
    (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X) (t : ℝ) : ℝ :=
  brierScoreIPCWIti cohort sHat (fun _ ↦ 1) obs k Ti x t

/-- Definitional unfolding of `brierScoreIti`. -/
theorem brierScoreIti_def [Preorder G] (cohort : Finset ι) (sHat : ℝ → X → ℝ)
    (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X) (t : ℝ) :
    brierScoreIti cohort sHat obs k Ti x t =
      brierScoreIPCWIti cohort sHat (fun _ ↦ 1) obs k Ti x t := by
  rfl

/-- Unweighted (IPCW-less) implied-truth-imputed integrated Brier score
$\mathrm{IBS}_{\mathrm{iti}}$ over $[t_{\min}, t_{\max}]$ obtained by setting $\hat{G} \equiv 1$
(Section 4.2). -/
noncomputable def integratedBrierScoreIti [Preorder G] (cohort : Finset ι) (sHat : ℝ → X → ℝ)
    (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X) (tMin tMax : ℝ) : ℝ :=
  integratedBrierScoreIPCWIti cohort sHat (fun _ ↦ 1) obs k Ti x tMin tMax

/-- Definitional unfolding of `integratedBrierScoreIti`. -/
theorem integratedBrierScoreIti_def [Preorder G] (cohort : Finset ι) (sHat : ℝ → X → ℝ)
    (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X) (tMin tMax : ℝ) :
    integratedBrierScoreIti cohort sHat obs k Ti x tMin tMax =
      integratedBrierScoreIPCWIti cohort sHat (fun _ ↦ 1) obs k Ti x tMin tMax := by
  rfl

/-- The unweighted implied-truth-imputed Brier score $\mathrm{BS}_{\mathrm{iti}}(t)$ is always
non-negative. -/
theorem brierScoreIti_nonneg [Preorder G] (cohort : Finset ι) (sHat : ℝ → X → ℝ)
    (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X) (t : ℝ) :
    0 ≤ brierScoreIti cohort sHat obs k Ti x t :=
  brierScoreIPCWIti_nonneg sHat obs k x (fun _ _ ↦ zero_le_one) zero_le_one

/-- When $t_{\min} \le t_{\max}$ and $t_{\max} > 0$, the unweighted implied-truth-imputed
integrated Brier score $\mathrm{IBS}_{\mathrm{iti}}$ is non-negative. -/
theorem integratedBrierScoreIti_nonneg [Preorder G] (cohort : Finset ι) (sHat : ℝ → X → ℝ)
    (obs : ι → IntermittentObs G) (k : G) (Ti : ι → ℝ) (x : ι → X)
    {tMin tMax : ℝ} (ht : tMin ≤ tMax) (htMax : 0 < tMax) :
    0 ≤ integratedBrierScoreIti cohort sHat obs k Ti x tMin tMax :=
  integratedBrierScoreIPCWIti_nonneg sHat obs k x ht htMax
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)

/-- Canonical bridge to `Statistics.brierScore`: when every subject's intermittent observations
are consistent with true hitting times `T i`, the unweighted implied-truth-imputed Brier score
`brierScoreIti` equals `Statistics.brierScore` over the observably certain subset with binary
survival labels `if ImpliedNotOccurred (obs i) k t then 1 else 0` and predicted survival
probabilities `sHat t (x i)`. -/
theorem brierScoreIti_eq_statistics_brierScore [Preorder G] {cohort : Finset ι}
    (sHat : ℝ → X → ℝ) {obs : ι → IntermittentObs G} {T : ι → G → ℝ}
    (hcon : ∀ i ∈ cohort, (obs i).ConsistentWith (T i)) (k : G) (Ti : ι → ℝ) (x : ι → X)
    (t : ℝ) [DecidablePred (fun i ↦ ImpliedNotOccurred (obs i) k t)] :
    brierScoreIti cohort sHat obs k Ti x t =
      Statistics.brierScore (certainObsSubjects cohort obs k t)
        (fun i ↦ if ImpliedNotOccurred (obs i) k t then 1 else 0)
        (fun i ↦ sHat t (x i)) := by
  rw [brierScoreIti_def, brierScoreIPCWIti_def, numCertainObsSubjects_def,
    Statistics.brierScore_def, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [mem_certainObsSubjects_iff] at hi
  rcases hi with ⟨hiCohort, hOcc | hNot⟩
  · have hNotFalse : ¬ ImpliedNotOccurred (obs i) k t := fun hn ↦
      not_impliedOccurred_and_impliedNotOccurred (hcon i hiCohort) ⟨hOcc, hn⟩
    rw [subjectBrierIPCWObs_of_impliedOccurred sHat (fun _ ↦ 1) (hcon i hiCohort) (Ti i) (x i) hOcc]
    simp [hNotFalse]
  · rw [subjectBrierIPCWObs_of_impliedNotOccurred sHat (fun _ ↦ 1) (hcon i hiCohort) (Ti i) (x i)
      hNot]
    simp [hNot]

/-- When all predicted survival probabilities lie in `[0, 1]` and intermittent observations are
consistent, `brierScoreIti` is bounded above by `1`. -/
theorem brierScoreIti_le_one [Preorder G] {cohort : Finset ι} {sHat : ℝ → X → ℝ}
    {obs : ι → IntermittentObs G} {T : ι → G → ℝ}
    (hcon : ∀ i ∈ cohort, (obs i).ConsistentWith (T i)) (k : G) (Ti : ι → ℝ) {x : ι → X} {t : ℝ}
    (hsHat : ∀ i ∈ cohort, sHat t (x i) ∈ Set.Icc (0 : ℝ) 1) :
    brierScoreIti cohort sHat obs k Ti x t ≤ 1 := by
  classical
  rw [brierScoreIti_eq_statistics_brierScore sHat hcon k Ti x t]
  refine Statistics.brierScore_le_one (fun i _ ↦ ?_) (fun i hi ↦ ?_)
  · split_ifs <;> simp
  · exact hsHat i (mem_certainObsSubjects_iff.mp hi).1

/-! #### Simulated-Data Cumulative Incidence Mean Squared Error -/

/-- Mean squared error ($\mathrm{MSE}$) between predicted and true cumulative incidence functions
$\widehat{\mathrm{CIF}}$ and $\mathrm{CIF}$ across a finite cohort of subjects, evaluation times,
and event grades (Sections 3.3 and 4.1). -/
noncomputable def cifMeanSquaredError (cohort : Finset ι) (times grades : Finset ℝ)
    (cifHat cifTrue : ℝ → ℝ → X → ℝ) (x : ι → X) : ℝ :=
  ((cohort.card * times.card * grades.card : ℕ) : ℝ)⁻¹ *
    ∑ i ∈ cohort, ∑ t ∈ times, ∑ g ∈ grades, (cifHat t g (x i) - cifTrue t g (x i)) ^ 2

/-- Definitional unfolding of `cifMeanSquaredError`. -/
theorem cifMeanSquaredError_def (cohort : Finset ι) (times grades : Finset ℝ)
    (cifHat cifTrue : ℝ → ℝ → X → ℝ) (x : ι → X) :
    cifMeanSquaredError cohort times grades cifHat cifTrue x =
      ((cohort.card * times.card * grades.card : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ cohort, ∑ t ∈ times, ∑ g ∈ grades, (cifHat t g (x i) - cifTrue t g (x i)) ^ 2 := by
  rfl

/-- `cifMeanSquaredError` is always non-negative. -/
theorem cifMeanSquaredError_nonneg (cohort : Finset ι) (times grades : Finset ℝ)
    (cifHat cifTrue : ℝ → ℝ → X → ℝ) (x : ι → X) :
    0 ≤ cifMeanSquaredError cohort times grades cifHat cifTrue x := by
  rw [cifMeanSquaredError_def]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun _ _ ↦
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))

/-- When the predicted cumulative incidence function coincides with the true cumulative incidence
function at every evaluated subject, time, and grade, `cifMeanSquaredError` equals `0`. -/
theorem cifMeanSquaredError_eq_zero_of_eq {cohort : Finset ι} {times grades : Finset ℝ}
    {cifHat cifTrue : ℝ → ℝ → X → ℝ} {x : ι → X}
    (heq : ∀ i ∈ cohort, ∀ t ∈ times, ∀ g ∈ grades, cifHat t g (x i) = cifTrue t g (x i)) :
    cifMeanSquaredError cohort times grades cifHat cifTrue x = 0 := by
  rw [cifMeanSquaredError_def]
  have hsum : (∑ i ∈ cohort, ∑ t ∈ times, ∑ g ∈ grades,
      (cifHat t g (x i) - cifTrue t g (x i)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro t ht
    apply Finset.sum_eq_zero
    intro g hg
    simp [heq i hi t ht g hg]
  rw [hsum, mul_zero]

end ImpliedTruthImputedBrierScore

end Papers.arxiv_2504_04997
