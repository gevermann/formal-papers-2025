module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07650.FiniteBufferPrefix
public import Papers.arxiv_2511_07650.MarkedCountingHelpers

/-!
# Finite-Buffer Event Ordering and Left-Limit Admission Characterization

Establishes chronological event-ordering invariants along `fbRunSteps` and characterizes
direct admission, buffer admission, and blocking at each arrival time in terms of the left-limit
state `fbStateLt` (`arXiv:2511.07650v2`, Section 4.2–4.3):

- Strict positivity of active departure times (`fbRunSteps_active_pos`) and chronological ordering
  against pending events (`fbRunSteps_logs_le_pending`, `fbRunSteps_logs_lt_nextArr`).
- Step-prefix matching from log bounds (`fbRunSteps_prefix_match_of_logs`).
- Arrival-index partition across `directAdm`, `bufAdm`, and `blocked` (`fbRunSteps_arr_partition`)
  and exact left-limit characterization (`fbStateAt_arr_mem_iff`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_07650

section ArrivalOrdering

/-- Every scheduled departure time in `(fbRunSteps ... k).active` is strictly positive when initial
in-service and all service times are strictly positive. -/
theorem fbRunSteps_active_pos {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    (hV0srv_pos : ∀ r < min N0 cap, 0 < V0srv r) (hV0buf_pos : ∀ r, 0 < V0buf r)
    {μ : Measure ℝ} (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ) (hV_pos : ∀ i, 0 < V i)
    (strict : Bool) (bound : ℝ) (k : ℕ) :
    ∀ p ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).active, 0 < p.1 := by
  induction k with
  | zero =>
    intro p hp
    simp only [fbRunSteps_zero, fbInitState_def, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨r, hr, rfl⟩
    exact hV0srv_pos r hr
  | succ k ih =>
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := strict) (bound := bound)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) with
      ⟨_, heq⟩ | ⟨m, rest, hmin, _, _, heq⟩ | ⟨ta, hfi, hta, _, _, heq⟩
    · simpa [fbRunSteps_succ, heq] using ih
    · have hm_pos : 0 < m.1 := ih m ((extractMinEntry_perm hmin).symm.subset (by simp))
      have hrest_pos : ∀ p ∈ rest, 0 < p.1 := fun p hp ↦
        ih p ((extractMinEntry_perm hmin).symm.subset (by simp [hp]))
      rw [fbRunSteps_succ, heq]
      cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).waiting with
      | nil => simpa [fbDoDeparture_def, hwait] using hrest_pos
      | cons c cs =>
        have hcv : 0 < custSvc V0buf V c := by
          cases c with | init r => exact hV0buf_pos r | arr i => exact hV_pos i
        intro p hp
        simp only [fbDoDeparture_def, hwait, List.mem_cons] at hp
        exact hp.elim (fun h ↦ h ▸ by linarith) (hrest_pos p)
    · have hta_pos : 0 < ta := hta ▸ ENNReal.toReal_pos (countingJumpTime_pos hfin _).ne' hfi
      rw [fbRunSteps_succ, heq]
      simp only [fbDoArrival_def]
      split_ifs
      · intro p hp
        simp only [List.mem_cons] at hp
        exact hp.elim (fun h ↦ h ▸ by
          linarith [hV_pos (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).nextArr]) (ih p)
      · exact ih
      · exact ih

private lemma fbRunSteps_logs_lt_nextArr {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    {μ : Measure ℝ} (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hsimp : ∀ x > 0, μ {x} ≤ 1)
    (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
    countingJumpTime μ st.nextArr ≠ ∞ →
      (∀ e ∈ st.depLog, e.time < (countingJumpTime μ st.nextArr).toReal) ∧
        (∀ p ∈ st.directAdm, p.2 < (countingJumpTime μ st.nextArr).toReal) ∧
        (∀ p ∈ st.bufAdm, p.2 < (countingJumpTime μ st.nextArr).toReal) ∧
        (∀ p ∈ st.blocked, p.2 < (countingJumpTime μ st.nextArr).toReal) := by
  dsimp only
  induction k with
  | zero => simp [fbRunSteps_zero, fbInitState_def]
  | succ k ih =>
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := strict) (bound := bound)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) with
      ⟨_, heq⟩ | ⟨m, rest, _, _, hlt, heq⟩ | ⟨ta, hfi, hta, _, _, heq⟩
    · simp only [fbRunSteps_succ, heq]; exact ih
    · rw [fbRunSteps_succ, heq]
      cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).waiting <;>
        simp only [fbDoDeparture_def, hwait] <;>
        intro hfin' <;> have hih := ih hfin' <;>
        refine ⟨fun e he ↦ ?_, hih.2.1, hih.2.2.1, hih.2.2.2⟩
      · simp only [List.mem_cons] at he
        exact he.elim (fun h ↦ h ▸ hlt hfin') (hih.1 e)
      · simp only [List.mem_cons] at he
        exact he.elim (fun h ↦ h ▸ hlt hfin') (hih.1 e)
    · rw [fbRunSteps_succ, heq]
      intro hfin'
      have hnext_eq : (fbDoArrival cap buf V
          (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) ta).nextArr =
          (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).nextArr + 1 :=
        fbDoArrival_nextArr _ _ _ _ _
      rw [hnext_eq] at hfin' ⊢
      have hfin0 : countingJumpTime μ
          (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).nextArr ≠ ∞ :=
        ne_top_of_le_ne_top hfin' (monotone_countingJumpTime μ (Nat.le_succ _))
      have hstrict : ta < (countingJumpTime μ
          ((fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).nextArr + 1)).toReal :=
        hta ▸ (ENNReal.toReal_lt_toReal hfin0 hfin').mpr
          (countingJumpTime_strictMono_of_lt_top hint hsimp hfin (Nat.lt_succ_self _) hfin0)
      have hih := ih hfin0
      simp only [fbDoArrival_def]
      split_ifs
      · refine ⟨fun e he ↦ (hih.1 e he).trans (hta ▸ hstrict), fun p hp ↦ ?_,
          fun p hp ↦ (hih.2.2.1 p hp).trans (hta ▸ hstrict),
          fun p hp ↦ (hih.2.2.2 p hp).trans (hta ▸ hstrict)⟩
        exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hstrict)
          (fun hp' ↦ (hih.2.1 p hp').trans (hta ▸ hstrict))
      · refine ⟨fun e he ↦ (hih.1 e he).trans (hta ▸ hstrict),
          fun p hp ↦ (hih.2.1 p hp).trans (hta ▸ hstrict), fun p hp ↦ ?_,
          fun p hp ↦ (hih.2.2.2 p hp).trans (hta ▸ hstrict)⟩
        exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hstrict)
          (fun hp' ↦ (hih.2.2.1 p hp').trans (hta ▸ hstrict))
      · refine ⟨fun e he ↦ (hih.1 e he).trans (hta ▸ hstrict),
          fun p hp ↦ (hih.2.1 p hp).trans (hta ▸ hstrict),
          fun p hp ↦ (hih.2.2.1 p hp).trans (hta ▸ hstrict), fun p hp ↦ ?_⟩
        exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hstrict)
          (fun hp' ↦ (hih.2.2.2 p hp').trans (hta ▸ hstrict))

/-- Every logged timestamp along `fbRunSteps` is bounded by all pending active departures and by
the next scheduled arrival time. -/
theorem fbRunSteps_logs_le_pending {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    (hV0buf_pos : ∀ r, 0 ≤ V0buf r) (μ : Measure ℝ) (V : ℕ → ℝ) (hV_pos : ∀ i, 0 ≤ V i)
    (strict : Bool) (bound : ℝ) (k : ℕ) :
    let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
    ((∀ e ∈ st.depLog, (∀ p ∈ st.active, e.time ≤ p.1) ∧
        (countingJumpTime μ st.nextArr ≠ ∞ → e.time ≤ (countingJumpTime μ st.nextArr).toReal)) ∧
      (∀ p' ∈ st.directAdm, (∀ p ∈ st.active, p'.2 ≤ p.1) ∧
        (countingJumpTime μ st.nextArr ≠ ∞ → p'.2 ≤ (countingJumpTime μ st.nextArr).toReal)) ∧
      (∀ p' ∈ st.bufAdm, (∀ p ∈ st.active, p'.2 ≤ p.1) ∧
        (countingJumpTime μ st.nextArr ≠ ∞ → p'.2 ≤ (countingJumpTime μ st.nextArr).toReal)) ∧
      (∀ p' ∈ st.blocked, (∀ p ∈ st.active, p'.2 ≤ p.1) ∧
        (countingJumpTime μ st.nextArr ≠ ∞ → p'.2 ≤ (countingJumpTime μ st.nextArr).toReal))) := by
  induction k with
  | zero => simp [fbRunSteps_zero, fbInitState_def]
  | succ k ih =>
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := strict) (bound := bound)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) with
      ⟨_, heq⟩ | ⟨m, rest, hmin, _, hlt, heq⟩ | ⟨ta, hfi, hta, _, hle_act, heq⟩
    · simp only [fbRunSteps_succ, heq]; exact ih
    · have hm_mem : m ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).active :=
        (extractMinEntry_perm hmin).symm.subset (by simp)
      have hm_min := extractMinEntry_min hmin
      have hrest_sub : ∀ p ∈ rest,
          p ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).active := fun p hp ↦
        (extractMinEntry_perm hmin).symm.subset (by simp [hp])
      rw [fbRunSteps_succ, heq]
      cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).waiting with
      | nil =>
        simp only [fbDoDeparture_def, hwait]
        refine ⟨fun e he ↦ ?_, fun p' hp' ↦ ?_, fun p' hp' ↦ ?_, fun p' hp' ↦ ?_⟩
        · simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨fun p hp ↦ hm_min p (hrest_sub p hp), fun hfn ↦ (hlt hfn).le⟩
          · exact ⟨fun p hp ↦ (ih.1 e he).1 p (hrest_sub p hp), (ih.1 e he).2⟩
        · exact ⟨fun p hp ↦ (ih.2.1 p' hp').1 p (hrest_sub p hp), (ih.2.1 p' hp').2⟩
        · exact ⟨fun p hp ↦ (ih.2.2.1 p' hp').1 p (hrest_sub p hp), (ih.2.2.1 p' hp').2⟩
        · exact ⟨fun p hp ↦ (ih.2.2.2 p' hp').1 p (hrest_sub p hp), (ih.2.2.2 p' hp').2⟩
      | cons c cs =>
        have hcv : 0 ≤ custSvc V0buf V c := by
          cases c with | init r => exact hV0buf_pos r | arr i => exact hV_pos i
        simp only [fbDoDeparture_def, hwait]
        refine ⟨fun e he ↦ ?_, fun p' hp' ↦ ?_, fun p' hp' ↦ ?_, fun p' hp' ↦ ?_⟩
        · simp only [List.mem_cons] at he
          rcases he with rfl | he
          · refine ⟨fun p hp ↦ ?_, fun hfn ↦ (hlt hfn).le⟩
            simp only [List.mem_cons] at hp
            exact hp.elim (fun h ↦ h ▸ by linarith) (fun hp' ↦ hm_min p (hrest_sub p hp'))
          · refine ⟨fun p hp ↦ ?_, (ih.1 e he).2⟩
            simp only [List.mem_cons] at hp
            exact hp.elim (fun h ↦ h ▸ ((ih.1 e he).1 m hm_mem).trans (by linarith))
              (fun hp' ↦ (ih.1 e he).1 p (hrest_sub p hp'))
        · refine ⟨fun p hp ↦ ?_, (ih.2.1 p' hp').2⟩
          simp only [List.mem_cons] at hp
          exact hp.elim (fun h ↦ h ▸ ((ih.2.1 p' hp').1 m hm_mem).trans (by linarith))
            (fun hp_r ↦ (ih.2.1 p' hp').1 p (hrest_sub p hp_r))
        · refine ⟨fun p hp ↦ ?_, (ih.2.2.1 p' hp').2⟩
          simp only [List.mem_cons] at hp
          exact hp.elim (fun h ↦ h ▸ ((ih.2.2.1 p' hp').1 m hm_mem).trans (by linarith))
            (fun hp_r ↦ (ih.2.2.1 p' hp').1 p (hrest_sub p hp_r))
        · refine ⟨fun p hp ↦ ?_, (ih.2.2.2 p' hp').2⟩
          simp only [List.mem_cons] at hp
          exact hp.elim (fun h ↦ h ▸ ((ih.2.2.2 p' hp').1 m hm_mem).trans (by linarith))
            (fun hp_r ↦ (ih.2.2.2 p' hp').1 p (hrest_sub p hp_r))
    · rw [fbRunSteps_succ, heq]
      set stk := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
      have hact_ge_ta : ∀ p ∈ stk.active, ta ≤ p.1 := fun p hp ↦ by
        cases hmin : extractMinEntry stk.active with
        | none => simp [(extractMinEntry_none_iff _).mp hmin] at hp
        | some mr => exact (hle_act mr.1 mr.2 hmin).trans (extractMinEntry_min hmin p hp)
      have hlift_arr : ∀ {τ : ℝ}, τ ≤ ta →
          (∀ p ∈ stk.active, τ ≤ p.1) ∧
          (∀ hfn : countingJumpTime μ (stk.nextArr + 1) ≠ ∞,
            τ ≤ (countingJumpTime μ (stk.nextArr + 1)).toReal) := fun {τ} hτ ↦
        ⟨fun p hp ↦ hτ.trans (hact_ge_ta p hp), fun hfn ↦ hτ.trans (hta ▸
          (ENNReal.toReal_le_toReal hfi hfn).mpr (monotone_countingJumpTime μ (Nat.le_succ _)))⟩
      simp only [fbDoArrival_def]
      split_ifs
      · refine ⟨fun e he ↦ ?_, fun p' hp' ↦ ?_, fun p' hp' ↦ ?_, fun p' hp' ↦ ?_⟩
        · have hle := (ih.1 e he).2 hfi; rw [hta] at hle
          have hl := hlift_arr hle
          refine ⟨fun p hp ↦ ?_, hl.2⟩
          exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ by linarith [hV_pos stk.nextArr]) (hl.1 p)
        · simp only [List.mem_cons] at hp'
          rcases hp' with rfl | hp'
          · refine ⟨fun p hp ↦ ?_, (hlift_arr le_rfl).2⟩
            exact (List.mem_cons.mp hp).elim
              (fun h ↦ h ▸ by linarith [hV_pos stk.nextArr]) (hact_ge_ta p)
          · have hle := (ih.2.1 p' hp').2 hfi; rw [hta] at hle
            have hl := hlift_arr hle
            refine ⟨fun p hp ↦ ?_, hl.2⟩
            exact (List.mem_cons.mp hp).elim
              (fun h ↦ h ▸ by linarith [hV_pos stk.nextArr]) (hl.1 p)
        · have hle := (ih.2.2.1 p' hp').2 hfi; rw [hta] at hle
          have hl := hlift_arr hle
          refine ⟨fun p hp ↦ ?_, hl.2⟩
          exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ by linarith [hV_pos stk.nextArr]) (hl.1 p)
        · have hle := (ih.2.2.2 p' hp').2 hfi; rw [hta] at hle
          have hl := hlift_arr hle
          refine ⟨fun p hp ↦ ?_, hl.2⟩
          exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ by linarith [hV_pos stk.nextArr]) (hl.1 p)
      · refine ⟨fun e he ↦ hlift_arr (by have := (ih.1 e he).2 hfi; rwa [hta] at this),
          fun p' hp' ↦ hlift_arr (by have := (ih.2.1 p' hp').2 hfi; rwa [hta] at this),
          fun p' hp' ↦ ?_,
          fun p' hp' ↦ hlift_arr (by have := (ih.2.2.2 p' hp').2 hfi; rwa [hta] at this)⟩
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hlift_arr le_rfl
        · exact hlift_arr (by have := (ih.2.2.1 p' hp').2 hfi; rwa [hta] at this)
      · refine ⟨fun e he ↦ hlift_arr (by have := (ih.1 e he).2 hfi; rwa [hta] at this),
          fun p' hp' ↦ hlift_arr (by have := (ih.2.1 p' hp').2 hfi; rwa [hta] at this),
          fun p' hp' ↦ hlift_arr (by have := (ih.2.2.1 p' hp').2 hfi; rwa [hta] at this),
          fun p' hp' ↦ ?_⟩
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hlift_arr le_rfl
        · exact hlift_arr (by have := (ih.2.2.2 p' hp').2 hfi; rwa [hta] at this)

private lemma fbRunSteps_logs_mono_le {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    let s₁ := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k₁
    let s₂ := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k₂
    (∀ e ∈ s₁.depLog, e ∈ s₂.depLog) ∧
      (∀ p ∈ s₁.directAdm, p ∈ s₂.directAdm) ∧
      (∀ p ∈ s₁.bufAdm, p ∈ s₂.bufAdm) ∧
      (∀ p ∈ s₁.blocked, p ∈ s₂.blocked) ∧
      s₁.nextArr ≤ s₂.nextArr := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, le_rfl⟩
  | succ d ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := strict) (bound := bound)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (k₁ + d)) with
      ⟨_, heq⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨ta, _, _, _, _, heq⟩
    · rw [← Nat.add_assoc, fbRunSteps_succ, heq]; exact ⟨h1, h2, h3, h4, h5⟩
    · rw [← Nat.add_assoc, fbRunSteps_succ, heq]
      cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (k₁ + d)).waiting <;>
        simp only [fbDoDeparture_def, hwait]
      · exact ⟨fun e he ↦ List.mem_cons_of_mem _ (h1 e he), h2, h3, h4, h5⟩
      · exact ⟨fun e he ↦ List.mem_cons_of_mem _ (h1 e he), h2, h3, h4, h5⟩
    · rw [← Nat.add_assoc, fbRunSteps_succ, heq, fbDoArrival_def]
      split_ifs
      · exact ⟨h1, fun p hp ↦ List.mem_cons_of_mem _ (h2 p hp), h3, h4, h5.trans (Nat.le_succ _)⟩
      · exact ⟨h1, h2, fun p hp ↦ List.mem_cons_of_mem _ (h3 p hp), h4, h5.trans (Nat.le_succ _)⟩
      · exact ⟨h1, h2, h3, fun p hp ↦ List.mem_cons_of_mem _ (h4 p hp), h5.trans (Nat.le_succ _)⟩

private lemma fbStepUntil_eq_self_of_done' {cap buf : ℕ} {V0buf : ℕ → ℝ} {μ : Measure ℝ}
    {V : ℕ → ℝ} {strict : Bool} {bound : ℝ} {st : FBState}
    (hdone : fbStepIsDone μ strict bound st = true) :
    fbStepUntil cap buf V0buf μ V strict bound st = st := by
  rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
    (strict := strict) (bound := bound) (st := st) with
    ⟨_, heq⟩ | ⟨m, rest, hmin, hc, _, _⟩ | ⟨ta, hfi, hta, hc, _, _⟩
  · exact heq
  · have hm : m ∈ st.active := (extractMinEntry_perm hmin).symm.subset (by simp)
    exact False.elim
      (Bool.false_ne_true (((fbStepIsDone_iff.mp hdone).1 m hm).symm.trans hc))
  · exact False.elim
      (Bool.false_ne_true ((hta ▸ (fbStepIsDone_iff.mp hdone).2 hfi).symm.trans hc))

/-- If every log entry created up to step `k` under `(s₂, b₂)` satisfies `fbCmp s₁ · b₁ = true`
and `fbCmp s₂ · b₂ = false → fbCmp s₁ · b₁ = false`, then `fbRunSteps` under `(s₁, b₁)` agrees
with `(s₂, b₂)` for all steps `j ≤ k`. -/
theorem fbRunSteps_prefix_match_of_logs {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    (μ : Measure ℝ) (V : ℕ → ℝ) {s₁ s₂ : Bool} {b₁ b₂ : ℝ}
    (hrev : ∀ x, fbCmp s₂ x b₂ = false → fbCmp s₁ x b₁ = false)
    {k : ℕ} (hlogs :
      (∀ e ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ k).depLog, fbCmp s₁ e.time b₁ = true) ∧
      (∀ p ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ k).directAdm, fbCmp s₁ p.2 b₁ = true) ∧
      (∀ p ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ k).bufAdm, fbCmp s₁ p.2 b₁ = true) ∧
      (∀ p ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ k).blocked, fbCmp s₁ p.2 b₁ = true)) :
    ∀ j ≤ k, fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ j =
      fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjm := fbRunSteps_logs_mono_le (cap := cap) (buf := buf) (N0 := N0)
      V0srv V0buf μ V s₂ b₂ hj
    rw [fbRunSteps_succ, fbRunSteps_succ, ih (Nat.le_of_succ_le hj)]
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := s₂) (bound := b₂)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ j) with
      ⟨hd, heq⟩ | ⟨m, rest, hmin, _, hlt, heq⟩ | ⟨ta, hfi, hta, _, hle, heq⟩
    · rw [heq]
      have hd₁ : fbStepIsDone μ s₁ b₁ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ j) = true := by
        rw [fbStepIsDone_iff] at hd ⊢
        exact ⟨fun p hp ↦ hrev _ (hd.1 p hp), fun hf ↦ hrev _ (hd.2 hf)⟩
      exact fbStepUntil_eq_self_of_done' hd₁
    · have hm_in : ∃ e ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ (j + 1)).depLog,
          e.time = m.1 := by
        rw [fbRunSteps_succ, heq]
        cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ j).waiting <;>
          simp [fbDoDeparture_def, hwait]
      rcases hm_in with ⟨e, he, hem⟩
      have hcmp : fbCmp s₁ m.1 b₁ = true := hem ▸ hlogs.1 e (hjm.1 e he)
      rw [heq]
      simp only [fbStepUntil_def, hmin]
      cases harr : countingJumpTime μ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ j).nextArr with
      | top => simp [hcmp]
      | coe x =>
        rw [harr, ENNReal.coe_toReal] at hlt
        simp [ENNReal.coe_toReal, hlt ENNReal.coe_ne_top, hcmp]
    · have hta_in : (∃ p ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ (j + 1)).directAdm,
            p.2 = ta) ∨
          (∃ p ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ (j + 1)).bufAdm, p.2 = ta) ∨
          (∃ p ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ (j + 1)).blocked, p.2 = ta) := by
        rw [fbRunSteps_succ, heq, fbDoArrival_def]; split_ifs <;> simp
      have hcmp : fbCmp s₁ ta b₁ = true := by
        rcases hta_in with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · exact hlogs.2.1 p (hjm.2.1 p hp)
        · exact hlogs.2.2.1 p (hjm.2.2.1 p hp)
        · exact hlogs.2.2.2 p (hjm.2.2.2.1 p hp)
      rw [heq]
      simp only [fbStepUntil_def]
      cases hdep : extractMinEntry (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ j).active with
      | none =>
        cases harr : countingJumpTime μ
            (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ j).nextArr with
        | top => exact absurd harr hfi
        | coe x =>
          rw [harr, ENNReal.coe_toReal] at hta
          simp [ENNReal.coe_toReal, hta, hcmp]
      | some mr =>
        have hnot_lt : ¬ mr.1.1 < ta := not_lt.mpr (hle mr.1 mr.2 hdep)
        cases harr : countingJumpTime μ
            (fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ j).nextArr with
        | top => exact absurd harr hfi
        | coe x =>
          rw [harr, ENNReal.coe_toReal] at hta
          simp [ENNReal.coe_toReal, hta, hnot_lt, hcmp]

/-- The arrival indices in `directAdm`, `bufAdm`, and `blocked` form a permutation of
`List.range st.nextArr`. -/
theorem fbRunSteps_arr_partition {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
    ((st.directAdm ++ st.bufAdm ++ st.blocked).map Prod.fst).Perm (List.range st.nextArr) := by
  induction k with
  | zero => simp [fbRunSteps_zero, fbInitState_def]
  | succ k ih =>
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := strict) (bound := bound)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) with
      ⟨_, heq⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨ta, _, _, _, _, heq⟩
    · simp only [fbRunSteps_succ, heq]; exact ih
    · simp only [fbRunSteps_succ, heq]
      cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).waiting <;>
        simpa [fbDoDeparture_def, hwait] using ih
    · rw [fbRunSteps_succ, heq, fbDoArrival_def]
      set stk := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
      have hrange :
          (stk.nextArr :: List.range stk.nextArr).Perm (List.range (stk.nextArr + 1)) := by
        rw [List.range_succ]
        exact (List.perm_append_singleton stk.nextArr (List.range stk.nextArr)).symm
      split_ifs
      · dsimp only
        rw [List.cons_append, List.cons_append, List.map_cons]
        exact (ih.cons stk.nextArr).trans hrange
      · dsimp only
        have h2 : (stk.directAdm ++ (stk.nextArr, ta) :: stk.bufAdm ++ stk.blocked).map Prod.fst =
            stk.directAdm.map Prod.fst ++ stk.nextArr ::
              (stk.bufAdm ++ stk.blocked).map Prod.fst := by
          simp [List.append_assoc, List.map_append]
        have h2' : stk.directAdm.map Prod.fst ++ (stk.bufAdm ++ stk.blocked).map Prod.fst =
            (stk.directAdm ++ stk.bufAdm ++ stk.blocked).map Prod.fst := by
          simp [List.append_assoc, List.map_append]
        rw [h2]
        exact (List.perm_middle.trans (by rw [h2']; exact ih.cons stk.nextArr)).trans hrange
      · dsimp only
        have h3 : (stk.directAdm ++ stk.bufAdm ++ (stk.nextArr, ta) :: stk.blocked).map Prod.fst =
            (stk.directAdm ++ stk.bufAdm).map Prod.fst ++
              stk.nextArr :: stk.blocked.map Prod.fst := by
          simp [List.map_append]
        have h3' : (stk.directAdm ++ stk.bufAdm).map Prod.fst ++ stk.blocked.map Prod.fst =
            (stk.directAdm ++ stk.bufAdm ++ stk.blocked).map Prod.fst := by
          simp [List.map_append]
        rw [h3]
        exact (List.perm_middle.trans (by rw [h3']; exact ih.cons stk.nextArr)).trans hrange

/-- At arrival `i < ⌊μ.real (Ioc 0 T)⌋₊`, the step immediately before admitting arrival `i` has
state literally equal to `fbStateLt ... (countingJumpTime μ i).toReal`, yielding exact left-limit
admission characterization for `directAdm`, `bufAdm`, and `blocked`. -/
theorem fbStateAt_arr_mem_iff {cap buf N0 : ℕ} (hN0 : N0 ≤ cap + buf) (hbuf : 0 < buf)
    (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ} (hint : (μ.restrict (Ioi 0)).IsIntegerValued)
    (hsimp : ∀ x > 0, μ {x} ≤ 1) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (i : ℕ) :
    let st := fbStateAt cap buf N0 V0srv V0buf μ V T
    let ti := (countingJumpTime μ i).toReal
    ((∃ p ∈ st.directAdm, p.1 = i) ↔
        i < ⌊μ.real (Ioc 0 T)⌋₊ ∧ fbSrvLeftCount cap buf N0 V0srv V0buf μ V ti < cap) ∧
      ((∃ p ∈ st.bufAdm, p.1 = i) ↔
        i < ⌊μ.real (Ioc 0 T)⌋₊ ∧ fbSrvLeftCount cap buf N0 V0srv V0buf μ V ti = cap ∧
          fbBufLeftCount cap buf N0 V0srv V0buf μ V ti < buf) ∧
      ((∃ p ∈ st.blocked, p.1 = i) ↔
        i < ⌊μ.real (Ioc 0 T)⌋₊ ∧ ¬ fbBufLeftCount cap buf N0 V0srv V0buf μ V ti < buf) ∧
      (∀ p ∈ st.directAdm, p.1 = i → p = (i, ti)) ∧
      (∀ p ∈ st.bufAdm, p.1 = i → p = (i, ti)) ∧
      (∀ p ∈ st.blocked, p.1 = i → p = (i, ti)) := by
  let K := fbFuel N0 μ T
  let run := fbRunSteps cap buf N0 V0srv V0buf μ V false T
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl hT
  have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
  simp only [hq0, zero_add] at hshift
  have hnext_le (j : ℕ) : (run j).nextArr ≤ ⌊μ.real (Ioc 0 T)⌋₊ := by
    induction j with
    | zero => simp [run, fbRunSteps_zero, fbInitState_def]
    | succ j ih =>
      rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
        (strict := false) (bound := T) (st := run j) with
        ⟨_, heq⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨ta, hfi, hta, hc, _, heq⟩
      · simpa [run, fbRunSteps_succ, heq] using ih
      · rw [show run (j + 1) = fbStepUntil cap buf V0buf μ V false T (run j) from rfl, heq]
        cases hwait : (run j).waiting <;> simpa [fbDoDeparture_def, hwait] using ih
      · rw [show run (j + 1) = fbStepUntil cap buf V0buf μ V false T (run j) from rfl, heq]
        have htaT : ta ≤ T := by simpa [fbCmp_false] using hc
        have hpos : 0 < ta := hta ▸ ENNReal.toReal_pos (countingJumpTime_pos hfin _).ne' hfi
        have hlt := ((hshift.2 _).mp ⟨hfi, hta ▸ hpos, hta ▸ htaT⟩).2
        have hnext : (fbDoArrival cap buf V (run j) ta).nextArr = (run j).nextArr + 1 :=
          fbDoArrival_nextArr _ _ _ _ _
        omega
  have hdoneK := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
    (strict := false) (bound := T) (T := T) hT
    (fun x hx ↦ by simpa [fbCmp_false] using hx) K le_rfl).1
  have hnextK : (run K).nextArr = ⌊μ.real (Ioc 0 T)⌋₊ := by
    refine le_antisymm (hnext_le K) ?_
    by_contra hlt
    push Not at hlt
    have hmem := (hshift.2 (run K).nextArr).mpr ⟨Nat.zero_le _, hlt⟩
    have hf := (fbStepIsDone_iff.mp hdoneK).2 hmem.1
    rw [fbCmp_false, decide_eq_false_iff_not, not_le] at hf
    exact hf.not_ge hmem.2.2
  have hinvK := fbRunSteps_inv (cap := cap) (buf := buf) hN0 V0srv V0buf μ V false T K
  have hp_sound :
      (∀ p ∈ (run K).directAdm, p.1 = i → p = (i, (countingJumpTime μ i).toReal)) ∧
      (∀ p ∈ (run K).bufAdm, p.1 = i → p = (i, (countingJumpTime μ i).toReal)) ∧
      (∀ p ∈ (run K).blocked, p.1 = i → p = (i, (countingJumpTime μ i).toReal)) := by
    refine ⟨fun p hp hpi ↦ Prod.ext hpi (hpi ▸ (hinvK.arr_time_sound.1 p hp).2.2.symm),
      fun p hp hpi ↦ Prod.ext hpi (hpi ▸ (hinvK.arr_time_sound.2.1 p hp).2.2.symm),
      fun p hp hpi ↦ Prod.ext hpi (hpi ▸ (hinvK.arr_time_sound.2.2 p hp).2.2.symm)⟩
  have hlt_iff (l : List (ℕ × ℝ)) (hl : ∀ p ∈ l, p.1 < (run K).nextArr)
      (hp : ∃ p ∈ l, p.1 = i) : i < ⌊μ.real (Ioc 0 T)⌋₊ := by
    rcases hp with ⟨p, hp, rfl⟩
    exact hnextK ▸ hl p hp
  have harr_step (hi : i < ⌊μ.real (Ioc 0 T)⌋₊) :
      let ti := (countingJumpTime μ i).toReal
      (fbSrvLeftCount cap buf N0 V0srv V0buf μ V ti < cap →
          ∃ p ∈ (run K).directAdm, p.1 = i) ∧
        (fbSrvLeftCount cap buf N0 V0srv V0buf μ V ti = cap ∧
            fbBufLeftCount cap buf N0 V0srv V0buf μ V ti < buf →
          ∃ p ∈ (run K).bufAdm, p.1 = i) ∧
        (¬ fbBufLeftCount cap buf N0 V0srv V0buf μ V ti < buf →
          ∃ p ∈ (run K).blocked, p.1 = i) := by
    let S := (Finset.range (K + 1)).filter (fun j ↦ (run j).nextArr ≤ i)
    have h0S : 0 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos K), by simp [run, fbRunSteps_zero, fbInitState_def]⟩
    set k := S.max' ⟨0, h0S⟩
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
    have hk_le : (run k).nextArr ≤ i := hk_mem.2
    have hk_ltK : k < K := by
      have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hk_mem.1)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      rw [heq, hnextK] at hk_le
      omega
    have hk1_not : k + 1 ∉ S := fun h ↦ by
      have := Finset.le_max' S (k + 1) h; omega
    have hk1_gt : i < (run (k + 1)).nextArr := by
      by_contra hle; push Not at hle
      exact hk1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
    have hstep_arr : ∃ ta, countingJumpTime μ (run k).nextArr ≠ ∞ ∧
        (countingJumpTime μ (run k).nextArr).toReal = ta ∧
        fbCmp false ta T = true ∧
        (∀ m rest, extractMinEntry (run k).active = some (m, rest) → ta ≤ m.1) ∧
        run (k + 1) = fbDoArrival cap buf V (run k) ta := by
      rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
        (strict := false) (bound := T) (st := run k) with
        ⟨_, heq⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨ta, hfi, hta, hc, hle, heq⟩
      · have hnxt : (run (k + 1)).nextArr = (run k).nextArr := by
          rw [show run (k + 1) = fbStepUntil cap buf V0buf μ V false T (run k) from rfl, heq]
        omega
      · have hnxt : (run (k + 1)).nextArr = (run k).nextArr := by
          rw [show run (k + 1) = fbStepUntil cap buf V0buf μ V false T (run k) from rfl, heq]
          cases hwait : (run k).waiting <;> simp [fbDoDeparture_def, hwait]
        omega
      · exact ⟨ta, hfi, hta, hc, hle, heq⟩
    rcases hstep_arr with ⟨ta, hfi, hta, hc, hle_act, hrun_k1⟩
    have hk_next : (run k).nextArr = i := by
      have hnxt : (run (k + 1)).nextArr = (run k).nextArr + 1 := by
        rw [hrun_k1, fbDoArrival_nextArr]
      omega
    have hta_eq : ta = (countingJumpTime μ i).toReal := by rw [← hta, hk_next]
    have hlogs_lt := fbRunSteps_logs_lt_nextArr V0srv V0buf hint hsimp hfin V false T k hfi
    have hta_nonneg : 0 ≤ ta := hta_eq ▸ ENNReal.toReal_nonneg
    have hta_leT : ta ≤ T := by simpa [fbCmp_false] using hc
    have hprefix := fbRunSteps_prefix_match_of_logs V0srv V0buf μ V (s₁ := true) (b₁ := ta)
      (s₂ := false) (b₂ := T) (fun x hx ↦ by
        rw [fbCmp_false, decide_eq_false_iff_not, not_le] at hx
        rw [fbCmp_true, decide_eq_false_iff_not, not_lt]
        exact hta_leT.trans hx.le)
      (k := k) ⟨fun e he ↦ by
          rw [fbCmp_true, decide_eq_true_eq]
          exact (hlogs_lt.1 e he).trans_eq (hk_next ▸ hta),
        fun p hp ↦ by
          rw [fbCmp_true, decide_eq_true_eq]
          exact (hlogs_lt.2.1 p hp).trans_eq (hk_next ▸ hta),
        fun p hp ↦ by
          rw [fbCmp_true, decide_eq_true_eq]
          exact (hlogs_lt.2.2.1 p hp).trans_eq (hk_next ▸ hta),
        fun p hp ↦ by
          rw [fbCmp_true, decide_eq_true_eq]
          exact (hlogs_lt.2.2.2 p hp).trans_eq (hk_next ▸ hta)⟩
    have hdone_k : fbStepIsDone μ true ta (run k) = true := by
      rw [fbStepIsDone_iff]
      refine ⟨fun p hp ↦ ?_, fun _ ↦ by simp [fbCmp_true, hta]⟩
      have hpa : ta ≤ p.1 := by
        cases hmin : extractMinEntry (run k).active with
        | none => simp [(extractMinEntry_none_iff _).mp hmin] at hp
        | some mr => exact (hle_act mr.1 mr.2 hmin).trans (extractMinEntry_min hmin p hp)
      simpa [fbCmp_true, decide_eq_false_iff_not] using hpa
    have hconst (j : ℕ) : fbRunSteps cap buf N0 V0srv V0buf μ V true ta (k + j) = run k := by
      induction j with
      | zero => exact hprefix k le_rfl
      | succ j ihj =>
        rw [← Nat.add_assoc, fbRunSteps_succ, ihj]
        exact fbStepUntil_eq_self_of_done' hdone_k
    have hfuel_le : fbFuel N0 μ ta ≤ K := by
      simp only [K, fbFuel_def, max_eq_left hta_nonneg, max_eq_left hT]
      refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.floor_mono ?_)) N0
      exact measureReal_mono (Ioc_subset_Ioc_right hta_leT) (hfin T hT).ne
    have hlt_eq_k : fbStateLt cap buf N0 V0srv V0buf μ V ta = run k := by
      have hstab := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
        (strict := true) (bound := ta) (T := ta) hta_nonneg
        (fun x hx ↦ by rw [fbCmp_true, decide_eq_true_eq] at hx; exact hx.le)
        (max k (fbFuel N0 μ ta)) (le_max_right _ _)).2
      rw [fbStateLt_def, ← hstab]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k (fbFuel N0 μ ta))
      rw [hd, hconst d]
    have hmono := fbRunSteps_logs_mono_le (cap := cap) (buf := buf) (N0 := N0)
      V0srv V0buf μ V false T (Nat.succ_le_of_lt hk_ltK)
    have hinv_k := fbRunSteps_inv (cap := cap) (buf := buf) hN0 V0srv V0buf μ V false T k
    rw [← hta_eq]
    simp only [fbSrvLeftCount_def, fbBufLeftCount_def, hlt_eq_k]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hnb ↦ ?_⟩
    · have hp_in : (i, ta) ∈ (run (k + 1)).directAdm := by
        simp only [hrun_k1, fbDoArrival_def, hs, ↓reduceIte, hk_next, List.mem_cons, true_or]
      exact ⟨(i, ta), hmono.2.1 _ hp_in, rfl⟩
    · have hnot : ¬ (run k).active.length < cap := by omega
      have hp_in : (i, ta) ∈ (run (k + 1)).bufAdm := by
        simp only [hrun_k1, fbDoArrival_def, hnot, ↓reduceIte, hs.2, hk_next, List.mem_cons,
          true_or]
      exact ⟨(i, ta), hmono.2.2.1 _ hp_in, rfl⟩
    · have hnot1 : ¬ (run k).active.length < cap := fun hlt ↦ by
        have hw0 : (run k).waiting.length = 0 := by
          by_contra hne; exact absurd (hinv_k.full_if_waiting (Nat.pos_of_ne_zero hne)) hlt.ne
        omega
      have hp_in : (i, ta) ∈ (run (k + 1)).blocked := by
        simp only [hrun_k1, fbDoArrival_def, hnot1, ↓reduceIte, hnb, hk_next, List.mem_cons,
          true_or]
      exact ⟨(i, ta), hmono.2.2.2.1 _ hp_in, rfl⟩
  have hnodup : (((run K).directAdm ++ (run K).bufAdm ++ (run K).blocked).map Prod.fst).Nodup :=
    (fbRunSteps_arr_partition V0srv V0buf μ V false T K).nodup_iff.mpr List.nodup_range
  have hdisj12 : ∀ p ∈ (run K).directAdm, ∀ q ∈ (run K).bufAdm, p.1 ≠ q.1 := fun p hp q hq h ↦ by
    rw [List.append_assoc, List.map_append, List.nodup_append] at hnodup
    exact hnodup.2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      q.1 (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, rfl⟩) h
  have hdisj13 : ∀ p ∈ (run K).directAdm, ∀ q ∈ (run K).blocked, p.1 ≠ q.1 := fun p hp q hq h ↦ by
    rw [List.append_assoc, List.map_append, List.nodup_append] at hnodup
    exact hnodup.2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      q.1 (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, rfl⟩) h
  have hdisj23 : ∀ p ∈ (run K).bufAdm, ∀ q ∈ (run K).blocked, p.1 ≠ q.1 := fun p hp q hq h ↦ by
    rw [List.map_append, List.nodup_append] at hnodup
    exact hnodup.2.2 p.1 (List.mem_map.mpr ⟨p, List.mem_append_right _ hp, rfl⟩)
      q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) h
  have hcap_st := fbState_capacity_inv (cap := cap) (buf := buf) hN0 V0srv V0buf μ V
    (countingJumpTime μ i).toReal
  refine ⟨⟨fun hp ↦ ?_, fun ⟨hi, hs⟩ ↦ (harr_step hi).1 hs⟩,
    ⟨fun hp ↦ ?_, fun ⟨hi, _, hq⟩ ↦ ?_⟩,
    ⟨fun hp ↦ ?_, fun ⟨hi, hnb⟩ ↦ (harr_step hi).2.2 hnb⟩,
    hp_sound.1, hp_sound.2.1, hp_sound.2.2⟩
  · have hi := hlt_iff (run K).directAdm (fun p hp ↦ (hinvK.arr_time_sound.1 p hp).1) hp
    refine ⟨hi, ?_⟩
    by_contra hnot
    rcases hp with ⟨p, hp, rfl⟩
    by_cases hq : fbBufLeftCount cap buf N0 V0srv V0buf μ V (countingJumpTime μ p.1).toReal < buf
    · have hcap_eq :
          fbSrvLeftCount cap buf N0 V0srv V0buf μ V (countingJumpTime μ p.1).toReal = cap :=
        le_antisymm (hcap_st.2.2.2.1) (not_lt.mp hnot)
      obtain ⟨q, hq_in, hqp⟩ := (harr_step hi).2.1 ⟨hcap_eq, hq⟩
      exact hdisj12 p hp q hq_in hqp.symm
    · obtain ⟨q, hq_in, hqp⟩ := (harr_step hi).2.2 hq
      exact hdisj13 p hp q hq_in hqp.symm
  · have hi := hlt_iff (run K).bufAdm (fun p hp ↦ (hinvK.arr_time_sound.2.1 p hp).1) hp
    refine ⟨hi, ?_, ?_⟩
    · by_contra hne
      have hs_lt : fbSrvLeftCount cap buf N0 V0srv V0buf μ V (countingJumpTime μ i).toReal < cap :=
        lt_of_le_of_ne hcap_st.2.2.2.1 hne
      obtain ⟨q, hq_in, hqi⟩ := (harr_step hi).1 hs_lt
      rcases hp with ⟨p, hp, rfl⟩
      exact hdisj12 q hq_in p hp hqi
    · by_contra hnb
      obtain ⟨q, hq_in, hqi⟩ := (harr_step hi).2.2 hnb
      rcases hp with ⟨p, hp, rfl⟩
      exact hdisj23 p hp q hq_in hqi.symm
  · by_cases hs : fbSrvLeftCount cap buf N0 V0srv V0buf μ V (countingJumpTime μ i).toReal < cap
    · exfalso
      have h0 : fbBufLeftCount cap buf N0 V0srv V0buf μ V (countingJumpTime μ i).toReal = 0 := by
        have hmul := hcap_st.2.2.2.2.2.1
        rcases mul_eq_zero.mp hmul with hz | hz
        · exact hz
        · omega
      omega
    · have hcap_eq :
          fbSrvLeftCount cap buf N0 V0srv V0buf μ V (countingJumpTime μ i).toReal = cap :=
        le_antisymm hcap_st.2.2.2.1 (not_lt.mp hs)
      exact (harr_step hi).2.1 ⟨hcap_eq, hq⟩
  · have hi := hlt_iff (run K).blocked (fun p hp ↦ (hinvK.arr_time_sound.2.2 p hp).1) hp
    refine ⟨hi, ?_⟩
    intro hlt
    rcases hp with ⟨p, hp, rfl⟩
    by_cases hs :
        fbSrvLeftCount cap buf N0 V0srv V0buf μ V (countingJumpTime μ p.1).toReal < cap
    · obtain ⟨q, hq_in, hqp⟩ := (harr_step hi).1 hs
      exact hdisj13 q hq_in p hp hqp
    · have hcap_eq :
          fbSrvLeftCount cap buf N0 V0srv V0buf μ V (countingJumpTime μ p.1).toReal = cap :=
        le_antisymm hcap_st.2.2.2.1 (not_lt.mp hs)
      obtain ⟨q, hq_in, hqp⟩ := (harr_step hi).2.1 ⟨hcap_eq, hlt⟩
      exact hdisj23 q hq_in p hp hqp

end ArrivalOrdering

end Papers.arxiv_2511_07650
