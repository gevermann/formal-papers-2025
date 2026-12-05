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

public import Papers.arxiv_2511_07650.FiniteBufferQueue

/-!
# Finite-Buffer Queue Stabilization, Cutoff Prefixes, and Monotonicity

Establishes fuel stabilization, cutoff-prefix log compatibility, monotonicity, and left-limit
properties for the discrete-event FIFO finite-buffer simulator in
`Papers.«arxiv-2511.07650».FiniteBufferQueue` (`arXiv:2511.07650v2`, Section 4.2–4.3):

- Fuel stabilization `fbRunSteps_isDone`
- Cutoff-prefix log compatibility `fbRunSteps_log_cmp`, `fbRunSteps_prefix`, `fbStateAt_prefix`,
  and `fbStateLt_prefix`
- Monotonicity and increment bound `fbStateAt_monotone`
  (`0 ≤ \widehat{D}_t - \widehat{D}_s ≤ D_t - D_s`)
- Genuine left-limit equivalence `fbStateAt_eventuallyEq_lt` and `fbState_eq_zero_at_zero`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_07650

section PrefixAndMonotonicity

private def fbPot (m : ℕ) (st : FBState) : ℕ :=
  2 * (m - st.nextArr) + st.active.length + st.waiting.length

private lemma fbDoDeparture_pot (m : ℕ) (V0buf V : ℕ → ℝ) (st : FBState)
    {d : ℝ} {kind : ActiveKind} {rest : List (ℝ × ActiveKind)}
    (hmin : extractMinEntry st.active = some ((d, kind), rest)) :
    fbPot m (fbDoDeparture V0buf V st d kind rest) + 1 = fbPot m st := by
  have hlen : rest.length + 1 = st.active.length := by
    simpa [List.length_cons] using (extractMinEntry_perm hmin).length_eq.symm
  cases hwait : st.waiting with
  | nil => simp only [fbPot, fbDoDeparture_def, hwait, List.length_nil] at *; omega
  | cons c cs => simp only [fbPot, fbDoDeparture_def, hwait, List.length_cons] at *; omega

private lemma fbDoArrival_pot (cap buf m : ℕ) (V : ℕ → ℝ) (st : FBState) (ta : ℝ)
    (hlt : st.nextArr < m) :
    fbPot m (fbDoArrival cap buf V st ta) + 1 ≤ fbPot m st := by
  simp only [fbPot, fbDoArrival_def]; split_ifs <;> simp <;> omega

private lemma fbStepUntil_eq_self_of_isDone {cap buf : ℕ} {V0buf : ℕ → ℝ}
    {μ : Measure ℝ} {V : ℕ → ℝ} {strict : Bool} {bound : ℝ} {st : FBState}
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

/-- After `2 * ⌊μ.real (Ioc 0 T)⌋₊ + N0` steps, `fbRunSteps` stabilizes with
`fbStepIsDone = true`. -/
theorem fbRunSteps_isDone {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) {strict : Bool} {bound T : ℝ} (hT : 0 ≤ T)
    (hcmpT : ∀ x, fbCmp strict x bound = true → x ≤ T) :
    ∀ k ≥ fbFuel N0 μ T,
      fbStepIsDone μ strict bound (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) = true ∧
        fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k =
          fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (fbFuel N0 μ T) := by
  let m : ℕ := ⌊μ.real (Ioc 0 T)⌋₊
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl hT
  have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
  simp only [hq0, zero_add] at hshift
  have hpot0 : fbPot m (fbInitState cap N0 V0srv) ≤ fbFuel N0 μ T := by
    simp only [fbPot, fbInitState_def, List.length_map, List.length_range, Nat.sub_zero,
      fbFuel_def, max_eq_left hT]
    dsimp only [m]; omega
  have hstep_pot (k : ℕ) :
      fbStepIsDone μ strict bound (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) = true ∨
        fbPot m (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (k + 1)) + 1 ≤
          fbPot m (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) := by
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := strict) (bound := bound)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) with
      ⟨hd, _⟩ | ⟨p, rest, hmin, _, _, heq⟩ | ⟨ta, hfi, hta, hcmp, _, heq⟩
    · exact Or.inl hd
    · right; rw [fbRunSteps_succ, heq]; exact (fbDoDeparture_pot m V0buf V _ hmin).le
    · right; rw [fbRunSteps_succ, heq]
      have hpos : 0 < ta := hta ▸ ENNReal.toReal_pos (countingJumpTime_pos hfin _).ne' hfi
      have hlt : (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).nextArr < m :=
        ((hshift.2 _).mp ⟨hfi, hta ▸ hpos, hta ▸ hcmpT ta hcmp⟩).2
      exact fbDoArrival_pot cap buf m V _ ta hlt
  have hdone_at :
      fbStepIsDone μ strict bound
        (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (fbFuel N0 μ T)) = true := by
    by_contra hnot
    have hnot_lt : ∀ k ≤ fbFuel N0 μ T,
        fbStepIsDone μ strict bound
          (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) = false := fun k hk ↦ by
      by_contra htr
      have htr' := Bool.eq_true_of_not_eq_false htr
      have hconst (j : ℕ) : fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (k + j) =
          fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [← Nat.add_assoc, fbRunSteps_succ, ih]
          exact fbStepUntil_eq_self_of_isDone htr'
      have hadd := hconst (fbFuel N0 μ T - k)
      rw [Nat.add_sub_cancel' hk] at hadd
      exact hnot (hadd ▸ htr')
    have hdesc : ∀ k ≤ fbFuel N0 μ T,
        fbPot m (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) + k ≤
          fbPot m (fbInitState cap N0 V0srv) := fun k hk ↦ by
      induction k with
      | zero => simp [fbRunSteps_zero]
      | succ k ih =>
        have hstep := hstep_pot k
        rw [hnot_lt k (Nat.le_of_succ_le hk)] at hstep
        rcases hstep with hbad | hdec
        · simp at hbad
        · have := ih (Nat.le_of_succ_le hk); omega
    have hlast := hstep_pot (fbFuel N0 μ T)
    have hnot_f : fbStepIsDone μ strict bound
        (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (fbFuel N0 μ T)) = false :=
      Bool.eq_false_iff.mpr hnot
    rw [hnot_f] at hlast
    rcases hlast with hbad | hdec
    · simp at hbad
    · have := hdesc (fbFuel N0 μ T) le_rfl; omega
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => exact ⟨hdone_at, rfl⟩
  | succ j ih =>
    obtain ⟨ih_done, ih_eq⟩ := ih (Nat.le_add_right _ _)
    have hstep_eq : fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (fbFuel N0 μ T + (j + 1)) =
        fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (fbFuel N0 μ T + j) := by
      rw [← Nat.add_assoc, fbRunSteps_succ]
      exact fbStepUntil_eq_self_of_isDone ih_done
    exact ⟨hstep_eq ▸ ih_done, hstep_eq.trans ih_eq⟩

private lemma fbStepUntil_eq_of_cmp {cap buf : ℕ} {V0buf : ℕ → ℝ} {μ : Measure ℝ}
    {V : ℕ → ℝ} {s₁ s₂ : Bool} {b₁ b₂ : ℝ} (hcmp : ∀ x, fbCmp s₁ x b₁ = true → fbCmp s₂ x b₂ = true)
    {st : FBState} (hnot : fbStepIsDone μ s₁ b₁ st = false) :
    fbStepUntil cap buf V0buf μ V s₂ b₂ st = fbStepUntil cap buf V0buf μ V s₁ b₁ st := by
  rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
    (strict := s₁) (bound := b₁) (st := st) with
    ⟨hd, _⟩ | ⟨m, rest, hmin, hcm, hlt, heq⟩ | ⟨ta, hfi, hta, hcta, hle, heq⟩
  · exact absurd hd (by simp [hnot])
  · rw [heq]
    have hcm₂ := hcmp m.1 hcm
    simp only [fbStepUntil_def, hmin]
    cases harr : countingJumpTime μ st.nextArr with
    | top => simp [hcm₂]
    | coe x =>
      rw [harr, ENNReal.coe_toReal] at hlt
      simp [ENNReal.coe_toReal, hlt ENNReal.coe_ne_top, hcm₂]
  · rw [heq]
    have hcta₂ := hcmp ta hcta
    simp only [fbStepUntil_def]
    cases hdep : extractMinEntry st.active with
    | none =>
      cases harr : countingJumpTime μ st.nextArr with
      | top => exact absurd harr hfi
      | coe x =>
        rw [harr, ENNReal.coe_toReal] at hta
        simp [ENNReal.coe_toReal, hta, hcta₂]
    | some p =>
      rcases p with ⟨m, rest⟩
      have hnot_lt : ¬ m.1 < ta := not_lt.mpr (hle m rest hdep)
      cases harr : countingJumpTime μ st.nextArr with
      | top => exact absurd harr hfi
      | coe x =>
        rw [harr, ENNReal.coe_toReal] at hta
        simp [ENNReal.coe_toReal, hta, hnot_lt, hcta₂]

private lemma fbStepUntil_after_done_step {cap buf : ℕ} {V0buf : ℕ → ℝ} {μ : Measure ℝ}
    {V : ℕ → ℝ} {s₁ s₂ : Bool} {b₁ b₂ : ℝ} (hV0buf_pos : ∀ r, 0 < V0buf r) (hV_pos : ∀ i, 0 < V i)
    {st₀ st : FBState} (hdone : fbStepIsDone μ s₁ b₁ st = true)
    (hdlog : st.depLog.filter (fun e ↦ fbCmp s₁ e.time b₁) =
      st₀.depLog.filter (fun e ↦ fbCmp s₁ e.time b₁))
    (hdadm : st.directAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) =
      st₀.directAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁))
    (hbadm : st.bufAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) =
      st₀.bufAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁))
    (hblk : st.blocked.filter (fun p ↦ fbCmp s₁ p.2 b₁) =
      st₀.blocked.filter (fun p ↦ fbCmp s₁ p.2 b₁)) :
    let st' := fbStepUntil cap buf V0buf μ V s₂ b₂ st
    fbStepIsDone μ s₁ b₁ st' = true ∧
      st'.depLog.filter (fun e ↦ fbCmp s₁ e.time b₁) =
        st₀.depLog.filter (fun e ↦ fbCmp s₁ e.time b₁) ∧
      st'.directAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) =
        st₀.directAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) ∧
      st'.bufAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) =
        st₀.bufAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) ∧
      st'.blocked.filter (fun p ↦ fbCmp s₁ p.2 b₁) =
        st₀.blocked.filter (fun p ↦ fbCmp s₁ p.2 b₁) := by
  have hst := fbStepIsDone_iff.mp hdone
  rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
    (strict := s₂) (bound := b₂) (st := st) with
    ⟨_, heq⟩ | ⟨m, rest, hmin, _, _, heq⟩ | ⟨ta, hfin, hta, _, _, heq⟩
  · simpa [heq] using ⟨hdone, hdlog, hdadm, hbadm, hblk⟩
  · rw [heq]
    have hperm := extractMinEntry_perm hmin
    have hm_false := hst.1 m (hperm.symm.subset (by simp))
    have hrest_false : ∀ q ∈ rest, fbCmp s₁ q.1 b₁ = false := fun q hq ↦
      hst.1 q (hperm.symm.subset (by simp [hq]))
    cases hwait : st.waiting with
    | nil =>
      refine ⟨fbStepIsDone_iff.mpr ⟨by simpa [fbDoDeparture_def, hwait] using hrest_false,
          by simpa [fbDoDeparture_def, hwait] using hst.2⟩,
        by simp [fbDoDeparture_def, hwait, hm_false, hdlog],
        by simpa [fbDoDeparture_def, hwait] using hdadm,
        by simpa [fbDoDeparture_def, hwait] using hbadm,
        by simpa [fbDoDeparture_def, hwait] using hblk⟩
    | cons c cs =>
      have hv : 0 < custSvc V0buf V c := by
        cases c with | init r => exact hV0buf_pos r | arr i => exact hV_pos i
      have hdv_false : fbCmp s₁ (m.1 + custSvc V0buf V c) b₁ = false := by
        by_contra htr; simp only [Bool.not_eq_false] at htr
        exact Bool.false_ne_true (hm_false ▸ fbCmp_mono_left (by linarith) htr)
      refine ⟨fbStepIsDone_iff.mpr ⟨fun q hq ↦ ?_,
          by simpa [fbDoDeparture_def, hwait] using hst.2⟩,
        by simp [fbDoDeparture_def, hwait, hm_false, hdlog],
        by simpa [fbDoDeparture_def, hwait] using hdadm,
        by simpa [fbDoDeparture_def, hwait] using hbadm,
        by simpa [fbDoDeparture_def, hwait] using hblk⟩
      simp only [fbDoDeparture_def, hwait, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hdv_false
      · exact hrest_false q hq
  · rw [heq]
    have hta_false : fbCmp s₁ ta b₁ = false := hta ▸ hst.2 hfin
    have hnext_false : countingJumpTime μ (st.nextArr + 1) ≠ ∞ →
        fbCmp s₁ (countingJumpTime μ (st.nextArr + 1)).toReal b₁ = false := fun hfn ↦ by
      by_contra htr; simp only [Bool.not_eq_false] at htr
      have hmono : ta ≤ (countingJumpTime μ (st.nextArr + 1)).toReal :=
        hta ▸ (ENNReal.toReal_le_toReal hfin hfn).mpr (monotone_countingJumpTime μ (Nat.le_succ _))
      exact Bool.false_ne_true (hta_false ▸ fbCmp_mono_left hmono htr)
    by_cases hcap : st.active.length < cap
    · refine ⟨fbStepIsDone_iff.mpr ⟨fun q hq ↦ ?_,
          by simpa [fbDoArrival_def, hcap] using hnext_false⟩,
        by simpa [fbDoArrival_def, hcap] using hdlog,
        by simp [fbDoArrival_def, hcap, hta_false, hdadm],
        by simpa [fbDoArrival_def, hcap] using hbadm,
        by simpa [fbDoArrival_def, hcap] using hblk⟩
      simp only [fbDoArrival_def, hcap, ↓reduceIte, List.mem_cons] at hq
      rcases hq with rfl | hq
      · by_contra htr; simp only [Bool.not_eq_false] at htr
        exact Bool.false_ne_true (hta_false ▸ fbCmp_mono_left (by linarith [hV_pos st.nextArr]) htr)
      · exact hst.1 q hq
    · by_cases hbuf : st.waiting.length < buf
      · exact ⟨fbStepIsDone_iff.mpr ⟨by simpa [fbDoArrival_def, hcap, hbuf] using hst.1,
            by simpa [fbDoArrival_def, hcap, hbuf] using hnext_false⟩,
          by simpa [fbDoArrival_def, hcap, hbuf] using hdlog,
          by simpa [fbDoArrival_def, hcap, hbuf] using hdadm,
          by simp [fbDoArrival_def, hcap, hbuf, hta_false, hbadm],
          by simpa [fbDoArrival_def, hcap, hbuf] using hblk⟩
      · exact ⟨fbStepIsDone_iff.mpr ⟨by simpa [fbDoArrival_def, hcap, hbuf] using hst.1,
            by simpa [fbDoArrival_def, hcap, hbuf] using hnext_false⟩,
          by simpa [fbDoArrival_def, hcap, hbuf] using hdlog,
          by simpa [fbDoArrival_def, hcap, hbuf] using hdadm,
          by simpa [fbDoArrival_def, hcap, hbuf] using hbadm,
          by simp [fbDoArrival_def, hcap, hbuf, hta_false, hblk]⟩

/-- Every log record created along `fbRunSteps ... s₁ b₁ k` satisfies `fbCmp s₁ · b₁ = true`. -/
theorem fbRunSteps_log_cmp {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (s₁ : Bool) (b₁ : ℝ) (k : ℕ) :
    let st := fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ k
    (∀ e ∈ st.depLog, fbCmp s₁ e.time b₁ = true) ∧
      (∀ p ∈ st.directAdm, fbCmp s₁ p.2 b₁ = true) ∧
      (∀ p ∈ st.bufAdm, fbCmp s₁ p.2 b₁ = true) ∧
      (∀ p ∈ st.blocked, fbCmp s₁ p.2 b₁ = true) := by
  induction k with
  | zero => simp [fbRunSteps_zero, fbInitState_def]
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := s₁) (bound := b₁)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ k) with
      ⟨_, heq⟩ | ⟨m, rest, _, hcmp, _, heq⟩ | ⟨ta, _, _, hcmp, _, heq⟩
    · simp only [fbRunSteps_succ, heq]; exact ⟨h1, h2, h3, h4⟩
    · simp only [fbRunSteps_succ, heq]
      cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ k).waiting <;>
        refine ⟨fun e he ↦ ?_, by simpa [fbDoDeparture_def, hwait] using h2,
          by simpa [fbDoDeparture_def, hwait] using h3,
          by simpa [fbDoDeparture_def, hwait] using h4⟩ <;>
        · simp only [fbDoDeparture_def, hwait, List.mem_cons] at he
          rcases he with rfl | he; exacts [hcmp, h1 e he]
    · simp only [fbRunSteps_succ, heq, fbDoArrival_def]
      split_ifs <;> refine ⟨h1, ?_, ?_, ?_⟩
      · exact fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hcmp) (h2 p)
      · exact h3
      · exact h4
      · exact h2
      · exact fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hcmp) (h3 p)
      · exact h4
      · exact h2
      · exact h3
      · exact fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hcmp) (h4 p)

/-- Cutoff-prefix equivalence: when `fbCmp s₁ · b₁ → fbCmp s₂ · b₂`, the stabilized `(s₁, b₁)`
logs equal the `(s₂, b₂)` logs filtered by `fbCmp s₁ · b₁`. -/
theorem fbRunSteps_prefix {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (hV0buf_pos : ∀ r, 0 < V0buf r) (hV_pos : ∀ i, 0 < V i)
    {s₁ s₂ : Bool} {b₁ b₂ : ℝ} (K : ℕ)
    (hcmp : ∀ x, fbCmp s₁ x b₁ = true → fbCmp s₂ x b₂ = true) :
    let st₁ := fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ K
    let st₂ := fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ K
    st₁.depLog = st₂.depLog.filter (fun e ↦ fbCmp s₁ e.time b₁) ∧
      st₁.directAdm = st₂.directAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) ∧
      st₁.bufAdm = st₂.bufAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) ∧
      st₁.blocked = st₂.blocked.filter (fun p ↦ fbCmp s₁ p.2 b₁) := by
  have hinv (k : ℕ) :
      let r₁ := fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ k
      let r₂ := fbRunSteps cap buf N0 V0srv V0buf μ V s₂ b₂ k
      r₂ = r₁ ∨ (fbStepIsDone μ s₁ b₁ r₁ = true ∧ fbStepIsDone μ s₁ b₁ r₂ = true ∧
        r₂.depLog.filter (fun e ↦ fbCmp s₁ e.time b₁) =
          r₁.depLog.filter (fun e ↦ fbCmp s₁ e.time b₁) ∧
        r₂.directAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) =
          r₁.directAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) ∧
        r₂.bufAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) =
          r₁.bufAdm.filter (fun p ↦ fbCmp s₁ p.2 b₁) ∧
        r₂.blocked.filter (fun p ↦ fbCmp s₁ p.2 b₁) =
          r₁.blocked.filter (fun p ↦ fbCmp s₁ p.2 b₁)) := by
    induction k with
    | zero => left; rfl
    | succ k ih =>
      rcases ih with heq | ⟨hd₁, hd₂, hl, hda, hba, hbl⟩
      · by_cases hdone : fbStepIsDone μ s₁ b₁ (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ k) = true
        · right
          have hpres := fbStepUntil_after_done_step (cap := cap) (buf := buf) (V0buf := V0buf)
            (μ := μ) (V := V) (s₂ := s₂) (b₂ := b₂) hV0buf_pos hV_pos hdone rfl rfl rfl rfl
          rw [fbRunSteps_succ, fbRunSteps_succ, fbStepUntil_eq_self_of_isDone hdone, heq]
          exact ⟨hdone, hpres⟩
        · left
          rw [fbRunSteps_succ, fbRunSteps_succ, heq]
          exact fbStepUntil_eq_of_cmp hcmp (Bool.eq_false_iff.mpr hdone)
      · right
        have hpres := fbStepUntil_after_done_step (cap := cap) (buf := buf) (V0buf := V0buf)
          (μ := μ) (V := V) (s₂ := s₂) (b₂ := b₂) hV0buf_pos hV_pos hd₂ hl hda hba hbl
        rw [fbRunSteps_succ, fbRunSteps_succ, fbStepUntil_eq_self_of_isDone hd₁]
        exact ⟨hd₁, hpres⟩
  have hlog := fbRunSteps_log_cmp (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf μ V s₁ b₁ K
  have hflt1 : (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ K).depLog.filter
      (fun e ↦ fbCmp s₁ e.time b₁) = (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ K).depLog :=
    List.filter_eq_self.mpr hlog.1
  have hflt2 : (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ K).directAdm.filter
      (fun p ↦ fbCmp s₁ p.2 b₁) = (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ K).directAdm :=
    List.filter_eq_self.mpr hlog.2.1
  have hflt3 : (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ K).bufAdm.filter
      (fun p ↦ fbCmp s₁ p.2 b₁) = (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ K).bufAdm :=
    List.filter_eq_self.mpr hlog.2.2.1
  have hflt4 : (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ K).blocked.filter
      (fun p ↦ fbCmp s₁ p.2 b₁) = (fbRunSteps cap buf N0 V0srv V0buf μ V s₁ b₁ K).blocked :=
    List.filter_eq_self.mpr hlog.2.2.2
  rcases hinv K with heq | ⟨_, _, hl, hda, hba, hbl⟩
  · exact ⟨heq ▸ hflt1.symm, heq ▸ hflt2.symm, heq ▸ hflt3.symm, heq ▸ hflt4.symm⟩
  · exact ⟨hflt1.symm.trans hl.symm, hflt2.symm.trans hda.symm,
      hflt3.symm.trans hba.symm, hflt4.symm.trans hbl.symm⟩

/-- Cutoff-prefix identity directly on `fbStateAt`: for `0 ≤ s ≤ t`, `fbStateAt ... s` logs are
the `(· ≤ s)` filters of `fbStateAt ... t` logs. -/
theorem fbStateAt_prefix {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) (hV0buf_pos : ∀ r, 0 < V0buf r) (hV_pos : ∀ i, 0 < V i)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (fbStateAt cap buf N0 V0srv V0buf μ V s).depLog =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (fun e ↦ fbCmp false e.time s) ∧
    (fbStateAt cap buf N0 V0srv V0buf μ V s).directAdm =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).directAdm.filter (fun p ↦ fbCmp false p.2 s) ∧
    (fbStateAt cap buf N0 V0srv V0buf μ V s).bufAdm =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).bufAdm.filter (fun p ↦ fbCmp false p.2 s) ∧
    (fbStateAt cap buf N0 V0srv V0buf μ V s).blocked =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).blocked.filter (fun p ↦ fbCmp false p.2 s) := by
  have hlt := hs.trans hst
  have hle : fbFuel N0 μ s ≤ fbFuel N0 μ t := by
    simp only [fbFuel_def, max_eq_left hs, max_eq_left hlt]
    refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.floor_mono ?_)) N0
    exact measureReal_mono (Ioc_subset_Ioc_right hst) (hfin t hlt).ne
  have hst_s := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
    (strict := false) (bound := s) (T := s) hs
    (fun x hx ↦ by rw [fbCmp_false, decide_eq_true_eq] at hx; exact hx)
    (fbFuel N0 μ t) hle).2
  have hpr := fbRunSteps_prefix (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf μ V
    hV0buf_pos hV_pos (s₁ := false) (s₂ := false) (b₁ := s) (b₂ := t) (fbFuel N0 μ t)
    (fun x hx ↦ by
      simp only [fbCmp_false, decide_eq_true_eq] at hx ⊢
      exact hx.trans hst)
  simp only [fbStateAt_def]
  rw [← hst_s]
  exact hpr

/-- Cutoff-prefix identity between `fbStateLt ... t` and `fbStateAt ... T` when `0 ≤ t ≤ T`. -/
theorem fbStateLt_prefix {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) (hV0buf_pos : ∀ r, 0 < V0buf r) (hV_pos : ∀ i, 0 < V i)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    (fbStateLt cap buf N0 V0srv V0buf μ V t).depLog =
      (fbStateAt cap buf N0 V0srv V0buf μ V T).depLog.filter (fun e ↦ fbCmp true e.time t) ∧
    (fbStateLt cap buf N0 V0srv V0buf μ V t).directAdm =
      (fbStateAt cap buf N0 V0srv V0buf μ V T).directAdm.filter (fun p ↦ fbCmp true p.2 t) ∧
    (fbStateLt cap buf N0 V0srv V0buf μ V t).bufAdm =
      (fbStateAt cap buf N0 V0srv V0buf μ V T).bufAdm.filter (fun p ↦ fbCmp true p.2 t) ∧
    (fbStateLt cap buf N0 V0srv V0buf μ V t).blocked =
      (fbStateAt cap buf N0 V0srv V0buf μ V T).blocked.filter (fun p ↦ fbCmp true p.2 t) := by
  have hT : 0 ≤ T := ht.trans htT
  have hle : fbFuel N0 μ t ≤ fbFuel N0 μ T := by
    simp only [fbFuel_def, max_eq_left ht, max_eq_left hT]
    refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.floor_mono ?_)) N0
    exact measureReal_mono (Ioc_subset_Ioc_right htT) (hfin T hT).ne
  have hst_t := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
    (strict := true) (bound := t) (T := t) ht
    (fun x hx ↦ by rw [fbCmp_true, decide_eq_true_eq] at hx; exact hx.le)
    (fbFuel N0 μ T) hle).2
  have hpr := fbRunSteps_prefix (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf μ V
    hV0buf_pos hV_pos (s₁ := true) (s₂ := false) (b₁ := t) (b₂ := T) (fbFuel N0 μ T)
    (fun x hx ↦ by
      simp only [fbCmp_true, fbCmp_false, decide_eq_true_eq] at hx ⊢
      exact hx.le.trans htT)
  simp only [fbStateLt_def, fbStateAt_def]
  rw [← hst_t]
  exact hpr

/-- Monotonicity of `fbDepCount`, `fbPromCount`, `fbDirectAdmCount`, `fbBufAdmCount`,
`fbBlockedCount`, and increment domination `0 ≤ \widehat{D}_t - \widehat{D}_s ≤ D_t - D_s`. -/
theorem fbStateAt_monotone {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) (hV0buf_pos : ∀ r, 0 < V0buf r) (hV_pos : ∀ i, 0 < V i) :
    MonotoneOn (fun t ↦ (fbDepCount cap buf N0 V0srv V0buf μ V t : ℝ)) (Ici 0) ∧
      MonotoneOn (fun t ↦ (fbPromCount cap buf N0 V0srv V0buf μ V t : ℝ)) (Ici 0) ∧
      MonotoneOn (fun t ↦ (fbDirectAdmCount cap buf N0 V0srv V0buf μ V t : ℝ)) (Ici 0) ∧
      MonotoneOn (fun t ↦ (fbBufAdmCount cap buf N0 V0srv V0buf μ V t : ℝ)) (Ici 0) ∧
      MonotoneOn (fun t ↦ (fbBlockedCount cap buf N0 V0srv V0buf μ V t : ℝ)) (Ici 0) ∧
      ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
        (fbPromCount cap buf N0 V0srv V0buf μ V t : ℝ) -
          (fbPromCount cap buf N0 V0srv V0buf μ V s : ℝ) ≤
          (fbDepCount cap buf N0 V0srv V0buf μ V t : ℝ) -
            (fbDepCount cap buf N0 V0srv V0buf μ V s : ℝ) := by
  have hpref {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :=
    fbStateAt_prefix (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
      hV0buf_pos hV_pos hs hst
  have hcount_sub (l : List FBDepRec) (p : FBDepRec → Bool) :
      l.countP (fun e ↦ p e && e.prom) ≤ l.countP p := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons]
      cases p x <;> cases x.prom <;> simp <;> omega
  refine ⟨fun s hs t _ hst ↦ ?_, fun s hs t _ hst ↦ ?_, fun s hs t _ hst ↦ ?_,
    fun s hs t _ hst ↦ ?_, fun s hs t _ hst ↦ ?_, fun {s t} hs hst ↦ ?_⟩
  · simp only [fbDepCount_def]; rw [(hpref hs hst).1]
    exact_mod_cast List.length_filter_le _ _
  · simp only [fbPromCount_def]; rw [(hpref hs hst).1, List.countP_filter]
    exact_mod_cast List.countP_mono_left fun e _ ↦ by
      simp only [Bool.and_eq_true]; exact fun h ↦ h.1
  · simp only [fbDirectAdmCount_def]; rw [(hpref hs hst).2.1]
    exact_mod_cast List.length_filter_le _ _
  · simp only [fbBufAdmCount_def]; rw [(hpref hs hst).2.2.1]
    exact_mod_cast List.length_filter_le _ _
  · simp only [fbBlockedCount_def]; rw [(hpref hs hst).2.2.2]
    exact_mod_cast List.length_filter_le _ _
  · rw [fbPromCount_def, fbPromCount_def, fbDepCount_def, fbDepCount_def,
      (hpref hs hst).1, List.countP_filter]
    have hsplit_len (l : List FBDepRec) (p : FBDepRec → Bool) :
        l.length = (l.filter p).length + l.countP (fun e ↦ !p e) := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.countP_cons]
        cases p x <;> simp <;> omega
    have hsplit_cnt (l : List FBDepRec) (p : FBDepRec → Bool) :
        l.countP (·.prom) = l.countP (fun e ↦ p e && e.prom) +
          l.countP (fun e ↦ !p e && e.prom) := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.countP_cons]; cases p x <;> cases x.prom <;> simp <;> omega
    set l := (fbStateAt cap buf N0 V0srv V0buf μ V t).depLog
    set p : FBDepRec → Bool := fun e ↦ fbCmp false e.time s
    have h1 := hsplit_len l p
    have h2 := hsplit_cnt l p
    have h3 : l.countP (fun e ↦ !p e && e.prom) ≤ l.countP (fun e ↦ !p e) := hcount_sub l _
    have h4 : l.countP (fun e ↦ e.prom && p e) = l.countP (fun e ↦ p e && e.prom) := by
      congr 1; ext e; exact Bool.and_comm _ _
    have hnat : l.countP (·.prom) - l.countP (fun e ↦ e.prom && p e) ≤
        l.length - (l.filter p).length := by omega
    have hle1 : l.countP (fun e ↦ e.prom && p e) ≤ l.countP (·.prom) := by
      rw [h4]
      exact List.countP_mono_left fun e _ ↦ by simp only [Bool.and_eq_true]; exact fun h ↦ h.2
    have hle2 : (l.filter p).length ≤ l.length := List.length_filter_le _ _
    have hr := (Nat.cast_le (α := ℝ)).mpr hnat
    rwa [Nat.cast_sub hle1, Nat.cast_sub hle2] at hr

/-- Genuine left-limit property for `t > 0`: `fbStateAt ... s = fbStateLt ... t` eventually as
`s ↑ t`. -/
theorem fbStateAt_eventuallyEq_lt {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[<] t, fbStateAt cap buf N0 V0srv V0buf μ V s =
      fbStateLt cap buf N0 V0srv V0buf μ V t := by
  let K : ℕ := fbFuel N0 μ t
  have hdone_t := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
    (strict := true) (bound := t) ht.le
    (fun x hx ↦ by rw [fbCmp_true, decide_eq_true_eq] at hx; exact hx.le)
    K le_rfl).1
  have hlog_t := fbRunSteps_log_cmp (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf μ V true t K
  let st_lt := fbStateLt cap buf N0 V0srv V0buf μ V t
  have hmax_lt : ∃ a < t, 0 ≤ a ∧
      (∀ e ∈ st_lt.depLog, e.time ≤ a) ∧
      (∀ i ∈ Finset.range st_lt.nextArr, countingJumpTime μ i ≠ ∞ ∧
        (countingJumpTime μ i).toReal ≤ a) := by
    let S : Finset ℝ := insert 0
      ((st_lt.depLog.map (·.time)).toFinset ∪
        (Finset.range st_lt.nextArr).image (fun i ↦ (countingJumpTime μ i).toReal))
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
    let a := S.max' hS_ne
    have ha_nn : 0 ≤ a := Finset.le_max' S 0 (Finset.mem_insert_self 0 _)
    have ha_lt : a < t := by
      rw [Finset.max'_lt_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ht
      · rcases Finset.mem_union.mp hx with hx | hx
        · rw [List.mem_toFinset, List.mem_map] at hx
          rcases hx with ⟨e, he, rfl⟩
          exact decide_eq_true_eq.mp (hlog_t.1 e he)
        · rw [Finset.mem_image] at hx
          rcases hx with ⟨i, hi, rfl⟩
          have harr_lt : ∀ k (st : FBState), st = fbRunSteps cap buf N0 V0srv V0buf μ V true t k →
              ∀ j < st.nextArr, countingJumpTime μ j ≠ ∞ ∧
                (countingJumpTime μ j).toReal < t := by
            intro k st hst
            induction k generalizing st with
            | zero => simp [hst, fbRunSteps_zero, fbInitState_def]
            | succ k ih =>
              subst hst
              rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
                (strict := true) (bound := t)
                (st := fbRunSteps cap buf N0 V0srv V0buf μ V true t k) with
                ⟨_, heq⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨ta, hfi, hta, hcmp, _, heq⟩
              · rw [fbRunSteps_succ, heq]; exact ih _ rfl
              · rw [fbRunSteps_succ, heq]
                cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V true t k).waiting <;>
                  simpa [fbDoDeparture_def, hwait] using ih _ rfl
              · rw [fbRunSteps_succ, heq]
                have hnext : (fbDoArrival cap buf V
                    (fbRunSteps cap buf N0 V0srv V0buf μ V true t k) ta).nextArr =
                    (fbRunSteps cap buf N0 V0srv V0buf μ V true t k).nextArr + 1 :=
                  fbDoArrival_nextArr _ _ _ _ _
                rw [hnext]
                intro j hj
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
                · exact ih _ rfl j hj'
                · exact ⟨hfi, hta.symm ▸ decide_eq_true_eq.mp hcmp⟩
          exact (harr_lt K st_lt rfl i (Finset.mem_range.mp hi)).2
    refine ⟨a, ha_lt, ha_nn, fun e he ↦ Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)))),
      fun i hi ↦ ?_⟩
    have harr_fin : ∀ k (st : FBState), st = fbRunSteps cap buf N0 V0srv V0buf μ V true t k →
        ∀ j < st.nextArr, countingJumpTime μ j ≠ ∞ := by
      intro k st hst
      induction k generalizing st with
      | zero => simp [hst, fbRunSteps_zero, fbInitState_def]
      | succ k ih =>
        subst hst
        rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
          (strict := true) (bound := t)
          (st := fbRunSteps cap buf N0 V0srv V0buf μ V true t k) with
          ⟨_, heq⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨ta, hfi, _, _, _, heq⟩
        · rw [fbRunSteps_succ, heq]; exact ih _ rfl
        · rw [fbRunSteps_succ, heq]
          cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V true t k).waiting <;>
            simpa [fbDoDeparture_def, hwait] using ih _ rfl
        · rw [fbRunSteps_succ, heq]
          have hnext : (fbDoArrival cap buf V
              (fbRunSteps cap buf N0 V0srv V0buf μ V true t k) ta).nextArr =
              (fbRunSteps cap buf N0 V0srv V0buf μ V true t k).nextArr + 1 :=
            fbDoArrival_nextArr _ _ _ _ _
          rw [hnext]; intro j hj
          exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (ih _ rfl j) (fun he ↦ he ▸ hfi)
    exact ⟨harr_fin K st_lt rfl i (Finset.mem_range.mp hi),
      Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hi)))⟩
  obtain ⟨a, hat, ha0, ha_dep, ha_arr⟩ := hmax_lt
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  have hs0 : 0 ≤ s := ha0.trans hs.1.le
  have hleK : fbFuel N0 μ s ≤ K := by
    simp only [K, fbFuel_def, max_eq_left hs0, max_eq_left ht.le]
    refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.floor_mono ?_)) N0
    exact measureReal_mono (Ioc_subset_Ioc_right hs.2.le) (hfin t ht.le).ne
  have hmono_step (k : ℕ) :
      let st := fbRunSteps cap buf N0 V0srv V0buf μ V true t k
      let st' := fbRunSteps cap buf N0 V0srv V0buf μ V true t (k + 1)
      (∀ e ∈ st.depLog, e ∈ st'.depLog) ∧ st.nextArr ≤ st'.nextArr := by
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := true) (bound := t)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V true t k) with
      ⟨_, heq⟩ | ⟨m, rest, _, _, _, heq⟩ | ⟨ta, _, _, _, _, heq⟩
    · simp [fbRunSteps_succ, heq]
    · refine ⟨fun e he ↦ ?_, ?_⟩
      · cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V true t k).waiting <;>
          simp [fbRunSteps_succ, heq, fbDoDeparture_def, hwait, he]
      · cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V true t k).waiting <;>
          simp [fbRunSteps_succ, heq, fbDoDeparture_def, hwait]
    · refine ⟨fun e he ↦ ?_, ?_⟩
      · simp only [fbRunSteps_succ, heq, fbDoArrival_depLog]; exact he
      · simp only [fbRunSteps_succ, heq, fbDoArrival_nextArr]; exact Nat.le_succ _
  have hmono_le : ∀ k₁ k₂, k₁ ≤ k₂ →
      (∀ e ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V true t k₁).depLog,
        e ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V true t k₂).depLog) ∧
      (fbRunSteps cap buf N0 V0srv V0buf μ V true t k₁).nextArr ≤
        (fbRunSteps cap buf N0 V0srv V0buf μ V true t k₂).nextArr := by
    intro k₁ k₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact ⟨fun e he ↦ he, le_rfl⟩
    | succ d ih =>
      have hs := hmono_step (k₁ + d)
      exact ⟨fun e he ↦ hs.1 e (ih.1 e he), ih.2.trans hs.2⟩
  have hrun_eq (k : ℕ) (hk : k ≤ K) :
      fbRunSteps cap buf N0 V0srv V0buf μ V false s k =
        fbRunSteps cap buf N0 V0srv V0buf μ V true t k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      rw [fbRunSteps_succ, fbRunSteps_succ, ih']
      set stk := fbRunSteps cap buf N0 V0srv V0buf μ V true t k
      by_cases hdone : fbStepIsDone μ true t stk = true
      · have hconst (j : ℕ) : fbRunSteps cap buf N0 V0srv V0buf μ V true t (k + j) = stk := by
          induction j with
          | zero => rfl
          | succ j ihj =>
            rw [← Nat.add_assoc, fbRunSteps_succ, ihj]
            exact fbStepUntil_eq_self_of_isDone hdone
        have hst_eq : stk = st_lt := by
          have hK := hconst (K - k)
          rw [Nat.add_sub_cancel' (Nat.le_of_succ_le hk)] at hK
          exact hK.symm
        have hdone_s : fbStepIsDone μ false s stk = true := by
          rw [hst_eq, fbStepIsDone_iff]
          have hst_done := fbStepIsDone_iff.mp hdone_t
          refine ⟨fun p hp ↦ ?_, fun hfin ↦ ?_⟩
          · have hfp := hst_done.1 p hp
            rw [fbCmp_true, decide_eq_false_iff_not, not_lt] at hfp
            rw [fbCmp_false, decide_eq_false_iff_not, not_le]
            exact hs.2.trans_le hfp
          · have hfa := hst_done.2 hfin
            rw [fbCmp_true, decide_eq_false_iff_not, not_lt] at hfa
            rw [fbCmp_false, decide_eq_false_iff_not, not_le]
            exact hs.2.trans_le hfa
        have hst1 : fbStepUntil cap buf V0buf μ V false s stk = stk :=
          fbStepUntil_eq_self_of_isDone hdone_s
        have hst2 : fbStepUntil cap buf V0buf μ V true t stk = stk :=
          fbStepUntil_eq_self_of_isDone hdone
        rw [hst1, hst2]
      · have hnot : fbStepIsDone μ true t stk = false := Bool.eq_false_iff.mpr hdone
        have hle_K : k + 1 ≤ K := hk
        rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
          (strict := true) (bound := t) (st := stk) with
          ⟨hd, _⟩ | ⟨m, rest, hmin, _, hlt_arr, heq⟩ | ⟨ta, hfi, hta, _, hle_dep, heq⟩
        · simp [hd] at hnot
        · have hm_in_lt : ∃ e ∈ st_lt.depLog, e.time = m.1 := by
            rcases hwait : stk.waiting with _ | ⟨c, cs⟩
            · refine ⟨⟨m.1, m.2, false, none, 0⟩, (hmono_le (k + 1) K hle_K).1 _ ?_, rfl⟩
              rw [fbRunSteps_succ, heq]; simp [fbDoDeparture_def, hwait]
            · refine ⟨⟨m.1, m.2, true, some c, custSvc V0buf V c⟩,
                (hmono_le (k + 1) K hle_K).1 _ ?_, rfl⟩
              rw [fbRunSteps_succ, heq]; simp [fbDoDeparture_def, hwait]
          rcases hm_in_lt with ⟨e, he, hem⟩
          have hm_le_s : m.1 ≤ s := hem ▸ (ha_dep e he).trans hs.1.le
          have hcmp_s : fbCmp false m.1 s = true := by
            rw [fbCmp_false, decide_eq_true_eq]; exact hm_le_s
          rw [heq]
          simp only [fbStepUntil_def, hmin]
          cases harr : countingJumpTime μ stk.nextArr with
          | top => simp [hcmp_s]
          | coe x =>
            rw [harr, ENNReal.coe_toReal] at hlt_arr
            have hlt' : m.1 < (x : ℝ) := hlt_arr ENNReal.coe_ne_top
            simp [ENNReal.coe_toReal, hlt', hcmp_s]
        · have hnext_le : stk.nextArr + 1 ≤ st_lt.nextArr := by
            have h1 : (fbDoArrival cap buf V stk ta).nextArr = stk.nextArr + 1 :=
              fbDoArrival_nextArr _ _ _ _ _
            rw [← h1, ← heq]
            exact (hmono_le (k + 1) K hle_K).2
          have hta_le_s : ta ≤ s :=
            (hta ▸ (ha_arr stk.nextArr (Finset.mem_range.mpr (by omega))).2).trans hs.1.le
          have hcmp_s : fbCmp false ta s = true := by
            rw [fbCmp_false, decide_eq_true_eq]; exact hta_le_s
          rw [heq]
          simp only [fbStepUntil_def]
          cases hdep : extractMinEntry stk.active with
          | none =>
            cases h : countingJumpTime μ stk.nextArr with
            | top => exact absurd h hfi
            | coe x =>
              rw [h, ENNReal.coe_toReal] at hta
              simp [ENNReal.coe_toReal, hta, hcmp_s]
          | some p =>
            rcases p with ⟨m, rest⟩
            have hta_le_m : ta ≤ m.1 := hle_dep m rest hdep
            have hnot_lt : ¬ m.1 < ta := not_lt.mpr hta_le_m
            cases h : countingJumpTime μ stk.nextArr with
            | top => exact absurd h hfi
            | coe x =>
              rw [h, ENNReal.coe_toReal] at hta
              simp [ENNReal.coe_toReal, hta, hnot_lt, hcmp_s]
  have hstab := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
    (strict := false) (bound := s) (T := s) hs0
    (fun x hx ↦ by rw [fbCmp_false, decide_eq_true_eq] at hx; exact hx) K hleK).2
  simp only [fbStateAt_def, fbStateLt_def]
  rw [← hstab, hrun_eq K le_rfl]

/-- At `t = 0`, if all initial in-service remaining times are strictly positive, then
`fbStateAt ... 0 = fbInitState cap N0 V0srv`, so `D_0 = \widehat{D}_0 = 0`, `S_0 = min N0 cap`,
and `Q_0 = N0 - cap`. -/
theorem fbStateAt_zero {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    (hV0srv_pos : ∀ r < min N0 cap, 0 < V0srv r) {μ : Measure ℝ}
    (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ) :
    fbStateAt cap buf N0 V0srv V0buf μ V 0 = fbInitState cap N0 V0srv := by
  have hdone : fbStepIsDone μ false 0 (fbInitState cap N0 V0srv) = true := by
    rw [fbStepIsDone_iff]
    refine ⟨fun p hp ↦ ?_, fun hfin0 ↦ ?_⟩
    · simp only [fbInitState_def, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨r, hr, rfl⟩
      simpa [fbCmp_false, decide_eq_false_iff_not] using hV0srv_pos r hr
    · have hpos := ENNReal.toReal_pos (countingJumpTime_pos hfin 0).ne' hfin0
      rw [fbInitState_def, fbCmp_false, decide_eq_false_iff_not]
      simpa using hpos
  have hconst (k : ℕ) : fbRunSteps cap buf N0 V0srv V0buf μ V false 0 k =
      fbInitState cap N0 V0srv := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [fbRunSteps_succ, ih]
      exact fbStepUntil_eq_self_of_isDone hdone
  exact hconst (fbFuel N0 μ 0)

end PrefixAndMonotonicity

end Papers.arxiv_2511_07650
