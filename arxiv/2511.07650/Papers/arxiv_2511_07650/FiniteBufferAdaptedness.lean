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

public import Papers.arxiv_2511_07650.FiniteBufferArrivals
public import Papers.arxiv_2511_07650.FiniteBufferDecomposition

/-!
# Finite-Buffer Queue Adaptedness and Left-Continuity

Establishes adaptedness and left-continuity properties for the discrete-event FIFO
$M_t/G/\text{cap}/(\text{cap}+\text{buf})$ simulator (`arXiv:2511.07650v2`, Section 4.2–4.3):

- `fbStateLtIic`, `fbSrvLeftCountIic`, `fbBufLeftCountIic`: fixed-fuel `T`-truncated left-limit
  states agreeing with `fbStateLt` on `Iic T` (`fbStateLtIic_eq_fbStateLt`).
- `fbRunSteps_eq_restrict`, `fbStateLt_eq_restrict`, `fbStateAt_eq_restrict`: adaptedness up to
  time `u ≥ 0` showing dependence only on `μ.restrict (Ioc 0 u)` and service times indexed below
  `⌊μ.real (Ioc 0 u)⌋₊`.
- `fbStateLt_eventuallyEq_lt`, `fbLeftCount_tendsto_nhdsWithin_lt`: left-continuity of
  `fbSrvLeftCount`, `fbBufLeftCount`, and their indicator processes on `(0, ∞)`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section AdaptednessAndLeftContinuity

/-- Fixed-fuel `T`-truncated left-limit state: agrees with `fbStateLt ... t` whenever `t ≤ T`
and `0 ≤ T` for an orderly locally finite measure `μ`. -/
def fbStateLtIic (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (T t : ℝ) : FBState :=
  fbRunSteps cap buf N0 V0srv V0buf μ V true t (fbFuel N0 μ T)

theorem fbStateLtIic_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (T t : ℝ) :
    fbStateLtIic cap buf N0 V0srv V0buf μ V T t =
      fbRunSteps cap buf N0 V0srv V0buf μ V true t (fbFuel N0 μ T) := rfl

/-- Fixed-fuel `T`-truncated left-limit service count. -/
def fbSrvLeftCountIic (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (T t : ℝ) : ℕ :=
  (fbStateLtIic cap buf N0 V0srv V0buf μ V T t).active.length

theorem fbSrvLeftCountIic_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (T t : ℝ) :
    fbSrvLeftCountIic cap buf N0 V0srv V0buf μ V T t =
      (fbStateLtIic cap buf N0 V0srv V0buf μ V T t).active.length := rfl

/-- Fixed-fuel `T`-truncated left-limit buffer count. -/
def fbBufLeftCountIic (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (T t : ℝ) : ℕ :=
  (fbStateLtIic cap buf N0 V0srv V0buf μ V T t).waiting.length

theorem fbBufLeftCountIic_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (T t : ℝ) :
    fbBufLeftCountIic cap buf N0 V0srv V0buf μ V T t =
      (fbStateLtIic cap buf N0 V0srv V0buf μ V T t).waiting.length := rfl

/-- `fbStateLtIic` equals `fbStateLt` whenever `t ≤ T` and `0 ≤ T`. -/
theorem fbStateLtIic_eq_fbStateLt (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (htT : t ≤ T) :
    fbStateLtIic cap buf N0 V0srv V0buf μ V T t =
      fbStateLt cap buf N0 V0srv V0buf μ V t := by
  have hmax : max t 0 ≤ T := max_le htT hT
  have hle : fbFuel N0 μ (max t 0) ≤ fbFuel N0 μ T := by
    simp only [fbFuel_def, max_eq_left (le_max_right t 0), max_eq_left hT]
    refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.floor_mono ?_)) N0
    exact measureReal_mono (Ioc_subset_Ioc_right hmax) (hfin T hT).ne
  have hfuel_eq : fbFuel N0 μ (max t 0) = fbFuel N0 μ t := by
    simp only [fbFuel_def, max_eq_left (le_max_right t 0)]
  have hstab := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
    (strict := true) (bound := t) (T := max t 0) (le_max_right t 0)
    (fun x hx ↦ by
      simp only [fbCmp_true, decide_eq_true_eq] at hx
      exact hx.le.trans (le_max_left t 0))
    (fbFuel N0 μ T) hle).2
  simpa only [fbStateLtIic, fbStateLt_def, hfuel_eq] using hstab

/-- `fbSrvLeftCountIic` equals `fbSrvLeftCount` for `t ≤ T` (`0 ≤ T`). -/
theorem fbSrvLeftCountIic_eq (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (htT : t ≤ T) :
    fbSrvLeftCountIic cap buf N0 V0srv V0buf μ V T t =
      fbSrvLeftCount cap buf N0 V0srv V0buf μ V t := by
  simp only [fbSrvLeftCountIic, fbSrvLeftCount_def,
    fbStateLtIic_eq_fbStateLt cap buf N0 V0srv V0buf hint hfin V hT htT]

/-- `fbBufLeftCountIic` equals `fbBufLeftCount` for `t ≤ T` (`0 ≤ T`). -/
theorem fbBufLeftCountIic_eq (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (htT : t ≤ T) :
    fbBufLeftCountIic cap buf N0 V0srv V0buf μ V T t =
      fbBufLeftCount cap buf N0 V0srv V0buf μ V t := by
  simp only [fbBufLeftCountIic, fbBufLeftCount_def,
    fbStateLtIic_eq_fbStateLt cap buf N0 V0srv V0buf hint hfin V hT htT]

private lemma fbRunSteps_waiting_lt {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    ∀ c ∈ (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).waiting,
      match c with
      | .init _ => True
      | .arr i => i < (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).nextArr := by
  induction k with
  | zero =>
    intro c hc
    simp only [fbRunSteps_zero, fbInitState_def, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨r, _, rfl⟩
    trivial
  | succ k ih =>
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := strict) (bound := bound)
      (st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) with
      ⟨_, heq⟩ | ⟨m, rest, _, _, _, heq⟩ | ⟨ta, _, _, _, _, heq⟩
    · simpa [fbRunSteps_succ, heq] using ih
    · rw [fbRunSteps_succ, heq]
      cases hwait : (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).waiting with
      | nil => intro c hc; simp [fbDoDeparture_def, hwait] at hc
      | cons c cs =>
        simp only [fbDoDeparture_def, hwait]
        intro c' hc'
        exact ih c' (by rw [hwait]; exact List.mem_cons_of_mem _ hc')
    · rw [fbRunSteps_succ, heq]
      intro c hc
      simp only [fbDoArrival_def] at hc ⊢
      split_ifs at hc ⊢
      · have h1 := ih c hc
        cases c with | init _ => trivial | arr i => exact Nat.lt_succ_of_lt h1
      · rcases List.mem_append.mp hc with hc' | hc'
        · have h1 := ih c hc'
          cases c with | init _ => trivial | arr i => exact Nat.lt_succ_of_lt h1
        · simp only [List.mem_singleton] at hc'
          rw [hc']; exact Nat.lt_succ_self _
      · have h1 := ih c hc
        cases c with | init _ => trivial | arr i => exact Nat.lt_succ_of_lt h1

private lemma countingJumpTime_restrict_Ioc_eq_top {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    {u : ℝ} (hu : 0 ≤ u) {i : ℕ} (hi : ⌊μ.real (Ioc 0 u)⌋₊ ≤ i) :
    countingJumpTime (μ.restrict (Ioc 0 u)) i = ∞ := by
  obtain ⟨m, hm, hmr⟩ := orderly_count_nat hint hfin hu
  have hm_eq : ⌊μ.real (Ioc 0 u)⌋₊ = m := by rw [hmr, Nat.floor_natCast]
  rw [hm_eq] at hi
  rw [countingJumpTime_def, Measure.occurrenceTime_eq_top_iff]
  intro t
  have hm_nn : Measurable Real.toNNReal := by fun_prop
  rw [Measure.map_apply hm_nn measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hm_nn),
    Measure.restrict_apply ((measurableSet_Iic.preimage hm_nn).inter measurableSet_Ioi)]
  have hsub : ((Real.toNNReal ⁻¹' Iic t) ∩ Ioi 0) ∩ Ioc 0 u ⊆ Ioc 0 u := inter_subset_right
  calc μ (((Real.toNNReal ⁻¹' Iic t) ∩ Ioi 0) ∩ Ioc 0 u)
      ≤ μ (Ioc 0 u) := measure_mono hsub
    _ = (m : ℝ≥0∞) := hm
    _ < (i + 1 : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_of_le hi

/-- Pathwise adaptedness of `fbRunSteps`: at cutoff `(strict, u)` with `u ≥ 0` and orderly `μ`,
the execution depends only on `μ.restrict (Ioc 0 u)` and `V` on `< ⌊μ.real (Ioc 0 u)⌋₊`. -/
theorem fbRunSteps_eq_restrict (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) (strict : Bool) {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    let m := ⌊μ.real (Ioc 0 u)⌋₊
    let μ' := μ.restrict (Ioc 0 u)
    let V' : ℕ → ℝ := fun i ↦ if i < m then V i else 0
    fbRunSteps cap buf N0 V0srv V0buf μ V strict u k =
      fbRunSteps cap buf N0 V0srv V0buf μ' V' strict u k ∧
      (fbRunSteps cap buf N0 V0srv V0buf μ V strict u k).nextArr ≤ m := by
  dsimp only
  set m := ⌊μ.real (Ioc 0 u)⌋₊
  set μ' := μ.restrict (Ioc 0 u)
  set V' : ℕ → ℝ := fun i ↦ if i < m then V i else 0
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl hu
  have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
  simp only [hq0, zero_add] at hshift
  induction k with
  | zero => simp [fbRunSteps_zero, fbInitState_def]
  | succ k ih =>
    rcases ih with ⟨ih_eq, ih_le⟩
    let stk := fbRunSteps cap buf N0 V0srv V0buf μ V strict u k
    have hdep_eq (d : ℝ) (kind : ActiveKind) (rest : List (ℝ × ActiveKind)) :
        fbDoDeparture V0buf V stk d kind rest = fbDoDeparture V0buf V' stk d kind rest := by
      cases hwait : stk.waiting with
      | nil => simp [fbDoDeparture_def, hwait]
      | cons c cs =>
        have hvc : custSvc V0buf V c = custSvc V0buf V' c := by
          have hc_lt := fbRunSteps_waiting_lt V0srv V0buf μ V strict u k c (by rw [hwait]; simp)
          cases c with
          | init _ => rfl
          | arr j =>
            have hjm : j < m := lt_of_lt_of_le hc_lt ih_le
            simp [custSvc_arr, V', hjm]
        simp [fbDoDeparture_def, hwait, hvc]
    rw [fbRunSteps_succ, fbRunSteps_succ, ← ih_eq]
    by_cases hlt_m : stk.nextArr < m
    · have hjt : countingJumpTime μ' stk.nextArr = countingJumpTime μ stk.nextArr :=
        hshift.1 stk.nextArr hlt_m
      have hVi : V' stk.nextArr = V stk.nextArr := by simp [V', hlt_m]
      have hstep_eq : fbStepUntil cap buf V0buf μ V strict u stk =
          fbStepUntil cap buf V0buf μ' V' strict u stk := by
        simp only [fbStepUntil_def, hjt]
        cases hdep : extractMinEntry stk.active with
        | none =>
          cases harr : countingJumpTime μ stk.nextArr with
          | top => rfl
          | coe x =>
            simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]
            split_ifs
            · simp [fbDoArrival_def, hVi]
            · rfl
        | some p =>
          cases harr : countingJumpTime μ stk.nextArr with
          | top =>
            simp only [↓reduceIte]
            split_ifs
            · exact hdep_eq _ _ _
            · rfl
          | coe x =>
            simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]
            split_ifs
            · exact hdep_eq _ _ _
            · rfl
            · simp [fbDoArrival_def, hVi]
            · rfl
      rw [← hstep_eq]
      refine ⟨rfl, ?_⟩
      rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
        (strict := strict) (bound := u) (st := stk) with
        ⟨_, heq⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩
      · rw [heq]; exact ih_le
      · rw [heq]; cases hwait : stk.waiting <;> simpa [fbDoDeparture_def, hwait] using ih_le
      · rw [heq, fbDoArrival_def]; split_ifs <;> exact Nat.succ_le_of_lt hlt_m
    · have heq_m : stk.nextArr = m := le_antisymm ih_le (not_lt.mp hlt_m)
      have hjt' : countingJumpTime μ' stk.nextArr = ∞ :=
        countingJumpTime_restrict_Ioc_eq_top hint hfin hu (heq_m ▸ le_rfl)
      have hnot_cmp : countingJumpTime μ stk.nextArr ≠ ∞ →
          fbCmp strict (countingJumpTime μ stk.nextArr).toReal u = false := fun hfi ↦ by
        have hpos : 0 < (countingJumpTime μ stk.nextArr).toReal :=
          ENNReal.toReal_pos (countingJumpTime_pos hfin _).ne' hfi
        have hgt : u < (countingJumpTime μ stk.nextArr).toReal := by
          by_contra hle
          push Not at hle
          have hmem := (hshift.2 stk.nextArr).mp ⟨hfi, hpos, hle⟩
          omega
        cases strict <;> simp [fbCmp_def, hgt, hgt.le]
      have hstep_eq : fbStepUntil cap buf V0buf μ V strict u stk =
          fbStepUntil cap buf V0buf μ' V' strict u stk := by
        simp only [fbStepUntil_def, hjt', ↓reduceIte]
        cases hdep : extractMinEntry stk.active with
        | none =>
          cases harr : countingJumpTime μ stk.nextArr with
          | top => rfl
          | coe x =>
            have hcf : fbCmp strict (x : ℝ) u = false := by
              simpa [harr] using hnot_cmp (by simp [harr])
            simp [hcf]
        | some p =>
          cases harr : countingJumpTime μ stk.nextArr with
          | top =>
            simp only [↓reduceIte]
            split_ifs
            · exact hdep_eq _ _ _
            · rfl
          | coe x =>
            have hcf : fbCmp strict (x : ℝ) u = false := by
              simpa [harr] using hnot_cmp (by simp [harr])
            simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]
            by_cases hlt : p.1.1 < (x : ℝ)
            · simp only [hlt, ↓reduceIte]
              split_ifs
              · exact hdep_eq _ _ _
              · rfl
            · have hcp : fbCmp strict p.1.1 u = false := by
                cases hcp' : fbCmp strict p.1.1 u
                · rfl
                · exact absurd (fbCmp_mono_left (not_lt.mp hlt) hcp') (by simp [hcf])
              simp only [hlt, ↓reduceIte, hcf, hcp, Bool.false_eq_true]
      rw [← hstep_eq]
      refine ⟨rfl, ?_⟩
      rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
        (strict := strict) (bound := u) (st := stk) with
        ⟨_, heq⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨ta, hfi, hta, hcm, _, heq⟩
      · rw [heq]; exact ih_le
      · rw [heq]; cases hwait : stk.waiting <;> simpa [fbDoDeparture_def, hwait] using ih_le
      · exact False.elim (Bool.false_ne_true ((hta ▸ hnot_cmp hfi).symm.trans hcm))

/-- Adaptedness identity for `fbStateLt`: depends only on `μ.restrict (Ioc 0 u)` and `V` on
indices `< ⌊μ.real (Ioc 0 u)⌋₊`. -/
theorem fbStateLt_eq_restrict (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    fbStateLt cap buf N0 V0srv V0buf μ V u =
      fbStateLt cap buf N0 V0srv V0buf (μ.restrict (Ioc 0 u))
        (fun i ↦ if i < ⌊μ.real (Ioc 0 u)⌋₊ then V i else 0) u := by
  have hreal : (μ.restrict (Ioc 0 u)).real (Ioc 0 u) = μ.real (Ioc 0 u) := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_self, measureReal_def]
  have hfuel : fbFuel N0 (μ.restrict (Ioc 0 u)) u = fbFuel N0 μ u := by
    simp [fbFuel_def, max_eq_left hu, hreal]
  simpa only [fbStateLt_def, hfuel] using
    (fbRunSteps_eq_restrict cap buf N0 V0srv V0buf hint hfin V true hu (fbFuel N0 μ u)).1

/-- Adaptedness identity for `fbStateAt`: depends only on `μ.restrict (Ioc 0 u)` and `V` on
indices `< ⌊μ.real (Ioc 0 u)⌋₊`. -/
theorem fbStateAt_eq_restrict (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    fbStateAt cap buf N0 V0srv V0buf μ V u =
      fbStateAt cap buf N0 V0srv V0buf (μ.restrict (Ioc 0 u))
        (fun i ↦ if i < ⌊μ.real (Ioc 0 u)⌋₊ then V i else 0) u := by
  have hreal : (μ.restrict (Ioc 0 u)).real (Ioc 0 u) = μ.real (Ioc 0 u) := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_self, measureReal_def]
  have hfuel : fbFuel N0 (μ.restrict (Ioc 0 u)) u = fbFuel N0 μ u := by
    simp [fbFuel_def, max_eq_left hu, hreal]
  simpa only [fbStateAt_def, hfuel] using
    (fbRunSteps_eq_restrict cap buf N0 V0srv V0buf hint hfin V false hu (fbFuel N0 μ u)).1

/-- Left-continuity of `fbStateLt` at every `t > 0`. -/
theorem fbStateLt_eventuallyEq_lt {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[<] t, fbStateLt cap buf N0 V0srv V0buf μ V s =
      fbStateLt cap buf N0 V0srv V0buf μ V t := by
  have hev := fbStateAt_eventuallyEq_lt (cap := cap) (buf := buf) (N0 := N0)
    V0srv V0buf hint hfin V ht
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨U, hU_eq, hU_open, htU⟩ := eventually_nhds_iff.mp hev
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds htU)
  let u₀ : ℝ := max 0 (t - r)
  have hu₀_lt : u₀ < t := max_lt ht (sub_lt_self t hr_pos)
  have hu₀_mem : ∀ w ∈ Ioo u₀ t, fbStateAt cap buf N0 V0srv V0buf μ V w =
      fbStateLt cap buf N0 V0srv V0buf μ V t := fun w hw ↦ by
    have hdist : dist w t < r := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hw.2)]
      have : t - r ≤ u₀ := le_max_right _ _
      linarith [hw.1]
    exact hU_eq w (hr_sub hdist) hw.2
  filter_upwards [Ioo_mem_nhdsLT hu₀_lt] with s hs
  let w : ℝ := (u₀ + s) / 2
  have hw0 : 0 ≤ w := by dsimp [w]; linarith [le_max_left 0 (t - r), hs.1]
  have hw_gt : u₀ < w := by dsimp [w]; linarith [hs.1]
  have hws : w < s := by dsimp [w]; linarith [hs.1]
  have hw_lt : w < t := hws.trans hs.2
  have hw_eq : fbStateAt cap buf N0 V0srv V0buf μ V w =
      fbStateLt cap buf N0 V0srv V0buf μ V t := hu₀_mem w ⟨hw_gt, hw_lt⟩
  let K := fbFuel N0 μ t
  have hlog_w := fbRunSteps_log_cmp (cap := cap) (buf := buf) (N0 := N0)
    V0srv V0buf μ V false w (fbFuel N0 μ w)
  change (∀ e ∈ (fbStateAt cap buf N0 V0srv V0buf μ V w).depLog, _) ∧
    (∀ p ∈ (fbStateAt cap buf N0 V0srv V0buf μ V w).directAdm, _) ∧
    (∀ p ∈ (fbStateAt cap buf N0 V0srv V0buf μ V w).bufAdm, _) ∧
    (∀ p ∈ (fbStateAt cap buf N0 V0srv V0buf μ V w).blocked, _) at hlog_w
  rw [hw_eq] at hlog_w
  have hcm (x : ℝ) : fbCmp false x w = true → fbCmp true x s = true := fun hx ↦ by
    simp only [fbCmp_false, fbCmp_true, decide_eq_true_eq] at hx ⊢
    exact hx.trans_lt hws
  have hpref := fbRunSteps_prefix_match_of_logs (cap := cap) (buf := buf) (N0 := N0)
    V0srv V0buf μ V (s₁ := true) (b₁ := s) (s₂ := true) (b₂ := t)
    (fun x hx ↦ by
      simp only [fbCmp_true, decide_eq_false_iff_not, not_lt] at hx ⊢
      exact hs.2.le.trans hx)
    (k := K)
    ⟨fun e he ↦ hcm _ (hlog_w.1 e he), fun p hp ↦ hcm _ (hlog_w.2.1 p hp),
      fun p hp ↦ hcm _ (hlog_w.2.2.1 p hp), fun p hp ↦ hcm _ (hlog_w.2.2.2 p hp)⟩
    K le_rfl
  have hs0 : 0 ≤ s := hw0.trans hws.le
  have hfuel_le : fbFuel N0 μ s ≤ K := by
    simp only [K, fbFuel_def, max_eq_left hs0, max_eq_left ht.le]
    refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.floor_mono ?_)) N0
    exact measureReal_mono (Ioc_subset_Ioc_right hs.2.le) (hfin t ht.le).ne
  have hstab := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
    (strict := true) (bound := s) (T := s) hs0
    (fun x hx ↦ by simp only [fbCmp_true, decide_eq_true_eq] at hx; exact hx.le)
    K hfuel_le).2
  simpa only [fbStateLt_def, ← hstab] using hpref

/-- Left-continuity of the indicator processes `1_{S_{s-} < cap}` and `1_{Q_{s-} < buf}` on
`(0, ∞)`. -/
theorem fbLeftCount_tendsto_nhdsWithin_lt {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    {μ : Measure ℝ} (hint : (μ.restrict (Ioi 0)).IsIntegerValued)
    (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s ↦ if fbSrvLeftCount cap buf N0 V0srv V0buf μ V s < cap then (1 : ℝ) else 0)
        (𝓝[<] t)
        (𝓝 (if fbSrvLeftCount cap buf N0 V0srv V0buf μ V t < cap then (1 : ℝ) else 0)) ∧
      Tendsto (fun s ↦ if fbBufLeftCount cap buf N0 V0srv V0buf μ V s < buf then (1 : ℝ) else 0)
        (𝓝[<] t)
        (𝓝 (if fbBufLeftCount cap buf N0 V0srv V0buf μ V t < buf then (1 : ℝ) else 0)) := by
  have hev := fbStateLt_eventuallyEq_lt (cap := cap) (buf := buf) (N0 := N0)
    V0srv V0buf hint hfin V ht
  refine ⟨tendsto_const_nhds.congr' (hev.mono fun s hs ↦
      congrArg (fun st : FBState ↦ if st.active.length < cap then (1 : ℝ) else 0) hs.symm),
    tendsto_const_nhds.congr' (hev.mono fun s hs ↦
      congrArg (fun st : FBState ↦ if st.waiting.length < buf then (1 : ℝ) else 0) hs.symm)⟩

end AdaptednessAndLeftContinuity

end Papers.arxiv_2511_07650
