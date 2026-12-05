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
public import Papers.arxiv_2511_07650.PointProcessQueue

/-!
# Finite-Buffer Marked-Counting Integrals and Non-Promoted Emptiness

Establishes the marked-counting integral representations and non-promoted departure emptiness
property for the discrete-event FIFO $M_t/G/\text{cap}/(\text{cap}+\text{buf})$ simulator
(`arXiv:2511.07650v2`, Section 4.3):

- Marked-counting integral representations (`fb_eq_markedCountingIntegral`) of `fbDirectAdmCount`,
  `fbBufAdmCount`, `fbBlockedCount` (`\label{cor:accum-block-n}`), `fbDirectActiveCount`, and
  `fbDirectDepCount` (`\label{eq:rho^n}`–`\label{eq:D^n}`).
- Non-promoted buffer emptiness (`fbBufCount_eq_zero_of_not_prom`): every non-promoted departure
  occurs at a time `e.time` with `Q_{e.time} = 0` (`\label{eq:nu-weak}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section ArrivalIntegralsAndNonPromoted

private lemma list_fst_sum_eq_range (f : ℕ → ℝ) (m : ℕ) :
    ∀ (l : List (ℕ × ℝ)), (l.map Prod.fst).Nodup → (∀ p ∈ l, p.1 < m) →
      (l.map fun p ↦ f p.1).sum =
        ∑ i ∈ Finset.range m, if (∃ p ∈ l, p.1 = i) then f i else 0
  | [], _, _ => by simp
  | (j, x) :: xs, hnd, hm => by
    have hnd' := List.nodup_cons.mp hnd
    have hj_not : ¬ ∃ p ∈ xs, p.1 = j := fun ⟨p, hp, hpeq⟩ ↦
      hnd'.1 (List.mem_map.mpr ⟨p, hp, hpeq⟩)
    have hj_m : j ∈ Finset.range m := Finset.mem_range.mpr (hm (j, x) (by simp))
    have ih := list_fst_sum_eq_range f m xs hnd'.2 fun p hp ↦ hm p (List.mem_cons_of_mem _ hp)
    rw [List.map_cons, List.sum_cons, ih]
    have hsplit_lhs : (∑ i ∈ Finset.range m,
        if (∃ p ∈ (j, x) :: xs, p.1 = i) then f i else 0) =
        f j + ∑ i ∈ (Finset.range m).erase j,
          if (∃ p ∈ xs, p.1 = i) then f i else 0 := by
      have hj_ex : ∃ p ∈ (j, x) :: xs, p.1 = j := ⟨(j, x), by simp, rfl⟩
      rw [← Finset.add_sum_erase (Finset.range m) _ hj_m]
      simp only [hj_ex, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hi).1.symm
      have heqv : (∃ p ∈ (j, x) :: xs, p.1 = i) ↔ (∃ p ∈ xs, p.1 = i) := by
        constructor
        · rintro ⟨p, hp, rfl⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact absurd rfl hne
          · exact ⟨p, hp', rfl⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
      simp only [heqv]
    have hsplit_rhs : (∑ i ∈ Finset.range m, if (∃ p ∈ xs, p.1 = i) then f i else 0) =
        0 + ∑ i ∈ (Finset.range m).erase j, if (∃ p ∈ xs, p.1 = i) then f i else 0 := by
      rw [← Finset.add_sum_erase (Finset.range m) _ hj_m]
      simp only [hj_not, ↓reduceIte]
    rw [hsplit_lhs, hsplit_rhs, zero_add]

private lemma list_countP_cast_eq_map_sum {α : Type*} (l : List α) (q : α → Bool) :
    (l.countP q : ℝ) = (l.map fun p ↦ if q p then (1 : ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    cases q x
    · simp [ih]
    · simp [ih]; ring

private lemma list_length_cast_eq_map_sum {α : Type*} (l : List α) :
    (l.length : ℝ) = (l.map fun _ ↦ (1 : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, ih,
      add_comm]

/-- Marked-counting integral representations of `fbDirectAdmCount`, `fbBufAdmCount`,
`fbBlockedCount` (`\label{cor:accum-block-n}`), `fbDirectActiveCount` (`S_t^{n,A}`), and
`fbDirectDepCount` (`D_t^{n,A}`) (`\label{eq:rho^n}`–`\label{eq:D^n}`). -/
theorem fb_eq_markedCountingIntegral {Ω : Type*} {cap buf N0 : ℕ} (hN0 : N0 ≤ cap + buf)
    (hbuf : 0 < buf) (V0srv V0buf : ℕ → ℝ) {A : Ω → Measure ℝ} {V : ℕ → Ω → ℝ} {ω : Ω}
    (hint : ((A ω).restrict (Ioi 0)).IsIntegerValued) (hsimp : ∀ x > 0, A ω {x} ≤ 1)
    (hfin : ∀ S ≥ 0, A ω (Ioc 0 S) < ∞) {t : ℝ} (ht : 0 ≤ t) :
    let H₁ : ℝ → ℝ := fun u ↦
      if fbSrvLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω) u < cap then 1 else 0
    let H₃ : ℝ → ℝ := fun u ↦
      if fbBufLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω) u < buf then 1 else 0
    (fbDirectAdmCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω) t : ℝ) =
        ∫ p in Ioc 0 t ×ˢ univ, H₁ p.1 ∂(markedCountingMeasure A V ω) ∧
      (fbBufAdmCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω) t : ℝ) =
        ∫ p in Ioc 0 t ×ˢ univ, (H₃ p.1 - H₁ p.1) ∂(markedCountingMeasure A V ω) ∧
      (fbBlockedCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω) t : ℝ) =
        ∫ p in Ioc 0 t ×ˢ univ, (1 - H₃ p.1) ∂(markedCountingMeasure A V ω) ∧
      (fbDirectActiveCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω) t : ℝ) =
        ∫ p in Ioc 0 t ×ˢ univ, H₁ p.1 * (if t - p.1 < p.2 then (1 : ℝ) else 0)
          ∂(markedCountingMeasure A V ω) ∧
      (fbDirectDepCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω) t : ℝ) =
        ∫ p in Ioc 0 t ×ˢ univ, H₁ p.1 * (if p.2 ≤ t - p.1 then (1 : ℝ) else 0)
          ∂(markedCountingMeasure A V ω) := by
  intro H₁ H₃
  let Vω : ℕ → ℝ := fun i ↦ V i ω
  let st := fbStateAt cap buf N0 V0srv V0buf (A ω) Vω t
  let m := ⌊(A ω).real (Ioc 0 t)⌋₊
  have hpart := fbRunSteps_arr_partition (cap := cap) (buf := buf) (N0 := N0)
    V0srv V0buf (A ω) Vω false t (fbFuel N0 (A ω) t)
  have hnodup_all : ((st.directAdm ++ st.bufAdm ++ st.blocked).map Prod.fst).Nodup :=
    hpart.nodup_iff.mpr List.nodup_range
  have hnodup_d : (st.directAdm.map Prod.fst).Nodup := by
    rw [List.append_assoc, List.map_append, List.nodup_append] at hnodup_all; exact hnodup_all.1
  have hnodup_b : (st.bufAdm.map Prod.fst).Nodup := by
    rw [List.map_append, List.map_append, List.nodup_append] at hnodup_all
    exact (List.nodup_append.mp hnodup_all.1).2.1
  have hnodup_l : (st.blocked.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append] at hnodup_all; exact hnodup_all.2.1
  have hmem (i : ℕ) := fbStateAt_arr_mem_iff (cap := cap) (buf := buf) (N0 := N0) hN0 hbuf
    V0srv V0buf hint hsimp hfin Vω ht i
  have hm_d : ∀ p ∈ st.directAdm, p.1 < m := fun p hp ↦ ((hmem p.1).1.mp ⟨p, hp, rfl⟩).1
  have hm_b : ∀ p ∈ st.bufAdm, p.1 < m := fun p hp ↦ ((hmem p.1).2.1.mp ⟨p, hp, rfl⟩).1
  have hm_l : ∀ p ∈ st.blocked, p.1 < m := fun p hp ↦ ((hmem p.1).2.2.1.mp ⟨p, hp, rfl⟩).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [setIntegral_markedCountingMeasure_Ioc hint hfin ht (fun p ↦ H₁ p.1)]
    rw [fbDirectAdmCount_def]
    rw [list_length_cast_eq_map_sum, list_fst_sum_eq_range (fun _ ↦ 1) m st.directAdm hnodup_d hm_d]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_m := Finset.mem_range.mp hi
    dsimp only [H₁]
    by_cases hs : fbSrvLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω)
        (countingJumpTime (A ω) i).toReal < cap
    · have hyes : ∃ p ∈ st.directAdm, p.1 = i := (hmem i).1.mpr ⟨hi_m, hs⟩
      simp only [hyes, hs, ↓reduceIte]
    · have hno : ¬ ∃ p ∈ st.directAdm, p.1 = i := fun h ↦ hs ((hmem i).1.mp h).2
      simp only [hno, hs, ↓reduceIte]
  · rw [setIntegral_markedCountingMeasure_Ioc hint hfin ht (fun p ↦ H₃ p.1 - H₁ p.1)]
    rw [fbBufAdmCount_def]
    rw [list_length_cast_eq_map_sum, list_fst_sum_eq_range (fun _ ↦ 1) m st.bufAdm hnodup_b hm_b]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_m := Finset.mem_range.mp hi
    have hcap := fbState_capacity_inv (cap := cap) (buf := buf) hN0 V0srv V0buf (A ω)
      (fun i ↦ V i ω) (countingJumpTime (A ω) i).toReal
    dsimp only [H₁, H₃]
    by_cases h1 : fbSrvLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω)
        (countingJumpTime (A ω) i).toReal < cap
    · have hq0 : fbBufLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω)
          (countingJumpTime (A ω) i).toReal = 0 := by
        rcases mul_eq_zero.mp hcap.2.2.2.2.2.1 with hz | hz
        · exact hz
        · omega
      have h3 : fbBufLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω)
          (countingJumpTime (A ω) i).toReal < buf := hq0 ▸ hbuf
      have hno : ¬ ∃ p ∈ st.bufAdm, p.1 = i := fun h ↦ h1.ne ((hmem i).2.1.mp h).2.1
      simp only [hno, h1, h3, ↓reduceIte, sub_self]
    · have hseq : fbSrvLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω)
          (countingJumpTime (A ω) i).toReal = cap := le_antisymm hcap.2.2.2.1 (not_lt.mp h1)
      by_cases h3 : fbBufLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω)
          (countingJumpTime (A ω) i).toReal < buf
      · have hyes : ∃ p ∈ st.bufAdm, p.1 = i := (hmem i).2.1.mpr ⟨hi_m, hseq, h3⟩
        simp only [hyes, h1, h3, ↓reduceIte, sub_zero]
      · have hno : ¬ ∃ p ∈ st.bufAdm, p.1 = i := fun h ↦ h3 ((hmem i).2.1.mp h).2.2
        simp only [hno, h1, h3, ↓reduceIte, sub_self]
  · rw [setIntegral_markedCountingMeasure_Ioc hint hfin ht (fun p ↦ 1 - H₃ p.1)]
    rw [fbBlockedCount_def]
    rw [list_length_cast_eq_map_sum, list_fst_sum_eq_range (fun _ ↦ 1) m st.blocked hnodup_l hm_l]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_m := Finset.mem_range.mp hi
    dsimp only [H₃]
    by_cases h3 : fbBufLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω)
        (countingJumpTime (A ω) i).toReal < buf
    · have hno : ¬ ∃ p ∈ st.blocked, p.1 = i := fun h ↦ ((hmem i).2.2.1.mp h).2 h3
      simp only [hno, h3, ↓reduceIte, sub_self]
    · have hyes : ∃ p ∈ st.blocked, p.1 = i := (hmem i).2.2.1.mpr ⟨hi_m, h3⟩
      simp only [hyes, h3, ↓reduceIte, sub_zero]
  · rw [setIntegral_markedCountingMeasure_Ioc hint hfin ht
      (fun p ↦ H₁ p.1 * (if t - p.1 < p.2 then (1 : ℝ) else 0))]
    rw [fbDirectActiveCount_def]
    rw [list_countP_cast_eq_map_sum]
    have hmap : st.directAdm.map (fun p ↦ if decide (t < p.2 + Vω p.1) then (1 : ℝ) else 0) =
        st.directAdm.map (fun p ↦
          if t - (countingJumpTime (A ω) p.1).toReal < Vω p.1 then (1 : ℝ) else 0) := by
      refine List.map_congr_left fun p hp ↦ ?_
      have hpeq := (hmem p.1).2.2.2.1 p hp rfl
      rw [hpeq]
      dsimp only
      by_cases hlt : t < (countingJumpTime (A ω) p.1).toReal + Vω p.1
      · simp [hlt, sub_lt_iff_lt_add']
      · simp [hlt, sub_lt_iff_lt_add']
    rw [hmap, list_fst_sum_eq_range (fun i ↦ if t - (countingJumpTime (A ω) i).toReal < Vω i
        then (1 : ℝ) else 0) m st.directAdm hnodup_d hm_d]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_m := Finset.mem_range.mp hi
    dsimp only [H₁]
    by_cases hs : fbSrvLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω)
        (countingJumpTime (A ω) i).toReal < cap
    · have hyes : ∃ p ∈ st.directAdm, p.1 = i := (hmem i).1.mpr ⟨hi_m, hs⟩
      simp only [hyes, hs, ↓reduceIte, one_mul]
      rfl
    · have hno : ¬ ∃ p ∈ st.directAdm, p.1 = i := fun h ↦ hs ((hmem i).1.mp h).2
      simp only [hno, hs, ↓reduceIte]
      ring
  · rw [setIntegral_markedCountingMeasure_Ioc hint hfin ht
      (fun p ↦ H₁ p.1 * (if p.2 ≤ t - p.1 then (1 : ℝ) else 0))]
    rw [fbDirectDepCount_def]
    rw [list_countP_cast_eq_map_sum]
    have hmap : st.directAdm.map (fun p ↦ if decide (p.2 + Vω p.1 ≤ t) then (1 : ℝ) else 0) =
        st.directAdm.map (fun p ↦
          if Vω p.1 ≤ t - (countingJumpTime (A ω) p.1).toReal then (1 : ℝ) else 0) := by
      refine List.map_congr_left fun p hp ↦ ?_
      have hpeq := (hmem p.1).2.2.2.1 p hp rfl
      rw [hpeq]
      dsimp only
      by_cases hle : (countingJumpTime (A ω) p.1).toReal + Vω p.1 ≤ t
      · simp [hle, le_sub_iff_add_le']
      · simp [hle, le_sub_iff_add_le']
    rw [hmap, list_fst_sum_eq_range (fun i ↦ if Vω i ≤ t - (countingJumpTime (A ω) i).toReal
        then (1 : ℝ) else 0) m st.directAdm hnodup_d hm_d]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_m := Finset.mem_range.mp hi
    dsimp only [H₁]
    by_cases hs : fbSrvLeftCount cap buf N0 V0srv V0buf (A ω) (fun i ↦ V i ω)
        (countingJumpTime (A ω) i).toReal < cap
    · have hyes : ∃ p ∈ st.directAdm, p.1 = i := (hmem i).1.mpr ⟨hi_m, hs⟩
      simp only [hyes, hs, ↓reduceIte, one_mul]
      rfl
    · have hno : ¬ ∃ p ∈ st.directAdm, p.1 = i := fun h ↦ hs ((hmem i).1.mp h).2
      simp only [hno, hs, ↓reduceIte]
      ring

/-- If a departure record `e` in `fbStateAt ... T` does not promote any customer (`e.prom = false`),
then the buffer is empty at departure time `e.time`: `Q_{e.time} = 0` (`\label{eq:nu-weak}`). -/
theorem fbBufCount_eq_zero_of_not_prom {cap buf N0 : ℕ}
    (V0srv V0buf : ℕ → ℝ) (hV0srv_pos : ∀ r < min N0 cap, 0 < V0srv r)
    (hV0buf_pos : ∀ r, 0 < V0buf r) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) (hV_pos : ∀ i, 0 < V i) {T : ℝ}
    {e : FBDepRec} (he : e ∈ (fbStateAt cap buf N0 V0srv V0buf μ V T).depLog)
    (hnp : e.prom = false) :
    fbBufCount cap buf N0 V0srv V0buf μ V e.time = 0 := by
  let run := fbRunSteps cap buf N0 V0srv V0buf μ V false T
  have hfirst : ∀ k, e ∈ (run k).depLog →
      ∃ j < k, e ∉ (run j).depLog ∧ e ∈ (run (j + 1)).depLog := by
    intro k hk
    induction k with
    | zero => simp [run, fbRunSteps_zero, fbInitState_def] at hk
    | succ k ih =>
      by_cases hmem : e ∈ (run k).depLog
      · obtain ⟨j, hj, h1, h2⟩ := ih hmem
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · exact ⟨k, Nat.lt_succ_self k, hmem, hk⟩
  obtain ⟨k, _, hnot_k, hin_k1⟩ := hfirst (fbFuel N0 μ T) he
  rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
    (strict := false) (bound := T) (st := run k) with
    ⟨_, heq⟩ | ⟨m, rest, hmin, hc, hlt_arr, heq⟩ | ⟨ta, _, _, _, _, heq⟩
  · have hrun1 : run (k + 1) = run k := heq
    exact absurd (hrun1 ▸ hin_k1) hnot_k
  · have hstep1 : run (k + 1) = fbDoDeparture V0buf V (run k) m.1 m.2 rest := heq
    have hwait0 : (run k).waiting = [] := by
      cases hwait : (run k).waiting with
      | nil => rfl
      | cons c cs =>
        rw [hstep1, fbDoDeparture_def, hwait] at hin_k1
        rcases List.mem_cons.mp hin_k1 with rfl | hin
        · simp at hnp
        · exact absurd hin hnot_k
    have he_eq : e = ⟨m.1, m.2, false, none, 0⟩ := by
      rw [hstep1, fbDoDeparture_def, hwait0] at hin_k1
      exact (List.mem_cons.mp hin_k1).elim id fun hin ↦ absurd hin hnot_k
    have hdm : e.time = m.1 := by rw [he_eq]
    have hm_mem : m ∈ (run k).active := (extractMinEntry_perm hmin).symm.subset (by simp)
    have hd_pos : 0 < e.time := hdm ▸ fbRunSteps_active_pos V0srv V0buf hV0srv_pos hV0buf_pos
      hfin V hV_pos false T k m hm_mem
    have hd_leT : e.time ≤ T := hdm ▸ by
      simpa [fbCmp_false, decide_eq_true_eq] using hc
    have hpend := fbRunSteps_logs_le_pending (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf
      (fun r ↦ (hV0buf_pos r).le) μ V (fun i ↦ (hV_pos i).le) false T k
    let run_d := fbRunSteps cap buf N0 V0srv V0buf μ V false e.time
    have hpref_d : run_d k = run k :=
      fbRunSteps_prefix_match_of_logs V0srv V0buf μ V (s₁ := false) (b₁ := e.time)
        (s₂ := false) (b₂ := T) (fun x hx ↦ by
          simp only [fbCmp_false, decide_eq_false_iff_not, not_le] at hx ⊢
          exact hd_leT.trans_lt hx)
        (k := k) ⟨fun e' he' ↦ by
            simp only [fbCmp_false, decide_eq_true_eq]
            exact hdm ▸ (hpend.1 e' he').1 m hm_mem,
          fun p hp ↦ by
            simp only [fbCmp_false, decide_eq_true_eq]
            exact hdm ▸ (hpend.2.1 p hp).1 m hm_mem,
          fun p hp ↦ by
            simp only [fbCmp_false, decide_eq_true_eq]
            exact hdm ▸ (hpend.2.2.1 p hp).1 m hm_mem,
          fun p hp ↦ by
            simp only [fbCmp_false, decide_eq_true_eq]
            exact hdm ▸ (hpend.2.2.2 p hp).1 m hm_mem⟩
        k le_rfl
    have hstep_d : run_d (k + 1) = run (k + 1) := by
      change fbStepUntil cap buf V0buf μ V false e.time (run_d k) = _
      rw [hpref_d, hstep1]
      have hcmp_d : fbCmp false m.1 e.time = true := by
        simp [fbCmp_false, hdm]
      simp only [fbStepUntil_def, hmin]
      cases harr : countingJumpTime μ (run k).nextArr with
      | top => simp [hcmp_d]
      | coe x =>
        have hlt_x : m.1 < (x : ℝ) := by
          have := hlt_arr (by rw [harr]; exact ENNReal.coe_ne_top)
          rwa [harr, ENNReal.coe_toReal] at this
        simp [ENNReal.coe_toReal, hlt_x, hcmp_d]
    have hwait_next (n : ℕ) : (run_d (k + 1 + n)).waiting = [] ∧
        (run_d (k + 1 + n)).nextArr = (run k).nextArr := by
      induction n with
      | zero =>
        rw [Nat.add_zero, hstep_d, hstep1, fbDoDeparture_def, hwait0]
        exact ⟨rfl, rfl⟩
      | succ n ih =>
        rw [← Nat.add_assoc]
        change (fbStepUntil cap buf V0buf μ V false e.time (run_d (k + 1 + n))).waiting = [] ∧
          (fbStepUntil cap buf V0buf μ V false e.time (run_d (k + 1 + n))).nextArr =
            (run k).nextArr
        rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
          (strict := false) (bound := e.time) (st := run_d (k + 1 + n)) with
          ⟨_, heq'⟩ | ⟨m', rest', _, _, _, heq'⟩ | ⟨ta, hfi, hta, hc', _, heq'⟩
        · rw [heq']; exact ih
        · rw [heq', fbDoDeparture_def, ih.1]
          exact ⟨rfl, ih.2⟩
        · have hfi' : countingJumpTime μ (run k).nextArr ≠ ∞ := ih.2 ▸ hfi
          have hta' : (countingJumpTime μ (run k).nextArr).toReal = ta := ih.2 ▸ hta
          have hta_gt : e.time < ta := hdm ▸ (hta' ▸ hlt_arr hfi')
          have hta_le : ta ≤ e.time := by
            simpa [fbCmp_false, decide_eq_true_eq] using hc'
          exact False.elim (hta_gt.not_ge hta_le)
    let M := max (k + 1) (fbFuel N0 μ e.time)
    have hstab := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
      (strict := false) (bound := e.time) (T := e.time) hd_pos.le
      (fun x hx ↦ by simpa [fbCmp_false] using hx) M (le_max_right _ _)).2
    have hw_M : (run_d M).waiting = [] := by
      have hM : M = k + 1 + (M - (k + 1)) := (Nat.add_sub_cancel' (le_max_left _ _)).symm
      rw [hM]
      exact (hwait_next (M - (k + 1))).1
    rw [fbBufCount_def, fbStateAt_def]
    change (fbRunSteps cap buf N0 V0srv V0buf μ V false e.time
      (fbFuel N0 μ e.time)).waiting.length = 0
    rw [← hstab]
    exact congrArg List.length hw_M
  · have hrun1 : run (k + 1) = fbDoArrival cap buf V (run k) ta := heq
    have hdep_eq : (run (k + 1)).depLog = (run k).depLog := by
      rw [hrun1, fbDoArrival_def]; split_ifs <;> rfl
    exact absurd (hdep_eq ▸ hin_k1) hnot_k

end ArrivalIntegralsAndNonPromoted

end Papers.arxiv_2511_07650
