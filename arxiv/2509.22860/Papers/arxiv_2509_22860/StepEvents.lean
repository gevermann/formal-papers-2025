module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2509_22860.ScheduleInvariants

import Mathlib.Tactic.Linarith

/-!
# Liveness, Step-Trigger Events, and Harmonic-Mean Batch Lower Bounds

Liveness of `ctrlTrace` under fair worker arrivals, monotonicity and round/phase properties of
`stepEvent`, and universal lower bounds on per-step batch sizes and `harmonicBatch` /
`infHarmonicBatch` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_22860.exists_iter_ge`,
  `Papers.arxiv_2509_22860.ctrlTrace_iter_stepEvent`,
  `Papers.arxiv_2509_22860.ctrlTrace_iter_stepEvent_succ`,
  `Papers.arxiv_2509_22860.strictMono_stepEvent`,
  `Papers.arxiv_2509_22860.card_stepTableEvents`,
  `Papers.arxiv_2509_22860.batchSize_round_start_le`,
  `Papers.arxiv_2509_22860.max_le_harmonicBatch`,
  `Papers.arxiv_2509_22860.batchSize_pos`,
  `Papers.arxiv_2509_22860.max_le_infHarmonicBatch`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 3–5 (iteration triggers, harmonic-mean threshold
  condition `B^k ≥ max 1 s_min`, and intra-round batch growth).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

/-! ### Liveness and `stepEvent` API -/

section LivenessAndStepEvent

private theorem exists_count_ge_of_fair {n : ℕ} {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (e₀ M : ℕ) (i : Fin n) :
    ∃ E ≥ e₀, M ≤ ((Finset.Ico e₀ E).filter (fun e ↦ arrival e = i)).card := by
  induction M with
  | zero => exact ⟨e₀, le_rfl, Nat.zero_le _⟩
  | succ m ih =>
    rcases ih with ⟨E, hE, hm⟩
    rcases (isFairArrival_iff.1 hfair) E i with ⟨e, hEe, he⟩
    refine ⟨e + 1, hE.trans (hEe.trans (Nat.le_succ e)), ?_⟩
    have hsub : insert e ((Finset.Ico e₀ E).filter (fun t ↦ arrival t = i)) ⊆
        (Finset.Ico e₀ (e + 1)).filter (fun t ↦ arrival t = i) := by
      intro t ht
      rcases Finset.mem_insert.1 ht with hte | ht
      · subst hte; exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hE.trans hEe, by omega⟩, he⟩
      · obtain ⟨hI, ha⟩ := Finset.mem_filter.1 ht
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hI
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, ha⟩
    have hnot : e ∉ (Finset.Ico e₀ E).filter (fun t ↦ arrival t = i) := fun hmem ↦ by
      have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hmem).1).2; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard; omega

private theorem harmonicMean_const {n : ℕ} (hn : 0 < n) {M : ℕ} (hM : 0 < M) :
    harmonicMean (fun _ : Fin n ↦ M) = (M : ℝ) := by
  rw [harmonicMean_of_pos hn (fun _ ↦ hM)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ hn0]

private theorem exists_iter_strict_advance {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (e₀ : ℕ) :
    ∃ e ≥ e₀, (ctrlTrace arrival sMin e₀).iter < (ctrlTrace arrival sMin (e + 1)).iter := by
  by_contra hno; push Not at hno
  have hconst : ∀ e ≥ e₀, (ctrlTrace arrival sMin e).iter = (ctrlTrace arrival sMin e₀).iter := by
    intro e he; refine le_antisymm ?_ (monotone_ctrlTrace_iter arrival sMin he)
    rcases eq_or_lt_of_le he with rfl | hlt
    · exact le_rfl
    · obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0); exact hno e' (by omega)
  by_cases hp1 : (ctrlTrace arrival sMin e₀).phase1 = true
  · have hphase1_all : ∀ e ≥ e₀, (ctrlTrace arrival sMin e).phase1 = true := fun e he ↦ by
      rw [ctrlTrace_phase1_iff_mod_eq_zero hn, hconst e he, ← ctrlTrace_phase1_iff_mod_eq_zero hn]
      exact hp1
    have hbatch_ge : ∀ t ≥ e₀, ∀ i : Fin n,
        ((Finset.Ico e₀ t).filter (fun e ↦ arrival e = i)).card ≤
          (ctrlTrace arrival sMin t).batch i := by
      intro t ht; induction t, ht using Nat.le_induction with
      | base => intro i; simp
      | succ t hte ih =>
        intro i; have hpt := hphase1_all t hte
        have hstep_eq := (hconst (t + 1) (hte.trans (Nat.le_succ t))).trans (hconst t hte).symm
        have hnot_ready : phase1Ready sMin
            (Function.update (ctrlTrace arrival sMin t).batch (arrival t)
              ((ctrlTrace arrival sMin t).batch (arrival t) + 1)) = false := by
          by_contra hr; have hrt := Bool.eq_true_of_not_eq_false hr
          rw [ctrlTrace_succ, ctrlStep_def] at hstep_eq; dsimp only at hstep_eq
          simp only [hpt, hrt, ↓reduceIte] at hstep_eq
          split_ifs at hstep_eq <;> (dsimp only at hstep_eq; omega)
        have hbt : (ctrlTrace arrival sMin (t + 1)).batch i =
            Function.update (ctrlTrace arrival sMin t).batch (arrival t)
              ((ctrlTrace arrival sMin t).batch (arrival t) + 1) i := by
          rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
          simp only [hpt, hnot_ready, Bool.false_eq_true, ↓reduceIte]
        have hIco : Finset.Ico e₀ (t + 1) = insert t (Finset.Ico e₀ t) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot_t : t ∉ (Finset.Ico e₀ t).filter (fun e ↦ arrival e = i) := fun hm ↦ by
          have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hm).1).2; omega
        rw [hbt, hIco, Finset.filter_insert]
        by_cases hij : arrival t = i
        · subst hij; simpa [Finset.card_insert_of_notMem hnot_t] using ih _
        · simpa [hij, Ne.symm hij] using ih i
    set M := Nat.ceil (max 1 sMin)
    have hM_pos : 0 < M := Nat.ceil_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left 1 sMin))
    choose E _ hE_cnt using fun i : Fin n ↦ exists_count_ge_of_fair hfair e₀ M i
    set Emax := max e₀ (Finset.univ.sup E)
    have hEmax_ge : e₀ ≤ Emax := le_max_left _ _
    have hbatch_M : ∀ i : Fin n, M ≤ (ctrlTrace arrival sMin Emax).batch i := fun i ↦ by
      have hEi : E i ≤ Emax := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
      have hsub : (Finset.Ico e₀ (E i)).filter (fun e ↦ arrival e = i) ⊆
          (Finset.Ico e₀ Emax).filter (fun e ↦ arrival e = i) := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
        exact ⟨⟨hx.1.1, hx.1.2.trans_le hEi⟩, hx.2⟩
      exact (hE_cnt i).trans ((Finset.card_le_card hsub).trans (hbatch_ge Emax hEmax_ge i))
    set b' := Function.update (ctrlTrace arrival sMin Emax).batch (arrival Emax)
      ((ctrlTrace arrival sMin Emax).batch (arrival Emax) + 1) with hb'
    have hhm_ge : max 1 sMin ≤ harmonicMean b' :=
      (Nat.le_ceil _).trans ((harmonicMean_const hn hM_pos).symm.le.trans
        ((harmonicMean_mono hn hbatch_M).trans (harmonicMean_le_update hn _ _)))
    have hready : phase1Ready sMin b' = true := phase1Ready_eq_true_iff.2 hhm_ge
    have hstep_it : (ctrlTrace arrival sMin (Emax + 1)).iter =
        (ctrlTrace arrival sMin Emax).iter + 1 := by
      rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
      simp only [hphase1_all Emax hEmax_ge, ← hb', hready, ↓reduceIte]
      split_ifs <;> rfl
    have := hconst (Emax + 1) (hEmax_ge.trans (Nat.le_succ _))
    have := hconst Emax hEmax_ge; omega
  · have hp2 : (ctrlTrace arrival sMin e₀).phase1 = false := Bool.eq_false_iff.2 hp1
    have hphase2_all : ∀ e ≥ e₀, (ctrlTrace arrival sMin e).phase1 = false := fun e he ↦ by
      rw [ctrlTrace_phase1_eq_false_iff hn, hconst e he, ← ctrlTrace_phase1_eq_false_iff hn]
      exact hp2
    have hact_eq : ∀ e ≥ e₀,
        (ctrlTrace arrival sMin e).activeSet = (ctrlTrace arrival sMin e₀).activeSet := by
      intro e he
      induction e, he using Nat.le_induction with
      | base => rfl
      | succ e hle ih =>
        have hpe := hphase2_all e hle
        have hstep_eq :
            (ctrlTrace arrival sMin (e + 1)).iter = (ctrlTrace arrival sMin e).iter := by
          rw [hconst (e + 1) (hle.trans (Nat.le_succ e)), hconst e hle]
        rw [ctrlTrace_succ, ctrlStep_def] at hstep_eq ⊢; dsimp only at hstep_eq ⊢
        by_cases hj : arrival e ∈ (ctrlTrace arrival sMin e).activeSet
        · simp only [hpe, Bool.false_eq_true, ↓reduceIte, hj] at hstep_eq
          split_ifs at hstep_eq <;> (dsimp only at hstep_eq; omega)
        · simp only [hpe, Bool.false_eq_true, ↓reduceIte, hj]
          exact ih
    obtain ⟨j, hj⟩ := ctrlTrace_activeSet_nonempty_of_phase2 hn hp2
    rcases (isFairArrival_iff.1 hfair) e₀ j with ⟨e, he, hje⟩
    have hj_e : arrival e ∈ (ctrlTrace arrival sMin e).activeSet := by
      rw [hje, hact_eq e he]; exact hj
    have hstep_it :
        (ctrlTrace arrival sMin (e + 1)).iter = (ctrlTrace arrival sMin e).iter + 1 := by
      rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
      simp only [hphase2_all e he, Bool.false_eq_true, ↓reduceIte, hj_e]
      split_ifs <;> rfl
    have := hconst (e + 1) (he.trans (Nat.le_succ e))
    have := hconst e he; omega

theorem exists_iter_ge {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) :
    ∃ e : ℕ, k + 1 ≤ (ctrlTrace arrival sMin (e + 1)).iter := by
  induction k with
  | zero =>
    rcases exists_iter_strict_advance hn hfair sMin 0 with ⟨e, _, hlt⟩
    simp only [ctrlTrace_zero, initCtrl_iter] at hlt; exact ⟨e, hlt⟩
  | succ k ih =>
    rcases ih with ⟨e₁, he₁⟩
    rcases exists_iter_strict_advance hn hfair sMin (e₁ + 1) with ⟨e, _, hlt⟩
    exact ⟨e, by omega⟩

private theorem ctrlTrace_iter_stepEvent_le {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    (ctrlTrace arrival sMin (stepEvent arrival sMin k)).iter ≤ k := by
  rcases Nat.eq_zero_or_pos (stepEvent arrival sMin k) with h0 | hpos
  · simp [h0]
  · set m := stepEvent arrival sMin k - 1
    have hm_add : m + 1 = stepEvent arrival sMin k := Nat.sub_add_cancel hpos
    have hnot : ¬ k + 1 ≤ (ctrlTrace arrival sMin (m + 1)).iter := fun h ↦ by
      have := Nat.sInf_le (s := {e : ℕ | k + 1 ≤ (ctrlTrace arrival sMin (e + 1)).iter}) h
      rw [← stepEvent_def] at this; omega
    rw [← hm_add]; omega

theorem ctrlTrace_iter_stepEvent_succ {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) :
    (ctrlTrace arrival sMin (stepEvent arrival sMin k + 1)).iter = k + 1 := by
  have hmem : k + 1 ≤ (ctrlTrace arrival sMin (stepEvent arrival sMin k + 1)).iter := by
    rw [stepEvent_def]
    exact Nat.sInf_mem (s := {e : ℕ | k + 1 ≤ (ctrlTrace arrival sMin (e + 1)).iter})
      (exists_iter_ge hn hfair sMin k)
  have hle := ctrlTrace_iter_stepEvent_le arrival sMin k
  have hstep := ctrlTrace_iter_succ_le arrival sMin (stepEvent arrival sMin k)
  omega

theorem ctrlTrace_iter_stepEvent {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) :
    (ctrlTrace arrival sMin (stepEvent arrival sMin k)).iter = k := by
  have hsucc := ctrlTrace_iter_stepEvent_succ hn hfair sMin k
  have hle := ctrlTrace_iter_stepEvent_le arrival sMin k
  have hstep := ctrlTrace_iter_succ_le arrival sMin (stepEvent arrival sMin k)
  omega

theorem ctrlTrace_iter_le_iff {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (e k : ℕ) :
    (ctrlTrace arrival sMin e).iter ≤ k ↔ e ≤ stepEvent arrival sMin k := by
  constructor
  · intro hle; by_contra hlt
    have hmon := monotone_ctrlTrace_iter arrival sMin (by omega : stepEvent arrival sMin k + 1 ≤ e)
    dsimp only at hmon
    rw [ctrlTrace_iter_stepEvent_succ hn hfair sMin k] at hmon; omega
  · intro he
    calc (ctrlTrace arrival sMin e).iter
        ≤ (ctrlTrace arrival sMin (stepEvent arrival sMin k)).iter :=
          monotone_ctrlTrace_iter arrival sMin he
      _ = k := ctrlTrace_iter_stepEvent hn hfair sMin k

theorem lt_ctrlTrace_iter_iff {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (e k : ℕ) :
    k < (ctrlTrace arrival sMin e).iter ↔ stepEvent arrival sMin k < e := by
  rw [← not_le, ← not_le, ctrlTrace_iter_le_iff hn hfair]

theorem strictMono_stepEvent {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) : StrictMono (stepEvent arrival sMin) := by
  intro k₁ k₂ hlt
  have h1 : (ctrlTrace arrival sMin (stepEvent arrival sMin k₁ + 1)).iter ≤ k₂ := by
    rw [ctrlTrace_iter_stepEvent_succ hn hfair sMin k₁]; omega
  have h2 := (ctrlTrace_iter_le_iff hn hfair sMin _ k₂).1 h1; omega

theorem ctrlTrace_round_stepEvent {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) :
    (ctrlTrace arrival sMin (stepEvent arrival sMin k)).round = k / n := by
  rw [ctrlTrace_round_eq_iter_div hn, ctrlTrace_iter_stepEvent hn hfair]

theorem ctrlTrace_phase1_stepEvent_iff {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) :
    (ctrlTrace arrival sMin (stepEvent arrival sMin k)).phase1 = true ↔ k % n = 0 := by
  rw [ctrlTrace_phase1_iff_mod_eq_zero hn, ctrlTrace_iter_stepEvent hn hfair]

theorem ctrlTrace_phase1_stepEvent_eq_false {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {k : ℕ} (hk : k % n ≠ 0) :
    (ctrlTrace arrival sMin (stepEvent arrival sMin k)).phase1 = false :=
  (ctrlTrace_phase1_eq_false_iff hn arrival sMin _).2 (by
    rwa [ctrlTrace_iter_stepEvent hn hfair])

theorem arrival_stepEvent_mem_activeSet {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {k : ℕ} (hk : k % n ≠ 0) :
    arrival (stepEvent arrival sMin k) ∈
      (ctrlTrace arrival sMin (stepEvent arrival sMin k)).activeSet := by
  by_contra hnot
  have hp2 := ctrlTrace_phase1_stepEvent_eq_false hn hfair sMin hk
  have hsucc := ctrlTrace_iter_stepEvent_succ hn hfair sMin k
  have hit := ctrlTrace_iter_stepEvent hn hfair sMin k
  rw [ctrlTrace_succ, ctrlStep_def] at hsucc; dsimp only at hsucc
  simp only [hp2, Bool.false_eq_true, ↓reduceIte, hnot] at hsucc; omega

theorem phase1Ready_batchSize_of_mod_eq_zero {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {k : ℕ} (hk : k % n = 0) :
    phase1Ready sMin (batchSize arrival sMin k) = true := by
  by_contra hnot
  have hf : phase1Ready sMin (batchSize arrival sMin k) = false := Bool.eq_false_iff.2 hnot
  have hp1 := (ctrlTrace_phase1_stepEvent_iff hn hfair sMin k).2 hk
  have hsucc := ctrlTrace_iter_stepEvent_succ hn hfair sMin k
  have hit := ctrlTrace_iter_stepEvent hn hfair sMin k
  rw [batchSize_def] at hf
  rw [ctrlTrace_succ, ctrlStep_def] at hsucc; dsimp only at hsucc
  simp only [hp1, hf, Bool.false_eq_true, ↓reduceIte] at hsucc; omega

theorem ctrlTrace_round_start_succ {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (r : ℕ)
    (hp2 : (ctrlTrace arrival sMin (stepEvent arrival sMin (r * n) + 1)).phase1 = false) :
    (ctrlTrace arrival sMin (stepEvent arrival sMin (r * n) + 1)).batch =
        batchSize arrival sMin (r * n) ∧
      (ctrlTrace arrival sMin (stepEvent arrival sMin (r * n) + 1)).activeSet =
        (Finset.univ : Finset (Fin n)).erase (arrival (stepEvent arrival sMin (r * n))) ∧
      (ctrlTrace arrival sMin (stepEvent arrival sMin (r * n) + 1)).evalIter =
        (ctrlTrace arrival sMin (stepEvent arrival sMin (r * n))).evalIter := by
  have hp1 := (ctrlTrace_phase1_stepEvent_iff hn hfair sMin (r * n)).2 (Nat.mul_mod_left r n)
  have hready := phase1Ready_batchSize_of_mod_eq_zero hn hfair sMin (Nat.mul_mod_left r n)
  rw [batchSize_def] at hready ⊢
  rw [ctrlTrace_succ, ctrlStep_def] at hp2 ⊢; dsimp only at hp2 ⊢
  simp only [hp1, hready, ↓reduceIte] at hp2 ⊢
  by_cases hrem :
      (Finset.univ : Finset (Fin n)).erase (arrival (stepEvent arrival sMin (r * n))) = ∅
  · simp [hrem] at hp2
  · simp [hrem]

end LivenessAndStepEvent

/-! ### Batch Sizes, Harmonic Means, and Table Events -/

section BatchAndHarmonic

theorem card_stepTableEvents {n : ℕ} (hn : 0 < n) (arrival : ℕ → Fin n) (sMin : ℝ)
    (k : ℕ) (i : Fin n) :
    (stepTableEvents arrival sMin k i).card = batchSize arrival sMin k i := by
  rw [stepTableEvents_def, batchSize_def]
  set ek := stepEvent arrival sMin k
  have hnot : ek ∉ (ctrlTrace arrival sMin ek).tableEvents (arrival ek) :=
    fun h ↦ Nat.lt_irrefl ek (mem_ctrlTrace_tableEvents hn h).1
  exact card_update_insert (card_ctrlTrace_tableEvents hn arrival sMin ek) hnot i

theorem mem_stepTableEvents {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n} {sMin : ℝ}
    {k e : ℕ} {i : Fin n} (he : e ∈ stepTableEvents arrival sMin k i) :
    e ≤ stepEvent arrival sMin k ∧ arrival e = i := by
  rw [stepTableEvents_def] at he
  by_cases hij : i = arrival (stepEvent arrival sMin k)
  · subst hij; simp only [Function.update_self, Finset.mem_insert] at he
    rcases he with rfl | he
    · exact ⟨le_rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_ctrlTrace_tableEvents hn he; exact ⟨h1.le, h2⟩
  · simp only [Function.update_of_ne hij] at he
    obtain ⟨h1, h2⟩ := mem_ctrlTrace_tableEvents hn he; exact ⟨h1.le, h2⟩

theorem mod_ne_zero_of_between_mul {n r x : ℕ} (hlo : r * n < x) (hhi : x < (r + 1) * n) :
    x % n ≠ 0 := by
  intro hmod
  have hdm := Nat.div_add_mod x n
  rw [hmod, add_zero, mul_comm] at hdm
  have : r < x / n := by nlinarith
  have : x / n < r + 1 := by nlinarith
  omega

theorem mod_ne_zero_in_round_phase2 {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {k : ℕ} :
    ∀ e, stepEvent arrival sMin ((k / n) * n) + 1 ≤ e → e ≤ stepEvent arrival sMin k →
      (ctrlTrace arrival sMin e).iter % n ≠ 0 := by
  intro e h1 h2
  have hlo : (k / n) * n < (ctrlTrace arrival sMin e).iter := by
    have hmon := monotone_ctrlTrace_iter arrival sMin h1; dsimp only at hmon
    rw [ctrlTrace_iter_stepEvent_succ hn hfair sMin ((k / n) * n)] at hmon; omega
  have hhi : (ctrlTrace arrival sMin e).iter < (k / n + 1) * n := by
    have hmon := monotone_ctrlTrace_iter arrival sMin h2; dsimp only at hmon
    rw [ctrlTrace_iter_stepEvent hn hfair sMin k] at hmon
    have hdm := Nat.div_add_mod k n; have hmod := Nat.mod_lt k hn; nlinarith
  exact mod_ne_zero_of_between_mul hlo hhi

theorem batchSize_round_start_le {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) (i : Fin n) :
    batchSize arrival sMin ((k / n) * n) i ≤ batchSize arrival sMin k i := by
  by_cases hk : k = (k / n) * n
  · rw [← hk]
  · have hlt : (k / n) * n < k := by
      have hdm := Nat.div_add_mod k n; rw [mul_comm] at hdm; omega
    have h12 : stepEvent arrival sMin ((k / n) * n) + 1 ≤ stepEvent arrival sMin k :=
      strictMono_stepEvent hn hfair sMin hlt
    have hmr := mod_ne_zero_in_round_phase2 hn hfair sMin (k := k)
    have hp2_s := (ctrlTrace_phase1_eq_false_iff hn arrival sMin _).2 (hmr _ le_rfl h12)
    have hmono := (ctrlTrace_phase2_range hn h12 hmr).1 i
    rw [(ctrlTrace_round_start_succ hn hfair sMin (k / n) hp2_s).1] at hmono
    refine hmono.trans ?_
    rw [batchSize_def]
    by_cases hij : i = arrival (stepEvent arrival sMin k)
    · subst hij; simp
    · simp [hij]

theorem max_le_harmonicBatch {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) :
    max 1 sMin ≤ harmonicBatch arrival sMin k := by
  rw [harmonicBatch_apply]
  by_cases hk : k % n = 0
  · exact phase1Ready_eq_true_iff.1 (phase1Ready_batchSize_of_mod_eq_zero hn hfair sMin hk)
  · refine (ctrlTrace_harmonicMean_of_phase2 hn
      (ctrlTrace_phase1_stepEvent_eq_false hn hfair sMin hk)).trans ?_
    rw [batchSize_def]; exact harmonicMean_le_update hn _ _

theorem one_le_harmonicBatch {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) :
    1 ≤ harmonicBatch arrival sMin k :=
  (le_max_left 1 sMin).trans (max_le_harmonicBatch hn hfair sMin k)

theorem batchSize_pos {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) (i : Fin n) :
    0 < batchSize arrival sMin k i :=
  (one_le_harmonicMean_iff hn).1 (by
    simpa [harmonicBatch_apply] using one_le_harmonicBatch hn hfair sMin k) i

theorem one_le_batchSize {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) (i : Fin n) :
    1 ≤ batchSize arrival sMin k i :=
  batchSize_pos hn hfair sMin k i

theorem max_le_infHarmonicBatch {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) :
    max 1 sMin ≤ infHarmonicBatch arrival sMin :=
  le_infHarmonicBatch (max_le_harmonicBatch hn hfair sMin)

theorem one_le_infHarmonicBatch {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) :
    1 ≤ infHarmonicBatch arrival sMin :=
  (le_max_left 1 sMin).trans (max_le_infHarmonicBatch hn hfair sMin)

end BatchAndHarmonic

end Papers.arxiv_2509_22860

end
