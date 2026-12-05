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


public import Papers.arxiv_2509_22860.StepEvents

import Mathlib.Tactic.Linarith

/-!
# Bounded Delay, Round Event Partitions, and Phase Completion Criteria

Proof of the uniform `2n - 2` delay bound (Lemma 4.1), bijection of worker updates within each
round, pairwise disjointness of `stepTableEvents` across workers and rounds, and sufficient
arrival-count criteria for Phase-1 and Phase-2 completion under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_22860.evalIterAt_eq_zero_of_lt`,
  `Papers.arxiv_2509_22860.evalIterAt_bounds_of_ge`,
  `Papers.arxiv_2509_22860.evalIterAt_le_round_start`,
  `Papers.arxiv_2509_22860.iterDelay_le`,
  `Papers.arxiv_2509_22860.existsUnique_round_stepEvent_arrival`,
  `Papers.arxiv_2509_22860.batchSize_zero_eq_card_filter`,
  `Papers.arxiv_2509_22860.batchSize_round_start_eq_card_filter`,
  `Papers.arxiv_2509_22860.disjoint_stepTableEvents_of_ne`,
  `Papers.arxiv_2509_22860.disjoint_stepTableEvents_of_round_lt`,
  `Papers.arxiv_2509_22860.disjoint_stepTableEvents_of_lt_round_start`,
  `Papers.arxiv_2509_22860.stepEvent_round_start_le_of_count`,
  `Papers.arxiv_2509_22860.stepEvent_round_end_le_of_arrivals`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 4, Lemma `lemma:delay` (bounded delay `δ_i^k ≤ 2n - 2`),
  and Section 5 / Appendix B.3 (round structure, table event disjointness, and phase completion).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

/-! ### Bounded Delay and Round Bijection of Worker Updates -/

section BoundedDelay

theorem evalIterAt_eq_zero_of_lt {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {k : ℕ} (hk : k < n) (i : Fin n) :
    evalIterAt arrival sMin k i = 0 := by
  rw [evalIterAt_def]
  exact ctrlTrace_evalIter_of_round_zero hn
    (by rw [ctrlTrace_round_stepEvent hn hfair, Nat.div_eq_of_lt hk]) i

theorem iterDelay_eq_self_of_lt {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {k : ℕ} (hk : k < n) (i : Fin n) :
    iterDelay arrival sMin k i = k := by
  rw [iterDelay_apply, evalIterAt_eq_zero_of_lt hn hfair sMin hk, Nat.sub_zero]

theorem evalIterAt_bounds_of_ge {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {k : ℕ} (hk : n ≤ k) (i : Fin n) :
    (k / n - 1) * n + 1 ≤ evalIterAt arrival sMin k i ∧
      evalIterAt arrival sMin k i ≤ (k / n) * n := by
  rw [evalIterAt_def]
  have hr : 0 < (ctrlTrace arrival sMin (stepEvent arrival sMin k)).round := by
    rw [ctrlTrace_round_stepEvent hn hfair]; exact Nat.div_pos hk hn
  simpa [ctrlTrace_round_stepEvent hn hfair] using ctrlTrace_evalIter_bounds hn hr i

theorem injective_evalIterAt_of_ge {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {k : ℕ} (hk : n ≤ k) :
    Function.Injective (evalIterAt arrival sMin k) := by
  rw [evalIterAt_def]; exact injective_ctrlTrace_evalIter hn
    (by rw [ctrlTrace_round_stepEvent hn hfair]; exact Nat.div_pos hk hn)

theorem evalIterAt_le_round_start {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) (i : Fin n) :
    evalIterAt arrival sMin k i ≤ k - k % n := by
  have hmul : (k / n) * n = k - k % n := by
    have hdm := Nat.div_add_mod k n; rw [mul_comm] at hdm; omega
  by_cases hk : k < n
  · rw [evalIterAt_eq_zero_of_lt hn hfair sMin hk]; exact Nat.zero_le _
  · rw [← hmul]; exact (evalIterAt_bounds_of_ge hn hfair sMin (Nat.le_of_not_lt hk) i).2

/-- Uniform bounded-delay guarantee: every worker's gradient delay satisfies `δ_i^k ≤ 2n - 2`. -/
theorem iterDelay_le {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) (i : Fin n) :
    iterDelay arrival sMin k i ≤ 2 * n - 2 := by
  rw [iterDelay_apply]
  by_cases hk : k < n
  · rw [evalIterAt_eq_zero_of_lt hn hfair sMin hk, Nat.sub_zero]; omega
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    have hlo := (evalIterAt_bounds_of_ge hn hfair sMin hge i).1
    have hdm := Nat.div_add_mod k n; have hmod := Nat.mod_lt k hn
    have hsub : (k / n - 1) * n + n = (k / n) * n := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.div_pos hge hn)]
    rw [mul_comm] at hdm; omega

theorem evalIterAt_eq_round_start {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) :
    evalIterAt arrival sMin k = evalIterAt arrival sMin ((k / n) * n) := by
  by_cases hk : k = (k / n) * n
  · rw [← hk]
  · have hlt : (k / n) * n < k := by have hdm := Nat.div_add_mod k n; rw [mul_comm] at hdm; omega
    have h12 := strictMono_stepEvent hn hfair sMin hlt
    have hmr := mod_ne_zero_in_round_phase2 hn hfair sMin (k := k)
    have hp2_s := (ctrlTrace_phase1_eq_false_iff hn arrival sMin _).2 (hmr _ le_rfl h12)
    rw [evalIterAt_def, evalIterAt_def]; exact (ctrlTrace_phase2_range hn h12 hmr).2.2.trans
      (ctrlTrace_round_start_succ hn hfair sMin (k / n) hp2_s).2.2

theorem arrival_stepEvent_evalIterAt_pred {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {r : ℕ} (hr : 0 < r) (i : Fin n) :
    arrival (stepEvent arrival sMin (evalIterAt arrival sMin (r * n) i - 1)) = i := by
  have hbounds := evalIterAt_bounds_of_ge hn hfair sMin (Nat.le_mul_of_pos_left n hr) i
  rw [Nat.mul_div_cancel _ hn] at hbounds
  have hpos : 0 < (ctrlTrace arrival sMin (stepEvent arrival sMin (r * n))).evalIter i := by
    rw [← evalIterAt_def]; omega
  obtain ⟨e', _, hit, hsucc, harr⟩ :=
    exists_evalIter_source hn hpos
  rw [← evalIterAt_def] at hit hsucc; set m := evalIterAt arrival sMin (r * n) i - 1
  have hle := (ctrlTrace_iter_le_iff hn hfair sMin e' m).1 hit.le
  have hgt := (lt_ctrlTrace_iter_iff hn hfair sMin (e' + 1) m).1 (by omega)
  have heq : e' = stepEvent arrival sMin m := by omega
  rwa [← heq]

theorem round_stepEvent_arrival_iff {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {r m : ℕ} (hr : 0 < r)
    (hlo : (r - 1) * n ≤ m) (hhi : m < r * n) (i : Fin n) :
    arrival (stepEvent arrival sMin m) = i ↔ evalIterAt arrival sMin (r * n) i = m + 1 := by
  have hge : n ≤ r * n := Nat.le_mul_of_pos_left n hr
  have hbounds : ∀ j : Fin n,
      (r - 1) * n + 1 ≤ evalIterAt arrival sMin (r * n) j ∧
        evalIterAt arrival sMin (r * n) j ≤ r * n := fun j ↦ by
    simpa [Nat.mul_div_cancel _ hn] using evalIterAt_bounds_of_ge hn hfair sMin hge j
  have hadd_rn : (r - 1) * n + n = r * n := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hr]
  let φ : Fin n → Fin n := fun j ↦
    ⟨evalIterAt arrival sMin (r * n) j - 1 - (r - 1) * n, by have := hbounds j; omega⟩
  have hφ_inj : Function.Injective φ := fun j₁ j₂ heq ↦ by
    have hval := congrArg Fin.val heq
    dsimp only [φ] at hval
    have := hbounds j₁; have := hbounds j₂
    exact injective_evalIterAt_of_ge hn hfair sMin hge (by omega)
  obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.1 hφ_inj ⟨m - (r - 1) * n, by omega⟩
  have hj_eq : evalIterAt arrival sMin (r * n) j = m + 1 := by
    have hval := congrArg Fin.val hj
    dsimp only [φ] at hval
    have := hbounds j; omega
  have harr_j : arrival (stepEvent arrival sMin m) = j := by
    simpa [hj_eq] using arrival_stepEvent_evalIterAt_pred hn hfair sMin hr j
  constructor
  · intro h; rw [← harr_j.symm.trans h, hj_eq]
  · intro h; rw [injective_evalIterAt_of_ge hn hfair sMin hge (h.trans hj_eq.symm), harr_j]

theorem existsUnique_round_stepEvent_arrival {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {r : ℕ} (hr : 0 < r) (i : Fin n) :
    ∃! m : ℕ, (r - 1) * n ≤ m ∧ m < r * n ∧ arrival (stepEvent arrival sMin m) = i := by
  have hbounds := evalIterAt_bounds_of_ge hn hfair sMin (Nat.le_mul_of_pos_left n hr) i
  rw [Nat.mul_div_cancel _ hn] at hbounds
  refine ⟨evalIterAt arrival sMin (r * n) i - 1,
    ⟨by omega, by omega, arrival_stepEvent_evalIterAt_pred hn hfair sMin hr i⟩,
    fun m ⟨hlo, hhi, harr⟩ ↦ ?_⟩
  have := (round_stepEvent_arrival_iff hn hfair sMin hr hlo hhi i).1 harr; omega

theorem stepTableEvents_zero_eq_filter {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (i : Fin n) :
    stepTableEvents arrival sMin 0 i =
      (Finset.Iic (stepEvent arrival sMin 0)).filter (fun e ↦ arrival e = i) := by
  set e₀ := stepEvent arrival sMin 0 with he₀_def
  have hp1 : (ctrlTrace arrival sMin e₀).phase1 = true :=
    (ctrlTrace_phase1_stepEvent_iff hn hfair sMin 0).2 (Nat.zero_mod n)
  have htab := mem_ctrlTrace_tableEvents_iff_of_phase1 hn hp1
  have hr₀ : (ctrlTrace arrival sMin e₀).round = 0 := by
    rw [he₀_def, ctrlTrace_round_stepEvent hn hfair, Nat.zero_div]
  have hev0 : ∀ e' ≤ e₀, eventRound arrival sMin e' = 0 := fun e' he' ↦ by
    have hit : (ctrlTrace arrival sMin e').iter = 0 :=
      Nat.eq_zero_of_le_zero ((ctrlTrace_iter_le_iff hn hfair sMin e' 0).2 he')
    have hp' := (ctrlTrace_phase1_iff_mod_eq_zero hn arrival sMin e').2 (by simp [hit])
    have hr' : (ctrlTrace arrival sMin e').round = 0 := by
      rw [ctrlTrace_round_eq_iter_div hn, hit, Nat.zero_div]
    rw [eventRound_def]; simp [hp', hr']
  ext e'
  rw [stepTableEvents_def, ← he₀_def, Finset.mem_filter, Finset.mem_Iic]
  have hupd := mem_update_insert_iff htab (hev0 e₀ le_rfl |>.trans hr₀.symm) i e'
  rw [hupd, hr₀]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨Nat.lt_succ_iff.1 h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_le h1, h2, hev0 e' h1⟩⟩

theorem batchSize_zero_eq_card_filter {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (i : Fin n) :
    batchSize arrival sMin 0 i =
      ((Finset.Iic (stepEvent arrival sMin 0)).filter (fun e ↦ arrival e = i)).card := by
  rw [← card_stepTableEvents hn arrival sMin 0 i, stepTableEvents_zero_eq_filter hn hfair]

theorem stepTableEvents_round_start_eq_filter {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {r m : ℕ} (hr : 0 < r)
    {i : Fin n} (hlo : (r - 1) * n ≤ m) (hhi : m < r * n)
    (hm : arrival (stepEvent arrival sMin m) = i) :
    stepTableEvents arrival sMin (r * n) i =
      (Finset.Ioc (stepEvent arrival sMin m) (stepEvent arrival sMin (r * n))).filter
        (fun e ↦ arrival e = i) := by
  set em := stepEvent arrival sMin m with hem_def
  set er := stepEvent arrival sMin (r * n) with her_def
  have hp1_r : (ctrlTrace arrival sMin er).phase1 = true :=
    (ctrlTrace_phase1_stepEvent_iff hn hfair sMin (r * n)).2 (Nat.mul_mod_left r n)
  have htab := mem_ctrlTrace_tableEvents_iff_of_phase1 hn hp1_r
  have hrr : (ctrlTrace arrival sMin er).round = r := by
    rw [her_def, ctrlTrace_round_stepEvent hn hfair, Nat.mul_div_cancel _ hn]
  have hev_iff : ∀ e' ≤ er, arrival e' = i → (eventRound arrival sMin e' = r ↔ em < e') := by
    intro e' he'_le harr'
    have hr_sub : ((r - 1) + 1) * n = r * n := by rw [Nat.sub_add_cancel hr]
    constructor
    · intro hev_eq; by_contra hle_m
      have he'_le_m : e' ≤ em := Nat.le_of_not_lt hle_m
      have hit_le : (ctrlTrace arrival sMin e').iter ≤ m :=
        (ctrlTrace_iter_le_iff hn hfair sMin e' m).2 he'_le_m
      have hdiv_m : m / n = r - 1 := by
        have := (Nat.le_div_iff_mul_le hn).2 hlo; have := (Nat.div_lt_iff_lt_mul hn).2 hhi; omega
      have hr'_le : (ctrlTrace arrival sMin e').round ≤ r - 1 := by
        rw [ctrlTrace_round_eq_iter_div hn]; exact (Nat.div_le_div_right hit_le).trans_eq hdiv_m
      by_cases hp' : (ctrlTrace arrival sMin e').phase1 = true
      · rw [eventRound_def] at hev_eq; simp [hp'] at hev_eq; omega
      · have hp2' : (ctrlTrace arrival sMin e').phase1 = false := Bool.eq_false_iff.2 hp'
        by_cases hreq : (ctrlTrace arrival sMin e').round = r - 1
        · have hlo' : (r - 1) * n < (ctrlTrace arrival sMin e').iter := by
            simpa [hreq] using ctrlTrace_round_mul_lt_iter_of_phase2 hn hp2'
          have hmod_r : ∀ e, e' ≤ e → e ≤ em → (ctrlTrace arrival sMin e).iter % n ≠ 0 :=
            fun e h1 h2 ↦ mod_ne_zero_of_between_mul
              (hlo'.trans_le (monotone_ctrlTrace_iter arrival sMin h1))
              (by rw [hr_sub]; exact ((ctrlTrace_iter_le_iff hn hfair sMin e m).2 h2).trans_lt hhi)
          have hsub := (ctrlTrace_phase2_range hn he'_le_m hmod_r).2.1
          have hm_mod : m % n ≠ 0 := by
            have := hmod_r em he'_le_m le_rfl
            rwa [hem_def, ctrlTrace_iter_stepEvent hn hfair] at this
          have hmem' : arrival e' ∈ (ctrlTrace arrival sMin e').activeSet := by
            rw [harr', ← hm]; exact hsub (arrival_stepEvent_mem_activeSet hn hfair sMin hm_mod)
          rw [eventRound_def] at hev_eq; simp [hp2', hmem'] at hev_eq; omega
        · rw [eventRound_def] at hev_eq; dsimp only at hev_eq
          simp only [hp2', Bool.false_eq_true, ↓reduceIte] at hev_eq; split_ifs at hev_eq <;> omega
    · intro hgt
      have hge_m1 : m + 1 ≤ (ctrlTrace arrival sMin e').iter :=
        (lt_ctrlTrace_iter_iff hn hfair sMin e' m).2 hgt
      have hle_rn : (ctrlTrace arrival sMin e').iter ≤ r * n :=
        (ctrlTrace_iter_le_iff hn hfair sMin e' (r * n)).2 he'_le
      by_cases heq_rn : (ctrlTrace arrival sMin e').iter = r * n
      · have hp' := (ctrlTrace_phase1_iff_mod_eq_zero hn arrival sMin e').2
          (by rw [heq_rn]; exact Nat.mul_mod_left r n)
        have hr' : (ctrlTrace arrival sMin e').round = r := by
          rw [ctrlTrace_round_eq_iter_div hn, heq_rn, Nat.mul_div_cancel _ hn]
        rw [eventRound_def]; simp [hp', hr']
      · have hlt_rn : (ctrlTrace arrival sMin e').iter < r * n := lt_of_le_of_ne hle_rn heq_rn
        have hmod_r : ∀ e, em + 1 ≤ e → e ≤ e' → (ctrlTrace arrival sMin e).iter % n ≠ 0 := by
          intro e h1 h2
          have hmon1 := monotone_ctrlTrace_iter arrival sMin h1; dsimp only at hmon1
          rw [hem_def, ctrlTrace_iter_stepEvent_succ hn hfair sMin m] at hmon1
          have hmon2 := monotone_ctrlTrace_iter arrival sMin h2; dsimp only at hmon2
          exact mod_ne_zero_of_between_mul (r := r - 1) (by omega)
            (by rw [hr_sub]; exact hmon2.trans_lt hlt_rn)
        have hsub := (ctrlTrace_phase2_range hn hgt hmod_r).2.1
        have hp2_s := (ctrlTrace_phase1_eq_false_iff hn arrival sMin _).2 (hmod_r _ le_rfl hgt)
        have hp2' := (ctrlTrace_phase1_eq_false_iff hn arrival sMin _).2 (hmod_r e' hgt le_rfl)
        have hnot_s : i ∉ (ctrlTrace arrival sMin (em + 1)).activeSet := by
          by_cases hm0 : m % n = 0
          · have hm_eq : m = (r - 1) * n := by
              have hdiv_m : m / n = r - 1 := by
                have h1 := (Nat.le_div_iff_mul_le hn).2 hlo
                have h2 : m / n < r - 1 + 1 :=
                  (Nat.div_lt_iff_lt_mul hn).2 (by rwa [hr_sub])
                omega
              have hdm := Nat.div_add_mod m n
              rw [hdiv_m, hm0, add_zero, mul_comm] at hdm
              exact hdm.symm
            have hp2_rn :
                (ctrlTrace arrival sMin (stepEvent arrival sMin ((r - 1) * n) + 1)).phase1 =
                  false := by
              rwa [← hm_eq, ← hem_def]
            have hact := (ctrlTrace_round_start_succ hn hfair sMin (r - 1) hp2_rn).2.1
            rw [← hm_eq, ← hem_def, hm] at hact
            rw [hact]
            exact Finset.notMem_erase i _
          · have hp2_m : (ctrlTrace arrival sMin em).phase1 = false := by
              rw [hem_def]; exact ctrlTrace_phase1_stepEvent_eq_false hn hfair sMin hm0
            have hmem_m : arrival em ∈ (ctrlTrace arrival sMin em).activeSet := by
              rw [hem_def]; exact arrival_stepEvent_mem_activeSet hn hfair sMin hm0
            rw [ctrlTrace_succ, ctrlStep_def] at hp2_s ⊢; dsimp only at hp2_s ⊢
            simp only [hp2_m, Bool.false_eq_true, hmem_m, ↓reduceIte] at hp2_s ⊢
            by_cases hrem : (ctrlTrace arrival sMin em).activeSet.erase (arrival em) = ∅
            · simp [hrem] at hp2_s
            · simp only [hrem, ↓reduceIte]
              rw [hm]
              exact Finset.notMem_erase i _
        have hnot' : arrival e' ∉ (ctrlTrace arrival sMin e').activeSet := by
          rw [harr']; exact fun h ↦ hnot_s (hsub h)
        have hr' : (ctrlTrace arrival sMin e').round = r - 1 := by
          rw [ctrlTrace_round_eq_iter_div hn]
          have hlo_e' : (r - 1) * n ≤ (ctrlTrace arrival sMin e').iter :=
            hlo.trans (Nat.le_of_succ_le hge_m1)
          have hle_div := (Nat.le_div_iff_mul_le hn).2 hlo_e'
          have hlt_div : (ctrlTrace arrival sMin e').iter / n < (r - 1) + 1 :=
            (Nat.div_lt_iff_lt_mul hn).2 (by rwa [hr_sub])
          omega
        rw [eventRound_def]; simp [hp2', hnot', hr', Nat.sub_add_cancel hr]
  ext e'
  rw [stepTableEvents_def, ← her_def, Finset.mem_filter, Finset.mem_Ioc]
  have hev_er : eventRound arrival sMin er = (ctrlTrace arrival sMin er).round := by
    rw [eventRound_def]; simp [hp1_r]
  rw [mem_update_insert_iff htab hev_er i e', hrr]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦
      ⟨⟨(hev_iff e' (Nat.lt_succ_iff.1 h1) h2).1 h3, Nat.lt_succ_iff.1 h1⟩, h2⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨Nat.lt_succ_of_le h2, h3, (hev_iff e' h2 h3).2 h1⟩⟩

theorem batchSize_round_start_eq_card_filter {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {r m : ℕ} (hr : 0 < r)
    {i : Fin n} (hlo : (r - 1) * n ≤ m) (hhi : m < r * n)
    (hm : arrival (stepEvent arrival sMin m) = i) :
    batchSize arrival sMin (r * n) i =
      ((Finset.Ioc (stepEvent arrival sMin m) (stepEvent arrival sMin (r * n))).filter
        (fun e ↦ arrival e = i)).card := by
  rw [← card_stepTableEvents hn arrival sMin (r * n) i,
    stepTableEvents_round_start_eq_filter hn hfair sMin hr hlo hhi hm]

end BoundedDelay

/-! ### Event-Round Partition and Table-Event Disjointness -/

section EventDisjointness

theorem eventRound_of_mem_stepTableEvents {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) {sMin : ℝ} {k e : ℕ} {i : Fin n}
    (he : e ∈ stepTableEvents arrival sMin k i) :
    eventRound arrival sMin e = k / n := by
  rw [stepTableEvents_def] at he
  set ek := stepEvent arrival sMin k with hek_def
  have hrk : (ctrlTrace arrival sMin ek).round = k / n :=
    by rw [hek_def]; exact ctrlTrace_round_stepEvent hn hfair sMin k
  by_cases hij : i = arrival ek
  · subst hij; simp only [Function.update_self, Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [eventRound_def]; dsimp only
      by_cases hk : k % n = 0
      · have hp1 : (ctrlTrace arrival sMin ek).phase1 = true := by
          rw [hek_def]; exact (ctrlTrace_phase1_stepEvent_iff hn hfair sMin k).2 hk
        simp only [hp1, ↓reduceIte, hrk]
      · have hp2 : (ctrlTrace arrival sMin ek).phase1 = false := by
          rw [hek_def]; exact ctrlTrace_phase1_stepEvent_eq_false hn hfair sMin hk
        have hmem : arrival ek ∈ (ctrlTrace arrival sMin ek).activeSet := by
          rw [hek_def]; exact arrival_stepEvent_mem_activeSet hn hfair sMin hk
        simp only [hp2, Bool.false_eq_true, ↓reduceIte, hmem, hrk]
    · exact (mem_ctrlTrace_tableEvents_round hn he).2.2.trans hrk
  · simp only [Function.update_of_ne hij] at he
    exact (mem_ctrlTrace_tableEvents_round hn he).2.2.trans hrk

theorem disjoint_stepTableEvents_of_ne {n : ℕ} (hn : 0 < n) (arrival : ℕ → Fin n) (sMin : ℝ)
    (k : ℕ) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (stepTableEvents arrival sMin k i) (stepTableEvents arrival sMin k j) :=
  Finset.disjoint_left.2 fun _ hi hj ↦
    hij ((mem_stepTableEvents hn hi).2.symm.trans (mem_stepTableEvents hn hj).2)

theorem disjoint_stepTableEvents_of_round_lt {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {m k : ℕ} (hmk : m / n < k / n) (j i : Fin n) :
    Disjoint (stepTableEvents arrival sMin m j) (stepTableEvents arrival sMin k i) :=
  Finset.disjoint_left.2 fun _ hm hk ↦ by
    have := eventRound_of_mem_stepTableEvents hn hfair hm
    have := eventRound_of_mem_stepTableEvents hn hfair hk; omega

theorem disjoint_stepTableEvents_of_lt_round_start {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) {m k : ℕ} (hmk : m < k - k % n) (j i : Fin n) :
    Disjoint (stepTableEvents arrival sMin m j) (stepTableEvents arrival sMin k i) := by
  have hlt : m / n < k / n := (Nat.div_lt_iff_lt_mul hn).2 (by
    have hdm := Nat.div_add_mod k n; rw [mul_comm] at hdm; omega)
  exact disjoint_stepTableEvents_of_round_lt hn hfair sMin hlt j i

end EventDisjointness

/-! ### Phase-1 and Phase-2 Completion Criteria for Clock Schedules -/

section CompletionCriteria

theorem stepEvent_round_start_le_of_count {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (r eStar : ℕ)
    (hcnt : max 1 sMin ≤
      harmonicMean (fun i : Fin n ↦
        ((Finset.Icc (if r = 0 then 0 else stepEvent arrival sMin (r * n - 1) + 1) eStar).filter
          (fun e ↦ arrival e = i)).card)) :
    stepEvent arrival sMin (r * n) ≤ eStar := by
  set eStart := if r = 0 then 0 else stepEvent arrival sMin (r * n - 1) + 1
  by_contra hlt
  have hlt' : eStar < stepEvent arrival sMin (r * n) := Nat.lt_of_not_le hlt
  have hpos := (one_le_harmonicMean_iff hn).1 ((le_max_left 1 sMin).trans hcnt)
  have he_le : eStart ≤ eStar := by
    obtain ⟨e, he⟩ := Finset.card_pos.1 (hpos ⟨0, hn⟩)
    have hI := Finset.mem_Icc.1 (Finset.mem_filter.1 he).1; exact hI.1.trans hI.2
  have hiter_eq : ∀ e, eStart ≤ e → e ≤ eStar + 1 → (ctrlTrace arrival sMin e).iter = r * n := by
    intro e h1 h2
    have hle_rn := (ctrlTrace_iter_le_iff hn hfair sMin e (r * n)).2 (by omega)
    have hge_rn : r * n ≤ (ctrlTrace arrival sMin e).iter := by
      by_cases hr : r = 0
      · simp [hr]
      · have hst : stepEvent arrival sMin (r * n - 1) < e := by
          simp only [eStart, hr, ↓reduceIte] at h1; omega
        have := (lt_ctrlTrace_iter_iff hn hfair sMin e (r * n - 1)).2 hst
        have : 0 < r * n := Nat.mul_pos (Nat.pos_of_ne_zero hr) hn; omega
    omega
  have hp1_s : (ctrlTrace arrival sMin (eStar + 1)).phase1 = true :=
    (ctrlTrace_phase1_iff_mod_eq_zero hn arrival sMin (eStar + 1)).2
      (by rw [hiter_eq (eStar + 1) (he_le.trans (Nat.le_succ _)) le_rfl, Nat.mul_mod_left])
  have hr_s : (ctrlTrace arrival sMin (eStar + 1)).round = r := by
    rw [ctrlTrace_round_eq_iter_div hn, hiter_eq (eStar + 1) (he_le.trans (Nat.le_succ _)) le_rfl,
      Nat.mul_div_cancel _ hn]
  have hp1_e : (ctrlTrace arrival sMin eStar).phase1 = true :=
    (ctrlTrace_phase1_iff_mod_eq_zero hn arrival sMin eStar).2
      (by rw [hiter_eq eStar he_le (Nat.le_succ _), Nat.mul_mod_left])
  have htab := mem_ctrlTrace_tableEvents_iff_of_phase1 hn hp1_s
  have hcard_le : ∀ i : Fin n,
      ((Finset.Icc eStart eStar).filter (fun e ↦ arrival e = i)).card ≤
        (ctrlTrace arrival sMin (eStar + 1)).batch i := fun i ↦ by
    rw [← card_ctrlTrace_tableEvents hn arrival sMin (eStar + 1) i]
    refine Finset.card_le_card fun e he ↦ ?_
    obtain ⟨hI, harr⟩ := Finset.mem_filter.1 he; obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
    rw [htab, hr_s]
    refine ⟨Nat.lt_succ_of_le h2, harr, ?_⟩
    have hit_e := hiter_eq e h1 (h2.trans (Nat.le_succ _))
    have hp_e := (ctrlTrace_phase1_iff_mod_eq_zero hn arrival sMin e).2
      (by rw [hit_e, Nat.mul_mod_left])
    have hr_e : (ctrlTrace arrival sMin e).round = r := by
      rw [ctrlTrace_round_eq_iter_div hn, hit_e, Nat.mul_div_cancel _ hn]
    rw [eventRound_def]; simp [hp_e, hr_e]
  have hhm_s := hcnt.trans (harmonicMean_mono hn hcard_le)
  have hstep_eq :
      (ctrlTrace arrival sMin (eStar + 1)).iter = (ctrlTrace arrival sMin eStar).iter := by
    rw [hiter_eq (eStar + 1) (he_le.trans (Nat.le_succ _)) le_rfl,
      hiter_eq eStar he_le (Nat.le_succ _)]
  have hnot_ready : phase1Ready sMin
      (Function.update (ctrlTrace arrival sMin eStar).batch (arrival eStar)
        ((ctrlTrace arrival sMin eStar).batch (arrival eStar) + 1)) = false := by
    by_contra h
    have ht := Bool.eq_true_of_not_eq_false h
    rw [ctrlTrace_succ, ctrlStep_def] at hstep_eq; dsimp only at hstep_eq
    simp only [hp1_e, ht, ↓reduceIte] at hstep_eq
    split_ifs at hstep_eq <;> (dsimp only at hstep_eq; omega)
  have hbatch_s : (ctrlTrace arrival sMin (eStar + 1)).batch =
      Function.update (ctrlTrace arrival sMin eStar).batch (arrival eStar)
        ((ctrlTrace arrival sMin eStar).batch (arrival eStar) + 1) := by
    rw [ctrlTrace_succ, ctrlStep_def]; dsimp only
    simp only [hp1_e, hnot_ready, Bool.false_eq_true, ↓reduceIte]
  rw [hbatch_s] at hhm_s
  have := phase1Ready_eq_false_iff.1 hnot_ready; linarith

theorem stepEvent_round_end_le_of_arrivals {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (r eEnd : ℕ)
    (hle : stepEvent arrival sMin (r * n) ≤ eEnd)
    (harr : ∀ i : Fin n, i ≠ arrival (stepEvent arrival sMin (r * n)) →
      ∃ e, stepEvent arrival sMin (r * n) < e ∧ e ≤ eEnd ∧ arrival e = i) :
    stepEvent arrival sMin ((r + 1) * n - 1) ≤ eEnd := by
  by_cases hn1 : n = 1
  · subst hn1; simpa using hle
  · by_contra hlt
    have hlt' : eEnd < stepEvent arrival sMin ((r + 1) * n - 1) := Nat.lt_of_not_le hlt
    set ek0 := stepEvent arrival sMin (r * n) with hek0_def
    have h12 : ek0 + 1 ≤ eEnd + 1 := Nat.succ_le_succ hle
    have hmod_r : ∀ e, ek0 + 1 ≤ e → e ≤ eEnd + 1 → (ctrlTrace arrival sMin e).iter % n ≠ 0 := by
      intro e h1 h2
      have hlo : r * n < (ctrlTrace arrival sMin e).iter := by
        have hmon := monotone_ctrlTrace_iter arrival sMin h1; dsimp only at hmon
        rw [hek0_def, ctrlTrace_iter_stepEvent_succ hn hfair sMin (r * n)] at hmon; omega
      have hhi : (ctrlTrace arrival sMin e).iter < (r + 1) * n := by
        have := (ctrlTrace_iter_le_iff hn hfair sMin e ((r + 1) * n - 1)).2 (by omega)
        have : 0 < (r + 1) * n := Nat.mul_pos (Nat.succ_pos r) hn; omega
      exact mod_ne_zero_of_between_mul hlo hhi
    have hp2_end := (ctrlTrace_phase1_eq_false_iff hn arrival sMin _).2 (hmod_r _ h12 le_rfl)
    obtain ⟨i, hi_end⟩ := ctrlTrace_activeSet_nonempty_of_phase2 hn hp2_end
    have hsub0 := (ctrlTrace_phase2_range hn h12 hmod_r).2.1
    have hp2_s := (ctrlTrace_phase1_eq_false_iff hn arrival sMin _).2 (hmod_r _ le_rfl h12)
    have hact_s := (ctrlTrace_round_start_succ hn hfair sMin r (by rwa [← hek0_def])).2.1
    have hi_ne : i ≠ arrival ek0 := by
      have hmem0 := hsub0 hi_end; rw [hek0_def] at hmem0 ⊢; rw [hact_s] at hmem0
      exact (Finset.mem_erase.1 hmem0).1
    obtain ⟨e, he_gt, he_le, he_arr⟩ := harr i hi_ne
    have hi_e : i ∈ (ctrlTrace arrival sMin e).activeSet :=
      (ctrlTrace_phase2_range hn (he_le.trans (Nat.le_succ _)) fun t h1 h2 ↦
        hmod_r t (he_gt.trans_le h1) h2).2.1 hi_end
    have hi_es : i ∈ (ctrlTrace arrival sMin (e + 1)).activeSet :=
      (ctrlTrace_phase2_range hn (Nat.succ_le_succ he_le) fun t h1 h2 ↦
        hmod_r t (he_gt.trans_le ((Nat.le_succ e).trans h1)) h2).2.1 hi_end
    have hp2_e := (ctrlTrace_phase1_eq_false_iff hn arrival sMin _).2
      (hmod_r e he_gt (he_le.trans (Nat.le_succ _)))
    have hp2_es := (ctrlTrace_phase1_eq_false_iff hn arrival sMin _).2
      (hmod_r (e + 1) (he_gt.trans_le (Nat.le_succ e)) (Nat.succ_le_succ he_le))
    rw [ctrlTrace_succ, ctrlStep_def] at hp2_es hi_es; dsimp only at hp2_es hi_es
    simp only [hp2_e, Bool.false_eq_true, he_arr, hi_e, ↓reduceIte] at hp2_es hi_es
    by_cases hrem : (ctrlTrace arrival sMin e).activeSet.erase i = ∅
    · simp [hrem] at hp2_es
    · simp only [hrem, ↓reduceIte] at hi_es
      exact Finset.notMem_erase i _ hi_es

end CompletionCriteria


end Papers.arxiv_2509_22860

end
