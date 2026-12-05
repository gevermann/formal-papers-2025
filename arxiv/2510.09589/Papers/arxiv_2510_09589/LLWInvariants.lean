module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aflatoun Amouzandeh, Klaus Jansen, Lis
   Pirotton, Rob van Stee, Corinna Wambsganz, "Minimizing the Weighted Makespan with Restarts on
   a Single Machine", arXiv:2510.09589, https://arxiv.org/abs/2510.09589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09589.LLW

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Operational Invariants of LLW and Tight Lower Bound Lemma

Establishes the abstraction-preserving operational invariants of `llwSchedule` used in the
competitive analysis of LLW (Section 3 of `arXiv:2510.09589`), weight-scaling and isolated-job
deletion invariance, and Lemma 1 (`main.tex:242–253`).

## Main results

* `Papers.arxiv_2510_09589.llw_no_idle`: LLW never idles while an uncompleted job is available.
* `Papers.arxiv_2510_09589.llw_heaviest_at_start`: every run starts a heaviest available job.
* `Papers.arxiv_2510_09589.llw_uninterrupted_no_heavier`: completing runs exclude strictly
  heavier arrivals before `lwPhaseEnd`.
* `Papers.arxiv_2510_09589.llw_interrupted_spec`: exact characterization of interrupted runs.
* `Papers.arxiv_2510_09589.llw_start_eq_release_of_no_completion`: runs starting with no job
  completing at that instant arrive at their start time.
* `Papers.arxiv_2510_09589.llw_scaleWeights` and
  `Papers.arxiv_2510_09589.llw_delete_isolated_first`.
* `Papers.arxiv_2510_09589.llw_competitive_ratio_ge` (Lemma 1): the competitive ratio of LLW
  is at least `R`.
-/

public section

namespace Papers.arxiv_2510_09589

/-! ### Operational Invariants of LLW -/

private theorem llwRuns_no_idle_aux (I : Instance) (hI : I.IsUnit)
    (U : Finset (Fin I.n)) (t₀ : ℝ) {j : Fin I.n} (hjU : j ∈ U) {t : ℝ}
    (ht₀ : t₀ ≤ t) (hrel : (I.jobs j).release ≤ t)
    (hnotc : ∀ r ∈ llwRuns I hI (U, t₀), r.job = j → r.completed = true → t < r.stop) :
    ∃ r ∈ llwRuns I hI (U, t₀), r.start ≤ t ∧ t < r.stop := by
  classical
  induction hM : llwMeasure I (U, t₀) using Nat.strong_induction_on generalizing U t₀ with
  | ind M ih =>
    have hU : U.Nonempty := ⟨j, hjU⟩
    have hinf_le : (U.inf' hU fun m ↦ (I.jobs m).release) ≤ t :=
      le_trans (Finset.inf'_le _ hjU) hrel
    rcases llwRuns_step I hI hU t₀ with
      ⟨_, r₀, _, hsr, _, _, _, _, hmeas, heq⟩ | ⟨_, r₀, hjr, hsr, _, hcr, hmeas, heq⟩
    · rw [heq] at hnotc ⊢
      have hs_le : r₀.start ≤ t := by rw [hsr]; exact max_le ht₀ hinf_le
      by_cases hlt : t < r₀.stop
      · exact ⟨r₀, List.mem_cons_self, hs_le, hlt⟩
      · push Not at hlt
        obtain ⟨r, hr, h1, h2⟩ := ih _ (hM ▸ hmeas) U r₀.stop hjU hlt
          (fun r' hr' ↦ hnotc r' (List.mem_cons_of_mem _ hr')) rfl
        exact ⟨r, List.mem_cons_of_mem _ hr, h1, h2⟩
    · rw [heq] at hnotc ⊢
      have hs_le : r₀.start ≤ t := by rw [hsr]; exact max_le ht₀ hinf_le
      by_cases hlt : t < r₀.stop
      · exact ⟨r₀, List.mem_cons_self, hs_le, hlt⟩
      · push Not at hlt
        have hne : j ≠ r₀.job := by
          intro hjj
          have := hnotc r₀ List.mem_cons_self hjj.symm hcr
          linarith
        have hjU' : j ∈ U.erase (pickHeaviest I _ _) :=
          Finset.mem_erase.mpr ⟨by rwa [← hjr], hjU⟩
        obtain ⟨r, hr, h1, h2⟩ := ih _ (hM ▸ hmeas) _ r₀.stop hjU' hlt
          (fun r' hr' ↦ hnotc r' (List.mem_cons_of_mem _ hr')) rfl
        exact ⟨r, List.mem_cons_of_mem _ hr, h1, h2⟩

/-- **No-idle invariant**: if job `j` has arrived by time `t` and has not yet completed by `t`,
then LLW is executing some run at time `t`. -/
theorem llw_no_idle {I : Instance} (hI : I.IsUnit) {j : Fin I.n} {t : ℝ}
    (hrel : (I.jobs j).release ≤ t) (hcomp : t < (llwSchedule I hI).completionTime j) :
    ∃ r ∈ (llwSchedule I hI).runs, r.start ≤ t ∧ t < r.stop := by
  rw [llwSchedule_runs]
  apply llwRuns_no_idle_aux I hI Finset.univ 0 (Finset.mem_univ j)
    (le_trans (I.jobs j).release_nonneg hrel) hrel
  intro r hr hrj hrc
  have hr' : r ∈ (llwSchedule I hI).runs := by rw [llwSchedule_runs]; exact hr
  obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp hr'
  have hss := (llwSchedule I hI).start_stop_eq_of_completed (k := ⟨k, hk.1⟩)
    (by simpa [Fin.getElem_fin, hk.2] using hrj) (by simpa [Fin.getElem_fin, hk.2] using hrc)
  have hstop : r.stop = (llwSchedule I hI).completionTime j := by
    simpa [Fin.getElem_fin, hk.2] using hss.2
  linarith

/-- Step-level invariant bundle on a run list `L` generated from `(U, t₀)`. -/
private abbrev RunListInv (I : Instance) (U : Finset (Fin I.n)) (t₀ : ℝ)
    (L : List (Run I)) (k : Fin L.length) : Prop :=
  let r := L[k]
  (∀ i ∈ U, (∀ m : Fin L.length, m < k → (L[m]).job = i → (L[m]).completed = false) →
    (I.jobs i).release ≤ r.start → (I.jobs i).weight ≤ (I.jobs r.job).weight) ∧
  (r.completed = true → ∀ i ∈ U,
    (∀ m : Fin L.length, m < k → (L[m]).job = i → (L[m]).completed = false) →
    (I.jobs r.job).weight < (I.jobs i).weight →
    r.start < (I.jobs i).release ∧ lwPhaseEnd r.start ≤ (I.jobs i).release) ∧
  (r.completed = false →
    r.start < llwThreshold ∧ r.start < r.stop ∧ r.stop < lwPhaseEnd r.start ∧
    ∃ hk1 : k.val + 1 < L.length,
      let r' := L[k.val + 1]'hk1
      r'.start = r.stop ∧ (I.jobs r.job).weight < (I.jobs r'.job).weight ∧
      (I.jobs r'.job).release = r.stop ∧
      ∀ i ∈ U, (∀ m : Fin L.length, m < k → (L[m]).job = i → (L[m]).completed = false) →
        (I.jobs i).release < r.stop → (I.jobs i).weight ≤ (I.jobs r.job).weight) ∧
  ((k.val = 0 → (t₀ < r.start ∨ t₀ = 0) → (I.jobs r.job).release = r.start) ∧
   (∀ hpos : 0 < k.val, (L[k.val - 1]'(by omega)).stop < r.start →
     (I.jobs r.job).release = r.start))

/-- Step-level invariant bundle on every suffix `llwRuns I hI (U, t₀)`. -/
private theorem llwRuns_invariants (I : Instance) (hI : I.IsUnit)
    (U : Finset (Fin I.n)) (t₀ : ℝ) :
    ∀ k : Fin (llwRuns I hI (U, t₀)).length,
      RunListInv I U t₀ (llwRuns I hI (U, t₀)) k := by
  classical
  induction hM : llwMeasure I (U, t₀) using Nat.strong_induction_on generalizing U t₀ with
  | ind M ih =>
    by_cases hU : U.Nonempty
    · rcases llwRuns_step I hI hU t₀ with
        ⟨hinter, r₀, hjr, hsr, her, hcr, hlt1, hlt2, hmeas, heq⟩ |
        ⟨hni, r₀, hjr, hsr, her, hcr, hmeas, heq⟩
      · -- Interrupted head `r₀`, tail `llwRuns I hI (U, r₀.stop)`.
        intro k
        have hih := ih _ (hM ▸ hmeas) U r₀.stop rfl
        have htail_ne : llwRuns I hI (U, r₀.stop) ≠ [] := by
          rcases llwRuns_step I hI hU r₀.stop with
            ⟨_, _, _, _, _, _, _, _, _, heq'⟩ | ⟨_, _, _, _, _, _, _, heq'⟩ <;> simp [heq']
        have hhead_next :
            ∃ r₁, (llwRuns I hI (U, r₀.stop)).head? = some r₁ ∧
              r₁.start = r₀.stop ∧ (I.jobs r₀.job).weight < (I.jobs r₁.job).weight ∧
              (I.jobs r₁.job).release = r₀.stop := by
          obtain ⟨i₀, hi₀_inter, hi₀_eq⟩ :=
            (U.filter fun i ↦ (I.jobs (pickHeaviest I _ _)).weight < (I.jobs i).weight ∧
              (I.jobs i).release < lwPhaseEnd
                (max t₀ (U.inf' hU fun m ↦ (I.jobs m).release))).exists_mem_eq_inf'
              hinter (fun i ↦ (I.jobs i).release)
          have hi₀U : i₀ ∈ U := (Finset.mem_filter.mp hi₀_inter).1
          have hi₀w : (I.jobs r₀.job).weight < (I.jobs i₀).weight := by
            rw [hjr]; exact (Finset.mem_filter.mp hi₀_inter).2.1
          have hi₀r : (I.jobs i₀).release = r₀.stop := hi₀_eq.symm.trans her.symm
          have hinf_le : (U.inf' hU fun m ↦ (I.jobs m).release) ≤ r₀.stop :=
            le_trans (Finset.inf'_le _ hi₀U) hi₀r.le
          have hmax_eq : max r₀.stop (U.inf' hU fun m ↦ (I.jobs m).release) = r₀.stop :=
            max_eq_left hinf_le
          have havail_next : (U.filter fun m ↦ (I.jobs m).release ≤
              max r₀.stop (U.inf' hU fun m ↦ (I.jobs m).release)).Nonempty :=
            ⟨i₀, Finset.mem_filter.mpr ⟨hi₀U, by rw [hmax_eq, hi₀r]⟩⟩
          have hpick : ∀ r₁ : Run I,
              r₁.job = pickHeaviest I (U.filter fun m ↦ (I.jobs m).release ≤
                max r₀.stop (U.inf' hU fun m ↦ (I.jobs m).release)) havail_next →
              r₁.start = max r₀.stop (U.inf' hU fun m ↦ (I.jobs m).release) →
              r₁.start = r₀.stop ∧ (I.jobs r₀.job).weight < (I.jobs r₁.job).weight ∧
              (I.jobs r₁.job).release = r₀.stop := by
            intro r₁ hj₁ hs₁
            have hs₁' : r₁.start = r₀.stop := hs₁.trans hmax_eq
            have hi₀_av : i₀ ∈ U.filter fun m ↦ (I.jobs m).release ≤
                max r₀.stop (U.inf' hU fun m ↦ (I.jobs m).release) :=
              Finset.mem_filter.mpr ⟨hi₀U, by rw [hmax_eq, hi₀r]⟩
            have hw₁ : (I.jobs r₀.job).weight < (I.jobs r₁.job).weight := by
              rw [hj₁]
              exact lt_of_lt_of_le hi₀w (le_weight_pickHeaviest I _ _ hi₀_av)
            have hr₁_le : (I.jobs r₁.job).release ≤ r₀.stop := by
              rw [← hs₁']; exact r₁.release_le_start
            have hr₁_eq : (I.jobs r₁.job).release = r₀.stop := by
              apply le_antisymm hr₁_le
              by_contra hlt
              push Not at hlt
              have hr₁U : r₁.job ∈ U := by
                rw [hj₁]; exact (Finset.mem_filter.mp (pickHeaviest_mem _ _ _)).1
              by_cases hle0 : (I.jobs r₁.job).release ≤ r₀.start
              · have hr₁_av0 : r₁.job ∈ U.filter fun m ↦
                    (I.jobs m).release ≤ max t₀ (U.inf' hU fun m ↦ (I.jobs m).release) :=
                  Finset.mem_filter.mpr ⟨hr₁U, hsr ▸ hle0⟩
                have := le_weight_pickHeaviest I _ ⟨r₁.job, hr₁_av0⟩ hr₁_av0
                rw [← hjr] at this
                linarith
              · push Not at hle0
                have hr₁_in : r₁.job ∈ U.filter fun i ↦
                    (I.jobs (pickHeaviest I _ _)).weight < (I.jobs i).weight ∧
                    (I.jobs i).release < lwPhaseEnd
                      (max t₀ (U.inf' hU fun m ↦ (I.jobs m).release)) :=
                  Finset.mem_filter.mpr ⟨hr₁U, by rw [← hjr]; exact hw₁,
                    by rw [← hsr]; exact lt_trans hlt hlt2⟩
                have hle_inf := Finset.inf'_le (fun i ↦ (I.jobs i).release) hr₁_in
                rw [← her] at hle_inf
                linarith
            exact ⟨hs₁', hw₁, hr₁_eq⟩
          rcases llwRuns_step I hI hU r₀.stop with
            ⟨_, r₁, hj₁, hs₁, _, _, _, _, _, heq₁⟩ | ⟨_, r₁, hj₁, hs₁, _, _, _, heq₁⟩
          · exact ⟨r₁, by simp [heq₁], hpick r₁ hj₁ hs₁⟩
          · exact ⟨r₁, by simp [heq₁], hpick r₁ hj₁ hs₁⟩
        have hlen_eq : (llwRuns I hI (U, t₀)).length =
            (llwRuns I hI (U, r₀.stop)).length + 1 := by
          rw [heq, List.length_cons]
        by_cases hk_eq : k.val = 0
        · have hrk : (llwRuns I hI (U, t₀))[k] = r₀ := by
            simp only [Fin.getElem_fin, hk_eq]
            simp [heq]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i hiU _ hirel
            rw [hrk, hjr]
            rw [hrk, hsr] at hirel
            exact le_weight_pickHeaviest I _ _ (Finset.mem_filter.mpr ⟨hiU, hirel⟩)
          · intro hc
            rw [hrk, hcr] at hc; exact Bool.noConfusion hc
          · intro _
            rw [hrk]
            refine ⟨(lt_lwPhaseEnd_iff r₀.start).mp (lt_trans hlt1 hlt2), hlt1, hlt2, ?_⟩
            have hlen1 : 1 < (llwRuns I hI (U, t₀)).length := by
              have := List.length_pos_of_ne_nil htail_ne
              omega
            refine ⟨by omega, ?_⟩
            obtain ⟨r₁, hr₁h, hs₁, hw₁, hr₁r⟩ := hhead_next
            have hr1_eq : (llwRuns I hI (U, t₀))[k.val + 1]'(by omega) = r₁ := by
              have hcons : (llwRuns I hI (U, t₀))[1]'hlen1 =
                  (llwRuns I hI (U, r₀.stop))[0]'(List.length_pos_of_ne_nil htail_ne) := by
                simp [heq]
              have h0_aux : ∀ (L : List (Run I)) (hL : 0 < L.length),
                  L.head? = some r₁ → L[0]'hL = r₁ := fun L hL hh ↦ by
                cases L with
                | nil => simp at hL
                | cons x xs => exact Option.some.inj hh
              have h0 := h0_aux _ (List.length_pos_of_ne_nil htail_ne) hr₁h
              simpa [hk_eq] using hcons.trans h0
            rw [hr1_eq]
            refine ⟨hs₁, hw₁, hr₁r, ?_⟩
            intro i hiU _ hirel
            by_cases hle0 : (I.jobs i).release ≤ r₀.start
            · rw [hjr]
              exact le_weight_pickHeaviest I _ _ (Finset.mem_filter.mpr ⟨hiU, hsr ▸ hle0⟩)
            · by_contra hgt
              push Not at hgt
              have hi_in : i ∈ U.filter fun m ↦
                  (I.jobs (pickHeaviest I _ _)).weight < (I.jobs m).weight ∧
                  (I.jobs m).release < lwPhaseEnd
                    (max t₀ (U.inf' hU fun m ↦ (I.jobs m).release)) :=
                Finset.mem_filter.mpr ⟨hiU, by rw [← hjr]; exact hgt,
                  by rw [← hsr]; exact lt_trans hirel hlt2⟩
              have hle_inf := Finset.inf'_le (fun m ↦ (I.jobs m).release) hi_in
              rw [← her] at hle_inf
              linarith
          · intro _ hcond
            rw [hrk] at hcond ⊢
            have hsr_eq : r₀.start = U.inf' hU (fun m ↦ (I.jobs m).release) := by
              rcases hcond with hlt | rfl
              · rw [hsr] at hlt ⊢
                exact max_eq_right (le_of_lt (lt_of_not_ge fun hle ↦ by
                  rw [max_eq_left hle] at hlt; exact lt_irrefl _ hlt))
              · rw [hsr]
                exact max_eq_right (Finset.le_inf' hU _ fun m _ ↦ (I.jobs m).release_nonneg)
            apply le_antisymm r₀.release_le_start
            rw [hsr_eq]
            have hjU : r₀.job ∈ U := by
              rw [hjr]; exact (Finset.mem_filter.mp (pickHeaviest_mem _ _ _)).1
            exact Finset.inf'_le _ hjU
          · intro hpos; omega
        · let m : ℕ := k.val - 1
          have hk_eq : k.val = m + 1 := by omega
          have hm_lt : m < (llwRuns I hI (U, r₀.stop)).length := by
            have := k.isLt; omega
          let km : Fin (llwRuns I hI (U, r₀.stop)).length := ⟨m, hm_lt⟩
          have hrk : (llwRuns I hI (U, t₀))[k] = (llwRuns I hI (U, r₀.stop))[km] := by
            simp only [Fin.getElem_fin, hk_eq, km]
            simp [heq]
          obtain ⟨ha, hb, hc, hd0, hdpos⟩ := hih km
          have hlift : ∀ i,
              (∀ j : Fin (llwRuns I hI (U, t₀)).length, j < k →
                ((llwRuns I hI (U, t₀))[j]).job = i →
                ((llwRuns I hI (U, t₀))[j]).completed = false) →
              ∀ j : Fin (llwRuns I hI (U, r₀.stop)).length, j < km →
                ((llwRuns I hI (U, r₀.stop))[j]).job = i →
                ((llwRuns I hI (U, r₀.stop))[j]).completed = false := by
            intro i hall j hjk hjjob
            have hj1 : j.val + 1 < (llwRuns I hI (U, t₀)).length := by omega
            have hstep_eq : (llwRuns I hI (U, t₀))[j.val + 1]'hj1 =
                (llwRuns I hI (U, r₀.stop))[j] := by simp [heq]
            have hjk' : j.val < m := hjk
            have := hall ⟨j.val + 1, hj1⟩ (by change j.val + 1 < k.val; omega)
              (by simpa [Fin.getElem_fin, hstep_eq] using hjjob)
            simpa [Fin.getElem_fin, hstep_eq] using this
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i hiU hall hirel
            rw [hrk] at hirel ⊢
            exact ha i hiU (hlift i hall) hirel
          · intro hcomp i hiU hall hwt
            rw [hrk] at hcomp hwt ⊢
            exact hb hcomp i hiU (hlift i hall) hwt
          · intro hnc
            rw [hrk] at hnc ⊢
            obtain ⟨h1, h2, h3, hk1, hs', hw', hr', hprev⟩ := hc hnc
            have hk1' : m + 1 < (llwRuns I hI (U, r₀.stop)).length := hk1
            refine ⟨h1, h2, h3, by omega, ?_⟩
            have hnext_eq :
                (llwRuns I hI (U, t₀))[k.val + 1]'(by omega) =
                (llwRuns I hI (U, r₀.stop))[m + 1]'hk1' := by simp [heq, hk_eq]
            rw [hnext_eq]
            exact ⟨hs', hw', hr', fun i hiU hall hirel ↦ hprev i hiU (hlift i hall) hirel⟩
          · intro hz; omega
          · intro _ hgap
            rw [hrk]
            by_cases hm0 : m = 0
            · have hk1_eq : k.val - 1 = 0 := by omega
              have hprev_eq : (llwRuns I hI (U, t₀))[k.val - 1]'(by omega) = r₀ := by
                simp only [hk1_eq]; simp [heq]
              rw [hprev_eq, hrk] at hgap
              exact hd0 hm0 (Or.inl hgap)
            · have hmpos : 0 < m := by omega
              have hk1_eq : k.val - 1 = (m - 1) + 1 := by omega
              have hprev_eq : (llwRuns I hI (U, t₀))[k.val - 1]'(by omega) =
                  (llwRuns I hI (U, r₀.stop))[m - 1]'(by omega) := by
                simp only [hk1_eq]; simp [heq]
              rw [hprev_eq, hrk] at hgap
              exact hdpos hmpos hgap
      · -- Completing head `r₀`, tail `llwRuns I hI (U.erase j, r₀.stop)`.
        intro k
        set j₀ := pickHeaviest I _ _
        have hih := ih _ (hM ▸ hmeas) (U.erase j₀) r₀.stop rfl
        have hlen_eq : (llwRuns I hI (U, t₀)).length =
            (llwRuns I hI (U.erase j₀, r₀.stop)).length + 1 := by
          rw [heq, List.length_cons]
        by_cases hk_eq : k.val = 0
        · have hrk : (llwRuns I hI (U, t₀))[k] = r₀ := by
            simp only [Fin.getElem_fin, hk_eq]; simp [heq]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i hiU _ hirel
            rw [hrk, hjr]
            rw [hrk, hsr] at hirel
            exact le_weight_pickHeaviest I _ _ (Finset.mem_filter.mpr ⟨hiU, hirel⟩)
          · intro _ i hiU _ hwt
            rw [hrk] at hwt ⊢
            have h1 : r₀.start < (I.jobs i).release := by
              by_contra hle; push Not at hle
              have hi_av : i ∈ U.filter fun m ↦
                  (I.jobs m).release ≤ max t₀ (U.inf' hU fun m ↦ (I.jobs m).release) :=
                Finset.mem_filter.mpr ⟨hiU, hsr ▸ hle⟩
              have hle_w : (I.jobs i).weight ≤ (I.jobs j₀).weight :=
                le_weight_pickHeaviest I _ ⟨i, hi_av⟩ hi_av
              rw [← hjr] at hle_w
              linarith
            have h2 : lwPhaseEnd r₀.start ≤ (I.jobs i).release := by
              by_contra hlt; push Not at hlt
              exact hni ⟨i, Finset.mem_filter.mpr ⟨hiU, by rw [← hjr]; exact hwt,
                by rw [← hsr]; exact hlt⟩⟩
            exact ⟨h1, h2⟩
          · intro hnc
            rw [hrk, hcr] at hnc; exact Bool.noConfusion hnc
          · intro _ hcond
            rw [hrk] at hcond ⊢
            have hsr_eq : r₀.start = U.inf' hU (fun m ↦ (I.jobs m).release) := by
              rcases hcond with hlt | rfl
              · rw [hsr] at hlt ⊢
                exact max_eq_right (le_of_lt (lt_of_not_ge fun hle ↦ by
                  rw [max_eq_left hle] at hlt; exact lt_irrefl _ hlt))
              · rw [hsr]
                exact max_eq_right (Finset.le_inf' hU _ fun m _ ↦ (I.jobs m).release_nonneg)
            apply le_antisymm r₀.release_le_start
            rw [hsr_eq]
            have hjU : r₀.job ∈ U := by
              rw [hjr]; exact (Finset.mem_filter.mp (pickHeaviest_mem _ _ _)).1
            exact Finset.inf'_le _ hjU
          · intro hpos; omega
        · let m : ℕ := k.val - 1
          have hk_eq : k.val = m + 1 := by omega
          have hm_lt : m < (llwRuns I hI (U.erase j₀, r₀.stop)).length := by
            have := k.isLt; omega
          let km : Fin (llwRuns I hI (U.erase j₀, r₀.stop)).length := ⟨m, hm_lt⟩
          have hrk : (llwRuns I hI (U, t₀))[k] = (llwRuns I hI (U.erase j₀, r₀.stop))[km] := by
            simp only [Fin.getElem_fin, hk_eq, km]; simp [heq]
          obtain ⟨ha, hb, hc, hd0, hdpos⟩ := hih km
          have hmem_er : ∀ i ∈ U,
              (∀ j : Fin (llwRuns I hI (U, t₀)).length, j < k →
                ((llwRuns I hI (U, t₀))[j]).job = i →
                ((llwRuns I hI (U, t₀))[j]).completed = false) →
              i ∈ U.erase j₀ := by
            intro i hiU hall
            refine Finset.mem_erase.mpr ⟨?_, hiU⟩
            intro hij
            have h0lt : (⟨0, by rw [heq, List.length_cons]; omega⟩ :
                Fin (llwRuns I hI (U, t₀)).length) < k := by change 0 < k.val; omega
            have h0eq : (llwRuns I hI (U, t₀))[0]'(by rw [heq, List.length_cons]; omega) = r₀ := by
              simp [heq]
            have hfalse := hall ⟨0, by rw [heq, List.length_cons]; omega⟩ h0lt
              (by simpa [Fin.getElem_fin, h0eq, hjr] using hij.symm)
            have : r₀.completed = false := by simpa [Fin.getElem_fin, h0eq] using hfalse
            rw [hcr] at this; exact Bool.noConfusion this
          have hlift : ∀ i,
              (∀ j : Fin (llwRuns I hI (U, t₀)).length, j < k →
                ((llwRuns I hI (U, t₀))[j]).job = i →
                ((llwRuns I hI (U, t₀))[j]).completed = false) →
              ∀ j : Fin (llwRuns I hI (U.erase j₀, r₀.stop)).length, j < km →
                ((llwRuns I hI (U.erase j₀, r₀.stop))[j]).job = i →
                ((llwRuns I hI (U.erase j₀, r₀.stop))[j]).completed = false := by
            intro i hall j hjk hjjob
            have hj1 : j.val + 1 < (llwRuns I hI (U, t₀)).length := by omega
            have hstep_eq : (llwRuns I hI (U, t₀))[j.val + 1]'hj1 =
                (llwRuns I hI (U.erase j₀, r₀.stop))[j] := by simp [heq]
            have hjk' : j.val < m := hjk
            have := hall ⟨j.val + 1, hj1⟩ (by change j.val + 1 < k.val; omega)
              (by simpa [Fin.getElem_fin, hstep_eq] using hjjob)
            simpa [Fin.getElem_fin, hstep_eq] using this
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i hiU hall hirel
            rw [hrk] at hirel ⊢
            exact ha i (hmem_er i hiU hall) (hlift i hall) hirel
          · intro hcomp i hiU hall hwt
            rw [hrk] at hcomp hwt ⊢
            exact hb hcomp i (hmem_er i hiU hall) (hlift i hall) hwt
          · intro hnc
            rw [hrk] at hnc ⊢
            obtain ⟨h1, h2, h3, hk1, hs', hw', hr', hprev⟩ := hc hnc
            have hk1' : m + 1 < (llwRuns I hI (U.erase j₀, r₀.stop)).length := hk1
            refine ⟨h1, h2, h3, by omega, ?_⟩
            have hnext_eq :
                (llwRuns I hI (U, t₀))[k.val + 1]'(by omega) =
                (llwRuns I hI (U.erase j₀, r₀.stop))[m + 1]'hk1' := by simp [heq, hk_eq]
            rw [hnext_eq]
            exact ⟨hs', hw', hr', fun i hiU hall hirel ↦
              hprev i (hmem_er i hiU hall) (hlift i hall) hirel⟩
          · intro hz; omega
          · intro _ hgap
            rw [hrk]
            by_cases hm0 : m = 0
            · have hk1_eq : k.val - 1 = 0 := by omega
              have hprev_eq : (llwRuns I hI (U, t₀))[k.val - 1]'(by omega) = r₀ := by
                simp only [hk1_eq]; simp [heq]
              rw [hprev_eq, hrk] at hgap
              exact hd0 hm0 (Or.inl hgap)
            · have hmpos : 0 < m := by omega
              have hk1_eq : k.val - 1 = (m - 1) + 1 := by omega
              have hprev_eq : (llwRuns I hI (U, t₀))[k.val - 1]'(by omega) =
                  (llwRuns I hI (U.erase j₀, r₀.stop))[m - 1]'(by omega) := by
                simp only [hk1_eq]; simp [heq]
              rw [hprev_eq, hrk] at hgap
              exact hdpos hmpos hgap
    · intro k
      exfalso
      have hlen : (llwRuns I hI (U, t₀)).length = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hU, llwRuns_empty]; rfl
      exact Nat.not_lt_zero k.val (hlen ▸ k.isLt)

private theorem llw_not_completed_before {I : Instance} (hI : I.IsUnit)
    {k : Fin (llwSchedule I hI).runs.length} {i : Fin I.n}
    (hlt : ((llwSchedule I hI).runs[k]).start < (llwSchedule I hI).completionTime i) :
    ∀ m : Fin (llwSchedule I hI).runs.length, m < k →
      ((llwSchedule I hI).runs[m]).job = i → ((llwSchedule I hI).runs[m]).completed = false := by
  intro m hmk hmjob
  by_contra htrue
  have hcomp : ((llwSchedule I hI).runs[m]).completed = true := by
    cases h : ((llwSchedule I hI).runs[m]).completed <;> simp_all
  have hss := (llwSchedule I hI).start_stop_eq_of_completed hmjob hcomp
  have hstep := (llwSchedule I hI).stop_le_start_of_lt hmk
  linarith [hss.2]

private theorem llwSchedule_invariants {I : Instance} (hI : I.IsUnit)
    (k : Fin (llwSchedule I hI).runs.length) :
    RunListInv I Finset.univ 0 (llwSchedule I hI).runs k := by
  have hruns : (llwSchedule I hI).runs = llwRuns I hI (Finset.univ, 0) := llwSchedule_runs I hI
  suffices h : ∀ L : List (Run I), L = llwRuns I hI (Finset.univ, 0) →
      ∀ k : Fin L.length, RunListInv I Finset.univ 0 L k from h _ hruns k
  rintro _ rfl k'
  exact llwRuns_invariants I hI Finset.univ 0 k'

/-- **Heaviest-available invariant**: at the start of any run `k` of LLW, every uncompleted job
available at that time has weight at most that of the started job. -/
theorem llw_heaviest_at_start {I : Instance} (hI : I.IsUnit)
    (k : Fin (llwSchedule I hI).runs.length) {i : Fin I.n}
    (hrel : (I.jobs i).release ≤ ((llwSchedule I hI).runs[k]).start)
    (hunc : ((llwSchedule I hI).runs[k]).start < (llwSchedule I hI).completionTime i) :
    (I.jobs i).weight ≤ (I.jobs ((llwSchedule I hI).runs[k]).job).weight :=
  (llwSchedule_invariants hI k).1 i (Finset.mem_univ i) (llw_not_completed_before hI hunc) hrel

/-- **Uninterrupted completing-run invariant**: if job `j` completes at `s_j + 1` in LLW and another
job `i` with `w_j < w_i` has not completed by `s_j`, then `i` arrives strictly after `s_j` and
at or after `lwPhaseEnd s_j = (s_j + 2) / R - 1`. -/
theorem llw_uninterrupted_no_heavier {I : Instance} (hI : I.IsUnit) {j i : Fin I.n}
    (hunc : (llwSchedule I hI).finalStart j < (llwSchedule I hI).completionTime i)
    (hwt : (I.jobs j).weight < (I.jobs i).weight) :
    (llwSchedule I hI).finalStart j < (I.jobs i).release ∧
      lwPhaseEnd ((llwSchedule I hI).finalStart j) ≤ (I.jobs i).release := by
  let k := (llwSchedule I hI).completionIdx j
  have hjob : ((llwSchedule I hI).runs[k]).job = j := ((llwSchedule I hI).completionIdx_spec j).1
  have hcomp : ((llwSchedule I hI).runs[k]).completed = true :=
    ((llwSchedule I hI).completionIdx_spec j).2
  have hstart : ((llwSchedule I hI).runs[k]).start = (llwSchedule I hI).finalStart j :=
    ((llwSchedule I hI).finalStart_eq_getElem j).symm
  have hinv := (llwSchedule_invariants hI k).2.1 hcomp i (Finset.mem_univ i)
    (llw_not_completed_before hI (hstart ▸ hunc)) (by rwa [hjob])
  rwa [hstart] at hinv

/-- **Interrupted-run invariant**: every interrupted run `k` of LLW satisfies
`r.start < llwThreshold`, `r.start < r.stop < lwPhaseEnd r.start`, is immediately followed by run
`k + 1` starting at `r.stop` with strictly heavier weight and release time `r.stop`, and every
uncompleted job arriving strictly before `r.stop` has weight at most `w(r.job)`. -/
theorem llw_interrupted_spec {I : Instance} (hI : I.IsUnit)
    (k : Fin (llwSchedule I hI).runs.length)
    (hnc : ((llwSchedule I hI).runs[k]).completed = false) :
    let L := (llwSchedule I hI).runs
    let r := L[k]
    r.start < llwThreshold ∧ r.start < r.stop ∧ r.stop < lwPhaseEnd r.start ∧
    ∃ hk1 : k.val + 1 < L.length,
      let r' := L[k.val + 1]'hk1
      r'.start = r.stop ∧ (I.jobs r.job).weight < (I.jobs r'.job).weight ∧
      (I.jobs r'.job).release = r.stop ∧
      ∀ i : Fin I.n, r.start < (llwSchedule I hI).completionTime i →
        (I.jobs i).release < r.stop → (I.jobs i).weight ≤ (I.jobs r.job).weight := by
  obtain ⟨h1, h2, h3, hk1, hs', hw', hr', hprev⟩ := (llwSchedule_invariants hI k).2.2.1 hnc
  refine ⟨h1, h2, h3, hk1, hs', hw', hr', ?_⟩
  intro i hunc hirel
  exact hprev i (Finset.mem_univ i) (llw_not_completed_before hI hunc) hirel

/-- **Arrival-at-start invariant**: if no job completes at time `r.start` for a run `r = runs[k]`,
then `r.job` arrives at time `r.start`. -/
theorem llw_start_eq_release_of_no_completion {I : Instance} (hI : I.IsUnit)
    (k : Fin (llwSchedule I hI).runs.length)
    (hnoc : ∀ j : Fin I.n,
      (llwSchedule I hI).completionTime j ≠ ((llwSchedule I hI).runs[k]).start) :
    (I.jobs ((llwSchedule I hI).runs[k]).job).release = ((llwSchedule I hI).runs[k]).start := by
  obtain ⟨hd0, hdpos⟩ := (llwSchedule_invariants hI k).2.2.2
  cases hk : k.val with
  | zero => exact hd0 hk (Or.inr rfl)
  | succ m =>
    have hpos : 0 < k.val := by omega
    let prev : Fin (llwSchedule I hI).runs.length := ⟨m, by omega⟩
    have hprev_le : ((llwSchedule I hI).runs[prev]).stop ≤ ((llwSchedule I hI).runs[k]).start :=
      (llwSchedule I hI).stop_le_start_of_lt (by change m < k.val; omega)
    by_cases hpc : ((llwSchedule I hI).runs[prev]).completed = true
    · have hss := (llwSchedule I hI).start_stop_eq_of_completed (k := prev) rfl hpc
      have hne := hnoc ((llwSchedule I hI).runs[prev]).job
      have hlt : ((llwSchedule I hI).runs[k.val - 1]'(by omega)).stop <
          ((llwSchedule I hI).runs[k]).start := by
        have hprev_eq : (llwSchedule I hI).runs[k.val - 1]'(by omega) =
            (llwSchedule I hI).runs[prev] := by simp [prev, hk]
        rw [hprev_eq]
        exact lt_of_le_of_ne hprev_le (hss.2 ▸ hne)
      exact hdpos hpos hlt
    · have hnc : ((llwSchedule I hI).runs[prev]).completed = false := by
        cases h : ((llwSchedule I hI).runs[prev]).completed <;> simp_all
      obtain ⟨_, _, _, hk1, hs', _, hr', _⟩ := llw_interrupted_spec hI prev hnc
      have hk_eq : (llwSchedule I hI).runs[prev.val + 1]'hk1 = (llwSchedule I hI).runs[k] := by
        simp [prev, hk]
      rw [hk_eq] at hs' hr'
      exact hr'.trans hs'.symm

private theorem llwRuns_no_run_after_complete (I : Instance) (hI : I.IsUnit)
    (U : Finset (Fin I.n)) (t₀ : ℝ) :
    ∀ a b : Fin (llwRuns I hI (U, t₀)).length, a < b →
      ((llwRuns I hI (U, t₀))[a]).completed = true →
      ((llwRuns I hI (U, t₀))[a]).job ≠ ((llwRuns I hI (U, t₀))[b]).job := by
  classical
  induction hM : llwMeasure I (U, t₀) using Nat.strong_induction_on generalizing U t₀ with
  | ind M ih =>
    by_cases hU : U.Nonempty
    · rcases llwRuns_step I hI hU t₀ with
        ⟨_, r₀, _, _, _, hcr, _, _, hmeas, heq⟩ |
        ⟨_, r₀, hjr, _, _, _, hmeas, heq⟩
      · have hlen_eq : (llwRuns I hI (U, t₀)).length =
            (llwRuns I hI (U, r₀.stop)).length + 1 := by
          rw [heq, List.length_cons]
        intro a b hab hac
        have ha0 : a.val ≠ 0 := by
          intro hz
          have hget : (llwRuns I hI (U, t₀))[a] = r₀ := by
            simp only [Fin.getElem_fin, hz]; simp [heq]
          rw [hget, hcr] at hac
          exact Bool.noConfusion hac
        let a' : Fin (llwRuns I hI (U, r₀.stop)).length :=
          ⟨a.val - 1, by have := a.isLt; omega⟩
        let b' : Fin (llwRuns I hI (U, r₀.stop)).length :=
          ⟨b.val - 1, by have := b.isLt; omega⟩
        have hga : (llwRuns I hI (U, t₀))[a] = (llwRuns I hI (U, r₀.stop))[a'] := by
          have : a.val = a'.val + 1 := by change a.val = a.val - 1 + 1; omega
          simp only [Fin.getElem_fin, this]; simp [heq]
        have hgb : (llwRuns I hI (U, t₀))[b] = (llwRuns I hI (U, r₀.stop))[b'] := by
          have : b.val = b'.val + 1 := by change b.val = b.val - 1 + 1; omega
          simp only [Fin.getElem_fin, this]; simp [heq]
        rw [hga, hgb]
        exact ih _ (hM ▸ hmeas) U r₀.stop rfl a' b'
          (by change a.val - 1 < b.val - 1; change a.val < b.val at hab; omega)
          (by rwa [← hga])
      · rw [← hjr] at hmeas heq
        have hlen_eq : (llwRuns I hI (U, t₀)).length =
            (llwRuns I hI (U.erase r₀.job, r₀.stop)).length + 1 := by
          rw [heq, List.length_cons]
        intro a b hab hac
        by_cases ha0 : a.val = 0
        · have hga : (llwRuns I hI (U, t₀))[a] = r₀ := by
            simp only [Fin.getElem_fin, ha0]; simp [heq]
          let b' : Fin (llwRuns I hI (U.erase r₀.job, r₀.stop)).length :=
            ⟨b.val - 1, by have := b.isLt; omega⟩
          have hgb : (llwRuns I hI (U, t₀))[b] =
              (llwRuns I hI (U.erase r₀.job, r₀.stop))[b'] := by
            have : b.val = b'.val + 1 := by
              change b.val = b.val - 1 + 1; change a.val < b.val at hab; omega
            simp only [Fin.getElem_fin, this]; simp [heq]
          rw [hga, hgb]
          have hmem := llwRuns_job_mem I hI (U.erase r₀.job) r₀.stop
            ((llwRuns I hI (U.erase r₀.job, r₀.stop))[b']) (List.getElem_mem _)
          exact (Finset.mem_erase.mp hmem).1.symm
        · let a' : Fin (llwRuns I hI (U.erase r₀.job, r₀.stop)).length :=
            ⟨a.val - 1, by have := a.isLt; omega⟩
          let b' : Fin (llwRuns I hI (U.erase r₀.job, r₀.stop)).length :=
            ⟨b.val - 1, by have := b.isLt; omega⟩
          have hga : (llwRuns I hI (U, t₀))[a] =
              (llwRuns I hI (U.erase r₀.job, r₀.stop))[a'] := by
            have : a.val = a'.val + 1 := by change a.val = a.val - 1 + 1; omega
            simp only [Fin.getElem_fin, this]; simp [heq]
          have hgb : (llwRuns I hI (U, t₀))[b] =
              (llwRuns I hI (U.erase r₀.job, r₀.stop))[b'] := by
            have : b.val = b'.val + 1 := by change b.val = b.val - 1 + 1; omega
            simp only [Fin.getElem_fin, this]; simp [heq]
          rw [hga, hgb]
          exact ih _ (hM ▸ hmeas) (U.erase r₀.job) r₀.stop rfl a' b'
            (by change a.val - 1 < b.val - 1; change a.val < b.val at hab; omega)
            (by rwa [← hga])
    · intro a
      exfalso
      have hlen : (llwRuns I hI (U, t₀)).length = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hU, llwRuns_empty]; rfl
      exact Nat.not_lt_zero a.val (hlen ▸ a.isLt)

/-- Every run of a job `j` in `llwSchedule I hI` occurs at or before its completing run index. -/
theorem llw_run_le_completionIdx {I : Instance} (hI : I.IsUnit)
    (k : Fin (llwSchedule I hI).runs.length) :
    k ≤ (llwSchedule I hI).completionIdx ((llwSchedule I hI).runs[k]).job := by
  by_contra hgt
  push Not at hgt
  have hruns : (llwSchedule I hI).runs = llwRuns I hI (Finset.univ, 0) := llwSchedule_runs I hI
  have hno : ∀ a b : Fin (llwSchedule I hI).runs.length, a < b →
      ((llwSchedule I hI).runs[a]).completed = true →
      ((llwSchedule I hI).runs[a]).job ≠ ((llwSchedule I hI).runs[b]).job := by
    suffices h : ∀ L : List (Run I), L = llwRuns I hI (Finset.univ, 0) →
        ∀ a b : Fin L.length, a < b → (L[a]).completed = true → (L[a]).job ≠ (L[b]).job from
      h _ hruns
    rintro _ rfl
    exact llwRuns_no_run_after_complete I hI Finset.univ 0
  have hspec := (llwSchedule I hI).completionIdx_spec ((llwSchedule I hI).runs[k]).job
  exact hno _ k hgt hspec.2 hspec.1

/-! ### Weight Scaling and Isolated-Job Deletion Invariance -/

private theorem llwRuns_scaleWeights_aux (I : Instance) (hI : I.IsUnit) (α : ℝ) (hα : 0 < α)
    (U : Finset (Fin I.n)) (t : ℝ) :
    (llwRuns (I.scaleWeights α hα) (I.isUnit_scaleWeights hI α hα) (U, t)).map
      (fun r ↦ (r.job, r.start, r.stop, r.completed)) =
    (llwRuns I hI (U, t)).map (fun r ↦ (r.job, r.start, r.stop, r.completed)) := by
  classical
  induction hM : llwMeasure I (U, t) using Nat.strong_induction_on generalizing U t with
  | ind M ih =>
    by_cases hU : U.Nonempty
    · set t_start := max t (U.inf' hU fun m ↦ (I.jobs m).release)
      set avail := U.filter fun m ↦ (I.jobs m).release ≤ t_start
      have havail : avail.Nonempty := by
        obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
        exact ⟨j₀, Finset.mem_filter.mpr
          ⟨hj₀U, by dsimp only [t_start]; rw [← hj₀min]; exact le_max_right _ _⟩⟩
      have hpick : pickHeaviest (I.scaleWeights α hα) avail havail = pickHeaviest I avail havail :=
        pickHeaviest_scaleWeights I α hα avail havail
      have hinter_eq :
          (U.filter fun i ↦ ((I.scaleWeights α hα).jobs
            (pickHeaviest (I.scaleWeights α hα) avail havail)).weight <
            ((I.scaleWeights α hα).jobs i).weight ∧ (I.jobs i).release < lwPhaseEnd t_start) =
          (U.filter fun i ↦ (I.jobs (pickHeaviest I avail havail)).weight < (I.jobs i).weight ∧
            (I.jobs i).release < lwPhaseEnd t_start) := by
        ext i
        simp only [Finset.mem_filter, hpick, mul_lt_mul_iff_right₀ hα]
      have hstep₁ := llwRuns_step (I.scaleWeights α hα) (I.isUnit_scaleWeights hI α hα) hU t
      have hstep₂ := llwRuns_step I hI hU t
      rcases hstep₂ with
        ⟨hi2, r₂, hj2r, hs2r, he2r, hc2r, _, _, hm2, hEq2⟩ |
        ⟨hni2, r₂, hj2r, hs2r, he2r, hc2r, hm2, hEq2⟩
      · rcases hstep₁ with
          ⟨hi1, r₁, hj1r, hs1r, he1r, hc1r, _, _, _, hEq1⟩ |
          ⟨hni1, _, _, _, _, _, _, _⟩
        · have hj_eq : r₁.job = r₂.job := hj1r.trans (hpick.trans hj2r.symm)
          have hs_eq : r₁.start = r₂.start := hs1r.trans hs2r.symm
          have he_eq : r₁.stop = r₂.stop := by rw [he1r, he2r]; congr 1
          rw [hEq1, hEq2]
          simp only [List.map_cons, hj_eq, hs_eq, he_eq, hc1r, hc2r]
          congr 1
          exact ih _ (hM ▸ hm2) U r₂.stop rfl
        · exfalso; exact hni1 (hinter_eq.symm ▸ hi2)
      · rcases hstep₁ with
          ⟨hi1, _, _, _, _, _, _, _, _, _⟩ |
          ⟨_, r₁, hj1r, hs1r, he1r, hc1r, _, hEq1⟩
        · exfalso; exact hni2 (hinter_eq ▸ hi1)
        · have hj_eq : r₁.job = r₂.job := hj1r.trans (hpick.trans hj2r.symm)
          have hs_eq : r₁.start = r₂.start := hs1r.trans hs2r.symm
          have he_eq : r₁.stop = r₂.stop := he1r.trans he2r.symm
          rw [← hj1r] at hEq1
          rw [← hj2r] at hEq2
          rw [hEq1, hEq2]
          simp only [List.map_cons, hj_eq, hs_eq, he_eq, hc1r, hc2r]
          congr 1
          rw [hj2r]
          exact ih _ (hM ▸ hm2) (U.erase (pickHeaviest I avail havail)) r₂.stop rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU, llwRuns_empty, llwRuns_empty]
      rfl

/-- Scaling all job weights by `α > 0` scales the weighted makespan of LLW by `α`. -/
theorem llw_scaleWeights {I : Instance} (hI : I.IsUnit) (α : ℝ) (hα : 0 < α) :
    (llwSchedule (I.scaleWeights α hα) (I.isUnit_scaleWeights hI α hα)).weightedMakespan =
      α * (llwSchedule I hI).weightedMakespan := by
  have hmap := llwRuns_scaleWeights_aux I hI α hα Finset.univ 0
  have hcomp : ∀ j : Fin I.n,
      (llwSchedule (I.scaleWeights α hα) (I.isUnit_scaleWeights hI α hα)).completionTime j =
        (llwSchedule I hI).completionTime j := by
    intro j
    let S1 := llwSchedule (I.scaleWeights α hα) (I.isUnit_scaleWeights hI α hα)
    let S2 := llwSchedule I hI
    have hmem : (j, S2.finalStart j, S2.completionTime j, true) ∈
        S1.runs.map (fun r ↦ (r.job, r.start, r.stop, r.completed)) := by
      rw [llwSchedule_runs, hmap, ← llwSchedule_runs, List.mem_map]
      exact ⟨S2.completionRun j, S2.completionRun_mem j, by
        have h1 := S2.completionRun_job j
        have h2 := S2.completionRun_completed j
        simp [h1, h2]⟩
    rw [List.mem_map] at hmem
    obtain ⟨r₁, hr₁, htuple⟩ := hmem
    simp only [Prod.mk.injEq] at htuple
    obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp hr₁
    have hss := S1.start_stop_eq_of_completed (k := ⟨k, hk.1⟩)
      (by simpa [Fin.getElem_fin, hk.2] using htuple.1)
      (by simpa [Fin.getElem_fin, hk.2] using htuple.2.2.2)
    have h1 : r₁.stop = S1.completionTime j := by simpa [Fin.getElem_fin, hk.2] using hss.2
    exact h1.symm.trans htuple.2.2.1
  apply le_antisymm
  · rw [Schedule.weightedMakespan_le_iff]
    intro j
    rw [hcomp j]
    change α * (I.jobs j).weight * (llwSchedule I hI).completionTime j ≤
      α * (llwSchedule I hI).weightedMakespan
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((llwSchedule I hI).le_weightedMakespan j) hα.le
  · obtain ⟨j, hj⟩ := (llwSchedule I hI).exists_eq_weightedMakespan
    rw [← hj, ← mul_assoc]
    have hle :=
      (llwSchedule (I.scaleWeights α hα) (I.isUnit_scaleWeights hI α hα)).le_weightedMakespan j
    rw [hcomp j] at hle
    exact hle

private theorem llwRuns_map_deleteEmbed {I : Instance} (hI : I.IsUnit) (hn : 1 < I.n) (q : Fin I.n)
    (U : Finset (Fin (I.deleteJob hn q).n)) (t : ℝ) :
    (llwRuns (I.deleteJob hn q) (I.isUnit_deleteJob hI hn q) (U, t)).map
      (fun r ↦ (I.deleteEmbed hn q r.job, r.start, r.stop, r.completed)) =
    (llwRuns I hI (U.map (I.deleteEmbed hn q), t)).map
      (fun r ↦ (r.job, r.start, r.stop, r.completed)) := by
  classical
  let f := I.deleteEmbed hn q
  let I' := I.deleteJob hn q
  let hI' := I.isUnit_deleteJob hI hn q
  induction hM : llwMeasure I' (U, t) using Nat.strong_induction_on generalizing U t with
  | ind M ih =>
    by_cases hU : U.Nonempty
    · have hUf : (U.map f).Nonempty := hU.map
      have hinf_eq : ((U.map f).inf' hUf fun m ↦ (I.jobs m).release) =
          (U.inf' hU fun m ↦ (I'.jobs m).release) := by
        apply le_antisymm
        · obtain ⟨j, hjU, hjeq⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I'.jobs m).release)
          rw [hjeq]
          exact Finset.inf'_le (fun m ↦ (I.jobs m).release) (Finset.mem_map.mpr ⟨j, hjU, rfl⟩)
        · obtain ⟨x, hxM, hxeq⟩ := (U.map f).exists_mem_eq_inf' hUf (fun m ↦ (I.jobs m).release)
          obtain ⟨j, hjU, rfl⟩ := Finset.mem_map.mp hxM
          rw [hxeq]
          exact Finset.inf'_le (fun m ↦ (I'.jobs m).release) hjU
      set t_start := max t (U.inf' hU fun m ↦ (I'.jobs m).release)
      set avail := U.filter fun m ↦ (I'.jobs m).release ≤ t_start
      have havail_map : (U.map f).filter (fun m ↦ (I.jobs m).release ≤
          max t ((U.map f).inf' hUf fun m ↦ (I.jobs m).release)) = avail.map f := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, hinf_eq, avail]
        constructor
        · rintro ⟨⟨j, hjU, rfl⟩, hrel⟩
          exact ⟨j, ⟨hjU, hrel⟩, rfl⟩
        · rintro ⟨j, ⟨hjU, hrel⟩, rfl⟩
          exact ⟨⟨j, hjU, rfl⟩, hrel⟩
      have havail : avail.Nonempty := by
        obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I'.jobs m).release)
        exact ⟨j₀, Finset.mem_filter.mpr
          ⟨hj₀U, by dsimp only [t_start]; rw [← hj₀min]; exact le_max_right _ _⟩⟩
      have hpick : pickHeaviest I ((U.map f).filter fun m ↦ (I.jobs m).release ≤
            max t ((U.map f).inf' hUf fun m ↦ (I.jobs m).release))
            (by rw [havail_map]; exact havail.map) = f (pickHeaviest I' avail havail) := by
        have h1 := pickHeaviest_map_orderEmb f (I.deleteEmbed_strictMono hn q) (fun _ ↦ rfl)
          avail havail
        have h2 : pickHeaviest I ((U.map f).filter fun m ↦ (I.jobs m).release ≤
              max t ((U.map f).inf' hUf fun m ↦ (I.jobs m).release))
              (by rw [havail_map]; exact havail.map) =
            pickHeaviest I (avail.map f) havail.map := by
          congr 1
        exact h2.trans h1
      have hinter_map : ((U.map f).filter fun i ↦
            (I.jobs (pickHeaviest I ((U.map f).filter fun m ↦ (I.jobs m).release ≤
              max t ((U.map f).inf' hUf fun m ↦ (I.jobs m).release))
              (by rw [havail_map]; exact havail.map))).weight < (I.jobs i).weight ∧
            (I.jobs i).release < lwPhaseEnd
              (max t ((U.map f).inf' hUf fun m ↦ (I.jobs m).release))) =
          (U.filter fun i ↦
            (I'.jobs (pickHeaviest I' avail havail)).weight < (I'.jobs i).weight ∧
            (I'.jobs i).release < lwPhaseEnd t_start).map f := by
        rw [hpick]
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, hinf_eq]
        constructor
        · rintro ⟨⟨j, hjU, rfl⟩, hw, hr⟩
          exact ⟨j, ⟨hjU, hw, hr⟩, rfl⟩
        · rintro ⟨j, ⟨hjU, hw, hr⟩, rfl⟩
          exact ⟨⟨j, hjU, rfl⟩, hw, hr⟩
      have hstep₁ := llwRuns_step I' hI' hU t
      have hstep₂ := llwRuns_step I hI hUf t
      rcases hstep₁ with
        ⟨hi1, r₁, hj1r, hs1r, he1r, hc1r, _, _, hm1, hEq1⟩ |
        ⟨hni1, r₁, hj1r, hs1r, he1r, hc1r, hm1, hEq1⟩
      · rcases hstep₂ with
          ⟨hi2, r₂, hj2r, hs2r, he2r, hc2r, _, _, _, hEq2⟩ |
          ⟨hni2, _, _, _, _, _, _, _⟩
        · have hj_eq : f r₁.job = r₂.job := by rw [hj1r, ← hpick, hj2r]
          have hs_eq : r₁.start = r₂.start := by rw [hs1r, hs2r, hinf_eq]
          have he_eq : r₁.stop = r₂.stop := by
            rw [he1r, he2r]
            apply le_antisymm
            · obtain ⟨x, hx2, hxeq⟩ := Finset.exists_mem_eq_inf' hi2 (fun m ↦ (I.jobs m).release)
              rw [hinter_map, Finset.mem_map] at hx2
              obtain ⟨y, hy1, rfl⟩ := hx2
              rw [hxeq]; exact Finset.inf'_le (fun m ↦ (I'.jobs m).release) hy1
            · obtain ⟨y, hy1, hyeq⟩ := Finset.exists_mem_eq_inf' hi1 (fun m ↦ (I'.jobs m).release)
              rw [hyeq]
              exact Finset.inf'_le (fun m ↦ (I.jobs m).release)
                (by rw [hinter_map, Finset.mem_map]; exact ⟨y, hy1, rfl⟩)
          rw [hEq1, hEq2]
          simp only [List.map_cons, hs_eq, he_eq, hc1r, hc2r]
          congr 1
          · exact Prod.ext hj_eq rfl
          · rw [← he_eq]
            exact ih _ (hM ▸ hm1) U r₁.stop rfl
        · exfalso; exact hni2 (by rw [hinter_map]; exact hi1.map)
      · rcases hstep₂ with
          ⟨hi2, _, _, _, _, _, _, _, _, _⟩ |
          ⟨_, r₂, hj2r, hs2r, he2r, hc2r, _, hEq2⟩
        · exfalso
          rw [hinter_map] at hi2
          obtain ⟨x, hx⟩ := hi2
          obtain ⟨y, hy, _⟩ := Finset.mem_map.mp hx
          exact hni1 ⟨y, hy⟩
        · have hj_eq : f r₁.job = r₂.job := by rw [hj1r, ← hpick, hj2r]
          have hs_eq : r₁.start = r₂.start := by rw [hs1r, hs2r, hinf_eq]
          have he_eq : r₁.stop = r₂.stop := by rw [he1r, he2r, hinf_eq]
          have herase : (U.map f).erase (f (pickHeaviest I' avail havail)) =
              (U.erase (pickHeaviest I' avail havail)).map f := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_map]
            constructor
            · rintro ⟨hne, ⟨j, hjU, rfl⟩⟩
              exact ⟨j, ⟨fun h ↦ hne (congrArg f h), hjU⟩, rfl⟩
            · rintro ⟨j, ⟨hne, hjU⟩, rfl⟩
              exact ⟨fun h ↦ hne (f.injective h), ⟨j, hjU, rfl⟩⟩
          rw [← hj1r] at hEq1
          rw [← hj2r] at hEq2
          rw [hEq1, hEq2]
          simp only [List.map_cons, hs_eq, he_eq, hc1r, hc2r]
          congr 1
          · exact Prod.ext hj_eq rfl
          · rw [← hj_eq, hj1r, herase, ← he_eq]
            exact ih _ (hM ▸ hm1) (U.erase (pickHeaviest I' avail havail)) r₁.stop rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.map_empty, llwRuns_empty, llwRuns_empty]
      rfl

/-- **Isolated first-job deletion invariance** (used in minimality of `I₁` in Properties 4 & 5):
if every job `i ≠ q` arrives strictly after `(I.jobs q).release + 1`, then deleting `q` preserves
the completion times of all remaining jobs under LLW. -/
theorem llw_delete_isolated_first {I : Instance} (hI : I.IsUnit) (hn : 1 < I.n) {q : Fin I.n}
    (hiso : ∀ i : Fin I.n, i ≠ q → (I.jobs q).release + 1 < (I.jobs i).release) :
    ∀ j : Fin (I.deleteJob hn q).n,
      (llwSchedule (I.deleteJob hn q) (I.isUnit_deleteJob hI hn q)).completionTime j =
        (llwSchedule I hI).completionTime (I.deleteEmbed hn q j) := by
  classical
  let f := I.deleteEmbed hn q
  let I' := I.deleteJob hn q
  let hI' := I.isUnit_deleteJob hI hn q
  have hU_ne : (Finset.univ : Finset (Fin I.n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr I.fin_nonempty
  have hinf_eq : (Finset.univ.inf' hU_ne fun m ↦ (I.jobs m).release) = (I.jobs q).release := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ q)
    · refine Finset.le_inf' hU_ne _ fun m _ ↦ ?_
      by_cases hmq : m = q
      · rw [hmq]
      · linarith [hiso m hmq]
  have hmax0 : max (0 : ℝ) (Finset.univ.inf' hU_ne fun m ↦ (I.jobs m).release) =
      (I.jobs q).release := by
    rw [hinf_eq, max_eq_right (I.jobs q).release_nonneg]
  have havail_eq : (Finset.univ.filter fun m ↦
      (I.jobs m).release ≤ max (0 : ℝ) (Finset.univ.inf' hU_ne fun m ↦ (I.jobs m).release)) =
      {q} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmax0, Finset.mem_singleton]
    constructor
    · intro hle
      by_contra hne
      linarith [hiso m hne]
    · rintro rfl; exact le_rfl
  have hpick_q : pickHeaviest I
      (Finset.univ.filter fun m ↦
        (I.jobs m).release ≤ max (0 : ℝ) (Finset.univ.inf' hU_ne fun m ↦ (I.jobs m).release))
      (by rw [havail_eq]; exact Finset.singleton_nonempty q) = q := by
    have hmem := pickHeaviest_mem I
      (Finset.univ.filter fun m ↦
        (I.jobs m).release ≤ max (0 : ℝ) (Finset.univ.inf' hU_ne fun m ↦ (I.jobs m).release))
      (by rw [havail_eq]; exact Finset.singleton_nonempty q)
    have hsub : ∀ x : Fin I.n, x ∈ Finset.univ.filter (fun m ↦
        (I.jobs m).release ≤ max (0 : ℝ) (Finset.univ.inf' hU_ne fun m ↦ (I.jobs m).release)) →
        x = q := fun x hx ↦ Finset.mem_singleton.mp (by rwa [← havail_eq])
    exact hsub _ hmem
  have hno_int : ¬ (Finset.univ.filter fun i ↦
      (I.jobs (pickHeaviest I
        (Finset.univ.filter fun m ↦
          (I.jobs m).release ≤ max (0 : ℝ) (Finset.univ.inf' hU_ne fun m ↦ (I.jobs m).release))
        (by rw [havail_eq]; exact Finset.singleton_nonempty q))).weight < (I.jobs i).weight ∧
      (I.jobs i).release < lwPhaseEnd (max (0 : ℝ) (Finset.univ.inf' hU_ne fun m ↦
        (I.jobs m).release))).Nonempty := by
    rintro ⟨i, hi⟩
    have hi_spec := Finset.mem_filter.mp hi
    rw [hpick_q, hmax0] at hi_spec
    have hne : i ≠ q := by
      intro h; rw [h] at hi_spec; exact lt_irrefl _ hi_spec.2.1
    have hlt1 := hiso i hne
    have hlt2 := lwPhaseEnd_lt_add_one (I.jobs q).release_nonneg
    linarith [hi_spec.2.2]
  obtain ⟨r₀, hjr₀, hsr₀, her₀, _, hEq_I⟩ := llwRuns_complete I hI hU_ne 0 hno_int
  have hjr₀' : r₀.job = q := hjr₀.trans hpick_q
  have her₀' : r₀.stop = (I.jobs q).release + 1 := by rw [her₀, hsr₀, hmax0]
  have herase_map : (Finset.univ : Finset (Fin I.n)).erase q = Finset.univ.map f := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
    constructor
    · intro hne
      exact I.exists_deleteEmbed_eq hn q hne
    · rintro ⟨j, rfl⟩
      exact I.deleteEmbed_ne hn q j
  have hU' : (Finset.univ.erase q : Finset (Fin I.n)).Nonempty := by
    rw [herase_map]; exact (Finset.univ_nonempty_iff.mpr I'.fin_nonempty).map
  have hinf_gt : r₀.stop ≤ ((Finset.univ.erase q).inf' hU' fun m ↦ (I.jobs m).release) := by
    obtain ⟨m, hm, hmeq⟩ := (Finset.univ.erase q).exists_mem_eq_inf' hU'
      (fun m ↦ (I.jobs m).release)
    rw [hmeq, her₀']
    exact (hiso m (Finset.mem_erase.mp hm).1).le
  have hinf_nonneg : (0 : ℝ) ≤ ((Finset.univ.erase q).inf' hU' fun m ↦ (I.jobs m).release) :=
    Finset.le_inf' hU' _ fun m _ ↦ (I.jobs m).release_nonneg
  have hsame_t : llwRuns I hI (Finset.univ.erase q, r₀.stop) =
      llwRuns I hI (Finset.univ.erase q, 0) :=
    llwRuns_eq_of_le_inf I hI hU' hinf_gt hinf_nonneg
  have hmap := llwRuns_map_deleteEmbed hI hn q Finset.univ 0
  rw [← herase_map, ← hsame_t] at hmap
  intro j
  let S1 := llwSchedule I' hI'
  let S2 := llwSchedule I hI
  have hmem1 : (f j, S1.finalStart j, S1.completionTime j, true) ∈
      (llwRuns I hI (Finset.univ.erase q, r₀.stop)).map
        (fun r ↦ (r.job, r.start, r.stop, r.completed)) := by
    rw [← hmap, ← llwSchedule_runs, List.mem_map]
    exact ⟨S1.completionRun j, S1.completionRun_mem j, by
      have h1 := S1.completionRun_job j
      have h2 := S1.completionRun_completed j
      simp [f, h1, h2]⟩
  rw [List.mem_map] at hmem1
  obtain ⟨r₂, hr₂_tail, htuple⟩ := hmem1
  simp only [Prod.mk.injEq] at htuple
  have hr₂ : r₂ ∈ S2.runs := by
    rw [llwSchedule_runs, hEq_I, hjr₀']
    exact List.mem_cons_of_mem _ hr₂_tail
  obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp hr₂
  have hk2 : S2.runs[k]'hk.1 = r₂ := hk.2
  have hss := S2.start_stop_eq_of_completed (k := ⟨k, hk.1⟩) (j := f j)
    (by rw [Fin.getElem_fin, hk2]; exact htuple.1)
    (by rw [Fin.getElem_fin, hk2]; exact htuple.2.2.2)
  have h1 : r₂.stop = S2.completionTime (f j) := by rw [← hk2]; exact hss.2
  exact htuple.2.2.1.symm.trans h1

/-! ### Lemma 1: Lower Bound on the Competitive Ratio of LLW (`main.tex:242–253`) -/

/-- Two-job tight instance for Lemma 1 (`main.tex:246–252`): job 1 arrives at `llwThreshold` with
weight `1`, and job 2 arrives at `llwThreshold + ε` with weight `2`. -/
noncomputable abbrev llwTightInst (ε : ℝ) (hε : 0 < ε) : Instance where
  n := 2
  nonempty := by decide
  jobs
    | ⟨0, _⟩ =>
      { release := llwThreshold
        processing := 1
        weight := 1
        release_nonneg := llwThreshold_pos.le
        processing_nonneg := zero_le_one
        weight_pos := zero_lt_one }
    | ⟨1, _⟩ =>
      { release := llwThreshold + ε
        processing := 1
        weight := 2
        release_nonneg := by linarith [llwThreshold_pos]
        processing_nonneg := zero_le_one
        weight_pos := by norm_num }

/-- `llwTightInst ε hε` has unit processing times. -/
theorem llwTightInst_isUnit (ε : ℝ) (hε : 0 < ε) : (llwTightInst ε hε).IsUnit := by
  rw [Instance.isUnit_iff]; intro j
  match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- On `llwTightInst ε hε`, `opt ≤ 2 * (llwThreshold + ε + 1)`. -/
theorem opt_llwTightInst_le {ε : ℝ} (hε : 0 < ε) :
    opt (llwTightInst ε hε) ≤ 2 * (llwThreshold + ε + 1) := by
  let I := llwTightInst ε hε
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hπ0 : π (0 : Fin 2) = 1 := by decide
  have hπ1 : π (1 : Fin 2) = 0 := by decide
  refine le_trans (opt_le_permSchedule I π) ?_
  rw [Schedule.weightedMakespan_le_iff]
  have hps0 : permStart I π 0 = llwThreshold + ε := by
    rw [permStart_zero]
    change (I.jobs (π 0)).release = llwThreshold + ε
    rw [hπ0]
  have hps1 : permStart I π 1 = llwThreshold + ε + 1 := by
    rw [permStart_succ I π (by decide : 0 + 1 < 2), hps0]
    change max (I.jobs (π 1)).release (llwThreshold + ε + (I.jobs (π 0)).processing) =
      llwThreshold + ε + 1
    rw [hπ1, hπ0]
    change max llwThreshold (llwThreshold + ε + 1) = llwThreshold + ε + 1
    exact max_eq_right (by linarith)
  intro j
  match j with
  | ⟨0, _⟩ =>
    have hct := permSchedule_completionTime I π (1 : Fin 2)
    rw [hπ1] at hct
    change (I.jobs (0 : Fin 2)).weight * (permSchedule I π).completionTime (0 : Fin 2) ≤ _
    rw [hct, Fin.val_one, hps1]
    change (1 : ℝ) * (llwThreshold + ε + 1 + 1) ≤ 2 * (llwThreshold + ε + 1)
    linarith [llwThreshold_gt]
  | ⟨1, _⟩ =>
    have hct := permSchedule_completionTime I π (0 : Fin 2)
    rw [hπ0] at hct
    change (I.jobs (1 : Fin 2)).weight * (permSchedule I π).completionTime (1 : Fin 2) ≤ _
    rw [hct, Fin.val_zero, hps0]

/-- On `llwTightInst ε hε`, LLW completes job 1 first (no interruption at `t ≥ llwThreshold`) and
job 2 finishes at `llwThreshold + 2`. -/
theorem llw_llwTightInst_ge {ε : ℝ} (hε : 0 < ε) :
    2 * (llwThreshold + 2) ≤
      (llw.run (llwTightInst ε hε) (llwTightInst_isUnit ε hε)).weightedMakespan := by
  let I := llwTightInst ε hε
  let hI := llwTightInst_isUnit ε hε
  let S := llwSchedule I hI
  rw [llw_run]
  change 2 * (llwThreshold + 2) ≤ S.weightedMakespan
  have h0_comp_lt_1 : S.completionTime (0 : Fin 2) ≤ S.finalStart (1 : Fin 2) := by
    rcases S.pairwise_nonoverlap (i := (0 : Fin 2)) (j := (1 : Fin 2))
        (Fin.ne_of_val_ne (by decide)) with h01 | h10
    · exact h01
    · exfalso
      have hrel0 : (I.jobs (0 : Fin 2)).release = llwThreshold := rfl
      have hrel1 : (I.jobs (1 : Fin 2)).release = llwThreshold + ε := rfl
      have hlt_c0 : llwThreshold < S.completionTime (0 : Fin 2) := by
        rw [S.completionTime_eq_unit hI (0 : Fin 2)]
        linarith [S.release_le_finalStart (0 : Fin 2)]
      obtain ⟨r, hr, hrs, _⟩ :=
        llw_no_idle hI (j := (0 : Fin 2)) (t := llwThreshold) (by rw [hrel0]) hlt_c0
      have hr_job : r.job = (0 : Fin 2) := by
        match hj : r.job with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ =>
          have := r.release_le_start
          rw [hj, hrel1] at this
          linarith
      have hr_comp : r.completed = true := by
        by_contra hnc
        have hfalse : r.completed = false := by cases h : r.completed <;> simp_all
        obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp hr
        have hspec := llw_interrupted_spec hI ⟨k, hk.1⟩
          (by simpa [Fin.getElem_fin, hk.2] using hfalse)
        have hrs_ge : llwThreshold ≤ r.start := by
          have := r.release_le_start; rw [hr_job, hrel0] at this; exact this
        have hlt_th : r.start < llwThreshold := by simpa [Fin.getElem_fin, hk.2] using hspec.1
        linarith
      obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp hr
      have hk2 : S.runs[k]'hk.1 = r := hk.2
      have hss := S.start_stop_eq_of_completed (k := ⟨k, hk.1⟩) (j := (0 : Fin 2))
        (by rw [Fin.getElem_fin, hk2]; exact hr_job)
        (by rw [Fin.getElem_fin, hk2]; exact hr_comp)
      have hs0_le : S.finalStart (0 : Fin 2) ≤ llwThreshold := by
        have : r.start = S.finalStart (0 : Fin 2) := by
          rw [← hk2]; exact hss.1
        linarith
      have hc1_ge : llwThreshold + ε + 1 ≤ S.completionTime (1 : Fin 2) := by
        rw [S.completionTime_eq_unit hI (1 : Fin 2)]
        have := S.release_le_finalStart (1 : Fin 2)
        rw [hrel1] at this
        linarith
      linarith
  have hc0_ge : llwThreshold + 1 ≤ S.completionTime (0 : Fin 2) := by
    rw [S.completionTime_eq_unit hI (0 : Fin 2)]
    have : (I.jobs (0 : Fin 2)).release = llwThreshold := rfl
    linarith [S.release_le_finalStart (0 : Fin 2)]
  have hc1_ge : llwThreshold + 2 ≤ S.completionTime (1 : Fin 2) := by
    rw [S.completionTime_eq_unit hI (1 : Fin 2)]
    linarith
  have hm1 := S.le_weightedMakespan (1 : Fin 2)
  have hw1 : (I.jobs (1 : Fin 2)).weight = 2 := rfl
  rw [hw1] at hm1
  linarith

/-- **Lemma 1** (`arXiv:2510.09589`, Section 3, `main.tex:242–253`): the competitive ratio of
`llw` is at least `R`, witnessed by `llwTightInst ε` as `ε → 0⁺`. -/
theorem llw_competitive_ratio_ge {c : ℝ} (hc : c < R) :
    ∃ (I : Instance) (hI : I.IsUnit), c < (llw.run I hI).weightedMakespan / opt I := by
  have hT_add : (llwThreshold + 2) / (llwThreshold + 1) = R := llwThreshold_add_two_div
  have hT1_pos : 0 < llwThreshold + 1 := by linarith [llwThreshold_pos]
  by_cases hc0 : c ≤ 0
  · refine ⟨llwTightInst 1 zero_lt_one, llwTightInst_isUnit 1 zero_lt_one, ?_⟩
    have hpos := div_pos ((llw.run _ (llwTightInst_isUnit 1 zero_lt_one)).weightedMakespan_pos_unit
      (llwTightInst_isUnit 1 zero_lt_one)) (opt_pos_unit (llwTightInst_isUnit 1 zero_lt_one))
    linarith
  · push Not at hc0
    have hgap : 0 < (llwThreshold + 2) / c - (llwThreshold + 1) := by
      rw [sub_pos, lt_div_iff₀ hc0]
      have hmul : R * (llwThreshold + 1) = llwThreshold + 2 := by
        rw [← hT_add, div_mul_cancel₀ _ hT1_pos.ne']
      nlinarith
    let ε : ℝ := ((llwThreshold + 2) / c - (llwThreshold + 1)) / 2
    have hε : 0 < ε := by positivity
    refine ⟨llwTightInst ε hε, llwTightInst_isUnit ε hε, ?_⟩
    have hopt_pos : 0 < opt (llwTightInst ε hε) := opt_pos_unit (llwTightInst_isUnit ε hε)
    rw [lt_div_iff₀ hopt_pos]
    have hopt_le := opt_llwTightInst_le hε
    have hllw_ge := llw_llwTightInst_ge hε
    have hc_mul : c * (2 * (llwThreshold + ε + 1)) < 2 * (llwThreshold + 2) := by
      have h1 : llwThreshold + ε + 1 < (llwThreshold + 2) / c := by
        dsimp only [ε]; linarith
      have h2 := (lt_div_iff₀ hc0).mp h1
      linarith
    have h3 : c * opt (llwTightInst ε hε) ≤ c * (2 * (llwThreshold + ε + 1)) :=
      mul_le_mul_of_nonneg_left hopt_le hc0.le
    linarith

/-- Every competitive ratio bound `c` satisfied by `llw` must satisfy `R ≤ c`. -/
theorem llw_isUnitCompetitive_ge {c : ℝ} (hc : IsUnitCompetitive llw c) : R ≤ c := by
  by_contra hlt
  push Not at hlt
  obtain ⟨I, hI, hgt⟩ := llw_competitive_ratio_ge hlt
  have hle := (div_le_iff₀ (opt_pos_unit hI)).mpr (hc.le I hI)
  linarith

/-- Lower bound `ENNReal.ofReal R ≤ unitCompetitiveRatio llw` in `ℝ≥0∞`. -/
theorem ofReal_R_le_unitCompetitiveRatio_llw :
    ENNReal.ofReal R ≤ unitCompetitiveRatio llw := by
  by_contra hlt
  push Not at hlt
  have hne_top : unitCompetitiveRatio llw ≠ ⊤ := ne_top_of_lt hlt
  have hlt_real : (unitCompetitiveRatio llw).toReal < R := by
    rw [← ENNReal.ofReal_lt_ofReal_iff R_pos]
    rwa [ENNReal.ofReal_toReal hne_top]
  obtain ⟨I, hI, hgt⟩ := llw_competitive_ratio_ge hlt_real
  have hle_enn := ofReal_le_unitCompetitiveRatio (A := llw) hI le_rfl
  have hgt_enn : unitCompetitiveRatio llw <
      ENNReal.ofReal ((llw.run I hI).weightedMakespan / opt I) := by
    rw [← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos
      ((llw.run I hI).weightedMakespan_pos_unit hI) (opt_pos_unit hI))).mpr hgt
  exact not_lt_of_ge hle_enn hgt_enn

end Papers.arxiv_2510_09589
