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

public import Papers.arxiv_2510_09589.LLWProperties

import Mathlib.Tactic.Linarith

/-!
# Properties 3–5 and Theorem 2: Exact `R`-Competitiveness of LLW

Completes Section 3 (`main.tex:346–455`, `main.tex:290–292`) of Amouzandeh et al.
(`arXiv:2510.09589`): proves Properties 3, 4, and 5 (`prop:not2`, `prop:lighter`, `prop:not1`),
rules out minimal counterexamples in Case 1, and combines Case 1, Case 2, and Lemma 1 to establish
Theorem 2 (`LLW` is `R`-competitive and this bound is tight).

## Main results

* `Papers.arxiv_2510_09589.property_not2`: Property 3 (`main.tex:346–365`).
* `Papers.arxiv_2510_09589.property_lighter`: Property 4 (`main.tex:368–379`).
* `Papers.arxiv_2510_09589.property_not1`: Property 5 (`main.tex:381–411`).
* `Papers.arxiv_2510_09589.llw_le_R_opt`: every unit-job instance satisfies
  `(llw.run I hI).weightedMakespan ≤ R * opt I`.
* `Papers.arxiv_2510_09589.llw_is_R_competitive`,
  `Papers.arxiv_2510_09589.llw_competitive_ratio_tight`,
  `Papers.arxiv_2510_09589.llw_unitCompetitiveRatio_eq`,
  `Papers.arxiv_2510_09589.llw_sSup_ratio_eq_R`: Theorem 2 (`main.tex:290–292`).
-/

public section

namespace Papers.arxiv_2510_09589

/-! ### Property 3 (`prop:not2`, `main.tex:346–365`) -/

/-- **Property 3** (`arXiv:2510.09589`, Section 3, `prop:not2`): in any counterexample where the
critical job is lightest in `S`, LLW does not complete two distinct jobs before `blockStart`. -/
theorem property_not2 {I : Instance} (hI : I.IsUnit) (hce : IsCounterexample I hI)
    (hlight : CriticalIsLightest I hI) {q₁ q₂ : Fin I.n}
    (hq₁ : (llwSchedule I hI).completionTime q₁ < blockStart I hI)
    (hq₂ : (llwSchedule I hI).completionTime q₂ < blockStart I hI) :
    q₁ = q₂ := by
  by_contra hne
  let S := llwSchedule I hI
  let c := criticalJob I hI
  let k := (criticalBlock I hI).card
  have hprop2 := property_h hI hce hlight
  have hs1_lt_th : blockStart I hI < llwThreshold := hprop2.2.1.2
  have hk2 : 2 ≤ k := hprop2.2.2.2.2.1
  have hwc_pos : 0 < (I.jobs c).weight := (I.jobs c).weight_pos
  -- Helper proving the contradiction when `a ≠ b` satisfy `C_a ≤ s_b` and `C_b < blockStart`.
  have hordered : ∀ a b : Fin I.n, a ≠ b →
      S.completionTime a ≤ S.finalStart b →
      S.completionTime a < blockStart I hI →
      S.completionTime b < blockStart I hI → False := by
    intro a b hab hab_ord ha_lt hb_lt
    have ha_not : a ∉ criticalBlock I hI := fun hm ↦ by
      have hb := criticalBlock_bounds hI hm
      have hce_a := S.completionTime_eq_unit hI a
      linarith
    have hb_not : b ∉ criticalBlock I hI := fun hm ↦ by
      have hb := criticalBlock_bounds hI hm
      have hce_b := S.completionTime_eq_unit hI b
      linarith
    have hsb_ge1 : 1 ≤ S.finalStart b :=
      le_trans (S.one_le_completionTime_unit hI a) hab_ord
    by_cases hwb : (I.jobs b).weight < (I.jobs c).weight
    · -- `w_b < w_c`: every job in `S` arrives at `≥ lwPhaseEnd s_b ≥ lwPhaseEnd 1 = 3/R - 1`.
      have hrel_S : ∀ x ∈ criticalBlock I hI, lwPhaseEnd 1 ≤ (I.jobs x).release := by
        intro x hx
        have hbx := criticalBlock_bounds hI hx
        have hce_x := S.completionTime_eq_unit hI x
        have hce_b := S.completionTime_eq_unit hI b
        have hunc : S.finalStart b < S.completionTime x := by linarith
        have hwt : (I.jobs b).weight < (I.jobs x).weight := lt_of_lt_of_le hwb (hlight x hx)
        have h1 := (llw_uninterrupted_no_heavier hI hunc hwt).2
        exact le_trans (lwPhaseEnd_strictMono.monotone hsb_ge1) h1
      have hopt_ge := mul_add_card_le_opt hI (criticalBlock_nonempty I hI)
        (w₀ := (I.jobs c).weight) (t₀ := lwPhaseEnd 1) hwc_pos.le hlight hrel_S
      have hR_lw1 : R * (lwPhaseEnd 1 + 1) = 3 := by
        linarith [R_mul_lwPhaseEnd_add_one 1]
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hbound : llwThreshold + (k : ℝ) ≤ R * (lwPhaseEnd 1 + (k : ℝ)) := by
        have h1 : R * (lwPhaseEnd 1 + (k : ℝ)) = 3 + R * ((k : ℝ) - 1) := by linarith
        have h2 : (130977 / 100000 : ℝ) * ((k : ℝ) - 1) ≤ R * ((k : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right R_gt.le (by linarith)
        linarith [llwThreshold_lt]
      have hllw := llw_weightedMakespan_eq_block I hI
      have hcontra : S.weightedMakespan ≤ R * opt I := by
        rw [hllw]
        have h1 : blockStart I hI + (k : ℝ) ≤ R * (lwPhaseEnd 1 + (k : ℝ)) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
        have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
        linarith
      exact not_lt_of_ge hcontra hce
    · push Not at hwb
      by_cases hwa : (I.jobs c).weight ≤ (I.jobs a).weight
      · -- Both `a` and `b` have weight `≥ w_c`, giving `k + 2` heavy jobs in `S ∪ {a, b}`.
        let A : Finset (Fin I.n) := insert a (insert b (criticalBlock I hI))
        have ha_not_bS : a ∉ insert b (criticalBlock I hI) := by
          simp [hab, ha_not]
        have hA_card : A.card = k + 2 := by
          rw [Finset.card_insert_of_notMem ha_not_bS, Finset.card_insert_of_notMem hb_not]
        have hA_ne : A.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
        have hA_wt : ∀ x ∈ A, (I.jobs c).weight ≤ (I.jobs x).weight := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hwa
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hwb
            · exact hlight x hx2
        have hopt_ge := mul_add_card_le_opt hI hA_ne (w₀ := (I.jobs c).weight) (t₀ := 0)
          hwc_pos.le hA_wt (fun x _ ↦ (I.jobs x).release_nonneg)
        rw [zero_add, hA_card] at hopt_ge
        have hbound := prop_not2_case1 hk2
        have hllw := llw_weightedMakespan_eq_block I hI
        have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast] at hopt_ge
        have hcontra : S.weightedMakespan ≤ R * opt I := by
          rw [hllw]
          have h1 : blockStart I hI + (k : ℝ) ≤ R * ((k : ℝ) + 2) := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
          have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
          linarith
        exact not_lt_of_ge hcontra hce
      · -- `w_a < w_c ≤ w_b`: every job in `S ∪ {b}` arrives at `≥ lwPhaseEnd s_a ≥ 2/R - 1`.
        push Not at hwa
        let A : Finset (Fin I.n) := insert b (criticalBlock I hI)
        have hA_card : A.card = k + 1 := Finset.card_insert_of_notMem hb_not
        have hA_ne : A.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
        have hA_wt : ∀ x ∈ A, (I.jobs c).weight ≤ (I.jobs x).weight := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hwb
          · exact hlight x hx1
        have hA_rel : ∀ x ∈ A, lwPhaseEnd 0 ≤ (I.jobs x).release := by
          intro x hx
          have hce_a := S.completionTime_eq_unit hI a
          have hunc : S.finalStart a < S.completionTime x := by
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · have hce_x := S.completionTime_eq_unit hI x; linarith
            · have hbx := criticalBlock_bounds hI hx1
              have hce_x := S.completionTime_eq_unit hI x; linarith
          have hwt : (I.jobs a).weight < (I.jobs x).weight := lt_of_lt_of_le hwa (hA_wt x hx)
          have h1 := (llw_uninterrupted_no_heavier hI hunc hwt).2
          exact le_trans (lwPhaseEnd_strictMono.monotone (S.finalStart_nonneg a)) h1
        have hopt_ge := mul_add_card_le_opt hI hA_ne (w₀ := (I.jobs c).weight)
          (t₀ := lwPhaseEnd 0) hwc_pos.le hA_wt hA_rel
        rw [hA_card] at hopt_ge
        have hlw0 : lwPhaseEnd 0 + ((k + 1 : ℕ) : ℝ) = 2 / R + (k : ℝ) := by
          have hR_lw0 : R * (lwPhaseEnd 0 + 1) = 2 := by
            simpa using R_mul_lwPhaseEnd_add_one 0
          have hlw0_val : lwPhaseEnd 0 + 1 = 2 / R :=
            eq_div_of_mul_eq R_pos.ne' (by linarith)
          push_cast
          linarith
        rw [hlw0] at hopt_ge
        have hbound := prop_not2_case2 hk2
        have hllw := llw_weightedMakespan_eq_block I hI
        have hcontra : S.weightedMakespan ≤ R * opt I := by
          rw [hllw]
          have h1 : blockStart I hI + (k : ℝ) ≤ R * (2 / R + (k : ℝ)) := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
          have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
          linarith
        exact not_lt_of_ge hcontra hce
  rcases S.pairwise_nonoverlap hne with h12 | h21
  · exact hordered q₁ q₂ hne h12 hq₁ hq₂
  · exact hordered q₂ q₁ (Ne.symm hne) h21 hq₂ hq₁

/-! ### Reusable Helper for a Unique Job Completing Before `blockStart` -/

/-- In a minimal counterexample where `criticalJob` is lightest in `S`, if a job `q` completes
strictly before `blockStart`, then:
1. `q` is the unique job completing before `blockStart`,
2. `(I.jobs q).release = finalStart q`,
3. `completionIdx q + 1 < blockStartIdx`,
4. every run in `(completionIdx q, blockStartIdx)` is interrupted, and
5. run `completionIdx q + 1` starts immediately at `completionTime q` (no idling after `q`). -/
private theorem unique_before_blockStart_spec {I : Instance} (hI : I.IsUnit)
    (hmin : IsMinimalCounterexample I hI) (hlight : CriticalIsLightest I hI)
    {q : Fin I.n} (hq_lt : (llwSchedule I hI).completionTime q < blockStart I hI) :
    let S := llwSchedule I hI
    let iq := S.completionIdx q
    (∀ j : Fin I.n, S.completionTime j < blockStart I hI → j = q) ∧
    (I.jobs q).release = S.finalStart q ∧
    ∃ hlt : iq.val + 1 < blockStartIdx I hI,
      (∀ p (hp : p < S.runs.length), iq.val + 1 ≤ p → p < blockStartIdx I hI →
        (S.runs[p]'hp).completed = false) ∧
      (S.runs[iq.val + 1]'(lt_trans hlt (blockStartIdx_lt_length I hI))).start =
        S.completionTime q := by
  let S := llwSchedule I hI
  have hlenS : S.runs.length = (llwSchedule I hI).runs.length := rfl
  let bs : Fin S.runs.length := ⟨blockStartIdx I hI, blockStartIdx_lt_length I hI⟩
  let iq := S.completionIdx q
  have huniq : ∀ j : Fin I.n, S.completionTime j < blockStart I hI → j = q :=
    fun j hj ↦ property_not2 hI hmin.1 hlight hj hq_lt
  have hrel_q : (I.jobs q).release = S.finalStart q := by
    have hnoc_q : ∀ j : Fin I.n, S.completionTime j ≠ (S.runs[iq]).start := by
      intro j hjeq
      rw [← S.finalStart_eq_getElem q] at hjeq
      have hce_q := S.completionTime_eq_unit hI q
      have hj_lt : S.completionTime j < blockStart I hI := by linarith
      have hjq := huniq j hj_lt
      rw [hjq] at hjeq
      linarith
    have h := llw_start_eq_release_of_no_completion hI iq hnoc_q
    rw [(S.completionIdx_spec q).1, ← S.finalStart_eq_getElem q] at h
    exact h
  have hiq_lt_bs : iq.val < blockStartIdx I hI := by
    by_contra hge
    push Not at hge
    have hs_ge : blockStart I hI ≤ S.finalStart q := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hget : S.runs[iq] = S.runs[bs] := by
          congr 1; exact Fin.ext heq.symm
        rw [S.finalStart_eq_getElem q, hget, blockStart_eq]; exact le_rfl
      · have hstep := S.stop_le_start_of_lt (a := bs) (b := iq) hlt
        rw [← S.finalStart_eq_getElem q] at hstep
        have hlt_s := llw_run_start_lt_stop hI bs
        have hbs_start : (S.runs[bs]).start = blockStart I hI := (blockStart_eq I hI).symm
        linarith
    have hce_q := S.completionTime_eq_unit hI q
    linarith
  have hprop2 := property_h hI hmin.1 hlight
  obtain ⟨hpos, hprev_nc, _, _, _⟩ := hprop2.1
  have hiq_ne_prev : iq.val ≠ blockStartIdx I hI - 1 := by
    intro heq
    have hc1 := (S.completionIdx_spec q).2
    let prev : Fin S.runs.length :=
      ⟨blockStartIdx I hI - 1, by have := blockStartIdx_lt_length I hI; omega⟩
    have hget : S.runs[iq] = S.runs[prev] := by
      congr 1; exact Fin.ext heq
    rw [hget, hprev_nc] at hc1
    exact Bool.noConfusion hc1
  have hlt : iq.val + 1 < blockStartIdx I hI := by omega
  have hinter : ∀ p (hp : p < S.runs.length), iq.val + 1 ≤ p → p < blockStartIdx I hI →
      (S.runs[p]'hp).completed = false := by
    intro p hp hp1 hp2
    by_contra hnc
    have hcomp : (S.runs[p]'hp).completed = true := by
      cases h : (S.runs[p]'hp).completed <;> simp_all
    let j := (S.runs[p]'hp).job
    have hss := S.start_stop_eq_of_completed (k := ⟨p, hp⟩) (j := j) rfl hcomp
    have hstep := S.stop_le_start_of_lt (a := ⟨p, hp⟩) (b := bs) hp2
    have hj_le : S.completionTime j ≤ blockStart I hI := by
      rw [← hss.2, blockStart_eq]; exact hstep
    have hj_lt : S.completionTime j < blockStart I hI :=
      lt_of_le_of_ne hj_le (no_completion_at_blockStart I hI j)
    have hjq : j = q := huniq j hj_lt
    have hp_eq : (⟨p, hp⟩ : Fin S.runs.length) = iq :=
      S.completionIdx_eq_of (k := ⟨p, hp⟩) (by simpa [j] using hjq) hcomp
    have hval := congrArg Fin.val hp_eq
    dsimp only at hval
    omega
  let iq1 : Fin S.runs.length := ⟨iq.val + 1, lt_trans hlt (blockStartIdx_lt_length I hI)⟩
  have hno_idle_after :
      (S.runs[iq.val + 1]'(lt_trans hlt (blockStartIdx_lt_length I hI))).start =
        S.completionTime q := by
    have hle := S.stop_le_start_of_lt (a := iq) (b := iq1)
      (by change iq.val < iq.val + 1; omega)
    rw [← S.completionTime_eq_getElem q] at hle
    apply le_antisymm _ hle
    by_contra hgap
    push Not at hgap
    -- Every job `i ≠ q` completes strictly after `blockStart > completionTime q`, and since LLW is
    -- idle at time `completionTime q`, every job `i ≠ q` arrives strictly after `r_q + 1`.
    have hiso : ∀ i : Fin I.n, i ≠ q → (I.jobs q).release + 1 < (I.jobs i).release := by
      intro i hiq
      have hi_comp_gt : S.completionTime q < S.completionTime i := by
        have hnot_lt : ¬ S.completionTime i < blockStart I hI := fun h ↦ hiq (huniq i h)
        linarith
      by_contra hrel_le
      push Not at hrel_le
      have hce_q := S.completionTime_eq_unit hI q
      have hi_rel_le_cq : (I.jobs i).release ≤ S.completionTime q := by linarith
      obtain ⟨r, hr, hrs, hre⟩ := llw_no_idle hI (j := i) (t := S.completionTime q)
        hi_rel_le_cq hi_comp_gt
      obtain ⟨m, hm⟩ := List.mem_iff_getElem.mp hr
      let mf : Fin S.runs.length := ⟨m, hm.1⟩
      by_cases hmq : m ≤ iq.val
      · have hstop_le : r.stop ≤ S.completionTime q := by
          rcases eq_or_lt_of_le hmq with rfl | hlt_m
          · have : r = S.runs[iq] := hm.2.symm
            rw [this, ← S.completionTime_eq_getElem q]
          · have hstep := S.stop_le_start_of_lt (a := mf) (b := iq) hlt_m
            have hget : S.runs[mf] = r := hm.2
            rw [hget] at hstep
            have hce_q' := S.completionTime_eq_unit hI q
            rw [← S.finalStart_eq_getElem q] at hstep
            linarith
        linarith
      · have hm_ge : iq.val + 1 ≤ m := by omega
        have hstart_ge : (S.runs[iq1]).start ≤ r.start := by
          rcases eq_or_lt_of_le hm_ge with rfl | hlt_m
          · have : r = S.runs[iq1] := hm.2.symm
            rw [this]
          · have hstep := S.stop_le_start_of_lt (a := iq1) (b := mf) hlt_m
            have hget : S.runs[mf] = r := hm.2
            rw [hget] at hstep
            linarith [(S.runs[iq1]).start_le_stop]
        linarith
    -- Delete `q` to contradict minimality of `I`.
    have hc_ne_q : criticalJob I hI ≠ q := by
      intro hcq
      have hbc := criticalBlock_bounds hI (criticalJob_mem_criticalBlock I hI)
      have hce_c := S.completionTime_eq_unit hI (criticalJob I hI)
      rw [hcq] at hbc hce_c
      linarith
    have hn : 1 < I.n := by
      have hcard : 2 ≤ (Finset.univ : Finset (Fin I.n)).card := by
        have hsub : ({criticalJob I hI, q} : Finset (Fin I.n)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have h := Finset.card_le_card hsub
        rw [Finset.card_pair hc_ne_q] at h
        exact h
      have hcard' : 2 ≤ I.n := by simpa using hcard
      omega
    let I' := I.deleteJob hn q
    let hI' := I.isUnit_deleteJob hI hn q
    obtain ⟨c', hc'eq⟩ := I.exists_deleteEmbed_eq hn q hc_ne_q
    have hcomp_eq := llw_delete_isolated_first hI hn hiso c'
    rw [hc'eq] at hcomp_eq
    have hllw_ge : S.weightedMakespan ≤ (llwSchedule I' hI').weightedMakespan := by
      have hm := (llwSchedule I' hI').le_weightedMakespan c'
      have hw : (I'.jobs c').weight = (I.jobs (criticalJob I hI)).weight := by
        change (I.jobs (I.deleteEmbed hn q c')).weight = _
        rw [hc'eq]
      rw [hw, hcomp_eq, criticalJob_spec I hI] at hm
      exact hm
    have hopt_le : opt I' ≤ opt I := opt_deleteJob_le I hn q
    have hce' : IsCounterexample I' hI' := by
      rw [isCounterexample_iff]
      have h1 := mul_le_mul_of_nonneg_left hopt_le R_pos.le
      have h2 : R * opt I < S.weightedMakespan := hmin.1
      linarith
    have hle_n := hmin.2 I' hI' hce'
    change I.n ≤ I.n - 1 at hle_n
    omega
  exact ⟨huniq, hrel_q, hlt, hinter, hno_idle_after⟩

/-! ### Property 4 (`prop:lighter`, `main.tex:368–379`) -/

/-- **Property 4** (`arXiv:2510.09589`, Section 3, `prop:lighter`): in a minimal counterexample
where the critical job is lightest in `S`, if LLW completes a job `q` before `blockStart`, then:
1. `q` is strictly lighter than the critical job,
2. every job in `S` arrives at or after `lwPhaseEnd (finalStart q) = (s_q + 2)/R - 1`, and
3. every feasible (in particular optimal) schedule starts every job in `S` at or after
   `lwPhaseEnd (finalStart q)`. -/
theorem property_lighter {I : Instance} (hI : I.IsUnit) (hmin : IsMinimalCounterexample I hI)
    (hlight : CriticalIsLightest I hI) {q : Fin I.n}
    (hq_lt : (llwSchedule I hI).completionTime q < blockStart I hI) :
    (I.jobs q).weight < (I.jobs (criticalJob I hI)).weight ∧
    (∀ x ∈ criticalBlock I hI,
      lwPhaseEnd ((llwSchedule I hI).finalStart q) ≤ (I.jobs x).release) ∧
    (∀ (S_opt : Schedule I), ∀ x ∈ criticalBlock I hI,
      lwPhaseEnd ((llwSchedule I hI).finalStart q) ≤ S_opt.finalStart x) := by
  have hwq_lt_wc : (I.jobs q).weight < (I.jobs (criticalJob I hI)).weight := by
    by_contra hge
    push Not at hge
    let S := llwSchedule I hI
    have hlenS : S.runs.length = (llwSchedule I hI).runs.length := rfl
    let bs : Fin S.runs.length := ⟨blockStartIdx I hI, blockStartIdx_lt_length I hI⟩
    let c := criticalJob I hI
    let k := (criticalBlock I hI).card
    have hwc_pos : 0 < (I.jobs c).weight := (I.jobs c).weight_pos
    have hprop2 := property_h hI hmin.1 hlight
    have hs1_lt_th : blockStart I hI < llwThreshold := hprop2.2.1.2
    have hk2 : 2 ≤ k := hprop2.2.2.2.2.1
    have hq_not_S : q ∉ criticalBlock I hI := fun hm ↦ by
      have hb := criticalBlock_bounds hI hm
      have hce_q := S.completionTime_eq_unit hI q
      linarith
    obtain ⟨huniq, hrel_q, hiq_lt, hinter, hstart_next⟩ :=
      unique_before_blockStart_spec hI hmin hlight hq_lt
    let iq := S.completionIdx q
    have hiq_val : iq.val = ((llwSchedule I hI).completionIdx q).val := rfl
    -- Subcase 1: `k ≥ 3` contradicts `prop_lighter_k_lt_three`.
    by_cases hk3 : 3 ≤ k
    · let A : Finset (Fin I.n) := insert q (criticalBlock I hI)
      have hA_card : A.card = k + 1 := Finset.card_insert_of_notMem hq_not_S
      have hA_ne : A.Nonempty := ⟨q, Finset.mem_insert_self _ _⟩
      have hA_wt : ∀ x ∈ A, (I.jobs c).weight ≤ (I.jobs x).weight := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hge
        · exact hlight x hxS
      have hopt_ge := mul_add_card_le_opt hI hA_ne (w₀ := (I.jobs c).weight) (t₀ := 0)
        hwc_pos.le hA_wt (fun x _ ↦ (I.jobs x).release_nonneg)
      rw [zero_add, hA_card] at hopt_ge
      have hlt0 := prop_lighter_k_lt_three hk3
      have hbound : llwThreshold + (k : ℝ) < R * ((k : ℝ) + 1) := by
        rw [sub_lt_iff_lt_add, sub_lt_iff_lt_add, div_lt_iff₀ R_pos] at hlt0
        linarith
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hopt_ge
      have hcontra : S.weightedMakespan ≤ R * opt I := by
        rw [llw_weightedMakespan_eq_block]
        have h1 : blockStart I hI + (k : ℝ) ≤ R * ((k : ℝ) + 1) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
        have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
        linarith
      exact not_lt_of_ge hcontra hmin.1
    · -- Subcase 2: `k = 2`.
      have hk_eq2 : k = 2 := by omega
      -- If `r = blockStartIdx - (iq + 1) ≥ 2 = k`, the pigeonhole bound eliminates it immediately.
      by_cases hr2 : 2 ≤ blockStartIdx I hI - (iq.val + 1)
      · have hcontra := llw_le_R_opt_of_interruption_chain_ge_k hI hlight hk2 (idx₀ := iq.val + 1)
          (by omega) hinter
        exact not_lt_of_ge hcontra hmin.1
      · -- Otherwise `r = 1`: run `iq + 1` starts at `s_q + 1` and is interrupted at `blockStart`.
        have hr_eq1 : blockStartIdx I hI = iq.val + 2 := by omega
        let r1Idx : Fin S.runs.length :=
          ⟨iq.val + 1, lt_trans hiq_lt (blockStartIdx_lt_length I hI)⟩
        have hr1_nc : (S.runs[r1Idx]).completed = false :=
          hinter (iq.val + 1) r1Idx.isLt le_rfl hiq_lt
        obtain ⟨_, _, hr1_phase, hk1, hr1_next_s, _, _, _⟩ := llw_interrupted_spec hI r1Idx hr1_nc
        have hr1_start : (S.runs[r1Idx]).start = S.finalStart q + 1 := by
          rw [← S.completionTime_eq_unit hI q]; exact hstart_next
        have hr1_stop : (S.runs[r1Idx]).stop = blockStart I hI := by
          have hnext_eq : S.runs[r1Idx.val + 1]'hk1 = S.runs[bs] := by
            simp [r1Idx, bs, hr_eq1]
          rw [← hr1_next_s, hnext_eq, blockStart_eq]
          rfl
        have hs1_lt_phase : blockStart I hI < lwPhaseEnd (S.finalStart q + 1) := by
          rw [← hr1_stop, ← hr1_start]; exact hr1_phase
        -- Since `k = 2`, `blockFirst ≠ c`, and `{q, blockFirst, c}` are 3 pairwise distinct jobs
        -- with weight `≥ w_c`.
        have hbf_ne_c : blockFirst I hI ≠ c := by
          intro heq
          have hlen : blockLen I hI = 2 := by rw [← criticalBlock_card]; exact hk_eq2
          have h1 : blockJob I hI ⟨0, one_le_blockLen I hI⟩ =
              blockJob I hI ⟨blockLen I hI - 1, by omega⟩ := by
            rw [blockJob_last I hI, ← blockFirst_eq]; exact heq
          have hval := congrArg Fin.val (blockJob_injective I hI h1)
          dsimp only at hval
          omega
        have hq_ne_bf : q ≠ blockFirst I hI := fun h ↦ hq_not_S (h ▸ blockFirst_mem I hI)
        have hq_ne_c : q ≠ c := fun h ↦ hq_not_S (h ▸ criticalJob_mem_criticalBlock I hI)
        let T3 : Finset (Fin I.n) := {q, blockFirst I hI, c}
        have hT3_card : T3.card = 3 := by
          have h1 : blockFirst I hI ∉ ({c} : Finset (Fin I.n)) := by simp [hbf_ne_c]
          have h2 : q ∉ ({blockFirst I hI, c} : Finset (Fin I.n)) := by simp [hq_ne_bf, hq_ne_c]
          rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
            Finset.card_singleton]
        have hT3_ne : T3.Nonempty := ⟨q, by simp [T3]⟩
        have hT3_wt : ∀ x ∈ T3, (I.jobs c).weight ≤ (I.jobs x).weight := by
          intro x hx
          simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hge
          · exact hlight _ (blockFirst_mem I hI)
          · exact le_rfl
        have hrel_bf : (I.jobs (blockFirst I hI)).release = blockStart I hI :=
          (property_one I hI).2.1
        have hce_q := S.completionTime_eq_unit hI q
        by_cases hrc_ge : S.finalStart q ≤ (I.jobs c).release
        · -- Subcase 2a: `r_c ≥ s_q`. All 3 jobs in `T3` arrive at `≥ s_q`, giving
          -- `opt ≥ w_c(s_q + 3)`.
          have hT3_rel : ∀ x ∈ T3, S.finalStart q ≤ (I.jobs x).release := by
            intro x hx
            simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hrel_q.ge
            · rw [hrel_bf]; linarith
            · exact hrc_ge
          have hopt_ge := mul_add_card_le_opt hI hT3_ne (w₀ := (I.jobs c).weight)
            (t₀ := S.finalStart q) hwc_pos.le hT3_wt hT3_rel
          rw [hT3_card] at hopt_ge
          have hlw_eq : lwPhaseEnd (S.finalStart q + 1) + 2 = (S.finalStart q + 3) / R + 1 := by
            have h1 := R_mul_lwPhaseEnd_add_one (S.finalStart q + 1)
            have h2 : lwPhaseEnd (S.finalStart q + 1) + 1 = (S.finalStart q + 3) / R :=
              eq_div_of_mul_eq R_pos.ne' (by linarith)
            linarith
          have hsub := prop_lighter_subcase_a (S.finalStart_nonneg q)
          have hcontra : S.weightedMakespan ≤ R * opt I := by
            rw [llw_weightedMakespan_eq_block]
            have hkcast : ((criticalBlock I hI).card : ℝ) = 2 := by exact_mod_cast hk_eq2
            rw [hkcast]
            have h1 : blockStart I hI + 2 ≤ R * (S.finalStart q + 3) := by linarith
            have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
            have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
            have h3cast : ((3 : ℕ) : ℝ) = 3 := by norm_num
            rw [h3cast] at h3
            linarith
          exact not_lt_of_ge hcontra hmin.1
        · -- Subcase 2b: `r_c < s_q`. Job `c` is already waiting before `s_q`, so `iq > 0` and run
          -- `iq - 1` was interrupted at `s_q` by `q`.
          push Not at hrc_ge
          have hc_comp_gt_sq : S.finalStart q < S.completionTime c := by
            have hbc := criticalBlock_bounds hI (criticalJob_mem_criticalBlock I hI)
            have hce_c := S.completionTime_eq_unit hI c
            linarith
          have hiq_pos : 0 < iq.val := by
            by_contra hz
            have hiq0 : iq.val = 0 := by omega
            obtain ⟨r, hr, hrs, _⟩ := llw_no_idle hI (j := c) (t := (I.jobs c).release)
              le_rfl (lt_trans hrc_ge hc_comp_gt_sq)
            obtain ⟨m, hm⟩ := List.mem_iff_getElem.mp hr
            let mf : Fin S.runs.length := ⟨m, hm.1⟩
            have hle_s : S.finalStart q ≤ r.start := by
              rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
              · have hget : S.runs[iq] = r := by
                  have h1 : S.runs[iq] = S.runs[0]'hm.1 := by simp [Fin.getElem_fin, hiq0]
                  exact h1.trans hm.2
                rw [S.finalStart_eq_getElem q, hget]
              · have hstep := S.stop_le_start_of_lt (a := iq) (b := mf)
                  (by change iq.val < m; omega)
                have hget : S.runs[mf] = r := hm.2
                rw [hget, ← S.completionTime_eq_getElem q] at hstep
                linarith
            linarith
          let prevQ : Fin S.runs.length := ⟨iq.val - 1, by have := iq.isLt; omega⟩
          have hprevQ_stop : (S.runs[prevQ]).stop = S.finalStart q := by
            have hle := S.stop_le_start_of_lt (a := prevQ) (b := iq)
              (by change iq.val - 1 < iq.val; omega)
            rw [← S.finalStart_eq_getElem q] at hle
            apply le_antisymm hle
            by_contra hgap
            push Not at hgap
            let tmid := max (I.jobs c).release (S.runs[prevQ]).stop
            have htmid_lt : tmid < S.finalStart q := max_lt hrc_ge hgap
            obtain ⟨r, hr, hrs, hre⟩ := llw_no_idle hI (j := c) (t := tmid)
              (le_max_left _ _) (lt_trans htmid_lt hc_comp_gt_sq)
            obtain ⟨m, hm⟩ := List.mem_iff_getElem.mp hr
            let mf : Fin S.runs.length := ⟨m, hm.1⟩
            by_cases hmp : m ≤ prevQ.val
            · have hstop_le : r.stop ≤ (S.runs[prevQ]).stop := by
                rcases eq_or_lt_of_le hmp with rfl | hlt_m
                · have : r = S.runs[prevQ] := hm.2.symm; rw [this]
                · have hstep := S.stop_le_start_of_lt (a := mf) (b := prevQ) hlt_m
                  have hget : S.runs[mf] = r := hm.2
                  rw [hget] at hstep
                  linarith [(S.runs[prevQ]).start_le_stop]
              have : (S.runs[prevQ]).stop ≤ tmid := le_max_right _ _
              linarith
            · have hge_iq : iq.val ≤ m := by change ¬ m ≤ iq.val - 1 at hmp; omega
              have hstart_ge : S.finalStart q ≤ r.start := by
                rcases eq_or_lt_of_le hge_iq with rfl | hlt_m
                · have : r = S.runs[iq] := hm.2.symm
                  rw [this, ← S.finalStart_eq_getElem q]
                · have hstep := S.stop_le_start_of_lt (a := iq) (b := mf) hlt_m
                  have hget : S.runs[mf] = r := hm.2
                  rw [hget, ← S.completionTime_eq_getElem q] at hstep
                  linarith
              linarith
          have hprevQ_nc : (S.runs[prevQ]).completed = false := by
            by_contra hnt
            have hcomp : (S.runs[prevQ]).completed = true := by
              cases h : (S.runs[prevQ]).completed <;> simp_all
            have hss := S.start_stop_eq_of_completed (k := prevQ) rfl hcomp
            have hj_lt : S.completionTime (S.runs[prevQ]).job < blockStart I hI := by
              rw [← hss.2, hprevQ_stop]; linarith
            have hjq := huniq _ hj_lt
            have hprev_eq := S.completionIdx_eq_of (k := prevQ) hjq hcomp
            have hval := congrArg Fin.val hprev_eq
            change iq.val - 1 = iq.val at hval
            omega
          obtain ⟨_, hprevQ_lt, hprevQ_phase, hk1Q, _, hprevQ_wlt, _, hprevQ_heav⟩ :=
            llw_interrupted_spec hI prevQ hprevQ_nc
          let b := (S.runs[prevQ]).job
          have hwb_ge_wc : (I.jobs c).weight ≤ (I.jobs b).weight :=
            hprevQ_heav c (by linarith) (by rwa [hprevQ_stop])
          have hb_ne_q : b ≠ q := by
            intro hbq
            have hprevQ_succ : prevQ.val + 1 = iq.val := by change iq.val - 1 + 1 = iq.val; omega
            have hnextQ : S.runs[prevQ.val + 1]'hk1Q = S.runs[iq] := by
              simp [Fin.getElem_fin, hprevQ_succ]
            rw [hnextQ, (S.completionIdx_spec q).1] at hprevQ_wlt
            change (I.jobs b).weight < (I.jobs q).weight at hprevQ_wlt
            rw [hbq] at hprevQ_wlt
            exact lt_irrefl _ hprevQ_wlt
          have hb_ne_bf : b ≠ blockFirst I hI := by
            intro hbbf
            have hrel_b : (I.jobs b).release ≤ (S.runs[prevQ]).start :=
              (S.runs[prevQ]).release_le_start
            rw [hbbf, hrel_bf] at hrel_b
            linarith
          by_cases hbc_eq : b = c
          · -- Sub-subcase B2 (`b = c`): no job completes at `(S.runs[prevQ]).start`, so
            -- `s_b = r_c`.
            have hnoc_b : ∀ j : Fin I.n, S.completionTime j ≠ (S.runs[prevQ]).start := by
              intro j hjeq
              have hj_lt : S.completionTime j < blockStart I hI := by linarith
              have hjq := huniq j hj_lt
              rw [hjq] at hjeq
              linarith
            have hsb_eq_rc : (S.runs[prevQ]).start = (I.jobs c).release := by
              have h := llw_start_eq_release_of_no_completion hI prevQ hnoc_b
              change (I.jobs b).release = (S.runs[prevQ]).start at h
              rw [hbc_eq] at h
              exact h.symm
            have hsq_lt : S.finalStart q < lwPhaseEnd (I.jobs c).release := by
              rw [← hprevQ_stop, ← hsb_eq_rc]; exact hprevQ_phase
            have hT3_rel : ∀ x ∈ T3, (I.jobs c).release ≤ (I.jobs x).release := by
              intro x hx
              simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · rw [hrel_q]; exact hrc_ge.le
              · rw [hrel_bf]; linarith
              · exact le_rfl
            have hopt_ge := mul_add_card_le_opt hI hT3_ne (w₀ := (I.jobs c).weight)
              (t₀ := (I.jobs c).release) hwc_pos.le hT3_wt hT3_rel
            rw [hT3_card] at hopt_ge
            have hs1_lt_b : blockStart I hI + 2 < (((I.jobs c).release + 2) / R + 2) / R + 1 := by
              have h1 := R_mul_lwPhaseEnd_add_one (I.jobs c).release
              have h2 := R_mul_lwPhaseEnd_add_one (S.finalStart q + 1)
              have hlw1 : lwPhaseEnd (I.jobs c).release + 1 = ((I.jobs c).release + 2) / R :=
                eq_div_of_mul_eq R_pos.ne' (by linarith)
              have hlw2 : lwPhaseEnd (S.finalStart q + 1) + 1 = (S.finalStart q + 3) / R :=
                eq_div_of_mul_eq R_pos.ne' (by linarith)
              have hsq3_lt : S.finalStart q + 3 < ((I.jobs c).release + 2) / R + 2 := by linarith
              have hdiv_lt : (S.finalStart q + 3) / R < (((I.jobs c).release + 2) / R + 2) / R :=
                div_lt_div_of_pos_right hsq3_lt R_pos
              linarith
            have hsub := prop_lighter_subcase_b (I.jobs c).release_nonneg
            have hcontra : S.weightedMakespan ≤ R * opt I := by
              rw [llw_weightedMakespan_eq_block]
              have hkcast : ((criticalBlock I hI).card : ℝ) = 2 := by exact_mod_cast hk_eq2
              rw [hkcast]
              have h1 : blockStart I hI + 2 ≤ R * ((I.jobs c).release + 3) := by linarith
              have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
              have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
              have h3cast : ((3 : ℕ) : ℝ) = 3 := by norm_num
              rw [h3cast] at h3
              linarith
            exact not_lt_of_ge hcontra hmin.1
          · -- Sub-subcase B1 (`b ≠ c`): `{b, q, blockFirst, c}` has 4 distinct jobs of
            -- weight `≥ w_c`.
            let T4 : Finset (Fin I.n) := insert b T3
            have hb_not_T3 : b ∉ T3 := by simp [T3, hb_ne_q, hb_ne_bf, hbc_eq]
            have hT4_card : T4.card = 4 := by
              rw [Finset.card_insert_of_notMem hb_not_T3, hT3_card]
            have hT4_ne : T4.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
            have hT4_wt : ∀ x ∈ T4, (I.jobs c).weight ≤ (I.jobs x).weight := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx3
              · exact hwb_ge_wc
              · exact hT3_wt x hx3
            have hopt_ge := mul_add_card_le_opt hI hT4_ne (w₀ := (I.jobs c).weight) (t₀ := 0)
              hwc_pos.le hT4_wt (fun x _ ↦ (I.jobs x).release_nonneg)
            rw [zero_add, hT4_card] at hopt_ge
            have hbound : llwThreshold + 2 ≤ R * 4 := by linarith [llwThreshold_lt, R_gt]
            have hcontra : S.weightedMakespan ≤ R * opt I := by
              rw [llw_weightedMakespan_eq_block]
              have hkcast : ((criticalBlock I hI).card : ℝ) = 2 := by exact_mod_cast hk_eq2
              rw [hkcast]
              have h1 : blockStart I hI + 2 ≤ R * 4 := by linarith
              have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
              have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
              have h4cast : ((4 : ℕ) : ℝ) = 4 := by norm_num
              rw [h4cast] at h3
              linarith
            exact not_lt_of_ge hcontra hmin.1
  have hrel_S : ∀ x ∈ criticalBlock I hI,
      lwPhaseEnd ((llwSchedule I hI).finalStart q) ≤ (I.jobs x).release := by
    intro x hx
    have hbx := criticalBlock_bounds hI hx
    have hce_x := (llwSchedule I hI).completionTime_eq_unit hI x
    have hce_q := (llwSchedule I hI).completionTime_eq_unit hI q
    have hunc : (llwSchedule I hI).finalStart q < (llwSchedule I hI).completionTime x := by
      linarith
    have hwt : (I.jobs q).weight < (I.jobs x).weight := lt_of_lt_of_le hwq_lt_wc (hlight x hx)
    exact (llw_uninterrupted_no_heavier hI hunc hwt).2
  refine ⟨hwq_lt_wc, hrel_S, fun S_opt x hx ↦ ?_⟩
  exact le_trans (hrel_S x hx) (S_opt.release_le_finalStart x)

/-! ### Property 5 (`prop:not1`, `main.tex:381–411`) -/

/-- **Property 5** (`arXiv:2510.09589`, Section 3, `prop:not1`): in a minimal counterexample where
the critical job is lightest in `S`, LLW does not complete any job before `blockStart`. -/
theorem property_not1 {I : Instance} (hI : I.IsUnit) (hmin : IsMinimalCounterexample I hI)
    (hlight : CriticalIsLightest I hI) :
    ∀ q : Fin I.n, ¬ (llwSchedule I hI).completionTime q < blockStart I hI := by
  intro q hq_lt
  let S := llwSchedule I hI
  have hlenS : S.runs.length = (llwSchedule I hI).runs.length := rfl
  let c := criticalJob I hI
  let k := (criticalBlock I hI).card
  have hwc_pos : 0 < (I.jobs c).weight := (I.jobs c).weight_pos
  have hprop2 := property_h hI hmin.1 hlight
  have hs1_lt_th : blockStart I hI < llwThreshold := hprop2.2.1.2
  have hk2 : 2 ≤ k := hprop2.2.2.2.2.1
  obtain ⟨_, hrel_S, _⟩ := property_lighter hI hmin hlight hq_lt
  obtain ⟨_, _, hiq_lt, hinter, hstart_next⟩ :=
    unique_before_blockStart_spec hI hmin hlight hq_lt
  let iq := S.completionIdx q
  have hiq_val : iq.val = ((llwSchedule I hI).completionIdx q).val := rfl
  let r := blockStartIdx I hI - (iq.val + 1)
  have hr_ge1 : 1 ≤ r := by omega
  -- If `k ≤ r`, the pigeonhole bound eliminates it immediately.
  by_cases hkr : k ≤ r
  · exact not_lt_of_ge
      (llw_le_R_opt_of_interruption_chain_ge_k hI hlight hk2 (idx₀ := iq.val + 1) hkr hinter)
      hmin.1
  · have hopt_ge := mul_add_card_le_opt hI (criticalBlock_nonempty I hI)
      (w₀ := (I.jobs c).weight) (t₀ := lwPhaseEnd (S.finalStart q)) hwc_pos.le hlight hrel_S
    have hlw_sq : lwPhaseEnd (S.finalStart q) + (k : ℝ) =
        (S.finalStart q + 2) / R + (k : ℝ) - 1 := by
      have h1 := R_mul_lwPhaseEnd_add_one (S.finalStart q)
      have h2 : lwPhaseEnd (S.finalStart q) + 1 = (S.finalStart q + 2) / R :=
        eq_div_of_mul_eq R_pos.ne' (by linarith)
      linarith
    rw [hlw_sq] at hopt_ge
    have hsq_nonneg : 0 ≤ S.finalStart q := S.finalStart_nonneg q
    -- Case split: `k ≥ 5` vs `r < k ≤ 4` (i.e. `r ∈ {1, 2, 3}`).
    by_cases hk5 : 5 ≤ k
    · have hbound := prop_not1_k5 hk5 hsq_nonneg
      have hcontra : S.weightedMakespan ≤ R * opt I := by
        rw [llw_weightedMakespan_eq_block]
        have h1 : blockStart I hI + (k : ℝ) ≤ R * ((S.finalStart q + 2) / R + (k : ℝ) - 1) := by
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
        have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
        linarith
      exact not_lt_of_ge hcontra hmin.1
    · have hiter := (interruption_chain_props hI (blockStartIdx_lt_length I hI)
        (by omega : iq.val + 1 ≤ blockStartIdx I hI) hinter).1 r (by omega)
      have hidx_end : iq.val + 1 + r = blockStartIdx I hI := by omega
      have hbs_lt := blockStartIdx_lt_length I hI
      have hs1_le : blockStart I hI ≤ lwPhaseEnd^[r] (S.finalStart q + 1) := by
        have h1 : ((llwSchedule I hI).runs[iq.val + 1 + r]'(by omega)).start = blockStart I hI := by
          rw [blockStart_eq]; simp [hidx_end]
        have h2 : ((llwSchedule I hI).runs[iq.val + 1]'(lt_trans hiq_lt
            (blockStartIdx_lt_length I hI))).start = S.finalStart q + 1 := by
          rw [← S.completionTime_eq_unit hI q]; exact hstart_next
        rw [h1, h2] at hiter
        exact hiter
      have hbound : lwPhaseEnd^[r] (S.finalStart q + 1) + (k : ℝ) ≤
          R * ((S.finalStart q + 2) / R + (k : ℝ) - 1) := by
        have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr_cases with hr1 | hr2 | hr3
        · rw [hr1]; simpa using prop_not1_r1 hk2 hsq_nonneg
        · rw [hr2]; exact prop_not1_r2 (by omega) hsq_nonneg
        · rw [hr3]; exact prop_not1_r3 (by omega) hsq_nonneg
      have hcontra : S.weightedMakespan ≤ R * opt I := by
        rw [llw_weightedMakespan_eq_block]
        have h1 : blockStart I hI + (k : ℝ) ≤ R * ((S.finalStart q + 2) / R + (k : ℝ) - 1) := by
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
        have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
        linarith
      exact not_lt_of_ge hcontra hmin.1

/-! ### Case 1 Contradiction and Theorem 2 (`main.tex:413–432`, `main.tex:290–292`) -/

/-- No minimal counterexample can exist in Case 1 (`CriticalIsLightest I hI`). -/
private theorem no_minimal_counterexample_case1 {I : Instance} (hI : I.IsUnit)
    (hmin : IsMinimalCounterexample I hI) (hlight : CriticalIsLightest I hI) : False := by
  let S := llwSchedule I hI
  let bs : Fin S.runs.length := ⟨blockStartIdx I hI, blockStartIdx_lt_length I hI⟩
  let c := criticalJob I hI
  let k := (criticalBlock I hI).card
  let m := blockStartIdx I hI
  have hwc_pos : 0 < (I.jobs c).weight := (I.jobs c).weight_pos
  have hprop2 := property_h hI hmin.1 hlight
  have hm_pos : 0 < m := hprop2.1.1
  have hk2 : 2 ≤ k := hprop2.2.2.2.2.1
  -- By Property 5 and Property 1, every run strictly before `m = blockStartIdx` is interrupted.
  have hinter : ∀ p (hp : p < S.runs.length), 0 ≤ p → p < m → (S.runs[p]'hp).completed = false := by
    intro p hp _ hpm
    by_contra hnt
    have hcomp : (S.runs[p]'hp).completed = true := by
      cases h : (S.runs[p]'hp).completed <;> simp_all
    let j := (S.runs[p]'hp).job
    have hss := S.start_stop_eq_of_completed (k := ⟨p, hp⟩) (j := j) rfl hcomp
    have hstep := S.stop_le_start_of_lt (a := ⟨p, hp⟩) (b := bs) hpm
    have hle_bs : S.completionTime j ≤ blockStart I hI := by
      rw [← hss.2, blockStart_eq]; exact hstep
    have hj_lt : S.completionTime j < blockStart I hI :=
      lt_of_le_of_ne hle_bs (no_completion_at_blockStart I hI j)
    exact property_not1 hI hmin hlight j hj_lt
  by_cases hkm : k ≤ m
  · exact not_lt_of_ge
      (llw_le_R_opt_of_interruption_chain_ge_k hI hlight hk2 (idx₀ := 0) (by omega) hinter)
      hmin.1
  · -- `1 ≤ m ≤ k - 1`: let `t₀` be the start of run `0`; every job in `I` arrives at `≥ t₀`.
    have h0_lt : 0 < S.runs.length := lt_trans hm_pos (blockStartIdx_lt_length I hI)
    let z0 : Fin S.runs.length := ⟨0, h0_lt⟩
    let t₀ := (S.runs[0]'h0_lt).start
    have ht0_nonneg : 0 ≤ t₀ := (S.runs[0]'h0_lt).start_nonneg
    have ht0_lt_th : t₀ < llwThreshold :=
      (llw_interrupted_spec hI z0 (hinter 0 h0_lt le_rfl hm_pos)).1
    have ht0_le_rel : ∀ x ∈ criticalBlock I hI, t₀ ≤ (I.jobs x).release := by
      intro x _
      by_contra hlt_x
      push Not at hlt_x
      have hx_comp_gt : (I.jobs x).release < S.completionTime x := by
        rw [S.completionTime_eq_unit hI x]; linarith [S.release_le_finalStart x]
      obtain ⟨r, hr, hrs, _⟩ :=
        llw_no_idle hI (j := x) (t := (I.jobs x).release) le_rfl hx_comp_gt
      obtain ⟨p, hp⟩ := List.mem_iff_getElem.mp hr
      let pf : Fin S.runs.length := ⟨p, hp.1⟩
      have ht0_le_r : t₀ ≤ r.start := by
        rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hppos
        · have : r = S.runs[0]'h0_lt := hp.2.symm; rw [this]
        · have hstep := S.stop_le_start_of_lt (a := z0) (b := pf) hppos
          have hget : S.runs[pf] = r := hp.2
          rw [hget] at hstep
          have h0s : t₀ ≤ (S.runs[z0]).stop := (S.runs[0]'h0_lt).start_le_stop
          linarith
      linarith
    have hopt_ge := mul_add_card_le_opt hI (criticalBlock_nonempty I hI)
      (w₀ := (I.jobs c).weight) (t₀ := t₀) hwc_pos.le hlight ht0_le_rel
    have hiter := (interruption_chain_props hI (blockStartIdx_lt_length I hI)
      (Nat.zero_le m) hinter).1 m (by omega)
    have hs1_le_m : blockStart I hI ≤ lwPhaseEnd^[m] t₀ := by
      rw [blockStart_eq]
      simpa [S, m, t₀] using hiter
    have hm_le_k1 : lwPhaseEnd^[m] t₀ ≤ lwPhaseEnd^[k - 1] t₀ :=
      lwPhaseEnd_iterate_le_of_le ht0_lt_th (by omega)
    have hmaster := lwPhaseEnd_iterate_add_le hk2 ht0_nonneg
    have hcontra : S.weightedMakespan ≤ R * opt I := by
      rw [llw_weightedMakespan_eq_block]
      have h1 : blockStart I hI + (k : ℝ) ≤ R * (t₀ + (k : ℝ)) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
      have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
      linarith
    exact not_lt_of_ge hcontra hmin.1

/-- **Theorem 2 (Upper Bound)** (`arXiv:2510.09589`, Section 3, `main.tex:290–292`): for every
unit-job instance `I`, `(llw.run I hI).weightedMakespan ≤ R * opt I`. -/
theorem llw_le_R_opt (I : Instance) (hI : I.IsUnit) :
    (llw.run I hI).weightedMakespan ≤ R * opt I := by
  rw [llw_run]
  by_contra hlt
  push Not at hlt
  obtain ⟨I₀, hI₀, hmin⟩ := exists_minimal_counterexample ⟨I, hI, hlt⟩
  by_cases hlight : CriticalIsLightest I₀ hI₀
  · exact no_minimal_counterexample_case1 hI₀ hmin hlight
  · exact not_lt_of_ge (llw_le_R_opt_of_not_lightest hI₀ hlight) hmin.1

/-- **Theorem 2** (`arXiv:2510.09589`, Section 3): the `LLW` algorithm is `R`-competitive. -/
theorem llw_is_R_competitive : IsUnitCompetitive llw R :=
  (isUnitCompetitive_iff llw R).mpr llw_le_R_opt

/-- **Theorem 2 (Tightness)** (`arXiv:2510.09589`, Section 3): `LLW` is `R`-competitive, and no
strictly smaller constant `c < R` is a valid competitive ratio bound for `LLW`. -/
theorem llw_competitive_ratio_tight :
    IsUnitCompetitive llw R ∧ ∀ c : ℝ, IsUnitCompetitive llw c → R ≤ c :=
  ⟨llw_is_R_competitive, fun _ hc ↦ llw_isUnitCompetitive_ge hc⟩

/-- **Theorem 2 (`ℝ≥0∞` supremum form)**: the exact unit-job competitive ratio of `LLW` equals
`ENNReal.ofReal R`. -/
theorem llw_unitCompetitiveRatio_eq :
    unitCompetitiveRatio llw = ENNReal.ofReal R :=
  le_antisymm (unitCompetitiveRatio_le_ofReal llw_is_R_competitive)
    ofReal_R_le_unitCompetitiveRatio_llw

/-- **Theorem 2 (`ℝ` supremum form)**: the supremum of `(llw.run I hI).weightedMakespan / opt I`
over all unit-job instances `I` equals `R`. -/
theorem llw_sSup_ratio_eq_R :
    sSup { r : ℝ | ∃ (I : Instance) (hI : I.IsUnit),
      r = (llw.run I hI).weightedMakespan / opt I } = R := by
  let Sset : Set ℝ := { r : ℝ | ∃ (I : Instance) (hI : I.IsUnit),
    r = (llw.run I hI).weightedMakespan / opt I }
  have hne : Sset.Nonempty :=
    ⟨(llw.run (llwTightInst 1 zero_lt_one) (llwTightInst_isUnit 1 zero_lt_one)).weightedMakespan /
      opt (llwTightInst 1 zero_lt_one),
      llwTightInst 1 zero_lt_one, llwTightInst_isUnit 1 zero_lt_one, rfl⟩
  have hbdd : BddAbove Sset := by
    refine ⟨R, ?_⟩
    rintro r ⟨I, hI, rfl⟩
    exact (div_le_iff₀ (opt_pos_unit hI)).mpr (llw_le_R_opt I hI)
  apply le_antisymm
  · exact csSup_le hne (fun r ⟨I, hI, hr⟩ ↦ by
      rw [hr]; exact (div_le_iff₀ (opt_pos_unit hI)).mpr (llw_le_R_opt I hI))
  · by_contra hlt
    push Not at hlt
    obtain ⟨I, hI, hgt⟩ := llw_competitive_ratio_ge hlt
    have hle := le_csSup hbdd ⟨I, hI, rfl⟩
    linarith

end Papers.arxiv_2510_09589
