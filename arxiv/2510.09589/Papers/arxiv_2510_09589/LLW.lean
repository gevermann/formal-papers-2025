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

public import Papers.arxiv_2510_09589.Constants
public import Papers.arxiv_2510_09589.Defs

import Mathlib.Tactic.Linarith

/-!
# The Limited Largest Weight (LLW) Algorithm

Formalizes the deterministic online algorithm Limited Largest Weight (`LLW`) for
`1 | r_j, online, p_j = 1, restart | W C_max` from Section 3 (`main.tex:185–238`) of Amouzandeh
et al. (`arXiv:2510.09589`), proves its schedule validity and strict-past online causality, and
exports one-step unfolding equations for downstream invariant proofs in `LLWInvariants`.

## Main definitions

* `Papers.arxiv_2510_09589.pickHeaviest`: deterministic selection of a heaviest available job.
* `Papers.arxiv_2510_09589.llwRuns`: recursive LLW execution trace from `(U, t)`.
* `Papers.arxiv_2510_09589.llwSchedule`: the valid `Schedule` produced by LLW on any unit-job
  instance.
* `Papers.arxiv_2510_09589.llw`: the LLW deterministic online unit-job algorithm
  (`OnlineUnitAlgorithm`), with verified strict-past causality.

## Main results

* `Papers.arxiv_2510_09589.llwRuns_step`: one-step characterization of interrupted vs.
  completing steps of `llwRuns`.
* `Papers.arxiv_2510_09589.onlineUnitAlgorithm_nonempty`: non-vacuity witness that
  `OnlineUnitAlgorithm` is inhabited by `llw`.
-/

public section

namespace Papers.arxiv_2510_09589

/-! ### Heaviest Available Job Selection -/

/-- Select the heaviest job in a nonempty finite set `A`, breaking weight ties by smallest index. -/
noncomputable def pickHeaviest (I : Instance) (A : Finset (Fin I.n)) (hA : A.Nonempty) :
    Fin I.n := by
  classical
  let maxW : ℝ := A.sup' hA fun j ↦ (I.jobs j).weight
  let tied : Finset (Fin I.n) := A.filter fun j ↦ (I.jobs j).weight = maxW
  have htied : tied.Nonempty := by
    obtain ⟨j, hjA, hjeq⟩ := A.exists_mem_eq_sup' hA (fun j ↦ (I.jobs j).weight)
    exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hjeq.symm⟩⟩
  exact tied.min' htied

/-- `pickHeaviest I A hA` belongs to `A`. -/
theorem pickHeaviest_mem (I : Instance) (A : Finset (Fin I.n)) (hA : A.Nonempty) :
    pickHeaviest I A hA ∈ A := by
  classical
  unfold pickHeaviest
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- `pickHeaviest I A hA` achieves maximum weight in `A`. -/
theorem le_weight_pickHeaviest (I : Instance) (A : Finset (Fin I.n)) (hA : A.Nonempty)
    {i : Fin I.n} (hi : i ∈ A) :
    (I.jobs i).weight ≤ (I.jobs (pickHeaviest I A hA)).weight := by
  classical
  have hmem : pickHeaviest I A hA ∈
      A.filter (fun j ↦ (I.jobs j).weight = A.sup' hA fun j ↦ (I.jobs j).weight) := by
    unfold pickHeaviest
    exact Finset.min'_mem _ _
  rw [(Finset.mem_filter.mp hmem).2]
  exact Finset.le_sup' (fun j ↦ (I.jobs j).weight) hi

/-- Among maximum-weight jobs in `A`, `pickHeaviest I A hA` has the smallest index. -/
theorem pickHeaviest_le_of_weight_eq (I : Instance) (A : Finset (Fin I.n)) (hA : A.Nonempty)
    {i : Fin I.n} (hi : i ∈ A)
    (hw : (I.jobs i).weight = (I.jobs (pickHeaviest I A hA)).weight) :
    pickHeaviest I A hA ≤ i := by
  classical
  have hmem : pickHeaviest I A hA ∈
      A.filter (fun j ↦ (I.jobs j).weight = A.sup' hA fun j ↦ (I.jobs j).weight) := by
    unfold pickHeaviest
    exact Finset.min'_mem _ _
  have hmax := (Finset.mem_filter.mp hmem).2
  unfold pickHeaviest
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hi, hw.trans hmax⟩)

/-- `pickHeaviest` commutes with any strictly monotone embedding preserving weights. -/
theorem pickHeaviest_map_orderEmb {I₁ I₂ : Instance} (f : Fin I₁.n ↪ Fin I₂.n)
    (hf_mono : StrictMono f) (hf_w : ∀ j : Fin I₁.n, (I₂.jobs (f j)).weight = (I₁.jobs j).weight)
    (A : Finset (Fin I₁.n)) (hA : A.Nonempty) :
    pickHeaviest I₂ (A.map f) hA.map = f (pickHeaviest I₁ A hA) := by
  let j₁ := pickHeaviest I₁ A hA
  let j₂ := pickHeaviest I₂ (A.map f) hA.map
  have hj₁A : j₁ ∈ A := pickHeaviest_mem I₁ A hA
  have hj₂M : j₂ ∈ A.map f := pickHeaviest_mem I₂ (A.map f) hA.map
  obtain ⟨k, hkA, hfk⟩ := Finset.mem_map.mp hj₂M
  have hw1 : (I₁.jobs k).weight ≤ (I₁.jobs j₁).weight := le_weight_pickHeaviest I₁ A hA hkA
  have hw2 : (I₂.jobs (f j₁)).weight ≤ (I₂.jobs (f k)).weight := by
    rw [hfk]
    exact le_weight_pickHeaviest I₂ (A.map f) hA.map (Finset.mem_map.mpr ⟨j₁, hj₁A, rfl⟩)
  rw [hf_w j₁, hf_w k] at hw2
  have hweq : (I₁.jobs k).weight = (I₁.jobs j₁).weight := le_antisymm hw1 hw2
  have hle1 : j₁ ≤ k := pickHeaviest_le_of_weight_eq I₁ A hA hkA hweq
  have hle2 : f k ≤ f j₁ := by
    rw [hfk]
    exact pickHeaviest_le_of_weight_eq I₂ (A.map f) hA.map (Finset.mem_map.mpr ⟨j₁, hj₁A, rfl⟩)
      (by
        change (I₂.jobs (f j₁)).weight = (I₂.jobs j₂).weight
        rw [← hfk, hf_w j₁, hf_w k, hweq])
  have hle2' : k ≤ j₁ := by
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hle2 (hf_mono hlt)
  exact hfk.symm.trans (congrArg f (le_antisymm hle2' hle1))

/-- Scaling all weights by `α > 0` leaves `pickHeaviest` unchanged. -/
theorem pickHeaviest_scaleWeights (I : Instance) (α : ℝ) (hα : 0 < α)
    (A : Finset (Fin I.n)) (hA : A.Nonempty) :
    pickHeaviest (I.scaleWeights α hα) A hA = pickHeaviest I A hA := by
  let j₁ := pickHeaviest I A hA
  let j₂ := pickHeaviest (I.scaleWeights α hα) A hA
  have hj₁A : j₁ ∈ A := pickHeaviest_mem I A hA
  have hj₂A : j₂ ∈ A := pickHeaviest_mem (I.scaleWeights α hα) A hA
  have hw1 : (I.jobs j₂).weight ≤ (I.jobs j₁).weight := le_weight_pickHeaviest I A hA hj₂A
  have hw2 : α * (I.jobs j₁).weight ≤ α * (I.jobs j₂).weight :=
    le_weight_pickHeaviest (I.scaleWeights α hα) A hA hj₁A
  have hw2' : (I.jobs j₁).weight ≤ (I.jobs j₂).weight := (mul_le_mul_iff_right₀ hα).mp hw2
  have hweq : (I.jobs j₂).weight = (I.jobs j₁).weight := le_antisymm hw1 hw2'
  have hle1 : j₁ ≤ j₂ := pickHeaviest_le_of_weight_eq I A hA hj₂A hweq
  have hle2 : j₂ ≤ j₁ :=
    pickHeaviest_le_of_weight_eq (I.scaleWeights α hα) A hA hj₁A (by
      change α * (I.jobs j₁).weight = α * (I.jobs j₂).weight
      rw [hweq])
  exact le_antisymm hle2 hle1

/-! ### Recursive Definition of the LLW Run Sequence -/

/-- Termination measure for the LLW scheduler: `|U| · (n + 1) + |{i ∈ U | t < r_i}|`. -/
noncomputable def llwMeasure (I : Instance) (s : Finset (Fin I.n) × ℝ) : ℕ := by
  classical
  exact s.1.card * (I.n + 1) + (s.1.filter fun i ↦ s.2 < (I.jobs i).release).card

private theorem llwMeasure_erase_lt (I : Instance) {U : Finset (Fin I.n)} {j : Fin I.n}
    (hj : j ∈ U) (t t' : ℝ) :
    llwMeasure I (U.erase j, t') < llwMeasure I (U, t) := by
  classical
  unfold llwMeasure
  dsimp only
  have hc : (U.erase j).card + 1 = U.card := Finset.card_erase_add_one hj
  have hflt : ((U.erase j).filter fun i ↦ t' < (I.jobs i).release).card ≤ I.n :=
    le_trans (Finset.card_le_univ _) (by simp)
  have hmul : (U.erase j).card * (I.n + 1) + (I.n + 1) = U.card * (I.n + 1) := by
    rw [← hc]; ring
  omega

private theorem llwMeasure_interrupt_lt (I : Instance) {U : Finset (Fin I.n)} {t t_int : ℝ}
    (ht : t < t_int) {i₀ : Fin I.n} (hi₀U : i₀ ∈ U) (hi₀r : (I.jobs i₀).release = t_int) :
    llwMeasure I (U, t_int) < llwMeasure I (U, t) := by
  classical
  unfold llwMeasure
  dsimp only
  have hss : U.filter (fun i ↦ t_int < (I.jobs i).release) ⊂
      U.filter (fun i ↦ t < (I.jobs i).release) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i₀, Finset.mem_filter.mpr ⟨hi₀U, by linarith⟩, ?_⟩
      simp [hi₀r]
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiU, hir⟩
      exact Finset.mem_filter.mpr ⟨hiU, lt_trans ht hir⟩
  have hlt := Finset.card_lt_card hss
  omega

/-- The recursive LLW execution trace starting from uncompleted job set `U` at clock time `t`. -/
noncomputable def llwRuns (I : Instance) (hI : I.IsUnit) :
    Finset (Fin I.n) × ℝ → List (Run I) := by
  classical
  refine WellFounded.fix (measure (llwMeasure I)).wf (fun s ih ↦ ?_)
  rcases s with ⟨U, t⟩
  by_cases hU : U.Nonempty
  · let t_start : ℝ := max t (U.inf' hU fun i ↦ (I.jobs i).release)
    let avail : Finset (Fin I.n) := U.filter fun i ↦ (I.jobs i).release ≤ t_start
    have havail : avail.Nonempty := by
      obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun i ↦ (I.jobs i).release)
      exact ⟨j₀, Finset.mem_filter.mpr
        ⟨hj₀U, by dsimp only [t_start]; rw [← hj₀min]; exact le_max_right _ _⟩⟩
    let j : Fin I.n := pickHeaviest I avail havail
    have hj_avail : j ∈ avail := pickHeaviest_mem I avail havail
    have hjU : j ∈ U := (Finset.mem_filter.mp hj_avail).1
    have hj_rel : (I.jobs j).release ≤ t_start := (Finset.mem_filter.mp hj_avail).2
    let inter : Finset (Fin I.n) :=
      U.filter fun i ↦ (I.jobs j).weight < (I.jobs i).weight ∧
        (I.jobs i).release < lwPhaseEnd t_start
    by_cases hinter : inter.Nonempty
    · let t_int : ℝ := inter.inf' hinter fun i ↦ (I.jobs i).release
      have ht_start_lt_int : t_start < t_int := by
        obtain ⟨i₀, hi₀_inter, hi₀_eq⟩ :=
          inter.exists_mem_eq_inf' hinter (fun i ↦ (I.jobs i).release)
        have hi₀_spec := Finset.mem_filter.mp hi₀_inter
        change t_start < inter.inf' hinter fun i ↦ (I.jobs i).release
        rw [hi₀_eq]
        by_contra hle
        push Not at hle
        have hi₀_avail : i₀ ∈ avail := Finset.mem_filter.mpr ⟨hi₀_spec.1, hle⟩
        linarith [le_weight_pickHeaviest I avail havail hi₀_avail, hi₀_spec.2.1]
      have ht_int_lt_phase : t_int < lwPhaseEnd t_start := by
        obtain ⟨i₀, hi₀_inter, hi₀_eq⟩ :=
          inter.exists_mem_eq_inf' hinter (fun i ↦ (I.jobs i).release)
        change (inter.inf' hinter fun i ↦ (I.jobs i).release) < lwPhaseEnd t_start
        rw [hi₀_eq]
        exact (Finset.mem_filter.mp hi₀_inter).2.2
      have ht_start_nonneg : 0 ≤ t_start := le_trans (I.jobs j).release_nonneg hj_rel
      have ht_int_lt_comp : t_int < t_start + (I.jobs j).processing := by
        rw [hI.processing_eq j]
        exact lt_trans ht_int_lt_phase (lwPhaseEnd_lt_add_one ht_start_nonneg)
      let r : Run I :=
        { job := j
          start := t_start
          stop := t_int
          completed := false
          release_le_start := hj_rel
          start_le_stop := ht_start_lt_int.le
          stop_le_start_add := ht_int_lt_comp.le
          stop_eq_of_completed := fun h ↦ Bool.noConfusion h
          stop_lt_of_interrupted := fun _ ↦ ht_int_lt_comp }
      have hlt_meas : llwMeasure I (U, t_int) < llwMeasure I (U, t) := by
        obtain ⟨i₀, hi₀_inter, hi₀_eq⟩ :=
          inter.exists_mem_eq_inf' hinter (fun i ↦ (I.jobs i).release)
        exact llwMeasure_interrupt_lt I (lt_of_le_of_lt (le_max_left _ _) ht_start_lt_int)
          (Finset.mem_filter.mp hi₀_inter).1 hi₀_eq.symm
      exact r :: ih (U, t_int) hlt_meas
    · let r : Run I :=
        { job := j
          start := t_start
          stop := t_start + (I.jobs j).processing
          completed := true
          release_le_start := hj_rel
          start_le_stop := le_add_of_nonneg_right (I.jobs j).processing_nonneg
          stop_le_start_add := le_rfl
          stop_eq_of_completed := fun _ ↦ rfl
          stop_lt_of_interrupted := fun h ↦ Bool.noConfusion h }
      exact r :: ih (U.erase j, t_start + (I.jobs j).processing)
        (llwMeasure_erase_lt I hjU t (t_start + (I.jobs j).processing))
  · exact []

/-- One-step unfolding equation for `llwRuns` when `U = ∅`. -/
theorem llwRuns_empty (I : Instance) (hI : I.IsUnit) (t : ℝ) :
    llwRuns I hI (∅, t) = [] := by
  classical
  unfold llwRuns
  rw [WellFounded.fix_eq]
  simp

/-- One-step unfolding of `llwRuns` when `U` is nonempty and an interruption occurs. -/
theorem llwRuns_interrupt (I : Instance) (hI : I.IsUnit)
    {U : Finset (Fin I.n)} (hU : U.Nonempty) (t : ℝ)
    (hinter : (U.filter fun i ↦
      (I.jobs (pickHeaviest I (U.filter fun m ↦
        (I.jobs m).release ≤ max t (U.inf' hU fun m ↦ (I.jobs m).release))
        (by
          obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
          exact ⟨j₀, Finset.mem_filter.mpr
            ⟨hj₀U, by rw [← hj₀min]; exact le_max_right _ _⟩⟩))).weight <
        (I.jobs i).weight ∧
      (I.jobs i).release < lwPhaseEnd (max t (U.inf' hU fun m ↦ (I.jobs m).release))).Nonempty) :
    ∃ r : Run I,
      r.job = pickHeaviest I (U.filter fun m ↦
        (I.jobs m).release ≤ max t (U.inf' hU fun m ↦ (I.jobs m).release))
        (by
          obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
          exact ⟨j₀, Finset.mem_filter.mpr
            ⟨hj₀U, by rw [← hj₀min]; exact le_max_right _ _⟩⟩) ∧
      r.start = max t (U.inf' hU fun m ↦ (I.jobs m).release) ∧
      r.stop = (U.filter fun i ↦
        (I.jobs (pickHeaviest I (U.filter fun m ↦
          (I.jobs m).release ≤ max t (U.inf' hU fun m ↦ (I.jobs m).release))
          (by
            obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
            exact ⟨j₀, Finset.mem_filter.mpr
              ⟨hj₀U, by rw [← hj₀min]; exact le_max_right _ _⟩⟩))).weight <
          (I.jobs i).weight ∧
        (I.jobs i).release < lwPhaseEnd (max t (U.inf' hU fun m ↦ (I.jobs m).release))).inf'
          hinter (fun i ↦ (I.jobs i).release) ∧
      r.completed = false ∧
      r.start < r.stop ∧
      r.stop < lwPhaseEnd r.start ∧
      llwRuns I hI (U, t) = r :: llwRuns I hI (U, r.stop) := by
  classical
  let t_start := max t (U.inf' hU fun m ↦ (I.jobs m).release)
  let avail := U.filter fun m ↦ (I.jobs m).release ≤ t_start
  have havail : avail.Nonempty := by
    obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
    exact ⟨j₀, Finset.mem_filter.mpr
      ⟨hj₀U, by dsimp only [t_start]; rw [← hj₀min]; exact le_max_right _ _⟩⟩
  let j := pickHeaviest I avail havail
  let inter := U.filter fun i ↦
    (I.jobs j).weight < (I.jobs i).weight ∧ (I.jobs i).release < lwPhaseEnd t_start
  let t_int := inter.inf' hinter fun i ↦ (I.jobs i).release
  obtain ⟨i₀, hi₀_inter, hi₀_eq⟩ := inter.exists_mem_eq_inf' hinter (fun i ↦ (I.jobs i).release)
  have hi₀_spec := Finset.mem_filter.mp hi₀_inter
  have ht_start_lt_int : t_start < t_int := by
    change t_start < inter.inf' hinter fun i ↦ (I.jobs i).release
    rw [hi₀_eq]
    by_contra hle
    push Not at hle
    have hi₀_avail : i₀ ∈ avail := Finset.mem_filter.mpr ⟨hi₀_spec.1, hle⟩
    linarith [le_weight_pickHeaviest I avail havail hi₀_avail, hi₀_spec.2.1]
  have ht_int_lt_phase : t_int < lwPhaseEnd t_start := by
    change (inter.inf' hinter fun i ↦ (I.jobs i).release) < lwPhaseEnd t_start
    rw [hi₀_eq]; exact hi₀_spec.2.2
  have hj_rel : (I.jobs j).release ≤ t_start :=
    (Finset.mem_filter.mp (pickHeaviest_mem I avail havail)).2
  have ht_int_lt_comp : t_int < t_start + (I.jobs j).processing := by
    rw [hI.processing_eq j]
    exact lt_trans ht_int_lt_phase
      (lwPhaseEnd_lt_add_one (le_trans (I.jobs j).release_nonneg hj_rel))
  let r : Run I :=
    { job := j
      start := t_start
      stop := t_int
      completed := false
      release_le_start := hj_rel
      start_le_stop := ht_start_lt_int.le
      stop_le_start_add := ht_int_lt_comp.le
      stop_eq_of_completed := fun h ↦ Bool.noConfusion h
      stop_lt_of_interrupted := fun _ ↦ ht_int_lt_comp }
  refine ⟨r, rfl, rfl, rfl, rfl, ht_start_lt_int, ht_int_lt_phase, ?_⟩
  conv_lhs => unfold llwRuns; rw [WellFounded.fix_eq]
  simp only [hU, ↓reduceDIte, hinter]
  rfl

/-- One-step unfolding of `llwRuns` when `U` is nonempty and no interruption occurs. -/
theorem llwRuns_complete (I : Instance) (hI : I.IsUnit)
    {U : Finset (Fin I.n)} (hU : U.Nonempty) (t : ℝ)
    (hno : ¬ (U.filter fun i ↦
      (I.jobs (pickHeaviest I (U.filter fun m ↦
        (I.jobs m).release ≤ max t (U.inf' hU fun m ↦ (I.jobs m).release))
        (by
          obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
          exact ⟨j₀, Finset.mem_filter.mpr
            ⟨hj₀U, by rw [← hj₀min]; exact le_max_right _ _⟩⟩))).weight <
        (I.jobs i).weight ∧
      (I.jobs i).release < lwPhaseEnd (max t (U.inf' hU fun m ↦ (I.jobs m).release))).Nonempty) :
    ∃ r : Run I,
      r.job = pickHeaviest I (U.filter fun m ↦
        (I.jobs m).release ≤ max t (U.inf' hU fun m ↦ (I.jobs m).release))
        (by
          obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
          exact ⟨j₀, Finset.mem_filter.mpr
            ⟨hj₀U, by rw [← hj₀min]; exact le_max_right _ _⟩⟩) ∧
      r.start = max t (U.inf' hU fun m ↦ (I.jobs m).release) ∧
      r.stop = r.start + 1 ∧
      r.completed = true ∧
      llwRuns I hI (U, t) = r :: llwRuns I hI (U.erase r.job, r.stop) := by
  classical
  let t_start := max t (U.inf' hU fun m ↦ (I.jobs m).release)
  let avail := U.filter fun m ↦ (I.jobs m).release ≤ t_start
  have havail : avail.Nonempty := by
    obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
    exact ⟨j₀, Finset.mem_filter.mpr
      ⟨hj₀U, by dsimp only [t_start]; rw [← hj₀min]; exact le_max_right _ _⟩⟩
  let j := pickHeaviest I avail havail
  have hj_rel : (I.jobs j).release ≤ t_start :=
    (Finset.mem_filter.mp (pickHeaviest_mem I avail havail)).2
  let r : Run I :=
    { job := j
      start := t_start
      stop := t_start + (I.jobs j).processing
      completed := true
      release_le_start := hj_rel
      start_le_stop := le_add_of_nonneg_right (I.jobs j).processing_nonneg
      stop_le_start_add := le_rfl
      stop_eq_of_completed := fun _ ↦ rfl
      stop_lt_of_interrupted := fun h ↦ Bool.noConfusion h }
  refine ⟨r, rfl, rfl, by simp [r, hI.processing_eq j], rfl, ?_⟩
  conv_lhs => unfold llwRuns; rw [WellFounded.fix_eq]
  simp only [hU, ↓reduceDIte, hno]
  rfl

/-- Convenient case-split induction principle on `llwRuns I hI (U, t)`. -/
theorem llwRuns_step (I : Instance) (hI : I.IsUnit) {U : Finset (Fin I.n)}
    (hU : U.Nonempty) (t : ℝ) :
    let t_start := max t (U.inf' hU fun m ↦ (I.jobs m).release)
    let avail := U.filter fun m ↦ (I.jobs m).release ≤ t_start
    let havail : avail.Nonempty := by
      obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
      exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀U, by rw [← hj₀min]; exact le_max_right _ _⟩⟩
    let j := pickHeaviest I avail havail
    let inter := U.filter fun i ↦
      (I.jobs j).weight < (I.jobs i).weight ∧ (I.jobs i).release < lwPhaseEnd t_start
    (∃ (hinter : inter.Nonempty) (r : Run I),
      r.job = j ∧ r.start = t_start ∧
      r.stop = inter.inf' hinter (fun i ↦ (I.jobs i).release) ∧
      r.completed = false ∧ r.start < r.stop ∧ r.stop < lwPhaseEnd r.start ∧
      llwMeasure I (U, r.stop) < llwMeasure I (U, t) ∧
      llwRuns I hI (U, t) = r :: llwRuns I hI (U, r.stop)) ∨
    (¬ inter.Nonempty ∧ ∃ r : Run I,
      r.job = j ∧ r.start = t_start ∧ r.stop = t_start + 1 ∧ r.completed = true ∧
      llwMeasure I (U.erase j, r.stop) < llwMeasure I (U, t) ∧
      llwRuns I hI (U, t) = r :: llwRuns I hI (U.erase j, r.stop)) := by
  classical
  dsimp only
  set t_start := max t (U.inf' hU fun m ↦ (I.jobs m).release)
  set avail := U.filter fun m ↦ (I.jobs m).release ≤ t_start
  have havail : avail.Nonempty := by
    obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_mem_eq_inf' hU (fun m ↦ (I.jobs m).release)
    exact ⟨j₀, Finset.mem_filter.mpr
      ⟨hj₀U, by dsimp only [t_start]; rw [← hj₀min]; exact le_max_right _ _⟩⟩
  set j := pickHeaviest I avail havail
  set inter := U.filter fun i ↦
    (I.jobs j).weight < (I.jobs i).weight ∧ (I.jobs i).release < lwPhaseEnd t_start
  by_cases hinter : inter.Nonempty
  · left
    obtain ⟨r, hjr, hsr, her, hcr, hlt1, hlt2, heq⟩ := llwRuns_interrupt I hI hU t hinter
    obtain ⟨i₀, hi₀_inter, hi₀_eq⟩ := inter.exists_mem_eq_inf' hinter (fun i ↦ (I.jobs i).release)
    have hmeas : llwMeasure I (U, r.stop) < llwMeasure I (U, t) := by
      apply llwMeasure_interrupt_lt I (lt_of_le_of_lt (le_max_left _ _) (hsr ▸ hlt1))
        (Finset.mem_filter.mp hi₀_inter).1
      rw [her]
      exact hi₀_eq.symm
    exact ⟨hinter, r, hjr, hsr, her, hcr, hlt1, hlt2, hmeas, heq⟩
  · right
    obtain ⟨r, hjr, hsr, her, hcr, heq⟩ := llwRuns_complete I hI hU t hinter
    have hjU : j ∈ U := (Finset.mem_filter.mp (pickHeaviest_mem I avail havail)).1
    exact ⟨hinter, r, hjr, hsr, by rw [her, hsr], hcr, llwMeasure_erase_lt I hjU t r.stop,
      by rw [heq, hjr]⟩

/-- If both `t₁` and `t₂` are at most the earliest release time in `U`, then `llwRuns` produces the
exact same run list from `(U, t₁)` and `(U, t₂)`. -/
theorem llwRuns_eq_of_le_inf (I : Instance) (hI : I.IsUnit) {U : Finset (Fin I.n)}
    (hU : U.Nonempty) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ≤ U.inf' hU fun m ↦ (I.jobs m).release)
    (ht₂ : t₂ ≤ U.inf' hU fun m ↦ (I.jobs m).release) :
    llwRuns I hI (U, t₁) = llwRuns I hI (U, t₂) := by
  classical
  have hmax : max t₁ (U.inf' hU fun m ↦ (I.jobs m).release) =
      max t₂ (U.inf' hU fun m ↦ (I.jobs m).release) := by
    rw [max_eq_right ht₁, max_eq_right ht₂]
  rcases llwRuns_step I hI hU t₁ with
    ⟨hi1, r₁, hj1, hs1, he1, hc1, _, _, _, hEq1⟩ |
    ⟨hni1, r₁, hj1, hs1, he1, hc1, _, hEq1⟩
  · rcases llwRuns_step I hI hU t₂ with
      ⟨hi2, r₂, hj2, hs2, he2, hc2, _, _, _, hEq2⟩ |
      ⟨hni2, _, _, _, _, _, _, _⟩
    · have hr : r₁ = r₂ := by
        ext
        · rw [hj1, hj2]; simp only [hmax]
        · rw [hs1, hs2, hmax]
        · rw [he1, he2]; simp only [hmax]
        · rw [hc1, hc2]
      rw [hEq1, hEq2, hr]
    · exfalso; simp only [← hmax] at hni2; exact hni2 hi1
  · rcases llwRuns_step I hI hU t₂ with
      ⟨hi2, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, r₂, hj2, hs2, he2, hc2, _, hEq2⟩
    · exfalso; simp only [hmax] at hni1; exact hni1 hi2
    · rw [← hj1] at hEq1
      rw [← hj2] at hEq2
      have hr : r₁ = r₂ := by
        ext
        · rw [hj1, hj2]; simp only [hmax]
        · rw [hs1, hs2, hmax]
        · rw [he1, he2, hmax]
        · rw [hc1, hc2]
      rw [hEq1, hEq2, hr]

/-! ### Schedule Validity for `llwRuns` -/

/-- Every run in `llwRuns I hI (U, t)` starts at or after `t`. -/
theorem llwRuns_start_ge (I : Instance) (hI : I.IsUnit) (U : Finset (Fin I.n)) (t : ℝ) :
    ∀ r ∈ llwRuns I hI (U, t), t ≤ r.start := by
  classical
  induction hM : llwMeasure I (U, t) using Nat.strong_induction_on generalizing U t with
  | ind M ih =>
    by_cases hU : U.Nonempty
    · rcases llwRuns_step I hI hU t with
        ⟨_, r₀, _, hsr, _, _, hlt, _, hmeas, heq⟩ | ⟨_, r₀, _, hsr, her, _, hmeas, heq⟩
      · rw [heq]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · rw [hsr]; exact le_max_left _ _
        · have hge := ih _ (hM ▸ hmeas) U r₀.stop rfl r hr'
          have : t ≤ r₀.start := by rw [hsr]; exact le_max_left _ _
          linarith
      · rw [heq]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · rw [hsr]; exact le_max_left _ _
        · have hge := ih _ (hM ▸ hmeas) _ r₀.stop rfl r hr'
          have : t ≤ r₀.start := by rw [hsr]; exact le_max_left _ _
          linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU, llwRuns_empty]
      simp

private theorem llwRuns_chain (I : Instance) (hI : I.IsUnit) (U : Finset (Fin I.n)) (t : ℝ) :
    (llwRuns I hI (U, t)).IsChain (fun r₁ r₂ ↦ r₁.stop ≤ r₂.start) := by
  classical
  induction hM : llwMeasure I (U, t) using Nat.strong_induction_on generalizing U t with
  | ind M ih =>
    by_cases hU : U.Nonempty
    · rcases llwRuns_step I hI hU t with
        ⟨_, r₀, _, _, _, _, _, _, hmeas, heq⟩ | ⟨_, r₀, _, _, _, _, hmeas, heq⟩
      · rw [heq, List.isChain_cons]
        exact ⟨fun b hb ↦ llwRuns_start_ge I hI U r₀.stop b (List.mem_of_mem_head? hb),
          ih _ (hM ▸ hmeas) U r₀.stop rfl⟩
      · rw [heq, List.isChain_cons]
        exact ⟨fun b hb ↦ llwRuns_start_ge I hI _ r₀.stop b (List.mem_of_mem_head? hb),
          ih _ (hM ▸ hmeas) _ r₀.stop rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU, llwRuns_empty]
      exact List.isChain_nil

/-- Every run in `llwRuns I hI (U, t)` belongs to a job in `U`. -/
theorem llwRuns_job_mem (I : Instance) (hI : I.IsUnit) (U : Finset (Fin I.n)) (t : ℝ) :
    ∀ r ∈ llwRuns I hI (U, t), r.job ∈ U := by
  classical
  induction hM : llwMeasure I (U, t) using Nat.strong_induction_on generalizing U t with
  | ind M ih =>
    by_cases hU : U.Nonempty
    · rcases llwRuns_step I hI hU t with
        ⟨_, r₀, hjr, _, _, _, _, _, hmeas, heq⟩ | ⟨_, r₀, hjr, _, _, _, hmeas, heq⟩
      · rw [heq]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · rw [hjr]; exact (Finset.mem_filter.mp (pickHeaviest_mem _ _ _)).1
        · exact ih _ (hM ▸ hmeas) U r₀.stop rfl r hr'
      · rw [heq]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · rw [hjr]; exact (Finset.mem_filter.mp (pickHeaviest_mem _ _ _)).1
        · exact Finset.mem_of_mem_erase (ih _ (hM ▸ hmeas) _ r₀.stop rfl r hr')
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU, llwRuns_empty]
      simp

private theorem existsUnique_cons_of_head {α : Type*} {P : α → Prop} {a : α} {L : List α}
    (ha : P a) (hL : ∀ x ∈ L, ¬ P x) :
    ∃! k : Fin (a :: L).length, P ((a :: L)[k]) := by
  refine ⟨⟨0, by simp⟩, ha, ?_⟩
  intro k hk
  cases k using Fin.cases with
  | zero => rfl
  | succ k' => exact False.elim (hL _ (List.getElem_mem _) hk)

private theorem existsUnique_cons_of_tail {α : Type*} {P : α → Prop} {a : α} {L : List α}
    (ha : ¬ P a) (hL : ∃! k : Fin L.length, P (L[k])) :
    ∃! k : Fin (a :: L).length, P ((a :: L)[k]) := by
  obtain ⟨k', hk', huniq⟩ := hL
  refine ⟨k'.succ, hk', ?_⟩
  intro k hk
  cases k using Fin.cases with
  | zero => exact False.elim (ha hk)
  | succ k'' => exact congrArg Fin.succ (huniq k'' hk)

private theorem llwRuns_complete_unique (I : Instance) (hI : I.IsUnit)
    (U : Finset (Fin I.n)) (t : ℝ) {j : Fin I.n} (hj : j ∈ U) :
    ∃! k : Fin (llwRuns I hI (U, t)).length,
      ((llwRuns I hI (U, t))[k]).job = j ∧ ((llwRuns I hI (U, t))[k]).completed = true := by
  classical
  induction hM : llwMeasure I (U, t) using Nat.strong_induction_on generalizing U t with
  | ind M ih =>
    have hU : U.Nonempty := ⟨j, hj⟩
    rcases llwRuns_step I hI hU t with
      ⟨_, r₀, _, _, _, hcr, _, _, hmeas, heq⟩ | ⟨_, r₀, hjr, _, _, hcr, hmeas, heq⟩
    · suffices h : ∀ L : List (Run I), L = r₀ :: llwRuns I hI (U, r₀.stop) →
          ∃! k : Fin L.length, (L[k]).job = j ∧ (L[k]).completed = true from h _ heq
      rintro _ rfl
      apply existsUnique_cons_of_tail (P := fun r : Run I ↦ r.job = j ∧ r.completed = true)
        (fun h ↦ by simp [hcr] at h)
      exact ih _ (hM ▸ hmeas) U r₀.stop hj rfl
    · rw [← hjr] at hmeas heq
      suffices h : ∀ L : List (Run I), L = r₀ :: llwRuns I hI (U.erase r₀.job, r₀.stop) →
          ∃! k : Fin L.length, (L[k]).job = j ∧ (L[k]).completed = true from h _ heq
      rintro _ rfl
      by_cases hjj : j = r₀.job
      · apply existsUnique_cons_of_head (P := fun r : Run I ↦ r.job = j ∧ r.completed = true)
          ⟨hjj.symm, hcr⟩
        intro r hr ⟨hrj, _⟩
        have hmem := llwRuns_job_mem I hI (U.erase r₀.job) r₀.stop r hr
        rw [hrj, hjj] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      · apply existsUnique_cons_of_tail (P := fun r : Run I ↦ r.job = j ∧ r.completed = true)
          (fun h ↦ hjj h.1.symm)
        exact ih _ (hM ▸ hmeas) (U.erase r₀.job) r₀.stop (Finset.mem_erase.mpr ⟨hjj, hj⟩) rfl

/-- The valid schedule produced by LLW on any unit-job instance `I`. -/
noncomputable def llwSchedule (I : Instance) (hI : I.IsUnit) : Schedule I where
  runs := llwRuns I hI (Finset.univ, 0)
  ordered := llwRuns_chain I hI Finset.univ 0
  complete_unique := fun j ↦ llwRuns_complete_unique I hI Finset.univ 0 (Finset.mem_univ j)

/-- The run list of `llwSchedule I hI` is `llwRuns I hI (Finset.univ, 0)`. -/
theorem llwSchedule_runs (I : Instance) (hI : I.IsUnit) :
    (llwSchedule I hI).runs = llwRuns I hI (Finset.univ, 0) := by rfl

/-! ### Online Causality of LLW -/

private theorem llwRuns_trace_agree {I₁ I₂ : Instance} (h₁ : I₁.IsUnit) (h₂ : I₂.IsUnit)
    (h : I₁.n ≤ I₂.n) (T : ℝ) (hag : AgreesBefore I₁ I₂ h T)
    (U₁ : Finset (Fin I₁.n)) (U₂ : Finset (Fin I₂.n))
    (hU : U₂.filter (fun j ↦ (I₂.jobs j).release < T) =
      (U₁.filter (fun j ↦ (I₁.jobs j).release < T)).map ⟨Fin.castLE h, Fin.castLE_injective h⟩)
    (t : ℝ) :
    ((llwRuns I₁ h₁ (U₁, t)).filterMap (truncateRun T)).map (TruncatedRun.castLE h) =
      (llwRuns I₂ h₂ (U₂, t)).filterMap (truncateRun T) := by
  classical
  let emb : Fin I₁.n ↪ Fin I₂.n := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  induction hM : llwMeasure I₁ (U₁, t) + llwMeasure I₂ (U₂, t) using Nat.strong_induction_on
      generalizing U₁ U₂ t with
  | ind M ih =>
    by_cases htT : T ≤ t
    · have hnil₁ : (llwRuns I₁ h₁ (U₁, t)).filterMap (truncateRun T) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro r hr
        exact truncateRun_of_le_start (le_trans htT (llwRuns_start_ge I₁ h₁ U₁ t r hr))
      have hnil₂ : (llwRuns I₂ h₂ (U₂, t)).filterMap (truncateRun T) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro r hr
        exact truncateRun_of_le_start (le_trans htT (llwRuns_start_ge I₂ h₂ U₂ t r hr))
      simp [hnil₁, hnil₂]
    · push Not at htT
      set F₁ := U₁.filter fun j ↦ (I₁.jobs j).release < T
      set F₂ := U₂.filter fun j ↦ (I₂.jobs j).release < T
      by_cases hF1 : F₁.Nonempty
      · have hF2 : F₂.Nonempty := by rw [hU]; exact hF1.map
        have hU1 : U₁.Nonempty := ⟨hF1.choose, (Finset.mem_filter.mp hF1.choose_spec).1⟩
        have hU2 : U₂.Nonempty := ⟨hF2.choose, (Finset.mem_filter.mp hF2.choose_spec).1⟩
        have hinf_eq : (U₁.inf' hU1 fun j ↦ (I₁.jobs j).release) =
            (U₂.inf' hU2 fun j ↦ (I₂.jobs j).release) ∧
            (U₁.inf' hU1 fun j ↦ (I₁.jobs j).release) < T := by
          have hinf1_lt : (U₁.inf' hU1 fun j ↦ (I₁.jobs j).release) < T := by
            obtain ⟨j, hj⟩ := hF1
            exact lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_filter.mp hj).1)
              (Finset.mem_filter.mp hj).2
          have hinf2_lt : (U₂.inf' hU2 fun j ↦ (I₂.jobs j).release) < T := by
            obtain ⟨j, hj⟩ := hF2
            exact lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_filter.mp hj).1)
              (Finset.mem_filter.mp hj).2
          refine ⟨le_antisymm ?_ ?_, hinf1_lt⟩
          · obtain ⟨j₂, hj₂U, hj₂eq⟩ := U₂.exists_mem_eq_inf' hU2 (fun j ↦ (I₂.jobs j).release)
            have hj₂F : j₂ ∈ F₂ := Finset.mem_filter.mpr ⟨hj₂U, by rw [← hj₂eq]; exact hinf2_lt⟩
            rw [hU, Finset.mem_map] at hj₂F
            obtain ⟨j₁, hj₁F, hj₁eq⟩ := hj₂F
            simp only [Function.Embedding.coeFn_mk] at hj₁eq
            subst hj₁eq
            rw [hj₂eq, hag.jobs_eq j₁]
            exact Finset.inf'_le _ (Finset.mem_filter.mp hj₁F).1
          · obtain ⟨j₁, hj₁U, hj₁eq⟩ := U₁.exists_mem_eq_inf' hU1 (fun j ↦ (I₁.jobs j).release)
            have hj₁F : j₁ ∈ F₁ := Finset.mem_filter.mpr ⟨hj₁U, by rw [← hj₁eq]; exact hinf1_lt⟩
            have hj₂F : Fin.castLE h j₁ ∈ F₂ := by
              rw [hU, Finset.mem_map]
              exact ⟨j₁, hj₁F, rfl⟩
            rw [hj₁eq, ← hag.jobs_eq j₁]
            exact Finset.inf'_le _ (Finset.mem_filter.mp hj₂F).1
        set t_start₁ := max t (U₁.inf' hU1 fun j ↦ (I₁.jobs j).release)
        set t_start₂ := max t (U₂.inf' hU2 fun j ↦ (I₂.jobs j).release)
        have ht_start_eq : t_start₁ = t_start₂ := by simp [t_start₁, t_start₂, hinf_eq.1]
        have ht_start_lt : t_start₁ < T := max_lt htT hinf_eq.2
        set avail₁ := U₁.filter fun j ↦ (I₁.jobs j).release ≤ t_start₁
        set avail₂ := U₂.filter fun j ↦ (I₂.jobs j).release ≤ t_start₂
        have havail_eq : avail₂ = avail₁.map emb := by
          ext j₂
          simp only [avail₂, avail₁, emb, Finset.mem_filter, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hj₂U, hj₂le⟩
            have hj₂F : j₂ ∈ F₂ := Finset.mem_filter.mpr
              ⟨hj₂U, lt_of_le_of_lt hj₂le (ht_start_eq ▸ ht_start_lt)⟩
            rw [hU, Finset.mem_map] at hj₂F
            obtain ⟨j₁, hj₁F, hj₁eq⟩ := hj₂F
            simp only [Function.Embedding.coeFn_mk] at hj₁eq
            subst hj₁eq
            exact ⟨j₁, ⟨(Finset.mem_filter.mp hj₁F).1,
              by rw [← hag.jobs_eq j₁, ht_start_eq]; exact hj₂le⟩, rfl⟩
          · rintro ⟨j₁, ⟨hj₁U, hj₁le⟩, rfl⟩
            have hj₁F : j₁ ∈ F₁ := Finset.mem_filter.mpr ⟨hj₁U, lt_of_le_of_lt hj₁le ht_start_lt⟩
            have hj₂F : Fin.castLE h j₁ ∈ F₂ := by rw [hU, Finset.mem_map]; exact ⟨j₁, hj₁F, rfl⟩
            exact ⟨(Finset.mem_filter.mp hj₂F).1,
              by rw [hag.jobs_eq j₁, ← ht_start_eq]; exact hj₁le⟩
        have havail₁ : avail₁.Nonempty := by
          obtain ⟨j₀, hj₀U, hj₀min⟩ := U₁.exists_mem_eq_inf' hU1 (fun j ↦ (I₁.jobs j).release)
          exact ⟨j₀, Finset.mem_filter.mpr
            ⟨hj₀U, by dsimp only [t_start₁]; rw [← hj₀min]; exact le_max_right _ _⟩⟩
        have havail₂ : avail₂.Nonempty := by rw [havail_eq]; exact havail₁.map
        set j₁ := pickHeaviest I₁ avail₁ havail₁
        set j₂ := pickHeaviest I₂ avail₂ havail₂
        have hj_eq : j₂ = Fin.castLE h j₁ := by
          have hmap := pickHeaviest_map_orderEmb emb
            (fun a b hab ↦ hab) (fun j ↦ congrArg Job.weight (hag.jobs_eq j)) avail₁ havail₁
          have hsame : pickHeaviest I₂ avail₂ havail₂ =
              pickHeaviest I₂ (avail₁.map emb) havail₁.map := by congr 1
          exact hsame.trans hmap
        have hw_eq : (I₂.jobs j₂).weight = (I₁.jobs j₁).weight := by
          rw [hj_eq, hag.jobs_eq j₁]
        have hstep₁ := llwRuns_step I₁ h₁ hU1 t
        have hstep₂ := llwRuns_step I₂ h₂ hU2 t
        set inter₁ := U₁.filter fun i ↦
          (I₁.jobs j₁).weight < (I₁.jobs i).weight ∧ (I₁.jobs i).release < lwPhaseEnd t_start₁
        set inter₂ := U₂.filter fun i ↦
          (I₂.jobs j₂).weight < (I₂.jobs i).weight ∧ (I₂.jobs i).release < lwPhaseEnd t_start₂
        have hinter_ltT : inter₂.filter (fun i ↦ (I₂.jobs i).release < T) =
            (inter₁.filter (fun i ↦ (I₁.jobs i).release < T)).map emb := by
          ext x
          simp only [inter₂, inter₁, emb, Finset.mem_filter, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨hxU, hxw, hxr⟩, hxT⟩
            have hxF : x ∈ F₂ := Finset.mem_filter.mpr ⟨hxU, hxT⟩
            rw [hU, Finset.mem_map] at hxF
            obtain ⟨y, hyF, hyeq⟩ := hxF
            simp only [Function.Embedding.coeFn_mk] at hyeq
            subst hyeq
            refine ⟨y, ⟨⟨(Finset.mem_filter.mp hyF).1, ?_, ?_⟩, (Finset.mem_filter.mp hyF).2⟩, rfl⟩
            · rw [← hag.jobs_eq y, ← hw_eq]; exact hxw
            · rw [← hag.jobs_eq y, ht_start_eq]; exact hxr
          · rintro ⟨y, ⟨⟨hyU, hyw, hyr⟩, hyT⟩, rfl⟩
            have hyF : y ∈ F₁ := Finset.mem_filter.mpr ⟨hyU, hyT⟩
            have hxF : Fin.castLE h y ∈ F₂ := by rw [hU, Finset.mem_map]; exact ⟨y, hyF, rfl⟩
            refine ⟨⟨(Finset.mem_filter.mp hxF).1, ?_, ?_⟩, (Finset.mem_filter.mp hxF).2⟩
            · rw [hag.jobs_eq y, hw_eq]; exact hyw
            · rw [hag.jobs_eq y, ← ht_start_eq]; exact hyr
        have hnil_ge : ∀ (I : Instance) (hI : I.IsUnit) (U : Finset (Fin I.n)) {s : ℝ},
            T ≤ s → (llwRuns I hI (U, s)).filterMap (truncateRun T) = [] := by
          intro I hI U s hs
          rw [List.filterMap_eq_nil_iff]
          intro r hr
          exact truncateRun_of_le_start (le_trans hs (llwRuns_start_ge I hI U s r hr))
        rcases hstep₁ with
          ⟨hi1, r₁, hj1r, hs1r, he1r, hc1r, _, _, hm1, hEq1⟩ |
          ⟨hni1, r₁, hj1r, hs1r, he1r, hc1r, hm1, hEq1⟩
        · change r₁.job = j₁ at hj1r
          change r₁.start = t_start₁ at hs1r
          change r₁.stop = inter₁.inf' hi1 (fun i ↦ (I₁.jobs i).release) at he1r
          rcases hstep₂ with
            ⟨hi2, r₂, hj2r, hs2r, he2r, hc2r, _, _, hm2, hEq2⟩ |
            ⟨hni2, r₂, hj2r, hs2r, he2r, hc2r, hm2, hEq2⟩
          · change r₂.job = j₂ at hj2r
            change r₂.start = t_start₂ at hs2r
            change r₂.stop = inter₂.inf' hi2 (fun i ↦ (I₂.jobs i).release) at he2r
            by_cases hstop1 : r₁.stop < T
            · have hstop_eq : r₁.stop = r₂.stop := by
                have hstop2 : r₂.stop < T := by
                  obtain ⟨y, hy1, hyeq⟩ :=
                    inter₁.exists_mem_eq_inf' hi1 (fun i ↦ (I₁.jobs i).release)
                  have hyT : (I₁.jobs y).release < T := by
                    have : (I₁.jobs y).release = r₁.stop := hyeq.symm.trans he1r.symm
                    linarith
                  have hx : Fin.castLE h y ∈ inter₂.filter (fun i ↦ (I₂.jobs i).release < T) := by
                    rw [hinter_ltT, Finset.mem_map]
                    exact ⟨y, Finset.mem_filter.mpr ⟨hy1, hyT⟩, rfl⟩
                  have hle : r₂.stop ≤ (I₂.jobs (Fin.castLE h y)).release := by
                    rw [he2r]
                    exact Finset.inf'_le _ (Finset.mem_filter.mp hx).1
                  rw [hag.jobs_eq y] at hle
                  linarith
                apply le_antisymm
                · obtain ⟨x, hx2, hxeq⟩ :=
                    inter₂.exists_mem_eq_inf' hi2 (fun i ↦ (I₂.jobs i).release)
                  have hxT : (I₂.jobs x).release < T := by
                    have : (I₂.jobs x).release = r₂.stop := hxeq.symm.trans he2r.symm
                    linarith
                  have hxF : x ∈ inter₂.filter (fun i ↦ (I₂.jobs i).release < T) :=
                    Finset.mem_filter.mpr ⟨hx2, hxT⟩
                  rw [hinter_ltT, Finset.mem_map] at hxF
                  obtain ⟨y, hyF, hyeq⟩ := hxF
                  simp only [emb, Function.Embedding.coeFn_mk] at hyeq
                  subst hyeq
                  have hle : r₁.stop ≤ (I₁.jobs y).release := by
                    rw [he1r]; exact Finset.inf'_le _ (Finset.mem_filter.mp hyF).1
                  rw [← hag.jobs_eq y] at hle
                  linarith [hxeq.symm.trans he2r.symm]
                · obtain ⟨y, hy1, hyeq⟩ :=
                    inter₁.exists_mem_eq_inf' hi1 (fun i ↦ (I₁.jobs i).release)
                  have hyT : (I₁.jobs y).release < T := by
                    have : (I₁.jobs y).release = r₁.stop := hyeq.symm.trans he1r.symm
                    linarith
                  have hxF : Fin.castLE h y ∈ inter₂.filter (fun i ↦ (I₂.jobs i).release < T) := by
                    rw [hinter_ltT, Finset.mem_map]
                    exact ⟨y, Finset.mem_filter.mpr ⟨hy1, hyT⟩, rfl⟩
                  have hle : r₂.stop ≤ (I₂.jobs (Fin.castLE h y)).release := by
                    rw [he2r]; exact Finset.inf'_le _ (Finset.mem_filter.mp hxF).1
                  rw [hag.jobs_eq y] at hle
                  linarith [hyeq.symm.trans he1r.symm]
              have hstop2 : r₂.stop < T := hstop_eq ▸ hstop1
              rw [hEq1, hEq2]
              simp only [List.filterMap_cons, truncateRun_of_stop_lt hstop1,
                truncateRun_of_stop_lt hstop2, List.map_cons, TruncatedRun.castLE_mk, hj1r, hj2r,
                hj_eq, hs1r, hs2r, ht_start_eq, hstop_eq, hc1r, hc2r]
              congr 1
              have hih := ih (llwMeasure I₁ (U₁, r₁.stop) + llwMeasure I₂ (U₂, r₂.stop))
                (by omega) U₁ U₂ hU r₁.stop (by rw [hstop_eq])
              rw [← hstop_eq]
              exact hih
            · have hstop1' : T ≤ r₁.stop := not_lt.mp hstop1
              have hstop2' : T ≤ r₂.stop := by
                by_contra hlt2
                push Not at hlt2
                obtain ⟨x, hx2, hxeq⟩ :=
                  inter₂.exists_mem_eq_inf' hi2 (fun i ↦ (I₂.jobs i).release)
                have hxT : (I₂.jobs x).release < T := by
                  have : (I₂.jobs x).release = r₂.stop := hxeq.symm.trans he2r.symm
                  linarith
                have hxF : x ∈ inter₂.filter (fun i ↦ (I₂.jobs i).release < T) :=
                  Finset.mem_filter.mpr ⟨hx2, hxT⟩
                rw [hinter_ltT, Finset.mem_map] at hxF
                obtain ⟨y, hyF, hyeq⟩ := hxF
                simp only [emb, Function.Embedding.coeFn_mk] at hyeq
                subst hyeq
                have hle : r₁.stop ≤ (I₁.jobs y).release := by
                  rw [he1r]; exact Finset.inf'_le _ (Finset.mem_filter.mp hyF).1
                rw [← hag.jobs_eq y] at hle
                exact hstop1 (lt_of_le_of_lt hle hxT)
              have hs1_lt : r₁.start < T := hs1r ▸ ht_start_lt
              have hs2_lt : r₂.start < T := by rw [hs2r, ← ht_start_eq]; exact ht_start_lt
              rw [hEq1, hEq2]
              simp only [List.filterMap_cons,
                truncateRun_of_start_lt_of_le_stop hs1_lt hstop1',
                truncateRun_of_start_lt_of_le_stop hs2_lt hstop2',
                List.map_cons, TruncatedRun.castLE_mk, hj1r, hj2r, hj_eq, hs1r, hs2r,
                ht_start_eq, hnil_ge I₁ h₁ U₁ hstop1', hnil_ge I₂ h₂ U₂ hstop2', List.map_nil]
          · change r₂.job = j₂ at hj2r
            change r₂.start = t_start₂ at hs2r
            change r₂.stop = t_start₂ + 1 at he2r
            change llwRuns I₂ h₂ (U₂, t) = r₂ :: llwRuns I₂ h₂ (U₂.erase j₂, r₂.stop) at hEq2
            have hstop1' : T ≤ r₁.stop := by
              by_contra hlt1
              push Not at hlt1
              obtain ⟨y, hy1, hyeq⟩ :=
                inter₁.exists_mem_eq_inf' hi1 (fun i ↦ (I₁.jobs i).release)
              have hyT : (I₁.jobs y).release < T := by
                have : (I₁.jobs y).release = r₁.stop := hyeq.symm.trans he1r.symm
                linarith
              have hxF : Fin.castLE h y ∈ inter₂.filter (fun i ↦ (I₂.jobs i).release < T) := by
                rw [hinter_ltT, Finset.mem_map]
                exact ⟨y, Finset.mem_filter.mpr ⟨hy1, hyT⟩, rfl⟩
              exact hni2 ⟨Fin.castLE h y, (Finset.mem_filter.mp hxF).1⟩
            have hstop2' : T ≤ r₂.stop := by
              have hr1_lt : r₁.stop < t_start₁ + 1 := by
                have := r₁.stop_lt_of_interrupted hc1r
                rw [h₁.processing_eq r₁.job, hs1r] at this
                exact this
              have hr2_eq : r₂.stop = t_start₁ + 1 := by rw [he2r, ← ht_start_eq]
              linarith
            have hs1_lt : r₁.start < T := hs1r ▸ ht_start_lt
            have hs2_lt : r₂.start < T := by rw [hs2r, ← ht_start_eq]; exact ht_start_lt
            rw [hEq1, hEq2]
            simp only [List.filterMap_cons,
              truncateRun_of_start_lt_of_le_stop hs1_lt hstop1',
              truncateRun_of_start_lt_of_le_stop hs2_lt hstop2',
              List.map_cons, TruncatedRun.castLE_mk]
            rw [hnil_ge I₁ h₁ U₁ hstop1', hnil_ge I₂ h₂ (U₂.erase j₂) hstop2']
            simp only [List.map_nil, hj1r, hj2r, hj_eq, hs1r, hs2r, ht_start_eq]
        · change r₁.job = j₁ at hj1r
          change r₁.start = t_start₁ at hs1r
          change r₁.stop = t_start₁ + 1 at he1r
          change llwMeasure I₁ (U₁.erase j₁, r₁.stop) < llwMeasure I₁ (U₁, t) at hm1
          change llwRuns I₁ h₁ (U₁, t) = r₁ :: llwRuns I₁ h₁ (U₁.erase j₁, r₁.stop) at hEq1
          rcases hstep₂ with
            ⟨hi2, r₂, hj2r, hs2r, he2r, hc2r, _, _, hm2, hEq2⟩ |
            ⟨hni2, r₂, hj2r, hs2r, he2r, hc2r, hm2, hEq2⟩
          · change r₂.job = j₂ at hj2r
            change r₂.start = t_start₂ at hs2r
            change r₂.stop = inter₂.inf' hi2 (fun i ↦ (I₂.jobs i).release) at he2r
            have hstop2' : T ≤ r₂.stop := by
              by_contra hlt2
              push Not at hlt2
              obtain ⟨x, hx2, hxeq⟩ :=
                inter₂.exists_mem_eq_inf' hi2 (fun i ↦ (I₂.jobs i).release)
              have hxT : (I₂.jobs x).release < T := by
                have : (I₂.jobs x).release = r₂.stop := hxeq.symm.trans he2r.symm
                linarith
              have hxF : x ∈ inter₂.filter (fun i ↦ (I₂.jobs i).release < T) :=
                Finset.mem_filter.mpr ⟨hx2, hxT⟩
              rw [hinter_ltT, Finset.mem_map] at hxF
              obtain ⟨y, hyF, _⟩ := hxF
              exact hni1 ⟨y, (Finset.mem_filter.mp hyF).1⟩
            have hstop1' : T ≤ r₁.stop := by
              have hr2_lt : r₂.stop < t_start₂ + 1 := by
                have := r₂.stop_lt_of_interrupted hc2r
                rw [h₂.processing_eq r₂.job, hs2r] at this
                exact this
              have hr1_eq : r₁.stop = t_start₂ + 1 := by rw [he1r, ht_start_eq]
              linarith
            have hs1_lt : r₁.start < T := hs1r ▸ ht_start_lt
            have hs2_lt : r₂.start < T := by rw [hs2r, ← ht_start_eq]; exact ht_start_lt
            rw [hEq1, hEq2]
            simp only [List.filterMap_cons,
              truncateRun_of_start_lt_of_le_stop hs1_lt hstop1',
              truncateRun_of_start_lt_of_le_stop hs2_lt hstop2',
              List.map_cons, TruncatedRun.castLE_mk, hj1r, hj2r, hj_eq, hs1r, hs2r,
              ht_start_eq, hnil_ge I₁ h₁ (U₁.erase j₁) hstop1',
              hnil_ge I₂ h₂ U₂ hstop2', List.map_nil]
          · change r₂.job = j₂ at hj2r
            change r₂.start = t_start₂ at hs2r
            change r₂.stop = t_start₂ + 1 at he2r
            change llwMeasure I₂ (U₂.erase j₂, r₂.stop) < llwMeasure I₂ (U₂, t) at hm2
            change llwRuns I₂ h₂ (U₂, t) = r₂ :: llwRuns I₂ h₂ (U₂.erase j₂, r₂.stop) at hEq2
            have hstop_eq : r₁.stop = r₂.stop := by rw [he1r, he2r, ht_start_eq]
            have hU_er : (U₂.erase j₂).filter (fun j ↦ (I₂.jobs j).release < T) =
                ((U₁.erase j₁).filter (fun j ↦ (I₁.jobs j).release < T)).map
                  ⟨Fin.castLE h, Fin.castLE_injective h⟩ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨⟨hxne, hxU⟩, hxlt⟩
                have hxF : x ∈ F₂ := Finset.mem_filter.mpr ⟨hxU, hxlt⟩
                rw [hU, Finset.mem_map] at hxF
                obtain ⟨y, hyF, hyeq⟩ := hxF
                simp only [Function.Embedding.coeFn_mk] at hyeq
                subst hyeq
                refine ⟨y, ⟨⟨fun hy ↦ hxne (by rw [hj_eq, hy]),
                  (Finset.mem_filter.mp hyF).1⟩, (Finset.mem_filter.mp hyF).2⟩, rfl⟩
              · rintro ⟨y, ⟨⟨hyne, hyU⟩, hylt⟩, rfl⟩
                have hyF : y ∈ F₁ := Finset.mem_filter.mpr ⟨hyU, hylt⟩
                have hxF : Fin.castLE h y ∈ F₂ := by rw [hU, Finset.mem_map]; exact ⟨y, hyF, rfl⟩
                refine ⟨⟨fun heq ↦ hyne (Fin.castLE_injective h (heq.trans hj_eq)),
                  (Finset.mem_filter.mp hxF).1⟩, (Finset.mem_filter.mp hxF).2⟩
            have hih := ih (llwMeasure I₁ (U₁.erase j₁, r₁.stop) +
              llwMeasure I₂ (U₂.erase j₂, r₂.stop)) (by omega)
              (U₁.erase j₁) (U₂.erase j₂) hU_er r₁.stop (by rw [hstop_eq])
            rw [hEq1, hEq2]
            by_cases hstop1 : r₁.stop < T
            · have hstop2 : r₂.stop < T := hstop_eq ▸ hstop1
              simp only [List.filterMap_cons, truncateRun_of_stop_lt hstop1,
                truncateRun_of_stop_lt hstop2, List.map_cons, TruncatedRun.castLE_mk, hj1r, hj2r,
                hj_eq, hs1r, hs2r, ht_start_eq, hstop_eq, hc1r, hc2r]
              congr 1
              rw [← hstop_eq, ← hj_eq]
              exact hih
            · have hstop1' : T ≤ r₁.stop := not_lt.mp hstop1
              have hstop2' : T ≤ r₂.stop := hstop_eq ▸ hstop1'
              have hs1_lt : r₁.start < T := hs1r ▸ ht_start_lt
              have hs2_lt : r₂.start < T := by rw [hs2r, ← ht_start_eq]; exact ht_start_lt
              simp only [List.filterMap_cons,
                truncateRun_of_start_lt_of_le_stop hs1_lt hstop1',
                truncateRun_of_start_lt_of_le_stop hs2_lt hstop2',
                List.map_cons, TruncatedRun.castLE_mk]
              rw [hnil_ge I₁ h₁ (U₁.erase j₁) hstop1', hnil_ge I₂ h₂ (U₂.erase j₂) hstop2']
              simp only [List.map_nil, hj1r, hj2r, hj_eq, hs1r, hs2r, ht_start_eq]
      · have hF2 : ¬ F₂.Nonempty := by
          rw [hU]; rintro ⟨x, hx⟩; obtain ⟨y, hy, _⟩ := Finset.mem_map.mp hx; exact hF1 ⟨y, hy⟩
        have hnil₁ : (llwRuns I₁ h₁ (U₁, t)).filterMap (truncateRun T) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro r hr
          have hjU : r.job ∈ U₁ := llwRuns_job_mem I₁ h₁ U₁ t r hr
          have hrel : T ≤ (I₁.jobs r.job).release := by
            by_contra hlt; push Not at hlt; exact hF1 ⟨r.job, Finset.mem_filter.mpr ⟨hjU, hlt⟩⟩
          exact truncateRun_of_le_start (le_trans hrel r.release_le_start)
        have hnil₂ : (llwRuns I₂ h₂ (U₂, t)).filterMap (truncateRun T) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro r hr
          have hjU : r.job ∈ U₂ := llwRuns_job_mem I₂ h₂ U₂ t r hr
          have hrel : T ≤ (I₂.jobs r.job).release := by
            by_contra hlt; push Not at hlt; exact hF2 ⟨r.job, Finset.mem_filter.mpr ⟨hjU, hlt⟩⟩
          exact truncateRun_of_le_start (le_trans hrel r.release_le_start)
        simp [hnil₁, hnil₂]

/-- The deterministic online algorithm Limited Largest Weight (`LLW`) for unit-sized jobs. -/
noncomputable def llw : OnlineUnitAlgorithm where
  run I hI := llwSchedule I hI
  causal {I₁ I₂} h₁ h₂ h T hag := by
    apply scheduleAgreesBefore_of_runs
    apply llwRuns_trace_agree h₁ h₂ h T hag Finset.univ Finset.univ
    ext j₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hlt
      have hlt_n : j₂.val < I₁.n := by
        by_contra hge; push Not at hge; linarith [hag.release_ge hge]
      refine ⟨⟨j₂.val, hlt_n⟩, ?_, Fin.ext rfl⟩
      rw [← hag.jobs_eq ⟨j₂.val, hlt_n⟩]; exact hlt
    · rintro ⟨j₁, hj₁, rfl⟩
      rw [hag.jobs_eq j₁]; exact hj₁

/-- Running `llw` on a unit instance yields `llwSchedule`. -/
theorem llw_run (I : Instance) (hI : I.IsUnit) :
    llw.run I hI = llwSchedule I hI := by rfl

/-- Non-vacuity witness: `OnlineUnitAlgorithm` is inhabited by `llw`. -/
theorem onlineUnitAlgorithm_nonempty : Nonempty OnlineUnitAlgorithm :=
  ⟨llw⟩

end Papers.arxiv_2510_09589
