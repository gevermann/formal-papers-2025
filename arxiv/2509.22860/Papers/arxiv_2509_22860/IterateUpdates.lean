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

public import Papers.arxiv_2509_22860.BoundedDelay

import Mathlib.Tactic.Linarith

/-!
# Compact Iterate Recursion and Finite-Coordinate Factorization

Bridges the discrete-event server/worker state machine (`serverTrace`) of Ringleader ASGD to the
compact recursion `x^{k+1} = x^k - γ • ḡ^k` and proves finite-coordinate measurable factorization
and round-start event disjointness under standard Lean axioms.

## Main declarations

- **Compact state-machine update**:
  `Papers.arxiv_2509_22860.ringleaderIter_succ`,
  `Papers.arxiv_2509_22860.ringleaderIter_sub_eq`,
  `Papers.arxiv_2509_22860.sub_iterDelay_eq_evalIterAt`.
- **Finite-coordinate factorization & round-start disjointness**:
  `Papers.arxiv_2509_22860.usedEvents`,
  `Papers.arxiv_2509_22860.tableEventSet`,
  `Papers.arxiv_2509_22860.gradEstFromTable`,
  `Papers.arxiv_2509_22860.disjoint_usedEvents_round_start_stepTableEvents`,
  `Papers.arxiv_2509_22860.exists_measurable_ringleaderIter_domRestrict`,
  `Papers.arxiv_2509_22860.measurable_ringleaderIter`,
  `Papers.arxiv_2509_22860.exists_measurable_evalIter_domRestrict_roundStart`,
  `Papers.arxiv_2509_22860.measurable_gradEstFromTable`,
  `Papers.arxiv_2509_22860.gradEstFromTable_eq`,
  `Papers.arxiv_2509_22860.measurable_ringleaderGradEst`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Algorithms 1–2 (`algo:Ringleader`,
  `algo:Ringleader_worker`), Section 5 compact update equations, and Appendix C.1–C.2 round-start
  conditioning structure.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open MeasureTheory Set

/-! ### Compact State-Machine Update Identity -/

section CompactUpdate

private structure ServerInv {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Ξ) (e : ℕ) (st : RingleaderServer n d) : Prop where
  model_eq : st.model = ringleaderIter loss arrival γ sMin x₀ (ctrlTrace arrival sMin e).iter ω
  workerModel_eq : ∀ i : Fin n, st.workerModel i =
    ringleaderIter loss arrival γ sMin x₀ ((ctrlTrace arrival sMin e).workerIter i) ω
  gradSum_eq : ∀ i : Fin n, st.gradSum i = ∑ e' ∈ (ctrlTrace arrival sMin e).tableEvents i,
    sampleGrad loss i
      (ringleaderIter loss arrival γ sMin x₀ ((ctrlTrace arrival sMin e).evalIter i) ω) (ω e')
  bufferSum_eq : ∀ i : Fin n, st.bufferSum i = ∑ e' ∈ (ctrlTrace arrival sMin e).bufferEvents i,
    sampleGrad loss i
      (ringleaderIter loss arrival γ sMin x₀ ((ctrlTrace arrival sMin e).workerIter i) ω) (ω e')

private theorem update_sum_insert_eq {n : ℕ} {V : Type*} [AddCommMonoid V]
    {G : Fin n → V} {ev : Fin n → Finset ℕ} {f : Fin n → ℕ → V} {e : ℕ} {j : Fin n}
    (hG : ∀ i, G i = ∑ e' ∈ ev i, f i e') (hne : e ∉ ev j) (i : Fin n) :
    Function.update G j (G j + f j e) i =
      ∑ e' ∈ Function.update ev j (insert e (ev j)) i, f i e' := by
  by_cases hij : i = j
  · subst hij; rw [Function.update_self, Function.update_self, Finset.sum_insert hne, hG, add_comm]
  · rw [Function.update_of_ne hij, Function.update_of_ne hij, hG]

private theorem stepEvent_eq_of_iter_succ {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) {sMin : ℝ} {e : ℕ}
    (hstep : (ctrlTrace arrival sMin (e + 1)).iter = (ctrlTrace arrival sMin e).iter + 1) :
    e = stepEvent arrival sMin (ctrlTrace arrival sMin e).iter := by
  have hle := (ctrlTrace_iter_le_iff hn hfair sMin e (ctrlTrace arrival sMin e).iter).1 le_rfl
  have hgt := (lt_ctrlTrace_iter_iff hn hfair sMin (e + 1) (ctrlTrace arrival sMin e).iter).1
    (by omega)
  omega

private theorem bufferEvents_eq_empty_of_mem_activeSet {n : ℕ} (hn : 0 < n)
    {arrival : ℕ → Fin n} {sMin : ℝ} {e : ℕ} {j : Fin n}
    (hp2 : (ctrlTrace arrival sMin e).phase1 = false)
    (hj : j ∈ (ctrlTrace arrival sMin e).activeSet) :
    (ctrlTrace arrival sMin e).bufferEvents j = ∅ := by
  have hnot_buf : j ∉ (ctrlTrace arrival sMin e).bufferSet :=
    Finset.disjoint_left.1 (ctrlTrace_disjoint_activeSet_bufferSet_of_phase2 hn hp2) hj
  have hzero : (ctrlTrace arrival sMin e).bufferBatch j = 0 := by
    have := (mem_ctrlTrace_bufferSet_iff hn arrival sMin e j).not.1 hnot_buf; omega
  exact Finset.card_eq_zero.1 ((card_ctrlTrace_bufferEvents hn arrival sMin e j).trans hzero)

private theorem serverInv_trace {n d : ℕ} {Ξ : Type*} (hn : 0 < n)
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Ξ) (e : ℕ) :
    ServerInv loss arrival γ sMin x₀ ω e (serverTrace loss arrival γ sMin x₀ ω e) := by
  induction e with
  | zero =>
    rw [serverTrace_zero]
    exact ⟨by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  | succ e ih =>
    set st := serverTrace loss arrival γ sMin x₀ ω e with hst
    set c := ctrlTrace arrival sMin e with hc
    set j := arrival e with hj_def
    have hctrl : st.ctrl = c := serverTrace_ctrl loss arrival γ sMin x₀ ω e
    have hnot_tab : e ∉ c.tableEvents j :=
      fun h ↦ Nat.lt_irrefl e (mem_ctrlTrace_tableEvents hn h).1
    have hnot_buf : e ∉ c.bufferEvents j :=
      fun h ↦ Nat.lt_irrefl e (mem_ctrlTrace_bufferEvents hn h).1
    have ih_m : st.model = ringleaderIter loss arrival γ sMin x₀ c.iter ω := by
      rw [hc]; exact ih.model_eq
    have ih_w : ∀ i, st.workerModel i =
        ringleaderIter loss arrival γ sMin x₀ (c.workerIter i) ω := fun i ↦ by
      rw [hc]; exact ih.workerModel_eq i
    have ih_g : ∀ i, st.gradSum i = ∑ e' ∈ c.tableEvents i,
        sampleGrad loss i (ringleaderIter loss arrival γ sMin x₀ (c.evalIter i) ω) (ω e') :=
      fun i ↦ by rw [hc]; exact ih.gradSum_eq i
    have ih_b : ∀ i, st.bufferSum i = ∑ e' ∈ c.bufferEvents i,
        sampleGrad loss i (ringleaderIter loss arrival γ sMin x₀ (c.workerIter i) ω) (ω e') :=
      fun i ↦ by rw [hc]; exact ih.bufferSum_eq i
    have hmod_step : (ctrlStep sMin c e j).iter = c.iter + 1 →
        (serverStep loss γ sMin st e j (ω e)).model =
          ringleaderIter loss arrival γ sMin x₀ (c.iter + 1) ω := by
      intro hstep
      have hstep' : (ctrlTrace arrival sMin (e + 1)).iter = (ctrlTrace arrival sMin e).iter + 1 :=
        by rw [ctrlTrace_succ, ← hc, ← hj_def]; exact hstep
      have heq := stepEvent_eq_of_iter_succ hn hfair hstep'
      rw [← hc] at heq
      rw [hj_def, hst, ← serverTrace_succ, heq, ← ringleaderIter_succ_eq_model]
    have hw_step : ∀ xNext : EuclideanSpace ℝ (Fin d),
        xNext = ringleaderIter loss arrival γ sMin x₀ (c.iter + 1) ω →
        ∀ i : Fin n, Function.update st.workerModel j xNext i =
          ringleaderIter loss arrival γ sMin x₀
            (Function.update c.workerIter j (c.iter + 1) i) ω := by
      intro xNext hx i
      by_cases hij : i = j
      · subst hij; simp [hx]
      · simp [hij, ih_w i]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `model_eq`
      rw [serverTrace_succ, ctrlTrace_succ, ← hst, ← hc, ← hj_def]
      by_cases hp1 : c.phase1 = true
      · by_cases hr : phase1Ready sMin (Function.update c.batch j (c.batch j + 1)) = true
        · have hcs : (ctrlStep sMin c e j).iter = c.iter + 1 := by
            rw [ctrlStep_def]; dsimp only; simp only [hp1, hr, ↓reduceIte]; split_ifs <;> rfl
          rw [hcs]; exact hmod_step hcs
        · have hrf := Bool.eq_false_iff.2 hr
          rw [serverStep_def]; dsimp only; rw [hctrl, ctrlStep_def]; dsimp only
          simp only [hp1, hrf, Bool.false_eq_true, ↓reduceIte]; exact ih_m
      · have hp2 := Bool.eq_false_iff.2 hp1
        by_cases hj : j ∈ c.activeSet
        · have hcs : (ctrlStep sMin c e j).iter = c.iter + 1 := by
            rw [ctrlStep_def]; dsimp only
            simp only [hp2, Bool.false_eq_true, hj, ↓reduceIte]; split_ifs <;> rfl
          rw [hcs]; exact hmod_step hcs
        · rw [serverStep_def]; dsimp only; rw [hctrl, ctrlStep_def]; dsimp only
          simp only [hp2, Bool.false_eq_true, hj, ↓reduceIte]; exact ih_m
    · -- `workerModel_eq`
      intro i
      rw [serverTrace_succ, ctrlTrace_succ, ← hst, ← hc, ← hj_def]
      by_cases hp1 : c.phase1 = true
      · by_cases hr : phase1Ready sMin (Function.update c.batch j (c.batch j + 1)) = true
        · have hcs : (ctrlStep sMin c e j).iter = c.iter + 1 := by
            rw [ctrlStep_def]; dsimp only; simp only [hp1, hr, ↓reduceIte]; split_ifs <;> rfl
          have hxm := hmod_step hcs
          rw [serverStep_def] at hxm ⊢; dsimp only at hxm ⊢
          rw [hctrl] at hxm; rw [hctrl, ctrlStep_def]; dsimp only
          simp only [hp1, hr, ↓reduceIte] at hxm ⊢
          split_ifs with hS <;>
            (simp only [hS, ↓reduceIte] at hxm; dsimp only at hxm ⊢; exact hw_step _ hxm i)
        · have hrf := Bool.eq_false_iff.2 hr
          rw [serverStep_def]; dsimp only; rw [hctrl, ctrlStep_def]; dsimp only
          simp only [hp1, hrf, Bool.false_eq_true, ↓reduceIte]; exact ih_w i
      · have hp2 := Bool.eq_false_iff.2 hp1
        by_cases hj : j ∈ c.activeSet
        · have hcs : (ctrlStep sMin c e j).iter = c.iter + 1 := by
            rw [ctrlStep_def]; dsimp only
            simp only [hp2, Bool.false_eq_true, hj, ↓reduceIte]; split_ifs <;> rfl
          have hxm := hmod_step hcs
          rw [serverStep_def] at hxm ⊢; dsimp only at hxm ⊢
          rw [hctrl] at hxm; rw [hctrl, ctrlStep_def]; dsimp only
          simp only [hp2, Bool.false_eq_true, hj, ↓reduceIte] at hxm ⊢
          split_ifs with hS <;>
            (simp only [hS, ↓reduceIte] at hxm; dsimp only at hxm ⊢; exact hw_step _ hxm i)
        · rw [serverStep_def]; dsimp only; rw [hctrl, ctrlStep_def]; dsimp only
          simp only [hp2, Bool.false_eq_true, hj, ↓reduceIte]; exact ih_w i
    · -- `gradSum_eq`
      intro i
      rw [serverTrace_succ, ctrlTrace_succ, ← hst, ← hc, ← hj_def, serverStep_def]
      dsimp only; rw [hctrl, ctrlStep_def]; dsimp only
      by_cases hp1 : c.phase1 = true
      · have hw_ev : c.workerIter j = c.evalIter j :=
          congrFun (ctrlTrace_workerIter_of_phase1 hn hp1) j
        simp only [hp1, ↓reduceIte]
        split_ifs with hr hS
        · simp
        · dsimp only; rw [ih_w j, hw_ev]; exact update_sum_insert_eq ih_g hnot_tab i
        · dsimp only; rw [ih_w j, hw_ev]; exact update_sum_insert_eq ih_g hnot_tab i
      · have hp2 := Bool.eq_false_iff.2 hp1
        simp only [hp2, Bool.false_eq_true, ↓reduceIte]
        by_cases hj : j ∈ c.activeSet
        · simp only [hj, ↓reduceIte]
          split_ifs with hS
          · dsimp only
            by_cases hij : i = j
            · subst hij
              have hemp : c.bufferEvents j = ∅ := by
                rw [hc]; exact bufferEvents_eq_empty_of_mem_activeSet hn hp2 hj
              rw [ih_b, hemp, Finset.sum_empty, Finset.sum_empty]
            · rw [Function.update_of_ne hij, ih_b]
          · dsimp only
            have hw_ev : c.workerIter j = c.evalIter j := by
              rw [hc]; exact ctrlTrace_workerIter_of_mem_activeSet hn hp2 hj
            rw [ih_w j, hw_ev]
            exact update_sum_insert_eq ih_g hnot_tab i
        · simp only [hj, ↓reduceIte]; exact ih_g i
    · -- `bufferSum_eq`
      intro i
      rw [serverTrace_succ, ctrlTrace_succ, ← hst, ← hc, ← hj_def, serverStep_def]
      dsimp only; rw [hctrl, ctrlStep_def]; dsimp only
      by_cases hp1 : c.phase1 = true
      · simp only [hp1, ↓reduceIte]
        split_ifs with hr hS
        · simp
        · simp
        · exact ih_b i
      · have hp2 := Bool.eq_false_iff.2 hp1
        simp only [hp2, Bool.false_eq_true, ↓reduceIte]
        by_cases hj : j ∈ c.activeSet
        · simp only [hj, ↓reduceIte]
          split_ifs with hS
          · simp
          · dsimp only
            by_cases hij : i = j
            · subst hij
              have hemp : c.bufferEvents j = ∅ := by
                rw [hc]; exact bufferEvents_eq_empty_of_mem_activeSet hn hp2 hj
              rw [ih_b, hemp, Finset.sum_empty, Finset.sum_empty]
            · rw [Function.update_of_ne hij, ih_b]
        · simp only [hj, ↓reduceIte]
          rw [ih_w j]; exact update_sum_insert_eq ih_b hnot_buf i

/-- The stateful Ringleader ASGD server/worker state machine satisfies the compact iterate
recursion `x^{k+1} = x^k - γ • ḡ^k` at every global iteration `k`. -/
theorem ringleaderIter_succ {n d : ℕ} {Ξ : Type*} (hn : 0 < n)
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : ℕ → Ξ) :
    ringleaderIter loss arrival γ sMin x₀ (k + 1) ω =
      ringleaderIter loss arrival γ sMin x₀ k ω -
        γ • ringleaderGradEst loss arrival γ sMin x₀ k ω := by
  set ek := stepEvent arrival sMin k with hek
  have inv := serverInv_trace hn loss hfair γ sMin x₀ ω ek
  set st := serverTrace loss arrival γ sMin x₀ ω ek with hst
  set c := ctrlTrace arrival sMin ek with hc
  have hctrl : st.ctrl = c := serverTrace_ctrl loss arrival γ sMin x₀ ω ek
  have hmod : st.model = ringleaderIter loss arrival γ sMin x₀ k ω := by
    rw [inv.model_eq, ctrlTrace_iter_stepEvent hn hfair sMin k]
  have hnot_tab : ek ∉ c.tableEvents (arrival ek) :=
    fun h ↦ Nat.lt_irrefl ek (mem_ctrlTrace_tableEvents hn h).1
  have heval : c.evalIter = evalIterAt arrival sMin k := by rw [evalIterAt_def, ← hek]
  have hb_eq : Function.update c.batch (arrival ek) (c.batch (arrival ek) + 1) =
      batchSize arrival sMin k := by rw [batchSize_def]
  have htab_eq : Function.update c.tableEvents (arrival ek)
      (insert ek (c.tableEvents (arrival ek))) = stepTableEvents arrival sMin k := by
    rw [stepTableEvents_def]
  have hG_sum : ∀ (hw : c.workerIter (arrival ek) = c.evalIter (arrival ek)) (i : Fin n),
      Function.update st.gradSum (arrival ek)
        (st.gradSum (arrival ek) +
          sampleGrad loss (arrival ek) (st.workerModel (arrival ek)) (ω ek)) i =
        ∑ e' ∈ stepTableEvents arrival sMin k i,
          sampleGrad loss i
            (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω) (ω e') := by
    intro hw i
    have hgrad_c : ∀ m : Fin n, st.gradSum m = ∑ e' ∈ c.tableEvents m,
        sampleGrad loss m
          (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k m) ω) (ω e') := by
      intro m; rw [← heval, hc]; exact inv.gradSum_eq m
    rw [inv.workerModel_eq (arrival ek), ← hc, hw, heval, ← htab_eq]
    exact update_sum_insert_eq hgrad_c hnot_tab i
  rw [ringleaderIter_succ_eq_model, ← hek, serverTrace_succ, ← hst, serverStep_def]
  dsimp only; rw [hctrl]
  by_cases hp1 : c.phase1 = true
  · have hk0 : k % n = 0 := (ctrlTrace_phase1_stepEvent_iff hn hfair sMin k).1 hp1
    have hready : phase1Ready sMin
        (Function.update c.batch (arrival ek) (c.batch (arrival ek) + 1)) = true := by
      rw [hb_eq]; exact phase1Ready_batchSize_of_mod_eq_zero hn hfair sMin hk0
    have hw : c.workerIter (arrival ek) = c.evalIter (arrival ek) :=
      congrFun (ctrlTrace_workerIter_of_phase1 hn hp1) (arrival ek)
    simp only [hp1, hready, ↓reduceIte]
    split_ifs <;>
    · dsimp only; rw [hmod, ringleaderGradEst_def, hb_eq]
      congr 2; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hG_sum hw i]
  · have hp2 : c.phase1 = false := Bool.eq_false_iff.2 hp1
    have hkne : k % n ≠ 0 := fun hk0 ↦ by
      have := (ctrlTrace_phase1_stepEvent_iff hn hfair sMin k).2 hk0
      rw [← hek, ← hc, hp2] at this; exact Bool.false_ne_true this
    have hj : arrival ek ∈ c.activeSet := arrival_stepEvent_mem_activeSet hn hfair sMin hkne
    have hw : c.workerIter (arrival ek) = c.evalIter (arrival ek) :=
      ctrlTrace_workerIter_of_mem_activeSet hn hp2 hj
    simp only [hp2, Bool.false_eq_true, hj, ↓reduceIte]
    split_ifs <;>
    · dsimp only; rw [hmod, ringleaderGradEst_def, hb_eq]
      congr 2; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hG_sum hw i]

/-- Telescoping iterate difference identity `x^k - x^m = - γ • ∑_{ℓ=m}^{k-1} ḡ^ℓ` for `m ≤ k`. -/
theorem ringleaderIter_sub_eq {n d : ℕ} {Ξ : Type*} (hn : 0 < n)
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) {m k : ℕ} (hmk : m ≤ k) (ω : ℕ → Ξ) :
    ringleaderIter loss arrival γ sMin x₀ k ω -
        ringleaderIter loss arrival γ sMin x₀ m ω =
      - (γ • ∑ ℓ ∈ Finset.Ico m k, ringleaderGradEst loss arrival γ sMin x₀ ℓ ω) := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [ringleaderIter_succ hn loss hfair γ sMin x₀ k ω, Finset.sum_Ico_succ_top hmk, smul_add,
      sub_right_comm, ih]
    abel

/-- Under fair worker arrivals, `k - δ_i^k` equals `evalIterAt arrival sMin k i`. -/
theorem sub_iterDelay_eq_evalIterAt {n : ℕ} (hn : 0 < n) {arrival : ℕ → Fin n}
    (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) (i : Fin n) :
    k - iterDelay arrival sMin k i = evalIterAt arrival sMin k i := by
  have hle : evalIterAt arrival sMin k i ≤ k :=
    (evalIterAt_le_round_start hn hfair sMin k i).trans (Nat.sub_le k (k % n))
  rw [iterDelay_apply]
  omega

end CompactUpdate

/-! ### Finite-Coordinate Factorization and Round-Start Disjointness -/

section FactorizationAndDisjointness

/-- Finite set of arrival event indices used in the first `k` global iterations `0, ..., k - 1`. -/
def usedEvents {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion (fun m ↦ Finset.univ.biUnion (stepTableEvents arrival sMin m))

theorem usedEvents_def {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    usedEvents arrival sMin k =
      (Finset.range k).biUnion (fun m ↦ Finset.univ.biUnion (stepTableEvents arrival sMin m)) := by
  rfl

@[simp]
theorem usedEvents_zero {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) :
    usedEvents arrival sMin 0 = ∅ := by
  simp [usedEvents_def]

/-- Every worker's gradient-table events at step `m < k` are contained in `usedEvents k`. -/
theorem subset_usedEvents_of_lt {n : ℕ} {arrival : ℕ → Fin n} {sMin : ℝ}
    {m k : ℕ} (hmk : m < k) (i : Fin n) :
    stepTableEvents arrival sMin m i ⊆ usedEvents arrival sMin k := fun _ he ↦ by
  rw [usedEvents_def]
  exact Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hmk,
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, he⟩⟩

/-- Monotonicity of `usedEvents` in the iteration index. -/
theorem usedEvents_mono {n : ℕ} {arrival : ℕ → Fin n} {sMin : ℝ}
    {m k : ℕ} (hmk : m ≤ k) :
    usedEvents arrival sMin m ⊆ usedEvents arrival sMin k := fun _ he ↦ by
  rw [usedEvents_def] at he ⊢
  rcases Finset.mem_biUnion.1 he with ⟨m', hm', he'⟩
  exact Finset.mem_biUnion.2 ⟨m', Finset.mem_range.2 ((Finset.mem_range.1 hm').trans_le hmk), he'⟩

/-- Combined set of arrival event indices across all workers in the main gradient table at
iteration `k`. -/
def tableEventSet {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) : Finset ℕ :=
  Finset.univ.biUnion (stepTableEvents arrival sMin k)

theorem tableEventSet_def {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    tableEventSet arrival sMin k = Finset.univ.biUnion (stepTableEvents arrival sMin k) := by rfl

/-- All arrival events used strictly before the start `k - k % n` of the current round are
disjoint from the gradient-table events used at iteration `k`. -/
theorem disjoint_usedEvents_round_start_stepTableEvents {n : ℕ} (hn : 0 < n)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival) (sMin : ℝ) (k : ℕ) :
    Disjoint (usedEvents arrival sMin (k - k % n)) (tableEventSet arrival sMin k) := by
  rw [tableEventSet_def]
  refine Finset.disjoint_left.2 fun e he1 he2 ↦ ?_
  rw [usedEvents_def] at he1
  rcases Finset.mem_biUnion.1 he1 with ⟨m, hm, hm_ev⟩
  rcases Finset.mem_biUnion.1 hm_ev with ⟨j, _, hj_ev⟩
  rcases Finset.mem_biUnion.1 he2 with ⟨i, _, hi_ev⟩
  exact Finset.disjoint_left.1
    (disjoint_stepTableEvents_of_lt_round_start hn hfair sMin (Finset.mem_range.1 hm) j i)
    hj_ev hi_ev

/-- Every iterate `ringleaderIter ... k` factors through a measurable function of the finite
coordinate restriction `(↑(usedEvents arrival sMin k) : Set ℕ).domRestrict`. -/
theorem exists_measurable_ringleaderIter_domRestrict {n d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (hn : 0 < n)
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ : Fin n → Measure Ξ} {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∃ Φ : ((↑(usedEvents arrival sMin k) : Set ℕ) → Ξ) → EuclideanSpace ℝ (Fin d),
      Measurable Φ ∧ ∀ ω : ℕ → Ξ,
        ringleaderIter loss arrival γ sMin x₀ k ω =
          Φ ((↑(usedEvents arrival sMin k) : Set ℕ).domRestrict ω) := by
  have hmeas_sg := (boundedStochasticVariance_iff.1 hvar).2.2.1
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · exact ⟨fun _ ↦ x₀, measurable_const, fun ω ↦ ringleaderIter_zero _ _ _ _ _ ω⟩
    · set Uk := (↑(usedEvents arrival sMin k) : Set ℕ)
      set Uk1 := (↑(usedEvents arrival sMin (k + 1)) : Set ℕ)
      have hsub_k : Uk ⊆ Uk1 := Finset.coe_subset.2 (usedEvents_mono (Nat.le_succ k))
      obtain ⟨Φk, hΦk_m, hΦk_eq⟩ := ih k (Nat.lt_succ_self k)
      have hev_le : ∀ i : Fin n, evalIterAt arrival sMin k i ≤ k := fun i ↦
        (evalIterAt_le_round_start hn hfair sMin k i).trans (Nat.sub_le k (k % n))
      have hev_sub : ∀ i : Fin n,
          (↑(usedEvents arrival sMin (evalIterAt arrival sMin k i)) : Set ℕ) ⊆ Uk1 :=
        fun i ↦ Finset.coe_subset.2 (usedEvents_mono ((hev_le i).trans (Nat.le_succ k)))
      choose ψ₀ hψ₀_m hψ₀_eq using
        fun i : Fin n ↦ ih (evalIterAt arrival sMin k i) (Nat.lt_succ_of_le (hev_le i))
      let ψ : Fin n → (Uk1 → Ξ) → EuclideanSpace ℝ (Fin d) :=
        fun i u ↦ ψ₀ i (Set.domRestrict₂ (π := fun _ ↦ Ξ) (hev_sub i) u)
      have hψ_m : ∀ i : Fin n, Measurable (ψ i) :=
        fun i ↦ (hψ₀_m i).comp (Set.measurable_restrict₂ (X := fun _ ↦ Ξ) (hev_sub i))
      have htab_mem : ∀ (i : Fin n) {e : ℕ},
          e ∈ stepTableEvents arrival sMin k i → e ∈ Uk1 :=
        fun i _ he ↦ Finset.mem_coe.2 (subset_usedEvents_of_lt (Nat.lt_succ_self k) i he)
      let gradΨ : (Uk1 → Ξ) → EuclideanSpace ℝ (Fin d) := fun u ↦
        (n : ℝ)⁻¹ • ∑ i : Fin n, ((batchSize arrival sMin k i : ℝ))⁻¹ •
          ∑ e ∈ (stepTableEvents arrival sMin k i).attach,
            sampleGrad loss i (ψ i u) (u ⟨e.1, htab_mem i e.2⟩)
      have hgrad_m : Measurable gradΨ :=
        (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
          (Finset.measurable_sum (stepTableEvents arrival sMin k i).attach fun e _ ↦
            (hmeas_sg i).comp ((hψ_m i).prodMk
              (measurable_pi_apply (X := fun _ : Uk1 ↦ Ξ) ⟨e.1, htab_mem i e.2⟩))).const_smul
            ((batchSize arrival sMin k i : ℝ))⁻¹).const_smul (n : ℝ)⁻¹
      refine ⟨fun u ↦ Φk (Set.domRestrict₂ (π := fun _ ↦ Ξ) hsub_k u) - γ • gradΨ u,
        (hΦk_m.comp (Set.measurable_restrict₂ (X := fun _ ↦ Ξ) hsub_k)).sub
          (hgrad_m.const_smul γ), fun ω ↦ ?_⟩
      dsimp only
      have hdom_k :
          Set.domRestrict₂ (π := fun _ ↦ Ξ) hsub_k (Uk1.domRestrict ω) = Uk.domRestrict ω := by
        ext ⟨e, _⟩; rfl
      rw [ringleaderIter_succ hn loss hfair γ sMin x₀ k ω, hΦk_eq ω, hdom_k,
        ringleaderGradEst_def]
      congr 2; dsimp only [gradΨ]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; rw [← Finset.sum_attach (stepTableEvents arrival sMin k i)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [show ψ i (Uk1.domRestrict ω) =
          ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω by
        rw [hψ₀_eq i ω]; rfl]
      rfl

/-- Every iterate `ringleaderIter loss arrival γ sMin x₀ k` is measurable on `ℕ → Ξ`. -/
theorem measurable_ringleaderIter {n d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (hn : 0 < n)
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ : Fin n → Measure Ξ} {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (ringleaderIter loss arrival γ sMin x₀ k) := by
  obtain ⟨Φ, hΦ_m, hΦ_eq⟩ :=
    exists_measurable_ringleaderIter_domRestrict hn hvar hfair γ sMin x₀ k
  rw [show ringleaderIter loss arrival γ sMin x₀ k =
      fun ω ↦ Φ ((↑(usedEvents arrival sMin k) : Set ℕ).domRestrict ω) from funext hΦ_eq]
  exact hΦ_m.comp (Set.measurable_restrict (X := fun _ ↦ Ξ) _)

/-- The tuple of delayed evaluation iterates `(x^{k - δ_i^k})_{i : Fin n}` at iteration `k`
factors measurably through the round-start restriction
`(↑(usedEvents arrival sMin (k - k % n)) : Set ℕ).domRestrict`. -/
theorem exists_measurable_evalIter_domRestrict_roundStart {n d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (hn : 0 < n)
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ : Fin n → Measure Ξ} {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∃ Ψ : ((↑(usedEvents arrival sMin (k - k % n)) : Set ℕ) → Ξ) →
        (Fin n → EuclideanSpace ℝ (Fin d)),
      Measurable Ψ ∧ ∀ (ω : ℕ → Ξ) (i : Fin n),
        ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω =
          Ψ ((↑(usedEvents arrival sMin (k - k % n)) : Set ℕ).domRestrict ω) i := by
  set S := (↑(usedEvents arrival sMin (k - k % n)) : Set ℕ)
  have hsub : ∀ i : Fin n,
      (↑(usedEvents arrival sMin (evalIterAt arrival sMin k i)) : Set ℕ) ⊆ S :=
    fun i ↦ Finset.coe_subset.2 (usedEvents_mono (evalIterAt_le_round_start hn hfair sMin k i))
  choose Φ hΦ_m hΦ_eq using fun i : Fin n ↦
    exists_measurable_ringleaderIter_domRestrict hn hvar hfair γ sMin x₀
      (evalIterAt arrival sMin k i)
  refine ⟨fun u i ↦ Φ i (Set.domRestrict₂ (π := fun _ ↦ Ξ) (hsub i) u),
    Measurable.of_eval fun i ↦
      (hΦ_m i).comp (Set.measurable_restrict₂ (X := fun _ ↦ Ξ) (hsub i)),
    fun ω i ↦ by rw [hΦ_eq i ω]; rfl⟩

/-- Aggregated gradient estimator at iteration `k` expressed directly as a function of the worker
evaluation points `y` and the restricted table-event samples `ωT`. -/
def gradEstFromTable {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ)
    (y : Fin n → EuclideanSpace ℝ (Fin d))
    (ωT : (↑(tableEventSet arrival sMin k) : Set ℕ) → Ξ) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, ((batchSize arrival sMin k i : ℝ))⁻¹ •
    ∑ e ∈ (stepTableEvents arrival sMin k i).attach,
      sampleGrad loss i (y i)
        (ωT ⟨e.1, Finset.mem_coe.2
          (by rw [tableEventSet_def]; exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, e.2⟩)⟩)

theorem gradEstFromTable_def {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ)
    (y : Fin n → EuclideanSpace ℝ (Fin d))
    (ωT : (↑(tableEventSet arrival sMin k) : Set ℕ) → Ξ) :
    gradEstFromTable loss arrival sMin k y ωT =
      (n : ℝ)⁻¹ • ∑ i : Fin n, ((batchSize arrival sMin k i : ℝ))⁻¹ •
        ∑ e ∈ (stepTableEvents arrival sMin k i).attach,
          sampleGrad loss i (y i)
            (ωT ⟨e.1, Finset.mem_coe.2 (by
              rw [tableEventSet_def]
              exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, e.2⟩)⟩) := by
  rfl

/-- Joint measurability of `gradEstFromTable` in the evaluation tuple and table-event samples. -/
theorem measurable_gradEstFromTable {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ : Fin n → Measure Ξ} {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
        ((↑(tableEventSet arrival sMin k) : Set ℕ) → Ξ) ↦
      gradEstFromTable loss arrival sMin k p.1 p.2) := by
  have hmeas_sg := (boundedStochasticVariance_iff.1 hvar).2.2.1
  set T := (↑(tableEventSet arrival sMin k) : Set ℕ)
  exact (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
    (Finset.measurable_sum (stepTableEvents arrival sMin k i).attach fun e _ ↦
      (hmeas_sg i).comp (((measurable_pi_apply
          (X := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) i).comp measurable_fst).prodMk
        ((measurable_pi_apply (X := fun _ : T ↦ Ξ)
          ⟨e.1, Finset.mem_coe.2 (by
            rw [tableEventSet_def]; exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, e.2⟩)⟩).comp
          measurable_snd))).const_smul
      ((batchSize arrival sMin k i : ℝ))⁻¹).const_smul (n : ℝ)⁻¹

/-- Evaluating `gradEstFromTable` at the delayed iterates and restricted sample path recovers
`ringleaderGradEst`. -/
theorem gradEstFromTable_eq {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : ℕ → Ξ) :
    gradEstFromTable loss arrival sMin k
        (fun i ↦ ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)
        ((↑(tableEventSet arrival sMin k) : Set ℕ).domRestrict ω) =
      ringleaderGradEst loss arrival γ sMin x₀ k ω := by
  rw [ringleaderGradEst_def, gradEstFromTable_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [← Finset.sum_attach (stepTableEvents arrival sMin k i)]; rfl

/-- Every gradient estimator `ringleaderGradEst loss arrival γ sMin x₀ k` is measurable on
`ℕ → Ξ`. -/
theorem measurable_ringleaderGradEst {n d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (hn : 0 < n)
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ : Fin n → Measure Ξ} {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (ringleaderGradEst loss arrival γ sMin x₀ k) := by
  rw [funext (ringleaderGradEst_def loss arrival γ sMin x₀ k)]
  exact (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
    (Finset.measurable_sum (stepTableEvents arrival sMin k i) fun e _ ↦
      ((boundedStochasticVariance_iff.1 hvar).2.2.1 i).comp
        ((measurable_ringleaderIter hn hvar hfair γ sMin x₀
          (evalIterAt arrival sMin k i)).prodMk
          (measurable_pi_apply (X := fun _ : ℕ ↦ Ξ) e))).const_smul
      ((batchSize arrival sMin k i : ℝ))⁻¹).const_smul (n : ℝ)⁻¹

end FactorizationAndDisjointness

end Papers.arxiv_2509_22860

end
